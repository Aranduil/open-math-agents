import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

-- Reduction OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H3.R1 of step OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H3.R2.H3
-- Credit: @a458312

/-!
Delete the greatest prime q. With A=2 times the product of the
scales, B the product of the weighted sums, C the product of
the geometric sums, all over this shorter support, put u=A-B.
Then u is positive. Equality u=C is impossible. The original
divisor count is at least 31,590,000, or 98,800,000 with nine
primes. Local bounds use integer arithmetic throughout, with
a separate estimate for the discarded geometric product.

* When C<u, q is at most the divisor count of the prefix.
  H1 recovers q by division if its exponent is one. H2 tests
  only prime factors of B+C in a bounded interval, recovering
  the exponent by a single division with absolute differences.
* When u<C, the prefix must itself cross the threshold. In
  particular q exceeds 461,800,000 if there were nine primes.
  The first admissible exponent F=floor(C/u) determines a
  single candidate prime (H3). For all subsequent exponents
  the rounded prime is at most the value at F+1, in turn at
  most ((F+1)*T+1)*(F+1) for the prefix divisor count T (H4).

Each case only needs the prefix as input. The tests include
the parent bounds, the exact alternatives for the orders of
2 in both products, and a final integer identity. The cases
with an exponent above one require no new geometric sums at
q to evaluate the final identity.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H3_R1
open Finset
open OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2

/- The order of 2 in a sum is the smaller order when they differ.
   Use only natural-number divisibility, also for the reverse direction. -/
lemma order_compare {x y z : ℕ} (a : 0 < x) (b : 0 < y)
    (e : x+y=z) (lt : padicValNat 2 x < padicValNat 2 y) :
    padicValNat 2 z = padicValNat 2 x := by
  have c : 0 < z := by omega
  have u := (padicValNat_dvd_iff_le (p:=2) b.ne').mpr (Nat.succ_le_of_lt lt)
  apply le_antisymm
  · by_contra! h
    have v := (padicValNat_dvd_iff_le (p:=2) c.ne').mpr (Nat.succ_le_of_lt h)
    rw [← e] at v
    exact pow_succ_padicValNat_not_dvd (p:=2) a.ne' ((Nat.dvd_add_iff_left u).mpr v)
  apply (padicValNat_dvd_iff_le (p:=2) c.ne').mp
  rw [← e]
  exact dvd_add ((padicValNat_dvd_iff_le a.ne').mpr le_rfl)
    ((padicValNat_dvd_iff_le b.ne').mpr lt.le)

lemma order_remove {x y z : ℕ} (a : 0 < x) (b : 0 < y)
    (e : x+y=z) (lt : padicValNat 2 z < padicValNat 2 y) :
    padicValNat 2 x = padicValNat 2 z := by
  have c : 0 < z := by omega
  suffices h : padicValNat 2 x < padicValNat 2 y from (order_compare a b e h).symm
  by_contra! h
  have v := dvd_add ((padicValNat_dvd_iff_le (p:=2) a.ne').mpr h)
    ((padicValNat_dvd_iff_le (p:=2) b.ne').mpr le_rfl)
  rw [e] at v
  exact lt.not_ge ((padicValNat_dvd_iff_le c.ne').mp v)

lemma order_two (a : ℕ) (u : a%2=1) : padicValNat 2 a=0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

lemma order_one (a : ℕ) (u : a%4=2) : padicValNat 2 a=1 := by
  have h : 0 < a := by omega
  have e := (padicValNat_dvd_iff_le (p:=2) (n:=1) h.ne')
  have f := (padicValNat_dvd_iff_le (p:=2) (n:=2) h.ne')
  norm_num at e f
  omega

lemma order_mul {a b : ℕ} (p : 0 < a) (q : 0 < b) :
    padicValNat 2 (a*b)=padicValNat 2 a + padicValNat 2 b :=
  padicValNat.mul p.ne' q.ne'

lemma order_prod {s : Finset ℕ} {f : ℕ → ℕ} (p : ∀ i ∈ s, 0 < f i) :
    padicValNat 2 (∏ i ∈ s,f i) = ∑ i ∈ s,padicValNat 2 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s hi ih =>
    have u (i : ℕ) (h : i ∈ s) := p i (mem_insert_of_mem h)
    rw [prod_insert hi,sum_insert hi,order_mul (p a (mem_insert_self _ _)) (prod_pos u),ih u]

lemma odd_power {p : ℕ} (po : p%2=1) (k : ℕ) : p^k%2=1 := by
  rw [Nat.pow_mod,po,one_pow]
  decide

lemma odd_square {p : ℕ} (po : p%2=1) : p^2%4=1 := by
  rw [Nat.pow_mod]
  rcases (by omega : p%4=1 ∨ p%4=3) with e|e <;> rw [e]

lemma geom_parity {p : ℕ} (po : p%2=1) (k : ℕ) :
    (∑ j ∈ range k, p^j)%2=k%2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,Nat.add_mod,ih,odd_power po]
    omega

lemma sum_pos_first {h : ℕ} (f : ℕ → ℕ) (u : 0 < h) (v : 0 < f 0) :
    0 < ∑ j ∈ range h,f j :=
  v.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr u))

lemma geom_twice (p k : ℕ) :
    (∑ j ∈ range (2*k), p^j) = (p+1)*∑ j ∈ range k, (p^2)^j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,pow_succ,pow_mul]
    ring

lemma geom_order (h p : ℕ) (ph : 0 < h) (po : p%2=1) :
    padicValNat 2 (∑ j ∈ range h, p^j) =
      padicValNat 2 h + if h%2=0 then padicValNat 2 (p+1)-1 else 0 := by
  induction h using Nat.strong_induction_on generalizing p with
  | h h ih =>
    by_cases o : h%2=1
    · rw [order_two _ ((geom_parity po h).trans o),order_two _ o,if_neg (by omega)]
    obtain ⟨a,rfl⟩ : 2 ∣ h := by omega
    rw [geom_twice,order_mul (show 0<p+1 by omega)
      (sum_pos_first (fun j => (p^2)^j) (by omega) (by simp))]
    rw [ih a (by omega) _ (by omega) (odd_power po 2),order_mul (by decide : 0 < 2) (by omega)]
    have r := order_one (p^2+1) (by have := odd_square po;omega)
    have w : 0 < padicValNat 2 (p+1) := by
      exact one_le_padicValNat_of_dvd (by omega) (by omega)
    rw [r,order_one 2 (by decide),if_pos (show 2*a%2=0 by omega)]
    split <;> omega

lemma moment_twice (p a : ℕ) :
    (∑ j ∈ range (2*a), p^j*(j+1)) =
      (p^a+1)*(∑ j ∈ range a,p^j*(j+1)) + a*p^a*(∑ j ∈ range a,p^j) := by
  rw [two_mul a,sum_range_add,add_mul,one_mul,add_comm (p^a*_),add_assoc]
  congr 1
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [pow_add];ring

lemma even_moment {p a : ℕ} (po : p%2=1) (ap : 0 < a)
    (ih : padicValNat 2 (∑ j ∈ range a,p^j*(j+1))+1 =
      padicValNat 2 a + padicValNat 2 (a+1)) :
    padicValNat 2 (∑ j ∈ range (2*a),p^j*(j+1)) = padicValNat 2 a := by
  let m := ∑ j ∈ range a,p^j*(j+1)
  let g := ∑ j ∈ range a,p^j
  have pm : 0 < m := sum_pos_first _ ap (by simp)
  have pg : 0 < g := sum_pos_first _ ap (by simp)
  have pp : 0 < p^a := pow_pos (by omega) _
  have x := Nat.mul_pos (show 0 < p^a+1 by omega) pm
  have y := Nat.mul_pos (Nat.mul_pos ap pp) pg
  have left := order_mul (show 0 < p^a+1 by omega) pm
  have right := order_mul (Nat.mul_pos ap pp) pg
  rw [order_mul ap pp,order_two _ (odd_power po a),add_zero] at right
  change padicValNat 2 m + 1 = _ at ih
  rw [moment_twice]
  by_cases e : a%2=0
  · have u : padicValNat 2 (p^a+1)=1 := by
      obtain ⟨i,z⟩ : 2 ∣ a := by omega
      rw [z,mul_comm 2,pow_mul]
      exact order_one _ (by have := odd_square (odd_power po i);omega)
    have v := order_two (a+1) (by omega)
    rw [u] at left
    have d : 0 < padicValNat 2 g := one_le_padicValNat_of_dvd pg.ne'
      (Nat.dvd_of_mod_eq_zero ((geom_parity po a).trans e))
    rw [order_compare x y rfl (by omega)]
    omega
  have o : a%2=1 := by omega
  have v := order_two _ o
  have w : padicValNat 2 g=0 := order_two _ ((geom_parity po a).trans o)
  have d : 0 < padicValNat 2 (p^a+1) :=
    one_le_padicValNat_of_dvd (by omega) (by have := odd_power po a;omega)
  rw [add_comm,order_compare y x rfl (by omega)]
  omega

lemma moment_order {p : ℕ} (po : p%2=1) (h : ℕ) (ph : 0 < h) :
    padicValNat 2 (∑ j ∈ range h,p^j*(j+1))+1 =
      padicValNat 2 h + padicValNat 2 (h+1) := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases single : h=1
    · subst h
      rw [sum_range_one]
      norm_num [order_one 2 (by decide)]
    by_cases ev : h%2=0
    · obtain ⟨a,rfl⟩ : 2 ∣ h := by omega
      rw [even_moment po (by omega) (ih a (by omega) (by omega)),
        order_two (2*a+1) (by omega),order_mul (by decide : 0<2) (by omega),
        order_one 2 (by decide)]
      omega
    obtain ⟨a,h2⟩ : 2 ∣ h+1 := by omega
    have e := even_moment po (by omega) (ih a (by omega) (by omega))
    rw [← h2] at e
    have t : padicValNat 2 (h+1) = 1+padicValNat 2 a := by
      rw [h2,order_mul (by decide : 0<2) (by omega),order_one 2 (by decide)]
    have pm := sum_pos_first (fun j => p^j*(j+1)) ph (by simp)
    have pp : 0 < p^h := pow_pos (by omega) _
    have ph' : 0 < h+1 := by omega
    have r := order_mul pp ph'
    have g := order_remove pm (Nat.mul_pos pp ph') (sum_range_succ _ h).symm (by omega)
    rw [g,e,t,order_two h (by omega)]
    omega

/- The order of the geometric product beyond that of the heights
   determines the only three possible ranges for the other sum. -/
lemma balance_order {x y w t u v k : ℕ} (a : 0 < x) (b : 0 < y)
    (e : x+y=w)
    (rx : padicValNat 2 x+k=t+u)
    (ry : padicValNat 2 y=t+v)
    (rz : padicValNat 2 w=t+1) :
    (v=0 ∧ u=k) ∨ (v=1 ∧ k+2 ≤ u) ∨ (2 ≤ v ∧ u=k+1) := by
  by_cases z : v=0
  · by_cases q : padicValNat 2 x < padicValNat 2 y
    · have r := order_compare a b e q
      omega
    by_cases r : padicValNat 2 y < padicValNat 2 x
    · have d := order_compare b a ((add_comm _ _).trans e) r
      omega
    exact .inl ⟨z,by omega⟩
  by_cases o : v=1
  · have h : padicValNat 2 w < padicValNat 2 x := by
      by_contra! h
      by_cases q : padicValNat 2 x < padicValNat 2 y
      · have d := order_compare a b e q
        omega
      have m : padicValNat 2 x=padicValNat 2 y := by omega
      have pos : 0 < w := by omega
      obtain ⟨i,hi⟩ := (padicValNat_dvd_iff_le (p:=2) a.ne').mpr m.ge
      obtain ⟨j,hj⟩ := (padicValNat_dvd_iff_le (p:=2) b.ne').mpr le_rfl
      have oi : ¬2 ∣ i := by
        intro z
        apply pow_succ_padicValNat_not_dvd (p:=2) a.ne'
        rw [m,pow_succ]
        conv_rhs => rw [hi]
        exact Nat.mul_dvd_mul_left _ z
      have oj : ¬2 ∣ j := by
        intro z
        apply pow_succ_padicValNat_not_dvd (p:=2) b.ne'
        rw [pow_succ]
        conv_rhs => rw [hj]
        exact Nat.mul_dvd_mul_left _ z
      have plus : 2^(padicValNat 2 y+1) ∣ w := by
        rw [pow_succ,← e]
        conv_rhs => lhs;rw [hi]
        conv_rhs => rhs;rw [hj]
        rw [← mul_add]
        exact Nat.mul_dvd_mul_left _ (by omega)
      have := (padicValNat_dvd_iff_le pos.ne').mp plus
      omega
    exact .inr (.inl ⟨o,by omega⟩)
  have := order_remove a b e (by omega)
  exact .inr (.inr ⟨by omega,by omega⟩)

lemma order_filter {s : Finset ℕ} {h : ℕ → ℕ}
    (po : ∀ i ∈ s, i%2=1) (ph : ∀ i ∈ s, 0 < h i)
    (eq : (∏ i ∈ s, ∑ j ∈ range (h i),i^j*(j+1)) + (∏ i ∈ s, ∑ j ∈ range (h i),i^j) =
      2*∏ i ∈ s,h i*i^(h i-1)) :
    let u := ∑ i ∈ s, padicValNat 2 (h i+1)
    let v := ∑ i ∈ s, if h i%2=0 then padicValNat 2 (i+1)-1 else 0
    (v=0 ∧ u=s.card) ∨ (v=1 ∧ s.card+2 ≤ u) ∨ (2 ≤ v ∧ u=s.card+1) := by
  let m (i : ℕ) := ∑ j ∈ range (h i),i^j*(j+1)
  let g (i : ℕ) := ∑ j ∈ range (h i),i^j
  let z (i : ℕ) := h i*i^(h i-1)
  have pm (i : ℕ) (u : i ∈ s) : 0 < m i := sum_pos_first _ (ph i u) (by simp)
  have pg (i : ℕ) (u : i ∈ s) : 0 < g i := sum_pos_first _ (ph i u) (by simp)
  have pp (i : ℕ) (u : i ∈ s) : 0 < i^(h i-1) := pow_pos (by have := po i u;omega) _
  have pz (i : ℕ) (u : i ∈ s) : 0 < z i := Nat.mul_pos (ph i u) (pp i u)
  have r : (∏ i ∈ s,m i)+(∏ i ∈ s,g i)=2*∏ i ∈ s,z i := eq
  apply balance_order (prod_pos pm) (prod_pos pg) r (t:=∑ i ∈ s, padicValNat 2 (h i))
  · rw [order_prod pm]
    have d : s.card = ∑ _i ∈ s, (1:ℕ) := by simp
    rw [d,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i u => moment_order (po i u) _ (ph i u)
  · rw [order_prod pg,← sum_add_distrib]
    exact sum_congr rfl fun i u => geom_order _ _ (ph i u) (po i u)
  rw [order_mul (by decide : 0<2) (prod_pos pz),order_one 2 (by decide),order_prod pz,
      add_comm 1]
  congr 1
  apply sum_congr rfl
  intro i u
  rw [show z i=h i*i^(h i-1) by rfl,order_mul (ph i u) (pp i u),
    order_two _ (odd_power (po i u) _),add_zero]

lemma order_divisibility {s : Finset ℕ} {h : ℕ → ℕ}
    (po : ∀ i ∈ s, i%2=1) (ph : ∀ i ∈ s, 0 < h i)
    (eq : (∏ i ∈ s, ∑ j ∈ range (h i),i^j*(j+1)) + (∏ i ∈ s, ∑ j ∈ range (h i),i^j) =
      2*∏ i ∈ s,h i*i^(h i-1)) :
    2^s.card ∣ ∏ i ∈ s,(h i+1) := by
  have pos (i : ℕ) (_ : i ∈ s) : 0 < h i+1 := by omega
  rw [padicValNat_dvd_iff_le (prod_pos pos).ne',order_prod pos]
  have z := order_filter po ph eq
  dsimp only at z
  omega

/- In products of local lower bounds replace missing small primes
   by the common upper cutoff. The size of the support stays explicit. -/
lemma capped_product {s u : Finset ℕ} (c : ℕ → ℕ) {d : ℕ}
    (pos : 0 < d) (cap : ∀ i ∈ u, c i ≤ d) (out : ∀ i ∈ s, i ∉ u → c i=d) :
    (∏ i ∈ u,c i)*d^s.card ≤ (∏ i ∈ s,c i)*d^u.card := by
  let t := s ∪ u
  have a : u ⊆ t := subset_union_right
  have b : s ⊆ t := subset_union_left
  have x : (∏ i ∈ t \ u,c i)=d^(t \ u).card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro i hi
    have r := mem_sdiff.mp hi
    exact out i ((mem_union.mp r.1).resolve_right r.2) r.2
  have y : (∏ i ∈ t \ s,c i) ≤ d^(t \ s).card := by
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    have r := mem_sdiff.mp hi
    exact cap i ((mem_union.mp r.1).resolve_left r.2)
  have st : t.card = (t \ u).card+u.card := by rw [card_sdiff_of_subset a,Nat.sub_add_cancel (card_le_card a)]
  have ts : t.card = (t \ s).card+s.card := by rw [card_sdiff_of_subset b,Nat.sub_add_cancel (card_le_card b)]
  have v := Nat.mul_le_mul_right (∏ i ∈ s,c i) y
  rw [prod_sdiff b,← prod_sdiff a,x] at v
  have aux := Nat.mul_le_mul_right (d^s.card) v
  rw [mul_comm _ (∏ i ∈ u,c i),mul_comm _ (∏ i ∈ s,c i),mul_assoc,mul_assoc,← pow_add,
    ← pow_add,← ts,st,pow_add _ _ u.card,pow_add _ _ s.card] at aux
  apply Nat.le_of_mul_le_mul_left _ (pow_pos pos (t \ u).card)
  linarith only [aux]

lemma transfer {u v a b x y k : ℕ} (p : 0 < b)
    (test : u*a^k ≤ v*b^k) (le : b*x ≤ a*y) :
    u*x^k ≤ v*y^k := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos p k)
  calc
    _ = u*(b*x)^k := by rw [mul_pow,mul_left_comm]
    _ ≤ u*(a*y)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
    _ = u*a^k*y^k := by rw [mul_pow,mul_assoc]
    _ ≤ v*b^k*y^k := Nat.mul_le_mul_right _ test
    _ = _ := by rw [mul_assoc,mul_left_comm]

lemma local_price {p e l c a k H : ℕ} (hp : 2 ≤ p) (e0 : 0 < e) (l0 : 2 ≤ l)
    (h0 : 1 < H)
    (small : p < l → (∀ j : Fin (H-2),
      c*(((j.val+2)*(p-1)-1)*p^(j.val+2)+1)^k ≤
        a*(j.val+2)*((p-1)^2*((j.val+2)*p^(j.val+1)))^k) ∧ c*p^k ≤ a*H*(p-1)^k)
    (large : l ≤ p → (∀ j : Fin (H-2),
      c*((j.val+2)*l-1)^k ≤ a*(j.val+2)*((j.val+2)*(l-1))^k) ∧ c*l^k ≤ a*H*(l-1)^k) :
    c*(∑ j ∈ range (e+1),p^j*(j+1))^k ≤ a*(e+1)*((e+1)*p^e)^k := by
  let m := ∑ j ∈ range (e+1),p^j*(j+1)
  let g := ∑ j ∈ range (e+1),p^j
  let z := (e+1)*p^e
  change c*m^k ≤ a*(e+1)*z^k
  have bal : (p-1)*m + g = p*z := (local_facts.1 hp e).2
  have grad : (p-1)*m ≤ p*z := le_of_add_le_left bal.le
  have dp : 0 < p-1 := by omega
  by_cases t : p < l
  · obtain ⟨tab,top⟩ := small t
    by_cases mx : H ≤ e+1
    · exact transfer dp (top.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left a mx))) grad
    have r := tab ⟨e-1,by omega⟩
    simp only [show e-1+2=e+1 by omega,Nat.sub_add_cancel e0] at r
    have moment : (p-1)^2*m=((e+1)*(p-1)-1)*p^(e+1)+1 := by
      rw [pow_succ' p e,mul_left_comm _ p,← mul_assoc p]
      exact (local_facts.2.2.2.1 hp e).1
    rw [← moment,mul_pow,mul_pow ((p-1)^2)] at r
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (pow_pos dp 2) k)
    rwa [mul_left_comm _ c,mul_left_comm _ (a*(e+1))]
  obtain ⟨tab,top⟩ := large (by omega)
  have dl : 0 < l-1 := by omega
  have low : (l-1)*p ≤ l*(p-1) := by
    rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one];omega
  by_cases mx : H ≤ e+1
  · apply transfer dl (top.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left a mx)))
    apply Nat.le_of_mul_le_mul_left _ dp
    linarith only [Nat.mul_le_mul_left (l-1) grad,Nat.mul_le_mul_right z low]
  have r := tab ⟨e-1,by omega⟩
  simp only [show e-1+2=e+1 by omega] at r
  apply transfer (Nat.mul_pos (show 0<e+1 by omega) dl) r
  have lower : z ≤ (e+1)*g := Nat.mul_le_mul_left _
    (le_of_lt (local_facts.2.2.1 hp e0).2.1)
  rw [Nat.sub_mul,one_mul]
  have h : (p-1)*((e+1)*m)+z ≤ p*((e+1)*z) := by
    linarith only [lower,congrArg (fun w : ℕ => (e+1)*w) bal]
  have v : (l-1)*((e+1)*m)+z ≤ l*((e+1)*z) := by
    have le : z ≤ m := (local_facts.2.2.1 hp e0).1.le
    have pp : l ≤ p := by omega
    obtain ⟨r,rr⟩ := Nat.exists_eq_add_of_le pp
    rw [rr,show l+r-1=l-1+r by omega] at h
    linarith only [h,Nat.mul_le_mul_left (r*(e+1)) le]
  apply Nat.le_sub_of_add_le
  linarith only [v]

lemma general_price {s u : Finset ℕ} {e : ℕ → ℕ} (c : ℕ → ℕ)
    {d l H a b k : ℕ} (pos : 0 < d) (lp : 2 ≤ l) (ht : 1 < H)
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (cover : ∀ i : Fin l, Nat.Prime i.val → 5 ≤ i.val → i.val ∈ u)
    (rangeU : ∀ i ∈ u, i<l)
    (tab : (∀ p ∈ u, c p ≤ d ∧ (∀ j : Fin (H-2),
        c p*(((j.val+2)*(p-1)-1)*p^(j.val+2)+1)^k ≤
          a*(j.val+2)*((p-1)^2*((j.val+2)*p^(j.val+1)))^k) ∧
        c p*p^k ≤ a*H*(p-1)^k) ∧
      (∀ j : Fin (H-2), d*((j.val+2)*l-1)^k ≤ a*(j.val+2)*((j.val+2)*(l-1))^k) ∧
      d*l^k ≤ a*H*(l-1)^k)
    (mass : (2*b-1)*(∏ i ∈ s,(e i+1)*i^e i) ≤ b*(∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1))) :
    (∏ i ∈ u,c i)*(2*b-1)^k*d^s.card ≤
      a^s.card*d^u.card*b^k*(∏ i ∈ s,(e i+1)) := by
  let f (i : ℕ) := if i ∈ u then c i else d
  let m (i : ℕ) := ∑ j ∈ range (e i+1),i^j*(j+1)
  let z (i : ℕ) := (e i+1)*i^e i
  have cap (i : ℕ) (u0 : i ∈ u) : f i ≤ d := by rw [show f i=c i from if_pos u0];exact (tab.1 i u0).1
  have r := capped_product (s:=s) f pos cap (fun _ _ nh => if_neg nh)
  rw [show (∏ i ∈ u,f i)=(∏ i ∈ u,c i) from prod_congr rfl fun _ ih => if_pos ih] at r
  have unit (i : ℕ) (hi : i ∈ s) : f i*(m i)^k ≤ a*(e i+1)*(z i)^k := by
    obtain ⟨p,h,q⟩ := pr i hi
    apply local_price p.two_le q lp ht
    · intro lt
      have u0 := cover ⟨i,lt⟩ p h
      rw [show f i=c i from if_pos u0]
      exact (tab.1 i u0).2
    intro ge
    rw [show f i=d from if_neg (fun m => ge.not_gt (rangeU i m))]
    exact tab.2
  have local_prod := prod_le_prod (fun _ _ => Nat.zero_le _) unit
  simp only [prod_mul_distrib,prod_pow,prod_const] at local_prod
  change (2*b-1)*(∏ i ∈ s,z i) ≤ b*(∏ i ∈ s,m i) at mass
  have v := Nat.pow_le_pow_left mass k
  rw [mul_pow,mul_pow] at v
  have pz : 0 < ∏ i ∈ s,z i := prod_pos fun i hi =>
    Nat.mul_pos (Nat.succ_pos _) (pow_pos (pr i hi).1.pos _)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pz k)
  linarith only [Nat.mul_le_mul_right ((2*b-1)^k*(∏ i ∈ s,z i)^k) r,
    Nat.mul_le_mul_left ((∏ i ∈ s,f i)*d^u.card) v,
    Nat.mul_le_mul_left (d^u.card*b^k) local_prod]

lemma main_term {s : Finset ℕ} {e : ℕ → ℕ} {b : ℕ}
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (eq : (∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)) + (∏ i ∈ s,∑ j ∈ range (e i+1),i^j) ≥
      2*(∏ i ∈ s,(e i+1)*i^e i))
    (low : b^3 ≤ (∏ i ∈ s,(e i+1))^2) (pos : 0 < b) :
    (2*b-1)*(∏ i ∈ s,(e i+1)*i^e i) ≤ b*(∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)) := by
  let g (i : ℕ) := ∑ j ∈ range (e i+1),i^j
  let z (i : ℕ) := (e i+1)*i^e i
  have item (i : ℕ) (u : i ∈ s) : (g i)^3*(e i+1)^2 ≤ (z i)^3 := by
    obtain ⟨p,h,v⟩ := pr i u
    have d : (i-1)*g i+1=i*i^e i := (local_facts.1 p.two_le (e i)).1
    have t : 4*(e i+1)*g i ≤ 5*z i := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < i-1 by omega)
      unfold z
      linarith only [congrArg (fun w : ℕ => 4*(e i+1)*w) d,
        Nat.mul_le_mul_right ((e i+1)*i^e i) (show 4*i ≤ 5*(i-1) by omega),Nat.zero_le (4*(e i+1))]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 64*(e i+1) by positivity)
    linarith only [Nat.pow_le_pow_left t 3,Nat.mul_le_mul_right (z i^3)
      (show 125 ≤ 64*(e i+1) by omega)]
  have whole := prod_le_prod (fun _ _ => Nat.zero_le _) item
  simp only [prod_mul_distrib,prod_pow] at whole
  have w : b*(∏ i ∈ s,g i) ≤ (∏ i ∈ s,z i) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [mul_pow,mul_comm]
    exact (Nat.mul_le_mul_left _ low).trans whole
  rw [Nat.sub_mul,one_mul]
  change (∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1))+(∏ i ∈ s,g i) ≥ 2*∏ i ∈ s,z i at eq
  have nz := Nat.sub_add_cancel (Nat.le_mul_of_pos_left (∏ i ∈ s,z i) (show 0<2*b by positivity))
  change 2*b*(∏ i ∈ s,z i)-(∏ i ∈ s,z i) ≤ _
  linarith only [Nat.mul_le_mul_left b eq,w,nz]

lemma estimate_from_table {s u : Finset ℕ} {e : ℕ → ℕ} (c : ℕ → ℕ)
    {d l H a b k x y L : ℕ} (pos : 0 < d) (lp : 2 ≤ l) (ht : 1 < H)
    (ap : 0 < a) (bp : 0 < b)
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (eq : (∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)) + (∏ i ∈ s,∑ j ∈ range (e i+1),i^j) ≥
      2*(∏ i ∈ s,(e i+1)*i^e i))
    (cover : ∀ i : Fin l, Nat.Prime i.val → 5 ≤ i.val → i.val ∈ u)
    (rangeU : ∀ i ∈ u, i<l)
    (tab : (∀ p ∈ u, c p ≤ d ∧ (∀ j : Fin (H-2),
        c p*(((j.val+2)*(p-1)-1)*p^(j.val+2)+1)^k ≤
          a*(j.val+2)*((p-1)^2*((j.val+2)*p^(j.val+1)))^k) ∧
        c p*p^k ≤ a*H*(p-1)^k) ∧
      (∀ j : Fin (H-2), d*((j.val+2)*l-1)^k ≤ a*(j.val+2)*((j.val+2)*(l-1))^k) ∧
      d*l^k ≤ a*H*(l-1)^k)
    (lo : b^3 ≤ (∏ i ∈ s,(e i+1))^2)
    (ratio : x*d^u.card*a^s.card ≤ y*d^s.card*a^u.card)
    (test : L*a^u.card*b^k ≤ (∏ i ∈ u,c i)*(2*b-1)^k) :
    x*L ≤ y*(∏ i ∈ s,(e i+1)) := by
  have main := general_price c pos lp ht pr cover rangeU tab (main_term pr eq lo bp)
  let t := ∏ i ∈ s,(e i+1)
  have f : L*a^u.card*b^k*d^s.card ≤ a^s.card*d^u.card*b^k*t :=
    (Nat.mul_le_mul_right _ test).trans main
  have v := Nat.mul_le_mul_right (L*b^k) ratio
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d^u.card*a^s.card*b^k by positivity)
  unfold t at f
  linarith only [v,Nat.mul_le_mul_left y f]

set_option maxHeartbeats 8900000 in
set_option maxRecDepth 4600 in
lemma budget_13 {s : Finset ℕ} {e : ℕ → ℕ} (cnt : 8 ≤ s.card)
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (eq : (∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)) + (∏ i ∈ s,∑ j ∈ range (e i+1),i^j) ≥
      2*(∏ i ∈ s,(e i+1)*i^e i)) :
    31590000 ≤ ∏ i ∈ s,(e i+1) := by
  let u := ({5,7,11,13,17,19,23,29,31,37,41,43,47} : Finset ℕ)
  let a := (18446744073709551616:ℕ)
  let d := (18446744073709551616:ℕ)
  let c (i : ℕ) : ℕ :=
    if i=5 then 271946292706669 else
    if i=7 then 18455520088743485 else
    if i=11 then 570673146349568366 else
    if i=13 then 1324273429375315316 else
    if i=17 then 3649024111011830454 else
    if i=19 then 5031657180544696602 else
    if i=23 then 7830825973431708397 else
    if i=29 then 11736551447573517508 else
    if i=31 then 12629207567252184462 else
    if i=37 then 15009640583921638408 else
    if i=41 then 16377425731688180441 else
    if i=43 then 17004193015794809139 else
    if i=47 then 18156592853251908240 else 18446744073709551616
  have tab : (∀ p ∈ u, c p ≤ d ∧ (∀ j : Fin (48-2),
        c p*(((j.val+2)*(p-1)-1)*p^(j.val+2)+1)^67 ≤
          a*(j.val+2)*((p-1)^2*((j.val+2)*p^(j.val+1)))^67) ∧
        c p*p^67 ≤ a*48*(p-1)^67) ∧
      (∀ j : Fin (48-2), d*((j.val+2)*53-1)^67 ≤ a*(j.val+2)*((j.val+2)*(53-1))^67) ∧
      d*53^67 ≤ a*48*(53-1)^67 := by
    decide +kernel
  have ratio : 1*d^u.card*a^s.card ≤ 1*d^s.card*a^u.card := by
    unfold d a
    rw [one_mul,one_mul,mul_comm]
  have use_row {b L : ℕ} (bp : 0 < b) (init : b^3 ≤ (∏ i ∈ s,(e i+1))^2)
      (test : L*a^u.card*b^67 ≤ (∏ i ∈ u,c i)*(2*b-1)^67) :=
    estimate_from_table (u:=u) (l:=53) (H:=48) c (by decide : 0 < d) (by decide) (by decide)
      (by decide : 0 < a) bp pr eq (by decide +kernel) (by decide +kernel) tab init ratio test
  have start : 256 ≤ ∏ i ∈ s,(e i+1) := by
    have e0 : 2^s.card ≤ ∏ i ∈ s,(e i+1) := by
      rw [← prod_const]
      exact prod_le_prod (fun _ _ => Nat.zero_le _) fun i h => Nat.succ_le_succ (pr i h).2.2
    exact (Nat.pow_le_pow_right (by decide : 0<2) cnt).trans e0
  have first := use_row (b:=40) (L:=13600000)
    (by decide) ((by decide : 40^3 ≤ 256^2).trans (Nat.pow_le_pow_left start 2)) (by decide +kernel)
  have low : 13600000 ≤ ∏ i ∈ s,(e i+1) := by simpa only [one_mul] using first
  have got := use_row (b:=55000) (L:=31590000) (by decide)
    ((by decide : 55000^3 ≤ 13600000^2).trans (Nat.pow_le_pow_left low 2)) (by decide +kernel)
  simpa only [one_mul] using got

set_option maxHeartbeats 8900000 in
set_option maxRecDepth 4600 in
lemma budget_9 {s : Finset ℕ} {e : ℕ → ℕ} (cnt : s.card=9)
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (eq : (∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)) + (∏ i ∈ s,∑ j ∈ range (e i+1),i^j) ≥
      2*(∏ i ∈ s,(e i+1)*i^e i))
    (low : 31590000 ≤ ∏ i ∈ s,(e i+1)) :
    98800000 ≤ ∏ i ∈ s,(e i+1) := by
  let u := ({5,7,11,13,17,19,23,29,31} : Finset ℕ)
  let a := (18446744073709551616:ℕ)
  let d := (5964106602872631902:ℕ)
  let c (i : ℕ) : ℕ :=
    if i=5 then 135319858123 else
    if i=7 then 110043780965670 else
    if i=11 then 28317056518920018 else
    if i=13 then 113705900189209480 else
    if i=17 then 631432008199364223 else
    if i=19 then 1100615957106295597 else
    if i=23 then 2426475783457817445 else
    if i=29 then 5005553513509224491 else
    if i=31 then 5964106602872631902 else 5964106602872631902
  have tab : (∀ p ∈ u, c p ≤ d ∧ (∀ j : Fin (72-2),
        c p*(((j.val+2)*(p-1)-1)*p^(j.val+2)+1)^103 ≤
          a*(j.val+2)*((p-1)^2*((j.val+2)*p^(j.val+1)))^103) ∧
        c p*p^103 ≤ a*72*(p-1)^103) ∧
      (∀ j : Fin (72-2), d*((j.val+2)*37-1)^103 ≤ a*(j.val+2)*((j.val+2)*(37-1))^103) ∧
      d*37^103 ≤ a*72*(37-1)^103 := by
    decide +kernel
  have ratio : 1*d^u.card*a^s.card ≤ 1*d^s.card*a^u.card := by
    rw [cnt,show u.card=9 by decide +kernel]
  have use_row {b L : ℕ} (bp : 0 < b) (init : b^3 ≤ (∏ i ∈ s,(e i+1))^2)
      (test : L*a^u.card*b^103 ≤ (∏ i ∈ u,c i)*(2*b-1)^103) :=
    estimate_from_table (u:=u) (l:=37) (H:=72) c (by decide : 0 < d) (by decide) (by decide)
      (by decide : 0 < a) bp pr eq (by decide +kernel) (by decide +kernel) tab init ratio test

  have got := use_row (b:=60000) (L:=98800000) (by decide)
    ((by decide : 60000^3 ≤ 31590000^2).trans (Nat.pow_le_pow_left low 2)) (by decide +kernel)
  simpa only [one_mul] using got

set_option maxHeartbeats 8900000 in
set_option maxRecDepth 4600 in
lemma budget_10 {s : Finset ℕ} {e : ℕ → ℕ} (cnt : s.card=10)
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (eq : (∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)) + (∏ i ∈ s,∑ j ∈ range (e i+1),i^j) ≥
      2*(∏ i ∈ s,(e i+1)*i^e i))
    (low : 31590000 ≤ ∏ i ∈ s,(e i+1)) :
    53400000 ≤ ∏ i ∈ s,(e i+1) := by
  let u := ({5,7,11,13,17,19,23,29,31,37} : Finset ℕ)
  let a := (18446744073709551616:ℕ)
  let d := (11462507888993116285:ℕ)
  let c (i : ℕ) : ℕ :=
    if i=5 then 4064328202827 else
    if i=7 then 1095993621920447 else
    if i=11 then 109942691856199952 else
    if i=13 then 346113358368609120 else
    if i=17 then 1409603280786365930 else
    if i=19 then 2209031758308131062 else
    if i=23 then 4171066934174404030 else
    if i=29 then 7407114742574036297 else
    if i=31 then 8438713973489945435 else
    if i=37 then 11462507888993116285 else 11462507888993116285
  have tab : (∀ p ∈ u, c p ≤ d ∧ (∀ j : Fin (62-2),
        c p*(((j.val+2)*(p-1)-1)*p^(j.val+2)+1)^87 ≤
          a*(j.val+2)*((p-1)^2*((j.val+2)*p^(j.val+1)))^87) ∧
        c p*p^87 ≤ a*62*(p-1)^87) ∧
      (∀ j : Fin (62-2), d*((j.val+2)*41-1)^87 ≤ a*(j.val+2)*((j.val+2)*(41-1))^87) ∧
      d*41^87 ≤ a*62*(41-1)^87 := by
    decide +kernel
  have ratio : 1*d^u.card*a^s.card ≤ 1*d^s.card*a^u.card := by
    rw [cnt,show u.card=10 by decide +kernel]
  have use_row {b L : ℕ} (bp : 0 < b) (init : b^3 ≤ (∏ i ∈ s,(e i+1))^2)
      (test : L*a^u.card*b^87 ≤ (∏ i ∈ u,c i)*(2*b-1)^87) :=
    estimate_from_table (u:=u) (l:=41) (H:=62) c (by decide : 0 < d) (by decide) (by decide)
      (by decide : 0 < a) bp pr eq (by decide +kernel) (by decide +kernel) tab init ratio test

  have got := use_row (b:=60000) (L:=53400000) (by decide)
    ((by decide : 60000^3 ≤ 31590000^2).trans (Nat.pow_le_pow_left low 2)) (by decide +kernel)
  simpa only [one_mul] using got

set_option maxHeartbeats 8900000 in
set_option maxRecDepth 4600 in
lemma budget_11 {s : Finset ℕ} {e : ℕ → ℕ} (cnt : s.card=11)
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (eq : (∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)) + (∏ i ∈ s,∑ j ∈ range (e i+1),i^j) ≥
      2*(∏ i ∈ s,(e i+1)*i^e i))
    (low : 31590000 ≤ ∏ i ∈ s,(e i+1)) :
    39100000 ≤ ∏ i ∈ s,(e i+1) := by
  let u := ({5,7,11,13,17,19,23,29,31,37,41} : Finset ℕ)
  let a := (18446744073709551616:ℕ)
  let d := (14507856082694602707:ℕ)
  let c (i : ℕ) : ℕ :=
    if i=5 then 33536804990951 else
    if i=7 then 4533763294915269 else
    if i=11 then 252589864157894626 else
    if i=13 then 683640035310718487 else
    if i=17 then 2281414072546464084 else
    if i=19 then 3370086849827537963 else
    if i=23 then 5803161996513423895 else
    if i=29 then 9333379964266016363 else
    if i=31 then 10475078062318772166 else
    if i=37 then 13124260931729954762 else
    if i=41 then 14507856082694602707 else 14507856082694602707
  have tab : (∀ p ∈ u, c p ≤ d ∧ (∀ j : Fin (56-2),
        c p*(((j.val+2)*(p-1)-1)*p^(j.val+2)+1)^77 ≤
          a*(j.val+2)*((p-1)^2*((j.val+2)*p^(j.val+1)))^77) ∧
        c p*p^77 ≤ a*56*(p-1)^77) ∧
      (∀ j : Fin (56-2), d*((j.val+2)*43-1)^77 ≤ a*(j.val+2)*((j.val+2)*(43-1))^77) ∧
      d*43^77 ≤ a*56*(43-1)^77 := by
    decide +kernel
  have ratio : 1*d^u.card*a^s.card ≤ 1*d^s.card*a^u.card := by
    rw [cnt,show u.card=11 by decide +kernel]
  have use_row {b L : ℕ} (bp : 0 < b) (init : b^3 ≤ (∏ i ∈ s,(e i+1))^2)
      (test : L*a^u.card*b^77 ≤ (∏ i ∈ u,c i)*(2*b-1)^77) :=
    estimate_from_table (u:=u) (l:=43) (H:=56) c (by decide : 0 < d) (by decide) (by decide)
      (by decide : 0 < a) bp pr eq (by decide +kernel) (by decide +kernel) tab init ratio test

  have got := use_row (b:=60000) (L:=39100000) (by decide)
    ((by decide : 60000^3 ≤ 31590000^2).trans (Nat.pow_le_pow_left low 2)) (by decide +kernel)
  simpa only [one_mul] using got

set_option maxHeartbeats 8900000 in
set_option maxRecDepth 4600 in
lemma budget_12 {s : Finset ℕ} {e : ℕ → ℕ} (cnt : s.card=12)
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (eq : (∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)) + (∏ i ∈ s,∑ j ∈ range (e i+1),i^j) ≥
      2*(∏ i ∈ s,(e i+1)*i^e i))
    (low : 31590000 ≤ ∏ i ∈ s,(e i+1)) :
    33100000 ≤ ∏ i ∈ s,(e i+1) := by
  let u := ({5,7,11,13,17,19,23,29,31,37,41,43} : Finset ℕ)
  let a := (18446744073709551616:ℕ)
  let d := (16049149373346321811:ℕ)
  let c (i : ℕ) : ℕ :=
    if i=5 then 95721594930734 else
    if i=7 then 9167918636990786 else
    if i=11 then 380775288464742864 else
    if i=13 then 951782830691122482 else
    if i=17 then 2900910637402532809 else
    if i=19 then 4117902584689684959 else
    if i=23 then 6767557360020967882 else
    if i=29 then 10476926170127655954 else
    if i=31 then 11658208049784170643 else
    if i=37 then 14035328265305059988 else
    if i=41 then 15414322415219926656 else
    if i=43 then 16049149373346321811 else 16049149373346321811
  have tab : (∀ p ∈ u, c p ≤ d ∧ (∀ j : Fin (56-2),
        c p*(((j.val+2)*(p-1)-1)*p^(j.val+2)+1)^72 ≤
          a*(j.val+2)*((p-1)^2*((j.val+2)*p^(j.val+1)))^72) ∧
        c p*p^72 ≤ a*56*(p-1)^72) ∧
      (∀ j : Fin (56-2), d*((j.val+2)*47-1)^72 ≤ a*(j.val+2)*((j.val+2)*(47-1))^72) ∧
      d*47^72 ≤ a*56*(47-1)^72 := by
    decide +kernel
  have ratio : 1*d^u.card*a^s.card ≤ 1*d^s.card*a^u.card := by
    rw [cnt,show u.card=12 by decide +kernel]
  have use_row {b L : ℕ} (bp : 0 < b) (init : b^3 ≤ (∏ i ∈ s,(e i+1))^2)
      (test : L*a^u.card*b^72 ≤ (∏ i ∈ u,c i)*(2*b-1)^72) :=
    estimate_from_table (u:=u) (l:=47) (H:=56) c (by decide : 0 < d) (by decide) (by decide)
      (by decide : 0 < a) bp pr eq (by decide +kernel) (by decide +kernel) tab init ratio test

  have got := use_row (b:=60000) (L:=33100000) (by decide)
    ((by decide : 60000^3 ≤ 31590000^2).trans (Nat.pow_le_pow_left low 2)) (by decide +kernel)
  simpa only [one_mul] using got

set_option maxHeartbeats 8900000 in
set_option maxRecDepth 4600 in
lemma budget_14 {s : Finset ℕ} {e : ℕ → ℕ} (cnt : s.card=14)
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (eq : (∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)) + (∏ i ∈ s,∑ j ∈ range (e i+1),i^j) ≥
      2*(∏ i ∈ s,(e i+1)*i^e i))
    (low : 31590000 ≤ ∏ i ∈ s,(e i+1)) :
    34100000 ≤ ∏ i ∈ s,(e i+1) := by
  let u := ({5,7,11,13,17,19,23,29,31,37,41,43,47,53} : Finset ℕ)
  let a := (18446744073709551616:ℕ)
  let d := (20228483392191860453:ℕ)
  let c (i : ℕ) : ℕ :=
    if i=5 then 507600501586368 else
    if i=7 then 27994642166034203 else
    if i=11 then 727475958556190193 else
    if i=13 then 1611628492774417076 else
    if i=17 then 4174894671865442195 else
    if i=19 then 5674557866341799589 else
    if i=23 then 8547378753666107156 else
    if i=29 then 12354141209926613700 else
    if i=31 then 13250207548289361586 else
    if i=37 then 15626399525551154926 else
    if i=41 then 16983936548448204520 else
    if i=43 then 17604286593444491055 else
    if i=47 then 18742244971678788451 else
    if i=53 then 20228483392191860453 else 20228483392191860453
  have tab : (∀ p ∈ u, c p ≤ d ∧ (∀ j : Fin (48-2),
        c p*(((j.val+2)*(p-1)-1)*p^(j.val+2)+1)^64 ≤
          a*(j.val+2)*((p-1)^2*((j.val+2)*p^(j.val+1)))^64) ∧
        c p*p^64 ≤ a*48*(p-1)^64) ∧
      (∀ j : Fin (48-2), d*((j.val+2)*59-1)^64 ≤ a*(j.val+2)*((j.val+2)*(59-1))^64) ∧
      d*59^64 ≤ a*48*(59-1)^64 := by
    decide +kernel
  have ratio : 1*d^u.card*a^s.card ≤ 1*d^s.card*a^u.card := by
    rw [cnt,show u.card=14 by decide +kernel]
  have use_row {b L : ℕ} (bp : 0 < b) (init : b^3 ≤ (∏ i ∈ s,(e i+1))^2)
      (test : L*a^u.card*b^64 ≤ (∏ i ∈ u,c i)*(2*b-1)^64) :=
    estimate_from_table (u:=u) (l:=59) (H:=48) c (by decide : 0 < d) (by decide) (by decide)
      (by decide : 0 < a) bp pr eq (by decide +kernel) (by decide +kernel) tab init ratio test

  have got := use_row (b:=60000) (L:=34100000) (by decide)
    ((by decide : 60000^3 ≤ 31590000^2).trans (Nat.pow_le_pow_left low 2)) (by decide +kernel)
  simpa only [one_mul] using got

set_option maxHeartbeats 8900000 in
set_option maxRecDepth 4600 in
lemma budget_15 {s : Finset ℕ} {e : ℕ → ℕ} (cnt : 15 ≤ s.card)
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (eq : (∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)) + (∏ i ∈ s,∑ j ∈ range (e i+1),i^j) ≥
      2*(∏ i ∈ s,(e i+1)*i^e i))
    (low : 31590000 ≤ ∏ i ∈ s,(e i+1)) :
    5^(s.card-15)*40600000 ≤ 4^(s.card-15)*∏ i ∈ s,(e i+1) := by
  let u := ({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59} : Finset ℕ)
  let a := (18446744073709551616:ℕ)
  let d := (23058430092136939520:ℕ)
  let c (i : ℕ) : ℕ :=
    if i=5 then 2650366480404235 else
    if i=7 then 84266871632607666 else
    if i=11 then 1364073402434695150 else
    if i=13 then 2672809680826910857 else
    if i=17 then 5978087907130164681 else
    if i=19 then 7631933204214311473 else
    if i=23 then 10795281025648583663 else
    if i=29 then 14164612749779788677 else
    if i=31 then 15059604299650037482 else
    if i=37 then 17397837622064194423 else
    if i=41 then 18713381808914183082 else
    if i=43 then 19310114153390273253 else
    if i=47 then 20398001696404388342 else
    if i=53 then 21806532980663349107 else
    if i=59 then 22999176670075947167 else 23058430092136939520
  have tab : (∀ p ∈ u, c p ≤ d ∧ (∀ j : Fin (48-2),
        c p*(((j.val+2)*(p-1)-1)*p^(j.val+2)+1)^56 ≤
          a*(j.val+2)*((p-1)^2*((j.val+2)*p^(j.val+1)))^56) ∧
        c p*p^56 ≤ a*48*(p-1)^56) ∧
      (∀ j : Fin (48-2), d*((j.val+2)*61-1)^56 ≤ a*(j.val+2)*((j.val+2)*(61-1))^56) ∧
      d*61^56 ≤ a*48*(61-1)^56 := by
    decide +kernel
  have ratio : 5^(s.card-15)*d^u.card*a^s.card ≤ 4^(s.card-15)*d^s.card*a^u.card := by
    rw [show u.card=15 by decide +kernel]
    have s' : s.card=s.card-15+15 := (Nat.sub_add_cancel cnt).symm
    have ad : 5*a=4*d := by decide
    have eq := congrArg (fun z : ℕ => z^(s.card-15)) ad
    rw [mul_pow,mul_pow] at eq
    rw [show a^s.card=a^(s.card-15)*a^15 by rw [← pow_add,← s'],
        show d^s.card=d^(s.card-15)*d^15 by rw [← pow_add,← s']]
    linarith only [congrArg (fun z : ℕ => z*d^15*a^15) eq]
  have use_row {b L : ℕ} (bp : 0 < b) (init : b^3 ≤ (∏ i ∈ s,(e i+1))^2)
      (test : L*a^u.card*b^56 ≤ (∏ i ∈ u,c i)*(2*b-1)^56) :=
    estimate_from_table (u:=u) (l:=61) (H:=48) c (by decide : 0 < d) (by decide) (by decide)
      (by decide : 0 < a) bp pr eq (by decide +kernel) (by decide +kernel) tab init ratio test

  have got := use_row (b:=60000) (L:=40600000) (by decide)
    ((by decide : 60000^3 ≤ 31590000^2).trans (Nat.pow_le_pow_left low 2)) (by decide +kernel)
  exact got

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 4600 in
lemma budget_8 {s : Finset ℕ} {e : ℕ → ℕ} (cnt : s.card=8)
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (eq : (∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)) + (∏ i ∈ s,∑ j ∈ range (e i+1),i^j) ≥
      2*(∏ i ∈ s,(e i+1)*i^e i))
    (low : 31590000 ≤ ∏ i ∈ s,(e i+1)) :
    487300000 ≤ ∏ i ∈ s,(e i+1) := by
  let u := ({5,7,11,13,17,19,23,29} : Finset ℕ)
  let a := (18446744073709551616:ℕ)
  let d := (1399200765565056171:ℕ)
  let c (i : ℕ) : ℕ :=
    if i=5 then 5485263 else
    if i=7 then 114179959095 else
    if i=11 then 466505538644408 else
    if i=13 then 3841334825101116 else
    if i=17 then 53062733429370142 else
    if i=19 then 126128585878403771 else
    if i=23 then 436152118110018910 else
    if i=29 then 1399200765565056171 else 1399200765565056171
  have tab : (∀ p ∈ u, c p ≤ d ∧ (∀ j : Fin (104-2),
        c p*(((j.val+2)*(p-1)-1)*p^(j.val+2)+1)^150 ≤
          a*(j.val+2)*((p-1)^2*((j.val+2)*p^(j.val+1)))^150) ∧
        c p*p^150 ≤ a*104*(p-1)^150) ∧
      (∀ j : Fin (104-2), d*((j.val+2)*31-1)^150 ≤ a*(j.val+2)*((j.val+2)*(31-1))^150) ∧
      d*31^150 ≤ a*104*(31-1)^150 := by
    decide +kernel
  have ratio : 1*d^u.card*a^s.card ≤ 1*d^s.card*a^u.card := by
    rw [cnt,show u.card=8 by decide +kernel]
  have use_row {b L : ℕ} (bp : 0 < b) (init : b^3 ≤ (∏ i ∈ s,(e i+1))^2)
      (test : L*a^u.card*b^150 ≤ (∏ i ∈ u,c i)*(2*b-1)^150) :=
    estimate_from_table (u:=u) (l:=31) (H:=104) c (by decide : 0 < d) (by decide) (by decide)
      (by decide : 0 < a) bp pr eq (by decide +kernel) (by decide +kernel) tab init ratio test

  have got := use_row (b:=60000) (L:=487300000) (by decide)
    ((by decide : 60000^3 ≤ 31590000^2).trans (Nat.pow_le_pow_left low 2)) (by decide +kernel)
  simpa only [one_mul] using got

lemma space {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : e+2 ≤ p*p^e := by
  induction e with
  | zero => simpa
  | succ e ih =>
    rw [pow_succ,← mul_assoc]
    exact (by omega : e+1+2 ≤ (e+2)*2).trans (Nat.mul_le_mul ih hp)

lemma relation {A B C p h X M G : ℕ}
    (l : (p-1)*M+G=p*(h*X)) (dp : 0 < p-1) :
    B*M+C*G=A*(h*X) ↔
      (p*B)*(h*X)+(p-1)*C*G=(p-1)*A*(h*X)+B*G := by
  constructor
  · intro eq
    linarith only [congrArg (fun q : ℕ => (p-1)*q) eq,congrArg (fun q : ℕ => B*q) l]
  intro eq
  apply Nat.eq_of_mul_eq_mul_left dp
  linarith only [eq,congrArg (fun q : ℕ => B*q) l]

lemma two_distances {A B C p h X G : ℕ}
    (ne : B ≠ (p-1)*C)
    (eq : (p*B)*(h*X)+(p-1)*C*G=(p-1)*A*(h*X)+B*G) :
    0 < Nat.dist B ((p-1)*C) ∧
    Nat.dist (p*B) ((p-1)*A)*(h*X)=Nat.dist B ((p-1)*C)*G := by
  rw [← Nat.dist_mul_right,← Nat.dist_mul_right]
  unfold Nat.dist
  omega

lemma divide_exact {p h X G L R : ℕ} (dp : 0 < p-1) (hp : 0 < h)
    (xp : 0 < X) (gp : 0 < G) (rp : 0 < R)
    (space₀ : h+1 ≤ p*X) (geo : (p-1)*G+1=p*X) (cut : L*(h*X)=R*G) :
    0 < L ∧ h=(p*R-1)/((p-1)*L) ∧ R=X*(p*R-((p-1)*L)*h) := by
  have lp : 0 < L := Nat.pos_of_mul_pos_right (cut.symm ▸ (Nat.mul_pos rp gp) : 0 < L*(h*X))
  let D := (p-1)*L
  have cp : 0 < D := Nat.mul_pos dp lp
  have line : D*h*X+R=p*R*X := by
    unfold D
    linarith only [congrArg (fun z : ℕ => (p-1)*z) cut,
      congrArg (fun z : ℕ => R*z) geo]
  have lt : D*h < p*R := lt_of_mul_lt_mul_right (by omega : D*h*X < p*R*X) (Nat.zero_le _)
  have pay : R ≤ D*X := by
    apply Nat.le_of_mul_le_mul_left _ hp
    unfold D
    linarith only [congrArg (fun z : ℕ => (p-1)*z) cut,
      Nat.mul_le_mul_left R (show h ≤ (p-1)*G by omega)]
  have up : p*R ≤ (h+1)*D := by
    apply Nat.le_of_mul_le_mul_right _ xp
    linarith only [line,pay]
  change 0 < L ∧ h=(p*R-1)/D ∧ R=X*(p*R-D*h)
  refine ⟨lp,le_antisymm ((Nat.le_div_iff_mul_le cp).mpr ?_)
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul cp).mpr ?_)),?_⟩
  · rw [mul_comm];omega
  · change p*R-1 < (h+1)*D
    omega
  · linarith only [line,congrArg (fun z : ℕ => X*z) (Nat.sub_add_cancel lt.le)]

lemma support_of_residual {p B C : ℕ} (hp : 0 < p) (dv : p ∣ Nat.dist B ((p-1)*C)) :
    p ∣ B+C := by
  have move : (p-1)*C+C=p*C := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hp]
  rcases le_total ((p-1)*C) B with h|h
  · rw [Nat.dist_eq_sub_of_le_right h] at dv
    have le : B+C=(B-(p-1)*C)+p*C := by omega
    rw [le]
    exact dvd_add dv (dvd_mul_right _ _)
  rw [Nat.dist_eq_sub_of_le h] at dv
  have le : ((p-1)*C-B)+(B+C)=p*C := by omega
  apply (Nat.dvd_add_iff_right dv).mpr
  rw [le]
  exact dvd_mul_right _ _

/- Eliminate the height as soon as the last prime is known.
   No logarithmic approximation, even for an integral quotient. -/
lemma exact_height {A B C p e : ℕ} (hp : 5 ≤ p) (he : 0 < e)
    (ne : B ≠ (p-1)*C)
    (eq : B*(∑ j ∈ range (e+1),p^j*(j+1))+C*(∑ j ∈ range (e+1),p^j) = A*((e+1)*p^e)) :
    let R := Nat.dist B ((p-1)*C)
    let L := Nat.dist (p*B) ((p-1)*A)
    p ∣ B+C ∧ 0 < L ∧ e+1=(p*R-1)/((p-1)*L) ∧ R=p^e*(p*R-((p-1)*L)*(e+1)) ∧ p^e ≤ R := by
  let R := Nat.dist B ((p-1)*C)
  let L := Nat.dist (p*B) ((p-1)*A)
  let G := ∑ j ∈ range (e+1),p^j
  have po : 0 < p := by omega
  have dp : 0 < p-1 := by omega
  have pp : 2 ≤ p := by omega
  have px : 0 < p^e := pow_pos po _
  have g : 0 < G := sum_pos_first _ (Nat.succ_pos _) (by simp)
  have f := local_facts.1 pp e
  have h := (relation f.2 dp).mp eq
  obtain ⟨r,cut⟩ := two_distances ne h
  obtain ⟨l,u,v⟩ := divide_exact dp (Nat.succ_pos e) px g r (space pp e) f.1 cut
  have dv : p^e ∣ R := ⟨_,v⟩
  have dv' := dvd_trans (dvd_pow_self p he.ne') dv
  exact ⟨support_of_residual po dv',l,u,v,Nat.le_of_dvd r dv⟩

lemma slope_sign {A B C p X G : ℕ} (dp : 0 < p-1) (g : 0 < G) (strict : G < X)
    (ne : B ≠ (p-1)*C)
    (eq : (p*B)*X+(p-1)*C*G=(p-1)*A*X+B*G) :
    ((p-1)*C < B ∧ B+C < A ∧ (p-1)*A < p*B) ∨
    (B < (p-1)*C ∧ A < B+C ∧ p*B < (p-1)*A) := by
  have line : (p-1)*(B+C)*X + B*X + (p-1)*C*G =
      (p-1)*A*X + B*G + (p-1)*C*X := by
    linarith only [eq,congrArg (fun z : ℕ => z*B*X) (Nat.sub_add_cancel (show 1 ≤ p by omega))]
  rcases ne.lt_or_gt with top|bot
  · right
    refine ⟨top,?_,?_⟩
    · by_contra! h
      linarith only [line,Nat.mul_le_mul_right X (Nat.mul_le_mul_left (p-1) h),
        Nat.mul_lt_mul_of_pos_right top (Nat.sub_pos_of_lt strict),
        congrArg (fun t : ℕ => B*t) (Nat.sub_add_cancel strict.le),
        congrArg (fun t : ℕ => (p-1)*C*t) (Nat.sub_add_cancel strict.le)]
    by_contra! h
    linarith only [eq,Nat.mul_lt_mul_of_pos_right top g,Nat.mul_le_mul_right X h]
  left
  refine ⟨bot,?_,?_⟩
  · by_contra! h
    linarith only [line,Nat.mul_le_mul_right X (Nat.mul_le_mul_left (p-1) h),
      Nat.mul_lt_mul_of_pos_right bot (Nat.sub_pos_of_lt strict),
      congrArg (fun t : ℕ => B*t) (Nat.sub_add_cancel strict.le),
      congrArg (fun t : ℕ => (p-1)*C*t) (Nat.sub_add_cancel strict.le)]
  by_contra! h
  linarith only [eq,Nat.mul_lt_mul_of_pos_right bot g,Nat.mul_le_mul_right X h]

/- Once the product without the last prime has crossed the threshold,
   the last prime is larger than twice the product of Z/G. Keep the
   local factors (p-1)/p when converting a divisor count to that ratio. -/
lemma support_ratio {s u : Finset ℕ} {e : ℕ → ℕ} {l d a : ℕ}
    (dp : 0 < d) (ll : 1 ≤ l) (lt : d ≤ a) (edge : d*l ≤ a*(l-1))
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (cover : ∀ i : Fin l, Nat.Prime i.val → 5 ≤ i.val → i.val ∈ u)
    (cap : ∀ i ∈ u, a*(i-1)/i ≤ d) :
    (∏ i ∈ u,a*(i-1)/i)*d^s.card*
      ((∏ i ∈ s,(e i+1))*(∏ i ∈ s,∑ j ∈ range (e i+1),i^j)) ≤
      d^u.card*a^s.card*(∏ i ∈ s,(e i+1)*i^e i) := by
  let c (i : ℕ) := if i ∈ u then a*(i-1)/i else d
  let g (i : ℕ) := ∑ j ∈ range (e i+1),i^j
  let z (i : ℕ) := (e i+1)*i^e i
  have cap' (i : ℕ) (u0 : i ∈ u) : c i ≤ d := by rw [show c i=_ from if_pos u0];exact cap i u0
  have r := capped_product (s:=s) c dp cap' (fun _ _ nh => if_neg nh)
  rw [show (∏ i ∈ u,c i)=(∏ i ∈ u,a*(i-1)/i) from prod_congr rfl fun _ ih => if_pos ih] at r
  have item (i : ℕ) (ih : i ∈ s) : c i*((e i+1)*g i) ≤ a*z i := by
    obtain ⟨p,h,_⟩ := pr i ih
    have unit : c i*i ≤ a*(i-1) := by
      unfold c
      split_ifs with m
      · exact Nat.div_mul_le_self _ _
      have le : l ≤ i := le_of_not_gt fun w => m (cover ⟨i,w⟩ p h)
      have il := Nat.sub_add_cancel (by omega : 1 ≤ i)
      linarith only [edge,Nat.mul_le_mul_right (i-l) lt,
        congrArg (fun w : ℕ => d*w) (Nat.sub_add_cancel le),
        congrArg (fun w : ℕ => a*w) (Nat.sub_add_cancel le),
        congrArg (fun w : ℕ => a*w) (Nat.sub_add_cancel ll),
        congrArg (fun w : ℕ => a*w) il]
    have geo : (i-1)*g i+1=i*i^e i := (local_facts.1 p.two_le (e i)).1
    apply Nat.le_of_mul_le_mul_left _ p.pos
    unfold z
    linarith only [Nat.mul_le_mul_right ((e i+1)*g i) unit,
      congrArg (fun w : ℕ => a*(e i+1)*w) geo,Nat.zero_le (a*(e i+1))]
  have v := prod_le_prod (fun _ _ => Nat.zero_le _) item
  simp only [prod_mul_distrib,prod_const] at v
  apply (Nat.mul_le_mul_right _ r).trans
  rw [mul_right_comm _ (d^u.card),mul_comm _ (d^u.card),mul_assoc]
  exact Nat.mul_le_mul_left _ v

lemma threshold_test {m k a d c T G Z x y L N : ℕ}
    (dp : 0 < d) (ap : 0 < a) (yp : 0 < y)
    (floor : x*L ≤ y*T)
    (price : c*d^k*(T*G) ≤ d^m*a^k*Z)
    (enough : N*d^m*a^k*y ≤ 2*c*d^k*x*L) :
    N*G ≤ 2*Z := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<d^m*a^k*y by positivity)
  linarith only [Nat.mul_le_mul_right G enough,
    Nat.mul_le_mul_left (2*c*d^k*G) floor,
    Nat.mul_le_mul_left (2*y) price]

set_option maxHeartbeats 7800000 in
set_option maxRecDepth 3200 in
lemma necessary_sizes {s : Finset ℕ} {e : ℕ → ℕ} (cnt : 8 ≤ s.card)
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (eq : (∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)) + (∏ i ∈ s,∑ j ∈ range (e i+1),i^j) ≥
      2*(∏ i ∈ s,(e i+1)*i^e i)) :
  let costs (k t : ℕ) := 31590000 ≤ t ∧
    (k=8 → 487300000 ≤ t) ∧ (k=9 → 98800000 ≤ t) ∧
    (k=10 → 53400000 ≤ t) ∧ (k=11 → 39100000 ≤ t) ∧
    (k=12 → 33100000 ≤ t) ∧ (k=14 → 34100000 ≤ t) ∧
    (15 ≤ k → 5^(k-15)*40600000 ≤ 4^(k-15)*t)
  let gate (k : ℕ) := if k=8 then 461800000 else if k=9 then 90610000 else
    if k=10 then 47650000 else if k=11 then 34038000 else if k=12 then 28145000 else
    if k=13 then 26289000 else if k=14 then 27843000 else 32588000
  costs s.card (∏ i ∈ s,(e i+1)) ∧
    gate s.card * (∏ i ∈ s,∑ j ∈ range (e i+1),i^j) ≤ 2*(∏ i ∈ s,(e i+1)*i^e i) := by
  let costs (k t : ℕ) := 31590000 ≤ t ∧
    (k=8 → 487300000 ≤ t) ∧ (k=9 → 98800000 ≤ t) ∧
    (k=10 → 53400000 ≤ t) ∧ (k=11 → 39100000 ≤ t) ∧
    (k=12 → 33100000 ≤ t) ∧ (k=14 → 34100000 ≤ t) ∧
    (15 ≤ k → 5^(k-15)*40600000 ≤ 4^(k-15)*t)
  let gate (k : ℕ) := if k=8 then 461800000 else if k=9 then 90610000 else
    if k=10 then 47650000 else if k=11 then 34038000 else if k=12 then 28145000 else
    if k=13 then 26289000 else if k=14 then 27843000 else 32588000
  let T := ∏ i ∈ s,(e i+1)
  have bc : costs s.card T := by
    have l := budget_13 cnt pr eq
    exact ⟨l,fun h => budget_8 h pr eq l,fun h => budget_9 h pr eq l,
      fun h => budget_10 h pr eq l,fun h => budget_11 h pr eq l,
      fun h => budget_12 h pr eq l,fun h => budget_14 h pr eq l,fun h => budget_15 h pr eq l⟩
  refine ⟨bc,?_⟩
  change gate s.card * (∏ i ∈ s,∑ j ∈ range (e i+1),i^j) ≤ 2*(∏ i ∈ s,(e i+1)*i^e i)
  let a := (1000000000:ℕ)
  have split : s.card=8 ∨ s.card=9 ∨ s.card=10 ∨ s.card=11 ∨ s.card=12 ∨
      s.card=13 ∨ s.card=14 ∨ 15 ≤ s.card := by omega
  rcases split with h|h|h|h|h|h|h|h
  · let u := ({5,7,11,13,17,19,23,29} : Finset ℕ)
    let d := (967741935 : ℕ)
    have z := support_ratio (u:=u) (l:=31) (d:=d) (a:=a) (by decide)
      (by decide) (by decide) (by decide) pr (by decide +kernel) (by decide +kernel)
    have h : s.card=8 := by omega
    have low : 1*487300000 ≤ 1*T := by simpa only [one_mul] using bc.2.1 h
    rw [show gate s.card=461800000 by rw [h];decide]
    apply threshold_test (by decide : 0 < d) (by decide : 0 < a) (by decide) low z
    rw [h];decide +kernel
  · let u := ({5,7,11,13,17,19,23,29,31} : Finset ℕ)
    let d := (972972972 : ℕ)
    have z := support_ratio (u:=u) (l:=37) (d:=d) (a:=a) (by decide)
      (by decide) (by decide) (by decide) pr (by decide +kernel) (by decide +kernel)
    have h : s.card=9 := by omega
    have low : 1*98800000 ≤ 1*T := by simpa only [one_mul] using bc.2.2.1 h
    rw [show gate s.card=90610000 by rw [h];decide]
    apply threshold_test (by decide : 0 < d) (by decide : 0 < a) (by decide) low z
    rw [h];decide +kernel
  · let u := ({5,7,11,13,17,19,23,29,31,37} : Finset ℕ)
    let d := (975609756 : ℕ)
    have z := support_ratio (u:=u) (l:=41) (d:=d) (a:=a) (by decide)
      (by decide) (by decide) (by decide) pr (by decide +kernel) (by decide +kernel)
    have h : s.card=10 := by omega
    have low : 1*53400000 ≤ 1*T := by simpa only [one_mul] using bc.2.2.2.1 h
    rw [show gate s.card=47650000 by rw [h];decide]
    apply threshold_test (by decide : 0 < d) (by decide : 0 < a) (by decide) low z
    rw [h];decide +kernel
  · let u := ({5,7,11,13,17,19,23,29,31,37,41} : Finset ℕ)
    let d := (976744186 : ℕ)
    have z := support_ratio (u:=u) (l:=43) (d:=d) (a:=a) (by decide)
      (by decide) (by decide) (by decide) pr (by decide +kernel) (by decide +kernel)
    have h : s.card=11 := by omega
    have low : 1*39100000 ≤ 1*T := by simpa only [one_mul] using bc.2.2.2.2.1 h
    rw [show gate s.card=34038000 by rw [h];decide]
    apply threshold_test (by decide : 0 < d) (by decide : 0 < a) (by decide) low z
    rw [h];decide +kernel
  · let u := ({5,7,11,13,17,19,23,29,31,37,41,43} : Finset ℕ)
    let d := (978723404 : ℕ)
    have z := support_ratio (u:=u) (l:=47) (d:=d) (a:=a) (by decide)
      (by decide) (by decide) (by decide) pr (by decide +kernel) (by decide +kernel)
    have h : s.card=12 := by omega
    have low : 1*33100000 ≤ 1*T := by simpa only [one_mul] using bc.2.2.2.2.2.1 h
    rw [show gate s.card=28145000 by rw [h];decide]
    apply threshold_test (by decide : 0 < d) (by decide : 0 < a) (by decide) low z
    rw [h];decide +kernel
  · let u := ({5,7,11,13,17,19,23,29,31,37,41,43,47} : Finset ℕ)
    let d := (981132075 : ℕ)
    have z := support_ratio (u:=u) (l:=53) (d:=d) (a:=a) (by decide)
      (by decide) (by decide) (by decide) pr (by decide +kernel) (by decide +kernel)
    have h : s.card=13 := by omega
    have low : 1*31590000 ≤ 1*T := by simpa only [one_mul] using bc.1
    rw [show gate s.card=26289000 by rw [h];decide]
    apply threshold_test (by decide : 0 < d) (by decide : 0 < a) (by decide) low z
    rw [h];decide +kernel
  · let u := ({5,7,11,13,17,19,23,29,31,37,41,43,47,53} : Finset ℕ)
    let d := (983050847 : ℕ)
    have z := support_ratio (u:=u) (l:=59) (d:=d) (a:=a) (by decide)
      (by decide) (by decide) (by decide) pr (by decide +kernel) (by decide +kernel)
    have h : s.card=14 := by omega
    have low : 1*34100000 ≤ 1*T := by simpa only [one_mul] using bc.2.2.2.2.2.2.1 h
    rw [show gate s.card=27843000 by rw [h];decide]
    apply threshold_test (by decide : 0 < d) (by decide : 0 < a) (by decide) low z
    rw [h];decide +kernel
  · let u := ({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59} : Finset ℕ)
    let d := (983606557 : ℕ)
    have z := support_ratio (u:=u) (l:=61) (d:=d) (a:=a) (by decide)
      (by decide) (by decide) (by decide) pr (by decide +kernel) (by decide +kernel)
    have h : 15 ≤ s.card := by omega
    have low : 5^(s.card-15)*40600000 ≤ 4^(s.card-15)*T := bc.2.2.2.2.2.2.2 h
    rw [show gate s.card=32588000 by unfold gate;split_ifs <;> omega]
    apply threshold_test (by decide : 0 < d) (by decide : 0 < a) (by positivity : 0 < 4^(s.card-15)) low z
    have t : 32588000*d^u.card*a^15 ≤
        2*(∏ i ∈ u,a*(i-1)/i)*d^15*40600000 := by decide +kernel
    have b : (4*a)^(s.card-15) ≤ (5*d)^(s.card-15) :=
      Nat.pow_le_pow_left (by decide) _
    have c := Nat.mul_le_mul t b
    rw [mul_pow,mul_pow] at c
    rw [show a^s.card=a^15*a^(s.card-15) by rw [← pow_add,Nat.add_sub_of_le h],
        show d^s.card=d^15*d^(s.card-15) by rw [← pow_add,Nat.add_sub_of_le h]]
    linarith only [c]

/- The top two coefficients recover the prime for each fixed exponent.
   From https://github.com/lefttosolve2/open-math-agents/pull/405142 . -/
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

/- Put F=floor(C/(A-B)). In the branch where A-B < C the
   rounded prime decreases with the exponent, so one further
   division (at F+1) bounds every prime except the first candidate. -/
lemma remaining_primes {B C T u q e F : ℕ} (qp : 0 < q)
    (up : 0 < u) (small : u < C) (bt : B ≤ T*C)
    (floor : F=C/u) (late : F < e)
    (form : q=(e*B+C-1)/((e+1)*u-C)+1) :
    let U := ((F+1)*B+C-1)/((F+2)*u-C)+1
    q ≤ U ∧ U ≤ ((F+1)*T+1)*(F+1) := by
  let g := F+1
  let D := (g+1)*u-C
  let S := g*B+C
  have gp : 0 < g := Nat.succ_pos _
  have lt : C < g*u := (Nat.div_lt_iff_lt_mul up).mp (by unfold g;omega)
  have cut : D+C=(g+1)*u := Nat.sub_add_cancel (by rw [Nat.succ_mul];omega)
  have lo : u < D := by rw [Nat.succ_mul] at cut;omega
  have hi : D ≤ g*u := by rw [Nat.succ_mul] at cut;omega
  have gd : 0 < D := by omega
  have sp : 0 < S := by unfold S;omega
  have c : C ≤ g*D := lt.le.trans (Nat.mul_le_mul_left _ lo.le)
  have b : B*D ≤ S*u := (Nat.mul_le_mul_left _ hi).trans (by
    unfold S;linarith only [Nat.zero_le (C*u)])
  have h : q-1 ≤ (S-1)/D := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show g ≤ e from late)
    have de : (e+1)*u-C = D+j*u := by
      rw [hj];exact Nat.sub_eq_of_eq_add (by linarith only [cut])
    have se : e*B+C=S+j*B := by rw [hj];unfold S;ring
    rw [de,se] at form
    have vp : 0 < D+j*u := by omega
    have v : (q-1)*(D+j*u) ≤ S+j*B-1 :=
      (Nat.le_div_iff_mul_le vp).mp (by omega)
    apply (Nat.le_div_iff_mul_le gd).mpr
    have h : (q-1)*D < S := by
      apply lt_of_mul_lt_mul_right _ vp.le
      linarith only [Nat.mul_lt_mul_of_pos_right (show (q-1)*(D+j*u) < S+j*B by omega) gd,
        Nat.mul_le_mul_left j b]
    omega
  change q ≤ (S-1)/D+1 ∧ (S-1)/D+1 ≤ (g*T+1)*g
  refine ⟨by omega,?_⟩
  have z : S ≤ (g*T+1)*g*D := by
    unfold S
    linarith only [Nat.mul_le_mul_left g bt,Nat.mul_le_mul_left (g*T+1) c]
  exact (Nat.div_lt_iff_lt_mul gd).mpr (show S-1 < (g*T+1)*g*D by omega)

lemma full_moment {s : Finset ℕ} {e : ℕ → ℕ} :
    let B := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)
    let C := ∏ i ∈ s,∑ j ∈ range (e i+1),i^j
    let T := ∏ i ∈ s,(e i+1)
    0 < B ∧ 0 < C ∧ B ≤ T*C := by
  refine ⟨prod_pos fun i _ => sum_pos_first _ (Nat.succ_pos _) (by simp),
    prod_pos fun i _ => sum_pos_first _ (Nat.succ_pos _) (by simp),?_⟩
  rw [← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  rw [mul_comm (i^j)]
  exact Nat.mul_le_mul_right _ (mem_range.mp hj)

set_option maxHeartbeats 1300000 in
lemma sign_alternatives {q e A B C T : ℕ} (hp : q.Prime) (hq : 5 ≤ q) (he : 0 < e)
    (bp : 0 < B) (cp : 0 < C) (bt : B ≤ T*C)
    (ne : B ≠ (q-1)*C)
    (eq : B*(∑ j ∈ range (e+1),q^j*(j+1))+C*(∑ j ∈ range (e+1),q^j) = A*((e+1)*q^e)) :
    let R := Nat.dist B ((q-1)*C)
    let L := Nat.dist (q*B) ((q-1)*A)
    let u := A-B
    let F := C/u
    let D (x : ℕ) := (x+1)*u-C
    let Q (x : ℕ) := (x*B+C-1)/D x+1
    0 < u ∧ 0 < D e ∧ q=Q e ∧ q ∈ (B+C).primeFactors ∧
    0 < L ∧ e=(q*R-1)/((q-1)*L)-1 ∧ q^e ≤ R ∧
    R=q^e*(q*R-((q-1)*L)*(e+1)) ∧
    ((C < u ∧ (q-1)*C < B ∧ (q-1)*A < q*B ∧ q ≤ T ∧ q^e < B) ∨
    (u < C ∧ B < (q-1)*C ∧ q*B < (q-1)*A ∧ A < q*C ∧ q^(e-1)<C ∧
      0 < F ∧ (e=F ∨ (F < e ∧ q ≤ Q (F+1) ∧ Q (F+1) ≤ ((F+1)*T+1)*(F+1))))) := by
  let R := Nat.dist B ((q-1)*C)
  let L := Nat.dist (q*B) ((q-1)*A)
  let u := A-B
  let F := C/u
  let D (x : ℕ) := (x+1)*u-C
  let Q (x : ℕ) := (x*B+C-1)/D x+1
  have qp := hp.pos
  have dp : 0 < q-1 := by omega
  have eq' : A*(q^e*(e+1)) =
      B*(∑ j ∈ range (e+1),q^j*(j+1)) + C*(∑ j ∈ range (e+1),q^j) := by
    rw [eq,mul_comm (q^e)]
  obtain ⟨de,qe⟩ := force_last hp.one_lt bp he eq'
  have dc : (e+1)*A-((e+1)*B+C)=D e := by
    unfold D u
    rw [Nat.mul_sub,Nat.sub_sub]
  rw [dc] at de qe
  have up : 0 < u := by
    unfold D at de
    by_contra! h
    rw [show u=0 by omega,mul_zero,Nat.zero_sub] at de
    exact (Nat.lt_irrefl _) de
  obtain ⟨dv,lp,hh,rr,lim⟩ := exact_height hq he ne eq
  have mem := Nat.mem_primeFactors.mpr ⟨hp,dv,by omega⟩
  refine ⟨up,de,qe,mem,lp,by rw [← hh,Nat.add_sub_cancel],lim,rr,?_⟩
  let G := ∑ j ∈ range (e+1),q^j
  have gp : 0 < G := sum_pos_first _ (Nat.succ_pos _) (by simp)
  have f := local_facts.1 hp.two_le e
  have g : (q-1)*G+1=q*q^e := f.1
  have strict : G < (e+1)*q^e := by
    apply lt_of_mul_lt_mul_left _ dp.le
    have le : q ≤ (q-1)*(e+1) := by
      have l := Nat.mul_le_mul_left (q-1) (show 2 ≤ e+1 by omega)
      omega
    rw [← mul_assoc]
    exact lt_of_lt_of_le (by omega : (q-1)*G<q*q^e) (Nat.mul_le_mul_right _ le)
  rcases slope_sign dp gp strict ne ((relation f.2 dp).mp eq) with ⟨l,c,z⟩|⟨l,c,z⟩
  · have t : q-1 < T := Nat.lt_of_mul_lt_mul_right (l.trans_le bt)
    rw [Nat.dist_eq_sub_of_le_right l.le] at lim
    have prod := Nat.mul_pos dp cp
    left
    exact ⟨by omega,l,z,by omega,by omega⟩
  have low : u < C := by omega
  have qr : A < q*C := by
    have y := Nat.sub_add_cancel (by omega : 1 ≤ q)
    linarith only [z,Nat.mul_lt_mul_of_pos_left c qp,congrArg (fun x : ℕ => x*A) y]
  have power : q^(e-1) < C := by
    apply lt_of_mul_lt_mul_left _ qp.le
    rw [← pow_succ',Nat.sub_add_cancel he]
    rw [Nat.dist_eq_sub_of_le l.le] at lim
    have z := Nat.mul_lt_mul_of_pos_right (show q-1 < q by omega) cp
    omega
  have fl : 0 < F := (Nat.le_div_iff_mul_le up).mpr (by change 1*u ≤ C;rw [one_mul];exact low.le)
  have fh : F ≤ e := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul up).mpr (Nat.lt_of_sub_pos de))
  right
  refine ⟨low,l,z,qr,power,fl,?_⟩
  rcases fh.eq_or_lt with h|h
  · exact Or.inl h.symm
  exact Or.inr ⟨h,remaining_primes qp up low bt rfl h qe⟩

lemma overshoot_support {s : Finset ℕ} {e : ℕ → ℕ} (cnt : 8 ≤ s.card)
    (pr : ∀ i ∈ s, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i)
    (eq : (∏ i ∈ s,∑ j ∈ range (e i+1),i^j*(j+1)) + (∏ i ∈ s,∑ j ∈ range (e i+1),i^j) ≥
      2*(∏ i ∈ s,(e i+1)*i^e i)) :
  (2*(∏ i ∈ s, (i-1)) < (∏ i ∈ s, i)) ∧
  (∃ t ⊆ s, t.card=7 ∧ ∀ i ∈ t, 42265*i < 1658880*(s.card-6)) ∧
  (s.card=8 → ∀ r ∈ s, (∀ i ∈ s, i ≤ r) →
    (∃ d t u v : ℕ, s.erase r = {5,7,11,d,t,u,v} ∧ 11 < d ∧ d < t ∧ t < u ∧ u < v ∧ v < r ∧
      ((d=13 ∧ t=17 ∧ u=19 ∧ v ≤ 73) ∨
      (d=13 ∧ t=17 ∧ u=23 ∧ v ≤ 53) ∨
      (d=13 ∧ t=17 ∧ u=29 ∧ v ≤ 43) ∨
      (d=13 ∧ t=17 ∧ u=31 ∧ v ≤ 41) ∨
      (d=13 ∧ t=19 ∧ u=23 ∧ v ≤ 43) ∨
      (d=13 ∧ t=19 ∧ u=29 ∧ v ≤ 37) ∨
      (d=17 ∧ t=19 ∧ u=23 ∧ v ≤ 29))) ∧
    (∏ i ∈ s.erase r, (i-1)) ≤ 59719680 ∧
    (∀ i ∈ s.erase r, i ≤ 73) ∧
    (3010 ≤ r → ∃ q ∈ ({23,29,31,37} : Finset ℕ), s.erase r = {5,7,11,13,17,19,q})) := by
  have pair (i : ℕ) (u : i ∈ s) := And.intro (pr i u).1 (pr i u).2.1
  have phi := (scales.2.2.2.2.2.2.2.2.1 (s:=s) (e:=e) (by omega)
    (fun i z => (pr i z).1.two_le) (fun i z => (pr i z).2.2) eq).1
  exact ⟨phi,seven_small (by omega) pair phi,fun n _ m hi => support_eight n pair phi m hi⟩

/- The larger prefix gap, with last exponent one. -/
def H1 : Prop :=
  let costs (k t : ℕ) := 31590000 ≤ t ∧
    (k=8 → 487300000 ≤ t) ∧ (k=9 → 98800000 ≤ t) ∧
    (k=10 → 53400000 ≤ t) ∧ (k=11 → 39100000 ≤ t) ∧
    (k=12 → 33100000 ≤ t) ∧ (k=14 → 34100000 ≤ t) ∧
    (15 ≤ k → 5^(k-15)*40600000 ≤ 4^(k-15)*t)
  let box (s : Finset ℕ) (e : ℕ → ℕ) :=
    let k := s.card
    let t := ∏ i ∈ s,(e i+1)
    let n := ∏ i ∈ s,i^e i
    let G := 2^k*3^(k-7)
    let d := (k+15)*G*2
    let U := 2*(Nat.log 3 (3*d)+1)*d
    let L := (1658880*(k-6)-1)/42265
    let u := ∑ i ∈ s,padicValNat 2 (e i+1+1)
    let v := ∑ i ∈ s,if (e i+1)%2=0 then padicValNat 2 (i+1)-1 else 0
    costs k t ∧ (2^k ∣ ∏ i ∈ s,(e i+1+1)) ∧
    ((v=0 ∧ u=k) ∨ (v=1 ∧ k+2 ≤ u) ∨ (2 ≤ v ∧ u=k+1)) ∧
    (k=9 → Nat.log 2 n < 1400832) ∧ n ≤ (3*k*U^k*L^14)^G ∧ t ≤ U^k ∧
    ∃ b ⊆ s,b.card=7 ∧ (∀ i ∈ b,42265*i < 1658880*(k-6)) ∧ n ≤ (3*k*t*(∏ i ∈ b,i)^2)^G
  ∀ (m : Finset ℕ) (e : ℕ → ℕ), 8 ≤ m.card →
  (∀ i ∈ m, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) →
  let A := 2*(∏ i ∈ m,(e i+1)*i^e i)
  let B := ∏ i ∈ m,∑ j ∈ range (e i+1),i^j*(j+1)
  let C := ∏ i ∈ m,∑ j ∈ range (e i+1),i^j
  let T := ∏ i ∈ m,(e i+1)
  let u := A-B
  let D (x : ℕ) := (x+1)*u-C
  let Q (x : ℕ) := (x*B+C-1)/D x+1
  C < u →
  let q := Q 1
  0 < D 1 → q ∈ (B+C).primeFactors → 5 ≤ q → (∀ i ∈ m,i < q) →
  (q-1)*C < B → (q-1)*A < q*B → q ≤ T → q < B →
  box (insert q m) (Function.update e q 1) →
  q*D 1 ≠ B+C

/- The larger gap, with a higher last exponent. -/
def H2 : Prop :=
  let costs (k t : ℕ) := 31590000 ≤ t ∧
    (k=8 → 487300000 ≤ t) ∧ (k=9 → 98800000 ≤ t) ∧
    (k=10 → 53400000 ≤ t) ∧ (k=11 → 39100000 ≤ t) ∧
    (k=12 → 33100000 ≤ t) ∧ (k=14 → 34100000 ≤ t) ∧
    (15 ≤ k → 5^(k-15)*40600000 ≤ 4^(k-15)*t)
  let box (s : Finset ℕ) (e : ℕ → ℕ) :=
    let k := s.card
    let t := ∏ i ∈ s,(e i+1)
    let n := ∏ i ∈ s,i^e i
    let G := 2^k*3^(k-7)
    let d := (k+15)*G*2
    let U := 2*(Nat.log 3 (3*d)+1)*d
    let L := (1658880*(k-6)-1)/42265
    let u := ∑ i ∈ s,padicValNat 2 (e i+1+1)
    let v := ∑ i ∈ s,if (e i+1)%2=0 then padicValNat 2 (i+1)-1 else 0
    costs k t ∧ (2^k ∣ ∏ i ∈ s,(e i+1+1)) ∧
    ((v=0 ∧ u=k) ∨ (v=1 ∧ k+2 ≤ u) ∨ (2 ≤ v ∧ u=k+1)) ∧
    (k=9 → Nat.log 2 n < 1400832) ∧ n ≤ (3*k*U^k*L^14)^G ∧ t ≤ U^k ∧
    ∃ b ⊆ s,b.card=7 ∧ (∀ i ∈ b,42265*i < 1658880*(k-6)) ∧ n ≤ (3*k*t*(∏ i ∈ b,i)^2)^G
  ∀ (m : Finset ℕ) (e : ℕ → ℕ), 8 ≤ m.card →
  (∀ i ∈ m, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) →
  let A := 2*(∏ i ∈ m,(e i+1)*i^e i)
  let B := ∏ i ∈ m,∑ j ∈ range (e i+1),i^j*(j+1)
  let C := ∏ i ∈ m,∑ j ∈ range (e i+1),i^j
  let T := ∏ i ∈ m,(e i+1)
  let u := A-B
  let D (x : ℕ) := (x+1)*u-C
  let Q (x : ℕ) := (x*B+C-1)/D x+1
  let R (p : ℕ) := Nat.dist B ((p-1)*C)
  let L (p : ℕ) := Nat.dist (p*B) ((p-1)*A)
  let E (p : ℕ) := (p*R p-1)/((p-1)*L p)-1
  C < u →
  ∀ q ∈ (B+C).primeFactors, 5 ≤ q → (∀ i ∈ m,i < q) →
  (q-1)*C < B → (q-1)*A < q*B → q ≤ T → 0 < L q →
  let f := E q
  2 ≤ f → 0 < D f → q=Q f → q^f < B → q^f ≤ R q →
  box (insert q m) (Function.update e q f) →
  R q ≠ q^f*(q*R q-((q-1)*L q)*(f+1))

/- The smaller gap, first admissible exponent. -/
def H3 : Prop :=
  let costs (k t : ℕ) := 31590000 ≤ t ∧
    (k=8 → 487300000 ≤ t) ∧ (k=9 → 98800000 ≤ t) ∧
    (k=10 → 53400000 ≤ t) ∧ (k=11 → 39100000 ≤ t) ∧
    (k=12 → 33100000 ≤ t) ∧ (k=14 → 34100000 ≤ t) ∧
    (15 ≤ k → 5^(k-15)*40600000 ≤ 4^(k-15)*t)
  let box (s : Finset ℕ) (e : ℕ → ℕ) :=
    let k := s.card
    let t := ∏ i ∈ s,(e i+1)
    let n := ∏ i ∈ s,i^e i
    let G := 2^k*3^(k-7)
    let d := (k+15)*G*2
    let U := 2*(Nat.log 3 (3*d)+1)*d
    let L := (1658880*(k-6)-1)/42265
    let u := ∑ i ∈ s,padicValNat 2 (e i+1+1)
    let v := ∑ i ∈ s,if (e i+1)%2=0 then padicValNat 2 (i+1)-1 else 0
    costs k t ∧ (2^k ∣ ∏ i ∈ s,(e i+1+1)) ∧
    ((v=0 ∧ u=k) ∨ (v=1 ∧ k+2 ≤ u) ∨ (2 ≤ v ∧ u=k+1)) ∧
    (k=9 → Nat.log 2 n < 1400832) ∧ n ≤ (3*k*U^k*L^14)^G ∧ t ≤ U^k ∧
    ∃ b ⊆ s,b.card=7 ∧ (∀ i ∈ b,42265*i < 1658880*(k-6)) ∧ n ≤ (3*k*t*(∏ i ∈ b,i)^2)^G
  let gate (k : ℕ) := if k=8 then 461800000 else if k=9 then 90610000 else
    if k=10 then 47650000 else if k=11 then 34038000 else if k=12 then 28145000 else
    if k=13 then 26289000 else if k=14 then 27843000 else 32588000
  ∀ (m : Finset ℕ) (e : ℕ → ℕ), 8 ≤ m.card →
  (∀ i ∈ m, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) →
  let A := 2*(∏ i ∈ m,(e i+1)*i^e i)
  let B := ∏ i ∈ m,∑ j ∈ range (e i+1),i^j*(j+1)
  let C := ∏ i ∈ m,∑ j ∈ range (e i+1),i^j
  let T := ∏ i ∈ m,(e i+1)
  let u := A-B
  let F := C/u
  let D (x : ℕ) := (x+1)*u-C
  let Q (x : ℕ) := (x*B+C-1)/D x+1
  let R (p : ℕ) := Nat.dist B ((p-1)*C)
  let L (p : ℕ) := Nat.dist (p*B) ((p-1)*A)
  let E (p : ℕ) := (p*R p-1)/((p-1)*L p)-1
  0 < u → u < C → 2*(∏ i ∈ m,(i-1)) < (∏ i ∈ m,i) → costs m.card T → 0 < F →
  let q := Q F
  0 < D F → q ∈ (B+C).primeFactors → 5 ≤ q → (∀ i ∈ m,i < q) →
  B < (q-1)*C → q*B < (q-1)*A → gate m.card < q →
  0 < L q → F=E q → q^(F-1)<C → q^F ≤ R q →
  box (insert q m) (Function.update e q F) →
  R q ≠ q^F*(q*R q-((q-1)*L q)*(F+1))

/- The smaller gap, remaining prime divisors up to Q(F+1). -/
def H4 : Prop :=
  let costs (k t : ℕ) := 31590000 ≤ t ∧
    (k=8 → 487300000 ≤ t) ∧ (k=9 → 98800000 ≤ t) ∧
    (k=10 → 53400000 ≤ t) ∧ (k=11 → 39100000 ≤ t) ∧
    (k=12 → 33100000 ≤ t) ∧ (k=14 → 34100000 ≤ t) ∧
    (15 ≤ k → 5^(k-15)*40600000 ≤ 4^(k-15)*t)
  let box (s : Finset ℕ) (e : ℕ → ℕ) :=
    let k := s.card
    let t := ∏ i ∈ s,(e i+1)
    let n := ∏ i ∈ s,i^e i
    let G := 2^k*3^(k-7)
    let d := (k+15)*G*2
    let U := 2*(Nat.log 3 (3*d)+1)*d
    let L := (1658880*(k-6)-1)/42265
    let u := ∑ i ∈ s,padicValNat 2 (e i+1+1)
    let v := ∑ i ∈ s,if (e i+1)%2=0 then padicValNat 2 (i+1)-1 else 0
    costs k t ∧ (2^k ∣ ∏ i ∈ s,(e i+1+1)) ∧
    ((v=0 ∧ u=k) ∨ (v=1 ∧ k+2 ≤ u) ∨ (2 ≤ v ∧ u=k+1)) ∧
    (k=9 → Nat.log 2 n < 1400832) ∧ n ≤ (3*k*U^k*L^14)^G ∧ t ≤ U^k ∧
    ∃ b ⊆ s,b.card=7 ∧ (∀ i ∈ b,42265*i < 1658880*(k-6)) ∧ n ≤ (3*k*t*(∏ i ∈ b,i)^2)^G
  let gate (k : ℕ) := if k=8 then 461800000 else if k=9 then 90610000 else
    if k=10 then 47650000 else if k=11 then 34038000 else if k=12 then 28145000 else
    if k=13 then 26289000 else if k=14 then 27843000 else 32588000
  ∀ (m : Finset ℕ) (e : ℕ → ℕ), 8 ≤ m.card →
  (∀ i ∈ m, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) →
  let A := 2*(∏ i ∈ m,(e i+1)*i^e i)
  let B := ∏ i ∈ m,∑ j ∈ range (e i+1),i^j*(j+1)
  let C := ∏ i ∈ m,∑ j ∈ range (e i+1),i^j
  let T := ∏ i ∈ m,(e i+1)
  let u := A-B
  let F := C/u
  let D (x : ℕ) := (x+1)*u-C
  let Q (x : ℕ) := (x*B+C-1)/D x+1
  let R (p : ℕ) := Nat.dist B ((p-1)*C)
  let L (p : ℕ) := Nat.dist (p*B) ((p-1)*A)
  let E (p : ℕ) := (p*R p-1)/((p-1)*L p)-1
  0 < u → u < C → 2*(∏ i ∈ m,(i-1)) < (∏ i ∈ m,i) → costs m.card T → 0 < F →
  ∀ q ∈ (B+C).primeFactors, 5 ≤ q → (∀ i ∈ m,i < q) →
  B < (q-1)*C → q*B < (q-1)*A → gate m.card < q →
  q ≤ Q (F+1) → Q (F+1) ≤ ((F+1)*T+1)*(F+1) → 0 < L q →
  let f := E q
  F < f → 0 < D f → q=Q f → q^(f-1)<C → q^f ≤ R q →
  box (insert q m) (Function.update e q f) →
  R q ≠ q^f*(q*R q-((q-1)*L q)*(f+1))

lemma first_digit {A B C q : ℕ} (u : B < A)
    (dp : 0 < (1+1)*(A-B)-C)
    (eq : B*(∑ j ∈ range (1+1),q^j*(j+1))+C*(∑ j ∈ range (1+1),q^j) = A*((1+1)*q^1)) :
    q*((1+1)*(A-B)-C)=B+C := by
  simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,zero_add,one_mul] at eq
  have d := Nat.sub_add_cancel (Nat.lt_of_sub_pos dp).le
  linarith only [eq,congrArg (fun z : ℕ => q*z) d,congrArg (fun z : ℕ => q*z)
    (Nat.sub_add_cancel u.le)]

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4600 in
lemma dispatch (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : H4) :
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let costs (k t : ℕ) := 31590000 ≤ t ∧
    (k=8 → 487300000 ≤ t) ∧ (k=9 → 98800000 ≤ t) ∧
    (k=10 → 53400000 ≤ t) ∧ (k=11 → 39100000 ≤ t) ∧
    (k=12 → 33100000 ≤ t) ∧ (k=14 → 34100000 ≤ t) ∧
    (15 ≤ k → 5^(k-15)*40600000 ≤ 4^(k-15)*t)
  let box (s : Finset ℕ) (e : ℕ → ℕ) :=
    let k := s.card
    let t := ∏ i ∈ s,(e i+1)
    let n := ∏ i ∈ s,i^e i
    let G := 2^k*3^(k-7)
    let d := (k+15)*G*2
    let U := 2*(Nat.log 3 (3*d)+1)*d
    let L := (1658880*(k-6)-1)/42265
    let u := ∑ i ∈ s,padicValNat 2 (e i+1+1)
    let v := ∑ i ∈ s,if (e i+1)%2=0 then padicValNat 2 (i+1)-1 else 0
    costs k t ∧ (2^k ∣ ∏ i ∈ s,(e i+1+1)) ∧
    ((v=0 ∧ u=k) ∨ (v=1 ∧ k+2 ≤ u) ∨ (2 ≤ v ∧ u=k+1)) ∧
    (k=9 → Nat.log 2 n < 1400832) ∧ n ≤ (3*k*U^k*L^14)^G ∧ t ≤ U^k ∧
    ∃ b ⊆ s,b.card=7 ∧ (∀ i ∈ b,42265*i < 1658880*(k-6)) ∧ n ≤ (3*k*t*(∏ i ∈ b,i)^2)^G
  ∀ (m : Finset ℕ) (e : ℕ → ℕ), 8 ≤ m.card →
  (∀ i ∈ m, Nat.Prime i ∧ 5 ≤ i ∧ 0 < e i) →
  ∀ q f : ℕ, Nat.Prime q → 5 ≤ q → 0 < f → (∀ i ∈ m,i < q) →
  box (insert q m) (Function.update e q f) →
  let A := 2*(∏ i ∈ m, scale i (e i))
  let B := ∏ i ∈ m, moment i (e i+1)
  let C := ∏ i ∈ m, geom i (e i+1)
  B ≠ (q-1)*C →
  B*moment q (f+1)+C*geom q (f+1) ≠ A*scale q f := by
  intro moment geom scale costs box m e cnt pr q f qp hq fp top bx A B C ne eq
  let T := ∏ i ∈ m,(e i+1)
  let u := A-B
  let F := C/u
  let D (x : ℕ) := (x+1)*u-C
  let Q (x : ℕ) := (x*B+C-1)/D x+1
  let R (p : ℕ) := Nat.dist B ((p-1)*C)
  let L (p : ℕ) := Nat.dist (p*B) ((p-1)*A)
  let E (p : ℕ) := (p*R p-1)/((p-1)*L p)-1
  let gate (k : ℕ) := if k=8 then 461800000 else if k=9 then 90610000 else
    if k=10 then 47650000 else if k=11 then 34038000 else if k=12 then 28145000 else
    if k=13 then 26289000 else if k=14 then 27843000 else 32588000
  have facts := full_moment (s:=m) (e:=e)
  have cp : 0 < C := facts.2.1
  obtain ⟨up,dp,rounded,mem,lp,height,power,residual,alt⟩ :=
    sign_alternatives (A:=A) (B:=B) (C:=C) (T:=T) qp hq fp facts.1 cp facts.2.2 ne eq
  change 0 < u at up
  change 0 < D f at dp
  change q=Q f at rounded
  change f=E q at height
  change q^f ≤ R q at power
  change R q=q^f*(q*R q-((q-1)*L q)*(f+1)) at residual
  rcases alt with ⟨cu,bc,ab,qt,pb⟩|⟨uc,bc,ab,aq,pc,fl,cut⟩
  · by_cases hf : f=1
    · subst hf
      have lin : q*D 1=B+C := first_digit (by omega : B < A) dp eq
      rw [pow_one] at pb
      subst rounded
      exact h₁ m e cnt pr cu dp mem hq top bc ab qt pb bx lin
    have two : 2 ≤ f := by omega
    subst height
    exact h₂ m e cnt pr cu q mem hq top bc ab qt lp two dp rounded pb power bx residual
  have under : A < B+C := by omega
  have shape := overshoot_support cnt pr under.le
  obtain ⟨price,ratio⟩ := necessary_sizes cnt pr under.le
  have lower : gate m.card < q := Nat.lt_of_mul_lt_mul_right (ratio.trans_lt aq)
  rcases cut with h|⟨h,lo,hi⟩
  · change f=F at h
    subst h
    subst rounded
    exact h₃ m e cnt pr up uc shape.1 price fl dp mem hq top bc ab lower lp height pc power bx residual
  subst height
  exact h₄ m e cnt pr up uc shape.1 price fl q mem hq top bc ab lower lo hi lp h dp rounded pc power
    bx residual

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 4600 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2.H3 := by
  let moment (p h : ℕ) := ∑ i ∈ range h, p^i*(i+1)
  let geom (p h : ℕ) := ∑ i ∈ range h, p^i
  let scale (p e : ℕ) := (e+1)*p^e
  let costs (k t : ℕ) := 31590000 ≤ t ∧
    (k=8 → 487300000 ≤ t) ∧ (k=9 → 98800000 ≤ t) ∧
    (k=10 → 53400000 ≤ t) ∧ (k=11 → 39100000 ≤ t) ∧
    (k=12 → 33100000 ≤ t) ∧ (k=14 → 34100000 ≤ t) ∧
    (15 ≤ k → 5^(k-15)*40600000 ≤ 4^(k-15)*t)
  let box (s : Finset ℕ) (e : ℕ → ℕ) :=
    let k := s.card
    let t := ∏ i ∈ s,(e i+1)
    let n := ∏ i ∈ s,i^e i
    let G := 2^k*3^(k-7)
    let d := (k+15)*G*2
    let U := 2*(Nat.log 3 (3*d)+1)*d
    let L := (1658880*(k-6)-1)/42265
    let u := ∑ i ∈ s,padicValNat 2 (e i+1+1)
    let v := ∑ i ∈ s,if (e i+1)%2=0 then padicValNat 2 (i+1)-1 else 0
    costs k t ∧ (2^k ∣ ∏ i ∈ s,(e i+1+1)) ∧
    ((v=0 ∧ u=k) ∨ (v=1 ∧ k+2 ≤ u) ∨ (2 ≤ v ∧ u=k+1)) ∧
    (k=9 → Nat.log 2 n < 1400832) ∧ n ≤ (3*k*U^k*L^14)^G ∧ t ≤ U^k ∧
    ∃ b ⊆ s,b.card=7 ∧ (∀ i ∈ b,42265*i < 1658880*(k-6)) ∧ n ≤ (3*k*t*(∏ i ∈ b,i)^2)^G
  intro h₁ h₂ h₃ h₄ s e cnt pr core b sub card small normal bits eq
  have po (i : ℕ) (u : i ∈ s) : i%2=1 :=
    Nat.odd_iff.mp ((pr i u).1.odd_of_ne_two (by have := (pr i u).2.1;omega))
  let h (i : ℕ) := e i+1
  have ph (i : ℕ) (_ : i ∈ s) : 0 < h i := Nat.succ_pos _
  have he : (∏ i ∈ s, ∑ j ∈ range (h i),i^j*(j+1)) + (∏ i ∈ s, ∑ j ∈ range (h i),i^j) =
      2*∏ i ∈ s,h i*i^(h i-1) := by
    simp only [h,Nat.add_sub_cancel]
    exact eq
  have sizes := necessary_sizes (by omega : 8 ≤ s.card) pr eq.ge
  have bx : box s e := ⟨sizes.1,order_divisibility po ph he,order_filter po ph he,
    bits,normal.2.1,normal.2.2,b,sub,card,small,normal.1⟩
  let q := s.max' (card_pos.mp (by omega))
  let m := s.erase q
  have qm : q ∈ s := max'_mem _ _
  have cnt' : 8 ≤ m.card := by unfold m;rw [card_erase_of_mem qm];omega
  have pm (i : ℕ) (u : i ∈ m) := pr i (mem_of_mem_erase u)
  have top (i : ℕ) (u : i ∈ m) : i < q :=
    lt_of_le_of_ne (le_max' _ _ (mem_of_mem_erase u)) (mem_erase.mp u).1
  obtain ⟨qp,hq,fp⟩ := pr q qm
  have update : Function.update e q (e q)=e := by
    funext i
    by_cases h : i=q <;> simp [h]
  have wide : box (insert q m) (Function.update e q (e q)) := by
    rw [update,show insert q m=s from insert_erase qm]
    exact bx
  apply dispatch h₁ h₂ h₃ h₄ m e cnt' pm q (e q) qp hq fp top wide (core.2.2.2.2 q qm).1
  change (∏ i ∈ s,moment i (e i+1))+(∏ i ∈ s,geom i (e i+1))=2*(∏ i ∈ s,scale i (e i)) at eq
  rw [← prod_erase_mul s _ qm,← prod_erase_mul s (fun i => geom i (e i+1)) qm,
      ← prod_erase_mul s (fun i => scale i (e i)) qm,← mul_assoc] at eq
  exact eq

end OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H3_R2_H3_R1
