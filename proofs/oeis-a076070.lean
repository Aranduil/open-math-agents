import OMAStatements.S_oeis_a076070

namespace A76070
open Finset
noncomputable section

private def residues (q : ℕ) [NeZero q] : ℕ → Finset (ZMod q)
  | 0 => {0}
  | k+1 => let s := residues q k
           s ∪ s.image (fun x => x+100^k)

private lemma zero_mem (q : ℕ) [NeZero q] (k : ℕ) : 0 ∈ residues q k := by
  induction k with
  | zero => simp [residues]
  | succ k ih => exact mem_union_left _ ih

private lemma add_closed (q : ℕ) [NeZero q] (s : Finset (ZMod q)) (u : ZMod q)
    (hu : IsUnit u) (h0 : 0 ∈ s) (h : ∀ x ∈ s, x+u ∈ s) : s=univ := by
  obtain ⟨v,rfl⟩ := hu
  have all (j : ℕ) : (j:ZMod q)*(v:ZMod q) ∈ s := by
    induction j with
    | zero => simpa using h0
    | succ j ih => simpa [Nat.cast_succ,add_mul] using h _ ih
  apply Finset.eq_univ_of_forall
  intro x
  simpa [mul_assoc] using all (x*(↑(v⁻¹):ZMod q)).val

private lemma coverage (q : ℕ) [NeZero q] (hc : Nat.Coprime 10 q) (k : ℕ) :
    min q (k+1) ≤ (residues q k).card := by
  have h10 : IsUnit (10:ZMod q) := (ZMod.isUnit_iff_coprime 10 q).mpr hc
  have h100 : IsUnit (100:ZMod q) := by simpa only [show (100:ZMod q)=10*10 by norm_num] using h10.mul h10
  induction k with
  | zero => simp [residues]
  | succ k ih =>
    let s := residues q k
    by_cases h : s=univ
    · apply le_trans (min_le_left _ _)
      change q ≤ (s ∪ _).card
      have eq : s.card=q := by rw [h,Finset.card_univ,ZMod.card]
      exact eq.ge.trans (Finset.card_le_card Finset.subset_union_left)
    have bad : ¬ ∀ x ∈ s, x+100^k ∈ s := fun e => h (add_closed q s _ (h100.pow k) (zero_mem q k) e)
    push Not at bad
    obtain ⟨x,hx,hout⟩ := bad
    have lt : s.card < (residues q (k+1)).card := by
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_of_subset (Finset.subset_union_left) |>.mpr
      exact ⟨x+100^k,mem_union_right _ (mem_image.mpr ⟨x,hx,rfl⟩),hout⟩
    change min q (k+1) ≤ s.card at ih
    omega

def word : List ℕ → (ℕ → Bool) → List ℕ
  | [], _ => []
  | d::ds, b => word ds b ++ (if b ds.length then [d,d+1] else [d+1,d])

private lemma word_length (ds : List ℕ) (b : ℕ → Bool) : (word ds b).length=2*ds.length := by
  induction ds with
  | nil => simp [word]
  | cons d ds ih => simp [word,ih];split <;> simp <;> omega

private lemma word_agree {ds : List ℕ} {b c : ℕ → Bool} (h : ∀ j < ds.length,b j=c j) :
    word ds b=word ds c := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [word,word,ih (fun j hj => h j (by simp;omega)),h ds.length (by simp)]

private lemma word_bag (ds : List ℕ) (b c : ℕ → Bool) :
   (word ds b : Multiset ℕ) = (word ds c : Multiset ℕ) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [word,← Multiset.coe_add];rw [ih]
    cases b ds.length <;> cases c ds.length <;> simp <;> exact List.Perm.append_left _ (List.Perm.swap _ _ _)

def val (l : List ℕ) : ℕ := Nat.ofDigits 10 l

private lemma realize (q : ℕ) [NeZero q] (ds : List ℕ) (v : ZMod q)
    (hv : v ∈ residues q ds.length) :
    ∃ b : ℕ → Bool, (val (word ds b):ZMod q) =
      ↑(val (word ds (fun _ => false)))+9*v := by
  induction ds generalizing v with
  | nil =>
    simp [residues] at hv;subst v;exact ⟨fun _ => false, by simp [word,val]⟩
  | cons d ds ih =>
    have finish (x : ZMod q) (hx : x ∈ residues q ds.length) (on : Bool) :
        ∃ b : ℕ → Bool, (val (word (d::ds) b):ZMod q) =
          ↑(val (word (d::ds) (fun _ => false)))+9*(if on then x+100^ds.length else x) := by
      obtain ⟨b,hb⟩ := ih x hx
      let c (j : ℕ) := if j=ds.length then on else b j
      have sub : word ds c=word ds b := word_agree fun j hj => by simp [c,ne_of_lt hj]
      refine ⟨c,?_⟩
      have ce : c ds.length = on := by simp [c]
      simp only [word,ce,Bool.false_eq_true,if_false,val,Nat.ofDigits_append,word_length,
        Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sub]
      unfold val at hb
      rw [hb]
      have pw : (10:ZMod q)^(2*ds.length)=(100:ZMod q)^ds.length := by rw [pow_mul];norm_num
      cases on <;> simp [Nat.ofDigits_cons,pw] <;> push_cast <;> ring
    rcases mem_union.mp hv with h | h
    · exact finish v h false
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact finish x hx true
end
end A76070

namespace A76070
theorem split_modulus (n : ℕ) (hn : 0 < n) :
    ∃ g q t : ℕ, n=g*q ∧ g ∣ 10^t ∧ Nat.Coprime 10 q ∧ 2^t ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have peel (p : ℕ) (hp : p=2 ∨ p=5) (hd : p ∣ n) :
        ∃ g q t : ℕ, n=g*q ∧ g ∣ 10^t ∧ Nat.Coprime 10 q ∧ 2^t ≤ n := by
      obtain ⟨m,hm⟩ := hd
      have pos : 0 < m := by rcases hp with rfl|rfl <;> omega
      have less : m < n := by rcases hp with rfl|rfl <;> omega
      obtain ⟨g,q,t,eq,dvd,cop,bound⟩ := ih m less pos
      refine ⟨p*g,q,t+1,by rw [mul_assoc,←eq,←hm],?_,cop,?_⟩
      · rw [pow_succ,mul_comm]
        exact Nat.mul_dvd_mul dvd (by rcases hp with rfl|rfl <;> decide)
      · rw [pow_succ];rcases hp with rfl|rfl <;> omega
    by_cases h2 : 2 ∣ n
    · exact peel 2 (Or.inl rfl) h2
    by_cases h5 : 5 ∣ n
    · exact peel 5 (Or.inr rfl) h5
    refine ⟨1,n,0,by simp,by simp,?_,by omega⟩
    exact (Nat.coprime_mul_iff_left.mpr
      ⟨Nat.prime_two.coprime_iff_not_dvd.mpr h2, Nat.prime_five.coprime_iff_not_dvd.mpr h5⟩ : Nat.Coprime (2*5) n)

end A76070

namespace A76070
theorem zeros_budget (n t : ℕ) (h : 2^t ≤ n) : t ≤ n/100+10 := by
  have aux (k : ℕ) : 100*(k+1) < 2^(k+10) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+10=(k+10)+1 by omega,pow_succ]
      omega
  by_contra hn
  have smaller : 2^(n/100+10) ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
  have := aux (n/100)
  omega

theorem paired_capacity (n : ℕ) (hn : 2000 ≤ n) :
    n/5+1+(n/100+10) ≤ n/10+10*(n/100)+100*(n/1000) ∧
    n-1 ≤ 5*(n/5+1) := by omega
end A76070

namespace A76070
def prefixCount (x d u : ℕ) := x/(10*u)*u + min u (x%(10*u)-d*u)

theorem prefix_step (x d u : ℕ) (hd : d < 10) (hu : u=1 ∨ u=10 ∨ u=100) :
    prefixCount (x+1) d u = prefixCount x d u + if x/u%10=d then 1 else 0 := by
  rcases hu with rfl|rfl|rfl <;> unfold prefixCount <;>
    split <;> (try simp only [Nat.mul_one,Nat.div_one] at *) <;> omega

theorem prefix_floor (x n d u : ℕ) (hu : u=1 ∨ u=10 ∨ u=100) :
    u*(n/(10*u)) ≤ prefixCount (x+n) d u-prefixCount x d u := by
  rcases hu with rfl|rfl|rfl <;> unfold prefixCount <;>
    (try simp only [Nat.mul_one,Nat.one_mul]) <;> omega

end A76070

namespace A76070
def lowerCount (a n d : ℕ) : ℕ :=
  prefixCount (a+n) d 1 - prefixCount a d 1 +
  (prefixCount (a+n) d 10 - prefixCount a d 10) +
  (prefixCount (a+n) d 100 - prefixCount a d 100)

theorem prefix_mono (a n d u : ℕ) (hd : d < 10) (hu : u=1 ∨ u=10 ∨ u=100) :
    prefixCount a d u ≤ prefixCount (a+n) d u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [←Nat.add_assoc,prefix_step _ _ _ hd hu]; omega

theorem lowerCount_valid (a n d : ℕ) (ha : 100 ≤ a) (hd : d < 10) :
    lowerCount a n d ≤ ((List.range n).flatMap fun i => Nat.digits 10 (a+i)).count d := by
  induction n with
  | zero => simp [lowerCount]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.count_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    have hx : 100 ≤ a+n := by omega
    have dig : Nat.digits 10 (a+n) =
        (a+n)%10 :: ((a+n)/10)%10 :: ((a+n)/100)%10 :: Nat.digits 10 ((a+n)/100/10) := by
      nth_rw 1 [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < a+n)]
      rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < (a+n)/10)]
      rw [Nat.div_div_eq_div_mul]
      rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < (a+n)/100)]
    rw [dig]
    simp only [List.count_cons]
    unfold lowerCount at *
    rw [←Nat.add_assoc,prefix_step _ _ 1 hd (by decide),prefix_step _ _ 10 hd (by decide),
      prefix_step _ _ 100 hd (by decide)]
    have := prefix_mono a n d 1 hd (by decide)
    have := prefix_mono a n d 10 hd (by decide)
    have := prefix_mono a n d 100 hd (by decide)
    simp only [Nat.div_one,beq_iff_eq]
    omega
end A76070

namespace A76070
noncomputable section
open Finset
private lemma cancel_baseline (q V : ℕ) (h : Nat.gcd 9 q ∣ V) :
    ∃ v : ZMod q, (V : ZMod q)+9*v=0 := by
  obtain ⟨u,rfl⟩ := h
  have bez := congrArg (fun z : ℤ => (z : ZMod q)) (Nat.gcd_eq_gcd_ab 9 q)
  push_cast at bez
  rw [ZMod.natCast_self] at bez
  refine ⟨-((Nat.gcdA 9 q : ℤ) : ZMod q)*u,?_⟩
  push_cast
  linear_combination (u : ZMod q)*bez

theorem arrange_mod (q : ℕ) [NeZero q] (cop : Nat.Coprime 10 q) (ds high : List ℕ)
    (hpairs : q-1 ≤ ds.length)
    (hbase : Nat.gcd 9 q ∣ val (word ds (fun _ => false) ++ high)) :
    ∃ b : ℕ → Bool, q ∣ val (word ds b ++ high) := by
  obtain ⟨v,hv⟩ := cancel_baseline _ _ hbase
  have bound := coverage q cop ds.length
  rw [min_eq_left (by omega)] at bound
  have all : residues q ds.length = univ := Finset.eq_univ_of_card _ (by
    apply Nat.le_antisymm (Finset.card_le_univ _)
    simpa [ZMod.card] using bound)
  obtain ⟨b,hb⟩ := realize _ ds v (by simp [all])
  refine ⟨b,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  simp only [val,Nat.ofDigits_append,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    word_length] at hv ⊢
  unfold val at hb
  rw [hb]
  linear_combination hv
end
end A76070

namespace A76070
def block (a n : ℕ) := (List.range n).flatMap fun i => Nat.digits 10 (a+i)

private lemma block_sum_mod (a n : ℕ) :
    ((List.range n).map (a+·)).sum ≡ (block a n).sum [MOD 9] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.sum_range_succ]
    unfold block
    rw [List.range_succ,List.flatMap_append,List.sum_append]
    simpa [block] using ih.add (Nat.modEq_nine_digits_sum (a+n))

private lemma twice_sum (a n : ℕ) :
    2*((List.range n).map (a+·)).sum+n = n*(2*a+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.sum_range_succ]
    nlinarith

theorem gcd_dvd_sum (a n q : ℕ) (hq : q ∣ n) : Nat.gcd 9 q ∣ (block a n).sum := by
  let e := Nat.gcd 9 q
  have en : e ∣ n := (Nat.gcd_dvd_right ..).trans hq
  have e9 : e ∣ 9 := Nat.gcd_dvd_left .. 
  let S := ((List.range n).map (a+·)).sum
  have key : e ∣ 2*S+n := by rw [show 2*S+n=n*(2*a+n) from twice_sum a n];exact dvd_mul_of_dvd_left en _
  have es : e ∣ 2*S := (Nat.dvd_add_iff_left en).mpr key
  have eS : e ∣ S := (Nat.Coprime.coprime_dvd_left e9 (by decide : Nat.Coprime 9 2)).dvd_of_dvd_mul_left es
  exact Nat.modEq_zero_iff_dvd.mp (((block_sum_mod a n).of_dvd e9).symm.trans (Nat.modEq_zero_iff_dvd.mpr eS))
end A76070

namespace A76070
private lemma zeros_val (t : ℕ) : val (List.replicate t 0)=0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ,val,Nat.ofDigits_cons,show Nat.ofDigits 10 (List.replicate t 0)=0 from ih]

theorem build_multiple (a n g q t leader : ℕ) [NeZero q] (ds spare : List ℕ)
    (fac : n=g*q) (gt : g ∣ 10^t) (cop : Nat.Coprime 10 q) (hpairs : q-1 ≤ ds.length)
    (positive : leader ≠ 0)
    (bag : (List.replicate t 0 ++ word ds (fun _ => false) ++ spare ++ [leader]).Perm (block a n)) :
    ∃ m : ℕ, 0 < m ∧ n ∣ m ∧ (Nat.digits 10 m).Perm (block a n) := by
  let high := spare ++ [leader]
  have e9 := Nat.gcd_dvd_left 9 q
  have hsum := gcd_dvd_sum a n q (by rw [fac];exact dvd_mul_left ..)
  rw [←bag.sum_eq] at hsum
  have zeroSum : (List.replicate t (0:ℕ)).sum=0 := by simp
  simp only [List.sum_append,zeroSum,zero_add] at hsum
  have hbase : Nat.gcd 9 q ∣ val (word ds (fun _ => false) ++ high) := by
    have m9 := Nat.ofDigits_modEq' 10 1 9 (by decide) (word ds (fun _ => false) ++ high)
    rw [Nat.ofDigits_one] at m9
    apply Nat.modEq_zero_iff_dvd.mp ((m9.of_dvd e9).trans ?_)
    apply Nat.modEq_zero_iff_dvd.mpr
    simpa only [high,List.sum_append,Nat.add_assoc] using hsum
  obtain ⟨b,hb⟩ := arrange_mod q cop ds high hpairs hbase
  let w := List.replicate t 0 ++ (word ds b ++ high)
  have perm : w.Perm (block a n) := by
    apply List.Perm.trans _ bag
    simp only [w,high,List.append_assoc]
    apply List.Perm.append_left
    apply List.Perm.append_right
    exact Quotient.exact (word_bag ds b (fun _ => false))
  have digs : Nat.digits 10 (val w) = w := by
    apply Nat.digits_ofDigits _ (by decide)
    · intro i hi
      have := perm.mem_iff.mp hi
      obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp this
      exact Nat.digits_lt_base (by decide) hj
    · intro h
      simpa [w,high] using positive
  refine ⟨val w,?_,?_,by rw [digs];exact perm⟩
  · by_contra! hn
    have z : val w=0 := by omega
    rw [z,Nat.digits_zero] at digs
    simp [w,high] at digs
  · change n ∣ Nat.ofDigits 10 (List.replicate t 0 ++ (word ds b ++ high))
    rw [Nat.ofDigits_append,show Nat.ofDigits 10 (List.replicate t 0)=0 from zeros_val t,
      zero_add,List.length_replicate,fac]
    exact Nat.mul_dvd_mul gt hb
end A76070

namespace A76070
theorem build_counted (a n g q t : ℕ) [NeZero q] (ds : List ℕ)
    (fac : n=g*q) (gt : g ∣ 10^t) (cop : Nat.Coprime 10 q) (hpairs : q-1 ≤ ds.length)
    (counts : ∀ d, (List.replicate t 0 ++ word ds (fun _ => false) ++ [9]).count d ≤
      (block a n).count d) :
    ∃ m : ℕ, 0 < m ∧ n ∣ m ∧ (Nat.digits 10 m).Perm (block a n) := by
  let all : Multiset ℕ := block a n
  let need : Multiset ℕ := ((List.replicate t 0 ++ word ds (fun _ => false) ++ [9]) : List ℕ)
  have sub : need ≤ all := Multiset.le_iff_count.mpr (by simpa only [all,need,Multiset.coe_count] using counts)
  let spare := (all-need).toList
  apply build_multiple a n g q t 9 ds spare fac gt cop hpairs (by decide)
  apply Multiset.coe_eq_coe.mp
  change _ = all
  have eq := Multiset.sub_add_cancel sub
  unfold need at eq
  simp only [←Multiset.coe_add] at eq ⊢
  simp only [spare,Multiset.coe_toList]
  unfold need
  simp only [←Multiset.coe_add]
  convert eq using 1; ac_rfl

private lemma count_word (ds : List ℕ) (d : ℕ) :
    (word ds (fun _ => false)).count d = ds.count d + (ds.map (·+1)).count d := by
  induction ds with
  | nil => rfl
  | cons j js ih => simp [word,List.count_cons,ih];omega

def groups (u v w x y : ℕ) := List.replicate u 0 ++ List.replicate v 2 ++ List.replicate w 4 ++
  List.replicate x 6 ++ List.replicate y 8

def needCount (t u v w x y d : ℕ) : ℕ :=
  [t+u,u,v,v,w,w,x,x,y,y+1][d]?.getD 0

theorem groups_count (t u v w x y d : ℕ) :
    (List.replicate t 0 ++ word (groups u v w x y) (fun _ => false) ++ [9]).count d =
      needCount t u v w x y d := by
  simp only [List.count_append,count_word,groups,List.map_append,List.map_replicate]
  by_cases hd : d < 10
  · interval_cases d <;> simp [List.count_replicate,needCount]
  · have ne (i : ℕ) (hi : i < 10) : i ≠ d := by omega
    have ng : ([t+u,u,v,v,w,w,x,x,y,y+1]:List ℕ)[d]?=none :=
      List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hd)
    simp [needCount,ng,List.count_replicate,ne _ (by decide : 0 < 10),ne _ (by decide : 1 < 10),
      ne _ (by decide : 2 < 10),ne _ (by decide : 3 < 10),ne _ (by decide : 4 < 10),
      ne _ (by decide : 5 < 10),ne _ (by decide : 6 < 10),ne _ (by decide : 7 < 10),
      ne _ (by decide : 8 < 10),ne _ (by decide : 9 < 10)]
end A76070

namespace A76070
def start (n : ℕ) := n*(n-1)/2+1
def Works (n : ℕ) := ∃ m : ℕ, 0 < m ∧ n ∣ m ∧ (Nat.digits 10 m).Perm (block (start n) n)

theorem from_counts (n g q t u v w x y : ℕ)
    (ha : 100 ≤ start n) (qn : q≠0) (fac : n=g*q) (gt : g ∣ 10^t)
    (cop : Nat.Coprime 10 q) (hpairs : q-1 ≤ u+v+w+x+y)
    (hc : ∀ d : Fin 10, needCount t u v w x y d ≤ lowerCount (start n) n d) : Works n := by
  have : NeZero q := ⟨qn⟩
  apply build_counted (start n) n g q t (groups u v w x y) fac gt cop
  · simpa [groups,Nat.add_assoc] using hpairs
  · intro d
    rw [groups_count]
    by_cases hd : d < 10
    · exact (hc ⟨d,hd⟩).trans (lowerCount_valid _ _ _ ha hd)
    · have ng : ([t+u,u,v,v,w,w,x,x,y,y+1]:List ℕ)[d]?=none :=
        List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hd)
      simp [needCount,ng]

theorem large (n : ℕ) (hn : 2000 ≤ n) : Works n := by
  obtain ⟨g,q,t,fac,gt,cop,bound⟩ := split_modulus n (by omega)
  have hq : q≠0 := by intro h;rw [h,mul_zero] at fac;omega
  have hg : 0 < g := by
    by_contra! h
    have e : g=0 := by omega
    rw [e,zero_mul] at fac
    omega
  have qle : q ≤ n := by rw [fac]; exact Nat.le_mul_of_pos_left q hg
  have ha : 100 ≤ start n := by
    unfold start
    have hmul := Nat.mul_le_mul (show 2000 ≤ n from hn) (show 1999 ≤ n-1 by omega)
    omega
  let k := n/5+1
  apply from_counts n g q t k k k k k ha hq fac gt cop
  · have := (paired_capacity _ hn).2; dsimp [k];omega
  · intro d
    have z := zeros_budget n t bound
    have cap := (paired_capacity _ hn).1
    have low : n/10+10*(n/100)+100*(n/1000) ≤ lowerCount (start n) n d := by
      have s := prefix_floor (start n) n d 1 (by decide)
      have h := prefix_floor (start n) n d 10 (by decide)
      have t := prefix_floor (start n) n d 100 (by decide)
      unfold lowerCount
      omega
    apply le_trans _ low
    have hd := d.isLt
    generalize (d:ℕ)=j at *
    interval_cases j <;> simp [needCount,k] <;> omega
end A76070

namespace A76070
structure Certificate where
  g : ℕ
  q : ℕ
  t : ℕ
  u : ℕ
  v : ℕ
  w : ℕ
  x : ℕ
  y : ℕ

def certificate (n : ℕ) : Certificate := Id.run do
  let g := Nat.gcd n (10^12)
  let q := n/g
  let t := ((List.range 13).find? (fun t => 10^t%g==0)).getD 13
  let c := lowerCount (start n) n
  return ⟨g,q,t,min (c 0-t) (c 1),min (c 2) (c 3),min (c 4) (c 5),
          min (c 6) (c 7),min (c 8) (c 9-1)⟩

def checkCert (n : ℕ) : Bool := Id.run do
  let ⟨g,q,t,u,v,w,x,y⟩ := certificate n
  return decide (100 ≤ start n ∧ q≠0 ∧ n=g*q ∧ g ∣ 10^t ∧ Nat.Coprime 10 q ∧
    q-1 ≤ u+v+w+x+y ∧ ∀ d : Fin 10, needCount t u v w x y d ≤ lowerCount (start n) n d)

private theorem works_of_check {n : ℕ} (h : checkCert n=true) : Works n := by
  unfold checkCert at h
  generalize he : certificate n=c at h
  obtain ⟨g,q,t,u,v,w,x,y⟩ := c
  change decide _ = true at h
  obtain ⟨ha,hq,hn,ht,hc,hp,hd⟩ := of_decide_eq_true h
  exact from_counts n g q t u v w x y ha hq hn ht hc hp hd

private def boundedDigits : ℕ → ℕ → List ℕ
  | 0,_ => []
  | f+1,n => if n=0 then [] else n%10 :: boundedDigits f (n/10)

private theorem bounded_eq (f n : ℕ) (h : n < 10^f) : boundedDigits f n = Nat.digits 10 n := by
  induction f generalizing n with
  | zero =>
    have : n=0 := by simpa using h
    simp [this,boundedDigits]
  | succ f ih =>
    by_cases z : n=0
    · simp [z,boundedDigits]
    · rw [boundedDigits,if_neg z,Nat.digits_def' (by decide) (Nat.pos_of_ne_zero z)]
      rw [ih]
      rw [pow_succ] at h
      omega

private def boundedBlock (n : ℕ) := (List.range n).flatMap fun i => boundedDigits 8 (start n+i)
private lemma bounded_block_eq (n : ℕ) (h : start n+n < 10^8) : boundedBlock n=block (start n) n := by
  unfold boundedBlock block
  apply List.flatMap_congr
  intro i hi
  exact bounded_eq _ _ (by have := List.mem_range.mp hi;omega)

-- A cyclic shift of the block suffices for each remaining n except 4.
private def shifted (n j : ℕ) : List ℕ :=
  if n = 4 then [8,0,9,7,1] else (boundedBlock n).rotate j

private def shifts : List (ℕ × ℕ) := [(1,0),(2,0),(3,0),(4,0),(5,8),(6,0),(7,2),(8,14),(9,0),(10,8),(11,0),(12,2),(13,10),(14,12),(16,10),(17,12),(19,21),(21,7),(23,21),(27,0),(29,27),(31,27),(33,11),(39,5),(41,33),(43,39),(49,73),(61,18),(63,0),(67,84),(73,83),(77,10),(83,11),(87,96),(89,92),(111,0),(113,148),(123,32),(137,142),(143,152),(147,72),(151,245)]
private def exceptions := shifts.map Prod.fst

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
private theorem known_exception (n : ℕ) (h : n ∈ exceptions) : Works n := by
  have ok : ∀ p ∈ shifts, let w := shifted p.1 p.2
      start p.1 + p.1 < 10^8 ∧ w.getLast? ≠ some 0 ∧
        0 < Nat.ofDigits 10 w ∧ p.1 ∣ Nat.ofDigits 10 w := by decide +kernel
  obtain ⟨⟨a,j⟩,hm,rfl⟩ := List.mem_map.mp h
  obtain ⟨hb,hl,hp,hd⟩ := ok (a,j) hm
  have perm : (shifted a j).Perm (block (start a) a) := by
    rw [← bounded_block_eq a hb, shifted]
    split
    · subst a
      change ([8,0,9,7,1] : List ℕ).Perm [7,8,9,0,1]
      decide
    · exact List.rotate_perm ..
  refine ⟨_,hp,hd,?_⟩
  rw [Nat.digits_ofDigits _ (by decide)]
  · exact perm
  · intro i hi
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp (perm.mem_iff.mp hi)
    exact Nat.digits_lt_base (by decide) h
  · intro he hz
    apply hl
    exact (List.getLast?_eq_some_getLast he).trans (congrArg some hz)
private def covered (n : ℕ) := checkCert n || exceptions.contains n || n==0
set_option maxHeartbeats 0 in
theorem all_works (n : ℕ) (hn : 0 < n) : Works n := by
  by_cases big : 2000 ≤ n
  · exact large n big
  have hb : n/50 < 40 := by omega
  have cover : covered n=true := by
    have key : ∀ k < 40, ∀ j : Fin 50, covered (50 * k + j.val) = true := by
      intro k hk; interval_cases k <;> decide +kernel
    have h := key (n/50) hb ⟨n%50, by omega⟩
    rwa [show 50 * (n/50) + n%50 = n by omega] at h
  simp only [covered,Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq] at cover
  rcases cover with (h|h)|h
  · exact works_of_check h
  · exact known_exception _ h
  · omega
end A76070

namespace A76070
private lemma bag_sum (a n : ℕ) : (block a n : Multiset ℕ) =
    (Finset.range n).sum (fun i => (Nat.digits 10 (a+i) : Multiset ℕ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ,←ih]
    simp [block,List.range_succ,Multiset.coe_add]

private theorem exact_block (n : ℕ) (hn : 0 < n) :
    (block (start n) n : Multiset ℕ) = OMA.S_oeis_a076070.nextDigits n := by
  unfold OMA.S_oeis_a076070.nextDigits
  rw [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range,bag_sum]
  congr 2
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_sub_one]
  have e : (m+1)*(m+1+1)=(m+1)*m+2*(m+1) := by ring
  change _ = ((m+1)*(m+1+1)/2+1)-((m+1)*m/2+1)
  rw [e]
  omega
end A76070

theorem OMA.solution : type_of% @OMA.S_oeis_a076070.main := by
  intro n hn
  obtain ⟨m,hm,hd,hbag⟩ := A76070.all_works n hn
  have hw : ∃ m : ℕ, 0 < m ∧ n ∣ m ∧ (Nat.digits 10 m : Multiset ℕ)=OMA.S_oeis_a076070.nextDigits n :=
    ⟨m,hm,hd,(Multiset.coe_eq_coe.mpr hbag).trans (A76070.exact_block n hn)⟩
  exact (Nat.sInf_mem hw).1.ne'
