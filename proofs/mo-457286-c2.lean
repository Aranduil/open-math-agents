import OMAStatements.S_mo_457286_c2

-- The two ways to cancel the same marks use their ranks and their parts.
-- For the triple count we use the shifted array of occupied positions,
-- inspired by the generalized Durfee rectangles in Sudler's second proof.
namespace OMA.P_mo_457286_c2
open Finset OMA.S_mo_457286_c2
variable {R : Type} [CommRing R] {N : ℕ} {q : R}

theorem van (h : q^(N+1) = 0) {d : ℕ} (hd : N < d) : q^d = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show N+1 ≤ d from hd)
  rw [pow_add,h,zero_mul]

theorem triStep (k : ℕ) : tri (k+1) = tri k + (k+1) := by
  unfold tri
  rw [show (k+1)*(k+1+1) = k*(k+1)+2*(k+1) by ring]
  omega

theorem triGe (k : ℕ) : k ≤ tri k := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k => rw [triStep]; omega

theorem powers (h : q^(N+1) = 0) (k : ℕ) (hk : 0 < k) :
    geom q N k ^ 2 = ∑ r ∈ range (N+1), ((r:R)+1) * q^(k*r) := by
  let x := q^k
  have hx : x^(N+1) = 0 := by
    unfold x
    rw [← pow_mul]
    have hp := Nat.mul_le_mul_right (N+1) hk
    exact van h (by omega)
  have inv' : (1-x)*geom q N k = 1 := by
    rw [mul_comm,geom,geom_sum_mul_neg,hx,sub_zero]
  have g (n : ℕ) :
      (1-x) * (∑ r ∈ range (n+1), ((r:R)+1)*x^r) =
        ∑ r ∈ range (n+1), x^r - ((n:R)+1)*x^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ _ (n+1),sum_range_succ _ (n+1),pow_succ x (n+1),mul_add,ih]
      push_cast
      ring
  have e := g N
  rw [hx,mul_zero,sub_zero] at e
  simp only [pow_mul]
  change geom q N k ^ 2 = ∑ r ∈ range (N+1), ((r:R)+1)*x^r
  calc
    _ = geom q N k * ((1-x) * ∑ r ∈ range (N+1), ((r:R)+1)*x^r) := by
      rw [e,pow_two]
      rfl
    _ = _ := by rw [← mul_assoc,mul_comm (geom q N k),inv',one_mul]

theorem pairedPowers (h : q^(N+1) = 0) (k : ℕ) (hk : 0 < k) :
    (1+q^k)*geom q N k ^ 2 = ∑ r ∈ range (N+1), (2*(r:R)+1)*q^(k*r) := by
  rw [powers h k hk]
  let x := q^k
  have hx : x^(N+1) = 0 := by
    unfold x
    rw [← pow_mul]
    have hp := Nat.mul_le_mul_right (N+1) hk
    exact van h (by omega)
  simp only [pow_mul]
  change (1+x) * (∑ r ∈ range (N+1), ((r:R)+1)*x^r) =
    ∑ r ∈ range (N+1), (2*(r:R)+1)*x^r
  have g (n : ℕ) :
      (1+x) * (∑ r ∈ range (n+1), ((r:R)+1)*x^r) =
        (∑ r ∈ range (n+1), (2*(r:R)+1)*x^r) + ((n:R)+1)*x^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ _ (n+1),sum_range_succ _ (n+1),pow_succ x (n+1),mul_add,ih]
      push_cast
      ring
  rw [g,hx,mul_zero,add_zero]

theorem loc (i r : ℕ) :
    (2*(point i r).1+1)*((point i r).2+1) = tri (i+1) + (i+1)*r := by
  unfold point
  split_ifs with h
  · obtain ⟨j,hj⟩ : ∃ j, i = 2*j := ⟨i/2,by omega⟩
    subst i
    simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    unfold tri
    rw [show (2*j+1)*(2*j+1+1) = (2*j+1)*(j+1)*2 by ring,Nat.mul_div_cancel _ (by decide : 0 < 2)]
    ring
  · obtain ⟨j,hj⟩ : ∃ j, i = 2*j+1 := ⟨i/2,by omega⟩
    subst i
    rw [show (2*j+1)/2=j by omega]
    unfold tri
    rw [show (2*j+1+1)*(2*j+1+1+1) = (j+1)*(2*j+3)*2 by ring,Nat.mul_div_cancel _ (by decide : 0 < 2)]
    ring

theorem matchPoint (i r : ℕ) :
    (-1:R)^i * (2*(r:R)+1) * q^(tri (i+1)+(i+1)*r) =
      grid q (point i r).1 (point i r).2 := by
  unfold grid
  rw [loc]
  unfold point
  split_ifs with h
  · obtain ⟨j,hj⟩ : ∃ j, i = 2*j := ⟨i/2,by omega⟩
    subst i
    rw [pow_mul,show (-1:R)^2 = 1 by ring,one_pow,show 2*j/2=j by omega]
    push_cast
    ring
  · obtain ⟨j,hj⟩ : ∃ j, i = 2*j+1 := ⟨i/2,by omega⟩
    subst i
    rw [pow_succ,pow_mul,show (-1:R)^2 = 1 by ring,one_pow,show (2*j+1)/2=j by omega]
    push_cast
    ring

theorem inverse (i r : ℕ) : back (point i r).1 (point i r).2 = (i,r) := by
  unfold point back
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem forward (a b : ℕ) : point (back a b).1 (back a b).2 = (a,b) := by
  unfold point back
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem gridFormula (h : q^(N+1) = 0) :
    f q N = ∑ i ∈ range N, ∑ j ∈ range N, grid q i j := by
  let S := range N ×ˢ range (N+1)
  let T := range N ×ˢ range N
  let wt := fun p : ℕ × ℕ => tri (p.1+1)+(p.1+1)*p.2
  let wt' := fun p : ℕ × ℕ => (2*p.1+1)*(p.2+1)
  let g := fun p : ℕ × ℕ => grid q (point p.1 p.2).1 (point p.1 p.2).2
  let g' := fun p : ℕ × ℕ => grid q p.1 p.2
  have e : f q N = ∑ p ∈ S, g p := by
    unfold S f
    rw [sum_product]
    apply sum_congr rfl
    intro i _
    rw [show ∀ a b c d : R, a*b*c*d=a*c*(b*d) by intros; ring,pairedPowers h (i+1) (by omega),mul_sum]
    apply sum_congr rfl
    intro r _
    unfold g
    rw [← matchPoint,pow_add]
    ring
  have a : ∑ p ∈ S, g p = ∑ p ∈ S.filter (fun p => wt p ≤ N), g p := by
    symm
    apply sum_filter_of_ne
    intro p _ he
    by_contra hg
    apply he
    unfold g grid
    rw [loc,van h (lt_of_not_ge hg),mul_zero]
  have b : ∑ p ∈ T, g' p = ∑ p ∈ T.filter (fun p => wt' p ≤ N), g' p := by
    symm
    apply sum_filter_of_ne
    intro p _ he
    by_contra hg
    apply he
    unfold g' grid
    rw [van h (lt_of_not_ge hg),mul_zero]
  rw [e,a,← show ∑ p ∈ T, g' p = ∑ i ∈ range N, ∑ j ∈ range N, grid q i j from sum_product _ _ _,b]
  refine sum_bij (fun p _ => point p.1 p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,r⟩ hp
    obtain ⟨_,w⟩ := mem_filter.mp hp
    change tri (i+1)+(i+1)*r ≤ N at w
    have u := Nat.mul_le_mul_left (2*(point i r).1+1) (show 1 ≤ (point i r).2+1 by omega)
    have v := Nat.mul_le_mul_right ((point i r).2+1) (show 1 ≤ 2*(point i r).1+1 by omega)
    rw [loc] at u v
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (show (point i r).1 < N by omega),
      mem_range.mpr (show (point i r).2 < N by omega)⟩,
      by unfold wt'; rw [loc]; exact w⟩
  · rintro ⟨i,r⟩ _ ⟨j,s⟩ _ eq
    change point i r = point j s at eq
    rw [← inverse i r,← inverse j s,eq]
  · rintro ⟨i,j⟩ hp
    obtain ⟨_,w⟩ := mem_filter.mp hp
    let z := back i j
    have ez : point z.1 z.2 = (i,j) := forward i j
    have wz : tri (z.1+1)+(z.1+1)*z.2 ≤ N := by
      rw [← loc,ez]
      exact w
    have lo := triGe (z.1+1)
    have hi := Nat.mul_le_mul_right z.2 (show 1 ≤ z.1+1 by omega)
    exact ⟨z,mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,wz⟩,ez⟩


theorem signFlip {u v : ℕ} (h : (u+v)%2 = 1) :
    (-1:R)^u = -((-1:R)^v) := by
  have e : (-1:R)^(u+v) = -1 := by
    rw [show u+v = 2*((u+v)/2)+1 by omega,pow_succ,pow_mul]
    simp
  calc
    _ = (-1:R)^(u+v) * (-1:R)^v := by rw [pow_add, mul_assoc, ← mul_pow]; simp
    _ = _ := by rw [e,neg_one_mul]

theorem survivors {X : Type} [DecidableEq X] {D : Finset X} {e p : X → ℕ}
    {F : X → X} {keep : X → Prop} (hc : Cancels D e p F keep) :
    countTerms q D e p = countTerms q (D.filter fun x => F x = x) e p := by
  unfold countTerms
  rw [← sum_filter_add_sum_filter_not D (fun x => F x = x)]
  refine add_eq_left.mpr ?_
  refine sum_involution (fun x _ => F x) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h,hn⟩ := mem_filter.mp hx
    obtain ⟨_,_,he,_,hp⟩ := hc x h
    rw [he,signFlip (hp hn),neg_mul,add_neg_cancel]
  · exact fun x hx _ => (mem_filter.mp hx).2
  · intro x hx
    obtain ⟨h,hn⟩ := mem_filter.mp hx
    obtain ⟨hm,hi,_⟩ := hc x h
    exact mem_filter.mpr ⟨hm,fun e => hn (e.symm.trans hi)⟩
  · exact fun x hx => (hc x (mem_filter.mp hx).1).2.1

theorem degreeErase {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) :
    degree (s.erase i) + (i+1) = degree s := by
  unfold degree
  exact sum_erase_add _ _ hi

theorem degreeInsert {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) :
    degree (insert i s) = degree s + (i+1) := by
  simp [degree,sum_insert hi,add_comm]

theorem degreeRange (s : Finset ℕ) (h : degree s ≤ N) : s ⊆ range N := by
  intro i hi
  have l : i+1 ≤ degree s := by
    rw [← degreeErase hi]
    omega
  exact mem_range.mpr (by omega)

theorem cardBound {s : Finset ℕ} (h : s ⊆ range N) : s.card ≤ N := by
  simpa using card_le_card h

theorem partMem {s : Finset ℕ} {a : ℕ} (h : a < s.card) : part s a ∈ s := by
  rw [part,dif_pos h]
  exact orderEmbOfFin_mem _ _ _

theorem rankPart {s : Finset ℕ} {a : ℕ} (h : a < s.card) : rankOf s (part s a) = a := by
  let f := s.orderEmbOfFin rfl
  let u : Fin s.card := ⟨a,h⟩
  have eq : s.filter (· < part s a) = (Iio u).image f := by
    rw [part,dif_pos h]
    ext i
    simp only [mem_filter, mem_image, mem_Iio]
    constructor
    · rintro ⟨hi,lt⟩
      obtain ⟨b,rfl⟩ := (show i ∈ Set.range f by rw [range_orderEmbOfFin]; exact hi)
      exact ⟨b,f.lt_iff_lt.mp lt,rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨orderEmbOfFin_mem _ _ _, f.strictMono hb⟩
  rw [rankOf,eq,card_image_of_injective _ f.injective]
  simp [u]

theorem partRank {s : Finset ℕ} {i : ℕ} (h : i ∈ s) :
    rankOf s i < s.card ∧ part s (rankOf s i) = i := by
  obtain ⟨a,rfl⟩ := (show i ∈ Set.range (s.orderEmbOfFin rfl) by
    rw [range_orderEmbOfFin]; exact h)
  have e : part s a.val = s.orderEmbOfFin rfl a := dif_pos a.isLt
  rw [← e,rankPart a.isLt]
  exact ⟨a.isLt,rfl⟩

theorem markedMem (x : Marks) : x ∈ marked N ↔ x.tag < 2 ∧
    x.a < (origin x).card ∧ x.b < x.t.card ∧ markDegree x ≤ N := by
  rcases x with ⟨s,t,a,b,z⟩
  simp only [marked,mem_filter,mem_image,mem_product,mem_powerset,mem_range,
    Marks.mk.injEq,markDegree]
  constructor
  · rintro ⟨⟨⟨⟨u,v⟩,⟨i,j⟩,r⟩,⟨_,_,hr⟩,rfl,rfl,rfl,rfl,rfl⟩,ha,hb,hd⟩
    exact ⟨hr,ha,hb,hd⟩
  · rintro ⟨hz,ha,hb,hd⟩
    change degree s + degree t ≤ N at hd
    have hs := degreeRange (N:=N) s (by omega)
    have ht := degreeRange (N:=N) t (by omega)
    have ha' : a < N := by
      simp [origin] at ha
      split at ha
      · exact lt_of_lt_of_le ha (cardBound ht)
      · exact lt_of_lt_of_le ha (cardBound hs)
    exact ⟨⟨((s,t),(a,b),z),⟨⟨hs,ht⟩,⟨ha',lt_of_lt_of_le hb (cardBound ht)⟩,hz⟩,
      rfl,rfl,rfl,rfl,rfl⟩,ha,hb,hd⟩

theorem rankCancel : Cancels (marked N) markDegree markParity byRank
    (fun x => x.tag = 0 ∧ x.s.card ≤ x.a ∧ x.s.card ≤ x.b) := by
  rintro ⟨s,t,a,b,z⟩ hx
  rw [markedMem] at hx
  simp only [byRank,markedMem,origin,markDegree,markParity] at hx ⊢
  rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl <;>
    by_cases h : a < min s.card t.card <;> by_cases j : b < s.card <;>
    simp [h,j,min_comm t.card s.card] at hx ⊢ <;> omega

theorem counterMem (x : Counters) : x ∈ counters N ↔ counterDegree x ≤ N := by
  rcases x with ⟨s,t,i,a,b⟩
  simp only [counters,mem_filter,mem_image,mem_product,mem_powerset,mem_range,
    Counters.mk.injEq]
  simp only [counterDegree]
  constructor
  · exact fun h => h.2
  · intro hd
    have h := Nat.mul_le_mul_left (i+1) (show 1 ≤ a+b+1 by omega)
    have h' := Nat.mul_le_mul_right (a+b+1) (show 1 ≤ i+1 by omega)
    have hi : i < N := by omega
    have ha : a < N := by omega
    have hb : b < N := by omega
    exact ⟨⟨((s,t),i,a,b),⟨⟨degreeRange s (by omega),degreeRange t (by omega)⟩,
      hi,ha,hb⟩,rfl,rfl,rfl,rfl,rfl⟩,hd⟩

theorem counterCancel : Cancels (counters N) counterDegree counterParity exchange
    (fun x => x.i ∉ x.s ∧ x.i ∉ x.t ∧ x.a = 0 ∧ x.b = 0) := by
  rintro ⟨s,t,i,a,b⟩ hx
  simp only [counterMem,exchange,counterDegree,counterParity] at hx ⊢
  by_cases hs : i ∈ s
  · have d := degreeErase hs
    have c := card_pos.mpr ⟨_,hs⟩
    simp [hs,card_erase_of_mem hs,insert_erase hs, Nat.mul_add] at hx ⊢
    omega
  by_cases ha : 0 < a
  · have d := degreeInsert hs
    have e : (i+1)*(a+b+1) = (i+1)*(a-1+b+1)+(i+1) := by
      rw [← Nat.mul_succ]; congr 1; omega
    simp [hs,ha,card_insert_of_notMem hs] at hx ⊢
    omega
  have ha' : a = 0 := by omega
  subst a
  by_cases ht : i ∈ t
  · have d := degreeErase ht
    have c := card_pos.mpr ⟨_,ht⟩
    simp [hs,ht,card_erase_of_mem ht,insert_erase ht,Nat.mul_add] at hx ⊢
    omega
  by_cases hb : 0 < b
  · have d := degreeInsert ht
    have e : (i+1)*(b+1) = (i+1)*(b-1+1)+(i+1) := by
      rw [← Nat.mul_succ]; congr 1; omega
    simp [hs,ht,hb,card_insert_of_notMem ht] at hx ⊢
    omega
  simp [hs,ht,show b = 0 by omega] at hx ⊢
  exact hx


theorem markOut (x : Marks) (hx : x ∈ marked N) (hf : singleMark x) :
    removeMark x ∈ counters N ∧ exchange (removeMark x) = removeMark x ∧
    restore (removeMark x) = x ∧ counterDegree (removeMark x) = markDegree x ∧
    (counterParity (removeMark x) + markParity x) % 2 = 1 := by
  rcases x with ⟨s,t,a,b,z⟩
  rcases hf with ⟨hz,hab,hs⟩
  simp only at hz hab hs
  subst z b
  rw [markedMem] at hx
  have ha : a < t.card := hx.2.2.1
  have hi := partMem ha
  have d := degreeErase hi
  have c := card_erase_of_mem hi
  have l := card_pos.mpr ⟨_,hi⟩
  simp [counterMem,removeMark,exchange,restore,hs,insert_erase hi,rankPart ha,
    counterDegree,markDegree,markParity,counterParity,c] at hx ⊢
  omega

theorem markIn (x : Counters) (hx : x ∈ counters N) (hf : exchange x = x) :
    restore x ∈ marked N ∧ singleMark (restore x) ∧ removeMark (restore x) = x := by
  obtain ⟨hs,ht,ha,hb⟩ := (((counterCancel x hx).2.2).2.1).mp hf
  rcases x with ⟨s,t,i,a,b⟩
  simp only at hs ht ha hb
  subst a b
  have r := partRank (mem_insert_self i t)
  have d := degreeInsert ht
  simp [counterMem,counterDegree] at hx
  have h1 : degree s + degree (insert i t) ≤ N := by omega
  have b := r.1
  rw [card_insert_of_notMem ht] at b
  simp [markedMem,restore,singleMark,removeMark,origin,markDegree,r.2,hs,ht,h1,Nat.lt_succ_iff.mp b]

theorem cellMem (x : Cell) : x ∈ cells N ↔ 0 < x.k ∧ 0 < x.m ∧ x.tag < 2 ∧
    x.a < (if x.tag = 0 then 2*x.m else x.k) ∧ cellDegree x ≤ N := by
  rcases x with ⟨k,m,a,z⟩
  simp only [cells,mem_filter,mem_image,mem_product,mem_Icc,mem_range,
    Cell.mk.injEq]
  simp only [cellDegree]
  constructor
  · rintro ⟨⟨⟨⟨u,v⟩,i,j⟩,⟨⟨hu,hv⟩,hi,hj⟩,rfl,rfl,rfl,rfl⟩,ha,hd⟩
    exact ⟨hu.1,hv.1,hj,ha,hd⟩
  · rintro ⟨hk,hm,hz,ha,hd⟩
    have h := Nat.mul_le_mul_left k hm
    have h' := Nat.mul_le_mul_right m hk
    rw [Nat.mul_one] at h
    rw [Nat.one_mul] at h'
    have hk1 : k ≤ N := by omega
    have hm1 : m ≤ N := by omega
    refine ⟨⟨((k,m),a,z),⟨⟨⟨hk,hk1⟩,⟨hm,hm1⟩⟩,?_,hz⟩,
      rfl,rfl,rfl,rfl⟩,ha,hd⟩
    change a < 2*N
    split at ha <;> omega

theorem cellCancel : Cancels (cells N) cellDegree Cell.tag reflectCell cellKeep := by
  rintro ⟨k,m,a,z⟩ hx
  simp only [cellMem,reflectCell,cellDegree,cellKeep] at hx ⊢
  by_cases e : k%2 = 0
  · have d : 2*m*(k/2) = k*m := by
      rw [mul_comm,← mul_assoc,show k/2*2 = k by omega]
    rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl <;>
      simp [e,d] at hx ⊢ <;> omega
  by_cases g : a < min k (2*m)
  · rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl <;>
      simp [e,g] at hx ⊢ <;> omega
  simp [e,g,hx]
  omega

theorem layerMem (x : Layer) : x ∈ layers N ↔ 0 < x.j ∧ x.a < x.j ∧ x.b < x.j ∧
    x.j ≤ x.k ∧ (x.t.card = x.s.card + x.k ∨ x.t.card = x.s.card + x.k + 1) ∧
    layerDegree x ≤ N := by
  rcases x with ⟨s,t,u,k,j,a,b⟩
  simp only [layers,mem_filter,mem_image,mem_product,mem_powerset,mem_Icc,mem_range,
    Layer.mk.injEq]
  simp only [layerDegree]
  constructor
  · rintro ⟨⟨⟨⟨r,v,w⟩,⟨i,l⟩,p,q⟩,⟨⟨hr,hv,hw⟩,⟨hi,hl⟩,hp,hq⟩,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,ha,hb,hj,hd,he⟩
    exact ⟨hl.1,ha,hb,hj,hd,he⟩
  · rintro ⟨hj,ha,hb,hk,hd,he⟩
    have ht := degreeRange (N:=N) t (by omega)
    have h := cardBound ht
    have hk1 : 1 ≤ k := by omega
    have hk2 : k ≤ N := by omega
    have hj1 : j ≤ N := by omega
    have ha1 : a < N := by omega
    have hb1 : b < N := by omega
    exact ⟨⟨((s,t,u),(k,j),a,b),⟨⟨degreeRange s (by omega),ht,degreeRange u (by omega)⟩,
      ⟨⟨hk1,hk2⟩,⟨hj,hj1⟩⟩,ha1,hb1⟩,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,ha,hb,hk,hd,he⟩

theorem layerCancel : Cancels (layers N) layerDegree layerParity byLayer
    (fun x => x.t.card = x.s.card + x.j) := by
  rintro ⟨s,t,u,k,j,a,b⟩ hx
  let X := (⟨s,t,u,k,j,a,b⟩ : Layer)
  change X ∈ layers N at hx
  have h := (layerMem X).mp hx
  dsimp only [X] at h
  obtain ⟨hj,ha,hb,hk,hd,hw⟩ := h
  by_cases e : t.card = s.card+j
  · have ex : byLayer X = X := by simp [byLayer,X,e]
    change byLayer X ∈ layers N ∧ byLayer (byLayer X) = X ∧ layerDegree (byLayer X) = layerDegree X ∧
      (byLayer X = X ↔ t.card = s.card+j) ∧
      (byLayer X ≠ X → (layerParity (byLayer X) + layerParity X) % 2 = 1)
    rw [ex]
    exact ⟨hx,ex,rfl,iff_of_true rfl e,fun hn => (hn rfl).elim⟩
  let l := if t.card = s.card+k then k-1 else k+1
  let Y := (⟨s,t,u,l,j,a,b⟩ : Layer)
  have laws : j ≤ l ∧ (t.card = s.card+l ∨ t.card = s.card+l+1) ∧
      (if t.card = s.card+l then l-1 else l+1) = k ∧ l ≠ k ∧
      (l+1+u.card+(k+1+u.card))%2 = 1 := by
    unfold l
    split_ifs <;> omega
  obtain ⟨hl,hd1,inv,ne,par⟩ := laws
  have xy : byLayer X = Y := by
    simp only [byLayer,X,Y,l,if_neg e]
    split <;> rfl
  have yx : byLayer Y = X := by
    simp only [byLayer,Y,X,if_neg e]
    split at inv
    · rename_i he
      rw [if_pos he,inv]
    · rename_i he
      rw [if_neg he,inv]
  have hy : Y ∈ layers N := (layerMem Y).mpr ⟨hj,ha,hb,hl,hd1,hw⟩
  have neq : Y ≠ X := fun he => ne (congrArg Layer.k he)
  change byLayer X ∈ layers N ∧ byLayer (byLayer X) = X ∧
    layerDegree (byLayer X) = layerDegree X ∧
    (byLayer X = X ↔ t.card = s.card+j) ∧
    (byLayer X ≠ X → (layerParity (byLayer X) + layerParity X) % 2 = 1)
  rw [xy]
  exact ⟨hy,yx,rfl,iff_of_false neq e,fun _ => par⟩

theorem valueCancel : Cancels (marked N) markDegree markParity byValue singleMark := by
  rintro ⟨s,t,a,b,z⟩ hx
  rw [markedMem] at hx
  obtain ⟨hz,ha,hb,hd⟩ := hx
  dsimp only at hz ha hb hd
  have hj := partMem hb
  have rb := rankPart hb
  rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl
  · change a < t.card at ha
    have hi := partMem ha
    have ra := rankPart ha
    by_cases hs : part t a ∈ s
    · have r := partRank hs
      simp [byValue,origin,hs,hi,r.1,r.2,ra,markedMem,markDegree,markParity,
        singleMark,hb] at hd ⊢
      omega
    by_cases he : part t a = part t b
    · have e : a = b := by rw [← ra,← rb,he]
      subst b
      simp [byValue,origin,hs,markedMem,markDegree,markParity,singleMark,ha] at hd ⊢
      exact hd
    have h1 := partRank (mem_insert_self (part t a) s)
    have h2 := partRank (mem_erase.mpr ⟨Ne.symm he,hj⟩)
    have hab : a ≠ b := fun eq => he (by rw [eq])
    simp only [card_insert_of_notMem hs,card_erase_of_mem hi] at h1 h2
    have d := degreeErase hi
    have d' := degreeInsert hs
    have c := card_pos.mpr ⟨_,hi⟩
    simp [byValue,origin,hs,he,h1.2,h2.2,markedMem,markDegree,markParity,
      singleMark,ra,rb,insert_erase hi,card_erase_of_mem hi,card_insert_of_notMem hs] at hd ⊢
    omega
  · change a < s.card at ha
    have hi := partMem ha
    have ra := rankPart ha
    by_cases ht : part s a ∈ t
    · have r := partRank ht
      simp [byValue,origin,ht,hi,r.1,r.2,ra,markedMem,markDegree,markParity,
        singleMark,hb] at hd ⊢
      omega
    have he : part s a ≠ part t b := fun h => ht (h.symm ▸ hj)
    have h1 := partRank (mem_insert_self (part s a) t)
    have h2 := partRank (mem_insert_of_mem hj (b:=part s a))
    simp only [card_insert_of_notMem ht] at h1 h2
    have d := degreeErase hi
    have d' := degreeInsert ht
    have c := card_pos.mpr ⟨_,hi⟩
    simp [byValue,origin,ht,he,h1.2,h2.2,markedMem,markDegree,markParity,
      singleMark,ra,rb,insert_erase hi,card_erase_of_mem hi,card_insert_of_notMem ht] at hd ⊢
    omega

theorem countExchange : -countTerms q (marked N) markDegree markParity =
    countTerms q (counters N) counterDegree counterParity := by
  rw [survivors valueCancel,survivors counterCancel]
  unfold countTerms
  rw [← sum_neg_distrib]
  refine sum_bij' (fun x _ => removeMark x) (fun x _ => restore x) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hm,hf⟩ := mem_filter.mp hx
    obtain ⟨a,b,_⟩ := markOut x hm ((((valueCancel x hm).2.2).2.1).mp hf)
    exact mem_filter.mpr ⟨a,b⟩
  · intro x hx
    obtain ⟨hm,hf⟩ := mem_filter.mp hx
    obtain ⟨a,b,_⟩ := markIn x hm hf
    exact mem_filter.mpr ⟨a,(((valueCancel _ a).2.2).2.1).mpr b⟩
  · intro x hx
    obtain ⟨hm,hf⟩ := mem_filter.mp hx
    exact (markOut x hm ((((valueCancel x hm).2.2).2.1).mp hf)).2.2.1
  · intro x hx
    exact (markIn x (mem_filter.mp hx).1 (mem_filter.mp hx).2).2.2
  · intro x hx
    obtain ⟨hm,hf⟩ := mem_filter.mp hx
    obtain ⟨_,_,_,d,p⟩ := markOut x hm ((((valueCancel x hm).2.2).2.1).mp hf)
    rw [d, signFlip p,neg_mul]


theorem signedPair (s t : Finset ℕ) :
    weight q s * weight q t = (-1:R)^(s.card+t.card) * q^(degree s+degree t) := by
  rw [pow_add,pow_add]
  unfold degree weight
  ring

theorem denSum : den q N = ∑ s ∈ (range N).powerset, weight q s := by
  unfold den
  simp only [sub_eq_add_neg]
  rw [prod_one_add]
  apply sum_congr rfl
  intro s _
  rw [show (∏ i ∈ s, -(q^(i+1))) = ∏ i ∈ s, (-1:R)*q^(i+1) by simp]
  rw [prod_mul_distrib,prod_const,prod_pow_eq_pow_sum]
  rfl

theorem pairCount (h : q^(N+1) = 0) :
    pairs q N = countTerms q (marked N) markDegree markParity := by
  rw [survivors rankCancel]
  unfold countTerms pairs
  let D := (range N).powerset ×ˢ (range N).powerset
  let E := D.filter (fun z => degree z.1 + degree z.2 ≤ N)
  let G := fun z : Finset ℕ × Finset ℕ => weight q z.1 * weight q z.2 *
    ((z.2.card-z.1.card:ℕ):R)^2
  rw [← sum_product (range N).powerset (range N).powerset G]
  change ∑ z ∈ D, G z = _
  have ge : ∑ z ∈ D, G z = ∑ z ∈ E, G z := by
    symm
    apply sum_filter_of_ne
    rintro ⟨s,t⟩ _ hn
    by_contra he
    exact hn (by simp [G,signedPair,van h (lt_of_not_ge he)])
  rw [ge]
  let A := fun (z : Finset ℕ × Finset ℕ) =>
    range (z.2.card-z.1.card) ×ˢ range (z.2.card-z.1.card)
  let F := fun z : (Finset ℕ × Finset ℕ) × (ℕ × ℕ) =>
    (⟨z.1.1,z.1.2,z.1.1.card+z.2.1,z.1.1.card+z.2.2,0⟩ : Marks)
  have eq : ∑ z ∈ E, G z =
      ∑ y ∈ E.sigma A, weight q y.1.1 * weight q y.1.2 := by
    rw [sum_sigma]
    apply sum_congr rfl
    intro z _
    simp [A,G,pow_two,mul_assoc,mul_comm]
  rw [eq]
  refine sum_bij' (fun z _ => F (z.1,z.2))
    (fun x _ => ⟨(x.s,x.t),x.a-x.s.card,x.b-x.s.card⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨s,t⟩,a,b⟩ hz
    simp only [mem_sigma,E,mem_filter,A,mem_product,mem_range] at hz
    have hm : F ((s,t),a,b) ∈ marked N := by
      simp [F,markedMem,origin,markDegree]
      omega
    exact mem_filter.mpr ⟨hm,(((rankCancel _ hm).2.2).2.1).mpr
      ⟨rfl,Nat.le_add_right _ _,Nat.le_add_right _ _⟩⟩
  · intro x hx
    obtain ⟨hm,hf⟩ := mem_filter.mp hx
    obtain ⟨hz,ha,hb⟩ := (((rankCancel _ hm).2.2).2.1).mp hf
    rw [markedMem] at hm
    simp [origin,hz,markDegree] at hm
    have hs := degreeRange (N:=N) x.s (by omega)
    have ht := degreeRange (N:=N) x.t (by omega)
    simp [E,D,A,hs,ht]
    omega
  · rintro ⟨⟨s,t⟩,a,b⟩ _
    simp [F]
  · intro x hx
    obtain ⟨hm,hf⟩ := mem_filter.mp hx
    obtain ⟨hz,ha,hb⟩ := (((rankCancel _ hm).2.2).2.1).mp hf
    simp [F,Nat.add_sub_of_le ha,Nat.add_sub_of_le hb]
    cases x
    simp_all
  · rintro ⟨⟨s,t⟩,a,b⟩ _
    simp [F,markDegree,markParity,signedPair]


theorem sumImageFilter {X Y : Type} [DecidableEq Y] (D : Finset X) (g : X → Y)
    (hg : Function.Injective g) (p : Y → Prop) [DecidablePred p] (f : Y → R)
    (h : ∀ x ∈ D, ¬p (g x) → f (g x) = 0) :
    ∑ y ∈ (D.image g).filter p, f y = ∑ x ∈ D, f (g x) := by
  rw [sum_filter,sum_image hg.injOn]
  apply sum_congr rfl
  intro x hx
  split
  · rfl
  · exact (h x hx ‹_›).symm

theorem cellPoint (k m : ℕ) (hk : k ≤ N) (hm : m ≤ N) :
    (∑ a ∈ range (2*N), ∑ z ∈ range 2,
      if a < (if z = 0 then 2*m else k) ∧ k%2 = 1 ∧ min k (2*m) ≤ a
      then (-1:R)^z*q^(k*m) else 0) =
    if k%2 = 1 then (2*(m:R)-k)*q^(k*m) else 0 := by
  by_cases o : k%2 = 1
  · rw [sum_comm,sum_range_succ,sum_range_succ]
    simp only [range_zero,sum_empty,zero_add,if_true,one_ne_zero,if_false,pow_zero,pow_one,o,true_and]
    rw [← sum_filter,← sum_filter]
    have ee (a : ℕ) (ha : a ≤ 2*N) : (range (2*N)).filter
        (fun i => i < a ∧ min k (2*m) ≤ i) = Ico (min k (2*m)) a := by
      ext
      simp
      omega
    rw [ee (2*m) (by omega),ee k (by omega)]
    simp only [sum_const,nsmul_eq_mul,Nat.card_Ico,one_mul,neg_one_mul]
    rw [Nat.cast_sub (min_le_right _ _),Nat.cast_sub (min_le_left _ _)]
    push_cast
    ring
  simp [o]

theorem countCells (h : q^(N+1) = 0) :
    countTerms q (cells N) cellDegree Cell.tag = f q N := by
  rw [survivors cellCancel,gridFormula h]
  let D := (Icc 1 N ×ˢ Icc 1 N) ×ˢ range (2*N) ×ˢ range 2
  let g := fun z : (ℕ × ℕ) × ℕ × ℕ => (⟨z.1.1,z.1.2,z.2.1,z.2.2⟩ : Cell)
  have gi : Function.Injective g := by
    rintro ⟨⟨k,m⟩,a,z⟩ ⟨⟨l,n⟩,b,r⟩
    simp [g]
    tauto
  let w := fun x : Cell => (-1:R)^x.tag*q^(cellDegree x)
  let A := fun x : Cell => x.a < (if x.tag = 0 then 2*x.m else x.k) ∧
    x.k%2 = 1 ∧ min x.k (2*x.m) ≤ x.a
  have e : countTerms q ((cells N).filter (fun x => reflectCell x = x)) cellDegree Cell.tag =
      ∑ z ∈ D, if A (g z) then w (g z) else 0 := by
    unfold countTerms
    rw [sum_filter]
    unfold cells
    rw [sum_filter,sum_image gi.injOn]
    apply sum_congr rfl
    rintro ⟨⟨k,m⟩,a,z⟩ hz
    simp only [g,w,A,cellDegree,reflectCell]
    by_cases d : k*m ≤ N
    · by_cases o : k%2 = 0
      · simp [o]
        omega
      · by_cases b : a < min k (2*m)
        · have hz1 : z < 2 := mem_range.mp (mem_product.mp (mem_product.mp hz).2).2
          rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl <;>
            simp [o,b,d,show ¬(k ≤ a ∨ 2*m ≤ a) by omega]
        simp [b,d,show k%2 = 1 by omega,show min k (2*m) ≤ a by omega]
    · simp [d,van h (lt_of_not_ge d)]
  rw [e]
  simp only [D,sum_product,A,g,w,cellDegree]
  let G := fun k m : ℕ => (2*(m:R)-k)*q^(k*m)
  have a : (∑ k ∈ Icc 1 N, ∑ m ∈ Icc 1 N, ∑ a ∈ range (2*N), ∑ z ∈ range 2,
      if a < (if z = 0 then 2*m else k) ∧ k%2 = 1 ∧ min k (2*m) ≤ a
      then (-1:R)^z*q^(k*m) else 0) =
      ∑ k ∈ (Icc 1 N).filter (fun k => k%2 = 1), ∑ m ∈ Icc 1 N, G k m := by
    rw [sum_filter]
    apply sum_congr rfl
    intro k hk
    rw [ite_sum_zero]
    apply sum_congr rfl
    intro m hm
    exact cellPoint k m (mem_Icc.mp hk).2 (mem_Icc.mp hm).2
  rw [a]
  let U := ((Icc 1 N).filter (fun k => k%2 = 1)) ×ˢ Icc 1 N
  let V := range N ×ˢ range N
  let P := fun z : ℕ × ℕ => G z.1 z.2
  let Q := fun z : ℕ × ℕ => grid q z.1 z.2
  rw [← sum_product _ _ P,← sum_product _ _ Q]
  change ∑ z ∈ U, P z = ∑ z ∈ V, Q z
  have b : ∑ z ∈ V, Q z = ∑ z ∈ V.filter (fun z => (2*z.1+1)*(z.2+1) ≤ N), Q z := by
    symm
    apply sum_filter_of_ne
    intro z _ hz
    by_contra hn
    exact hz (by simp [Q,grid,van h (lt_of_not_ge hn)])
  have c : ∑ z ∈ U, P z = ∑ z ∈ U.filter (fun z => z.1*z.2 ≤ N), P z := by
    symm
    apply sum_filter_of_ne
    intro z _ hz
    by_contra hn
    exact hz (by simp [P,G,van h (lt_of_not_ge hn)])
  rw [b,c]
  refine sum_bij' (fun z _ => (z.1/2,z.2-1)) (fun z _ => (2*z.1+1,z.2+1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k,m⟩ hz
    simp [U] at hz
    have l := Nat.mul_le_mul_left k (show 1 ≤ m by omega)
    simp [V,show 2*(k/2)+1 = k by omega,show m-1+1 = m by omega]
    omega
  · rintro ⟨i,j⟩ hz
    simp [V] at hz
    have l := Nat.mul_le_mul_left (2*i+1) (show 1 ≤ j+1 by omega)
    simp [U]
    omega
  · rintro ⟨k,m⟩ hz
    simp [U] at hz
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · rintro ⟨i,j⟩ _
    exact Prod.ext (by dsimp; omega) rfl
  · rintro ⟨k,m⟩ hz
    simp [U] at hz
    have u : 2*(k/2)+1 = k := by omega
    have v : m-1+1 = m := by omega
    unfold P Q G grid
    have e : (2: R)*((k/2:ℕ):R)+1 = (k:R) := by rw [← Nat.cast_ofNat (n:=2),← Nat.cast_mul,← Nat.cast_one,← Nat.cast_add,u]
    have d : ((m-1:ℕ):R)+1 = (m:R) := by
      have h := congrArg (fun n : ℕ => (n:R)) v
      simpa using h
    simp only [u,v,e]
    rw [show (2:R)*((m-1:ℕ):R)+2 = 2*m by linear_combination 2*d]


theorem getPivot (n : ℕ) (B U : Finset ℕ) (hu : U ⊆ range n) :
    let i := pivot n B U
    i ≤ n ∧ (∀ p < i, p ∈ B) ∧ (∀ r ∈ U, r+1 ≤ n-i) ∧
    (i < n → i ∉ B ∨ n-i-1 ∈ U) := by
  let A := insert n ((range n \ B) ∪ U.image (fun r => n-(r+1)))
  let i := pivot n B U
  have hi : i ∈ A := min'_mem _ _
  have lo (j : ℕ) (hj : j ∈ A) : i ≤ j := min'_le _ _ hj
  have ih := lo n (mem_insert_self _ _)
  refine ⟨ih,?_,?_,?_⟩
  · intro p hp
    by_contra h
    have := lo p (by simp [A,h,show p < n by omega])
    omega
  · intro r hr
    have := lo (n-(r+1)) (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hr)))
    have h := mem_range.mp (hu hr)
    omega
  · intro h
    simp only [A,mem_insert,mem_union,mem_sdiff,mem_range,mem_image] at hi
    rcases hi with e|⟨_,e⟩|⟨r,hr,e⟩
    · omega
    · exact Or.inl e
    · have h' := mem_range.mp (hu hr)
      exact Or.inr (by rwa [show n-i-1 = r by omega])

theorem pivotEq {n i : ℕ} {B U : Finset ℕ} (hi : i < n)
    (hB : ∀ p < i, p ∈ B) (hU : ∀ r ∈ U, r+1 ≤ n-i)
    (he : i ∉ B ∨ n-i-1 ∈ U) : pivot n B U = i := by
  unfold pivot
  apply le_antisymm
  · apply min'_le
    rcases he with e|e
    · simp [hi,e]
    · simp only [mem_insert,mem_union,mem_image]
      exact Or.inr (Or.inr ⟨n-i-1,e,by omega⟩)
  · apply le_min'
    intro a ha
    simp only [mem_insert,mem_union,mem_sdiff,mem_range,mem_image] at ha
    rcases ha with rfl|⟨_,h⟩|⟨r,hr,rfl⟩
    · omega
    · exact le_of_not_gt (fun l => h (hB _ l))
    · have := hU r hr
      omega

theorem shiftUp {n i : ℕ} {B : Finset ℕ} (hB : B.card = n)
    (lo : ∀ p < i, p ∈ B) :
    let C := shiftPositions B i true
    C.card = n ∧ (∀ p < i, p ∈ C) ∧ i ∉ C ∧
      shiftPositions C i false = B ∧ ∑ p ∈ C, p = (∑ p ∈ B, p)+(n-i) := by
  let f := fun p : ℕ => if p < i then p else p+1
  let C := shiftPositions B i true
  have he : C = B.image f := by simp [C,shiftPositions,f]
  have hf : Function.Injective f := by
    intro a b hab
    unfold f at hab
    split_ifs at hab <;> omega
  dsimp only
  rw [show shiftPositions B i true = B.image f from he]
  refine ⟨by rw [card_image_of_injective _ hf,hB],?_,?_,?_,?_⟩
  · intro p hp
    exact mem_image.mpr ⟨p,lo p hp,by simp [f,hp]⟩
  · intro h
    obtain ⟨a,_,e⟩ := mem_image.mp h
    simp [f] at e
    split at e <;> omega
  · unfold shiftPositions
    rw [image_image]
    ext p
    simp only [mem_image,Function.comp_apply]
    constructor
    · rintro ⟨a,ha,h⟩
      have e : (if f a < i then f a else if false then f a+1 else f a-1) = a := by
        simp [f]
        split_ifs <;> omega
      exact (e.symm.trans h) ▸ ha
    · intro hp
      refine ⟨p,hp,?_⟩
      simp [f]
      split_ifs <;> omega
  · rw [sum_image hf.injOn]
    have h : range i ⊆ B := fun a ha => lo _ (mem_range.mp ha)
    have t : B.filter (fun a => a < i) = range i := by
      ext a
      simp [and_iff_right_of_imp (lo a)]
    have c := card_filter_add_card_filter_not (s:=B) (fun a => a < i)
    rw [t,card_range,hB] at c
    have z : ∑ p ∈ B, f p = ∑ p ∈ B, (p + if ¬p < i then 1 else 0) := by
      apply sum_congr rfl
      intro p _
      unfold f
      split_ifs <;> omega
    have ec : (∑ p ∈ B, if ¬p < i then 1 else 0) = n-i := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact Nat.eq_sub_of_add_eq (by rw [add_comm]; exact c)
    rw [z,sum_add_distrib,ec]

theorem shiftDown {n i : ℕ} {B : Finset ℕ} (hB : B.card = n)
    (lo : ∀ p < i, p ∈ B) (gap : i ∉ B) :
    let C := shiftPositions B i false
    C.card = n ∧ (∀ p < i, p ∈ C) ∧ shiftPositions C i true = B ∧
      (∑ p ∈ C, p)+(n-i) = ∑ p ∈ B, p := by
  let C := shiftPositions B i false
  let f := fun p : ℕ => if p < i then p else p-1
  have he : C = B.image f := by simp [C,shiftPositions,f]
  have hf : Set.InjOn f B := by
    intro a ha b hb hab
    have a' : a ≠ i := fun e => gap (e ▸ ha)
    have b' : b ≠ i := fun e => gap (e ▸ hb)
    unfold f at hab
    split_ifs at hab <;> omega
  have c : C.card = n := by rw [he,card_image_of_injOn hf,hB]
  have l : ∀ p < i, p ∈ C := fun p hp => mem_image.mpr ⟨p,lo p hp,by simp [hp]⟩
  have e : shiftPositions C i true = B := by
    rw [he]
    unfold shiftPositions
    rw [image_image]
    apply eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨a,ha,h⟩ := mem_image.mp hp
      have a' : a ≠ i := fun e => gap (e ▸ ha)
      have a'' : p = a := by
        simp [f] at h
        split_ifs at h <;> omega
      exact a'' ▸ ha
    · rw [← image_image,← he]
      exact (hB.trans (shiftUp c l).1.symm).le
  have s := ((shiftUp c l).2.2).2.2
  rw [e] at s
  exact ⟨c,l,e,s.symm⟩


theorem occupiedMem {x : Layer} {p : ℕ} (hs : x.s ⊆ range N) :
    p ∈ occupied N x ↔ (p < N ∧ N-1-p ∉ x.s) ∨
      (N < p ∧ p-(N+1) ∈ x.t) ∨ (p = N ∧ x.t.card = x.s.card+x.k) := by
  simp only [occupied,mem_union,mem_image,mem_sdiff,mem_range]
  constructor
  · rintro ((⟨i,⟨hi,h⟩,rfl⟩|⟨i,h,rfl⟩)|h)
    · exact Or.inl ⟨by omega,by rwa [show N-1-(N-1-i) = i by omega]⟩
    · exact Or.inr (Or.inl ⟨by omega,by simpa using h⟩)
    · by_cases a : x.t.card = x.s.card+x.k
      · exact Or.inr (Or.inr ⟨by simpa [a] using h,a⟩)
      · simp [a] at h
  · rintro (⟨h,h'⟩|⟨h,h'⟩|⟨rfl,h⟩)
    · exact Or.inl (Or.inl ⟨N-1-p,⟨by omega,h'⟩,by omega⟩)
    · exact Or.inl (Or.inr ⟨p-(N+1),h',by omega⟩)
    · simp [h]

theorem readLaw (x : Layer) (hs : x.s ⊆ range N) :
    readLeft N (occupied N x) = x.s ∧ readRight N (occupied N x) = x.t := by
  constructor
  · ext i
    simp only [readLeft,mem_filter,mem_range,occupiedMem hs]
    constructor
    · rintro ⟨hi,h⟩
      by_contra e
      exact h (Or.inl ⟨by omega,by rwa [show N-1-(N-1-i) = i by omega]⟩)
    · intro e
      have hi := mem_range.mp (hs e)
      refine ⟨hi,?_⟩
      rintro (⟨_,a⟩|⟨a,_⟩|⟨a,_⟩)
      · rw [show N-1-(N-1-i) = i by omega] at a
        exact a e
      · omega
      · omega
  · ext i
    simp only [readRight,mem_image,mem_filter,occupiedMem hs]
    constructor
    · rintro ⟨p,⟨h,hp⟩,rfl⟩
      rcases h with ⟨a,_⟩|⟨_,a⟩|⟨a,_⟩
      · omega
      · exact a
      · omega
    · intro h
      exact ⟨N+1+i,⟨Or.inr (Or.inl ⟨by omega,by simpa using h⟩),by omega⟩,by omega⟩

theorem boardData (B : Finset ℕ) (N : ℕ) :
    let s := readLeft N B
    let t := readRight N B
    (∀ p, p ∈ B ↔ (p < N ∧ N-1-p ∉ s) ∨
      (N < p ∧ p-(N+1) ∈ t) ∨ (p = N ∧ N ∈ B)) ∧
    B.card + s.card = N + t.card + (if N ∈ B then 1 else 0) ∧
    (∑ p ∈ B, p) + tri N + N*s.card =
      degree s + degree t + N*t.card + N*(if N ∈ B then 1 else 0) + N*N := by
  let s := readLeft N B
  let t := readRight N B
  let L := (range N \ s).image (fun i => N-1-i)
  let T := t.image (fun i => N+1+i)
  let M : Finset ℕ := if N ∈ B then {N} else ∅
  have eq (p : ℕ) : p ∈ B ↔ (p < N ∧ N-1-p ∉ s) ∨
      (N < p ∧ p-(N+1) ∈ t) ∨ (p = N ∧ N ∈ B) := by
    simp only [s,t,readLeft,readRight,mem_filter,mem_range,mem_image]
    constructor
    · intro e
      rcases lt_trichotomy p N with h|h|h
      · exact Or.inl ⟨h,fun a => a.2 (by rwa [show N-1-(N-1-p) = p by omega])⟩
      · exact Or.inr (Or.inr ⟨h,h ▸ e⟩)
      · exact Or.inr (Or.inl ⟨h,⟨p,⟨e,h⟩,rfl⟩⟩)
    · rintro (⟨h,e⟩|⟨h,p',⟨e,h'⟩,a⟩|⟨rfl,h⟩)
      · by_contra z
        exact e ⟨by omega,by rwa [show N-1-(N-1-p) = p by omega]⟩
      · rwa [show p = p' by omega]
      · exact h
  have ltL {p : ℕ} (h : p ∈ L) : p < N := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have := mem_range.mp (mem_sdiff.mp hi).1
    omega
  have gtT {p : ℕ} (h : p ∈ T) : N < p := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    omega
  have eqM {p : ℕ} (h : p ∈ M) : p = N := by
    by_cases e : N ∈ B <;> simp [M,e] at h
    exact h
  have e : B = (L ∪ T) ∪ M := by
    ext p
    rw [eq]
    simp only [L,T,M,mem_union,mem_image,mem_sdiff,mem_range]
    constructor
    · rintro (⟨h,h'⟩|⟨h,h'⟩|⟨rfl,h⟩)
      · exact Or.inl (Or.inl ⟨N-1-p,⟨by omega,h'⟩,by omega⟩)
      · exact Or.inl (Or.inr ⟨p-(N+1),h',by omega⟩)
      · simp [h]
    · rintro ((⟨i,⟨hi,h⟩,rfl⟩|⟨i,h,rfl⟩)|h)
      · exact Or.inl ⟨by omega,by rwa [show N-1-(N-1-i) = i by omega]⟩
      · exact Or.inr (Or.inl ⟨by omega,by simpa using h⟩)
      · by_cases a : N ∈ B
        · exact Or.inr (Or.inr ⟨by simpa [a] using h,a⟩)
        · simp [a] at h
  have h1 : Disjoint L T := disjoint_left.mpr fun _ h g => (ltL h).not_gt (gtT g)
  have h2 : Disjoint (L ∪ T) M := by
    apply disjoint_left.mpr
    intro p h g
    have a := eqM g
    rcases mem_union.mp h with h|h
    · exact (ltL h).ne a
    · exact (gtT h).ne a.symm
  have il : Set.InjOn (fun i => N-1-i) (↑(range N \ s) : Set ℕ) := by
    intro a ha b hb h
    have h1 := mem_range.mp (mem_sdiff.mp ha).1
    have h2 := mem_range.mp (mem_sdiff.mp hb).1
    dsimp at h
    omega
  have it : Function.Injective (fun i => N+1+i) := by intro a b h; dsimp at h; omega
  have hs : s ⊆ range N := filter_subset _ _
  have cs := cardBound hs
  have cl : L.card = N-s.card := by
    unfold L
    rw [card_image_of_injOn il,card_sdiff_of_subset hs,card_range]
  have ct : T.card = t.card := card_image_of_injective _ it
  have cm : M.card = if N ∈ B then 1 else 0 := by by_cases a : N ∈ B <;> simp [M,a]
  refine ⟨eq,?_,?_⟩
  · change B.card + s.card = N + t.card + (if N ∈ B then 1 else 0)
    rw [show B.card = (L ∪ T ∪ M).card from congrArg Finset.card e,card_union_of_disjoint h2,card_union_of_disjoint h1,cl,ct,cm]
    omega
  have sl : (∑ p ∈ L, p) + tri N = N*(N-s.card) + degree s := by
    have d : ∀ n, degree (range n) = tri n := by
      intro n
      induction n with
      | zero => simp [degree,tri]
      | succ n ih => rw [degree,sum_range_succ,triStep,← ih]; rfl
    have a : (∑ i ∈ range N \ s, (i+1)) + degree s = tri N := by
      rw [← d N,degree,degree, sum_sdiff hs]
    have b : (∑ p ∈ L, p) + (∑ i ∈ range N \ s, (i+1)) = N*(N-s.card) := by
      unfold L
      rw [sum_image il,← sum_add_distrib]
      have ee : ∑ i ∈ range N \ s, (N-1-i+(i+1)) = ∑ _i ∈ range N \ s, N := by
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp (mem_sdiff.mp hi).1
        omega
      rw [ee,sum_const,nsmul_eq_mul,card_sdiff_of_subset hs,card_range,mul_comm]
      rfl
    omega
  have st : ∑ p ∈ T, p = degree t + N*t.card := by
    unfold T degree
    rw [sum_image it.injOn]
    simp [sum_add_distrib,mul_comm,add_comm]
    ring
  have sm : ∑ p ∈ M, p = N*(if N ∈ B then 1 else 0) := by
    by_cases a : N ∈ B <;> simp [M,a]
  change (∑ p ∈ B, p) + tri N + N*s.card = degree s + degree t + N*t.card + N*(if N ∈ B then 1 else 0) + N*N
  rw [show (∑ p ∈ B, p) = (∑ p ∈ L, p) + (∑ p ∈ T, p) + ∑ p ∈ M, p by rw [e,sum_union h2,sum_union h1],st,sm]
  have z : N*(N-s.card) + N*s.card = N*N := by rw [← mul_add,Nat.sub_add_cancel cs]
  omega


theorem boardLaw (B : Finset ℕ) (N : ℕ) :
    (∑ p ∈ B, p) + tri N =
      degree (readLeft N B) + degree (readRight N B) + N*B.card := by
  obtain ⟨_,c,d⟩ := boardData B N
  have z := congrArg (fun p => N*p) c
  simp only [Nat.mul_add] at z
  omega

theorem decode (B : Finset ℕ) (N k j a b : ℕ) (u : Finset ℕ)
    (hc : B.card = N+k+1) :
    let y := (⟨readLeft N B,readRight N B,u,k,j,a,b⟩ : Layer)
    occupied N y = B ∧
      (y.t.card = y.s.card + k ∨ y.t.card = y.s.card + k + 1) := by
  obtain ⟨e,c,_⟩ := boardData B N
  let y := (⟨readLeft N B,readRight N B,u,k,j,a,b⟩ : Layer)
  have hs : y.s ⊆ range N := filter_subset _ _
  have t : y.t.card = y.s.card + k ↔ N ∈ B := by
    dsimp only [y] at c ⊢
    rw [hc] at c
    by_cases a : N ∈ B <;> simp [a] at c ⊢ <;> omega
  constructor
  · ext p
    rw [occupiedMem hs,e p]
    change (_ ∨ _ ∨ (p = N ∧ y.t.card = y.s.card+k)) ↔ _
    rw [t]
  · change (readRight N B).card = (readLeft N B).card+k ∨ (readRight N B).card = (readLeft N B).card+k+1
    rw [hc] at c
    split at c <;> omega

theorem encode (x : Layer) (hx : x ∈ layers N) :
    (occupied N x).card = N+x.k+1 ∧
    (∑ p ∈ occupied N x, p) + tri N = degree x.s + degree x.t + N*(N+x.k+1) ∧
    readLeft N (occupied N x) = x.s ∧ readRight N (occupied N x) = x.t := by
  obtain ⟨_,_,_,_,hd,he⟩ := (layerMem x).mp hx
  unfold layerDegree at he
  have hs := degreeRange (N:=N) x.s (by omega)
  obtain ⟨l,r⟩ := readLaw x hs
  have c := (boardData (occupied N x) N).2.1
  rw [l,r] at c
  have t : N ∈ occupied N x ↔ x.t.card = x.s.card+x.k := by
    rw [occupiedMem hs]
    simp
  have h : (occupied N x).card = N+x.k+1 := by
    by_cases a : N ∈ occupied N x
    · rw [if_pos a] at c
      have := t.mp a
      omega
    · rw [if_neg a] at c
      have := mt t.mpr a
      omega
  have z := boardLaw (occupied N x) N
  rw [l,r,h] at z
  exact ⟨h,z,l,r⟩

theorem slideFixed (x : Layer) (hx : x ∈ layers N) :
    pivot (N+x.k+1) (occupied N x) x.u = N+x.k+1 ↔ staircase x := by
  let n := N+x.k+1
  let B := occupied N x
  have h := (layerMem x).mp hx
  have hu := degreeRange (N:=n) x.u (by unfold n; unfold layerDegree at h; omega)
  obtain ⟨c,_,l,r⟩ := encode x hx
  obtain ⟨_,lo,up,_⟩ := getPivot n B x.u hu
  constructor
  · intro e
    change pivot n B x.u = n at e
    rw [e] at lo up
    have f : B = range n := by
      symm
      apply eq_of_subset_of_card_le
      · exact fun p hp => lo p (mem_range.mp hp)
      · rw [card_range]; exact c.le
    have u : x.u = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have := up i hi
      omega
    change readLeft N B = x.s at l
    change readRight N B = x.t at r
    rw [f] at l r
    refine ⟨l.symm.trans ?_,r.symm.trans ?_,u⟩
    · ext i
      simp [readLeft,n]
      omega
    · ext i
      simp only [readRight,mem_image,mem_filter,mem_range,n]
      constructor
      · rintro ⟨p,⟨h,g⟩,rfl⟩
        omega
      · intro hi
        exact ⟨N+1+i,⟨by omega,by omega⟩,by omega⟩
  · rintro ⟨s,t,u⟩
    have hs : x.s ⊆ range N := by simp [s]
    have eq : range n \ occupied N x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      have := mem_range.mp a
      rw [occupiedMem hs,s,t,card_empty,card_range] at b
      simp only [n] at *
      simp at b
      omega
    change pivot n (occupied N x) x.u = n
    simp [pivot,eq,u]


theorem slideCancel : Cancels (layers N) layerDegree layerParity (slide N) staircase := by
  intro x hx
  obtain ⟨hj,ha,hb,hk,hd,hw⟩ := (layerMem x).mp hx
  obtain ⟨c,w,l,r⟩ := encode x hx
  let n := N+x.k+1
  let B := occupied N x
  let i := pivot n B x.u
  let p := n-i-1
  have hu := degreeRange (N:=n) x.u (by unfold n; unfold layerDegree at hw; omega)
  obtain ⟨hi,lo,up,stop⟩ := getPivot n B x.u hu
  by_cases eq : i = n
  · have h : slide N x = x := by simp [slide,show pivot n B x.u = n from eq,n,B]
    rw [h]
    exact ⟨hx,h,rfl,iff_of_true rfl ((slideFixed x hx).mp eq),fun e => (e rfl).elim⟩
  have lt : i < n := lt_of_le_of_ne hi eq
  have nf : ¬staircase x := fun h => eq ((slideFixed x hx).mpr h)
  have de : p+1 = n-i := by unfold p; omega
  have sl : slide N x =
      ⟨readLeft N (shiftPositions B i (decide (p ∈ x.u))),
        readRight N (shiftPositions B i (decide (p ∈ x.u))),
        if p ∈ x.u then x.u.erase p else insert p x.u,x.k,x.j,x.a,x.b⟩ := by
    unfold slide
    exact if_neg eq
  by_cases hp : p ∈ x.u
  · let C := shiftPositions B i true
    let v := x.u.erase p
    let y : Layer := ⟨readLeft N C,readRight N C,v,x.k,x.j,x.a,x.b⟩
    have sy : slide N x = y := by rw [sl]; simp [hp,y,C,v]
    obtain ⟨cc,cl,gap,rev,sw⟩ := shiftUp c lo
    obtain ⟨occ,card⟩ := decode C N x.k x.j x.a x.b v cc
    have py : pivot n C v = i :=
      pivotEq lt cl (fun a h => up a (mem_erase.mp h).2) (Or.inl gap)
    have d := degreeErase hp
    have z := boardLaw C N
    rw [cc] at z
    have wd : layerDegree y = layerDegree x := by
      simp only [layerDegree,y,v]
      change (∑ p ∈ B, p) + tri N = _ at w
      change (∑ p ∈ C, p) = (∑ p ∈ B, p) + (n-i) at sw
      omega
    have ym : y ∈ layers N := (layerMem y).mpr ⟨hj,ha,hb,hk,card,wd.trans_le hw⟩
    have ne : y ≠ x := by
      intro h
      have he : v = x.u := congrArg Layer.u h
      have h1 : p ∈ v := by rw [he]; exact hp
      exact notMem_erase p x.u h1
    have backY : slide N y = x := by
      unfold slide
      dsimp only
      rw [occ]
      change (if pivot n C v = n then y else _) = x
      rw [py,if_neg eq]
      change (⟨readLeft N (shiftPositions C i (decide (p ∈ v))),
        readRight N (shiftPositions C i (decide (p ∈ v))),
        if p ∈ v then v.erase p else insert p v,x.k,x.j,x.a,x.b⟩ : Layer) = x
      have nv : p ∉ v := notMem_erase _ _
      rw [if_neg nv,decide_eq_false nv,rev]
      simp only [v,insert_erase hp,l,r]
    rw [sy]
    refine ⟨ym,backY,wd,iff_of_false ne nf,fun _ => ?_⟩
    have h := card_pos.mpr ⟨_,hp⟩
    simp only [layerParity,y,v,card_erase_of_mem hp]
    omega
  · let C := shiftPositions B i false
    let v := insert p x.u
    let y : Layer := ⟨readLeft N C,readRight N C,v,x.k,x.j,x.a,x.b⟩
    have sy : slide N x = y := by rw [sl]; simp [hp,y,C,v]
    obtain ⟨cc,cl,rev,sw⟩ := shiftDown c lo ((stop lt).resolve_right hp)
    obtain ⟨occ,card⟩ := decode C N x.k x.j x.a x.b v cc
    have py : pivot n C v = i := by
      refine pivotEq lt cl ?_ (Or.inr (mem_insert_self _ _))
      intro a h
      rcases mem_insert.mp h with rfl|h
      · exact de.le
      · exact up _ h
    have d := degreeInsert hp
    have z := boardLaw C N
    rw [cc] at z
    have wd : layerDegree y = layerDegree x := by
      simp only [layerDegree,y,v]
      change (∑ p ∈ B, p) + tri N = _ at w
      change (∑ p ∈ C, p) + (n-i) = (∑ p ∈ B, p) at sw
      omega
    have ym : y ∈ layers N := (layerMem y).mpr ⟨hj,ha,hb,hk,card,wd.trans_le hw⟩
    have ne : y ≠ x := by
      intro h
      have he : v = x.u := congrArg Layer.u h
      exact hp (he ▸ mem_insert_self _ _)
    have backY : slide N y = x := by
      unfold slide
      dsimp only
      rw [occ]
      change (if pivot n C v = n then y else _) = x
      rw [py,if_neg eq]
      change (⟨readLeft N (shiftPositions C i (decide (p ∈ v))),
        readRight N (shiftPositions C i (decide (p ∈ v))),
        if p ∈ v then v.erase p else insert p v,x.k,x.j,x.a,x.b⟩ : Layer) = x
      have nv : p ∈ v := mem_insert_self _ _
      rw [if_pos nv,decide_eq_true nv,rev]
      simp only [v,erase_insert hp,l,r]
    rw [sy]
    refine ⟨ym,backY,wd,iff_of_false ne nf,fun _ => ?_⟩
    simp only [layerParity,y,v,card_insert_of_notMem hp]
    omega


theorem layerWeight (h : q^(N+1) = 0) :
    -den q N * pairs q N = countTerms q (layers N) layerDegree layerParity := by
  rw [survivors layerCancel,denSum,pairs,neg_mul]
  let D := (range N).powerset ×ˢ (range N).powerset ×ˢ (range N).powerset
  let E := D.filter (fun z => degree z.2.1+degree z.2.2+degree z.1 ≤ N)
  let G := fun z : Finset ℕ × Finset ℕ × Finset ℕ =>
    -(weight q z.1 * (weight q z.2.1 * weight q z.2.2 *
    ((z.2.2.card-z.2.1.card:ℕ):R)^2))
  have ge : -((∑ u ∈ (range N).powerset, weight q u) *
      ∑ s ∈ (range N).powerset, ∑ t ∈ (range N).powerset,
        weight q s * weight q t * ((t.card-s.card:ℕ):R)^2) = ∑ z ∈ E, G z := by
    rw [sum_mul,← sum_neg_distrib]
    simp only [mul_sum,← sum_neg_distrib]
    have ex : (∑ u ∈ (range N).powerset, ∑ s ∈ (range N).powerset, ∑ t ∈ (range N).powerset,
        -(weight q u * (weight q s*weight q t*((t.card-s.card:ℕ):R)^2))) =
        ∑ z ∈ D, G z := by simp only [D,G,sum_product]
    rw [ex]
    change ∑ z ∈ D, G z = _
    symm
    apply sum_filter_of_ne
    rintro ⟨u,s,t⟩ _ hn
    by_contra he
    change ¬(degree s+degree t+degree u ≤ N) at he
    have e : weight q u * (weight q s * weight q t) =
        (-1:R)^(s.card+t.card+u.card)*q^(degree s+degree t+degree u) := by
      rw [mul_comm,signedPair,pow_add,pow_add]
      unfold weight degree
      ring
    exact hn (by simp only [G,← mul_assoc (weight q u) (weight q s * weight q t),e,van h (lt_of_not_ge he),mul_zero,zero_mul,neg_zero])
  rw [ge]
  let A := fun z : Finset ℕ × Finset ℕ × Finset ℕ =>
    range (z.2.2.card-z.2.1.card) ×ˢ range (z.2.2.card-z.2.1.card)
  let F := fun z : Finset ℕ × Finset ℕ × Finset ℕ =>
    fun a b : ℕ => (⟨z.2.1,z.2.2,z.1,z.2.2.card-z.2.1.card,z.2.2.card-z.2.1.card,a,b⟩ : Layer)
  have eq : ∑ z ∈ E, G z = ∑ y ∈ E.sigma A,
      -(weight q y.1.1 * (weight q y.1.2.1 * weight q y.1.2.2)) := by
    rw [sum_sigma]
    apply sum_congr rfl
    intro z _
    simp [A,G,pow_two,mul_assoc,mul_comm,mul_left_comm]
  rw [eq]
  unfold countTerms
  refine sum_bij' (fun z _ => F z.1 z.2.1 z.2.2)
    (fun x _ => ⟨(x.u,x.s,x.t),x.a,x.b⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨u,s,t⟩,a,b⟩ hz
    simp only [mem_sigma,E,mem_filter,A,mem_product,mem_range] at hz
    have hm : F (u,s,t) a b ∈ layers N := by
      simp [F,layerMem,layerDegree]
      omega
    exact mem_filter.mpr ⟨hm,(((layerCancel _ hm).2.2).2.1).mpr (by simp [F]; omega)⟩
  · intro x hx
    obtain ⟨hm,hf⟩ := mem_filter.mp hx
    have e := (((layerCancel _ hm).2.2).2.1).mp hf
    rw [layerMem] at hm
    unfold layerDegree at hm
    have hs := degreeRange (N:=N) x.s (by omega)
    have ht := degreeRange (N:=N) x.t (by omega)
    have hu := degreeRange (N:=N) x.u (by omega)
    simp [E,D,A,hs,ht,hu]
    omega
  · rintro ⟨⟨u,s,t⟩,a,b⟩ _
    rfl
  · intro x hx
    obtain ⟨hm,hf⟩ := mem_filter.mp hx
    have e := (((layerCancel _ hm).2.2).2.1).mp hf
    rw [layerMem] at hm
    have a : x.t.card-x.s.card = x.j := by omega
    have b : x.j = x.k := by omega
    simp [F,a,b]
    cases x
    simp_all
  · rintro ⟨⟨u,s,t⟩,a,b⟩ hz
    simp only [mem_sigma,E,mem_filter,A,mem_product,mem_range] at hz
    have e : (t.card-s.card+1+u.card+(s.card+t.card+u.card))%2 = 1 := by omega
    simp only [F,layerParity,layerDegree,signFlip (R:=R) e]
    rw [signedPair,pow_add (-1:R) (s.card+t.card),pow_add q (degree s+degree t)]
    unfold weight degree
    ring

theorem staircaseDegree (k : ℕ) : degree (range k) = tri k := by
  induction k with
  | zero => simp [tri,degree]
  | succ k ih => rw [degree,sum_range_succ,triStep,← ih]; rfl

theorem layerNum (h : q^(N+1) = 0) :
    countTerms q (layers N) layerDegree layerParity = num q N := by
  rw [survivors slideCancel]
  let D := (range N).filter (fun i => tri (i+1) ≤ N)
  let A := fun i : ℕ => (range (i+1)).sigma (fun j => range (j+1) ×ˢ range (j+1))
  let F := fun i j a b : ℕ => (⟨∅,range (i+1),∅,i+1,j+1,a,b⟩ : Layer)
  let G := fun i : ℕ => (-1:R)^i * (sq (i+1):R) * q^tri (i+1)
  have ge : num q N = ∑ i ∈ D, G i := by
    symm
    apply sum_filter_of_ne
    intro i _ hi
    by_contra he
    exact hi (by simp [G,van h (lt_of_not_ge he)])
  rw [ge]
  have eq : ∑ i ∈ D, G i = ∑ y ∈ D.sigma A, (-1:R)^y.1 * q^tri (y.1+1) := by
    rw [sum_sigma]
    apply sum_congr rfl
    intro i _
    simp [A,G,OMA.S_mo_457286_c2.sq,pow_two,mul_sum,mul_assoc,mul_comm]
  rw [eq]
  unfold countTerms
  symm
  refine sum_bij' (fun z _ => F z.1 z.2.1 z.2.2.1 z.2.2.2)
    (fun x _ => ⟨x.k-1,x.j-1,x.a,x.b⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j,a,b⟩ hz
    simp only [mem_sigma,D,A,mem_filter,mem_product,mem_range] at hz
    have hm : F i j a b ∈ layers N := by
      simp [F,layerMem,layerDegree,staircaseDegree,show degree ∅ = 0 by simp [degree]]
      omega
    exact mem_filter.mpr ⟨hm,(((slideCancel _ hm).2.2).2.1).mpr ⟨rfl,rfl,rfl⟩⟩
  · intro x hx
    obtain ⟨hm,hf⟩ := mem_filter.mp hx
    obtain ⟨s,t,u⟩ := (((slideCancel _ hm).2.2).2.1).mp hf
    rw [layerMem] at hm
    have k : 0 < x.k := by omega
    have g := triGe x.k
    simp [layerDegree,s,t,u,staircaseDegree,show degree ∅ = 0 by simp [degree]] at hm
    simp [D,A,show x.k-1+1 = x.k by omega,show x.j-1+1 = x.j by omega]
    omega
  · rintro ⟨i,j,a,b⟩ _
    simp [F]
  · intro x hx
    obtain ⟨hm,hf⟩ := mem_filter.mp hx
    obtain ⟨s,t,u⟩ := (((slideCancel _ hm).2.2).2.1).mp hf
    rw [layerMem] at hm
    simp [F,show x.k-1+1 = x.k by omega,show x.j-1+1 = x.j by omega]
    cases x
    simp_all
  · rintro ⟨i,j,a,b⟩ _
    simp [F,layerParity,layerDegree,staircaseDegree,show degree ∅ = 0 by simp [degree],pow_succ]


theorem cellPairMem (x : CellPair) : x ∈ cellPairs N ↔ x.c ∈ cells N ∧ cellPairDegree x ≤ N := by
  rcases x with ⟨s,t,c⟩
  simp only [cellPairs,mem_filter,mem_image,mem_product,mem_powerset,
    CellPair.mk.injEq,cellPairDegree]
  constructor
  · rintro ⟨⟨⟨⟨u,v⟩,w⟩,⟨_,hw⟩,rfl,rfl,rfl⟩,hd⟩
    exact ⟨hw,hd⟩
  · rintro ⟨hc,hd⟩
    exact ⟨⟨((s,t),c),⟨⟨degreeRange s (by omega),degreeRange t (by omega)⟩,hc⟩,
      rfl,rfl,rfl⟩,hd⟩

theorem transposeCancel :
    Cancels (cellPairs N) cellPairDegree cellPairParity transpose transposeKeep := by
  rintro ⟨s,t,⟨k,m,a,z⟩⟩ hx
  have hx' := hx
  rw [cellPairMem,cellMem] at hx'
  simp only [cellPairDegree,cellDegree] at hx'
  obtain ⟨⟨hk,hm,hz,ha,_⟩,hd⟩ := hx'
  have cm : m*k = k*m := Nat.mul_comm m k
  rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl
  · simp only [if_true] at ha
    by_cases g : a < m
    · have ht : transpose ⟨s,t,⟨k,m,a,0⟩⟩ = ⟨s,t,⟨m,k,a,1⟩⟩ := by simp [transpose,g]
      have ht' : transpose ⟨s,t,⟨m,k,a,1⟩⟩ = ⟨s,t,⟨k,m,a,0⟩⟩ := by simp [transpose]
      rw [ht,ht']
      refine ⟨?_,rfl,?_,?_,?_⟩
      · rw [cellPairMem,cellMem]
        simp only [cellPairDegree,cellDegree,one_ne_zero,if_false,cm]
        omega
      · simp only [cellPairDegree,cellDegree,cm]
      · simp only [transposeKeep,CellPair.mk.injEq,Cell.mk.injEq]
        omega
      · intro _
        simp only [cellPairParity]
        omega
    · have ht : transpose ⟨s,t,⟨k,m,a,0⟩⟩ = ⟨s,t,⟨k,m,a,0⟩⟩ := by simp [transpose,g]
      rw [ht]
      refine ⟨hx,ht,rfl,?_,?_⟩
      · exact ⟨fun _ => ⟨rfl,show m ≤ a by omega⟩,fun _ => rfl⟩
      · intro h
        exact absurd rfl h
  · simp only [one_ne_zero,if_false] at ha
    have ht : transpose ⟨s,t,⟨k,m,a,1⟩⟩ = ⟨s,t,⟨m,k,a,0⟩⟩ := by simp [transpose]
    have ht' : transpose ⟨s,t,⟨m,k,a,0⟩⟩ = ⟨s,t,⟨k,m,a,1⟩⟩ := by
      simp [transpose,show a < k from ha]
    rw [ht,ht']
    refine ⟨?_,rfl,?_,?_,?_⟩
    · rw [cellPairMem,cellMem]
      simp only [cellPairDegree,cellDegree,if_true,cm]
      omega
    · simp only [cellPairDegree,cellDegree,cm]
    · simp only [transposeKeep,CellPair.mk.injEq,Cell.mk.injEq]
      omega
    · intro _
      simp only [cellPairParity]
      omega

theorem keepOut (x : CellPair) (hx : x ∈ cellPairs N) (hk : transposeKeep x) :
    toCounters x ∈ counters N ∧ fromCounters (toCounters x) = x ∧
      counterDegree (toCounters x) = cellPairDegree x ∧
      counterParity (toCounters x) = cellPairParity x := by
  rcases x with ⟨s,t,⟨k,m,a,z⟩⟩
  rw [cellPairMem,cellMem] at hx
  simp only [cellPairDegree,cellDegree] at hx
  obtain ⟨⟨hk0,hm,hz,ha,_⟩,hd⟩ := hx
  obtain ⟨h0,hma⟩ := hk
  simp only at h0 hma
  subst z
  simp only [if_true] at ha
  have e : (k-1+1)*(a-m+(2*m-1-a)+1) = k*m := by
    rw [show k-1+1 = k by omega,show a-m+(2*m-1-a)+1 = m by omega]
  refine ⟨?_,?_,?_,?_⟩
  · rw [counterMem]
    show degree s + degree t + (k-1+1)*(a-m+(2*m-1-a)+1) ≤ N
    rw [e]
    exact hd
  · simp only [toCounters,fromCounters,CellPair.mk.injEq,Cell.mk.injEq]
    exact ⟨trivial,trivial,by omega,by omega,by omega,trivial⟩
  · show degree s + degree t + (k-1+1)*(a-m+(2*m-1-a)+1) = degree s + degree t + k*m
    rw [e]
  · simp [toCounters,counterParity,cellPairParity]

theorem keepIn (y : Counters) (hy : y ∈ counters N) :
    fromCounters y ∈ cellPairs N ∧ transposeKeep (fromCounters y) ∧
      toCounters (fromCounters y) = y := by
  rcases y with ⟨s,t,i,a,b⟩
  rw [counterMem] at hy
  simp only [counterDegree] at hy
  refine ⟨?_,?_,?_⟩
  · rw [cellPairMem,cellMem]
    simp [fromCounters,cellPairDegree,cellDegree]
    omega
  · exact ⟨rfl,by simp only [fromCounters]; omega⟩
  · simp only [fromCounters,toCounters,Counters.mk.injEq]
    exact ⟨trivial,trivial,by omega,by omega,by omega⟩

theorem countPairsCells (h : q^(N+1) = 0) :
    den q N ^ 2 * countTerms q (cells N) cellDegree Cell.tag =
      countTerms q (cellPairs N) cellPairDegree cellPairParity := by
  let D := ((range N).powerset ×ˢ (range N).powerset) ×ˢ cells N
  let g := fun z : (Finset ℕ × Finset ℕ) × Cell => (⟨z.1.1,z.1.2,z.2⟩ : CellPair)
  have gi : Function.Injective g := by
    rintro ⟨⟨s,t⟩,c⟩ ⟨⟨u,v⟩,d⟩
    simp [g]
    tauto
  unfold countTerms cellPairs
  rw [sumImageFilter D g gi _ _ (fun z _ hz => by
    have v := van (q := q) h (lt_of_not_ge hz)
    simp only [cellPairDegree]
    rw [v,mul_zero])]
  simp only [D,sum_product,g,cellPairDegree,cellPairParity,denSum,pow_two]
  rw [sum_mul_sum (range N).powerset (range N).powerset (weight q) (weight q)]
  simp only [sum_mul]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  rw [mul_sum]
  apply sum_congr rfl
  intro c _
  rw [signedPair]
  simp only [pow_add]
  ring

theorem countPairsCounters :
    countTerms q (cellPairs N) cellPairDegree cellPairParity =
      countTerms q (counters N) counterDegree counterParity := by
  rw [survivors transposeCancel]
  unfold countTerms
  have kf (x : CellPair) (hx : x ∈ cellPairs N) : transpose x = x ↔ transposeKeep x :=
    by obtain ⟨_,_,_,h,_⟩ := transposeCancel x hx; exact h
  refine sum_bij' (fun x _ => toCounters x) (fun y _ => fromCounters y) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hm,hf⟩ := mem_filter.mp hx
    exact (keepOut x hm ((kf x hm).mp hf)).1
  · intro y hy
    obtain ⟨a,b,_⟩ := keepIn y hy
    exact mem_filter.mpr ⟨a,(kf _ a).mpr b⟩
  · intro x hx
    obtain ⟨hm,hf⟩ := mem_filter.mp hx
    exact (keepOut x hm ((kf x hm).mp hf)).2.1
  · intro y hy
    exact (keepIn y hy).2.2
  · intro x hx
    obtain ⟨hm,hf⟩ := mem_filter.mp hx
    obtain ⟨_,_,d,p⟩ := keepOut x hm ((kf x hm).mp hf)
    rw [d,p]

theorem denUnit (h : q^(N+1) = 0) : den q N * denInv q N = 1 := by
  have hc : ∀ M, ∃ c : R, den q M = 1 - q*c := by
    intro M
    induction M with
    | zero => exact ⟨0, by simp [den]⟩
    | succ M ih =>
      obtain ⟨c,hc⟩ := ih
      refine ⟨c + q^M - q*c*q^M, ?_⟩
      show (∏ i ∈ range (M+1), (1-q^(i+1))) = _
      rw [prod_range_succ, show (∏ i ∈ range M, (1-q^(i+1))) = den q M from rfl, hc]
      ring
  obtain ⟨c,hc⟩ := hc N
  have hx : (1 - den q N)^(N+1) = 0 := by
    rw [hc, show (1:R) - (1 - q*c) = q*c by ring, mul_pow, h, zero_mul]
  have e := mul_neg_geom_sum (1 - den q N) (N+1)
  rw [hx, sub_zero, sub_sub_cancel] at e
  exact e

end OMA.P_mo_457286_c2

open Finset OMA.S_mo_457286_c2 OMA.P_mo_457286_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_457286_c2.main := by
  intro R _ N q h
  have a := pairCount h
  have b : -countTerms q (marked N) markDegree markParity =
      countTerms q (counters N) counterDegree counterParity := countExchange
  have c : countTerms q (counters N) counterDegree counterParity =
      den q N ^ 2 * countTerms q (cells N) cellDegree Cell.tag :=
    ((countPairsCells h).trans countPairsCounters).symm
  have d := countCells h
  have e := layerWeight h
  have g := layerNum h
  have p : -pairs q N = den q N ^ 2 * f q N := by rw [a,b,c,d]
  have u : -den q N * pairs q N = num q N := e.trans g
  have z : den q N ^ 3 * f q N = num q N := by
    rw [← u,neg_mul,← mul_neg,p]
    ring
  have w := denUnit (q := q) h
  refine ⟨fun i r => ⟨inverse i r, matchPoint i r⟩, forward, pairedPowers h, denSum,
    gridFormula h,
    rankCancel,valueCancel,counterCancel,markOut,markIn,cellCancel,
    transposeCancel,keepOut,keepIn,layerCancel,slideCancel,
    a,b,countPairsCells h,countPairsCounters,c,d,e,g,p,u,z,w,?_⟩
  unfold OMA.S_mo_457286_c2.g
  calc f q N = (den q N * denInv q N)^3 * f q N := by rw [w]; ring
    _ = denInv q N ^ 3 * (den q N ^ 3 * f q N) := by ring
    _ = denInv q N ^ 3 * num q N := by rw [z]

