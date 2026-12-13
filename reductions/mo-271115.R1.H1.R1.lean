import OMAReductions.R_mo_271115_R1

-- Reduction mo-271115.R1.H1.R1 of step mo-271115.R1.H1
-- Credit: @Aranduil

/-!
Split the two-shift problem via the column second moment and the
difference sets of the resulting rows. We prove here that columns with
one mark can be set aside, that the low cross moment regime reduces
to packing a family with few collisions, and that row subsets with a
vertex below the difference threshold can always be extended.

The two profile steps separate an averaging problem from a deterministic
packing problem. In particular, counting progressions is useful because
a closed orbit of a step 2d in a row contributes a progression at
every point unless the orbit has length at most two.
-/

namespace OMA.R_mo_271115_R1_H1_R1
open OMA.S_mo_271115 Finset Equiv Fin.NatCast
open scoped Classical

/-- Disperse the columns when their normalized second moment is small.
A counts ordered, nondegenerate three-term progressions in the rows. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ [NeZero n], ∀ B : Fin n → Finset (Fin n),
    (∑ i, (B i).card) = n → 10^16 * (∑ i, (B i).card ^ 2) ≤ n^2 →
    ∃ v : Shifts n,
    let F := fun r : Fin n => univ.filter fun c => r-v c ∈ B c
    let k := fun i => (F i).card
    let N := fun m => (univ.filter fun i => k i = m).card
    let A : ℕ := ∑ i, ∑ j : Fin n, ∑ d : Fin n,
      if d ≠ 0 ∧ d ≠ -d ∧ j ∈ F i ∧ j-d ∈ F i ∧ j+d ∈ F i then 1 else 0
    2*(∑ i, if k i ≤ 1 then 0 else if k i = 2 then 1 else k i) < n ∧
    (∑ i, if 3 ≤ k i then k i ^ 2 else 0) ≤ n ∧
    6*N 0 + A ≤ 6*N 1 + 9

/-- Pack any family of rows passing one of two numerical tests. -/
def H2 : Prop :=
  ∀ n : ℕ, ∀ [NeZero n], ∀ F : Fin n → Finset (Fin n),
    (∑ i, (F i).card) = n →
    (3*(∑ i, ((F i).card : ℤ)*((F i).card-1 : ℤ)) ≤ 2*n ∨
    let k := fun i => (F i).card
    let N := fun m => (univ.filter fun i => k i = m).card
    let A : ℕ := ∑ i, ∑ j : Fin n, ∑ d : Fin n,
      if d ≠ 0 ∧ d ≠ -d ∧ j ∈ F i ∧ j-d ∈ F i ∧ j+d ∈ F i then 1 else 0
    2*(∑ i, if k i ≤ 1 then 0 else if k i = 2 then 1 else k i) < n ∧
    (∑ i, if 3 ≤ k i then k i ^ 2 else 0) ≤ n ∧
    6*N 0 + A ≤ 6*N 1 + 9) →
    ∃ w : Shifts n, ∀ i j, ∀ x ∈ F i, ∀ y ∈ F j, x+w i = y+w j → i = j

/-- Small boards, short columns, or few columns containing several marks. -/
def H3 : Prop :=
  ∀ n : ℕ, 35 ≤ n → ∀ [NeZero n], ∀ S : Finset (Cell n), S.card = n →
    let B := fun c : Fin n => univ.filter fun r => (r,c) ∈ S
    (n ≤ 41 ∨ (∀ c, (B c).card ≤ 4) ∨ (univ.filter fun c => 2 ≤ (B c).card).card ≤ 4) →
    ∃ v h : Shifts n, ∀ j : Fin n, ∃! p : Cell n,
      p ∈ S ∧ (shiftRows h (shiftColumns v p)).2 = j

/-- Intermediate regime. Singletons are removed before choosing the
vertical shifts. For these shifts pack only subsets of rows in which
each row has enough potential conflicts to forbid every translate. -/
def H4 : Prop :=
  ∀ n : ℕ, 42 ≤ n → ∀ [NeZero n], ∀ B : Fin n → Finset (Fin n),
    (∀ c, (B c).card ≠ 1) →
    5 ≤ (univ.filter fun c => 2 ≤ (B c).card).card →
    (∃ c, 5 ≤ (B c).card) →
    let T := ∑ c, ((B c).card : ℤ)
    let Q := ∑ c, ((B c).card : ℤ)^2
    T ≤ n → 2*(n : ℤ)^2 + 3*Q < 3*T^2 → (n : ℤ)^2 < 10^16 * (Q + n - T) →
    ∃ v : Shifts n,
    let F := fun r : Fin n => univ.filter fun c => r-v c ∈ B c
    ∀ J : Finset (Fin n), J.Nonempty → (∀ i ∈ J, 2 ≤ (F i).card) →
    (∀ i ∈ J, n ≤ ∑ j ∈ J.erase i, (((F j) ×ˢ (F i)).image (fun p => p.1-p.2)).card) →
    ∃ w : Shifts n, ∀ i ∈ J, ∀ j ∈ J, ∀ x ∈ F i, ∀ y ∈ F j, x+w i = y+w j → i = j

variable {n : ℕ} [NeZero n]

lemma conservation (B : Fin n → Finset (Fin n)) (s : Finset (Fin n)) (v : Shifts n) :
    (∑ r : Fin n, ((s.filter fun i => r-v i ∈ B i).card : ℤ)) =
      ∑ i ∈ s, ((B i).card : ℤ) := by
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  have h := Fintype.sum_equiv (Equiv.subRight (v i))
    (fun r => if r-v i ∈ B i then (1 : ℤ) else 0)
    (fun r => if r ∈ B i then (1 : ℤ) else 0) (by intro; rfl)
  rw [h,← Finset.sum_filter]
  simp

lemma testSum (A : Finset (Fin n)) (a k : Fin n) (x : ℤ) :
    (∑ z, if a-(k+z) ∈ A then x else 0) = (A.card : ℤ)*x := by
  have h : (∑ z, if a-(k+z) ∈ A then x else 0) = ∑ z, if z ∈ A then x else 0 :=
    Fintype.sum_equiv ((Equiv.addLeft k).trans (Equiv.subLeft a)) _ _ (by intro; rfl)
  rw [h,← Finset.sum_filter]
  simp

-- Insert columns one at a time. Average over the new column only.
set_option maxHeartbeats 800000 in
lemma low_cross (B : Fin n → Finset (Fin n)) (s : Finset (Fin n)) :
    ∃ v : Shifts n,
    let F := fun r : Fin n => s.filter fun i => r-v i ∈ B i
    (n : ℤ)*(∑ r, ((F r).card : ℤ)*((F r).card-1 : ℤ)) ≤
    (∑ i ∈ s, ((B i).card : ℤ))^2 - ∑ i ∈ s, ((B i).card : ℤ)^2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨v,hv⟩ := ih
    let C := fun r : Fin n => s.filter fun j => r-v j ∈ B j
    let M := ∑ j ∈ s, ((B j).card : ℤ)
    let d := fun k : ℕ => (k : ℤ)*(k-1 : ℤ)
    let cost (z : Fin n) := ∑ r, if r-(v i+z) ∈ B i then ((C r).card : ℤ) else 0
    have avg : ∑ z, cost z = (B i).card * M := by
      have cm : ∑ r, ((C r).card : ℤ) = M := conservation B s v
      rw [← cm,Finset.mul_sum]
      unfold cost
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => testSum _ _ _ _
    have e : ∑ z, (n : ℤ)*cost z = ∑ _ : Fin n, (B i).card*M := by
      rw [← Finset.mul_sum,avg,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    obtain ⟨z,_,hz⟩ := exists_le_of_sum_le univ_nonempty e.le
    let w := Function.update v i (v i+z)
    let D := fun r : Fin n => (insert i s).filter fun j => r-w j ∈ B j
    have extra : (∑ r, d (D r).card) = (∑ r, d (C r).card) + 2*cost z := by
      unfold cost
      rw [Finset.mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro r _
      have hw : (s.filter fun j => r-w j ∈ B j) = C r := by
        apply filter_congr
        intro j hj
        rw [show w j = v j from Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..]
      have hn : i ∉ C r := fun h => hi (mem_filter.mp h).1
      have step : D r = if r-(v i+z) ∈ B i then insert i (C r) else C r := by
        rw [← hw]
        simp only [D,filter_insert,show w i = v i+z from Function.update_self ..]
      rw [step]
      split_ifs
      · rw [card_insert_of_notMem hn]
        unfold d
        push_cast
        ring
      · ring
    refine ⟨w,?_⟩
    change (n : ℤ)*(∑ r, d (C r).card) ≤ M^2 - ∑ j ∈ s, ((B j).card : ℤ)^2 at hv
    change (n : ℤ)*(∑ r, d (D r).card) ≤ _
    rw [extra,sum_insert hi,sum_insert hi]
    unfold M at *
    linear_combination hv + 2*hz

/- Each restored singleton can use a fresh empty row. This preserves
all nonsingleton rows, including their actual elements. -/
set_option maxHeartbeats 500000 in
lemma restore (B : Fin n → Finset (Fin n)) (s t : Finset (Fin n)) (v : Shifts n)
    (single : ∀ i ∈ t, (B i).card = 1)
    (total : (∑ i ∈ s ∪ t, ((B i).card : ℤ)) ≤ n) :
    ∃ w : Shifts n, ∀ r : Fin n,
    let C := s.filter fun j => r-v j ∈ B j
    let D := (s ∪ t).filter fun j => r-w j ∈ B j
    D = C ∨ C = ∅ ∧ D.card = 1 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨v,fun _ => Or.inl (by rw [union_empty])⟩
  | @insert i t hi ih =>
    rw [union_insert] at total ⊢
    have one := single i (mem_insert_self _ _)
    have sub : (∑ j ∈ s ∪ t, ((B j).card : ℤ)) ≤ n :=
      le_trans (sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (by intros; positivity)) total
    obtain ⟨u,hu⟩ := ih (fun j hj => single j (mem_insert_of_mem hj)) sub
    by_cases hit : i ∈ s ∪ t
    · rw [insert_eq_of_mem hit]
      exact ⟨u,hu⟩
    rw [sum_insert hit,one,Nat.cast_one] at total
    let C := fun r : Fin n => s.filter fun j => r-v j ∈ B j
    let P := fun r : Fin n => (s ∪ t).filter fun j => r-u j ∈ B j
    have ex : ∃ r, P r = ∅ := by
      by_contra! hf
      have lb : (∑ _ : Fin n, (1 : ℤ)) ≤ ∑ r, ((P r).card : ℤ) := by
        apply sum_le_sum
        intro r _
        have pos := card_pos.mpr (hf r)
        omega
      rw [show ∑ r, ((P r).card : ℤ) = _ from conservation B (s ∪ t) u] at lb
      simp at lb
      omega
    obtain ⟨r,hr⟩ := ex
    obtain ⟨a,ha⟩ := card_eq_one.mp one
    let w := Function.update u i (r-a)
    have eq (j : Fin n) : ((s ∪ t).filter fun k => j-w k ∈ B k) = P j := by
      apply filter_congr
      intro k hk
      rw [show w k = u k from Function.update_of_ne (ne_of_mem_of_not_mem hk hit) ..]
    have iff (j : Fin n) : j-w i ∈ B i ↔ j = r := by
      rw [ha,mem_singleton,show w i = r-a from Function.update_self ..]
      exact ⟨fun e => by rw [sub_eq_iff_eq_add.mp e]; abel, fun e => by rw [e]; abel⟩
    refine ⟨w,?_⟩
    intro j
    dsimp only
    simp only [filter_insert,eq,iff j]
    have old : P j = C j ∨ C j = ∅ ∧ (P j).card = 1 := hu j
    split
    · next e =>
      subst j
      rw [hr] at old ⊢
      exact Or.inr ⟨old.elim Eq.symm And.left,by simp⟩
    · exact old

/- Peel a row if its forbidden differences cannot cover the group.
A singleton is always peelable because there are at most n marks. -/
set_option maxHeartbeats 500000 in
lemma extend_rows (F : Fin n → Finset (Fin n)) (total : (∑ i, (F i).card) = n)
    (test : ∀ J : Finset (Fin n), J.Nonempty → (∀ i ∈ J, 2 ≤ (F i).card) →
    (∀ i ∈ J, n ≤ ∑ j ∈ J.erase i, (((F j) ×ˢ (F i)).image (fun p => p.1-p.2)).card) →
    ∃ w : Shifts n, ∀ i ∈ J, ∀ j ∈ J, ∀ x ∈ F i, ∀ y ∈ F j, x+w i = y+w j → i = j)
    (J : Finset (Fin n)) :
    ∃ w : Shifts n, ∀ i ∈ J, ∀ j ∈ J, ∀ x ∈ F i, ∀ y ∈ F j, x+w i = y+w j → i = j := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with e|ne
    · exact ⟨0,by simp [e]⟩
    by_cases all : ∀ i ∈ J, n ≤ ∑ j ∈ J.erase i, (((F j) ×ˢ (F i)).image (fun p => p.1-p.2)).card
    · refine test J ne ?_ all
      intro i hi
      by_contra! h
      have le : ∑ j ∈ J.erase i, (F j).card + (F i).card ≤ n := by
        rw [sum_erase_add _ _ hi]
        exact (sum_le_sum_of_subset (subset_univ _)).trans total.le
      have bd : n ≤ (∑ j ∈ J.erase i, (F j).card)*(F i).card := by
        rw [sum_mul]
        exact (all i hi).trans (sum_le_sum (fun j _ =>
          card_image_le.trans (by rw [card_product])))
      have hn := NeZero.pos n
      interval_cases c : (F i).card <;> simp at bd <;> omega
    push Not at all
    obtain ⟨i,hi,lo⟩ := all
    let s := J.erase i
    have out : i ∉ s := notMem_erase _ _
    obtain ⟨v,hv⟩ := ih s (erase_ssubset hi)
    let delta := fun j => ((F j) ×ˢ (F i)).image (fun p => p.1-p.2)
    let bad := s.biUnion fun j => (delta j).image (fun d => d+v j)
    have space : bad.card < (univ : Finset (Fin n)).card := by
      rw [card_univ,Fintype.card_fin]
      exact card_biUnion_le.trans_lt
        ((sum_le_sum fun _ _ => card_image_le).trans_lt lo)
    obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card space
    let w := Function.update v i z
    have wi : w i = z := Function.update_self ..
    have wj {j} (hj : j ∈ s) : w j = v j :=
      Function.update_of_ne (ne_of_mem_of_not_mem hj out) ..
    have sep {j a b} (hj : j ∈ s) (ha : a ∈ F i) (hb : b ∈ F j) :
        a+z ≠ b+v j := by
      intro h
      apply hz
      exact mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨b-a,mem_image.mpr
        ⟨(b,a),mem_product.mpr ⟨hb,ha⟩,rfl⟩,by rw [show b-a+v j = b+v j-a by abel,← h]; abel⟩⟩
    rw [show J = insert i s from (insert_erase hi).symm]
    refine ⟨w,?_⟩
    intro j h₁ k h₂ a ha b hb he
    rcases mem_insert.mp h₁ with rfl|hj <;> rcases mem_insert.mp h₂ with rfl|hk
    · rfl
    · rw [wi,wj hk] at he
      exact (sep hk ha hb he).elim
    · rw [wi,wj hj] at he
      exact (sep hj hb ha he.symm).elim
    · rw [wj hj,wj hk] at he
      exact hv _ hj _ hk _ ha _ hb he

lemma conclude (S : Finset (Cell n)) (total : S.card = n)
    (v h : Shifts n)
    (sep : ∀ i j : Fin n, ∀ x y : Fin n,
        (i-v x,x) ∈ S → (j-v y,y) ∈ S → x+h i = y+h j → i = j) :
    ∃ v h : Shifts n, ∀ j : Fin n, ∃! p : Cell n,
      p ∈ S ∧ (shiftRows h (shiftColumns v p)).2 = j := by
  let f : S → Fin n := fun p => (shiftRows h (shiftColumns v p.val)).2
  have mark (p : S) : (p.val.1+v p.val.2-v p.val.2,p.val.2) ∈ S := by simp [p.property]
  have inj : Function.Injective f := by
    intro p q e
    change p.val.2 + h (p.val.1+v p.val.2) = q.val.2 + h (q.val.1+v q.val.2) at e
    have a := sep _ _ _ _ (mark p) (mark q) e
    rw [a] at e
    have b := add_right_cancel e
    rw [b] at a
    exact Subtype.ext (Prod.ext (add_right_cancel a) b)
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [total]⟩
  refine ⟨v,h,?_⟩
  intro j
  obtain ⟨p,hp⟩ := bij.2 j
  refine ⟨p.val,⟨p.property,hp⟩,?_⟩
  intro q hq
  exact congrArg Subtype.val (inj (show f ⟨q,hq.1⟩ = f p from hq.2.trans hp.symm))

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_271115_R1.H1 := by
  intro dispersed pack small middle n hn _ inst S total _ _ _
  let B := fun c : Fin n => univ.filter fun r => (r,c) ∈ S
  have mass : (∑ c, (B c).card) = n := by
    have e : S = univ.filter (fun p : Cell n => p ∈ S) := by ext; simp
    conv => rhs; rw [← total,e,card_filter,Fintype.sum_prod_type]
    unfold B
    simp only [card_filter]
    rw [sum_comm]
  have marks : (∑ c, ((B c).card : ℤ)) = n := by exact_mod_cast mass
  let line := fun (s : Finset (Fin n)) (v : Shifts n) (r : Fin n) => s.filter fun i => r-v i ∈ B i
  have rowTotal (v : Shifts n) : (∑ r, (line univ v r).card) = n := by
    exact_mod_cast (conservation B univ v).trans marks
  have finish (v h : Shifts n)
      (hw : ∀ i j, ∀ x ∈ line univ v i, ∀ y ∈ line univ v j, x+h i = y+h j → i = j) :=
    conclude S total v h (by
      intro i j x y hx hy e
      exact hw _ _ x (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)
        y (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hy⟩⟩) e)
  by_cases easy : n ≤ 41 ∨ (∀ c, (B c).card ≤ 4) ∨
      (univ.filter fun c => 2 ≤ (B c).card).card ≤ 4
  · exact small n hn S total easy
  by_cases thin : 10^16 * (∑ i, (B i).card ^ 2) ≤ n^2
  · obtain ⟨v,hv⟩ := dispersed n B mass thin
    obtain ⟨w,hw⟩ := pack n _ (rowTotal v) (Or.inr hv)
    exact finish v w hw
  let s := univ.filter fun c => (B c).card ≠ 1
  let C := fun c => if c ∈ s then B c else ∅
  let T := ∑ i ∈ s, ((B i).card : ℤ)
  let Q := ∑ i ∈ s, ((B i).card : ℤ)^2
  have single : ∀ i ∈ (univ \ s), (B i).card = 1 := by simp [s]
  have union : s ∪ (univ \ s) = univ := union_sdiff_of_subset (subset_univ _)
  have liftBack (v : Shifts n) :
      ∃ w : Shifts n, ∀ i, line univ w i = line s v i ∨
        line s v i = ∅ ∧ (line univ w i).card = 1 := by
    have h := restore B s _ v single (by rw [union,marks])
    rw [union] at h
    exact h
  by_cases low : 3*T^2 ≤ 2*(n : ℤ)^2 + 3*Q
  · obtain ⟨v,hv⟩ := low_cross B s
    obtain ⟨w,hw⟩ := liftBack v
    have few : 3*(∑ i, ((line univ w i).card : ℤ)*((line univ w i).card-1 : ℤ)) ≤ 2*n := by
      have eq : (∑ i, ((line univ w i).card : ℤ)*((line univ w i).card-1 : ℤ)) =
          ∑ i, ((line s v i).card : ℤ)*((line s v i).card-1 : ℤ) := by
        refine sum_congr rfl ?_
        intro i _
        rcases hw i with a|⟨a,b⟩
        · rw [a]
        · simp [a,b]
      rw [eq]
      change (n : ℤ)*(∑ i, ((line s v i).card : ℤ)*((line s v i).card-1 : ℤ)) ≤ T^2 - Q at hv
      apply le_of_mul_le_mul_left _ (show 0 < (n : ℤ) by omega)
      linear_combination 3*hv + low
    obtain ⟨h,hh⟩ := pack n _ (rowTotal w) (Or.inl few)
    exact finish w h hh
  push Not at easy
  have cc (i : Fin n) : (C i).card = if i ∈ s then (B i).card else 0 := by by_cases h : i ∈ s <;> simp [C,h]
  have cs (i : Fin n) : (C i).card ≠ 1 := by
    rw [cc]
    split
    · exact (mem_filter.mp (show i ∈ s by assumption)).2
    · decide
  have ht : (∑ i, ((C i).card : ℤ)) = T := by
    simp only [cc,Nat.cast_ite,Nat.cast_zero,← sum_filter]
    simp [T]
  have hq : (∑ i, ((C i).card : ℤ)^2) = Q := by
    simp only [cc,Nat.cast_ite,Nat.cast_zero,ite_pow,zero_pow (by decide : 2 ≠ 0),← sum_filter]
    simp [Q]
  have le : T ≤ n :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (by intros; positivity)).trans marks.le
  have rel : (∑ i, ((B i).card : ℤ)^2) = Q + n - T := by
    have e : ∑ i, (((B i).card : ℤ)^2-(B i).card) = Q-T := by
      unfold Q T s
      rw [← sum_sub_distrib,sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases a : (B i).card = 1 <;> simp [a]
    rw [sum_sub_distrib,marks] at e
    omega
  have lt : (n : ℤ)^2 < 10^16 * (Q + n - T) := by
    rw [← rel]
    exact_mod_cast lt_of_not_ge thin
  have large : ∀ i k, 2 ≤ k → k ≤ (B i).card → k ≤ (C i).card := by
    intro i k h₁ h₂
    rw [cc,if_pos (show i ∈ s from mem_filter.mpr ⟨mem_univ _,by omega⟩)]
    exact h₂
  have many : 5 ≤ (univ.filter fun c => 2 ≤ (C c).card).card := by
    refine le_trans easy.2.2 (card_le_card ?_)
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,large i 2 le_rfl (mem_filter.mp hi).2⟩
  have tall : ∃ i, 5 ≤ (C i).card := by
    obtain ⟨i,h⟩ := easy.2.1
    exact ⟨i,large i 5 (by decide) h⟩
  obtain ⟨v,ok⟩ := middle n easy.1 C cs many tall (by rw [ht]; exact le)
    (by rw [ht,hq]; exact lt_of_not_ge low) (by rw [ht,hq]; exact lt)
  have rows : (fun r : Fin n => univ.filter fun i => r-v i ∈ C i) = line s v := by
    funext r
    ext i
    by_cases h : i ∈ s <;> simp [line,C,h]
  rw [rows] at ok
  obtain ⟨u,hu⟩ := liftBack v
  have sol : ∃ w : Shifts n, ∀ i ∈ univ, ∀ j ∈ univ,
      ∀ x ∈ line univ u i, ∀ y ∈ line univ u j, x+w i = y+w j → i = j := by
    apply extend_rows _ (rowTotal u)
    intro J ne sizes crit
    have eq (i) (hi : i ∈ J) : line univ u i = line s v i :=
      (hu i).resolve_right (fun h => by have := sizes i hi; omega)
    have big : ∀ i ∈ J, 2 ≤ (line s v i).card := by
      intro i hi
      rw [← eq i hi]
      exact sizes i hi
    obtain ⟨w,hw⟩ := ok J ne big (by
      intro i hi
      apply le_trans (crit i hi)
      refine sum_le_sum fun j hj => ?_
      rw [eq i hi,eq j (mem_of_mem_erase hj)])
    refine ⟨w,?_⟩
    intro i hi j hj
    rw [eq i hi,eq j hj]
    exact hw i hi j hj
  obtain ⟨w,hw⟩ := sol
  exact finish u w fun i j => hw i (mem_univ _) j (mem_univ _)

end OMA.R_mo_271115_R1_H1_R1


