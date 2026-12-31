import OMAStatements.S_oeis_a124529

open Finset OMA.S_oeis_a124529
open scoped Classical
noncomputable section
private abbrev S := Finset ℕ
private abbrev PartitionV (s : S) := Finpartition s
section
variable {s : S} {a : ℕ}

private lemma partsV (P : PartitionV s) : s.image P.part = P.parts := by
  ext b
  exact ⟨fun h => by obtain ⟨x,hx,rfl⟩ := mem_image.mp h;exact P.part_mem.mpr hx,
    fun h => mem_image.mpr (P.part_surjOn h)⟩

private lemma sameV {P Q : PartitionV s}
    (h : ∀ x ∈ s,∀ y ∈ s,P.part x=P.part y ↔ Q.part x=Q.part y) : P=Q := by
  apply Finpartition.ext
  rw [← partsV,← partsV]
  refine image_congr fun x hx => ?_
  ext y
  by_cases hy : y ∈ s
  · rw [P.mem_part_iff_part_eq_part hy hx,Q.mem_part_iff_part_eq_part hy hx,h y hy x hx]
  exact iff_of_false (fun e => hy (P.part_subset x e)) (fun e => hy (Q.part_subset x e))

private def splitBy (s : S) (f : ℕ → S) : PartitionV s :=
  Finpartition.ofSetSetoid (Setoid.ker f) s

private lemma eqV (f : ℕ → S) {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) :
    (splitBy s f).part x=(splitBy s f).part y ↔ f x=f y := by
  rw [← Finpartition.mem_part_iff_part_eq_part _ hx hy,splitBy,
    Finpartition.mem_part_ofSetSetoid_iff_rel]
  exact ⟨fun h => h.2.2.symm,fun h => ⟨hy,hx,h.symm⟩⟩

-- An empty label starts a new block. All other labels are old blocks.
private def labelV (a : ℕ) (P : PartitionV s) (b : S) (x : ℕ) := if x=a then b else P.part x
private def addV (a : ℕ) (P : PartitionV s) (b : S) := splitBy (insert a s) (labelV a P b)
private def pickV (a : ℕ) (s : S) (Q : PartitionV (insert a s)) :=
  s.filter fun x => Q.part x=Q.part a

private lemma extract (ha : a ∉ s) (P : PartitionV s) {b : S} (hb : b ∈ insert ∅ P.parts) :
    splitBy s (addV a P b).part = P ∧ pickV a s (addV a P b)=b := by
  have t (x) (hx : x ∈ s) : labelV a P b x=P.part x := if_neg (by grind)
  have u (x) (hx : x ∈ s) := mem_insert_of_mem (b:=a) hx
  constructor
  · apply sameV
    intro x hx y hy
    rw [eqV _ hx hy,addV,eqV _ (u x hx) (u y hy),t x hx,t y hy]
  ext x
  rw [pickV,mem_filter]
  by_cases hx : x ∈ s
  · rw [addV,eqV _ (u x hx) (mem_insert_self _ _),t x hx]
    have z : labelV a P b a=b := if_pos rfl
    rw [z,and_iff_right hx]
    rcases mem_insert.mp hb with rfl|h
    · simp [P.part_eq_empty,hx]
    exact P.part_eq_iff_mem h
  have v : b ⊆ s := by
    rcases mem_insert.mp hb with rfl|h
    · simp
    exact P.subset h
  exact iff_of_false (fun e => hx e.1) (fun e => hx (v e))

private lemma extension (ha : a ∉ s) (F : PartitionV (insert a s) → ℕ) :
    ∑ Q,F Q = ∑ P : PartitionV s,∑ b ∈ insert ∅ P.parts,F (addV a P b) := by
  rw [sum_sigma']
  symm
  refine sum_bij (fun u _ => addV a u.1 u.2) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨P,b⟩ h ⟨R,c⟩ g e
    obtain ⟨u,v⟩ := extract ha P (mem_sigma.mp h).2
    obtain ⟨w,t⟩ := extract ha R (mem_sigma.mp g).2
    dsimp only at e u v w t
    rw [e,w] at u
    rw [e,t] at v
    subst R c
    rfl
  intro Q _
  let P := splitBy s Q.part
  let b := pickV a s Q
  have y (x) (hx : x ∈ s) : P.part x=b ↔ Q.part x=Q.part a := by
    constructor
    · intro z
      have f := P.mem_part hx
      rw [z] at f
      exact (mem_filter.mp f).2
    intro z
    ext i
    unfold b;rw [pickV,mem_filter]
    simp [P,splitBy,Finpartition.mem_part_ofSetSetoid_iff_rel,Setoid.ker,Function.onFun,hx,z,eq_comm]
  have e : b ∈ insert ∅ P.parts := by
    rcases b.eq_empty_or_nonempty with h|⟨i,h⟩
    · simp [h]
    obtain ⟨hi,hq⟩ := mem_filter.mp h
    rw [← (y i hi).mpr hq]
    exact mem_insert_of_mem (P.part_mem.mpr hi)
  refine ⟨⟨P,b⟩,mem_sigma.mpr ⟨mem_univ _,e⟩,?_⟩
  apply sameV
  intro x hx z hz
  dsimp only [addV]
  rw [eqV _ hx hz]
  have r (i) (hi : i ∈ s) : labelV a P b i=P.part i := if_neg (by grind)
  have t : labelV a P b a=b := if_pos rfl
  rcases mem_insert.mp hx with rfl|hx1 <;> rcases mem_insert.mp hz with rfl|hz1
  · simp
  · rw [t,r _ hz1,eq_comm,y _ hz1,eq_comm]
  · rw [r _ hx1,t,y _ hx1]
  rw [r _ hx1,r _ hz1,eqV _ hx1 hz1]

private def hitsV (p : ℕ → Prop) [DecidablePred p] (P : PartitionV s) := (s.filter p).image P.part

private lemma lookupV (P : PartitionV s) (p : ℕ → Prop) [DecidablePred p] {b : S} :
    b ∈ hitsV p P ↔ b ∈ P.parts ∧ ∃ x ∈ b,p x := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨u,v⟩ := mem_filter.mp hx
    exact ⟨P.part_mem.mpr u,x,P.mem_part u,v⟩
  rintro ⟨u,x,hx,h⟩
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨P.subset u hx,h⟩,P.part_eq_of_mem u hx⟩

private lemma imgV (f : ℕ → S) {t : S} (h : t ⊆ s) :
    (t.image (splitBy s f).part).card=(t.image f).card := by
  let F := fun b => s.filter fun x => b=f x
  have e (x) (hx : x ∈ t) : (splitBy s f).part x=F (f x) := by
    ext i
    simp [F,splitBy,Finpartition.mem_part_ofSetSetoid_iff_rel,Setoid.ker,h hx]
  have v : t.image (splitBy s f).part = (t.image f).image F := by
    rw [image_image]
    exact image_congr e
  rw [v]
  apply card_image_of_injOn
  rintro b hb c _ r
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  have z : x ∈ F (f x) := mem_filter.mpr ⟨h hx,rfl⟩
  rw [r] at z
  exact (mem_filter.mp z).2.symm

private lemma extV (ha : a ∉ s) (P : PartitionV s) (b : S) (p : ℕ → Prop) [DecidablePred p] :
    (hitsV p (addV a P b)).card = (if p a then insert b (hitsV p P) else hitsV p P).card := by
  rw [hitsV,addV,imgV _ (filter_subset _ _)]
  have e : ((s.filter p).image (labelV a P b))=hitsV p P :=
    image_congr fun x hx => if_neg (by have := (mem_filter.mp hx).1;grind)
  rw [filter_insert]
  split <;> simp [e,labelV]

variable (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
private lemma subV (P : PartitionV s) : hitsV p P ⊆ P.parts :=
  fun _ h => ((lookupV P p).mp h).1

private lemma both (h : ∀ x,p x ∨ q x) (P : PartitionV s) :
    P.parts.card + (hitsV p P ∩ hitsV q P).card = (hitsV p P).card+(hitsV q P).card := by
  have u : hitsV p P ∪ hitsV q P = P.parts := by
    refine Subset.antisymm (union_subset (subV p P) (subV q P)) ?_
    intro b hb
    obtain ⟨x,hx⟩ := P.nonempty_of_mem_parts hb
    rw [mem_union,lookupV,lookupV]
    exact (h x).imp (fun t => ⟨hb,x,hx,t⟩) fun t => ⟨hb,x,hx,t⟩
  exact u ▸ card_union_add_card_inter (hitsV p P) (hitsV q P)

private lemma localSum (ha : a ∉ s) (hp : p a) (hq : ¬q a) (P : PartitionV s)
    (F : ℕ → ℕ → ℕ → ℕ) :
    ∑ b ∈ insert ∅ P.parts,F (hitsV p (addV a P b)).card (hitsV q (addV a P b)).card
      (addV a P b).parts.card =
    F ((hitsV p P).card+1) (hitsV q P).card (P.parts.card+1) +
    (hitsV p P).card * F (hitsV p P).card (hitsV q P).card P.parts.card +
    (P.parts.card-(hitsV p P).card) * F ((hitsV p P).card+1) (hitsV q P).card P.parts.card := by
  have z (b) : (addV a P b).parts.card = (insert b P.parts).card := by
    have e : s.image (labelV a P b)=s.image P.part := image_congr fun i hi => if_neg (by grind)
    rw [← partsV,addV,imgV _ (Subset.refl _),image_insert,e,partsV]
    simp [labelV]
  have t : ∅ ∉ hitsV p P := fun h => P.empty_notMem_parts (subV p P h)
  simp only [extV ha,hp,if_true,hq,if_false,z,sum_insert P.empty_notMem_parts,
    card_insert_of_notMem t,card_insert_of_notMem P.empty_notMem_parts]
  rw [add_assoc]
  congr 1
  rw [← sum_sdiff (subV p P),add_comm]
  congr 1
  · rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun b hb => by rw [insert_eq_of_mem hb,insert_eq_of_mem (subV p P hb)]
  rw [← card_sdiff_of_subset (subV p P),← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun b hb => by
    rw [card_insert_of_notMem (mem_sdiff.mp hb).2,insert_eq_of_mem (mem_sdiff.mp hb).1]

private def weight (i j k x y z : ℕ) := if x=i ∧ y=j ∧ x+y=z+k then 1 else 0
private def waysV (s : S) (i j k : ℕ) :=
  ∑ P : PartitionV s,weight i j k (hitsV p P).card (hitsV q P).card P.parts.card

set_option maxHeartbeats 1200000 in
private lemma nextV (h : ∀ x,p x ∨ q x) (ha : a ∉ s) (hp : p a) (hq : ¬q a) (i j k : ℕ) :
    waysV p q (insert a s) i j k = (if i≠0 then waysV p q s (i-1) j k else 0) +
      i * waysV p q s i j k + (if i≠0 ∧ k≠0 then (j+1-k) * waysV p q s (i-1) j (k-1) else 0) := by
  unfold waysV
  rw [extension ha]
  simp only [localSum p q ha hp hq,mul_sum,ite_sum_zero,← sum_add_distrib]
  refine sum_congr rfl fun P _ => ?_
  have := both p q h P
  unfold weight
  split_ifs <;> (try simp only [mul_zero,mul_one]) <;> omega

private def formV (u v i j k : ℕ) :=
  Nat.stirlingSecond u i * Nat.stirlingSecond v j * i.choose k * j.choose k * k.factorial
private def Law (s : S) := ∀ i j k, waysV p q s i j k =
  formV (s.filter p).card (s.filter q).card i j k

private lemma exchange (h : Law p q s) : Law q p s := by
  intro i j k
  have e : waysV q p s i j k=waysV p q s j i k := by
    unfold waysV
    refine sum_congr rfl fun P _ => ?_
    simp [weight,add_comm,and_left_comm]
  rw [e,h]
  unfold formV
  ring

private lemma advanceV (h : ∀ x,p x ∨ q x) (ha : a ∉ s) (hp : p a) (hq : ¬q a) (ih : Law p q s) :
    Law p q (insert a s) := by
  intro i j k
  rw [nextV p q h ha hp hq,filter_insert,filter_insert,if_pos hp,if_neg hq,
    card_insert_of_notMem (by simp [ha]),ih,ih,ih]
  cases i with
  | zero => simp [formV,Nat.stirlingSecond_succ_zero]
  | succ i =>
    cases k with
    | zero =>
      simp [formV,Nat.stirlingSecond_succ_succ]
      ring
    | succ k =>
      simp only [formV,Nat.succ_ne_zero,ne_eq,not_false_eq_true,and_self,if_true,Nat.add_sub_cancel,
        Nat.add_sub_add_right,Nat.stirlingSecond_succ_succ,Nat.choose_succ_succ' i k,Nat.factorial_succ]
      linear_combination (Nat.stirlingSecond (s.filter p).card i *
        Nat.stirlingSecond (s.filter q).card j * i.choose k * k.factorial) * (Nat.choose_succ_right_eq j k).symm

private lemma lawV (s : S) : Law Even Odd s := by
  induction s using Finset.induction_on with
  | empty =>
    let _ : Unique (PartitionV ∅) := inferInstanceAs (Unique (Finpartition (⊥ : S)))
    intro i j k
    have e : (default : PartitionV ∅).parts=∅ := Finpartition.parts_eq_empty_iff.mpr rfl
    rw [waysV,Fintype.sum_unique]
    cases i <;> cases j <;> cases k <;> simp [formV,hitsV,weight,e]
  | @insert a s ha ih =>
    rcases Nat.even_or_odd a with e|e
    · exact advanceV Even Odd Nat.even_or_odd ha e (Nat.not_odd_iff_even.mpr e) ih
    exact exchange Odd Even (advanceV Odd Even (fun x => (Nat.even_or_odd x).symm) ha e
      (Nat.not_even_iff_odd.mpr e) (exchange Even Odd ih))

private lemma sumV (s : S) (k : ℕ) :
    (∑ P : PartitionV s,if (P.parts.filter fun B => (∃ x ∈ B,Odd x) ∧ (∃ x ∈ B,Even x)).card=k
      then 1 else 0) = ∑ i ∈ range ((s.filter Even).card+1),
      ∑ j ∈ range ((s.filter Odd).card+1),waysV Even Odd s i j k := by
  unfold waysV
  simp_rw [sum_comm (s:=range ((s.filter Odd).card+1))]
  rw [sum_comm (s:=range ((s.filter Even).card+1))]
  refine sum_congr rfl fun P _ => ?_
  have v : (P.parts.filter fun B => (∃ x ∈ B, Odd x) ∧ ∃ x ∈ B,Even x)=
      hitsV Even P ∩ hitsV Odd P := by
    ext b
    simp only [mem_filter,mem_inter,lookupV]
    tauto
  have g (r : ℕ → Prop) [DecidablePred r] : (hitsV r P).card ≤ (s.filter r).card := card_image_le
  simp [v,weight,ite_and,g]
  have := both Even Odd Nat.even_or_odd P
  split_ifs <;> omega

private lemma par (n : ℕ) : ((Icc 1 n).filter Even).card=n/2 ∧
    ((Icc 1 n).filter Odd).card=(n+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show Icc 1 (n+1)=insert (n+1) (Icc 1 n) by ext;simp [mem_Icc];omega,
      filter_insert,filter_insert]
    split_ifs <;> simp [ih] <;> simp only [Nat.even_iff,Nat.odd_iff] at * <;> omega

private lemma mixed (n k : ℕ) : A124418 n k=k.factorial * A124526 n k := by
  rw [A124418,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,sumV,
    A124526,A049020,A049020]
  have v := lawV (Icc 1 n)
  unfold Law at v
  simp only [v,par,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold formV;ring

end

theorem OMA.solution : type_of% @OMA.S_oeis_a124529.main := by
  intro n
  simp only [a,mixed]
end
