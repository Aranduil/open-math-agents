import OMAReductions.R_arxiv_2008_00573_R4_H2_R1

/-!
# Removing spherical submaps in the marked tight problem

H1 is the quadrangular case. H2 covers the remaining minimum-three
instances with at most three threes or maximum at most five on one
side. H3 covers twos on just one side against nonquadrangular data.
H4 covers leaves and simultaneous twos. In H2 to H4 we may use
smaller positive instances, measured by total number of labels.

When both sides have at least four threes and maximum at least six,
the strong induction removes a tetrahedron or a second seven-edge
sphere. The new marks are the joining labels. Either can coincide
with its old mark, so the gluing lemma and certificate reader of
xa1 (#400782) are extended here to retain other labels on a side
whose joining label is marked. We use duality from the same source.
-/

namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1
/- Adapted from xa1 #400782 (Apache-2.0), with fresh labels retained
   on either side even when its mark is the joined label. -/
namespace ExtendedGlue
open Finset
section
variable (wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ)
  (hw : ∀ {V : Type} [DecidableEq V] (a : Bool → V) i, wt a i = (if a false = i then 1 else 0) + (if a true = i then 1 else 0))
variable (W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop)
  (hW : ∀ {V F : Type} [DecidableEq V] [DecidableEq F] (L : List ((Bool → V) × (Bool → F))) C,
    W L C ↔ (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l))
variable (O : ∀ {V F : Type}, List ((Bool → V) × (Bool → F)) → Prop)
  (hO : ∀ {V F : Type} (L : List ((Bool → V) × (Bool → F))), O L ↔
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a)
variable (P : ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop)
  (hP : ∀ x y I J, P x y I J ↔ ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    W L C ∧ O L)
variable (T : ℕ → ℕ → ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop)
  (hT : ∀ a b x y A B, T a b x y A B ↔ ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    C none none ∧ C i j ∧ W L C)
variable {V F U G : Type}
include hO in
theorem odd_push (L : List ((Bool → V) × (Bool → F))) (h : O L)
    (M : List ((Bool → U) × (Bool → G))) (l : V → U) (r : F → G) :
    O (L.map (fun p => (l ∘ p.1,r ∘ p.2)) ++ M) := by
  classical
  obtain ⟨b,hb,he,ho⟩ := (hO _).mp h
  let R := L.map (fun p => (l ∘ p.1,r ∘ p.2)) ++ M
  let f : Fin L.length → Fin R.length := fun i => ⟨i.val,by simp [R]; omega⟩
  let j := fun x : Fin L.length × Bool × Bool => (f x.1,x.2)
  have hj : Function.Injective j := by
    rintro ⟨i,a⟩ ⟨k,c⟩ eq
    simp only [j,Prod.mk.injEq] at eq
    exact Prod.ext (Fin.ext (congrArg (@Fin.val R.length) eq.1)) eq.2
  let B := Function.extend j (j ∘ b) id
  have Bj (x) : B (j x) = j (b x) := hj.extend_apply _ _ _
  have Bn (x) (h : x ∉ Set.range j) : B x = x := by
    simp [B,show ¬ ∃ a, j a = x from h]
  apply (hO R).mpr
  refine ⟨B,?_,?_,?_⟩
  · intro x
    by_cases k : x ∈ Set.range j
    · obtain ⟨a,rfl⟩ := k
      rw [Bj,Bj,hb a]
    rw [Bn x k,Bn x k]
  · intro x
    by_cases k : x ∈ Set.range j
    · obtain ⟨a,rfl⟩ := k
      rw [Bj]
      have get (i : Fin L.length) : R.get (f i) = (l ∘ (L.get i).1,r ∘ (L.get i).2) := by
        simp only [R,List.get_eq_getElem,f]
        rw [List.getElem_append_left (by simp),List.getElem_map]
      simp only [j,get,Function.comp_apply]
      exact congrArg (Prod.map l r) (he a)
    rw [Bn x k]
  · rintro ⟨s,h₁,h₂,h₃⟩
    refine ho ⟨s ∘ j,fun i => h₁ (f i),fun i => h₂ (f i),?_⟩
    intro a ha
    have H := h₃ (j a) (by rw [Bj]; exact hj.ne ha)
    rwa [Bj] at H

variable [DecidableEq V] [DecidableEq F] [DecidableEq U] [DecidableEq G]

include hw in
theorem wpush (l : V → U) (hl : Function.Injective l) (a : Bool → V) i :
    wt (l ∘ a) (l i) = wt a i := by simp [hw,hl.eq_iff]

include hw in
omit [DecidableEq V] in
theorem wmiss (l : V → U) (i : U) (hi : i ∉ Set.range l) (a : Bool → V) :
    wt (l ∘ a) i = 0 := by
  have h : ∀ z, l z ≠ i := fun z e => hi ⟨z,e⟩
  simp [hw,h]

include hw hW in
theorem sendWeb (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop)
    (old : W L C) (l : V → U) (r : F → G) (hl : Function.Injective l) (hr : Function.Injective r) :
    W (L.map fun p => (l ∘ p.1, r ∘ p.2)) (fun i j => ∃ a b, C a b ∧ i = l a ∧ j = r b) := by
  obtain ⟨ev,cv,rv,rf,gl⟩ := (hW _ _).mp old
  apply (hW _ _).mpr
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    simp only [List.map_map,Function.comp_def]
    by_cases hi : i ∈ Set.range l
    · obtain ⟨a,rfl⟩ := hi
      by_cases hj : j ∈ Set.range r
      · obtain ⟨b,rfl⟩ := hj
        simpa only [hw,hl.eq_iff,hr.eq_iff] using ev a b
      have hz : ∀ a, r a ≠ j := fun a e => hj ⟨a,e⟩
      simp [hw,hz]
    have hz : ∀ a, l a ≠ i := fun a e => hi ⟨a,e⟩
    simp [hw,hz]
  · intro p hp a b
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨_,_,cv q hq a b,rfl,rfl⟩
  · rintro z hz _ _ _ ⟨a,b,H,rfl,rfl⟩ ⟨c,d,K,h,rfl⟩
    obtain rfl := hl h
    exact rv (fun x y => z (l x) (r y)) (fun p hp => hz _ (List.mem_map.mpr ⟨p,hp,rfl⟩)) _ _ _ H K
  · rintro z hz _ _ _ ⟨a,b,H,rfl,rfl⟩ ⟨c,d,K,rfl,h⟩
    obtain rfl := hr h
    exact rf (fun x y => z (l x) (r y)) (fun p hp => hz _ (List.mem_map.mpr ⟨p,hp,rfl⟩)) _ _ _ H K
  · rintro z hz _ _ _ _ ⟨a,b,H,rfl,rfl⟩ ⟨c,d,K,rfl,rfl⟩
    exact gl (fun x y => z (l x) (r y)) (fun p hp => hz _ (List.mem_map.mpr ⟨p,hp,rfl⟩)) _ _ _ _ H K

include hW in
theorem unionWeb (L M : List ((Bool → V) × (Bool → F))) (C D : V → F → Prop)
    (a : V) (b : F) (old : W L C) (new : W M D) (hc : C a b) (hd : D a b)
    (meet : ∀ i j u v, C i j → D u v → (i = u → i = a) ∧ (j = v → j = b)) :
    W (L ++ M) (fun i j => C i j ∨ D i j) := by
  obtain ⟨ev,cv,rv,rf,gl⟩ := (hW _ _).mp old
  obtain ⟨ee,ce,re,fe,ge⟩ := (hW _ _).mp new
  apply (hW _ _).mpr
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    rw [List.map_append,List.sum_append]
    exact (ev i j).add (ee i j)
  · intro p hp i j
    exact (List.mem_append.mp hp).imp (fun h => cv _ h i j) (fun h => ce _ h i j)
  · intro z hz i j k
    specialize rv z (fun p h => hz p (List.mem_append_left _ h))
    specialize re z (fun p h => hz p (List.mem_append_right _ h))
    rintro (h|h) (l|l)
    · exact rv _ _ _ h l
    · obtain rfl := (meet _ _ _ _ h l).1 rfl
      exact (rv _ _ _ h hc).trans (re _ _ _ hd l)
    · obtain rfl := (meet _ _ _ _ l h).1 rfl
      exact (re _ _ _ h hd).trans (rv _ _ _ hc l)
    exact re _ _ _ h l
  · intro z hz j i k
    specialize rf z (fun p h => hz p (List.mem_append_left _ h))
    specialize fe z (fun p h => hz p (List.mem_append_right _ h))
    rintro (h|h) (l|l)
    · exact rf _ _ _ h l
    · obtain rfl := (meet _ _ _ _ h l).2 rfl
      exact (rf _ _ _ h hc).trans (fe _ _ _ hd l)
    · obtain rfl := (meet _ _ _ _ l h).2 rfl
      exact (fe _ _ _ h hd).trans (rf _ _ _ hc l)
    exact fe _ _ _ h l
  · intro z hz i j k l
    specialize gl z (fun p h => hz p (List.mem_append_left _ h))
    specialize ge z (fun p h => hz p (List.mem_append_right _ h))
    rintro (h|h) (p|p)
    · exact gl _ _ _ _ h p
    · exact (gl _ _ _ _ h hc).trans (ge _ _ _ _ hd p)
    · exact (ge _ _ _ _ h hd).trans (gl _ _ _ _ hc p)
    exact ge _ _ _ _ h p


omit [DecidableEq V] [DecidableEq U] in
theorem sumBag [Fintype V] [Fintype U] (d : V ⊕ U → ℕ) :
    univ.val.map d = univ.val.map (d ∘ Sum.inl) + univ.val.map (d ∘ Sum.inr) := by
  rw [← univ_disjSum_univ]
  change Multiset.map d (univ.val.map Sum.inl + univ.val.map Sum.inr) = _
  rw [Multiset.map_add,Multiset.map_map,Multiset.map_map]

theorem leftBag [Fintype V] (d e : V → ℕ) (i : V) (I : Multiset ℕ)
    (hh : univ.val.map d = d i ::ₘ I) (he : ∀ a, a ≠ i → e a = d a) :
    univ.val.map e = e i ::ₘ I := by
  have h : (univ : Finset V).val = i ::ₘ (univ.erase i).val := by
    rw [← Finset.cons_val (notMem_erase i univ)]
    congr 1
    ext a
    simp
  rw [h, Multiset.map_cons] at hh ⊢
  rw [← (Multiset.cons_inj_right _).mp hh]
  congr 1
  exact Multiset.map_congr rfl fun a ha => he a (mem_erase.mp ha).1

omit [DecidableEq V] [DecidableEq U] in
theorem put_inj (i : V) :
    Function.Injective (fun a : Option U => a.elim (Sum.inl i) (@Sum.inr V U)) := by
  rintro (_|a) (_|b) <;> simp

omit [DecidableEq V] [DecidableEq U] in
theorem put_meet (i a : V) (v : Option U)
    (h : Sum.inl a = v.elim (Sum.inl i) (@Sum.inr V U)) : a = i := by
  cases v <;> simp_all

include hw in
theorem sum_load {R S : Type} (L : List R) (M : List S) (i : V)
    (l : R → Bool → V) (r : S → Bool → Option U) (d : V ⊕ U → ℕ)
    (hd : ∀ j, d j =
      (L.map fun p => wt (fun c => Sum.inl (l p c)) j).sum +
      (M.map fun p => wt (fun c => (r p c).elim (Sum.inl i) Sum.inr) j).sum) :
    (∀ a, d (.inl a) = (L.map fun p => wt (l p) a).sum +
      if i = a then (M.map fun p => wt (r p) none).sum else 0) ∧
    (∀ b, d (.inr b) = (M.map fun p => wt (r p) (some b)).sum) := by
  have f (a : V) (u : Option U) : u.elim (Sum.inl i) Sum.inr = Sum.inl a ↔ u = none ∧ i = a := by
    cases u <;> simp
  have h (b : U) (u : Option U) : u.elim (Sum.inl i) Sum.inr = Sum.inr b ↔ u = some b := by
    cases u <;> simp
  constructor
  · intro a
    by_cases e : i = a
    · subst a; simp [hd,hw,f]
    simp [hd,hw,f,e]
  · intro b
    simp [hd,hw,h]

omit [DecidableEq U] in
theorem combineDeg [Fintype V] [Fintype U] (d : V → ℕ) (i : V)
    (e : Option U → ℕ) (i' : Option U) (f : V ⊕ U → ℕ)
    (x : ℕ) (I A : Multiset ℕ) (dx : d i = x) (h : univ.val.map d = x ::ₘ I)
    (ha : univ.val.map (e ∘ some) = A)
    (hf : (∀ a, f (.inl a) = d a + if i = a then e none else 0) ∧
      (∀ b, f (.inr b) = e (some b))) :
    univ.val.map f = (x + e none) ::ₘ (I+A) ∧
    f (i'.elim (Sum.inl i) Sum.inr) = if i'.isSome then e i' else x + e none := by
  subst x
  rw [sumBag, leftBag d _ i I h (by intro a hn; simp [hf.1,Ne.symm hn])]
  have eq : f ∘ Sum.inr = e ∘ some := funext hf.2
  rw [eq,ha,Multiset.cons_add]
  cases i' <;> simp [hf.1,hf.2]


include hw hW hO hP hT in
theorem glue {a b x y u w : ℕ} {A B I J : Multiset ℕ} (t : T a b x y A B) (p : P u w I J) :
    P (if x=0 then u+a else x) (if y=0 then w+b else y)
      (if x=0 then A + I else A + ((u+a) ::ₘ I)) (if y=0 then B + J else B + ((w+b) ::ₘ J)) := by
  obtain ⟨n,m,M,D,i',j',ha,hb,hA,hB,hx,hy,hd,hd',hm⟩ := (hT _ _ _ _ _ _).mp t
  obtain ⟨X,Y,fx,fy,ix,iy,L,C,i,j,hi,hj,hu,hw',hc,hl,ho⟩ := (hP _ _ _ _).mp p
  change (M.map fun z => wt z.1 none).sum = a at ha
  change (M.map fun z => wt z.2 none).sum = b at hb
  let l : Option (Fin n) → X ⊕ Fin n := fun v => v.elim (Sum.inl i) Sum.inr
  let r : Option (Fin m) → Y ⊕ Fin m := fun v => v.elim (Sum.inl j) Sum.inr
  let L' := L.map (fun p => ((@Sum.inl X (Fin n)) ∘ p.1,(@Sum.inl Y (Fin m)) ∘ p.2))
  let M' := M.map (fun p => (l ∘ p.1,r ∘ p.2))
  let C' : X ⊕ Fin n → Y ⊕ Fin m → Prop := fun a b => ∃ v w, C v w ∧ a = Sum.inl v ∧ b = Sum.inl w
  let D' : X ⊕ Fin n → Y ⊕ Fin m → Prop := fun a b => ∃ v w, D v w ∧ a = l v ∧ b = r w
  have hl' : W L' C' := sendWeb @wt @hw @W @hW L C hl _ _ Sum.inl_injective Sum.inl_injective
  have hm' : W M' D' := sendWeb @wt @hw @W @hW M D hm _ _ (put_inj i) (put_inj j)
  have hg := unionWeb @wt @W @hW L' M' C' D' (.inl i) (.inl j) hl' hm'
    ⟨i,j,hc,rfl,rfl⟩ ⟨none,none,hd,rfl,rfl⟩ (by
      rintro _ _ _ _ ⟨c,d,_,rfl,rfl⟩ ⟨e,f,_,rfl,rfl⟩
      exact ⟨fun h => congrArg Sum.inl (put_meet _ _ _ h),fun h => congrArg Sum.inl (put_meet _ _ _ h)⟩)
  let d := fun v => ((L' ++ M').map fun z => wt z.1 v).sum
  let f := fun v => ((L' ++ M').map fun z => wt z.2 v).sum
  have dx := sum_load @wt @hw L M i Prod.fst Prod.fst d (U := Fin n) (by
    intro k; simp only [d,L',M',l,List.map_append,List.sum_append,List.map_map,Function.comp_def])
  have dy := sum_load @wt @hw L M j Prod.snd Prod.snd f (U := Fin m) (by
    intro k; simp only [f,L',M',r,List.map_append,List.sum_append,List.map_map,Function.comp_def])
  obtain ⟨h₁,h₂⟩ := combineDeg _ i (fun v => (M.map fun z => wt z.1 v).sum) i' d u I _ hu hi hA dx
  obtain ⟨h₃,h₄⟩ := combineDeg _ j (fun v => (M.map fun z => wt z.2 v).sum) j' f w J _ hw' hj hB dy
  apply (hP _ _ _ _).mpr
  refine ⟨X ⊕ Fin n,Y ⊕ Fin m,inferInstance,inferInstance,inferInstance,inferInstance,L' ++ M',
    fun a b => C' a b ∨ D' a b,l i',r j',?_,?_,?_,?_,.inr ⟨i',j',hd',rfl,rfl⟩,hg,
    odd_push O hO L ho M' Sum.inl Sum.inl⟩
  · change univ.val.map d = _
    rw [h₁,ha]
    by_cases h : x = 0
    · simp [h,add_comm]
    simp [h,Multiset.add_cons,add_comm,Multiset.cons_swap]
  · change univ.val.map f = _
    rw [h₃,hb]
    by_cases h : y = 0
    · simp [h,add_comm]
    simp [h,Multiset.add_cons,add_comm,Multiset.cons_swap]
  · change d (l i') = _
    unfold l
    rw [h₂]
    split at hx
    · rename_i e
      rw [if_pos e,if_neg hx.2]
      exact hx.1
    · rename_i e
      rw [if_neg e,if_pos hx]
      exact congrArg (u + ·) ha
  · change f (r j') = _
    unfold r
    rw [h₄]
    split at hy
    · rename_i e
      rw [if_pos e,if_neg hy.2]
      exact hy.1
    · rename_i e
      rw [if_neg e,if_pos hy]
      exact congrArg (w + ·) hb
theorem tree {X K : Type} [BEq K] [LawfulBEq K] (k : X → K) (adj : X → X → Bool)
    (S : List X) (z : X → Bool) (hz : ∀ p q, adj p q → k p = k q → z p = z q)
    (check : (S.foldr (fun p (v : Bool × List X) =>
      (v.1 && (v.2.all (fun q => k p != k q) || v.2.any (fun q => k p == k q && adj p q)), p :: v.2))
        (true,[])).1 = true) :
    ∀ p ∈ S, ∀ q ∈ S, k p = k q → z p = z q := by
  let step := fun p (v : Bool × List X) =>
    (v.1 && (v.2.all (fun q => k p != k q) || v.2.any (fun q => k p == k q && adj p q)), p :: v.2)
  have tail (A : List X) : (A.foldr step (true,[])).2 = A := by
    induction A with
    | nil => rfl
    | cons a A ih => exact congrArg (a :: ·) ih
  change (S.foldr step (true,[])).1 = true at check
  induction S with
  | nil => simp
  | cons a A ih =>
    rw [List.foldr_cons] at check
    change ((A.foldr step (true,[])).1 && ((A.foldr step (true,[])).2.all (fun q => k a != k q) ||
      (A.foldr step (true,[])).2.any (fun q => k a == k q && adj a q))) = true at check
    simp only [tail,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.any_eq_true,
      bne_iff_ne,beq_iff_eq] at check
    specialize ih check.1
    have top (q) (hq : q ∈ A) (e : k a = k q) : z a = z q := by
      obtain ⟨b,hb,eb,ha⟩ := check.2.resolve_left (fun h => h q hq e)
      exact (hz a b ha eb).trans (ih b hb q hq (eb.symm.trans e))
    intro p hp q hq e
    rcases List.mem_cons.mp hp with rfl|hp' <;> rcases List.mem_cons.mp hq with rfl|hq'
    · rfl
    · exact top _ hq' e
    · exact (top _ hp' e.symm).symm
    exact ih _ hp' _ hq' e

include hw hW hT in
theorem cert (a b x y : ℕ) (A B : Multiset ℕ) (n m : ℕ)
    (L : List ((Bool → (Option (Fin n))) × (Bool → (Option (Fin m))))) (i : (Option (Fin n))) (j : (Option (Fin m)))
    (C S R : List ((Option (Fin n)) × (Option (Fin m))))
    (check :
    let d := fun u => (L.map fun r => ((if r.1 false = u then 1 else 0) + (if r.1 true = u then 1 else 0))).sum
    let t := fun v => (L.map fun r => ((if r.2 false = v then 1 else 0) + (if r.2 true = v then 1 else 0))).sum
    let adj := fun p q : (Option (Fin n)) × (Option (Fin m)) => L.any fun r => decide (
      ((p.1 = r.1 false ∨ p.1 = r.1 true) ∧ (p.2 = r.2 false ∨ p.2 = r.2 true)) ∧
      ((q.1 = r.1 false ∨ q.1 = r.1 true) ∧ (q.2 = r.2 false ∨ q.2 = r.2 true)))
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    (none,none) ∈ C ∧ (i,j) ∈ C ∧
    (∀ u v, (L.map fun r => ((if r.1 false = u then 1 else 0) + (if r.1 true = u then 1 else 0)) * ((if r.2 false = v then 1 else 0) + (if r.2 true = v then 1 else 0))).sum % 2 = 0) ∧
    (∀ r ∈ L, ∀ b c, (r.1 b,r.2 c) ∈ C) ∧
    (∀ p ∈ C, p ∈ S ∧ p ∈ R) ∧
    (S.foldr (fun p (v : Bool × List ((Option (Fin n)) × (Option (Fin m)))) =>
      (v.1 && (v.2.all (fun q => Prod.fst p != Prod.fst q) || v.2.any (fun q => Prod.fst p == Prod.fst q && adj p q)), p :: v.2))
        (true,[])).1 = true ∧
    (R.foldr (fun p (v : Bool × List ((Option (Fin n)) × (Option (Fin m)))) =>
      (v.1 && (v.2.all (fun q => Prod.snd p != Prod.snd q) || v.2.any (fun q => Prod.snd p == Prod.snd q && adj p q)), p :: v.2))
        (true,[])).1 = true ∧
    (C.foldr (fun p (v : Bool × List ((Option (Fin n)) × (Option (Fin m)))) =>
      (v.1 && (v.2.all (fun q => (fun _ => ()) p != (fun _ => ()) q) || v.2.any (fun q => (fun _ => ()) p == (fun _ => ()) q && adj p q)), p :: v.2))
        (true,[])).1 = true) : T a b x y A B := by
  dsimp only at check
  obtain ⟨ha,hb,hd,ht,hx,hy,hc,hij,he,hcov,htree,h₁,h₂,h₃⟩ := check
  apply (hT _ _ _ _ _ _).mpr
  refine ⟨n,m,L,fun u v => (u,v) ∈ C,i,j,?_,?_,?_,?_,?_,?_,hc,hij,?_⟩
  · simpa only [hw] using ha
  · simpa only [hw] using hb
  · simpa only [hw] using hd
  · simpa only [hw] using ht
  · simpa only [hw] using hx
  · simpa only [hw] using hy
  apply (hW _ _).mpr
  refine ⟨fun u v => Nat.even_iff.mpr (by simpa only [hw] using he u v),hcov,?_,?_,?_⟩
  · intro z hz i j l hp hq
    refine tree Prod.fst _ S (fun p => z p.1 p.2) ?_ h₁ (i,j) ((htree _ hp).1) (i,l) ((htree _ hq).1) rfl
    rintro ⟨c,d⟩ ⟨e,f⟩ hadj eq
    simp only [List.any_eq_true,decide_eq_true_eq] at hadj
    obtain ⟨r,hr,⟨hc,hd⟩,he,hf⟩ := hadj
    simp only at hc hd he hf eq ⊢
    subst e
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> rcases hf with rfl|rfl <;>
      first | rfl | exact hz r hr false | exact hz r hr true | exact (hz r hr false).symm | exact (hz r hr true).symm
  · intro z hz j i l hp hq
    refine tree Prod.snd _ R (fun p => z p.1 p.2) ?_ h₂ (i,j) ((htree _ hp).2) (l,j) ((htree _ hq).2) rfl
    rintro ⟨c,d⟩ ⟨e,f⟩ hadj eq
    simp only [List.any_eq_true,decide_eq_true_eq] at hadj
    obtain ⟨r,hr,⟨hc,hd⟩,he,hf⟩ := hadj
    simp only at hc hd he hf eq ⊢
    subst f
    rcases hd with rfl|rfl <;> rcases hc with rfl|rfl <;> rcases he with rfl|rfl <;>
      first | rfl | exact hz r hr false | exact hz r hr true | exact (hz r hr false).symm | exact (hz r hr true).symm
  · intro z hz i j k l hp hq
    refine tree (fun _ => ()) _ C (fun p => z p.1 p.2) ?_ h₃ (i,j) hp (k,l) hq rfl
    rintro ⟨c,d⟩ ⟨e,f⟩ hadj eq
    simp only [List.any_eq_true,decide_eq_true_eq] at hadj
    obtain ⟨r,hr,⟨hc,hd⟩,he,hf⟩ := hadj
    simp only at hc hd he hf eq ⊢
    trans z (r.1 false) (r.2 false)
    · rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
        first | rfl | exact hz r hr true false | exact hz r hr false true | exact hz r hr true true
    symm
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;>
      first | rfl | exact hz r hr true false | exact hz r hr false true | exact hz r hr true true

-- Cell codes are two decimal digits and rectangle codes are four (both vertices first).
-- Out-of-range indices denote the common labels. Fresh marked indices are zero. A joining mark uses none.
include hw hW hT in
theorem readTile (a b x y : ℕ) (A B : Multiset ℕ) (n m : ℕ)
    (edges c s r : List ℕ)
    (check :
    let u := fun a : ℕ => if h : a < n then some (⟨a,h⟩ : Fin n) else none
    let v := fun a : ℕ => if h : a < m then some (⟨a,h⟩ : Fin m) else none
    let cell := fun a : ℕ => (u (a/10), v (a%10))
    let L := edges.map fun a =>
      ((fun k : Bool => u (if k then a/100%10 else a/1000)),
       (fun k : Bool => v (if k then a%10 else a/10%10)))
    let C := c.map cell
    let S := s.map cell
    let R := r.map cell
    let i := u (if x = 0 then n else 0)
    let j := v (if y = 0 then m else 0)
    let d := fun u => (L.map fun r => ((if r.1 false = u then (1 : ℕ) else 0) + (if r.1 true = u then (1 : ℕ) else 0))).sum
    let t := fun v => (L.map fun r => ((if r.2 false = v then (1 : ℕ) else 0) + (if r.2 true = v then (1 : ℕ) else 0))).sum
    let adj := fun p q : (Option (Fin n)) × (Option (Fin m)) => L.any fun r => decide (
      ((p.1 = r.1 false ∨ p.1 = r.1 true) ∧ (p.2 = r.2 false ∨ p.2 = r.2 true)) ∧
      ((q.1 = r.1 false ∨ q.1 = r.1 true) ∧ (q.2 = r.2 false ∨ q.2 = r.2 true)))
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    (none,none) ∈ C ∧ (i,j) ∈ C ∧
    (∀ u v, (L.map fun r => ((if r.1 false = u then (1 : ℕ) else 0) + (if r.1 true = u then (1 : ℕ) else 0)) * ((if r.2 false = v then (1 : ℕ) else 0) + (if r.2 true = v then (1 : ℕ) else 0))).sum % 2 = 0) ∧
    (∀ r ∈ L, ∀ b c, (r.1 b,r.2 c) ∈ C) ∧
    (∀ p ∈ C, p ∈ S ∧ p ∈ R) ∧
    (S.foldr (fun p (v : Bool × List ((Option (Fin n)) × (Option (Fin m)))) =>
      (v.1 && (v.2.all (fun q => Prod.fst p != Prod.fst q) || v.2.any (fun q => Prod.fst p == Prod.fst q && adj p q)), p :: v.2))
        (true,[])).1 = true ∧
    (R.foldr (fun p (v : Bool × List ((Option (Fin n)) × (Option (Fin m)))) =>
      (v.1 && (v.2.all (fun q => Prod.snd p != Prod.snd q) || v.2.any (fun q => Prod.snd p == Prod.snd q && adj p q)), p :: v.2))
        (true,[])).1 = true ∧
    (C.foldr (fun p (v : Bool × List ((Option (Fin n)) × (Option (Fin m)))) =>
      (v.1 && (v.2.all (fun q => (fun _ => ()) p != (fun _ => ()) q) || v.2.any (fun q => (fun _ => ()) p == (fun _ => ()) q && adj p q)), p :: v.2))
        (true,[])).1 = true) : T a b x y A B := by
    let u := fun a : ℕ => if h : a < n then some (⟨a,h⟩ : Fin n) else none
    let v := fun a : ℕ => if h : a < m then some (⟨a,h⟩ : Fin m) else none
    let cell := fun a : ℕ => (u (a/10), v (a%10))
    let L := edges.map fun a =>
      ((fun k : Bool => u (if k then a/100%10 else a/1000)),
       (fun k : Bool => v (if k then a%10 else a/10%10)))
    let C := c.map cell
    let S := s.map cell
    let R := r.map cell
    let i := u (if x = 0 then n else 0)
    let j := v (if y = 0 then m else 0)
    exact cert @wt @hw @W @hW T hT a b x y A B n m L i j C S R check

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tetraAA : T 3 3 3 3 (3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [3003, 2112, 3201, 1313, 1032, 220] [33, 31, 30, 22, 21, 20, 13, 11, 12, 3, 2, 0]
    [33, 31, 30, 22, 21, 20, 13, 12, 11, 3, 2, 0] [33, 13, 3, 22, 12, 2, 31, 21, 11, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tetraAB : T 3 3 3 0 (3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [3003, 2112, 3201, 1313, 1032, 220] [33, 31, 30, 22, 21, 20, 13, 11, 12, 3, 2, 0]
    [33, 31, 30, 22, 21, 20, 13, 12, 11, 3, 2, 0] [33, 13, 3, 22, 12, 2, 31, 21, 11, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tetraBA : T 3 3 0 3 (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [3003, 2112, 3201, 1313, 1032, 220] [33, 31, 30, 22, 21, 20, 13, 11, 12, 3, 2, 0]
    [33, 31, 30, 22, 21, 20, 13, 12, 11, 3, 2, 0] [33, 13, 3, 22, 12, 2, 31, 21, 11, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem tetraBB : T 3 3 0 0 (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [3003, 2112, 3201, 1313, 1032, 220] [33, 31, 30, 22, 21, 20, 13, 11, 12, 3, 2, 0]
    [33, 31, 30, 22, 21, 20, 13, 12, 11, 3, 2, 0] [33, 13, 3, 22, 12, 2, 31, 21, 11, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem extAC : T 4 2 4 3 (3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 4
    [1003, 2023, 1213, 3212, 3040, 342, 3101] [34, 32, 31, 30, 23, 22, 21, 13, 11, 10, 4, 2, 3, 0]
    [34, 32, 31, 30, 23, 22, 21, 13, 11, 10, 4, 2, 3, 0] [34, 4, 23, 13, 3, 32, 22, 2, 31, 21, 11, 30, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem extAB : T 4 2 4 0 (3 ::ₘ 3 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 4
    [1013, 2023, 1203, 3202, 3041, 342, 3110] [34, 32, 31, 30, 23, 22, 20, 13, 10, 11, 4, 2, 3, 1]
    [34, 32, 31, 30, 23, 22, 20, 13, 11, 10, 4, 2, 3, 1] [34, 4, 23, 13, 3, 32, 22, 2, 31, 11, 1, 30, 20, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)

theorem peel {x a s k : ℕ} {I A : Multiset ℕ}
    (h : (A ≤ I ∧ if s = 0 then a+2 ≤ x else x=s ∧ ∃ z ∈ I-A, a+2 ≤ z)) (hi : ∀ i ∈ I, k ≤ i) :
    ∃ u : ℕ, ∃ K : Multiset ℕ, 2 ≤ u ∧ (∀ i ∈ K, k ≤ i) ∧
      (if s = 0 then u + a else s) = x ∧
      (if s = 0 then A + K else A + ((u + a) ::ₘ K)) = I ∧
      I.card = A.card + K.card + (if s = 0 then 0 else 1) ∧
      x + I.sum = u + K.sum + a + s + A.sum := by
  obtain ⟨ha,h⟩ := h
  have e : A + (I - A) = I := add_tsub_cancel_of_le ha
  have hu : ∀ i ∈ I - A, k ≤ i := fun i h => hi i (Multiset.mem_of_le tsub_le_self h)
  split at h
  · rename_i hz
    subst s
    refine ⟨x-a,I-A,by omega,hu,by simp; omega,by simpa using e,?_,?_⟩
    · simpa using (congrArg Multiset.card e).symm
    · have j := congrArg Multiset.sum e
      rw [Multiset.sum_add] at j
      omega
  · rename_i hs
    obtain ⟨rfl,z,hz,h⟩ := h
    obtain ⟨K,eq⟩ := Multiset.exists_cons_of_mem hz
    rw [eq] at hu e
    refine ⟨z-a,K,by omega,fun i h => hu i (Multiset.mem_cons_of_mem h),by simp [hs],?_,?_,?_⟩
    · rw [if_neg hs,show z-a+a=z by omega,e]
    · have j := congrArg Multiset.card e
      rw [Multiset.card_add, Multiset.card_cons] at j
      rw [if_neg hs]
      omega
    · have j := congrArg Multiset.sum e
      rw [Multiset.sum_add, Multiset.sum_cons] at j
      omega

set_option maxHeartbeats 800000 in
include hw hW hO hP hT in
theorem insertSphere {a b s t x y k : ℕ} {I J A B : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, k ≤ i) → (∀ j ∈ L, k ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, k ≤ i) (hj : ∀ j ∈ J, k ≤ j)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : y + J.sum = x + I.sum)
    (h : T a b s t A B) (u : (A ≤ I ∧ if s = 0 then a+2 ≤ x else x=s ∧ ∃ z ∈ I-A, a+2 ≤ z)) (v : (B ≤ J ∧ if t = 0 then b+2 ≤ y else y=t ∧ ∃ z ∈ J-B, b+2 ≤ z))
    (bal : let m := A.card + B.card + (if s = 0 then 0 else 1) + (if t = 0 then 0 else 1)
           0 < m ∧ a + s + A.sum = 2*m ∧ b + t + B.sum = 2*m) : P x y I J := by
  obtain ⟨c,K,hc,hK,cx,cI,ca,cs⟩ := peel u hi
  obtain ⟨d,L,hd,hL,dy,dJ,da,ds⟩ := peel v hj
  dsimp only at bal
  have p := ih c d K L (by omega) hc hd hK hL (by omega) (by omega)
  have w := glue @wt @hw @W @hW @O @hO P hP T hT h p
  rwa [cx,dy,cI,dJ] at w

theorem fresh3 {x a n : ℕ} {I : Multiset ℕ} (lx : (∃ a ∈ x ::ₘ I, 6 ≤ a))
    (hx : x = 3 ∨ x = 4) (ha : a ≤ 4) (hn : n ≤ I.count 3) :
    Multiset.replicate n 3 ≤ I ∧ (if x = 0 then a+2 ≤ x else x=x ∧ ∃ z ∈ I-Multiset.replicate n 3, a+2 ≤ z) := by
  refine ⟨Multiset.le_count_iff_replicate_le.mp hn,?_⟩
  rw [if_neg (by omega : x ≠ 0)]
  obtain ⟨k,hk,h⟩ := lx
  have e : k ∈ I := (Multiset.mem_cons.mp hk).resolve_left (by omega)
  refine ⟨rfl,k,Multiset.count_pos.mp ?_,by omega⟩
  rw [Multiset.count_sub,Multiset.count_eq_zero_of_notMem (s:=Multiset.replicate n 3) (a:=k) (by intro hmem; have := Multiset.eq_of_mem_replicate hmem; omega)]
  simpa using Multiset.count_pos.mpr e

theorem join3 {x a n : ℕ} {I : Multiset ℕ} (hx : a + 2 ≤ x) (hn : n ≤ I.count 3) :
    Multiset.replicate n 3 ≤ I ∧ (if (0:ℕ) = 0 then a+2 ≤ x else x=0 ∧ ∃ z ∈ I-Multiset.replicate n 3, a+2 ≤ z) :=
  ⟨Multiset.le_count_iff_replicate_le.mp hn,by simpa using hx⟩


theorem goodSide {x : ℕ} {I : Multiset ℕ} (h : ((∀ a ∈ x ::ₘ I, 3 ≤ a) ∧ (∃ a ∈ x ::ₘ I, 6 ≤ a) ∧ 4 ≤ (x ::ₘ I).count 3)) :
    ((x = 3 ∧ 3 ≤ I.count 3) ∨ (x = 4 ∧ 4 ≤ I.count 3) ∨ (5 ≤ x ∧ 4 ≤ I.count 3)) ∧
    (∃ a ∈ x ::ₘ I, 6 ≤ a) := by
  obtain ⟨h,l,c⟩ := h
  have u := h x (Multiset.mem_cons_self _ _)
  rw [Multiset.count_cons] at c
  exact ⟨by split at c <;> omega,l⟩

include hw hW hO hP hT in
theorem goodFour {k : ℕ} {y : ℕ} {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, k ≤ i) → (∀ j ∈ L, k ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ i ∈ I, k ≤ i) (hj : ∀ j ∈ J, k ≤ j)
    (sx : 4 + I.sum = 2*(I.card + J.card + 2)) (sy : y + J.sum = 4 + I.sum)
    (lx : (∃ a ∈ 4 ::ₘ I, 6 ≤ a)) (cx : 2 ≤ I.count 3) (gy : ((∀ a ∈ y ::ₘ J, 3 ≤ a) ∧ (∃ a ∈ y ::ₘ J, 6 ≤ a) ∧ 4 ≤ (y ::ₘ J).count 3)) : P 4 y I J := by
  obtain ⟨d,ly⟩ := goodSide gy
  have u := fresh3 (a:=4) lx (Or.inr rfl) le_rfl cx
  by_cases h : y = 3
  · subst y
    have v := fresh3 (a:=2) (n:=3) ly (Or.inl rfl) (by decide) (by omega)
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy (extAC @wt @hw @W @hW T hT) u v (by decide)
  · have v := join3 (x:=y) (a:=2) (n:=4) (I:=J) (by omega) (by omega)
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy (extAB @wt @hw @W @hW T hT) u v (by decide)

include hw hW hO hP hT in
theorem good {k : ℕ} : ∀ (x y : ℕ) (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, k ≤ i) → (∀ j ∈ L, k ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, k ≤ a) → (∀ b ∈ J, k ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    (((∀ a ∈ x ::ₘ I, 3 ≤ a) ∧ (∃ a ∈ x ::ₘ I, 6 ≤ a) ∧ 4 ≤ (x ::ₘ I).count 3) ∧ ((∀ a ∈ y ::ₘ J, 3 ≤ a) ∧ (∃ a ∈ y ::ₘ J, 6 ≤ a) ∧ 4 ≤ (y ::ₘ J).count 3)) → P x y I J := by
  intro x y I J ih hx hy hi hj sx sy h
  obtain ⟨dx,lx⟩ := goodSide h.1
  obtain ⟨dy,ly⟩ := goodSide h.2
  by_cases a : x = 4
  · subst x
    exact goodFour @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy lx (by omega) h.2
  by_cases b : y = 4
  · subst y
    exact OMA.R_arxiv_2008_00573_R4_H2_R1.flipP @wt @W @hW @O @hO P hP _ _ _ _ (goodFour @wt @hw @W @hW @O @hO P hP T hT (by rwa [add_comm]) hj hi (by omega) sy.symm ly (by omega) h.1)
  by_cases r : x = 3
  · subst x
    have u := fresh3 (a:=3) (n:=2) lx (Or.inl rfl) (by decide) (by omega)
    by_cases s : y = 3
    · subst y
      have v := fresh3 (a:=3) (n:=2) ly (Or.inl rfl) (by decide) (by omega)
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy (tetraAA @wt @hw @W @hW T hT) u v (by decide)
    · have v := join3 (x:=y) (a:=3) (n:=3) (I:=J) (by omega) (by omega)
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy (tetraAB @wt @hw @W @hW T hT) u v (by decide)
  · have u := join3 (x:=x) (a:=3) (n:=3) (I:=I) (by omega) (by omega)
    by_cases s : y = 3
    · subst y
      have v := fresh3 (a:=3) (n:=2) ly (Or.inl rfl) (by decide) (by omega)
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy (tetraBA @wt @hw @W @hW T hT) u v (by decide)
    · have v := join3 (x:=y) (a:=3) (n:=3) (I:=J) (by omega) (by omega)
      exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy (tetraBB @wt @hw @W @hW T hT) u v (by decide)

end
end ExtendedGlue

open Finset

def H1 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  ∀ x (I J : Multiset ℕ), 2 ≤ x → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, b = 4) →
    x + I.sum = 2*(I.card + J.card + 2) → 4 + J.sum = x + I.sum → P x 4 I J

def H2 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    3 ≤ x → 3 ≤ y → (∀ a ∈ I, 3 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    (∃ a ∈ x ::ₘ I, a ≠ 4) → (∃ b ∈ y ::ₘ J, b ≠ 4) →
    ((x ::ₘ I).count 3 ≤ 3 ∨ ∀ a ∈ x ::ₘ I, a ≤ 5) → P x y I J

def H3 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    2 ∈ x ::ₘ I → (∀ b ∈ y ::ₘ J, 3 ≤ b) → (∃ b ∈ y ::ₘ J, b ≠ 4) → P x y I J

def H4 : Prop :=
  let P := fun (x y : ℕ) (I J : Multiset ℕ) =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let d := fun u => (L.map fun r => A r.1 u).sum
    let t := fun v => (L.map fun r => B r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    ((∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)) ∧
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    (1 ∈ I ∨ (2 ∈ x ::ₘ I ∧ 2 ∈ y ::ₘ J)) → P x y I J


theorem assemble (P : ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop)
    (flip : ∀ x y I J, P x y I J → P y x J I)
    (good : ∀ (x y : ℕ) (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    (((∀ a ∈ x ::ₘ I, 3 ≤ a) ∧ (∃ a ∈ x ::ₘ I, 6 ≤ a) ∧ 4 ≤ (x ::ₘ I).count 3) ∧ ((∀ a ∈ y ::ₘ J, 3 ≤ a) ∧ (∃ a ∈ y ::ₘ J, 6 ≤ a) ∧ 4 ≤ (y ::ₘ J).count 3)) → P x y I J)
    (quad : ∀ x (I J : Multiset ℕ), 2 ≤ x → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, b = 4) →
    x + I.sum = 2*(I.card + J.card + 2) → 4 + J.sum = x + I.sum → P x 4 I J)
    (dense : ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    3 ≤ x → 3 ≤ y → (∀ a ∈ I, 3 ≤ a) → (∀ b ∈ J, 3 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    (∃ a ∈ x ::ₘ I, a ≠ 4) → (∃ b ∈ y ::ₘ J, b ≠ 4) →
    ((x ::ₘ I).count 3 ≤ 3 ∨ ∀ a ∈ x ::ₘ I, a ≤ 5) → P x y I J)
    (bi : ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, 2 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    2 ∈ x ::ₘ I → (∀ b ∈ y ::ₘ J, 3 ≤ b) → (∃ b ∈ y ::ₘ J, b ≠ 4) → P x y I J)
    (rest : ∀ x y (I J : Multiset ℕ),
    (∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L) →
    2 ≤ x → 2 ≤ y → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
    x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum →
    (1 ∈ I ∨ (2 ∈ x ::ₘ I ∧ 2 ∈ y ::ₘ J)) → P x y I J)
    (n : ℕ) : ∀ x y (I J : Multiset ℕ), I.card + J.card = n →
      2 ≤ x → 2 ≤ y → (∀ a ∈ I, 1 ≤ a) → (∀ b ∈ J, 1 ≤ b) →
      x + I.sum = 2*(I.card + J.card + 2) → y + J.sum = x + I.sum → P x y I J := by
  induction n using Nat.strong_induction_on with
  | h n hyp =>
    intro x y I J hn hx hy hi hj sx sy
    subst n
    have ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
        2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
        u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L := fun u v K L lt => hyp _ lt u v K L rfl
    have rev : ∀ u v (K L : Multiset ℕ), K.card + L.card < J.card + I.card →
        2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
        u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L := by rwa [Nat.add_comm J.card I.card]
    have sy' : y + J.sum = 2*(J.card + I.card + 2) := by omega
    by_cases u : 1 ∈ I
    · exact rest x y I J ih hx hy hi hj sx sy (Or.inl u)
    by_cases v : 1 ∈ J
    · exact flip _ _ _ _ (rest y x J I rev hy hx hj hi sy' sy.symm (Or.inl v))
    have i2 : ∀ a ∈ I, 2 ≤ a := by
      intro a ha
      have := hi a ha
      have : a ≠ 1 := by rintro rfl; contradiction
      omega
    have j2 : ∀ b ∈ J, 2 ≤ b := by
      intro b hb
      have := hj b hb
      have : b ≠ 1 := by rintro rfl; contradiction
      omega
    by_cases rx : ∃ a ∈ x ::ₘ I, a ≠ 4
    case neg =>
      push Not at rx
      have h := rx x (Multiset.mem_cons_self _ _)
      subst x
      exact flip _ _ _ _ (quad y J I hy j2 (fun a ha => rx a (Multiset.mem_cons_of_mem ha)) sy' sy.symm)
    by_cases ry : ∃ b ∈ y ::ₘ J, b ≠ 4
    case neg =>
      push Not at ry
      have h := ry y (Multiset.mem_cons_self _ _)
      subst y
      exact quad x I J hx i2 (fun b hb => ry b (Multiset.mem_cons_of_mem hb)) sx sy
    have raise : ∀ (z : ℕ) (K : Multiset ℕ), 2 ≤ z → (∀ a ∈ K, 2 ≤ a) →
        2 ∉ z ::ₘ K → ∀ a ∈ z ::ₘ K, 3 ≤ a := by
      intro z K hz hK h a ha
      have hh : a ≠ 2 := by rintro rfl; contradiction
      rcases Multiset.mem_cons.mp ha with rfl|h'
      · omega
      · have := hK a h'; omega
    by_cases i : 2 ∈ x ::ₘ I
    · by_cases j : 2 ∈ y ::ₘ J
      · exact rest x y I J ih hx hy hi hj sx sy (Or.inr ⟨i,j⟩)
      · exact bi x y I J ih hx hy i2 j2 sx sy i (raise y J hy j2 j) ry
    have ax := raise x I hx i2 i
    by_cases j : 2 ∈ y ::ₘ J
    · exact flip _ _ _ _ (bi y x J I rev hy hx j2 i2 sy' sy.symm j ax rx)
    have ay := raise y J hy j2 j
    have x3 := ax x (Multiset.mem_cons_self _ _)
    have y3 := ay y (Multiset.mem_cons_self _ _)
    have i3 : ∀ a ∈ I, 3 ≤ a := fun a ha => ax _ (Multiset.mem_cons_of_mem ha)
    have j3 : ∀ b ∈ J, 3 ≤ b := fun b hb => ay _ (Multiset.mem_cons_of_mem hb)
    by_cases xs : (x ::ₘ I).count 3 ≤ 3 ∨ ∀ a ∈ x ::ₘ I, a ≤ 5
    · exact dense x y I J ih x3 y3 i3 j3 sx sy rx ry xs
    by_cases ys : (y ::ₘ J).count 3 ≤ 3 ∨ ∀ b ∈ y ::ₘ J, b ≤ 5
    · exact flip _ _ _ _ (dense y x J I rev y3 x3 j3 i3 sy' sy.symm ry rx ys)
    push Not at xs ys
    exact good x y I J ih hx hy hi hj sx sy ⟨⟨ax,xs.2,xs.1⟩,ay,ys.2,ys.1⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2008_00573_R4_H2_R1.H1 := by
  intro quad dense bi rest x y I J hx hy ni nj sx sy
  let wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ := fun {V} [_] => fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
  let W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop := fun {V F} [_] [_] L C =>
    (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)
  let O : ∀ {V F : Type}, List ((Bool → V) × (Bool → F)) → Prop := fun {_ _} L =>
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  let P : ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop := fun x y I J =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    W L C ∧ O L
  let T : ℕ → ℕ → ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop := fun a b x y A B =>
    ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    C none none ∧ C i j ∧ W L C
  refine assemble P
    (OMA.R_arxiv_2008_00573_R4_H2_R1.flipP @wt @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl))
    (ExtendedGlue.good @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
      P (by intros; rfl) T (by intros; rfl) (k:=1))
    quad dense bi rest _ _ _ _ _ rfl hx hy ?_ ?_ sx sy
  · intro i hi
    have : i ≠ 0 := by rintro rfl; contradiction
    omega
  · intro j hj
    have : j ≠ 0 := by rintro rfl; contradiction
    omega

end OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1
