import OMAReductions.R_arxiv_2008_00573_R4_H2_R1

/-!
# A bounded tile reduction for negative Euler characteristic

Use the marked lists, gluing theorem and four elementary tiles of
the parent reduction (#400782, xa1). The local predicates at the end
are those of its main proof. We use the imported lemmas directly.

With g = e - n - m, H1 asks for the marked problem only at g = 0, 1,
including simultaneous marks of degree three. H2 is a finite problem
on tight tiles with two specified incidences and at most 42 edges.
Neither hypothesis is proved here. In the main induction a minimal
pair of submultisets above two sum thresholds determines one tile.
Gluing it at the new marks restores the old ones and raises g by two.
-/

namespace OMA.R_arxiv_2008_00573_R4_H2_R1_H2_R1
open OMA.R_arxiv_2008_00573_R4_H2_R1

open Finset
section
variable {x y : ℕ} {I J : Multiset ℕ}
  (hx : 2 ≤ x) (hy : 2 ≤ y)
  (sx : 2*(I.card+J.card)+6 ≤ x+I.sum)
  (sy : 2*(I.card+J.card)+6 ≤ y+J.sum)
  (mn : ∀ A ≤ I, ∀ B ≤ J, A.card+B.card < I.card+J.card →
    2*(A.card+B.card)+6 ≤ x+A.sum → 2*(A.card+B.card)+6 ≤ y+B.sum → False)

include sx sy mn in
theorem dropOne {a : ℕ} {A : Multiset ℕ} (ha : I = a ::ₘ A) :
    x+A.sum < 2*(A.card+J.card)+6 ∧ 3 ≤ a := by
  subst I
  have e := mn A (Multiset.le_cons_self _ _) J le_rfl (by simp)
  simp only [Multiset.card_cons, Multiset.sum_cons] at sx sy
  have h : x+A.sum < 2*(A.card+J.card)+6 :=
    Nat.lt_of_not_ge (fun k => e k (by omega))
  omega

theorem least (hi : I ≠ 0) : ∃ a A, I = a ::ₘ A ∧ ∀ z ∈ A, a ≤ z := by
  obtain ⟨a,ha,hl⟩ := I.toFinset.exists_min_image id (by
    obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero hi
    exact ⟨b,by simpa⟩)
  simp only [Multiset.mem_toFinset, id_eq] at ha hl
  obtain ⟨A,rfl⟩ := Multiset.exists_cons_of_mem ha
  exact ⟨a,A,rfl,fun z hz => hl z (Multiset.mem_cons_of_mem hz)⟩

theorem sumFloor (k : ℕ) (h : ∀ z ∈ I, k ≤ z) : I.card * k ≤ I.sum := by
  simpa only [smul_eq_mul] using Multiset.card_nsmul_le_sum h

include hx hy sx sy mn in
theorem boundOrdered (hi : I ≠ 0) (hj : J ≠ 0) (ho : J.card ≤ I.card) :
    I.card + J.card ≤ 40 := by
  by_cases hn : I.card ≤ 20
  · omega
  obtain ⟨a,A,ha,ha'⟩ := least hi
  obtain ⟨b,B,hb,hb'⟩ := least hj
  obtain ⟨ua,la⟩ := dropOne sx sy mn ha
  have mn' : ∀ B ≤ J, ∀ A ≤ I, B.card+A.card < J.card+I.card →
      2*(B.card+A.card)+6 ≤ y+B.sum → 2*(B.card+A.card)+6 ≤ x+A.sum → False := by
    intro D hd E he h k l
    exact mn E he D hd (by omega) (by omega) (by omega)
  obtain ⟨ub,lb⟩ := dropOne (x:=y) (y:=x) (I:=J) (J:=I)
    (by omega) (by omega) mn' hb
  subst I J
  have both := mn A (Multiset.le_cons_self _ _) B (Multiset.le_cons_self _ _)
  simp only [Multiset.card_cons,Multiset.sum_cons] at ho hn ua ub sx sy both ⊢
  have n := sumFloor 3 (I:=A) (fun z hz => la.trans (ha' z hz))
  have ha4 : a ≤ 4 := by
    by_contra! h
    have := sumFloor 5 (I:=A) (fun z hz => le_trans h (ha' z hz))
    omega
  have hb5 : 5 ≤ b := by
    by_contra! h
    exact both (by omega) (by omega) (by omega)
  have m := sumFloor 5 (I:=B) (fun z hz => hb5.trans (hb' z hz))
  have low : 3 ∈ A := by
    by_contra he
    have := sumFloor 4 (I:=A) (fun z hz => by
      have hl := ha' z hz
      have hn' : z ≠ 3 := by rintro rfl; contradiction
      omega)
    omega
  obtain ⟨C,rfl⟩ := Multiset.exists_cons_of_mem low
  have h3 := ha' 3 (by simp)
  have triple := mn C ((Multiset.le_cons_self _ 3).trans (Multiset.le_cons_self _ _))
    B (Multiset.le_cons_self _ _)
  simp only [Multiset.card_cons,Multiset.sum_cons] at n ua sx sy triple ⊢
  have small : y+B.sum < 2*(C.card+B.card)+6 :=
    Nat.lt_of_not_ge (fun k => triple (by omega) (by omega) k)
  have hb7 : 7 ≤ b := by omega
  have := sumFloor 7 (I:=B) (fun z hz => hb7.trans (hb' z hz))
  omega

include hx hy sx sy mn in
theorem boundAll (hi : I ≠ 0) (hj : J ≠ 0) :
    I.card + J.card ≤ 40 := by
  rcases le_total J.card I.card with h|h
  · exact boundOrdered hx hy sx sy mn hi hj h
  rw [add_comm]
  apply boundOrdered hy hx (I:=J) (J:=I) (by omega) (by omega) _ hj hi h
  intro B hb A ha e f g
  exact mn A ha B hb (by omega) (by omega) (by omega)
end

theorem selectSmall {x y g : ℕ} {I J : Multiset ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (xx : x ≤ 3) (yy : y ≤ 7) (hg : 2 ≤ g)
    (s : x+I.sum = 2*(I.card+J.card+2+g)) (t : y+J.sum = x+I.sum) :
    ∃ A ≤ I, ∃ B ≤ J, A.card + B.card ≤ 40 ∧ A ≠ 0 ∧ B ≠ 0 ∧
      2*(A.card+B.card)+6 ≤ x+A.sum ∧ 2*(A.card+B.card)+6 ≤ y+B.sum ∧
      ∀ C ≤ A, ∀ D ≤ B, C.card+D.card < A.card+B.card →
        2*(C.card+D.card)+6 ≤ x+C.sum → 2*(C.card+D.card)+6 ≤ y+D.sum → False := by
  classical
  have ex : ∃ k : ℕ, ∃ A ≤ I, ∃ B ≤ J, A.card+B.card = k ∧
      2*(A.card+B.card)+6 ≤ x+A.sum ∧ 2*(A.card+B.card)+6 ≤ y+B.sum :=
    ⟨_,I,le_rfl,J,le_rfl,rfl,by omega,by omega⟩
  obtain ⟨A,ha,B,hb,e,f,h⟩ := Nat.find_spec ex
  have mn : ∀ C ≤ A, ∀ D ≤ B, C.card+D.card < A.card+B.card →
        2*(C.card+D.card)+6 ≤ x+C.sum → 2*(C.card+D.card)+6 ≤ y+D.sum → False := by
    intro C hc D hd l p q
    exact (not_lt_of_ge (Nat.find_min' ex ⟨C,hc.trans ha,D,hd.trans hb,rfl,p,q⟩)) (e ▸ l)
  have na : A ≠ 0 := by rintro rfl; simp at f; omega
  have nb : B ≠ 0 := by
    have := Multiset.card_pos.mpr na
    rintro rfl
    simp at h
    omega
  exact ⟨A,ha,B,hb,boundAll hx hy f h mn na nb,na,nb,f,h,mn⟩

section
variable (P : ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop)
    (T : ℕ → ℕ → ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop)
    (flip : ∀ x y I J, P x y I J → P y x J I)
    (put : ∀ {a b x y u w A B I J}, T a b x y A B → P u w I J →
       P (if x=0 then u+a else x) (if y=0 then w+b else y)
         (if x=0 then I else A + ((u+a) ::ₘ I)) (if y=0 then J else B + ((w+b) ::ₘ J)))
    (td : T 2 2 0 0 0 0) (ta : T 1 2 1 0 0 0)
    (tb : T 2 4 2 0 0 0) (tc : T 1 4 3 0 0 0)
    (tile : ∀ x y (A B : Multiset ℕ), 2 ≤ x → 2 ≤ y → x ≤ 3 → y ≤ 7 →
      (∀ i ∈ A, i ≤ 15) → (∀ j ∈ B, j ≤ 15) →
      (6 ≤ y → x = 2 ∧ ∀ i ∈ A, i ≤ 3) →
      A.card+B.card ≤ 40 → A ≠ 0 → B ≠ 0 →
      2*(A.card+B.card)+6 ≤ x+A.sum → 2*(A.card+B.card)+6 ≤ y+B.sum →
      (∀ C ≤ A, ∀ D ≤ B, C.card+D.card < A.card+B.card →
        2*(C.card+D.card)+6 ≤ x+C.sum → 2*(C.card+D.card)+6 ≤ y+D.sum → False) →
      ∃ U W A' B' a b u w, A = U ::ₘ A' ∧ B = W ::ₘ B' ∧ u+a = U ∧ w+b = W ∧
        2 ≤ u ∧ 2 ≤ w ∧ u+2*(A.card+B.card+2) = x+A.sum ∧
        w+2*(A.card+B.card+2) = y+B.sum ∧ T a b x y A' B')
    (base : ∀ g : ℕ, g ≤ 1 → ∀ x y (I J : Multiset ℕ),
      2 ≤ x → 2 ≤ y → 0 ∉ I → 0 ∉ J →
      x + I.sum = 2*(I.card+J.card+2+g) → y+J.sum = x+I.sum →
      x ≤ 15 → y ≤ 15 → (∀ i ∈ I, i ≤ 15) → (∀ j ∈ J, j ≤ 15) → P x y I J)
    {g : ℕ} (hg : 2 ≤ g)
    (ih : ∀ k : ℕ, k < g → ∀ x y (I J : Multiset ℕ),
      2 ≤ x → 2 ≤ y → 0 ∉ I → 0 ∉ J →
      x + I.sum = 2*(I.card+J.card+2+k) → y+J.sum = x+I.sum →
      x ≤ 15 → y ≤ 15 → (∀ i ∈ I, i ≤ 15) → (∀ j ∈ J, j ≤ 15) → P x y I J)
    {x y : ℕ} {I J : Multiset ℕ}
    (hx : 2 ≤ x) (hy : 2 ≤ y) (ni : 0 ∉ I) (nj : 0 ∉ J)
    (s : x + I.sum = 2*(I.card+J.card+2+g)) (t : y+J.sum = x+I.sum)
    (cx : x ≤ 15) (cy : y ≤ 15) (ci : ∀ i ∈ I, i ≤ 15) (cj : ∀ j ∈ J, j ≤ 15)

include put tile hg ih hx hy ni nj s t ci cj in
theorem peel (xx : x ≤ 3) (yy : y ≤ 7) (small : 6 ≤ y → x=2 ∧ ∀ i ∈ I, i ≤ 3) :
    P x y I J := by
  obtain ⟨A,ha,B,hb,sz,na,nb,sa,sb,mn⟩ := selectSmall hx hy xx yy hg s t
  obtain ⟨D,rfl⟩ := Multiset.le_iff_exists_add.mp ha
  obtain ⟨E,rfl⟩ := Multiset.le_iff_exists_add.mp hb
  have pick := tile x y A B hx hy xx yy
    (fun i hi => ci i (Multiset.mem_add.mpr (.inl hi)))
    (fun j hj => cj j (Multiset.mem_add.mpr (.inl hj)))
    (fun k => ⟨(small k).1,fun i hi => (small k).2 i (Multiset.mem_add.mpr (.inl hi))⟩)
    sz na nb sa sb mn
  obtain ⟨U,W,A',B',a,b,u,w,ea,eb,eu,ew,hu,hw,e1,e2,part⟩ := pick
  subst A B
  simp only [Multiset.sum_add,Multiset.sum_cons,Multiset.card_add,Multiset.card_cons] at s t e1 e2
  simp only [Multiset.mem_add,Multiset.mem_cons] at ci cj ni nj
  have cu := ci U (.inl (.inl rfl))
  have cw := cj W (.inl (.inl rfl))
  have recu := ih (g-2) (by omega) u w D E hu hw (fun h => ni (.inr h)) (fun h => nj (.inr h))
    (by omega) (by omega) (by omega) (by omega)
    (fun i h => ci i (.inr h)) (fun j h => cj j (.inr h))
  simpa only [if_neg (show x ≠ 0 by omega), if_neg (show y ≠ 0 by omega), eu, ew, Multiset.cons_add, Multiset.add_cons]
    using (put part recu)

include put ta tb tc tile hg ih hx hy ni nj s t cy ci cj in
theorem narrow (xx : x ≤ 3) : P x y I J := by
  by_cases h : y ≤ 5
  · exact peel P T @put tile hg ih hx hy ni nj s t ci cj xx (by omega) (by omega)
  obtain ⟨D,U,rfl,hu,hm⟩ := maxPick I (by omega)
  simp only [Multiset.mem_cons] at ci ni
  simp only [Multiset.sum_cons,Multiset.card_cons] at s t
  have cu := ci U (.inl rfl)
  by_cases fit : 6 ≤ U+x
  · have sm := ih (g-1) (by omega) (U-(4-x)) (y-4) D J (by omega) (by omega)
      (fun h => ni (.inr h)) nj (by omega) (by omega) (by omega) (by omega) (fun i h => ci i (.inr h)) cj
    rcases (show x=2 ∨ x=3 by omega) with rfl|rfl
    · simpa [Nat.sub_add_cancel (show 2 ≤ U by omega),Nat.sub_add_cancel (show 4 ≤ y by omega)]
        using put tb sm
    simpa [Nat.sub_add_cancel (show 1 ≤ U by omega),Nat.sub_add_cancel (show 4 ≤ y by omega)]
        using put tc sm
  obtain rfl : x = 2 := by omega
  obtain rfl : U = 3 := by omega
  by_cases h7 : y ≤ 7
  · exact peel P T @put tile hg ih hx hy (by simpa only [Multiset.mem_cons] using ni) nj
      (by simpa only [Multiset.sum_cons,Multiset.card_cons] using s)
      (by simpa only [Multiset.sum_cons] using t) (by simpa only [Multiset.mem_cons] using ci) cj xx h7
      (fun _ => ⟨rfl,by simpa using hm⟩)
  obtain ⟨F,v,rfl,hv,_⟩ := maxPick D (by omega)
  simp only [Multiset.mem_cons] at ci ni
  simp only [Multiset.sum_cons,Multiset.card_cons] at s t
  have cv := ci v (.inr (.inl rfl))
  have sm := ih (g-1) (by omega) (v-1) (y-6) F J (by omega) (by omega)
    (fun h => ni (.inr (.inr h))) nj (by omega) (by omega) (by omega) (by omega)
    (fun i h => ci i (.inr (.inr h))) cj
  simpa [Nat.sub_add_cancel (show 1 ≤ v by omega),show y-6+2+4=y by omega]
    using put tb (put ta sm)

include put flip td ta tb tc tile base in
theorem allDeficits : ∀ g : ℕ, ∀ x y (I J : Multiset ℕ),
      2 ≤ x → 2 ≤ y → 0 ∉ I → 0 ∉ J →
      x + I.sum = 2*(I.card+J.card+2+g) → y+J.sum = x+I.sum →
      x ≤ 15 → y ≤ 15 → (∀ i ∈ I, i ≤ 15) → (∀ j ∈ J, j ≤ 15) → P x y I J := by
  intro k
  induction k using Nat.strong_induction_on with
  | h g recu =>
    intro x y I J hx hy ni nj s t cx cy ci cj
    by_cases hg : 2 ≤ g
    swap
    · exact base g (by omega) x y I J hx hy ni nj s t cx cy ci cj
    by_cases xx : x ≤ 3
    · exact narrow P T @put ta tb tc tile hg recu hx hy ni nj s t cy ci cj xx
    by_cases yy : y ≤ 3
    · exact flip y x J I (narrow P T @put ta tb tc tile hg recu hy hx nj ni
        (by omega) t.symm cx cj ci yy)
    have sm := recu (g-1) (by omega) (x-2) (y-2) I J (by omega) (by omega) ni nj
      (by omega) (by omega) (by omega) (by omega) ci cj
    simpa [Nat.sub_add_cancel hx,Nat.sub_add_cancel hy] using put td sm
end

def H1 : Prop :=
  ∀ g : ℕ, g ≤ 1 → ∀ x y (I J : Multiset ℕ),
      2 ≤ x → 2 ≤ y → 0 ∉ I → 0 ∉ J →
      x + I.sum = 2*(I.card+J.card+2+g) → y+J.sum = x+I.sum →
      x ≤ 15 → y ≤ 15 → (∀ i ∈ I, i ≤ 15) → (∀ j ∈ J, j ≤ 15) →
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

def H2 : Prop :=
  let wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ := fun {_} [_] a i => (if a false=i then 1 else 0)+(if a true=i then 1 else 0)
  let W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop := fun {V F} [_] [_] L C =>
    (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r∈L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b, z (r.1 b) (r.2 false)=z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j=z i k) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b, z (r.1 false) (r.2 b)=z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j=z k j) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b c, z (r.1 b) (r.2 c)=z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j=z k l)
  let T : ℕ → ℕ → ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop := fun a b x y A B =>
    ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none=a ∧ t none=b ∧
    univ.val.map (d ∘ some)=(if x=0 then 0 else x ::ₘ A) ∧
    univ.val.map (t ∘ some)=(if y=0 then 0 else y ::ₘ B) ∧
    (if i.isSome then d i=x ∧ x ≠ 0 else x=0) ∧
    (if j.isSome then t j=y ∧ y ≠ 0 else y=0) ∧
    C none none ∧ C i j ∧ W L C
  ∀ x y (A B : Multiset ℕ), 2≤x → 2≤y → x≤3 → y≤7 →
      (∀ i∈A, i≤15) → (∀ j∈B, j≤15) →
      (6≤y → x=2 ∧ ∀ i∈A, i≤3) →
      A.card+B.card≤40 → A ≠ 0 → B ≠ 0 →
      2*(A.card+B.card)+6≤x+A.sum → 2*(A.card+B.card)+6≤y+B.sum →
      (∀ C≤A, ∀ D≤B, C.card+D.card < A.card+B.card →
        2*(C.card+D.card)+6≤x+C.sum → 2*(C.card+D.card)+6≤y+D.sum → False) →
      ∃ U W A' B' a b u w, A=U ::ₘ A' ∧ B=W ::ₘ B' ∧ u+a=U ∧ w+b=W ∧
        2≤u ∧ 2≤w ∧ u+2*(A.card+B.card+2)=x+A.sum ∧
        w+2*(A.card+B.card+2)=y+B.sum ∧ T a b x y A' B'

theorem main : H1 → H2 → OMA.R_arxiv_2008_00573_R4_H2_R1.H2 := by
  intro base tiles g _ x y I J hx hy _ ni nj s t cx cy ci cj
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
    univ.val.map (d ∘ some) = (if x = 0 then 0 else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then 0 else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    C none none ∧ C i j ∧ W L C
  exact allDeficits P T (flipP @wt @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl))
    (glue @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl) P (by intros; rfl) T (by intros; rfl))
    (sampleD @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl)) (sampleA @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    (sampleB @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl)) (sampleC @wt (by intros; rfl) @W (by intros; rfl) T (by intros; rfl))
    tiles base g x y I J hx hy ni nj s t cx cy ci cj

end OMA.R_arxiv_2008_00573_R4_H2_R1_H2_R1
