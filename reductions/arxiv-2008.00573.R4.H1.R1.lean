import OMAReductions.R_arxiv_2008_00573_R4

/-!
# Two cyclic words for the tight degree problem

Credit to r1 for the reflected strip and Möbius designs, r2 for the
near-triangulation family and the diamond construction, and the 26 Dec
desk note by @MattGaiser on interleaving two unicyclic boundary walks.
The cell count expands as in R4 by r3 (#397520), whose diagonal_test
we use directly. The flag and incidence criterion is due to @Cameron-Lyons.

A horizontal symbol has endpoints a and stationary faces B. A vertical
symbol has endpoints b and stationary vertices A. Each occurs twice.
The second traversal can be reversed (r or s). After each occurrence,
p gives the next one. A single tour with a parallel pair of each kind
needs no further local conditions, by the XOR coding lemma below.
Alternatively u=true takes two tours, one per lane, with a reflection.
The endpoint counts are the desired degrees.

H1 asks for these words without degree one, apart from the family proved
directly by chaining diamonds. H2 asks for words with a singleton degree.
The two existence problems remain open.
-/

namespace OMA.R_arxiv_2008_00573_R4_H1_R1
open Finset

/-- End flags go to the next start, start flags to the previous end.
The indexing can be transported to the list in any order. -/
theorem walkPair {T X Y : Type} (p : Equiv.Perm T) (r : T × Bool ≃ X)
    (g : X → Y) (h : ∀ x, g (r (x,true)) = g (r (p x,false)))
    (P : (X → Bool) → Prop)
    (step : ∀ s, P s → ∀ x, s (r (x,true)) ≠ s (r (x,false)))
    (twist : ∀ s, P s → (∀ x, s (r (x,false)) = s (r (p x,false))) → False) :
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s, P s ∧ ∀ a, b a ≠ a → s (b a) ≠ s a := by
  let w : T × Bool → T × Bool := fun x =>
    if x.2 then (p x.1,false) else (p.symm x.1,true)
  let b := fun a => r (w (r.symm a))
  have br (a) : b (r a) = r (w a) := by simp [b]
  refine ⟨b, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨⟨x,c⟩, rfl⟩ := r.surjective a
    simp only [br]
    cases c <;> simp [w]
  · intro a
    obtain ⟨⟨x,c⟩, rfl⟩ := r.surjective a
    rw [br]
    cases c
    · simpa [w] using h (p.symm x)
    · exact (h x).symm
  · rintro ⟨s,hs,hb⟩
    apply twist s hs
    intro x
    have hn := hb (r (x,true)) (by rw [br]; simp [w])
    rw [br] at hn
    change s (r (p x,false)) ≠ s (r (x,true)) at hn
    exact (by decide : ∀ a b c : Bool, b ≠ a → c ≠ b → a = c) _ _ _ (step s hs x) hn

/-- The two lanes of an edge are the two occurrences of that edge. -/
theorem chart {E I : Type} (k : E ≃ I) (f : E → Bool × Bool ≃ Bool × Bool) :
    ∃ r : (E × Bool) × Bool ≃ I × Bool × Bool,
      ∀ e i j, r ((e,i),j) = (k e, f e (i,j)) := by
  refine ⟨⟨fun a => (k a.1.1, f a.1.1 (a.1.2,a.2)),
    fun a => ((k.symm a.1, ((f (k.symm a.1)).symm a.2).1),
      ((f (k.symm a.1)).symm a.2).2), ?_, ?_⟩, fun _ _ _ => rfl⟩
  · rintro ⟨⟨e,i⟩,j⟩
    simp
  · rintro ⟨i,a⟩
    simp

theorem walkParity {T X Y : Type} [Fintype T] [Fintype X] [DecidableEq Y]
    (p : Equiv.Perm T) (r : T × Bool ≃ X) (g : X → Y)
    (h : ∀ x, g (r (x,true)) = g (r (p x,false))) (y : Y) :
    Even (∑ x, if g x = y then 1 else 0 : ℕ) := by
  rw [← r.sum_comp (fun x => if g x = y then (1 : ℕ) else 0), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, h, sum_add_distrib]
  rw [Equiv.sum_comp p (fun x => if g (r (x,false)) = y then (1 : ℕ) else 0)]
  exact ⟨_,rfl⟩

theorem cellCount {V F : Type} [DecidableEq V] [DecidableEq F]
    (a : Bool → V) (b : Bool → F) (i : V) (j : F) :
    (∑ x : Bool × Bool, if (a x.1,b x.2) = (i,j) then 1 else 0 : ℕ) =
    ((if a false = i then 1 else 0) + (if a true = i then 1 else 0)) *
    ((if b false = j then 1 else 0) + (if b true = j then 1 else 0)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Prod.mk.injEq]
  by_cases h : a false = i <;> by_cases g : a true = i <;>
    by_cases l : b false = j <;> by_cases r : b true = j <;> simp [h,g,l,r]


theorem walkList {E V F : Type} [Fintype E] [DecidableEq V] [DecidableEq F]
    (d : V → ℕ) (t : F → ℕ) (a : E → Bool → V) (b : E → Bool → F)
    (p : Equiv.Perm (E × Bool)) (f : E → Bool × Bool ≃ Bool × Bool)
    (src : E × Bool → V × F)
    (hs : ∀ e l, (a e (f e (l,false)).1,b e (f e (l,false)).2) = src (e,l))
    (he : ∀ e l, (a e (f e (l,true)).1,b e (f e (l,true)).2) = src (p (e,l)))
    (hd : ∀ i, (∑ e, ((if a e false = i then 1 else 0) + (if a e true = i then 1 else 0))) = d i)
    (ht : ∀ j, (∑ e, ((if b e false = j then 1 else 0) + (if b e true = j then 1 else 0))) = t j)
    (hv : ∀ z : V → F → Bool, (∀ e l, z (a e l) (b e false) = z (a e l) (b e true)) →
      ∃ w : V → Bool, ∀ x, z (src x).1 (src x).2 = w (src x).1)
    (hf : ∀ z : V → F → Bool, (∀ e l, z (a e false) (b e l) = z (a e true) (b e l)) →
      ∃ w : F → Bool, ∀ x, z (src x).1 (src x).2 = w (src x).2)
    (hg : ∀ z : V → F → Bool, (∀ e i j, z (a e i) (b e j) = z (a e false) (b e false)) →
      ∀ x y, z (src x).1 (src x).2 = z (src y).1 (src y).2)
    (hstep : ∀ (s : E → Bool × Bool → Bool),
      (∀ e i j, s e (i,!j) ≠ s e (i,j)) → (∀ e i j, s e (!i,j) ≠ s e (i,j)) →
      ∀ e l, s e (f e (l,true)) ≠ s e (f e (l,false)))
    (htwist : ∀ (s : E → Bool × Bool → Bool),
      (∀ e i j, s e (i,!j) ≠ s e (i,j)) → (∀ e i j, s e (!i,j) ≠ s e (i,j)) →
      let u := fun x : E × Bool => s x.1 (f x.1 (x.2,false))
      (∀ x, u x = u (p x)) → False) :
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    ∃ (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop),
      (∀ i, (L.map fun r => A r.1 i).sum = d i) ∧
      (∀ j, (L.map fun r => B r.2 j).sum = t j) ∧
      (∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
      (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
        ∀ i j l, C i j → C i l → z i j = z i l) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
        ∀ j i l, C i j → C l j → z i j = z l j) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
        ∀ i j a b, C i j → C a b → z i j = z a b) ∧
      let X := Fin L.length × Bool × Bool
      let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
      ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
        ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
          (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a := by
  intro A B
  let k := (Fintype.equivFin E).symm
  let q := fun i => (a (k i),b (k i))
  let L := List.ofFn q
  let C := fun i j => ∃ x, src x = (i,j)
  have mem (e) : (a e,b e) ∈ L := by
    apply List.mem_ofFn.mpr
    exact ⟨k.symm e,by simp [q]⟩
  have tally (u : (Bool → V) × (Bool → F) → ℕ) :
      (L.map u).sum = ∑ e, u (a e,b e) := by
    unfold L
    rw [List.map_ofFn,List.sum_ofFn]
    exact Equiv.sum_comp k (fun e => u (a e,b e))
  let X := Fin L.length × Bool × Bool
  let g := fun x : X => ((L.get x.1).1 x.2.1, (L.get x.1).2 x.2.2)
  let idx := k.symm.trans (finCongr (show Fintype.card E = L.length by simp [L]))
  have gi (e) (y : Bool × Bool) : g (idx e,y) = (a e y.1,b e y.2) := by
    simp [g,L,q,idx]
  obtain ⟨r,hr⟩ := chart idx f
  have start : ∀ x, g (r (x,false)) = src x := by
    rintro ⟨e,l⟩
    rw [hr,gi,hs]
  have adj : ∀ x, g (r (x,true)) = g (r (p x,false)) := by
    rintro ⟨e,l⟩
    rw [start,hr,gi,he]
  refine ⟨L,C,fun i => (tally _).trans (hd i),fun j => (tally _).trans (ht j),
    ?_,?_,?_,?_,?_,?_⟩
  · intro i j
    have h := walkParity p r g adj (i,j)
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp idx] at h
    simp only [gi,cellCount] at h
    rw [tally]
    exact h
  · intro R h i j
    obtain ⟨u,rfl⟩ := List.mem_ofFn.mp h
    obtain ⟨⟨l,c⟩,h⟩ := (f (k u)).surjective (i,j)
    change ∃ x, src x = (a (k u) i,b (k u) j)
    cases c
    · exact ⟨(k u,l),by rw [← hs,h]⟩
    · exact ⟨p (k u,l),by rw [← he,h]⟩
  · intro z h i j l hij hil
    obtain ⟨w,hw⟩ := hv z (fun e => h _ (mem e))
    have hw' : ∀ i j, C i j → z i j = w i := by
      rintro i j ⟨x,hx⟩
      simpa only [hx] using hw x
    exact (hw' i j hij).trans (hw' i l hil).symm
  · intro z h j i l hij hlj
    obtain ⟨w,hw⟩ := hf z (fun e => h _ (mem e))
    have hw' : ∀ i j, C i j → z i j = w j := by
      rintro i j ⟨x,hx⟩
      simpa only [hx] using hw x
    exact (hw' i j hij).trans (hw' l j hlj).symm
  · rintro z h i j u v ⟨x,hx⟩ ⟨y,hy⟩
    simpa only [hx,hy] using hg z (fun e => h _ (mem e)) x y
  · let P := fun s : X → Bool => (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
          ∀ i j k, s (i,!j,k) ≠ s (i,j,k)
    obtain ⟨w,hw,hg',hn⟩ := walkPair p r g adj P (by
      rintro s ⟨h₁,h₂⟩ ⟨e,l⟩
      rw [hr,hr]
      exact hstep (fun i y => s (idx i,y)) (fun i => h₁ (idx i)) (fun i => h₂ (idx i)) e l)
      (by
        rintro s ⟨h₁,h₂⟩ h
        apply htwist (fun i y => s (idx i,y)) (fun i => h₁ (idx i)) (fun i => h₂ (idx i))
        intro x
        have ht' : ∀ x : E × Bool, r (x,false) = (idx x.1, f x.1 (x.2,false)) := by
          rintro ⟨e,l⟩; exact hr _ _ _
        simpa only [ht'] using h x)
    refine ⟨w,hw,hg',?_⟩
    rintro ⟨s,h₁,h₂,h₃⟩
    exact hn ⟨s,⟨h₁,h₂⟩,h₃⟩

theorem tourConst {E : Type} (p : Equiv.Perm (E × Bool)) (m : Bool)
    (cycle : ∀ A : E × Bool → Prop, (∀ x, A x → A (p x)) →
      ∀ x y, (m = true → x.2 = y.2) → A x → A y)
    (w : E × Bool → Bool) (h : ∀ x, w x = w (p x))
    (x y : E × Bool) (l : m = true → x.2 = y.2) : w x = w y :=
  cycle (fun z => w x = w z) (fun z hz => hz.trans (h z)) x y l rfl

theorem laneDeg {V F : Type} [Fintype V] [Fintype F] [DecidableEq V]
    (s : Equiv.Perm V) (a : F → Bool → V) (i : V) :
    (∑ x : V, ((if x = i then 1 else 0) + (if s x = i then 1 else 0))) +
    (∑ y : F, ((if a y false = i then 1 else 0) + (if a y true = i then 1 else 0))) =
    2 + (∑ y : F, ((if a y false = i then 1 else 0) + (if a y true = i then 1 else 0))) := by
  congr 1
  rw [sum_add_distrib,Equiv.sum_comp s (fun x => if x = i then (1 : ℕ) else 0)]
  simp

/-- A single Möbius tour (m=false) or two reflected strip tours (m=true).
Each horizontal letter i has two stationary face labels B i l.
Each vertical letter j has two stationary vertex labels A j l. -/
theorem strip {V F : Type} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (i₀ : V) (j₀ : F) (d : V → ℕ) (t : F → ℕ)
    (s : Equiv.Perm V) (u : Equiv.Perm F)
    (A : F → Bool → V) (B : V → Bool → F)
    (m : Bool) (p : Equiv.Perm ((V ⊕ F) × Bool))
    (keep : m = true → ∀ x, (p x).2 = x.2)
    (cycle : ∀ Z : (V ⊕ F) × Bool → Prop, (∀ x, Z x → Z (p x)) →
      ∀ x y, (m = true → x.2 = y.2) → Z x → Z y)
    (hd : ∀ i, 2 + (∑ j, ((if A j false = i then 1 else 0) + (if A j true = i then 1 else 0))) = d i)
    (ht : ∀ j, 2 + (∑ i, ((if B i false = j then 1 else 0) + (if B i true = j then 1 else 0))) = t j)
    (joins :
      let src := fun x : (V ⊕ F) × Bool => Sum.elim
        (fun i => (if m && x.2 then s i else i, B i x.2))
        (fun j => (A j x.2,j)) x.1
      (∀ i l, (if m && l then i else s i, B i l) = src (p (.inl i,l))) ∧
      (∀ j l, (A j l,u j) = src (p (.inr j,l)))) :
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    ∃ (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop),
      (∀ i, (L.map fun r => A r.1 i).sum = d i) ∧
      (∀ j, (L.map fun r => B r.2 j).sum = t j) ∧
      (∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
      (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
        ∀ i j l, C i j → C i l → z i j = z i l) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
        ∀ j i l, C i j → C l j → z i j = z l j) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
        ∀ i j a b, C i j → C a b → z i j = z a b) ∧
      let X := Fin L.length × Bool × Bool
      let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
      ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
        ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
          (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a := by
  let src := fun x : (V ⊕ F) × Bool => Sum.elim
    (fun i => (if m && x.2 then s i else i, B i x.2))
    (fun j => (A j x.2,j)) x.1
  have hor : ∀ i l, (if m && l then i else s i, B i l) = src (p (.inl i,l)) := joins.1
  have ver : ∀ j l, (A j l,u j) = src (p (.inr j,l)) := joins.2
  let a : V ⊕ F → Bool → V := Sum.elim (fun i l => if l then s i else i) A
  let b : V ⊕ F → Bool → F := Sum.elim B (fun j l => if l then u j else j)
  let h : Bool × Bool ≃ Bool × Bool :=
    ⟨fun x => (if m && x.1 then !x.2 else x.2, x.1),
     fun x => (x.2, if m && x.2 then !x.1 else x.1),
     by rintro ⟨l,c⟩; cases m <;> cases l <;> cases c <;> rfl,
     by rintro ⟨l,c⟩; cases m <;> cases l <;> cases c <;> rfl⟩
  let f : V ⊕ F → Bool × Bool ≃ Bool × Bool := Sum.elim (fun _ => h) (fun _ => Equiv.refl _)
  refine walkList d t a b p f src ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (i|j) l
    · cases m <;> cases l <;> rfl
    · rfl
  · rintro (i|j) l
    · rw [← hor]
      cases m <;> cases l <;> rfl
    · exact ver j l
  · intro i
    rw [Fintype.sum_sum_type]
    exact (laneDeg s A i).trans (hd i)
  · intro j
    rw [Fintype.sum_sum_type,add_comm]
    exact (laneDeg u B j).trans (ht j)
  · intro z hz
    let w := fun i => z i (B i false)
    let good := fun x => z (src x).1 (src x).2 = w (src x).1
    have base (i : V) (l : Bool) : z i (B i l) = w i := by
      cases l
      · rfl
      · exact (hz (.inl i) false).symm
    have eqv (j : F) (l : Bool) : good (.inr j,l) ↔ good (p (.inr j,l)) := by
      unfold good
      rw [← ver]
      change z (A j l) j = w (A j l) ↔ z (A j l) (u j) = w (A j l)
      rw [show z (A j l) j = z (A j l) (u j) from hz (.inr j) l]
    refine ⟨w,?_⟩
    intro x
    by_cases rev : m && x.2
    · obtain ⟨hm,hx⟩ := Bool.and_eq_true _ _ |>.mp rev
      have inv : ∀ y : (V ⊕ F) × Bool, (y.2 = true → good y) → ((p y).2 = true → good (p y)) := by
        rintro ⟨i|j,l⟩ h' hy
        · rw [keep hm] at hy
          change l = true at hy
          unfold good
          rw [← hor]
          simpa [hm,hy] using base i true
        · exact (eqv j l).mp (h' ((keep hm _).symm.trans hy))
      have hg : good (p (.inl i₀,true)) := by
        unfold good; rw [← hor]; simpa [hm] using base i₀ true
      exact cycle (fun y => y.2 = true → good y) inv (p (.inl i₀,true)) x
        (fun _ => (keep hm _).trans hx.symm) (fun _ => hg) hx
    · have inv : ∀ y, (¬ good y ∧ ¬ (m && y.2) = true) →
                       (¬ good (p y) ∧ ¬ (m && (p y).2) = true) := by
        rintro ⟨i|j,l⟩ ⟨hy,hl⟩
        · exact (hy (by change ¬ (m && l) = true at hl; simpa only [good,src,Sum.elim_inl,if_neg hl] using base i l)).elim
        · refine ⟨mt (eqv j l).mpr hy,?_⟩
          intro he
          rw [keep (Bool.and_eq_true _ _ |>.mp he).1] at he
          exact hl he
      by_contra hn
      have hh := cycle (fun y => ¬ good y ∧ ¬ (m && y.2) = true) inv x (.inl i₀,x.2)
        (fun _ => rfl) ⟨hn,rev⟩
      exact hh.1 (by simpa only [good,src,Sum.elim_inl,if_neg rev] using base i₀ x.2)
  · intro z hz
    let w := fun j => z (A j false) j
    let good := fun x => z (src x).1 (src x).2 = w (src x).2
    have base (j : F) (l : Bool) : good (.inr j,l) := by
      cases l
      · rfl
      · exact (hz (.inr j) false).symm
    have inv : ∀ y, ¬ good y → ¬ good (p y) := by
      rintro ⟨i|j,l⟩ hy hd'
      · apply hy
        unfold good at *
        rw [← hor] at hd'
        have h' : z i (B i l) = z (s i) (B i l) := hz (.inl i) l
        change z (if m && l then s i else i) (B i l) = w (B i l)
        by_cases hml : (m && l) = true <;> simpa [hml,h'] using hd'
      · exact hy (base j l)
    refine ⟨w,?_⟩
    intro x
    by_contra hn
    exact cycle (fun y => ¬ good y) inv x (.inr j₀,x.2) (fun _ => rfl) hn (base j₀ x.2)
  · intro z hz
    let w := fun x => z (src x).1 (src x).2
    have hw : ∀ x, w x = w (p x) := by
      rintro ⟨i|j,l⟩
      · unfold w
        rw [← hor]
        have h' : z i (B i l) = z (s i) (B i l) :=
          (hz (.inl i) false l).trans (hz (.inl i) true l).symm
        change z (if m && l then s i else i) (B i l) =
          z (if m && l then i else s i) (B i l)
        split <;> first | exact h' | exact h'.symm
      · unfold w
        rw [← ver]
        exact (hz (.inr j) l false).trans (hz (.inr j) l true).symm
    have all (x) : w x = z (A j₀ false) j₀ :=
      (tourConst p m cycle w hw x (.inr j₀,x.2) (fun _ => rfl)).trans (hz (.inr j₀) x.2 false)
    exact fun x y => (all x).trans (all y).symm
  · intro c hf hv
    rintro (i|j) l
    · cases m <;> cases l
      · exact hv (.inl i) false false
      · exact hv (.inl i) false true
      · exact hv (.inl i) false false
      · exact hv (.inl i) true true
    · exact hf (.inr j) l false
  · intro c hf hv w hw
    have neq : w (.inr j₀,true) ≠ w (.inr j₀,false) := hv (.inr j₀) false false
    apply neq
    by_cases hm : m = true
    · have hh : w (.inl i₀,true) = w (.inl i₀,false) := by
        have h₁ := hv (.inl i₀) false true
        have h₂ := hf (.inl i₀) false false
        have he := (by decide : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c) _ _ _ h₁ h₂
        simpa [w,f,h,hm] using he
      exact (tourConst p m cycle w hw (.inr j₀,true) (.inl i₀,true) (fun _ => rfl)).trans
        (hh.trans (tourConst p m cycle w hw (.inl i₀,false) (.inr j₀,false) (fun _ => rfl)))
    · exact tourConst p m cycle w hw _ _ (fun he => (hm he).elim)

/-- A cyclic Boolean word has zero signed change. Even if two steps are
uncontrolled, equality of their ordered transitions forces zero change there. -/
theorem twoJumps {X : Type} [Fintype X] (p : Equiv.Perm X) (a b : X) (hne : a ≠ b)
    (w : X → Bool) (h : ∀ x, x ≠ a → x ≠ b → w x = w (p x))
    (s : w a = w b) (f : w (p a) = w (p b)) :
    ∀ x, w x = w (p x) := by
  classical
  let u : X → ℤ := fun x => if w x then 1 else 0
  have tot : (∑ x ∈ ({a,b} : Finset X), (u x - u (p x))) = 0 := by
    rw [sum_subset (subset_univ _) (by
      intro x _ hx
      simp only [mem_insert,mem_singleton,not_or] at hx
      simp [u,h x hx.1 hx.2]),sum_sub_distrib,Equiv.sum_comp p u,sub_self]
  rw [sum_pair hne] at tot
  have k : w b = w (p b) := by
    simp only [u,s,f] at tot
    cases hb : w b <;> cases hp : w (p b) <;> simp [hb,hp] at tot ⊢
  intro x
  by_cases h₁ : x = a
  · rw [h₁,s,f,k]
  by_cases h₂ : x = b
  · rw [h₂,k]
  exact h x h₁ h₂

/-- One anchor bit and the changes at all but one of the symbols uniquely
determine a valid test. There are exactly as many records as label tests. -/
theorem coding {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    (p : Equiv.Perm X) (cyc : ∀ w : X → Bool, (∀ x, w x = w (p x)) → ∀ x y, w x = w y)
    (q : I → Bool → X) (i : I) (neq : q i false ≠ q i true)
    (a : X → I) (ha : Function.Surjective a) (v : X → Bool)
    (par : a (q i false) = a (q i true) ∧ a (p (q i false)) = a (p (q i true)) ∧
      v (q i false) = v (q i true) ∧ v (p (q i false)) = v (p (q i true)))
    (pairs : ∀ x, (a x = a (p x) ∧ v x = v (p x)) ∨
      ∃ j l, x = q j l ∧ (a x = a (q j false) ∧ a (p x) = a (p (q j false)) ∧
        v x = v (q j false) ∧ v (p x) = v (p (q j false)) ∨
        a x = a (p (q j false)) ∧ a (p x) = a (q j false) ∧
        v x = v (p (q j false)) ∧ v (p x) = v (q j false))) :
    ∃ w : I → Bool, ∀ x, v x = w (a x) := by
  let enc := fun (s : X → Bool) (j : I) =>
    if j = i then s (q i false) else s (q j false) ^^ s (p (q j false))
  have unique : ∀ r t : X → Bool, enc r = enc t →
      (∀ x y, a x = a y → v x = v y → r x = r y) →
      (∀ x y, a x = a y → v x = v y → t x = t y) → r = t := by
    intro r t he hr ht
    let w := fun x => r x ^^ t x
    have hw : ∀ x y, a x = a y → v x = v y → w x = w y := by
      intro x y h k; simp only [w,hr x y h k,ht x y h k]
    have small : ∀ x, x ≠ q i false → x ≠ q i true → w x = w (p x) := by
      intro x h k
      rcases pairs x with ⟨l,m⟩|⟨j,l,e,g⟩
      · exact hw _ _ l m
      have hj : j ≠ i := by
        rintro rfl
        cases l <;> contradiction
      have he' := congrFun he j
      simp only [enc,if_neg hj] at he'
      have hu : w (q j false) = w (p (q j false)) :=
        (by decide : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a ^^ c) = (b ^^ d)) _ _ _ _ he'
      rcases g with ⟨g,h,k,m⟩|⟨g,h,k,m⟩
      · exact (hw _ _ g k).trans (hu.trans (hw _ _ h m).symm)
      · exact (hw _ _ g k).trans (hu.symm.trans (hw _ _ h m).symm)
    have constant := cyc w (twoJumps p _ _ neq w small (hw _ _ par.1 par.2.2.1)
      (hw _ _ par.2.1 par.2.2.2))
    have first : r (q i false) = t (q i false) := by simpa [enc] using congrFun he i
    funext x
    have zero := constant x (q i false)
    simpa [w,first] using zero
  let code := fun s : I → Bool => enc (s ∘ a)
  have hinj : Function.Injective code := by
    intro r t e
    have he : r ∘ a = t ∘ a := unique _ _ e
      (fun _ _ h _ => congrArg r h) (fun _ _ h _ => congrArg t h)
    exact ha.injective_comp_right he
  obtain ⟨s,hs⟩ := (Finite.surjective_of_injective hinj) (enc v)
  have hh : s ∘ a = v := unique _ _ hs (fun _ _ h _ => congrArg s h) (fun _ _ _ h => h)
  exact ⟨s,fun x => (congrFun hh x).symm⟩

theorem word {V F : Type} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (d : V → ℕ) (t : F → ℕ)
    (a : V → Bool → V) (b : F → Bool → F) (A : F → Bool → V) (B : V → Bool → F)
    (r : V → Bool) (s : F → Bool) (p : Equiv.Perm ((V ⊕ F) × Bool))
    (src : (V ⊕ F) × Bool → V × F)
    (hs : ∀ i l, src (.inl i,l) = (a i (r i && l), B i l))
    (ks : ∀ j l, src (.inr j,l) = (A j l, b j (s j && l)))
    (he : ∀ i l, (a i (!(r i && l)),B i l) = src (p (.inl i,l)))
    (ke : ∀ j l, (A j l,b j (!(s j && l))) = src (p (.inr j,l)))
    (hd : ∀ i, (∑ e, ((if Sum.elim a A e false = i then 1 else 0) +
      (if Sum.elim a A e true = i then 1 else 0))) = d i)
    (ht : ∀ j, (∑ e, ((if Sum.elim B b e false = j then 1 else 0) +
      (if Sum.elim B b e true = j then 1 else 0))) = t j)
    (sv : Function.Surjective (fun x => (src x).1))
    (sf : Function.Surjective (fun x => (src x).2))
    (cyc : ∀ w : (V ⊕ F) × Bool → Bool, (∀ x, w x = w (p x)) → ∀ x y, w x = w y)
    (i₀ : V) (j₀ : F) (ri : r i₀ = false) (sj : s j₀ = false) :
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    ∃ (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop),
      (∀ i, (L.map fun r => A r.1 i).sum = d i) ∧
      (∀ j, (L.map fun r => B r.2 j).sum = t j) ∧
      (∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
      (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
        ∀ i j l, C i j → C i l → z i j = z i l) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
        ∀ j i l, C i j → C l j → z i j = z l j) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
        ∀ i j a b, C i j → C a b → z i j = z a b) ∧
      let X := Fin L.length × Bool × Bool
      let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
      ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
        ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
          (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a := by
  let H (i : V) : Bool × Bool ≃ Bool × Bool :=
    ⟨fun x => ((r i && x.1) ^^ x.2,x.1),fun x => (x.2,(r i && x.2) ^^ x.1),
     by rintro ⟨l,c⟩; simp, by rintro ⟨l,c⟩; simp⟩
  let K (j : F) : Bool × Bool ≃ Bool × Bool :=
    ⟨fun x => (x.1,(s j && x.1) ^^ x.2),fun x => (x.1,(s j && x.1) ^^ x.2),
     by rintro ⟨l,c⟩; simp, by rintro ⟨l,c⟩; simp⟩
  refine walkList d t (Sum.elim a A) (Sum.elim B b) p (Sum.elim H K) src
    ?_ ?_ hd ht ?_ ?_ ?_ ?_ ?_
  · rintro (i|j) l
    · simp [H,hs]
    · simp [K,ks]
  · rintro (i|j) l
    · simp [H,← he]
    · simp [K,← ke]
  · intro z hz
    let q := fun (i : V) (l : Bool) => ((Sum.inl i : V ⊕ F),l)
    have hi : ∀ i k, z (a i k) (B i true) = z (a i k) (B i false) :=
      fun i k => (hz (.inl i) k).symm
    apply coding p cyc q i₀ (by simp [q]) _ sv (fun x => z (src x).1 (src x).2)
    · simp [q,hs,← he,ri,hi]
    · rintro ⟨i|j,l⟩
      · right
        refine ⟨i,l,rfl,?_⟩
        cases l <;> cases hr : r i <;> simp [q,hs,← he,hr,hi]
      · left
        rw [ks,← ke]
        have hl : z (A j l) (b j false) = z (A j l) (b j true) := hz (.inr j) l
        cases hm : (s j && l) <;> simp [hl]
  · intro z hz
    let q := fun (j : F) (l : Bool) => ((Sum.inr j : V ⊕ F),l)
    have hj : ∀ j k, z (A j true) (b j k) = z (A j false) (b j k) :=
      fun j k => (hz (.inr j) k).symm
    apply coding p cyc q j₀ (by simp [q]) _ sf (fun x => z (src x).1 (src x).2)
    · simp [q,ks,← ke,sj,hj]
    · rintro ⟨i|j,l⟩
      · left
        rw [hs,← he]
        have hl : z (a i false) (B i l) = z (a i true) (B i l) := hz (.inl i) l
        cases hm : (r i && l) <;> simp [hl]
      · right
        refine ⟨j,l,rfl,?_⟩
        cases l <;> cases hk : s j <;> simp [q,ks,← ke,hk,hj]
  · intro z hz
    apply cyc (fun x => z (src x).1 (src x).2)
    rintro ⟨i|j,l⟩
    · rw [hs,← he]
      exact (hz (.inl i) _ l).trans (hz (.inl i) _ l).symm
    · rw [ks,← ke]
      exact (hz (.inr j) l _).trans (hz (.inr j) l _).symm
  · intro w hf hv
    rintro (i|j) l
    · simpa [H] using hv (.inl i) (r i && l) l
    · simpa [K] using hf (.inr j) l (s j && l)
  · intro w hf _ g h
    have eq := cyc g h (.inl i₀,true) (.inl i₀,false)
    apply hf (.inl i₀) false false
    simpa [g,H,ri] using eq

theorem realizeWord {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (w :
    let V := Fin n
    let F := Fin m
    let E := V ⊕ F
    ∃ (a : V → Bool → V) (b : F → Bool → F) (A : F → Bool → V) (B : V → Bool → F)
      (r : V → Bool) (s : F → Bool) (p : Equiv.Perm (E × Bool)) (u : Bool),
    let v := Sum.elim a A
    let f := Sum.elim B b
    let start := fun x : E × Bool => Sum.elim
      (fun i => (a i (r i && x.2),B i x.2)) (fun j => (A j x.2,b j (s j && x.2))) x.1
    (∀ i, ∃ x, (start x).1 = i) ∧ (∀ j, ∃ x, (start x).2 = j) ∧
    (∀ i l, (a i (!(r i && l)),B i l) = start (p (.inl i,l))) ∧
    (∀ j l, (A j l,b j (!(s j && l))) = start (p (.inr j,l))) ∧
    (∀ i, ∑ e, ((if v e false=i then 1 else 0)+(if v e true=i then 1 else 0)) = d i) ∧
    (∀ j, ∑ e, ((if f e false=j then 1 else 0)+(if f e true=j then 1 else 0)) = t j) ∧
    (∀ Z : E × Bool → Prop, (∀ x, Z x → Z (p x)) →
      ∀ x y, (u=true → x.2=y.2) → Z x → Z y) ∧
    ((u=false ∧ (∃ i,r i=false) ∧ (∃ j,s j=false)) ∨
     (u=true ∧ (∀ x, (p x).2=x.2) ∧ (∀ i,r i=true) ∧ (∀ j,s j=false) ∧
      ∃ (σ : Equiv.Perm V) (τ : Equiv.Perm F),
        (∀ i l, a i l = if l then σ i else i) ∧ (∀ j l, b j l = if l then τ j else j)))) :
    let A := fun (a : Bool → (Fin n)) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → (Fin m)) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    ∃ (L : List ((Bool → (Fin n)) × (Bool → (Fin m)))) (C : (Fin n) → (Fin m) → Prop),
      (∀ i, (L.map fun r => A r.1 i).sum = d i) ∧
      (∀ j, (L.map fun r => B r.2 j).sum = t j) ∧
      (∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
      (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
        ∀ i j l, C i j → C i l → z i j = z i l) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
        ∀ j i l, C i j → C l j → z i j = z l j) ∧
      (∀ z : (Fin n) → (Fin m) → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
        ∀ i j a b, C i j → C a b → z i j = z a b) ∧
      let X := Fin L.length × Bool × Bool
      let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
      ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
        ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
          (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a := by
  dsimp only at w
  obtain ⟨a,b,A,B,r,s,p,u,sv,sf,he,ke,hd,ht,cyc,mode⟩ := w
  rcases mode with ⟨rfl,⟨i₀,ri⟩,⟨j₀,sj⟩⟩|⟨rfl,keep,hr,hs,σ,τ,ha,hb⟩
  · let src := fun x : (Fin n ⊕ Fin m) × Bool => Sum.elim
      (fun i => (a i (r i && x.2),B i x.2)) (fun j => (A j x.2,b j (s j && x.2))) x.1
    exact word d t a b A B r s p src (fun _ _ => rfl) (fun _ _ => rfl) he ke hd ht sv sf
      (fun z hz x y => tourConst p false cyc z hz x y (by simp)) i₀ j₀ ri sj
  · have h₁ : a = (fun i l => if l then σ i else i) := funext fun i => funext (ha i)
    have h₂ : b = (fun j l => if l then τ j else j) := funext fun j => funext (hb j)
    have h₃ : r = (fun _ => true) := funext hr
    have h₄ : s = (fun _ => false) := funext hs
    subst a b r s
    refine strip ⟨0,hn⟩ ⟨0,hm⟩ d t σ τ A B true p (fun _ => keep) cyc ?_ ?_ ?_
    · intro i
      rw [← hd,Fintype.sum_sum_type]
      exact (laneDeg σ A i).symm
    · intro j
      rw [← ht,Fintype.sum_sum_type]
      conv_rhs => rw [add_comm]
      exact (laneDeg τ B j).symm
    · constructor
      · intro i l
        cases l
        · simpa using he i false
        · simpa using he i true
      · intro j l
        simpa using ke j l

section
variable {V F : Type} [DecidableEq V] [DecidableEq F]
    (D : V → V → V → ℕ) (T : F → F → F → ℕ)
    (hd : ∀ a b i, D a b i = (if a = i then 1 else 0) + (if b = i then 1 else 0))
    (ht : ∀ a b j, T a b j = (if a = j then 1 else 0) + (if b = j then 1 else 0))
    (x : V)
    (P : Finset V → F → F → (V → ℕ) → (F → ℕ) → Prop)
    (piece : ∀ I y y' d t, P I y y' d t ↔
      ∃ L : List ((V × V) × F × F),
      (∀ i, (L.map fun r => D r.1.1 r.1.2 i).sum = d i) ∧
      (∀ j, (L.map fun r => T r.2.1 r.2.2 j).sum = t j) ∧
      (∀ i j, Even (L.map fun r => D r.1.1 r.1.2 i * T r.2.1 r.2.2 j).sum) ∧
      (∀ r ∈ L, (r.1.1 = x ∨ r.1.1 ∈ I) ∧ (r.1.2 = x ∨ r.1.2 ∈ I)) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, z r.1.1 r.2.1 = z r.1.1 r.2.2 ∧
                                      z r.1.2 r.2.1 = z r.1.2 r.2.2) →
        ∃ w : V → Bool, z x y = w x ∧ z x y' = w x ∧ ∀ r ∈ L,
          z r.1.1 r.2.1 = w r.1.1 ∧ z r.1.2 r.2.1 = w r.1.2 ∧
          z x r.2.1 = w x ∧ z x r.2.2 = w x) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, z r.1.1 r.2.1 = z r.1.2 r.2.1 ∧
                                      z r.1.1 r.2.2 = z r.1.2 r.2.2) →
        ∀ r ∈ L, z r.1.1 r.2.1 = z x r.2.1 ∧ z r.1.1 r.2.2 = z x r.2.2))
include hd piece

omit [DecidableEq F] in
theorem joinPieces {I J : Finset V} (hIJ : Disjoint I J)
    {y z u v : F} {d a : V → ℕ} {t b : F → ℕ}
    (p : P I y z d t) (q : P J u v a b) :
    P (I ∪ J) y v (fun i => D x x i + (d i + a i)) (fun j => T z u j + (t j + b j)) := by
  obtain ⟨L,ld,lt,le,li,lr,lf⟩ := (piece _ _ _ _ _).mp p
  obtain ⟨M,md,mt,me,mi,mr,mf⟩ := (piece _ _ _ _ _).mp q
  apply (piece _ _ _ _ _).mpr
  refine ⟨((x,x),z,u) :: (L ++ M),?_,?_,?_,?_,?_,?_⟩
  · intro i; simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append,ld,md]
  · intro j; simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append,lt,mt]
  · intro i j
    simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append]
    exact (Even.mul_right (show Even (D x x i) by rw [hd]; exact ⟨_,rfl⟩) _).add
      ((le i j).add (me i j))
  · simp only [List.mem_cons,List.mem_append,mem_union]
    rintro r (rfl|h|h)
    · exact ⟨.inl rfl,.inl rfl⟩
    · exact ⟨(li r h).1.imp_right Or.inl,(li r h).2.imp_right Or.inl⟩
    · exact ⟨(mi r h).1.imp_right Or.inr,(mi r h).2.imp_right Or.inr⟩
  · intro c hc
    obtain ⟨w,wy,wz,wl⟩ := lr c (fun r h => hc r (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
    obtain ⟨w',wu,wv,wm⟩ := mr c (fun r h => hc r (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
    have hww : w x = w' x := wz.symm.trans ((hc _ (List.mem_cons_self ..)).1.trans wu)
    let W := fun i => if i ∈ J then w' i else w i
    have hx : W x = w x := by simp [W,hww]
    have hl : ∀ i, (i = x ∨ i ∈ I) → W i = w i := by
      rintro i (rfl|h)
      · exact hx
      · exact if_neg (Finset.disjoint_left.mp hIJ h)
    have hm : ∀ i, (i = x ∨ i ∈ J) → W i = w' i := by
      rintro i (rfl|h)
      · exact hx.trans hww
      · exact if_pos h
    refine ⟨W,wy.trans hx.symm,wv.trans (hx.trans hww).symm,?_⟩
    simp only [List.mem_cons,List.mem_append]
    rintro r (rfl|h|h)
    · simpa only [hx,hww,wz,wu] using
        (show w' x = w' x ∧ w' x = w' x ∧ w' x = w' x ∧ w' x = w' x from ⟨rfl,rfl,rfl,rfl⟩)
    · rw [hl _ (li r h).1,hl _ (li r h).2,hx]
      exact wl r h
    · rw [hm _ (mi r h).1,hm _ (mi r h).2,hx,hww]
      exact wm r h
  · intro c hc
    simp only [List.mem_cons,List.mem_append]
    rintro r (rfl|h|h)
    · exact ⟨rfl,rfl⟩
    · exact lf c (fun r hr => hc r (List.mem_cons_of_mem _ (List.mem_append_left _ hr))) r h
    · exact mf c (fun r hr => hc r (List.mem_cons_of_mem _ (List.mem_append_right _ hr))) r h

omit [DecidableEq F] in
theorem cap (y : F) : P ∅ y y (D x x) (T y y) := by
  apply (piece _ _ _ _ _).mpr
  refine ⟨[((x,x),y,y)],by simp,by simp,?_,by simp,?_,by simp⟩
  · intro i j
    simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero]
    exact (show Even (D x x i) by rw [hd]; exact ⟨_,rfl⟩).mul_right _
  · intro c _
    exact ⟨fun _ => c x y, by simp⟩

include ht in
theorem star (a b c : F) (r : V) :
    P {r} c c (fun i => (if x = i then 5 else 0) + (if r = i then 3 else 0))
      (fun j => (if a = j then 3 else 0) + (if b = j then 3 else 0) + (if c = j then 2 else 0)) := by
  apply (piece _ _ _ _ _).mpr
  refine ⟨[((x,r),a,b),((x,r),a,c),((x,r),b,c),((x,x),a,b)],
    ?_,?_,?_,by simp,?_,?_⟩
  · intro i; simp [hd]; split_ifs <;> decide
  · intro j; simp [ht]; split_ifs <;> decide
  · intro i j
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hd,ht]
    refine ⟨((if x = i then 1 else 0) + (if r = i then 1 else 0)) *
      ((if a = j then 1 else 0) + (if b = j then 1 else 0) + (if c = j then 1 else 0)) +
      (if x = i then 1 else 0) * ((if a = j then 1 else 0) + (if b = j then 1 else 0)),?_⟩
    ring
  · intro z h
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true] at h
    refine ⟨fun i => z i c,?_⟩
    simp [h.2.1.1,h.2.1.2,h.2.2.1.1,h.2.2.1.2]
  · intro z h
    simp

include ht in
theorem diamond (a b c e : F) (r s : V) :
    P {r,s} a b (fun i => (if x = i then 4 else 0) +
        (if r = i then 3 else 0) + (if s = i then 3 else 0))
      (fun j => (if a = j then 2 else 0) + (if b = j then 2 else 0) +
        (if c = j then 3 else 0) + (if e = j then 3 else 0)) := by
  apply (piece _ _ _ _ _).mpr
  refine ⟨[((x,r),a,c),((x,r),a,e),((x,s),b,c),((x,s),b,e),((r,s),c,e)],
    ?_,?_,?_,by simp,?_,?_⟩
  · intro i; simp [hd]; split_ifs <;> decide
  · intro j; simp [ht]; split_ifs <;> decide
  · intro i j
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,hd,ht]
    refine ⟨((if x = i then 1 else 0) + (if r = i then 1 else 0)) * (if a = j then 1 else 0) +
      ((if x = i then 1 else 0) + (if s = i then 1 else 0)) * (if b = j then 1 else 0) +
      ((if x = i then 1 else 0) + (if r = i then 1 else 0) + (if s = i then 1 else 0)) *
        ((if c = j then 1 else 0) + (if e = j then 1 else 0)),?_⟩
    ring
  · intro z h
    have hac : z x a = z x c ∧ z r a = z r c := h ((x,r),a,c) (by simp)
    have hae : z x a = z x e ∧ z r a = z r e := h ((x,r),a,e) (by simp)
    have hbc : z x b = z x c ∧ z s b = z s c := h ((x,s),b,c) (by simp)
    refine ⟨fun i => z i c,?_⟩
    simp [hac.1,hac.2,hbc.1,hbc.2,hae.1.symm]
  · intro z h
    have hc : z x a = z r a ∧ z x c = z r c := h ((x,r),a,c) (by simp)
    have he : z x a = z r a ∧ z x e = z r e := h ((x,r),a,e) (by simp)
    simp [hc.2,he.2]

omit hd piece in
theorem takeOne {α : Type} [DecidableEq α] {I : Finset α} (h : 0 < I.card) :
    ∃ i J, i ∉ J ∧ I = insert i J ∧ J.card + 1 = I.card := by
  obtain ⟨i,hi⟩ := card_pos.mp h
  exact ⟨i,I.erase i,notMem_erase i I,(insert_erase hi).symm,by
    rw [card_erase_of_mem hi]; omega⟩

include ht in
set_option maxHeartbeats 800000 in
theorem chain (I : Finset V) (S : Finset F) (hx : x ∉ I)
    (hS : S.card = 2*I.card+1) :
    ∃ y z, z ∈ S ∧ P I y z
      (fun i => (if x = i then 3*I.card+2 else 0) + (if i ∈ I then 3 else 0))
      (fun j => if j = z then 2 else if j ∈ S then 3 else 0) := by
  induction I using Finset.strongInductionOn generalizing S with
  | _ I ih =>
  by_cases h₀ : I = ∅
  · subst I
    obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by simpa using hS)
    refine ⟨z,z,by simp,?_⟩
    convert cap D T hd x P piece z using 1
    · funext i; simp [hd]; split_ifs <;> decide
    · funext j; simp [ht]; by_cases he : j = z <;> simp [he,Ne.symm]
  obtain ⟨r,J,hr,rfl,hJ⟩ := takeOne (card_pos.mpr (nonempty_iff_ne_empty.mpr h₀))
  have hxr : x ≠ r := fun e => hx (by simp [e])
  have hxJ : x ∉ J := fun h => hx (mem_insert_of_mem h)
  obtain ⟨a,S₁,ha,rfl,h₁⟩ := takeOne (show 0 < S.card by omega)
  obtain ⟨b,S₂,hb,rfl,h₂⟩ := takeOne (show 0 < S₁.card by omega)
  obtain ⟨c,S₃,hc,rfl,h₃⟩ := takeOne (show 0 < S₂.card by omega)
  by_cases hJ₀ : J = ∅
  · subst J
    have hh : S₃ = ∅ := by
      simp only [card_empty] at hJ
      exact card_eq_zero.mp (by omega)
    subst S₃
    simp only [mem_insert,not_or] at ha hb
    refine ⟨c,c,by simp,?_⟩
    convert star D T hd ht x P piece a b c r using 1
    · simp
    · funext i; simp [eq_comm]
    · funext j
      simp only [mem_insert,notMem_empty,or_false]
      grind
  obtain ⟨s,K,hs,rfl,hK⟩ := takeOne (card_pos.mpr (nonempty_iff_ne_empty.mpr hJ₀))
  obtain ⟨e,S₄,he,rfl,h₄⟩ := takeOne (show 0 < S₃.card by omega)
  have hsub : K ⊂ insert r (insert s K) := by
    exact ⟨fun i hi => by simp [hi],fun h => hs (h (by simp))⟩
  obtain ⟨y,z,hz,old⟩ := ih K hsub S₄ (fun h => hx (hsub.1 h)) (by omega)
  have hdis : Disjoint K {r,s} := by
    simp only [mem_insert,not_or] at hr
    exact disjoint_left.mpr (by
      intro i hi h; simp only [mem_insert,mem_singleton] at h; rcases h with rfl|rfl <;> tauto)
  have hj := joinPieces D T hd x P piece hdis old (diamond D T hd ht x P piece a b c e r s)
  refine ⟨y,b,by simp,?_⟩
  convert hj using 1
  · ext i; simp
  · funext i
    simp only [mem_insert,not_or] at hr hx
    simp only [hd,mem_insert]
    rw [← hJ,← hK]
    by_cases hi : x = i
    · subst i
      simp [hx.1,hx.2.1,Ne.symm hx.1,Ne.symm hx.2.1,hx.2.2]; omega
    by_cases hi' : r = i
    · subst i; simp [hi,hr.2,Ne.symm hr.1]
    by_cases hi'' : s = i
    · subst i; simp [hi,hi',hs]
    simp [hi,hi',hi'',Ne.symm hi',Ne.symm hi'']
  · funext j
    simp only [mem_insert,not_or] at ha hb hc
    simp only [ht,mem_insert]
    have hza : z ≠ a := by rintro rfl; exact ha.2.2.2 hz
    have hzb : z ≠ b := by rintro rfl; exact hb.2.2 hz
    have hzc : z ≠ c := by rintro rfl; exact hc.2 hz
    have hze : z ≠ e := by rintro rfl; exact he hz
    by_cases ja : j = a
    · subst j; simp [ha.1,ha.2.2.2,Ne.symm ha.1,Ne.symm ha.2.1,Ne.symm ha.2.2.1,hza,Ne.symm hza]
    by_cases jb : j = b
    · subst j; simp [Ne.symm ja,Ne.symm hb.1,Ne.symm hb.2.1,hb.2.2,hzb,Ne.symm hzb]
    by_cases jc : j = c
    · subst j; simp [jb,Ne.symm ja,Ne.symm jb,Ne.symm hc.1,hc.2,hzc,Ne.symm hzc]
    by_cases je : j = e
    · subst j; simp [jb,Ne.symm ja,Ne.symm jb,Ne.symm jc,he,hze,Ne.symm hze]
    by_cases jz : j = z
    · subst j; simp [jb,Ne.symm ja,Ne.symm jb,Ne.symm jc,Ne.symm je,hz]
    simp [ja,jb,jc,je,jz,Ne.symm ja,Ne.symm jb,Ne.symm jc,Ne.symm je,Ne.symm jz]

omit hd [DecidableEq V] [DecidableEq F] in
theorem vacant (f : F) : P ∅ f f (fun _ => 0) (fun _ => 0) := by
  apply (piece _ _ _ _ _).mpr
  refine ⟨[], by simp, by simp, by simp, by simp, ?_, by simp⟩
  exact fun z _ => ⟨fun _ => z x f,by simp⟩

include ht in
theorem openNT [Fintype V] [Fintype F] (size : Fintype.card F = 2 * Fintype.card V)
    (d : V → ℕ) (t : F → ℕ)
    (hx : d x = 3 * Fintype.card V + 3) (ho : ∀ i, i ≠ x → d i = 3)
    (hf : ∀ j, t j = 3) :
    ∃ I y z a b, P I y z a b ∧ (∀ i, D x x i + a i = d i) ∧ (∀ j, T z z j + b j = t j) := by
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  obtain ⟨f,S,hfS,hS,hc⟩ := takeOne (I := (univ : Finset F)) (by rw [card_univ]; omega)
  rw [card_univ] at hc
  let I := (univ : Finset V).erase x
  have ic : I.card + 1 = Fintype.card V := by
    simp only [I,card_erase_of_mem (mem_univ _),card_univ]; omega
  obtain ⟨y,z,hz,h⟩ := chain D T hd ht x P piece I S (notMem_erase x univ) (by omega)
  have w := joinPieces D T hd x P piece (disjoint_empty_right I) h (vacant D T x P piece f)
  refine ⟨_,_,_,_,_,w,?_,?_⟩
  · intro i
    by_cases hi : i = x
    · subst i; simp [hd,I,hx,card_erase_of_mem]; omega
    · simp [hd,I,hi,Ne.symm hi,ho i hi]
  · intro j
    have hn : z ≠ f := by rintro rfl; contradiction
    have hj : j = f ∨ j ∈ S := mem_insert.mp (hS ▸ mem_univ j)
    by_cases h : j = f
    · subst j; simp [ht,hn,Ne.symm hn,hfS,hf]
    by_cases h' : j = z
    · subst j; simp [ht,Ne.symm h,hf]
    simp [ht,h',Ne.symm h,Ne.symm h',hj.resolve_left h,hf]

include ht in
theorem finishPiece {I y z a b} (p : P I y z a b) (d : V → ℕ) (t : F → ℕ)
    (hD : ∀ i, D x x i + a i = d i) (hT : ∀ j, T z z j + b j = t j) :
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    ∃ (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop),
      (∀ i, (L.map fun r => A r.1 i).sum = d i) ∧
      (∀ j, (L.map fun r => B r.2 j).sum = t j) ∧
      (∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
      (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
        ∀ i j l, C i j → C i l → z i j = z i l) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
        ∀ j i l, C i j → C l j → z i j = z l j) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
        ∀ i j a b, C i j → C a b → z i j = z a b) ∧
      (∃ r ∈ L, r.1 false = r.1 true ∧ r.2 false = r.2 true) := by
  intro A B
  obtain ⟨L,ld,lt,le,_,lr,lf⟩ := (piece _ _ _ _ _).mp p
  let X := (V × V) × F × F
  let R := fun r : X => ((fun k : Bool => if k then r.1.2 else r.1.1),
    (fun k : Bool => if k then r.2.2 else r.2.1))
  let K := ((x,x),z,z) :: L
  let C := fun i j => ∃ r ∈ K, (i = r.1.1 ∨ i = r.1.2) ∧ (j = r.2.1 ∨ j = r.2.2)
  have row : ∀ c : V → F → Bool, (∀ r ∈ K.map R, ∀ k,
      c (r.1 k) (r.2 false) = c (r.1 k) (r.2 true)) →
      ∃ w : V → Bool, w x = c x z ∧ ∀ i j, C i j → c i j = w i ∧ c x j = w x := by
    intro c hc
    have step : ∀ r ∈ L, c r.1.1 r.2.1 = c r.1.1 r.2.2 ∧ c r.1.2 r.2.1 = c r.1.2 r.2.2 :=
      fun r h => ⟨hc _ (List.mem_map_of_mem (f := R) (List.mem_cons_of_mem _ h)) false,
        hc _ (List.mem_map_of_mem (f := R) (List.mem_cons_of_mem _ h)) true⟩
    obtain ⟨w,_,hw,hc'⟩ := lr c step
    refine ⟨w,hw.symm,?_⟩
    rintro i j ⟨r,hr,hi,hj⟩
    rcases List.mem_cons.mp hr with rfl|h
    · change i = x ∨ i = x at hi
      change j = z ∨ j = z at hj
      rw [hi.elim id id,hj.elim id id]
      exact ⟨hw,hw⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hc' r h
    obtain ⟨h₅,h₆⟩ := step r h
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> grind
  have col : ∀ c : V → F → Bool, (∀ r ∈ K.map R, ∀ k,
      c (r.1 false) (r.2 k) = c (r.1 true) (r.2 k)) →
      ∀ i j, C i j → c i j = c x j := by
    intro c hc
    have step : ∀ r ∈ L, c r.1.1 r.2.1 = c r.1.2 r.2.1 ∧ c r.1.1 r.2.2 = c r.1.2 r.2.2 :=
      fun r h => ⟨hc _ (List.mem_map_of_mem (f := R) (List.mem_cons_of_mem _ h)) false,
        hc _ (List.mem_map_of_mem (f := R) (List.mem_cons_of_mem _ h)) true⟩
    rintro i j ⟨r,hr,hi,hj⟩
    rcases List.mem_cons.mp hr with rfl|h
    · change i = x ∨ i = x at hi
      rw [hi.elim id id]
    obtain ⟨h₁,h₂⟩ := lf c step r h
    obtain ⟨h₃,h₄⟩ := step r h
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> grind
  refine ⟨K.map R,C,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [List.map_map]
    change (K.map fun r => (if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0)).sum = d i
    simp only [← hd,K,List.map_cons,List.sum_cons,ld,hD]
  · intro j
    rw [List.map_map]
    change (K.map fun r => (if r.2.1 = j then 1 else 0) + (if r.2.2 = j then 1 else 0)).sum = t j
    simp only [← ht,K,List.map_cons,List.sum_cons,lt,hT]
  · intro i j
    rw [List.map_map]
    change Even (K.map fun r => ((if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0)) *
      ((if r.2.1 = j then 1 else 0) + (if r.2.2 = j then 1 else 0))).sum
    simp only [← hd,← ht,K,List.map_cons,List.sum_cons]
    exact ((show Even (D x x i) by rw [hd]; exact ⟨_,rfl⟩).mul_right _).add (le i j)
  · intro r hr i j
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    exact ⟨u,hu,by cases i <;> simp [R],by cases j <;> simp [R]⟩
  · intro c hc i j l h h'
    obtain ⟨w,_,hw⟩ := row c hc
    exact (hw i j h).1.trans (hw i l h').1.symm
  · intro c hc j i l h h'
    exact (col c hc i j h).trans (col c hc l j h').symm
  · intro c hc i j l k h h'
    obtain ⟨w,_,hw⟩ := row c (fun r hr a => (hc r hr a false).trans (hc r hr a true).symm)
    have hc' := col c (fun r hr a => (hc r hr false a).trans (hc r hr true a).symm)
    exact ((hc' i j h).trans (hw i j h).2).trans ((hc' l k h').trans (hw l k h').2).symm
  · exact ⟨R ((x,x),z,z),List.mem_map_of_mem (List.mem_cons_self ..),rfl,rfl⟩
end


theorem nearTri {V F : Type} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (x : V) (size : Fintype.card F = 2 * Fintype.card V)
    (d : V → ℕ) (t : F → ℕ)
    (hx : d x = 3 * Fintype.card V + 3) (ho : ∀ i, i ≠ x → d i = 3)
    (hf : ∀ j, t j = 3) :
    let A := fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    let B := fun (a : Bool → F) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
    ∃ (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop),
      (∀ i, (L.map fun r => A r.1 i).sum = d i) ∧
      (∀ j, (L.map fun r => B r.2 j).sum = t j) ∧
      (∀ i j, Even (L.map fun r => A r.1 i * B r.2 j).sum) ∧
      (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
        ∀ i j l, C i j → C i l → z i j = z i l) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
        ∀ j i l, C i j → C l j → z i j = z l j) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
        ∀ i j a b, C i j → C a b → z i j = z a b) ∧
      (∃ r ∈ L, r.1 false = r.1 true ∧ r.2 false = r.2 true) := by
  let D := fun a b i : V => (if a = i then 1 else 0) + (if b = i then 1 else 0)
  let T := fun a b j : F => (if a = j then 1 else 0) + (if b = j then 1 else 0)
  let P := fun (I : Finset V) (y y' : F) (d : V → ℕ) (t : F → ℕ) =>
      ∃ L : List ((V × V) × F × F),
      (∀ i, (L.map fun r => D r.1.1 r.1.2 i).sum = d i) ∧
      (∀ j, (L.map fun r => T r.2.1 r.2.2 j).sum = t j) ∧
      (∀ i j, Even (L.map fun r => D r.1.1 r.1.2 i * T r.2.1 r.2.2 j).sum) ∧
      (∀ r ∈ L, (r.1.1 = x ∨ r.1.1 ∈ I) ∧ (r.1.2 = x ∨ r.1.2 ∈ I)) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, z r.1.1 r.2.1 = z r.1.1 r.2.2 ∧
                                      z r.1.2 r.2.1 = z r.1.2 r.2.2) →
        ∃ w : V → Bool, z x y = w x ∧ z x y' = w x ∧ ∀ r ∈ L,
          z r.1.1 r.2.1 = w r.1.1 ∧ z r.1.2 r.2.1 = w r.1.2 ∧
          z x r.2.1 = w x ∧ z x r.2.2 = w x) ∧
      (∀ z : V → F → Bool, (∀ r ∈ L, z r.1.1 r.2.1 = z r.1.2 r.2.1 ∧
                                      z r.1.1 r.2.2 = z r.1.2 r.2.2) →
        ∀ r ∈ L, z r.1.1 r.2.1 = z x r.2.1 ∧ z r.1.1 r.2.2 = z x r.2.2)
  obtain ⟨I,y,z,a,b,h,h₁,h₂⟩ := openNT D T (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    x P (fun _ _ _ _ _ => Iff.rfl) size d t hx ho hf
  exact finishPiece D T (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    x P (fun _ _ _ _ _ => Iff.rfl) h d t h₁ h₂

def H1 : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → n ≤ m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
    (∀ i, 0 < d i) → (∀ j, 0 < t j) →
    (∑ i, d i) = 2 * (n+m) → (∑ j, t j) = 2 * (n+m) →
    (∀ i, 2 ≤ d i) → (∀ j, 2 ≤ t j) →
    ¬ (m = 2*n ∧ (∀ j, t j = 3) ∧ ∃ x, d x = 3*n+3 ∧ ∀ i, i ≠ x → d i = 3) →
    let V := Fin n
    let F := Fin m
    let E := V ⊕ F
    ∃ (a : V → Bool → V) (b : F → Bool → F) (A : F → Bool → V) (B : V → Bool → F)
      (r : V → Bool) (s : F → Bool) (p : Equiv.Perm (E × Bool)) (u : Bool),
    let v := Sum.elim a A
    let f := Sum.elim B b
    let start := fun x : E × Bool => Sum.elim
      (fun i => (a i (r i && x.2),B i x.2)) (fun j => (A j x.2,b j (s j && x.2))) x.1
    (∀ i, ∃ x, (start x).1 = i) ∧ (∀ j, ∃ x, (start x).2 = j) ∧
    (∀ i l, (a i (!(r i && l)),B i l) = start (p (.inl i,l))) ∧
    (∀ j l, (A j l,b j (!(s j && l))) = start (p (.inr j,l))) ∧
    (∀ i, ∑ e, ((if v e false=i then 1 else 0)+(if v e true=i then 1 else 0)) = d i) ∧
    (∀ j, ∑ e, ((if f e false=j then 1 else 0)+(if f e true=j then 1 else 0)) = t j) ∧
    (∀ Z : E × Bool → Prop, (∀ x, Z x → Z (p x)) →
      ∀ x y, (u=true → x.2=y.2) → Z x → Z y) ∧
    ((u=false ∧ (∃ i,r i=false) ∧ (∃ j,s j=false)) ∨
     (u=true ∧ (∀ x, (p x).2=x.2) ∧ (∀ i,r i=true) ∧ (∀ j,s j=false) ∧
      ∃ (σ : Equiv.Perm V) (τ : Equiv.Perm F),
        (∀ i l, a i l = if l then σ i else i) ∧ (∀ j l, b j l = if l then τ j else j)))

def H2 : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → n ≤ m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
    (∀ i, 0 < d i) → (∀ j, 0 < t j) →
    (∑ i, d i) = 2 * (n+m) → (∑ j, t j) = 2 * (n+m) →
    ((∃ i, d i = 1) ∨ ∃ j, t j = 1) →
    let V := Fin n
    let F := Fin m
    let E := V ⊕ F
    ∃ (a : V → Bool → V) (b : F → Bool → F) (A : F → Bool → V) (B : V → Bool → F)
      (r : V → Bool) (s : F → Bool) (p : Equiv.Perm (E × Bool)) (u : Bool),
    let v := Sum.elim a A
    let f := Sum.elim B b
    let start := fun x : E × Bool => Sum.elim
      (fun i => (a i (r i && x.2),B i x.2)) (fun j => (A j x.2,b j (s j && x.2))) x.1
    (∀ i, ∃ x, (start x).1 = i) ∧ (∀ j, ∃ x, (start x).2 = j) ∧
    (∀ i l, (a i (!(r i && l)),B i l) = start (p (.inl i,l))) ∧
    (∀ j l, (A j l,b j (!(s j && l))) = start (p (.inr j,l))) ∧
    (∀ i, ∑ e, ((if v e false=i then 1 else 0)+(if v e true=i then 1 else 0)) = d i) ∧
    (∀ j, ∑ e, ((if f e false=j then 1 else 0)+(if f e true=j then 1 else 0)) = t j) ∧
    (∀ Z : E × Bool → Prop, (∀ x, Z x → Z (p x)) →
      ∀ x y, (u=true → x.2=y.2) → Z x → Z y) ∧
    ((u=false ∧ (∃ i,r i=false) ∧ (∃ j,s j=false)) ∨
     (u=true ∧ (∀ x, (p x).2=x.2) ∧ (∀ i,r i=true) ∧ (∀ j,s j=false) ∧
      ∃ (σ : Equiv.Perm V) (τ : Equiv.Perm F),
        (∀ i l, a i l = if l then σ i else i) ∧ (∀ j l, b j l = if l then τ j else j)))

theorem main : H1 → H2 → OMA.R_arxiv_2008_00573_R4.H1 := by
  intro h₁ h₂ e n m hn hm hnm d t hd ht sd st he _
  subst e
  by_cases nt : m = 2*n ∧ (∀ j, t j = 3) ∧ ∃ x, d x = 3*n+3 ∧ ∀ i, i ≠ x → d i = 3
  · obtain ⟨sz,tc,x,hx,ho⟩ := nt
    obtain ⟨L,C,ld,lt,ev,cc,rv,rf,gl,diag⟩ := nearTri x (by simpa using sz : Fintype.card (Fin m) = 2 * Fintype.card (Fin n)) d t (by simpa using hx) ho tc
    exact ⟨L,C,ld,lt,ev,cc,rv,rf,gl,OMA.R_arxiv_2008_00573_R4.diagonal_test _ _ _ L diag⟩
  have words :
    let V := Fin n
    let F := Fin m
    let E := V ⊕ F
    ∃ (a : V → Bool → V) (b : F → Bool → F) (A : F → Bool → V) (B : V → Bool → F)
      (r : V → Bool) (s : F → Bool) (p : Equiv.Perm (E × Bool)) (u : Bool),
    let v := Sum.elim a A
    let f := Sum.elim B b
    let start := fun x : E × Bool => Sum.elim
      (fun i => (a i (r i && x.2),B i x.2)) (fun j => (A j x.2,b j (s j && x.2))) x.1
    (∀ i, ∃ x, (start x).1 = i) ∧ (∀ j, ∃ x, (start x).2 = j) ∧
    (∀ i l, (a i (!(r i && l)),B i l) = start (p (.inl i,l))) ∧
    (∀ j l, (A j l,b j (!(s j && l))) = start (p (.inr j,l))) ∧
    (∀ i, ∑ e, ((if v e false=i then 1 else 0)+(if v e true=i then 1 else 0)) = d i) ∧
    (∀ j, ∑ e, ((if f e false=j then 1 else 0)+(if f e true=j then 1 else 0)) = t j) ∧
    (∀ Z : E × Bool → Prop, (∀ x, Z x → Z (p x)) →
      ∀ x y, (u=true → x.2=y.2) → Z x → Z y) ∧
    ((u=false ∧ (∃ i,r i=false) ∧ (∃ j,s j=false)) ∨
     (u=true ∧ (∀ x, (p x).2=x.2) ∧ (∀ i,r i=true) ∧ (∀ j,s j=false) ∧
      ∃ (σ : Equiv.Perm V) (τ : Equiv.Perm F),
        (∀ i l, a i l = if l then σ i else i) ∧ (∀ j l, b j l = if l then τ j else j))) := by
    by_cases one : (∃ i, d i = 1) ∨ ∃ j, t j = 1
    · exact h₂ n m hn hm hnm d t hd ht sd st one
    push Not at one
    exact h₁ n m hn hm hnm d t hd ht sd st (fun i => by have := hd i; have := one.1 i; omega)
      (fun j => by have := ht j; have := one.2 j; omega) nt
  obtain ⟨L,C,ld,lt,ev,cc,rv,rf,gl,odd⟩ := realizeWord hn hm d t words
  exact ⟨L,C,ld,lt,ev,cc,rv,rf,gl,fun _ => odd⟩

end OMA.R_arxiv_2008_00573_R4_H1_R1
