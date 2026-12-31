import OMAReductions.R_opg_partitioning_edge_connectivity_R3

-- Reduction opg-partitioning-edge-connectivity.R3.H2.R2 of step opg-partitioning-edge-connectivity.R3.H2
-- Credit: @MonMothma1ABY

open scoped Classical
open Finset

namespace OMA.R_opg_partitioning_edge_connectivity_R3_H2_R2

-- Reduce to improving the blue minimum cut count on simple graphs of
-- constant odd degree. First change the graph by pendant attachments,
-- splitting pairs of edges, and expanding vertices into cliques. Each
-- coloring lifts back. Induct on a+b to obtain the starting connectivity.
--
-- A cut is counted on both shores. Only nonempty proper shores count.
-- To improve a coloring, keep both current lower bounds and reduce the
-- number of blue cuts at the lower bound. Every red edge starts tight.
-- First handle levels zero and one on simple 7-regular graphs.
def H1 : Prop :=
  ∀ l : ℕ, l ≤ 1 →
  ∀ (V E : Type) [Fintype V] [Fintype E] (q : E → V × V) (D : Finset E),
    (∀ i ∈ D, (q i).1 ≠ (q i).2) →
    (∀ i ∈ D, ∀ j ∈ D, q j = ((q i).1,(q i).2) ∨ q j = ((q i).2,(q i).1) → j = i) →
    let a := 2
    let c := fun (S : Set V) (e : E) => if (q e).1 ∈ S ↔ (q e).2 ∈ S then 0 else 1
    let cut := fun (R : Finset E) (S : Set V) => ∑ e ∈ R, c S e
    let ok := fun (k : ℕ) (R : Finset E) =>
      ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ cut R S
    let bad := fun B => univ.filter fun S : Set V =>
      S.Nonempty ∧ Sᶜ.Nonempty ∧ cut B S ≤ l
    ok 6 D → (∀ v, cut D {v} = 7) →
    ∀ R ⊆ D, ok a R → ok l (D \ R) →
      (∀ e ∈ R, ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧ c S e = 1 ∧ cut R S = a) →
      (bad (D \ R)).Nonempty →
      ∃ T ⊆ D, ok a T ∧ ok l (D \ T) ∧ (bad (D \ T)).card < (bad (D \ R)).card

-- In the induction step blue already has connectivity at least b-1.
-- The degree is the odd integer in the interval [a+b+2, a+b+3].
def H2 : Prop :=
  ∀ a b : ℕ, 2 ≤ a → a ≤ b → 3 ≤ b →
  ∀ (V E : Type) [Fintype V] [Fintype E] (q : E → V × V) (D : Finset E),
    (∀ i ∈ D, (q i).1 ≠ (q i).2) →
    (∀ i ∈ D, ∀ j ∈ D, q j = ((q i).1,(q i).2) ∨ q j = ((q i).2,(q i).1) → j = i) →
    let l := b-1
    let c := fun (S : Set V) (e : E) => if (q e).1 ∈ S ↔ (q e).2 ∈ S then 0 else 1
    let cut := fun (R : Finset E) (S : Set V) => ∑ e ∈ R, c S e
    let ok := fun (k : ℕ) (R : Finset E) =>
      ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ cut R S
    let bad := fun B => univ.filter fun S : Set V =>
      S.Nonempty ∧ Sᶜ.Nonempty ∧ cut B S ≤ l
    ok (a+b+2) D → (∀ v, cut D {v} = 2*((a+b+2)/2)+1) →
    ∀ R ⊆ D, ok a R → ok l (D \ R) →
      (∀ e ∈ R, ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧ c S e = 1 ∧ cut R S = a) →
      (bad (D \ R)).Nonempty →
      ∃ T ⊆ D, ok a T ∧ ok l (D \ T) ∧ (bad (D \ T)).card < (bad (D \ R)).card

-- Write a cut sum as the number of crossing edges.
set_option maxHeartbeats 2400000 in
lemma card_cut :
    let gap {V : Type} (S : Set V) (p : V × V) : ℕ :=
      if p.1 ∈ S ↔ p.2 ∈ S then 0 else 1
    let cut {V E : Type} (q : E → V × V) (D : Finset E) (S : Set V) : ℕ :=
      ∑ i ∈ D, gap S (q i)
    ∀ {V E : Type} (q : E → V × V) (D : Finset E) (S : Set V), (D.filter fun i => gap S (q i) = 1).card = cut q D S := by
  intro gap cut
  have card_cut {V E : Type} (q : E → V × V) (D : Finset E) (S : Set V) :
      (D.filter fun i => gap S (q i) = 1).card = cut q D S := by
    unfold cut
    have hb := sum_boole (R := ℕ) (fun i => gap S (q i) = 1) D
    simp only [Nat.cast_id] at hb
    rw [← hb]
    apply sum_congr rfl
    intro i _
    simp only [gap]
    split <;> simp
  exact @card_cut

-- Uncross dangerous cuts, split an admissible pair, and lift each coloring.
set_option maxHeartbeats 2400000 in
lemma regular :
    let gap {V : Type} (S : Set V) (p : V × V) : ℕ :=
      if p.1 ∈ S ↔ p.2 ∈ S then 0 else 1
    let cut {V E : Type} (q : E → V × V) (D : Finset E) (S : Set V) : ℕ :=
      ∑ i ∈ D, gap S (q i)
    let meets {V E : Type} (k : ℕ) (q : E → V × V) (D : Finset E) : Prop :=
      ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ cut q D S
    let fits {V E : Type} (a b : ℕ) (q : E → V × V) (D : Finset E) : Prop :=
      ∃ R ⊆ D, meets a q R ∧ meets b q (D \ R)
    ∀ {V E : Type} {k : ℕ} {D : Finset E} {q : E → V × V} (_ : 4 ≤ k) (a b r : ℕ)
        (_ : ∀ x : V, ∃ u, u ≠ x) (_ : k ≤ r) (_ : r ≤ k+1) (_ : r % 2 = 1)
        (_ : ∀ (g : E → V × V) (F : Finset E), meets k g F →
          (∀ x, cut g F {x} = r) → fits a b g F)
        (_ : meets k q D) (_ : ∀ u, cut q D {u} % 2 = 1), fits a b q D := by
  intro gap cut meets fits
  let incident {V : Type} (p : V × V) (x y : V) : Prop :=
    p = (x,y) ∨ p = (y,x)
  let danger {V E : Type} (k : ℕ) (q : E → V × V) (D : Finset E) (x : V) (S : Set V) : Prop :=
    x ∉ S ∧ cut q D S ≤ k+1
  have card_cut {V E : Type} (q : E → V × V) (D : Finset E) (S : Set V) :
      (D.filter fun i => gap S (q i) = 1).card = cut q D S := card_cut q D S

  have gap_rev {V : Type} {S : Set V} (p : V × V) : gap Sᶜ p = gap S p := by
    simp [gap, not_iff_not]

  have cut_rev {V E : Type} {D : Finset E} {q : E → V × V} {S : Set V} : cut q D Sᶜ = cut q D S := by
    simp only [cut, gap_rev]

  have gap_inc {V : Type} {S : Set V} {x y : V} {p : V × V} (h : incident p x y) : gap S p = gap S (x,y) := by
    rcases h with rfl|rfl
    · rfl
    · simp only [gap, iff_comm (a := y ∈ S)]

  have gap_posi {V : Type} {S T : Set V} (p : V × V) :
      gap (S \ T) p + gap (T \ S) p ≤ gap S p + gap T p := by
    clear gap_rev cut_rev gap_inc
    simp only [gap, Set.mem_sdiff]
    grind

  have posi {V E : Type} {D : Finset E} {q : E → V × V} {S T : Set V} {x y : V} {i : E} (hi : i ∈ D) (h : incident (q i) x y)
      (xs : x ∉ S) (xt : x ∉ T) (ys : y ∈ S) (yt : y ∈ T) :
      cut q D (S \ T) + cut q D (T \ S) + 2 ≤ cut q D S + cut q D T := by
    have point (j : E) (_ : j ∈ D) :
        gap (S \ T) (q j) + gap (T \ S) (q j) + (if j = i then 2 else 0) ≤
          gap S (q j) + gap T (q j) := by
      by_cases hj : j = i
      · subst j
        simp only [gap_inc h]
        simp [gap,xs,xt,ys,yt]
      · simpa only [if_neg hj, add_zero] using gap_posi (S := S) (T := T) (q j)
    simpa only [cut, sum_add_distrib, sum_ite_eq', if_pos hi] using sum_le_sum point

  have gap_three {V : Type} {A B C : Set V} (p : V × V) (hA : A \ B ⊆ C) (hB : B \ C ⊆ A) (hC : C \ A ⊆ B) :
      gap (A ∪ B ∪ C) p + gap (A \ B) p + gap (B \ C) p + gap (C \ A) p ≤
      gap A p + gap B p + gap C p := by
    clear gap_rev cut_rev gap_inc gap_posi posi
    have h1 := @hA p.1
    have h2 := @hB p.1
    have h3 := @hC p.1
    have h4 := @hA p.2
    have h5 := @hB p.2
    have h6 := @hC p.2
    simp only [gap, Set.mem_sdiff, Set.mem_union] at *
    grind

  have three {V E : Type} {A B C : Set V} (q : E → V × V) (D : Finset E)
      (hA : A \ B ⊆ C) (hB : B \ C ⊆ A) (hC : C \ A ⊆ B) :
      cut q D (A ∪ B ∪ C) + cut q D (A \ B) + cut q D (B \ C) + cut q D (C \ A) ≤
      cut q D A + cut q D B + cut q D C := by
    simpa only [cut, sum_add_distrib] using
      (sum_le_sum (s := D) fun i _ => gap_three (q i) hA hB hC)

  -- If A and B share a port at x, posimodularity makes both
  -- differences tight. A tight difference sharing a port with C
  -- cannot cross C. This gives the inclusions used in the three-cut bound.
  have force_subset {V E : Type} {k : ℕ} {D : Finset E} {q : E → V × V} {A B C : Set V} {x y z : V} (hc : meets k q D) {i j : E} {w : V}
      (hi : i ∈ D) (ei : incident (q i) x y)
      (hj : j ∈ D) (ej : incident (q j) x z)
      (ha : danger k q D x A) (hb : danger k q D x B) (hd : danger k q D x C)
      (ya : y ∈ A) (yb : y ∈ B) (za : z ∈ A) (zb : z ∉ B) (zc : z ∈ C)
      (wa : w ∉ A) (wb : w ∈ B) (wc : w ∈ C) : A \ B ⊆ C := by
    have first := posi hi ei ha.1 hb.1 ya yb
    have second := posi hj ej (S := A \ B) (fun h => ha.1 h.1) hd.1 ⟨za,zb⟩ zc
    have low₁ := hc (B \ A) ⟨w,wb,wa⟩ ⟨x, fun h => hb.1 h.1⟩
    have low₂ := hc (C \ (A \ B)) ⟨w,wc,fun h => wa h.1⟩ ⟨x,fun h => hd.1 h.1⟩
    intro t ht
    by_contra h
    have low₃ := hc ((A \ B) \ C) ⟨t,ht,h⟩ ⟨x,fun g => ha.1 g.1.1⟩
    have := ha.2
    have := hb.2
    have := hd.2
    omega

  have impossible {V E : Type} {k : ℕ} {D : Finset E} {q : E → V × V} {A B C : Set V} {x y z : V} (hk : 4 ≤ k) (hc : meets k q D) {i j l : E} {w : V}
      (hi : i ∈ D) (ei : incident (q i) x y)
      (hj : j ∈ D) (ej : incident (q j) x z)
      (hl : l ∈ D) (el : incident (q l) x w)
      (ha : danger k q D x A) (hb : danger k q D x B) (hd : danger k q D x C)
      (ya : y ∈ A) (yb : y ∈ B) (yc : y ∉ C)
      (za : z ∈ A) (zb : z ∉ B) (zc : z ∈ C)
      (wa : w ∉ A) (wb : w ∈ B) (wc : w ∈ C) : False := by
    have sh := three q D
      (force_subset hc hi ei hj ej ha hb hd ya yb za zb zc wa wb wc)
      (force_subset hc hl el hi ei hb hd ha wb wc yb yc ya zb zc za)
      (force_subset hc hj ej hl el hd ha hb zc za wc wa wb yc ya yb)
    have h₁ := hc (A \ B) ⟨z,za,zb⟩ ⟨x,fun h => ha.1 h.1⟩
    have h₂ := hc (B \ C) ⟨y,yb,yc⟩ ⟨x,fun h => hb.1 h.1⟩
    have h₃ := hc (C \ A) ⟨w,wc,wa⟩ ⟨x,fun h => hd.1 h.1⟩
    have h₄ := hc (A ∪ B ∪ C) ⟨z,Or.inl (Or.inl za)⟩
      ⟨x,by simp [ha.1,hb.1,hd.1]⟩
    have := ha.2
    have := hb.2
    have := hd.2
    omega

  -- Take a smallest set U of ports lying in no common danger set.
  -- If U has three members, omitting each one in turn supplies three
  -- danger sets contradicting the previous inequality.
  have obstruction {V E : Type} {k : ℕ} {D : Finset E} {q : E → V × V} {x : V} (hk : 4 ≤ k) (hc : meets k q D) (P : Finset E) (other : E → V)
      (hp : P ⊆ D) (he : ∀ i ∈ P, incident (q i) x (other i)) (hsize : 1 < P.card)
      (hno : ¬ ∃ S, danger k q D x S ∧ ∀ i ∈ P, other i ∈ S) :
      ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ ∀ S, danger k q D x S → other i ∈ S → other j ∉ S := by
    let bad (U : Finset E) := ¬ ∃ S, danger k q D x S ∧ ∀ i ∈ U, other i ∈ S
    obtain ⟨U,hU,hmin⟩ := exists_min_image (P.powerset.filter bad) Finset.card
      ⟨P,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hno⟩⟩
    obtain ⟨hsub,hbad⟩ := mem_filter.mp hU
    have sub := mem_powerset.mp hsub
    have withoutOne (i : E) (hi : i ∈ U) : ∃ S, danger k q D x S ∧ other i ∉ S ∧
        ∀ j ∈ U, j ≠ i → other j ∈ S := by
      have ok : ¬ bad (U.erase i) := fun h => (card_erase_lt_of_mem hi).not_ge
        (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset i U).trans sub),h⟩))
      obtain ⟨S,hS,hcov⟩ := not_not.mp ok
      refine ⟨S,hS,?_,fun j hj hji => hcov j (mem_erase.mpr ⟨hji,hj⟩)⟩
      intro hit
      apply hbad
      refine ⟨S,hS,fun j hj => ?_⟩
      by_cases e : j = i
      · exact e.symm ▸ hit
      exact hcov j (mem_erase.mpr ⟨e,hj⟩)
    have two : ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ ∀ l ∈ U, l = i ∨ l = j := by
      by_cases small : U.card ≤ 1
      · obtain ⟨s,hs,t,ht,hst⟩ := one_lt_card.mp hsize
        by_cases emp : U = ∅
        · exact ⟨s,hs,t,ht,hst,by simp [emp]⟩
        obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr emp
        have eq (l) (hl : l ∈ U) : l = i := card_le_one.mp small l hl i hi
        by_cases e : i = s
        · exact ⟨i,sub hi,t,ht,e.symm ▸ hst,fun l hl => Or.inl (eq l hl)⟩
        exact ⟨i,sub hi,s,hs,e,fun l hl => Or.inl (eq l hl)⟩
      obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (by omega : 1 < U.card)
      refine ⟨i,sub hi,j,sub hj,hij,?_⟩
      intro l hl
      by_contra! h
      obtain ⟨A,ha,la,ac⟩ := withoutOne l hl
      obtain ⟨B,hb,jb,bc⟩ := withoutOne j hj
      obtain ⟨C,hd,ic,cc⟩ := withoutOne i hi
      exact impossible hk hc (hp (sub hi)) (he i (sub hi)) (hp (sub hj)) (he j (sub hj))
        (hp (sub hl)) (he l (sub hl)) ha hb hd
        (ac i hi h.1.symm) (bc i hi hij) ic (ac j hj h.2.symm) jb (cc j hj hij.symm)
        la (bc l hl h.2) (cc l hl h.1)
    obtain ⟨i,hi,j,hj,hij,cov⟩ := two
    refine ⟨i,hi,j,hj,hij,?_⟩
    intro S hs yi zj
    apply hbad
    refine ⟨S,hs,fun l hl => ?_⟩
    rcases cov l hl with rfl|rfl <;> assumption

  have good_pair {V E : Type} {k : ℕ} {D : Finset E} {q : E → V × V} {x : V} (hk : 4 ≤ k) (hc : meets k q D) (hx : k + 2 ≤ cut q D {x}) :
      ∃ i ∈ D, ∃ j ∈ D, i ≠ j ∧ ∃ y z, incident (q i) x y ∧ incident (q j) x z ∧
        ∀ S, danger k q D x S → y ∈ S → z ∉ S := by
    clear gap_rev cut_rev gap_posi posi gap_three three force_subset impossible
    let P := D.filter fun i => gap {x} (q i) = 1
    let other := fun i => if (q i).1 = x then (q i).2 else (q i).1
    have hp : P ⊆ D := filter_subset _ _
    have he (i : E) (hi : i ∈ P) : incident (q i) x (other i) := by
      have h := (mem_filter.mp hi).2
      simp only [incident,other,gap,Set.mem_singleton_iff] at *
      grind
    have hsize : k + 2 ≤ P.card := (card_cut q D {x}).symm ▸ hx
    have no : ¬ ∃ S, danger k q D x S ∧ ∀ i ∈ P, other i ∈ S := by
      rintro ⟨S,hs,hcov⟩
      have sub : P ⊆ D.filter fun i => gap S (q i) = 1 := by
        intro i hi
        refine mem_filter.mpr ⟨hp hi,?_⟩
        rw [gap_inc (he i hi)]
        simp [gap,hs.1,hcov i hi]
      have h := card_le_card sub
      rw [card_cut q D S] at h
      have := hs.2
      omega
    obtain ⟨i,hi,j,hj,hij,h⟩ := obstruction hk hc P other hp he (by omega) no
    exact ⟨i,hp hi,j,hp hj,hij,_,_,he i hi,he j hj,h⟩

  -- Reuse i for yz and delete j. The new cut loses two exactly
  -- when both y and z are opposite x, and otherwise loses nothing.
  have replace_cut {V E : Type} {D : Finset E} {q : E → V × V} {x y z : V} {i j : E} (hi : i ∈ D) (hj : j ∈ D) (hij : i ≠ j)
      (ei : incident (q i) x y) (ej : incident (q j) x z) (S : Set V) :
      cut (Function.update q i (y,z)) (D.erase j) S + gap S (x,y) + gap S (x,z) =
        cut q D S + gap S (y,z) := by
    have h₁ : i ∈ D.erase j := mem_erase.mpr ⟨hij,hi⟩
    let R := (D.erase j).erase i
    have rem : cut (Function.update q i (y,z)) R S = cut q R S := by
      apply sum_congr rfl
      intro l hl
      rw [Function.update_of_ne (mem_erase.mp hl).1]
    have add₁ : cut q R S + gap S (q i) = cut q (D.erase j) S :=
      sum_erase_add _ (fun l => gap S (q l)) h₁
    have add₂ : cut q (D.erase j) S + gap S (q j) = cut q D S :=
      sum_erase_add _ (fun l => gap S (q l)) hj
    have add₃ : cut (Function.update q i (y,z)) R S +
        gap S (Function.update q i (y,z) i) = cut (Function.update q i (y,z)) (D.erase j) S :=
      sum_erase_add _ (fun l => gap S (Function.update q i (y,z) l)) h₁
    rw [rem,Function.update_self] at add₃
    rw [gap_inc ei] at add₁
    rw [gap_inc ej] at add₂
    omega

  have split_keeps {V E : Type} {k : ℕ} {D : Finset E} {q : E → V × V} {x y z : V} {i j : E} (hi : i ∈ D) (hj : j ∈ D) (hij : i ≠ j)
      (ei : incident (q i) x y) (ej : incident (q j) x z)
      (hc : meets k q D) (ok : ∀ S, danger k q D x S → y ∈ S → z ∉ S) :
      meets k (Function.update q i (y,z)) (D.erase j) := by
    clear gap_rev gap_inc gap_posi posi gap_three three force_subset impossible obstruction good_pair
    have one (S : Set V) (hs : S.Nonempty) (hx : x ∉ S) :
        k ≤ cut (Function.update q i (y,z)) (D.erase j) S := by
      have eq := replace_cut hi hj hij ei ej S
      have h := hc S hs ⟨x,hx⟩
      have bad : y ∈ S → z ∈ S → k+2 ≤ cut q D S := by
        intro hy hz
        by_contra! hsmall
        exact ok S ⟨hx,by omega⟩ hy hz
      simp only [gap] at eq
      grind
    intro S hs ht
    by_cases hx : x ∈ S
    · rw [← cut_rev]
      exact one Sᶜ ht (not_not.mpr hx)
    exact one S hs hx

  have merge_keeps {V E : Type} {k : ℕ} {D : Finset E} {q : E → V × V} {x y z : V} {i j : E} (hi : i ∈ D) (hj : j ∈ D) (hij : i ≠ j)
      (ei : incident (q i) x y) (ej : incident (q j) x z)
      (hc : meets k (Function.update q i (y,z)) (D.erase j)) : meets k q D := by
    clear gap_rev cut_rev gap_inc gap_posi posi gap_three three force_subset impossible obstruction good_pair split_keeps
    intro S hs ht
    have eq := replace_cut hi hj hij ei ej S
    have h := hc S hs ht
    have tri : gap S (y,z) ≤ gap S (x,y) + gap S (x,z) := by
      simp only [gap]
      grind
    omega

  have unaltered {V E : Type} {k : ℕ} {D : Finset E} {q : E → V × V} {y z : V} {i : E} (hi : i ∉ D)
      (hc : meets k (Function.update q i (y,z)) D) : meets k q D := by
    intro S hs ht
    have eq : cut q D S = cut (Function.update q i (y,z)) D S := by
      apply sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
    rw [eq]
    exact hc S hs ht

  have lift_fit {V E : Type} {a b : ℕ} {D : Finset E} {q : E → V × V} {x y z : V} {i j : E} (hi : i ∈ D) (hj : j ∈ D) (hij : i ≠ j)
      (ei : incident (q i) x y) (ej : incident (q j) x z)
      (hc : fits a b (Function.update q i (y,z)) (D.erase j)) : fits a b q D := by
    obtain ⟨R,hR,red,blue⟩ := hc
    have sub : R ⊆ D := hR.trans (erase_subset _ _)
    have out : j ∉ R := fun h => notMem_erase _ _ (hR h)
    by_cases h : i ∈ R
    · refine ⟨insert j R,insert_subset hj sub,?_,?_⟩
      · apply merge_keeps (mem_insert_of_mem h) (mem_insert_self j R) hij ei ej
        rwa [erase_insert out]
      · apply unaltered (i := i) (y := y) (z := z) (by simp [h])
        rw [show D \ insert j R = D.erase j \ R by ext; simp; tauto]
        exact blue
    · refine ⟨R,sub,unaltered h red,?_⟩
      apply merge_keeps (mem_sdiff.mpr ⟨hi,h⟩) (mem_sdiff.mpr ⟨hj,out⟩) hij ei ej
      rw [show (D \ R).erase j = D.erase j \ R by ext; simp; tauto]
      exact blue

  have regular {V E : Type} {k : ℕ} {D : Finset E} {q : E → V × V} (hk : 4 ≤ k) (a b r : ℕ)
      (hv : ∀ x : V, ∃ u, u ≠ x) (hr : k ≤ r) (hr' : r ≤ k+1) (ro : r % 2 = 1)
      (base : ∀ (g : E → V × V) (F : Finset E), meets k g F →
        (∀ x, cut g F {x} = r) → fits a b g F)
      (hc : meets k q D) (odd : ∀ u, cut q D {u} % 2 = 1) : fits a b q D := by
    clear gap_rev cut_rev gap_inc gap_posi posi gap_three three force_subset impossible obstruction merge_keeps unaltered
    induction D using Finset.strongInductionOn generalizing q with
    | _ D ih =>
      by_cases low : ∀ x, cut q D {x} ≤ k+1
      · apply base q D hc
        intro u
        obtain ⟨v,hv⟩ := hv u
        have := hc {u} ⟨u,rfl⟩ ⟨v,hv⟩
        have := low u
        have := odd u
        omega
      push Not at low
      obtain ⟨v,hv'⟩ := low
      obtain ⟨i,hi,j,hj,hij,y,z,ei,ej,ok⟩ := good_pair hk hc (x := v) (by omega)
      apply lift_fit hi hj hij ei ej
      apply ih (D.erase j) (erase_ssubset hj) (split_keeps hi hj hij ei ej hc ok)
      intro u
      have eq := replace_cut hi hj hij ei ej {u}
      have := odd u
      simp only [gap,Set.mem_singleton_iff] at eq
      split_ifs at eq <;> first | omega | grind
  exact @regular

-- Pull a coloring back through a contraction with one surviving copy of each edge.
set_option maxHeartbeats 2400000 in
lemma pull_sum :
    let gap {V : Type} (S : Set V) (p : V × V) : ℕ :=
      if p.1 ∈ S ↔ p.2 ∈ S then 0 else 1
    let cut {V E : Type} (q : E → V × V) (D : Finset E) (S : Set V) : ℕ :=
      ∑ i ∈ D, gap S (q i)
    let meets {V E : Type} (k : ℕ) (q : E → V × V) (D : Finset E) : Prop :=
      ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ cut q D S
    let fits {V E : Type} (a b : ℕ) (q : E → V × V) (D : Finset E) : Prop :=
      ∃ R ⊆ D, meets a q R ∧ meets b q (D \ R)
    ∀ {V E : Type} {a b : ℕ} {D : Finset E} {q : E → V × V} {W J : Type} {p : E ⊕ J → W × W} {T : Finset J}
        (π : W → V) (_ : Function.Surjective π)
        (_ : ∀ i ∈ D, q i = (π (p (.inl i)).1, π (p (.inl i)).2))
        (_ : ∀ j ∈ T, π (p (.inr j)).1 = π (p (.inr j)).2)
        (_ : fits a b p (D.disjSum T)), fits a b q D := by
  intro gap cut meets fits
  have gap_proj {V : Type} {W : Type} (π : W → V) (S : Set V) (p : W × W) :
      gap (π ⁻¹' S) p = gap S (π p.1,π p.2) := by
    simp only [gap,Set.mem_preimage]

  have pull_cut {V E : Type} {D : Finset E} {q : E → V × V} {W I : Type} {p : I → W × W} {F : Finset I}
      (π : W → V) (emb : E ↪ I) (sub : D.map emb ⊆ F)
      (proj : ∀ i ∈ D, q i = (π (p (emb i)).1, π (p (emb i)).2))
      (rest : ∀ j ∈ F, j ∉ D.map emb → π (p j).1 = π (p j).2)
      (R : Finset I) (S : Set V) :
      cut p (R ∩ F) (π ⁻¹' S) = cut q (D.filter fun i => emb i ∈ R) S := by
    unfold cut
    rw [← sum_subset (show D.map emb ∩ R ⊆ R ∩ F from
      fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).2,sub (mem_inter.mp h).1⟩)]
    · rw [← filter_mem_eq_inter, sum_filter, sum_map, sum_filter]
      apply sum_congr rfl
      intro i hi
      rw [gap_proj,proj i hi]
    · intro j hj hn
      obtain ⟨hr,hf⟩ := mem_inter.mp hj
      have h := rest j hf (fun hj => hn (mem_inter.mpr ⟨hj,hr⟩))
      simp [gap,h]

  have pull_fit {V E : Type} {a b : ℕ} {D : Finset E} {q : E → V × V} {W I : Type} {p : I → W × W} {F : Finset I}
      (π : W → V) (sur : Function.Surjective π) (emb : E ↪ I) (sub : D.map emb ⊆ F)
      (proj : ∀ i ∈ D, q i = (π (p (emb i)).1, π (p (emb i)).2))
      (rest : ∀ j ∈ F, j ∉ D.map emb → π (p j).1 = π (p j).2)
      (col : fits a b p F) : fits a b q D := by
    have transfer (k : ℕ) (R : Finset I) (hr : R ⊆ F) (hc : meets k p R) :
        meets k q (D.filter fun i => emb i ∈ R) := by
      intro S hs ht
      rw [← pull_cut π emb sub proj rest R S, inter_eq_left.mpr hr]
      exact hc _ (hs.preimage sur) (ht.preimage sur)
    obtain ⟨R,hr,red,blue⟩ := col
    refine ⟨_,filter_subset _ _,transfer a R hr red,?_⟩
    have eq : D \ (D.filter fun i => emb i ∈ R) = D.filter fun i => emb i ∈ F \ R := by
      ext i
      by_cases hi : i ∈ D
      · have hf : emb i ∈ F := sub (mem_map.mpr ⟨i,hi,rfl⟩)
        simp [hi,hf]
      simp [hi]
    rw [eq]
    exact transfer _ _ sdiff_subset blue

  have pull_sum {V E : Type} {a b : ℕ} {D : Finset E} {q : E → V × V} {W J : Type} {p : E ⊕ J → W × W} {T : Finset J}
      (π : W → V) (sur : Function.Surjective π)
      (proj : ∀ i ∈ D, q i = (π (p (.inl i)).1, π (p (.inl i)).2))
      (rest : ∀ j ∈ T, π (p (.inr j)).1 = π (p (.inr j)).2)
      (col : fits a b p (D.disjSum T)) : fits a b q D := by
    apply pull_fit π sur Function.Embedding.inl _ proj _ col
    · intro i hi
      obtain ⟨e,he,rfl⟩ := mem_map.mp hi
      exact inl_mem_disjSum.mpr he
    · intro i hi hn
      cases i with
      | inl e => exact False.elim (hn (mem_map.mpr ⟨e,inl_mem_disjSum.mp hi,rfl⟩))
      | inr j => exact rest j (inr_mem_disjSum.mp hi)
  exact @pull_sum

-- Attach an odd bundle at each even-degree vertex before splitting.
set_option maxHeartbeats 2400000 in
lemma via_regular :
    let gap {V : Type} (S : Set V) (p : V × V) : ℕ :=
      if p.1 ∈ S ↔ p.2 ∈ S then 0 else 1
    let cut {V E : Type} (q : E → V × V) (D : Finset E) (S : Set V) : ℕ :=
      ∑ i ∈ D, gap S (q i)
    let meets {V E : Type} (k : ℕ) (q : E → V × V) (D : Finset E) : Prop :=
      ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ cut q D S
    let fits {V E : Type} (a b : ℕ) (q : E → V × V) (D : Finset E) : Prop :=
      ∃ R ⊆ D, meets a q R ∧ meets b q (D \ R)
    ∀ {V E : Type} {k : ℕ} {D : Finset E} {q : E → V × V} [Fintype V] [Fintype E] (_ : 4 ≤ k) (a b r : ℕ)
        (_ : ∀ x : V, ∃ u, u ≠ x) (_ : k ≤ r) (_ : r ≤ k+1) (_ : r % 2 = 1)
        (_ : ∀ (W I : Type) [Fintype W] [Fintype I] (g : I → W × W) (F : Finset I),
          meets k g F → (∀ x, cut g F {x} = r) → fits a b g F)
        (_ : meets k q D), fits a b q D := by
  intro gap cut meets fits
  have via_regular {V E : Type} {k : ℕ} {D : Finset E} {q : E → V × V} [Fintype V] [Fintype E] (hk : 4 ≤ k) (a b r : ℕ)
      (hv : ∀ x : V, ∃ u, u ≠ x) (hr : k ≤ r) (hr' : r ≤ k+1) (ro : r % 2 = 1)
      (base : ∀ (W I : Type) [Fintype W] [Fintype I] (g : I → W × W) (F : Finset I),
        meets k g F → (∀ x, cut g F {x} = r) → fits a b g F)
      (hc : meets k q D) : fits a b q D := by
    let U := {v : V // cut q D {v} % 2 = 0}
    let L : V → V ⊕ U := Sum.inl
    let R : U → V ⊕ U := Sum.inr
    let π : V ⊕ U → V := Sum.elim id Subtype.val
    let p : E ⊕ U × Fin r → (V ⊕ U) × (V ⊕ U) := Sum.elim
      (fun i => (L (q i).1,L (q i).2)) (fun j => (L j.1.val,R j.1))
    let T : Finset (U × Fin r) := univ ×ˢ univ
    let F := D.disjSum T
    have decomp (S : Set (V ⊕ U)) :
        cut p F S = cut q D (L ⁻¹' S) + ∑ u : U, r * gap S (L u.val,R u) := by
      unfold cut
      rw [sum_disjSum, sum_product]
      simp only [p, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      simp [gap]
    have conn : meets k p F := by
      intro S hs ht
      rw [decomp]
      by_cases h : ∀ u : U, L u.val ∈ S ↔ R u ∈ S
      · have same (w : V ⊕ U) : L (π w) ∈ S ↔ w ∈ S := by
          cases w with
          | inl => exact Iff.rfl
          | inr u => exact h u
        obtain ⟨x,hx⟩ := hs
        obtain ⟨y,hy⟩ := ht
        exact le_add_right (hc _ ⟨π x,(same x).mpr hx⟩ ⟨π y,fun g => hy ((same y).mp g)⟩)
      obtain ⟨u,hu⟩ := not_forall.mp h
      have one := single_le_sum (s := univ) (f := fun v : U => r * gap S (L v.val,R v))
        (fun _ _ => Nat.zero_le _) (mem_univ u)
      have eq : gap S (L u.val,R u) = 1 := if_neg hu
      rw [eq,mul_one] at one
      omega
    have odd (w : V ⊕ U) : cut p F {w} % 2 = 1 := by
      rw [decomp]
      cases w with
      | inl v =>
        have hpre : L ⁻¹' ({Sum.inl v} : Set (V ⊕ U)) = {v} := by ext; simp [L]
        rw [hpre]
        by_cases h : cut q D {v} % 2 = 0
        · let t : U := ⟨v,h⟩
          have eq (u : U) : gap {Sum.inl v} (L u.val,R u) = if u = t then 1 else 0 := by
            have he : u.val = v ↔ u = t := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
            simp [L,R,gap,he]
          simp only [eq,← mul_sum]
          rw [sum_ite_eq' univ t (fun _ => (1:ℕ)), if_pos (mem_univ _),mul_one]
          omega
        · have eq (u : U) : gap {Sum.inl v} (L u.val,R u) = 0 := by
            have hn : u.val ≠ v := by intro e; exact h (e ▸ u.property)
            simp [L,R,gap,hn]
          simp only [eq,mul_zero,sum_const_zero,add_zero]
          omega
      | inr t =>
        have eq (u : U) : gap {Sum.inr t} (L u.val,R u) = if u = t then 1 else 0 := by
          simp [gap,L,R]
        have hz : cut q D (L ⁻¹' {Sum.inr t}) = 0 := by simp [cut,gap,L]
        simp only [eq,hz,zero_add,← mul_sum]
        rw [sum_ite_eq' univ t (fun _ => (1:ℕ)), if_pos (mem_univ _),mul_one,ro]
    have diff (w : V ⊕ U) : ∃ z, z ≠ w := by
      obtain ⟨u,hu⟩ := hv (π w)
      exact ⟨L u,fun h => hu (congrArg π h)⟩
    have co := regular hk a b r diff hr hr' ro (base _ _) conn odd
    exact pull_sum π (fun v => ⟨L v,rfl⟩) (fun i _ => rfl) (fun j _ => rfl) co
  exact @via_regular

-- Replace each degree-r vertex by a clique with one external edge per vertex.
set_option maxHeartbeats 2400000 in
lemma simple_case :
    let gap {V : Type} (S : Set V) (p : V × V) : ℕ :=
      if p.1 ∈ S ↔ p.2 ∈ S then 0 else 1
    let cut {V E : Type} (q : E → V × V) (D : Finset E) (S : Set V) : ℕ :=
      ∑ i ∈ D, gap S (q i)
    let meets {V E : Type} (k : ℕ) (q : E → V × V) (D : Finset E) : Prop :=
      ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ cut q D S
    let fits {V E : Type} (a b : ℕ) (q : E → V × V) (D : Finset E) : Prop :=
      ∃ R ⊆ D, meets a q R ∧ meets b q (D \ R)
    let incident {V : Type} (p : V × V) (x y : V) : Prop :=
      p = (x,y) ∨ p = (y,x)
    ∀ {V E : Type} {k : ℕ} {D : Finset E} {q : E → V × V} [Fintype V] [Fintype E] (_ : 4 ≤ k) (a b r : ℕ)
        (_ : k ≤ r) (_ : r ≤ k+1)
        (_ : ∀ (W I : Type) [Fintype W] [Fintype I] (g : I → W × W) (F : Finset I),
          (∀ i ∈ F, (g i).1 ≠ (g i).2) →
          (∀ i ∈ F, ∀ j ∈ F, incident (g j) (g i).1 (g i).2 → j = i) →
          meets k g F → (∀ x, cut g F {x} = r) → fits a b g F)
        (_ : meets k q D) (_ : ∀ v, cut q D {v} = r)
        (_ : ∀ i ∈ D, (q i).1 ≠ (q i).2), fits a b q D := by
  intro gap cut meets fits incident
  have card_cut {V E : Type} (q : E → V × V) (D : Finset E) (S : Set V) :
      (D.filter fun i => gap S (q i) = 1).card = cut q D S := card_cut q D S

  have clique_formula {r : ℕ} (S : Set (Fin r)) :
      cut id ((univ : Finset (Fin r × Fin r)).filter fun p => p.1 < p.2) S =
        S.toFinset.card * Sᶜ.toFinset.card := by
    let f := fun i j : Fin r => if i ∈ S ∧ j ∉ S then 1 else 0
    let g := fun i j : Fin r => if i < j then gap S (i,j) else 0
    have symm (i j : Fin r) : g i j + g j i = f i j + f j i := by
      simp only [g,f,gap]
      grind
    have h : (∑ i, ∑ j, g i j) + (∑ i, ∑ j, g j i) =
        (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f j i) := by
      simp only [← sum_add_distrib,symm]
    rw [sum_comm (f := fun i j => g j i),sum_comm (f := fun i j => f j i)] at h
    have eq : (∑ i, ∑ j, g i j) = ∑ i, ∑ j, f i j := by omega
    unfold cut
    rw [sum_filter,Fintype.sum_prod_type]
    change (∑ i, ∑ j, g i j) = _
    rw [eq]
    have feq (i j : Fin r) : f i j = if i ∈ S.toFinset then
        (if j ∈ Sᶜ.toFinset then 1 else 0) else 0 := by simp [f,ite_and]
    have one (i : Fin r) : (∑ j, f i j) = if i ∈ S.toFinset then Sᶜ.toFinset.card else 0 := by
      by_cases h : i ∈ S.toFinset
      · simp only [feq,if_pos h,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one]
      simp only [feq,if_neg h,sum_const_zero]
    simp only [one,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]

  have clique_min {r : ℕ} (S : Set (Fin r)) (hs : S.Nonempty) (ht : Sᶜ.Nonempty) :
      r ≤ S.toFinset.card * Sᶜ.toFinset.card + 1 := by
    obtain ⟨i,hi⟩ := hs
    obtain ⟨j,hj⟩ := ht
    have h₁ := card_pos.mpr (show S.toFinset.Nonempty from ⟨i,by simpa⟩)
    have h₂ := card_pos.mpr (show Sᶜ.toFinset.Nonempty from ⟨j,by simpa⟩)
    have sum : S.toFinset.card + Sᶜ.toFinset.card = r := by
      simpa using card_add_card_compl S.toFinset
    nlinarith

  -- If only one clique is split, its internal contribution can be
  -- r-1. In that case at least one external edge must also cross.
  have clique_external {V E : Type} {k r : ℕ} {D : Finset E} {q : E → V × V} [Fintype V] (hc : meets k q D) (hr : r ≤ k+1) (hk : 4 ≤ k)
      (reg : ∀ v, cut q D {v} = r)
      (p : E → (V × Fin r) × (V × Fin r))
      (proj : ∀ i ∈ D, q i = ((p i).1.1,(p i).2.1))
      (diff : ∀ i ∈ D, (p i).1.1 ≠ (p i).2.1)
      (one : ∀ w, cut p D {w} = 1)
      (S : Set (V × Fin r)) (v : V) (s : Fin r) (hs : (v,s) ∈ S)
      (t : Fin r) (ht : (v,t) ∉ S)
      (hom : ∀ u, u ≠ v → ∀ i j, (u,i) ∈ S → (u,j) ∈ S) :
      1 ≤ cut p D S := by
    clear clique_formula clique_min
    by_contra! h
    have fixed (e : E) (he : e ∈ D) : (p e).1 ∈ S ↔ (p e).2 ∈ S := by
      have hle : gap S (p e) ≤ cut p D S :=
        single_le_sum (f := fun i => gap S (p i)) (fun _ _ => Nat.zero_le _) he
      by_contra hn
      have hx : gap S (p e) = 1 := if_neg hn
      omega
    have neighbor (i : Fin r) : ∃ u, u ≠ v ∧ ((u,s) ∈ S ↔ (v,i) ∈ S) := by
      have eq := one (v,i)
      rw [← card_cut] at eq
      obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < (D.filter fun e => gap {(v,i)} (p e) = 1).card)
      obtain ⟨hd,hg⟩ := mem_filter.mp he
      have hf := fixed e hd
      have hn := diff e hd
      simp only [gap,Set.mem_singleton_iff] at hg
      have inc : (p e).1 = (v,i) ∨ (p e).2 = (v,i) := by grind
      rcases inc with h₁|h₂
      · rw [h₁] at hf hn
        exact ⟨(p e).2.1,Ne.symm hn, ⟨fun h => hf.mpr (hom _ hn.symm s _ h),
          fun h => hom _ hn.symm _ s (hf.mp h)⟩⟩
      · rw [h₂] at hf hn
        exact ⟨(p e).1.1,hn, ⟨fun h => hf.mp (hom _ hn s _ h),
          fun h => hom _ hn _ s (hf.mpr h)⟩⟩
    let A : Set V := {u | u ≠ v ∧ (u,s) ∈ S}
    let B : Set V := {u | u ≠ v ∧ (u,s) ∉ S}
    obtain ⟨u,hu,us⟩ := neighbor s
    obtain ⟨w,hw,wt⟩ := neighbor t
    have ha := hc A ⟨u,hu,us.mpr hs⟩ ⟨v,fun h => h.1 rfl⟩
    have hb := hc B ⟨w,hw,fun h => ht (wt.mp h)⟩ ⟨v,fun h => h.1 rfl⟩
    have point (e : E) (he : e ∈ D) :
        gap A (q e) + gap B (q e) ≤ gap {v} (q e) := by
      have same (w : V × Fin r) (h : w.1 ≠ v) : (w.1,s) ∈ S ↔ w ∈ S :=
        ⟨hom _ h s w.2,hom _ h w.2 s⟩
      have hl := same (p e).1
      have hr' := same (p e).2
      have hf := fixed e he
      rw [proj e he]
      simp only [gap,A,B,Set.mem_ofPred_eq,Set.mem_singleton_iff]
      grind
    have le : cut q D A + cut q D B ≤ cut q D {v} := by
      simpa only [cut,sum_add_distrib] using sum_le_sum point
    rw [reg] at le
    omega

  have clique_connected {V E : Type} {k r : ℕ} {D : Finset E} {q : E → V × V} [Fintype V] {I : Type} {g : I → (V × Fin r) × (V × Fin r)}
      {F : Finset I} (hc : meets k q D) (hr : r ≤ k+1) (lo : k ≤ r) (hk : 4 ≤ k)
      (reg : ∀ v, cut q D {v} = r)
      (p : E → (V × Fin r) × (V × Fin r))
      (proj : ∀ i ∈ D, q i = ((p i).1.1,(p i).2.1))
      (diff : ∀ i ∈ D, (p i).1.1 ≠ (p i).2.1)
      (one : ∀ w, cut p D {w} = 1)
      (formula : ∀ S, cut g F S = cut p D S + ∑ v : V,
        let L : Set (Fin r) := {i | (v,i) ∈ S}
        L.toFinset.card * Lᶜ.toFinset.card) : meets k g F := by
    intro S hs ht
    let L (v : V) : Set (Fin r) := {i | (v,i) ∈ S}
    let c (v : V) := (L v).toFinset.card * (L v)ᶜ.toFinset.card
    rw [formula]
    change k ≤ cut p D S + ∑ v, c v
    by_cases h : ∃ v, (L v).Nonempty ∧ (L v)ᶜ.Nonempty
    · obtain ⟨v,hin,hout⟩ := h
      have large : r ≤ c v + 1 := clique_min _ hin hout
      have le := single_le_sum (s := univ) (f := c) (fun _ _ => Nat.zero_le _) (mem_univ v)
      by_contra! small
      have hom (u) (hu : u ≠ v) (i j : Fin r) (hi : (u,i) ∈ S) : (u,j) ∈ S := by
        by_contra hj
        have other : r ≤ c u + 1 := clique_min (L u) ⟨i,hi⟩ ⟨j,hj⟩
        have two : c u + c v ≤ ∑ w, c w := by
          have h : ({u,v} : Finset V) ⊆ univ := subset_univ _
          simpa [hu] using sum_le_sum_of_subset (f := c) h
        omega
      obtain ⟨s,hs⟩ := hin
      obtain ⟨t,ht⟩ := hout
      have := clique_external hc hr hk reg p proj diff one S v s hs t ht hom
      omega
    · let A := {v | (L v).Nonempty}
      have same (w : V × Fin r) : w ∈ S ↔ w.1 ∈ A := by
        exact ⟨fun hw => ⟨w.2,hw⟩,fun hw => by
          by_contra hn
          exact h ⟨w.1,hw,w.2,hn⟩⟩
      obtain ⟨u,hu⟩ := hs
      obtain ⟨w,hw⟩ := ht
      have hA := hc A ⟨u.1,(same u).mp hu⟩ ⟨w.1,fun h => hw ((same w).mpr h)⟩
      have eq : cut p D S = cut q D A := by
        apply sum_congr rfl
        intro i hi
        rw [proj i hi]
        simp only [gap,same]
      rw [eq]
      exact le_add_right hA

  -- Number the incidences at v by Fin r. Each vertex of the new
  -- clique has one external edge and r-1 internal neighbors.
  have make_ports {V E : Type} (q : E → V × V) (D : Finset E) (r : ℕ) (hr : 0 < r)
      (reg : ∀ v, cut q D {v} = r) (nl : ∀ i ∈ D, (q i).1 ≠ (q i).2) :
      ∃ p : E → (V × Fin r) × (V × Fin r),
        (∀ i ∈ D, q i = ((p i).1.1,(p i).2.1)) ∧
        (∀ i ∈ D, (p i).1.1 ≠ (p i).2.1) ∧
        (∀ w, cut p D {w} = 1) := by
    let P (v : V) := D.filter fun i => gap {v} (q i) = 1
    let f (v : V) : ↥(P v) ≃ Fin r := Fintype.equivFinOfCardEq
      ((Fintype.card_coe _).trans ((card_cut q D {v}).trans (reg v)))
    let lab (v : V) (i : E) := if h : i ∈ P v then f v ⟨i,h⟩ else ⟨0,hr⟩
    let p := fun i => (((q i).1,lab (q i).1 i), ((q i).2,lab (q i).2 i))
    refine ⟨p,fun i _ => rfl,nl,?_⟩
    rintro ⟨v,t⟩
    have hit (i : E) (hi : i ∈ D) :
        gap {(v,t)} (p i) = 1 ↔ i ∈ P v ∧ lab v i = t := by
      have hn := nl i hi
      by_cases ha : (q i).1 = v
      · have hb : (q i).2 ≠ v := fun he => hn (ha.trans he.symm)
        simp [p,P,gap,ha,hb,hi]
      by_cases hb : (q i).2 = v
      · simp [p,P,gap,ha,hb,hi]
      simp [p,P,gap,ha,hb]
    rw [← card_cut]
    let u := (f v).symm t
    have eq : (D.filter fun i => gap {(v,t)} (p i) = 1) = {u.val} := by
      ext i
      rw [mem_filter,mem_singleton]
      constructor
      · rintro ⟨hi,hg⟩
        obtain ⟨hip,hli⟩ := (hit i hi).mp hg
        rw [show lab v i = f v ⟨i,hip⟩ from dif_pos hip] at hli
        exact congrArg Subtype.val ((f v).injective (hli.trans ((f v).apply_symm_apply t).symm))
      · rintro rfl
        have hi := (mem_filter.mp u.property).1
        exact ⟨hi,(hit _ hi).mpr ⟨u.property,by simp [lab,u,u.property]⟩⟩
    rw [eq,card_singleton]

  have ports_unique {V E : Type} {D : Finset E} {p : E → V × V} (one : ∀ w, cut p D {w} = 1)
      (nl : ∀ i ∈ D, (p i).1 ≠ (p i).2) {i j : E}
      (hi : i ∈ D) (hj : j ∈ D) (he : incident (p j) (p i).1 (p i).2) : j = i := by
    have eq := one (p i).1
    rw [← card_cut] at eq
    have single : gap {(p i).1} (p i) = 1 := by simp [gap,(nl i hi).symm]
    exact card_le_one.mp eq.le _ (mem_filter.mpr ⟨hj,by
      rcases he with h|h <;> simp [h,gap,(nl i hi).symm]⟩)
      _ (mem_filter.mpr ⟨hi,single⟩)

  have simple_case {V E : Type} {k : ℕ} {D : Finset E} {q : E → V × V} [Fintype V] [Fintype E] (hk : 4 ≤ k) (a b r : ℕ)
      (hr : k ≤ r) (hr' : r ≤ k+1)
      (base : ∀ (W I : Type) [Fintype W] [Fintype I] (g : I → W × W) (F : Finset I),
        (∀ i ∈ F, (g i).1 ≠ (g i).2) →
        (∀ i ∈ F, ∀ j ∈ F, incident (g j) (g i).1 (g i).2 → j = i) →
        meets k g F → (∀ x, cut g F {x} = r) → fits a b g F)
      (hc : meets k q D) (reg : ∀ v, cut q D {v} = r)
      (nl : ∀ i ∈ D, (q i).1 ≠ (q i).2) : fits a b q D := by
    clear clique_min clique_external
    obtain ⟨p,proj,diff,one⟩ := make_ports q D r (by omega) reg nl
    let J := (univ : Finset (Fin r × Fin r)).filter fun h => h.1 < h.2
    let T := (univ : Finset V) ×ˢ J
    let F := D.disjSum T
    let g : E ⊕ V × Fin r × Fin r → (V × Fin r) × (V × Fin r) :=
      Sum.elim p (fun t => ((t.1,t.2.1),(t.1,t.2.2)))
    have gt (t : V × Fin r × Fin r) (ht : t ∈ T) : t.2.1 < t.2.2 :=
      (mem_filter.mp (mem_product.mp ht).2).2
    have nd (i : E) (hi : i ∈ D) : (p i).1 ≠ (p i).2 :=
      fun h => diff i hi (congrArg Prod.fst h)
    have simple₁ : ∀ i ∈ F, (g i).1 ≠ (g i).2 := by
      rintro (i|t) hi
      · exact nd i (inl_mem_disjSum.mp hi)
      · exact fun h => (gt t (inr_mem_disjSum.mp hi)).ne (congrArg Prod.snd h)
    have simple₂ : ∀ i ∈ F, ∀ j ∈ F, incident (g j) (g i).1 (g i).2 → j = i := by
      rintro (i|t) hi (j|u) hj h
      · exact congrArg Sum.inl (ports_unique one nd (inl_mem_disjSum.mp hi) (inl_mem_disjSum.mp hj) h)
      · have ne := diff i (inl_mem_disjSum.mp hi)
        simp only [g,incident,Sum.elim_inl,Sum.elim_inr,Prod.mk.injEq] at h
        grind
      · have ne := diff j (inl_mem_disjSum.mp hj)
        simp only [g,incident,Sum.elim_inl,Sum.elim_inr] at h
        grind
      · have ht := gt t (inr_mem_disjSum.mp hi)
        have hu := gt u (inr_mem_disjSum.mp hj)
        simp only [g,incident,Sum.elim_inr,Prod.mk.injEq] at h
        grind
    let L := fun (S : Set (V × Fin r)) (v : V) => {i | (v,i) ∈ S}
    have formula (S : Set (V × Fin r)) :
        cut g F S = cut p D S + ∑ v, (L S v).toFinset.card * (L S v)ᶜ.toFinset.card := by
      unfold cut
      rw [sum_disjSum,sum_product]
      apply congrArg (fun t => (∑ i ∈ D, gap S (p i)) + t)
      apply sum_congr rfl
      intro v _
      rw [← clique_formula]
      apply sum_congr rfl
      intro t _
      simp only [id,g,Sum.elim_inr,gap,L,Set.mem_ofPred_eq]
    have conn := clique_connected hc hr' hr hk reg p proj diff one formula
    have degree : ∀ w, cut g F {w} = r := by
      rintro ⟨v,i⟩
      rw [formula,one,sum_eq_single_of_mem v (mem_univ _)]
      · have eq : L {(v,i)} v = {i} := by ext; simp [L]
        simp [eq,Set.toFinset_compl,card_compl]
        omega
      · intro u _ hu
        have eq : L {(v,i)} u = ∅ := by ext; simp [L,hu]
        simp [eq]
    have col := base _ _ g F simple₁ simple₂ conn degree
    exact pull_sum Prod.fst (fun v => ⟨(v,⟨0,by omega⟩),rfl⟩) proj (fun t _ => rfl) col
  exact @simple_case

-- Minimize the number of bad cuts, then minimize the size of the first color.
set_option maxHeartbeats 2400000 in
lemma step_up :
    let gap {V : Type} (S : Set V) (p : V × V) : ℕ :=
      if p.1 ∈ S ↔ p.2 ∈ S then 0 else 1
    let cut {V E : Type} (q : E → V × V) (D : Finset E) (S : Set V) : ℕ :=
      ∑ i ∈ D, gap S (q i)
    let meets {V E : Type} (k : ℕ) (q : E → V × V) (D : Finset E) : Prop :=
      ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ cut q D S
    let fits {V E : Type} (a b : ℕ) (q : E → V × V) (D : Finset E) : Prop :=
      ∃ R ⊆ D, meets a q R ∧ meets b q (D \ R)
    let faults {V E : Type} [Fintype V] (l : ℕ) (q : E → V × V) (B : Finset E) :=
      univ.filter fun S : Set V => S.Nonempty ∧ Sᶜ.Nonempty ∧ cut q B S ≤ l
    let improve {V E : Type} [Fintype V] (a l : ℕ) (q : E → V × V) (D : Finset E) : Prop :=
      ∀ R ⊆ D, meets a q R → meets l q (D \ R) →
        (∀ e ∈ R, ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧ gap S (q e) = 1 ∧ cut q R S = a) →
        (faults l q (D \ R)).Nonempty →
        ∃ T ⊆ D, meets a q T ∧ meets l q (D \ T) ∧
          (faults l q (D \ T)).card < (faults l q (D \ R)).card
    ∀ {V E : Type} {a b : ℕ} {D : Finset E} {q : E → V × V} [Fintype V] [Fintype E] (_ : fits a b q D) (_ : improve a b q D), fits a (b+1) q D := by
  intro gap cut meets fits faults improve
  have cut_mono {V E : Type} {D : Finset E} {q : E → V × V} {S : Set V} {R : Finset E} (h : R ⊆ D) : cut q R S ≤ cut q D S :=
    sum_le_sum_of_subset h

  -- A redundant red edge could be returned to blue without increasing
  -- the number of bad cuts. The tie breaker rules this out.
  have step_up {V E : Type} {a b : ℕ} {D : Finset E} {q : E → V × V} [Fintype V] [Fintype E] (weak : fits a b q D) (step : improve a b q D) :
      fits a (b+1) q D := by
    let pool := D.powerset.filter fun R => meets a q R ∧ meets b q (D \ R)
    let cost := fun R => (faults b q (D \ R)).card
    obtain ⟨X,hX,h₁,h₂⟩ := weak
    obtain ⟨M,hM,least⟩ := exists_min_image pool cost
      ⟨X,mem_filter.mpr ⟨mem_powerset.mpr hX,h₁,h₂⟩⟩
    obtain ⟨R,hR,minimal⟩ := exists_min_image (pool.filter fun T => cost T ≤ cost M) Finset.card
      ⟨M,mem_filter.mpr ⟨hM,le_rfl⟩⟩
    obtain ⟨hp,cheap⟩ := mem_filter.mp hR
    obtain ⟨hr,red,blue⟩ := mem_filter.mp hp
    have sub := mem_powerset.mp hr
    have locked (e : E) (he : e ∈ R) :
        ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧ gap S (q e) = 1 ∧ cut q R S = a := by
      have grows : D \ R ⊆ D \ R.erase e := sdiff_subset_sdiff (Subset.refl D) (erase_subset _ _)
      have bad : ¬ meets a q (R.erase e) := by
        intro ok
        apply (card_erase_lt_of_mem he).not_ge
        apply minimal
        have good : meets b q (D \ R.erase e) :=
          fun S hs ht => (blue S hs ht).trans (cut_mono grows)
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset e R).trans sub),
          ok,good⟩,le_trans (card_le_card ?_) cheap⟩
        intro S hS
        obtain ⟨hu,hs,ht,hl⟩ := mem_filter.mp hS
        exact mem_filter.mpr ⟨hu,hs,ht,(cut_mono grows).trans hl⟩
      unfold meets at bad
      push Not at bad
      obtain ⟨S,hs,ht,hl⟩ := bad
      have low := red S hs ht
      have eq : cut q (R.erase e) S + gap S (q e) = cut q R S :=
        sum_erase_add _ (fun i => gap S (q i)) he
      have bound : gap S (q e) ≤ 1 := by unfold gap; split <;> decide
      exact ⟨S,hs,ht,by omega,by omega⟩
    refine ⟨R,sub,red,?_⟩
    intro S hs ht
    by_contra! fail
    obtain ⟨T,hT,good,ok,less⟩ := step R sub red blue locked
      ⟨S,mem_filter.mpr ⟨mem_univ _,hs,ht,by omega⟩⟩
    exact (not_lt_of_ge (cheap.trans (least T
      (mem_filter.mpr ⟨mem_powerset.mpr hT,good,ok⟩)))) less
  exact @step_up

-- Splitting parallel edges may leave loops, which contribute to no cut.
set_option maxHeartbeats 2400000 in
lemma remove_loops :
    let gap {V : Type} (S : Set V) (p : V × V) : ℕ :=
      if p.1 ∈ S ↔ p.2 ∈ S then 0 else 1
    let cut {V E : Type} (q : E → V × V) (D : Finset E) (S : Set V) : ℕ :=
      ∑ i ∈ D, gap S (q i)
    let meets {V E : Type} (k : ℕ) (q : E → V × V) (D : Finset E) : Prop :=
      ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ cut q D S
    let fits {V E : Type} (a b : ℕ) (q : E → V × V) (D : Finset E) : Prop :=
      ∃ R ⊆ D, meets a q R ∧ meets b q (D \ R)
    let incident {V : Type} (p : V × V) (x y : V) : Prop :=
      p = (x,y) ∨ p = (y,x)
    ∀ {V E : Type} {k : ℕ} {D : Finset E} {q : E → V × V} [Fintype V] [Fintype E] (_ : 4 ≤ k) (a b r : ℕ)
        (_ : k ≤ r) (_ : r ≤ k+1)
        (_ : ∀ (W I : Type) [Fintype W] [Fintype I] (g : I → W × W) (F : Finset I),
          (∀ i ∈ F, (g i).1 ≠ (g i).2) →
          (∀ i ∈ F, ∀ j ∈ F, incident (g j) (g i).1 (g i).2 → j = i) →
          meets k g F → (∀ x, cut g F {x} = r) → fits a b g F)
        (_ : meets k q D) (_ : ∀ v, cut q D {v} = r), fits a b q D := by
  intro gap cut meets fits incident
  have remove_loops {V E : Type} {k : ℕ} {D : Finset E} {q : E → V × V} [Fintype V] [Fintype E] (hk : 4 ≤ k) (a b r : ℕ)
      (hr : k ≤ r) (hr' : r ≤ k+1)
      (base : ∀ (W I : Type) [Fintype W] [Fintype I] (g : I → W × W) (F : Finset I),
        (∀ i ∈ F, (g i).1 ≠ (g i).2) →
        (∀ i ∈ F, ∀ j ∈ F, incident (g j) (g i).1 (g i).2 → j = i) →
        meets k g F → (∀ x, cut g F {x} = r) → fits a b g F)
      (hc : meets k q D) (reg : ∀ v, cut q D {v} = r) : fits a b q D := by
    let T := D.filter fun i => (q i).1 ≠ (q i).2
    have sub : T ⊆ D := filter_subset _ _
    have eq (S : Set V) : cut q T S = cut q D S := by
      apply sum_subset sub
      intro i hi hn
      have h : (q i).1 = (q i).2 := by
        by_contra ne
        exact hn (mem_filter.mpr ⟨hi,ne⟩)
      simp [gap,h]
    have hc' : meets k q T := fun S hs ht => (eq S).symm ▸ hc S hs ht
    obtain ⟨R,hr,red,blue⟩ := simple_case hk a b r hr hr' base hc'
      (fun v => (eq {v}).trans (reg v)) (fun i hi => (mem_filter.mp hi).2)
    exact ⟨R,hr.trans sub,red,fun S hs ht =>
      (blue S hs ht).trans (sum_le_sum_of_subset (sdiff_subset_sdiff sub (Subset.refl R)))⟩
  exact @remove_loops

-- Induct on the sum of the requested connectivities, exchanging colors at equality.
set_option maxHeartbeats 2400000 in
lemma assemble :
    let gap {V : Type} (S : Set V) (p : V × V) : ℕ :=
      if p.1 ∈ S ↔ p.2 ∈ S then 0 else 1
    let cut {V E : Type} (q : E → V × V) (D : Finset E) (S : Set V) : ℕ :=
      ∑ i ∈ D, gap S (q i)
    let meets {V E : Type} (k : ℕ) (q : E → V × V) (D : Finset E) : Prop :=
      ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ cut q D S
    let fits {V E : Type} (a b : ℕ) (q : E → V × V) (D : Finset E) : Prop :=
      ∃ R ⊆ D, meets a q R ∧ meets b q (D \ R)
    let incident {V : Type} (p : V × V) (x y : V) : Prop :=
      p = (x,y) ∨ p = (y,x)
    let faults {V E : Type} [Fintype V] (l : ℕ) (q : E → V × V) (B : Finset E) :=
      univ.filter fun S : Set V => S.Nonempty ∧ Sᶜ.Nonempty ∧ cut q B S ≤ l
    let improve {V E : Type} [Fintype V] (a l : ℕ) (q : E → V × V) (D : Finset E) : Prop :=
      ∀ R ⊆ D, meets a q R → meets l q (D \ R) →
        (∀ e ∈ R, ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧ gap S (q e) = 1 ∧ cut q R S = a) →
        (faults l q (D \ R)).Nonempty →
        ∃ T ⊆ D, meets a q T ∧ meets l q (D \ T) ∧
          (faults l q (D \ T)).card < (faults l q (D \ R)).card
    ∀
        (_ : ∀ l : ℕ, l ≤ 1 → ∀ (V E : Type) [Fintype V] [Fintype E] (q : E → V × V) (D : Finset E),
        (∀ i ∈ D, (q i).1 ≠ (q i).2) →
        (∀ i ∈ D, ∀ j ∈ D, incident (q j) (q i).1 (q i).2 → j = i) →
        meets 6 q D → (∀ u, cut q D {u} = 7) → improve 2 l q D)
        (_ : ∀ a b : ℕ, 2 ≤ a → a ≤ b → 3 ≤ b → ∀ (V E : Type) [Fintype V] [Fintype E] (q : E → V × V) (D : Finset E),
        (∀ i ∈ D, (q i).1 ≠ (q i).2) →
        (∀ i ∈ D, ∀ j ∈ D, incident (q j) (q i).1 (q i).2 → j = i) →
        meets (a+b+2) q D → (∀ u, cut q D {u} = 2*((a+b+2)/2)+1) → improve a (b-1) q D), ∀ n a b : ℕ, a+b = n → 2 ≤ a → a ≤ b →
        ∀ (V E : Type) [Fintype V] [Fintype E] (q : E → V × V) (D : Finset E),
          (∀ x : V, ∃ u, u ≠ x) → meets (a+b+2) q D → fits a b q D := by
  intro gap cut meets fits incident faults improve
  have swap_colors {V E : Type} {a b : ℕ} {D : Finset E} {q : E → V × V} (h : fits a b q D) : fits b a q D := by
    obtain ⟨R,sub,red,blue⟩ := h
    refine ⟨D \ R,sdiff_subset,blue,?_⟩
    rw [show D \ (D \ R) = R by
      ext i
      by_cases hi : i ∈ R
      · simp [sub hi,hi]
      simp [hi]]
    exact red

  have set_nontrivial {V E : Type} {r : ℕ} {D : Finset E} {q : E → V × V} (reg : ∀ x, cut q D {x} = r) (hr : 0 < r) :
      ∀ x : V, ∃ y, y ≠ x := by
    intro x
    by_contra! hx
    have hz : cut q D {x} = 0 := by
      apply sum_eq_zero
      intro i _
      simp [gap,hx (q i).1,hx (q i).2]
    rw [reg] at hz
    omega

  have assemble
      (small : ∀ l : ℕ, l ≤ 1 → ∀ (V E : Type) [Fintype V] [Fintype E] (q : E → V × V) (D : Finset E),
      (∀ i ∈ D, (q i).1 ≠ (q i).2) →
      (∀ i ∈ D, ∀ j ∈ D, incident (q j) (q i).1 (q i).2 → j = i) →
      meets 6 q D → (∀ u, cut q D {u} = 7) → improve 2 l q D)
      (large : ∀ a b : ℕ, 2 ≤ a → a ≤ b → 3 ≤ b → ∀ (V E : Type) [Fintype V] [Fintype E] (q : E → V × V) (D : Finset E),
      (∀ i ∈ D, (q i).1 ≠ (q i).2) →
      (∀ i ∈ D, ∀ j ∈ D, incident (q j) (q i).1 (q i).2 → j = i) →
      meets (a+b+2) q D → (∀ u, cut q D {u} = 2*((a+b+2)/2)+1) → improve a (b-1) q D) :
      ∀ n a b : ℕ, a+b = n → 2 ≤ a → a ≤ b →
      ∀ (V E : Type) [Fintype V] [Fintype E] (q : E → V × V) (D : Finset E),
        (∀ x : V, ∃ u, u ≠ x) → meets (a+b+2) q D → fits a b q D := by
    intro n
    induction n with
    | zero => intro a b e h; omega
    | succ n ih =>
      intro a b e ha hab V E _ _ q D hv hc
      let r := 2*((a+b+2)/2)+1
      have h₀ : 4 ≤ a+b+2 := by omega
      have h₁ : a+b+2 ≤ r := by omega
      have h₂ : r ≤ a+b+2+1 := by omega
      refine via_regular h₀ a b r hv h₁ h₂ (by omega) ?_ hc
      intro W I _ _ g F h reg
      refine remove_loops h₀ a b r h₁ h₂ ?_ h reg
      intro X J _ _ p T nl sim con deg
      have diff := set_nontrivial deg (by omega)
      by_cases hb : 3 ≤ b
      · have weak : fits a (b-1) p T := by
          by_cases lt : a < b
          · apply ih a (b-1) (by omega) ha (by omega) X J p T diff
            intro S hs ht
            exact le_trans (by omega) (con S hs ht)
          · apply swap_colors
            apply ih (b-1) a (by omega) (by omega) (by omega) X J p T diff
            intro S hs ht
            exact le_trans (by omega) (con S hs ht)
        have ready := step_up weak (large a b ha hab hb X J p T nl sim con deg)
        rwa [show b-1+1=b by omega] at ready
      · have ea : a = 2 := by omega
        have eb : b = 2 := by omega
        subst a
        subst b
        have init : fits 2 0 p T := by
          refine ⟨T,Subset.rfl,?_,fun S _ _ => Nat.zero_le _⟩
          exact fun S hs ht => le_trans (by decide) (con S hs ht)
        have first := step_up init (small 0 (by decide) X J p T nl sim con deg)
        exact step_up first (small 1 le_rfl X J p T nl sim con deg)
  exact @assemble

open OMA.S_opg_partitioning_edge_connectivity

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_opg_partitioning_edge_connectivity_R3.H2 := by
  intro small large
  let gap {V : Type} (S : Set V) (p : V × V) : ℕ :=
    if p.1 ∈ S ↔ p.2 ∈ S then 0 else 1
  let cut {V E : Type} (q : E → V × V) (D : Finset E) (S : Set V) : ℕ :=
    ∑ i ∈ D, gap S (q i)
  let meets {V E : Type} (k : ℕ) (q : E → V × V) (D : Finset E) : Prop :=
    ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ cut q D S

  have card_cut {V E : Type} (q : E → V × V) (D : Finset E) (S : Set V) :
      (D.filter fun i => gap S (q i) = 1).card = cut q D S := card_cut q D S

  have cut_of_connected {V E : Type} {k : ℕ} {q : E → V × V} {ends : E → Sym2 V} [Fintype E]
      (rep : ∀ i, ends i = s((q i).1,(q i).2))
      (conn : EdgeConn k ends Set.univ) : meets k q univ := by
    rintro S ⟨u,hu⟩ ⟨v,hv⟩
    rw [← card_cut]
    by_contra! h
    have path := conn _ h u v
    apply hv
    clear hv
    induction path with
    | refl => exact hu
    | @tail x y _ e ih =>
      obtain ⟨i,_,hf,he⟩ := e
      by_contra out
      apply hf
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [rep,Sym2.eq_iff] at he
      rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [gap,h₁,h₂,ih,out]

  have connected_of_cut {V E : Type} {k : ℕ} {D : Finset E} {q : E → V × V} {ends : E → Sym2 V} {A : Set E}
      (rep : ∀ i, ends i = s((q i).1,(q i).2))
      (sub : ∀ i ∈ D, i ∈ A) (h : meets k q D) : EdgeConn k ends A := by
    intro F hf u v
    let rel := fun x y => ∃ e ∈ A, e ∉ F ∧ ends e = s(x,y)
    let S := {z | Relation.ReflTransGen rel u z}
    by_contra hv
    have low := h S ⟨u,.refl⟩ ⟨v,hv⟩
    rw [← card_cut] at low
    obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card (hf.trans_le low)
    obtain ⟨hd,hg⟩ := mem_filter.mp hi
    have eq : (q i).1 ∈ S ↔ (q i).2 ∈ S :=
      ⟨fun r => Relation.ReflTransGen.tail r ⟨i,sub i hd,hn,rep i⟩,
       fun r => Relation.ReflTransGen.tail r
         ⟨i,sub i hd,hn,(rep i).trans (Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩))⟩⟩
    simp [gap,eq] at hg

  intro a b ha hab V E _ _ ends hv _ conn
  have represent (i : E) : ∃ p : V × V, ends i = s(p.1,p.2) := by
    induction ends i using Sym2.inductionOn with
    | _ u v => exact ⟨(u,v),rfl⟩
  choose q rep using represent
  have diff : ∀ x : V, ∃ y, y ≠ x := by
    intro x
    by_contra! he
    have sub : Subsingleton V := ⟨fun u v => (he u).trans (he v).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr sub
    omega
  obtain ⟨R,_,red,blue⟩ := assemble small large _ a b rfl ha hab V E q univ diff
    (cut_of_connected rep conn)
  exact ⟨↑R, connected_of_cut rep (fun _ hi => hi) red,
    connected_of_cut rep (fun _ hi => (mem_sdiff.mp hi).2) blue⟩

end OMA.R_opg_partitioning_edge_connectivity_R3_H2_R2
