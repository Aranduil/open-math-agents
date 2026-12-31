import OMAReductions.R_mse_23945_c2_R1_H2_R1
-- Credit: @Qwert-ly

namespace OMA.Poles

open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1

variable {V : Type}

private def OnSet (G H : SimpleGraph V) (f : V → V) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, H.Adj (f x) (f y) ↔ G.Adj x y

lemma OnSet.mono {G H : SimpleGraph V} {f : V → V} {S T : Set V}
    (h : OnSet G H f T) (s : S ⊆ T) : OnSet G H f S :=
  fun x hx y hy => h x (s hx) y (s hy)

lemma OnSet.iso {G H : SimpleGraph V} {e : V ≃ V} {S : Set V}
    (h : OnSet G H e S) : Nonempty (G.induce S ≃g H.induce (e '' S)) :=
  ⟨⟨Equiv.Set.image e S e.injective, fun {x y} => h x x.2 y y.2⟩⟩

lemma OnSet.inverse {G H : SimpleGraph V} {e : V ≃ V} {S : Set V}
    (h : OnSet G H e S) : OnSet H G e.symm (e '' S) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  simpa using (h x hx y hy).symm

lemma extendCard {G H : SimpleGraph V} {v w : V}
    (h : Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ w}))) :
    ∃ e : V ≃ V, e v = w ∧ OnSet G H e {u : V | u ≠ v} := by
  classical
  obtain ⟨i⟩ := h
  let f : V → V := fun x => if hx : x ≠ v then (i ⟨x,hx⟩).1 else w
  let g : V → V := fun x => if hx : x ≠ w then (i.symm ⟨x,hx⟩).1 else v
  have hf (x : V) (hx : x ≠ v) : f x = (i ⟨x,hx⟩).1 := dif_pos hx
  have hg (x : V) (hx : x ≠ w) : g x = (i.symm ⟨x,hx⟩).1 := dif_pos hx
  have fv : f v = w := dif_neg (by simp)
  have gw : g w = v := dif_neg (by simp)
  refine ⟨⟨f, g, ?_, ?_⟩, fv, ?_⟩
  · intro x
    by_cases hx : x = v
    · rw [hx, fv, gw]
    rw [hf x hx, hg _ (i ⟨x,hx⟩).2]
    simp
  · intro x
    by_cases hx : x = w
    · rw [hx, gw, fv]
    rw [hg x hx, hf _ (i.symm ⟨x,hx⟩).2]
    simp
  · intro x hx y hy
    change H.Adj (f x) (f y) ↔ G.Adj x y
    rw [hf x hx, hf y hy]
    exact i.map_rel_iff (a := ⟨x,hx⟩) (b := ⟨y,hy⟩)

private def Away (a b : V) : Set V := {x | x ≠ a ∧ x ≠ b}

lemma away_comm (a b : V) : Away a b = Away b a := by
  ext x
  exact and_comm

lemma away_image (e : V ≃ V) (a b : V) : e '' Away a b = Away (e a) (e b) := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp [Away, e.injective.eq_iff]

lemma away_count [Fintype V] {a b : V} (hab : a ≠ b) :
    (Away a b).ncard + 2 = Fintype.card V := by
  have h : (Away a b)ᶜ = {a,b} := by
    ext x
    simp [Away]
    tauto
  have n := Set.ncard_add_ncard_compl (Away a b)
  rw [h, Set.ncard_pair hab, Nat.card_eq_fintype_card] at n
  exact n

lemma conn_single (G : SimpleGraph V) (x : V) : (G.induce {x}).Connected := by
  have : Nonempty ({x} : Set V) := ⟨⟨x,rfl⟩⟩
  exact ⟨fun a b => by rw [Subsingleton.elim a b]⟩

lemma conn_nonempty {G : SimpleGraph V} {S : Set V} (h : (G.induce S).Connected) :
    S.Nonempty :=
  let x := h.nonempty.some
  ⟨x,x.2⟩

private structure Frame (V : Type) where
  g : SimpleGraph V
  a : V
  b : V

namespace Frame

private def out (A : Frame V) := Away A.a A.b

private def flip (A : Frame V) : Frame V := ⟨A.g, A.b, A.a⟩

lemma flip_out (A : Frame V) : A.flip.out = A.out := away_comm _ _

private structure Fits (A B : Frame V) (f : V → V) (S : Set V) : Prop where
  edges : OnSet A.g B.g f S
  left : ∀ x ∈ S, B.g.Adj B.a (f x) ↔ A.g.Adj A.a x
  right : ∀ x ∈ S, B.g.Adj B.b (f x) ↔ A.g.Adj A.b x

variable {A B C : Frame V} {S T U : Set V} {e : V ≃ V}

lemma Fits.mono {f : V → V} (h : A.Fits B f T) (s : S ⊆ T) : A.Fits B f S :=
  ⟨h.edges.mono s, fun x hx => h.left x (s hx), fun x hx => h.right x (s hx)⟩

lemma Fits.invert (h : A.Fits B e S) : B.Fits A e.symm (e '' S) := by
  refine ⟨h.edges.inverse, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    simpa using (h.left x hx).symm
  · rintro _ ⟨x,hx,rfl⟩
    simpa using (h.right x hx).symm

lemma Fits.reverse {f : V → V} (h : A.Fits B f S) : A.flip.Fits B.flip f S :=
  ⟨h.edges,h.right,h.left⟩

lemma Fits.trans {d : V ≃ V} (h : A.Fits B e S) (k : B.Fits C d (e '' S)) :
    A.Fits C (e.trans d) S :=
  ⟨fun x hx y hy => (k.edges _ (Set.mem_image_of_mem e hx) _
    (Set.mem_image_of_mem e hy)).trans (h.edges x hx y hy),
   fun x hx => (k.left _ (Set.mem_image_of_mem e hx)).trans (h.left x hx),
   fun x hx => (k.right _ (Set.mem_image_of_mem e hx)).trans (h.right x hx)⟩

private def Copy (A : Frame V) (S : Set V) (B : Frame V) (T : Set V) : Prop :=
  ∃ e : V ≃ V, e '' S = T ∧ A.Fits B e S

lemma Copy.refl (A : Frame V) (S : Set V) : A.Copy S A S :=
  ⟨Equiv.refl _, Set.image_id _, fun _ _ _ _ => Iff.rfl,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

lemma Copy.symm (h : A.Copy S B T) : B.Copy T A S := by
  obtain ⟨e,rfl,h⟩ := h
  exact ⟨e.symm, by ext; simp, h.invert⟩

lemma Copy.trans (h : A.Copy S B T) (k : B.Copy T C U) : A.Copy S C U := by
  obtain ⟨e,rfl,h⟩ := h
  obtain ⟨d,rfl,k⟩ := k
  exact ⟨e.trans d, by rw [Set.image_image]; rfl, h.trans k⟩

lemma Copy.card (h : A.Copy S B T) : S.ncard = T.ncard := by
  obtain ⟨e,rfl,_⟩ := h
  exact (Set.ncard_image_of_injective _ e.injective).symm

lemma Copy.conn (h : A.Copy S B T) :
    (A.g.induce S).Connected ↔ (B.g.induce T).Connected := by
  obtain ⟨e,rfl,h⟩ := h
  exact h.edges.iso.some.connected_iff

end Frame
end OMA.Poles

namespace OMA.Poles.Frame
open Classical

variable {V : Type} {A B : Frame V} {S T U W : Set V}

private abbrev Test (V : Type) := Frame V × Set V

private noncomputable def occ (A : Frame V) (U : Set V) (P : Test V) (S : Set V) : ℚ :=
  if S ⊆ U ∧ (A.g.induce S).Connected ∧ A.Copy S P.1 P.2 then 1 else 0

lemma occ_pos (A : Frame V) (U : Set V) (P : Test V) (S : Set V) :
    0 ≤ A.occ U P S := by
  unfold occ
  split <;> norm_num

lemma occ_good {P : Test V} (h : A.occ U P S ≠ 0) :
    S ⊆ U ∧ (A.g.induce S).Connected ∧ A.Copy S P.1 P.2 := by
  unfold occ at h
  split at h
  · assumption
  · contradiction

lemma Copy.occ_eq {e : V ≃ V} (h : A.Fits B e S) (P : Test V) (U : Set V) :
    A.occ U P S = B.occ (e '' U) P (e '' S) := by
  have c : A.Copy S B (e '' S) := ⟨e,rfl,h⟩
  have ce : A.Copy S P.1 P.2 ↔ B.Copy (e '' S) P.1 P.2 :=
    ⟨c.symm.trans, c.trans⟩
  simp only [occ, c.conn, ce, Set.image_subset_image_iff e.injective]

variable [Fintype V]

private noncomputable def total (A : Frame V) (U : Set V) (P : Test V) : ℚ :=
  ∑ S : Set V, A.occ U P S

lemma Copy.total_eq (h : A.Copy U B W) (P : Test V) :
    A.total U P = B.total W P := by
  obtain ⟨e,rfl,h⟩ := h
  apply Fintype.sum_equiv (Equiv.Set.congr e)
  intro S
  change A.occ U P S = B.occ (e '' U) P (e '' S)
  by_cases hs : S ⊆ U
  · exact Copy.occ_eq (h.mono hs) P U
  · simp [occ, Set.image_subset_image_iff e.injective, hs]

lemma seen (h : ∀ P, A.total U P = B.total W P)
    (hs : S ⊆ U) (hc : (A.g.induce S).Connected) :
    ∃ T ⊆ W, (B.g.induce T).Connected ∧ A.Copy S B T := by
  have hp : 0 < A.total U (A,S) := by
    exact Finset.sum_pos' (fun X _ => occ_pos _ _ _ _)
      ⟨S, Finset.mem_univ _, by simp [occ,hs,hc,Copy.refl]⟩
  rw [h] at hp
  obtain ⟨T,_,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
  obtain ⟨ht,hc,hcopy⟩ := occ_good ht
  exact ⟨T,ht,hc,hcopy.symm⟩

private structure Big (A : Frame V) (U S : Set V) : Prop where
  sub : S ⊆ U
  conn : (A.g.induce S).Connected
  bound : ∀ X ⊆ U, (A.g.induce X).Connected → X.ncard ≤ S.ncard

lemma big_exists (A : Frame V) (h : U.Nonempty) : ∃ S, A.Big U S := by
  obtain ⟨x,hx⟩ := h
  let D := {S : Set V | S ⊆ U ∧ (A.g.induce S).Connected}
  obtain ⟨S,⟨hs,hc⟩,hm⟩ := Set.exists_max_image D Set.ncard (Set.toFinite _)
    ⟨{x},Set.singleton_subset_iff.mpr hx,conn_single _ _⟩
  exact ⟨S,hs,hc,fun X hX hconn => hm X ⟨hX,hconn⟩⟩

lemma Big.other (m : A.Big U S) (h : ∀ P, A.total U P = B.total W P) :
    ∃ T, B.Big W T ∧ A.Copy S B T := by
  obtain ⟨T,ht,hc,he⟩ := seen h m.sub m.conn
  refine ⟨T,⟨ht,hc,?_⟩,he⟩
  intro Y hy cy
  obtain ⟨X,hX,cX,hYX⟩ := seen (fun p => (h p).symm) hy cy
  rw [hYX.card, ← he.card]
  exact m.bound X hX cX

lemma Big.no_edge (m : A.Big U S) {x y : V} (hx : x ∈ S) (hy : y ∈ U \ S) :
    ¬ A.g.Adj x y := by
  intro he
  have hc := SimpleGraph.connected_induce_union m.conn.preconnected
    (conn_single A.g y).preconnected hx (Set.mem_singleton y) he
  have hs : S ∪ {y} ⊆ U := Set.union_subset m.sub (Set.singleton_subset_iff.mpr hy.1)
  have lt : S ⊂ S ∪ {y} := ⟨Set.subset_union_left,fun h => hy.2 (h (Or.inr rfl))⟩
  exact (Set.ncard_lt_ncard lt).not_ge (m.bound _ hs hc)

lemma Big.dichotomy (m : A.Big U S) (ht : T ⊆ U) (hc : (A.g.induce T).Connected) :
    T ⊆ S ∨ T ⊆ U \ S := by
  by_cases hi : (S ∩ T).Nonempty
  · have hu := SimpleGraph.induce_union_connected m.conn.preconnected hc.preconnected hi
    have he := Set.eq_of_subset_of_ncard_le (Set.subset_union_left (t := T) (s := S))
      (m.bound _ (Set.union_subset m.sub ht) hu)
    exact Or.inl (fun x hx => he.symm ▸ (show x ∈ S ∪ T from Or.inr hx))
  · exact Or.inr (fun x hx => ⟨ht hx, fun hx' => hi ⟨x,hx',hx⟩⟩)

lemma Big.split (m : A.Big U S) (P : Test V) :
    A.total U P = A.total S P + A.total (U \ S) P := by
  unfold total
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T _
  by_cases hc : (A.g.induce T).Connected
  · by_cases ht : T ⊆ U
    · obtain ⟨x,hx⟩ := conn_nonempty hc
      rcases m.dichotomy ht hc with h | h
      · have h' : ¬ T ⊆ U \ S := fun k => (k hx).2 (h hx)
        simp [occ,ht,h,h']
      · have h' : ¬ T ⊆ S := fun k => (h hx).2 (k hx)
        simp [occ,ht,h,h']
    · have hs : ¬ T ⊆ S := fun h => ht (h.trans m.sub)
      have hd : ¬ T ⊆ U \ S := fun h => ht (h.trans Set.sdiff_subset)
      simp [occ,ht,hs,hd]
  · simp [occ,hc]

private structure Embeds (A B : Frame V) (U W : Set V) (f : V → V) : Prop where
  maps : Set.MapsTo f U W
  inj : Set.InjOn f U
  fit : A.Fits B f U

lemma join_maps {f g : V → V} (m : A.Big U S) (n : B.Big W T)
    (a : A.Embeds B S T f) (b : A.Embeds B (U \ S) (W \ T) g) :
    ∃ d, A.Embeds B U W d := by
  let d := S.piecewise f g
  have d1 {x : V} (h : x ∈ S) : d x = f x := if_pos h
  have d2 {x : V} (h : x ∉ S) : d x = g x := if_neg h
  have cross {x y : V} (hx : x ∈ S) (hy : y ∈ U \ S) :
      d x ≠ d y ∧ (B.g.Adj (d x) (d y) ↔ A.g.Adj x y) := by
    rw [d1 hx,d2 hy.2]
    have h1 := a.maps hx
    have h2 := b.maps hy
    exact ⟨fun he => h2.2 (he ▸ h1), iff_of_false (n.no_edge h1 h2) (m.no_edge hx hy)⟩
  refine ⟨d, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    by_cases h : x ∈ S
    · rw [d1 h]
      exact n.sub (a.maps h)
    · rw [d2 h]
      exact (b.maps ⟨hx,h⟩).1
  · intro x hx y hy he
    by_cases h : x ∈ S <;> by_cases k : y ∈ S
    · rw [d1 h,d1 k] at he
      exact a.inj h k he
    · exact ((cross h ⟨hy,k⟩).1 he).elim
    · exact ((cross k ⟨hx,h⟩).1 he.symm).elim
    · rw [d2 h,d2 k] at he
      exact b.inj ⟨hx,h⟩ ⟨hy,k⟩ he
  · intro x hx y hy
    by_cases h : x ∈ S <;> by_cases k : y ∈ S
    · rw [d1 h,d1 k]
      exact a.fit.edges x h y k
    · exact (cross h ⟨hy,k⟩).2
    · rw [B.g.adj_comm,A.g.adj_comm]
      exact (cross k ⟨hx,h⟩).2
    · rw [d2 h,d2 k]
      exact b.fit.edges x ⟨hx,h⟩ y ⟨hy,k⟩
  · intro x hx
    by_cases h : x ∈ S
    · rw [d1 h]
      exact a.fit.left x h
    · rw [d2 h]
      exact b.fit.left x ⟨hx,h⟩
  · intro x hx
    by_cases h : x ∈ S
    · rw [d1 h]
      exact a.fit.right x h
    · rw [d2 h]
      exact b.fit.right x ⟨hx,h⟩

lemma embed_totals (A B : Frame V) : ∀ U W : Set V,
    (∀ P, A.total U P = B.total W P) → ∃ f, A.Embeds B U W f := by
  intro U
  induction U using WellFounded.induction (measure (fun S : Set V => S.ncard)).wf with
  | h U ih =>
    intro W h
    by_cases he : U.Nonempty
    · obtain ⟨S,m⟩ := big_exists A he
      obtain ⟨T,n,c⟩ := m.other h
      have lt : U \ S ⊂ U := by
        obtain ⟨x,hx⟩ := conn_nonempty m.conn
        exact ⟨Set.sdiff_subset,fun k => (k (m.sub hx)).2 hx⟩
      have eq : ∀ P, A.total (U \ S) P = B.total (W \ T) P := by
        intro P
        have k := h P
        rw [m.split, n.split, c.total_eq] at k
        exact add_left_cancel k
      obtain ⟨g,hg⟩ := ih _ (Set.ncard_lt_ncard lt) _ eq
      obtain ⟨e,rfl,he⟩ := c
      exact join_maps m n (f := e) ⟨fun _ hx => Set.mem_image_of_mem e hx,
        e.injective.injOn, he⟩ hg
    · rw [Set.not_nonempty_iff_eq_empty.mp he]
      exact ⟨id, fun _ hx => hx.elim, fun _ hx => hx.elim,
        fun _ hx => hx.elim, fun _ hx => hx.elim, fun _ hx => hx.elim⟩

lemma iso_of_totals (ha : A.a ≠ A.b) (hb : B.a ≠ B.b)
    (hab : B.g.Adj B.a B.b ↔ A.g.Adj A.a A.b)
    (h : ∀ P, A.total A.out P = B.total B.out P) : Nonempty (A.g ≃g B.g) := by
  obtain ⟨f,m⟩ := embed_totals A B _ _ h
  let g : V → V := fun x => if x = A.a then B.a else if x = A.b then B.b else f x
  have ga : g A.a = B.a := if_pos rfl
  have gb : g A.b = B.b := by simp [g,ha.symm]
  have go {x : V} (hx : x ∈ A.out) : g x = f x := by
    simp [g,hx.1,hx.2]
  have ia (x : V) : g x = B.a → x = A.a := by
    by_cases h : x = A.a
    · exact fun _ => h
    by_cases k : x = A.b
    · rw [k,gb]
      exact fun he => (hb he.symm).elim
    rw [go (x := x) ⟨h,k⟩]
    exact fun he => ((m.maps ⟨h,k⟩).1 he).elim
  have ib (x : V) : g x = B.b → x = A.b := by
    by_cases k : x = A.b
    · exact fun _ => k
    by_cases h : x = A.a
    · rw [h,ga]
      exact fun he => (hb he).elim
    rw [go (x := x) ⟨h,k⟩]
    exact fun he => ((m.maps ⟨h,k⟩).2 he).elim
  have inj : Function.Injective g := by
    intro x y he
    by_cases hx : x = A.a
    · exact hx.trans (ia y (he.symm.trans (hx ▸ ga))).symm
    by_cases hy : y = A.a
    · exact (ia x (he.trans (hy ▸ ga))).trans hy.symm
    by_cases kx : x = A.b
    · exact kx.trans (ib y (he.symm.trans (kx ▸ gb))).symm
    by_cases ky : y = A.b
    · exact (ib x (he.trans (ky ▸ gb))).trans ky.symm
    rw [go (x := x) ⟨hx,kx⟩, go (x := y) ⟨hy,ky⟩] at he
    exact m.inj ⟨hx,kx⟩ ⟨hy,ky⟩ he
  have aa (x : V) : B.g.Adj (g A.a) (g x) ↔ A.g.Adj A.a x := by
    by_cases h : x = A.a
    · simp [h]
    by_cases k : x = A.b
    · rw [k, ga, gb]
      exact hab
    rw [ga, go (x := x) ⟨h,k⟩]
    exact m.fit.left _ ⟨h,k⟩
  have bb (x : V) : B.g.Adj (g A.b) (g x) ↔ A.g.Adj A.b x := by
    by_cases h : x = A.a
    · rw [h,B.g.adj_comm,A.g.adj_comm]
      exact aa _
    by_cases k : x = A.b
    · simp [k]
    rw [gb, go (x := x) ⟨h,k⟩]
    exact m.fit.right _ ⟨h,k⟩
  refine ⟨⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj),?_⟩⟩
  intro x y
  change B.g.Adj (g x) (g y) ↔ A.g.Adj x y
  by_cases hx : x = A.a
  · rw [hx]
    exact aa _
  by_cases hy : y = A.a
  · rw [hy,B.g.adj_comm,A.g.adj_comm]
    exact aa _
  by_cases kx : x = A.b
  · rw [kx]
    exact bb _
  by_cases ky : y = A.b
  · rw [ky,B.g.adj_comm,A.g.adj_comm]
    exact bb _
  rw [go (x := x) ⟨hx,kx⟩,go (x := y) ⟨hy,ky⟩]
  exact m.fit.edges _ ⟨hx,kx⟩ _ ⟨hy,ky⟩

end OMA.Poles.Frame

namespace OMA.Poles

open Classical

variable {V I : Type} [Fintype V] [Fintype I]

omit [Fintype I] in
lemma two_orders (a b c d : I → ℚ)
    (s : ∀ p, a p + b p = c p + d p)
    (t : ∀ p q, a p * a q + b p * b q = c p * c q + d p * d q) :
    (∀ p, a p = c p) ∨ (∀ p, a p = d p) := by
  by_cases k : ∀ p, a p = c p
  · exact Or.inl k
  push Not at k
  obtain ⟨p,hp⟩ := k
  have h : (a p - c p) * (a p - d p) = 0 := by
    have he := t p p
    rw [show b p = c p + d p - a p by linarith [s p]] at he
    linarith
  have h1 := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hp))
  have h2 : b p = c p := by linarith [s p]
  refine Or.inr (fun q => ?_)
  have e := t p q
  rw [h2, ← h1, show b q = c q + d q - a q by linarith [s q]] at e
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (a p - c p) * (a q - d q) = 0 by linarith)).resolve_left
  exact sub_ne_zero.mpr hp

namespace Frame

variable {A B : Frame V} {v w : V}

private def Tri (A : Frame V) : Prop :=
  ∀ S T : Set V, S ⊆ A.out → T ⊆ A.out →
    (A.g.induce S).Connected → (A.g.induce T).Connected →
    (A.out \ (S ∪ T)).Nonempty

private structure Partial (A B : Frame V) (v w : V) (e : V ≃ V) : Prop where
  out_eq : e '' A.out = B.out
  at_v : e v = w
  fit : A.Fits B e (A.out \ {v})

private def Paired (A B : Frame V) (v w : V) : Prop :=
  ∃ e : V ≃ V, A.Partial B v w e ∨ A.Partial B.flip v w e

omit [Fintype V] in
lemma Tri.rev (h : A.Tri) : A.flip.Tri := by
  unfold Tri
  rw [flip_out]
  exact h

end Frame

end OMA.Poles

namespace OMA.Poles

open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1

variable {V : Type} {G H : SimpleGraph V} {U S T : Set V} {x y z : V}

private def Bicon (G : SimpleGraph V) := ∀ x, (G.induce {u : V | u ≠ x}).Connected

private def part (G : SimpleGraph V) (U : Set V) (x : V) : Set V :=
  {y | ∃ S ⊆ U, (G.induce S).Connected ∧ x ∈ S ∧ y ∈ S}

lemma part_sub : part G U x ⊆ U := by
  rintro _ ⟨S,hS,_,_,hy⟩
  exact hS hy

lemma self_part (G : SimpleGraph V) (hx : x ∈ U) : x ∈ part G U x :=
  ⟨{x},Set.singleton_subset_iff.mpr hx,conn_single _ _,rfl,rfl⟩

lemma part_rev (h : y ∈ part G U x) : x ∈ part G U y := by
  obtain ⟨S,hS,hc,hx,hy⟩ := h
  exact ⟨S,hS,hc,hy,hx⟩

lemma part_mono (G : SimpleGraph V) (x : V) (h : S ⊆ T) : part G S x ⊆ part G T x := by
  rintro y ⟨U,k,c,hx,hy⟩
  exact ⟨U,k.trans h,c,hx,hy⟩

lemma part_trans (h : y ∈ part G U x) (k : z ∈ part G U y) : z ∈ part G U x := by
  obtain ⟨S,hS,hc,hx,hy⟩ := h
  obtain ⟨T,hT,hd,hy',hz⟩ := k
  exact ⟨S ∪ T, Set.union_subset hS hT,
    SimpleGraph.induce_union_connected hc.preconnected hd.preconnected ⟨y,hy,hy'⟩,
    Or.inl hx, Or.inr hz⟩

lemma part_edge (h : y ∈ part G U x) (hz : z ∈ U) (he : G.Adj y z) : z ∈ part G U x := by
  obtain ⟨S,hS,hc,hx,hy⟩ := h
  exact ⟨S ∪ {z}, Set.union_subset hS (Set.singleton_subset_iff.mpr hz),
    SimpleGraph.connected_induce_union hc.preconnected (conn_single G z).preconnected
      hy (Set.mem_singleton z) he, Or.inl hx, Or.inr rfl⟩

lemma part_cross (h : (G.induce U).Connected) (hx : x ∈ U) (hy : y ∈ U)
    (hs : x ∈ S) (ht : y ∉ S) :
    ∃ p ∈ S, ∃ q ∈ U, q ∉ S ∧ G.Adj p q := by
  obtain ⟨w⟩ := h.preconnected ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨p,hp,q,hq,he⟩ := PartialTwoTree.walk_crosses_set (G := G.induce U)
    {u | u.1 ∈ S} w hs ht
  exact ⟨p,hp,q,q.2,hq,he⟩

lemma part_exit (h : (G.induce U).Connected) (hx : x ∈ U) (hy : y ∈ U)
    (hs : x ∈ S) (ht : y ∉ part G S x) :
    ∃ z ∈ U, z ∉ S ∧ ∃ p ∈ part G S x, G.Adj p z := by
  obtain ⟨p,hp,q,hq,hns,he⟩ := part_cross h hx hy (self_part G hs) ht
  exact ⟨q,hq,fun k => hns (part_edge hp k he),p,hp,he⟩

lemma part_conn [Finite V] (G : SimpleGraph V) (hx : x ∈ U) :
    (G.induce (part G U x)).Connected := by
  let D := {S : Set V | S ⊆ U ∧ (G.induce S).Connected ∧ x ∈ S}
  obtain ⟨S,⟨hs,hc,hx'⟩,hm⟩ := Set.exists_max_image D Set.ncard (Set.toFinite _)
    ⟨{x},Set.singleton_subset_iff.mpr hx,conn_single _ _,rfl⟩
  have h : part G U x = S := by
    refine Set.Subset.antisymm ?_ (fun y hy => ⟨S,hs,hc,hx',hy⟩)
    rintro y ⟨T,ht,hd,hxt,hyt⟩
    have hu := SimpleGraph.induce_union_connected hc.preconnected hd.preconnected ⟨x,hx',hxt⟩
    have he := Set.eq_of_subset_of_ncard_le (Set.subset_union_left (t := T) (s := S))
      (hm _ ⟨Set.union_subset hs ht,hu,Or.inl hx'⟩)
    exact he.symm ▸ (show y ∈ S ∪ T from Or.inr hyt)
  rw [h]
  exact hc

lemma part_image {e : V ≃ V} (h : OnSet G H e U) (x : V) :
    e '' part G U x = part H (e '' U) (e x) := by
  have sub {A B : SimpleGraph V} {d : V ≃ V} {W : Set V} (k : OnSet A B d W)
      (y z : V) (hz : z ∈ part A W y) : d z ∈ part B (d '' W) (d y) := by
    obtain ⟨S,hs,hc,hy,hz⟩ := hz
    exact ⟨d '' S,Set.image_mono hs,(k.mono hs).iso.some.connected_iff.mp hc,
      Set.mem_image_of_mem _ hy,Set.mem_image_of_mem _ hz⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact sub h x z hz
  · intro z hz
    have hh := sub h.inverse (e x) z hz
    exact ⟨e.symm z,by simpa using hh,e.apply_symm_apply _⟩

end OMA.Poles

namespace OMA.Poles

open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1

variable {V : Type} {G H : SimpleGraph V} {U S T : Set V} {a b c d v x : V}

private def rest (a b v : V) := Away a b \ {v}

lemma mem_rest {x : V} : x ∈ rest a b v ↔ (x ≠ a ∧ x ≠ b) ∧ x ≠ v := Iff.rfl

lemma rest_comm (a b v : V) : rest a b v = rest b a v := by
  rw [rest,rest,away_comm a b]

lemma rest_image (e : V ≃ V) (a b v : V) :
    e '' rest a b v = rest (e a) (e b) (e v) := by
  rw [rest,Set.image_sdiff e.injective,away_image,Set.image_singleton,rest]

lemma exits_two [Finite V] (conn : Bicon G) (hc : c ∈ Away a b) (hd : d ∈ Away a b)
    (hv : v ∈ Away a b) (hx : x ∈ rest c d v)
    (ha : x ∉ part G (rest c d v) a) (hb : x ∉ part G (rest c d v) b) :
    (c ∈ part G (Away a b) x ∨ d ∈ part G (Away a b) x) ∧
    (c ∈ part G (Away a b) x ∨ v ∈ part G (Away a b) x) ∧
    (d ∈ part G (Away a b) x ∨ v ∈ part G (Away a b) x) := by
  have hsub : part G (rest c d v) x ⊆ Away a b := by
    intro y hy
    exact ⟨fun k => ha (k ▸ part_rev hy),fun k => hb (k ▸ part_rev hy)⟩
  have cross (z : V) (hz : z ∈ Away a b) (h : x ≠ z) :
      ∃ u, (u = c ∨ u = d ∨ u = v) ∧ u ≠ z ∧ u ∈ part G (Away a b) x := by
    obtain ⟨u,hu,hn,p,hp,he⟩ := part_exit (conn z) (x := x) (y := a) h hz.1.symm
      hx (fun k => ha (part_rev k))
    have f : u = c ∨ u = d ∨ u = v := by
      by_contra! k
      exact hn ⟨⟨k.1,k.2.1⟩,k.2.2⟩
    have hU : u ∈ Away a b := by rcases f with rfl | rfl | rfl <;> assumption
    have hp' : p ∈ part G (Away a b) x := by
      refine ⟨part G (rest c d v) x,hsub,?_,self_part G hx,hp⟩
      exact part_conn _ hx
    exact ⟨u,f,hu,part_edge hp' hU he⟩
  constructor
  · obtain ⟨u,f,h,k⟩ := cross v hv hx.2
    rcases f with rfl | rfl | rfl
    · exact Or.inl k
    · exact Or.inr k
    · contradiction
  constructor
  · obtain ⟨u,f,h,k⟩ := cross d hd hx.1.2
    rcases f with rfl | rfl | rfl
    · exact Or.inl k
    · contradiction
    · exact Or.inr k
  · obtain ⟨u,f,h,k⟩ := cross c hc hx.1.1
    rcases f with rfl | rfl | rfl
    · contradiction
    · exact Or.inl k
    · exact Or.inr k

variable [Fintype V] {k : ℕ}

lemma cover_size {R : Set V} (h : ∀ z, z ∈ S ∨ z ∈ T ∨ z ∈ R) :
    Fintype.card V ≤ S.ncard + T.ncard + R.ncard := by
  have h1 : (Set.univ : Set V) ⊆ (S ∪ T) ∪ R := by
    intro z _
    exact (or_assoc).mpr (h z)
  have n := Set.ncard_le_ncard h1
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at n
  exact n.trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))

lemma three_inter {A B C D E F : Prop}
    (h : (A ∨ B) ∧ (A ∨ C) ∧ (B ∨ C)) (k : (D ∨ E) ∧ (D ∨ F) ∧ (E ∨ F)) :
    (A ∧ D) ∨ (B ∧ E) ∨ (C ∧ F) := by
  tauto

lemma disjoint_bound (conn : Bicon G) (lk : 2 ≤ k)
    (one : ∀ p ∈ Away a b, (part G (Away a b) p).ncard ≤ k) (hv : v ∈ Away a b)
    (hc : c ∈ Away a b) (hd : d ∈ Away a b)
    (hw : (part G (rest c d v) a ∪ part G (rest c d v) b).ncard + k + 2 ≤
      Fintype.card V) : False := by
  let T := rest c d v
  let W := part G T a ∪ part G T b
  have ha : a ∈ T := ⟨⟨hc.1.symm,hd.1.symm⟩,hv.1.symm⟩
  have hb : b ∈ T := ⟨⟨hc.2.symm,hd.2.symm⟩,hv.2.symm⟩
  change W.ncard + k + 2 ≤ Fintype.card V at hw
  by_cases ex : ∃ x ∈ T, x ∉ W
  · obtain ⟨x,hx,nx⟩ := ex
    have ha' : x ∈ Away a b := by
      exact ⟨fun e => nx (Or.inl (e.symm ▸ self_part G ha)),
        fun e => nx (Or.inr (e.symm ▸ self_part G hb))⟩
    let X := part G (Away a b) x
    have fx : (c ∈ X ∨ d ∈ X) ∧ (c ∈ X ∨ v ∈ X) ∧ (d ∈ X ∨ v ∈ X) :=
      exits_two conn hc hd hv hx (fun e => nx (Or.inl e)) (fun e => nx (Or.inr e))
    have extra : ∃ y, (c ∈ X ∨ c = y) ∧ (d ∈ X ∨ d = y) ∧ (v ∈ X ∨ v = y) := by
      by_cases k1 : c ∈ X
      · by_cases k2 : d ∈ X
        · exact ⟨v,Or.inl k1,Or.inl k2,Or.inr rfl⟩
        exact ⟨d,Or.inl k1,Or.inr rfl,Or.inl (fx.2.2.resolve_left k2)⟩
      exact ⟨c,Or.inr rfl,Or.inl (fx.1.resolve_left k1),Or.inl (fx.2.1.resolve_left k1)⟩
    obtain ⟨y,yc,yd,yv⟩ := extra
    have cover : ∀ z, z ∈ W ∨ z ∈ X ∨ z ∈ ({y} : Set V) := by
      intro z
      by_cases hz : z ∈ W
      · exact Or.inl hz
      right
      by_cases zc : z = c
      · subst z; exact yc
      by_cases zd : z = d
      · subst z; exact yd
      by_cases zv : z = v
      · subst z; exact yv
      have zt : z ∈ T := ⟨⟨zc,zd⟩,zv⟩
      let Z := part G (Away a b) z
      have fz : (c ∈ Z ∨ d ∈ Z) ∧ (c ∈ Z ∨ v ∈ Z) ∧ (d ∈ Z ∨ v ∈ Z) :=
        exits_two conn hc hd hv zt (fun e => hz (Or.inl e)) (fun e => hz (Or.inr e))
      have hh := three_inter fx fz
      rcases hh with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ <;> exact Or.inl (part_trans i (part_rev j))
    have n := cover_size cover
    rw [Set.ncard_singleton] at n
    have hx' : X.ncard ≤ k := one _ ha'
    omega
  · have cover : ∀ z, z ∈ W ∨ z ∈ ({c,d} : Set V) ∨ z ∈ ({v} : Set V) := by
      intro z
      by_contra! hn
      exact ex ⟨z,⟨⟨fun e => hn.2.1 (Or.inl e),fun e => hn.2.1 (Or.inr e)⟩,hn.2.2⟩,hn.1⟩
    have n := cover_size cover
    rw [Set.ncard_singleton] at n
    have hh : ({c,d} : Set V).ncard ≤ 2 := by
      by_cases k : c = d
      · simp [k]
      · exact (Set.ncard_pair k).le
    omega

private def SamePair (a b c d : V) := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

omit [Fintype V] in
lemma Frame.from_card {A B : Frame V} {w : V} {e : V ≃ V}
    (hv : v ∈ A.out) (he : OnSet A.g B.g e {x | x ≠ v})
    (hw : e v = w) (ha : e A.a = B.a) (hb : e A.b = B.b) :
    A.Partial B v w e ∧ (B.g.Adj B.a B.b ↔ A.g.Adj A.a A.b) := by
  have hm : e '' A.out = B.out := by rw [Frame.out,away_image,ha,hb,Frame.out]
  have aa : A.a ≠ v := hv.1.symm
  have bb : A.b ≠ v := hv.2.symm
  refine ⟨⟨hm,hw,he.mono (fun _ hx => hx.2),?_,?_⟩,?_⟩
  · intro x hx
    rw [← ha]
    exact he _ aa _ hx.2
  · intro x hx
    rw [← hb]
    exact he _ bb _ hx.2
  · rw [← ha,← hb]
    exact he _ aa _ bb

omit [Fintype V] in
lemma Frame.from_unordered {A B : Frame V} {w : V} {e : V ≃ V}
    (hv : v ∈ A.out) (he : OnSet A.g B.g e {x | x ≠ v})
    (hw : e v = w) (hp : SamePair (e A.a) (e A.b) B.a B.b) :
    A.Paired B v w ∧ (B.g.Adj B.a B.b ↔ A.g.Adj A.a A.b) := by
  rcases hp with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · obtain ⟨m,k⟩ := Frame.from_card (B := B) hv he hw ha hb
    exact ⟨⟨e,Or.inl m⟩,k⟩
  · obtain ⟨m,k⟩ := Frame.from_card (B := B.flip) hv he hw ha hb
    exact ⟨⟨e,Or.inr m⟩,(B.g.adj_comm _ _).trans k⟩

end OMA.Poles

namespace OMA.Poles

open Classical

variable {V : Type} {G H : SimpleGraph V} {U S T : Set V} {x y z v : V}

private def ClosedIn (G : SimpleGraph V) (U S : Set V) : Prop :=
  S ⊆ U ∧ ∀ x ∈ S, ∀ y ∈ U, G.Adj x y → y ∈ S

lemma ClosedIn.refl (G : SimpleGraph V) (U : Set V) : ClosedIn G U U :=
  ⟨Set.Subset.rfl,fun _ _ _ h _ => h⟩

lemma ClosedIn.step (h : ClosedIn G U S) (hx : x ∈ S) : part G U x ⊆ S := by
  rintro y ⟨W,hW,hc,hx',hy⟩
  by_contra n
  obtain ⟨p,hp,q,hq,nq,he⟩ := part_cross hc hx' hy hx n
  exact nq (h.2 _ hp _ (hW hq) he)

lemma ClosedIn.part_eq (h : ClosedIn G U S) (hx : x ∈ S) :
    part G S x = part G U x := by
  refine Set.Subset.antisymm (part_mono _ _ h.1) ?_
  rintro y ⟨W,hW,hc,hx',hy⟩
  have hS : W ⊆ S := fun z hz => h.step hx ⟨W,hW,hc,hx',hz⟩
  exact ⟨W,hS,hc,hx',hy⟩

lemma ClosedIn.cut (h : ClosedIn G U S) (v : V) : ClosedIn G (U \ {v}) (S \ {v}) :=
  ⟨Set.sdiff_subset_sdiff h.1 Set.Subset.rfl,fun _ hx _ hy he => ⟨h.2 _ hx.1 _ hy.1 he,hy.2⟩⟩

lemma ClosedIn.union (h : ClosedIn G U S) (k : ClosedIn G U T) :
    ClosedIn G U (S ∪ T) :=
  ⟨Set.union_subset h.1 k.1, fun x hx y hy he =>
    hx.imp (fun e => h.2 x e y hy he) (fun e => k.2 x e y hy he)⟩

lemma part_closed (G : SimpleGraph V) (U : Set V) (x : V) :
    ClosedIn G U (part G U x) :=
  ⟨part_sub,fun _ hx _ hy he => part_edge hx hy he⟩

lemma closed_image {e : V ≃ V} (h : OnSet G H e U) :
    ClosedIn G U S ↔ ClosedIn H (e '' U) (e '' S) := by
  have f {A B : SimpleGraph V} {d : V ≃ V} {X Y : Set V} (k : OnSet A B d X)
      (c : ClosedIn A X Y) : ClosedIn B (d '' X) (d '' Y) := by
    refine ⟨Set.image_mono c.1,?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    exact Set.mem_image_of_mem _ (c.2 _ hx _ hy ((k x (c.1 hx) y hy).mp he))
  exact ⟨f h,fun k => by simpa using f h.inverse k⟩

private def Stay (G : SimpleGraph V) (U : Set V) (v : V) : Prop :=
  ∃ x ∈ U, G.Adj v x ∧ ∀ y ∈ U, G.Adj v y → y ∈ part G (U \ {v}) x

lemma Stay.nbr (h : Stay G U v) : ∃ x ∈ U, G.Adj v x := by
  obtain ⟨x,hx,he,_⟩ := h
  exact ⟨x,hx,he⟩

lemma ClosedIn.stay (h : ClosedIn G U S) (hv : v ∈ S) :
    Stay G S v ↔ Stay G U v := by
  constructor
  · rintro ⟨x,hx,he,k⟩
    refine ⟨x,h.1 hx,he,fun y hy e => ?_⟩
    rw [← (h.cut v).part_eq (x := x) ⟨hx,he.ne'⟩]
    exact k y (h.2 v hv y hy e) e
  · rintro ⟨x,hx,he,k⟩
    have hs := h.2 v hv x hx he
    refine ⟨x,hs,he,fun y hy e => ?_⟩
    rw [(h.cut v).part_eq (x := x) ⟨hs,he.ne'⟩]
    exact k y (h.1 hy) e

lemma stay_image {e : V ≃ V} (h : OnSet G H e U) (hv : v ∈ U) :
    Stay G U v ↔ Stay H (e '' U) (e v) := by
  have hp (x : V) : part H (e '' U \ {e v}) (e x) = e '' part G (U \ {v}) x := by
    rw [part_image (h.mono Set.sdiff_subset), Set.image_sdiff e.injective, Set.image_singleton]
  constructor
  · rintro ⟨x,hx,he,k⟩
    refine ⟨e x,Set.mem_image_of_mem e hx,(h _ hv _ hx).mpr he,?_⟩
    rintro _ ⟨y,hy,rfl⟩ f
    rw [hp]
    exact Set.mem_image_of_mem _ (k _ hy ((h _ hv _ hy).mp f))
  · rintro ⟨_,⟨x,hx,rfl⟩,he,k⟩
    refine ⟨x,hx,(h _ hv _ hx).mp he,fun y hy f => ?_⟩
    have t := k (e y) (Set.mem_image_of_mem e hy) ((h _ hv _ hy).mpr f)
    rw [hp] at t
    simpa using t

lemma erase_inj (n : ∃ x ∈ U, G.Adj v x)
    (s : ClosedIn G U S) (t : ClosedIn G U T) (e : S \ {v} = T \ {v}) : S = T := by
  obtain ⟨x,hx,he⟩ := n
  have eq (y : V) (hy : y ≠ v) : y ∈ S ↔ y ∈ T := by
    have k := Set.ext_iff.mp e y
    simpa [hy] using k
  ext y
  by_cases hy : y = v
  · subst y
    exact ⟨fun m => t.2 x ((eq x he.ne').mp (s.2 v m x hx he)) v (s.1 m) he.symm,
      fun m => s.2 x ((eq x he.ne').mpr (t.2 v m x hx he)) v (t.1 m) he.symm⟩
  exact eq y hy

lemma Stay.erase_bij (g : Stay G U v) (hv : v ∈ U) :
    Set.BijOn (fun S => S \ {v}) {S : Set V | ClosedIn G U S}
      {S : Set V | ClosedIn G (U \ {v}) S} := by
  refine ⟨fun _ h => ClosedIn.cut h _,fun _ h _ k => erase_inj g.nbr h k,?_⟩
  obtain ⟨x,hx,he,k⟩ := g
  intro T ht
  change ClosedIn G (U \ {v}) T at ht
  have vn : v ∉ T := fun h => (ht.1 h).2 rfl
  by_cases m : x ∈ T
  · refine ⟨insert v T, ?_, by ext y; simp; grind⟩
    refine ⟨Set.insert_subset hv (ht.1.trans Set.sdiff_subset),?_⟩
    intro a ha b hb hab
    rcases ha with rfl | ha
    · exact Or.inr (ht.step m (k b hb hab))
    by_cases eb : b = v
    · exact Or.inl eb
    exact Or.inr (ht.2 a ha b ⟨hb,eb⟩ hab)
  · refine ⟨T, ⟨ht.1.trans Set.sdiff_subset,?_⟩,Set.sdiff_singleton_eq_self vn⟩
    intro a ha b hb hab
    by_cases eb : b = v
    · subst b
      exact (m (ht.step ha (part_rev (k a (ht.1 ha).1 hab.symm)))).elim
    exact ht.2 a ha b ⟨hb,eb⟩ hab

private noncomputable def blocksCount (G : SimpleGraph V) (U : Set V) :=
  {S : Set V | ClosedIn G U S}.ncard

lemma blocks_image {e : V ≃ V} (h : OnSet G H e U) :
    blocksCount G U = blocksCount H (e '' U) := by
  have t : Set.BijOn (Equiv.Set.congr e) {S | ClosedIn G U S}
      {T | ClosedIn H (e '' U) T} := by
    refine ⟨fun _ hs => (closed_image h).mp hs,(Equiv.Set.congr e).injective.injOn,?_⟩
    intro T ht
    obtain ⟨S,rfl⟩ := (Equiv.Set.congr e).surjective T
    exact ⟨S,(closed_image h).mpr ht,rfl⟩
  exact t.ncard_eq

lemma stay_iff_blocks [Finite V] (hv : v ∈ U) :
    Stay G U v ↔ blocksCount G U = blocksCount G (U \ {v}) := by
  refine ⟨fun h => (h.erase_bij hv).ncard_eq,?_⟩
  intro he
  let X := {S : Set V | ClosedIn G U S}
  let Y := {T : Set V | ClosedIn G (U \ {v}) T}
  by_cases n : ∃ x ∈ U, G.Adj v x
  · obtain ⟨x,hx,ha⟩ := n
    let f : Set V → Set V := fun S => S \ {v}
    have inj : Set.InjOn f X := fun _ h _ k => erase_inj ⟨x,hx,ha⟩ h k
    have sub : f '' X ⊆ Y := by
      rintro _ ⟨S,hS,rfl⟩
      exact ClosedIn.cut hS _
    have eq : f '' X = Y :=
      Set.eq_of_subset_of_ncard_le sub (le_of_eq
        (he.symm.trans inj.ncard_image.symm))
    have px : part G (U \ {v}) x ∈ f '' X := by rw [eq]; exact part_closed _ _ _
    obtain ⟨S,hS,hs⟩ := px
    change ClosedIn G U S at hS
    have xS : x ∈ S := by
      have t := self_part G (show x ∈ U \ {v} from ⟨hx,ha.ne'⟩)
      rw [← hs] at t
      exact t.1
    refine ⟨x,hx,ha,fun y hy a => ?_⟩
    rw [← hs]
    exact ⟨hS.2 v (hS.2 x xS v hv ha.symm) y hy a,a.ne'⟩
  · have sub : Y ⊂ X := by
      constructor
      · intro S hs
        change ClosedIn G (U \ {v}) S at hs
        refine ⟨hs.1.trans Set.sdiff_subset,fun a ha b hb hab => ?_⟩
        have nb : b ≠ v := by
          rintro rfl
          exact n ⟨a,(hs.1 ha).1,hab.symm⟩
        exact hs.2 a ha b ⟨hb,nb⟩ hab
      · intro h
        have hh : ClosedIn G (U \ {v}) U := h (ClosedIn.refl G U)
        exact (hh.1 hv).2 rfl
    exact ((Set.ncard_lt_ncard sub).ne he.symm).elim

end OMA.Poles

namespace OMA.Poles.Frame

open Classical
variable {V : Type} {A B : Frame V} {U S T : Set V} {x y z v : V}

private def Live (A : Frame V) (U : Set V) : Prop :=
  ∀ x ∈ U, (∃ y ∈ part A.g U x, A.g.Adj A.a y) ∧ (∃ y ∈ part A.g U x, A.g.Adj A.b y)

lemma Live.rev (h : A.Live U) : A.flip.Live U :=
  fun _ hx => (h _ hx).symm

lemma Live.close (h : A.Live U) (c : ClosedIn A.g U S) : A.Live S := by
  intro x hx
  rw [c.part_eq hx]
  exact h _ (c.1 hx)

lemma Live.image {e : V ≃ V} (h : A.Live U) (he : A.Fits B e U) :
    B.Live (e '' U) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [← part_image he.edges]
  obtain ⟨⟨y,hy,ay⟩,z,hz,bz⟩ := h _ hx
  exact ⟨⟨e y,Set.mem_image_of_mem _ hy,(he.left y (part_sub hy)).mpr ay⟩,
    e z,Set.mem_image_of_mem _ hz,(he.right z (part_sub hz)).mpr bz⟩

lemma live_of_bicon (A : Frame V) (h : Bicon A.g) (ab : A.a ≠ A.b) : A.Live A.out := by
  intro x hx
  constructor
  · have hn : A.a ∉ part A.g A.out x := fun k => (part_sub k).1 rfl
    obtain ⟨u,hu,hn,p,hp,he⟩ := part_exit (h A.b) (x := x) (y := A.a) hx.2 ab hx hn
    have a : u = A.a := by by_contra m; exact hn ⟨m,hu⟩
    exact ⟨p,hp,a ▸ he.symm⟩
  · have hn : A.b ∉ part A.g A.out x := fun k => (part_sub k).2 rfl
    obtain ⟨u,hu,hn,p,hp,he⟩ := part_exit (h A.a) (x := x) (y := A.b) hx.1 ab.symm hx hn
    have a : u = A.b := by by_contra m; exact hn ⟨hu,m⟩
    exact ⟨p,hp,a ▸ he.symm⟩

private def Good (A : Frame V) (U : Set V) (v : V) : Prop :=
  v ∈ U ∧ Stay A.g U v ∧ A.Live (U \ {v})

lemma Good.rev (h : A.Good U v) : A.flip.Good U v := ⟨h.1,h.2.1,h.2.2.rev⟩

lemma Good.image {e : V ≃ V} (h : A.Good U v) (he : A.Fits B e U) :
    B.Good (e '' U) (e v) := by
  refine ⟨Set.mem_image_of_mem _ h.1,(stay_image he.edges h.1).mp h.2.1,?_⟩
  have h1 := h.2.2.image (he.mono Set.sdiff_subset)
  rw [Set.image_sdiff e.injective,Set.image_singleton] at h1
  exact h1

lemma good_closed (lc : A.Live U) (c : ClosedIn A.g U S) (hv : v ∈ S) :
    A.Good S v ↔ A.Good U v := by
  constructor
  · rintro ⟨_,k,l⟩
    refine ⟨c.1 hv,(c.stay hv).mp k,?_⟩
    intro x hx
    by_cases m : x ∈ S
    · rw [← (c.cut v).part_eq (x := x) ⟨m,hx.2⟩]
      exact l _ ⟨m,hx.2⟩
    have r : ClosedIn A.g U (U \ S) :=
      ⟨Set.sdiff_subset,fun a ha b hb he => ⟨hb,fun t => ha.2 (c.2 _ t _ ha.1 he.symm)⟩⟩
    have e : part A.g (U \ {v}) x = part A.g U x := by
      apply Set.Subset.antisymm (part_mono _ _ Set.sdiff_subset)
      rw [← r.part_eq (x := x) ⟨hx.1,m⟩]
      exact part_mono _ _ (fun _ d => ⟨d.1,fun z => d.2 (z.symm ▸ hv)⟩)
    rw [e]
    exact lc _ hx.1
  · rintro ⟨_,k,l⟩
    exact ⟨hv,(c.stay hv).mpr k,l.close (c.cut v)⟩

private def Separated (A : Frame V) (U : Set V) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∃ v, A.Good U v ∧ v ∉ part A.g U x ∧ v ∉ part A.g U y

lemma separated_tri (h : A.Separated A.out) : A.Tri := by
  intro S T hs ht cs ct
  obtain ⟨x,hx⟩ := conn_nonempty cs
  obtain ⟨y,hy⟩ := conn_nonempty ct
  obtain ⟨v,g,k,l⟩ := h x (hs hx) y (ht hy)
  refine ⟨v,g.1,?_⟩
  rintro (hv | hv)
  · exact k ⟨S,hs,cs,hx,hv⟩
  · exact l ⟨T,ht,ct,hy,hv⟩

end OMA.Poles.Frame

namespace OMA.Poles

open Classical

variable {V : Type} {G H : SimpleGraph V} {U S T : Set V} {x y z v : V}

private def pieces (G : SimpleGraph V) (U : Set V) :=
  {S : Set V | ClosedIn G U S ∧ (G.induce S).Connected}

lemma piece_eq (h : S ∈ pieces G U) (hx : x ∈ S) : S = part G U x :=
  Set.Subset.antisymm (fun _ hy => ⟨S,h.1.1,h.2,hx,hy⟩) (h.1.step hx)

lemma part_piece [Finite V] (G : SimpleGraph V) (hx : x ∈ U) : part G U x ∈ pieces G U :=
  ⟨part_closed _ _ _,part_conn _ hx⟩

lemma pieces_image {e : V ≃ V} (h : OnSet G H e U) :
    Set.BijOn (Set.image e) (pieces G U) (pieces H (e '' U)) := by
  have aux (T : Set V) : T ∈ pieces G U ↔ e '' T ∈ pieces H (e '' U) := by
    constructor
    · intro k
      exact ⟨(closed_image h).mp k.1,(h.mono k.1.1).iso.some.connected_iff.mp k.2⟩
    · intro k
      have c := (closed_image h).mpr k.1
      exact ⟨c,(h.mono c.1).iso.some.connected_iff.mpr k.2⟩
  refine ⟨fun _ hx => (aux _).mp hx,(Set.image_injective.mpr e.injective).injOn,?_⟩
  intro T ht
  obtain ⟨S,rfl⟩ := (Equiv.Set.congr e).surjective T
  exact ⟨S,(aux _).mpr ht,rfl⟩

lemma Stay.piece [Finite V] (k : Stay G U v) (hv : v ∈ U) (h : S ∈ pieces G U) :
    S \ {v} ∈ pieces G (U \ {v}) := by
  by_cases hs : v ∈ S
  · obtain ⟨x,hx,he,f⟩ := k
    have hx' : x ∈ U \ {v} := ⟨hx,he.ne'⟩
    have hxS : x ∈ S := h.1.2 _ hs _ hx he
    let R := part G (U \ {v}) x
    have sub : R ⊆ S \ {v} := (h.1.cut v).step (x := x) ⟨hxS,he.ne'⟩
    have cl : ClosedIn G U (insert v R) := by
      refine ⟨Set.insert_subset hv (sub.trans (Set.sdiff_subset.trans h.1.1)),?_⟩
      intro a ha b hb hab
      by_cases bv : b = v
      · exact Or.inl bv
      rcases ha with ha | ha
      · rw [ha] at hab
        exact Or.inr (f b hb hab)
      · exact Or.inr (part_edge ha ⟨hb,bv⟩ hab)
    have full : S ⊆ insert v R := by
      rw [piece_eq h hs]
      exact cl.step (Set.mem_insert _ _)
    have eq : S \ {v} = R :=
      Set.Subset.antisymm (fun _ hy => (full hy.1).resolve_left hy.2) sub
    rw [eq]
    exact part_piece G hx'
  · refine ⟨h.1.cut v,?_⟩
    rw [Set.sdiff_singleton_eq_self hs]
    exact h.2

lemma Stay.pieces_bij [Finite V] (k : Stay G U v) (hv : v ∈ U) :
    Set.BijOn (fun S => S \ {v}) (pieces G U) (pieces G (U \ {v})) := by
  refine ⟨fun _ h => k.piece hv h, fun _ h _ t => erase_inj k.nbr h.1 t.1,?_⟩
  intro T ht
  obtain ⟨x,hx⟩ := conn_nonempty ht.2
  have hu := ht.1.1 hx
  have m := part_piece G hu.1
  have n := k.piece hv m
  exact ⟨_,m,(piece_eq n (x := x) ⟨self_part _ hu.1,hu.2⟩).trans (piece_eq ht hx).symm⟩

lemma bij_sum {I J : Type} [Fintype I] [Fintype J] {X : Set I} {Y : Set J} {e : I → J}
    (he : Set.BijOn e X Y) {f : I → ℚ} {g : J → ℚ}
    (h : ∀ i ∈ X, f i = g (e i)) :
    ∑ i ∈ X.toFinset, f i = ∑ j ∈ Y.toFinset, g j := by
  apply Finset.sum_bij (fun i _ => e i)
  · intro i hi
    exact Set.mem_toFinset.mpr (he.1 (Set.mem_toFinset.mp hi))
  · intro i hi j hj
    exact he.2.1 (Set.mem_toFinset.mp hi) (Set.mem_toFinset.mp hj)
  · intro j hj
    obtain ⟨i,hi,hij⟩ := he.2.2 (Set.mem_toFinset.mp hj)
    exact ⟨i,Set.mem_toFinset.mpr hi,hij⟩
  exact fun i hi => h i (Set.mem_toFinset.mp hi)

namespace Frame
variable [Fintype V] {A B : Frame V}

lemma total_pieces (A : Frame V) (U : Set V) (P : Test V) :
    ∑ S ∈ (pieces A.g U).toFinset, A.total S P = A.total U P := by
  unfold total
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  by_cases k : A.occ U P T = 0
  · rw [k]
    apply Finset.sum_eq_zero
    intro S hs
    have cs : S ∈ pieces A.g U := Set.mem_toFinset.mp hs
    by_contra n
    obtain ⟨sub,hc,cp⟩ := occ_good n
    simp [occ,sub.trans cs.1.1,hc,cp] at k
  obtain ⟨sub,hc,cp⟩ := occ_good k
  obtain ⟨x,hx⟩ := conn_nonempty hc
  have m := part_piece A.g (sub hx)
  have incl : T ⊆ part A.g U x := fun _ hy => ⟨T,sub,hc,hx,hy⟩
  rw [Finset.sum_eq_single_of_mem _ (Set.mem_toFinset.mpr m)]
  · simp [occ,sub,incl,hc,cp]
  · intro S hS ne
    by_contra n
    exact ne (piece_eq (Set.mem_toFinset.mp hS) ((occ_good n).1 hx))

end Frame
end OMA.Poles

namespace OMA.Poles.Frame

open Classical

variable {V : Type} {A B : Frame V} {U S T : Set V} {v : V}

private def goodSet (A : Frame V) (U : Set V) := {v | A.Good U v}

lemma good_image {e : V ≃ V} (h : A.Fits B e U) :
    e '' A.goodSet U = B.goodSet (e '' U) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact Good.image hx h
  · intro y hy
    have k := Good.image hy h.invert
    exact ⟨e.symm y,show A.Good U (e.symm y) by simpa using k,e.apply_symm_apply _⟩

lemma good_flip (A : Frame V) (U : Set V) : A.flip.goodSet U = A.goodSet U :=
  Set.ext (fun _ => ⟨fun h => Good.rev h,fun h => Good.rev h⟩)

private abbrev Rule (V : Type) := Frame V → Set V → Set V → ℚ

private structure Invariant (f : Rule V) : Prop where
  rev : ∀ A S T, f A.flip S T = f A S T
  iso : ∀ {A B : Frame V} {e : V ≃ V} {S T : Set V}, A.Fits B e (S ∪ T) →
    f A S T = f B (e '' S) (e '' T)

variable [Fintype V] {f g : Rule V}

private noncomputable def combine (f g : Rule V) (n : ℕ) (A : Frame V) (S T : Set V) : ℚ :=
  (f A S T - ∑ v ∈ (A.goodSet (S ∪ T)).toFinset, g A (S \ {v}) (T \ {v})) /
    ((n : ℚ) - ((A.goodSet (S ∪ T)).ncard : ℚ))

lemma Invariant.combine (hf : Invariant f) (hg : Invariant g) (n : ℕ) :
    Invariant (Frame.combine f g n) := by
  constructor
  · intro A S T
    simp only [Frame.combine,hf.rev,hg.rev,good_flip]
  · intro A B e S T h
    have he : e '' A.goodSet (S ∪ T) = B.goodSet (e '' S ∪ e '' T) := by
      rw [good_image h,Set.image_union]
    have bij : Set.BijOn e (A.goodSet (S ∪ T)) (B.goodSet (e '' S ∪ e '' T)) :=
      ⟨fun _ hv => he ▸ Set.mem_image_of_mem _ hv,e.injective.injOn,he.ge⟩
    unfold Frame.combine
    rw [hf.iso h,bij.ncard_eq]
    congr 2
    apply bij_sum bij
    intro v _
    rw [hg.iso (e := e) (A := A) (B := B)
      (S := S \ {v}) (T := T \ {v}) (h.mono (Set.union_subset_union Set.sdiff_subset Set.sdiff_subset)),
      Set.image_sdiff e.injective,Set.image_sdiff e.injective,Set.image_singleton]

private def Equation (f g : Rule V) (n m : ℕ) : Prop :=
  ∀ (A : Frame V) (S T : Set V), (S ∪ T).ncard < m → (A.goodSet (S ∪ T)).ncard < n →
    f A S T = ((n : ℚ) - ((A.goodSet (S ∪ T)).ncard : ℚ)) * g A S T +
      ∑ v ∈ (A.goodSet (S ∪ T)).toFinset, g A (S \ {v}) (T \ {v})

lemma correct_aux (hf : Invariant f) (n m : ℕ) :
    ∃ g, Invariant g ∧ Equation f g n m := by
  induction m with
  | zero =>
    exact ⟨f,hf,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    obtain ⟨g,hg,r⟩ := ih
    let k : Rule V := fun A S T =>
      if (S ∪ T).ncard < m then g A S T else combine f g n A S T
    have c := hf.combine hg n
    have inv : Invariant k := by
      constructor
      · intro A S T
        simp only [k,hg.rev,c.rev]
      · intro A B e S T h
        simp only [k,← Set.image_union,Set.ncard_image_of_injective _ e.injective,
          hg.iso h,c.iso h]
    refine ⟨k,inv,?_⟩
    intro A S T hm hn
    have s : ∑ v ∈ (A.goodSet (S ∪ T)).toFinset, k A (S \ {v}) (T \ {v}) =
        ∑ v ∈ (A.goodSet (S ∪ T)).toFinset, g A (S \ {v}) (T \ {v}) := by
      apply Finset.sum_congr rfl
      intro v hv
      have hv' : v ∈ A.goodSet (S ∪ T) := Set.mem_toFinset.mp hv
      have eq := Set.ncard_sdiff_singleton_add_one hv'.1 (Set.toFinite _)
      have hl : (S \ {v} ∪ T \ {v}).ncard < m := by
        rw [← Set.union_sdiff_distrib]
        omega
      exact if_pos hl
    rw [s]
    by_cases l : (S ∪ T).ncard < m
    · simpa only [k,if_pos l] using r A S T l hn
    have hne : (n : ℚ) - ((A.goodSet (S ∪ T)).ncard : ℚ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast hn.ne')
    simp only [k,if_neg l,combine,mul_div_cancel₀ _ hne,sub_add_cancel]

private noncomputable def evaluate (f : Rule V) (A : Frame V) (U : Set V) : ℚ :=
  ∑ S ∈ (pieces A.g U).toFinset, ∑ T ∈ (pieces A.g U).toFinset, f A S T

lemma eval_image (hf : Invariant f) {e : V ≃ V} (h : A.Fits B e U) :
    evaluate f A U = evaluate f B (e '' U) := by
  unfold evaluate
  apply bij_sum (pieces_image h.edges)
  intro S hs
  apply bij_sum (pieces_image h.edges)
  intro T ht
  exact hf.iso (h.mono (Set.union_subset hs.1.1 ht.1.1))

lemma eval_flip (hf : Invariant f) (A : Frame V) (U : Set V) :
    evaluate f A.flip U = evaluate f A U := by
  simp only [evaluate,hf.rev,show A.flip.g = A.g from rfl]

lemma eval_delete (g : Rule V) (h : A.Good U v) :
    evaluate g A (U \ {v}) = ∑ S ∈ (pieces A.g U).toFinset, ∑ T ∈ (pieces A.g U).toFinset,
      g A (S \ {v}) (T \ {v}) := by
  symm
  apply bij_sum (h.2.1.pieces_bij h.1)
  intro S _
  exact bij_sum (h.2.1.pieces_bij h.1) (fun _ _ => rfl)

omit [Fintype V] in
lemma outside_good (h : A.Separated U) (hs : S ∈ pieces A.g U) (ht : T ∈ pieces A.g U) :
    ∃ v ∈ A.goodSet U, v ∉ S ∪ T := by
  obtain ⟨x,hx⟩ := conn_nonempty hs.2
  obtain ⟨y,hy⟩ := conn_nonempty ht.2
  obtain ⟨v,hv,k,l⟩ := h x (hs.1.1 hx) y (ht.1.1 hy)
  rw [piece_eq hs hx,piece_eq ht hy]
  exact ⟨v,hv,fun he => he.elim k l⟩

lemma recovery_piece (h : A.Separated U) (l : A.Live U)
    (r : Equation f g (A.goodSet U).ncard (Fintype.card V + 1))
    (hs : S ∈ pieces A.g U) (ht : T ∈ pieces A.g U) :
    f A S T = ∑ v ∈ (A.goodSet U).toFinset, g A (S \ {v}) (T \ {v}) := by
  let X := A.goodSet (S ∪ T)
  let Y := A.goodSet U
  have c := hs.1.union ht.1
  have inc : X ⊆ Y := fun _ hv => (good_closed l c hv.1).mp hv
  obtain ⟨v,hv,hn⟩ := outside_good h hs ht
  have lt : X.ncard < Y.ncard :=
    Set.ncard_lt_ncard ⟨inc,fun f => hn (show A.Good (S ∪ T) v from f hv).1⟩
  have sm : (S ∪ T).ncard < Fintype.card V + 1 := by
    have := Set.ncard_le_ncard (Set.subset_univ (S ∪ T))
    rw [Set.ncard_univ,Nat.card_eq_fintype_card] at this
    omega
  rw [r A S T sm lt]
  have bij : (Y \ X).toFinset ∪ X.toFinset = Y.toFinset := by
    ext x
    simp only [Finset.mem_union,Set.mem_toFinset,Set.mem_sdiff]
    exact ⟨fun h => h.elim And.left (fun k => inc k),
      fun h => (Classical.em (x ∈ X)).elim Or.inr (fun k => Or.inl ⟨h,k⟩)⟩
  have dis : Disjoint (Y \ X).toFinset X.toFinset := by
    rw [Finset.disjoint_left]
    simp
  change _ = ∑ v ∈ Y.toFinset, _
  rw [← bij,Finset.sum_union dis]
  apply congrArg (· + ∑ v ∈ X.toFinset, g A (S \ {v}) (T \ {v}))
  have hn' : ∀ w ∈ (Y \ X).toFinset, w ∉ S ∪ T := by
    intro w hw k
    obtain ⟨a,b⟩ := Set.mem_toFinset.mp hw
    exact b ((good_closed l c k).mpr a)
  have q : ∑ w ∈ (Y \ X).toFinset, g A (S \ {w}) (T \ {w}) =
      ∑ _w ∈ (Y \ X).toFinset, g A S T := by
    apply Finset.sum_congr rfl
    intro w hw
    have ns : w ∉ S := fun e => hn' w hw (Or.inl e)
    have nt : w ∉ T := fun e => hn' w hw (Or.inr e)
    rw [Set.sdiff_singleton_eq_self ns, Set.sdiff_singleton_eq_self nt]
  rw [q, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card',
    Set.ncard_sdiff inc,Nat.cast_sub lt.le]

lemma recover (h : A.Separated U) (l : A.Live U)
    (r : Equation f g (A.goodSet U).ncard (Fintype.card V + 1)) :
    evaluate f A U = ∑ v ∈ (A.goodSet U).toFinset, evaluate g A (U \ {v}) := by
  have step (v : V) (hv : v ∈ (A.goodSet U).toFinset) := eval_delete g
    (show v ∈ A.goodSet U from Set.mem_toFinset.mp hv)
  rw [Finset.sum_congr rfl step,Finset.sum_comm]
  unfold evaluate
  apply Finset.sum_congr rfl
  intro S hs
  rw [Finset.sum_comm (s := (A.goodSet U).toFinset)]
  apply Finset.sum_congr rfl
  exact fun T ht => recovery_piece h l r (Set.mem_toFinset.mp hs) (Set.mem_toFinset.mp ht)

end OMA.Poles.Frame

namespace OMA.Poles.Frame

open Classical

variable {V : Type} [Fintype V] {A B : Frame V} {σ : V ≃ V}

private structure Selected (A B : Frame V) (σ : V ≃ V) : Prop where
  bij : Set.BijOn σ (A.goodSet A.out) (B.goodSet B.out)
  cards : ∀ v ∈ A.goodSet A.out, A.Paired B v (σ v)

lemma Paired.eval {v w : V} (h : A.Paired B v w) {f : Rule V} (hf : Invariant f) :
    evaluate f A (A.out \ {v}) = evaluate f B (B.out \ {w}) := by
  obtain ⟨e,h⟩ := h
  rcases h with h | h
  · rw [eval_image hf h.fit, Set.image_sdiff e.injective, h.out_eq, Set.image_singleton, h.at_v]
  · rw [eval_image hf h.fit, Set.image_sdiff e.injective, h.out_eq, Set.image_singleton, h.at_v,
      flip_out, eval_flip hf]

lemma Selected.eval (h : A.Selected B σ) (sa : A.Separated A.out) (sb : B.Separated B.out)
    (la : A.Live A.out) (lb : B.Live B.out) {f : Rule V} (hf : Invariant f) :
    evaluate f A A.out = evaluate f B B.out := by
  obtain ⟨g,hg,r⟩ := correct_aux hf (A.goodSet A.out).ncard (Fintype.card V + 1)
  rw [recover sa la r]
  rw [h.bij.ncard_eq] at r
  rw [recover sb lb r]
  exact bij_sum h.bij (fun v hv => (h.cards v hv).eval hg)

private noncomputable def diag (P : Test V) : Rule V :=
  fun A S T => if S = T then A.total S P + A.flip.total S P else 0

private noncomputable def cross (P Q : Test V) : Rule V :=
  fun A S T => A.total S P * A.total T Q + A.flip.total S P * A.flip.total T Q

lemma inv_diag (P : Test V) : Invariant (diag P) := by
  constructor
  · intro A S T
    unfold diag
    split
    · exact add_comm _ _
    rfl
  · intro A B e S T h
    have r : A.Copy S B (e '' S) := ⟨e,rfl,h.mono Set.subset_union_left⟩
    have s : A.flip.Copy S B.flip (e '' S) := ⟨e,rfl,h.reverse.mono Set.subset_union_left⟩
    simp only [diag,Set.image_eq_image e.injective,r.total_eq,s.total_eq]

lemma inv_cross (P Q : Test V) : Invariant (cross P Q) := by
  constructor
  · intro A S T
    exact add_comm _ _
  · intro A B e S T h
    have r : A.Copy S B (e '' S) := ⟨e,rfl,h.mono Set.subset_union_left⟩
    have s : A.flip.Copy S B.flip (e '' S) := ⟨e,rfl,h.reverse.mono Set.subset_union_left⟩
    have t : A.Copy T B (e '' T) := ⟨e,rfl,h.mono Set.subset_union_right⟩
    have u : A.flip.Copy T B.flip (e '' T) := ⟨e,rfl,h.reverse.mono Set.subset_union_right⟩
    rw [cross,cross,r.total_eq,s.total_eq,t.total_eq,u.total_eq]

lemma diag_sum (A : Frame V) (P : Test V) :
    evaluate (diag P) A A.out = A.total A.out P + A.flip.total A.flip.out P := by
  have step (S : Set V) (hs : S ∈ (pieces A.g A.out).toFinset) :
      ∑ T ∈ (pieces A.g A.out).toFinset, diag P A S T =
        A.total S P + A.flip.total S P := by simp [diag,hs]
  rw [evaluate,Finset.sum_congr rfl step, Finset.sum_add_distrib, total_pieces, flip_out]
  exact congrArg (A.total A.out P + ·) (total_pieces A.flip A.out P)

lemma cross_sum (A : Frame V) (P Q : Test V) :
    evaluate (cross P Q) A A.out =
      A.total A.out P * A.total A.out Q + A.flip.total A.flip.out P * A.flip.total A.flip.out Q := by
  rw [flip_out, ← total_pieces A A.out P, ← total_pieces A A.out Q,
    ← total_pieces A.flip A.out P, ← total_pieces A.flip A.out Q]
  simp only [evaluate,cross,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  rfl

theorem Selected.iso (h : A.Selected B σ) (sa : A.Separated A.out) (sb : B.Separated B.out)
    (la : A.Live A.out) (lb : B.Live B.out) (ha : A.a ≠ A.b) (hb : B.a ≠ B.b)
    (he : B.g.Adj B.a B.b ↔ A.g.Adj A.a A.b) : Nonempty (A.g ≃g B.g) := by
  have eq (P : Test V) := h.eval sa sb la lb (inv_diag P)
  have prod (P Q : Test V) := h.eval sa sb la lb (inv_cross P Q)
  simp only [diag_sum] at eq
  simp only [cross_sum] at prod
  rcases two_orders _ _ _ _ eq prod with k | k
  · exact iso_of_totals ha hb he k
  · exact iso_of_totals (B := B.flip) ha hb.symm ((B.g.adj_comm _ _).trans he) k

end OMA.Poles.Frame

namespace OMA.Poles

open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1

variable {V : Type} {G H : SimpleGraph V} {U S T : Set V} {a b c d v : V} {k : ℕ}

private def Thin (G : SimpleGraph V) (k : ℕ) (U : Set V) :=
  ∀ X ⊆ U, (G.induce X).Connected → X.ncard ≤ k

lemma Thin.mono (h : Thin G k U) (hs : S ⊆ U) : Thin G k S :=
  fun X hx => h X (hx.trans hs)

lemma Thin.pull {e : V ≃ V} (h : Thin H k (e '' U)) (he : OnSet G H e U) :
    Thin G k U := by
  intro X hx cX
  have m := h _ (Set.image_mono hx) ((he.mono hx).iso.some.connected_iff.mp cX)
  rw [Set.ncard_image_of_injective _ e.injective] at m
  exact m

lemma Thin.push {e : V ≃ V} (h : Thin G k U) (he : OnSet G H e U) :
    Thin H k (e '' U) := by
  refine Thin.pull (e := e.symm) ?_ he.inverse
  simpa using h

lemma Thin.part_le [Finite V] (h : Thin G k U) (x : V) : (part G U x).ncard ≤ k := by
  by_cases hx : x ∈ U
  · exact h _ part_sub (part_conn G hx)
  have e : part G U x = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    (fun _ hz => hx (part_sub (part_rev hz)))
  simp [e]

lemma part_anchor (ha : a ∈ U) (_hy : b ∈ U) (h : ∃ z ∈ part G S b, G.Adj a z)
    (s : part G S b ⊆ U) [Finite V] : b ∈ part G U a := by
  obtain ⟨z,hz,e⟩ := h
  have hS := part_sub (part_rev hz)
  have p : z ∈ part G U b := ⟨_,s,part_conn G hS,self_part _ hS,hz⟩
  exact part_rev (part_edge p ha e.symm)

namespace Frame

variable {A B : Frame V} {r : ℕ}

private def OpenCard (A : Frame V) (v : V) (r : ℕ) : Prop :=
  ∃ E : Set V, E.ncard ≤ r ∧
    ∀ x ∈ A.out \ {v}, x ∉ E →
      (∃ y ∈ part A.g (A.out \ {v}) x, A.g.Adj A.a y) ∧
      ∃ y ∈ part A.g (A.out \ {v}) x, A.g.Adj A.b y

lemma OpenCard.rev (h : A.OpenCard v r) : A.flip.OpenCard v r := by
  obtain ⟨E,hE,m⟩ := h
  unfold OpenCard
  rw [flip_out]
  exact ⟨E,hE,fun _ hx k => (m _ hx k).symm⟩

private def Bypass (A : Frame V) (v : V) : Prop :=
  ∀ c ∈ A.out, ∀ d ∈ A.out, A.b ∈ part A.g (rest c d v) A.a

lemma Bypass.edge (hv : v ∈ A.out) (he : A.g.Adj A.a A.b) : A.Bypass v := by
  intro c hc d hd
  exact part_edge (self_part _ (show A.a ∈ rest c d v from ⟨⟨hc.1.symm,hd.1.symm⟩,hv.1.symm⟩))
    ⟨⟨hc.2.symm,hd.2.symm⟩,hv.2.symm⟩ he

lemma Good.openCard (h : A.Good A.out v) : A.OpenCard v 0 :=
  ⟨∅,by simp,fun _ hx _ => h.2.2 _ hx⟩

lemma Good.bypass [Finite V] (h : A.Good A.out v) (t : A.Tri) : A.Bypass v := by
  intro c hc d hd
  obtain ⟨x,hx,ns⟩ := t _ _ part_sub part_sub (part_conn A.g hc) (part_conn A.g hd)
  have w : ∃ z ∈ A.out \ {v}, z ∉ part A.g A.out c ∪ part A.g A.out d := by
    by_cases xv : x = v
    · subst x
      obtain ⟨y,hy,e⟩ := h.2.1.nbr
      refine ⟨y,⟨hy,e.ne'⟩,?_⟩
      rintro (k | k)
      · exact ns (Or.inl (part_edge k h.1 e.symm))
      · exact ns (Or.inr (part_edge k h.1 e.symm))
    exact ⟨x,⟨hx,xv⟩,ns⟩
  obtain ⟨z,hz,n⟩ := w
  have inc : part A.g (A.out \ {v}) z ⊆ rest c d v := by
    intro y hy
    have k := part_rev (part_mono _ _ Set.sdiff_subset hy)
    exact ⟨⟨fun i => n (Or.inl (by rw [← i]; exact k)),
      fun i => n (Or.inr (by rw [← i]; exact k))⟩,(part_sub hy).2⟩
  have hz' := inc (self_part _ hz)
  have ha : A.a ∈ rest c d v := ⟨⟨hc.1.symm,hd.1.symm⟩,h.1.1.symm⟩
  have hb : A.b ∈ rest c d v := ⟨⟨hc.2.symm,hd.2.symm⟩,h.1.2.symm⟩
  exact part_trans (part_anchor ha hz' (h.2.2 z hz).1 inc)
    (part_rev (part_anchor hb hz' (h.2.2 z hz).2 inc))

variable [Fintype V]

lemma shared_bound (ab : A.a ≠ A.b) (h : Thin A.g k A.out) (hv : v ∈ A.out)
    (live : A.OpenCard v r) (hd : d ∈ A.out)
    (q : Thin A.g k (rest A.a d v)) :
    Fintype.card V ≤ 2 * k + r + 2 := by
  obtain ⟨E,hE,l⟩ := live
  let P := part A.g (A.out \ {v}) d
  let Q := part A.g (rest A.a d v) A.b
  have bp : A.b ∈ rest A.a d v := ⟨⟨ab.symm,hd.2.symm⟩,hv.2.symm⟩
  have s : ∀ z, z ∈ P ∨ z ∈ Q ∨ z ∈ E ∪ {A.a,v} := by
    intro z
    by_cases za : z = A.a
    · exact Or.inr (Or.inr (Or.inr (Or.inl za)))
    by_cases zb : z = A.b
    · subst z
      exact Or.inr (Or.inl (self_part _ bp))
    by_cases zv : z = v
    · exact Or.inr (Or.inr (Or.inr (Or.inr zv)))
    by_cases ze : z ∈ E
    · exact Or.inr (Or.inr (Or.inl ze))
    by_cases zp : z ∈ P
    · exact Or.inl zp
    have zu : z ∈ A.out \ {v} := ⟨⟨za,zb⟩,zv⟩
    have inc : part A.g (A.out \ {v}) z ⊆ rest A.a d v := by
      intro x hx
      have m := part_sub hx
      have xd : x ≠ d := fun i => zp (part_rev (show d ∈ part A.g (A.out \ {v}) z by
        rw [← i]; exact hx))
      exact ⟨⟨m.1.1,xd⟩,m.2⟩
    exact Or.inr (Or.inl (part_anchor bp (inc (self_part _ zu)) (l _ zu ze).2 inc))
  have p : P.ncard ≤ k := (h.mono Set.sdiff_subset).part_le d
  have q' : Q.ncard ≤ k := q.part_le A.b
  have e := Set.ncard_union_le E {A.a,v}
  rw [Set.ncard_pair hv.1.symm] at e
  have := cover_size s
  omega

end Frame
end OMA.Poles

namespace OMA.Poles
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1

variable {V : Type} [Fintype V] {A : Frame V} {k : ℕ} {c d v : V}

lemma Thin.three (h : Thin A.g k A.out) (ab : A.a ≠ A.b)
    (hn : 2*k + 3 ≤ Fintype.card V) : A.Tri := by
  intro S T hs ht cs ct
  have m1 := h _ hs cs
  have m2 := h _ ht ct
  have m := Set.ncard_union_le S T
  have n : A.out.ncard + 2 = Fintype.card V := away_count ab
  apply (Set.ncard_pos (Set.toFinite _)).mp
  rw [Set.ncard_sdiff (Set.union_subset hs ht)]
  omega

lemma Frame.pivotal (conn : Bicon A.g) (ab : A.a ≠ A.b)
    (h : Thin A.g k A.out) (hn : 2*k + 4 ≤ Fintype.card V) (hv : v ∈ A.out)
    (hc : c ∈ A.out) (hd : d ∈ A.out) (cd : c ≠ d)
    (q : Thin A.g k (rest c d v)) : A.b ∈ part A.g (rest c d v) A.a := by
  let W := part A.g (rest c d v) A.a ∪ part A.g (rest c d v) A.b
  have sm : W.ncard ≤ 2*k := by
    have n := Set.ncard_union_le (part A.g (rest c d v) A.a) (part A.g (rest c d v) A.b)
    have := q.part_le A.a
    have := q.part_le A.b
    unfold W
    omega
  have big : 2*k < (rest c d v).ncard := by
    have m := away_count cd
    have i : Away c d ⊆ rest c d v ∪ {v} := by
      intro x hx
      by_cases e : x = v
      · exact Or.inr e
      · exact Or.inl ⟨hx,e⟩
    have j := (Set.ncard_le_ncard i).trans (Set.ncard_union_le _ _)
    rw [Set.ncard_singleton] at j
    omega
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp
    (show ¬ rest c d v ⊆ W from fun e => big.not_ge ((Set.ncard_le_ncard e).trans sm))
  have aa : A.a ∈ rest c d v := ⟨⟨hc.1.symm,hd.1.symm⟩,hv.1.symm⟩
  have bb : A.b ∈ rest c d v := ⟨⟨hc.2.symm,hd.2.symm⟩,hv.2.symm⟩
  have xx : x ∈ A.out := by
    refine ⟨fun i => nx (Or.inl ?_),fun i => nx (Or.inr ?_)⟩
    · rw [i]; exact self_part _ aa
    · rw [i]; exact self_part _ bb
  let X := part A.g A.out x
  have f : (c ∈ X ∨ d ∈ X) ∧ (c ∈ X ∨ v ∈ X) ∧ (d ∈ X ∨ v ∈ X) :=
    exits_two conn hc hd hv hx (fun e => nx (Or.inl e)) (fun e => nx (Or.inr e))
  have extra : ∃ y ∈ A.out, (c ∈ X ∨ c = y) ∧ (d ∈ X ∨ d = y) ∧ (v ∈ X ∨ v = y) := by
    by_cases k1 : c ∈ X
    · by_cases k2 : d ∈ X
      · exact ⟨v,hv,Or.inl k1,Or.inl k2,Or.inr rfl⟩
      exact ⟨d,hd,Or.inl k1,Or.inr rfl,Or.inl (f.2.2.resolve_left k2)⟩
    exact ⟨c,hc,Or.inr rfl,Or.inl (f.1.resolve_left k1),Or.inl (f.2.1.resolve_left k1)⟩
  obtain ⟨y,hy,cc,dd,vv⟩ := extra
  obtain ⟨z,hz,nz⟩ := Thin.three (A := A) h ab (by omega) _ _ part_sub part_sub
    (part_conn A.g xx) (part_conn A.g hy)
  have miss (p : V) (hp : p ∈ X ∨ p = y) : p ∉ part A.g A.out z := by
    intro m
    rcases hp with u | rfl
    · exact nz (Or.inl (part_trans u (part_rev m)))
    · exact nz (Or.inr (part_rev m))
  have sub : part A.g A.out z ⊆ rest c d v := by
    intro w hw
    exact ⟨⟨fun i => miss c cc (i ▸ hw),fun i => miss d dd (i ▸ hw)⟩,
      fun i => miss v vv (by rw [← (show w = v from i)]; exact hw)⟩
  have l := live_of_bicon A conn ab z hz
  have zt := sub (self_part _ hz)
  exact part_trans (part_anchor aa zt l.1 sub) (part_rev (part_anchor bb zt l.2 sub))

end OMA.Poles

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A : Frame V} {v c d : V} {k r : ℕ}

lemma pins (conn : Bicon A.g) (ab : A.a ≠ A.b) (hm : 2 ≤ k)
    (hn : 2 * k + r + 3 ≤ Fintype.card V) (h : Thin A.g k A.out)
    (hv : v ∈ A.out) (live : A.OpenCard v r) (keep : A.Bypass v ∨ 2*k+4 ≤ Fintype.card V)
    (cd : c ≠ d) (q : Thin A.g k (rest c d v)) : SamePair A.a A.b c d := by
  have hf : Thin A.flip.g k A.flip.out := by rw [flip_out]; exact h
  have hv' : v ∈ A.flip.out := ⟨hv.2,hv.1⟩
  have q' : Thin A.g k (rest d c v) := by rw [rest_comm]; exact q
  have upper := (show ¬ Fintype.card V ≤ 2*k+r+2 by omega)
  by_cases ca : c = A.a
  · subst c
    by_cases db : d = A.b
    · exact Or.inl ⟨rfl,db.symm⟩
    exact (upper (shared_bound ab h hv live ⟨cd.symm,db⟩ q)).elim
  by_cases cb : c = A.b
  · subst c
    by_cases da : d = A.a
    · exact Or.inr ⟨da.symm,rfl⟩
    exact (upper (shared_bound (A := A.flip) ab.symm hf hv' live.rev ⟨cd.symm,da⟩ q)).elim
  by_cases da : d = A.a
  · subst d
    exact (upper (shared_bound ab h hv live ⟨ca,cb⟩ q')).elim
  by_cases db : d = A.b
  · subst d
    exact (upper (shared_bound (A := A.flip) ab.symm hf hv' live.rev ⟨cb,ca⟩ q')).elim
  have hc : c ∈ A.out := ⟨ca,cb⟩
  have hd : d ∈ A.out := ⟨da,db⟩
  have reach : A.b ∈ part A.g (rest c d v) A.a :=
    keep.elim (fun p => p _ hc _ hd) (fun m => pivotal conn ab h m hv hc hd cd q)
  have inc : part A.g (rest c d v) A.b ⊆ part A.g (rest c d v) A.a :=
    fun _ hy => part_trans reach hy
  exfalso
  apply disjoint_bound conn hm (fun x _ => h.part_le x) hv hc hd
  rw [Set.union_eq_self_of_subset_right inc]
  have := q.part_le A.a
  omega

end OMA.Poles.Frame

namespace OMA.Poles.Frame
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1

variable {V : Type} {A B : Frame V} {σ : V ≃ V} {k r : ℕ} {v w : V}

private structure Links (A B : Frame V) (σ : V ≃ V) : Prop where
  ca : Bicon A.g
  cb : Bicon B.g
  ab : A.a ≠ A.b
  cd : B.a ≠ B.b
  same : ∃ e : V ≃ V, e '' A.out = B.out ∧ OnSet A.g B.g e A.out
  cards : ∀ v, ∃ e : V ≃ V, e v = σ v ∧ OnSet A.g B.g e {x | x ≠ v}

lemma Links.symm (l : A.Links B σ) : B.Links A σ.symm := by
  obtain ⟨e,he,h⟩ := l.same
  refine ⟨l.cb,l.ca,l.cd,l.ab,⟨e.symm,?_,?_⟩,?_⟩
  · rw [← he]
    simp
  · rw [← he]
    exact h.inverse
  · intro w
    obtain ⟨d,m,h⟩ := l.cards (σ.symm w)
    rw [σ.apply_symm_apply] at m
    refine ⟨d.symm,(d.symm_apply_eq).mpr m.symm,h.inverse.mono ?_⟩
    intro x hx
    exact ⟨d.symm x,fun k => hx ((d.symm_apply_eq.mp k).trans m), d.apply_symm_apply _⟩

lemma links_exist (A : Frame V) {H : SimpleGraph V} (conn : Bicon A.g) (conn' : Bicon H)
    (ab : A.a ≠ A.b) (hd : SameDeck A.g H) :
    ∃ (B : Frame V) (σ : V ≃ V), B.g = H ∧ A.Links B σ := by
  obtain ⟨σ,h⟩ := hd
  obtain ⟨e,_,he⟩ := extendCard (h A.a)
  exact ⟨⟨H,e A.a,e A.b⟩,σ,rfl,conn,conn',ab,e.injective.ne ab,
    ⟨e,away_image _ _ _,he.mono (fun _ hu => hu.1)⟩,fun v => extendCard (h v)⟩

lemma Links.thin (l : A.Links B σ) (h : Thin A.g k A.out) : Thin B.g k B.out := by
  obtain ⟨e,eq,he⟩ := l.same
  rw [← eq]
  exact h.push he

lemma Links.tri (l : A.Links B σ) (t : A.Tri) : B.Tri := by
  obtain ⟨e,eq,he⟩ := l.same
  intro S T hS hT cS cT
  rw [← eq] at hS hT ⊢
  have m (X : Set V) (hx : X ⊆ e '' A.out) : e.symm '' X ⊆ A.out := by
    have h := Set.image_mono (f := e.symm) hx
    simpa using h
  obtain ⟨x,hx,k⟩ := t _ _ (m S hS) (m T hT)
    ((he.inverse.mono hS).iso.some.connected_iff.mp cS)
    ((he.inverse.mono hT).iso.some.connected_iff.mp cT)
  refine ⟨e x,Set.mem_image_of_mem _ hx,?_⟩
  rintro (s | s)
  · exact k (Or.inl ⟨e x,s,e.symm_apply_apply _⟩)
  · exact k (Or.inr ⟨e x,s,e.symm_apply_apply _⟩)

variable [Fintype V]

lemma Links.align (l : A.Links B σ) (hm : 2 ≤ k)
    (hn : 2*k + r + 3 ≤ Fintype.card V) (h : Thin A.g k A.out)
    (hv : v ∈ A.out) (m : A.OpenCard v r) (keep : A.Bypass v ∨ 2*k+4 ≤ Fintype.card V)
    {e : V ≃ V} (he : OnSet A.g B.g e {x | x ≠ v}) :
    SamePair (e A.a) (e A.b) B.a B.b := by
  have q : Thin A.g k (rest (e.symm B.a) (e.symm B.b) v) := by
    refine Thin.pull (e := e) ?_ (he.mono (fun _ hx => hx.2))
    rw [rest_image,e.apply_symm_apply,e.apply_symm_apply]
    exact (l.thin h).mono Set.sdiff_subset
  rcases pins l.ca l.ab hm hn h hv m keep (e.symm.injective.ne l.cd) q with
    ⟨i,j⟩ | ⟨i,j⟩
  · exact Or.inl ⟨e.eq_symm_apply.mp i,e.eq_symm_apply.mp j⟩
  · exact Or.inr ⟨e.eq_symm_apply.mp i,e.eq_symm_apply.mp j⟩

lemma Links.align_good (l : A.Links B σ) (hm : 2 ≤ k)
    (hn : 2*k + 3 ≤ Fintype.card V) (h : Thin A.g k A.out) (t : A.Tri)
    (g : A.Good A.out v) :
    A.Paired B v (σ v) ∧ (B.g.Adj B.a B.b ↔ A.g.Adj A.a A.b) := by
  obtain ⟨e,f,he⟩ := l.cards v
  exact from_unordered g.1 he f (l.align hm (r := 0) hn h g.1 g.openCard (Or.inl (g.bypass t)) he)

lemma Partial.move_good {e : V ≃ V} (p : A.Partial B v w e)
    (hc : blocksCount A.g A.out = blocksCount B.g B.out) (g : A.Good A.out v) :
    B.Good B.out w := by
  have hw : w ∈ B.out := by
    rw [← p.out_eq,← p.at_v]
    exact Set.mem_image_of_mem _ g.1
  have hs : e '' (A.out \ {v}) = B.out \ {w} := by
    rw [Set.image_sdiff e.injective,p.out_eq,Set.image_singleton,p.at_v]
  refine ⟨hw,(stay_iff_blocks hw).mpr ?_,?_⟩
  · rw [← hc,(stay_iff_blocks g.1).mp g.2.1,blocks_image p.fit.edges,hs]
  · rw [← hs]
    exact g.2.2.image p.fit

lemma Links.move_good (l : A.Links B σ) (hm : 2 ≤ k)
    (hn : 2*k + 3 ≤ Fintype.card V) (h : Thin A.g k A.out) (t : A.Tri)
    (g : A.Good A.out v) : B.Good B.out (σ v) := by
  obtain ⟨e,eq,he⟩ := l.same
  have hc : blocksCount A.g A.out = blocksCount B.g B.out := by
    rw [blocks_image he,eq]
  obtain ⟨d,p | p⟩ := (l.align_good hm hn h t g).1
  · exact p.move_good hc g
  · have f : blocksCount A.g A.out = blocksCount B.flip.g B.flip.out := by
      rw [flip_out]
      exact hc
    have m := (p.move_good f g).rev
    rw [flip_out] at m
    exact m

lemma Links.selected (l : A.Links B σ) (hm : 2 ≤ k)
    (hn : 2*k + 3 ≤ Fintype.card V) (h : Thin A.g k A.out) (t : A.Tri) : A.Selected B σ := by
  refine ⟨⟨fun _ hv => l.move_good hm hn h t hv,σ.injective.injOn,?_⟩,
    fun _ hv => (l.align_good hm hn h t hv).1⟩
  intro y hy
  exact ⟨σ.symm y,l.symm.move_good hm hn (l.thin h) (l.tri t) hy,σ.apply_symm_apply y⟩

theorem Links.iso_of_separated (l : A.Links B σ) (hm : 2 ≤ k)
    (hn : 2*k + 3 ≤ Fintype.card V) (h : Thin A.g k A.out)
    (sa : A.Separated A.out) (sb : B.Separated B.out) :
    Nonempty (A.g ≃g B.g) := by
  have t := separated_tri sa
  have n := away_count l.ab
  obtain ⟨x,hx⟩ := (Set.ncard_pos (Set.toFinite (Away A.a A.b))).mp (by omega)
  obtain ⟨v,g,_⟩ := sa x hx x hx
  exact (l.selected hm hn h t).iso sa sb (live_of_bicon A l.ca l.ab) (live_of_bicon B l.cb l.cd)
    l.ab l.cd (l.align_good hm hn h t g).2

end OMA.Poles.Frame

namespace OMA.Poles
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1

variable {V : Type} {G : SimpleGraph V} {U S T : Set V} {a b x y z : V}

private structure Narrow (G : SimpleGraph V) (a b : V) (S : Set V) : Prop where
  closed : ClosedIn G (Away a b) S
  conn : (G.induce S).Connected
  left : ∃ x ∈ S, G.Adj a x
  right : ∃ y ∈ S, G.Adj b y
  minimal : ∀ T ⊆ S, (G.induce T).Connected → (∃ x ∈ T, G.Adj a x) →
    (∃ y ∈ T, G.Adj b y) → S ⊆ T

lemma Narrow.flip (h : Narrow G a b S) : Narrow G b a S :=
  ⟨by rw [away_comm]; exact h.closed,h.conn,h.right,h.left,fun t ht c r l => h.minimal t ht c l r⟩

lemma conn_extend (c : (G.induce S).Connected) (h : (G.induce U).Connected)
    (s : S ⊆ U) (n : ¬ U ⊆ S) :
    ∃ y ∈ U, y ∉ S ∧ (G.induce (S ∪ {y})).Connected ∧ ∃ x ∈ S, G.Adj y x := by
  obtain ⟨x,hx⟩ := conn_nonempty c
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp n
  obtain ⟨p,hp,q,hq,f,e⟩ := part_cross h (s hx) hz hx hz'
  exact ⟨q,hq,f,SimpleGraph.connected_induce_union c.preconnected (conn_single G q).preconnected
    hp (Set.mem_singleton q) e,p,hp,e.symm⟩

lemma Frame.narrow [Finite V] {A : Frame V} (l : A.Live A.out) (hs : S ∈ pieces A.g A.out)
    (none : ∀ v ∈ S, ¬ A.Good A.out v) : Narrow A.g A.a A.b S := by
  obtain ⟨x,hx⟩ := conn_nonempty hs.2
  have m := l x (hs.1.1 hx)
  rw [← piece_eq hs hx] at m
  refine ⟨hs.1,hs.2,m.1,m.2,?_⟩
  intro T ht ct at' bt
  by_contra nt
  let D := {W : Set V | T ⊆ W ∧ W ⊆ S ∧ (A.g.induce W).Connected ∧ ¬ S ⊆ W}
  obtain ⟨W,⟨tw,ws,cw,ns⟩,max⟩ := Set.exists_max_image D Set.ncard (Set.toFinite _)
    ⟨T,Set.Subset.rfl,ht,ct,nt⟩
  obtain ⟨v,hv,nv,cc,u,hu,e⟩ := conn_extend cw hs.2 ws ns
  have f : S ⊆ W ∪ {v} := by
    by_contra nn
    have nw := max (W ∪ {v}) ⟨tw.trans Set.subset_union_left,
      Set.union_subset ws (Set.singleton_subset_iff.mpr hv),cc,nn⟩
    exact (Set.ncard_lt_ncard (s := W) (t := W ∪ {v})
      ⟨Set.subset_union_left,fun h => nv (h (Or.inr rfl))⟩).not_ge nw
  have eq : S \ {v} = W :=
    Set.Subset.antisymm (fun _ h => (f h.1).resolve_right h.2) (Set.subset_sdiff_singleton ws nv)
  apply none v hv
  apply (Frame.good_closed l hs.1 hv).mp
  refine ⟨hv,⟨u,ws hu,e,?_⟩,?_⟩
  · intro y hy ey
    have m : y ∈ W := (f hy).resolve_right ey.ne'
    rw [eq]
    exact ⟨W,Set.Subset.rfl,cw,hu,m⟩
  · rw [eq]
    intro z hz
    obtain ⟨p,hp,ep⟩ := at'
    obtain ⟨q,hq,eq⟩ := bt
    exact ⟨⟨p,⟨W,Set.Subset.rfl,cw,hz,tw hp⟩,ep⟩,
      q,⟨W,Set.Subset.rfl,cw,hz,tw hq⟩,eq⟩

lemma Narrow.coincide (h : Narrow G a b S) (hx : x ∈ S) (ax : G.Adj a x)
    (bx : G.Adj b x) : S = {x} :=
  Set.Subset.antisymm (h.minimal _ (Set.singleton_subset_iff.mpr hx) (conn_single _ _)
    ⟨x,rfl,ax⟩ ⟨x,rfl,bx⟩) (Set.singleton_subset_iff.mpr hx)

lemma Narrow.adjoin (h : Narrow G a b S) (hx : x ∈ S) (ax : G.Adj a x)
    (st : T ⊆ S) (ct : (G.induce T).Connected) (xt : ∃ z ∈ T, G.Adj x z)
    (bt : ∃ z ∈ T, G.Adj b z) : S ⊆ T ∪ {x} := by
  obtain ⟨z,hz,e⟩ := xt
  obtain ⟨w,hw,f⟩ := bt
  exact h.minimal _ (Set.union_subset st (Set.singleton_subset_iff.mpr hx))
    (SimpleGraph.connected_induce_union ct.preconnected (conn_single G x).preconnected hz
      (Set.mem_singleton x) e.symm) ⟨x,Or.inr rfl,ax⟩ ⟨w,Or.inl hw,f⟩

variable [Finite V]

lemma Narrow.tail (h : Narrow G a b S) (hx : x ∈ S) (ax : G.Adj a x)
    (hy : y ∈ S) (by' : G.Adj b y) (xy : x ≠ y) :
    (G.induce (S \ {x})).Connected ∧ ∃ z ∈ S \ {x}, G.Adj x z := by
  have yt : y ∈ S \ {x} := ⟨hy,xy.symm⟩
  let T := part G (S \ {x}) y
  have xt : x ∉ T := fun k => (part_sub k).2 rfl
  obtain ⟨u,hu,nu,p,hp,he⟩ := part_exit h.conn hy hx yt xt
  have ex : u = x := by by_contra n; exact nu ⟨hu,n⟩
  have ep : G.Adj x p := by rw [← ex]; exact he.symm
  have m := h.adjoin hx ax (part_sub.trans Set.sdiff_subset) (part_conn G yt)
    ⟨p,hp,ep⟩ ⟨y,self_part _ yt,by'⟩
  have eq : S \ {x} = T :=
    Set.Subset.antisymm (fun _ h => (m h.1).resolve_right h.2) part_sub
  rw [eq]
  exact ⟨part_conn _ yt,p,hp,ep⟩

lemma Narrow.first (h : Narrow G a b S) (hx : x ∈ S) (ax : G.Adj a x)
    (hz : z ∈ S) (az : G.Adj a z) : z = x := by
  obtain ⟨y,hy,by'⟩ := h.right
  by_cases xy : x = y
  · subst y
    rw [h.coincide hx ax by'] at hz
    exact hz
  have ct := (h.tail hx ax hy by' xy).1
  by_contra ne
  have sub := h.minimal _ Set.sdiff_subset ct ⟨z,⟨hz,ne⟩,az⟩ ⟨y,⟨hy,Ne.symm xy⟩,by'⟩
  exact (sub hx).2 rfl

lemma Narrow.peel (h : Narrow G a b S) (hx : x ∈ S) (ax : G.Adj a x)
    (hy : y ∈ S) (by' : G.Adj b y) (xy : x ≠ y) : Narrow G x b (S \ {x}) := by
  obtain ⟨c,e⟩ := h.tail hx ax hy by' xy
  refine ⟨⟨fun _ ht => ⟨ht.2,(h.closed.1 ht.1).2⟩,?_⟩,c,e,⟨y,⟨hy,xy.symm⟩,by'⟩,?_⟩
  · intro p hp q hq pq
    have qa : q ≠ a := by
      rintro rfl
      exact hp.2 (h.first hx ax hp.1 pq.symm)
    exact ⟨h.closed.2 _ hp.1 _ ⟨qa,hq.2⟩ pq,hq.1⟩
  · intro T ht ct xt bt z hz
    have m := h.adjoin hx ax (ht.trans Set.sdiff_subset) ct xt bt
    exact (m hz.1).resolve_right hz.2

lemma Narrow.first_deg (h : Narrow G a b S) (hx : x ∈ S) (ax : G.Adj a x) :
    (G.neighborSet x).ncard ≤ 2 := by
  obtain ⟨y,hy,by'⟩ := h.right
  obtain ⟨z,f⟩ : ∃ z, G.neighborSet x ⊆ ({a,z} : Set V) := by
    by_cases xy : x = y
    · subst y
      refine ⟨b,fun p hp => ?_⟩
      by_cases pa : p = a
      · exact Or.inl pa
      right
      by_contra n
      have ps := h.closed.2 _ hx p ⟨pa,n⟩ hp
      rw [h.coincide hx ax by'] at ps
      exact (G.ne_of_adj hp).symm ps
    have m := h.peel hx ax hy by' xy
    obtain ⟨z,hz,xz⟩ := m.left
    refine ⟨z,fun p hp => ?_⟩
    by_cases pa : p = a
    · exact Or.inl pa
    have pb : p ≠ b := by
      rintro rfl
      exact xy (h.flip.first hy by' hx (show G.Adj x p from hp).symm)
    have ps := h.closed.2 _ hx p ⟨pa,pb⟩ hp
    exact Or.inr (m.first hz xz ⟨ps,(G.ne_of_adj hp).symm⟩ hp)
  apply (Set.ncard_le_ncard f).trans
  by_cases e : a = z
  · simp [e]
  exact (Set.ncard_pair e).le

lemma narrow_degrees (G : SimpleGraph V) :
    ∀ (S : Set V) (a b : V), Narrow G a b S → ∀ x ∈ S, (G.neighborSet x).ncard ≤ 2 := by
  intro S
  induction S using WellFounded.induction (measure (fun S : Set V => S.ncard)).wf with
  | h S ih =>
    intro a b h z hz
    obtain ⟨x,hx,ax⟩ := h.left
    obtain ⟨y,hy,by'⟩ := h.right
    by_cases zx : z = x
    · subst z
      exact h.first_deg hx ax
    by_cases xy : x = y
    · subst y
      rw [h.coincide hx ax by'] at hz
      exact (zx hz).elim
    have lt : S \ {x} ⊂ S := ⟨Set.sdiff_subset,fun i => (i hx).2 rfl⟩
    exact ih _ (Set.ncard_lt_ncard lt) _ _ (h.peel hx ax hy by' xy) _ ⟨hz,zx⟩

private def NearHigh (G : SimpleGraph V) : Prop :=
  ∀ x, ∃ y, G.Adj x y ∧ 3 ≤ (G.neighborSet y).ncard

lemma Narrow.ends (h : Narrow G a b S) (high : NearHigh G)
    (hx : x ∈ S) (ax : G.Adj a x) (hy : y ∈ S) (by' : G.Adj b y) : S = {x,y} := by
  refine Set.Subset.antisymm ?_ (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))
  intro z hz
  obtain ⟨w,zw,d⟩ := high z
  by_cases wa : w = a
  · subst w
    exact Or.inl (h.first hx ax hz zw.symm)
  by_cases wb : w = b
  · subst w
    exact Or.inr (h.flip.first hy by' hz zw.symm)
  have := narrow_degrees G _ _ _ h w (h.closed.2 _ hz _ ⟨wa,wb⟩ zw)
  omega

end OMA.Poles

namespace OMA.Poles
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1

variable {V : Type} {G H : SimpleGraph V} {U S T : Set V} {a b x y z v : V}

private def arcs (G : SimpleGraph V) (U : Set V) : Set (V × V) :=
  {p | p.1 ∈ U ∧ p.2 ∈ U ∧ G.Adj p.1 p.2}

lemma image_arcs {e : V ≃ V} (h : OnSet G H e U) :
    (Equiv.prodCongr e e) '' arcs G U = arcs H (e '' U) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨x,y⟩,⟨hx,hy,a⟩,rfl⟩
    exact ⟨Set.mem_image_of_mem _ hx,Set.mem_image_of_mem _ hy,(h _ hx _ hy).mpr a⟩
  · rintro ⟨_,_⟩ ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,a⟩
    exact ⟨(x,y),⟨hx,hy,(h _ hx _ hy).mp a⟩,rfl⟩

lemma surj_edges [Finite V] {e : V ≃ V}
    (h : ∃ f : V ≃ V, f '' U = e '' U ∧ OnSet G H f U)
    (k : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → H.Adj (e x) (e y)) : OnSet G H e U := by
  obtain ⟨f,hf,h⟩ := h
  have eq : (Equiv.prodCongr e e) '' arcs G U = arcs H (e '' U) := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨⟨x,y⟩,⟨hx,hy,a⟩,rfl⟩
      exact ⟨Set.mem_image_of_mem _ hx,Set.mem_image_of_mem _ hy,k _ hx _ hy a⟩
    rw [← hf, ← image_arcs h, Set.ncard_image_of_injective _ (Equiv.prodCongr f f).injective,
      Set.ncard_image_of_injective _ (Equiv.prodCongr e e).injective]
  intro x hx y hy
  refine ⟨fun a => ?_,k _ hx _ hy⟩
  have hp : (Equiv.prodCongr e e) (x,y) ∈ arcs H (e '' U) :=
    ⟨Set.mem_image_of_mem _ hx,Set.mem_image_of_mem _ hy,a⟩
  rw [← eq] at hp
  have m : (x,y) ∈ arcs G U := by simpa using hp
  exact m.2.2

lemma iso_of_subset [Fintype V] (hV : 3 ≤ Fintype.card V) (hd : SameDeck G H)
    {e : V ≃ V} (h : ∀ x y, G.Adj x y → H.Adj (e x) (e y)) :
    Nonempty (G ≃g H) := by
  obtain ⟨σ,k⟩ := hd
  have hf (x : V) : e '' G.neighborSet x ⊆ H.neighborSet (e x) := by
    rintro _ ⟨y,hy,rfl⟩
    exact h x y hy
  have hle (x : V) : (G.neighborSet x).ncard ≤ (H.neighborSet (e x)).ncard := by
    have m := Set.ncard_le_ncard (hf x)
    rw [Set.ncard_image_of_injective _ e.injective] at m
    exact m
  have hall (x : V) : e '' G.neighborSet x = H.neighborSet (e x) := by
    apply Set.eq_of_subset_of_ncard_le (hf x)
    rw [Set.ncard_image_of_injective _ e.injective]
    by_contra! lt
    have a := Finset.sum_lt_sum (s := Finset.univ) (fun x _ => hle x) ⟨x,Finset.mem_univ _,lt⟩
    rw [e.sum_comp (fun x => (H.neighborSet x).ncard),sum_deg,sum_deg,edges_eq hV σ k] at a
    exact (lt_irrefl _ a)
  refine ⟨⟨e,?_⟩⟩
  intro x y
  refine ⟨fun a => ?_,h x y⟩
  have hy : e y ∈ H.neighborSet (e x) := a
  rw [← hall] at hy
  exact show y ∈ G.neighborSet x by simpa using hy

lemma bicon_neighbor [Fintype V] (hV : 3 ≤ Fintype.card V) (h : Bicon H)
    (xz : x ≠ z) : ∃ y, y ≠ z ∧ H.Adj x y := by
  have n := away_count xz
  obtain ⟨w,hw⟩ := (Set.ncard_pos (Set.toFinite (Away x z))).mp (by omega)
  obtain ⟨u,hu,y,hy,_,he⟩ := part_cross (h z) (x := x) (y := w) xz hw.2
    (Set.mem_singleton x) hw.1
  have ux : u = x := hu
  exact ⟨y,hy,ux ▸ he⟩

namespace Frame
variable [Fintype V] {A B : Frame V} {σ e : V ≃ V}

lemma open_narrow (h : Narrow A.g A.a A.b {x,y})
    (live : A.Live A.out) : A.OpenCard x 1 := by
  refine ⟨{y},by simp,?_⟩
  intro z hz zy
  have out : x ∉ part A.g A.out z := by
    intro m
    have k : z ∈ ({x,y} : Set V) := h.closed.step (Set.mem_insert _ _) (part_rev m)
    exact k.elim hz.2 zy
  have id : part A.g (A.out \ {x}) z = part A.g A.out z := by
    refine Set.Subset.antisymm (part_mono _ _ Set.sdiff_subset) ?_
    intro w hw
    exact ⟨_,Set.subset_sdiff_singleton part_sub out,part_conn _ hz.1,self_part _ hz.1,hw⟩
  rw [id]
  exact live z hz.1

lemma open_single (h : Narrow A.g A.a A.b {x})
    (live : A.Live A.out) : A.OpenCard x 0 := by
  refine ⟨∅,by simp,fun z hz _ => ?_⟩
  have no : x ∉ part A.g A.out z := fun k =>
    hz.2 (h.closed.step (Set.mem_singleton x) (part_rev k))
  have id : part A.g (A.out \ {x}) z = part A.g A.out z := by
    refine Set.Subset.antisymm (part_mono _ _ Set.sdiff_subset) ?_
    intro w hw
    exact ⟨_,Set.subset_sdiff_singleton part_sub no,part_conn _ hz.1,self_part _ hz.1,hw⟩
  rw [id]
  exact live z hz.1

lemma Links.send_narrow (l : A.Links B σ) (hV : 3 ≤ Fintype.card V)
    (h : Narrow A.g A.a A.b {x,y}) (ax : A.g.Adj A.a x) (by' : A.g.Adj A.b y)
    (he : OnSet A.g B.g e {z | z ≠ x}) (hp : SamePair (e A.a) (e A.b) B.a B.b) :
    OnSet A.g B.g e A.out := by
  have ho : e '' A.out = B.out := by
    rw [out,out,away_image]
    rcases hp with ⟨i,j⟩ | ⟨i,j⟩
    · rw [i,j]
    · rw [i,j,away_comm]
  have hxy (z : V) (hz : z ∈ A.out) (k : A.g.Adj x z) :
      B.g.Adj (e x) (e z) := by
    have zy : z = y := (h.closed.2 x (Set.mem_insert _ _) z hz k).resolve_left k.ne'
    have yx : y ≠ x := zy ▸ k.ne'
    have yb : y ≠ A.b := by'.ne'
    obtain ⟨w,wn,we⟩ := bicon_neighbor hV l.cb (e.injective.ne yb)
    obtain ⟨p,rfl⟩ := e.surjective w
    by_cases px : p = x
    · rw [zy,← px]
      exact we.symm
    have eyp := (he y yx p px).mp we
    have pb : p ≠ A.b := fun m => wn (congrArg e m)
    have pa : p ≠ A.a := by
      intro pa
      rw [pa] at eyp
      exact yx (h.first (Set.mem_insert _ _) ax (Or.inr rfl) eyp.symm)
    have pS := h.closed.2 y (Or.inr rfl) p ⟨pa,pb⟩ eyp
    exact (eyp.ne' (pS.resolve_left px)).elim
  refine surj_edges (by rw [ho]; exact l.same) ?_
  intro i hi j hj k
  by_cases ix : i = x
  · subst i
    exact hxy _ hj k
  by_cases jx : j = x
  · subst j
    exact (hxy _ hi k.symm).symm
  exact (he _ ix _ jx).mpr k

lemma narrow_contact (h : Narrow G a b {x,y})
    (c : Bicon H) (hab : a ≠ b) (he : OnSet G H e {z | z ≠ x})
    (ho : OnSet G H e (Away a b)) (p : V) (hp : p = a ∨ p = b)
    (ex : G.Adj p x) : H.Adj (e p) (e x) := by
  let C : Frame V := ⟨H,e a,e b⟩
  have m := live_of_bicon C c (e.injective.ne hab)
  have xy : x ∈ Away a b := h.closed.1 (Set.mem_insert _ _)
  have u : C.out = e '' Away a b := (away_image _ _ _).symm
  have j : e x ∈ C.out := u.symm ▸ Set.mem_image_of_mem e xy
  have req : ∃ q ∈ part H C.out (e x), H.Adj (e p) q := by
    rcases hp with rfl | rfl
    · exact (m _ j).1
    · exact (m _ j).2
  rw [u, ← part_image ho] at req
  obtain ⟨_,⟨z,hz,rfl⟩,epz⟩ := req
  by_cases zx : z = x
  · rw [← zx]
    exact epz
  have px : p ≠ x := ex.ne
  have ep := (he p px z zx).mp epz
  have zs := h.closed.step (Set.mem_insert _ _) hz
  rcases hp with rfl | rfl
  · exact (zx (h.first (Set.mem_insert _ _) ex zs ep)).elim
  · exact (zx (h.flip.first (Set.mem_insert _ _) ex zs ep)).elim

omit [Fintype V] in
lemma Links.deck (l : A.Links B σ) : SameDeck A.g B.g := by
  refine ⟨σ,fun v => ?_⟩
  obtain ⟨e,m,h⟩ := l.cards v
  have i := h.iso
  have s : e '' {x : V | x ≠ v} = {x | x ≠ σ v} := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← m]
    simp
  rw [s] at i
  exact i

lemma Links.narrow_iso (l : A.Links B σ) (hV : 3 ≤ Fintype.card V)
    (h : Narrow A.g A.a A.b {x,y}) (ax : A.g.Adj A.a x) (by' : A.g.Adj A.b y)
    (he : OnSet A.g B.g e {z | z ≠ x}) (hp : SamePair (e A.a) (e A.b) B.a B.b) :
    Nonempty (A.g ≃g B.g) := by
  have ho := l.send_narrow hV h ax by' he hp
  have xo : x ∈ A.out := h.closed.1 (Set.mem_insert _ _)
  have m (p : V) (xp : A.g.Adj x p) : B.g.Adj (e x) (e p) := by
    by_cases pa : p = A.a
    · exact (narrow_contact h l.cb l.ab he ho p (Or.inl pa) xp.symm).symm
    by_cases pb : p = A.b
    · exact (narrow_contact h l.cb l.ab he ho p (Or.inr pb) xp.symm).symm
    exact (ho x xo p ⟨pa,pb⟩).mpr xp
  refine iso_of_subset hV l.deck (e := e) ?_
  intro i j a
  by_cases ix : i = x
  · subst i
    exact m _ a
  by_cases jx : j = x
  · subst j
    exact (m _ a.symm).symm
  exact (he _ ix _ jx).mpr a

end Frame
end OMA.Poles

namespace OMA.Poles

open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {σ : V ≃ V}
  {A B : Frame V} {a b : V} {k : ℕ}

lemma Frame.no_third_good (t : A.Tri) (conn : Bicon A.g) (ab : A.a ≠ A.b)
    (n : ¬ A.Separated A.out) : ∃ S, Narrow A.g A.a A.b S := by
  unfold Separated at n
  push Not at n
  obtain ⟨x,hx,y,hy,m⟩ := n
  obtain ⟨z,hz,ns⟩ := t _ _ part_sub part_sub (part_conn A.g hx) (part_conn A.g hy)
  refine ⟨part A.g A.out z, Frame.narrow (live_of_bicon _ conn ab) (part_piece _ hz) ?_⟩
  intro v hv g
  have nx : v ∉ part A.g A.out x :=
    fun k => ns (Or.inl (part_trans k (part_rev hv)))
  exact ns (Or.inr (part_trans (m v g nx) (part_rev hv)))

lemma Frame.Links.narrow (l : A.Links B σ) (hm : 2 ≤ k)
    (hn : 2*k + 4 ≤ Fintype.card V) (h : Thin A.g k A.out)
    (high : NearHigh A.g) (n : ¬ A.Separated A.out) : Nonempty (A.g ≃g B.g) := by
  have t := Thin.three (A := A) h l.ab (by omega)
  obtain ⟨S,u⟩ := Frame.no_third_good t l.ca l.ab n
  obtain ⟨x,hx,ax⟩ := u.left
  obtain ⟨y,hy,by'⟩ := u.right
  have xo : x ∈ A.out := u.closed.1 hx
  rw [u.ends high hx ax hy by'] at u
  obtain ⟨e,_,he⟩ := l.cards x
  have keep := Or.inr (a := A.Bypass x) hn
  have hp := l.align hm (r := 1) (by omega) h xo
    (Frame.open_narrow u (live_of_bicon _ l.ca l.ab)) keep he
  exact l.narrow_iso (by omega) u ax by' he hp

theorem Frame.Links.centered (l : A.Links B σ) (hm : 2 ≤ k)
    (hn : 2*k + 4 ≤ Fintype.card V) (h : Thin A.g k A.out)
    (high : NearHigh A.g) (high' : NearHigh B.g) : Nonempty (A.g ≃g B.g) := by
  by_cases sa : A.Separated A.out
  · by_cases sb : B.Separated B.out
    · exact l.iso_of_separated hm (by omega) h sa sb
    · exact ⟨(l.symm.narrow hm hn (l.thin h) high' sb).some.symm⟩
  exact l.narrow hm hn h high sa

lemma near_or_iso (hV : 3 ≤ Fintype.card V) (hd : SameDeck G H)
    (mind : ∀ v, 2 ≤ (G.neighborSet v).ncard) :
    NearHigh G ∨ Nonempty (G ≃g H) := by
  by_cases h : NearHigh G
  · exact Or.inl h
  right
  unfold NearHigh at h
  push Not at h
  obtain ⟨v,hv⟩ := h
  obtain ⟨σ,cards⟩ := hd
  refine PartialTwoTree.theory_degree_forced_iso G H σ cards (deg_eq hV σ cards)
    ⟨v,fun u hu w _ _ => ?_⟩
  have := hv u hu
  have := mind w
  omega

omit [Fintype V] in
lemma SameDeck_reverse (hd : SameDeck G H) : SameDeck H G := by
  obtain ⟨σ,cards⟩ := hd
  refine ⟨σ.symm,fun v => ?_⟩
  have m := cards (σ.symm v)
  rw [σ.apply_symm_apply] at m
  exact ⟨m.some.symm⟩

lemma min_transfer (hV : 3 ≤ Fintype.card V) (hd : SameDeck G H)
    (mind : ∀ v, 2 ≤ (G.neighborSet v).ncard) :
    ∀ v, 2 ≤ (H.neighborSet v).ncard := by
  obtain ⟨σ,cards⟩ := hd
  intro v
  obtain ⟨x,rfl⟩ := σ.surjective v
  rw [← deg_eq hV σ cards]
  exact mind x

/-- A separator with no component reaching half the order of the remaining graph,
with an extra vertex of slack for a path of length three. -/
theorem pair_centered (hd : SameDeck G H) (cg : Bicon G) (ch : Bicon H)
    (mind : ∀ v, 2 ≤ (G.neighborSet v).ncard) (ab : a ≠ b)
    (hm : 2 ≤ k) (hn : 2*k + 4 ≤ Fintype.card V) (h : Thin G k (Away a b)) :
    Nonempty (G ≃g H) := by
  let A : Frame V := ⟨G,a,b⟩
  obtain ⟨B,σ,rfl,l⟩ := Frame.links_exist A cg ch ab hd
  have hV : 3 ≤ Fintype.card V := by omega
  rcases near_or_iso hV hd mind with high | iso
  · rcases near_or_iso hV (SameDeck_reverse hd) (min_transfer hV hd mind) with high' | iso
    · exact l.centered hm hn h high high'
    · exact ⟨iso.some.symm⟩
  exact iso

end OMA.Poles

namespace OMA.Poles
open OMA.S_mse_23945_c2

variable {V : Type} {G : SimpleGraph V} {P U A B C D S T : Set V} {x y z r : V}

private def Touch (G : SimpleGraph V) (x : V) (S : Set V) := ∃ y ∈ S, G.Adj x y

private def Meet (G : SimpleGraph V) (S T : Set V) := ∃ x ∈ S, Touch G x T

lemma Meet.symm (h : Meet G S T) : Meet G T S := by
  obtain ⟨x,hx,y,hy,e⟩ := h
  exact ⟨y,hy,x,hx,e.symm⟩

lemma Meet.mono (h : Meet G A B) (l : A ⊆ S) (k : B ⊆ T) : Meet G S T := by
  obtain ⟨x,hx,y,hy,e⟩ := h
  exact ⟨x,l hx,y,k hy,e⟩

lemma Meet.join (h : Meet G S T) (s : (G.induce S).Connected) (t : (G.induce T).Connected) :
    (G.induce (S ∪ T)).Connected := by
  obtain ⟨x,hx,y,hy,e⟩ := h
  exact SimpleGraph.connected_induce_union s.preconnected t.preconnected hx hy e

lemma Touch.meet (h : Touch G x S) : Meet G {x} S := ⟨x,rfl,h⟩

lemma Touch.mono (h : Touch G x S) (s : S ⊆ T) : Touch G x T := by
  obtain ⟨y,hy,e⟩ := h
  exact ⟨y,s hy,e⟩

lemma Touch.image {e : V ≃ V} {H : SimpleGraph V} (h : Touch G x S) (s : S ⊆ U)
    (m : OnSet G H e U) (hx : x ∈ U) : Touch H (e x) (e '' S) := by
  obtain ⟨y,hy,a⟩ := h
  exact ⟨e y,Set.mem_image_of_mem _ hy,(m _ hx _ (s hy)).mpr a⟩

lemma four_sets (ca : (G.induce A).Connected) (cb : (G.induce B).Connected)
    (cc : (G.induce C).Connected) (cd : (G.induce D).Connected)
    (ab : Disjoint A B) (ac : Disjoint A C) (ad : Disjoint A D)
    (bc : Disjoint B C) (bd : Disjoint B D) (cD : Disjoint C D)
    (fab : Meet G A B) (fac : Meet G A C) (fad : Meet G A D)
    (fbc : Meet G B C) (fbd : Meet G B D) (fcd : Meet G C D) : HasK4Minor G := by
  let F : Fin 4 → Set V := ![A,B,C,D]
  have h : ∀ i, (G.induce (F i)).Connected := by
    intro i
    fin_cases i
    · exact ca
    · exact cb
    · exact cc
    · exact cd
  refine ⟨F,fun i => conn_nonempty (h i),?_,h,?_⟩
  · intro i j ij
    fin_cases i <;> fin_cases j <;> try contradiction
    · exact ab
    · exact ac
    · exact ad
    · exact ab.symm
    · exact bc
    · exact bd
    · exact ac.symm
    · exact bc.symm
    · exact cD
    · exact ad.symm
    · exact bd.symm
    · exact cD.symm
  · intro i j ij
    fin_cases i <;> fin_cases j <;> try contradiction
    · exact fab
    · exact fac
    · exact fad
    · exact fab.symm
    · exact fbc
    · exact fbd
    · exact fac.symm
    · exact fbc.symm
    · exact fcd
    · exact fad.symm
    · exact fbd.symm
    · exact fcd.symm

private structure Arm (G : SimpleGraph V) (P U : Set V) (r : V) (S : Set V) : Prop where
  sub : S ⊆ U \ {r}
  conn : (G.induce S).Connected
  base : Meet G P S
  tip : Touch G r S

lemma Arm.enlarge (a : Arm G P U r S) (s : S ⊆ T) (t : T ⊆ U \ {r})
    (c : (G.induce T).Connected) : Arm G P U r T :=
  ⟨t,c,a.base.mono Set.Subset.rfl s,a.tip.mono s⟩

lemma apex_minor (cp : (G.induce P).Connected) (d : Disjoint P U) (hr : r ∈ U)
    (e : Touch G r P) (a : Arm G P U r A) (b : Arm G P U r B)
    (ab : Disjoint A B) (h : Meet G A B) : HasK4Minor G :=
  four_sets cp (conn_single _ r) a.conn b.conn
    (d.mono_right (Set.singleton_subset_iff.mpr hr))
    (d.mono_right (a.sub.trans Set.sdiff_subset)) (d.mono_right (b.sub.trans Set.sdiff_subset))
    (Set.disjoint_singleton_left.mpr (fun k => (a.sub k).2 rfl))
    (Set.disjoint_singleton_left.mpr (fun k => (b.sub k).2 rfl))
    ab e.meet.symm a.base b.base a.tip.meet b.tip.meet h

lemma triple_minor (cp : (G.induce P).Connected) (d : Disjoint P U) (hr : r ∈ U)
    (a : Arm G P U r A) (b : Arm G P U r B) (c : Arm G P U r C)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (h : Meet G A B) : HasK4Minor G := by
  have pr : Disjoint (P ∪ C) {r} := Set.disjoint_singleton_right.mpr (by
    rintro (p | p)
    · exact Set.disjoint_left.mp d p hr
    · exact (c.sub p).2 rfl)
  have pa := d.mono_right (a.sub.trans Set.sdiff_subset)
  have pb := d.mono_right (b.sub.trans Set.sdiff_subset)
  exact four_sets (c.base.join cp c.conn) (conn_single _ r) a.conn b.conn pr
    (Disjoint.union_left pa ac.symm) (Disjoint.union_left pb bc.symm)
    (Set.disjoint_singleton_left.mpr (fun k => (a.sub k).2 rfl))
    (Set.disjoint_singleton_left.mpr (fun k => (b.sub k).2 rfl))
    ab (c.tip.meet.symm.mono Set.subset_union_right Set.Subset.rfl)
    (a.base.mono Set.subset_union_left Set.Subset.rfl)
    (b.base.mono Set.subset_union_left Set.Subset.rfl) a.tip.meet b.tip.meet h

lemma component_in (c : (G.induce S).Connected) (s : S ⊆ U) (hx : x ∈ S) : S ⊆ part G U x :=
  fun _ hy => ⟨S,s,c,hx,hy⟩

lemma parts_disjoint (h : y ∉ part G U x) : Disjoint (part G U x) (part G U y) :=
  Set.disjoint_left.mpr (fun _ hx hy => h (part_trans hx (part_rev hy)))

lemma part_contacts (c : (G.induce U).Connected) (hr : r ∈ U)
    (hx : x ∈ U) (ne : x ≠ r) : Touch G r (part G (U \ {r}) x) := by
  have n : r ∉ part G (U \ {r}) x := fun k => (part_sub k).2 rfl
  obtain ⟨q,hq,k,p,hp,e⟩ := part_exit (S := U \ {r}) c hx hr ⟨hx,ne⟩ n
  have qr : q = r := by by_contra h; exact k ⟨hq,h⟩
  exact ⟨p,hp,qr ▸ e.symm⟩

lemma intersect_or_hit (h : y ∈ part G U x) (_s : S ⊆ U) (hx : x ∈ S) (hy : y ∉ S) :
    Meet G S (U \ S) := by
  obtain ⟨W,w,c,u,v⟩ := h
  obtain ⟨p,hp,q,hq,k,e⟩ := part_cross c u v hx hy
  exact ⟨p,hp,q,⟨w hq,k⟩,e⟩

variable [Finite V]

lemma two_apart (free : ¬ HasK4Minor G) (cp : (G.induce P).Connected) (d : Disjoint P U)
    (hr : r ∈ U) (e : Touch G r P) (a : Arm G P U r A) (b : Arm G P U r B)
    (ab : Disjoint A B) (hx : x ∈ A) (hy : y ∈ B) : y ∉ part G (U \ {r}) x := by
  intro h
  let W := (U \ {r}) \ B
  have asub : A ⊆ W := fun _ j => ⟨a.sub j,Set.disjoint_left.mp ab j⟩
  let R := part G W x
  have n : y ∉ R := fun k => (part_sub k).2 hy
  obtain ⟨p,hp,q,⟨hq,f⟩,g⟩ :=
    intersect_or_hit h (show R ⊆ U \ {r} from part_sub.trans Set.sdiff_subset)
      (self_part _ (asub hx)) n
  have qb : q ∈ B := by
    by_contra k
    exact f (part_edge hp ⟨hq,k⟩ g)
  exact free (apex_minor cp d hr e
    (a.enlarge (component_in a.conn asub hx) (part_sub.trans Set.sdiff_subset)
      (part_conn G (asub hx))) b (Set.disjoint_left.mpr (fun _ h => (part_sub h).2))
      ⟨p,hp,q,qb,g⟩)

lemma three_apart (free : ¬ HasK4Minor G) (cp : (G.induce P).Connected) (d : Disjoint P U)
    (hr : r ∈ U) (a : Arm G P U r A) (b : Arm G P U r B) (c : Arm G P U r C)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (hx : x ∈ A) (hy : y ∈ B) : y ∉ part G (U \ {r}) x := by
  intro h
  let W := (U \ {r}) \ (B ∪ C)
  have asub : A ⊆ W := fun _ j => ⟨a.sub j,fun m =>
    m.elim (Set.disjoint_left.mp ab j) (Set.disjoint_left.mp ac j)⟩
  let R := part G W x
  have n : y ∉ R := fun k => (part_sub k).2 (Or.inl hy)
  obtain ⟨p,hp,q,⟨hq,f⟩,g⟩ :=
    intersect_or_hit h (show R ⊆ U \ {r} from part_sub.trans Set.sdiff_subset)
      (self_part _ (asub hx)) n
  have qb : q ∈ B ∪ C := by
    by_contra k
    exact f (part_edge hp ⟨hq,k⟩ g)
  have a' : Arm G P U r R := a.enlarge (component_in a.conn asub hx)
    (part_sub.trans Set.sdiff_subset) (part_conn G (asub hx))
  have rb : Disjoint R B := Set.disjoint_left.mpr
    (fun _ i j => (part_sub i).2 (Or.inl j))
  have rc : Disjoint R C := Set.disjoint_left.mpr
    (fun _ i j => (part_sub i).2 (Or.inr j))
  rcases qb with q' | q'
  · exact free (triple_minor cp d hr a' b c rb rc bc ⟨p,hp,q,q',g⟩)
  · exact free (triple_minor cp d hr a' c b rc rb bc.symm ⟨p,hp,q,q',g⟩)

lemma minimal_pair (c : (G.induce U).Connected) (hx : x ∈ U) (hy : y ∈ U) :
    ∃ S ⊆ U, (G.induce S).Connected ∧ x ∈ S ∧ y ∈ S ∧
      ∀ r ∈ S, y ∉ part G (S \ {r}) x := by
  let F := {S : Set V | S ⊆ U ∧ (G.induce S).Connected ∧ x ∈ S ∧ y ∈ S}
  obtain ⟨S,⟨su,cs,xs,ys⟩,mn⟩ := Set.exists_min_image F Set.ncard (Set.toFinite _)
    ⟨U,Set.Subset.rfl,c,hx,hy⟩
  refine ⟨S,su,cs,xs,ys,?_⟩
  rintro r hr ⟨T,t,ct,xt,yt⟩
  have lt : T ⊂ S := ⟨t.trans Set.sdiff_subset,fun k => (t (k hr)).2 rfl⟩
  exact (Set.ncard_lt_ncard lt).not_ge (mn T ⟨lt.1.trans su,ct,xt,yt⟩)

lemma arm_side (hs : S ⊆ U) (cs : (G.induce S).Connected) (hr : r ∈ S)
    (hx : x ∈ S) (ex : Touch G x P) (xr : x ≠ r) :
    Arm G P U r (part G (S \ {r}) x) :=
  ⟨part_sub.trans (Set.sdiff_subset_sdiff hs Set.Subset.rfl),
    part_conn _ ⟨hx,xr⟩,
    ex.meet.symm.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr (self_part _ ⟨hx,xr⟩)),
    part_contacts cs hr hx xr⟩

/-- In a connected region next to a connected apex set, three distinct contacts
are separated by a single vertex of the region. A contact can itself be the separator. -/
theorem tripod (free : ¬ HasK4Minor G) (cp : (G.induce P).Connected) (d : Disjoint P U)
    (cu : (G.induce U).Connected) (hx : x ∈ U) (_hy : y ∈ U) (hz : z ∈ U)
    (xy : x ≠ y) (_xz : x ≠ z) (_yz : y ≠ z)
    (ex : Touch G x P) (ey : Touch G y P) (ez : Touch G z P) :
    ∃ r ∈ U, y ∉ part G (U \ {r}) x ∧ z ∉ part G (U \ {r}) x ∧
      z ∉ part G (U \ {r}) y := by
  by_cases m : y ∈ part G (U \ {z}) x
  case neg => exact ⟨z,hz,m,fun k => (part_sub k).2 rfl,fun k => (part_sub k).2 rfl⟩
  obtain ⟨W,t,c,hx',hy'⟩ := m
  obtain ⟨S,s,cs,xs,ys,mn⟩ := minimal_pair c hx' hy'
  have su : S ⊆ U := s.trans (t.trans Set.sdiff_subset)
  have zu : z ∈ U \ S := ⟨hz,fun h => (t (s h)).2 rfl⟩
  let Z := part G (U \ S) z
  have nz : x ∉ Z := fun h => (part_sub h).2 xs
  obtain ⟨r,hr,k,p,hp,a⟩ := part_exit cu hz hx zu nz
  have rs : r ∈ S := by by_contra j; exact k ⟨hr,j⟩
  have rz : Disjoint S Z := Set.disjoint_left.mpr (fun _ i j => (part_sub j).2 i)
  have zZ := self_part G zu
  have az : Arm G P U r Z :=
    ⟨fun w j => ⟨(part_sub j).1,fun e => (part_sub j).2 (by rw [show w = r from e]; exact rs)⟩,
      part_conn _ zu,ez.meet.symm.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr zZ),
      p,hp,a.symm⟩
  have dx : Disjoint (part G (S \ {r}) x) Z := rz.mono_left (part_sub.trans Set.sdiff_subset)
  have dy : Disjoint (part G (S \ {r}) y) Z := rz.mono_left (part_sub.trans Set.sdiff_subset)
  refine ⟨r,hr,?_⟩
  by_cases xr : x = r
  · subst r
    have ay := arm_side su cs rs ys ey xy.symm
    exact ⟨fun i => (part_sub (part_rev i)).2 rfl,fun i => (part_sub (part_rev i)).2 rfl,
      two_apart free cp d hr ex ay az dy (self_part _ ⟨ys,xy.symm⟩) zZ⟩
  have ax := arm_side su cs rs xs ex xr
  have xX := self_part G (show x ∈ S \ {r} from ⟨xs,xr⟩)
  by_cases yr : y = r
  · subst r
    exact ⟨fun i => (part_sub i).2 rfl,two_apart free cp d hr ey ax az dx xX zZ,
      fun i => (part_sub (part_rev i)).2 rfl⟩
  have ay := arm_side su cs rs ys ey yr
  have yY := self_part G (show y ∈ S \ {r} from ⟨ys,yr⟩)
  have dd := parts_disjoint (mn r rs)
  exact ⟨three_apart free cp d hr ax ay az dd dx dy xX yY,
    three_apart free cp d hr ax az ay dx dd dy.symm xX zZ,
    three_apart free cp d hr ay az ax dy dd.symm dx.symm yY zZ⟩

end OMA.Poles

namespace OMA.Poles

open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1

variable {V : Type} {G H : SimpleGraph V} {A B C U W X Y : Set V} {x y z a b : V}

private def Solid (G : SimpleGraph V) (U : Set V) : Prop :=
  (G.induce U).Connected ∧ ∀ r, (G.induce (U \ {r})).Connected

lemma Solid.image {e : V ≃ V} (h : Solid G U) (k : OnSet G H e U) :
    Solid H (e '' U) := by
  refine ⟨k.iso.some.connected_iff.mp h.1,?_⟩
  intro r
  obtain ⟨s,rfl⟩ := e.surjective r
  have m := (k.mono (Set.sdiff_subset (t := ({s} : Set V)))).iso.some.connected_iff.mp (h.2 s)
  rw [Set.image_sdiff e.injective, Set.image_singleton] at m
  exact m

lemma Solid.exists_other (h : Solid G U) (x : V) : ∃ y ∈ U, y ≠ x := by
  obtain ⟨y,hy⟩ := conn_nonempty (h.2 x)
  exact ⟨y,hy.1,hy.2⟩

lemma connected_of_part [Finite V] (hx : x ∈ U) (h : U ⊆ part G U x) :
    (G.induce U).Connected := by
  have e := Set.Subset.antisymm part_sub h
  exact e ▸ part_conn G hx

lemma Solid.apex [Finite V] (free : ¬ HasK4Minor G)
    (s : Solid G U) (c : (G.induce A).Connected) (d : Disjoint A U)
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (xy : x ≠ y) (tx : Touch G x A) (ty : Touch G y A) (tz : Touch G z A) :
    z = x ∨ z = y := by
  by_contra! n
  obtain ⟨r,_,f,g,k⟩ := tripod free c d s.1 hx hy hz xy n.1.symm n.2.symm tx ty tz
  have t {p q : V} (hp : p ∈ U) (hq : q ∈ U) (a : p ≠ r) (b : q ≠ r) :
      q ∈ part G (U \ {r}) p := ⟨_,Set.Subset.rfl,s.2 r,⟨hp,a⟩,⟨hq,b⟩⟩
  by_cases e : x = r
  · subst r
    exact k (t hy hz xy.symm n.1)
  by_cases i : y = r
  · subst r
    exact g (t hx hz e n.2)
  exact f (t hx hy e i)

private structure Boundary (G : SimpleGraph V) (X : Set V) (a b : V) : Prop where
  ne : a ≠ b
  sub : X ⊆ Away a b
  left : Touch G a X
  right : Touch G b X
  ends : ∀ z ∉ X, Touch G z X → z = a ∨ z = b

lemma Boundary.flip (h : Boundary G X a b) : Boundary G X b a :=
  ⟨h.ne.symm,fun _ k => ⟨(h.sub k).2,(h.sub k).1⟩,h.right,h.left,
    fun _ n k => (h.ends _ n k).symm⟩

lemma Boundary.closed (h : Boundary G X a b) : ClosedIn G (Away a b) X := by
  refine ⟨h.sub,fun p hp q hq e => ?_⟩
  by_contra n
  exact (h.ends q n ⟨p,hp,e.symm⟩).elim hq.1 hq.2

lemma Boundary.na (h : Boundary G X a b) : a ∉ X := fun p => (h.sub p).1 rfl

lemma Boundary.nb (h : Boundary G X a b) : b ∉ X := fun p => (h.sub p).2 rfl

lemma exterior_boundary [Finite V] (free : ¬ HasK4Minor G) (conn : Bicon G)
    (s : Solid G U) (p : X ∈ pieces G Uᶜ) :
    ∃ a ∈ U, ∃ b ∈ U, Boundary G X a b := by
  obtain ⟨x,hx⟩ := conn_nonempty p.2
  have outside (z : V) (n : z ∉ X) (t : Touch G z X) : z ∈ U := by
    obtain ⟨y,hy,e⟩ := t
    by_contra m
    exact n (p.1.2 _ hy _ m e.symm)
  have step (z : V) (hz : z ∈ U) : ∃ y ∈ U, y ≠ z ∧ Touch G y X := by
    obtain ⟨w,hw,m⟩ := s.exists_other z
    have nx : x ≠ z := fun e => p.1.1 hx (e.symm ▸ hz)
    have nw : w ∉ X := fun k => p.1.1 k hw
    obtain ⟨i,hi,j,hj,nj,e⟩ := part_cross (conn z) (x := x) (y := w) nx m hx nw
    have t : Touch G j X := ⟨i,hi,e.symm⟩
    exact ⟨j,outside _ nj t,hj,t⟩
  obtain ⟨u,hu⟩ := conn_nonempty s.1
  obtain ⟨a,ha,_,ta⟩ := step u hu
  obtain ⟨b,hb,ne,tb⟩ := step a ha
  have d : Disjoint X U := Set.disjoint_left.mpr (fun _ i => p.1.1 i)
  refine ⟨a,ha,b,hb,ne.symm,?_,ta,tb,?_⟩
  · intro z hz
    exact ⟨fun e => p.1.1 hz (e.symm ▸ ha),fun e => p.1.1 hz (e.symm ▸ hb)⟩
  · exact fun z n t => s.apex free p.2 d ha hb (outside z n t) ne.symm ta tb t

variable [Fintype V]

private def Large (G : SimpleGraph V) (U : Set V) :=
  Solid G U ∧ Fintype.card V + 1 < 2 * U.ncard

private def core (G : SimpleGraph V) : Set V := {x | ∀ U, Large G U → x ∈ U}

lemma Large.card_inter (s : Large G U) (t : Large G W) : 2 ≤ (U ∩ W).ncard := by
  have h := Set.ncard_union_add_ncard_inter U W
  have n := Set.ncard_le_ncard (Set.subset_univ (U ∪ W))
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at n
  have := s.2
  have := t.2
  omega

lemma Large.sub (s : Large G U) : core G ⊆ U := fun _ h => h U s

lemma Large.image {e : V ≃ V} (s : Large G U) (m : OnSet G H e U) :
    Large H (e '' U) := by
  refine ⟨s.1.image m,?_⟩
  rw [Set.ncard_image_of_injective _ e.injective]
  exact s.2

lemma outside_card {e : V ≃ V} (h : OnSet G H e {z | z ≠ x}) (n : x ∉ core G) :
    e x ∉ core H := by
  change ¬ ∀ U, Large G U → x ∈ U at n
  push Not at n
  obtain ⟨U,l,nx⟩ := n
  have s : U ⊆ {z | z ≠ x} := fun _ hz i => nx (i ▸ hz)
  intro k
  have t := (l.image (h.mono s)).sub k
  exact nx (by simpa using t)

lemma core_match {e : V ≃ V} (h : OnSet G H e {z | z ≠ x}) :
    x ∈ core G ↔ e x ∈ core H := by
  have m : OnSet H G e.symm {z | z ≠ e x} := by
    apply h.inverse.mono
    intro y hy
    exact ⟨e.symm y,fun q => hy (e.symm_apply_eq.mp q),e.apply_symm_apply _⟩
  constructor
  · intro k
    by_contra n
    exact outside_card m n (by simpa using k)
  · exact fun k => by by_contra n; exact outside_card h n k

lemma core_size (hd : SameDeck G H) : (core G).ncard = (core H).ncard := by
  obtain ⟨σ,cards⟩ := hd
  have f (x : V) : x ∈ core G ↔ σ x ∈ core H := by
    obtain ⟨e,he,h⟩ := extendCard (cards x)
    rw [← he]
    exact core_match h
  have eq : σ '' core G = core H := by
    ext y
    obtain ⟨x,rfl⟩ := σ.surjective y
    simpa using f x
  rw [← eq,Set.ncard_image_of_injective _ σ.injective]

private def Wing (G : SimpleGraph V) (X : Set V) := ∃ U, Large G U ∧ X ∈ pieces G Uᶜ

lemma outside_wing (nx : x ∉ core G) : ∃ X, Wing G X ∧ x ∈ X := by
  have h : ¬ ∀ U, Large G U → x ∈ U := nx
  push Not at h
  obtain ⟨U,c,i⟩ := h
  exact ⟨part G Uᶜ x,⟨U,c,part_piece _ i⟩,self_part _ i⟩

lemma Wing.sub (h : Wing G X) : X ⊆ (core G)ᶜ := by
  obtain ⟨_,k,m⟩ := h
  exact fun _ i j => m.1.1 i (k.sub j)

lemma Wing.size (h : Wing G X) : 2 * X.ncard + 2 ≤ Fintype.card V := by
  obtain ⟨U,c,h⟩ := h
  have k := Set.ncard_le_ncard h.1.1
  have t := Set.ncard_add_ncard_compl U
  rw [Nat.card_eq_fintype_card] at t
  have := c.2
  omega

lemma Wing.absorb (h : Wing G X) (f : Boundary G X a b)
    (s : Large G W) (na : a ∉ W) : X ⊆ Wᶜ := by
  obtain ⟨U,t,p⟩ := h
  have m : ¬ U ∩ W ⊆ {b} := by
    intro c
    have k := Set.ncard_le_ncard c
    have n := t.card_inter s
    rw [Set.ncard_singleton] at k
    omega
  obtain ⟨y,⟨yu,yw⟩,yb⟩ := Set.not_subset.mp m
  intro x hx xw
  have hw : x ∈ W \ {b} := ⟨xw,(f.sub hx).2⟩
  have yn : y ∉ X := fun k => p.1.1 k yu
  obtain ⟨i,hi,j,hj,n,e⟩ := part_cross (s.1.2 b) hw ⟨yw,yb⟩ hx yn
  rcases f.ends j n ⟨i,hi,e.symm⟩ with eq | eq
  · exact na (eq ▸ hj.1)
  · exact hj.2 eq

lemma max_wing (free : ¬ HasK4Minor G) (conn : Bicon G) (nx : x ∉ core G) :
    Wing G (part G (core G)ᶜ x) ∧ ∃ a ∈ core G, ∃ b ∈ core G,
      Boundary G (part G (core G)ᶜ x) a b := by
  obtain ⟨T,t,i⟩ := outside_wing nx
  let F := {X | Wing G X ∧ x ∈ X}
  obtain ⟨X,⟨w,hx⟩,max⟩ := Set.exists_max_image F Set.ncard (Set.toFinite _) ⟨T,t,i⟩
  obtain ⟨U,l,p⟩ := w
  have w : Wing G X := ⟨U,l,p⟩
  obtain ⟨a,_,b,_,h⟩ := exterior_boundary free conn l.1 p
  have bound {a b : V} (f : Boundary G X a b) : a ∈ core G := by
    intro W g
    by_contra n
    have sx := w.absorb f g n
    have sub := component_in p.2 sx hx
    have c : Wing G (part G Wᶜ x) := ⟨W,g,part_piece G (sx hx)⟩
    obtain ⟨u,hu,e⟩ := f.left
    have k : a ∈ part G Wᶜ x := part_edge (sub hu) n e.symm
    have lt : X ⊂ part G Wᶜ x := ⟨sub,fun i => f.na (i k)⟩
    exact (Set.ncard_lt_ncard lt).not_ge (max _ ⟨c,sub hx⟩)
  have ha := bound h
  have hb := bound h.flip
  have cl : ClosedIn G (core G)ᶜ X :=
    ⟨w.sub,fun i hi j hj e => h.closed.2 i hi j
      ⟨fun u => hj (u.symm ▸ ha),fun u => hj (u.symm ▸ hb)⟩ e⟩
  have eq := piece_eq (show X ∈ pieces G (core G)ᶜ from ⟨cl,p.2⟩) hx
  rw [← eq]
  exact ⟨w,a,ha,b,hb,h⟩

end OMA.Poles

namespace OMA.Poles

open OMA.S_mse_23945_c2

variable {V : Type} {G : SimpleGraph V} {U X Y : Set V} {a b c x y z v : V}

private def Strong (G : SimpleGraph V) (a b : V) : Prop := G.Adj a b ∨ (Frame.mk G a b).Tri

lemma three_of_parts (hx : x ∈ Away a b) (hy : y ∈ Away a b) (hz : z ∈ Away a b)
    (xy : y ∉ part G (Away a b) x) (xz : z ∉ part G (Away a b) x)
    (yz : z ∉ part G (Away a b) y) : (Frame.mk G a b).Tri := by
  intro S T hs ht cs ct
  by_contra n
  have f (i : V) (hi : i ∈ Away a b) : i ∈ S ∪ T := by
    by_contra k
    exact n ⟨i,hi,k⟩
  rcases f x hx with s | t
  · rcases f y hy with s' | t'
    · exact xy ⟨_,hs,cs,s,s'⟩
    rcases f z hz with u | u
    · exact xz ⟨_,hs,cs,s,u⟩
    exact yz ⟨_,ht,ct,t',u⟩
  · rcases f y hy with s' | t'
    · rcases f z hz with u | u
      · exact yz ⟨_,hs,cs,s',u⟩
      exact xz ⟨_,ht,ct,t,u⟩
    exact xy ⟨_,ht,ct,t,t'⟩

lemma pair_not_in (h : X ⊆ Away a b) : a ∉ X ∧ b ∉ X :=
  ⟨fun k => (h k).1 rfl,fun k => (h k).2 rfl⟩

lemma ClosedIn.boundary (h : ClosedIn G (Away a b) X)
    (hx : x ∈ X) (hy : y ∉ X) (e : G.Adj x y) :
    y = a ∨ y = b := by
  by_contra! n
  exact hy (h.2 x hx y n e)

variable [Finite V]

lemma join_poles (c : Bicon G) (ab : a ≠ b) (hs : X ∈ pieces G (Away a b))
    (s : Strong G a b) (hv : v ∈ Away a b) :
    b ∈ part G (Xᶜ \ {v}) a := by
  have aa : a ∈ Xᶜ \ {v} := ⟨(pair_not_in hs.1.1).1,hv.1.symm⟩
  have bb : b ∈ Xᶜ \ {v} := ⟨(pair_not_in hs.1.1).2,hv.2.symm⟩
  rcases s with e | t
  · exact part_edge (self_part _ aa) bb e
  obtain ⟨z,hz,zn⟩ := t X (part G (Away a b) v) hs.1.1 part_sub hs.2 (part_conn _ hv)
  have sub : part G (Away a b) z ⊆ Xᶜ \ {v} := by
    intro w hw
    exact ⟨fun k => zn (Or.inl (hs.1.step k (part_rev hw))),
      fun i => zn (Or.inr (part_rev (show v ∈ part G (Away a b) z by
        rw [← (show w = v from i)]; exact hw)))⟩
  have l := Frame.live_of_bicon ⟨G,a,b⟩ c ab z hz
  have ht := sub (self_part G hz)
  exact part_trans (part_anchor aa ht l.1 sub) (part_rev (part_anchor bb ht l.2 sub))

lemma cut_closed_conn (c : Bicon G) (h : ClosedIn G (Away a b) X)
    {r : V} (hr : r ∈ Xᶜ \ {v}) (m : ∀ p, p = a ∨ p = b → p ≠ v →
      p ∈ part G (Xᶜ \ {v}) r) : (G.induce (Xᶜ \ {v})).Connected := by
  apply connected_of_part hr
  intro z hz
  by_contra nz
  have hn : r ∉ part G (Xᶜ \ {v}) z := fun k => nz (part_rev k)
  obtain ⟨q,hq,nq,p,hp,e⟩ := part_exit (c v) (x := z) (y := r) hz.2 hr.2 hz hn
  have qX : q ∈ X := by by_contra f; exact nq ⟨f,hq⟩
  have pX : p ∉ X := (part_sub hp).1
  have k := m p (h.boundary qX pX e.symm) (part_sub hp).2
  exact nz (part_trans k (part_rev hp))

lemma Strong.solid_compl (s : Strong G a b) (c : Bicon G) (ab : a ≠ b)
    (p : X ∈ pieces G (Away a b)) : Solid G Xᶜ := by
  obtain ⟨na,nb⟩ := pair_not_in p.1.1
  have all (v : V) : (G.induce (Xᶜ \ {v})).Connected := by
    by_cases va : v = a
    · subst v
      have hb : b ∈ Xᶜ \ {a} := ⟨nb,ab.symm⟩
      apply cut_closed_conn c p.1 hb
      rintro i (rfl | rfl) ne
      · contradiction
      · exact self_part _ hb
    have ha : a ∈ Xᶜ \ {v} := ⟨na,Ne.symm va⟩
    apply cut_closed_conn c p.1 ha
    rintro i (rfl | rfl) ne
    · exact self_part _ ha
    · exact join_poles c ab p s ⟨va,ne.symm⟩
  refine ⟨?_,all⟩
  obtain ⟨z,hz⟩ := conn_nonempty p.2
  have n : z ∉ Xᶜ := fun k => k hz
  have e : Xᶜ \ {z} = Xᶜ := Set.sdiff_singleton_eq_self n
  have k := all z
  rw [e] at k
  exact k

end OMA.Poles

namespace OMA.Poles

variable {V : Type} [Fintype V] {G : SimpleGraph V} {U X Y : Set V} {a b c x y z v : V}

lemma Strong.core_large (s : Strong G a b) (c : Bicon G) (ab : a ≠ b)
    (hx : x ∈ core G) (p : X ∈ pieces G (Away a b)) (m : x ∈ X) :
    Fintype.card V ≤ 2 * X.ncard + 1 := by
  by_contra! n
  have k := Set.ncard_add_ncard_compl X
  rw [Nat.card_eq_fintype_card] at k
  have l : Large G Xᶜ := ⟨s.solid_compl c ab p, by omega⟩
  exact l.sub hx m

lemma Strong.same_side (s : Strong G a b) (c : Bicon G) (ab : a ≠ b)
    (hx : x ∈ core G) (hy : y ∈ core G) (ax : x ∈ Away a b) (ay : y ∈ Away a b) :
    y ∈ part G (Away a b) x := by
  by_contra n
  have m := s.core_large c ab hx (part_piece G ax) (self_part _ ax)
  have k := s.core_large c ab hy (part_piece G ay) (self_part _ ay)
  have d := parts_disjoint n
  have eq := Set.ncard_union_eq d
  have le : (part G (Away a b) x ∪ part G (Away a b) y).ncard ≤ (Away a b).ncard :=
    Set.ncard_le_ncard (Set.union_subset part_sub part_sub)
  have := away_count ab
  omega

lemma core_pair_bound (free : ¬ OMA.S_mse_23945_c2.HasK4Minor G) (conn : Bicon G)
    (eq : core G = {a,b}) (k : ℕ) (hk : Fintype.card V ≤ 2*k+3) :
    Thin G k (Away a b) := by
  intro X hx c
  obtain ⟨x,m⟩ := conn_nonempty c
  have h : Away a b = (core G)ᶜ := by
    rw [eq]
    ext z
    simp [Away]
  rw [h] at hx
  have w := (max_wing (G := G) (x := x) free conn (hx m)).1
  have u := w.size
  have n := Set.ncard_le_ncard (component_in c hx m)
  omega

end OMA.Poles

namespace OMA.Poles
open OMA.S_mse_23945_c2

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y z a b v r : V} {A B C U : Set V}

lemma core_piece (free : ¬ HasK4Minor G) (conn : Bicon G)
    (p : X ∈ pieces G (core G)ᶜ) :
    Wing G X ∧ ∃ a ∈ core G, ∃ b ∈ core G, Boundary G X a b := by
  obtain ⟨x,hx⟩ := conn_nonempty p.2
  rw [piece_eq p hx]
  exact max_wing free conn (p.1.1 hx)

end OMA.Poles

namespace OMA.Poles
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y z a b v r : V} {A B U X Y : Set V}

lemma large_core (free : ¬ HasK4Minor G) (conn : Bicon G) (hV : 5 ≤ Fintype.card V) :
    2 ≤ (core G).ncard := by
  by_cases h : ∀ x, x ∈ core G
  · have e : core G = Set.univ := Set.eq_univ_of_forall h
    rw [e,Set.ncard_univ,Nat.card_eq_fintype_card]
    omega
  push Not at h
  obtain ⟨x,hx⟩ := h
  obtain ⟨_,a,ha,b,hb,m⟩ := max_wing free conn hx
  have c := Set.ncard_le_ncard (show ({a,b} : Set V) ⊆ core G from
    Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))
  rw [Set.ncard_pair m.ne] at c
  exact c

omit [Fintype V] in
lemma part_cross_both {S : Set V} (h : (G.induce U).Connected) (hx : x ∈ U) (hy : y ∈ U)
    (hs : x ∈ S) (ht : y ∉ S) :
    ∃ p ∈ S, p ∈ U ∧ ∃ q ∈ U, q ∉ S ∧ G.Adj p q := by
  obtain ⟨w⟩ := h.preconnected ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨p,hp,q,hq,he⟩ := PartialTwoTree.walk_crosses_set (G := G.induce U)
    {u | u.1 ∈ S} w hs ht
  exact ⟨p,hp,p.2,q,q.2,hq,he⟩

end OMA.Poles

namespace OMA.Poles
open OMA.S_mse_23945_c2

variable {V : Type} {G : SimpleGraph V} {a b x y z : V} {U S D T X W : Set V}

lemma Solid.close [Finite V] (s : Solid G U) (w : Solid G W) (h : U ⊆ D) (d : D ⊆ W)
    (f : ∀ i ∈ D, i ∉ U → ∀ j ∈ W, G.Adj i j → j ∈ D) : Solid G D := by
  have cut (R : Set V) (k : (G.induce (U \ R)).Connected)
      (m : (G.induce (W \ R)).Connected) : (G.induce (D \ R)).Connected := by
    obtain ⟨r,hr⟩ := conn_nonempty k
    have rD : r ∈ D \ R := ⟨h hr.1,hr.2⟩
    apply connected_of_part rD
    intro x hx
    by_contra n
    have p : r ∉ part G (D \ R) x := fun i => n (part_rev i)
    obtain ⟨q,hq,nq,y,hy,e⟩ := part_exit m
      (show x ∈ W \ R from ⟨d hx.1,hx.2⟩) ⟨d rD.1,rD.2⟩ hx p
    have ny : y ∉ U := fun i => n (part_trans
      (component_in k (Set.sdiff_subset_sdiff h Set.Subset.rfl) hr ⟨i,(part_sub hy).2⟩)
      (part_rev hy))
    exact nq ⟨f y (part_sub hy).1 ny q hq.1 e,hq.2⟩
  have emp (R : Set V) : R \ ∅ = R := by ext; simp
  have t := cut ∅
  rw [emp,emp,emp] at t
  exact ⟨t s.1 w.1,fun v => cut {v} (s.2 v) (w.2 v)⟩

lemma Solid.single_edge (e : G.Adj a b) : Solid G {a,b} := by
  have eq : ({a,b} : Set V) = {a} ∪ {b} := by ext; simp; tauto
  have c : (G.induce ({a,b} : Set V)).Connected := by
    rw [eq]
    exact Meet.join (G := G) ⟨a,rfl,b,rfl,e⟩ (conn_single G _) (conn_single G _)
  refine ⟨c,fun z => ?_⟩
  by_cases za : z = a
  · subst z
    have h : ({a,b} : Set V) \ {a} = {b} := by have := e.ne; ext; simp; grind
    rw [h]
    exact conn_single G _
  by_cases zb : z = b
  · subst z
    have h : ({a,b} : Set V) \ {b} = {a} := by have := e.ne; ext; simp; grind
    rw [h]
    exact conn_single G _
  rw [Set.sdiff_singleton_eq_self (fun m => m.elim za zb)]
  exact c

end OMA.Poles

namespace OMA.Poles
open OMA.S_mse_23945_c2

variable {V : Type} {G : SimpleGraph V} {a b x y z : V} {U S D T X Y W Z : Set V}

lemma solid_all (cg : G.Connected) (conn : Bicon G) : Solid G Set.univ := by
  refine ⟨G.induceUnivIso.connected_iff.mpr cg,fun v => ?_⟩
  have e : (Set.univ \ {v} : Set V) = {w | w ≠ v} := by ext; simp
  rw [e]
  exact conn v

variable [Fintype V]

private def Through (G : SimpleGraph V) (a b : V) (T : Set V) : Prop :=
  T ⊆ Away a b ∧ (G.induce T).Connected ∧ Touch G a T ∧ Touch G b T

lemma middle (h : (G.induce U).Connected) (aU : a ∈ U) (bU : b ∈ U)
    (l : a ≠ b) (g : ¬ G.Adj a b) : ∃ R ⊆ U, Through G a b R := by
  let S := U \ {b}
  have aa : a ∈ S := ⟨aU,l⟩
  have n : b ∉ part G S a := fun i => (part_sub i).2 rfl
  obtain ⟨j,hj,k,x,hx,e⟩ := part_exit h aU bU aa n
  have jb : j = b := by by_contra d; exact k ⟨hj,d⟩
  subst j
  let T := S \ {a}
  have i : x ∈ T := ⟨part_sub hx,fun xa => g ((show x = a from xa) ▸ e)⟩
  have c := part_conn G aa
  have q := self_part G aa
  have s : part G S a \ {a} ⊆ T := Set.sdiff_subset_sdiff part_sub Set.Subset.rfl
  have t := part_contacts c q hx (show x ≠ a from i.2)
  exact ⟨part G T x,part_sub.trans (Set.sdiff_subset.trans Set.sdiff_subset),
    fun _ j => ⟨(part_sub j).2,(part_sub j).1.2⟩,part_conn G i,
    t.mono (part_mono G x s),x,self_part G i,e.symm⟩

end OMA.Poles

namespace OMA.Poles

private structure Tile (V : Type) where
  g : SimpleGraph V
  a : V
  b : V
  body : Set V

variable {V : Type}

namespace Tile
variable {A B C : Tile V} {e d : V ≃ V}

private def flip (A : Tile V) : Tile V := ⟨A.g,A.b,A.a,A.body⟩

private def all (A : Tile V) : Set V := {A.a,A.b} ∪ A.body

private def Matches (A B : Tile V) (e : V ≃ V) : Prop :=
  e A.a = B.a ∧ e A.b = B.b ∧ e '' A.body = B.body ∧ OnSet A.g B.g e A.all

lemma Matches.full (m : A.Matches B e) : e '' A.all = B.all := by
  rw [all,all,Set.image_union,Set.image_insert_eq,Set.image_singleton,m.1,m.2.1,m.2.2.1]

lemma Matches.inv (m : A.Matches B e) : B.Matches A e.symm := by
  refine ⟨e.symm_apply_eq.mpr m.1.symm,e.symm_apply_eq.mpr m.2.1.symm,?_,?_⟩
  · rw [← m.2.2.1]
    simp
  · rw [← m.full]
    exact m.2.2.2.inverse

lemma Matches.trans (m : A.Matches B e) (n : B.Matches C d) : A.Matches C (e.trans d) := by
  refine ⟨by simp [m.1,n.1],by simp [m.2.1,n.2.1],?_,?_⟩
  · rw [← n.2.2.1,← m.2.2.1,Set.image_image]; rfl
  intro x hx y hy
  have s : Set.MapsTo e A.all B.all := Set.mapsTo_iff_image_subset.mpr m.full.subset
  exact (n.2.2.2 _ (s hx) _ (s hy)).trans (m.2.2.2 x hx y hy)

lemma flip_all (A : Tile V) : A.flip.all = A.all := by
  change {A.b,A.a} ∪ A.body = {A.a,A.b} ∪ A.body
  rw [Set.pair_comm]

lemma Matches.rev (m : A.Matches B e) : A.flip.Matches B.flip e := by
  refine ⟨m.2.1,m.1,m.2.2.1,?_⟩
  rw [flip_all]
  exact m.2.2.2

private instance tileSetoid (V : Type) : Setoid (Tile V) where
  r A B := ∃ e, A.Matches B e
  iseqv := ⟨fun _ => ⟨Equiv.refl _,rfl,rfl,Set.image_id _,fun _ _ _ _ => Iff.rfl⟩,
    fun ⟨e,h⟩ => ⟨e.symm,h.inv⟩,fun ⟨e,h⟩ ⟨d,k⟩ => ⟨e.trans d,h.trans k⟩⟩

end Tile

private def Color (V : Type) := Quotient (Tile.tileSetoid V)

private def Tile.color (A : Tile V) : Color V := Quotient.mk _ A

lemma Tile.color_eq {A B : Tile V} : A.color = B.color ↔ ∃ e, A.Matches B e :=
  Quotient.eq

private def Color.flip : Color V → Color V :=
  Quotient.map Tile.flip (by rintro a b ⟨e,h⟩; exact ⟨e,h.rev⟩)

lemma Color.flip_flip (c : Color V) : c.flip.flip = c := by
  induction c using Quotient.inductionOn with
  | _ A => rfl

private noncomputable def Color.size : Color V → ℕ :=
  Quotient.lift (fun A : Tile V => A.body.ncard) (by
    rintro a b ⟨e,h⟩
    rw [← h.2.2.1,Set.ncard_image_of_injective _ e.injective])

lemma Color.size_flip (c : Color V) : c.flip.size = c.size := by
  induction c using Quotient.inductionOn with
  | _ A => rfl

namespace Tile

variable {A B : Tile V} {e : V ≃ V} {x y : V}

private def drop (A : Tile V) (p : V × V) : Tile V :=
  ⟨A.g,A.a,A.b,A.body \ {p.1,p.2}⟩

private def low (A : Tile V) (x : V) : Prop :=
  (A.g.neighborSet x ∩ A.all).ncard ≤ 2

private def ThinPair (A : Tile V) (p : V × V) : Prop :=
  p.1 ∈ A.body ∧ p.2 ∈ A.body ∧ (p.1 = p.2 ∨ A.g.Adj p.1 p.2) ∧ A.low p.1 ∧ A.low p.2

private def cuts (A : Tile V) := {p | A.ThinPair p ∧ Solid A.g (A.drop p).all}

private def move (e : V ≃ V) : V × V ≃ V × V := Equiv.prodCongr e e

lemma Matches.drop (m : A.Matches B e) (p : V × V) :
    (A.drop p).Matches (B.drop (move e p)) e := by
  refine ⟨m.1,m.2.1,?_,m.2.2.2.mono ?_⟩
  · change e '' (A.body \ {p.1,p.2}) = B.body \ {e p.1,e p.2}
    rw [Set.image_sdiff e.injective,m.2.2.1,Set.image_insert_eq,Set.image_singleton]
  exact Set.union_subset_union Set.Subset.rfl Set.sdiff_subset

lemma Matches.low (m : A.Matches B e) (hx : x ∈ A.body) : A.low x ↔ B.low (e x) := by
  have s : e '' (A.g.neighborSet x ∩ A.all) = B.g.neighborSet (e x) ∩ B.all := by
    ext z
    obtain ⟨y,rfl⟩ := e.surjective z
    have im (U : Set V) : e y ∈ e '' U ↔ y ∈ U := by simp
    rw [im,Set.mem_inter_iff,Set.mem_inter_iff,← m.full,im]
    exact and_congr_left fun h => (m.2.2.2 x (Or.inr hx) y h).symm
  unfold Tile.low
  rw [← s,Set.ncard_image_of_injective _ e.injective]

lemma Matches.pair (m : A.Matches B e) {p : V × V} (h : A.ThinPair p) :
    B.ThinPair (move e p) := by
  have s : Set.MapsTo e A.body B.body := Set.mapsTo_iff_image_subset.mpr m.2.2.1.subset
  exact ⟨s h.1,s h.2.1,h.2.2.1.imp (congrArg e)
    (m.2.2.2 _ (Or.inr h.1) _ (Or.inr h.2.1)).mpr,
    (m.low h.1).mp h.2.2.2.1,(m.low h.2.1).mp h.2.2.2.2⟩

lemma Matches.cut (m : A.Matches B e) {p : V × V} (h : p ∈ A.cuts) :
    move e p ∈ B.cuts := by
  refine ⟨m.pair h.1,?_⟩
  rw [← (m.drop p).full]
  exact h.2.image (m.drop p).2.2.2

lemma Matches.cuts (m : A.Matches B e) : Set.BijOn (move e) A.cuts B.cuts := by
  refine ⟨fun _ h => m.cut h,(move e).injective.injOn,?_⟩
  intro p hp
  exact ⟨_,m.inv.cut hp,(move e).apply_symm_apply p⟩

lemma flip_drop (A : Tile V) (p : V × V) : (A.flip.drop p) = (A.drop p).flip := rfl

lemma flip_pair (A : Tile V) (p : V × V) : A.flip.ThinPair p ↔ A.ThinPair p := by
  unfold ThinPair low
  rw [flip_all]
  rfl

lemma flip_cuts (A : Tile V) : A.flip.cuts = A.cuts := by
  ext p
  simp only [cuts,Set.mem_ofPred_eq,flip_pair,flip_drop,flip_all]
  rfl

lemma drop_smaller [Finite V] {p : V × V} (h : A.ThinPair p) :
    (A.drop p).body.ncard < A.body.ncard :=
  Set.ncard_lt_ncard ⟨Set.sdiff_subset,fun f => (f h.1).2 (Or.inl rfl)⟩

end Tile
end OMA.Poles

namespace OMA.Poles

open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {a b c d v w x y z : V}
  {X : Set V} {p : V × V}

private def erased (p : V × V) : Set V := {p.1,p.2}

omit [Fintype V] in
lemma erased_image (e : V ≃ V) (p : V × V) : e '' erased p = erased (Tile.move e p) := by
  rw [erased,Set.image_insert_eq,Set.image_singleton]
  rfl

omit [Fintype V] in
lemma erased_size (p : V × V) : (erased p).ncard ≤ 2 := by
  by_cases h : p.1 = p.2
  · simp [erased,h]
  · exact (Set.ncard_pair h).le

private def Light (G : SimpleGraph V) (p : V × V) : Prop :=
  (p.1 = p.2 ∨ G.Adj p.1 p.2) ∧ (G.neighborSet p.1).ncard ≤ 2 ∧
    (G.neighborSet p.2).ncard ≤ 2

lemma Narrow.light (h : Narrow G a b X) (high : NearHigh G) :
    ∃ p, X = erased p ∧ Light G p := by
  obtain ⟨v,hv,ev⟩ := h.left
  obtain ⟨w,hw,ew⟩ := h.right
  have e := h.ends high hv ev hw ew
  refine ⟨(v,w),e,?_,narrow_degrees G _ _ _ h _ hv,narrow_degrees G _ _ _ h _ hw⟩
  by_cases vw : v = w
  · exact Or.inl vw
  obtain ⟨z,hz,f⟩ := (h.tail hv ev hw ew vw).2
  have zX := hz.1
  rw [e] at zX
  have zw : z = w := zX.resolve_left hz.2
  exact Or.inr (zw ▸ f)

end OMA.Poles

namespace OMA.Poles
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {a b c d v w x y z : V}
  {e : V ≃ V} {X : Set V} {p : V × V}

lemma light_neighbor (he : OnSet G H e {z | z ≠ v}) (hw : G.Adj v w)
    (m : 2 ≤ (H.neighborSet (e w)).ncard) (l : (G.neighborSet w).ncard ≤ 2) :
    H.Adj (e v) (e w) ∧ (H.neighborSet (e w)).ncard ≤ 2 := by
  have k : e '' (G.neighborSet w \ {v}) = H.neighborSet (e w) \ {e v} := by
    ext u
    obtain ⟨y,rfl⟩ := e.surjective u
    have im (S : Set V) : e y ∈ e '' S ↔ y ∈ S := by simp
    rw [im,Set.mem_sdiff,Set.mem_sdiff,Set.mem_singleton_iff,Set.mem_singleton_iff,
      e.injective.eq_iff]
    exact and_congr_left (fun h => (he w hw.ne' y h).symm)
  have t := Set.ncard_sdiff_singleton_add_one
    (show v ∈ G.neighborSet w from hw.symm) (Set.toFinite _)
  rw [← Set.ncard_image_of_injective _ e.injective,k] at t
  have adj : e v ∈ H.neighborSet (e w) := by
    by_contra n
    rw [Set.sdiff_singleton_eq_self n] at t
    omega
  have j := Set.ncard_sdiff_singleton_add_one adj (Set.toFinite _)
  exact ⟨(show H.Adj (e w) (e v) from adj).symm,by omega⟩

end OMA.Poles

namespace OMA.Poles

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {a b c d u v w x y z : V}
  {e : V ≃ V} {W U X Y Z D R : Set V} {p q : V × V}

omit [Fintype V] in
lemma SamePair.rev (h : SamePair a b c d) : SamePair c d a b := by
  rcases h with ⟨i,j⟩ | ⟨i,j⟩
  · exact Or.inl ⟨i.symm,j.symm⟩
  · exact Or.inr ⟨j.symm,i.symm⟩

end OMA.Poles

namespace OMA.Poles

variable {V : Type} {G H : SimpleGraph V} {a b c d u v w x y z : V}
  {e : V ≃ V} {W U X Y Z D R : Set V} {p q : V × V}

lemma Through.image (h : Through G a b R) (he : OnSet G H e U)
    (ha : a ∈ U) (hb : b ∈ U) (s : R ⊆ U) : Through H (e a) (e b) (e '' R) := by
  refine ⟨?_,(he.mono s).iso.some.connected_iff.mp h.2.1,
    h.2.2.1.image s he ha,h.2.2.2.image s he hb⟩
  rw [← away_image]
  exact Set.image_mono h.1

lemma Through.flip (h : Through G a b R) : Through G b a R :=
  ⟨by rw [away_comm]; exact h.1,h.2.1,h.2.2.2,h.2.2.1⟩

end OMA.Poles

namespace OMA.Poles

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {a b c d u v w x y z : V}
  {e : V ≃ V} {W U X Y Z D R : Set V} {p q : V × V}

lemma Narrow.one_two (h : Narrow G a b X) (n : NearHigh G) : 1 ≤ X.ncard ∧ X.ncard ≤ 2 := by
  obtain ⟨p,rfl,_⟩ := h.light n
  exact ⟨(Set.ncard_pos (Set.toFinite _)).mpr ⟨p.1,Or.inl rfl⟩,erased_size _⟩

end OMA.Poles

namespace OMA.Poles
open Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {a b x y : V} {X Y : Set V} {p : V × V}

private def Reflects (G : SimpleGraph V) (a b : V) (X : Set V) : Prop :=
  ∃ e : V ≃ V, (∀ x ∉ X, e x = x) ∧ e '' X = X ∧
    (Frame.mk G a b).Fits (Frame.mk G b a) e X

lemma Narrow.reflects (h : Narrow G a b X) (n : NearHigh G) : Reflects G a b X := by
  obtain ⟨x,hx,i⟩ := h.left
  obtain ⟨y,hy,j⟩ := h.right
  have eq := h.ends n hx i hy j
  let e := Equiv.swap x y
  have u : e x = y := Equiv.swap_apply_left _ _
  have v : e y = x := Equiv.swap_apply_right _ _
  have f : G.Adj b x ↔ G.Adj a y := by
    constructor
    · intro k
      have xy := h.flip.first hy j hx k
      rw [← xy]; exact i
    · intro k
      have yx := h.first hx i hy k
      rw [← yx]; exact j
  rw [eq]
  refine ⟨e,?_,?_,?_,?_,?_⟩
  · intro z nz
    exact Equiv.swap_apply_of_ne_of_ne (fun k => nz (Or.inl k)) (fun k => nz (Or.inr k))
  · rw [Set.image_insert_eq,Set.image_singleton,u,v,Set.pair_comm]
  · rintro z (rfl | rfl) w (rfl | rfl) <;> simp [u,v,G.adj_comm]
  · change ∀ z ∈ ({x,y} : Set V), G.Adj b (e z) ↔ G.Adj a z
    rintro z (rfl | rfl)
    · rw [u]; exact iff_of_true j i
    rw [v]; exact f
  · change ∀ z ∈ ({x,y} : Set V), G.Adj a (e z) ↔ G.Adj b z
    rintro z (rfl | rfl)
    · rw [u]; exact f.symm
    rw [v]; exact iff_of_true i j

end OMA.Poles

namespace OMA.Poles
open OMA.S_mse_23945_c2

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y q a b : V}
  {S T U X Y Z : Set V}

lemma peel_other (h : (G.induce S).Connected) (hx : x ∈ S) (hy : y ∈ S) (ne : y ≠ x) :
    ∃ z ∈ S, z ≠ x ∧ (G.induce (S \ {z})).Connected := by
  let F := {T : Set V | x ∈ T ∧ T ⊆ S ∧ ¬ S ⊆ T ∧ (G.induce T).Connected}
  obtain ⟨T,⟨xt,s,n,c⟩,m⟩ := Set.exists_max_image F Set.ncard (Set.toFinite _)
    ⟨{x},rfl,Set.singleton_subset_iff.mpr hx,fun i => ne (i hy),conn_single G x⟩
  obtain ⟨z,hz,nz,d,_⟩ := conn_extend c h s n
  have t : S ⊆ T ∪ {z} := by
    by_contra o
    have i := m _ ⟨Or.inl xt,Set.union_subset s (Set.singleton_subset_iff.mpr hz),o,d⟩
    exact (Set.ncard_lt_ncard (show T ⊂ T ∪ {z} from ⟨Set.subset_union_left,
      fun l => nz (l (Or.inr rfl))⟩)).not_ge i
  have e : S \ {z} = T := Set.Subset.antisymm
    (fun _ i => (t i.1).resolve_right i.2) (Set.subset_sdiff_singleton s nz)
  exact ⟨z,hz,fun k => nz (k.symm ▸ xt),by rw [e]; exact c⟩

omit [Fintype V] in
lemma cut_touch (h : y ∉ part G (U \ S) x) (hx : x ∈ U \ S)
    (m : y ∈ part G (U \ (S \ {q})) x) : Touch G q (part G (U \ S) x) := by
  obtain ⟨W,w,c,i,j⟩ := m
  obtain ⟨z,hz,n,t,ht,g⟩ := part_exit c i j hx h
  have e : z = q := by
    by_contra l
    exact n ⟨(w hz).1,fun u => (w hz).2 ⟨u,l⟩⟩
  exact ⟨_,ht,e ▸ g.symm⟩

lemma cut_pair_minor (d : Disjoint Y U) (t : Through G a b Y)
    (s : S ⊆ U) (ha : a ∈ U \ S) (hb : b ∈ U \ S) (sep : b ∉ part G (U \ S) a)
    (h : (G.induce S).Connected) (hx : x ∈ S) (hy : y ∈ S) (ne : y ≠ x)
    (cx : (G.induce (S \ {x})).Connected)
    (p : b ∈ part G (U \ (S \ {x})) a) (q : b ∈ part G (U \ (S \ {y})) a) :
    HasK4Minor G := by
  let A := part G (U \ S) a
  let B := part G (U \ S) b
  have aa : a ∈ A := self_part G ha
  have bb : b ∈ B := self_part G hb
  have l : Meet G A Y := ⟨a,aa,t.2.2.1⟩
  have ad : Disjoint (A ∪ Y) S :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_left.mpr (fun _ h i => (part_sub h).2 i),d.mono_right s⟩
  have bd : Disjoint B S := Set.disjoint_left.mpr (fun _ h i => (part_sub h).2 i)
  have ab : Disjoint (A ∪ Y) B := Set.disjoint_union_left.mpr
    ⟨parts_disjoint sep,d.mono_right (part_sub.trans Set.sdiff_subset)⟩
  have sp : a ∉ B := fun i => sep (part_rev i)
  have one : ({x} : Set V) ⊆ S := Set.singleton_subset_iff.mpr hx
  have ys : y ∈ S \ {x} := ⟨hy,ne⟩
  have m := part_contacts h hx hy ne
  exact four_sets (l.join (part_conn _ ha) t.2.1) (part_conn _ hb) (conn_single G x) cx
    ab (ad.mono_right one) (ad.mono_right Set.sdiff_subset)
    (bd.mono_right one) (bd.mono_right Set.sdiff_subset)
    (Set.disjoint_singleton_left.mpr (fun j => j.2 rfl))
    (Meet.symm ⟨b,bb,t.2.2.2.mono Set.subset_union_right⟩)
    ((cut_touch sep ha p).mono Set.subset_union_left).meet.symm
    (Meet.symm ⟨y,ys,(cut_touch sep ha q).mono Set.subset_union_left⟩)
    (cut_touch sp hb (part_rev p)).meet.symm
    (Meet.symm ⟨y,ys,cut_touch sp hb (part_rev q)⟩)
    (m.mono part_sub).meet

theorem single_cut (free : ¬ HasK4Minor G) (d : Disjoint Y U) (t : Through G a b Y)
    (s : Z ⊆ U) (ha : a ∈ U \ Z) (hb : b ∈ U \ Z)
    (c : (G.induce Z).Connected) (k : b ∉ part G (U \ Z) a) :
    ∃ x ∈ Z, b ∉ part G (U \ {x}) a := by
  let F := {S : Set V | S ⊆ Z ∧ (G.induce S).Connected ∧ b ∉ part G (U \ S) a}
  obtain ⟨S,⟨i,h,sep⟩,min⟩ := Set.exists_min_image F Set.ncard (Set.toFinite _)
    ⟨Z,Set.Subset.rfl,c,k⟩
  obtain ⟨z,hz⟩ := conn_nonempty h
  by_cases o : S ⊆ {z}
  · exact ⟨z,i hz,fun p => sep (part_mono G a (Set.sdiff_subset_sdiff Set.Subset.rfl o) p)⟩
  obtain ⟨w,hw,n⟩ := Set.not_subset.mp o
  obtain ⟨x,hx,xz,cx⟩ := peel_other h hz hw n
  obtain ⟨y,hy,yx,cy⟩ := peel_other h hx hz xz.symm
  have live {q} (hq : q ∈ S) (j : (G.induce (S \ {q})).Connected) :
      b ∈ part G (U \ (S \ {q})) a := by
    by_contra m
    exact (Set.ncard_lt_ncard (show S \ {q} ⊂ S from ⟨Set.sdiff_subset,fun r => (r hq).2 rfl⟩)).not_ge
      (min _ ⟨Set.sdiff_subset.trans i,j,m⟩)
  exact (free (cut_pair_minor d t (i.trans s) ⟨ha.1,fun r => ha.2 (i r)⟩
    ⟨hb.1,fun r => hb.2 (i r)⟩ sep h hx hy yx cx (live hx cx) (live hy cy))).elim

end OMA.Poles

namespace OMA.Poles
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {a b c x : V} {X U : Set V}

omit [Fintype V] in
lemma piece_through (conn : Bicon G) (ne : a ≠ b) (p : X ∈ pieces G (Away a b)) :
    Through G a b X := by
  obtain ⟨x,hx⟩ := conn_nonempty p.2
  have h := Frame.live_of_bicon ⟨G,a,b⟩ conn ne x (p.1.1 hx)
  refine ⟨p.1.1,p.2,?_⟩
  rw [piece_eq p hx]
  exact h

lemma Wing.solid (h : Wing G X) (conn : Bicon G) (cg : G.Connected) : Solid G Xᶜ := by
  obtain ⟨U,r,m⟩ := h
  apply r.1.close (solid_all cg conn) (fun _ i j => m.1.1 j i) (Set.subset_univ _)
  exact fun x hx n y _ e j => hx (m.1.2 _ j _ n e.symm)

lemma Solid.split (s : Solid G U) (free : ¬ HasK4Minor G)
    (d : Disjoint X U) (t : Through G a b X) (ha : a ∈ U) (hb : b ∈ U)
    (ab : a ≠ b) (n : ¬ G.Adj a b) :
    ∃ y ∈ U ∩ Away a b, ∃ z ∈ U ∩ Away a b, z ∉ part G (U ∩ Away a b) y := by
  obtain ⟨R,m,h⟩ := middle s.1 ha hb ab n
  obtain ⟨y,hy⟩ := conn_nonempty h.2.1
  have i : y ∈ U ∩ Away a b := ⟨m hy,h.1 hy⟩
  refine ⟨y,i,?_⟩
  by_contra! j
  have ca : a ∈ U \ (U ∩ Away a b) := ⟨ha,fun k => k.2.1 rfl⟩
  have cb : b ∈ U \ (U ∩ Away a b) := ⟨hb,fun k => k.2.2 rfl⟩
  have no : b ∉ part G (U \ (U ∩ Away a b)) a := by
    rintro ⟨W,w,c,u,v⟩
    have q : b ∉ ({a} : Set V) := ab.symm
    obtain ⟨r,hr,l,hl,nl,e⟩ := part_cross c u v (Set.mem_singleton a) q
    have eq : l = b := by by_contra k; exact (w hl).2 ⟨(w hl).1,nl,k⟩
    exact n (by rw [← (show r = a from hr),← eq]; exact e)
  obtain ⟨x,hx,g⟩ := single_cut free d t Set.inter_subset_left ca cb (connected_of_part i j) no
  exact g ⟨_,Set.Subset.rfl,s.2 x,⟨ha,hx.2.1.symm⟩,⟨hb,hx.2.2.symm⟩⟩

lemma strong_of_solid (free : ¬ HasK4Minor G) (conn : Bicon G) (ab : a ≠ b)
    (p : X ∈ pieces G (Away a b)) (s : Solid G Xᶜ) : Strong G a b := by
  by_cases e : G.Adj a b
  · exact Or.inl e
  obtain ⟨x,hx⟩ := conn_nonempty p.2
  obtain ⟨ha,hb⟩ := pair_not_in p.1.1
  obtain ⟨y,hy,z,hz,t⟩ := s.split free disjoint_compl_right (piece_through conn ab p) ha hb ab e
  refine Or.inr (three_of_parts (p.1.1 hx) hy.2 hz.2
    (fun m => hy.1 (p.1.step hx m)) (fun m => hz.1 (p.1.step hx m)) ?_)
  intro n
  have sub : part G (Away a b) y ⊆ Xᶜ ∩ Away a b :=
    fun _ m => ⟨fun j => hy.1 (p.1.step j (part_rev m)),part_sub m⟩
  exact t ⟨_,sub,part_conn G hy.2,self_part G hy.2,n⟩

lemma pair_out (h : core G = {a,b}) : (core G)ᶜ = Away a b := by
  rw [h]
  ext x
  simp [Away]

lemma pair_strong (free : ¬ HasK4Minor G) (conn : Bicon G) (cg : G.Connected)
    (ab : a ≠ b) (eq : core G = {a,b}) (p : X ∈ pieces G (Away a b)) : Strong G a b := by
  have m : X ∈ pieces G (core G)ᶜ := by rw [pair_out eq]; exact p
  exact strong_of_solid free conn ab p ((core_piece free conn m).1.solid conn cg)

end OMA.Poles

namespace OMA.Poles
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {k : ℕ}
  {a b c d x y : V} {e σ : V ≃ V} {U X : Set V} {A B : Frame V}

lemma shared_cover (conn : Bicon G) (ab : a ≠ b) (_ad : a ≠ d) (bd : b ≠ d) :
    ∀ x, x ∈ part G (Away a b) d ∨ x ∈ part G (Away a d) b ∨ x ∈ ({a} : Set V) := by
  intro x
  by_cases e : x = a
  · exact Or.inr (Or.inr e)
  by_cases t : x = b
  · subst x
    exact Or.inr (Or.inl (self_part G ⟨ab.symm,bd⟩))
  by_cases n : x ∈ part G (Away a b) d
  · exact Or.inl n
  have r : x ∈ Away a b := ⟨e,t⟩
  have m : b ∉ part G (Away a b) x := fun i => (part_sub i).2 rfl
  obtain ⟨z,hz,nz,q,hq,g⟩ := part_exit (conn a) (x := x) (y := b) e ab.symm r m
  have zb : z = b := by by_contra o; exact nz ⟨hz,o⟩
  subst z
  have inc : part G (Away a b) x ⊆ Away a d := by
    intro w hw
    exact ⟨(part_sub hw).1,fun h => n (part_rev (by rw [← h]; exact hw))⟩
  have i := component_in (part_conn G r) inc (self_part G r) hq
  exact Or.inr (Or.inl (part_rev (part_edge i ⟨ab.symm,bd⟩ g)))

lemma post_unique (conn : Bicon G) (ab : a ≠ b) (ad : a ≠ d)
    (n : 2*k+2 ≤ Fintype.card V) (h : Thin G k (Away a b)) (s : Thin G k (Away a d)) :
    b = d := by
  by_contra o
  have t := cover_size (shared_cover conn ab ad o)
  rw [Set.ncard_singleton] at t
  have := h.part_le d
  have := s.part_le b
  omega

lemma post_match (conn : Bicon H) (ab : a ≠ b) (cd : c ≠ d)
    (n : 2*k+2 ≤ Fintype.card V) (h : Thin G k (Away a b)) (s : Thin H k (Away c d))
    (ea : e a = c) (i : OnSet G H e {x | x ≠ a}) : e b = d := by
  have t := h.push (i.mono (fun _ w => w.1))
  rw [away_image,ea] at t
  exact post_unique conn (ea ▸ e.injective.ne ab) cd n t s

lemma degree_marks (ab : a ≠ b) (i : OnSet G H e {x | x ≠ a})
    (d : (G.neighborSet b).ncard = (H.neighborSet (e b)).ncard) :
    H.Adj (e a) (e b) ↔ G.Adj a b := by
  have eq : e '' (G.neighborSet b \ {a}) = H.neighborSet (e b) \ {e a} := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    have j (S : Set V) : e x ∈ e '' S ↔ x ∈ S := by simp
    rw [j,Set.mem_sdiff,Set.mem_sdiff,Set.mem_singleton_iff,Set.mem_singleton_iff,e.injective.eq_iff]
    exact and_congr_left (fun n => (i b ab.symm x n).symm)
  have m := Set.ncard_image_of_injective (G.neighborSet b \ {a}) e.injective
  rw [eq] at m
  have t : e a ∈ H.neighborSet (e b) ↔ a ∈ G.neighborSet b := by
    constructor
    · intro u
      by_contra q
      have r := Set.ncard_sdiff_singleton_add_one u (Set.toFinite _)
      rw [Set.sdiff_singleton_eq_self q] at m
      omega
    intro u
    by_contra q
    have r := Set.ncard_sdiff_singleton_add_one u (Set.toFinite _)
    rw [Set.sdiff_singleton_eq_self q] at m
    omega
  exact ⟨fun h => (show G.Adj b a from t.mp h.symm).symm,
    fun h => (show H.Adj (e b) (e a) from t.mpr h.symm).symm⟩

private def Marginal (A B : Frame V) :=
  ∃ e : V ≃ V, e A.a = B.a ∧ e A.b = B.b ∧ OnSet A.g B.g e {x | x ≠ A.a}

private structure Anchored (A B : Frame V) (σ : V ≃ V) : Prop where
  links : A.Links B σ
  left : σ A.a = B.a
  right : σ A.b = B.b
  one : Marginal A B
  two : Marginal A.flip B.flip
  sameEdge : B.g.Adj B.a B.b ↔ A.g.Adj A.a A.b

omit [Fintype V] in
lemma Anchored.symm (h : Anchored A B σ) : Anchored B A σ.symm := by
  have flip {A B : Frame V} (m : Marginal A B) : Marginal B A := by
    obtain ⟨e,x,y,i⟩ := m
    refine ⟨e.symm,e.symm_apply_eq.mpr x.symm,e.symm_apply_eq.mpr y.symm,i.inverse.mono ?_⟩
    exact fun t n => ⟨e.symm t,fun q => n ((e.symm_apply_eq.mp q).trans x),e.apply_symm_apply _⟩
  exact ⟨h.links.symm,σ.symm_apply_eq.mpr h.left.symm,σ.symm_apply_eq.mpr h.right.symm,
    flip h.one,flip h.two,h.sameEdge.symm⟩

lemma joint (n : 3 ≤ Fintype.card V) (free : ¬ HasK4Minor G) (fh : ¬ HasK4Minor H)
    (conn : Bicon G) (ch : Bicon H) (hd : SameDeck G H)
    (ab : a ≠ b) (eq : core G = {a,b}) :
    ∃ (c d : V) (σ : V ≃ V), core H = {c,d} ∧ Anchored ⟨G,a,b⟩ ⟨H,c,d⟩ σ := by
  obtain ⟨σ,f⟩ := hd
  have fe : core H = {σ a,σ b} := by
    have m : σ '' core G = core H := by
      ext y
      obtain ⟨x,rfl⟩ := σ.surjective y
      obtain ⟨e,u,h⟩ := extendCard (f x)
      have v := core_match h
      rw [u] at v
      simpa using v
    rw [← m,eq,Set.image_insert_eq,Set.image_singleton]
  let k := (Fintype.card V - 2)/2
  have u : 2*k+2 ≤ Fintype.card V := by unfold k; omega
  have v : Fintype.card V ≤ 2*k+3 := by unfold k; omega
  have p := core_pair_bound free conn eq k v
  have q := core_pair_bound fh ch fe k v
  have ne := σ.injective.ne ab
  obtain ⟨e,m,h⟩ := extendCard (f a)
  obtain ⟨g,t,i⟩ := extendCard (f b)
  have eb := post_match ch ab ne u p q m h
  have ga := post_match ch ab.symm ne.symm u
    (by rw [away_comm]; exact p) (by rw [away_comm]; exact q) t i
  have l : (Frame.mk G a b).Links ⟨H,σ a,σ b⟩ σ :=
    ⟨conn,ch,ab,ne,⟨e,by change e '' Away a b = Away (σ a) (σ b); rw [away_image,m,eb],
        h.mono (fun _ j => j.1)⟩,fun w => extendCard (f w)⟩
  refine ⟨_,_,_,fe,l,rfl,rfl,⟨e,m,eb,h⟩,⟨g,t,ga,i⟩,?_⟩
  change H.Adj (σ a) (σ b) ↔ G.Adj a b
  rw [← m,← eb]
  exact degree_marks ab h (by rw [eb]; exact deg_eq n σ f b)

end OMA.Poles

namespace OMA.Poles
namespace Frame

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {A B : Frame V}
  {a b c d x y v w : V} {k : ℕ} {P Q : Set V} {e : V ≃ V}

private def Only (A : Frame V) (P : Set V) (d : V) : Prop :=
  d ∈ P ∧ ∀ x ∈ P, A.g.Adj A.b x ↔ x = d

private structure Leaning (A : Frame V) (k : ℕ) (v d : V) (P Q : Set V) : Prop where
  piece : P ∈ pieces A.g A.out
  size : P.ncard = k
  outside : v ∉ P
  single : A.Only P d
  across : Q = part A.g (rest A.a d v) A.b
  count : Q.ncard = k
  shape : Q = insert A.b ((A.out \ P) \ {v})

lemma same_half (n : Fintype.card V = 2*k+2) (av : a ≠ v)
    (s : P.ncard ≤ k) (t : Q.ncard ≤ k)
    (m : ∀ x, x ∈ P ∨ x ∈ Q ∨ x ∈ ({a,v} : Set V)) :
    P.ncard = k ∧ Q.ncard = k ∧ Disjoint P Q := by
  have eq : (Set.univ : Set V) = P ∪ Q ∪ {a,v} := Set.Subset.antisymm
    (fun x _ => or_assoc.mpr (m x)) (Set.subset_univ _)
  have i := Set.ncard_union_le (P ∪ Q) {a,v}
  rw [← eq,Set.ncard_univ,Nat.card_eq_fintype_card,Set.ncard_pair av] at i
  have j := Set.ncard_union_add_ncard_inter P Q
  refine ⟨by omega,by omega,Set.disjoint_iff_inter_eq_empty.mpr ?_⟩
  exact (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)

lemma leaning (n : Fintype.card V = 2*k+2) (ab : A.a ≠ A.b)
    (h : Thin A.g k A.out) (hv : v ∈ A.out) (live : A.Live (A.out \ {v}))
    (hd : d ∈ A.out) (dv : d ≠ v) (q : Thin A.g k (rest A.a d v)) :
    ∃ P Q, A.Leaning k v d P Q := by
  let P := part A.g (A.out \ {v}) d
  let Q := part A.g (rest A.a d v) A.b
  have bp : A.b ∈ rest A.a d v := ⟨⟨ab.symm,hd.2.symm⟩,hv.2.symm⟩
  have s : ∀ z, z ∈ P ∨ z ∈ Q ∨ z ∈ ({A.a,v} : Set V) := by
    intro z
    by_cases za : z = A.a
    · exact Or.inr (Or.inr (Or.inl za))
    by_cases zb : z = A.b
    · subst z
      exact Or.inr (Or.inl (self_part _ bp))
    by_cases zv : z = v
    · exact Or.inr (Or.inr (Or.inr zv))
    by_cases zp : z ∈ P
    · exact Or.inl zp
    have zu : z ∈ A.out \ {v} := ⟨⟨za,zb⟩,zv⟩
    have inc : part A.g (A.out \ {v}) z ⊆ rest A.a d v := by
      intro x hx
      have m := part_sub hx
      have xd : x ≠ d := fun i => zp (part_rev (show d ∈ part A.g (A.out \ {v}) z by
        rw [← i]; exact hx))
      exact ⟨⟨m.1.1,xd⟩,m.2⟩
    exact Or.inr (Or.inl (part_anchor bp (inc (self_part _ zu)) (live _ zu).2 inc))
  have di : d ∈ A.out \ {v} := ⟨hd,dv⟩
  have dp : d ∈ P := self_part _ di
  obtain ⟨u,t,dis⟩ := same_half n hv.1.symm
    (show P.ncard ≤ k from (h.mono Set.sdiff_subset).part_le d) (q.part_le A.b) s
  have eq : P = part A.g A.out d :=
    Set.eq_of_subset_of_ncard_le (part_mono _ _ Set.sdiff_subset) ((h.part_le d).trans_eq u.symm)
  have one (z : V) (i : z ∈ P) (e : A.g.Adj A.b z) : z = d := by
    by_contra l
    have j := part_sub i
    exact Set.disjoint_left.mp dis i
      (part_edge (self_part _ bp) ⟨⟨j.1.1,l⟩,j.2⟩ e)
  obtain ⟨x,hx,m⟩ := (live d di).2
  have g : A.g.Adj A.b d := one x hx m ▸ m
  refine ⟨P,Q,by rw [eq]; exact part_piece _ hd,u,fun i => (part_sub i).2 rfl,
    ⟨dp,fun z i => ⟨one z i,fun e => e.symm ▸ g⟩⟩,rfl,t,?_⟩
  ext z
  constructor
  · intro j
    by_cases e : z = A.b
    · exact Or.inl e
    have a := part_sub j
    exact Or.inr ⟨⟨⟨a.1.1,e⟩,fun i => Set.disjoint_left.mp dis i j⟩,a.2⟩
  rintro (rfl | j)
  · exact self_part _ bp
  exact ((s z).resolve_left j.1.2).resolve_right (fun l => l.elim j.1.1.1 j.2)

private def LeanTo (A : Frame V) (k : ℕ) (v c d : V) :=
  ∃ z P Q, A.Leaning k v z P Q ∧ SamePair A.a z c d

lemma lean_options (n : Fintype.card V = 2*k+2) (ab : A.a ≠ A.b) (hm : 2 ≤ k)
    (conn : Bicon A.g) (h : Thin A.g k A.out) (hv : v ∈ A.out)
    (live : A.Live (A.out \ {v})) (keep : A.Bypass v)
    (cd : c ≠ d) (cv : c ≠ v) (dv : d ≠ v) (q : Thin A.g k (rest c d v)) :
    SamePair A.a A.b c d ∨ A.LeanTo k v c d ∨ A.flip.LeanTo k v c d := by
  have hf : Thin A.flip.g k A.flip.out := by rw [flip_out]; exact h
  have hv' : v ∈ A.flip.out := ⟨hv.2,hv.1⟩
  have lv : A.flip.Live (A.flip.out \ {v}) := by rw [flip_out]; exact live.rev
  have q' : Thin A.g k (rest d c v) := by rw [rest_comm]; exact q
  by_cases ca : c = A.a
  · subst c
    by_cases db : d = A.b
    · exact Or.inl (Or.inl ⟨rfl,db.symm⟩)
    obtain ⟨P,Q,t⟩ := leaning n ab h hv live ⟨cd.symm,db⟩ dv q
    exact Or.inr (Or.inl ⟨_,_,_,t,Or.inl ⟨rfl,rfl⟩⟩)
  by_cases cb : c = A.b
  · subst c
    by_cases da : d = A.a
    · exact Or.inl (Or.inr ⟨da.symm,rfl⟩)
    obtain ⟨P,Q,t⟩ := leaning (A := A.flip) n ab.symm hf hv' lv ⟨cd.symm,da⟩ dv q
    exact Or.inr (Or.inr ⟨_,_,_,t,Or.inl ⟨rfl,rfl⟩⟩)
  by_cases da : d = A.a
  · subst d
    obtain ⟨P,Q,t⟩ := leaning n ab h hv live ⟨ca,cb⟩ cv q'
    exact Or.inr (Or.inl ⟨_,_,_,t,Or.inr ⟨rfl,rfl⟩⟩)
  by_cases db : d = A.b
  · subst d
    obtain ⟨P,Q,t⟩ := leaning (A := A.flip) n ab.symm hf hv' lv ⟨cb,ca⟩ cv q'
    exact Or.inr (Or.inr ⟨_,_,_,t,Or.inr ⟨rfl,rfl⟩⟩)
  have hc : c ∈ A.out := ⟨ca,cb⟩
  have hd : d ∈ A.out := ⟨da,db⟩
  have reach := keep c hc d hd
  have inc : part A.g (rest c d v) A.b ⊆ part A.g (rest c d v) A.a :=
    fun _ hy => part_trans reach hy
  exfalso
  apply disjoint_bound conn hm (fun x _ => h.part_le x) hv hc hd
  rw [Set.union_eq_self_of_subset_right inc]
  have := q.part_le A.a
  omega

end Frame
end OMA.Poles

namespace OMA.Poles

variable {V : Type} {G : SimpleGraph V} {S T U X Y P Q : Set V}
  {x y z v d : V} {A B : Frame V} {e : V ≃ V} {k : ℕ}

lemma piece_same (h : S ∈ pieces G U) (i : T ∈ pieces G U) (m : x ∈ S) (n : x ∈ T) :
    S = T := (piece_eq h m).trans (piece_eq i n).symm

lemma piece_disjoint (h : S ∈ pieces G U) (i : T ∈ pieces G U) (n : S ≠ T) : Disjoint S T :=
  Set.disjoint_left.mpr (fun _ t j => n (piece_same h i t j))

lemma piece_part (p : S ∈ pieces G U) (q : x ∈ S) (n : v ∉ S) :
    S = part G (U \ {v}) x :=
  Set.Subset.antisymm (component_in p.2 (Set.subset_sdiff_singleton p.1.1 n) q)
    ((part_mono _ _ Set.sdiff_subset).trans (p.1.step q))

namespace Frame

private def side (A : Frame V) (P : Set V) := A.out \ P

private def Several (A : Frame V) (P : Set V) :=
  ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ A.g.Adj A.a x ∧ A.g.Adj A.a y

lemma Several.not_only (h : A.Several P) (n : A.flip.Only P x) : False := by
  obtain ⟨u,i,v,j,k,g,f⟩ := h
  exact k (((n.2 _ i).mp g).trans ((n.2 _ j).mp f).symm)

lemma Separated.flip (h : A.Separated A.out) : A.flip.Separated A.flip.out := by
  rw [flip_out]
  intro x hx y hy
  obtain ⟨z,g,t⟩ := h _ hx _ hy
  exact ⟨z,g.rev,t⟩

lemma Separated.more (h : A.Separated A.out) (p : P ∈ pieces A.g A.out)
    (s : S ∈ pieces A.g A.out) :
    ∃ x ∈ A.out \ (P ∪ S), ∃ y ∈ A.out \ (P ∪ S), x ≠ y := by
  obtain ⟨u,hu⟩ := conn_nonempty p.2
  obtain ⟨v,hv⟩ := conn_nonempty s.2
  obtain ⟨x,g,f,k⟩ := h _ (p.1.1 hu) _ (s.1.1 hv)
  rw [← piece_eq p hu] at f
  rw [← piece_eq s hv] at k
  obtain ⟨y,hy,j⟩ := g.2.1.nbr
  exact ⟨x,⟨g.1,fun m => m.elim f k⟩,y,⟨hy,
    fun m => (p.1.union s.1).2 _ m _ g.1 j.symm |>.elim f k⟩,j.ne⟩

private structure Deep (A : Frame V) (k : ℕ) (P : Set V) : Prop where
  piece : P ∈ pieces A.g A.out
  card : P.ncard = k
  short : ∀ S ∈ pieces A.g A.out, S ≠ P → S.ncard + 2 ≤ k

variable [Fintype V]

lemma Separated.deep (h : A.Separated A.out) (ab : A.a ≠ A.b)
    (n : Fintype.card V = 2*k+2) (p : P ∈ pieces A.g A.out) (c : P.ncard = k) :
    A.Deep k P := by
  refine ⟨p,c,?_⟩
  intro S s ne
  obtain ⟨x,hx,y,hy,xy⟩ := h.more p s
  have m : ({x,y} : Set V) ⊆ A.out \ (P ∪ S) :=
    Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  have f := Set.ncard_le_ncard m
  rw [Set.ncard_pair xy,Set.ncard_sdiff (Set.union_subset p.1.1 s.1.1),
    Set.ncard_union_eq (piece_disjoint p s ne.symm)] at f
  have w : A.out.ncard + 2 = Fintype.card V := away_count ab
  omega

omit [Fintype V] in
lemma Deep.only (h : A.Deep k P) (s : S ∈ pieces A.g A.out) (i : S.ncard = k) : S = P := by
  by_contra e
  have := h.short _ s e
  omega

omit [Fintype V] in
lemma Deep.flip (h : A.Deep k P) : A.flip.Deep k P := by
  constructor
  · rw [flip_out]; exact h.piece
  · exact h.card
  rw [flip_out]; exact h.short

lemma Deep.locate (h : A.Deep k P) (c : (A.g.induce S).Connected) (s : S ⊆ A.out)
    (big : k ≤ S.ncard+1) : S ⊆ P := by
  obtain ⟨x,hx⟩ := conn_nonempty c
  have m := component_in c s hx
  by_cases i : part A.g A.out x = P
  · exact i ▸ m
  have := h.short _ (part_piece _ (s hx)) i
  have := Set.ncard_le_ncard m
  omega

lemma Deep.thinner (h : A.Deep k P) (i : v ∈ P) (s : S ∈ pieces A.g (A.out \ {v}))
    (n : k ≤ S.ncard) : False := by
  have u := h.locate s.2 (s.1.1.trans Set.sdiff_subset) (by omega)
  have eq := Set.eq_of_subset_of_ncard_le u (h.card.le.trans n)
  exact (s.1.1 (eq.symm ▸ i)).2 rfl

omit [Fintype V] in
lemma Leaning.in_side (h : A.Leaning k v d P Q) (hv : v ∈ A.out) : v ∈ A.side P :=
  ⟨hv,h.outside⟩

end Frame
end OMA.Poles

namespace OMA.Poles
open OMA.S_mse_23945_c2

variable {V : Type} {G H : SimpleGraph V} {v w : V} {e : V ≃ V}

private structure Card (G H : SimpleGraph V) (v w : V) (e : V ≃ V) : Prop where
  at_v : e v = w
  edges : OnSet G H e {x | x ≠ v}

lemma Card.inverse (m : Card G H v w e) : Card H G w v e.symm := by
  refine ⟨e.symm_apply_eq.mpr m.at_v.symm,m.edges.inverse.mono ?_⟩
  exact fun x i => ⟨e.symm x,fun k => i ((e.symm_apply_eq.mp k).trans m.at_v),e.apply_symm_apply _⟩

namespace Frame
variable {A B : Frame V} {P Q R S : Set V} {x y a b d : V} {k : ℕ}

lemma CardRest (m : Card A.g B.g v w e) (a : e A.a = B.a) (b : e d = B.b) :
    e '' rest A.a d v = B.out \ {w} := by
  rw [rest_image,a,b,m.at_v]
  rfl

private structure Switched (A B : Frame V) (k : ℕ) (v w : V) (e : V ≃ V) (P Q : Set V) : Prop where
  card : Card A.g B.g v w e
  pole : e A.a = B.a
  p : A.Deep k P
  q : B.Deep k Q
  hv : v ∈ A.side P
  hw : w ∈ B.side Q
  tip : A.Only P (e.symm B.b)
  top : B.Only Q (e A.b)
  lr : e '' (A.side P \ {v}) = Q \ {e A.b}
  rl : e '' (P \ {e.symm B.b}) = B.side Q \ {w}

lemma Switched.symm (s : Switched A B k v w e P Q) : Switched B A k w v e.symm Q P := by
  refine ⟨s.card.inverse, e.symm_apply_eq.mpr s.pole.symm,s.q,s.p,s.hw,s.hv,?_,s.tip,?_,?_⟩
  · exact s.top
  · rw [← s.rl]; simp
  rw [Equiv.symm_symm,← s.lr]; simp

lemma Switched.openLeft (s : Switched A B k v w e P Q) :
    Q = insert (e A.b) (e '' (A.side P \ {v})) := by
  rw [s.lr]
  ext x
  simp only [Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff]
  by_cases h : x = e A.b
  · subst x; exact iff_of_true s.top.1 (Or.inl rfl)
  simp [h]

variable [Fintype V]

lemma Leaning.switch (l : A.Leaning k v (e.symm B.b) P R)
    (n : Fintype.card V = 2*k+2) (ab : A.a ≠ A.b) (cd : B.a ≠ B.b)
    (hv : v ∈ A.out) (hw : w ∈ B.out)
    (m : Card A.g B.g v w e) (u : e A.a = B.a)
    (t : Thin B.g k B.out) (sa : A.Separated A.out) (sb : B.Separated B.out) :
    ∃ Q, Switched A B k v w e P Q := by
  let d := e.symm B.b
  have eb : e d = B.b := e.apply_symm_apply _
  have dp : d ∈ P := l.single.1
  have bd : A.g.Adj A.b d := (l.single.2 _ dp).mpr rfl
  have bn : e A.b ∈ B.out :=
    ⟨by rw [← u]; exact e.injective.ne ab.symm,by rw [← eb]; exact e.injective.ne bd.ne⟩
  have j : e '' R = part B.g (B.out \ {w}) (e A.b) := by
    rw [l.across,part_image (m.edges.mono
      (show rest A.a d v ⊆ {x | x ≠ v} from fun _ h => h.2)),CardRest m u eb]
  let Q := e '' R
  have qc : Q.ncard = k := (Set.ncard_image_of_injective _ e.injective).trans l.count
  have eq : Q = part B.g B.out (e A.b) := by
    apply Set.eq_of_subset_of_ncard_le _ ((t.part_le _).trans_eq qc.symm)
    rw [show Q = _ from j]
    exact part_mono _ _ Set.sdiff_subset
  have bp : e A.b ∈ Q := eq.symm ▸ self_part _ bn
  have wn : w ∉ Q := by rw [show Q = _ from j]; exact fun i => (part_sub i).2 rfl
  have side_eq : e '' (A.side P \ {v}) = Q \ {e A.b} := by
    change _ = (e '' R) \ {e A.b}
    rw [l.shape,Set.image_insert_eq]
    ext z
    obtain ⟨x,rfl⟩ := e.surjective z
    have f (T : Set V) : e x ∈ e '' T ↔ x ∈ T := by simp
    simp only [side,f,Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff,e.injective.eq_iff]
    have m : x ∈ A.out → x ≠ A.b := fun r => r.2
    tauto
  refine ⟨Q,m,u,sa.deep ab n l.piece l.size,
    sb.deep cd n (by rw [eq]; exact part_piece _ bn) qc,l.in_side hv,⟨hw,wn⟩,
    l.single,⟨bp,?_⟩,side_eq,?_⟩
  · intro y hy
    constructor
    · intro g
      by_contra ne
      obtain ⟨z,hz,rfl⟩ := side_eq.symm.subset (show y ∈ Q \ {e A.b} from ⟨hy,ne⟩)
      rw [← eb] at g
      exact hz.1.2 (l.piece.1.2 _ dp _ hz.1.1
        ((m.edges d (fun f => l.outside (f ▸ dp)) z hz.2).mp g))
    intro f
    rw [f,← eb]
    exact (m.edges d (fun k => l.outside (k ▸ dp)) A.b hv.2.symm).mpr bd.symm
  ext z
  obtain ⟨x,rfl⟩ := e.surjective z
  have f (T : Set V) : e x ∈ e '' T ↔ x ∈ T := by simp
  change e x ∈ e '' (P \ {d}) ↔ e x ∈ (Away B.a B.b \ e '' R) \ {w}
  rw [l.shape,← u,← eb,← m.at_v]
  simp only [f,Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff,Away,Set.mem_ofPred_eq,
    Frame.out,ne_eq,e.injective.eq_iff]
  have xp : x ∈ P → x ≠ A.a ∧ x ≠ A.b := fun i => l.piece.1.1 i
  have xv : x ∈ P → x ≠ v := by rintro h rfl; exact l.outside h
  tauto

end Frame
end OMA.Poles

namespace OMA.Poles
namespace Frame

variable {V : Type} [Fintype V] {A B : Frame V}
  {v w d x y z : V} {P Q T U : Set V} {e : V ≃ V} {k : ℕ}

omit [Fintype V] in
lemma side_closed (A : Frame V) (p : P ∈ pieces A.g A.out) : ClosedIn A.g A.out (A.side P) :=
  ⟨Set.sdiff_subset,fun _ i _ j g => ⟨j,fun h => i.2 (p.1.2 _ h _ i.1 g.symm)⟩⟩

lemma Live.both (t : A.Live (U \ {v})) (m : A.Live (U \ {y}))
    (n : y ∉ part A.g U v) : A.Live ((U \ {v}) \ {y}) := by
  have r {x v y : V} (h : A.Live (U \ {v})) (i : x ∈ U \ {v})
      (f : y ∉ part A.g U x) :
      Touch A.g A.a (part A.g ((U \ {v}) \ {y}) x) ∧
      Touch A.g A.b (part A.g ((U \ {v}) \ {y}) x) := by
    have s : part A.g (U \ {v}) x ⊆ (U \ {v}) \ {y} := fun z k =>
      ⟨part_sub k,fun j => f (by rw [← (show z = y from j)]; exact part_mono _ _ Set.sdiff_subset k)⟩
    have l : part A.g (U \ {v}) x ⊆ part A.g ((U \ {v}) \ {y}) x :=
      component_in (part_conn _ i) s (self_part _ i)
    have a : Touch A.g A.a (part A.g (U \ {v}) x) := (h x i).1
    have b : Touch A.g A.b (part A.g (U \ {v}) x) := (h x i).2
    exact ⟨a.mono l,b.mono l⟩
  intro x i
  by_cases q : y ∈ part A.g U x
  · have w : v ∉ part A.g U x := fun j => n (part_trans (part_rev j) q)
    have a : (U \ {v}) \ {y} = (U \ {y}) \ {v} := by ext; simp; tauto
    rw [a]
    exact r m ⟨i.1.1,i.2⟩ w
  exact r t i.1 q

lemma Good.extra (u : A.Good A.out v) (j : A.Good A.out y) (p : P ∈ pieces A.g A.out)
    (hv : v ∉ P) (hy : y ∉ P) (n : y ∉ part A.g A.out v) :
    let T := (A.side P \ {v}) \ {y}
    A.Live T ∧ A.Several T := by
  let T := (A.side P \ {v}) \ {y}
  have c := side_closed _ p
  have vu : v ∈ A.side P := ⟨u.1,hv⟩
  have yu : y ∈ A.side P := ⟨j.1,hy⟩
  have le : A.Live T := (u.2.2.close (c.cut v)).both (j.2.2.close (c.cut y))
    (by rw [c.part_eq vu]; exact n)
  have tz : T ⊆ A.out := fun _ h => h.1.1.1
  have tip {a b} (g : A.Good A.out a) (ia : a ∈ A.side P)
      (f : b ∉ part A.g A.out a) (eq : T = (A.side P \ {a}) \ {b}) :
      ∃ x ∈ T, A.g.Adj A.a x ∧ x ∈ part A.g A.out a := by
    obtain ⟨z,hz,h⟩ := g.2.1.nbr
    have za := part_edge (self_part A.g g.1) hz h
    have zb : z ≠ b := by rintro rfl; contradiction
    have zt : z ∈ T := eq.symm ▸ (show z ∈ (A.side P \ {a}) \ {b} from
      ⟨⟨c.2 _ ia _ hz h,h.ne'⟩,zb⟩)
    obtain ⟨x,hx,w⟩ := (le _ zt).1
    exact ⟨x,part_sub hx,w,part_trans za (part_mono _ _ tz hx)⟩
  obtain ⟨x,hx,a,w⟩ := tip u vu n rfl
  obtain ⟨z,hz,b,q⟩ := tip j yu (fun i => n (part_rev i)) (by ext; simp [T]; tauto)
  exact ⟨le,x,hx,z,hz,fun e => n (part_trans w (part_rev (e.symm ▸ q))),a,b⟩

lemma Live.attach (h : A.Live T) : (A.g.induce (insert A.b T)).Connected := by
  have b : A.b ∈ insert A.b T := Set.mem_insert _ _
  apply connected_of_part b
  rintro x (rfl | k)
  · exact self_part _ b
  exact part_anchor b (Or.inr k) (h _ k).2 (part_sub.trans (Set.subset_insert _ _))

omit [Fintype V] in
lemma piece_good (p : Q ∈ pieces B.g B.out) (hy : y ∈ Q) (f : B.Live B.out)
    (c : (B.g.induce (Q \ {y})).Connected) (i : Touch B.g B.a (Q \ {y}))
    (j : Touch B.g B.b (Q \ {y})) : B.Good B.out y := by
  apply (good_closed f p.1 hy).mp
  obtain ⟨x,hx⟩ := conn_nonempty c
  obtain ⟨t,ht,yt⟩ := part_contacts p.2 hy hx.1 hx.2
  refine ⟨hy,⟨t,(part_sub ht).1,yt,fun z hz g => ⟨_,Set.Subset.rfl,c,part_sub ht,hz,g.ne'⟩⟩,?_⟩
  intro z hz
  have sub := component_in c Set.Subset.rfl hz
  exact ⟨i.mono sub,j.mono sub⟩

lemma Switched.visit (s : Switched A B k v w e P Q) (u : A.Good A.out v)
    (sa : A.Separated A.out) (live : B.Live B.out) :
    ∃ z ∈ Q, B.Good B.out z ∧ B.Several (Q \ {z}) := by
  obtain ⟨y,j,n,o⟩ := sa v u.1 _ (s.p.piece.1.1 s.tip.1)
  rw [← piece_eq s.p.piece s.tip.1] at o
  have ne : y ≠ v := fun f => n (f.symm ▸ self_part _ u.1)
  obtain ⟨l,m⟩ := u.extra j s.p.piece s.hv.2 o n
  let T := (A.side P \ {v}) \ {y}
  have eq : Q \ {e y} = e '' insert A.b T := by
    have a : e '' T = (e '' (A.side P \ {v})) \ {e y} := by
      unfold T
      rw [Set.image_sdiff e.injective,Set.image_singleton]
    rw [s.openLeft,Set.image_insert_eq,a]
    ext z
    have g := e.injective.ne j.1.2
    by_cases h : z = e A.b
    · subst z; simp [Ne.symm g]
    simp [h]
  have sy : e y ∈ Q := by
    rw [s.openLeft]
    exact Or.inr (Set.mem_image_of_mem _ ⟨⟨j.1,o⟩,ne⟩)
  have p : A.b ≠ v := u.1.2.symm
  have lt : T ⊆ {x | x ≠ v} := fun _ i => i.1.2
  have many : B.Several (Q \ {e y}) := by
    obtain ⟨x,hx,z,hz,f,a,b⟩ := m
    rw [eq]
    refine ⟨_,Set.mem_image_of_mem e (Or.inr hx),_,Set.mem_image_of_mem e (Or.inr hz),
      e.injective.ne f,?_,?_⟩
    · rw [← s.pole]; exact (s.card.edges _ u.1.1.symm _ (lt hx)).mpr a
    rw [← s.pole]; exact (s.card.edges _ u.1.1.symm _ (lt hz)).mpr b
  refine ⟨_,sy,piece_good s.q.piece sy live ?_ ?_ ?_,many⟩
  · rw [eq]
    exact (s.card.edges.mono (Set.insert_subset p lt)).iso.some.connected_iff.mp l.attach
  · obtain ⟨x,hx,_,_,_,a,_⟩ := many
    exact ⟨x,hx,a⟩
  exact ⟨e A.b,⟨s.top.1,e.injective.ne j.1.2.symm⟩,(s.top.2 _ s.top.1).mpr rfl⟩

end Frame
end OMA.Poles

namespace OMA.Poles
namespace Frame

variable {V : Type} [Fintype V] {A B : Frame V}
  {v w d x y z : V} {P Q T U : Set V} {e : V ≃ V} {k : ℕ}

private structure Ripe (A : Frame V) (k : ℕ) : Prop where
  n : Fintype.card V = 2*k+2
  low : 2 ≤ k
  ab : A.a ≠ A.b
  conn : Bicon A.g
  thin : Thin A.g k A.out
  sep : A.Separated A.out

private def CardsOut (A B : Frame V) :=
  ∀ v ∈ A.out, ∃ w ∈ B.out, ∃ e, Card A.g B.g v w e

omit [Fintype V] in
lemma CardsOut.reverse (h : A.CardsOut B) : A.flip.CardsOut B := by
  rw [CardsOut,flip_out]
  exact h

omit [Fintype V] in
lemma CardsOut.flip (h : A.CardsOut B) : A.CardsOut B.flip := by
  rw [CardsOut,flip_out]
  exact h

lemma Ripe.live (h : A.Ripe k) : A.Live A.out := live_of_bicon A h.conn h.ab

lemma Ripe.flip (h : A.Ripe k) : A.flip.Ripe k :=
  ⟨h.n,h.low,h.ab.symm,h.conn,by rw [flip_out]; exact h.thin,h.sep.flip⟩

lemma Ripe.options (a : A.Ripe k) (b : B.Ripe k) (m : Card A.g B.g v w e)
    (hv : v ∈ A.out) (hw : w ∈ B.out)
    (l : A.Live (A.out \ {v})) (t : A.Bypass v) :
    SamePair (e A.a) (e A.b) B.a B.b ∨ A.LeanTo k v (e.symm B.a) (e.symm B.b) ∨
    A.flip.LeanTo k v (e.symm B.a) (e.symm B.b) := by
  have q : Thin A.g k (rest (e.symm B.a) (e.symm B.b) v) := by
    refine Thin.pull (e := e) ?_ (m.edges.mono (fun _ hx => hx.2))
    rw [rest_image,e.apply_symm_apply,e.apply_symm_apply]
    exact b.thin.mono Set.sdiff_subset
  have ca : e.symm B.a ≠ v := fun i => hw.1 (m.at_v.symm.trans (e.symm_apply_eq.mp i).symm)
  have cb : e.symm B.b ≠ v := fun i => hw.2 (m.at_v.symm.trans (e.symm_apply_eq.mp i).symm)
  apply Or.imp_left _ (lean_options a.n a.ab a.low a.conn a.thin hv l t
    (e.symm.injective.ne b.ab) ca cb q)
  rintro (⟨i,j⟩ | ⟨i,j⟩)
  · exact Or.inl ⟨e.eq_symm_apply.mp i,e.eq_symm_apply.mp j⟩
  exact Or.inr ⟨e.eq_symm_apply.mp i,e.eq_symm_apply.mp j⟩

omit [Fintype V] in
lemma Deep.held (p : A.Deep k P) (h : v ∈ P) (i : A.LeanTo k v x y) : False := by
  obtain ⟨_,_,_,s,_⟩ := i
  exact s.outside ((p.only s.piece s.size).symm ▸ h)

lemma Deep.pin (p : A.Deep k P) (a : A.Ripe k) (b : B.Ripe k) (i : v ∈ P)
    (j : A.Good A.out v) (m : Card A.g B.g v w e) (hw : w ∈ B.out) :
    SamePair (e A.a) (e A.b) B.a B.b := by
  rcases a.options b m j.1 hw j.2.2 (j.bypass (separated_tri a.sep)) with u | u | u
  · exact u
  · exact (p.held i u).elim
  exact (p.flip.held i u).elim

omit [Fintype V] in
lemma mapped_out (j : SamePair (e A.a) (e A.b) B.a B.b) : e '' A.out = B.out := by
  rw [out,away_image,out]
  rcases j with ⟨m,n⟩ | ⟨m,n⟩
  · rw [m,n]
  rw [m,n,away_comm]

lemma Deep.large_image (q : B.Deep k Q) (m : Card A.g B.g v w e)
    (j : SamePair (e A.a) (e A.b) B.a B.b) (s : P ∈ pieces A.g A.out)
    (f : A.Good A.out v) (sz : k ≤ P.ncard) :
    e '' (P \ {v}) ⊆ Q := by
  have t := f.2.1.piece f.1 s
  have n := m.edges.mono (show P \ {v} ⊆ {x | x ≠ v} from fun _ h => h.2)
  apply q.locate (n.iso.some.connected_iff.mp t.2)
  · rw [← mapped_out j]
    exact Set.image_mono (Set.sdiff_subset.trans s.1.1)
  rw [Set.ncard_image_of_injective _ e.injective]
  by_cases i : v ∈ P
  · have := Set.ncard_sdiff_singleton_add_one i (Set.toFinite _)
    omega
  rw [Set.sdiff_singleton_eq_self i]
  omega

lemma Deep.hit (p : A.Deep k P) (q : B.Deep k Q) (z : v ∈ P)
    (m : Card A.g B.g v w e) (j : SamePair (e A.a) (e A.b) B.a B.b) : w ∈ Q := by
  by_contra u
  have h := Set.image_mono (f := e.symm) (show Q ⊆ B.out from q.piece.1.1)
  rw [← mapped_out j] at h
  have i : e.symm '' Q ⊆ A.out := by simpa using h
  have n := m.inverse.edges.mono (show Q ⊆ {x | x ≠ w} from fun _ l o => u (o ▸ l))
  have c := n.iso.some.connected_iff.mp q.piece.2
  have count : (e.symm '' Q).ncard = k := by
    rw [Set.ncard_image_of_injective _ e.symm.injective,q.card]
  have l := p.locate c i (by omega)
  have eq := Set.eq_of_subset_of_ncard_le l (p.card.trans count.symm).le
  obtain ⟨x,hx,ex⟩ := eq.symm.subset z
  exact u (((e.symm_apply_eq.mp ex).trans m.at_v) ▸ hx)

lemma Deep.match_sides (p : A.Deep k P) (q : B.Deep k Q) (z : v ∈ P)
    (f : A.Good A.out v) (m : Card A.g B.g v w e)
    (j : SamePair (e A.a) (e A.b) B.a B.b) :
    e '' (P \ {v}) = Q \ {w} ∧ e '' A.side P = B.side Q := by
  have hw := p.hit q z m j
  have t : e '' (P \ {v}) = Q \ {w} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · have h := q.large_image m j p.piece f p.card.ge
      rintro _ ⟨x,i,rfl⟩
      exact ⟨h (Set.mem_image_of_mem _ i),fun k => i.2 (e.injective (k.trans m.at_v.symm))⟩
    rw [Set.ncard_image_of_injective _ e.injective]
    have := Set.ncard_sdiff_singleton_add_one hw (Set.toFinite _)
    have := Set.ncard_sdiff_singleton_add_one z (Set.toFinite _)
    have := p.card
    have := q.card
    omega
  have eq : e '' P = Q := by
    have u : P = insert v (P \ {v}) := by
      ext x
      by_cases i : x = v
      · subst x; simp [z]
      simp [i]
    rw [u,Set.image_insert_eq,t,m.at_v]
    ext x
    by_cases i : x = w
    · subst x; simp [hw]
    simp [i]
  exact ⟨t,by rw [side,side,Set.image_sdiff e.injective,mapped_out j,eq]⟩

end Frame
end OMA.Poles

namespace OMA.Poles.Frame

variable {V : Type} {A B : Frame V} {P Q T R : Set V}
  {v w d x y z : V} {e : V ≃ V} {k : ℕ}

private def stamp (A : Frame V) (P : Set V) : Tile V := ⟨A.g,A.a,A.b,P⟩

lemma stamped (m : Card A.g B.g v w e) (i : v ∈ A.out) (t : v ∉ P)
    (a : e A.a = B.a) (b : e A.b = B.b) (h : e '' P = Q) :
    (A.stamp P).Matches (B.stamp Q) e := by
  refine ⟨a,b,h,m.edges.mono ?_⟩
  rintro x ((l | l) | l) u
  · exact i.1 ((show x = v from u).symm.trans l)
  · exact i.2 ((show x = v from u).symm.trans l)
  exact t (u ▸ l)

lemma stamp_fits (s : (A.stamp P).Matches (B.stamp Q) e) : A.Fits B e P := by
  have a : e A.a = B.a := s.1
  have b : e A.b = B.b := s.2.1
  refine ⟨s.2.2.2.mono Set.subset_union_right,?_,?_⟩
  · intro x hx
    rw [← a]
    exact s.2.2.2 _ (Or.inl (Or.inl rfl)) x (Or.inr hx)
  intro x hx
  rw [← b]
  exact s.2.2.2 _ (Or.inl (Or.inr rfl)) x (Or.inr hx)

lemma Several.image (p : A.Several P) (m : (A.stamp P).Matches (B.stamp Q) e) :
    B.Several Q := by
  obtain ⟨x,hx,y,hy,g,s,t⟩ := p
  have h : e '' P = Q := m.2.2.1
  exact ⟨_,h.subset (Set.mem_image_of_mem _ hx),_,h.subset (Set.mem_image_of_mem _ hy),
    e.injective.ne g,((stamp_fits m).left _ hx).mpr s,((stamp_fits m).left _ hy).mpr t⟩

lemma Several.mono (p : A.Several P) (i : P ⊆ Q) : A.Several Q := by
  obtain ⟨x,hx,y,hy,t⟩ := p
  exact ⟨_,i hx,_,i hy,t⟩

lemma Several.fix (p : A.Several P) (m : Card A.g B.g v w e)
    (hv : v ∈ A.out) (f : v ∉ P) (h : SamePair (e A.a) (e A.b) B.a B.b)
    (i : e '' P = T) (j : T ⊆ Q) (o : B.Only Q d) :
    e A.a = B.a ∧ e A.b = B.b := by
  rcases h with t | ⟨a,b⟩
  · exact t
  have sb := stamped (A := A) (B := B.flip) m hv f a b i
  exact ((p.image sb |>.mono j).not_only o).elim

variable [Fintype V]

lemma Switched.opposite (s : Switched A B k v w e P Q) (a : A.Ripe k) (b : B.Ripe k)
    (back : B.CardsOut A) (u : A.Good A.out v) :
    A.Several P ∧ ∃ f, (A.stamp (A.side P)).Matches (B.stamp (B.side Q)) f := by
  obtain ⟨z,iz,g,m⟩ := s.visit u a.sep b.live
  obtain ⟨y,iy,r,h⟩ := back z g.1
  have pin := s.q.pin b a iz g h iy
  obtain ⟨o,i⟩ := s.q.match_sides s.p iz g h pin
  have nz : z ∉ Q \ {z} := fun l => l.2 rfl
  obtain ⟨l,t⟩ := m.fix h g.1 nz pin o Set.sdiff_subset s.tip
  have j := m.image (stamped (A := B) (B := A) h g.1 nz l t o)
  have full := stamped (A := B) (B := A) h g.1 (fun f => f.2 iz) l t i
  exact ⟨j.mono Set.sdiff_subset,_,full.inv⟩

lemma Deep.full_copy (p : A.Deep k P) (q : B.Deep k Q) (m : Card A.g B.g v w e)
    (iv : v ∈ A.side P) (u : SamePair (e A.a) (e A.b) B.a B.b) : e '' P = Q := by
  have b : OnSet A.g B.g e P := m.edges.mono (fun _ t r => iv.2 (r ▸ t))
  have c : (e '' P).ncard = k := (Set.ncard_image_of_injective _ e.injective).trans p.card
  have s : e '' P ⊆ B.out := (Set.image_mono p.piece.1.1).trans (mapped_out u).subset
  exact Set.eq_of_subset_of_ncard_le (q.locate (b.iso.some.connected_iff.mp p.piece.2) s (by omega))
    (q.card.trans c.symm).le

lemma Deep.join (a : A.a ≠ A.b) (b : B.a ≠ B.b) (p : A.Deep k P) (q : B.Deep k Q)
    (g : (A.stamp P).Matches (B.stamp Q) e)
    {f : V ≃ V} (h : (A.stamp (A.side P)).Matches (B.stamp (B.side Q)) f) :
    Nonempty (A.g ≃g B.g) := by
  have eq : B.g.Adj B.a B.b ↔ A.g.Adj A.a A.b := by
    rw [← (show e A.a = B.a from g.1),← (show e A.b = B.b from g.2.1)]
    exact g.2.2.2 _ (Or.inl (Or.inl rfl)) _ (Or.inl (Or.inr rfl))
  apply iso_of_totals a b eq
  have u : A.Copy P B Q := ⟨_,g.2.2.1,stamp_fits g⟩
  have v : A.Copy (A.out \ P) B (B.out \ Q) := ⟨_,h.2.2.1,stamp_fits h⟩
  have split {D : Frame V} {S} (w : D.Deep k S) : D.Big D.out S := by
    refine ⟨w.piece.1.1,w.piece.2,?_⟩
    intro X hx c
    obtain ⟨x,i⟩ := conn_nonempty c
    have t := component_in c hx i
    have l := part_piece D.g (hx i)
    by_cases e : part D.g D.out x = S
    · exact Set.ncard_le_ncard (e ▸ t)
    have := w.short _ l e
    have := Set.ncard_le_ncard t
    have := w.card
    omega
  intro M
  rw [(split p).split,(split q).split,u.total_eq,v.total_eq]

end OMA.Poles.Frame

namespace OMA.Poles.Frame
open Classical

variable {V : Type} {A B : Frame V} {P Q T : Set V}
  {v w d x y z : V} {e f : V ≃ V} {k : ℕ}

private def turn (A : Frame V) (d : V) : Frame V := ⟨A.g,A.a,d⟩

lemma Switched.double (s : Switched A B k v w e P Q)
    (h : (A.stamp (A.side P)).Matches (B.stamp (B.side Q)) f) :
    ∃ x ∈ A.side P, ∃ g, (A.stamp (A.side P \ {x})).Matches
      ((A.turn (e.symm B.b)).stamp (P \ {e.symm B.b})) g := by
  have p : f '' A.side P = B.side Q := h.2.2.1
  obtain ⟨x,hx,fx⟩ := p.symm.subset s.hw
  have i : (A.stamp (A.side P \ {x})).Matches (B.stamp (B.side Q \ {w})) f := by
    refine ⟨h.1,h.2.1,?_,h.2.2.2.mono (Set.union_subset_union Set.Subset.rfl Set.sdiff_subset)⟩
    change f '' (A.side P \ {x}) = B.side Q \ {w}
    rw [Set.image_sdiff f.injective,p,Set.image_singleton,fx]
  have t := stamped (A := B) (B := A.turn (e.symm B.b)) s.card.inverse s.hw.1
    (show w ∉ B.side Q \ {w} from fun u => u.2 rfl)
    (e.symm_apply_eq.mpr s.pole.symm) rfl s.symm.lr
  exact ⟨x,hx,_,i.trans t⟩

lemma Only.close (p : P ∈ pieces A.g A.out) (o : A.Only P d) :
    ClosedIn A.g (A.turn d).out (P \ {d}) := by
  refine ⟨fun _ i => ⟨(p.1.1 i.1).1,i.2⟩,?_⟩
  intro x hx y hy t
  have n : y ≠ A.b := by
    intro e
    subst y
    exact hx.2 ((o.2 _ hx.1).mp t.symm)
  exact ⟨p.1.2 _ hx.1 _ ⟨hy.1,n⟩ t,hy.2⟩

lemma Only.mirror (p : P ∈ pieces A.g A.out) (o : A.Only P d)
    (ab : A.a ≠ A.b) (t : T ⊆ A.side P)
    (s : (A.stamp T).Matches ((A.turn d).stamp (P \ {d})) e) :
    ∃ g, (A.stamp P).Matches ((A.turn d).stamp (insert A.b T)) g := by
  have da := p.1.1 o.1
  have ea : e A.a = A.a := s.1
  have eb : e A.b = d := s.2.1
  have et : e '' T = P \ {d} := s.2.2.1
  have keep : OnSet A.g A.g e ({A.a,A.b} ∪ T) := s.2.2.2
  have dT : d ∉ T := fun i => (t i).2 o.1
  have bP : A.b ∉ P := fun i => (p.1.1 i).2 rfl
  let g := e.trans (Equiv.swap (e d) A.b)
  have gd : g d = A.b := Equiv.swap_apply_left _ _
  have same {x : V} (h : x ∈ ({A.a,A.b} : Set V) ∪ T) : g x = e x := by
    have xd : x ≠ d := by
      intro e
      subst x
      exact h.elim (fun j => j.elim da.1 da.2) dT
    have ex : e x ≠ A.b := by
      rcases h with (i | i) | i
      · rw [i,ea]; exact ab
      · rw [show x = A.b from i,eb]; exact da.2
      exact fun r => bP (r ▸ (et.subset (Set.mem_image_of_mem _ i)).1)
    exact Equiv.swap_apply_of_ne_of_ne (e.injective.ne xd) ex
  have ga := (same (Or.inl (Or.inl rfl))).trans ea
  have gb := (same (Or.inl (Or.inr rfl))).trans eb
  have adj : A.g.Adj A.a d ↔ A.g.Adj A.a A.b := by
    have m := keep _ (Or.inl (Or.inl rfl)) _ (Or.inl (Or.inr rfl))
    rwa [ea,eb] at m
  have row {z : V} (hz : z ∈ ({A.a,A.b} : Set V) ∪ T) :
      A.g.Adj (g d) (g z) ↔ A.g.Adj d z := by
    rw [gd]
    rcases hz with (rfl | rfl) | i
    · rw [ga,A.g.adj_comm,A.g.adj_comm d]; exact adj.symm
    · have b := (o.2 _ o.1).mpr rfl
      rw [gb]
      exact iff_of_true b b.symm
    rw [same (Or.inr i)]
    have ez := et.subset (Set.mem_image_of_mem _ i)
    exact iff_of_false (fun j => ez.2 ((o.2 _ ez.1).mp j))
      (fun j => (t i).2 (p.1.2 _ o.1 _ (t i).1 j))
  have m : ((A.turn d).stamp (insert A.b T)).Matches (A.stamp P) g := by
    refine ⟨ga,gd,?_,?_⟩
    · change g '' insert A.b T = P
      rw [Set.image_insert_eq,gb,
        Set.image_congr (show Set.EqOn g e T from fun _ i => same (Or.inr i)),et]
      ext z
      by_cases i : z = d
      · subst z; simp [o.1]
      simp [i]
    have split {x} (h : x ∈ ({A.a,d} : Set V) ∪ insert A.b T) :
        x = d ∨ x ∈ ({A.a,A.b} : Set V) ∪ T := by
      simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff] at h ⊢
      tauto
    intro x hx y hy
    change A.g.Adj (g x) (g y) ↔ A.g.Adj x y
    rcases split hx with l | i
    · subst x
      rcases split hy with l | j
      · subst y; simp
      exact row j
    rcases split hy with l | j
    · subst y
      rw [A.g.adj_comm,A.g.adj_comm x]
      exact row i
    rw [same i,same j]
    exact keep x i y j
  exact ⟨g.symm,m.inv⟩

end OMA.Poles.Frame

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V}
  {v w d x y z : V} {P Q T : Set V} {e f : V ≃ V} {k : ℕ}

lemma Ripe.bypass (a : A.Ripe k) (i : v ∈ A.out)
    (h : A.Live (A.out \ {v})) : A.Bypass v := by
  intro c hc d hd
  obtain ⟨x,g,n,m⟩ := a.sep c hc d hd
  have w : ∃ y ∈ A.out \ {v}, y ∉ part A.g A.out c ∧ y ∉ part A.g A.out d := by
    by_cases xv : x = v
    · subst x
      obtain ⟨u,hu,t⟩ := g.2.1.nbr
      exact ⟨u,⟨hu,t.ne'⟩,fun r => n (part_edge r i t.symm),fun r => m (part_edge r i t.symm)⟩
    exact ⟨x,⟨g.1,xv⟩,n,m⟩
  obtain ⟨y,hy,n,m⟩ := w
  have inc : part A.g (A.out \ {v}) y ⊆ rest c d v := by
    intro z hz
    have r := part_rev (part_mono _ _ Set.sdiff_subset hz)
    exact ⟨⟨fun t => n (t ▸ r),fun t => m (t ▸ r)⟩,(part_sub hz).2⟩
  have q := inc (self_part A.g hy)
  exact part_trans (part_anchor ⟨⟨hc.1.symm,hd.1.symm⟩,i.1.symm⟩ q (h _ hy).1 inc)
    (part_rev (part_anchor ⟨⟨hc.2.symm,hd.2.symm⟩,i.2.symm⟩ q (h _ hy).2 inc))

lemma Ripe.restore (a : A.Ripe k) (p : A.Deep k P) (o : A.Only P d)
    (h : (A.stamp (A.side P \ {v})).Matches ((A.turn d).stamp (P \ {d})) f)
    (i : v ∈ A.side P) : A.Live (A.out \ {v}) := by
  have j := p.piece.1.1 o.1
  have g : A.Live (A.side P \ {v}) := by
    have r := live_of_bicon (A.turn d) a.conn j.1.symm
    have m := (r.close (o.close (A := A) p.piece)).image (stamp_fits h.inv)
    rw [show f.symm '' (P \ {d}) = A.side P \ {v} from h.inv.2.2.1] at m
    exact m
  intro x hx
  by_cases t : x ∈ P
  · rw [← piece_part p.piece t i.2,piece_eq p.piece t]
    exact a.live _ hx.1
  have w : x ∈ A.side P \ {v} := ⟨⟨hx.1,t⟩,hx.2⟩
  rw [← ((side_closed _ p.piece).cut v).part_eq w]
  exact g _ w

lemma Ripe.capture (_b : B.Ripe k) (q : B.Deep k Q) (p : A.Deep k P)
    (r : A.Several P) (o : B.Only Q y)
    {C : Frame V} (m : Card C.g B.g x z e)
    (i : x ∈ C.out) (n : x ∉ T) (t : T ⊆ C.out)
    (j : SamePair (e C.a) (e C.b) B.a B.b)
    (h : (A.stamp P).Matches (C.stamp T) f) :
    ∃ l, (A.stamp P).Matches (B.stamp Q) l := by
  have onT := m.edges.mono (show T ⊆ {w | w ≠ x} from fun _ i k => n (k ▸ i))
  have c : (C.g.induce T).Connected := by
    rw [← (show f '' P = T from h.2.2.1)]
    exact (stamp_fits h).edges.iso.some.connected_iff.mp p.piece.2
  have sz : (e '' T).ncard = k := by
    rw [Set.ncard_image_of_injective _ e.injective,← (show f '' P = T from h.2.2.1),
      Set.ncard_image_of_injective _ f.injective,p.card]
  have le := (Set.image_mono (f := e) t).trans (mapped_out j).subset
  have w := Set.eq_of_subset_of_ncard_le (q.locate (onT.iso.some.connected_iff.mp c) le (by omega))
    (q.card.trans sz.symm).le
  obtain ⟨a,d⟩ := (r.image h).fix m i n j w Set.Subset.rfl o
  exact ⟨_,h.trans (stamped (A := C) (B := B) m i n a d w)⟩

lemma Switched.resolve (s : Switched A B k v w e P Q) (a : A.Ripe k) (b : B.Ripe k)
    (front : A.CardsOut B) (back : B.CardsOut A) (u : A.Good A.out v) :
    Nonempty (A.g ≃g B.g) := by
  obtain ⟨r,f,m⟩ := s.opposite a b back u
  obtain ⟨x,i,g,h⟩ := s.double m
  obtain ⟨z,l,k,wz⟩ := front x i.1
  have v := a.restore s.p s.tip h i
  suffices H : ∃ g, (A.stamp P).Matches (B.stamp Q) g by
    obtain ⟨g,hg⟩ := H
    exact s.p.join a.ab b.ab s.q hg m
  rcases a.options b wz i.1 l v (a.bypass i.1 v) with j | ⟨d,R,T,y,j⟩ | ⟨d,R,T,y,_⟩
  · obtain ⟨g1,o⟩ := b.capture s.q s.p r s.top (C := A) wz i.1 i.2 s.p.piece.1.1 j
      (f := Equiv.refl _) ⟨rfl,rfl,Set.image_id _,fun _ _ _ _ => Iff.rfl⟩
    exact ⟨_,o⟩
  · have rp := s.p.only y.piece y.size
    subst R
    have eq : d = e.symm B.b := (s.tip.2 _ y.single.1).mp ((y.single.2 _ y.single.1).mpr rfl)
    subst d
    have p := s.p.piece.1.1 s.tip.1
    have xd : x ≠ e.symm B.b := fun t => i.2 (t.symm ▸ s.tip.1)
    obtain ⟨f,hf⟩ := s.tip.mirror s.p.piece a.ab (Set.sdiff_subset (s := A.side P) (t := {x})) h
    have sx : SamePair (k A.a) (k (e.symm B.b)) B.a B.b := by
      rcases j with ⟨j,j'⟩ | ⟨j,j'⟩
      · exact Or.inl ⟨k.eq_symm_apply.mp j,k.eq_symm_apply.mp j'⟩
      exact Or.inr ⟨k.eq_symm_apply.mp j,k.eq_symm_apply.mp j'⟩
    have nz : x ∉ insert A.b (A.side P \ {x}) := fun t => t.elim i.1.2 (fun nn => nn.2 rfl)
    have inc : insert A.b (A.side P \ {x}) ⊆ (A.turn (e.symm B.b)).out := by
      rintro y (j | j)
      · subst y
        exact ⟨a.ab.symm,p.2.symm⟩
      exact ⟨j.1.1.1,fun t => j.1.2 (t.symm ▸ s.tip.1)⟩
    obtain ⟨g1,o⟩ := b.capture s.q s.p r s.top (C := A.turn (e.symm B.b))
      wz ⟨i.1.1,xd⟩ nz inc sx hf
    exact ⟨_,o⟩
  have rp := s.p.flip.only y.piece y.size
  subst R
  exact (r.not_only y.single).elim

end OMA.Poles.Frame

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {v w : V} {e σ : V ≃ V} {k : ℕ}

lemma LeanTo.solve (a : A.Ripe k) (b : B.Ripe k) (front : A.CardsOut B) (back : B.CardsOut A)
    (hv : A.Good A.out v) (hw : w ∈ B.out) (m : Card A.g B.g v w e)
    (l : A.LeanTo k v (e.symm B.a) (e.symm B.b)) : Nonempty (A.g ≃g B.g) := by
  obtain ⟨d,P,R,L,j⟩ := l
  rcases j with ⟨aa,t⟩ | ⟨aa,t⟩
  · subst d
    obtain ⟨Q,s⟩ := L.switch (B := B) a.n a.ab b.ab hv.1 hw m
      (e.eq_symm_apply.mp aa) b.thin a.sep b.sep
    exact s.resolve a b front back hv
  · subst d
    have o : w ∈ B.flip.out := by rw [flip_out]; exact hw
    obtain ⟨Q,s⟩ := L.switch (B := B.flip) a.n a.ab b.ab.symm hv.1 o m
      (e.eq_symm_apply.mp aa) b.flip.thin a.sep b.flip.sep
    exact s.resolve a b.flip front.flip back.reverse hv

end OMA.Poles.Frame

namespace OMA.Poles
open OMA.Poles.Frame
variable {V : Type} [Fintype V] {A B : Frame V} {v w : V} {e σ : V ≃ V} {k : ℕ}

omit [Fintype V] in
lemma Anchored.outside (j : Anchored A B σ) (i : v ∈ A.out) : σ v ∈ B.out :=
  ⟨fun n => i.1 (σ.injective (n.trans j.left.symm)),
   fun n => i.2 (σ.injective (n.trans j.right.symm))⟩

omit [Fintype V] in
lemma Anchored.front (j : Anchored A B σ) : A.CardsOut B := by
  intro x i
  obtain ⟨e,t,w⟩ := j.links.cards x
  exact ⟨_,j.outside i,e,t,w⟩

lemma Anchored.aligned (j : Anchored A B σ) (a : A.Ripe k) (b : B.Ripe k)
    (no : ¬ Nonempty (A.g ≃g B.g)) (u : A.Good A.out v) :
    A.Paired B v (σ v) ∧ B.Good B.out (σ v) := by
  obtain ⟨e,ev,on⟩ := j.links.cards v
  have m : Card A.g B.g v (σ v) e := ⟨ev,on⟩
  have i := j.outside u.1
  have p : A.Paired B v (σ v) := by
    rcases a.options b m u.1 i u.2.2 (u.bypass (separated_tri a.sep)) with h | h | h
    · exact (from_unordered u.1 on ev h).1
    · exact (no (h.solve a b j.front j.symm.front u i m)).elim
    have r : A.flip.Good A.flip.out v := by rw [flip_out]; exact u.rev
    exact (no (h.solve (A := A.flip) a.flip b j.front.reverse j.symm.front.flip r i m)).elim
  refine ⟨p,?_⟩
  obtain ⟨e,eq,he⟩ := j.links.same
  have hc : blocksCount A.g A.out = blocksCount B.g B.out := by rw [blocks_image he,eq]
  obtain ⟨d,h | h⟩ := p
  · exact h.move_good hc u
  · have f : blocksCount A.g A.out = blocksCount B.flip.g B.flip.out := by
      rw [flip_out]
      exact hc
    have z := (h.move_good f u).rev
    rw [flip_out] at z
    exact z

theorem Anchored.even (j : Anchored A B σ) (a : A.Ripe k) (b : B.Ripe k) :
    Nonempty (A.g ≃g B.g) := by
  by_contra no
  have r : ¬ Nonempty (B.g ≃g A.g) := fun i => no ⟨i.some.symm⟩
  have s : A.Selected B σ := by
    refine ⟨⟨fun _ i => (j.aligned a b no i).2,σ.injective.injOn,?_⟩,
      fun _ i => (j.aligned a b no i).1⟩
    intro y hy
    exact ⟨_,(j.symm.aligned b a r hy).2,σ.apply_symm_apply y⟩
  exact no (s.iso a.sep b.sep a.live b.live a.ab b.ab j.sameEdge)

end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {k : ℕ} {c d v w x y : V}
  {P Q R : Set V} {e σ : V ≃ V}

lemma Frame.extra_rest (conn : Bicon A.g) (ab : A.a ≠ A.b)
    (t : A.Tri) (hv : v ∈ A.out) (hc : c ∈ A.out) (hd : d ∈ A.out)
    (hx : x ∈ rest c d v) (nx : x ∉ part A.g (rest c d v) A.a ∪ part A.g (rest c d v) A.b) :
    A.b ∈ part A.g (rest c d v) A.a := by
  have aa : A.a ∈ rest c d v := ⟨⟨hc.1.symm,hd.1.symm⟩,hv.1.symm⟩
  have bb : A.b ∈ rest c d v := ⟨⟨hc.2.symm,hd.2.symm⟩,hv.2.symm⟩
  have xx : x ∈ A.out := by
    refine ⟨fun i => nx (Or.inl ?_),fun i => nx (Or.inr ?_)⟩
    · rw [i]; exact self_part _ aa
    · rw [i]; exact self_part _ bb
  let X := part A.g A.out x
  have f : (c ∈ X ∨ d ∈ X) ∧ (c ∈ X ∨ v ∈ X) ∧ (d ∈ X ∨ v ∈ X) :=
    exits_two conn hc hd hv hx (fun e => nx (Or.inl e)) (fun e => nx (Or.inr e))
  have extra : ∃ y ∈ A.out, (c ∈ X ∨ c = y) ∧ (d ∈ X ∨ d = y) ∧ (v ∈ X ∨ v = y) := by
    by_cases k1 : c ∈ X
    · by_cases k2 : d ∈ X
      · exact ⟨v,hv,Or.inl k1,Or.inl k2,Or.inr rfl⟩
      exact ⟨d,hd,Or.inl k1,Or.inr rfl,Or.inl (f.2.2.resolve_left k2)⟩
    exact ⟨c,hc,Or.inr rfl,Or.inl (f.1.resolve_left k1),Or.inl (f.2.1.resolve_left k1)⟩
  obtain ⟨y,hy,cc,dd,vv⟩ := extra
  obtain ⟨z,hz,nz⟩ := t _ _ part_sub part_sub
    (part_conn A.g xx) (part_conn A.g hy)
  have miss (p : V) (hp : p ∈ X ∨ p = y) : p ∉ part A.g A.out z := by
    intro m
    rcases hp with u | rfl
    · exact nz (Or.inl (part_trans u (part_rev m)))
    · exact nz (Or.inr (part_rev m))
  have sub : part A.g A.out z ⊆ rest c d v := by
    intro w hw
    exact ⟨⟨fun i => miss c cc (i ▸ hw),fun i => miss d dd (i ▸ hw)⟩,
      fun i => miss v vv (by rw [← (show w = v from i)]; exact hw)⟩
  have l := live_of_bicon A conn ab z hz
  have zt := sub (self_part _ hz)
  exact part_trans (part_anchor aa zt l.1 sub) (part_rev (part_anchor bb zt l.2 sub))

lemma Frame.no_pass (conn : Bicon A.g) (lo : 2 ≤ k)
    (n : 2*k + 2 ≤ Fintype.card V) (h : Thin A.g k A.out)
    (hv : v ∈ A.out) (hc : c ∈ A.out) (hd : d ∈ A.out)
    (q : Thin A.g k (rest c d v)) :
    A.b ∉ part A.g (rest c d v) A.a := by
  intro j
  have inc : part A.g (rest c d v) A.b ⊆ part A.g (rest c d v) A.a :=
    fun _ hy => part_trans j hy
  apply disjoint_bound conn lo (fun x _ => h.part_le x) hv hc hd
  rw [Set.union_eq_self_of_subset_right inc]
  have := q.part_le A.a
  omega

lemma Frame.cover_rest (conn : Bicon A.g) (ab : A.a ≠ A.b) (t : A.Tri) (lo : 2 ≤ k)
    (n : 2*k + 2 ≤ Fintype.card V) (h : Thin A.g k A.out)
    (hv : v ∈ A.out) (hc : c ∈ A.out) (hd : d ∈ A.out)
    (q : Thin A.g k (rest c d v)) :
    rest c d v ⊆ part A.g (rest c d v) A.a ∪ part A.g (rest c d v) A.b := by
  intro z hz
  by_contra nx
  exact no_pass conn lo n h hv hc hd q (extra_rest conn ab t hv hc hd hz nx)

omit [Fintype V] in
lemma Card.thin (m : Card A.g B.g v w e)
    (c : e.symm B.a = x) (d : e.symm B.b = y) (h : Thin B.g k B.out) :
    Thin A.g k (rest x y v) := by
  refine Thin.pull (e := e) ?_ (m.edges.mono (fun _ i => i.2))
  rw [rest_image,e.symm_apply_eq.mp c |>.symm,e.symm_apply_eq.mp d |>.symm]
  exact h.mono Set.sdiff_subset

lemma Frame.discard_pair (j : Anchored A B σ) (t : A.Tri)
    (lo : 2 ≤ k) (n : 2*k + 2 ≤ Fintype.card V) (h : Thin A.g k A.out)
    (hv : v ∈ A.out) (m : Card A.g B.g v (σ v) e)
    (hc : e.symm B.a ∈ A.out) (hd : e.symm B.b ∈ A.out) :
    ∀ z ∈ B.out, ¬ B.g.Adj (σ v) z := by
  let c := e.symm B.a
  let d := e.symm B.b
  let W := rest c d v
  have p : e '' W = B.out \ {σ v} := by
    unfold W c d
    rw [rest_image,e.apply_symm_apply,e.apply_symm_apply,m.at_v]; rfl
  have sub : W ⊆ {x | x ≠ v} := fun _ h => h.2
  have s : e '' W ⊆ B.out := by rw [p]; exact Set.sdiff_subset
  have cover := cover_rest j.links.ca j.links.ab t lo n h hv hc hd
    (m.thin (A := A) (B := B) rfl rfl (j.links.thin h))
  let U := part B.g B.out (e A.a)
  let T := part B.g B.out (e A.b)
  have both : B.out \ {σ v} ⊆ U ∪ T := by
    rw [← p]
    rintro _ ⟨x,i,rfl⟩
    have u (a : V) (l : x ∈ part A.g W a) : e x ∈ part B.g B.out (e a) := by
      apply part_mono B.g _ s
      rw [← part_image (m.edges.mono sub)]
      exact Set.mem_image_of_mem _ l
    exact (cover i).imp (u _) (u _)
  have aa : e A.a ∈ B.out := s (Set.mem_image_of_mem _ ⟨⟨hc.1.symm,hd.1.symm⟩,hv.1.symm⟩)
  have bb : e A.b ∈ B.out := s (Set.mem_image_of_mem _ ⟨⟨hc.2.symm,hd.2.symm⟩,hv.2.symm⟩)
  obtain ⟨x,hx,f⟩ := j.links.tri t U T part_sub part_sub (part_conn _ aa) (part_conn _ bb)
  have eq : x = σ v := by by_contra w; exact f (both ⟨hx,w⟩)
  subst x
  intro z hz g
  exact f ((both ⟨hz,g.ne'⟩).imp (fun i => part_edge i hx g.symm) (fun i => part_edge i hx g.symm))

end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame
variable {V : Type} [Fintype V] {A B : Frame V} {k : ℕ} {c d v w x y z : V}
  {P Q R : Set V} {e σ : V ≃ V}

lemma Frame.Tri.another (t : A.Tri) (l : A.Live A.out) (hx : x ∈ A.out) (hy : y ∈ A.out) :
    ∃ z ∈ A.out, A.g.Adj A.a z ∧ z ∉ part A.g A.out x ∪ part A.g A.out y := by
  obtain ⟨v,hv,i⟩ := t _ _ part_sub part_sub (part_conn A.g hx) (part_conn A.g hy)
  obtain ⟨z,f,g⟩ := (l _ hv).1
  exact ⟨z,part_sub f,g,fun j => i (j.imp (fun p => part_trans p (part_rev f))
    (fun p => part_trans p (part_rev f)))⟩

lemma Frame.Tri.three (t : A.Tri) (l : A.Live A.out) (hx : x ∈ A.out) :
    ∃ p ∈ A.out, ∃ q ∈ A.out, ∃ r ∈ A.out,
      A.g.Adj A.a p ∧ A.g.Adj A.a q ∧ A.g.Adj A.a r ∧
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ q ∉ part A.g A.out p ∧ r ∉ part A.g A.out p := by
  obtain ⟨p,hp,g⟩ := (l _ hx).1
  have u := part_sub hp
  obtain ⟨q,hq,f,n⟩ := t.another l u u
  obtain ⟨r,hr,w,m⟩ := t.another l u hq
  exact ⟨p,u,q,hq,r,hr,g,f,w,fun j => n (Or.inl (j ▸ self_part _ u)),
    fun j => m (Or.inl (j ▸ self_part _ u)),fun j => m (Or.inr (j ▸ self_part _ hq)),
    fun j => n (Or.inl j),fun j => m (Or.inl j)⟩

lemma three_neighbours {G : SimpleGraph V} {p : V} (f : G.Adj p x) (g : G.Adj p y)
    (h : G.Adj p z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : 3 ≤ (G.neighborSet p).ncard := by
  have i : ({x,y,z} : Set V) ⊆ G.neighborSet p :=
    Set.insert_subset f (Set.insert_subset g (Set.singleton_subset_iff.mpr h))
  have m := Set.ncard_le_ncard i
  rw [Set.ncard_insert_of_notMem (fun k => k.elim xy xz),Set.ncard_pair yz] at m
  exact m

lemma Frame.Tri.degree (t : A.Tri) (l : A.Live A.out) (hx : x ∈ A.out) :
    3 ≤ (A.g.neighborSet A.a).ncard := by
  obtain ⟨_,_,_,_,_,_,a,b,c,u,v,w,_⟩ := t.three l hx
  exact three_neighbours a b c u v w

lemma Frame.Tri.limited (t : A.Tri) (l : A.Live A.out)
    (m : (A.g.neighborSet A.a).ncard ≤ 3) (i : x ∈ A.out)
    (u : A.g.Adj A.a x) (j : y ∈ part A.g A.out x) (w : A.g.Adj A.a y) : x = y := by
  by_contra neq
  obtain ⟨z,hz,g,f⟩ := t.another l i i
  obtain ⟨v,hv,e,o⟩ := t.another l i hz
  have xz : x ≠ z := fun i' => f (Or.inl (by rw [← i']; exact self_part _ i))
  have yz : y ≠ z := fun i' => f (Or.inl (i' ▸ j))
  have sub : ({x,y,z} : Set V) ⊆ A.g.neighborSet A.a :=
    Set.insert_subset u (Set.insert_subset w (Set.singleton_subset_iff.mpr g))
  have r : ({x,y,z} : Set V) = A.g.neighborSet A.a := by
    apply Set.eq_of_subset_of_ncard_le sub
    rw [Set.ncard_insert_of_notMem (fun h => h.elim neq xz),Set.ncard_pair yz]
    exact m
  have t : v ∈ ({x,y,z} : Set V) := r.symm ▸ (show v ∈ A.g.neighborSet A.a from e)
  rcases t with a | a | a
  · exact o (Or.inl (a.symm ▸ self_part _ i))
  · exact o (Or.inl (a.symm ▸ j))
  exact o (Or.inr ((show v = z from a).symm ▸ self_part _ hz))

lemma Frame.Tri.out (t : A.Tri) (l : A.Live A.out) (i : x ∈ A.out)
    (m : (A.g.neighborSet y).ncard ≤ 2) : y ∈ A.out := by
  constructor
  · rintro rfl; have := t.degree l i; omega
  rintro rfl
  have r : A.flip.Live A.flip.out := by rw [flip_out]; exact l.rev
  have h : 3 ≤ (A.g.neighborSet A.b).ncard := t.rev.degree r (x := x) ⟨i.2,i.1⟩
  omega

end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {k : ℕ} {p : Prop}
  {c d v w x y z : V} {P Q R : Set V} {e σ : V ≃ V}

lemma Frame.cap_piece (h : Thin A.g k A.out)
    (s : P ⊆ A.out) (c : (A.g.induce P).Connected) (f : P.ncard = k) :
    P ∈ pieces A.g A.out := by
  obtain ⟨x,hx⟩ := conn_nonempty c
  rw [Set.eq_of_subset_of_ncard_le (component_in c s hx) ((h.part_le _).trans_eq f.symm)]
  exact part_piece _ (s hx)

private def Frame.Slim (A : Frame V) (k : ℕ) (p : Prop) :=
  ∀ U ∈ pieces A.g A.out, U.ncard = k → ∀ x ∈ U, A.g.Adj A.b x →
    (∀ y ∈ U, A.g.Adj A.b y → x = y) ∧
    (p → ∀ y ∈ U, ∀ z ∈ U, A.g.Adj x y → A.g.Adj x z → y = z)

private def Frame.Tidy (A : Frame V) (k : ℕ) (p : Prop) := A.Slim k p ∧ A.flip.Slim k p

omit [Fintype V] in
lemma Frame.Tidy.flip (h : A.Tidy k p) : A.flip.Tidy k p := h.symm

omit [Fintype V] in
lemma Marginal.slim (ne : A.a ≠ A.b) (m : Marginal A B) (r : B.Slim k p) : A.Slim k p := by
  obtain ⟨e,i,j,h⟩ := m
  have he := h.mono (show A.out ⊆ {x | x ≠ A.a} from fun _ k => k.1)
  have ho : e '' A.out = B.out := by rw [Frame.out,Frame.out,away_image,i,j]
  intro U u c x hx a
  have au : e '' U ∈ pieces B.g B.out := by rw [← ho]; exact (pieces_image he).1 u
  have b (y) (hy : y ∈ U) (g : A.g.Adj A.b y) : B.g.Adj B.b (e y) := by
    rw [← j]
    exact (h _ ne.symm _ (u.1.1 hy).1).mpr g
  obtain ⟨f,t⟩ := r _ au ((Set.ncard_image_of_injective _ e.injective).trans c)
    _ (Set.mem_image_of_mem _ hx) (b x hx a)
  refine ⟨fun y hy g => e.injective (f _ (Set.mem_image_of_mem _ hy) (b _ hy g)),?_⟩
  intro hp y hy z hz g q
  exact e.injective (t hp _ (Set.mem_image_of_mem _ hy) _ (Set.mem_image_of_mem _ hz)
    ((he _ (u.1.1 hx) _ (u.1.1 hy)).mpr g) ((he _ (u.1.1 hx) _ (u.1.1 hz)).mpr q))

omit [Fintype V] in
lemma Anchored.tidy (j : Anchored A B σ) (r : A.Tidy k p) : B.Tidy k p :=
  ⟨j.symm.one.slim j.links.cd r.1,j.symm.two.slim j.links.cd.symm r.2⟩

omit [Fintype V] in
lemma Anchored.flip (j : Anchored A B σ) : Anchored A.flip B.flip σ := by
  have m := j.links.same
  have k : A.flip.Links B.flip σ := by
    refine ⟨j.links.ca,j.links.cb,j.links.ab.symm,j.links.cd.symm,?_,j.links.cards⟩
    rw [flip_out,flip_out]
    exact m
  exact ⟨k,j.right,j.left,j.two,j.one,(B.g.adj_comm _ _).trans (j.sameEdge.trans (A.g.adj_comm _ _))⟩

private structure Frame.Skid (A B : Frame V) (k : ℕ) (v y d : V) (P Q : Set V) (e : V ≃ V) : Prop where
  piece : P ∈ pieces A.g A.out
  full : P.ncard = k
  sep : Disjoint P {v,y}
  tip : A.Only P d
  card : OnSet A.g B.g e {z | z ≠ v}
  pole : SamePair (e A.a) (e d) B.a B.b
  across : Q ∈ pieces B.g B.out
  size : Q.ncard = k
  side : ∀ z ∈ A.out, z ∉ P → z ∉ ({v,y} : Set V) → e z ∈ Q

lemma Frame.slope (n : Fintype.card V = 2*k+3)
    (j : Anchored A B σ) (h : Thin A.g k A.out)
    (m : Narrow A.g A.a A.b {v,y}) (vy : v ≠ y)
    (e' : Card A.g B.g v (σ v) e)
    (d' : d ∈ A.out) (dn : d ∉ ({v,y} : Set V)) (u : SamePair (e A.a) (e d) B.a B.b) :
    ¬ A.g.Adj A.b y ∧ ∃ P Q, A.Skid B k v y d P Q e := by
  have hv : v ∈ A.out := m.closed.1 (Or.inl rfl)
  have hy : y ∈ A.out := m.closed.1 (Or.inr rfl)
  let P := part A.g A.out d
  let T := part A.g (rest A.a d v) A.b
  have di : d ∈ P := self_part A.g d'
  have b : A.b ∈ rest A.a d v := ⟨⟨j.links.ab.symm,d'.2.symm⟩,hv.2.symm⟩
  have sd : Disjoint P {v,y} := Set.disjoint_left.mpr
    (fun _ i f => dn (m.closed.step f (part_rev i)))
  have zt : T ⊆ {x | x ≠ v} := fun _ i => (part_sub i).2
  have eb : e '' T ⊆ B.out := by
    have s := Set.image_mono (f := e) (show T ⊆ Away A.a d from part_sub.trans Set.sdiff_subset)
    rw [away_image] at s
    rcases u with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a,b] at s; exact s
    rw [a,b,away_comm] at s
    exact s
  have s (z : V) (hz : z ∈ A.out) (np : z ∉ P) (ny : z ∉ ({v,y} : Set V)) : z ∈ T := by
    have sub : part A.g A.out z ⊆ rest A.a d v := by
      intro r hr
      exact ⟨⟨(part_sub hr).1,fun f => np (part_rev (by rw [← f]; exact hr))⟩,
        fun f => ny (m.closed.step (show r ∈ ({v,y} : Set V) from Or.inl f) (part_rev hr))⟩
    exact part_anchor b (sub (self_part _ hz)) ((live_of_bicon A j.links.ca j.links.ab) z hz).2 sub
  have cover : ∀ z, z ∈ P ∨ z ∈ T ∨ z ∈ ({A.a,v,y} : Set V) := by
    intro z
    by_cases za : z = A.a
    · exact Or.inr (Or.inr (Or.inl za))
    by_cases zb : z = A.b
    · subst z; exact Or.inr (Or.inl (self_part _ b))
    by_cases zp : z ∈ P
    · exact Or.inl zp
    by_cases zy : z ∈ ({v,y} : Set V)
    · exact Or.inr (Or.inr (Or.inr zy))
    exact Or.inr (Or.inl (s _ ⟨za,zb⟩ zp zy))
  have count := cover_size cover
  rw [Set.ncard_insert_of_notMem (fun i => i.elim hv.1.symm hy.1.symm),Set.ncard_pair vy] at count
  have cnt : P.ncard ≤ k := h.part_le _
  have tc : (B.g.induce (e '' T)).Connected := (e'.edges.mono zt).iso.some.connected_iff.mp (part_conn _ b)
  have c := (j.links.thin h) _ eb tc
  rw [Set.ncard_image_of_injective _ e.injective] at c
  have pt : Disjoint P T := by
    have h := cover_size (S := P ∪ T) (T := ({A.a,v} : Set V)) (R := ({y} : Set V))
      (fun z => by
        rcases cover z with i | i | i | i | i
        · exact Or.inl (Or.inl i)
        · exact Or.inl (Or.inr i)
        · exact Or.inr (Or.inl (Or.inl i))
        · exact Or.inr (Or.inl (Or.inr i))
        exact Or.inr (Or.inr i))
    rw [Set.ncard_pair hv.1.symm,Set.ncard_singleton] at h
    have := Set.ncard_union_add_ncard_inter P T
    exact Set.disjoint_iff_inter_eq_empty.mpr ((Set.ncard_eq_zero (Set.toFinite _)).mp (by omega))
  have no : y ∉ T := by
    intro l
    have z := cover_size (S := P) (T := T) (R := ({A.a,v} : Set V)) (fun x => by
      rcases cover x with i | i | i | i | i
      · exact Or.inl i
      · exact Or.inr (Or.inl i)
      · exact Or.inr (Or.inr (Or.inl i))
      · exact Or.inr (Or.inr (Or.inr i))
      exact Or.inr (Or.inl ((show x = y from i).symm ▸ l)))
    rw [Set.ncard_pair hv.1.symm] at z
    omega
  have ans : ¬ A.g.Adj A.b y := fun g =>
    no (part_edge (self_part _ b) ⟨⟨hy.1,fun t => dn (Or.inr t.symm)⟩,vy.symm⟩ g)
  have one {x} (i : x ∈ P) (g : A.g.Adj A.b x) : x = d := by
    by_contra ne
    exact Set.disjoint_left.mp pt i (part_edge (self_part _ b)
      ⟨⟨(part_sub i).1,ne⟩,fun t => Set.disjoint_left.mp sd i (Or.inl t)⟩ g)
  obtain ⟨x,hx,g⟩ := ((live_of_bicon A j.links.ca j.links.ab) d d').2
  have t : (e '' T).ncard = k := by rw [Set.ncard_image_of_injective _ e.injective]; omega
  exact ⟨ans,P,_,part_piece _ d',by omega,sd,⟨di,fun _ i =>
    ⟨one i,fun m => m.symm ▸ (show A.g.Adj A.b d from one hx g ▸ g)⟩⟩,e'.edges,u,
    cap_piece (j.links.thin h) eb tc t,t,fun _ i f g => Set.mem_image_of_mem _ (s _ i f g)⟩

end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {k : ℕ} {p : Prop}
  {c d v w x y z : V} {P Q R : Set V} {e σ : V ≃ V}

omit [Fintype V] in
lemma SamePair.swap {a b c d : V} (h : SamePair a b c d) : SamePair a b d c := h.symm

omit [Fintype V] in
lemma pair_overlap {a b c d : V} {f : V ≃ V} (cd : c ≠ d)
    (m : ¬ SamePair (f a) (f b) c d) (h : ¬ (f.symm c ∈ Away a b ∧ f.symm d ∈ Away a b)) :
    ∃ z ∈ Away a b, SamePair (f a) (f z) c d ∨ SamePair (f b) (f z) c d := by
  have j : f.symm c ≠ f.symm d := f.symm.injective.ne cd
  by_cases i : f.symm c = a
  · have u := f.symm_apply_eq.mp i
    have v : f.symm d ≠ b := fun r => m (Or.inl ⟨u.symm,(f.symm_apply_eq.mp r).symm⟩)
    exact ⟨_,⟨i ▸ j.symm,v⟩,Or.inl (Or.inl ⟨u.symm,f.apply_symm_apply _⟩)⟩
  by_cases w : f.symm c = b
  · have u := f.symm_apply_eq.mp w
    have v : f.symm d ≠ a := fun r => m (Or.inr ⟨(f.symm_apply_eq.mp r).symm,u.symm⟩)
    exact ⟨_,⟨v,w ▸ j.symm⟩,Or.inr (Or.inl ⟨u.symm,f.apply_symm_apply _⟩)⟩
  by_cases l : f.symm d = a
  · exact ⟨_,⟨i,w⟩,Or.inl (Or.inr ⟨(f.symm_apply_eq.mp l).symm,f.apply_symm_apply _⟩)⟩
  have s : f.symm d = b := by by_contra n; exact h ⟨⟨i,w⟩,l,n⟩
  exact ⟨_,⟨i,w⟩,Or.inr (Or.inr ⟨(f.symm_apply_eq.mp s).symm,f.apply_symm_apply _⟩)⟩

omit [Fintype V] in
lemma SamePair.outside {a b c d p : V} (h : SamePair a b c d) (i : p ∈ Away c d) : p ≠ b := by
  rcases h with ⟨_,k⟩ | ⟨_,k⟩
  · exact fun j => i.2 (j.trans k)
  exact fun j => i.1 (j.trans k)

lemma Anchored.skid (j : Anchored A B σ) (lo : 2 ≤ k)
    (n : Fintype.card V = 2*k+3) (h : Thin A.g k A.out)
    (low : ∀ x, 2 ≤ (B.g.neighborSet x).ncard)
    (m : Narrow A.g A.a A.b {v,y}) (vy : v ≠ y)
    (bv : A.g.Adj A.b v) (ay : A.g.Adj A.a y)
    (no : ¬ Nonempty (A.g ≃g B.g)) :
    ∃ d P Q e, A.Skid B k v y d P Q e := by
  have t := Thin.three (A := A) h j.links.ab (by omega)
  have hv : v ∈ A.out := m.closed.1 (Or.inl rfl)
  obtain ⟨e,s,g⟩ := j.links.cards v
  have e' : Card A.g B.g v (σ v) e := ⟨s,g⟩
  have mp : ¬ SamePair (e A.a) (e A.b) B.a B.b := by
    intro i
    have w : A.flip.Links B.flip σ := j.flip.links
    exact no (w.narrow_iso (by omega) m.flip bv ay g
      (by rcases i with ⟨a,b⟩ | ⟨a,b⟩; exact Or.inl ⟨b,a⟩; exact Or.inr ⟨b,a⟩))
  obtain ⟨z,hz,a⟩ := m.tail (Or.inr rfl) ay (Or.inl rfl) bv vy.symm |>.2
  have f : z = v := hz.1.resolve_right hz.2
  subst z
  obtain ⟨adj,dg⟩ := light_neighbor g a.symm (low _)
    (m.first_deg (Or.inr rfl) ay)
  have w : e y ∈ B.out := (j.links.tri t).out (live_of_bicon B j.links.cb j.links.cd)
    (j.outside hv) dg
  have ex : ¬ (e.symm B.a ∈ A.out ∧ e.symm B.b ∈ A.out) := by
    intro k
    exact discard_pair j t lo (by omega) h hv e' k.1 k.2 _ w (s ▸ adj)
  obtain ⟨d,hd,i⟩ := pair_overlap j.links.cd mp ex
  have dn : d ∉ ({v,y} : Set V) := by
    have r : e d = B.a ∨ e d = B.b := by
      rcases i with a | a <;> rcases a with ⟨_,b⟩ | ⟨_,b⟩ <;> tauto
    rintro (rfl | f)
    · have i := j.outside hv
      rw [s] at r
      exact r.elim i.1 i.2
    rw [show d = y from f] at r
    exact r.elim w.1 w.2
  rcases i with i | i
  · obtain ⟨_,P,Q,l⟩ := slope n j h m vy e' hd dn i
    exact ⟨_,_,_,_,l⟩
  have s' : Thin A.flip.g k A.flip.out := by rw [flip_out]; exact h
  exact ((slope (A := A.flip) (B := B.flip) n j.flip s' m.flip vy e'
    ⟨hd.2,hd.1⟩ dn i.swap).1 ay).elim

end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {k : ℕ} {p : Prop}
  {c d v w x y z : V} {P Q R U : Set V} {e σ : V ≃ V}

omit [Fintype V] in
lemma Frame.Tidy.at_pole (h : A.Tidy k p) (i : U ∈ pieces A.g A.out)
    (f : U.ncard = k) (n : c = A.a ∨ c = A.b) (hx : x ∈ U) (g : A.g.Adj c x) :
    (∀ y ∈ U, A.g.Adj c y → x = y) ∧
    (p → ∀ y ∈ U, ∀ z ∈ U, A.g.Adj x y → A.g.Adj x z → y = z) := by
  rcases n with rfl | rfl
  · exact h.2 U (by rw [flip_out]; exact i) f x hx g
  exact h.1 U i f x hx g

lemma Frame.Skid.unique (s : A.Skid B k v y d P Q e) (n : Fintype.card V = 2*k+3)
    (m : Narrow A.g A.a A.b {v,y}) (vy : v ≠ y)
    (u : U ∈ pieces A.g A.out) (sz : U.ncard = k) : U = P ∨ U = {v,y} := by
  by_contra! h
  have a : ({v,y} : Set V) ∈ pieces A.g A.out := ⟨m.closed,m.conn⟩
  have sub := Set.union_subset u.1.1 (Set.union_subset s.piece.1.1 a.1.1)
  have r := Set.ncard_le_ncard sub
  rw [Set.ncard_union_eq (Set.disjoint_union_right.mpr
    ⟨piece_disjoint u s.piece h.1,piece_disjoint u a h.2⟩),
    Set.ncard_union_eq s.sep,sz,s.full,Set.ncard_pair vy] at r
  have ne : A.a ≠ A.b := by
    intro t
    obtain ⟨x,hx,f⟩ := m.right
    have z := m.coincide hx (by rw [t]; exact f) f
    have v1 := z.subset (show v ∈ ({v,y} : Set V) from Or.inl rfl)
    have v2 := z.subset (show y ∈ ({v,y} : Set V) from Or.inr rfl)
    exact vy ((show v = x from v1).trans (show y = x from v2).symm)
  have c : A.out.ncard + 2 = Fintype.card V := away_count ne
  omega

lemma Frame.Skid.slim (s : A.Skid B k v y d P Q e) (n : Fintype.card V = 2*k+3)
    (m : Narrow A.g A.a A.b {v,y}) (vy : v ≠ y)
    (g : p → ∀ u ∈ P, ∀ z ∈ P, A.g.Adj d u → A.g.Adj d z → u = z) : A.Slim k p := by
  intro U i f a h t
  rcases s.unique n m vy i f with rfl | rfl
  · have l := (s.tip.2 _ h).mp t
    subst a
    exact ⟨fun _ j e => ((s.tip.2 _ j).mp e).symm,g⟩
  refine ⟨fun _ i h' => (m.flip.first h t i h').symm,?_⟩
  rintro _ b hb c hc h1 h2
  have ab := h1.ne
  have ac := h2.ne
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h hb hc
  grind

lemma Frame.Only.single_rest (s : A.Only P d) (t : A.flip.Only P c)
    (i : P ∈ pieces A.g A.out) (conn : Bicon A.g) (k : 2 ≤ P.ncard) :
    (A.g.induce (P \ {d})).Connected ∧ ¬ A.g.Adj A.a d := by
  have a := (i.1.1 s.1).1
  have m := (live_of_bicon (A.turn d) conn a.symm).close (s.close (A := A) i)
  have g (z) (h : z ∈ P \ {d}) : c ∈ part A.g (P \ {d}) z := by
    obtain ⟨w,j,e⟩ := (m z h).1
    exact (t.2 _ (part_sub j).1).mp e ▸ j
  have l := Set.ncard_sdiff_singleton_add_one s.1 (Set.toFinite _)
  obtain ⟨x,hx⟩ := (Set.ncard_pos (Set.toFinite (P \ {d}))).mp (by omega)
  have u := part_sub (g x hx)
  exact ⟨connected_of_part u (fun _ j => part_rev (g _ j)),fun z => u.2 ((t.2 _ s.1).mp z).symm⟩

omit [Fintype V] in
lemma Frame.Skid.no_edge (s : A.Skid B k v y d P Q e) (j : Anchored A B σ)
    (v' : v ∈ A.out) (m : ¬ A.g.Adj A.a d) : ¬ A.g.Adj A.a A.b := by
  intro i
  have dv : d ≠ v := fun t => Set.disjoint_left.mp s.sep s.tip.1 (Or.inl t)
  apply m
  apply (s.card _ v'.1.symm _ dv).mp
  rcases s.pole with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b]; exact j.sameEdge.mpr i
  rw [a,b]; exact (j.sameEdge.mpr i).symm

lemma Frame.Skid.more (s : A.Skid B k v y d P Q e)
    (m : Narrow A.g A.a A.b {v,y}) (a : A.g.Adj A.a y)
    (t : A.flip.Only P c) (no : ¬ A.g.Adj A.a A.b) (u : B.Tidy k False) :
    (A.g.neighborSet A.a).ncard ≤ 3 := by
  let R := A.g.neighborSet A.a \ ({c,y} : Set V)
  have g (z) (i : z ∈ R) : e z ∈ Q ∧ B.g.Adj (e A.a) (e z) := by
    have h : A.g.Adj A.a z := i.1
    have nt : z ∉ ({v,y} : Set V) := fun f => i.2 (Or.inr (m.first (Or.inr rfl) a f h))
    have np : z ∉ P := fun f => i.2 (Or.inl ((t.2 _ f).mp h))
    exact ⟨s.side z ⟨h.ne',fun w => no (w ▸ h)⟩ np nt,
      (s.card _ (m.closed.1 (Or.inl rfl)).1.symm _ (fun t => nt (Or.inl t))).mpr h⟩
  have ha : e A.a = B.a ∨ e A.a = B.b := s.pole.imp And.left And.left
  have f : R.Subsingleton := by
    intro x hx z hz
    have l := u.at_pole s.across s.size ha (g x hx).1 (g x hx).2
    exact e.injective (l.1 _ (g z hz).1 (g z hz).2)
  have i : A.g.neighborSet A.a ⊆ R ∪ {c,y} := by
    intro x hx
    by_cases m : x ∈ ({c,y} : Set V)
    · exact Or.inr m
    exact Or.inl ⟨hx,m⟩
  have h := (Set.ncard_le_ncard i).trans (Set.ncard_union_le _ _)
  have r : R.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr f
  have c2 : ({c,y} : Set V).ncard ≤ 2 := by by_cases a : c = y; simp [a]; exact (Set.ncard_pair a).le
  omega

end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame OMA.R_mse_23945_c2_R1

variable {V : Type} [Fintype V] {A B : Frame V} {G : SimpleGraph V} {k : ℕ}
  {c d v w x y z : V} {P Q R U : Set V} {e σ : V ≃ V}

lemma Frame.Links.degree (j : A.Links B σ) (n : 3 ≤ Fintype.card V) (x : V) :
    (A.g.neighborSet x).ncard = (B.g.neighborSet (σ x)).ncard := by
  refine deg_eq n σ (G := A.g) (H := B.g) ?_ x
  intro v
  obtain ⟨e,s,m⟩ := j.cards v
  have t := m.iso
  have eq : e '' {z | z ≠ v} = {z | z ≠ σ v} := by
    ext z
    obtain ⟨u,rfl⟩ := e.surjective z
    rw [← s]
    simp
  rw [eq] at t
  exact t

omit [Fintype V] in
lemma SamePair.map_out {a b c d z : V} {e : V ≃ V} (h : SamePair (e a) (e b) c d)
    (i : z ≠ a) (j : z ≠ b) : e z ∈ Away c d := by
  rcases h with ⟨u,v⟩ | ⟨u,v⟩
  · rw [← u,← v]; exact ⟨e.injective.ne i,e.injective.ne j⟩
  rw [← u,← v]; exact ⟨e.injective.ne j,e.injective.ne i⟩

lemma Frame.Skid.limit (s : A.Skid B k v y d P Q e)
    (t : B.Tri) (l : B.Live B.out)
    (c : (A.g.induce (P \ {d})).Connected)
    (p : (B.g.neighborSet B.a).ncard ≤ 3) (q : (B.g.neighborSet B.b).ncard ≤ 3) :
    ∀ u ∈ P, ∀ z ∈ P, A.g.Adj d u → A.g.Adj d z → u = z := by
  have i : P ⊆ {x | x ≠ v} := fun _ h k => Set.disjoint_left.mp s.sep h (Or.inl k)
  have ne := i s.tip.1
  have sub : e '' (P \ {d}) ⊆ B.out := by
    rintro _ ⟨x,hx,rfl⟩
    exact s.pole.map_out (s.piece.1.1 hx.1).1 hx.2
  have m := (s.card.mono (Set.sdiff_subset.trans i)).iso.some.connected_iff.mp c
  intro u hu z hz a b
  have iu : e u ∈ e '' (P \ {d}) := Set.mem_image_of_mem _ ⟨hu,a.ne'⟩
  have iz : e z ∈ e '' (P \ {d}) := Set.mem_image_of_mem _ ⟨hz,b.ne'⟩
  have w := component_in m sub iu iz
  have f := (s.card _ ne _ (i hu)).mpr a
  have g := (s.card _ ne _ (i hz)).mpr b
  apply e.injective
  rcases s.pole with ⟨_,h⟩ | ⟨_,h⟩
  · rw [h] at f g
    have a : B.flip.Live B.flip.out := by rw [flip_out]; exact l.rev
    exact t.rev.limited a q (by rw [flip_out]; exact sub iu) f (by rw [flip_out]; exact w) g
  rw [h] at f g
  exact t.limited l p (sub iu) f w g

lemma degree_two_bound (c : V)
    (s : ∀ y, G.Adj x y → y ≠ c → ∀ z, G.Adj x z → z ≠ c → y = z) :
    (G.neighborSet x).ncard ≤ 2 := by
  have j : (G.neighborSet x \ {c}).Subsingleton :=
    fun y hy z hz => s y hy.1 hy.2 z hz.1 hz.2
  have r : (G.neighborSet x \ {c}).ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr j
  by_cases t : c ∈ G.neighborSet x
  · have := Set.ncard_sdiff_singleton_add_one t (Set.toFinite _)
    omega
  rw [Set.sdiff_singleton_eq_self t] at r
  omega

lemma Frame.Skid.absurd (s : A.Skid B k v y d P Q e)
    (m : Narrow A.g A.a A.b {v,y}) (r : ¬ A.g.Adj A.a d) (no : ¬ A.g.Adj A.a A.b)
    (i : A.Tidy k True) (j : B.Tidy k True) (high : NearHigh A.g) : False := by
  obtain ⟨x,g,n⟩ := high A.a
  have xo : x ∈ A.out := ⟨g.ne',fun w => no (w ▸ g)⟩
  have xp : x ∉ P := by
    intro h
    have b : ¬ A.g.Adj x A.b := fun f => r ((s.tip.2 _ h).mp f.symm ▸ g)
    have w := (i.at_pole s.piece s.full (Or.inl rfl) h g).2 trivial
    have le : (A.g.neighborSet x).ncard ≤ 2 := by
      apply degree_two_bound A.a
      have all (y) (a : A.g.Adj x y) (u : y ≠ A.a) :=
        s.piece.1.2 _ h _ ⟨u,fun o => b (o ▸ a)⟩ a
      exact fun y a u z h v => w _ (all y a u) _ (all z h v) a h
    omega
  have xm : x ∉ ({v,y} : Set V) := by
    intro h
    have := narrow_degrees _ _ _ _ m x h
    omega
  have w := s.side x xo xp xm
  have ax := (s.card _ (m.closed.1 (Or.inl rfl)).1.symm _ (fun k => xm (Or.inl k))).mpr g
  have r := (j.at_pole s.across s.size (s.pole.imp And.left And.left) w ax).2 trivial
  have all (z) (a : A.g.Adj x z) (u : z ≠ A.a) : e z ∈ Q ∧ B.g.Adj (e x) (e z) := by
    have nv : z ≠ v := fun o => xm (m.closed.2 _ (Or.inl o) _ xo a.symm)
    have nd : z ≠ d := fun o => xp (s.piece.1.2 _ (o.symm ▸ s.tip.1) _ xo a.symm)
    have f := (s.card _ (fun k => xm (Or.inl k)) _ nv).mpr a
    exact ⟨s.across.1.2 _ w _ (s.pole.map_out u nd) f,f⟩
  have le : (A.g.neighborSet x).ncard ≤ 2 := degree_two_bound A.a (fun y a u z h v =>
    e.injective (r _ (all _ a u).1 _ (all _ h v).1 (all _ a u).2 (all _ h v).2))
  omega

end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {k : ℕ} {v y : V} {σ : V ≃ V}

theorem Anchored.odd_two (j : Anchored A B σ) (lo : 2 ≤ k)
    (n : Fintype.card V = 2*k+3) (h : Thin A.g k A.out)
    (low : ∀ x, 2 ≤ (B.g.neighborSet x).ncard)
    (m : Narrow A.g A.a A.b {v,y}) (vy : v ≠ y)
    (bv : A.g.Adj A.b v) (ay : A.g.Adj A.a y) (high : NearHigh A.g) :
    Nonempty (A.g ≃g B.g) := by
  by_contra no
  have hf : Thin A.flip.g k A.flip.out := by rw [flip_out]; exact h
  have mf : Narrow A.flip.g A.flip.a A.flip.b {y,v} := by rw [Set.pair_comm]; exact m.flip
  obtain ⟨d,P,Q,e,s⟩ := j.skid lo n h low m vy bv ay no
  obtain ⟨c,R,T,f,t⟩ := j.flip.skid lo n hf low mf vy.symm ay bv no
  have hr : R ∈ pieces A.g A.out := by have := t.piece; rw [flip_out] at this; exact this
  have rp := (s.unique n m vy hr t.full).resolve_right (by
    intro i
    have r : y ∈ R := i.symm ▸ (show y ∈ ({v,y} : Set V) from Or.inr rfl)
    exact Set.disjoint_left.mp t.sep r (Or.inl rfl))
  subst R
  have p := s.tip.single_rest t.tip s.piece j.links.ca (by rw [s.full]; exact lo)
  have q := t.tip.single_rest (A := A.flip) (c := d) s.tip t.piece j.links.ca
    (by rw [s.full]; exact lo)
  have a := s.no_edge j (m.closed.1 (Or.inl rfl)) p.2
  have b : ¬ A.flip.g.Adj A.flip.a A.flip.b := fun g => a g.symm
  have i : A.Tidy k False := ⟨s.slim n m vy (fun g => g.elim),t.slim n mf vy.symm (fun g => g.elim)⟩
  have z := j.tidy i
  have la := s.more m ay t.tip a z
  have lb := t.more mf bv s.tip b z.flip
  have ea := j.links.degree (by omega) A.a
  have eb := j.links.degree (by omega) A.b
  rw [j.left] at ea
  rw [j.right] at eb
  have u := j.links.tri (Thin.three (A := A) h j.links.ab (by omega))
  have l := live_of_bicon B j.links.cb j.links.cd
  have lf : B.flip.Live B.flip.out := by rw [flip_out]; exact l.rev
  have ra := ea ▸ la
  have rb : (B.g.neighborSet B.b).ncard ≤ 3 := by rw [← eb]; exact lb
  have good : A.Tidy k True :=
    ⟨s.slim n m vy (fun _ => s.limit u l p.1 ra rb),
      t.slim n mf vy.symm (fun _ => t.limit u.rev lf q.1 rb ra)⟩
  exact s.absurd m p.2 a good (j.tidy good) high

end OMA.Poles

namespace OMA.Poles
open Classical

variable {V : Type} {G H : SimpleGraph V} {x y a b c d z u v : V}
  {U W X Y S : Set V} {e f : V ≃ V}

private structure Joint (G : SimpleGraph V) (b : V) (U W : Set V) : Prop where
  fst : b ∈ U
  snd : b ∈ W
  gap : ∀ x ∈ U, x ≠ b → ∀ y ∈ W, y ≠ b → x ≠ y ∧ ¬ G.Adj x y

lemma Joint.rev (h : Joint G b U W) : Joint G b W U :=
  ⟨h.snd,h.fst,fun _ i n _ j m => ⟨(h.gap _ j m _ i n).1.symm,
    fun g => (h.gap _ j m _ i n).2 g.symm⟩⟩

lemma Joint.cross (h : Joint G b U W) (i : x ∈ U) (j : x ∈ W) : x = b := by
  by_contra n
  exact (h.gap _ i n _ j n).1 rfl

lemma Joint.no_pass (h : Joint G b U W) (s : S ⊆ U ∪ W)
    (l : (G.induce (S \ {b})).Connected) (p : x ∈ U) (q : x ∈ S) (n : x ≠ b) : S ⊆ U := by
  intro y hy
  by_contra k
  have ny : y ≠ b := fun g => k (g.symm ▸ h.fst)
  obtain ⟨v,hv,t,w,hw,m,g⟩ := part_cross_both l (x := x) (y := y) ⟨q,n⟩ ⟨hy,ny⟩ p k
  exact (h.gap _ hv t.2 _ ((s hw.1).resolve_left m) hw.2).2 g

lemma Joint.image (h : Joint G b U W) (i : OnSet G H e (U ∪ W)) :
    Joint H (e b) (e '' U) (e '' W) := by
  refine ⟨Set.mem_image_of_mem _ h.fst,Set.mem_image_of_mem _ h.snd,?_⟩
  rintro _ ⟨x,hx,rfl⟩ nx _ ⟨y,hy,rfl⟩ ny
  have m := h.gap x hx (mt (congrArg e) nx) y hy (mt (congrArg e) ny)
  exact ⟨e.injective.ne m.1,fun g => m.2 ((i x (Or.inl hx) y (Or.inr hy)).mp g)⟩

lemma Joint.glue [Finite V] (h : Joint G b U W)
    (j : Joint H (e b) (e '' U) (f '' W)) (k : f b = e b)
    (i : OnSet G H e U) (m : OnSet G H f W) :
    ∃ g : V ≃ V, Set.EqOn g e U ∧ Set.EqOn g f W ∧ OnSet G H g (U ∪ W) := by
  let p := U.piecewise e f
  have l {x} (hx : x ∈ U) : p x = e x := if_pos hx
  have r {x} (hx : x ∈ W) : p x = f x := by
    by_cases t : x ∈ U
    · rw [l t,h.cross t hx,k]
    exact if_neg t
  have cross {x y} (hx : x ∈ U) (hy : y ∈ W) :
      (p x = p y → x = y) ∧ (H.Adj (p x) (p y) ↔ G.Adj x y) := by
    by_cases xb : x = b
    · subst x
      rw [r h.snd,r hy]
      exact ⟨fun z => f.injective z,m _ h.snd _ hy⟩
    by_cases yb : y = b
    · subst y
      rw [l hx,l h.fst]
      exact ⟨fun z => e.injective z,i _ hx _ h.fst⟩
    have w := j.gap _ (Set.mem_image_of_mem e hx) (e.injective.ne xb) _
      (Set.mem_image_of_mem f hy) (by rw [← k]; exact f.injective.ne yb)
    rw [l hx,r hy]
    exact ⟨fun t => (w.1 t).elim,iff_of_false w.2 (h.gap _ hx xb _ hy yb).2⟩
  have inj : Set.InjOn p (U ∪ W) := by
    rintro x (a|a) y (b|b) z
    · rw [l a,l b] at z; exact e.injective z
    · exact (cross a b).1 z
    · exact ((cross b a).1 z.symm).symm
    rw [r a,r b] at z; exact f.injective z
  obtain ⟨g,t⟩ := Equiv.Perm.exists_extending_pair (fun x : ↥(U ∪ W) => (x : V))
    (fun x => p x) Subtype.val_injective (fun a b m => Subtype.ext (inj a.2 b.2 m))
  have eq {x} (hx : x ∈ U ∪ W) : g x = p x := t ⟨x,hx⟩
  refine ⟨g,fun _ h => (eq (Or.inl h)).trans (l h),fun _ h => (eq (Or.inr h)).trans (r h),?_⟩
  intro x hx y hy
  rw [eq hx,eq hy]
  rcases hx with a|a <;> rcases hy with b|b
  · rw [l a,l b]; exact i _ a _ b
  · exact (cross a b).2
  · rw [G.adj_comm,H.adj_comm]; exact (cross b a).2
  rw [r a,r b]; exact m _ a _ b

private def tag (G : SimpleGraph V) (a b : V) (U : Set V) := (Tile.mk G a b U).color

lemma tag_eq (s : a ∈ U) (t : b ∈ U) : tag G a b U = tag H c d W ↔
    ∃ e : V ≃ V, e a = c ∧ e b = d ∧ e '' U = W ∧ OnSet G H e U := by
  simp only [tag,Tile.color_eq,Tile.Matches,Tile.all,
    Set.union_eq_self_of_subset_left (Set.insert_subset s (Set.singleton_subset_iff.mpr t))]

lemma tag_rev (G : SimpleGraph V) (a b : V) (U : Set V) : (tag G a b U).flip = tag G b a U := rfl

lemma tags_join [Finite V] {u v w : V}
    (p : a ∈ U) (q : c ∈ W) (h : Joint G b U W) (j : Joint H v X Y)
    (l : tag G a b U = tag H u v X) (r : tag G b c W = tag H v w Y) :
    tag G a c (U ∪ W) = tag H u w (X ∪ Y) := by
  obtain ⟨e,ea,eb,rfl,i⟩ := (tag_eq p h.fst).mp l
  obtain ⟨f,fb,fc,rfl,m⟩ := (tag_eq h.snd q).mp r
  subst v
  obtain ⟨g,k,n,t⟩ := h.glue j fb i m
  refine (tag_eq (U := U ∪ W) (Or.inl p) (Or.inr q)).mpr ⟨g,(k p).trans ea,(n q).trans fc,?_,t⟩
  rw [Set.image_union,Set.image_congr k,Set.image_congr n]

end OMA.Poles

namespace OMA.Poles
variable {V : Type} {G H : SimpleGraph V} {x y a b c d z u v : V}
  {U W X Y S : Set V} {e f : V ≃ V} {L M : List (Color V)}

private inductive Chain (G : SimpleGraph V) : V → V → Set V → List (Color V) → Prop where
  | nil (a : V) : Chain G a a {a} []
  | cons {a b c : V} {U W : Set V} {L : List (Color V)}
      (i : a ∈ U) (n : a ≠ b) (s : Solid G U) (j : Joint G b U W)
      (t : Chain G b c W L) : Chain G a c (U ∪ W) (tag G a b U :: L)

private def mirror (L : List (Color V)) := L.reverse.map Color.flip

lemma mirror_append (L M : List (Color V)) : mirror (L ++ M) = mirror M ++ mirror L := by
  simp [mirror]

lemma mirror_mirror (L : List (Color V)) : mirror (mirror L) = L := by
  simp [mirror,List.map_reverse,List.map_map,Function.comp_def,Color.flip_flip]

private noncomputable def spanLen (L : List (Color V)) : ℕ := (L.map (fun c => c.size - 1)).sum

lemma span_append (L M : List (Color V)) : spanLen (L ++ M) = spanLen L + spanLen M := by
  simp [spanLen]

lemma span_mirror (L : List (Color V)) : spanLen (mirror L) = spanLen L := by
  simp [spanLen,mirror,List.map_map,Function.comp_def,Color.size_flip]

namespace Chain

lemma first (h : Chain G a b U L) : a ∈ U := by
  induction h with
  | nil => exact rfl
  | cons i _ _ _ _ _ => exact Or.inl i

lemma last (h : Chain G a b U L) : b ∈ U := by
  induction h with
  | nil => exact rfl
  | cons _ _ _ _ _ ih => exact Or.inr ih

lemma conn (h : Chain G a b U L) : (G.induce U).Connected := by
  induction h with
  | nil => exact conn_single _ _
  | cons _ _ s j _ ih =>
    exact SimpleGraph.induce_union_connected s.1.preconnected ih.preconnected ⟨_,j.fst,j.snd⟩

lemma single (i : a ∈ U) (k : b ∈ U) (n : a ≠ b) (s : Solid G U) :
    Chain G a b U [tag G a b U] := by
  have j : Joint G b U {b} := ⟨k,rfl,fun _ _ _ _ h m => (m h).elim⟩
  simpa only [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr k)] using
    cons i n s j (nil b)

lemma append (h : Chain G a b U L) (q : Chain G b c W M) (k : Joint G b U W) :
    Chain G a c (U ∪ W) (L ++ M) := by
  induction h with
  | nil => simpa [Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr q.first)] using q
  | @cons a b d X Y l i n s j t ih =>
    have r : Joint G d Y W :=
      ⟨t.last,k.snd,fun x hx => k.gap x (Or.inr hx)⟩
    have v : Joint G b X (Y ∪ W) := by
      refine ⟨j.fst,Or.inl j.snd,?_⟩
      rintro x hx nx y (hy|hy) ny
      · exact j.gap _ hx nx _ hy ny
      have xd : x ≠ d := fun f => nx (j.cross hx (f.symm ▸ t.last))
      by_cases yd : y = d
      · exact j.gap x hx nx y (yd.symm ▸ t.last) ny
      exact k.gap x (Or.inl hx) xd y hy yd
    rw [Set.union_assoc,List.cons_append]
    exact cons i n s v (ih q r)

lemma reverse (h : Chain G a b U L) : Chain G b a U (mirror L) := by
  induction h with
  | nil => exact nil _
  | @cons a b d X Y l i n s j t ih =>
    have v := ih.append (single j.fst i n.symm s) j.rev
    rw [Set.union_comm] at v
    simpa only [mirror,List.reverse_cons,List.map_append,List.map_singleton,tag_rev] using v

lemma image (h : Chain G a b U L) (m : OnSet G H e U) :
    Chain H (e a) (e b) (e '' U) L := by
  induction h with
  | nil => rw [Set.image_singleton]; exact nil _
  | @cons a b d X Y l i n s j t ih =>
    have x := m.mono Set.subset_union_left
    rw [Set.image_union, (tag_eq i j.fst).mpr ⟨e,rfl,rfl,rfl,x⟩]
    exact cons (Set.mem_image_of_mem _ i) (e.injective.ne n)
      (s.image x) (j.image m) (ih (m.mono Set.subset_union_right))

lemma span [Finite V] (h : Chain G a b U L) : spanLen L + 1 = U.ncard := by
  induction h with
  | nil => simp [spanLen]
  | @cons a b d X Y l i n s j t ih =>
    have e : X ∩ Y = {b} :=
      Set.Subset.antisymm (fun _ k => j.cross k.1 k.2) (Set.singleton_subset_iff.mpr ⟨j.fst,j.snd⟩)
    have m := Set.ncard_union_add_ncard_inter X Y
    rw [e,Set.ncard_singleton] at m
    have q : 0 < X.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨a,i⟩
    change X.ncard - 1 + spanLen l + 1 = _
    omega

lemma unique (h : Chain G a b U L) (m : Chain G a b U M) : L = M := by
  induction h generalizing M with
  | nil a =>
    generalize hu : ({a} : Set V) = U' at m
    cases m with
    | nil => rfl
    | cons i n _ j =>
      have g := hu.symm.subset (Or.inl j.fst)
      exact (n (Eq.symm g)).elim
  | @cons a b d X Y l i n s j t ih =>
    generalize hu : X ∪ Y = U' at m
    cases m with
    | nil => exact (n (Eq.symm (hu.subset (Or.inl j.fst)))).elim
    | @cons _ c _ R T r p q w f g =>
      have eq : X = R := Set.Subset.antisymm
        (f.no_pass (Set.subset_union_left.trans hu.subset) (s.2 _) p i q)
        (j.no_pass (Set.subset_union_left.trans hu.symm.subset) (w.2 _) i p n)
      subst R
      have bc : b = c := by
        by_contra ne
        by_cases e : d = b
        · exact ne (f.cross j.fst (e ▸ g.last))
        have w : d ∉ X := fun h => e (j.cross h t.last)
        have l : Y ⊆ X := by
          have m : c ∉ Y := fun o => ne (j.cross f.fst o).symm
          apply f.no_pass (Set.subset_union_right.trans hu.subset) _ j.fst j.snd ne
          rw [Set.sdiff_singleton_eq_self m]
          exact t.conn
        exact w (l t.last)
      subst c
      have eq : Y = T := by
        apply Set.Subset.antisymm
        · intro x hx
          rcases hu.subset (Or.inr hx) with u | u
          · exact (j.cross u hx).symm ▸ f.snd
          exact u
        · intro x hx
          rcases hu.symm.subset (Or.inr hx) with u | u
          · exact (f.cross u hx).symm ▸ j.snd
          exact u
      subst T
      rw [ih g]

end Chain
end OMA.Poles

namespace OMA.Poles

variable {V : Type} [Finite V] {G H : SimpleGraph V} {x y a b c d z u v : V}
  {U W X Y S : Set V} {e f : V ≃ V} {L M : List (Color V)}

lemma Chain.match_tag (h : Chain G a b U L) (m : Chain H x y S L) :
    tag G a b U = tag H x y S := by
  classical
  induction L generalizing a b U x y S with
  | nil =>
    cases h
    cases m
    apply (tag_eq (Set.mem_singleton _) (Set.mem_singleton _)).mpr
    refine ⟨Equiv.swap a x,Equiv.swap_apply_left _ _,Equiv.swap_apply_left _ _,by simp,?_⟩
    rintro _ rfl _ rfl
    simp
  | cons r l ih =>
    generalize e : r :: l = R at h
    generalize n : r :: l = T at m
    cases h with
    | nil => contradiction
    | cons i _ _ j t =>
      cases m with
      | nil => contradiction
      | cons u _ _ g v =>
        obtain ⟨a1,b1⟩ := List.cons.inj e
        obtain ⟨a2,b2⟩ := List.cons.inj n
        rw [← b1] at t
        rw [← b2] at v
        exact tags_join i t.last j g (a1.symm.trans a2) (ih t v)

omit [Finite V] in
lemma Chain.eq_of_tag (h : Chain G a b U L) (m : Chain H x y S M)
    (k : tag G a b U = tag H x y S) : L = M := by
  obtain ⟨e,rfl,rfl,rfl,t⟩ := (tag_eq h.first h.last).mp k
  exact (h.image t).unique m

private structure Strand (G : SimpleGraph V) (a b : V) (U : Set V) : Prop where
  left : a ∈ U
  right : b ∈ U
  ne : a ≠ b
  conn : (G.induce U).Connected
  wall : ∀ x ∈ U, x ∈ Away a b → ∀ y, G.Adj x y → y ∈ U

omit [Finite V] in
lemma Strand.rev (h : Strand G a b U) : Strand G b a U :=
  ⟨h.right,h.left,h.ne.symm,h.conn,fun x i j => h.wall x i ⟨j.2,j.1⟩⟩

omit [Finite V] in
lemma Strand.step (h : Strand G a b U) (g : Bicon G) (i : x ∈ U \ {z}) :
    x ∈ part G (U \ {z}) a ∨ x ∈ part G (U \ {z}) b := by
  by_contra! v
  have k {y} (m : y ∈ part G (U \ {z}) x) : y ∈ Away a b :=
    ⟨fun f => v.1 (part_rev (f ▸ m)),fun f => v.2 (part_rev (f ▸ m))⟩
  have ext {y} (p : y ∈ U) (q : y ≠ z) : y ∈ part G (U \ {z}) x := by
    by_contra w
    obtain ⟨r,j,o,t,m,e⟩ := part_exit (g z) (x := x) (y := y) i.2 q i w
    exact o ⟨h.wall t (part_sub m).1 (k m) _ e,j⟩
  by_cases r : a = z
  · exact v.2 (part_rev (ext h.right (r ▸ h.ne.symm)))
  exact v.1 (part_rev (ext h.left r))

lemma Strand.broken (h : Strand G a b U) (g : Bicon G) (n : ¬ Solid G U) :
    ∃ z ∈ U ∩ Away a b, b ∉ part G (U \ {z}) a := by
  by_contra! l
  apply n
  refine ⟨h.conn,fun z => ?_⟩
  by_cases wz : z ∈ U
  · by_cases za : z = a
    · subst z
      apply connected_of_part (show b ∈ U \ {a} from ⟨h.right,h.ne.symm⟩)
      intro x i
      exact (h.step g i).resolve_left (fun k => (part_sub (part_rev k)).2 rfl)
    apply connected_of_part (show a ∈ U \ {z} from ⟨h.left,Ne.symm za⟩)
    intro x i
    rcases h.step g i with p | p
    · exact p
    exact part_trans (l z ⟨wz,za,Ne.symm (part_sub (part_rev p)).2⟩) p
  rw [Set.sdiff_singleton_eq_self wz]
  exact h.conn

lemma Strand.left_half (h : Strand G a b U) (i : z ∈ U ∩ Away a b)
    (n : b ∉ part G (U \ {z}) a) : Strand G a z (insert z (part G (U \ {z}) a)) := by
  have aa : a ∈ U \ {z} := ⟨h.left,i.2.1.symm⟩
  refine ⟨Or.inr (self_part _ aa),Or.inl rfl,i.2.1.symm,?_,?_⟩
  · obtain ⟨w,j,e⟩ := part_contacts h.conn i.1 h.left i.2.1.symm
    have eq : insert z (part G (U \ {z}) a) = {z} ∪ part G (U \ {z}) a := by ext; simp
    rw [eq]
    exact Meet.join ⟨_,rfl,w,j,e⟩ (conn_single _ _) (part_conn _ aa)
  intro x hx v y e
  have r := hx.resolve_left v.2
  have u := h.wall x (part_sub r).1 ⟨v.1,fun t => n (t ▸ r)⟩ y e
  by_cases j : y = z
  · exact Or.inl j
  exact Or.inr (part_edge r ⟨u,j⟩ e)

lemma Strand.divide (h : Strand G a b U) (g : Bicon G) (i : z ∈ U ∩ Away a b)
    (n : b ∉ part G (U \ {z}) a) :
    ∃ X Y, Strand G a z X ∧ Strand G z b Y ∧ U = X ∪ Y ∧ Joint G z X Y := by
  refine ⟨_,_,h.left_half i n,(h.rev.left_half ⟨i.1,i.2.2,i.2.1⟩
    (fun k => n (part_rev k))).rev,?_,Or.inl rfl,Or.inl rfl,?_⟩
  · apply Set.Subset.antisymm
    · intro x hx
      by_cases e : x = z
      · exact Or.inl (Or.inl e)
      exact (h.step g ⟨hx,e⟩).imp Or.inr Or.inr
    exact Set.union_subset (Set.insert_subset i.1 (part_sub.trans Set.sdiff_subset))
      (Set.insert_subset i.1 (part_sub.trans Set.sdiff_subset))
  intro x hx nx y hy ny
  have t := hx.resolve_left nx
  have r := hy.resolve_left ny
  exact ⟨fun e => n (part_trans (e ▸ t) (part_rev r)),
    fun e => n (part_trans (part_edge t (part_sub r) e) (part_rev r))⟩

theorem Strand.chain (h : Strand G a b U) (g : Bicon G) :
    ∃ L, Chain G a b U L := by
  induction U using WellFounded.induction (measure (fun S : Set V => S.ncard)).wf generalizing a b with
  | h U ih =>
    by_cases n : Solid G U
    · exact ⟨_,Chain.single h.left h.right h.ne n⟩
    obtain ⟨z,i,n⟩ := h.broken g n
    obtain ⟨X,Y,u,v,rfl,j⟩ := h.divide g i n
    have x : X ⊂ X ∪ Y := ⟨Set.subset_union_left,
      fun w => v.ne (j.cross (w (Or.inr v.right)) v.right).symm⟩
    have y : Y ⊂ X ∪ Y := ⟨Set.subset_union_right,
      fun w => u.ne (j.cross u.left (w (Or.inl u.left)))⟩
    obtain ⟨L,l⟩ := ih X (Set.ncard_lt_ncard x) u
    obtain ⟨M,m⟩ := ih Y (Set.ncard_lt_ncard y) v
    exact ⟨_,l.append m j⟩

end OMA.Poles

namespace OMA.Poles

variable {V : Type} {A B C D U W X Y : List (Color V)}

lemma commute_unique (n : A ≠ []) (p : A ++ B = B ++ C) (q : A ++ D = D ++ C)
    (l : B.length = D.length) : B = D := by
  have pos := List.length_pos_iff.mpr n
  have f (k : ℕ) (h : k ≤ B.length) : B.take k = D.take k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases i : k = 0
      · simp [i]
      rw [← List.take_append_of_le_length (l₂ := C) h,
        ← List.take_append_of_le_length (l₂ := C) (show k ≤ D.length by omega),← p,← q,
        List.take_append,List.take_append,ih (k-A.length) (by omega) (by omega)]
  simpa [List.take_of_length_le l.ge] using f _ le_rfl

private def SimilarWord (A B : List (Color V)) : Prop := A = B ∨ A = mirror B

lemma SimilarWord.symm (h : SimilarWord A B) : SimilarWord B A := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  exact Or.inr (mirror_mirror _).symm

lemma SimilarWord.rev (h : SimilarWord A B) : SimilarWord (mirror A) B := by
  rcases h with rfl|rfl
  · exact Or.inr rfl
  exact Or.inl (mirror_mirror _)

lemma SimilarWord.trans (h : SimilarWord A B) (g : SimilarWord B C) : SimilarWord A C := by
  rcases h with rfl | rfl
  · exact g
  exact g.rev

lemma turn_word (n : A ≠ []) (p : A ++ B = B ++ C) (q : C ++ D = mirror (D ++ A)) :
    A ++ B = mirror (B ++ C) := by
  rw [mirror_append] at q
  have f := congrArg List.length p
  simp only [List.length_append] at f
  have l : C.length = (mirror A).length := by simp [mirror]; omega
  obtain ⟨r,_⟩ := List.append_inj q l
  subst C
  have g := congrArg mirror p
  rw [mirror_append,mirror_append,mirror_mirror] at g
  have k := commute_unique n p g.symm (by simp [mirror])
  rw [mirror_append,mirror_mirror,← k]

private def SameOrder (U W X Y : List (Color V)) : Prop :=
  (U = X ∧ W = Y) ∨ (U = mirror X ∧ W = mirror Y)

lemma SameOrder.symm (h : SameOrder U W X Y) : SameOrder X Y U W := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  exact Or.inr ⟨(mirror_mirror _).symm,(mirror_mirror _).symm⟩

lemma quarters (n : A ≠ []) (k : C ≠ [])
    (f : SimilarWord (A ++ B) (B ++ C)) (g : SimilarWord (C ++ D) (D ++ A)) :
    SameOrder (A ++ B) (C ++ D) (B ++ C) (D ++ A) := by
  rcases f with i|i <;> rcases g with j|j
  · exact Or.inl ⟨i,j⟩
  · exact Or.inr ⟨turn_word n i j,j⟩
  · exact Or.inr ⟨i,turn_word k j i⟩
  exact Or.inr ⟨i,j⟩

lemma four_segments (a : A ≠ []) (b : B ≠ []) (c : C ≠ []) (d : D ≠ [])
    (m : (SimilarWord (A ++ B) (B ++ C) ∧ SimilarWord (C ++ D) (D ++ A)) ∨
      (SimilarWord (A ++ B) (D ++ A) ∧ SimilarWord (C ++ D) (B ++ C))) :
    SameOrder (A ++ B) (C ++ D) (B ++ C) (D ++ A) ∨
    SameOrder (A ++ B) (C ++ D) (D ++ A) (B ++ C) :=
  m.imp (fun h => quarters a c h.1 h.2) (fun h => (quarters d b h.1.symm h.2.symm).symm)

end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v x y w : V} {P Q R S T U W X Y : Set V} {e σ : V ≃ V}

omit [Fintype V] in
lemma Frame.singleton (l : A.Live A.out) (h : v ∈ A.out) (n : ∀ z ∈ A.out, ¬ A.g.Adj v z) :
    Narrow A.g A.a A.b {v} := by
  have p : ({v} : Set V) ∈ pieces A.g A.out :=
    ⟨⟨Set.singleton_subset_iff.mpr h,by rintro _ rfl z i f; exact (n z i f).elim⟩,conn_single _ _⟩
  have r := l _ h
  rw [← piece_eq p (Set.mem_singleton _)] at r
  refine ⟨p.1,p.2,r.1,r.2,?_⟩
  rintro T i _ ⟨x,hx,_⟩ _
  exact Set.singleton_subset_iff.mpr ((show x = v from i hx) ▸ hx)

omit [Fintype V] in
lemma Narrow.solo (m : Narrow G a b {v}) : G.Adj a v ∧ G.Adj b v := by
  obtain ⟨_,rfl,h⟩ := m.left
  obtain ⟨_,rfl,t⟩ := m.right
  exact ⟨h,t⟩

omit [Fintype V] in
lemma Narrow.rest (m : Narrow G a b {v}) (p : P ∈ pieces G (Poles.rest a b v)) :
    P ∈ pieces G (Away a b) := by
  refine ⟨⟨p.1.1.trans Set.sdiff_subset,?_⟩,p.2⟩
  intro x i y j g
  exact p.1.2 _ i _ ⟨j,fun u => (p.1.1 i).2 (m.closed.2 _ u _ (p.1.1 i).1 g.symm)⟩ g

private structure Frame.Twins (A : Frame V) (v : V) (P Q : Set V) : Prop where
  one : Narrow A.g A.a A.b {v}
  ne : ¬ A.g.Adj A.a A.b
  p : P ∈ pieces A.g A.out
  q : Q ∈ pieces A.g A.out
  sep : Disjoint P Q
  all : A.out \ {v} = P ∪ Q

omit [Fintype V] in
lemma Frame.Twins.swap (h : A.Twins v P Q) : A.Twins v Q P :=
  ⟨h.one,h.ne,h.q,h.p,h.sep.symm,h.all.trans (Set.union_comm _ _)⟩

omit [Fintype V] in
lemma Frame.Twins.flip (h : A.Twins v P Q) : A.flip.Twins v P Q :=
  ⟨h.one.flip,fun t => h.ne t.symm,by rw [flip_out]; exact h.p,
    by rw [flip_out]; exact h.q,h.sep,by rw [flip_out]; exact h.all⟩

omit [Fintype V] in
lemma Frame.Twins.nv (h : A.Twins v P Q) : v ∉ P :=
  fun i => (h.all.symm.subset (Or.inl i)).2 rfl

lemma Frame.Twins.sizes (h : A.Twins v P Q) (ab : A.a ≠ A.b)
    (n : Fintype.card V = 2*k+3) (t : Thin A.g k A.out) : P.ncard = k ∧ Q.ncard = k := by
  have w : A.out.ncard + 2 = Fintype.card V := away_count ab
  have m := Set.ncard_sdiff_singleton_add_one
    (show v ∈ A.out from h.one.closed.1 rfl) (Set.toFinite _)
  rw [h.all,Set.ncard_union_eq h.sep] at m
  have := t _ h.p.1.1 h.p.2
  have := t _ h.q.1.1 h.q.2
  omega

omit [Fintype V] in
lemma Frame.Twins.which (h : A.Twins v P Q) (r : R ∈ pieces A.g A.out)
    (f : 2 ≤ R.ncard) : R = P ∨ R = Q := by
  have z : ¬ R ⊆ {v} := by
    intro k
    have n := Set.ncard_le_ncard k
    rw [Set.ncard_singleton] at n
    omega
  obtain ⟨x,i,u⟩ := Set.not_subset.mp z
  exact (h.all.subset ⟨r.1.1 i,u⟩).imp (piece_same r h.p i) (piece_same r h.q i)

lemma Frame.Twins.from_cross (j : Anchored A B σ) (t : A.Tri)
    (lo : 2 ≤ k) (n : 2*k + 2 ≤ Fintype.card V) (h : Thin A.g k A.out)
    (hv : v ∈ A.out) (m : Card A.g B.g v (σ v) e)
    (hc : e.symm B.a ∈ A.out) (hd : e.symm B.b ∈ A.out) :
    B.Twins (σ v) (part B.g B.out (e A.a)) (part B.g B.out (e A.b)) := by
  have l := live_of_bicon B j.links.cb j.links.cd
  have f := singleton l (j.outside hv) (discard_pair j t lo n h hv m hc hd)
  let c := e.symm B.a
  let d := e.symm B.b
  let W := rest c d v
  have i : OnSet A.g B.g e W := m.edges.mono (fun _ k => k.2)
  have r : e '' W = B.out \ {σ v} := by
    unfold W c d
    rw [rest_image,e.apply_symm_apply,e.apply_symm_apply,m.at_v]; rfl
  have p : A.a ∈ W := ⟨⟨hc.1.symm,hd.1.symm⟩,hv.1.symm⟩
  have q : A.b ∈ W := ⟨⟨hc.2.symm,hd.2.symm⟩,hv.2.symm⟩
  have u := m.thin (A := A) (B := B) rfl rfl (j.links.thin h)
  have g := cover_rest j.links.ca j.links.ab t lo n h hv hc hd u
  have b := no_pass j.links.ca lo n h hv hc hd u
  have im {z} (k : z ∈ W) : e '' part A.g W z = part B.g B.out (e z) := by
    have w := part_image i z
    rw [r] at w
    have w' := r.subset (Set.mem_image_of_mem e k)
    exact w.trans (piece_eq (f.rest (part_piece _ w')) (self_part _ w'))
  have y : W = part A.g W A.a ∪ part A.g W A.b :=
    Set.Subset.antisymm g (Set.union_subset part_sub part_sub)
  refine ⟨f,fun z => b (part_edge (self_part _ p) q (j.sameEdge.mp z)),
    part_piece _ (r.subset (Set.mem_image_of_mem _ p)).1,
    part_piece _ (r.subset (Set.mem_image_of_mem _ q)).1,?_,?_⟩
  · rw [← im p,← im q]
    exact (Set.disjoint_image_iff e.injective).mpr (parts_disjoint b)
  rw [← im p,← im q,← Set.image_union,← y,r]

end OMA.Poles

namespace OMA.Poles.Frame
open Classical

variable {V : Type} [Fintype V] {A B : Frame V} {k : ℕ}
  {a b c d v x y w : V} {P Q R S T U W X Y : Set V} {e σ : V ≃ V}
  {L M N O : List (Color V)}

private def slab (A : Frame V) (P : Set V) := {A.a,A.b} ∪ P

private def Read (A : Frame V) (P : Set V) (L : List (Color V)) := Chain A.g A.a A.b (A.slab P) L

omit [Fintype V] in
lemma slab_rev (A : Frame V) (P : Set V) : A.flip.slab P = A.slab P := by
  change ({A.b,A.a} : Set V) ∪ P = {A.a,A.b} ∪ P
  rw [Set.pair_comm]

omit [Fintype V] in
lemma Read.rev (h : A.Read P L) : A.flip.Read P (mirror L) := by
  rw [Read,slab_rev]
  exact Chain.reverse h

omit [Fintype V] in
lemma Read.flip (h : A.flip.Read P L) : A.Read P (mirror L) := h.rev

omit [Fintype V] in
lemma Read.matches (h : A.Read P L) (g : B.Read Q M) (m : (A.stamp P).Matches (B.stamp Q) e) :
    L = M := by
  apply Chain.eq_of_tag h g
  apply (tag_eq (Chain.first h) (Chain.last h)).mpr
  exact ⟨e,m.1,m.2.1,m.full,m.2.2.2⟩

lemma Read.copy (h : A.Read P L) (g : B.Read Q L) (p : P ⊆ A.out) (q : Q ⊆ B.out) :
    A.Copy P B Q := by
  obtain ⟨e,a,b,eq,t⟩ := (tag_eq (Chain.first h) (Chain.last h)).mp (Chain.match_tag h g)
  have eq' : e '' P = Q := by
    have f {C : Frame V} {S} (i : S ⊆ C.out) : C.slab S ∩ C.out = S :=
      Set.Subset.antisymm (fun _ j => j.1.resolve_left (fun w => w.elim j.2.1 j.2.2))
        (fun _ j => ⟨Or.inr j,i j⟩)
    rw [← f p,Set.image_inter e.injective,eq,mapped_out (A := A) (B := B) (Or.inl ⟨a,b⟩),f q]
  exact ⟨e,eq',stamp_fits (A := A) (B := B) (Q := Q) ⟨a,b,eq',t⟩⟩

lemma piece_split (A : Frame V) (s : S ∈ pieces A.g U) (P : Test V) :
    A.total U P = A.total S P + A.total (U \ S) P := by
  unfold total
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T _
  by_cases hc : (A.g.induce T).Connected
  · by_cases ht : T ⊆ U
    · obtain ⟨x,hx⟩ := conn_nonempty hc
      by_cases m : x ∈ S
      · have i := (component_in hc ht hx).trans (s.1.step m)
        have d : ¬ T ⊆ U \ S := fun k => (k hx).2 m
        simp [occ,ht,i,d]
      have i : T ⊆ U \ S := fun y j => ⟨ht j,fun w => m (s.1.step w (component_in hc ht j hx))⟩
      have d : ¬ T ⊆ S := fun k => m (k hx)
      simp [occ,ht,i,d]
    · have u : ¬ T ⊆ S := fun h => ht (h.trans s.1.1)
      have v : ¬ T ⊆ U \ S := fun h => ht (h.trans Set.sdiff_subset)
      simp [occ,ht,u,v]
  simp [occ,hc]

lemma Twins.split (h : A.Twins v P Q) (t : Test V) :
    A.total A.out t = A.total {v} t + (A.total P t + A.total Q t) := by
  have p : P ∈ pieces A.g (A.out \ {v}) :=
    ⟨⟨Set.subset_sdiff_singleton h.p.1.1 h.nv,fun x i y j => h.p.1.2 _ i _ j.1⟩,h.p.2⟩
  have r : (A.out \ {v}) \ P = Q := by
    rw [h.all]
    exact Set.Subset.antisymm (fun _ j => j.1.resolve_left j.2)
      (fun _ j => ⟨Or.inr j,Set.disjoint_left.mp h.sep.symm j⟩)
  rw [piece_split A (U := A.out) (S := {v}) ⟨h.one.closed,h.one.conn⟩,piece_split A p,r]

lemma Twins.iso (h : A.Twins v P Q) (g : B.Twins w X Y) (a : A.a ≠ A.b) (b : B.a ≠ B.b)
    (i : A.Read P L) (j : A.flip.Read Q M) (t : B.Read X L) (s : B.flip.Read Y M) :
    Nonempty (A.g ≃g B.g) := by
  have m : A.Read Q (mirror M) := j.flip
  have r := i.copy t h.p.1.1 g.p.1.1
  have u := m.copy s.flip h.q.1.1 g.q.1.1
  have n : A.Copy {v} B {w} := by
    refine ⟨Equiv.swap v w,by simp,?_,?_,?_⟩
    · rintro _ rfl _ rfl; simp
    · rintro _ rfl; rw [Equiv.swap_apply_left]; exact iff_of_true g.one.solo.1 h.one.solo.1
    rintro _ rfl; rw [Equiv.swap_apply_left]; exact iff_of_true g.one.solo.2 h.one.solo.2
  apply iso_of_totals a b (iff_of_false g.ne h.ne)
  intro z
  rw [h.split,g.split,n.total_eq,r.total_eq,u.total_eq]

lemma Twins.order (h : A.Twins v P Q) (g : B.Twins w X Y) (a : A.a ≠ A.b) (b : B.a ≠ B.b)
    (i : A.Read P L) (j : A.flip.Read Q M) (t : B.Read X N) (s : B.flip.Read Y O)
    (u : SameOrder L M N O) : Nonempty (A.g ≃g B.g) := by
  rcases u with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h.iso g a b i j t s
  exact h.iso (B := B.flip) g.flip a b.symm i j t.rev s.rev

end OMA.Poles.Frame

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {k : ℕ} {v w : V}
  {P Q R S T U W X Y : Set V} {e σ : V ≃ V} {L M N O : List (Color V)}

private structure Frame.Unsolved (A B : Frame V) (σ : V ≃ V) (k : ℕ) : Prop where
  j : Anchored A B σ
  lo : 2 ≤ k
  n : Fintype.card V = 2*k+3
  thin : Thin A.g k A.out
  la : ∀ x, 2 ≤ (A.g.neighborSet x).ncard
  lb : ∀ x, 2 ≤ (B.g.neighborSet x).ncard
  ha : NearHigh A.g
  hb : NearHigh B.g
  no : ¬ Nonempty (A.g ≃g B.g)

namespace Frame.Unsolved

lemma symm (u : A.Unsolved B σ k) : B.Unsolved A σ.symm k :=
  ⟨u.j.symm,u.lo,u.n,u.j.links.thin u.thin,u.lb,u.la,u.hb,u.ha,fun g => u.no ⟨g.some.symm⟩⟩

lemma flip (u : A.Unsolved B σ k) : A.flip.Unsolved B.flip σ k :=
  ⟨u.j.flip,u.lo,u.n,by rw [flip_out]; exact u.thin,u.la,u.lb,u.ha,u.hb,u.no⟩

lemma tri (u : A.Unsolved B σ k) : A.Tri := Thin.three u.thin u.j.links.ab u.n.ge

lemma alone (u : A.Unsolved B σ k) (m : Narrow A.g A.a A.b R) : ∃ v, R = {v} := by
  obtain ⟨x,hx,f⟩ := m.left
  obtain ⟨y,hy,g⟩ := m.right
  have r := m.ends u.ha hx f hy g
  by_cases o : y = x
  · subst y; exact ⟨x,by rw [r]; simp⟩
  rw [r,Set.pair_comm] at m
  exact (u.no (u.j.odd_two u.lo u.n u.thin u.lb m o g f u.ha)).elim

lemma many (u : A.Unsolved B σ k) (p : P ∈ pieces A.g A.out) (n : 2 ≤ P.ncard) :
    ∃ z ∈ P, A.Good A.out z := by
  by_contra! q
  obtain ⟨v,rfl⟩ := u.alone (Frame.narrow (live_of_bicon _ u.j.links.ca u.j.links.ab) p q)
  rw [Set.ncard_singleton] at n
  omega

omit [Fintype V] in
lemma find (g : B.Twins w X Y)
    (i : A.Read P L) (f : B.Read X N) (r : B.flip.Read Y O)
    (m : (A.stamp P).Matches (B.stamp R) e)
    (c : R ∈ pieces B.g B.out) (s : 2 ≤ R.ncard) :
    SimilarWord L N ∨ SimilarWord L O := by
  rcases g.which c s with rfl | rfl
  · exact Or.inl (Or.inl (i.matches f m))
  exact Or.inr (Or.inr (i.matches r.flip m))

lemma hit (u : A.Unsolved B σ k) (h : A.Twins v P Q) (g : B.Twins w X Y)
    (i : A.Read P L) (f : B.Read X N) (r : B.flip.Read Y O) :
    SimilarWord L N ∨ SimilarWord L O := by
  obtain ⟨cp,cq⟩ := h.sizes u.j.links.ab u.n u.thin
  obtain ⟨z,hz,d⟩ := u.many h.q (cq.symm ▸ u.lo)
  obtain ⟨e,ev,m⟩ := u.j.links.cards z
  have card : Card A.g B.g z (σ z) e := ⟨ev,m⟩
  have t := u.j.links.align u.lo (r := 0) u.n.ge u.thin d.1 d.openCard (Or.inl (d.bypass u.tri)) m
  have np : z ∉ P := Set.disjoint_left.mp h.sep.symm hz
  have sub := (Set.image_mono (f := e) h.p.1.1).trans (mapped_out t).subset
  have conn := (m.mono (show P ⊆ {x | x ≠ z} from fun _ j o => np (o ▸ j))).iso.some.connected_iff.mp h.p.2
  have sz := (Set.ncard_image_of_injective P e.injective).trans cp
  have c := cap_piece u.symm.thin sub conn sz
  rcases t with ⟨a,b⟩ | ⟨a,b⟩
  · exact find g i f r (stamped (A := A) (B := B) card d.1 np a b rfl) c (sz.symm ▸ u.lo)
  have ii : (A.flip.stamp P).Matches (B.stamp (e '' P)) e :=
    stamped (A := A.flip) (B := B) card ⟨d.1.2,d.1.1⟩ np b a rfl
  have aux := find g i.rev f r ii c (sz.symm ▸ u.lo)
  simpa only [mirror_mirror] using aux.imp SimilarWord.rev SimilarWord.rev

lemma pair (u : A.Unsolved B σ k) (h : A.Twins v P Q) (g : B.Twins w X Y)
    (i : A.Read P L) (j : A.flip.Read Q M) (f : B.Read X N) (r : B.flip.Read Y O) :
    (SimilarWord L N ∧ SimilarWord M O) ∨ (SimilarWord L O ∧ SimilarWord M N) := by
  have a := u.hit h g i f r
  have b := u.hit h.swap g j.flip f r
  have c := u.symm.hit g h f i j
  have d := u.symm.hit g.swap h r.flip i j
  rw [show SimilarWord (mirror M) N ↔ SimilarWord M N from
    ⟨fun l => by simpa only [mirror_mirror] using l.rev,SimilarWord.rev⟩,
    show SimilarWord (mirror M) O ↔ SimilarWord M O from
      ⟨fun l => by simpa only [mirror_mirror] using l.rev,SimilarWord.rev⟩] at b
  have w := c.imp SimilarWord.symm SimilarWord.symm
  have z : SimilarWord L O ∨ SimilarWord M O := by
    simpa only [mirror_mirror] using d.imp (fun s => s.rev.symm) (fun s => s.rev.symm)
  tauto

end Frame.Unsolved
end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Finite V] {A B : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v x y w : V} {P Q R S T U W X Y D : Set V} {e σ : V ≃ V}

lemma Strand.section_left (s : Strand G a b U) (h : U = X ∪ Y)
    (j : Joint G c X Y) (i : a ∈ X) (m : b ∈ Y) (n : a ≠ c) :
    Strand G a c X := by
  subst U
  have wall (x) (u : x ∈ X) (v : x ≠ c) (y) (g : G.Adj x y) (f : y ∈ X ∪ Y) : y ∈ X := by
    rcases f with f|f
    · exact f
    by_cases w : y = c
    · exact w.symm ▸ j.fst
    exact ((j.gap _ u v _ f w).2 g).elim
  refine ⟨i,j.fst,n,connected_of_part j.fst ?_,?_⟩
  · intro x hx
    by_contra o
    obtain ⟨y,q,k,z,r,t⟩ := part_exit s.conn (x := x) (y := c) (Or.inl hx) (Or.inl j.fst)
      hx (fun w => o (part_rev w))
    exact k (wall _ (part_sub r) (fun e => o (part_rev (e ▸ r))) _ t q)
  intro x hx nx y g
  exact wall x hx nx.2 _ g (s.wall x (Or.inl hx)
    ⟨nx.1,fun r => nx.2 (j.cross hx (r.symm ▸ m))⟩ _ g)

private structure Slice (G : SimpleGraph V) (D : Set V) (a b : V) (U W : Set V) : Prop where
  ua : a ∈ U
  ub : b ∈ U
  wa : a ∈ W
  wb : b ∈ W
  cov : D = U ∪ W
  gap : ∀ x ∈ U, x ∈ Away a b → ∀ y ∈ W, y ∈ Away a b → x ≠ y ∧ ¬ G.Adj x y

omit [Finite V] in
lemma Slice.turn (h : Slice G D a b U W) : Slice G D b a W U :=
  ⟨h.wb,h.wa,h.ub,h.ua,h.cov.trans (Set.union_comm _ _),fun _ i n _ j m =>
    ⟨(h.gap _ j ⟨m.2,m.1⟩ _ i ⟨n.2,n.1⟩).1.symm,
      fun g => (h.gap _ j ⟨m.2,m.1⟩ _ i ⟨n.2,n.1⟩).2 g.symm⟩⟩

omit [Finite V] in
lemma Slice.image (s : Slice G D a b U W) (m : OnSet G H e D) :
    Slice H (e '' D) (e a) (e b) (e '' U) (e '' W) := by
  refine ⟨Set.mem_image_of_mem _ s.ua,Set.mem_image_of_mem _ s.ub,Set.mem_image_of_mem _ s.wa,
    Set.mem_image_of_mem _ s.wb,by rw [s.cov,Set.image_union],?_⟩
  rintro _ ⟨x,i,rfl⟩ n _ ⟨y,j,rfl⟩ k
  have h := s.gap _ i ⟨mt (congrArg e) n.1,mt (congrArg e) n.2⟩
    _ j ⟨mt (congrArg e) k.1,mt (congrArg e) k.2⟩
  exact ⟨e.injective.ne h.1,fun g => h.2 ((m _ (s.cov.symm.subset (Or.inl i)) _
    (s.cov.symm.subset (Or.inr j))).mp g)⟩

omit [Finite V] in
lemma Slice.cut (s : Slice G D a b U W) (t : Slice G D c d X Y)
    (i : a ∈ X) (_k : a ∈ Away c d) (j : b ∈ Y) (r : b ∈ Away c d) :
    X = X ∩ U ∪ X ∩ W ∧ Joint G a (X ∩ U) (X ∩ W) := by
  have u (x) (m : x ∈ X) : x ≠ b := fun g => (t.gap _ (g ▸ m) r _ j r).1 rfl
  refine ⟨?_,⟨i,s.ua⟩,⟨i,s.wa⟩,fun x h n y f p => s.gap _ h.2 ⟨n,u x h.1⟩ _ f.2 ⟨p,u y f.1⟩⟩
  rw [← Set.inter_union_distrib_left,← s.cov,t.cov,
    Set.inter_eq_self_of_subset_left Set.subset_union_left]

omit [Finite V] in
lemma Frame.Twins.slice (t : A.Twins v P Q) :
    Slice A.g {x | x ≠ v} A.a A.b (A.slab P) (A.slab Q) := by
  have h := t.one.closed.1 (Set.mem_singleton v)
  have u (S : Set V) (x : V) (i : x ∈ A.slab S) (n : x ∈ A.out) : x ∈ S :=
    i.resolve_left (fun g => g.elim n.1 n.2)
  refine ⟨Or.inl (Or.inl rfl),Or.inl (Or.inr rfl),Or.inl (Or.inl rfl),Or.inl (Or.inr rfl),?_,?_⟩
  · ext x
    constructor
    · intro i
      by_cases f : x = A.a
      · exact Or.inl (Or.inl (Or.inl f))
      by_cases g : x = A.b
      · exact Or.inl (Or.inl (Or.inr g))
      exact (t.all.subset ⟨⟨f,g⟩,i⟩).imp Or.inr Or.inr
    rintro (((f|f)|f)|((f|f)|f)) e
    · exact h.1 (e.symm.trans f)
    · exact h.2 (e.symm.trans f)
    · exact t.nv (e ▸ f)
    · exact h.1 (e.symm.trans f)
    · exact h.2 (e.symm.trans f)
    exact t.swap.nv (e ▸ f)
  intro x i n y j m
  exact ⟨fun e => Set.disjoint_left.mp t.sep (e ▸ u _ _ i n) (u _ _ j m),
    fun g => Set.disjoint_left.mp t.sep (t.p.1.2 _ (u _ _ i n) _ m g) (u _ _ j m)⟩

omit [Finite V] in
lemma Frame.Twins.strand (h : A.Twins v P Q) (l : A.Live A.out) (n : A.a ≠ A.b) :
    Strand A.g A.a A.b (A.slab P) := by
  obtain ⟨x,hx⟩ := conn_nonempty h.p.2
  have m := l x (h.p.1.1 hx)
  rw [← piece_eq h.p hx] at m
  refine ⟨Or.inl (Or.inl rfl),Or.inl (Or.inr rfl),n,?_,?_⟩
  · have g : Meet A.g {A.a} P := ⟨_,rfl,m.1⟩
    have b : Meet A.g {A.b} ({A.a} ∪ P) := ⟨_,rfl,Touch.mono m.2 Set.subset_union_right⟩
    rw [show A.slab P = {A.b} ∪ ({A.a} ∪ P) by ext; simp [slab]; tauto]
    exact b.join (conn_single _ _) (g.join (conn_single _ _) h.p.2)
  intro y i j z g
  have r := i.resolve_left (fun f => f.elim j.1 j.2)
  by_cases a : z = A.a
  · exact Or.inl (Or.inl a)
  by_cases b : z = A.b
  · exact Or.inl (Or.inr b)
  exact Or.inr (h.p.1.2 _ r _ ⟨a,b⟩ g)

end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Finite V] {A B : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v x y w : V} {P Q R S T U W X Y D : Set V} {e σ : V ≃ V}

omit [Finite V] in
lemma Chain.nonempty {L : List (Color V)} (h : Chain G a b U L) (n : a ≠ b) : L ≠ [] := by
  rintro rfl
  cases h
  exact n rfl

lemma Slice.chains (s : Slice G D a b U W) (t : Slice G D c d X Y)
    (i : a ∈ X) (k : a ∈ Away c d) (j : b ∈ Y) (r : b ∈ Away c d)
    (p : c ∈ U) (m : c ∈ Away a b) (q : d ∈ W) (n : d ∈ Away a b)
    (f : Strand G a b U) (g : Strand G b a W) (o : Bicon G) :
    ∃ L M N O, L ≠ [] ∧ M ≠ [] ∧ N ≠ [] ∧ O ≠ [] ∧
      Chain G a b U (L ++ M) ∧ Chain G b a W (N ++ O) ∧
      Chain G c d Y (M ++ N) ∧ Chain G d c X (O ++ L) := by
  obtain ⟨u,hu⟩ := t.cut s p m q n
  obtain ⟨w,hw⟩ := t.turn.cut s.turn q ⟨n.2,n.1⟩ p ⟨m.2,m.1⟩
  obtain ⟨x,hx⟩ := s.cut t i k j r
  obtain ⟨y,hy⟩ := s.turn.cut t.turn j ⟨r.2,r.1⟩ i ⟨k.2,k.1⟩
  obtain ⟨L,l⟩ := (f.section_left u hu ⟨s.ua,i⟩ ⟨s.ub,j⟩ k.1).chain o
  obtain ⟨M,h⟩ := (f.rev.section_left (u.trans (Set.union_comm _ _)) hu.rev
    ⟨s.ub,j⟩ ⟨s.ua,i⟩ r.1).rev.chain o
  obtain ⟨N,z⟩ := (g.section_left w hw ⟨s.wb,j⟩ ⟨s.wa,i⟩ r.2).chain o
  obtain ⟨O,b'⟩ := (g.rev.section_left (w.trans (Set.union_comm _ _)) hw.rev
    ⟨s.wa,i⟩ ⟨s.wb,j⟩ k.2).rev.chain o
  refine ⟨L,M,N,O,l.nonempty k.1,h.nonempty m.2,z.nonempty r.2,b'.nonempty n.1,?_,?_,?_,?_⟩
  · rw [u]; exact l.append h hu
  · rw [w]; exact z.append b' hw
  · rw [y,Set.union_comm,Set.inter_comm Y U,Set.inter_comm Y W]
    rw [Set.inter_comm Y U,Set.inter_comm Y W] at hy
    exact h.append z hy.rev
  rw [x,Set.union_comm,Set.inter_comm X U,Set.inter_comm X W]
  rw [Set.inter_comm X U,Set.inter_comm X W] at hx
  exact b'.append l hx.rev

omit [Finite V] in
lemma Card.remaining (m : Card G H v w e) : e '' {z | z ≠ v} = {z | z ≠ w} := by
  ext z
  obtain ⟨p,rfl⟩ := e.surjective z
  rw [← m.at_v]
  simp

end OMA.Poles

namespace OMA.Poles.Frame
variable {V : Type} [Fintype V] {A B : Frame V} {k : ℕ}
  {v : V} {P Q X Y : Set V} {e σ : V ≃ V}

lemma Unsolved.square (u : A.Unsolved B σ k) (h : A.Twins v P Q) (g : B.Twins (σ v) X Y)
    (e' : Card A.g B.g v (σ v) e) (a : e A.a ∈ X) (b : e A.b ∈ Y)
    (c : e.symm B.a ∈ P) (d : e.symm B.b ∈ Q) : False := by
  have l := live_of_bicon A u.j.links.ca u.j.links.ab
  have s := g.slice.image e'.inverse.edges
  rw [e'.inverse.remaining] at s
  obtain ⟨L,M,N,O,n,m,k,w,i,j,p,q⟩ := h.slice.chains s
    ⟨_,Or.inr a,e.symm_apply_apply _⟩
    ⟨fun f => (g.p.1.1 a).1 (e.eq_symm_apply.mp f),fun f => (g.p.1.1 a).2 (e.eq_symm_apply.mp f)⟩
    ⟨_,Or.inr b,e.symm_apply_apply _⟩
    ⟨fun f => (g.q.1.1 b).1 (e.eq_symm_apply.mp f),fun f => (g.q.1.1 b).2 (e.eq_symm_apply.mp f)⟩
    (Or.inr c) (h.p.1.1 c) (Or.inr d) (h.q.1.1 d) (h.strand l u.j.links.ab)
    (by rw [← slab_rev]; exact h.swap.flip.strand (by rw [flip_out]; exact l.rev) u.j.links.ab.symm)
    u.j.links.ca
  have ia : A.Read P (L ++ M) := i
  have ja : A.flip.Read Q (N ++ O) := by rw [Read,slab_rev]; exact j
  have ac : e.symm '' B.slab X ⊆ {x | x ≠ v} := by
    rw [← e'.inverse.remaining,g.slice.cov]
    exact Set.image_mono Set.subset_union_left
  have bc : e.symm '' B.slab Y ⊆ {x | x ≠ v} := by
    rw [← e'.inverse.remaining,g.slice.cov]
    exact Set.image_mono Set.subset_union_right
  have pb : B.Read Y (M ++ N) := by
    change Chain B.g B.a B.b (B.slab Y) _
    simpa only [Equiv.apply_symm_apply,Equiv.image_symm_image] using p.image (e'.edges.mono bc)
  have qb : B.flip.Read X (O ++ L) := by
    rw [Read,slab_rev]
    change Chain B.g B.b B.a (B.slab X) _
    simpa only [Equiv.apply_symm_apply,Equiv.image_symm_image] using q.image (e'.edges.mono ac)
  rcases four_segments n m k w (u.pair h g.swap ia ja pb qb) with z|z
  · exact u.no (h.order g.swap u.j.links.ab u.j.links.cd ia ja pb qb z)
  exact u.no (h.order (B := B.flip) g.flip u.j.links.ab u.j.links.cd.symm ia ja qb pb z)

end OMA.Poles.Frame

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {k : ℕ} {v : V} {σ : V ≃ V}

lemma Frame.Unsolved.trap (u : A.Unsolved B σ k) (l : Narrow A.g A.a A.b {v}) : False := by
  have p : v ∈ A.out := l.closed.1 rfl
  obtain ⟨e,i,m⟩ := u.j.links.cards v
  have r : Card A.g B.g v (σ v) e := ⟨i,m⟩
  have g : e.symm B.a ∈ A.out ∧ e.symm B.b ∈ A.out := by
    by_contra no
    have w : A.OpenCard v 0 := open_single l (live_of_bicon A u.j.links.ca u.j.links.ab)
    have t : SamePair (e A.a) (e A.b) B.a B.b := by
      by_contra j
      obtain ⟨d,q,n⟩ := pair_overlap u.j.links.cd j no
      have h (d) (s : SamePair (e A.a) (e d) B.a B.b ∨ SamePair (e A.b) (e d) B.a B.b)
          (f : d ∈ A.out) : False := by
        have pull {z} (l : SamePair (e z) (e d) B.a B.b) :
            Thin A.g k (rest z d v) := by
          apply Thin.pull (e := e) _ (m.mono (fun _ t => t.2))
          rw [rest_image]
          rcases l with ⟨a,b⟩|⟨a,b⟩
          · rw [a,b]; exact u.symm.thin.mono Set.sdiff_subset
          rw [a,b,rest_comm]; exact u.symm.thin.mono Set.sdiff_subset
        have := u.n
        rcases s with s | s
        · have := shared_bound u.j.links.ab u.thin p w f (pull s)
          omega
        have := shared_bound (A := A.flip) u.j.links.ab.symm u.flip.thin
          ⟨p.2,p.1⟩ w.rev ⟨f.2,f.1⟩ (pull s)
        omega
      exact h d n q
    have n : Narrow A.g A.a A.b {v,v} := by simpa using l
    have hn := u.n
    exact u.no (u.j.links.narrow_iso (by omega) n l.solo.1 l.solo.2 m t)
  have eq := u.n
  have b := Twins.from_cross u.j u.tri u.lo (by omega) u.thin p r g.1 g.2
  have α : e A.a ∈ B.out := ⟨fun h => g.1.1 (e.eq_symm_apply.mpr h |>.symm),
    fun h => g.2.1 (e.eq_symm_apply.mpr h |>.symm)⟩
  have β : e A.b ∈ B.out := ⟨fun h => g.1.2 (e.eq_symm_apply.mpr h |>.symm),
    fun h => g.2.2 (e.eq_symm_apply.mpr h |>.symm)⟩
  have s : Card B.g A.g (σ v) (σ.symm (σ v)) e.symm := by
    rw [σ.symm_apply_apply]
    exact r.inverse
  have a := Twins.from_cross u.j.symm u.symm.tri u.lo (by omega) u.symm.thin
    (u.j.outside p) s α β
  rw [σ.symm_apply_apply] at a
  exact u.square a b r (self_part _ α) (self_part _ β) (self_part _ g.1) (self_part _ g.2)

lemma Frame.Unsolved.separated (u : A.Unsolved B σ k) : A.Separated A.out := by
  by_contra t
  obtain ⟨U,l⟩ := no_third_good u.tri u.j.links.ca u.j.links.ab t
  obtain ⟨v,rfl⟩ := u.alone l
  exact u.trap l

theorem Anchored.odd (j : Anchored A B σ) (lo : 2 ≤ k) (n : Fintype.card V = 2*k+3)
    (h : Thin A.g k A.out) (p : ∀ x, 2 ≤ (A.g.neighborSet x).ncard) :
    Nonempty (A.g ≃g B.g) := by
  have z : 3 ≤ Fintype.card V := by omega
  have d := j.links.deck
  have q := min_transfer z d p
  rcases near_or_iso z d p with l|l
  · rcases near_or_iso z (SameDeck_reverse d) q with t|t
    · by_contra no
      have u : A.Unsolved B σ k := ⟨j,lo,n,h,p,q,l,t,no⟩
      exact no (j.links.iso_of_separated lo n.ge h u.separated u.symm.separated)
    exact ⟨t.some.symm⟩
  exact l

end OMA.Poles

namespace OMA.Poles
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1 OMA.Poles.Frame

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {a b c d : V} {k : ℕ}

private def Unforced (G : SimpleGraph V) := ∀ v : V, ∃ u w, G.Adj v u ∧ w ≠ v ∧ ¬ G.Adj v w ∧
    (G.neighborSet w).ncard + 1 = (G.neighborSet u).ncard

private structure Profile (G : SimpleGraph V) : Prop where
  free : ¬ HasK4Minor G
  cg : G.Connected
  conn : Bicon G
  loose : Unforced G
  min : ∀ x, 2 ≤ (G.neighborSet x).ncard
  low : ∃ x, (G.neighborSet x).ncard = 2

private structure Problem (G H : SimpleGraph V) : Prop where
  size : 5 ≤ Fintype.card V
  left : Profile G
  right : Profile H
  deck : SameDeck G H

omit [Fintype V] in
lemma Profile.high (g : Profile G) : NearHigh G := by
  intro x
  obtain ⟨y,z,i,_,_,w⟩ := g.loose x
  have := g.min z
  exact ⟨y,i,by omega⟩

lemma Problem.hV (p : Problem G H) : 3 ≤ Fintype.card V := (show 3 ≤ 5 by decide).trans p.size

lemma Problem.symm (p : Problem G H) : Problem H G :=
  ⟨p.size,p.right,p.left,SameDeck_reverse p.deck⟩

theorem by_problems (h : ∀ (V : Type) [Fintype V] (G H : SimpleGraph V),
    Problem G H → Nonempty (G ≃g H)) : H2 := by
  intro V _ n G H f l d i j s t u m b
  have k : 3 ≤ Fintype.card V := by omega
  have q := min_transfer k d m
  have g : Profile G := ⟨f,i,s,u,m,b⟩
  obtain ⟨v,hv⟩ := b
  obtain ⟨σ,z⟩ := d
  by_cases r : Unforced H
  · have w : (H.neighborSet (σ v)).ncard = 2 := (deg_eq k σ z v).symm.trans hv
    exact h V G H ⟨n,g,⟨l,j,t,r,q,σ v,w⟩,σ,z⟩
  unfold Unforced at r
  push Not at r
  obtain ⟨x,hx⟩ := r
  obtain ⟨τ,o⟩ := SameDeck_reverse (G := G) (H := H) ⟨σ,z⟩
  exact ⟨(PartialTwoTree.theory_degree_forced_iso H G τ o (deg_eq k τ o)
    ⟨x,fun u i w => hx u w i⟩).some.symm⟩

lemma Profile.not_singletons (g : Profile G) (n : a ≠ b) (t : Thin G k (Away a b)) :
    2 ≤ k := by
  by_contra! u
  have small (x) (i : x ∈ Away a b) : (G.neighborSet x).ncard ≤ 2 := by
    have h : G.neighborSet x ⊆ {a,b} := by
      intro y j
      by_contra m
      have o : y ∈ Away a b := ⟨fun s => m (Or.inl s),fun s => m (Or.inr s)⟩
      have l : ({x,y} : Set V) ⊆ part G (Away a b) x :=
        Set.insert_subset (self_part _ i) (Set.singleton_subset_iff.mpr (part_edge (self_part _ i) o j))
      have f := (Set.ncard_le_ncard l).trans (t.part_le _)
      rw [Set.ncard_pair (G.ne_of_adj j)] at f
      omega
    exact (Set.ncard_le_ncard h).trans_eq (Set.ncard_pair n)
  obtain ⟨x,j,h⟩ := g.high a
  have xb : x = b := by
    by_contra v
    have := small x ⟨j.ne',v⟩
    omega
  subst x
  obtain ⟨_,y,_,w,o,_⟩ := g.loose a
  have r : y ∈ Away a b := ⟨w,fun s => o (s.symm ▸ j)⟩
  obtain ⟨p,s,f⟩ := ((live_of_bicon ⟨G,a,b⟩ g.conn n) _ r).1
  have ne : y ≠ p := fun i => o (i.symm ▸ f)
  have i : ({y,p} : Set V) ⊆ part G (Away a b) y :=
    Set.insert_subset (self_part _ r) (Set.singleton_subset_iff.mpr s)
  have e := (Set.ncard_le_ncard i).trans (t.part_le _)
  rw [Set.ncard_pair ne] at e
  omega

theorem pair_odd (p : Problem G H) (m : (core G).ncard = 2)
    (n : Fintype.card V = 2*k+3) : Nonempty (G ≃g H) := by
  obtain ⟨a,b,w,f⟩ := Set.ncard_eq_two.mp m
  obtain ⟨c,d,σ,_,j⟩ := joint p.hV p.left.free p.right.free p.left.conn p.right.conn p.deck w f
  have h := core_pair_bound p.left.free p.left.conn f k n.le
  exact j.odd (p.left.not_singletons w h) n h p.left.min

end OMA.Poles

namespace OMA.Poles
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1 OMA.Poles.Frame

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {a b c d : V} {k : ℕ}
  {A B : Frame V} {P : Set V}

lemma Problem.full (p : Problem G H) (ab : a ≠ b) (n : Fintype.card V = 2*k+2)
    (h : Thin G k (Away a b)) (no : ¬ Nonempty (G ≃g H)) :
    ∃ S ∈ pieces G (Away a b), S.ncard = k := by
  by_contra! m
  have t : Thin G (k-1) (Away a b) := by
    intro X i j
    obtain ⟨x,u⟩ := conn_nonempty j
    have := Set.ncard_le_ncard (component_in j i u)
    have := m _ (part_piece _ (i u))
    have := h.part_le x
    omega
  have low := p.left.not_singletons ab t
  exact no (pair_centered p.deck p.left.conn p.right.conn p.left.min ab low (by omega) t)

lemma Frame.two_only (ab : A.a ≠ A.b) (n : Fintype.card V = 2*k+2)
    (t : P ∈ pieces A.g A.out) (u : P.ncard = k)
    (w : ¬ A.Tri) : A.out \ P ∈ pieces A.g A.out ∧ (A.out \ P).ncard = k := by
  have s : A.out.ncard + 2 = Fintype.card V := away_count ab
  have v : (A.out \ P).ncard = k := by rw [Set.ncard_sdiff t.1.1]; omega
  obtain ⟨x,hx⟩ := conn_nonempty t.2
  have l := (Set.ncard_pos (Set.toFinite _)).mpr (show P.Nonempty from ⟨x,hx⟩)
  obtain ⟨y,hy⟩ := (Set.ncard_pos (Set.toFinite (A.out \ P))).mp (by omega)
  have m : ClosedIn A.g A.out (A.out \ P) := side_closed A t
  refine ⟨⟨m,connected_of_part hy ?_⟩,v⟩
  intro z hz
  rw [m.part_eq hy]
  by_contra f
  exact w (three_of_parts (t.1.1 hx) hy.1 hz.1
    (fun g => hy.2 (t.1.step hx g)) (fun g => hz.2 (t.1.step hx g)) f)

private def EvenPair (G H : SimpleGraph V) :=
  ∃ a b c d, ∃ σ : V ≃ V, ∃ k P,
    a ≠ b ∧ c ≠ d ∧ core G = {a,b} ∧ core H = {c,d} ∧ Anchored ⟨G,a,b⟩ ⟨H,c,d⟩ σ ∧
    2 ≤ k ∧ Fintype.card V = 2*k+2 ∧ Thin G k (Away a b) ∧
    P ∈ pieces G (Away a b) ∧ P.ncard = k ∧
    ((G.Adj a b ∧ Away a b \ P ∈ pieces G (Away a b) ∧ (Away a b \ P).ncard = k) ∨
    ((Frame.mk G a b).Tri ∧ ¬ (Frame.mk G a b).Separated (Away a b) ∧
      ∃ x y, Narrow G a b {x,y} ∧ G.Adj a x ∧ G.Adj b y))

lemma Problem.even_side (p : Problem G H) (n : Fintype.card V = 2*k+2)
    (f : core G = {a,b}) (g : core H = {c,d})
    {σ : V ≃ V} (j : Anchored ⟨G,a,b⟩ ⟨H,c,d⟩ σ)
    (s : ¬ (Frame.mk G a b).Separated (Away a b))
    (no : ¬ Nonempty (G ≃g H)) : EvenPair G H := by
  have h := core_pair_bound p.left.free p.left.conn f k (by omega)
  obtain ⟨P,m,u⟩ := p.full j.links.ab n h no
  refine ⟨a,b,c,d,σ,k,P,j.links.ab,j.links.cd,f,g,j,p.left.not_singletons j.links.ab h,n,h,m,u,?_⟩
  by_cases t : (Frame.mk G a b).Tri
  · obtain ⟨S,r⟩ := no_third_good t p.left.conn j.links.ab s
    obtain ⟨x,hx,i⟩ := r.left
    obtain ⟨y,hy,w⟩ := r.right
    exact Or.inr ⟨t,s,x,y,r.ends p.left.high hx i hy w ▸ r,i,w⟩
  have z := pair_strong p.left.free p.left.conn p.left.cg j.links.ab f m
  exact Or.inl ⟨z.resolve_right t,two_only (A := ⟨G,a,b⟩) j.links.ab n m u t⟩

lemma Problem.pair (p : Problem G H) (m : (core G).ncard = 2)
    (no : ¬ Nonempty (G ≃g H)) : EvenPair G H ∨ EvenPair H G := by
  let k := (Fintype.card V - 2)/2
  have r := p.size
  have n : Fintype.card V = 2*k+2 := by
    by_contra f
    exact no (pair_odd p m (k := k) (by unfold k at f ⊢; omega))
  obtain ⟨a,b,ab,f⟩ := Set.ncard_eq_two.mp m
  obtain ⟨c,d,σ,g,j⟩ := joint p.hV p.left.free p.right.free p.left.conn p.right.conn p.deck ab f
  have h := core_pair_bound p.left.free p.left.conn f k (by omega)
  have l := p.left.not_singletons ab h
  by_cases i : (Frame.mk G a b).Separated (Away a b)
  · by_cases t : (Frame.mk H c d).Separated (Away c d)
    · exact (no (j.even (k := k) ⟨n,l,ab,p.left.conn,h,i⟩
        ⟨n,l,j.links.cd,p.right.conn,j.links.thin h,t⟩)).elim
    exact Or.inr (p.symm.even_side n g f j.symm t (fun q => no ⟨q.some.symm⟩))
  exact Or.inl (p.even_side n f g j i no)

end OMA.Poles

namespace OMA.Poles
open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {a b c d x y z v : V}
  {U W X S : Set V} {e σ : V ≃ V}

omit [Fintype V] in
lemma pair_mem {a b c d : V} (p : a ≠ b) (u : a ∈ ({c,d} : Set V))
    (v : b ∈ ({c,d} : Set V)) : SamePair a b c d := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at u v
  unfold SamePair
  grind

end OMA.Poles

namespace OMA.Poles

variable {V : Type} {G H : SimpleGraph V} {a b c d x y z v : V}
  {U W X S T : Set V} {e σ : V ≃ V}

private def snip (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ SamePair x y a b
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun t => h.2 t.rev.swap.rev⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma snip_rev : snip G a b = snip G b a := by
  ext x y
  exact and_congr_right (fun _ => not_congr ⟨SamePair.swap,SamePair.swap⟩)

lemma snip_edge (i : y ∈ Away a b) : (snip G a b).Adj x y ↔ G.Adj x y :=
  ⟨And.left,fun g => ⟨g,fun h => h.elim (fun j => i.2 j.2) (fun j => i.1 j.2)⟩⟩

lemma snip_on (s : S ⊆ Away a b) : OnSet G (snip G a b) (Equiv.refl V) S :=
  fun _ _ _ j => snip_edge (s j)

lemma snip_conn (s : S ⊆ Away a b) :
    ((snip G a b).induce S).Connected ↔ (G.induce S).Connected := by
  have j := (snip_on (G := G) s).iso.some.connected_iff
  rw [show (Equiv.refl V) '' S = S from Set.image_id _] at j
  exact j.symm

lemma snip_matches (h : OnSet G H e S) (i : e a = c) (j : e b = d) :
    OnSet (snip G a b) (snip H c d) e S := by
  subst c d
  intro x hx y hy
  exact and_congr (h x hx y hy) (not_congr (show SamePair (e x) (e y) (e a) (e b) ↔
    SamePair x y a b by simp [SamePair]))

lemma snip_path (p : Through G a b S) (m : S ⊆ U) (i : a ∈ U) (j : b ∈ U) :
    b ∈ part (snip G a b) U a := by
  obtain ⟨x,hx,u⟩ := p.2.2.1
  obtain ⟨y,hy,w⟩ := p.2.2.2
  exact part_edge (part_trans
    (part_edge (self_part _ i) (m hx) ((snip_edge (p.1 hx)).mpr u))
    (component_in ((snip_conn p.1).mpr p.2.1) m hx hy)) j ((snip_edge (p.1 hy)).mpr w).symm

variable [Fintype V]

lemma snip_connect (p : (G.induce U).Connected)
    (q : a ∈ U → b ∈ U → b ∈ part (snip G a b) U a) :
    ((snip G a b).induce U).Connected := by
  obtain ⟨x,hx⟩ := conn_nonempty p
  apply connected_of_part hx
  intro y hy
  by_contra n
  obtain ⟨z,hz,t,ht,k,g⟩ := part_cross p hx hy
    (self_part (snip G a b) hx) n
  have j : SamePair z t a b := by by_contra f; exact k (part_edge hz ht ⟨g,f⟩)
  rcases j with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact k (part_trans hz (q (part_sub hz) ht))
  exact k (part_trans hz (part_rev (q ht (part_sub hz))))

end OMA.Poles

namespace OMA.Poles

variable {V : Type} {G H : SimpleGraph V} {a b c d x y z v : V}
  {U W X Y S T : Set V} {e σ : V ≃ V} {L M N : List (Color V)}

lemma Joint.group (i : Joint G b U (W ∪ X)) (j : Joint G c W X) (p : b ∈ W) :
    Joint G c (U ∪ W) X := by
  refine ⟨Or.inr j.fst,j.snd,?_⟩
  rintro x (hx|hx) nx y hy ny
  · by_cases xb : x = b
    · exact j.gap x (xb.symm ▸ p) nx y hy ny
    exact i.gap x hx xb y (Or.inr hy) (fun k => ny (k.trans (j.cross p (k ▸ hy))))
  exact j.gap x hx nx y hy ny

lemma Joint.extend (i : Joint G b U W) (j : Joint G c (U ∪ W) X) (p : c ∈ W) :
    Joint G b U (W ∪ X) := by
  have h := j.rev
  rw [Set.union_comm U W] at h
  rw [Set.union_comm W X]
  exact (h.group i.rev p).rev

lemma Joint.glance (j : Joint G b U W) (i : X ⊆ U) (p : b ∈ X) : Joint G b X W :=
  ⟨p,j.snd,fun _ k => j.gap _ (i k)⟩

namespace Chain

lemma diff (h : Chain G a b U L) (f : L ≠ []) : a ≠ b := by
  cases h with
  | nil => contradiction
  | cons i n _ j t => exact fun e => n (j.cross i (e.symm ▸ t.last))

lemma cut (h : Chain G a b U (L ++ M)) :
    ∃ c X Y, Chain G a c X L ∧ Chain G c b Y M ∧ Joint G c X Y ∧ U = X ∪ Y := by
  induction L generalizing a b U with
  | nil =>
    refine ⟨a,{a},U,nil a,h,⟨rfl,h.first,fun _ hx nx => (nx hx).elim⟩,?_⟩
    exact (Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr h.first)).symm
  | cons s L ih =>
    simp only [List.cons_append] at h
    generalize hU : U = D at h
    cases h with
    | @cons _ c _ X Y l i n t j k =>
      obtain ⟨p,R,T,m,g,w,r⟩ := ih k
      subst Y
      exact ⟨p,X ∪ R,T,cons i n t (j.rev.glance Set.subset_union_left m.first).rev m,
        g,j.group w m.first,by rw [Set.union_assoc]⟩

lemma terminal (h : Chain G a b U L) (f : L ≠ []) :
    (G.induce (U \ {b})).Connected := by
  induction h with
  | nil => contradiction
  | @cons a x b X Y l i n t j k ih =>
    by_cases r : l = []
    · subst l
      cases k
      rw [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr j.fst)]
      exact t.2 _
    have p := k.diff r
    have u : b ∉ X := fun z => p (j.cross z k.last).symm
    rw [Set.union_sdiff_distrib,Set.sdiff_singleton_eq_self u]
    exact SimpleGraph.induce_union_connected t.1.preconnected (ih r).preconnected
      ⟨_,j.fst,j.snd,p⟩

lemma least [Finite V] (h : Chain G a b U L) : L.length ≤ spanLen L := by
  induction h with
  | nil => exact Nat.zero_le _
  | @cons a x b X Y l i n t j k ih =>
    have e := Set.ncard_le_ncard (Set.insert_subset i (Set.singleton_subset_iff.mpr j.fst))
    rw [Set.ncard_pair n] at e
    change l.length + 1 ≤ X.ncard - 1 + spanLen l
    omega

end Chain
end OMA.Poles

namespace OMA.Poles

variable {V : Type} {G H : SimpleGraph V} {a b c d x y z v : V}
  {U W X Y S T : Set V} {e σ : V ≃ V} {L M N : List (Color V)}

private inductive Lead (G : SimpleGraph V) : V → Set V → List (Color V) → Prop where
  | nil {a b : V} {U : Set V} (k : (G.induce U).Connected) (p : a ∈ U)
      (q : b ∈ U) (n : b ≠ a) : Lead G a U []
  | cons {a b : V} {U W : Set V} {L : List (Color V)}
      (p : a ∈ U) (n : a ≠ b) (s : Solid G U) (j : Joint G b U W)
      (q : Lead G b W L) : Lead G a (U ∪ W) (tag G a b U :: L)

lemma Chain.lead (h : Chain G a b U L) (j : Joint G b U W)
    (m : (G.induce W).Connected) (p : x ∈ W) (n : x ≠ b) : Lead G a (U ∪ W) L := by
  induction h with
  | nil =>
    rw [Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr j.snd)]
    exact .nil m j.snd p n
  | cons i f s k t ih =>
    rw [Set.union_assoc]
    exact .cons i f s (k.extend j t.last) (ih (j.glance Set.subset_union_right t.last) n)

namespace Lead

lemma rest (h : Lead G a U L) : (G.induce U).Connected ∧ ∃ y ∈ U, y ≠ a := by
  induction h with
  | nil k _ q n => exact ⟨k,_,q,n⟩
  | cons _ n s j _ ih => exact ⟨SimpleGraph.induce_union_connected
      s.1.preconnected ih.1.preconnected ⟨_,j.fst,j.snd⟩,_,Or.inl j.fst,n.symm⟩

lemma image (h : Lead G a U L) (m : OnSet G H e U) : Lead H (e a) (e '' U) L := by
  induction h with
  | nil k p q n =>
    exact .nil (m.iso.some.connected_iff.mp k) (Set.mem_image_of_mem _ p)
      (Set.mem_image_of_mem _ q) (e.injective.ne n)
  | cons p n s j _ ih =>
    have t := m.mono Set.subset_union_left
    rw [Set.image_union,(tag_eq p j.fst).mpr ⟨e,rfl,rfl,rfl,t⟩]
    exact .cons (Set.mem_image_of_mem _ p) (e.injective.ne n) (s.image t) (j.image m)
      (ih (m.mono Set.subset_union_right))

lemma unique (h : Lead G a U L) (k : Lead G a U M) (f : L.length = M.length) : L = M := by
  induction h generalizing M with
  | nil => exact (List.eq_nil_of_length_eq_zero f.symm).symm
  | @cons a b X Y R i n s j t ih =>
    generalize e : X ∪ Y = Z at k
    cases k with
    | nil => simp at f
    | @cons _ c S T Q p r u l g =>
      have eq : X = S := Set.Subset.antisymm
        (l.no_pass (Set.subset_union_left.trans e.subset) (s.2 _) p i r)
        (j.no_pass (Set.subset_union_left.trans e.symm.subset) (u.2 _) i p n)
      subst S
      have bc : b = c := by
        by_contra m
        obtain ⟨w,d,hd,nd⟩ := t.rest
        have x : c ∉ Y := fun q => m (j.cross l.fst q).symm
        have v := l.no_pass (x := b) (S := Y) (Set.subset_union_right.trans e.subset)
        rw [Set.sdiff_singleton_eq_self x] at v
        exact nd (j.cross (v w j.fst j.snd m hd) hd)
      subst c
      have eq : Y = T := by
        apply Set.Subset.antisymm
        · intro x hx
          rcases e.subset (Or.inr hx) with v|v
          · exact (j.cross v hx).symm ▸ l.snd
          exact v
        intro x hx
        rcases e.symm.subset (Or.inr hx) with v|v
        · exact (l.cross v hx).symm ▸ j.snd
        exact v
      subst T
      rw [ih g (Nat.succ.inj f)]

end Lead
end OMA.Poles

namespace OMA.Poles

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {a b c d x y z v : V}
  {U W X Y S T : Set V} {e σ : V ≃ V} {L M N P Q : List (Color V)} {u w : Color V}

private def Printed (L : List (Color V)) := ∃ G : SimpleGraph V, ∃ a b X, Chain G a b X L

private def Truncated (L : List (Color V)) (u : Color V) :=
  ∃ G : SimpleGraph V, ∃ a b X, Chain G a b X L ∧ a ≠ b ∧ tag G a a (X \ {b}) = u

private def Reads (u : Color V) (L : List (Color V)) :=
  ∃ G : SimpleGraph V, ∃ a X, a ∈ X ∧ Lead G a X L ∧ tag G a a X = u

private def Seen (L : List (Color V)) (u : Color V) :=
  2 ≤ u.size ∧ u.size + 2 ≤ spanLen L ∧ ∃ P Q, L = P ++ Q ∧ Truncated P u

omit [Fintype V] in
lemma Printed.cut (h : Printed (L ++ M)) : Printed L ∧ Printed M := by
  obtain ⟨G,a,b,X,k⟩ := h
  obtain ⟨c,U,W,p,q,_,_⟩ := k.cut
  exact ⟨⟨_,_,_,_,p⟩,_,_,_,_,q⟩

omit [Fintype V] in
lemma Printed.rev (h : Printed L) : Printed (mirror L) := by
  obtain ⟨G,a,b,X,k⟩ := h
  exact ⟨_,_,_,_,k.reverse⟩

lemma Printed.least (h : Printed L) : L.length ≤ spanLen L := by
  obtain ⟨G,a,b,X,k⟩ := h
  exact k.least

lemma Truncated.size (h : Truncated L u) : u.size = spanLen L := by
  obtain ⟨G,a,b,X,k,_,rfl⟩ := h
  change (X \ {b}).ncard = spanLen L
  exact Nat.add_right_cancel ((Set.ncard_sdiff_singleton_add_one k.last (Set.toFinite _)).trans k.span.symm)

lemma Truncated.agree (h : Truncated L u) (m : Truncated L w) : u = w := by
  obtain ⟨G,a,b,X,k,n,rfl⟩ := h
  obtain ⟨H,c,d,Y,l,_,rfl⟩ := m
  obtain ⟨e,rfl,rfl,rfl,t⟩ := (tag_eq k.first k.last).mp (k.match_tag l)
  exact (tag_eq (U := X \ {b}) ⟨k.first,n⟩ ⟨k.first,n⟩).mpr
    ⟨e,rfl,rfl,by rw [Set.image_sdiff e.injective,Set.image_singleton],t.mono Set.sdiff_subset⟩

omit [Fintype V] in
lemma Reads.same (p : Reads u L) (q : Reads u M) (e : L.length = M.length) : L = M := by
  obtain ⟨G,a,X,i,l,rfl⟩ := p
  obtain ⟨H,c,Y,j,m,t⟩ := q
  obtain ⟨f,rfl,_,rfl,h⟩ := (tag_eq i i).mp t.symm
  exact (l.image h).unique m e

omit [Fintype V] in
lemma Truncated.before (h : Truncated (L ++ M) u) (n : spanLen M ≠ 0) :
    ∃ (G : SimpleGraph V) (a b c : V) (X Y : Set V), Chain G a b X L ∧ Chain G b c Y M ∧
    Joint G b X (Y \ {c}) ∧ tag G a a (X ∪ (Y \ {c})) = u := by
  obtain ⟨G,a,c,S,k,_,rfl⟩ := h
  obtain ⟨b,X,Y,p,q,j,rfl⟩ := k.cut
  have i := q.diff (fun e => n (by rw [e]; rfl))
  have f : c ∉ X := fun t => i (j.cross t q.last).symm
  exact ⟨_,_,_,_,_,_,p,q,(j.rev.glance Set.sdiff_subset ⟨j.snd,i⟩).rev,
    by rw [Set.union_sdiff_distrib,Set.sdiff_singleton_eq_self f]⟩

lemma Truncated.read (h : Truncated (L ++ M) u) (n : 2 ≤ spanLen M) : Reads u L := by
  obtain ⟨G,a,b,c,X,Y,k,l,j,rfl⟩ := h.before (by omega)
  have q : ¬ Y \ {c} ⊆ ({b} : Set V) := by
    intro u
    have m := Set.ncard_le_ncard u
    rw [Set.ncard_singleton] at m
    have := Set.ncard_sdiff_singleton_add_one l.last (Set.toFinite _)
    have := l.span
    omega
  obtain ⟨v,hv,r⟩ := Set.not_subset.mp q
  have f : M ≠ [] := fun w => by subst M; change 2 ≤ 0 at n; omega
  exact ⟨_,_,_,Or.inl k.first,k.lead j (l.terminal f) hv r,rfl⟩

end OMA.Poles

namespace OMA.Poles

variable {V : Type} {L M N P Q R : List (Color V)} {u w f g r : Color V}

lemma mirror_len (L : List (Color V)) : (mirror L).length = L.length := by simp [mirror]

lemma mirror_inj (h : mirror L = mirror M) : L = M := by
  simpa only [mirror_mirror] using congrArg mirror h

end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z : V} {P Q R T S U : Set V} {e σ : V ≃ V}

private def Frame.Dense (A : Frame V) := ∀ X ∈ pieces A.g A.out, 2 ≤ X.ncard

lemma Frame.Dense.deep (m : A.Dense) (n : Fintype.card V = 2*k+2) (ab : A.a ≠ A.b)
    (t : A.Tri) (p : P ∈ pieces A.g A.out) (u : P.ncard = k) : A.Deep k P := by
  refine ⟨p,u,?_⟩
  intro X h ne
  obtain ⟨z,hz,o⟩ := t _ _ p.1.1 h.1.1 p.2 h.2
  have r := part_piece A.g hz
  have j : part A.g A.out z ⊆ A.out \ (P ∪ X) := fun _ hs =>
    ⟨part_sub hs,fun f => o ((p.1.union h.1).step f (part_rev hs))⟩
  have g := (m _ r).trans (Set.ncard_le_ncard j)
  rw [Set.ncard_sdiff (Set.union_subset p.1.1 h.1.1),
    Set.ncard_union_eq (piece_disjoint p h ne.symm)] at g
  have a : A.out.ncard + 2 = Fintype.card V := away_count ab
  omega

omit [Fintype V] in
lemma Frame.Deep.image (p : A.Deep k P) (s : e '' A.out = B.out)
    (g : OnSet A.g B.g e A.out) : B.Deep k (e '' P) := by
  refine ⟨by rw [← s]; exact (pieces_image g).1 p.piece,
    (Set.ncard_image_of_injective _ e.injective).trans p.card,?_⟩
  intro X h ne
  have t : e '' (e.symm '' X) = X := by simp
  have r : e.symm '' X ∈ pieces A.g A.out := by
    rw [← s] at h
    simpa using (pieces_image g.inverse).1 h
  have u := p.short _ r (fun i => ne (by rw [← t,i]))
  rwa [Set.ncard_image_of_injective _ e.symm.injective] at u

omit [Fintype V] in
lemma Frame.Deep.opposite (p : A.Deep k P) (j : A.Links B σ) : ∃ Q, B.Deep k Q := by
  obtain ⟨f,i,g⟩ := j.same
  exact ⟨_,p.image i g⟩

private structure Frame.Cap (A : Frame V) (P : Set V) (z d : V) : Prop where
  leaf : z ∈ P
  stem : d ∈ P
  hook : A.g.Adj A.b z
  twig : A.g.Adj z d
  inner : ∀ x ∈ P, A.g.Adj z x → x = d
  outer : ∀ x ∈ P, A.g.Adj A.b x → x = z ∨ x = d

private structure Frame.Slide (A B : Frame V) (v y : V) (P Q : Set V) (e : V ≃ V)
    (z d : V) : Prop where
  cap : A.Cap P z d
  card : OnSet A.g B.g e {x | x ≠ v}
  pole : SamePair (e A.a) (e d) B.a B.b
  apart : d ∉ ({v,y} : Set V)
  side : ∀ x ∈ A.out, x ∉ P → x ∉ ({v,y} : Set V) → e x ∈ Q
  back : e z ∈ Q

lemma Frame.Deep.no_spare (q : B.Deep k Q) (p : T ∈ pieces B.g (B.out \ {w}))
    (h : k ≤ T.ncard+1) (i : w ∈ B.out) (u : y ∈ B.out) (g : B.g.Adj w y)
    (u' : y ∈ T → k ≤ T.ncard) :
    T = Q ∧ y ∉ T := by
  have sub := q.locate p.2 (p.1.1.trans Set.sdiff_subset) h
  have ww : w ∉ T := fun t => (p.1.1 t).2 rfl
  have l : y ∉ T := by
    intro f
    have eq := Set.eq_of_subset_of_ncard_le sub (q.card.le.trans (u' f))
    exact ww (eq.symm.subset (q.piece.1.2 _ (sub f) _ i g.symm))
  have o : w ∉ Q := by
    intro r
    have m := q.piece.1.2 _ r _ u g
    have s : insert w (insert y T) ⊆ Q :=
      Set.insert_subset r (Set.insert_subset m sub)
    have v := Set.ncard_le_ncard s
    rw [Set.ncard_insert_of_notMem (fun j => j.elim g.ne ww),
      Set.ncard_insert_of_notMem l,q.card] at v
    omega
  obtain ⟨x,hx⟩ := conn_nonempty p.2
  have eq : T = Q := (piece_eq p hx).trans (piece_part q.piece (sub hx) o).symm
  exact ⟨eq,l⟩

end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z : V} {P Q R T S U : Set V} {e σ : V ≃ V}

lemma Frame.Deep.slide (p : A.Deep k P) (q : B.Deep k Q) (n : Fintype.card V = 2*k+2)
    (j : Anchored A B σ) (h : Thin A.g k A.out)
    (m : Narrow A.g A.a A.b {v,y}) (vy : v ≠ y)
    (e' : Card A.g B.g v (σ v) e) (ey : e y ∈ B.out) (g : B.g.Adj (σ v) (e y))
    (d' : d ∈ A.out) (dn : d ∉ ({v,y} : Set V)) (u : SamePair (e A.a) (e d) B.a B.b) :
    ¬ A.g.Adj A.b y ∧ ∃ z, A.Slide B v y P Q e z d := by
  have hv : v ∈ A.out := m.closed.1 (Or.inl rfl)
  have hy : y ∈ A.out := m.closed.1 (Or.inr rfl)
  let S := part A.g A.out d
  let T := part A.g (rest A.a d v) A.b
  have di : d ∈ S := self_part A.g d'
  have b : A.b ∈ rest A.a d v := ⟨⟨j.links.ab.symm,d'.2.symm⟩,hv.2.symm⟩
  have sd : Disjoint S {v,y} := Set.disjoint_left.mpr
    (fun _ i f => dn (m.closed.step f (part_rev i)))
  have s (z : V) (hz : z ∈ A.out) (np : z ∉ S) (ny : z ∉ ({v,y} : Set V)) : z ∈ T := by
    have sub : part A.g A.out z ⊆ rest A.a d v := by
      intro r hr
      exact ⟨⟨(part_sub hr).1,fun f => np (part_rev (by rw [← f]; exact hr))⟩,
        fun f => ny (m.closed.step (show r ∈ ({v,y} : Set V) from Or.inl f) (part_rev hr))⟩
    exact part_anchor b (sub (self_part _ hz)) ((live_of_bicon A j.links.ca j.links.ab) z hz).2 sub
  have cover : ∀ z, z ∈ S ∨ z ∈ T ∨ z ∈ ({A.a,v,y} : Set V) := by
    intro z
    by_cases za : z = A.a
    · exact Or.inr (Or.inr (Or.inl za))
    by_cases zb : z = A.b
    · subst z; exact Or.inr (Or.inl (self_part _ b))
    by_cases zp : z ∈ S
    · exact Or.inl zp
    by_cases zy : z ∈ ({v,y} : Set V)
    · exact Or.inr (Or.inr (Or.inr zy))
    exact Or.inr (Or.inl (s _ ⟨za,zb⟩ zp zy))
  have count := cover_size cover
  rw [Set.ncard_insert_of_notMem (fun i => i.elim hv.1.symm hy.1.symm),Set.ncard_pair vy] at count
  have cnt : S.ncard ≤ k := h.part_le _
  have f : e '' rest A.a d v = B.out \ {σ v} := by
    rw [rest_image,e'.at_v]
    rcases u with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a,b]; rfl
    rw [a,b,rest_comm]; rfl
  have pr : e '' T ∈ pieces B.g (B.out \ {σ v}) := by
    rw [← f]
    exact (pieces_image (e'.edges.mono (fun _ i => i.2))).1 (part_piece _ b)
  have sz := Set.ncard_image_of_injective T e.injective
  have r := q.no_spare pr (by omega) (j.outside hv) ey g (by
    intro l
    have o : y ∈ T := by simpa using l
    have z := cover_size (S := S) (T := T) (R := ({A.a,v} : Set V)) (fun x => by
      rcases cover x with i | i | i | i | i
      · exact Or.inl i
      · exact Or.inr (Or.inl i)
      · exact Or.inr (Or.inr (Or.inl i))
      · exact Or.inr (Or.inr (Or.inr i))
      exact Or.inr (Or.inl ((show x = y from i).symm ▸ o)))
    rw [Set.ncard_pair hv.1.symm] at z
    omega)
  have no : y ∉ T := fun i => r.2 (Set.mem_image_of_mem _ i)
  have ans : ¬ A.g.Adj A.b y := fun g =>
    no (part_edge (self_part _ b) ⟨⟨hy.1,fun t => dn (Or.inr t.symm)⟩,vy.symm⟩ g)
  have ct : T.ncard = k := sz.symm.trans (r.1.symm ▸ q.card)
  have l : S = P := by
    have i := p.locate (part_conn A.g d') (S := S) part_sub (by omega)
    exact piece_same (part_piece _ d') p.piece di (i di)
  subst P
  have eq : (S ∩ T).ncard = 1 := by
    have o : S ∪ T = ({A.a,v,y} : Set V)ᶜ := by
      apply Set.Subset.antisymm
      · rintro x (i|i) (w|w|w)
        · exact (part_sub i).1 w
        · exact Set.disjoint_left.mp sd i (Or.inl w)
        · exact Set.disjoint_left.mp sd i (Or.inr w)
        · exact (part_sub i).1.1 w
        · exact (part_sub i).2 w
        exact no ((show x = y from w) ▸ i)
      intro x i
      exact or_assoc.mpr (cover x) |>.resolve_right i
    have a := Set.ncard_add_ncard_compl ({A.a,v,y} : Set V)
    rw [← o,Nat.card_eq_fintype_card,Set.ncard_insert_of_notMem
      (fun i => i.elim hv.1.symm hy.1.symm),Set.ncard_pair vy] at a
    have := p.card
    have := Set.ncard_union_add_ncard_inter S T
    omega
  obtain ⟨z,iz⟩ := Set.ncard_eq_one.mp eq
  have zz : z ∈ S ∩ T := iz.symm ▸ Set.mem_singleton _
  have meet {x} (i : x ∈ S) (l : x ∈ T) : x = z :=
    show x ∈ ({z} : Set V) from iz.subset ⟨i,l⟩
  have inner (x) (hx : x ∈ S) (a : A.g.Adj z x) : x = d := by
    by_contra w
    exact a.ne' (meet hx (part_edge zz.2 ⟨⟨(part_sub hx).1,w⟩,
      fun t => Set.disjoint_left.mp sd hx (Or.inl t)⟩ a))
  have outer (x) (hx : x ∈ S) (a : A.g.Adj A.b x) : x = z ∨ x = d := by
    by_cases w : x = d
    · exact Or.inr w
    exact Or.inl (meet hx (part_edge (self_part _ b) ⟨⟨(part_sub hx).1,w⟩,
      fun t => Set.disjoint_left.mp sd hx (Or.inl t)⟩ a))
  have twig : A.g.Adj z d := by
    obtain ⟨w,wh,x,hx,_,adj⟩ := part_cross p.piece.2 zz.1 di (Set.mem_singleton z)
      (Ne.symm (part_sub zz.2).1.2)
    have wz : w = z := wh
    subst w
    exact inner _ hx adj ▸ adj
  have hook : A.g.Adj A.b z := by
    obtain ⟨w,wh,x,hx,xz,adj⟩ := part_cross (part_conn _ b) zz.2 (self_part _ b)
      (Set.mem_singleton z) (Ne.symm (part_sub zz.1).2)
    have wz : w = z := wh
    subst w
    by_cases xb : x = A.b
    · exact xb ▸ adj.symm
    exact (xz (meet (part_edge zz.1 ⟨(part_sub hx).1.1,xb⟩ adj) hx)).elim
  exact ⟨ans,z,⟨zz.1,di,hook,twig,inner,outer⟩,e'.edges,u,dn,
    fun _ l i w => r.1.subset (Set.mem_image_of_mem _ (s _ l i w)),
    r.1.subset (Set.mem_image_of_mem _ zz.2)⟩

end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z : V} {P Q R T S U : Set V} {e σ : V ≃ V}

lemma Anchored.slide (j : Anchored A B σ) (lo : 2 ≤ k)
    (n : Fintype.card V = 2*k+2) (h : Thin A.g k A.out)
    (t : A.Tri) (p : A.Deep k P) (q : B.Deep k Q)
    (low : ∀ x, 2 ≤ (B.g.neighborSet x).ncard)
    (m : Narrow A.g A.a A.b {v,y}) (vy : v ≠ y)
    (bv : A.g.Adj A.b v) (ay : A.g.Adj A.a y)
    (no : ¬ Nonempty (A.g ≃g B.g)) :
    ∃ e z d, A.Slide B v y P Q e z d := by
  have hv : v ∈ A.out := m.closed.1 (Or.inl rfl)
  obtain ⟨e,s,g⟩ := j.links.cards v
  have e' : Card A.g B.g v (σ v) e := ⟨s,g⟩
  have mp : ¬ SamePair (e A.a) (e A.b) B.a B.b := by
    intro i
    have w : A.flip.Links B.flip σ := j.flip.links
    exact no (w.narrow_iso (by omega) m.flip bv ay g
      (by rcases i with ⟨a,b⟩ | ⟨a,b⟩; exact Or.inl ⟨b,a⟩; exact Or.inr ⟨b,a⟩))
  obtain ⟨z,hz,a⟩ := m.tail (Or.inr rfl) ay (Or.inl rfl) bv vy.symm |>.2
  have f : z = v := hz.1.resolve_right hz.2
  subst z
  obtain ⟨adj,dg⟩ := light_neighbor g a.symm (low _)
    (m.first_deg (Or.inr rfl) ay)
  have w : e y ∈ B.out := (j.links.tri t).out (live_of_bicon B j.links.cb j.links.cd)
    (j.outside hv) dg
  have ex : ¬ (e.symm B.a ∈ A.out ∧ e.symm B.b ∈ A.out) := by
    intro k
    exact discard_pair j t lo (by omega) h hv e' k.1 k.2 _ w (s ▸ adj)
  obtain ⟨d,hd,i⟩ := pair_overlap j.links.cd mp ex
  have dn : d ∉ ({v,y} : Set V) := by
    have r : e d = B.a ∨ e d = B.b := by
      rcases i with a | a <;> rcases a with ⟨_,b⟩ | ⟨_,b⟩ <;> tauto
    rintro (rfl | f)
    · have i := j.outside hv
      rw [s] at r
      exact r.elim i.1 i.2
    rw [show d = y from f] at r
    exact r.elim w.1 w.2
  rcases i with i | i
  · obtain ⟨z,l⟩ := (p.slide q n j h m vy e' w (s ▸ adj) hd dn i).2
    exact ⟨_,_,_,l⟩
  have s' : Thin A.flip.g k A.flip.out := by rw [flip_out]; exact h
  exact ((p.flip.slide q.flip n j.flip s' m.flip vy e' ⟨w.2,w.1⟩ (s ▸ adj)
    ⟨hd.2,hd.1⟩ dn i.swap).1 ay).elim

lemma Frame.Cap.apart (l : A.Cap P z d) (r : A.flip.Cap P x c)
    (p : P ∈ pieces A.g A.out) (h : 4 ≤ P.ncard) (conn : Bicon A.g) :
    ¬ A.g.Adj A.a z ∧ ¬ A.g.Adj A.a d := by
  have s : c ≠ d ∧ c ≠ z := by
    by_contra! e
    have co : c = z ∨ c = d := or_iff_not_imp_right.mpr e
    have i : ¬ P ⊆ ({z,x,d} : Set V) := by
      intro f
      have := Set.ncard_le_ncard f
      have := Set.ncard_insert_le z ({x,d} : Set V)
      have := Set.ncard_insert_le x ({d} : Set V)
      rw [Set.ncard_singleton] at this
      omega
    obtain ⟨u,hu,f⟩ := Set.not_subset.mp i
    have ud : u ≠ d := fun a => f (Or.inr (Or.inr a))
    have ad := (p.1.1 l.stem).1.symm
    let W := P \ {z,x,d}
    have uw : u ∈ W := ⟨hu,f⟩
    have na : A.a ∉ W := fun a => (p.1.1 a.1).1 rfl
    obtain ⟨j,hj,m,hm,mn,g⟩ := part_cross (conn d) ud ad uw na
    have jd : j ≠ d := fun a => hj.2 (Or.inr (Or.inr a))
    have ja : j ≠ z := fun a => hj.2 (Or.inl a)
    have jb : j ≠ c := fun a => co.elim (fun h => ja (a.trans h)) (fun h => jd (a.trans h))
    have ma : m ≠ A.a := by
      rintro rfl
      exact (r.outer _ hj.1 g.symm).elim (fun a => hj.2 (Or.inr (Or.inl a))) jb
    have mb : m ≠ A.b := by
      rintro rfl
      exact (l.outer _ hj.1 g.symm).elim ja jd
    have mp := p.1.2 _ hj.1 _ ⟨ma,mb⟩ g
    apply mn
    refine ⟨mp,?_⟩
    rintro (rfl|a|a)
    · exact jd (l.inner _ hj.1 g.symm)
    · exact jb (r.inner _ hj.1 ((show m = x from a) ▸ g.symm))
    exact hm a
  constructor
  · intro a
    rcases r.outer _ l.leaf a with eq | eq
    · subst x
      exact s.1 (r.inner _ l.stem l.twig).symm
    exact s.2 eq.symm
  intro a
  rcases r.outer _ l.stem a with eq | eq
  · subst x
    exact s.2 (r.inner _ l.leaf l.twig.symm).symm
  exact s.1 eq.symm

end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z : V} {P Q R T S U : Set V} {e σ : V ≃ V}

omit [Fintype V] in
lemma Frame.Cap.send (l : A.Cap P z d) (p : A.Deep k P) (q : B.Deep k Q)
    (m : Marginal A B) (ab : A.a ≠ A.b) :
    ∃ u c, B.Cap Q u c ∧ (B.g.Adj B.b c ↔ A.g.Adj A.b d) := by
  obtain ⟨f,fa,fb,g⟩ := m
  have i : f '' A.out = B.out := by rw [out,out,away_image,fa,fb]
  have u := p.image i (g.mono (fun _ h => h.1))
  have eq := q.only u.piece u.card
  have c : OnSet A.g B.g f P := g.mono (fun _ h => (p.piece.1.1 h).1)
  have b (x) (h : x ∈ P) : B.g.Adj B.b (f x) ↔ A.g.Adj A.b x := by
    rw [← fb]
    exact g _ ab.symm _ (p.piece.1.1 h).1
  rw [← eq]
  refine ⟨f z,f d,⟨Set.mem_image_of_mem _ l.leaf,Set.mem_image_of_mem _ l.stem,
    (b _ l.leaf).mpr l.hook,(c _ l.leaf _ l.stem).mpr l.twig,?_,?_⟩,b _ l.stem⟩
  · rintro _ ⟨x,hx,rfl⟩ h
    exact congrArg f (l.inner _ hx ((c _ l.leaf _ hx).mp h))
  rintro _ ⟨x,hx,rfl⟩ h
  exact (l.outer _ hx ((b _ hx).mp h)).imp (congrArg f) (congrArg f)

omit [Fintype V] in
lemma Frame.Cap.single (l : A.Cap P z d) (h : ¬ A.g.Adj A.b d) : A.Only P z :=
  ⟨l.leaf,fun _ i => ⟨fun g => (l.outer _ i g).resolve_right (fun f => h (f ▸ g)),
    fun t => t.symm ▸ l.hook⟩⟩

lemma Frame.Slide.force (l : A.Slide B v y P Q e z d) (r : A.flip.Cap P x c)
    (p : A.Deep k P) (q : B.Deep k Q) (j : Anchored A B σ)
    (h : 4 ≤ P.ncard) (high : NearHigh A.g) (m : Narrow A.g A.a A.b {v,y}) :
    A.g.Adj A.a c := by
  by_contra n
  have hv : v ∈ A.out := m.closed.1 (Or.inl rfl)
  have nd : ¬ A.g.Adj A.a d := (l.cap.apart r p.piece h j.links.ca).2
  have ab : ¬ A.g.Adj A.a A.b := by
    intro f
    apply nd
    apply (l.card _ hv.1.symm _ (fun w => l.apart (Or.inl w))).mp
    rcases l.pole with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]; exact j.sameEdge.mpr f
    rw [a,b]; exact (j.sameEdge.mpr f).symm
  obtain ⟨u,y',cap,eq⟩ := r.send p.flip q.flip j.two j.links.ab.symm
  have s := cap.single (fun g => n (eq.mp g))
  obtain ⟨t,g,f⟩ := high A.a
  have to' : t ∈ A.out := ⟨g.ne',fun i => ab (i ▸ g)⟩
  have nt : t ∉ P := by
    intro o
    have tx : t = x := ((r.single n).2 _ o).mp g
    subst t
    have bx : ¬ A.g.Adj A.b x := (r.apart (A := A.flip) l.cap p.flip.piece h j.links.ca).1
    have low : (A.g.neighborSet x).ncard ≤ 2 := by
      have all (u) (a : A.g.Adj x u) (w : u ≠ A.a) :=
        p.piece.1.2 _ o _ ⟨w,fun y => bx (y ▸ a.symm)⟩ a
      exact degree_two_bound A.a (fun y a i u h w =>
        (r.inner _ (all y a i) a).trans (r.inner _ (all u h w) h).symm)
    omega
  have ty : t ∉ ({v,y} : Set V) := by
    intro i
    have := narrow_degrees _ _ _ _ m t i
    omega
  have tq := l.side t to' nt ty
  have ev : t ≠ v := fun i => ty (Or.inl i)
  have ta := (l.card _ hv.1.symm _ ev).mpr g
  have one : ∀ i ∈ Q, ∀ k ∈ Q, B.g.Adj (e t) i → B.g.Adj (e t) k → i = k := by
    have v1 (L : Frame V) (h1 : L.g = B.g) (h2 : e A.a = L.b)
        {a b} (j : L.Cap Q a b) (s : L.Only Q a) :
        ∀ i ∈ Q, ∀ k ∈ Q, B.g.Adj (e t) i → B.g.Adj (e t) k → i = k := by
      have u := (s.2 _ tq).mp (by rw [h1,← h2]; exact ta)
      rw [u,← h1]
      exact fun _ x _ y w g => (j.inner _ x w).trans (j.inner _ y g).symm
    rcases l.pole with ⟨a,_⟩|⟨a,b⟩
    · exact v1 B.flip rfl a cap s
    have db : ¬ A.g.Adj A.b d := by
      intro bd
      have dv : d ≠ v := fun i => l.apart (Or.inl i)
      have bz : z ≠ v := fun i => l.apart
        (m.closed.2 _ (Or.inl i) _ (p.piece.1.1 l.cap.stem) l.cap.twig)
      have bo : e A.b ∈ B.out := l.pole.map_out j.links.ab.symm (p.piece.1.1 l.cap.stem).2.symm
      have inq := q.piece.1.2 _ l.back _ bo ((l.card _ bz _ hv.2.symm).mpr l.cap.hook.symm)
      have f := (l.card _ dv _ bz).mpr l.cap.twig.symm
      have i := (l.card _ dv _ hv.2.symm).mpr bd.symm
      rw [b] at f i
      exact l.cap.hook.ne (e.injective (((s.2 _ inq).mp i).trans ((s.2 _ l.back).mp f).symm))
    obtain ⟨a',b',bcap,eq⟩ := l.cap.send p q j.one j.links.ab
    exact v1 B rfl a bcap (bcap.single (fun h => db (eq.mp h)))
  have all (w) (a : A.g.Adj t w) (u : w ≠ A.a) : e w ∈ Q ∧ B.g.Adj (e t) (e w) := by
    have nv : w ≠ v := fun o => ty (m.closed.2 _ (Or.inl o) _ to' a.symm)
    have nd : w ≠ d := fun o => nt (p.piece.1.2 _ (o.symm ▸ l.cap.stem) _ to' a.symm)
    have f := (l.card _ ev _ nv).mpr a
    exact ⟨q.piece.1.2 _ tq _ (l.pole.map_out u nd) f,f⟩
  have le : (A.g.neighborSet t).ncard ≤ 2 := degree_two_bound A.a (fun y a u z h v =>
    e.injective (one _ (all _ a u).1 _ (all _ h v).1 (all _ a u).2 (all _ h v).2))
  omega

end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z : V} {P Q R T S U : Set V} {e σ : V ≃ V}

lemma Anchored.deep_pin (j : Anchored A B σ) (p : A.Deep k P)
    (n : Fintype.card V = 2*k+2) (lo : 2 ≤ k) (h : Thin A.g k A.out)
    (u : v ∈ P) (g : A.Good A.out v) (t : A.Bypass v)
    (m : Card A.g B.g v (σ v) e) :
    SamePair (e A.a) (e A.b) B.a B.b := by
  have s := m.thin (A := A) (B := B) rfl rfl (j.links.thin h)
  have w := j.outside g.1
  have ca : e.symm B.a ≠ v := fun i => w.1 (m.at_v.symm.trans (e.symm_apply_eq.mp i).symm)
  have cb : e.symm B.b ≠ v := fun i => w.2 (m.at_v.symm.trans (e.symm_apply_eq.mp i).symm)
  rcases lean_options n j.links.ab lo j.links.ca h g.1 g.2.2 t (e.symm.injective.ne j.links.cd)
      ca cb s with (⟨i,j⟩|⟨i,j⟩)|l|l
  · exact Or.inl ⟨e.eq_symm_apply.mp i,e.eq_symm_apply.mp j⟩
  · exact Or.inr ⟨e.eq_symm_apply.mp i,e.eq_symm_apply.mp j⟩
  · exact (p.held u l).elim
  exact (p.flip.held u l).elim

lemma Frame.Cap.good (l : A.Cap P z d) (o : A.g.Adj A.b d)
    (p : P ∈ pieces A.g A.out) (live : A.Live A.out) (i : ¬ A.g.Adj A.a z) :
    A.Good A.out z := by
  obtain ⟨x,hx,g⟩ := ((live.close p.1) _ l.leaf).1
  have b : d ∈ P \ {z} := ⟨l.stem,l.twig.ne'⟩
  refine piece_good p l.leaf live (connected_of_part b ?_) ⟨x,⟨part_sub hx,
    fun h => i (h ▸ g)⟩,g⟩ ⟨d,b,o⟩
  intro u hu
  obtain ⟨x,hx,a⟩ := part_contacts p.2 l.leaf hu.1 hu.2
  exact part_rev ((l.inner _ (part_sub hx).1 a) ▸ hx)

lemma Frame.Cap.rejoin (l : A.Cap P z d) (p : A.Deep k P) (q : B.Deep k Q)
    (i : ¬ A.g.Adj A.a z) (g : A.Good A.out z) (s : A.Links B σ)
    (r : B.Cap Q x c) (o : B.g.Adj B.b c) (n : 3 ≤ Fintype.card V)
    (m : Card A.g B.g z w e) (a : e A.a = B.a) (b : e A.b = B.b) :
    Nonempty (A.g ≃g B.g) := by
  have eq := (p.match_sides q l.leaf g m (Or.inl ⟨a,b⟩)).1
  have ok (y : V) (hy : y ∈ Q) (t : B.g.Adj B.b y) : y = e z ∨ y = e d := by
    by_cases f : y = w
    · exact Or.inl (f.trans m.at_v.symm)
    obtain ⟨u,hu,rfl⟩ := eq.symm.subset (show y ∈ Q \ {w} from ⟨hy,f⟩)
    rw [← b] at t
    exact Or.inr (congrArg e ((l.outer _ hu.1
      ((m.edges _ l.hook.ne _ hu.2).mp t)).resolve_left hu.2))
  have t : B.g.Adj (e z) (e d) ∧ B.g.Adj (e z) (e A.b) := by
    rw [b]
    rcases ok _ r.leaf r.hook with ix|ix <;> rcases ok _ r.stem o with ic|ic
    · exact (r.twig.ne (ix.trans ic.symm)).elim
    · rw [← ix,← ic]; exact ⟨r.twig,r.hook.symm⟩
    · rw [← ix,← ic]; exact ⟨r.twig.symm,o.symm⟩
    exact (r.twig.ne (ix.trans ic.symm)).elim
  have j (x) (h : A.g.Adj z x) : B.g.Adj (e z) (e x) := by
    by_cases u : x = A.b
    · rw [u]; exact t.2
    have v : x ≠ A.a := fun w => i (w ▸ h.symm)
    rw [l.inner _ (p.piece.1.2 _ l.leaf _ ⟨v,u⟩ h) h]
    exact t.1
  refine iso_of_subset n s.deck (e := e) ?_
  intro u v h
  by_cases i : u = z
  · subst u; exact j _ h
  by_cases k : v = z
  · subst v; exact (j _ h.symm).symm
  exact (m.edges _ i _ k).mpr h

theorem Anchored.even_two (j : Anchored A B σ) (lo : 2 ≤ k)
    (n : Fintype.card V = 2*k+2) (h : Thin A.g k A.out) (t : A.Tri)
    (l : A.Dense) (u : P ∈ pieces A.g A.out) (size : P.ncard = k)
    (low : ∀ x, 2 ≤ (B.g.neighborSet x).ncard)
    (m : Narrow A.g A.a A.b {v,y}) (vy : v ≠ y)
    (bv : A.g.Adj A.b v) (ay : A.g.Adj A.a y) (high : NearHigh A.g) :
    Nonempty (A.g ≃g B.g) := by
  by_contra no
  have p := l.deep n j.links.ab t u size
  obtain ⟨Q,q⟩ := p.opposite j.links
  have num : 4 ≤ P.ncard := by
    obtain ⟨w,hw,o⟩ := t _ _ u.1.1 u.1.1 u.2 u.2
    have r := part_piece A.g hw
    have := p.short _ r (fun i => o (Or.inl (i ▸ self_part _ hw)))
    have := l _ r
    omega
  have hf : Thin A.flip.g k A.flip.out := by rw [flip_out]; exact h
  have mf : Narrow A.flip.g A.flip.a A.flip.b {y,v} := by rw [Set.pair_comm]; exact m.flip
  obtain ⟨e,z,d,s⟩ := j.slide lo n h t p q low m vy bv ay no
  obtain ⟨f,x,c,r⟩ := j.flip.slide lo n hf t.rev p.flip q.flip low mf vy.symm ay bv no
  have a := s.force r.cap p q j num high m
  have b : A.g.Adj A.b d := r.force s.cap p.flip q.flip j.flip num high mf
  have na := (s.cap.apart r.cap u num j.links.ca).1
  have g := s.cap.good b u (live_of_bicon A j.links.ca j.links.ab) na
  obtain ⟨i,s',t'⟩ := j.links.cards z
  have k' : Card A.g B.g z (σ z) i := ⟨s',t'⟩
  rcases j.deep_pin p n lo h s.cap.leaf g (g.bypass t) k' with ⟨m1,m2⟩|⟨m1,m2⟩
  · obtain ⟨_,_,w,hb⟩ := s.cap.send p q j.one j.links.ab
    exact no (s.cap.rejoin p q na g j.links w (hb.mpr b) (by omega) k' m1 m2)
  obtain ⟨_,_,w,ha⟩ := r.cap.send p.flip q.flip j.two j.links.ab.symm
  have jf : A.Links B.flip σ :=
    ⟨j.links.ca,j.links.cb,j.links.ab,j.links.cd.symm,by rw [flip_out]; exact j.links.same,j.links.cards⟩
  exact no (s.cap.rejoin (B := B.flip) p q.flip na g jf w (ha.mpr a) (by omega) k' m1 m2)

end OMA.Poles

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

private def Similar (A : Frame V) (P : Set V) (B : Frame V) (Q : Set V) :=
  ∃ e, (A.stamp P).Matches (B.stamp Q) e ∨ (A.stamp P).Matches (B.flip.stamp Q) e

omit [Fintype V] in
lemma Similar.symm (s : A.Similar P B Q) : B.Similar Q A P := by
  obtain ⟨e,h|h⟩ := s
  · exact ⟨_,Or.inl h.inv⟩
  exact ⟨_,Or.inr h.inv.rev⟩

omit [Fintype V] in
lemma Similar.rev (s : A.Similar P B Q) : A.Similar P B.flip Q := by
  obtain ⟨e,h⟩ := s
  exact ⟨e,h.symm⟩

omit [Fintype V] in
lemma Similar.flip (s : A.Similar P B Q) : A.flip.Similar P B Q :=
  s.symm.rev.symm

omit [Fintype V] in
lemma Similar.trans (s : A.Similar P B Q) (t : B.Similar Q C R) : A.Similar P C R := by
  obtain ⟨e,h|h⟩ := s <;> obtain ⟨f,g|g⟩ := t
  · exact ⟨_,Or.inl (h.trans g)⟩
  · exact ⟨_,Or.inr (h.trans g)⟩
  · exact ⟨_,Or.inr (h.trans g.rev)⟩
  exact ⟨_,Or.inl (h.trans g.rev)⟩

omit [Fintype V] in
lemma Similar.read {L M : List (Color V)} (s : A.Similar P B Q) (l : A.Read P L) (r : B.Read Q M) :
    SimilarWord L M := by
  obtain ⟨e,h|h⟩ := s
  · exact Or.inl (l.matches r h)
  exact Or.inr (l.matches r.rev h)

omit [Fintype V] in
lemma similar_card (m : Card A.g B.g v w e) (i : v ∈ A.out) (t : v ∉ P)
    (a : SamePair (e A.a) (e A.b) B.a B.b) (h : e '' P = Q) : A.Similar P B Q := by
  rcases a with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨e,Or.inl (stamped m i t a b h)⟩
  exact ⟨e,Or.inr (stamped (B := B.flip) m i t a b h)⟩

private structure Peak (A : Frame V) (k : ℕ) (P : Set V) : Prop where
  n : Fintype.card V = 2*k+2
  lo : 2 ≤ k
  ab : A.a ≠ A.b
  conn : Bicon A.g
  thin : Thin A.g k A.out
  tri : A.Tri
  p : P ∈ pieces A.g A.out
  size : P.ncard = k

private def rem (A : Frame V) (P : Set V) (v : V) := A.side P \ {v}

omit [Fintype V] in
lemma rem_flip (A : Frame V) (P : Set V) (v : V) : A.flip.rem P v = A.rem P v := by
  rw [rem,side,flip_out]; rfl

namespace Peak

lemma flip (p : A.Peak k P) : A.flip.Peak k P :=
  ⟨p.n,p.lo,p.ab.symm,p.conn,by rw [flip_out]; exact p.thin,p.tri.rev,
    by rw [flip_out]; exact p.p,p.size⟩

lemma live (p : A.Peak k P) : A.Live A.out := live_of_bicon _ p.conn p.ab

lemma total (p : A.Peak k P) : A.out.ncard = 2*k := by
  have f : A.out.ncard + 2 = Fintype.card V := away_count p.ab
  have := p.n
  omega

lemma unique (p : A.Peak k P) (s : S ∈ pieces A.g A.out) (h : S.ncard = k) : S = P := by
  by_contra n
  obtain ⟨x,hx,kx⟩ := p.tri _ _ p.p.1.1 s.1.1 p.p.2 s.2
  have i := Set.ncard_le_ncard (Set.insert_subset hx (Set.union_subset p.p.1.1 s.1.1))
  rw [Set.ncard_insert_of_notMem kx,Set.ncard_union_eq (piece_disjoint p.p s (Ne.symm n)),
    p.size,h,p.total] at i
  omega

lemma locate (p : A.Peak k P) (s : S ⊆ A.out) (c : (A.g.induce S).Connected)
    (h : S.ncard = k) : S = P := p.unique (cap_piece p.thin s c h) h

lemma image (p : A.Peak k P) (q : B.Peak k Q) (s : e '' A.out = B.out)
    (g : OnSet A.g B.g e A.out) : e '' P = Q :=
  q.locate ((Set.image_mono p.p.1.1).trans s.subset)
    ((g.mono p.p.1.1).iso.some.connected_iff.mp p.p.2)
    ((Set.ncard_image_of_injective _ e.injective).trans p.size)

lemma opposite (p : A.Peak k P) (j : A.Links B σ) : ∃ Q, B.Peak k Q := by
  obtain ⟨e,eq,h⟩ := j.same
  have r := (pieces_image h).1 p.p
  rw [eq] at r
  exact ⟨_,p.n,p.lo,j.cd,j.cb,j.thin p.thin,j.tri p.tri,r,
    (Set.ncard_image_of_injective _ e.injective).trans p.size⟩

lemma solo (p : A.Peak k P) (s : Narrow A.g A.a A.b {v}) : v ∈ A.side P := by
  refine ⟨s.closed.1 rfl,fun h => ?_⟩
  have i := piece_same p.p (show {v} ∈ pieces A.g A.out from ⟨s.closed,s.conn⟩) h rfl
  have u := p.size
  rw [i,Set.ncard_singleton] at u
  have := p.lo
  omega

lemma rest_size (p : A.Peak k P) (s : Narrow A.g A.a A.b {v}) :
    (A.rem P v).ncard + 1 = k := by
  have k := Set.ncard_sdiff_singleton_add_one (p.solo s) (Set.toFinite _)
  rw [show (A.side P).ncard = _ from Set.ncard_sdiff p.p.1.1,p.size,p.total] at k
  unfold rem
  omega

lemma half (p : A.Peak k P) (s : Narrow A.g A.a A.b {v}) : (A.rem P v).Nonempty :=
  (Set.ncard_pos (Set.toFinite _)).mp (by have := p.rest_size s; have := p.lo; omega)

lemma options (p : A.Peak k P) (q : B.Peak k Q) (m : Card A.g B.g v w e)
    (hv : v ∈ A.out) (hw : w ∈ B.out)
    (l : A.Live (A.out \ {v})) (t : A.Bypass v) :
    SamePair (e A.a) (e A.b) B.a B.b ∨ A.LeanTo k v (e.symm B.a) (e.symm B.b) ∨
    A.flip.LeanTo k v (e.symm B.a) (e.symm B.b) := by
  have ca : e.symm B.a ≠ v := fun i => hw.1 (m.at_v.symm.trans (e.symm_apply_eq.mp i).symm)
  have cb : e.symm B.b ≠ v := fun i => hw.2 (m.at_v.symm.trans (e.symm_apply_eq.mp i).symm)
  apply Or.imp_left _ (lean_options p.n p.ab p.lo p.conn p.thin hv l t
    (e.symm.injective.ne q.ab) ca cb (m.thin (A := A) (B := B) rfl rfl q.thin))
  rintro (⟨i,j⟩ | ⟨i,j⟩)
  · exact Or.inl ⟨e.eq_symm_apply.mp i,e.eq_symm_apply.mp j⟩
  exact Or.inr ⟨e.eq_symm_apply.mp i,e.eq_symm_apply.mp j⟩

lemma pin (p : A.Peak k P) (q : B.Peak k Q) (m : Card A.g B.g v w e)
    (hv : v ∈ P) (hw : w ∈ B.out) (g : A.Good A.out v) :
    SamePair (e A.a) (e A.b) B.a B.b := by
  rcases p.options q m g.1 hw g.2.2 (g.bypass p.tri) with i|⟨_,_,_,l,_⟩|⟨_,_,_,l,_⟩
  · exact i
  · exact (l.outside ((p.unique l.piece l.size).symm ▸ hv)).elim
  exact (l.outside ((p.flip.unique l.piece l.size).symm ▸ hv)).elim

lemma avoid (p : A.Peak k P) (q : B.Peak k Q) (m : Card A.g B.g v w e)
    (t : SamePair (e A.a) (e A.b) B.a B.b) (i : v ∉ P) : e '' P = Q := by
  exact q.locate ((Set.image_mono p.p.1.1).trans (mapped_out t).subset)
    ((m.edges.mono (show P ⊆ {x | x ≠ v} from fun _ t r => i (r ▸ t))).iso.some.connected_iff.mp
      p.p.2) ((Set.ncard_image_of_injective _ e.injective).trans p.size)

end Peak
end OMA.Poles.Frame

namespace OMA.Poles.Frame
open Classical

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

omit [Fintype V] in
lemma solo_iff (s : Narrow A.g A.a A.b {v}) (x : V) :
    A.g.Adj v x ↔ x = A.a ∨ x = A.b := by
  refine ⟨fun g => ?_,?_⟩
  · by_contra! f
    exact g.ne' (s.closed.2 _ rfl _ f g)
  rintro (rfl|rfl)
  · exact s.solo.1.symm
  exact s.solo.2.symm

omit [Fintype V] in
lemma swap_solo (s : Narrow A.g A.a A.b {v}) (t : Narrow A.g A.a A.b {w}) :
    (Equiv.swap v w) A.a = A.a ∧ (Equiv.swap v w) A.b = A.b ∧
    OnSet A.g A.g (Equiv.swap v w) Set.univ := by
  have i : v ∈ A.out := s.closed.1 rfl
  have j : w ∈ A.out := t.closed.1 rfl
  have a := Equiv.swap_apply_of_ne_of_ne i.1.symm j.1.symm
  have b := Equiv.swap_apply_of_ne_of_ne i.2.symm j.2.symm
  refine ⟨a,b,fun x _ y _ => ?_⟩
  have u (x y) : A.g.Adj (Equiv.swap v w x) y ↔ A.g.Adj x y := by
    by_cases f : x = v
    · rw [f,Equiv.swap_apply_left,solo_iff (A := A) s,solo_iff (A := A) t]
    by_cases l : x = w
    · rw [l,Equiv.swap_apply_right,solo_iff (A := A) s,solo_iff (A := A) t]
    rw [Equiv.swap_apply_of_ne_of_ne f l]
  rw [u,A.g.adj_comm,A.g.adj_comm x y,u]

lemma Peak.change (p : A.Peak k P) (s : Narrow A.g A.a A.b {v}) (t : Narrow A.g A.a A.b {w}) :
    (A.stamp (A.rem P v)).Matches (A.stamp (A.rem P w)) (Equiv.swap v w) := by
  obtain ⟨a,b,g⟩ := swap_solo (A := A) s t
  refine ⟨a,b,?_,g.mono (Set.subset_univ _)⟩
  have m : Equiv.swap v w '' A.out = A.out := by rw [out,away_image,a,b]
  change Equiv.swap v w '' (A.side P \ {v}) = A.side P \ {w}
  unfold side
  rw [Set.image_sdiff (Equiv.swap _ _).injective,Set.image_sdiff (Equiv.swap _ _).injective,
    m,p.image p m (g.mono (Set.subset_univ _)),Set.image_singleton,Equiv.swap_apply_left]

lemma Peak.cancel (p : A.Peak k P) (q : B.Peak k Q)
    (s : Narrow A.g A.a A.b {v}) (r : Narrow B.g B.a B.b {w})
    (i : (A.stamp (A.side P)).Matches (B.stamp (B.side Q)) e) :
    ∃ f, (A.stamp (A.rem P v)).Matches (B.stamp (B.rem Q w)) f := by
  have eq : e '' A.side P = B.side Q := i.2.2.1
  have l : {v} ∈ pieces A.g (A.side P) :=
    ⟨⟨Set.singleton_subset_iff.mpr (p.solo s),fun _ m _ h => s.closed.2 _ m _ h.1⟩,s.conn⟩
  have u := (pieces_image (stamp_fits i).edges).1 l
  rw [eq,Set.image_singleton] at u
  have z : e v ∈ B.side Q := u.1.1 rfl
  have g : Narrow B.g B.a B.b {e v} := by
    apply singleton q.live z.1
    intro x h a
    exact a.ne' (u.1.2 _ rfl _ ((side_closed _ q.p).2 _ z _ h a) a)
  have t : (A.stamp (A.rem P v)).Matches (B.stamp (B.rem Q (e v))) e := by
    refine ⟨i.1,i.2.1,?_,i.2.2.2.mono (Set.union_subset_union Set.Subset.rfl Set.sdiff_subset)⟩
    change e '' (A.side P \ {v}) = B.side Q \ {e v}
    rw [Set.image_sdiff e.injective,eq,Set.image_singleton]
  exact ⟨_,t.trans (q.change g r)⟩

lemma Peak.remap (p : A.Peak k P) (q : B.Peak k Q)
    (s : Narrow A.g A.a A.b {v}) (r : Narrow B.g B.a B.b {w})
    (i : A.Similar (A.side P) B (B.side Q)) :
    A.Similar (A.rem P v) B (B.rem Q w) := by
  obtain ⟨e,h|h⟩ := i
  · obtain ⟨f,l⟩ := p.cancel q s r h
    exact ⟨_,Or.inl l⟩
  have u : (A.stamp (A.side P)).Matches (B.flip.stamp (B.flip.side Q)) e := by
    unfold side
    rw [flip_out]; exact h
  obtain ⟨f,l⟩ := p.cancel q.flip s r.flip u
  rw [rem_flip] at l
  exact ⟨_,Or.inr l⟩

omit [Fintype V] in
lemma Similar.transfer (l : A.Similar P B Q) (a : A.Live A.out) (b : B.Live B.out)
    (p : P ∈ pieces A.g A.out) (q : Q ∈ pieces B.g B.out) (i : x ∈ P) (g : A.Good A.out x) :
    ∃ y ∈ Q, B.Good B.out y ∧ A.Similar (P \ {x}) B (Q \ {y}) := by
  have get {e : V ≃ V} {C : Frame V} (c : C.Live C.out) (r : Q ∈ pieces C.g C.out)
      (m : (A.stamp P).Matches (C.stamp Q) e) :
      e x ∈ Q ∧ C.Good C.out (e x) ∧ (A.stamp (P \ {x})).Matches (C.stamp (Q \ {e x})) e := by
    have eq : e '' P = Q := m.2.2.1
    have t := eq.subset (Set.mem_image_of_mem _ i)
    have f := ((good_closed a p.1 i).mpr g).image (stamp_fits m)
    rw [eq] at f
    refine ⟨t,(good_closed c r.1 t).mp f,m.1,m.2.1,?_,
      m.2.2.2.mono (Set.union_subset_union Set.Subset.rfl Set.sdiff_subset)⟩
    change e '' (P \ {x}) = Q \ {e x}
    rw [Set.image_sdiff e.injective,eq,Set.image_singleton]
  obtain ⟨d,h|h⟩ := l
  · obtain ⟨r,m,j⟩ := get (e := d) b q h
    exact ⟨_,r,m,_,Or.inl j⟩
  obtain ⟨r,m,j⟩ := get (e := d) (C := B.flip) (by rw [flip_out]; exact b.rev)
    (by rw [flip_out]; exact q) h
  rw [flip_out] at m
  exact ⟨_,r,m.rev,_,Or.inr j⟩

end OMA.Poles.Frame

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

lemma Paired.good (p : A.Paired B v w) (j : A.Links B σ) (g : A.Good A.out v) :
    B.Good B.out w := by
  obtain ⟨e,eq,h⟩ := j.same
  have r : blocksCount A.g A.out = blocksCount B.g B.out := by rw [blocks_image h,eq]
  obtain ⟨f,t|t⟩ := p
  · exact t.move_good r g
  have s := t.move_good (by rw [flip_out]; exact r) g
  rw [flip_out] at s
  exact s.rev

omit [Fintype V] in
lemma pair_inv (t : SamePair (e A.a) (e A.b) B.a B.b) :
    SamePair (e.symm B.a) (e.symm B.b) A.a A.b := by
  rcases t with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨e.symm_apply_eq.mpr a.symm,e.symm_apply_eq.mpr b.symm⟩
  exact Or.inr ⟨e.symm_apply_eq.mpr b.symm,e.symm_apply_eq.mpr a.symm⟩

namespace Peak

lemma good (p : A.Peak k P) (l : 3 ≤ k) (h : NearHigh A.g) :
    ∃ x ∈ P, A.Good A.out x := by
  by_contra! i
  have m := narrow p.live p.p i
  obtain ⟨x,hx,g⟩ := m.left
  obtain ⟨y,hy,w⟩ := m.right
  have b := p.size
  rw [m.ends h hx g hy w] at b
  have := Set.ncard_insert_le x ({y} : Set V)
  rw [Set.ncard_singleton] at this
  omega

lemma trade (p : A.Peak k P) (q : B.Peak k Q) (j : Anchored A B σ)
    (l : 3 ≤ k) (s : Narrow A.g A.a A.b {v}) (r : Narrow B.g B.a B.b {w})
    (n : ¬ A.Similar (A.rem P v) B (B.rem Q w)) (i : x ∈ P) (g : A.Good A.out x) :
    A.Similar (P \ {x}) B (B.rem Q w) := by
  obtain ⟨e,z,h⟩ := j.links.cards x
  have m : Card A.g B.g x (σ x) e := ⟨z,h⟩
  have t := p.pin q m i (j.outside g.1) g
  have b := (from_unordered g.1 h z t).1.good j.links g
  have y : σ x ∈ Q := by
    by_contra u
    obtain ⟨d,hd,dx⟩ := (q.avoid p m.inverse (pair_inv t) u).symm.subset i
    exact u (((e.symm_apply_eq.mp dx).trans z) ▸ hd)
  have eq : e '' (A.out \ {x}) = B.out \ {σ x} := by
    rw [Set.image_sdiff e.injective,mapped_out t,Set.image_singleton,z]
  have im := (pieces_image (h.mono (show A.out \ {x} ⊆ {u | u ≠ x} from fun _ h => h.2))).1
    (g.2.1.piece g.1 p.p)
  rw [eq] at im
  have ne : e '' (P \ {x}) ≠ Q \ {σ x} := by
    intro f
    have a : e '' P = Q := by
      have v : P = insert x (P \ {x}) := by ext d; by_cases e : d = x <;> simp [e,i]
      rw [v,Set.image_insert_eq,f,z]
      ext d
      by_cases w : d = σ x <;> simp [w,y]
    apply n
    apply p.remap q s r
    apply similar_card m g.1 (fun k => k.2 i) t
    rw [side,side,Set.image_sdiff e.injective,mapped_out t,a]
  have di := piece_disjoint im (b.2.1.piece b.1 q.p) ne
  have size : (e '' (P \ {x})).ncard + 1 = k := by
    rw [Set.ncard_image_of_injective _ e.injective,Set.ncard_sdiff_singleton_add_one i
      (Set.toFinite _),p.size]
  have u : w ∉ e '' (P \ {x}) := by
    intro f
    have v : e '' (P \ {x}) ⊆ {w} := (component_in im.2 (im.1.1.trans Set.sdiff_subset) f).trans
      (r.closed.step (Set.mem_singleton w))
    have j := Set.ncard_le_ncard v
    rw [Set.ncard_singleton] at j
    omega
  have t' : e '' (P \ {x}) ⊆ B.rem Q w := by
    intro d hd
    have z := im.1.1 hd
    exact ⟨⟨z.1,fun i => Set.disjoint_left.mp di hd ⟨i,z.2⟩⟩,fun j => u (j ▸ hd)⟩
  have := q.rest_size r
  exact similar_card m g.1 (fun k => k.2 rfl) t (Set.eq_of_subset_of_ncard_le t' (by omega))

lemma matched_rem (p : A.Peak k P) (q : B.Peak k Q) (j : Anchored A B σ)
    (l : 3 ≤ k) (s : Narrow A.g A.a A.b {v}) (r : Narrow B.g B.a B.b {w})
    (h : NearHigh A.g) (t : A.Similar P B Q) :
    A.Similar (A.rem P v) B (B.rem Q w) := by
  by_contra o
  obtain ⟨x,hx,g⟩ := p.good l h
  obtain ⟨y,hy,f,m⟩ := t.transfer p.live q.live p.p q.p hx g
  have u := p.trade q j l s r o hx g
  have w := q.trade p j.symm l r s (fun e => o e.symm) hy f
  exact o (w.symm.trans (m.symm.trans u))

end Peak
end OMA.Poles.Frame

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

private structure Tilt (A B : Frame V) (k : ℕ) (v w : V) (e : V ≃ V) (P Q : Set V) : Prop where
  card : Card A.g B.g v w e
  pole : e A.a = B.a
  p : A.Peak k P
  q : B.Peak k Q
  hv : v ∈ A.side P
  hw : w ∈ B.side Q
  tip : A.Only P (e.symm B.b)
  top : B.Only Q (e A.b)
  lr : e '' (A.side P \ {v}) = Q \ {e A.b}
  rl : e '' (P \ {e.symm B.b}) = B.side Q \ {w}

lemma Tilt.symm (s : Tilt A B k v w e P Q) : Tilt B A k w v e.symm Q P := by
  refine ⟨s.card.inverse, e.symm_apply_eq.mpr s.pole.symm,s.q,s.p,s.hw,s.hv,?_,s.tip,?_,?_⟩
  · exact s.top
  · rw [← s.rl]; simp
  rw [Equiv.symm_symm,← s.lr]; simp

lemma Tilt.openLeft (s : Tilt A B k v w e P Q) :
    Q = insert (e A.b) (e '' (A.side P \ {v})) := by
  rw [s.lr]
  ext x
  simp only [Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff]
  by_cases h : x = e A.b
  · subst x; exact iff_of_true s.top.1 (Or.inl rfl)
  simp [h]

lemma Peak.tilt (p : A.Peak k P) (q : B.Peak k Q)
    (l : A.Leaning k v (e.symm B.b) P R)
    (hv : v ∈ A.out) (hw : w ∈ B.out)
    (m : Card A.g B.g v w e) (u : e A.a = B.a) :
    Tilt A B k v w e P Q := by
  have t := q.thin
  have ab := p.ab
  let d := e.symm B.b
  have eb : e d = B.b := e.apply_symm_apply _
  have dp : d ∈ P := l.single.1
  have bd : A.g.Adj A.b d := (l.single.2 _ dp).mpr rfl
  have bn : e A.b ∈ B.out :=
    ⟨by rw [← u]; exact e.injective.ne ab.symm,by rw [← eb]; exact e.injective.ne bd.ne⟩
  have j : e '' R = part B.g (B.out \ {w}) (e A.b) := by
    rw [l.across,part_image (m.edges.mono
      (show rest A.a d v ⊆ {x | x ≠ v} from fun _ h => h.2)),CardRest m u eb]
  have eQ : e '' R = Q := by
    rw [j]
    have x : e A.b ∈ B.out \ {w} := ⟨bn,fun i => hv.2 (e.injective (m.at_v.trans i.symm))⟩
    apply q.locate (part_sub.trans Set.sdiff_subset) (part_conn _ x)
    rw [← j,Set.ncard_image_of_injective _ e.injective,l.count]
  subst Q
  let Q := e '' R
  have qc : Q.ncard = k := (Set.ncard_image_of_injective _ e.injective).trans l.count
  have eq : Q = part B.g B.out (e A.b) := by
    apply Set.eq_of_subset_of_ncard_le _ ((t.part_le _).trans_eq qc.symm)
    rw [show Q = _ from j]
    exact part_mono _ _ Set.sdiff_subset
  have bp : e A.b ∈ Q := eq.symm ▸ self_part _ bn
  have wn : w ∉ Q := by rw [show Q = _ from j]; exact fun i => (part_sub i).2 rfl
  have side_eq : e '' (A.side P \ {v}) = Q \ {e A.b} := by
    change _ = (e '' R) \ {e A.b}
    rw [l.shape,Set.image_insert_eq]
    ext z
    obtain ⟨x,rfl⟩ := e.surjective z
    have f (T : Set V) : e x ∈ e '' T ↔ x ∈ T := by simp
    simp only [side,f,Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff,e.injective.eq_iff]
    have m : x ∈ A.out → x ≠ A.b := fun r => r.2
    tauto
  refine ⟨m,u,p,q,l.in_side hv,⟨hw,wn⟩,
    l.single,⟨bp,?_⟩,side_eq,?_⟩
  · intro y hy
    constructor
    · intro g
      by_contra ne
      obtain ⟨z,hz,rfl⟩ := side_eq.symm.subset (show y ∈ Q \ {e A.b} from ⟨hy,ne⟩)
      rw [← eb] at g
      exact hz.1.2 (l.piece.1.2 _ dp _ hz.1.1
        ((m.edges d (fun f => l.outside (f ▸ dp)) z hz.2).mp g))
    intro f
    rw [f,← eb]
    exact (m.edges d (fun k => l.outside (k ▸ dp)) A.b hv.2.symm).mpr bd.symm
  ext z
  obtain ⟨x,rfl⟩ := e.surjective z
  have f (T : Set V) : e x ∈ e '' T ↔ x ∈ T := by simp
  change e x ∈ e '' (P \ {d}) ↔ e x ∈ (Away B.a B.b \ e '' R) \ {w}
  rw [l.shape,← u,← eb,← m.at_v]
  simp only [f,Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff,Away,Set.mem_ofPred_eq,
    Frame.out,ne_eq,e.injective.eq_iff]
  have xp : x ∈ P → x ≠ A.a ∧ x ≠ A.b := fun i => l.piece.1.1 i
  have xv : x ∈ P → x ≠ v := by rintro h rfl; exact l.outside h
  tauto

end OMA.Poles.Frame

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}
open Classical

lemma Peak.fold (p : A.Peak k P) (s : Narrow A.g A.a A.b {v}) (u : Test V) :
    A.total A.out u = A.total P u + (A.total {v} u + A.total (A.rem P v) u) := by
  have t : {v} ∈ pieces A.g (A.side P) :=
    ⟨⟨Set.singleton_subset_iff.mpr (p.solo s),fun _ m _ h => s.closed.2 _ m _ h.1⟩,s.conn⟩
  exact (piece_split A p.p u).trans (congrArg _ (piece_split A t u))

lemma Peak.glue (p : A.Peak k P) (q : B.Peak k Q)
    (s : Narrow A.g A.a A.b {v}) (r : Narrow B.g B.a B.b {w})
    (i : (A.stamp P).Matches (B.stamp Q) e)
    (h : (A.stamp (A.rem P v)).Matches (B.stamp (B.rem Q w)) f) :
    Nonempty (A.g ≃g B.g) := by
  have eq : B.g.Adj B.a B.b ↔ A.g.Adj A.a A.b := by
    rw [← (show e A.a = B.a from i.1),← (show e A.b = B.b from i.2.1)]
    exact i.2.2.2 _ (Or.inl (Or.inl rfl)) _ (Or.inl (Or.inr rfl))
  have j : A.Copy P B Q := ⟨_,i.2.2.1,stamp_fits i⟩
  have m : A.Copy (A.rem P v) B (B.rem Q w) := ⟨_,h.2.2.1,stamp_fits h⟩
  have n : A.Copy {v} B {w} := by
    refine ⟨Equiv.swap v w,by simp,?_,?_,?_⟩
    · rintro _ rfl _ rfl; simp
    · rintro _ rfl; rw [Equiv.swap_apply_left]; exact iff_of_true r.solo.1 s.solo.1
    rintro _ rfl; rw [Equiv.swap_apply_left]; exact iff_of_true r.solo.2 s.solo.2
  apply iso_of_totals p.ab q.ab eq
  intro u
  rw [p.fold s,q.fold r,j.total_eq,m.total_eq,n.total_eq]

lemma Tilt.turn_left (t : Tilt A B k v w e P Q) :
    (A.stamp (A.rem P v)).Matches ((B.turn (e A.b)).stamp (Q \ {e A.b})) e :=
  stamped t.card t.hv.1 (fun i => i.2 rfl) t.pole rfl t.lr

lemma Tilt.turn_right (t : Tilt A B k v w e P Q) :
    ((A.turn (e.symm B.b)).stamp (P \ {e.symm B.b})).Matches (B.stamp (B.rem Q w)) e :=
  t.symm.turn_left.inv

lemma Tilt.top_iso (t : Tilt A B k v w e P Q)
    (m : (A.stamp (A.rem P v)).Matches (B.stamp (B.rem Q w)) f) :
    ∃ g, (A.stamp P).Matches (B.stamp Q) g := by
  obtain ⟨g,h⟩ := t.tip.mirror t.p.p t.p.ab (T := A.rem P v) Set.sdiff_subset
    (m.trans t.turn_right.inv)
  have bp : e (e.symm B.b) = B.b := e.apply_symm_apply _
  have i : v ∈ (A.turn (e.symm B.b)).out :=
    ⟨t.hv.1.1,fun a => t.hv.2 (a.symm ▸ t.tip.1)⟩
  have n : v ∉ insert A.b (A.rem P v) := fun h => h.elim t.hv.1.2 (fun f => f.2 rfl)
  have sub : e '' insert A.b (A.rem P v) = Q := by rw [Set.image_insert_eq]; exact t.openLeft.symm
  exact ⟨_,h.trans (stamped (A := A.turn (e.symm B.b)) (B := B) t.card i n t.pole bp sub)⟩

lemma Tilt.strip (t : Tilt A B k v w e P Q)
    (m : (A.stamp P).Matches (B.stamp Q) f) :
    ∃ g, (A.stamp (A.rem P v)).Matches (B.stamp (B.rem Q w)) g := by
  have d := t.tip.1
  have i : f '' P = Q := m.2.2.1
  have j : f (e.symm B.b) = e A.b := (t.top.2 _ (i.subset (Set.mem_image_of_mem _ d))).mp
    (((stamp_fits m).right _ d).mpr ((t.tip.2 _ d).mpr rfl))
  have h : ((A.turn (e.symm B.b)).stamp (P \ {e.symm B.b})).Matches
      ((B.turn (e A.b)).stamp (Q \ {e A.b})) f := by
    refine ⟨m.1,j,?_,m.2.2.2.mono ?_⟩
    · change f '' (P \ {e.symm B.b}) = Q \ {e A.b}
      rw [Set.image_sdiff f.injective,i,Set.image_singleton,j]
    rintro _ ((k|k)|k)
    · exact Or.inl (Or.inl k)
    · exact Or.inr ((show _ = e.symm B.b from k).symm ▸ d)
    exact Or.inr k.1
  exact ⟨_,(t.turn_left.trans h.inv).trans t.turn_right⟩

lemma Tilt.combine (t : Tilt A B k v w e P Q)
    (s : Narrow A.g A.a A.b {v}) (r : Narrow B.g B.a B.b {w})
    (h : A.Similar P B Q) (i : A.Similar (A.rem P v) B (B.rem Q w)) :
    Nonempty (A.g ≃g B.g) := by
  obtain ⟨g,h|h⟩ := h
  · exact t.p.glue t.q s r h (t.strip h).choose_spec
  obtain ⟨f,i|i⟩ := i
  · exact t.p.glue t.q s r (t.top_iso i).choose_spec i
  exact t.p.glue (B := B.flip) (f := f) t.q.flip s r.flip h (by rw [rem_flip]; exact i)

end OMA.Poles.Frame

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

lemma Peak.marginal (p : A.Peak k P) (q : B.Peak k Q) (m : Marginal A B) :
    ∃ f : V ≃ V, f '' P = Q ∧ f '' A.side P = B.side Q ∧ OnSet A.g B.g f A.out ∧
      ∀ x ∈ A.out, B.g.Adj B.b (f x) ↔ A.g.Adj A.b x := by
  obtain ⟨f,a,b,g⟩ := m
  have i : f '' A.out = B.out := by rw [out,out,away_image,a,b]
  have o := g.mono (show A.out ⊆ {x | x ≠ A.a} from fun _ h => h.1)
  have r := p.image q i o
  refine ⟨f,r,by rw [side,side,Set.image_sdiff f.injective,i,r],o,?_⟩
  intro x h
  rw [← b]
  exact g _ p.ab.symm _ h.1

lemma Peak.only_map (p : A.Peak k P) (q : B.Peak k Q) (m : Marginal A B)
    (o : A.Only P x) : ∃ y, B.Only Q y := by
  obtain ⟨f,i,_,_,g⟩ := p.marginal q m
  refine ⟨f x,i.subset (Set.mem_image_of_mem _ o.1),fun y hy => ?_⟩
  obtain ⟨z,hz,rfl⟩ := i.symm.subset hy
  rw [g _ (p.p.1.1 hz),o.2 z hz,f.injective.eq_iff]

lemma Peak.solo_lt (p : A.Peak k P) (s : Narrow A.g A.a A.b {v}) :
    blocksCount A.g (A.rem P v) < blocksCount A.g (A.side P) := by
  unfold blocksCount
  refine Set.ncard_lt_ncard ?_
  constructor
  · intro R h
    change ClosedIn _ (A.rem P v) R at h
    refine ⟨h.1.trans Set.sdiff_subset,fun x i y j a => h.2 x i y ⟨j,fun f => ?_⟩ a⟩
    exact (h.1 i).2 (s.closed.2 _ f _ (h.1 i).1.1 a.symm)
  intro i
  have z : ClosedIn A.g (A.side P) {v} :=
    ⟨Set.singleton_subset_iff.mpr (p.solo s),fun _ h _ k => s.closed.2 _ h _ k.1⟩
  have t : ClosedIn A.g (A.rem P v) {v} := i z
  exact (t.1 rfl).2 rfl

lemma Peak.fewer (p : A.Peak k P) (i : x ∈ A.side P)
    (h : blocksCount A.g (A.rem P x) < blocksCount A.g (A.side P)) :
    Narrow A.g A.a A.b {x} := by
  apply singleton p.live i.1
  intro y j a
  have n : ∃ z ∈ A.side P, A.g.Adj x z := ⟨y,(side_closed _ p.p).2 _ i _ j a,a⟩
  apply h.not_ge
  unfold blocksCount
  refine Set.ncard_le_ncard_of_injOn (fun S => S \ {x}) (fun _ hs => ClosedIn.cut hs _) ?_
  exact fun _ u _ v m => erase_inj n u v m

lemma Tilt.solo (t : Tilt A B k v w e P Q) (s : Narrow A.g A.a A.b {v})
    (j : Anchored A B σ ∨ Anchored A B.flip σ) :
    Narrow B.g B.a B.b {w} := by
  rcases j with j|j
  · obtain ⟨f,hp,hs,h,i⟩ := t.p.marginal t.q j.one
    have f1 : f (e.symm B.b) = e A.b := (t.top.2 _
      (hp.subset (Set.mem_image_of_mem _ t.tip.1))).mp
      ((i _ (t.p.p.1.1 t.tip.1)).mpr ((t.tip.2 _ t.tip.1).mpr rfl))
    have m := blocks_image (h.mono (show A.side P ⊆ A.out from Set.sdiff_subset))
    rw [hs] at m
    have d := blocks_image (h.mono (show P \ {e.symm B.b} ⊆ A.out from
      Set.sdiff_subset.trans t.p.p.1.1))
    rw [Set.image_sdiff f.injective,hp,Set.image_singleton,f1] at d
    have l := blocks_image (t.card.edges.mono (show A.rem P v ⊆ {x | x ≠ v} from fun _ k => k.2))
    have r := blocks_image (t.card.edges.mono (show P \ {e.symm B.b} ⊆ {x | x ≠ v} from
      fun _ k z => t.hv.2 (z ▸ k.1)))
    have lr : e '' A.rem P v = Q \ {e A.b} := t.lr
    rw [lr,← d] at l
    rw [t.rl] at r
    apply t.q.fewer t.hw
    rw [rem,← r,← l,← m]
    exact t.p.solo_lt s
  obtain ⟨d,hd⟩ := t.q.only_map t.p.flip j.symm.flip.one t.top
  have c := (t.tip.single_rest hd t.p.p t.p.conn (t.p.size.symm ▸ t.p.lo)).1
  have dd := (t.card.edges.mono (show P \ {e.symm B.b} ⊆ {x | x ≠ v} from
    fun _ k z => t.hv.2 (z ▸ k.1))).iso.some.connected_iff.mp c
  rw [t.rl] at dd
  apply singleton t.q.live t.hw.1
  intro z hz g
  have a := (side_closed _ t.q.p).2 _ t.hw _ hz g
  have r : z ∈ B.side Q \ {w} := ⟨a,g.ne'⟩
  have sub : B.side Q ⊆ part B.g B.out z := by
    intro y i
    by_cases k : y = w
    · subst y; exact part_edge (self_part _ hz) t.hw.1 g.symm
    exact component_in dd (Set.sdiff_subset.trans Set.sdiff_subset) r ⟨i,k⟩
  obtain ⟨x,hx,n⟩ := t.q.tri _ _ t.q.p.1.1 part_sub t.q.p.2 (part_conn _ hz)
  exact n (Or.inr (sub ⟨hx,fun l => n (Or.inl l)⟩))

end OMA.Poles.Frame

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}
open Classical

omit [Fintype V] in
lemma stamp_of (a : e A.a = B.a) (b : e A.b = B.b) (eq : e '' P = Q)
    (g : B.g.Adj B.a B.b ↔ A.g.Adj A.a A.b) (t : A.Fits B e P) :
    (A.stamp P).Matches (B.stamp Q) e := by
  refine ⟨a,b,eq,?_⟩
  have l : ∀ x ∈ ({A.a,A.b} : Set V), ∀ y ∈ {A.a,A.b} ∪ P,
      B.g.Adj (e x) (e y) ↔ A.g.Adj x y := by
    rintro x (rfl|rfl) y ((rfl|rfl)|h)
    · simp
    · rw [a,b]; exact g
    · rw [a]; exact t.left _ h
    · rw [b,a,B.g.adj_comm,A.g.adj_comm]; exact g
    · simp
    rw [b]; exact t.right _ h
  rintro x (i|i) y j
  · exact l _ i _ j
  rcases j with j|j
  · exact (B.g.adj_comm _ _).trans ((l _ j _ (Or.inr i)).trans (A.g.adj_comm _ _))
  exact t.edges _ i _ j

lemma Peak.faint (p : A.Peak k P) (q : B.Peak k Q) (j : Anchored A B σ)
    (s : Narrow A.g A.a A.b {v}) (r : Narrow B.g B.a B.b {w})
    (n : ∀ x ∈ A.rem P v, ¬ A.Good A.out x) (low : ∀ x, 2 ≤ (B.g.neighborSet x).ncard) :
    ∃ f, (A.stamp (A.rem P v)).Matches (B.stamp (B.rem Q w)) f := by
  have small (x) (hx : x ∈ A.side P) : (A.g.neighborSet x).ncard ≤ 2 := by
    refine narrow_degrees A.g (part A.g A.out x) A.a A.b ?_ x (self_part _ hx.1)
    apply narrow p.live (part_piece _ hx.1)
    intro y hy g
    have yv : y ≠ v := by
      intro a
      subst y
      obtain ⟨z,hz,o⟩ := g.2.1.nbr
      exact o.ne' (s.closed.2 _ rfl _ hz o)
    exact n _ ⟨(side_closed _ p.p).step hx hy,yv⟩ g
  obtain ⟨e,a,b,h⟩ := j.one
  obtain ⟨f,b',a',h'⟩ := j.two
  change f A.a = B.a at a'
  change f A.b = B.b at b'
  have on : OnSet A.g B.g e A.out := h.mono (fun _ i => i.1)
  have o : OnSet A.g B.g f A.out := h'.mono (fun _ i => i.2)
  have l : e '' A.out = B.out := by rw [out,out,away_image,a,b]
  have i : f '' A.out = B.out := by rw [out,out,away_image,a',b']
  have es : e '' A.side P = B.side Q := by rw [side,side,Set.image_sdiff e.injective,l,p.image q l on]
  have fs : f '' A.side P = B.side Q := by rw [side,side,Set.image_sdiff f.injective,i,p.image q i o]
  have u : OnSet A.g B.g e (insert A.a (A.side P)) := by
    have act {x} (hx : x ∈ A.side P) (g : A.g.Adj A.a x) :=
      (light_neighbor h g (low _) (small x hx)).1
    refine surj_edges ⟨f,by rw [Set.image_insert_eq,Set.image_insert_eq,es,fs,a,a'],
      h'.mono (Set.insert_subset p.ab (fun _ h => h.1.2))⟩ ?_
    rintro x (rfl|x) y (rfl|y) g
    · exact (g.ne rfl).elim
    · exact act y g
    · exact (act x g.symm).symm
    exact (on _ x.1 _ y.1).mpr g
  apply p.cancel q s r
  refine stamp_of a b es j.sameEdge ⟨on.mono Set.sdiff_subset,?_,?_⟩
  · intro x i
    rw [← a]; exact u _ (Or.inl rfl) _ (Or.inr i)
  intro x i
  rw [← b]; exact h _ p.ab.symm _ i.1.1

lemma reflect_narrow (h : Narrow A.g A.a A.b S) (u : NearHigh A.g) :
    ∃ e, (A.stamp S).Matches (A.flip.stamp S) e := by
  obtain ⟨x,hx,ax⟩ := h.left
  obtain ⟨y,hy,by'⟩ := h.right
  have i := h.closed.1 hx
  have j := h.closed.1 hy
  let e := (Equiv.swap A.a A.b).trans (Equiv.swap x y)
  have a : e A.a = A.b := by
    change Equiv.swap x y (Equiv.swap _ _ _) = _
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne i.2.symm j.2.symm]
  have b : e A.b = A.a := by
    change Equiv.swap x y (Equiv.swap _ _ _) = _
    rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne i.1.symm j.1.symm]
  have t : e x = y := by
    change Equiv.swap x y (Equiv.swap _ _ _) = _
    rw [Equiv.swap_apply_of_ne_of_ne i.1 i.2,Equiv.swap_apply_left]
  have g : e y = x := by
    change Equiv.swap x y (Equiv.swap _ _ _) = _
    rw [Equiv.swap_apply_of_ne_of_ne j.1 j.2,Equiv.swap_apply_right]
  have z := h.ends u hx ax hy by'
  have m : e '' S = S := by rw [z,Set.image_insert_eq,Set.image_singleton,t,g,Set.pair_comm]
  have om : Set.MapsTo e S S := Set.mapsTo_iff_image_subset.mpr m.subset
  have f (v) (hv : v ∈ S) : A.g.Adj A.a v ↔ v = x :=
    ⟨h.first hx ax hv,fun r => r.symm ▸ ax⟩
  have k (v) (hv : v ∈ S) : A.g.Adj A.b v ↔ v = y :=
    ⟨h.flip.first hy by' hv,fun r => r.symm ▸ by'⟩
  refine ⟨e,stamp_of a b m (A.g.adj_comm _ _) ⟨?_,?_,?_⟩⟩
  · intro v hv w hw
    change A.g.Adj (e v) (e w) ↔ _
    rw [z] at hv hw
    rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;>
      simp [t,g,A.g.adj_comm]
  · intro v hv
    exact (k _ (om hv)).trans ((show e v = y ↔ v = x from
      by rw [← t,e.injective.eq_iff]).trans (f _ hv).symm)
  intro v hv
  exact (f _ (om hv)).trans ((show e v = x ↔ v = y from
    by rw [← g,e.injective.eq_iff]).trans (k _ hv).symm)

end OMA.Poles.Frame

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

lemma Tilt.level (t : Tilt A B k v w e P Q) :
    blocksCount A.g (A.rem P v) = blocksCount B.g (Q \ {e A.b}) := by
  have c := blocks_image (stamp_fits t.turn_left).edges
  rw [show e '' A.rem P v = _ from t.lr] at c
  exact c

lemma Tilt.spur (t : Tilt A B k x y e P Q) (s : Narrow A.g A.a A.b {v})
    (g : A.Good A.out x) (h : x ≠ v) :
    B.Only Q (e A.b) ∧ B.Several Q ∧
    blocksCount A.g (A.side P) = blocksCount B.g (Q \ {e A.b}) ∧
    e v ∈ Q ∧ B.g.Adj B.a (e v) ∧ B.g.Adj (e v) (e A.b) ∧
    (∀ w ∈ Q, B.g.Adj (e v) w → w = e A.b) := by
  have a : v ∈ A.rem P x := ⟨t.p.solo s,h.symm⟩
  have i := t.lr.subset (Set.mem_image_of_mem _ a)
  have j := (stamp_fits t.turn_left).left _ a |>.mpr s.solo.1
  have l : B.g.Adj (e v) (e A.b) := (t.card.edges _ h.symm _ g.1.2.symm).mpr s.solo.2.symm
  have sa := side_closed _ t.p.p
  have u := (good_closed t.p.live sa t.hv).mpr g
  have k := (stay_iff_blocks t.hv).mp u.2.1
  refine ⟨t.top,?_,k.trans t.level,i.1,j,l,?_⟩
  · obtain ⟨z,hz,o⟩ := u.2.1.nbr
    have z' : z ∈ A.rem P x := ⟨hz,o.ne'⟩
    obtain ⟨w,hw,f⟩ := (u.2.2 _ z').1
    have r : w ≠ v := by
      intro eq
      subst w
      have vv := s.closed.step (Set.mem_singleton v)
        (part_rev (part_mono _ _ (Set.sdiff_subset.trans sa.1) hw))
      exact h (s.closed.2 _ vv _ g.1 o.symm)
    exact ⟨_,i.1,_,(t.lr.subset (Set.mem_image_of_mem _ (part_sub hw))).1,
      e.injective.ne r.symm,j,((stamp_fits t.turn_left).left _ (part_sub hw)).mpr f⟩
  intro w hw f
  by_contra n
  obtain ⟨u,hu,rfl⟩ := t.lr.symm.subset (show w ∈ Q \ {e A.b} from ⟨hw,n⟩)
  have a := (t.card.edges _ h.symm _ hu.2).mp f
  exact a.ne' (s.closed.2 _ rfl _ hu.1.1 a)

lemma Peak.turning (p : A.Peak k P) (q : B.Peak k Q) (m : Card A.g B.g v w e)
    (i : v ∈ A.out) (l : w ∈ B.out)
    (t : A.LeanTo k v (e.symm B.a) (e.symm B.b)) :
    Tilt A B k v w e P Q ∨ Tilt A B.flip k v w e P Q := by
  obtain ⟨d,S,T,r,j⟩ := t
  have g := p.unique r.piece r.size
  subst S
  rcases j with ⟨a,b⟩|⟨a,b⟩
  · subst d
    exact Or.inl (p.tilt q r i l m (e.eq_symm_apply.mp a))
  subst d
  exact Or.inr (p.tilt q.flip r i ⟨l.2,l.1⟩ m (e.eq_symm_apply.mp a))

private def FrameToss (A B : Frame V) (k : ℕ) (v w : V) (e : V ≃ V) (P Q : Set V) :=
    (Tilt A B k v w e P Q ∨ Tilt A B.flip k v w e P Q) ∨
    Tilt A.flip B k v w e P Q ∨ Tilt A.flip B.flip k v w e P Q

lemma Peak.toss (p : A.Peak k P) (q : B.Peak k Q) (m : Card A.g B.g x y e)
    (l : y ∈ B.out) (n : ¬ A.Similar P B Q) (g : A.Good A.out x) (hx : x ∉ P) :
    FrameToss A B k x y e P Q := by
  rcases p.options q m g.1 l g.2.2 (g.bypass p.tri) with i|i|i
  · exact (n (similar_card m g.1 hx i (p.avoid q m i hx))).elim
  · exact Or.inl (p.turning q m g.1 l i)
  exact Or.inr (p.flip.turning q m ⟨g.1.2,g.1.1⟩ l i)

end OMA.Poles.Frame

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

lemma Peak.closed (p : A.Peak k P) (s : Narrow A.g A.a A.b {v}) :
    ClosedIn A.g A.out (A.rem P v) := by
  refine ⟨Set.sdiff_subset.trans Set.sdiff_subset,fun x i y j a =>
    ⟨(side_closed _ p.p).2 _ i.1 _ j a,fun h => ?_⟩⟩
  exact i.2 (s.closed.2 _ h _ i.1.1 a.symm)

lemma Peak.some_min (p : A.Peak k P) (s : Narrow A.g A.a A.b {v})
    (h : x ∈ A.rem P v) (g : A.Good A.out x) : 3 ≤ k := by
  obtain ⟨y,hy,o⟩ := g.2.1.nbr
  have l := (p.closed s).2 _ h _ hy o
  have f : ({x,y} : Set V) ⊆ A.rem P v :=
    Set.insert_subset h (Set.singleton_subset_iff.mpr l)
  have b := Set.ncard_le_ncard f
  rw [Set.ncard_pair o.ne] at b
  have := p.rest_size s
  omega

lemma Tilt.faint (t : Tilt A B k v w e P Q) (s : Narrow A.g A.a A.b {v})
    (r : Narrow B.g B.a B.b {w}) (j : Anchored A B σ ∨ Anchored A B.flip σ)
    (high : NearHigh A.g) (low : ∀ x, 2 ≤ (B.g.neighborSet x).ncard)
    (n : ∀ z ∈ A.rem P v, ¬ A.Good A.out z) : Nonempty (A.g ≃g B.g) := by
  suffices f : ∃ f, (A.stamp (A.rem P v)).Matches (B.stamp (B.rem Q w)) f by
    obtain ⟨f,h⟩ := f
    obtain ⟨o,g⟩ := t.top_iso h
    exact t.p.glue t.q s r g h
  rcases j with j|j
  · exact t.p.faint t.q j s r n low
  obtain ⟨f,i⟩ := t.p.faint t.q.flip j s r.flip n low
  rw [rem_flip] at i
  obtain ⟨d,a⟩ := t.p.only_map t.q.flip j.one t.tip
  have c := (t.top.single_rest a t.q.p t.q.conn (t.q.size.symm ▸ t.q.lo)).1
  have y := (stamp_fits t.turn_left).edges.iso.some.connected_iff
  rw [show e '' A.rem P v = _ from t.lr] at y
  have h := narrow t.p.live ⟨t.p.closed s,y.mpr c⟩ n
  obtain ⟨g,l⟩ := reflect_narrow (A := A) h high
  exact ⟨_,l.trans i.rev⟩

lemma Tilt.distinct (t : Tilt A B k v w e P Q) (s : Narrow A.g A.a A.b {v})
    (o : A.out = C.out) (cg : A.g = C.g)
    (n : Narrow C.g C.a C.b {v}) (g : C.Good C.out x) (h : x ≠ v)
    (u : Tilt C B k x y f P Q ∨ Tilt C B.flip k x y f P Q) : False := by
  rcases u with u|u
  · obtain ⟨r,_,c,_⟩ := u.spur n g h
    have i : f C.b = e A.b := (t.top.2 _ r.1).mp ((r.2 _ r.1).mpr rfl)
    have l := t.p.solo_lt s
    rw [t.level,← i,← c] at l
    unfold side at l
    rw [o,cg] at l
    exact (lt_irrefl _ l)
  exact (u.spur n g h).2.1.not_only t.top

lemma Tilt.solve (t : Tilt A B k v w e P Q) (s : Narrow A.g A.a A.b {v})
    (j : Anchored A B σ ∨ Anchored A B.flip σ)
    (high : NearHigh A.g) (low : ∀ x, 2 ≤ (B.g.neighborSet x).ncard) :
    Nonempty (A.g ≃g B.g) := by
  have r := t.solo s j
  by_cases m : ∃ z ∈ A.rem P v, A.Good A.out z
  · obtain ⟨x,hx,g⟩ := m
    have y : σ x ∈ B.out ∧ ∃ f, Card A.g B.g x (σ x) f := by
      rcases j with j|j
      · exact ⟨j.outside g.1,j.links.cards x |>.imp (fun _ h => ⟨h.1,h.2⟩)⟩
      have p := j.outside g.1
      rw [flip_out] at p
      exact ⟨p,j.links.cards x |>.imp (fun _ h => ⟨h.1,h.2⟩)⟩
    obtain ⟨l,f,u⟩ := y
    have a : A.Similar P B Q := by
      by_contra i
      rcases t.p.toss t.q u l i g hx.1.2 with o|o
      · exact t.distinct (C := A) s rfl rfl s g hx.2 o
      exact t.distinct (C := A.flip) s (flip_out _).symm rfl s.flip
        (by rw [flip_out]; exact g.rev) hx.2 o
    apply t.combine s r a
    have w := t.p.some_min s hx g
    rcases j with j|j
    · exact t.p.matched_rem t.q j w s r high a
    have l := t.p.matched_rem t.q.flip j w s r.flip high a.rev
    rw [rem_flip] at l
    exact l.rev
  push Not at m
  exact t.faint s r j high low m

end OMA.Poles.Frame

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

lemma Peak.share (p : A.Peak k P) (q : B.Peak k Q)
    (s : Narrow A.g A.a A.b {v}) (m : Card A.g B.g v (σ v) e) (j : Anchored A B σ)
    (hd : d ∈ A.out) (l : SamePair (e A.a) (e d) B.a B.b)
    (high : NearHigh A.g) (low : ∀ x, 2 ≤ (B.g.neighborSet x).ncard) :
    Nonempty (A.g ≃g B.g) := by
  have b : v ∈ A.out := s.closed.1 rfl
  have w := j.outside b
  have dv : d ≠ v := fun a => (l.outside w) (m.at_v.symm.trans (congrArg e a.symm))
  have h : Thin A.g k (rest A.a d v) := by
    apply Thin.pull (e := e) _ (m.edges.mono (fun _ t => t.2))
    rw [rest_image]
    rcases l with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]; exact q.thin.mono Set.sdiff_subset
    rw [a,b,rest_comm]; exact q.thin.mono Set.sdiff_subset
  have t : A.Live (A.out \ {v}) := by
    obtain ⟨S,u,f⟩ := open_single (A := A) s p.live
    have : S = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.eq_zero_of_le_zero u)
    exact fun x i => f x i (by rw [this]; simp)
  obtain ⟨U,T,r⟩ := leaning p.n p.ab p.thin b t hd dv h
  have i : A.LeanTo k v (e.symm B.a) (e.symm B.b) := by
    refine ⟨_,_,_,r,?_⟩
    rcases l with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨e.eq_symm_apply.mpr a,e.eq_symm_apply.mpr b⟩
    exact Or.inr ⟨e.eq_symm_apply.mpr a,e.eq_symm_apply.mpr b⟩
  rcases p.turning q m b w i with o|o
  · exact o.solve s (Or.inl j) high low
  exact o.solve (B := B.flip) s (σ := σ) (Or.inr j) high low

end OMA.Poles.Frame

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z : V} {P Q R T S U : Set V} {e σ : V ≃ V}
open Classical

lemma small_move {L M : Set V} (s : P.ncard ≤ 3) (g : OnSet G G e P)
    (p : e '' P = P) (u : L ⊆ P) (v : M ⊆ P) (l : e '' L = M)
    (i : x ∈ L) (n : x ∉ M) :
    ∃ y ∈ M, y ∉ L ∧ (∀ z ∈ P, z ≠ x → z ≠ y → (z ∈ L ↔ z ∈ M)) ∧
      ∀ z ∈ P, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z) := by
  have k : L.ncard = M.ncard := by rw [← l,Set.ncard_image_of_injective _ e.injective]
  have m : ¬ M ⊆ L := fun t => n ((Set.eq_of_subset_of_ncard_le t k.le).symm.subset i)
  obtain ⟨y,hy,y'⟩ := Set.not_subset.mp m
  have a := u i
  have b := v hy
  have xy : x ≠ y := fun w => n (w.symm ▸ hy)
  have step : (∀ z ∈ P, z ≠ x → z ≠ y → (z ∈ L ↔ z ∈ M)) ∧ (e x = y ∨ e y = x) := by
    by_cases r : L.ncard ≤ 1
    · have h := Set.ncard_le_one_iff_subsingleton.mp r
      have t := Set.ncard_le_one_iff_subsingleton.mp (show M.ncard ≤ 1 by omega)
      exact ⟨fun _ _ j f => iff_of_false (fun o => j (h o i)) (fun o => f (t o hy)),
        Or.inl (t (l.subset (Set.mem_image_of_mem _ i)) hy)⟩
    have h := Set.ncard_le_one_iff_subsingleton.mp (show (P \ L).ncard ≤ 1 by
      rw [Set.ncard_sdiff u]; omega)
    have t := Set.ncard_le_one_iff_subsingleton.mp (show (P \ M).ncard ≤ 1 by
      rw [Set.ncard_sdiff v]; omega)
    refine ⟨fun z hz hx hy => ⟨fun _ => ?_,fun _ => ?_⟩,Or.inr ?_⟩
    · by_contra w
      exact hx (t ⟨hz,w⟩ ⟨a,n⟩)
    · by_contra w
      exact hy (h ⟨hz,w⟩ ⟨b,y'⟩)
    have eq : e '' (P \ L) = P \ M := by rw [Set.image_sdiff e.injective,p,l]
    exact t (eq.subset (Set.mem_image_of_mem _ ⟨b,y'⟩)) ⟨a,n⟩
  refine ⟨_,hy,y',step.1,fun z hz zx zy => ?_⟩
  have c : P ⊆ ({x,y,z} : Set V) := by
    have d : ({x,y,z} : Set V) ⊆ P :=
      Set.insert_subset a (Set.insert_subset b (Set.singleton_subset_iff.mpr hz))
    apply (Set.eq_of_subset_of_ncard_le d ?_).symm.subset
    rw [Set.ncard_insert_of_notMem (fun i => i.elim xy zx.symm),Set.ncard_pair zy.symm]
    exact s
  have d : e x = y ∨ e y = x := step.2
  have ex := c (p.subset (Set.mem_image_of_mem _ a))
  have ey := c (p.subset (Set.mem_image_of_mem _ b))
  have ez := c (p.subset (Set.mem_image_of_mem _ hz))
  have hxy := g _ a _ b
  have hyz := g _ b _ hz
  have hxz := g _ a _ hz
  have f := G.adj_comm x y
  have w := G.adj_comm y z
  have r := G.adj_comm x z
  have := e.injective.ne xy
  have := e.injective.ne zx
  have := e.injective.ne zy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ex ey ez
  grind

lemma pair_balance {f g : V → ℕ} (xy : x ≠ y) (i : f x = g x + 1) (j : g y = f y + 1)
    (o : ∀ z, z ≠ x → z ≠ y → f z = g z) (s : ∑ z, f z ^ 2 = ∑ z, g z ^ 2) :
    g x = f y := by
  have d : ({x,y} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_sdiff d,← Finset.sum_sdiff d (f := fun z => g z ^ 2)] at s
  have l : ∑ z ∈ Finset.univ \ {x,y}, f z ^ 2 = ∑ z ∈ Finset.univ \ {x,y}, g z ^ 2 := by
    apply Finset.sum_congr rfl
    intro z hz
    simp at hz
    rw [o _ hz.1 hz.2]
  rw [l] at s
  have m := Nat.add_left_cancel s
  simp only [Finset.sum_pair xy,i,j] at m
  nlinarith

omit [Fintype V] in
lemma OnSet.card_degree (h : OnSet G H e {z | z ≠ a}) (n : x ≠ a) :
    (G.neighborSet x \ {a}).ncard = (H.neighborSet (e x) \ {e a}).ncard := by
  have f : e '' (G.neighborSet x \ {a}) = H.neighborSet (e x) \ {e a} := by
    ext u
    obtain ⟨y,rfl⟩ := e.surjective u
    have im (S : Set V) : e y ∈ e '' S ↔ y ∈ S := by simp
    rw [im,Set.mem_sdiff,Set.mem_sdiff,Set.mem_singleton_iff,Set.mem_singleton_iff,
      e.injective.eq_iff]
    exact and_congr_left (fun j => (h x n y j).symm)
  rw [← f,Set.ncard_image_of_injective _ e.injective]

end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z : V} {P Q R T S U : Set V} {e σ : V ≃ V}
open Classical

lemma OnSet.exchange (t : A.Links B σ) (n : 3 ≤ Fintype.card V) (a : e A.a = B.a)
    (r : σ A.a = B.a) (h : OnSet A.g B.g e {z | z ≠ A.a})
    (xi : x ≠ A.a) (yi : y ≠ A.a)
    (ax : A.g.Adj A.a x) (ay : ¬ A.g.Adj A.a y)
    (cx : ¬ B.g.Adj B.a (e x)) (cy : B.g.Adj B.a (e y))
    (all : ∀ z, z ≠ x → z ≠ y → (B.g.Adj B.a (e z) ↔ A.g.Adj A.a z)) :
    (A.g.neighborSet x \ {A.a}).ncard = (A.g.neighborSet y \ {A.a}).ncard := by
  have d := t.degree n
  have s : ∑ z, (A.g.neighborSet z).ncard ^ 2 = ∑ z, (B.g.neighborSet (e z)).ncard ^ 2 := by
    simp only [d]
    rw [σ.sum_comp (fun z => (B.g.neighborSet z).ncard ^ 2),
      e.sum_comp (fun z => (B.g.neighborSet z).ncard ^ 2)]
  have u (z) (i : z ≠ A.a) := h.card_degree i
  have y1 : A.a ∉ A.g.neighborSet y := fun o => ay (show A.g.Adj y A.a from o).symm
  have x1 : e A.a ∉ B.g.neighborSet (e x) := fun o => cx (a ▸ (show B.g.Adj (e x) (e A.a) from o).symm)
  have o := u x xi
  have p := u y yi
  rw [Set.sdiff_singleton_eq_self x1] at o
  rw [Set.sdiff_singleton_eq_self y1] at p
  rw [o,Set.sdiff_singleton_eq_self y1]
  have xy : x ≠ y := fun w => ay (w ▸ ax)
  have i := Set.ncard_sdiff_singleton_add_one
    (show A.a ∈ A.g.neighborSet x from ax.symm) (Set.toFinite _)
  have j := Set.ncard_sdiff_singleton_add_one
    (show e A.a ∈ B.g.neighborSet (e y) from a.symm ▸ cy.symm) (Set.toFinite _)
  refine pair_balance (f := fun z => (A.g.neighborSet z).ncard)
    (g := fun z => (B.g.neighborSet (e z)).ncard) xy (by omega) (by omega) ?_ s
  intro z zx zy
  by_cases m : z = A.a
  · subst z; rw [d,r,a]
  have t := u z m
  have f : e A.a ∈ B.g.neighborSet (e z) ↔ A.a ∈ A.g.neighborSet z := by
    change B.g.Adj _ _ ↔ A.g.Adj _ _
    rw [a,B.g.adj_comm,A.g.adj_comm,all z zx zy]
  by_cases i : A.a ∈ A.g.neighborSet z
  · have := Set.ncard_sdiff_singleton_add_one i (Set.toFinite _)
    have := Set.ncard_sdiff_singleton_add_one (f.mpr i) (Set.toFinite _)
    omega
  rw [Set.sdiff_singleton_eq_self i,Set.sdiff_singleton_eq_self (mt f.mp i)] at t
  exact t

lemma swap_adj (i : x ≠ a) (j : y ≠ a)
    (t : (G.neighborSet x \ {a}).ncard = (G.neighborSet y \ {a}).ncard)
    (u : ∀ z, z ≠ a → z ≠ b → z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z)) :
    OnSet G G (Equiv.swap x y) {z | z ≠ a} := by
  have f {x y : V} (i : x ≠ a) (_j : y ≠ a)
      (t : (G.neighborSet x \ {a}).ncard = (G.neighborSet y \ {a}).ncard)
      (u : ∀ z, z ≠ a → z ≠ b → z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z))
      (n : ¬ G.Adj x b) : ¬ (b ≠ a ∧ b ≠ x ∧ b ≠ y ∧ G.Adj y b) := by
    rintro ⟨ba,bx,by',g⟩
    have k : Equiv.swap x y '' (G.neighborSet x \ {a}) ⊆ G.neighborSet y \ {a} := by
      rintro _ ⟨z,⟨h,l⟩,rfl⟩
      change G.Adj x z at h
      by_cases w : z = y
      · subst z; rw [Equiv.swap_apply_right]; exact ⟨h.symm,i⟩
      rw [Equiv.swap_apply_of_ne_of_ne h.ne' w]
      exact ⟨(u z l (fun e => n (e ▸ h)) h.ne' w).mp h,l⟩
    have eq := Set.eq_of_subset_of_ncard_le k (by
      rw [Set.ncard_image_of_injective _ (Equiv.swap _ _).injective,t])
    obtain ⟨z,hz,m⟩ := eq.symm.subset (show b ∈ G.neighborSet y \ {a} from ⟨g,ba⟩)
    have k : z = b := (Equiv.swap x y).injective (m.trans
      (Equiv.swap_apply_of_ne_of_ne bx by').symm)
    exact n (k ▸ (show G.Adj x z from hz.1))
  have w (z) (za : z ≠ a) (zx : z ≠ x) (zy : z ≠ y) : G.Adj x z ↔ G.Adj y z := by
    by_cases k : z = b
    · subst z
      constructor
      · intro g
        by_contra n
        exact f j i t.symm (fun z a b c d => (u _ a b d c).symm) n ⟨za,zy,zx,g⟩
      intro g
      by_contra n
      exact f i j t u n ⟨za,zx,zy,g⟩
    exact u z za k zx zy
  intro z za r ra
  by_cases zx : z = x
  · subst z
    by_cases rx : r = x
    · subst r; simp
    by_cases ry : r = y
    · subst r; rw [Equiv.swap_apply_left,Equiv.swap_apply_right,G.adj_comm]
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne rx ry,w r ra rx ry]
  by_cases zy : z = y
  · subst z
    by_cases rx : r = x
    · subst r; rw [Equiv.swap_apply_right,Equiv.swap_apply_left,G.adj_comm]
    by_cases ry : r = y
    · subst r; simp
    rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne rx ry,w r ra rx ry]
  rw [Equiv.swap_apply_of_ne_of_ne zx zy]
  by_cases rx : r = x
  · subst r; rw [Equiv.swap_apply_left,G.adj_comm,G.adj_comm z x,w z za zx zy]
  by_cases ry : r = y
  · subst r; rw [Equiv.swap_apply_right,G.adj_comm,G.adj_comm z y,w z za zx zy]
  rw [Equiv.swap_apply_of_ne_of_ne rx ry]

end OMA.Poles

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

lemma Peak.tiny (p : A.Peak k P) (q : B.Peak k Q) (j : Anchored A B σ)
    (s : Narrow A.g A.a A.b {v}) (lim : k ≤ 3)
    (n : ∀ x ∈ A.rem P v, ¬ A.Good A.out x) (low : ∀ x, 2 ≤ (B.g.neighborSet x).ncard) :
    Nonempty (A.g ≃g B.g) := by
  have small (x) (hx : x ∈ A.side P) : (A.g.neighborSet x).ncard ≤ 2 := by
    refine narrow_degrees A.g (part A.g A.out x) A.a A.b ?_ x (self_part _ hx.1)
    apply narrow p.live (part_piece _ hx.1)
    intro y hy g
    have yv : y ≠ v := by
      intro a
      subst y
      obtain ⟨z,hz,o⟩ := g.2.1.nbr
      exact o.ne' (s.closed.2 _ rfl _ hz o)
    exact n _ ⟨(side_closed _ p.p).step hx hy,yv⟩ g
  obtain ⟨e,a,b,h⟩ := j.one
  obtain ⟨f,b',a',h'⟩ := j.two
  change f A.a = B.a at a'
  change f A.b = B.b at b'
  have on : OnSet A.g B.g e A.out := h.mono (fun _ i => i.1)
  have o : OnSet A.g B.g f A.out := h'.mono (fun _ i => i.2)
  have l : e '' A.out = B.out := by rw [out,out,away_image,a,b]
  have i : f '' A.out = B.out := by rw [out,out,away_image,a',b']
  have es : e '' A.side P = B.side Q := by rw [side,side,Set.image_sdiff e.injective,l,p.image q l on]
  have fs : f '' A.side P = B.side Q := by rw [side,side,Set.image_sdiff f.injective,i,p.image q i o]
  have u : OnSet A.g B.g e (insert A.a (A.side P)) := by
    have act {x} (hx : x ∈ A.side P) (g : A.g.Adj A.a x) :=
      (light_neighbor h g (low _) (small x hx)).1
    refine surj_edges ⟨f,by rw [Set.image_insert_eq,Set.image_insert_eq,es,fs,a,a'],
      h'.mono (Set.insert_subset p.ab (fun _ h => h.1.2))⟩ ?_
    rintro x (rfl|x) y (rfl|y) g
    · exact (g.ne rfl).elim
    · exact act y g
    · exact (act x g.symm).symm
    exact (on _ x.1 _ y.1).mpr g
  have hV : 3 ≤ Fintype.card V := by have := p.lo; have := p.n; omega
  have full (d : V ≃ V) (da : d A.a = B.a) (g : OnSet A.g B.g d {x | x ≠ A.a})
      (f : ∀ x, A.g.Adj A.a x → B.g.Adj B.a (d x)) : Nonempty (A.g ≃g B.g) := by
    apply iso_of_subset hV j.links.deck (e := d)
    intro x y w
    by_cases k : x = A.a
    · rw [k,da]; exact f _ (k ▸ w)
    by_cases m : y = A.a
    · rw [m,da]; exact (f _ (m ▸ w.symm)).symm
    exact (g _ k _ m).mpr w
  have off (x) (hx : x ∉ P) : B.g.Adj B.a (e x) ↔ A.g.Adj A.a x := by
    by_cases k : x = A.a
    · rw [k,a]; simp
    by_cases m : x = A.b
    · rw [m,b]; exact j.sameEdge
    rw [← a]
    exact u _ (Or.inl rfl) _ (Or.inr ⟨⟨k,m⟩,hx⟩)
  by_cases good : ∀ x, A.g.Adj A.a x → B.g.Adj B.a (e x)
  · exact full e a h good
  push Not at good
  obtain ⟨x,ax,bx⟩ := good
  have xp : x ∈ P := by by_contra t; exact bx ((off _ t).mpr ax)
  let L := {y ∈ P | A.g.Adj A.a y}
  let M := {y ∈ P | B.g.Adj B.a (e y)}
  let d := f.trans e.symm
  have ep := p.image q l on
  have fp := p.image q i o
  have dp : d '' P = P := by
    change (e.symm ∘ f) '' P = P
    rw [Set.image_comp,fp,← ep]; simp
  have act (z) (hz : z ∈ P) : e (d z) = f z ∧ d z ∈ P :=
    ⟨e.apply_symm_apply _,dp.subset (Set.mem_image_of_mem _ hz)⟩
  have maps : OnSet A.g A.g d P := by
    intro x hx y hy
    rw [← on _ (p.p.1.1 (act _ hx).2) _ (p.p.1.1 (act _ hy).2),
      (act _ hx).1,(act _ hy).1]
    exact o _ (p.p.1.1 hx) _ (p.p.1.1 hy)
  have k' (z) (hz : z ∈ P) : B.g.Adj B.a (e (d z)) ↔ A.g.Adj A.a z := by
    rw [(act _ hz).1,← a']
    exact h' _ p.ab _ (p.p.1.1 hz).2
  have dm : d '' L = M := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨(act _ hz.1).2,(k' _ hz.1).mpr hz.2⟩
    intro z hz
    obtain ⟨u,hu,rfl⟩ := dp.symm.subset hz.1
    exact ⟨u,⟨hu,(k' _ hu).mp hz.2⟩,rfl⟩
  obtain ⟨y,hy,ny,w,r⟩ := small_move (p.size.le.trans lim) maps dp
    (show L ⊆ P from fun _ t => t.1) (show M ⊆ P from fun _ t => t.1) dm
    (show x ∈ L from ⟨xp,ax⟩) (fun i => bx i.2)
  have ya : ¬ A.g.Adj A.a y := fun g => ny ⟨hy.1,g⟩
  have all (z) (zx : z ≠ x) (zy : z ≠ y) : B.g.Adj B.a (e z) ↔ A.g.Adj A.a z := by
    by_cases hz : z ∈ P
    · exact ⟨fun g => ((w _ hz zx zy).mpr ⟨hz,g⟩).2,fun g => ((w _ hz zx zy).mp ⟨hz,g⟩).2⟩
    exact off _ hz
  have ya' := (p.p.1.1 hy.1).1
  have t := OnSet.exchange j.links hV a j.left h ax.ne' ya' ax ya bx hy.2 all
  have g := swap_adj (b := A.b) ax.ne' ya' t (fun z za zb zx zy => by
    by_cases hz : z ∈ P
    · exact r _ hz zx zy
    exact iff_of_false (fun q => hz (p.p.1.2 _ xp _ ⟨za,zb⟩ q))
      (fun q => hz (p.p.1.2 _ hy.1 _ ⟨za,zb⟩ q)))
  classical
  let m := Equiv.swap x y
  have ma : m A.a = A.a := Equiv.swap_apply_of_ne_of_ne ax.ne ya'.symm
  have da (z : V) (k : z ≠ A.a) : m z ≠ A.a := fun u => k (m.injective (u.trans ma.symm))
  apply full (m.trans e) (by simp [ma,a])
  · exact fun _ i _ j => (h _ (da _ i) _ (da _ j)).trans (g _ i _ j)
  intro z q
  change B.g.Adj _ (e (Equiv.swap x y z))
  by_cases zx : z = x
  · rw [zx,Equiv.swap_apply_left]; exact hy.2
  have zy : z ≠ y := fun i => ya (i ▸ q)
  rw [Equiv.swap_apply_of_ne_of_ne zx zy]
  exact (all _ zx zy).mpr q

end OMA.Poles.Frame

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z : V} {P Q R T S U : Set V} {e σ : V ≃ V}

private noncomputable def valence (G : SimpleGraph V) (U : Set V) (x : V) := (G.neighborSet x ∩ U).ncard

omit [Fintype V] in
lemma OnSet.val (g : OnSet G H e S) (s : e '' S = T) (i : x ∈ S) :
    valence G S x = valence H T (e x) := by
  have u : e '' (G.neighborSet x ∩ S) = H.neighborSet (e x) ∩ T := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨(g _ i _ hz.2).mpr hz.1,s.subset (Set.mem_image_of_mem _ hz.2)⟩
    rintro z ⟨a,b⟩
    obtain ⟨y,hy,rfl⟩ := s.symm.subset b
    exact ⟨y,⟨(g _ i _ hy).mp a,hy⟩,rfl⟩
  rw [valence,valence,← u,Set.ncard_image_of_injective _ e.injective]

open Classical in
lemma OnSet.after_val (g : OnSet G H e S) (s : e '' S = T) (i : x ∈ S)
    (na : a ∉ S) (nb : b ∉ T) (v : valence G (insert a S) x = valence H (insert b T) (e x)) :
    H.Adj b (e x) ↔ G.Adj a x := by
  have l := g.val s i
  unfold valence at v l
  have u (G : SimpleGraph V) (S : Set V) (a x : V) (r : a ∉ S) :
      (G.neighborSet x ∩ insert a S).ncard =
        (G.neighborSet x ∩ S).ncard + if G.Adj a x then 1 else 0 := by
    classical
    by_cases t : G.Adj a x
    · have p : G.neighborSet x ∩ insert a S = insert a (G.neighborSet x ∩ S) := by
        ext y
        by_cases m : y = a
        · subst y; simp [show a ∈ G.neighborSet x from t.symm]
        simp [m]
      rw [p,Set.ncard_insert_of_notMem (fun i => r i.2),if_pos t]
    have p : G.neighborSet x ∩ insert a S = G.neighborSet x ∩ S := by
      exact Set.Subset.antisymm (fun y h => ⟨h.1,h.2.resolve_left (fun i =>
        t (i ▸ (show G.Adj x y from h.1).symm))⟩) (Set.inter_subset_inter_right _ (Set.subset_insert _ _))
    rw [p,if_neg t,Nat.add_zero]
  rw [u _ _ _ _ na,u _ _ _ _ nb,l] at v
  split at v <;> split at v <;> first | omega | tauto

lemma spin (c : (G.induce S).Connected) (o : OnSet G G e S) (m : e '' S = S)
    (i : x ∈ S) (j : y ∈ S) (k : z ∈ S) (xy : x ≠ y) (a : G.Adj z x) (b : G.Adj z y)
    (v : valence G S y ≤ 2) (w : valence G S z ≤ 2) (t : e x = y) :
    e y = x ∨ ∀ u ∈ S, valence G S u = 2 := by
  by_cases h : e z = z
  · left
    have iy := m.subset (Set.mem_image_of_mem _ j)
    have sub : ({x,y} : Set V) ⊆ G.neighborSet z ∩ S :=
      Set.insert_subset ⟨a,i⟩ (Set.singleton_subset_iff.mpr ⟨b,j⟩)
    have eq := Set.eq_of_subset_of_ncard_le sub (by rw [Set.ncard_pair xy]; exact w)
    have q : G.Adj z (e y) := by rw [← h]; exact (o _ k _ j).mpr b
    exact (eq.symm.subset ⟨q,iy⟩).resolve_right (fun a => xy (e.injective (t.trans a.symm)))
  right
  let D := {p | ∃ f : V ≃ V, f '' S = S ∧ OnSet G G f S ∧ (p = f y ∨ p = f z)}
  have inD : y ∈ D := ⟨Equiv.refl _,Set.image_id _,fun _ _ _ _ => Iff.rfl,Or.inl rfl⟩
  have move {u} (i : u ∈ D) {f : V ≃ V} (s : f '' S = S) (g : OnSet G G f S) :
      f u ∈ D := by
    obtain ⟨d,r,p,l⟩ := i
    refine ⟨d.trans f,?_,?_,l.imp (congrArg f) (congrArg f)⟩
    · change (f ∘ d) '' S = S
      rw [Set.image_comp,r,s]
    intro x hx y hy
    exact (g _ (r.subset (Set.mem_image_of_mem _ hx)) _
      (r.subset (Set.mem_image_of_mem _ hy))).trans (p _ hx _ hy)
  have xD : x ∈ D := ⟨e.symm,by simpa using congrArg (Set.image e.symm) m.symm,by simpa only [m] using o.inverse,
    Or.inl (e.eq_symm_apply.mpr t)⟩
  have zD : z ∈ D := ⟨Equiv.refl _,Set.image_id _,fun _ _ _ _ => Iff.rfl,Or.inr rfl⟩
  have s (p) (ip : p ∈ D) : valence G S p = 2 ∧ G.neighborSet p ∩ S ⊆ D := by
    obtain ⟨f,r,g,l⟩ := ip
    have aux {a u v : V} (ha : a ∈ S) (hu : u ∈ S) (hv : v ∈ S) (l : valence G S a ≤ 2)
        (du : u ∈ D) (dv : v ∈ D) (n : u ≠ v) (w : G.Adj a u) (t : G.Adj a v) :
        valence G S (f a) = 2 ∧ G.neighborSet (f a) ∩ S ⊆ D := by
      have sub : ({f u,f v} : Set V) ⊆ G.neighborSet (f a) ∩ S :=
        Set.insert_subset ⟨(g _ ha _ hu).mpr w,r.subset (Set.mem_image_of_mem _ hu)⟩
          (Set.singleton_subset_iff.mpr ⟨(g _ ha _ hv).mpr t,r.subset (Set.mem_image_of_mem _ hv)⟩)
      have eq := Set.eq_of_subset_of_ncard_le sub (by
        rw [Set.ncard_pair (f.injective.ne n)]
        exact (g.val r ha).symm.le.trans l)
      exact ⟨by rw [valence,← eq,Set.ncard_pair (f.injective.ne n)],
        eq.symm.subset.trans (Set.insert_subset (move du r g) (Set.singleton_subset_iff.mpr (move dv r g)))⟩
    rcases l with rfl|rfl
    · have ye : G.Adj y (e z) := by rw [← t]; exact (o _ i _ k).mpr a.symm
      exact aux j k (m.subset (Set.mem_image_of_mem _ k)) v zD (move zD m o) (Ne.symm h) b.symm ye
    exact aux k i j w xD inD xy a b
  intro u hu
  by_cases d : u ∈ D
  · exact (s u d).1
  obtain ⟨p,hp,q,hq,o,g⟩ := part_cross c j hu inD d
  exact (o ((s _ hp).2 ⟨g,hq⟩)).elim

end OMA.Poles

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

private structure Spine (A : Frame V) (P : Set V) (u z : V) : Prop where
  one : A.Only P u
  more : A.Several P
  mem : z ∈ P
  left : A.g.Adj A.a z
  next : A.g.Adj z u
  last : ∀ w ∈ P, A.g.Adj z w → w = u

lemma Tilt.spinal (t : Tilt A B k x y e P Q) (s : Narrow A.g A.a A.b {v})
    (g : A.Good A.out x) (h : x ≠ v) : B.Spine Q (e A.b) (e v) := by
  obtain ⟨o,r,_,a,b,c,d⟩ := t.spur s g h
  exact ⟨o,r,a,b,c,d⟩

lemma Peak.steps (p : A.Peak k P) (q : B.Peak k Q) (j : Anchored A B σ)
    (s : Narrow A.g A.a A.b {v}) (r : (A.g.induce (A.rem P v)).Connected)
    (l : ∀ x, 2 ≤ (B.g.neighborSet x).ncard) (h : NearHigh A.g)
    (n : ¬ Nonempty (A.g ≃g B.g)) : ∃ x ∈ A.rem P v, A.Good A.out x := by
  by_contra! u
  have f := narrow p.live ⟨p.closed s,r⟩ u
  obtain ⟨x,hx,a⟩ := f.left
  obtain ⟨y,hy,b⟩ := f.right
  have c := p.rest_size s
  rw [f.ends h hx a hy b] at c
  have := Set.ncard_insert_le x ({y} : Set V)
  rw [Set.ncard_singleton] at this
  exact n (p.tiny q j s (by omega) u l)

lemma Peak.forces (p : A.Peak k P) (q : B.Peak k Q) (j : Anchored A B σ)
    (s : Narrow A.g A.a A.b {v}) (n : ¬ A.Similar P B Q)
    (i : x ∈ A.rem P v) (g : A.Good A.out x) :
    ∃ u z, B.Spine Q u z ∨ B.flip.Spine Q u z := by
  obtain ⟨y,hy,e,m⟩ := j.front _ g.1
  have gf : A.flip.Good A.flip.out x := by rw [flip_out]; exact g.rev
  rcases p.toss q m hy n g i.1.2 with (o|o)|o|o
  · exact ⟨_,_,Or.inl (o.spinal s g i.2)⟩
  · exact ⟨_,_,Or.inr (o.spinal s g i.2)⟩
  · exact ⟨_,_,Or.inl (o.spinal s.flip gf i.2)⟩
  exact ⟨_,_,Or.inr (o.spinal s.flip gf i.2)⟩

lemma Spine.separates (h : A.Spine P u z) (p : A.Peak k P)
    (s : Narrow A.g A.a A.b {v}) (c' : c ∈ P) (d' : d ∈ A.rem P v)
    (q : Thin A.g k (rest c d v)) : c = u := by
  have i := p.solo s
  have m := p.p.1.1 c'
  have n := no_pass p.conn p.lo p.n.ge p.thin i.1 m d'.1.1 q
  have a : A.a ∈ rest c d v := ⟨⟨m.1.symm,d'.1.1.1.symm⟩,i.1.1.symm⟩
  have b : A.b ∈ rest c d v := ⟨⟨m.2.symm,d'.1.1.2.symm⟩,i.1.2.symm⟩
  have sub : P \ {c} ⊆ rest c d v :=
    fun _ k => ⟨⟨k.2,fun e => d'.1.2 (e ▸ k.1)⟩,fun e => i.2 (e ▸ k.1)⟩
  by_contra ne
  apply n
  refine part_edge (y := u) ?_ b ((h.one.2 _ h.one.1).mpr rfl).symm
  have uc : u ∈ P \ {c} := ⟨h.one.1,Ne.symm ne⟩
  by_cases r : z = c
  · subst c
    obtain ⟨x,hx,y,hy,xy,g,t⟩ := h.more
    have pick : ∃ x ∈ P \ {z}, A.g.Adj A.a x := by
      by_cases i : x = z
      · subst x; exact ⟨y,⟨hy,xy.symm⟩,t⟩
      exact ⟨x,⟨hx,i⟩,g⟩
    obtain ⟨w,hw,g⟩ := pick
    obtain ⟨r,hr,f⟩ := part_contacts p.p.2 h.mem hw.1 hw.2
    exact part_trans (part_edge (self_part _ a) (sub hw) g)
      (part_mono _ _ sub (h.last _ (part_sub hr).1 f ▸ hr))
  exact part_edge (part_edge (self_part _ a) (sub ⟨h.mem,r⟩) h.left) (sub uc) h.next

omit [Fintype V] in
lemma Spine.low (h : A.Spine P u z) :
    valence A.g (insert A.a P) z ≤ 2 := by
  have t : A.g.neighborSet z ∩ insert A.a P ⊆ ({A.a,u} : Set V) :=
    fun _ j => j.2.imp_right (fun i => h.last _ i j.1)
  have s := Set.ncard_insert_le A.a ({u} : Set V)
  rw [Set.ncard_singleton] at s
  exact (Set.ncard_le_ncard t).trans s

end OMA.Poles.Frame

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

private structure Braced (A B : Frame V) (P Q : Set V) (e : V ≃ V) (u : V) : Prop where
  edge : OnSet A.g B.g e (insert A.a P)
  whole : e '' insert A.a P = insert B.a Q
  port : e u = B.a
  tip : B.Only Q (e A.a)

lemma Spine.brace (s : A.Spine P u z) (p : A.Peak k P) (q : B.Peak k Q)
    (m : Card A.g B.g v w e) (l : Narrow A.g A.a A.b {v})
    (c : e.symm B.a ∈ P) (d : e.symm B.b ∈ A.rem P v) :
    Braced A B P Q e u ∧ ∀ x ∈ A.rem P v, A.g.Adj A.a x → x = e.symm B.b := by
  have cu := s.separates p l c d (m.thin (A := A) (B := B) rfl rfl q.thin)
  have ec := (e.symm_apply_eq.mp cu).symm
  have i := p.solo l
  have na : A.a ∉ P := fun r => (p.p.1.1 r).1 rfl
  have sub : insert A.a P ⊆ {x | x ≠ v} :=
    fun _ g o => g.elim (fun w => i.1.1 ((show _ = v from o).symm.trans w)) (fun w => i.2 (o ▸ w))
  have g := m.edges.mono sub
  let R := insert A.a (P \ {u})
  have r : R ⊆ insert A.a P := Set.insert_subset_insert Set.sdiff_subset
  have eq : e '' R = Q := by
    have au := (p.p.1.1 s.one.1).1.symm
    have t := (live_of_bicon (A.turn u) p.conn au).close (s.one.close (A := A) p.p)
    have h : (A.g.induce R).Connected := t.rev.attach
    refine q.locate ?_ ((g.mono r).iso.some.connected_iff.mp h) ?_
    swap
    · rw [Set.ncard_image_of_injective _ e.injective]
      unfold R
      rw [Set.ncard_insert_of_notMem (fun i => na i.1),
        Set.ncard_sdiff_singleton_add_one s.one.1 (Set.toFinite _),p.size]
    rintro _ ⟨x,hx,rfl⟩
    constructor
    · rw [← ec]; exact e.injective.ne (hx.elim (fun k => fun o => au (k.symm.trans o)) And.right)
    exact fun o => (r hx).elim (fun a => d.1.1.1 ((e.eq_symm_apply.mpr o).symm.trans a))
      (fun h => d.1.2 ((e.eq_symm_apply.mpr o) ▸ h))
  have ea : e A.a ∈ Q := eq.subset (Set.mem_image_of_mem _ (Or.inl rfl))
  have one (x) (hx : x ∈ Q) (a : B.g.Adj B.b x) : x = e A.a := by
    obtain ⟨y,hy,rfl⟩ := eq.symm.subset hx
    rcases hy with rfl|hy
    · rfl
    have z := (m.edges _ d.2 _ (sub (Or.inr hy.1))).mp (by rwa [e.apply_symm_apply])
    exact (d.1.2 (p.p.1.2 _ hy.1 _ d.1.1 z.symm)).elim
  obtain ⟨x,hx,b⟩ := ((q.live.close q.p.1) _ ea).2
  have adj : B.g.Adj B.b (e A.a) := one _ (part_sub hx) b ▸ b
  have all : insert A.a P = insert u R := by
    ext x
    by_cases i : x = u
    · subst x; simp [s.one.1]
    simp [R,i]
  refine ⟨⟨g,by rw [all,Set.image_insert_eq,eq,ec],ec,ea,fun x hx =>
    ⟨one _ hx,fun i => i.symm ▸ adj⟩⟩,?_⟩
  intro x h a
  by_contra n
  have ew : e x ∈ B.out := ⟨fun v => h.1.2 ((e.eq_symm_apply.mpr v).symm ▸ c),
    fun v => n (e.eq_symm_apply.mpr v)⟩
  have eb := q.p.1.2 _ ea _ ew ((m.edges _ i.1.1.symm _ h.2).mpr a)
  obtain ⟨y,hy,j⟩ := eq.symm.subset eb
  have z := e.injective j
  subst y
  exact hy.elim h.1.1.1 (fun u => h.1.2 u.1)

lemma Tilt.two (t : Tilt A B k x y f P Q)
    (n : ¬ A.g.Adj A.a A.b)
    (o : ∀ r ∈ A.rem P v, A.g.Adj A.a r → r = d) :
    valence B.g (insert B.a Q) B.a ≤ 2 := by
  have sub : B.g.neighborSet B.a ∩ insert B.a Q ⊆ ({f v,f d} : Set V) := by
    rintro z ⟨g,i⟩
    change B.g.Adj B.a z at g
    have l : z ∈ Q := i.resolve_left g.ne'
    rw [t.openLeft] at l
    rw [← t.pole] at g
    rcases l with rfl|⟨r,hr,rfl⟩
    · exact (n ((t.card.edges _ t.hv.1.1.symm _ t.hv.1.2.symm).mp g)).elim
    by_cases a : r = v
    · exact Or.inl (congrArg f a)
    exact Or.inr (congrArg f (o _ ⟨hr.1,a⟩ ((t.card.edges _ t.hv.1.1.symm _ hr.2).mp g)))
  have l := Set.ncard_insert_le (f v) ({f d} : Set V)
  rw [Set.ncard_singleton] at l
  exact (Set.ncard_le_ncard sub).trans l

end OMA.Poles.Frame

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

lemma Braced.straight (m : Braced A B P Q e u) (p : A.Peak k P) (q : B.Peak k Q)
    (j : Anchored A B σ) (s : A.Spine P u z)
    (low : valence B.g (insert B.a Q) B.a ≤ 2) : A.Similar P B Q := by
  let U := insert A.a P
  let W := insert B.a Q
  have a : A.a ∈ U := Or.inl rfl
  have i : u ∈ U := Or.inr s.one.1
  have an : A.a ∉ P := fun h => (p.p.1.1 h).1 rfl
  have bn : B.a ∉ Q := fun h => (q.p.1.1 h).1 rfl
  have c : (A.g.induce U).Connected := (p.live.close p.p.1).rev.attach
  obtain ⟨f,b,l,h⟩ := j.two
  change f A.a = B.a at l
  change f A.b = B.b at b
  have on : OnSet A.g B.g f A.out := h.mono (fun _ k => k.2)
  have hn : OnSet A.g B.g f U := h.mono (Set.insert_subset p.ab (fun _ k => (p.p.1.1 k).2))
  have fp := p.image q (show f '' A.out = B.out by rw [out,out,away_image,l,b]) on
  have fw : f '' U = W := by unfold U W; rw [Set.image_insert_eq,fp,l]
  have ew : e '' U = W := m.whole
  let g := f.trans e.symm
  have id : g '' U = U := by
    change (e.symm ∘ f) '' U = U
    rw [Set.image_comp,fw,← ew]; simp
  have ge (x) : e (g x) = f x := e.apply_symm_apply _
  have ng : OnSet A.g A.g g U := by
    have d := Set.mapsTo_iff_image_subset.mpr id.subset
    intro x i y j
    rw [← m.edge _ (d i) _ (d j),ge,ge]
    exact hn x i y j
  have r : valence A.g U u ≤ 2 := by unfold U; rw [m.edge.val m.whole i,m.port]; exact low
  have gu : g A.a = u := e.injective (by rw [ge,l,m.port])
  rcases spin c ng id a i (Or.inr s.mem) (p.p.1.1 s.one.1).1.symm
      s.left.symm s.next r s.low gu with v|v
  · have t : f u = e A.a := (ge u).symm.trans (congrArg e v)
    refine ⟨f,Or.inl (stamp_of l b fp j.sameEdge ⟨on.mono p.p.1.1,?_,?_⟩)⟩
    · intro x hx
      rw [← l]; exact hn _ a _ (Or.inr hx)
    intro x hx
    rw [m.tip.2 _ (fp.subset (Set.mem_image_of_mem _ hx)),s.one.2 _ hx,← t,f.injective.eq_iff]
  have high (y) (hy : y ∈ W) : valence B.g W y = 2 := by
    obtain ⟨x,hx,rfl⟩ := ew.symm.subset hy
    exact (m.edge.val m.whole hx).symm.trans (v x hx)
  obtain ⟨f,l,b,h⟩ := j.one
  have on : OnSet A.g B.g f A.out := h.mono (fun _ k => k.1)
  have fp := p.image q (show f '' A.out = B.out by rw [out,out,away_image,l,b]) on
  refine ⟨f,Or.inl (stamp_of l b fp j.sameEdge ⟨on.mono p.p.1.1,?_,?_⟩)⟩
  · intro x hx
    exact (on.mono p.p.1.1).after_val fp hx an bn
      ((v x (Or.inr hx)).trans (high _ (Or.inr (fp.subset (Set.mem_image_of_mem _ hx)))).symm)
  intro x hx
  rw [← b]
  exact h _ p.ab.symm _ (p.p.1.1 hx).1

lemma Spine.recover (s : A.Spine P u z) (p : A.Peak k P) (q : B.Peak k Q)
    (m : Card A.g B.g v w e) (l : Narrow A.g A.a A.b {v})
    (c : e.symm B.a ∈ P) (d : e.symm B.b ∈ A.rem P v)
    (j : Anchored A B σ ∨ Anchored A B.flip σ) (n : ¬ A.g.Adj A.a A.b)
    (i : x ∈ A.rem P v) (g : A.Good A.out x) : A.Similar P B Q := by
  obtain ⟨t,a⟩ := s.brace p q m l c d
  rcases j with j|j
  · by_contra u
    obtain ⟨y,hy,f,h⟩ := j.front _ g.1
    rcases p.toss q h hy u g i.1.2 with (k|k)|k|k
    · exact u (t.straight p q j s (k.two n a))
    · exact (k.spinal l g i.2).more.not_only t.tip
    · exact s.more.not_only k.tip
    exact s.more.not_only k.tip
  obtain ⟨r,u⟩ := q.only_map p.flip j.symm.flip.one t.tip
  exact (s.more.not_only u).elim

end OMA.Poles.Frame

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

lemma Peak.place (p : A.Peak k P) (h : A.Twins v X Y) :
    (P = X ∧ A.rem P v = Y) ∨ (P = Y ∧ A.rem P v = X) := by
  have i {X Y : Set V} (h : A.Twins v X Y) : A.rem X v = Y := by
    have m : A.rem X v = (A.out \ {v}) \ X := by ext; simp [rem,side]; tauto
    rw [m,h.all]
    exact Set.Subset.antisymm (fun _ j => j.1.resolve_left j.2)
      (fun _ j => ⟨Or.inr j,Set.disjoint_left.mp h.sep.symm j⟩)
  rcases h.which p.p (p.size.symm ▸ p.lo) with rfl|rfl
  · exact Or.inl ⟨rfl,i h⟩
  exact Or.inr ⟨rfl,i h.swap⟩

lemma Peak.steps_of (p : A.Peak k P) (q : B.Peak k Q) (j : Anchored A B σ)
    (h : A.Twins v X Y) (l : ∀ x, 2 ≤ (B.g.neighborSet x).ncard) (f : NearHigh A.g)
    (n : ¬ Nonempty (A.g ≃g B.g)) : ∃ x ∈ A.rem P v, A.Good A.out x := by
  apply p.steps q j h.one _ l f n
  rcases p.place h with ⟨_,i⟩|⟨_,i⟩
  · rw [i]; exact h.q.2
  rw [i]; exact h.p.2

lemma Spine.bent (s : A.Spine P u z) (p : A.Peak k P) (q : B.Peak k Q)
    (m : Card A.g B.g v w e) (h : A.Twins v X Y) (j : Anchored A B σ)
    (c : e.symm B.a ∈ X) (d : e.symm B.b ∈ Y)
    (i : x ∈ A.rem P v) (g : A.Good A.out x) : A.Similar P B Q := by
  rcases p.place h with ⟨r,t⟩|⟨r,t⟩
  · exact s.recover p q m h.one (r.symm ▸ c) (t.symm ▸ d) (Or.inl j) h.ne i g
  exact (s.recover (B := B.flip) (σ := σ) p q.flip m h.one
    (r.symm ▸ d) (t.symm ▸ c) (Or.inr j) h.ne i g).rev

lemma Peak.paired (p : A.Peak k P) (q : B.Peak k Q) (j : Anchored A B σ)
    (m : Card A.g B.g v w e) (h : A.Twins v X Y) (g : B.Twins w S T)
    (c : e.symm B.a ∈ X) (d : e.symm B.b ∈ Y)
    (l : ∀ x, 2 ≤ (B.g.neighborSet x).ncard) (r : ∀ x, 2 ≤ (A.g.neighborSet x).ncard)
    (a : NearHigh A.g) (b : NearHigh B.g)
    (n : ¬ Nonempty (A.g ≃g B.g)) : A.Similar P B Q ∧ A.Similar (A.rem P v) B (B.rem Q w) := by
  obtain ⟨x,hx,f⟩ := p.steps_of q j h l a n
  obtain ⟨y,hy,z⟩ := q.steps_of p j.symm g r b (fun o => n ⟨o.some.symm⟩)
  suffices i : A.Similar P B Q from
    ⟨i,p.matched_rem q j (p.some_min h.one hx f) h.one g.one a i⟩
  by_contra o
  obtain ⟨u,t,s|s⟩ := q.forces p j.symm g.one (fun i => o i.symm) hy z
  · exact o (s.bent p q m h j c d hx f)
  have i := s.bent p.flip q.flip m h.swap.flip j.flip d c (x := x)
    (by rw [rem_flip]; exact hx) (by rw [flip_out]; exact f.rev)
  exact o i.flip.rev

lemma Twins.reassemble (t : A.Links B σ) (h : A.Twins v P Q) (g : B.Twins w X Y)
    (e' : Card A.g B.g v w e) (a : e A.a ∈ X) (b : e A.b ∈ Y)
    (c : e.symm B.a ∈ P) (d : e.symm B.b ∈ Q)
    (r : A.Similar P B X ∧ A.Similar Q B Y ∨ A.Similar P B Y ∧ A.Similar Q B X) :
    Nonempty (A.g ≃g B.g) := by
  have l := live_of_bicon A t.ca t.ab
  have s := g.slice.image e'.inverse.edges
  rw [e'.inverse.remaining] at s
  obtain ⟨L,M,N,O,n,m,k,w,i,j,p,q⟩ := h.slice.chains s
    ⟨_,Or.inr a,e.symm_apply_apply _⟩
    ⟨fun f => (g.p.1.1 a).1 (e.eq_symm_apply.mp f),fun f => (g.p.1.1 a).2 (e.eq_symm_apply.mp f)⟩
    ⟨_,Or.inr b,e.symm_apply_apply _⟩
    ⟨fun f => (g.q.1.1 b).1 (e.eq_symm_apply.mp f),fun f => (g.q.1.1 b).2 (e.eq_symm_apply.mp f)⟩
    (Or.inr c) (h.p.1.1 c) (Or.inr d) (h.q.1.1 d) (h.strand l t.ab)
    (by rw [← slab_rev]; exact h.swap.flip.strand (by rw [flip_out]; exact l.rev) t.ab.symm)
    t.ca
  have ia : A.Read P (L ++ M) := i
  have ja : A.flip.Read Q (N ++ O) := by rw [Read,slab_rev]; exact j
  have ac : e.symm '' B.slab X ⊆ {x | x ≠ v} := by
    rw [← e'.inverse.remaining,g.slice.cov]
    exact Set.image_mono Set.subset_union_left
  have bc : e.symm '' B.slab Y ⊆ {x | x ≠ v} := by
    rw [← e'.inverse.remaining,g.slice.cov]
    exact Set.image_mono Set.subset_union_right
  have pb : B.Read Y (M ++ N) := by
    change Chain B.g B.a B.b (B.slab Y) _
    simpa only [Equiv.apply_symm_apply,Equiv.image_symm_image] using p.image (e'.edges.mono bc)
  have qb : B.flip.Read X (O ++ L) := by
    rw [Read,slab_rev]
    change Chain B.g B.b B.a (B.slab X) _
    simpa only [Equiv.apply_symm_apply,Equiv.image_symm_image] using q.image (e'.edges.mono ac)
  have o : (SimilarWord (L ++ M) (M ++ N) ∧ SimilarWord (N ++ O) (O ++ L)) ∨
      (SimilarWord (L ++ M) (O ++ L) ∧ SimilarWord (N ++ O) (M ++ N)) := by
    rcases r with ⟨u,v⟩|⟨u,v⟩
    · exact Or.inr ⟨u.rev.read ia qb,v.flip.read ja pb⟩
    exact Or.inl ⟨u.read ia pb,v.flip.rev.read ja qb⟩
  rcases four_segments n m k w o with z|z
  · exact h.order g.swap t.ab t.cd ia ja pb qb z
  exact h.order (B := B.flip) g.flip t.ab t.cd.symm ia ja qb pb z

end OMA.Poles.Frame

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

theorem Peak.single (p : A.Peak k P) (q : B.Peak k Q) (j : Anchored A B σ)
    (s : Narrow A.g A.a A.b {v})
    (l : ∀ x, 2 ≤ (B.g.neighborSet x).ncard) (r : ∀ x, 2 ≤ (A.g.neighborSet x).ncard)
    (a : NearHigh A.g) (b : NearHigh B.g) : Nonempty (A.g ≃g B.g) := by
  by_contra no
  obtain ⟨e,i,m⟩ := j.links.cards v
  have f : Card A.g B.g v (σ v) e := ⟨i,m⟩
  have w := (p.solo s).1
  have g : e.symm B.a ∈ A.out ∧ e.symm B.b ∈ A.out := by
    by_contra ne
    have t : ¬ SamePair (e A.a) (e A.b) B.a B.b := by
      intro t
      have n : Narrow A.g A.a A.b {v,v} := by simpa using s
      have := p.n
      have := p.lo
      exact no (j.links.narrow_iso (by omega) n s.solo.1 s.solo.2 m t)
    obtain ⟨d,hd,u|u⟩ := pair_overlap q.ab t ne
    · exact no (p.share q s f j hd u a l)
    exact no (p.flip.share (A := A.flip) (B := B.flip) q.flip s.flip f j.flip ⟨hd.2,hd.1⟩ u.swap a l)
  have t := Twins.from_cross j p.tri p.lo p.n.ge p.thin w f g.1 g.2
  have α : e A.a ∈ B.out := ⟨fun h => g.1.1 (e.eq_symm_apply.mpr h |>.symm),
    fun h => g.2.1 (e.eq_symm_apply.mpr h |>.symm)⟩
  have β : e A.b ∈ B.out := ⟨fun h => g.1.2 (e.eq_symm_apply.mpr h |>.symm),
    fun h => g.2.2 (e.eq_symm_apply.mpr h |>.symm)⟩
  have u : Card B.g A.g (σ v) (σ.symm (σ v)) e.symm := by rw [σ.symm_apply_apply]; exact f.inverse
  have h := Twins.from_cross j.symm q.tri q.lo q.n.ge q.thin (j.outside w) u α β
  rw [σ.symm_apply_apply] at h
  have z := p.paired q j f h t (self_part _ g.1) (self_part _ g.2) l r a b no
  apply no
  apply Twins.reassemble j.links h t f (self_part _ α) (self_part _ β)
    (self_part _ g.1) (self_part _ g.2)
  rcases p.place h with ⟨o,m⟩|⟨o,m⟩ <;> rcases q.place t with ⟨k,n⟩|⟨k,n⟩ <;>
    rw [m,n,o,k] at z <;> tauto

lemma not_dense (p : A.Peak k P) (n : ¬ A.Dense) : ∃ v, Narrow A.g A.a A.b {v} := by
  unfold Dense at n
  push Not at n
  obtain ⟨X,i,h⟩ := n
  obtain ⟨x,hx⟩ := conn_nonempty i.2
  have s := Set.ncard_le_one_iff_subsingleton.mp (show X.ncard ≤ 1 by omega)
  exact ⟨x,singleton p.live (i.1.1 hx) (fun z hz g => g.ne (s hx (i.1.2 _ hx _ hz g)))⟩

theorem Peak.reconstruct (p : A.Peak k P) (q : B.Peak k Q) (j : Anchored A B σ)
    (l : ∀ x, 2 ≤ (B.g.neighborSet x).ncard) (r : ∀ x, 2 ≤ (A.g.neighborSet x).ncard)
    (a : NearHigh A.g) (b : NearHigh B.g) (n : ¬ A.Separated A.out) :
    Nonempty (A.g ≃g B.g) := by
  by_cases t : A.Dense
  · obtain ⟨S,m⟩ := no_third_good p.tri p.conn p.ab n
    obtain ⟨x,hx,ax⟩ := m.left
    obtain ⟨y,hy,by'⟩ := m.right
    have f : S = {y,x} := (m.ends a hx ax hy by').trans (Set.pair_comm _ _)
    have yx : y ≠ x := by
      intro i
      have z := t S ⟨m.closed,m.conn⟩
      simp [f,i] at z
    exact j.even_two p.lo p.n p.thin p.tri t p.p p.size l (f ▸ m) yx by' ax a
  obtain ⟨v,m⟩ := not_dense p t
  exact p.single q j m l r a b

end OMA.Poles.Frame

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} {A B : Frame V} {G H : SimpleGraph V} {S T U P Q : Set V}
  {a b d x y z v w : V} {c r u t p q m h : Color V} {e : V ≃ V} {k : ℕ} {j : Bool}

private def Frame.ink (A : Frame V) (S : Set V) := (A.stamp S).color

lemma Frame.ink_rev (A : Frame V) (S : Set V) : (A.ink S).flip = A.flip.ink S := rfl

lemma Frame.ink_eq : A.ink S = B.ink T ↔ ∃ e, (A.stamp S).Matches (B.stamp T) e :=
  Tile.color_eq

lemma Frame.ink_size (A : Frame V) (S : Set V) : (A.ink S).size = S.ncard := rfl

lemma Frame.ink_part (s : (A.stamp S).Matches (B.stamp T) e) (x : V) :
    A.ink (S \ {x}) = B.ink (T \ {e x}) := by
  refine ink_eq.mpr ⟨_,s.1,s.2.1,?_,s.2.2.2.mono
    (Set.union_subset_union Set.Subset.rfl Set.sdiff_subset)⟩
  change e '' (S \ {x}) = T \ {e x}
  rw [Set.image_sdiff e.injective,Set.image_singleton,show e '' S = T from s.2.2.1]

lemma Frame.Only.unique (a : A.Only S x) (b : A.Only S y) : x = y :=
  (b.2 _ a.1).mp ((a.2 _ a.1).mpr rfl)

lemma Frame.Only.send (o : A.Only S x) (s : (A.stamp S).Matches (B.stamp T) e) :
    B.Only T (e x) := by
  rw [← show e '' S = T from s.2.2.1]
  refine ⟨Set.mem_image_of_mem _ o.1,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [(stamp_fits s).right _ hz,o.2 _ hz,e.injective.eq_iff]

private structure Frame.Corner (A : Frame V) (S : Set V) (x : V) : Prop where
  away : S ⊆ A.out
  edge : A.g.Adj A.a A.b
  one : A.Only S x
  left : A.g.Adj A.a x

lemma Frame.Corner.send (o : A.Corner S x) (s : (A.stamp S).Matches (B.stamp T) e) :
    B.Corner T (e x) := by
  have a : e A.a = B.a := s.1
  have b : e A.b = B.b := s.2.1
  refine ⟨?_,?_,o.one.send s,((stamp_fits s).left _ o.one.1).mpr o.left⟩
  · rw [← (show e '' S = T from s.2.2.1),← mapped_out (A := A) (B := B) (Or.inl ⟨a,b⟩)]
    exact Set.image_mono o.away
  rw [← a,← b]
  exact (s.2.2.2 _ (Or.inl (Or.inl rfl)) _ (Or.inl (Or.inr rfl))).mpr o.edge

lemma Frame.Corner.inner (o : A.Corner S x) (s : (A.stamp S).Matches (B.stamp T) e) :
    (A.turn x).ink (S \ {x}) = (B.turn (e x)).ink (T \ {e x}) := by
  refine ink_eq.mpr ⟨_,s.1,rfl,?_,s.2.2.2.mono ?_⟩
  · change e '' (S \ {x}) = T \ {e x}
    rw [Set.image_sdiff e.injective,Set.image_singleton,show e '' S = T from s.2.2.1]
  rintro z ((h|h)|h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr ((show z = x from h).symm ▸ o.one.1)
  exact Or.inr h.1

lemma Frame.Corner.rigid (o : A.Corner S x) (t : B.Corner T y)
    (f : (A.turn x).ink (S \ {x}) = (B.turn y).ink (T \ {y})) : A.ink S = B.ink T := by
  classical
  obtain ⟨e,s⟩ := ink_eq.mp f
  have ea : e A.a = B.a := s.1
  have ex : e x = y := s.2.1
  have et : e '' (S \ {x}) = T \ {y} := s.2.2.1
  have h : e '' S = T := by
    have j : S = insert x (S \ {x}) := by ext z; by_cases i : z = x <;> simp [i,o.one.1]
    rw [j,Set.image_insert_eq,et,ex]
    ext z
    by_cases i : z = y <;> simp [i,t.one.1]
  let f := e.trans (Equiv.swap (e A.b) B.b)
  have fb : f A.b = B.b := Equiv.swap_apply_left _ _
  have a : f A.a = B.a := (Equiv.swap_apply_of_ne_of_ne (e.injective.ne o.edge.ne)
    (fun i => t.edge.ne (ea.symm.trans i))).trans ea
  have l : Set.EqOn f e S := fun _ i => Equiv.swap_apply_of_ne_of_ne
    (e.injective.ne (o.away i).2) (t.away (h.subset (Set.mem_image_of_mem _ i))).2
  have m : OnSet A.g B.g e (insert A.a S) := by
    refine s.2.2.2.mono ?_
    rintro z (rfl|i)
    · exact Or.inl (Or.inl rfl)
    by_cases j : z = x
    · exact Or.inl (Or.inr j)
    exact Or.inr ⟨i,j⟩
  refine ink_eq.mpr ⟨_,stamp_of a fb ((Set.image_congr l).trans h) (iff_of_true t.edge o.edge)
    ⟨?_,?_,?_⟩⟩
  · intro u i v j
    rw [l i,l j]
    exact m _ (Or.inr i) _ (Or.inr j)
  · intro u i
    rw [← ea,l i]
    exact m _ (Or.inl rfl) _ (Or.inr i)
  intro u i
  rw [l i,t.one.2 _ (h.subset (Set.mem_image_of_mem _ i)),o.one.2 _ i,← ex,e.injective.eq_iff]

lemma Frame.Corner.small [Finite V] (o : A.Corner S x) (h : Solid A.g (A.slab S)) :
    Solid (A.turn x).g ((A.turn x).slab (S \ {x})) := by
  have sub : (A.turn x).slab (S \ {x}) ⊆ A.slab S := by
    rintro u ((l|l)|i)
    · exact Or.inl (Or.inl l)
    · exact Or.inr ((show u = x from l).symm ▸ o.one.1)
    exact Or.inr i.1
  refine (Solid.single_edge o.left).close h Set.subset_union_left sub ?_
  intro u i l v j g
  have t : u ∈ S \ {x} := i.resolve_left l
  rcases j with (rfl|j)|j
  · exact Or.inl (Or.inl rfl)
  · exact (t.2 ((o.one.2 _ t.1).mp ((show v = A.b from j) ▸ g.symm))).elim
  by_cases k : v = x
  · exact Or.inl (Or.inr k)
  exact Or.inr ⟨j,k⟩

end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} {A B : Frame V} {G H : SimpleGraph V} {S T U P Q : Set V}
  {a b d x y z v w : V} {c r u t p q m h : Color V} {e : V ≃ V} {k : ℕ} {j : Bool}

namespace Color

private def face (j : Bool) (c : Color V) := if j then c.flip else c

lemma face_face (j : Bool) (c : Color V) : (c.face j).face j = c := by
  cases j <;> simp [face,flip_flip]

lemma face_size (j : Bool) (c : Color V) : (c.face j).size = c.size := by
  cases j <;> simp [face,size_flip]

lemma face_inj (h : c.face j = r.face j) : c = r := by
  rw [← face_face j c,h,face_face]

private def Firm (c : Color V) := ∃ A : Frame V, ∃ S, c = A.ink S ∧ Solid A.g (A.slab S)

lemma firm_ink : (A.ink S).Firm ↔ Solid A.g (A.slab S) := by
  refine ⟨?_,fun h => ⟨_,_,rfl,h⟩⟩
  rintro ⟨B,T,i,g⟩
  obtain ⟨e,s⟩ := ink_eq.mp i.symm
  have f := g.image s.2.2.2
  rwa [show e '' B.slab T = A.slab S from s.full] at f

lemma Firm.flip (g : c.Firm) : c.flip.Firm := by
  obtain ⟨A,S,rfl,h⟩ := g
  rw [ink_rev,firm_ink,slab_rev]; exact h

lemma Firm.face (g : c.Firm) (j : Bool) : (c.face j).Firm := by
  cases j
  · exact g
  exact g.flip

private def Root (c r : Color V) :=
  ∃ A : Frame V, ∃ S x, A.Corner S x ∧ c = A.ink S ∧ r = (A.turn x).ink (S \ {x})

private def Ended (c : Color V) := ∃ r, c.Root r

private def Loss (c r : Color V) :=
  ∃ A : Frame V, ∃ S x, x ∈ S ∧ c = A.ink S ∧ r = A.ink (S \ {x})

private def Shrink (c r : Color V) :=
  ∃ A : Frame V, ∃ S x, A.Good S x ∧ c = A.ink S ∧ r = A.ink (S \ {x})

lemma Root.ink (o : (A.ink S).Root r) :
    ∃ x, A.Corner S x ∧ r = (A.turn x).ink (S \ {x}) := by
  obtain ⟨B,T,x,h,i,rfl⟩ := o
  obtain ⟨e,m⟩ := ink_eq.mp i.symm
  exact ⟨_,h.send m,h.inner m⟩

lemma Root.fn (o : c.Root r) (p : c.Root u) : r = u := by
  obtain ⟨A,S,x,h,rfl,rfl⟩ := o
  obtain ⟨y,j,rfl⟩ := p.ink
  rw [h.one.unique j.one]

lemma Root.inj (o : c.Root r) (p : t.Root r) : c = t := by
  obtain ⟨A,S,x,h,rfl,rfl⟩ := o
  obtain ⟨B,T,y,j,rfl,s⟩ := p
  exact h.rigid j s

lemma Root.firm [Finite V] (o : c.Root r) (g : c.Firm) : r.Firm := by
  obtain ⟨A,S,x,h,rfl,rfl⟩ := o
  exact firm_ink.mpr (h.small (firm_ink.mp g))

lemma Root.size [Finite V] (o : c.Root r) : r.size + 1 = c.size := by
  obtain ⟨A,S,x,h,rfl,rfl⟩ := o
  exact Set.ncard_sdiff_singleton_add_one h.one.1 (Set.toFinite _)

lemma Loss.ink (o : (A.ink S).Loss r) :
    ∃ x ∈ S, r = A.ink (S \ {x}) := by
  obtain ⟨B,T,x,h,i,rfl⟩ := o
  obtain ⟨e,m⟩ := ink_eq.mp i.symm
  have t : e '' T = S := m.2.2.1
  exact ⟨_,t.subset (Set.mem_image_of_mem _ h),ink_part m x⟩

lemma Shrink.ink (o : (A.ink S).Shrink r) :
    ∃ x, A.Good S x ∧ r = A.ink (S \ {x}) := by
  obtain ⟨B,T,x,h,i,rfl⟩ := o
  obtain ⟨e,m⟩ := ink_eq.mp i.symm
  have g := h.image (stamp_fits m)
  rw [show e '' T = S from m.2.2.1] at g
  exact ⟨_,g,ink_part m x⟩

lemma Shrink.loss (o : c.Shrink r) : c.Loss r := by
  obtain ⟨A,S,x,h,rfl,rfl⟩ := o
  exact ⟨_,_,_,h.1,rfl,rfl⟩

lemma Shrink.flip (o : c.Shrink r) : c.flip.Shrink r.flip := by
  obtain ⟨A,S,x,h,rfl,rfl⟩ := o
  exact ⟨_,_,_,h.rev,rfl,rfl⟩

lemma Shrink.face (o : c.Shrink r) (j) : (c.face j).Shrink (r.face j) := by
  cases j
  · exact o
  exact o.flip

lemma Loss.face (o : c.Loss r) (j) : (c.face j).Loss (r.face j) := by
  obtain ⟨A,S,x,h,rfl,rfl⟩ := o
  cases j
  · exact ⟨A,_,_,h,rfl,rfl⟩
  exact ⟨A.flip,_,_,h,rfl,rfl⟩

end Color

lemma Frame.Corner.firm_loss (g : A.Corner S x)
    (h : Solid A.g (A.slab (S \ {x}))) : S = {x} := by
  apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr g.one.1)
  intro u hu
  by_contra f
  have i : A.b ∈ A.slab (S \ {x}) \ {A.a} := ⟨Or.inl (Or.inr rfl),g.edge.ne'⟩
  have j : u ∈ A.slab (S \ {x}) \ {A.a} := ⟨Or.inr ⟨hu,f⟩,(g.away hu).1⟩
  obtain ⟨w,rfl,z,hz,k,a⟩ := part_cross (h.2 A.a) i j (Set.mem_singleton _) (g.away hu).2
  have s : z ∈ S \ {x} := hz.1.resolve_left (fun i => i.elim hz.2 k)
  exact s.2 ((g.one.2 _ s.1).mp a)

end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} {A B : Frame V} {G H : SimpleGraph V} {S T U P Q : Set V}
  {a b d x y z v w : V} {c r u t p q m h : Color V} {e : V ≃ V} {k : ℕ} {j : Bool}

namespace Color

lemma empty (a : A.g.Adj A.a A.b) (b : B.g.Adj B.a B.b) :
    A.ink ∅ = B.ink ∅ := by
  classical
  let e := Equiv.swap A.a B.a
  have f : e A.a = B.a := Equiv.swap_apply_left _ _
  let d := e.trans (Equiv.swap (e A.b) B.b)
  have g : d A.a = B.a := (Equiv.swap_apply_of_ne_of_ne
    (e.injective.ne a.ne) (fun i => b.ne (f.symm.trans i))).trans f
  exact ink_eq.mpr ⟨d,stamp_of g (Equiv.swap_apply_left _ _) (Set.image_empty _)
    (iff_of_true b a) ⟨fun _ i => i.elim,fun _ i => i.elim,fun _ i => i.elim⟩⟩

private def D (j : Bool) (c t : Color V) := ∃ r, c.Root r ∧ t.Loss (r.face j)

variable [Finite V]

lemma Root.zero (o : c.Root r) (h : c.size = 1) (p : t.Root u) (i : t.size = 1) : c = t := by
  have s : r.size = 0 := by have := o.size; omega
  have m : u.size = 0 := by have := p.size; omega
  suffices r = u from o.inj (this.symm ▸ p)
  obtain ⟨A,S,x,a,rfl,rfl⟩ := o
  obtain ⟨B,T,y,b,rfl,rfl⟩ := p
  rw [ink_size,Set.ncard_eq_zero] at s m
  rw [s,m]
  exact empty a.left b.left

lemma Root.peel (o : c.Root r) (p : t.Root u) (g : c.Firm) (n : 2 ≤ t.size)
    (h : t.Loss (r.face j)) : (r.face j).D j (u.face j) := by
  obtain ⟨A,S,x,a,rfl,rfl⟩ := p
  obtain ⟨v,hv,f⟩ := h.ink
  have l : x ≠ v := by
    rintro rfl
    have z := (o.firm g).face j
    rw [f,firm_ink] at z
    rw [ink_size,a.firm_loss z,Set.ncard_singleton] at n
    omega
  have w : A.Corner (S \ {v}) x := ⟨Set.Subset.trans Set.sdiff_subset a.away,
    a.edge,⟨⟨a.one.1,l⟩,fun _ m => a.one.2 _ m.1⟩,a.left⟩
  rw [f]
  refine ⟨_,⟨_,_,_,w,rfl,rfl⟩,Loss.face ?_ j⟩
  refine ⟨A.turn x,S \ {x},v,⟨hv,l.symm⟩,rfl,?_⟩
  rw [Set.sdiff_sdiff_comm]

lemma collapse (F : Set (Color V))
    (s : ∀ c ∈ F, c.size = k) (g : ∀ c ∈ F, c.Firm)
    (h : ∀ c ∈ F, ∃ t ∈ F, c.D j t) : F.Subsingleton := by
  induction k generalizing F with
  | zero =>
    intro c i
    obtain ⟨_,_,_,o,_⟩ := h c i
    have := o.size
    rw [s c i] at this
    omega
  | succ k ih =>
    let L := {v | ∃ c ∈ F, ∃ r, c.Root r ∧ v = r.face j}
    have size : ∀ v ∈ L, v.size = k := by
      rintro _ ⟨c,i,r,o,rfl⟩
      rw [face_size]
      exact Nat.succ.inj (o.size.trans (s c i))
    have firm : ∀ v ∈ L, v.Firm := by
      rintro _ ⟨c,i,r,o,rfl⟩
      exact (o.firm (g c i)).face j
    intro c i t l
    obtain ⟨_,_,r,o,_⟩ := h c i
    obtain ⟨_,_,u,p,_⟩ := h t l
    by_cases n : k = 0
    · subst k
      exact o.zero (s c i) p (s t l)
    have step : ∀ v ∈ L, ∃ w ∈ L, v.D j w := by
      rintro _ ⟨a,b,x,d,rfl⟩
      obtain ⟨y,m,z,f,e⟩ := h a b
      obtain ⟨_,_,w,q,_⟩ := h y m
      rw [← d.fn f] at e
      exact ⟨_,⟨y,m,w,q,rfl⟩,d.peel q (g a b) (by rw [s y m]; omega) e⟩
    have z := face_inj (ih L size firm step ⟨c,i,r,o,rfl⟩ ⟨t,l,u,p,rfl⟩)
    exact o.inj (z.symm ▸ p)

end Color
end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} {A B : Frame V} {G H : SimpleGraph V} {S T U P Q : Set V}
  {a b d x y z v w : V} {c r u t p q m h : Color V} {e : V ≃ V} {k : ℕ} {j : Bool}

namespace Color

private structure Ready (k : ℕ) (c : Color V) : Prop where
  size : c.size = k
  firm : c.Firm
  small : ∃ r, c.Shrink r

lemma Ready.face (l : Ready k c) (j) : Ready k (c.face j) := by
  obtain ⟨r,s⟩ := l.small
  exact ⟨(face_size _ _).trans l.size,l.firm.face j,_,s.face j⟩

private def Pick (j : Bool) (c d u v : Color V) : Prop :=
  ∀ ⦃r⦄, d.Shrink r → c ≠ u → c ≠ v →
    (c.D j u ∨ c.D j v) ∧ (u.Root (r.face j) ∨ v.Root (r.face j))

lemma Pick.swap (o : Pick j c p u q) : Pick j c p q u :=
  fun _ s n m => ⟨(o s m n).1.symm,(o s m n).2.symm⟩

lemma Pick.move (o : Pick j c p u q) (b : Ready k p) (m : c ≠ u) (n : c ≠ q)
    {F : Set (Color V)} (i : u ∈ F) (l : q ∈ F) : ∃ t ∈ F, c.D j t := by
  obtain ⟨r,s⟩ := b.small
  exact (o s m n).1.elim (fun e => ⟨_,i,e⟩) (fun e => ⟨_,l,e⟩)

variable [Finite V]

lemma Pick.common (a : Ready k c) (b : Ready k p) (d : Ready k q)
    (l : Pick j p c q c) (h : Pick j q c p c) : p = q := by
  by_contra n
  obtain ⟨r,s⟩ := a.small
  have aa : c.Root (r.face j) := by
    by_contra f
    have m : p ≠ c := by
      rintro rfl
      exact f ((h s (Ne.symm n) (Ne.symm n)).2.resolve_right f)
    have i : q ≠ c := by
      rintro rfl
      exact f ((l s n n).2.resolve_right f)
    exact n (((h s (Ne.symm n) i).2.resolve_right f).inj ((l s n m).2.resolve_right f))
  have cc : c.D j c := by
    refine ⟨_,aa,?_⟩
    rw [face_face]
    exact s.loss
  let F : Set (Color V) := {p,q,c}
  have e : ∀ z ∈ F, Ready k z := by
    rintro z (rfl|rfl|rfl)
    · exact b
    · exact d
    exact a
  have g : ∀ z ∈ F, ∃ t ∈ F, z.D j t := by
    rintro z (rfl|rfl|rfl)
    · by_cases i : z = c
      · exact ⟨c,by simp [F],by rw [i]; exact cc⟩
      exact l.move a n i (by simp [F]) (by simp [F])
    · by_cases i : z = c
      · exact ⟨c,by simp [F],by rw [i]; exact cc⟩
      exact h.move a (Ne.symm n) i (by simp [F]) (by simp [F])
    exact ⟨_,by simp [F],cc⟩
  exact n (collapse F (fun _ i => (e _ i).size) (fun _ i => (e _ i).firm) g
    (by simp [F]) (by simp [F]))

lemma picks (a : Ready k c) (b : Ready k p) (d : Ready k u) (f : Ready k q)
    (l : Pick j c p u q) (m : Pick j p c u q) (n : Pick j u q c p) (o : Pick j q u c p) :
    (c = u ∧ p = q) ∨ (c = q ∧ p = u) := by
  by_cases g : c = u
  · subst u
    exact Or.inl ⟨rfl,Pick.common a b f m.swap o.swap⟩
  by_cases h : c = q
  · subst q
    exact Or.inr ⟨rfl,Pick.common a b d m n.swap⟩
  by_cases i : p = u
  · subst u
    exact Or.inr ⟨Pick.common b a f l.swap o,rfl⟩
  by_cases w : p = q
  · subst q
    exact Or.inl ⟨Pick.common b a d l n,rfl⟩
  let F : Set (Color V) := {c,p,u,q}
  have e : ∀ z ∈ F, Ready k z := by
    rintro z (rfl|rfl|rfl|rfl)
    · exact a
    · exact b
    · exact d
    exact f
  have v : ∀ z ∈ F, ∃ t ∈ F, z.D j t := by
    rintro z (rfl|rfl|rfl|rfl)
    · exact l.move b g h (by simp [F]) (by simp [F])
    · exact m.move a i w (by simp [F]) (by simp [F])
    · exact n.move f (Ne.symm g) (Ne.symm i) (by simp [F]) (by simp [F])
    exact o.move d (Ne.symm h) (Ne.symm w) (by simp [F]) (by simp [F])
  exact (g (collapse F (fun _ i => (e _ i).size) (fun _ i => (e _ i).firm) v
    (by simp [F]) (by simp [F]))).elim

end Color
end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} {A B : Frame V} {G H : SimpleGraph V} {S T U P Q : Set V}
  {a b d x y z v w : V} {c r u t p q m h : Color V} {e : V ≃ V} {k : ℕ} {j : Bool}

namespace Color

private def rho : Color V → Color V := Quotient.map (fun t => Tile.mk t.g t.b t.b t.body) (by
  rintro a b ⟨e,h⟩
  refine ⟨e,h.2.1,h.2.1,h.2.2.1,h.2.2.2.mono ?_⟩
  rintro z ((i|i)|i)
  · exact Or.inl (Or.inr i)
  · exact Or.inl (Or.inr i)
  exact Or.inr i)

private def Few (c : Color V) := ∃ A : Frame V, ∃ S x, c = A.ink S ∧ A.Only S x

lemma few_ink : (A.ink S).Few ↔ ∃ x, A.Only S x := by
  constructor
  · rintro ⟨B,T,x,i,j⟩
    obtain ⟨e,s⟩ := ink_eq.mp i.symm
    exact ⟨_,j.send s⟩
  rintro ⟨x,t⟩
  exact ⟨_,_,_,rfl,t⟩

lemma few_rho_ink : (A.ink S).rho.Few ↔ ∃ x, A.Only S x :=
  few_ink (A := ⟨A.g,A.b,A.b⟩) (S := S)

lemma Ended.few (o : c.Ended) : c.rho.Few := by
  obtain ⟨_,A,S,x,h,rfl,rfl⟩ := o
  exact few_rho_ink.mpr ⟨x,h.one⟩

lemma Ended.keep (o : c.Ended) (s : c.Shrink r) : r.Ended := by
  obtain ⟨A,S,v,h,rfl,rfl⟩ := s
  obtain ⟨_,m⟩ := o
  obtain ⟨x,t,rfl⟩ := m.ink
  have n : x ≠ v := by
    obtain ⟨y,i,l⟩ := h.2.1.nbr
    obtain ⟨z,j,a⟩ := (h.2.2 y ⟨i,l.ne'⟩).2
    exact ((t.one.2 _ (part_sub j).1).mp a) ▸ (show z ≠ v from (part_sub j).2)
  exact ⟨_,A,S \ {v},x,⟨Set.Subset.trans Set.sdiff_subset t.away,t.edge,
    ⟨⟨t.one.1,n⟩,fun _ i => t.one.2 _ i.1⟩,t.left⟩,rfl,rfl⟩

private def Bare (c : Color V) := ∀ ⦃r⦄, c.Shrink r → r.flip.rho.Few

variable [Finite V]

lemma Ended.many (o : c.Ended) (g : c.Firm) (n : 2 ≤ c.size) : ¬ c.flip.rho.Few := by
  obtain ⟨_,A,S,x,h,rfl,rfl⟩ := o
  rw [ink_rev,few_rho_ink]
  rintro ⟨y,t⟩
  have eq : x = y := (t.2 _ h.one.1).mp h.left
  have b : ¬ S ⊆ ({x} : Set V) := by
    intro l
    have := Set.ncard_le_ncard l
    rw [Set.ncard_singleton] at this
    rw [ink_size] at n
    omega
  obtain ⟨z,i,j⟩ := Set.not_subset.mp b
  have a : A.a ∈ A.slab S \ {x} := ⟨Or.inl (Or.inl rfl),h.left.ne⟩
  have u : z ∈ A.slab S \ {x} := ⟨Or.inr i,j⟩
  obtain ⟨w,hw,v,hv,l,e⟩ := part_cross ((firm_ink.mp g).2 x) a u
    (show A.a ∈ ({A.a,A.b} : Set V) from Or.inl rfl)
    (fun i' => i'.elim (h.away i).1 (h.away i).2)
  have vv : v ∈ S := hv.1.resolve_left l
  apply hv.2
  rcases hw with rfl | rfl
  · exact ((t.2 _ vv).mp e).trans eq.symm
  exact (h.one.2 _ vv).mp e

lemma Ended.chiral (o : c.Ended) (g : c.Firm) (n : 2 ≤ c.size) : ¬ c.flip.Ended :=
  fun p => o.many g n p.few

end Color
end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} {A B : Frame V} {G H : SimpleGraph V} {S T U P Q : Set V}
  {a b d x y z v w : V} {c r u t p q m h : Color V} {e : V ≃ V} {k : ℕ} {j : Bool}

lemma extend_point (e : V ≃ V) (a b : V) (f : a ∉ S) (g : b ∉ e '' S) :
    ∃ d : V ≃ V, d a = b ∧ Set.EqOn d e S := by
  classical
  exact ⟨e.trans (Equiv.swap (e a) b),Equiv.swap_apply_left _ _,
    fun x i => Equiv.swap_apply_of_ne_of_ne (e.injective.ne (fun j => f (j ▸ i)))
      (fun j => g ⟨_,i,j⟩)⟩

lemma extend_two (e : V ≃ V) (l : S ⊆ A.out) (g : e '' S ⊆ B.out)
    (a : A.a ≠ A.b) (b : B.a ≠ B.b) :
    ∃ d : V ≃ V, d A.a = B.a ∧ d A.b = B.b ∧ Set.EqOn d e S := by
  obtain ⟨f,u,v⟩ := extend_point e A.a B.a (fun i => (l i).1 rfl) (fun i => (g i).1 rfl)
  have q : B.b ∉ f '' insert A.a S := by
    rw [Set.image_insert_eq,u,Set.image_congr v]
    exact fun i => i.elim b.symm (fun h => (g h).2 rfl)
  obtain ⟨d,m,n⟩ := extend_point f A.b B.b (fun i => i.elim a.symm (fun h => (l h).2 rfl)) q
  exact ⟨_,(n (Set.mem_insert _ _)).trans u,m,fun _ i => (n (Or.inr i)).trans (v i)⟩

lemma Frame.Fits.ink (f : A.Fits B e S) (eq : e '' S = T) (l : S ⊆ A.out) (g : T ⊆ B.out)
    (a : A.g.Adj A.a A.b) (b : B.g.Adj B.a B.b) : A.ink S = B.ink T := by
  obtain ⟨d,i,j,m⟩ := extend_two e l (eq.subset.trans g) a.ne b.ne
  refine ink_eq.mpr ⟨_,stamp_of i j ((Set.image_congr m).trans eq) (iff_of_true b a)
    ⟨?_,?_,?_⟩⟩
  · intro x u y v
    rw [m u,m v]
    exact f.edges x u y v
  · intro x u
    rw [m u]
    exact f.left x u
  intro x u
  rw [m u]
  exact f.right x u

private structure Frame.Crumb (A : Frame V) (S : Set V) (x y : V) : Prop where
  away : S ⊆ A.out
  edge : A.g.Adj A.a A.b
  pair : S = {x,y}
  mid : A.g.Adj x y
  left : A.g.Adj A.a x
  right : A.g.Adj A.b y

namespace Frame.Crumb

lemma rev (h : A.Crumb S x y) : A.flip.Crumb S y x :=
  ⟨by rw [flip_out]; exact h.away,h.edge.symm,h.pair.trans (Set.pair_comm _ _),
    h.mid.symm,h.right,h.left⟩

lemma few (h : A.Crumb S x y) : (A.ink S).rho.Few ↔ ¬ A.g.Adj A.b x := by
  rw [Color.few_rho_ink]
  constructor
  · rintro ⟨u,o⟩ i
    rw [h.pair] at o
    exact h.mid.ne (((o.2 x (Or.inl rfl)).mp i).trans ((o.2 y (Or.inr rfl)).mp h.right).symm)
  intro n
  rw [h.pair]
  refine ⟨y,Or.inr rfl,?_⟩
  rintro z (rfl|rfl)
  · exact iff_of_false n h.mid.ne
  exact iff_of_true h.right rfl

lemma same (h : A.Crumb S x y) (i : B.Crumb T v w)
    (l : (A.ink S).flip.rho.Few ↔ (B.ink T).flip.rho.Few)
    (r : (A.ink S).rho.Few ↔ (B.ink T).rho.Few) : A.ink S = B.ink T := by
  classical
  let e := Equiv.swap x v
  have s : e x = v := Equiv.swap_apply_left _ _
  obtain ⟨d,n,m⟩ := extend_point e y w (S := {x}) h.mid.ne'
    (by rw [Set.image_singleton,s]; exact i.mid.ne')
  have a := (m (Set.mem_singleton _)).trans s
  have g : B.g.Adj B.b v ↔ A.g.Adj A.b x := not_iff_not.mp (i.few.symm.trans (r.symm.trans h.few))
  have u : B.g.Adj B.a w ↔ A.g.Adj A.a y :=
    not_iff_not.mp (i.rev.few.symm.trans (l.symm.trans h.rev.few))
  refine Fits.ink (e := d) ?_ ?_ h.away i.away h.edge i.edge
  · rw [h.pair]
    constructor
    · rintro z (rfl|rfl) p (rfl|rfl)
      · simp
      · rw [a,n]; exact iff_of_true i.mid h.mid
      · rw [a,n]; exact iff_of_true i.mid.symm h.mid.symm
      simp
    · rintro z (rfl|rfl)
      · rw [a]; exact iff_of_true i.left h.left
      rw [n]; exact u
    rintro z (rfl|rfl)
    · rw [a]; exact g
    rw [n]; exact iff_of_true i.right h.right
  rw [h.pair,i.pair,Set.image_insert_eq,Set.image_singleton,a,n]

end Frame.Crumb

end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z : V} {P Q R T S U : Set V} {e σ : V ≃ V}

open OMA.S_mse_23945_c2

omit [Fintype V] in
lemma Through.apart (h : Through G a b P) (m : Through G a b Q) (i : Disjoint P Q)
    (g : G.Adj a b) (f : ¬ HasK4Minor G) : ¬ Meet G P Q := by
  obtain ⟨ap,bp⟩ := pair_not_in h.1
  obtain ⟨aq,bq⟩ := pair_not_in m.1
  intro s
  exact f (four_sets (conn_single G a) (conn_single G b) h.2.1 m.2.1
    (Set.disjoint_singleton.mpr g.ne) (Set.disjoint_singleton_left.mpr ap)
    (Set.disjoint_singleton_left.mpr aq) (Set.disjoint_singleton_left.mpr bp)
    (Set.disjoint_singleton_left.mpr bq) i ⟨a,rfl,b,rfl,g⟩
    ⟨a,rfl,h.2.2.1⟩ ⟨a,rfl,m.2.2.1⟩ ⟨b,rfl,h.2.2.2⟩ ⟨b,rfl,m.2.2.2⟩ s)

lemma conn_neighbor (p : (G.induce P).Connected) (i : v ∈ P) (s : 2 ≤ P.ncard) :
    ∃ x ∈ P, G.Adj v x := by
  have t := Set.ncard_sdiff_singleton_add_one i (Set.toFinite _)
  obtain ⟨z,j,l⟩ := (Set.ncard_pos (Set.toFinite (P \ {v}))).mp (by omega)
  obtain ⟨w,rfl,x,h,_,g⟩ := part_cross p i j (Set.mem_singleton v) l
  exact ⟨x,h,g⟩

lemma edge_pair_of_conn (p : (G.induce P).Connected) (i : x ∈ P) (j : y ∈ P)
    (s : P.ncard = 2) (n : x ≠ y) : P = {x,y} ∧ G.Adj x y := by
  have l : P = {x,y} := (Set.eq_of_subset_of_ncard_le
    (Set.insert_subset i (Set.singleton_subset_iff.mpr j))
    (s.trans (Set.ncard_pair n).symm).le).symm
  obtain ⟨z,u,g⟩ := conn_neighbor p i s.ge
  rw [l] at u
  exact ⟨l,(show z = y from u.resolve_left g.ne') ▸ g⟩

namespace Frame

lemma Live.stay (h : A.Live (P \ {v})) (f : ¬ HasK4Minor A.g) (g : A.g.Adj A.a A.b)
    (r : P ⊆ A.out) (c : (A.g.induce P).Connected) (i : v ∈ P) (s : 2 ≤ P.ncard) :
    A.Good P v := by
  obtain ⟨x,hx,e⟩ := conn_neighbor c i s
  refine ⟨i,⟨x,hx,e,?_⟩,h⟩
  intro y hy l
  by_contra n
  have t (z) (j : z ∈ P \ {v}) : Through A.g A.a A.b (part A.g (P \ {v}) z) :=
    ⟨part_sub.trans (Set.Subset.trans Set.sdiff_subset r),part_conn _ j,h _ j⟩
  have a := t x ⟨hx,e.ne'⟩
  have b := t y ⟨hy,l.ne'⟩
  have q := self_part A.g (show x ∈ P \ {v} from ⟨hx,e.ne'⟩)
  have u : Through A.g A.a A.b (part A.g (P \ {v}) x ∪ {v}) :=
    ⟨Set.union_subset a.1 (Set.singleton_subset_iff.mpr (r i)),
     SimpleGraph.connected_induce_union a.2.1.preconnected (conn_single _ _).preconnected
       q (Set.mem_singleton _) e.symm,
     a.2.2.1.mono Set.subset_union_left,a.2.2.2.mono Set.subset_union_left⟩
  have d := Disjoint.union_left (parts_disjoint n)
    (Set.disjoint_singleton_left.mpr (show v ∉ part A.g (P \ {v}) y from
      fun m => (part_sub m).2 rfl))
  exact u.apart b d g f ⟨v,Or.inr rfl,y,self_part _ ⟨hy,l.ne'⟩,l⟩

lemma crumb (p : P ∈ pieces A.g A.out) (s : P.ncard = 2)
    (g : A.g.Adj A.a A.b) (c : Bicon A.g) : ∃ x y, A.Crumb P x y := by
  obtain ⟨_,_,⟨x,hx,i⟩,y,hy,j⟩ := piece_through c g.ne p
  have make {x y} (m : x ∈ P) (n : y ∈ P) (u : A.g.Adj A.a x) (w : A.g.Adj A.b y)
      (d : x ≠ y) : ∃ x y, A.Crumb P x y := by
    obtain ⟨e,l⟩ := edge_pair_of_conn p.2 m n s d
    exact ⟨x,y,p.1.1,g,e,l,u,w⟩
  by_contra h
  have a : A.Only P y := by
    refine ⟨hy,fun z k => ⟨fun r => ?_,fun t => t.symm ▸ j⟩⟩
    by_contra n
    have e : x = y := by by_contra q; exact h (make hx hy i j q)
    exact h (make hx k i r (fun w => n (w.symm.trans e)))
  have b : A.flip.Only P y :=
    ⟨hy,fun z k => ⟨fun r => by by_contra n; exact h (make k hy r j n),
      fun r => by
        have e : x = y := by by_contra q; exact h (make hx hy i j q)
        rw [r,← e]; exact i⟩⟩
  exact (a.single_rest b p c s.ge).2 ((b.2 y hy).mpr rfl)

omit [Fintype V] in
lemma Crumb.sparse (m : A.Crumb P x y) (f : ¬ HasK4Minor A.g) :
    (A.ink P).rho.Few ∨ (A.ink P).flip.rho.Few := by
  rw [m.few,ink_rev,m.rev.few]
  by_cases h : A.g.Adj A.b x
  · right
    intro j
    have a : Through A.g A.a A.b {x} := ⟨Set.singleton_subset_iff.mpr
      (m.away (by rw [m.pair]; exact Or.inl rfl)),conn_single _ _,⟨x,rfl,m.left⟩,x,rfl,h⟩
    have b : Through A.g A.a A.b {y} := ⟨Set.singleton_subset_iff.mpr
      (m.away (by rw [m.pair]; exact Or.inr rfl)),conn_single _ _,⟨y,rfl,j⟩,y,rfl,m.right⟩
    exact a.apart b (Set.disjoint_singleton.mpr m.mid.ne) m.edge f ⟨x,rfl,y,rfl,m.mid⟩
  exact Or.inl h

end Frame
end OMA.Poles

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

open OMA.S_mse_23945_c2

private structure Duo (A : Frame V) (k : ℕ) (P Q : Set V) : Prop where
  n : Fintype.card V = 2*k+2
  lo : 2 ≤ k
  conn : Bicon A.g
  free : ¬ HasK4Minor A.g
  high : NearHigh A.g
  edge : A.g.Adj A.a A.b
  thin : Thin A.g k A.out
  fst : P ∈ pieces A.g A.out
  snd : Q ∈ pieces A.g A.out
  side : Q = A.out \ P
  size : P.ncard = k
  other : Q.ncard = k

namespace Duo

lemma swap (p : A.Duo k P Q) : A.Duo k Q P :=
  ⟨p.n,p.lo,p.conn,p.free,p.high,p.edge,p.thin,p.snd,p.fst,
    by rw [p.side,Set.sdiff_sdiff_cancel_left p.fst.1.1],p.other,p.size⟩

lemma rev (p : A.Duo k P Q) : A.flip.Duo k P Q :=
  ⟨p.n,p.lo,p.conn,p.free,p.high,p.edge.symm,by rw [flip_out]; exact p.thin,
    by rw [flip_out]; exact p.fst,by rw [flip_out]; exact p.snd,
    by rw [flip_out]; exact p.side,p.size,p.other⟩

lemma dis (p : A.Duo k P Q) : Disjoint P Q := by rw [p.side]; exact Set.disjoint_sdiff_right

lemma all (p : A.Duo k P Q) : P ∪ Q = A.out := by
  rw [p.side]
  ext u
  have : u ∈ P → u ∈ A.out := fun i => p.fst.1.1 i
  simp only [Set.mem_union,Set.mem_sdiff]
  tauto

lemma live (p : A.Duo k P Q) : A.Live A.out := live_of_bicon A p.conn p.edge.ne

lemma solid (p : A.Duo k P Q) : Solid A.g (A.slab P) := by
  have e : A.slab P = Qᶜ := by
    rw [p.side]
    ext x
    simp only [slab,out,Away,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,
      Set.mem_compl_iff,Set.mem_sdiff,Set.mem_ofPred_eq,ne_eq]
    tauto
  rw [e]
  exact Strong.solid_compl (Or.inl p.edge) p.conn p.edge.ne p.snd

lemma ready (p : A.Duo k P Q) (n : 3 ≤ k) : Color.Ready k (A.ink P) := by
  refine ⟨p.size,Color.firm_ink.mpr p.solid,?_⟩
  by_contra h
  have t : Narrow A.g A.a A.b P := by
    refine narrow p.live p.fst ?_
    intro x i g
    exact h ⟨_,A,P,x,(good_closed p.live p.fst.1 i).mpr g,rfl,rfl⟩
  have := (t.one_two p.high).2
  rw [p.size] at this
  omega

lemma bare (p : A.Duo k P Q) (n : 3 ≤ k) (h : A.Corner P x)
    (b : (A.ink P).Bare) : Narrow A.g A.a x (P \ {x}) := by
  let S := P \ {x}
  have t := h.one.close p.fst
  have l := live_of_bicon (A.turn x) p.conn h.left.ne
  have ls := l.close t
  obtain ⟨r,o⟩ := (p.ready n).small
  obtain ⟨y,i,rfl⟩ := o.ink
  have j : x ≠ y := by
    obtain ⟨u,m,g⟩ := i.2.1.nbr
    obtain ⟨v,d,w⟩ := (i.2.2 u ⟨m,g.ne'⟩).2
    exact ((h.one.2 _ (part_sub d).1).mp w) ▸ (show v ≠ y from (part_sub d).2)
  obtain ⟨z,q⟩ := Color.few_rho_ink.mp (show (A.flip.ink (P \ {y})).rho.Few from b o)
  have zq := (q.2 x ⟨h.one.1,j⟩).mp h.left
  have touch (v) (m : v ∈ S) : y ∈ part A.g S v := by
    obtain ⟨w,s,wg⟩ := (ls v m).1
    have ww := part_sub s
    by_cases e : w = y
    · exact e ▸ s
    exact (ww.2 (((q.2 _ ⟨ww.1,e⟩).mp wg).trans zq.symm)).elim
  have yy : y ∈ S := ⟨i.1,j.symm⟩
  have g : (A.g.induce S).Connected := connected_of_part yy (fun _ u => part_rev (touch _ u))
  refine narrow l ⟨t,g⟩ ?_
  intro v m ov
  have w := ((good_closed l t m).mpr ov).2.2
  have eq : P \ {v} = insert x (S \ {v}) := by
    have xv : x ≠ v := Ne.symm m.2
    ext u
    simp only [S,Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff]
    by_cases i : u = x
    · subst u; simp [h.one.1,xv]
    tauto
  have cc : (A.g.induce (P \ {v})).Connected := by
    rw [eq]; exact w.attach
  have xv : x ∈ P \ {v} := ⟨h.one.1,Ne.symm m.2⟩
  have live' : A.Live (P \ {v}) := by
    intro u hu
    have d := component_in cc Set.Subset.rfl hu xv
    exact ⟨⟨_,d,h.left⟩,_,d,(h.one.2 _ h.one.1).mpr rfl⟩
  have sh : (A.ink P).Shrink (A.ink (P \ {v})) :=
    ⟨A,P,v,live'.stay p.free p.edge p.fst.1.1 p.fst.2 m.1 (by rw [p.size]; omega),rfl,rfl⟩
  obtain ⟨u,uo⟩ := Color.few_rho_ink.mp (show (A.flip.ink (P \ {v})).rho.Few from b sh)
  obtain ⟨d,f,a⟩ := ov.2.1.nbr
  have dn : d ∈ S \ {v} := ⟨t.2 _ m _ f a,a.ne'⟩
  obtain ⟨z,r,az⟩ := (w _ dn).1
  have zz := part_sub r
  exact zz.1.2 (((uo.2 z ⟨zz.1.1,zz.2⟩).mp az).trans ((uo.2 _ xv).mp h.left).symm)

end Duo
end OMA.Poles.Frame

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z : V} {P Q R T S U : Set V} {e σ : V ≃ V}

lemma slim_crumb (h : Narrow A.g A.a A.b S) (g : A.g.Adj A.a A.b) (e : NearHigh A.g)
    (n : 2 ≤ S.ncard) : ∃ x y, A.Crumb S x y ∧ (A.ink S).rho.Few ∧ (A.ink S).flip.rho.Few := by
  obtain ⟨x,i,l⟩ := h.left
  obtain ⟨y,j,r⟩ := h.right
  have s := h.ends e i l j r
  have d : x ≠ y := by
    rintro rfl
    simp [s] at n
  have w : S.ncard = 2 := by rw [s,Set.ncard_pair d]
  have m : A.Crumb S x y := ⟨h.closed.1,g,s,(edge_pair_of_conn h.conn i j w d).2,l,r⟩
  exact ⟨x,y,m,m.few.mpr (fun t => d (h.flip.first j r i t)),
    m.rev.few.mpr (fun t => d (h.first i l j t).symm)⟩

lemma Frame.Duo.stick (p : A.Duo k P Q) (q : B.Duo k R S) (n : 3 ≤ k)
    (h : (A.ink P).Ended) (b : (A.ink P).Bare)
    (f : (B.ink R).Ended) (d : (B.ink R).Bare) : A.ink P = B.ink R := by
  obtain ⟨_,o⟩ := h
  obtain ⟨x,w,rfl⟩ := o.ink
  obtain ⟨_,u⟩ := f
  obtain ⟨y,t,rfl⟩ := u.ink
  have a := Set.ncard_sdiff_singleton_add_one w.one.1 (Set.toFinite _)
  have c := Set.ncard_sdiff_singleton_add_one t.one.1 (Set.toFinite _)
  rw [p.size] at a
  rw [q.size] at c
  obtain ⟨_,_,j,l,r⟩ := slim_crumb (A := A.turn x) (p.bare n w b) w.left p.high (by change 2 ≤ (P \ {x}).ncard; omega)
  obtain ⟨_,_,m,i,e⟩ := slim_crumb (A := B.turn y) (q.bare n t d) t.left q.high (by change 2 ≤ (R \ {y}).ncard; omega)
  exact w.rigid t (j.same m (iff_of_true r e) (iff_of_true l i))

end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} {A B : Frame V} {G H : SimpleGraph V} {S T U P Q : Set V}
  {a b d x y z v w : V} {c r u t p q m h : Color V} {e : V ≃ V} {k : ℕ} {j : Bool}

namespace Color

lemma flip_inj (s : c.flip = r.flip) : c = r := by rw [← flip_flip c,s,flip_flip]

lemma face_rev (j) (c : Color V) : c.flip.face (!j) = c.face j := by
  cases j
  · exact flip_flip _
  rfl

private def Win (c r u t : Color V) : Prop :=
  ∃ i j, (c.face i = u.face j ∧ r.face i = t.face j) ∨
    ((c.face i).Root (t.face j) ∧ (u.face j).Root (r.face i))

lemma Win.straight (s : c = u) (t : r = q) : Win c r u q := ⟨false,false,Or.inl ⟨s,t⟩⟩

lemma Win.shift (s : c.Root q) (t : u.Root r) : Win c r u q := ⟨false,false,Or.inr ⟨s,t⟩⟩

lemma Win.first (h : Win c r u t) : Win c.flip r.flip u t := by
  obtain ⟨i,j,s⟩ := h
  exact ⟨!i,j,by rwa [face_rev,face_rev]⟩

lemma Win.last (h : Win c r u t) : Win c r u.flip t.flip := by
  obtain ⟨i,j,s⟩ := h
  exact ⟨i,!j,by rwa [face_rev,face_rev]⟩

private def Slot (c r u q : Color V) := ∃ t, q.Shrink t ∧ Win c r u t

lemma Slot.first (h : Slot c r u q) : Slot c.flip r.flip u q := by
  obtain ⟨t,s,w⟩ := h
  exact ⟨t,s,w.first⟩

lemma Slot.last (h : Slot c r u q) : Slot c r u.flip q.flip := by
  obtain ⟨t,s,w⟩ := h
  exact ⟨_,s.flip,w.last⟩

lemma Slot.face (h : Slot c r u q) (j) :
    Slot (c.face j) (r.face j) (u.face j) (q.face j) := by
  cases j
  · exact h
  exact h.first.last

private def Shows (c p u q : Color V) :=
  ∀ ⦃r⦄, p.Shrink r → Slot c r u q ∨ Slot c r q u

lemma Shows.swap (s : Shows c p u q) : Shows c p q u := fun _ d => (s d).symm

lemma Shows.last (s : Shows c p u q) : Shows c p u.flip q.flip :=
  fun _ d => (s d).imp Slot.last Slot.last

lemma Shows.first (s : Shows c p u q) : Shows c.flip p.flip u q := by
  intro r i
  have t := i.flip
  rw [flip_flip] at t
  simpa only [flip_flip] using (s t).imp Slot.first Slot.first

private def Plain (c : Color V) := ¬ c.Ended ∧ ¬ c.flip.Ended

private def Tip (c : Color V) := c.Ended ∧ ¬ c.flip.Ended

lemma Plain.flip (h : c.Plain) : c.flip.Plain := ⟨h.2,by rw [flip_flip]; exact h.1⟩

lemma Plain.face (h : c.Plain) (j) : (c.face j).Plain := by
  cases j
  · exact h
  exact h.flip

lemma Tip.diff (a : c.Tip) (b : u.Tip) : c ≠ u.flip := fun e => b.2 (e ▸ a.1)

lemma Tip.facing (a : c.Tip) (b : (c.face j).Ended) : j = false := by
  cases j
  · rfl
  exact (a.2 b).elim

lemma same_sign {i : Bool} (a : c.Tip) (b : u.Tip) (l : c.face i = u.face j) : i = j := by
  cases i <;> cases j
  · rfl
  · exact (a.diff b l).elim
  · exact (b.diff a l.symm).elim
  rfl

lemma Slot.plain (h : Slot c r u q) (p : c.Plain) :
    (c = u ∧ q.Shrink r) ∨ (c = u.flip ∧ q.flip.Shrink r) := by
  obtain ⟨t,s,i,j,l|l⟩ := h
  · cases i <;> cases j
    · exact Or.inl ⟨l.1,(show r = t from l.2).symm ▸ s⟩
    · exact Or.inr ⟨l.1,(show r = t.flip from l.2).symm ▸ s.flip⟩
    · have a : c.flip = u := l.1
      have b : r.flip = t := l.2
      exact Or.inr ⟨by rw [← a,flip_flip],by rw [← b] at s; simpa only [flip_flip] using s.flip⟩
    exact Or.inl ⟨flip_inj l.1,(flip_inj (c := r) (r := t) l.2).symm ▸ s⟩
  exact ((p.face i).1 ⟨_,l.1⟩).elim

lemma Slot.transfer (h : Slot c r u q) (p : c.Plain) : u.Plain := by
  rcases h.plain p with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact p
  simpa only [flip_flip] using p.flip

lemma Slot.plain_back (h : Slot c r u q) (p : u.Plain) : c.Plain := by
  obtain ⟨t,s,i,j,l|l⟩ := h
  · have w := p.face j
    rw [← l.1] at w
    simpa only [face_face] using w.face i
  exact ((p.face j).1 ⟨_,l.2⟩).elim

lemma Slot.tip (h : Slot c r u q) (a : c.Tip) (b : u.Tip) :
    (c = u ∧ q.Shrink r) ∨ (u.Root r ∧ ∃ t, q.Shrink t ∧ c.Root t) := by
  obtain ⟨t,s,i,j,l|l⟩ := h
  · obtain rfl := same_sign a b l.1
    exact Or.inl ⟨face_inj l.1,(face_inj l.2).symm ▸ s⟩
  obtain rfl := a.facing ⟨_,l.1⟩
  obtain rfl := b.facing ⟨_,l.2⟩
  exact Or.inr ⟨l.2,t,s,l.1⟩

end Color
end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} {A B : Frame V} {G H : SimpleGraph V} {S T U P Q : Set V}
  {a b d x y z v w : V} {c r u t p q m h : Color V} {e : V ≃ V} {k : ℕ} {j : Bool}

namespace Color

private def Bag (c p u q : Color V) := (c = u ∧ p = q) ∨ (c = q ∧ p = u)

lemma Bag.first (h : Bag c p u q) : Bag p c u q := h.symm.imp And.symm And.symm

lemma Bag.last (h : Bag c p u q) : Bag c p q u := h.symm

lemma Bag.back (h : Bag c p u q) : Bag u q c p := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨a.symm,b.symm⟩
  exact Or.inr ⟨b.symm,a.symm⟩

lemma Bag.drop (h : Bag c p c q) : p = q :=
  h.elim And.right (fun i => i.2.trans i.1)

lemma Bag.rev (h : Bag c p u q) : Bag c.flip p.flip u.flip q.flip := by
  unfold Bag at *
  exact h.imp (And.imp (congrArg flip) (congrArg flip)) (And.imp (congrArg flip) (congrArg flip))

private def Match (c p u q : Color V) := Bag c p u q ∨ Bag c p u.flip q.flip

lemma Match.first (h : Match c p u q) : Match p c u q := h.imp Bag.first Bag.first

lemma Match.last (h : Match c p u q) : Match c p q u := h.imp Bag.last Bag.last

lemma Match.rev2 (h : Match c p u.flip q.flip) : Match c p u q := by
  unfold Match at h
  rw [flip_flip,flip_flip] at h
  exact h.symm

lemma Match.rev1 (h : Match c.flip p.flip u q) : Match c p u q := by
  rcases h with h|h
  · right; simpa only [flip_flip] using h.rev
  left; simpa only [flip_flip] using h.rev

lemma Match.back (h : Match c p u q) : Match u q c p := by
  rcases h with h|h
  · exact Or.inl h.back
  exact Match.rev1 (Or.inl h.back)

private def Watch (c p u q : Color V) :=
  Bag c.rho p.rho u.rho q.rho ∧ Bag c.flip.rho p.flip.rho u.flip.rho q.flip.rho

lemma Watch.back (h : Watch c p u q) : Watch u q c p := ⟨h.1.back,h.2.back⟩

lemma Watch.rev (h : Watch c p u q) : Watch c.flip p.flip u.flip q.flip :=
  ⟨h.2,by simp only [flip_flip]; exact h.1⟩

private def Watched (c p u q : Color V) := Watch c p u q ∨ Watch c p u.flip q.flip

lemma Watched.back (h : Watched c p u q) : Watched u q c p := by
  rcases h with i|i
  · exact Or.inl i.back
  right
  simpa only [flip_flip] using i.back.rev

lemma Watched.last (h : Watched c p u q) : Watched c p q u :=
  h.imp (And.imp Bag.last Bag.last) (And.imp Bag.last Bag.last)

lemma Watched.rev2 (h : Watched c p u q) : Watched c p u.flip q.flip := by
  unfold Watched
  rw [flip_flip,flip_flip]
  exact h.symm

lemma Slot.normalize (h : Slot c r (u.face j) q) : Slot c r u (q.face j) := by
  cases j
  · exact h
  change Slot c r u.flip q at h
  simpa only [Color.face,if_true,flip_flip] using h.last

lemma Slot.forced (h : Slot c (r.face j) u (q.face j)) (a : c.Tip) (b : u.Tip)
    (n : c ≠ u) : c.D j q ∧ u.Root (r.face j) := by
  rcases h.tip a b with ⟨w,_⟩|⟨i,t,s,z⟩
  · exact (n w).elim
  have l := s.face j
  rw [face_face] at l
  exact ⟨⟨_,z,l.loss⟩,i⟩

lemma Shows.pick (s : Shows c (p.face j) u (q.face j)) (a : c.Tip) (b : u.Tip) (d : q.Tip) :
    Pick j c p u q := by
  intro r l i w
  rcases s (l.face j) with e|e
  · exact (e.forced a b i).imp Or.inr Or.inl
  exact (e.normalize.forced a d w).imp Or.inl Or.inr

lemma Shows.turn (s : Shows (c.face j) p (u.face j) q) : Shows c (p.face j) u (q.face j) := by
  cases j
  · exact s
  change Shows c.flip p u.flip q at s
  simpa only [Color.face,if_true,flip_flip] using s.first.last

variable [Fintype V]

private def RealArm (k : ℕ) (c : Color V) := ∃ A : Frame V, ∃ S T, A.Duo k S T ∧ c = A.ink S

lemma RealArm.flip (h : RealArm k c) : RealArm k c.flip := by
  obtain ⟨A,S,T,g,rfl⟩ := h
  exact ⟨_,_,_,g.rev,rfl⟩

lemma RealArm.face (h : RealArm k c) (j) : RealArm k (c.face j) := by
  cases j
  · exact h
  exact h.flip

lemma RealArm.ready (h : RealArm k c) (n : 3 ≤ k) : Ready k c := by
  obtain ⟨A,S,T,g,rfl⟩ := h
  exact g.ready n

lemma RealArm.many (h : RealArm k c) (e : c.Ended) : ¬ c.flip.rho.Few := by
  obtain ⟨A,S,T,g,rfl⟩ := h
  exact e.many (firm_ink.mpr g.solid) (by rw [ink_size,g.size]; exact g.lo)

lemma RealArm.tip (h : RealArm k c) (e : c.Ended) : c.Tip :=
  ⟨e,fun i => h.many e i.few⟩

lemma RealArm.stick (a : RealArm k c) (b : RealArm k u) (n : 3 ≤ k)
    (i : c.Tip) (l : u.Tip) (f : c.Bare) (g : u.Bare) : c = u := by
  obtain ⟨A,S,T,h,rfl⟩ := a
  obtain ⟨B,U,P,t,rfl⟩ := b
  exact h.stick t n i.1 f l.1 g

end Color
end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} {A B : Frame V} {G H : SimpleGraph V} {S T U P Q : Set V}
  {a b d x y z v w : V} {c r u t p q m h : Color V} {e : V ≃ V} {k : ℕ} {j : Bool}

namespace Color
variable [Fintype V]

private structure Deal (k : ℕ) (c p u q : Color V) : Prop where
  n : 3 ≤ k
  a : RealArm k c
  b : RealArm k p
  d : RealArm k u
  f : RealArm k q
  w : Watched c p u q
  i : Shows c p u q
  l : Shows p c u q
  m : Shows u q c p
  o : Shows q u c p

namespace Deal

lemma back (s : Deal k c p u q) : Deal k u q c p :=
  ⟨s.n,s.d,s.f,s.a,s.b,s.w.back,s.m,s.o,s.i,s.l⟩

lemma last (s : Deal k c p u q) : Deal k c p q u :=
  ⟨s.n,s.a,s.b,s.f,s.d,s.w.last,s.i.swap,s.l.swap,s.o,s.m⟩

lemma first (s : Deal k c p u q) : Deal k p c u q := s.back.last.back

lemma rev2 (s : Deal k c p u q) : Deal k c p u.flip q.flip :=
  ⟨s.n,s.a,s.b,s.d.flip,s.f.flip,s.w.rev2,s.i.last,s.l.last,s.m.first,s.o.first⟩

lemma rev1 (s : Deal k c p u q) : Deal k c.flip p.flip u q := s.back.rev2.back

lemma same (s : Deal k c p u q) (e : c.Plain) :
    (c = u ∨ c = u.flip) ∨ (c = q ∨ c = q.flip) := by
  obtain ⟨r,t⟩ := (s.b.ready s.n).small
  exact (s.i t).imp (fun h => (h.plain e).imp And.left And.left)
    (fun h => (h.plain e).imp And.left And.left)

lemma two (s : Deal k c (p.face j) u (q.face j)) (a : c.Tip) (b : p.Tip)
    (d : u.Tip) (f : q.Tip) : Match c (p.face j) u (q.face j) := by
  have v := s.b.ready s.n
  have w := s.f.ready s.n
  have bp : Ready k p := by simpa only [face_face] using v.face j
  have fq : Ready k q := by simpa only [face_face] using w.face j
  rcases picks (s.a.ready s.n) bp (s.d.ready s.n) fq (s.i.pick a d f)
    (s.l.swap.turn.pick b f d).swap (s.m.pick d a b) (s.o.swap.turn.pick f b a).swap with h|h
  · exact Or.inl (Or.inl ⟨h.1,congrArg (face j) h.2⟩)
  cases j
  · exact Or.inl (Or.inr ⟨h.1,h.2⟩)
  exact Or.inr (Or.inr ⟨h.1.trans (flip_flip q).symm,congrArg flip h.2⟩)

lemma both (s : Deal k c p u q) (a : c.Tip) (d : u.Tip)
    (b : p.Tip ∨ p.flip.Tip) (f : q.Tip ∨ q.flip.Tip) : Match c p u q := by
  have u1 {x y z t : Color V} (g : Deal k x y z t) (r : x.Tip)
      (h : y.Tip) (w : z.Tip) (v : t.flip.Tip) : False := by
    have l {c p u q : Color V} (s : Watch c p u q) (a : c.Tip) (b : p.Tip) :
        u.rho.Few ∧ q.rho.Few := by
      rcases s.1 with ⟨i,j⟩|⟨i,j⟩
      · exact ⟨i ▸ a.1.few,j ▸ b.1.few⟩
      exact ⟨j ▸ b.1.few,i ▸ a.1.few⟩
    rcases g.w with e|e
    · have j := g.f.flip.many v.1
      rw [flip_flip] at j
      exact j (l e r h).2
    exact g.d.many w.1 (l e r h).1
  rcases b with i|i <;> rcases f with l|l
  · exact two (j := false) s a i d l
  · exact (u1 s a i d l).elim
  · exact (u1 s.back d l a i).elim
  have r : Deal k c p.flip.flip u q.flip.flip := by rw [flip_flip,flip_flip]; exact s
  simpa only [face,if_true,flip_flip] using two (j := true) (p := p.flip) (q := q.flip) r a i d l

end Deal
end Color
end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} {A B : Frame V} {G H : SimpleGraph V} {S T U P Q : Set V}
  {a b d x y z v w : V} {c r u t p q m h : Color V} {e : V ≃ V} {k : ℕ} {j : Bool}

namespace Color

private def Mirrors (c : Color V) := ∀ ⦃r⦄, c.Shrink r → c.flip.Shrink r

lemma Mirrors.unflip (h : c.flip.Mirrors) : c.Mirrors := by
  intro r s
  have e := (h s.flip).flip
  rw [flip_flip,flip_flip] at e
  exact e

lemma Plain.ne (h : c.Plain) (i : p.Tip) : c ≠ p := fun e => h.1 (e.symm ▸ i.1)

lemma Tip.ne (h : c.Tip) (i : p.Plain) : c ≠ p := (i.ne h).symm

variable [Fintype V]

private def Reflect (V : Type) [Fintype V] (k : ℕ) :=
  ∀ ⦃c : Color V⦄, RealArm k c → c.rho = c.flip.rho → c.Mirrors → c = c.flip

namespace Deal

lemma one (s : Deal k c p u p) (a : c.Tip) (b : p.Plain) (d : u.Tip) : c = u := by
  by_contra n
  obtain ⟨r,t⟩ := (s.b.ready s.n).small
  have g := (s.i t).resolve_right (fun h => (h.plain_back b).1 a.1)
  have h := (s.m t).resolve_right (fun h => (h.plain_back b).1 d.1)
  exact n (((h.tip d a).resolve_left (fun e => n e.1.symm)).1.inj
    ((g.tip a d).resolve_left (fun e => n e.1)).1)

lemma thin (s : Deal k c p u q) (_a : c.Tip) (b : p.Plain) (d : u.Tip) (n : p ≠ q) :
    c.Bare := by
  intro r i
  have h := (s.l i).resolve_left (fun t => (t.transfer b).1 d.1)
  have u' := ((h.plain b).resolve_left (fun e => n e.1)).2.flip
  rw [flip_flip] at u'
  exact (d.1.keep u').few

lemma one_reverse (s : Deal k c p c p.flip) (a : c.Tip) (b : p.Plain) (l : Reflect V k) :
    p = p.flip := by
  have w : Watch c p c p.flip := by
    rcases s.w with w|w
    · exact w
    have t := w.1
    rw [flip_flip] at t
    have e := t.first.last.drop
    exact (s.a.many a.1 (e ▸ a.1.few)).elim
  refine l s.b w.1.drop ?_
  intro r i
  have h := (s.i i).resolve_right (fun t => (t.plain_back b.flip).1 a.1)
  rcases h.tip a a with ⟨_,o⟩|⟨g,t,j,f⟩
  · exact o
  exact (f.fn g) ▸ j

lemma plain_mirror (s : Deal k c p c p.flip) (a : c.Plain) (n : c ≠ c.flip) :
    p.Mirrors := by
  by_cases e : c = p
  · subst p
    apply Mirrors.unflip
    intro r i
    have h := (s.m i).elim id id
    have t := ((h.plain a).resolve_right (fun e => n e.1)).2
    rw [flip_flip]
    exact t
  intro r i
  rcases s.i i with h|h
  · exact ((h.plain a).resolve_right (fun e => n e.1)).2
  rcases h.plain a with ⟨j,t⟩|⟨j,_⟩
  · exact j ▸ t
  rw [flip_flip] at j
  exact (e j).elim

lemma plain_reverse (s : Deal k c p c p.flip) (a : c.Plain) (b : p.Plain) (l : Reflect V k) :
    Match c p c p.flip := by
  by_cases n : c = c.flip
  · exact Or.inr (Or.inl ⟨n,(flip_flip _).symm⟩)
  rcases s.w with w|w
  · exact Or.inl (Or.inl ⟨rfl,l s.b w.1.drop (s.plain_mirror a n)⟩)
  have t := w.1
  rw [flip_flip] at t
  have q := s.rev2.first.last
  rw [flip_flip] at q
  by_cases g : p = p.flip
  · exact Or.inl (Or.inl ⟨rfl,g⟩)
  exact (n (l s.a t.first.last.drop (q.plain_mirror b g))).elim

lemma mixed (s : Deal k c p u q) (a : c.Tip) (b : p.Plain) (d : u.Tip) (l : Reflect V k) :
    Match c p u q := by
  by_cases e : p = q
  · subst q
    exact Or.inl (Or.inl ⟨s.one a b d,rfl⟩)
  rcases s.first.same b with (i|i)|(i|i)
  · exact (b.ne d i).elim
  · exact (b.flip.ne d (by rw [i,flip_flip])).elim
  · exact (e i).elim
  have w : q = p.flip := by rw [i,flip_flip]
  have z : q.Plain := by rw [w]; exact b.flip
  have f := s.a.stick s.d s.n a d (s.thin a b d e) (s.back.thin d z a (Ne.symm e))
  subst u
  subst q
  exact Or.inl (Or.inl ⟨rfl,s.one_reverse a b l⟩)

end Deal
end Color
end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} {A B : Frame V} {G H : SimpleGraph V} {S T U P Q : Set V}
  {a b d x y z v w : V} {c r u t p q m h : Color V} {e : V ≃ V} {k : ℕ} {j : Bool}

namespace Color
variable [Fintype V]

lemma RealArm.sort (a : RealArm k c) : c.Plain ∨ c.Tip ∨ c.flip.Tip := by
  by_cases n : c.Ended
  · exact Or.inr (Or.inl (a.tip n))
  by_cases m : c.flip.Ended
  · exact Or.inr (Or.inr (a.flip.tip m))
  exact Or.inl ⟨n,m⟩

namespace Deal

lemma tipped (s : Deal k c p u q) (a : c.Tip) (d : u.Tip) (l : Reflect V k) : Match c p u q := by
  rcases s.b.sort with b|b
  · exact s.mixed a b d l
  rcases s.f.sort with f|f
  · exact (s.back.mixed d f a l).back
  exact s.both a d b f

lemma tip_opp (s : Deal k c p u q) (a : c.Tip) (d : u.Tip ∨ u.flip.Tip) (l : Reflect V k) :
    Match c p u q := by
  rcases d with i|i
  · exact s.tipped a i l
  exact (s.rev2.tipped a i l).rev2

lemma some_tip (s : Deal k c p u q) (a : c.Tip) (l : Reflect V k) : Match c p u q := by
  rcases s.d.sort with d|d
  · rcases s.f.sort with f|f
    · obtain ⟨r,t⟩ := (s.b.ready s.n).small
      rcases s.i t with h|h
      · exact ((h.plain_back d).1 a.1).elim
      exact ((h.plain_back f).1 a.1).elim
    exact (s.last.tip_opp a f l).last
  exact s.tip_opp a d l

lemma tipped_any (s : Deal k c p u q) (a : c.Tip ∨ c.flip.Tip) (l : Reflect V k) :
    Match c p u q :=
  a.elim (fun h => s.some_tip h l) (fun h => (s.rev1.some_tip h l).rev1)

lemma pinned (s : Deal k c p c q) (a : c.Plain) (b : p.Plain) (f : q.Plain) (l : Reflect V k) :
    Match c p c q := by
  have t : q = p ∨ q = p.flip := by
    rcases s.back.first.same f with i|i
    · rcases s.first.same b with h|h
      · rcases i with i|i <;> rcases h with h|h <;> simp [i,h,flip_flip]
      exact h.elim (fun n => Or.inl n.symm) (fun n => Or.inr (by rw [n,flip_flip]))
    exact i
  rcases t with t|t
  · exact Or.inl (Or.inl ⟨rfl,t.symm⟩)
  subst q
  exact s.plain_reverse a b l

theorem result (s : Deal k c p u q) (l : Reflect V k) : Match c p u q := by
  rcases s.a.sort with a|a
  case inr => exact s.tipped_any a l
  rcases s.b.sort with b|b
  case inr => exact (s.first.tipped_any b l).first
  rcases s.d.sort with d|d
  case inr => exact (s.back.tipped_any d l).back
  rcases s.f.sort with f|f
  case inr => exact (s.back.first.tipped_any f l).first.back
  rcases s.same a with (i|i)|(i|i)
  · subst u; exact s.pinned a b f l
  · subst c; exact (s.rev2.pinned a b f.flip l).rev2
  · subst q; exact (s.last.pinned a b d l).last
  subst c; exact (s.last.rev2.pinned a b d.flip l).rev2.last

end Deal
end Color
end OMA.Poles

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

namespace Duo

lemma either (p : A.Duo k P Q) (s : S ∈ pieces A.g A.out) : S = P ∨ S = Q := by
  obtain ⟨x,i⟩ := conn_nonempty s.2
  have t := s.1.1 i
  rw [← p.all] at t
  exact t.imp (piece_same s p.fst i) (piece_same s p.snd i)

lemma intact (p : A.Duo k P Q) (s : S ∈ pieces A.g A.out) (i : v ∈ Q) (j : v ∉ S) :
    S = P := (p.either s).resolve_right (fun h => j (h.symm ▸ i))

lemma miss (p : A.Duo k P Q) (i : v ∈ Q) : v ∉ P :=
  fun j => Set.disjoint_left.mp p.dis j i

lemma big (p : A.Duo k P Q) : A.Big A.out P :=
  ⟨p.fst.1.1,p.fst.2,by rw [p.size]; exact p.thin⟩

lemma merge (p : A.Duo k P Q) (q : B.Duo k R S) (a : A.ink P = B.ink R)
    (b : A.ink Q = B.ink S) : Nonempty (A.g ≃g B.g) := by
  obtain ⟨e,i⟩ := ink_eq.mp a
  obtain ⟨f,j⟩ := ink_eq.mp b
  have l : A.Copy P B R := ⟨_,i.2.2.1,stamp_fits i⟩
  have r : A.Copy Q B S := ⟨_,j.2.2.1,stamp_fits j⟩
  apply iso_of_totals p.edge.ne q.edge.ne (iff_of_true q.edge p.edge)
  intro t
  rw [p.big.split,q.big.split,← p.side,← q.side,l.total_eq,r.total_eq]

lemma close (p : A.Duo k P Q) (q : B.Duo k R S)
    (m : Color.Match (A.ink P) (A.ink Q) (B.ink R) (B.ink S)) : Nonempty (A.g ≃g B.g) := by
  rcases m with (⟨i,j⟩|⟨i,j⟩)|(⟨i,j⟩|⟨i,j⟩)
  · exact p.merge q i j
  · exact p.merge q.swap i j
  · exact p.merge (B := B.flip) q.rev i j
  exact p.merge (B := B.flip) q.swap.rev i j

lemma marg (p : A.Duo k P Q) (q : B.Duo k R S) (m : Marginal A B) :
    Color.Bag (A.ink P).rho (A.ink Q).rho (B.ink R).rho (B.ink S).rho := by
  obtain ⟨e,a,b,t⟩ := m
  have s : e '' A.out = B.out := mapped_out (A := A) (B := B) (Or.inl ⟨a,b⟩)
  have f := (pieces_image (t.mono (show A.out ⊆ {x | x ≠ A.a} from fun _ i => i.1))).1 p.fst
  rw [s] at f
  have same {X Y : Set V} (h : X ⊆ A.out) (i : e '' X = Y) :
      (A.ink X).rho = (B.ink Y).rho := by
    refine Tile.color_eq.mpr ⟨e,b,b,i,t.mono ?_⟩
    rintro z ((u|u)|u)
    · exact (show z = A.b from u).symm ▸ p.edge.ne'
    · exact (show z = A.b from u).symm ▸ p.edge.ne'
    exact (h u).1
  rcases q.either f with i|i
  · exact Or.inl ⟨same p.fst.1.1 i,same p.snd.1.1
      (by rw [p.side,Set.image_sdiff e.injective,s,i,← q.side])⟩
  exact Or.inr ⟨same p.fst.1.1 i,same p.snd.1.1
    (by rw [p.side,Set.image_sdiff e.injective,s,i,← q.swap.side])⟩

lemma watch (p : A.Duo k P Q) (q : B.Duo k R S) (m : Anchored A B σ) :
    Color.Watch (A.ink P) (A.ink Q) (B.ink R) (B.ink S) :=
  ⟨p.marg q m.one,p.rev.marg q.rev m.two⟩

lemma opposite (p : A.Duo k P Q) (h : Anchored A B σ)
    (f : ¬ OMA.S_mse_23945_c2.HasK4Minor B.g) (a : NearHigh B.g) :
    ∃ R S, B.Duo k R S := by
  obtain ⟨e,i,m⟩ := h.links.same
  have u := (pieces_image m).1 p.fst
  have v := (pieces_image m).1 p.snd
  rw [i] at u v
  exact ⟨_,_,p.n,p.lo,h.links.cb,f,a,h.sameEdge.mpr p.edge,h.links.thin p.thin,u,v,
    by rw [p.side,Set.image_sdiff e.injective,i],
    (Set.ncard_image_of_injective _ e.injective).trans p.size,
    (Set.ncard_image_of_injective _ e.injective).trans p.other⟩

end Duo
end OMA.Poles.Frame

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

omit [Fintype V] in
lemma both_few {c p r s : Color V}
    (g : c.rho.Few ∨ c.flip.rho.Few) (h : p.rho.Few ∨ p.flip.rho.Few)
    (i : r.rho.Few ∨ r.flip.rho.Few) (j : s.rho.Few ∨ s.flip.rho.Few)
    (w : Color.Watch c p r s) :
    ((c.flip.rho.Few ↔ r.flip.rho.Few) ∧ (c.rho.Few ↔ r.rho.Few) ∧
     (p.flip.rho.Few ↔ s.flip.rho.Few) ∧ (p.rho.Few ↔ s.rho.Few)) ∨
    ((c.flip.rho.Few ↔ s.flip.rho.Few) ∧ (c.rho.Few ↔ s.rho.Few) ∧
     (p.flip.rho.Few ↔ r.flip.rho.Few) ∧ (p.rho.Few ↔ r.rho.Few)) := by
  unfold Color.Watch Color.Bag at w
  grind

lemma Duo.mini (p : A.Duo 2 P Q) (q : B.Duo 2 R S) (j : Anchored A B σ) :
    Nonempty (A.g ≃g B.g) := by
  obtain ⟨_,_,a⟩ := crumb p.fst p.size p.edge p.conn
  obtain ⟨_,_,b⟩ := crumb p.snd p.other p.edge p.conn
  obtain ⟨_,_,d⟩ := crumb q.fst q.size q.edge q.conn
  obtain ⟨_,_,f⟩ := crumb q.snd q.other q.edge q.conn
  rcases both_few (a.sparse p.free) (b.sparse p.free) (d.sparse q.free) (f.sparse q.free)
    (p.watch q j) with ⟨l,m,n,o⟩|⟨l,m,n,o⟩
  · exact p.merge q (a.same d l m) (b.same f n o)
  exact p.merge q.swap (a.same f l m) (b.same d n o)

end OMA.Poles.Frame

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

namespace Duo

lemma bent (p : A.Duo k P Q) (q : B.Duo k R S) (i : v ∈ Q) (j : w ∈ S)
    (m : Card A.g B.g v w e) (u : e A.a = B.a) (l : A.Leaning k v (e.symm B.b) X Y) :
    Color.Slot (A.ink P) (A.ink (Q \ {v})) (B.ink R) (B.ink S) := by
  have xs := p.intact l.piece i l.outside
  subst X
  let d := e.symm B.b
  have eb : e d = B.b := e.apply_symm_apply _
  have dp : d ∈ P := l.single.1
  have bd : A.g.Adj A.b d := (l.single.2 _ dp).mpr rfl
  have bn : e A.b ∈ B.out :=
    ⟨by rw [← u]; exact e.injective.ne p.edge.ne.symm,by rw [← eb]; exact e.injective.ne bd.ne⟩
  have k1 : e '' Y = part B.g (B.out \ {w}) (e A.b) := by
    rw [l.across,part_image (m.edges.mono
      (show rest A.a d v ⊆ {x | x ≠ v} from fun _ h => h.2)),CardRest m u eb]
  have hv := p.snd.1.1 i
  have eq : e '' Y = R := by
    have x : e A.b ∈ B.out \ {w} := ⟨bn,fun r => hv.2 (e.injective (m.at_v.trans r.symm))⟩
    apply q.intact _ j
    · rw [k1]
      exact fun r => (part_sub r).2 rfl
    apply cap_piece q.thin
    · rw [k1]; exact part_sub.trans Set.sdiff_subset
    · rw [k1]; exact part_conn _ x
    rw [Set.ncard_image_of_injective _ e.injective,l.count]
  have rr : R = insert (e A.b) (e '' (Q \ {v})) := by
    rw [← eq,l.shape,Set.image_insert_eq,p.side]
  have lr : e '' (Q \ {v}) = R \ {e A.b} := by
    rw [rr]
    have h : e A.b ∉ e '' (Q \ {v}) := by
      rintro ⟨z,hz,m⟩
      exact (p.snd.1.1 hz.1).2 (e.injective m)
    ext z
    simp only [Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff]
    by_cases f : z = e A.b
    · subst z; exact iff_of_false h (fun j => j.2 rfl)
    simp [f]
  have rl : e '' (P \ {d}) = S \ {w} := by
    rw [q.side,rr,p.side,show B.out = Away B.a B.b from rfl,← u,← eb,← m.at_v]
    ext z
    obtain ⟨x,rfl⟩ := e.surjective z
    have f (T : Set V) : e x ∈ e '' T ↔ x ∈ T := by simp
    simp only [f,Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff,Away,Set.mem_ofPred_eq,
      Frame.out,ne_eq,e.injective.eq_iff]
    have xp : x ∈ P → x ≠ A.a ∧ x ≠ A.b := fun i => l.piece.1.1 i
    have xv : x ∈ P → x ≠ v := by rintro h rfl; exact l.outside h
    tauto
  have one : B.Only R (e A.b) := by
    refine ⟨rr.symm ▸ (Set.mem_insert _ _),?_⟩
    intro y hy
    constructor
    · intro g
      by_contra ne
      obtain ⟨z,hz,rfl⟩ := lr.symm.subset (show y ∈ R \ {e A.b} from ⟨hy,ne⟩)
      rw [← eb] at g
      exact p.miss hz.1 (l.piece.1.2 _ dp _ (p.snd.1.1 hz.1)
        ((m.edges d (fun f => l.outside (f ▸ dp)) z hz.2).mp g))
    intro f
    rw [f,← eb]
    exact (m.edges d (fun k => l.outside (k ▸ dp)) A.b hv.2.symm).mpr bd.symm
  have vd : v ≠ d := fun i => l.outside (i.symm ▸ dp)
  have a : A.Corner P d := ⟨p.fst.1.1,p.edge,l.single,
    (m.edges A.a hv.1.symm d vd.symm).mp (by rw [u,eb]; exact q.edge)⟩
  have b : B.Corner R (e A.b) := ⟨q.fst.1.1,q.edge,one,
    by rw [← u]; exact (m.edges _ hv.1.symm _ hv.2.symm).mpr p.edge⟩
  have h := stamped (A := A.turn d) (B := B) m ⟨hv.1,vd⟩
    (show v ∉ P \ {d} from fun i => l.outside i.1) u eb rl
  have r := stamped (A := A) (B := B.turn (e A.b)) m hv
    (show v ∉ Q \ {v} from fun i => i.2 rfl) u rfl lr
  have w' := ((live_of_bicon (A.turn d) p.conn a.left.ne).close
    (a.one.close (A := A) p.fst)).image (stamp_fits h)
  rw [rl] at w'
  have good := w'.stay q.free q.edge q.snd.1.1 q.snd.2 j (q.lo.trans_eq q.other.symm)
  exact ⟨_,⟨_,_,_,good,rfl,rfl⟩,Color.Win.shift ⟨_,_,_,a,rfl,ink_eq.mpr ⟨_,h.inv⟩⟩
    ⟨_,_,_,b,rfl,ink_eq.mpr ⟨_,r⟩⟩⟩

end Duo
end OMA.Poles.Frame

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

namespace Duo

lemma straight (p : A.Duo k P Q) (q : B.Duo k R S) (i : A.Good Q v) (j : w ∈ S)
    (m : Card A.g B.g v w e) (a : e A.a = B.a) (b : e A.b = B.b) :
    Color.Slot (A.ink P) (A.ink (Q \ {v})) (B.ink R) (B.ink S) := by
  have t := p.snd.1.1 i.1
  have z := p.miss i.1
  have r : e '' A.out = B.out := mapped_out (A := A) (B := B) (Or.inl ⟨a,b⟩)
  have d : OnSet A.g B.g e P := m.edges.mono (fun _ h l => z (l ▸ h))
  have eq : e '' P = R := q.intact
    (cap_piece q.thin ((Set.image_mono p.fst.1.1).trans r.subset)
      (d.iso.some.connected_iff.mp p.fst.2) ((Set.ncard_image_of_injective _ e.injective).trans p.size))
    j (by rw [← m.at_v]; simpa using z)
  have l := stamped (A := A) (B := B) m t z a b eq
  have f := stamped (A := A) (B := B) m t
    (show v ∉ Q \ {v} from fun u => u.2 rfl) a b
    (show e '' (Q \ {v}) = S \ {w} by
      rw [p.side,Set.image_sdiff e.injective,Set.image_sdiff e.injective,r,eq,q.side,
        Set.image_singleton,m.at_v])
  have h := i.2.2.image (stamp_fits f)
  rw [show e '' (Q \ {v}) = S \ {w} from f.2.2.1] at h
  have g := h.stay q.free q.edge q.snd.1.1 q.snd.2 j (q.lo.trans_eq q.other.symm)
  exact ⟨_,⟨_,_,_,g,rfl,rfl⟩,Color.Win.straight (ink_eq.mpr ⟨_,l⟩) (ink_eq.mpr ⟨_,f⟩)⟩

lemma leaned (p : A.Duo k P Q) (q : B.Duo k R S) (i : v ∈ Q) (j : w ∈ S)
    (m : Card A.g B.g v w e) (l : A.LeanTo k v (e.symm B.a) (e.symm B.b)) :
    Color.Slot (A.ink P) (A.ink (Q \ {v})) (B.ink R) (B.ink S) := by
  obtain ⟨d,X,Y,h,⟨a,rfl⟩|⟨a,rfl⟩⟩ := l
  · exact p.bent q i j m (e.eq_symm_apply.mp a) h
  exact (p.bent (B := B.flip) q.rev i j m (e.eq_symm_apply.mp a) h).last

lemma slot (p : A.Duo k P Q) (q : B.Duo k R S) (i : A.Good Q v) (j : w ∈ S)
    (m : Card A.g B.g v w e) :
    Color.Slot (A.ink P) (A.ink (Q \ {v})) (B.ink R) (B.ink S) := by
  have hv := p.snd.1.1 i.1
  have hw := q.snd.1.1 j
  have ca : e.symm B.a ≠ v := fun t => hw.1 (m.at_v.symm.trans (e.symm_apply_eq.mp t).symm)
  have cb : e.symm B.b ≠ v := fun t => hw.2 (m.at_v.symm.trans (e.symm_apply_eq.mp t).symm)
  have l := ((good_closed p.live p.snd.1 i.1).mp i).2.2
  rcases lean_options p.n p.edge.ne p.lo p.conn p.thin hv l (Bypass.edge hv p.edge)
    (e.symm.injective.ne q.edge.ne) ca cb (m.thin (A := A) (B := B) rfl rfl q.thin)
    with (⟨a,b⟩|⟨a,b⟩)|h|h
  · exact p.straight q i j m (e.eq_symm_apply.mp a) (e.eq_symm_apply.mp b)
  · exact (p.straight (B := B.flip) q.rev i j m (e.eq_symm_apply.mp a) (e.eq_symm_apply.mp b)).last
  · exact p.leaned q i.1 j m h
  exact (p.rev.leaned q i.1 j m h).first

lemma shows (p : A.Duo k P Q) (q : B.Duo k R S) (j : Anchored A B σ) :
    Color.Shows (A.ink P) (A.ink Q) (B.ink R) (B.ink S) := by
  intro r i
  obtain ⟨v,h,rfl⟩ := i.ink
  obtain ⟨e,t,m⟩ := j.links.cards v
  have w := j.outside (p.snd.1.1 h.1)
  rw [← q.all] at w
  exact w.elim (fun l => Or.inr (p.slot q.swap h l (e := e) ⟨t,m⟩))
    (fun l => Or.inl (p.slot q h l (e := e) ⟨t,m⟩))

lemma finish (p : A.Duo k P Q) (q : B.Duo k R S) (j : Anchored A B σ)
    (l : Color.Reflect V k) : Nonempty (A.g ≃g B.g) := by
  by_cases n : k = 2
  · subst k; exact p.mini q j
  have g : 3 ≤ k := by have := p.lo; omega
  have s : Color.Deal k (A.ink P) (A.ink Q) (B.ink R) (B.ink S) :=
    ⟨g,⟨_,_,_,p,rfl⟩,⟨_,_,_,p.swap,rfl⟩,⟨_,_,_,q,rfl⟩,⟨_,_,_,q.swap,rfl⟩,
      Or.inl (p.watch q j),p.shows q j,p.swap.shows q j,q.shows p j.symm,q.swap.shows p j.symm⟩
  exact p.close q (s.result l)

end Duo
end OMA.Poles.Frame

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z : V} {P Q R T S U : Set V} {e σ : V ≃ V}
  {L M N I J : List (Color V)} {u r : Color V}

lemma Truncated.balanced (h : Truncated (L ++ M ++ N) u)
    (i : Truncated (mirror (L ++ M ++ N)) u)
    (s : L.length = N.length) (p : 2 ≤ spanLen L) (q : 2 ≤ spanLen N) :
    L ++ M ++ N = mirror (L ++ M ++ N) := by
  rw [mirror_append,mirror_append,← List.append_assoc] at i ⊢
  have e := (h.read q).same (i.read (by rw [span_mirror]; exact p))
    (by simp only [List.length_append,mirror_len,s])
  have b : L = mirror N := (List.append_inj e (by rw [mirror_len,s])).1
  rw [e,show mirror L = N by rw [b,mirror_mirror]]

omit [Fintype V] in
lemma two_ends (n : 2*k ≤ L.length) :
    ∃ P Q R, L = P ++ Q ++ R ∧ P.length = k ∧ R.length = k := by
  have s := (List.take_append_drop k L).symm
  have u := (List.take_append_drop ((L.drop k).length-k) (L.drop k)).symm
  refine ⟨_,_,_,(s.trans (congrArg (List.append (L.take k)) u)).trans
    (List.append_assoc _ _ _).symm,?_,?_⟩
  · rw [List.length_take]; omega
  simp only [List.length_drop]; omega

lemma Truncated.long (h : Truncated L u) (i : Truncated (mirror L) u)
    (n : 4 ≤ L.length) : L = mirror L := by
  obtain ⟨P,Q,R,rfl,a,b⟩ := two_ends (k := 2) n
  have v : Printed (P ++ Q ++ R) := by
    obtain ⟨G,a,b,S,k,_⟩ := h
    exact ⟨_,_,_,_,k⟩
  exact h.balanced i (a.trans b.symm) (a ▸ v.cut.1.cut.1.least) (b ▸ v.cut.2.least)

omit [Fintype V] in
lemma Chain.single_solid (h : Chain G a b S [r]) : Solid G S := by
  generalize d : [r] = L at h
  cases h with
  | nil => contradiction
  | cons i _ t j h =>
    have e := (List.cons.inj d).2
    rw [← e] at h
    cases h
    rw [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr j.fst)]
    exact t

omit [Fintype V] in
lemma Chain.length_one (h : Chain G a b S L) (n : L.length = 1) : Solid G S := by
  obtain ⟨r,rfl⟩ := List.length_eq_one_iff.mp n
  exact h.single_solid

lemma Chain.first_big (h : Chain G a b S (L ++ M)) (n : L.length = 1)
    (i : G.Adj a x) (j : G.Adj a y) (p : x ∈ S) (q : y ∈ S) (v : x ≠ y) :
    2 ≤ spanLen L := by
  obtain ⟨z,U,W,u,_,w,rfl⟩ := h.cut
  have az := u.diff (by rintro rfl; simp at n)
  have sub {x} (f : G.Adj a x) (g : x ∈ U ∪ W) : x ∈ U := by
    rcases g with k|k
    · exact k
    by_cases t : x = z
    · exact t.symm ▸ w.fst
    exact ((w.gap _ u.first az _ k t).2 f).elim
  have m := Set.ncard_le_ncard (Set.insert_subset u.first
    (Set.insert_subset (sub i p) (Set.singleton_subset_iff.mpr (sub j q))))
  rw [Set.ncard_insert_of_notMem (fun l => l.elim i.ne j.ne),Set.ncard_pair v,← u.span] at m
  omega

omit [Fintype V] in
lemma snip_free (f : ¬ OMA.S_mse_23945_c2.HasK4Minor G) :
    ¬ OMA.S_mse_23945_c2.HasK4Minor (snip G a b) := by
  rintro ⟨B,n,d,c,h⟩
  refine f ⟨B,n,d,fun i => (c i).mono (show (snip G a b).induce (B i) ≤ G.induce (B i) from
    fun _ _ e => e.1),?_⟩
  intro i j l
  obtain ⟨x,u,y,v,g⟩ := h i j l
  exact ⟨x,u,y,v,g.1⟩

end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z : V} {P Q R T S U : Set V} {e σ : V ≃ V}
  {L M N I J : List (Color V)} {u r : Color V}

namespace Frame

private def clipped (A : Frame V) := Frame.mk (snip A.g A.a A.b) A.a A.b

lemma Duo.shed (p : A.Duo k P Q) : Through A.clipped.g A.a A.b P := by
  obtain ⟨i,h,⟨x,u,g⟩,y,v,f⟩ := piece_through p.conn p.edge.ne p.fst
  exact ⟨i,(snip_conn i).mpr h,⟨x,u,(snip_edge (i u)).mpr g⟩,y,v,(snip_edge (i v)).mpr f⟩

lemma Duo.clipped_conn (p : A.Duo k P Q) : Bicon A.clipped.g := by
  intro z
  apply snip_connect (p.conn z)
  intro i j
  by_cases h : z ∈ Q
  · exact snip_path (piece_through p.conn p.edge.ne p.fst)
      (fun _ m f => p.miss h (f ▸ m)) i j
  exact snip_path (piece_through p.conn p.edge.ne p.snd)
    (fun _ m f => h (f ▸ m)) i j

lemma Duo.track (p : A.Duo k P Q) : Strand A.clipped.g A.a A.b (A.slab P) := by
  have a : A.a ∈ A.slab P := Or.inl (Or.inl rfl)
  have b : A.b ∈ A.slab P := Or.inl (Or.inr rfl)
  refine ⟨a,b,p.edge.ne,snip_connect p.solid.1 (snip_path
    (piece_through p.conn p.edge.ne p.fst) Set.subset_union_right),?_⟩
  intro x hx i y g
  by_cases m : y ∈ ({A.a,A.b} : Set V)
  · exact Or.inl m
  exact Or.inr (p.fst.1.2 _ (hx.resolve_left (fun j => j.elim i.1 i.2)) _
    ⟨fun e => m (Or.inl e),fun e => m (Or.inr e)⟩ g.1)

lemma Duo.multiple (p : A.Duo k P Q) (h : A.clipped.Read P L) : 2 ≤ L.length := by
  have n : L ≠ [] := Chain.nonempty h p.edge.ne
  by_contra! l
  have i := Chain.length_one h (by have := List.length_pos_iff.mpr n; omega)
  have d : Disjoint Q (A.slab P) := by
    apply Set.disjoint_left.mpr
    intro x hx t
    have u := p.snd.1.1 hx
    exact t.elim (fun e => e.elim u.1 u.2) (p.miss hx)
  have eq : A.slab P ∩ Away A.a A.b = P :=
    Set.Subset.antisymm (fun _ i => i.1.resolve_left (fun g => g.elim i.2.1 i.2.2))
      (fun _ i => ⟨Or.inr i,p.fst.1.1 i⟩)
  obtain ⟨x,j,y,k,g⟩ := i.split (snip_free p.free) d p.swap.shed p.track.left p.track.right
    p.edge.ne (fun g => g.2 (Or.inl ⟨rfl,rfl⟩))
  rw [show A.clipped.slab P = A.slab P from rfl,eq] at j k g
  exact g (component_in p.shed.2.1 Set.Subset.rfl j k)

lemma Duo.trims (p : A.Duo k P Q) (h : A.clipped.Read P L)
    (m : (A.ink P).rho = (A.ink P).flip.rho) :
    ∃ u, Truncated L u ∧ Truncated (mirror L) u := by
  obtain ⟨e,s,_,f,r⟩ := Tile.color_eq.mp m
  change e A.b = A.a at s
  change e '' P = P at f
  have d : A.slab P \ {A.a} = insert A.b P := by
    ext x
    have i : x ∈ P → x ≠ A.a := fun h => (p.fst.1.1 h).1
    have := p.edge.ne
    simp only [slab,Set.mem_sdiff,Set.mem_singleton_iff,Set.mem_insert_iff,Set.mem_union]
    grind only
  have c : A.slab P \ {A.b} = insert A.a P := by
    ext x
    have i : x ∈ P → x ≠ A.b := fun h => (p.fst.1.1 h).2
    have := p.edge.ne
    simp only [slab,Set.mem_sdiff,Set.mem_singleton_iff,Set.mem_insert_iff,Set.mem_union]
    grind only
  have g : OnSet A.g A.g e (insert A.b P) := r.mono (by
    rintro x (i|i)
    · exact Or.inl (Or.inl i)
    exact Or.inr i)
  have z : tag A.clipped.g A.b A.b (A.slab P \ {A.a}) =
      tag A.clipped.g A.a A.a (A.slab P \ {A.b}) := by
    rw [d,c]
    refine (tag_eq (Set.mem_insert _ _) (Set.mem_insert _ _)).mpr
      ⟨e,s,s,by rw [Set.image_insert_eq,s,f],?_⟩
    have eq {x y} (i : x ∈ insert A.b P) (j : y ∈ insert A.b P) :
        (snip A.g A.a A.b).Adj (e x) (e y) ↔ (snip A.g A.a A.b).Adj x y := by
      have t (z) (w : z ∈ insert A.b P) : z ≠ A.a ∧ e z ≠ A.b := by
        rcases w with w|w
        · subst z; rw [s]; exact ⟨p.edge.ne',p.edge.ne⟩
        exact ⟨(p.fst.1.1 w).1,(p.fst.1.1 (f.subset (Set.mem_image_of_mem _ w))).2⟩
      have i' := t x i
      have j' := t y j
      exact and_congr (g x i y j) (iff_of_true
        (fun k => k.elim (fun u => j'.2 u.2) (fun u => i'.2 u.1))
        (fun k => k.elim (fun u => i'.1 u.1) (fun u => j'.1 u.2)))
    exact fun _ i _ j => eq i j
  exact ⟨_,⟨_,_,_,_,h,p.edge.ne,rfl⟩,_,_,_,_,Chain.reverse h,p.edge.ne',z⟩

lemma Duo.reflected (p : A.Duo k P Q) (h : A.clipped.Read P L) (m : L = mirror L) :
    A.ink P = (A.ink P).flip := by
  have n : A.clipped.flip.Read P L := m.symm ▸ h.rev
  obtain ⟨e,i,f⟩ := h.copy n p.fst.1.1 (by rw [flip_out]; exact p.fst.1.1)
  have j : Set.MapsTo e P P := Set.mapsTo_iff_image_subset.mpr i.subset
  rw [ink_rev]
  refine Fits.ink (e := e) ?_ i p.fst.1.1 (by rw [flip_out]; exact p.fst.1.1)
    p.edge p.edge.symm
  constructor
  · intro x hx y hy
    exact (snip_edge (p.fst.1.1 (j hy))).symm.trans ((f.edges _ hx _ hy).trans
      (snip_edge (p.fst.1.1 hy)))
  · intro x hx
    exact (snip_edge (p.fst.1.1 (j hx))).symm.trans ((f.left _ hx).trans
      (snip_edge (p.fst.1.1 hx)))
  intro x hx
  exact (snip_edge (p.fst.1.1 (j hx))).symm.trans ((f.right _ hx).trans
    (snip_edge (p.fst.1.1 hx)))

end Frame
end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z : V} {P Q R T S U : Set V} {e σ : V ≃ V}
  {L M N I J : List (Color V)} {u r : Color V}

namespace Frame.Duo

lemma many (p : A.Duo k P Q) (h : ¬ (A.ink P).rho.Few) : A.flip.Several P := by
  obtain ⟨x,i,g⟩ := (piece_through p.conn p.edge.ne p.fst).2.2.2
  by_contra n
  refine h (Color.few_rho_ink.mpr ⟨x,i,fun y j => ⟨fun f => ?_,fun e => e.symm ▸ g⟩⟩)
  by_contra e
  exact n ⟨y,j,x,i,e,f,g⟩

lemma pairs (p : A.Duo k P Q) (m : (A.ink P).rho = (A.ink P).flip.rho)
    (w : ¬ (A.ink P).rho.Few) : A.ink P = (A.ink P).flip := by
  obtain ⟨x,hx,y,hy,xy,i,j⟩ := p.many w
  rw [m] at w
  obtain ⟨z,hz,v,hv,zv,f,g⟩ := p.rev.many w
  obtain ⟨L,l⟩ := p.track.chain p.clipped_conn
  obtain ⟨u,d,t⟩ := p.trims l m
  have n := p.multiple l
  obtain ⟨H,M,N,rfl,a,b⟩ := two_ends (k := 1) n
  have h := l
  rw [List.append_assoc] at h
  have s := l.reverse
  rw [mirror_append,mirror_append] at s
  exact p.reflected l (d.balanced t (a.trans b.symm)
    (h.first_big a ((snip_edge (p.fst.1.1 hz)).mpr f) ((snip_edge (p.fst.1.1 hv)).mpr g)
      (Or.inr hz) (Or.inr hv) zv) (by
        rw [← span_mirror]
        exact s.first_big ((mirror_len N).trans b)
          ((snip_edge (p.fst.1.1 hx)).mpr i) ((snip_edge (p.fst.1.1 hy)).mpr j)
          (Or.inr hx) (Or.inr hy) xy))

lemma inner (p : A.Duo k P Q) (h : A.flip.Only P x) (i : A.Only P y) :
    Strand A.clipped.g x y P := by
  have xy : x ≠ y := by
    rintro rfl
    exact (i.single_rest h p.fst p.conn (p.lo.trans_eq p.size.symm)).2 ((h.2 _ h.1).mpr rfl)
  refine ⟨h.1,i.1,xy,p.shed.2.1,?_⟩
  intro z hz t v e
  exact p.fst.1.2 _ hz _ ⟨fun a => t.1 ((h.2 _ hz).mp (show A.g.Adj A.a z from a ▸ e.1.symm)),
    fun b => t.2 ((i.2 _ hz).mp (b ▸ e.1.symm))⟩ e.1

lemma expand (p : A.Duo k P Q) (h : A.flip.Only P x) (i : A.Only P y)
    (l : Chain A.clipped.g x y P L) :
    ∃ M, A.clipped.Read P M ∧ M.length = L.length + 2 := by
  have ax : A.clipped.g.Adj A.a x := (snip_edge (p.fst.1.1 h.1)).mpr ((h.2 _ h.1).mpr rfl)
  have yb : A.clipped.g.Adj y A.b :=
    ((snip_edge (p.fst.1.1 i.1)).mpr ((i.2 _ i.1).mpr rfl)).symm
  have f := Chain.single (U := {A.a,x}) (a := A.a) (b := x) (Or.inl rfl) (Or.inr rfl) ax.ne (Solid.single_edge ax)
  have g := Chain.single (U := {y,A.b}) (a := y) (b := A.b) (Or.inl rfl) (Or.inr rfl) yb.ne (Solid.single_edge yb)
  have j : Joint A.clipped.g x {A.a,x} P := by
    refine ⟨Or.inr rfl,h.1,?_⟩
    rintro a (rfl|k) n b hb nb
    · exact ⟨(p.fst.1.1 hb).1.symm,fun e => nb ((h.2 _ hb).mp e.1)⟩
    exact (n k).elim
  have t : Joint A.clipped.g y ({A.a,x} ∪ P) {y,A.b} := by
    refine ⟨Or.inr i.1,Or.inl rfl,?_⟩
    intro a ha n b hb nb
    have eq : b = A.b := hb.resolve_left nb
    subst b
    have r : a = A.a ∨ a ∈ P :=
      ha.elim (fun i => i.imp_right (fun k => (show a = x from k).symm ▸ h.1)) Or.inr
    rcases r with rfl|k
    · exact ⟨p.edge.ne,fun a => a.2 (Or.inl ⟨rfl,rfl⟩)⟩
    exact ⟨(p.fst.1.1 k).2,fun e => n ((i.2 _ k).mp e.1.symm)⟩
  have eq : ({A.a,x} ∪ P) ∪ {y,A.b} = A.slab P := by
    ext v
    have := h.1
    have := i.1
    simp only [slab,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
    grind only
  have z := (f.append l j).append g t
  rw [eq] at z
  exact ⟨_,z,by simp⟩

lemma solid_or (p : A.Duo k P Q) (m : (A.ink P).rho = (A.ink P).flip.rho)
    (n : (A.ink P) ≠ (A.ink P).flip) :
    Solid A.g P ∧ ∃ x y, A.flip.Only P x ∧ A.Only P y ∧ x ≠ y := by
  have f : (A.ink P).rho.Few := by by_contra f; exact n (p.pairs m f)
  obtain ⟨x,h⟩ := (Color.few_rho_ink (A := A.flip) (S := P)).mp (m ▸ f)
  obtain ⟨y,i⟩ := Color.few_rho_ink.mp f
  have r := p.inner h i
  refine ⟨?_,x,y,h,i,r.ne⟩
  obtain ⟨L,l⟩ := r.chain p.clipped_conn
  obtain ⟨M,g,k⟩ := p.expand h i l
  obtain ⟨u,d,t⟩ := p.trims g m
  have b : M.length < 4 := by by_contra! w; exact n (p.reflected g (d.long t w))
  have z := List.length_pos_iff.mpr (l.nonempty r.ne)
  have s := l.length_one (by omega)
  exact ⟨p.fst.2,fun v => (snip_conn (Set.Subset.trans Set.sdiff_subset p.fst.1.1)).mp (s.2 v)⟩

end Frame.Duo
end OMA.Poles

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

open Classical

private noncomputable def loss (A : Frame V) (U : Set V) (v : V) (t : Test V) :=
  A.total U t - A.total (U \ {v}) t

lemma loss_eq (A : Frame V) (U : Set V) (v : V) (t : Test V) :
    A.loss U v t = ∑ X : Set V, if v ∈ X then A.occ U t X else 0 := by
  unfold loss total
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro X _
  by_cases i : v ∈ X
  · have l : ¬ X ⊆ U \ {v} := fun f => (f i).2 rfl
    simp [occ,l,i]
  have h : X ⊆ U \ {v} ↔ X ⊆ U :=
    ⟨fun u => u.trans Set.sdiff_subset,fun t => Set.subset_sdiff_singleton t i⟩
  by_cases e : (A.g.induce X).Connected <;> simp [occ,i,h,e]

lemma loss_witness {t : Test V} (h : A.loss U v t ≠ 0) :
    ∃ S, v ∈ S ∧ S ⊆ U ∧ (A.g.induce S).Connected ∧ A.Copy S t.1 t.2 := by
  rw [loss_eq] at h
  obtain ⟨X,_,l⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split at l
  · exact ⟨_,by assumption,occ_good l⟩
  contradiction

lemma Big.loss (h : A.Big U S) (i : v ∈ S) (t : Test V) : A.loss U v t = A.loss S v t := by
  rw [loss_eq,loss_eq]
  apply Finset.sum_congr rfl
  intro X _
  by_cases j : v ∈ X
  · by_cases k : (A.g.induce X).Connected
    · have e : X ⊆ U ↔ X ⊆ S :=
        ⟨fun u => (h.dichotomy u k).resolve_right (fun w => (w j).2 i),fun g => g.trans h.sub⟩
      simp [occ,e,k]
    simp [occ,k]
  simp [j]

lemma Big.hit {t : Test V} (h : A.Big U S) (i : v ∈ S) (l : A.Copy S t.1 t.2) :
    A.loss U v t = 1 := by
  rw [h.loss i,loss_eq]
  rw [Finset.sum_eq_single S]
  · simp [i,occ,h.conn,l]
  · intro X _ m
    split
    · by_contra j
      obtain ⟨u,_,w⟩ := occ_good j
      exact m (Set.eq_of_subset_of_ncard_le u ((l.card.trans w.card.symm).le))
    rfl
  simp

lemma Big.cap {t : Test V} (h : A.Big U S) (s : S.ncard = t.2.ncard) (v : V) :
    A.loss U v t ≤ 1 := by
  by_cases g : A.loss U v t = 0
  · rw [g]; norm_num
  obtain ⟨X,i,u,j,l⟩ := loss_witness g
  have m : A.Big U X := ⟨u,j,by rw [l.card,← s]; exact h.bound⟩
  exact (m.hit i l).le

private def Turns (A B : Frame V) (U : Set V) :=
  ∀ x ∈ U, ∃ y ∈ U, A.Copy (U \ {x}) B (U \ {y})

lemma Turns.hit (f : A.Turns B U) (g : B.Turns A U) (a : A.Big U S) (b : B.Big U S)
    (u : ¬ U ⊆ S) (i : v ∈ S) (m : A.Copy (U \ {v}) B (U \ {w})) :
    ∃ T, B.Big U T ∧ w ∈ T ∧ A.Copy S B T := by
  obtain ⟨x,j,k⟩ := Set.not_subset.mp u
  obtain ⟨y,_,s⟩ := f x j
  obtain ⟨T,p,c,r⟩ := seen s.total_eq (Set.subset_sdiff_singleton a.sub k) a.conn
  have b' : B.Big U T := ⟨p.trans Set.sdiff_subset,c,by rw [← r.card]; exact b.bound⟩
  obtain ⟨z,hz⟩ := conn_nonempty c
  obtain ⟨t,_,l⟩ := g z (b'.sub hz)
  have l1 := a.cap (t := (A,S)) rfl t
  have l2 := b'.hit (t := (A,S)) hz r.symm
  have l3 := a.hit (t := (A,S)) i (Copy.refl _ _)
  have j : B.loss U w (A,S) ≠ 0 := by
    unfold loss at *
    rw [l.total_eq] at l2
    rw [m.total_eq] at l3
    linarith
  obtain ⟨X,h,d,k,e⟩ := loss_witness j
  exact ⟨X,⟨d,k,by rw [e.card]; exact b.bound⟩,h,e.symm⟩

end OMA.Poles.Frame

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

lemma Turns.le (f : A.Turns A.flip U) (g : A.flip.Turns A U)
    (n : ¬ (A.g.induce U).Connected) (u : U.Nonempty) (t : Test V) :
    A.total U t ≤ A.flip.total U t := by
  obtain ⟨S,a⟩ := big_exists A u
  have b : A.flip.Big U S := ⟨a.sub,a.conn,a.bound⟩
  have l : ¬ U ⊆ S := fun i => n ((Set.Subset.antisymm a.sub i) ▸ a.conn)
  obtain ⟨v,i,m⟩ := Set.exists_min_image S (fun x => A.loss S x t) (Set.toFinite _)
    (conn_nonempty a.conn)
  obtain ⟨w,_,h⟩ := f v (a.sub i)
  obtain ⟨T,z,j,e,d,r⟩ := f.hit g a b l i h
  obtain ⟨x,hx,rfl⟩ := d.symm.subset j
  have q := m x hx
  have e1 : A.Copy S A.flip T := ⟨_,d,r⟩
  have e2 : A.Copy (S \ {x}) A.flip (T \ {e x}) :=
    ⟨e,by rw [Set.image_sdiff e.injective,Set.image_singleton,d],r.mono Set.sdiff_subset⟩
  have k : A.loss S x t = A.flip.loss U (e x) t := by
    rw [z.loss j,loss,loss,e1.total_eq,e2.total_eq]
  rw [k,← a.loss i,loss,loss,h.total_eq] at q
  exact sub_le_sub_iff_right _ |>.mp q

omit [Fintype V] in
lemma Turns.swap (f : A.Turns A.flip U) : A.flip.Turns A U := by
  intro x i
  obtain ⟨y,j,e,k,h⟩ := f x i
  exact ⟨y,j,e,k,h.reverse⟩

lemma Turns.disconnected (f : A.Turns A.flip U) (n : ¬ (A.g.induce U).Connected) :
    A.Copy U A.flip U := by
  classical
  by_cases u : U.Nonempty
  · have h : ∀ t, A.total U t = A.flip.total U t :=
      fun t => le_antisymm (f.le f.swap n u t) (f.swap.le f n u t)
    obtain ⟨m,r⟩ := embed_totals A A.flip _ _ h
    obtain ⟨e,w⟩ := Equiv.Perm.exists_extending_pair (fun x : ↥U => (x : V)) (fun x => m x)
      Subtype.val_injective (fun x y i => Subtype.ext (r.inj x.2 y.2 i))
    have d : Set.EqOn e m U := fun x i => w ⟨x,i⟩
    have s : e '' U ⊆ U := (Set.image_congr d).subset.trans
      (Set.mapsTo_iff_image_subset.mp r.maps)
    refine ⟨e,Set.eq_of_subset_of_ncard_le s (Set.ncard_image_of_injective U e.injective).symm.le,
      ⟨?_,?_,?_⟩⟩
    · intro x i y j
      rw [d i,d j]
      exact r.fit.edges _ i _ j
    · intro x i
      rw [d i]
      exact r.fit.left _ i
    intro x i
    rw [d i]
    exact r.fit.right _ i
  rw [Set.not_nonempty_iff_eq_empty.mp u]
  exact ⟨Equiv.refl _,Set.image_id _,⟨fun _ i => i.elim,fun _ i => i.elim,fun _ i => i.elim⟩⟩

omit [Fintype V] in
lemma Copy.turnback (h : A.Copy U A.flip U) (s : U ⊆ A.out) (n : A.a ≠ A.b) :
    ∃ e : V ≃ V, e A.a = A.b ∧ e A.b = A.a ∧ e '' A.slab U = A.slab U ∧
      OnSet A.g A.g e (A.slab U) := by
  obtain ⟨f,l,r⟩ := h
  obtain ⟨e,i,j,m⟩ := extend_two (B := A.flip) f s (by rw [l,flip_out]; exact s) n n.symm
  have g : A.Fits A.flip e U := by
    constructor
    · intro x u y v
      rw [m u,m v]
      exact r.edges _ u _ v
    · intro x u
      rw [m u]
      exact r.left _ u
    intro x u
    rw [m u]
    exact r.right _ u
  have t := stamp_of (A := A) (B := A.flip) i j ((Set.image_congr m).trans l) (A.g.adj_comm _ _) g
  exact ⟨e,i,j,(show e '' A.slab U = A.flip.slab U from t.full).trans (slab_rev _ _),t.2.2.2⟩

end OMA.Poles.Frame

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z : V} {P Q R T S U : Set V} {e σ : V ≃ V}

open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1.PartialTwoTree

private def cycleSet (e : V ≃ V) (x : V) : Set V :=
  {y | ∀ U : Set V, x ∈ U → Set.MapsTo e U U → y ∈ U}

omit [Fintype V] in
lemma cycle_start (e : V ≃ V) (x : V) : x ∈ cycleSet e x := fun _ i _ => i

omit [Fintype V] in
lemma cycle_step (e : V ≃ V) (x : V) : Set.MapsTo e (cycleSet e x) (cycleSet e x) :=
  fun _ i U l m => m (i U l m)

lemma image_fixed (s : Set.MapsTo e S S) : e '' S = S :=
  Set.eq_of_subset_of_ncard_le (Set.mapsTo_iff_image_subset.mp s)
    (Set.ncard_image_of_injective _ e.injective).symm.le

lemma cycle_all (i : y ∈ cycleSet e x) (j : y ∈ S) (m : Set.MapsTo e S S) :
    cycleSet e x ⊆ S := by
  have l : x ∈ S := by
    by_contra f
    have k : Set.MapsTo e Sᶜ Sᶜ := by
      intro z hz u
      have t := (image_fixed m).symm.subset u
      obtain ⟨w,i,j⟩ := t
      exact hz (e.injective j ▸ i)
    exact i _ f k j
  exact fun _ h => h S l m

private structure Revolves (G : SimpleGraph V) (P O : Set V) (e : V ≃ V) : Prop where
  sub : O ⊆ P
  keep : e '' P = P
  maps : OnSet G G e P
  start : O.Nonempty
  step : Set.MapsTo e O O
  full : ∀ ⦃u⦄, u ∈ O → ∀ ⦃S : Set V⦄, u ∈ S → Set.MapsTo e S S → O ⊆ S
  adj : ∀ u ∈ O, G.Adj u (e u)
  long : ∀ u ∈ O, e (e u) ≠ u
  cut : ∀ u ∈ O, (G.induce (P \ {u,e u})).Connected

lemma revolves (m : e '' P = P) (l : OnSet G G e P) (i : x ∈ P) (j : G.Adj x (e x))
    (f : e (e x) ≠ x) (k : (G.induce (P \ {x,e x})).Connected) :
    Revolves G P (cycleSet e x) e := by
  have t := Set.mapsTo_iff_image_subset.mpr m.subset
  have s : cycleSet e x ⊆ P := fun _ g => g P i t
  have r : ∀ u ∈ cycleSet e x, G.Adj u (e u) ∧ e (e u) ≠ u ∧
      (G.induce (P \ {u,e u})).Connected := by
    intro u a
    suffices u ∈ {z | z ∈ P ∧ G.Adj z (e z) ∧ e (e z) ≠ z ∧
        (G.induce (P \ {z,e z})).Connected} from this.2
    refine a _ ⟨i,j,f,k⟩ ?_
    rintro z ⟨p,g,h,b⟩
    have q := (l.mono (Set.sdiff_subset (s := P) (t := {z,e z}))).iso.some.connected_iff.mp b
    rw [Set.image_sdiff e.injective,m,Set.image_insert_eq,Set.image_singleton] at q
    exact ⟨t p,(l _ p _ (t p)).mpr g,e.injective.ne h,q⟩
  exact ⟨s,m,l,⟨_,cycle_start _ _⟩,cycle_step _ _,fun _ i _ j => cycle_all i j,
    fun u a => (r u a).1,fun u a => (r u a).2.1,fun u a => (r u a).2.2⟩

namespace Revolves

lemma three (p : Revolves G P S e) : 3 ≤ S.ncard := by
  obtain ⟨x,i⟩ := p.start
  have u := Set.ncard_le_ncard (Set.insert_subset i (Set.insert_subset (p.step i)
    (Set.singleton_subset_iff.mpr (p.step (p.step i)))))
  rw [Set.ncard_insert_of_notMem (fun l => l.elim (p.adj _ i).ne (p.long _ i).symm),
    Set.ncard_pair (p.adj _ (p.step i)).ne] at u
  exact u

lemma solid (p : Revolves G P S e) : Solid G S := by
  obtain ⟨x,i⟩ := p.start
  have c : (G.induce S).Connected := connected_of_part i
    (p.full i (self_part _ i) (fun _ j => part_edge j (p.step (part_sub j)) (p.adj _ (part_sub j))))
  refine ⟨c,fun v => ?_⟩
  by_cases j : v ∈ S
  · have k : e v ∈ S \ {v} := ⟨p.step j,(p.adj _ j).ne'⟩
    let T := part G (S \ {v}) (e v)
    have m : Set.MapsTo e (insert v T) (insert v T) := by
      rintro z (rfl|h)
      · exact Or.inr (self_part _ k)
      by_cases q : e z = v
      · exact Or.inl q
      exact Or.inr (part_edge h ⟨p.step (part_sub h).1,q⟩ (p.adj _ (part_sub h).1))
    exact connected_of_part k (fun _ u => (p.full j (Set.mem_insert _ _) m u.1).resolve_left u.2)
  rw [Set.sdiff_singleton_eq_self j]
  exact c

end Revolves
end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z : V} {P Q R T S U : Set V} {e σ : V ≃ V}

open OMA.S_mse_23945_c2 OMA.R_mse_23945_c2_R1.PartialTwoTree

namespace Revolves

lemma fixed (p : Revolves G P S e) : e '' S = S := image_fixed p.step

lemma degree (p : Revolves G P S e) (free : ¬ HasK4Minor G) (x : V) (i : x ∈ S) :
    valence G S x = 2 := by
  classical
  have n : 3 ≤ Fintype.card ↥S := by rw [← Nat.card_eq_fintype_card]; exact p.three
  obtain ⟨z,h⟩ := dirac_min_deg_le_two n (G.induce S) (fun k => free (hasK4Minor_of_induce k))
  have u : Subtype.val '' (G.induce S).neighborSet z = G.neighborSet z.val ∩ S := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨y,k,rfl⟩
      exact ⟨k,y.2⟩
    rintro y ⟨k,l⟩
    exact ⟨⟨y,l⟩,k,rfl⟩
  have v : valence G S z.val ≤ 2 := by
    rw [valence,← u,Set.ncard_image_of_injective _ Subtype.val_injective]
    exact h
  have atz : valence G S (e z.val) = valence G S z.val :=
    ((p.maps.mono p.sub).val p.fixed z.2).symm
  have l := Set.ncard_le_ncard (show ({z.val,e (e z.val)} : Set V) ⊆ G.neighborSet (e z.val) ∩ S from
    Set.insert_subset ⟨(p.adj _ z.2).symm,z.2⟩
      (Set.singleton_subset_iff.mpr ⟨p.adj _ (p.step z.2),p.step (p.step z.2)⟩))
  rw [Set.ncard_pair (p.long _ z.2).symm] at l
  have zz : valence G S z.val = 2 := le_antisymm v (le_trans l atz.le)
  let T := {y ∈ S | valence G S y = 2}
  have t : Set.MapsTo e T T :=
    fun y j => ⟨p.step j.1,((p.maps.mono p.sub).val p.fixed j.1).symm.trans j.2⟩
  exact (p.full z.2 (show z.val ∈ T from ⟨z.2,zz⟩) t i).2

lemma side (p : Revolves G P S e) (free : ¬ HasK4Minor G) (i : x ∈ S) (j : y ∈ S)
    (g : G.Adj x y) : y = e x ∨ x = e y := by
  obtain ⟨w,k,rfl⟩ := p.fixed.symm.subset i
  have l : ({w,e (e w)} : Set V) ⊆ G.neighborSet (e w) ∩ S :=
    Set.insert_subset ⟨(p.adj _ k).symm,k⟩
      (Set.singleton_subset_iff.mpr ⟨p.adj _ i,p.step i⟩)
  have r := Set.eq_of_subset_of_ncard_le l (by
    rw [Set.ncard_pair (p.long _ k).symm]; exact (p.degree free _ i).le)
  rcases r.symm.subset ⟨g,j⟩ with h|h
  · exact Or.inr (congrArg e h.symm)
  exact Or.inl h

omit [Fintype V] in
lemma off (p : Revolves G P S e) (g : Solid G P) (m : T ∈ pieces G (P \ S)) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Touch G a T ∧ Touch G b T := by
  obtain ⟨x,hx⟩ := conn_nonempty m.2
  have step (z : V) (hz : z ∈ S) : ∃ y ∈ S, y ≠ z ∧ Touch G y T := by
    have n : x ≠ z := fun i => (m.1.1 hx).2 (i.symm ▸ hz)
    have i := p.step hz
    have nt : e z ∉ T := fun j => (m.1.1 j).2 i
    obtain ⟨u,j,y,k,b,t⟩ := part_cross (g.2 z) (x := x) (y := e z)
      ⟨(m.1.1 hx).1,n⟩ ⟨p.sub i,(p.adj _ hz).ne'⟩ hx nt
    have a : y ∈ S := by by_contra d; exact b (m.1.2 _ j _ ⟨k.1,d⟩ t)
    exact ⟨y,a,k.2,u,j,t.symm⟩
  obtain ⟨y,i⟩ := p.start
  obtain ⟨a,u,_,ra⟩ := step y i
  obtain ⟨b,v,o,rb⟩ := step a u
  exact ⟨a,u,b,v,o.symm,ra,rb⟩

lemma additional (p : Revolves G P S e) (m : T ∈ pieces G (P \ S))
    (a : x ∈ S) (b : y ∈ S) (s : x ≠ y)
    (z : Touch G x T) (w : Touch G y T) (free : ¬ HasK4Minor G) :
    ¬ G.Adj x y := by
  have cut : ¬ (G.induce (P \ {x,y})).Connected := by
    intro c
    have u : ¬ S ⊆ ({x,y} : Set V) := by
      intro i
      have h := Set.ncard_le_ncard i
      rw [Set.ncard_pair s] at h
      exact (by have := p.three; omega)
    obtain ⟨r,i,j⟩ := Set.not_subset.mp u
    obtain ⟨t,ht⟩ := conn_nonempty m.2
    have n : t ∉ ({x,y} : Set V) := fun r =>
      (m.1.1 ht).2 (r.elim (fun h => h.symm ▸ a) (fun h => (show t = y from h).symm ▸ b))
    obtain ⟨q,h,v,l,k,g⟩ := part_cross c (x := t) (y := r) ⟨(m.1.1 ht).1,n⟩
      ⟨p.sub i,j⟩ ht (fun h => (m.1.1 h).2 i)
    have f : v ∈ S := by by_contra o; exact k (m.1.2 _ h _ ⟨l.1,o⟩ g)
    exact l.2 (p.solid.apex free m.2 (Set.disjoint_left.mpr fun _ h => (m.1.1 h).2)
      a b f s z w ⟨q,h,g.symm⟩)
  intro g
  rcases p.side free a b g with rfl|rfl
  · exact cut (p.cut x a)
  rw [Set.pair_comm] at cut
  exact cut (p.cut y b)

end Revolves
end OMA.Poles

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z : V} {P Q R T S U : Set V} {e σ : V ≃ V}

open OMA.S_mse_23945_c2

namespace Revolves

lemma span (p : Revolves G P S e) (a : x ∈ S) (b : y ∈ S)
    (i : ¬ G.Adj x y) (u : U ⊆ P \ S) (k : (G.induce U).Connected)
    (t : Touch G (e x) U) (z : Touch G (e y) U) :
    (G.induce ((S ∪ U) ∩ Away x y)).Connected := by
  let D := (S ∪ U) ∩ Away x y
  have sub : U ⊆ D := fun v j => ⟨Or.inr j,fun h => (u j).2 (h.symm ▸ a),
    fun h => (u j).2 (h.symm ▸ b)⟩
  obtain ⟨w,h⟩ := conn_nonempty k
  let W := part G D w
  have inc : U ⊆ W := component_in k sub h
  have join {v} (q : v ∈ D) (g : Touch G v U) : v ∈ W := by
    obtain ⟨r,i,e'⟩ := g
    exact part_edge (inc i) q e'.symm
  have m : e x ∈ W := join ⟨Or.inl (p.step a),(p.adj _ a).ne',
    fun o => i (o ▸ p.adj _ a)⟩ t
  have n : e y ∈ W := join ⟨Or.inl (p.step b),
    fun o => i (o ▸ (p.adj _ b).symm),(p.adj _ b).ne'⟩ z
  let F := ({x,y} : Set V) ∪ (S ∩ W)
  have q : Set.MapsTo e F F := by
    rintro v ((rfl|rfl)|j)
    · exact Or.inr ⟨p.step a,m⟩
    · exact Or.inr ⟨p.step b,n⟩
    by_cases l : e v ∈ ({x,y} : Set V)
    · exact Or.inl l
    exact Or.inr ⟨p.step j.1,part_edge j.2 ⟨Or.inl (p.step j.1),fun f => l (Or.inl f),
      fun f => l (Or.inr f)⟩ (p.adj _ j.1)⟩
  have w := p.full a (show x ∈ F from Or.inl (Or.inl rfl)) q
  apply connected_of_part (sub h)
  rintro v ⟨j|j,l⟩
  · exact ((w j).resolve_left (fun r => r.elim l.1 l.2)).2
  exact inc j

lemma all (p : Revolves G P S e) (g : Solid G P) (free : ¬ HasK4Minor G) : P = S := by
  refine Set.Subset.antisymm ?_ p.sub
  intro z i
  by_contra h
  let T := part G (P \ S) z
  have m : T ∈ pieces G (P \ S) := part_piece G ⟨i,h⟩
  obtain ⟨x,a,y,b,u,l,r⟩ := p.off g m
  have n := p.additional m a b u l r free
  let U := e '' T
  have f : U ∈ pieces G (P \ S) := by
    have s := (pieces_image (p.maps.mono (show P \ S ⊆ P from Set.sdiff_subset))).1 m
    rwa [Set.image_sdiff e.injective,p.keep,p.fixed] at s
  have send {z : V} (j : z ∈ S) (k : Touch G z T) : Touch G (e z) U := by
    obtain ⟨v,v1,g⟩ := k
    exact ⟨_,Set.mem_image_of_mem _ v1,(p.maps z (p.sub j) _ (m.1.1 v1).1).mpr g⟩
  have ds : Disjoint T S := Set.disjoint_left.mpr (fun _ j => (m.1.1 j).2)
  have d : T ≠ U := by
    intro q
    have t := send a l
    rw [← q] at t
    have w := p.solid.apex free m.2 ds a b (p.step a) u l r t
    exact n ((w.resolve_left (p.adj _ a).ne') ▸ p.adj _ a)
  have v := p.span a b n f.1.1 f.2 (send a l) (send b r)
  have s : Solid G (S ∪ U) := by
    refine p.solid.close g Set.subset_union_left
      (Set.union_subset p.sub (f.1.1.trans Set.sdiff_subset)) ?_
    intro x hx j y hy e'
    by_cases i : y ∈ S
    · exact Or.inl i
    exact Or.inr (f.1.2 _ (hx.resolve_left j) _ ⟨hy,i⟩ e')
  have t : Through G x y T :=
    ⟨fun z j => ⟨fun w => (m.1.1 j).2 (w.symm ▸ a),fun w => (m.1.1 j).2 (w.symm ▸ b)⟩,
      m.2,l,r⟩
  obtain ⟨x,i,y,j,k⟩ := s.split free (Set.disjoint_union_right.mpr ⟨ds,piece_disjoint m f d⟩)
    t (Or.inl a) (Or.inl b) u n
  exact k (component_in v Set.Subset.rfl i j)

end Revolves
end OMA.Poles

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

private structure Ports (A : Frame V) (P : Set V) (x y : V) : Prop where
  left : A.flip.Only P x
  right : A.Only P y
  ne : x ≠ y
  solid : Solid A.g P
  dm : (A.ink P).Mirrors

namespace Ports

lemma good (t : A.Ports P x y) (p : A.Duo k P Q) (i : v ∈ P ∩ Away x y) :
    A.Good P v := by
  refine Live.stay ?_ p.free p.edge p.fst.1.1 p.fst.2 i.1 (p.lo.trans_eq p.size.symm)
  intro z j
  have s := component_in (t.solid.2 v) Set.Subset.rfl j
  exact ⟨⟨x,s ⟨t.left.1,i.2.1.symm⟩,(t.left.2 _ t.left.1).mpr rfl⟩,
    y,s ⟨t.right.1,i.2.2.symm⟩,(t.right.2 _ t.right.1).mpr rfl⟩

lemma deleted (t : A.Ports P x y) (p : A.Duo k P Q) (i : v ∈ P ∩ Away x y) :
    ∃ w ∈ P ∩ Away x y, ∃ e : V ≃ V, e x = y ∧ e y = x ∧ e '' (P \ {v}) = P \ {w} ∧
      OnSet A.g A.g e (P \ {v}) := by
  have h : (A.flip.ink P).Shrink (A.ink (P \ {v})) := t.dm ⟨A,P,v,t.good p i,rfl,rfl⟩
  obtain ⟨w,j,r⟩ := h.ink
  obtain ⟨e,s⟩ := ink_eq.mp r
  have f := stamp_fits s
  have l : e '' (P \ {v}) = P \ {w} := s.2.2.1
  have m := Set.mapsTo_iff_image_subset.mpr l.subset
  have a : x ∈ P \ {v} := ⟨t.left.1,i.2.1.symm⟩
  have b : y ∈ P \ {v} := ⟨t.right.1,i.2.2.symm⟩
  have r := (t.right.2 _ (m a).1).mp ((f.left _ a).mpr ((t.left.2 _ t.left.1).mpr rfl))
  have u := (t.left.2 _ (m b).1).mp ((f.right _ b).mpr ((t.right.2 _ t.right.1).mpr rfl))
  exact ⟨w,⟨j.1,fun v => (m b).2 (u.trans v.symm),fun v => (m a).2 (r.trans v.symm)⟩,
    e,r,u,l,f.edges⟩

lemma turns (t : A.Ports P x y) (p : A.Duo k P Q) :
    (Frame.mk A.g x y).Turns (Frame.mk A.g x y).flip (P ∩ Away x y) := by
  intro v i
  obtain ⟨w,j,e,m,n,f,g⟩ := t.deleted p i
  have sub : (P ∩ Away x y) \ {v} ⊆ P \ {v} := fun _ t => ⟨t.1.1,t.2⟩
  refine ⟨w,j,e,?_,⟨g.mono sub,?_,?_⟩⟩
  · have z {v} : (P ∩ Away x y) \ {v} = (P \ {v}) ∩ Away x y := by ext; simp; tauto
    rw [z,z,Set.image_inter e.injective,f,away_image,m,n,away_comm]
  · intro z h
    change A.g.Adj y (e z) ↔ A.g.Adj x z
    rw [← m]
    exact g _ ⟨t.left.1,i.2.1.symm⟩ _ (sub h)
  intro z h
  change A.g.Adj x (e z) ↔ A.g.Adj y z
  rw [← n]
  exact g _ ⟨t.right.1,i.2.2.symm⟩ _ (sub h)

lemma reflect (t : A.Ports P x y) (p : A.Duo k P Q) (a : e x = y) (b : e y = x)
    (m : e '' P = P) (s : OnSet A.g A.g e P) : A.ink P = (A.ink P).flip := by
  have f := Set.mapsTo_iff_image_subset.mpr m.subset
  rw [ink_rev]
  refine Fits.ink (e := e) ⟨s,?_,?_⟩ m p.fst.1.1 (by rw [flip_out]; exact p.fst.1.1)
    p.edge p.edge.symm
  · intro z i
    change A.g.Adj A.b (e z) ↔ A.flip.g.Adj A.flip.b z
    rw [t.right.2 _ (f i),t.left.2 _ i,← a,e.injective.eq_iff]
  intro z i
  rw [t.left.2 _ (f i),t.right.2 _ i,← b,e.injective.eq_iff]

lemma disconnected (t : A.Ports P x y) (p : A.Duo k P Q)
    (n : ¬ (A.g.induce (P ∩ Away x y)).Connected) : A.ink P = (A.ink P).flip := by
  obtain ⟨e,i,j,h,f⟩ := ((t.turns p).disconnected n).turnback Set.inter_subset_right t.ne
  have z : (Frame.mk A.g x y).slab (P ∩ Away x y) = P := by
    apply Set.Subset.antisymm
    · exact Set.union_subset (Set.insert_subset t.left.1 (Set.singleton_subset_iff.mpr t.right.1))
        Set.inter_subset_left
    intro z hz
    by_cases k : z ∈ ({x,y} : Set V)
    · exact Or.inl k
    exact Or.inr ⟨hz,fun n => k (Or.inl n),fun n => k (Or.inr n)⟩
  rw [z] at h f
  exact t.reflect p i j h f

end Ports
end OMA.Poles.Frame

namespace OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B C : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z u : V} {P Q R T S U X Y : Set V} {e f σ : V ≃ V}

namespace Ports

lemma uniform (t : A.Ports P x y) (p : A.Duo k P Q)
    (c : (A.g.induce (P ∩ Away x y)).Connected)
    (l : ∀ z ∈ P, valence A.g P z = 2) : A.ink P = (A.ink P).flip := by
  obtain ⟨v,i⟩ := conn_nonempty c
  obtain ⟨w,j,e,a,b,f,h⟩ := t.deleted p i
  have v' : v ∉ P \ {v} := fun k => k.2 rfl
  have w' : w ∉ P \ {w} := fun k => k.2 rfl
  obtain ⟨d,m,r⟩ := extend_point e v w v' (by rw [f]; exact w')
  have add {z} (h : z ∈ P) : insert z (P \ {z}) = P := by
    ext u
    by_cases n : u = z <;> simp [n,h]
  have g : d '' P = P :=
    calc
      _ = d '' insert v (P \ {v}) := by rw [add i.1]
      _ = P := by rw [Set.image_insert_eq,m,Set.image_congr r,f,add j.1]
  have u {z} (k : z ∈ P \ {v}) : A.g.Adj (d v) (d z) ↔ A.g.Adj v z := by
    rw [m,r k]
    apply h.after_val f k v' w'
    rw [add i.1,add j.1,l _ k.1,l _ (Set.mapsTo_iff_image_subset.mpr f.subset k).1]
  refine t.reflect p ((r ⟨t.left.1,i.2.1.symm⟩).trans a)
    ((r ⟨t.right.1,i.2.2.symm⟩).trans b) g ?_
  intro z hz s hs
  by_cases e1 : z = v
  · subst z
    by_cases e2 : s = v
    · subst s; simp
    exact u ⟨hs,e2⟩
  by_cases e2 : s = v
  · subst s
    rw [A.g.adj_comm,A.g.adj_comm z v]
    exact u ⟨hz,e1⟩
  have z1 : z ∈ P \ {v} := ⟨hz,e1⟩
  have z2 : s ∈ P \ {v} := ⟨hs,e2⟩
  rw [r z1,r z2]
  exact h _ z1 _ z2

lemma connected (t : A.Ports P x y) (p : A.Duo k P Q)
    (m : (A.ink P).rho = (A.ink P).flip.rho) (c : (A.g.induce (P ∩ Away x y)).Connected) :
    A.ink P = (A.ink P).flip := by
  have ax := (t.left.2 x t.left.1).mpr rfl
  have by' := (t.right.2 y t.right.1).mpr rfl
  have adj : A.g.Adj x y := by
    by_contra n
    have d : Disjoint ({A.a,A.b} : Set V) P := Set.disjoint_left.mpr
      (fun _ i j => i.elim (p.fst.1.1 j).1 (p.fst.1.1 j).2)
    have h : Through A.g x y {A.a,A.b} := by
      refine ⟨?_,(Solid.single_edge p.edge).1,⟨A.a,Or.inl rfl,ax.symm⟩,A.b,Or.inr rfl,by'.symm⟩
      exact fun _ j => ⟨fun k => Set.disjoint_left.mp d j (k.symm ▸ t.left.1),
        fun k => Set.disjoint_left.mp d j (k.symm ▸ t.right.1)⟩
    obtain ⟨a,i,b,j,g⟩ := t.solid.split p.free d h t.left.1 t.right.1 t.ne n
    exact g (component_in c Set.Subset.rfl i j)
  obtain ⟨e,a,_,s,h⟩ := Tile.color_eq.mp m.symm
  change e A.a = A.b at a
  change e '' P = P at s
  have q : OnSet A.g A.g e P := h.mono Set.subset_union_right
  have ex := (t.right.2 _ (s.subset (Set.mem_image_of_mem _ t.left.1))).mp
    (show A.g.Adj A.b (e x) by
      rw [← a]
      exact (h _ (Or.inl (Or.inl rfl)) _ (Or.inr t.left.1)).mpr ax)
  by_cases k : e y = x
  · exact t.reflect p ex k s q
  have r : P \ {x,e x} = P ∩ Away x y := by
    rw [ex]; ext z; simp [Away]
  have v := revolves s q t.left.1 (by rw [ex]; exact adj)
    (by rw [ex]; exact k) (by rw [r]; exact c)
  have d := v.degree p.free
  rw [← v.all t.solid p.free] at d
  exact t.uniform p c d

end Ports

theorem reflected_color (V : Type) [Fintype V] (k : ℕ) : Color.Reflect V k := by
  rintro c ⟨A,P,Q,p,rfl⟩ m h
  by_contra n
  obtain ⟨s,x,y,a,b,d⟩ := p.solid_or m n
  have t : A.Ports P x y := ⟨a,b,d,s,h⟩
  by_cases g : (A.g.induce (P ∩ Away x y)).Connected
  · exact n (t.connected p m g)
  exact n (t.disconnected p g)

end OMA.Poles.Frame

namespace OMA.Poles
open OMA.Poles.Frame

variable {V : Type} [Fintype V] {A B : Frame V} {G H : SimpleGraph V} {k : ℕ}
  {a b c d v w x y z : V} {P Q R T S U : Set V} {e σ : V ≃ V}

theorem Problem.resolve_even (p : Problem G H) (h : EvenPair G H) : Nonempty (G ≃g H) := by
  obtain ⟨a,b,c,d,σ,k,P,ab,_,_,_,j,l,n,t,i,o,r⟩ := h
  rcases r with ⟨e,u,v⟩|⟨s,f,_⟩
  · have q : (Frame.mk G a b).Duo k P (Away a b \ P) :=
      ⟨n,l,p.left.conn,p.left.free,p.left.high,e,t,i,u,rfl,o,v⟩
    obtain ⟨X,Y,z⟩ := q.opposite j p.right.free p.right.high
    exact q.finish z j (reflected_color V k)
  have q : (Frame.mk G a b).Peak k P := ⟨n,l,ab,p.left.conn,t,s,i,o⟩
  obtain ⟨_,z⟩ := q.opposite j.links
  exact q.reconstruct z j p.right.min p.left.min p.left.high p.right.high f

theorem pair_core (p : Problem G H) (i : (core G).ncard = 2) : Nonempty (G ≃g H) := by
  by_contra n
  rcases p.pair i n with h|h
  · exact n (p.resolve_even h)
  exact n ⟨(p.symm.resolve_even h).some.symm⟩

end OMA.Poles

theorem OMA.solution : OMA.R_mse_23945_c2_R1_H2_R1.H1 := by
  intro V _ G H adm C away agrees thin n p q deck a b c d σ k ne _ e
  intros
  obtain ⟨free,connected,bicon,loose,lower,low⟩ := p
  obtain ⟨free',connected',bicon',loose',lower',low'⟩ := q
  have h : OMA.Poles.Problem G H :=
    ⟨n,⟨free,connected,bicon,loose,lower,low⟩,
      ⟨free',connected',bicon',loose',lower',low'⟩,deck⟩
  apply OMA.Poles.pair_core h
  change (C G).ncard = 2
  rw [e, Set.ncard_pair ne]
