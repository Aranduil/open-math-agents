import OMAReductions.R_wp_gnrs_conjecture_R1_H1_R1
import Mathlib

-- Credit: @longvvy
open OMA.S_wp_gnrs_conjecture SimpleGraph in
theorem OMA.solution : OMA.R_wp_gnrs_conjecture_R1_H1_R1.H2 := by
  intro t n G hfree hc z
  classical
  -- vertices: classes under zero edges, plus interior points of every subdivided dart
  let r (a b : Fin n) := G.Adj a b ∧ z s(a,b) = 0
  let e := Finite.equivFin (Quot r ⊕ Σ d : G.Dart, Fin (z d.edge - 1))
  let j v := e (.inl (Quot.mk r v))
  have jr a b (h : r a b) : j a = j b := congrArg (fun q => e (.inl q)) (Quot.sound h)
  let pt (d : G.Dart) (k : ℕ) := if k = 0 then j d.fst
    else if h : k - 1 < z d.edge - 1 then e (.inr ⟨d, k-1, h⟩) else j d.snd
  let Q := fromRel fun a b => ∃ d k, k < z d.edge ∧ a = pt d k ∧ b = pt d (k+1)
  have last (d : G.Dart) : pt d (z d.edge) = j d.snd := by
    by_cases h : z d.edge = 0
    · rw [h]; exact jr _ _ ⟨d.adj, h⟩
    · simp [pt, h]
  have inj {d k s} (h : pt d k = e (.inr s)) : d = s.1 ∧ k = s.2+1 := by
    simp only [pt] at h
    split_ifs at h <;> cases e.injective h
    exact ⟨rfl, by dsimp; omega⟩
  have edge {a b} (h : Q.Adj a b) : ∃ d k l, a = pt d k ∧ b = pt d l := by
    obtain ⟨-, ⟨d,k,-,h1,h2⟩ | ⟨d,k,-,h2,h1⟩⟩ := h <;> exact ⟨d,_,_,h1,h2⟩
  have along d k (h : k ≤ z d.edge) : ∃ p : Q.Walk (j d.fst) (pt d k), p.length ≤ k := by
    induction k with
    | zero => exact ⟨.nil, le_rfl⟩
    | succ k ih =>
      obtain ⟨p, hp⟩ := ih (by omega)
      by_cases he : pt d k = pt d (k+1)
      · exact ⟨p.copy rfl he, by simp; omega⟩
      · have ha : Q.Adj (pt d k) (pt d (k+1)) := ⟨he, .inl ⟨d,k,h,rfl,rfl⟩⟩
        exact ⟨p.concat ha, by rw [Walk.length_concat]; omega⟩
  let w a := (z a : ℝ)
  have walk {x y} (p : G.Walk x y) : ∃ q : Q.Walk (j x) (j y), (q.length : ℝ) ≤ (p.edges.map w).sum := by
    induction p with
    | nil => exact ⟨.nil, by simp⟩
    | @cons a b c h p ih =>
      obtain ⟨q, hq⟩ := ih
      have h' := along ⟨(a,b),h⟩ _ le_rfl
      rw [last] at h'
      obtain ⟨q', hq'⟩ := h'
      refine ⟨q'.append q, ?_⟩
      rw [Walk.length_append, Nat.cast_add]
      exact add_le_add (Nat.cast_le.2 hq') hq
  have conn : Q.Connected := by
    obtain ⟨v0⟩ := hc.nonempty
    refine (connected_iff_exists_forall_reachable _).2 ⟨j v0, fun w => ?_⟩
    have reach v : Q.Reachable (j v0) (j v) := by
      obtain ⟨p⟩ := hc v0 v
      exact (walk p).choose.reachable
    obtain ⟨q | ⟨d,i⟩, rfl⟩ := e.surjective w
    · induction q using Quot.ind
      exact reach _
    · obtain ⟨p, -⟩ := along d (i+1) (by omega)
      exact (reach d.fst).trans (by simpa [pt, i.2] using p.reachable)
  have free : ¬ IsMinor (⊤ : SimpleGraph (Fin (max t 4))) Q := by
    rintro ⟨B, -, disj, conn', adj⟩
    -- every branch set contains an original vertex, since subdivision points have degree two
    have ne i : ∃ v, j v ∈ B i := by
      by_contra! h
      have deg u (hu : u ∈ B i) : (Q.neighborFinset u).card ≤ 2 := by
        obtain ⟨q | s, rfl⟩ := e.surjective u
        · induction q using Quot.ind
          exact (h _ hu).elim
        refine (Finset.card_le_card fun w hw => ?_).trans
          (Finset.card_le_two (a := pt s.1 s.2) (b := pt s.1 (s.2+2)))
        obtain ⟨-, ⟨d,k,-,h1,rfl⟩ | ⟨d,k,-,rfl,h1⟩⟩ := (mem_neighborFinset ..).1 hw
        · obtain ⟨rfl,rfl⟩ := inj h1.symm
          simp [add_assoc]
        · obtain ⟨rfl,hk⟩ := inj h1.symm
          simp [show k = s.2 by omega]
      let S := SetLike.coe (B i)
      have key (u : S) : (Q.neighborFinset u \ B i).card + (Q.induce S).degree u ≤ 2 := by
        have : (Q.induce S).degree u ≤ (Q.neighborFinset u ∩ B i).card :=
          Finset.card_le_card_of_injOn Subtype.val
            (fun v hv => Finset.mem_inter.2 ⟨by simpa using hv, v.2⟩) Subtype.val_injective.injOn
        have := Finset.card_sdiff_add_card_inter (Q.neighborFinset u) (B i)
        have := deg u u.2
        omega
      have s := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => key u
      rw [Finset.sum_add_distrib, sum_degrees_eq_twice_card_edges, Finset.sum_const,
        Finset.card_univ, smul_eq_mul] at s
      have c : Nat.card S ≤ Nat.card (Q.induce S).edgeSet + 1 :=
        (conn' i).card_vert_le_card_edgeSet_add_one
      rw [edgeFinset_card] at s
      simp only [← Nat.card_eq_fintype_card] at s
      have three := Finset.card_le_card_of_forall_subsingleton (fun l v => v ∈ B l)
        (s := Finset.univ.erase i)
        (t := Finset.univ.biUnion fun u : S => Q.neighborFinset u \ B i)
        (fun l hl => by
          have hl := Finset.ne_of_mem_erase hl
          obtain ⟨u,hu,v,hv,h⟩ := adj i l hl.symm
          exact ⟨v, Finset.mem_biUnion.2 ⟨⟨u,hu⟩, Finset.mem_univ _,
            by simp [h, Finset.disjoint_left.1 (disj l i hl) hv]⟩, hv⟩)
        (fun v _ a ha b hb => by_contra fun h => Finset.disjoint_left.1 (disj a b h) ha.2 hb.2)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at three
      have := Finset.card_biUnion_le (s := Finset.univ)
        (t := fun u : S => Q.neighborFinset u \ B i)
      omega
    have key i : ∃ v0 : {v | j v ∈ B i}, (∀ y, (G.induce {v | j v ∈ B i}).Reachable v0 y) ∧
        ∀ d k, pt d k ∈ B i → j d.fst ∈ B i ∨ j d.snd ∈ B i := by
      obtain ⟨v0, h0⟩ := ne i
      let R v := ∃ h : j v ∈ B i, (G.induce {v | j v ∈ B i}).Reachable ⟨v0, h0⟩ ⟨v, h⟩
      have Radj {a b} (ha : R a) (h : G.Adj a b) (hb : j b ∈ B i) : R b :=
        ⟨hb, ha.2.trans (Adj.reachable h)⟩
      have Rc {a b} (ha : R a) (h : j a = j b) : R b :=
        (congrArg (Quot.lift R fun u v h => propext ⟨fun x => Radj x h.1 (jr _ _ h ▸ x.1),
          fun x => Radj x h.1.symm (jr _ _ h ▸ x.1)⟩) (Sum.inl.inj (e.injective h))).mp ha
      let P w := ∃ v, R v ∧ (w = j v ∨ ∃ s, w = e (.inr s) ∧ (v = s.1.fst ∨ v = s.1.snd))
      have Pp d k : P (pt d k) → R d.fst ∨ R d.snd := by
        rintro ⟨v, hv, h | ⟨s, h, hs⟩⟩
        · simp only [pt] at h
          split_ifs at h
          · exact .inl (Rc hv h.symm)
          · cases e.injective h
          · exact .inr (Rc hv h.symm)
        · obtain ⟨rfl, -⟩ := inj h
          rcases hs with rfl | rfl
          exacts [.inl hv, .inr hv]
      have pP d k (hk : pt d k ∈ B i) (h : R d.fst ∨ R d.snd) : P (pt d k) := by
        simp only [pt] at hk ⊢
        split_ifs at hk ⊢
        · exact ⟨_, h.elim id (Radj · d.adj.symm hk), .inl rfl⟩
        · rcases h with h | h
          exacts [⟨_, h, .inr ⟨_, rfl, .inl rfl⟩⟩, ⟨_, h, .inr ⟨_, rfl, .inr rfl⟩⟩]
        · exact ⟨_, h.elim (Radj · d.adj hk) id, .inl rfl⟩
      let S := SetLike.coe (B i)
      have all (w : S) (q : (Q.induce S).Reachable ⟨j v0, h0⟩ w) : P w := by
        rw [reachable_iff_reflTransGen] at q
        induction q with
        | refl => exact ⟨v0, ⟨h0, .refl _⟩, .inl rfl⟩
        | @tail a b _ h ih =>
          obtain ⟨d,k,l,ha,hb⟩ := edge (a := a.1) (b := b.1) h
          rw [hb]
          exact pP _ _ (hb ▸ b.2) (Pp _ _ (ha ▸ ih))
      have all' w (h : w ∈ B i) : P w := all ⟨w,h⟩ ((conn' i).preconnected _ _)
      refine ⟨⟨v0, h0⟩, fun ⟨y, hy⟩ => ?_, fun d k h => (Pp d k (all' _ h)).imp (·.1) (·.1)⟩
      obtain ⟨v, hv, h | ⟨s, h, -⟩⟩ := all' _ hy
      · exact (Rc hv h.symm).2
      · cases e.injective h
    apply hfree
    let c := Fin.castLE (le_max_left t 4)
    choose v hv hd using fun i => key (c i)
    have cne {a b} (h : a ≠ b) : c a ≠ c b := (Fin.castLE_injective _).ne h
    refine ⟨fun i => {x | j x ∈ B (c i)}.toFinset, fun i => ⟨v i, ?_⟩,
      fun a b h => Finset.disjoint_left.2 fun x ha hb => ?_, fun i => ?_, fun a b h => ?_⟩
    · exact Set.mem_toFinset.2 (v i).2
    · exact Finset.disjoint_left.1 (disj _ _ (cne h)) (by simpa using ha) (by simpa using hb)
    · rw [Set.coe_toFinset]
      exact (connected_iff_exists_forall_reachable _).2 ⟨_, hv i⟩
    · obtain ⟨u,hu,w,hw,h'⟩ := adj _ _ (cne h.ne)
      obtain ⟨d,k,l,rfl,rfl⟩ := edge h'
      have no := Finset.disjoint_left.1 (disj _ _ (cne h.ne))
      rcases hd a _ _ hu with p | p <;> rcases hd b _ _ hw with q | q
      · exact (no p q).elim
      · exact ⟨d.fst, by simpa, d.snd, by simpa, d.adj⟩
      · exact ⟨d.snd, by simpa, d.fst, by simpa, d.adj.symm⟩
      · exact (no p q).elim
  refine ⟨_, Q, j, conn, free, fun x y => ?_⟩
  -- distance from x, extended linearly along subdivided edges, is a potential on Q
  let D := weightedDist G w x
  have wl {y} (p : G.Walk x y) : D y ≤ (p.edges.map w).sum :=
    OMA.R_wp_gnrs_conjecture_R1.walk_cost_le w (fun _ _ => Nat.cast_nonneg _) p
  have lip (d : G.Dart) : D d.snd ≤ D d.fst + z d.edge := by
    have : Nonempty (G.Walk x d.fst) := hc x d.fst
    refine sub_le_iff_le_add.1 (le_ciInf fun p => sub_le_iff_le_add.2 ?_)
    simpa [w, Dart.edge] using wl (p.concat d.adj)
  have dz a b (h : r a b) : D a = D b := by
    have h1 := lip ⟨(a,b), h.1⟩
    have h2 := lip (Dart.symm ⟨(a,b), h.1⟩)
    simp [h.2, Sym2.eq_swap (a := b)] at h1 h2
    exact le_antisymm h2 h1
  let F x := (e.symm x).elim (Quot.lift D dz) fun s =>
    min (D s.1.fst + (s.2.val+1)) (D s.1.snd + (z s.1.edge - (s.2.val+1)))
  have Fj v : F (j v) = D v := by simp [F, j]
  have Fpt d k (h : k ≤ z d.edge) : F (pt d k) = min (D d.fst + k) (D d.snd + (z d.edge - k)) := by
    have h1 := lip d
    have h2 : D d.fst ≤ D d.snd + z d.edge := by simpa using lip d.symm
    simp only [pt]
    split_ifs with h0 hk
    · rw [Fj]; simp [h0, h2]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      simp [F]
    · rw [Fj, show k = z d.edge by omega]; simp [h1]
  have step a b (h : Q.Adj a b) : |F a - F b| ≤ 1 := by
    obtain ⟨-, ⟨d,k,hk,rfl,rfl⟩ | ⟨d,k,hk,rfl,rfl⟩⟩ := h
    on_goal 2 => rw [abs_sub_comm]
    all_goals
      rw [Fpt _ _ hk.le, Fpt _ _ hk]
      refine (abs_min_sub_min_le_max ..).trans ?_
      simp
  have bound {a b} (p : Q.Walk a b) : |F a - F b| ≤ p.length := by
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [Walk.length_cons, add_comm, Nat.cast_add, Nat.cast_one]
      exact (abs_sub_le ..).trans (add_le_add (step _ _ h) ih)
  have h0 : D x ≤ 0 := wl .nil
  have : Nonempty (G.Walk x y) := hc x y
  refine le_antisymm (le_ciInf fun p => ?_) ?_
  · obtain ⟨q, hq⟩ := walk p
    exact le_trans (mod_cast dist_le q) hq
  · obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist (j x) (j y)
    have := bound p
    rw [Fj, Fj, hp] at this
    change D y ≤ _
    linarith [(abs_le.1 this).1]
