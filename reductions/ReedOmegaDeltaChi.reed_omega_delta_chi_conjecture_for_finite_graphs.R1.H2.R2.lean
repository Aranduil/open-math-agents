import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R1

/-!
Reduce the remaining finite Reed conjecture to connected regular graphs.
The construction uses two blocks of cyclic copies of the original graph.
At each vertex, distinct bipartite matchings fill the gap between its
degree and the target degree. Each layer is induced, and the completion
preserves the chromatic and clique numbers when there is an edge.
For earlier regular supergraphs, see Chartrand and Wall (1969), and
Weil (2010) for the triangle-free Reed reduction.
-/

namespace ReedRegular
open SimpleGraph

universe u
section
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem adj_exists_of_degree_pos (h : 0 < G.maxDegree) : ∃ v w, G.Adj v w := by
  by_contra! hn
  have he : G.maxDegree ≤ 0 := G.maxDegree_le_of_forall_degree_le 0
    (fun v => (G.degree_eq_zero v).2 (hn v) |>.le)
  omega

theorem clique_two_of_degree_pos (h : 0 < G.maxDegree) : 2 ≤ G.cliqueNum := by
  obtain ⟨v,w,hvw⟩ := adj_exists_of_degree_pos G h
  have hcl : G.IsClique (↑({v,w} : Finset V) : Set V) := by
    simpa using (SimpleGraph.isClique_pair.mpr (fun _ => hvw) : G.IsClique ({v,w} : Set V))
  simpa [hvw.ne] using hcl.card_le_cliqueNum

set_option maxHeartbeats 2000000 in
/-- Complete to the target degree using two blocks with m layers each. -/
theorem cyclic_completion {m d : ℕ} [NeZero m]
    (hbelow : ∀ v, G.degree v ≤ d) (hcap : ∀ v, d-G.degree v ≤ m)
    (hclique : 2 ≤ G.cliqueNum) :
    ∃ H : SimpleGraph (V × (Bool × ZMod m)), ∃ adjDec : DecidableRel H.Adj,
      let _ : DecidableRel H.Adj := adjDec
      (∀ x, H.degree x = d) ∧
      H.cliqueNum = G.cliqueNum ∧ H.chromaticNumber = G.chromaticNumber ∧
      Nonempty (G ↪g H) := by
  let Layer := Bool × ZMod m
  let Lift := V × Layer

  let offset (x y : Layer) : ZMod m :=
    if x.1 then x.2 - y.2 else y.2 - x.2

  have offset_swap (x y : Layer) (h : x.1 ≠ y.1) : offset x y = offset y x := by
    rcases x with ⟨b,i⟩
    rcases y with ⟨c,j⟩
    cases b <;> cases c <;> simp_all [offset]

  let complete : SimpleGraph (Lift) := {
    Adj x y := (x.2 = y.2 ∧ G.Adj x.1 y.1) ∨
      (x.1 = y.1 ∧ x.2.1 ≠ y.2.1 ∧ (offset x.2 y.2).val < d - G.degree x.1)
    symm := ⟨by
      intro x y h
      rcases h with ⟨a,b⟩ | ⟨a,b,c⟩
      · exact Or.inl ⟨a.symm,b.symm⟩
      · exact Or.inr ⟨a.symm,b.symm,by rwa [← a, ← offset_swap x.2 y.2 b]⟩⟩
    loopless := ⟨by intro x; simp⟩ }

  let _ : DecidableRel complete.Adj := by
    intro x y
    change Decidable ((_ ∧ G.Adj x.1 y.1) ∨
      (x.1 = y.1 ∧ x.2.1 ≠ y.2.1 ∧ (offset x.2 y.2).val < d - G.degree x.1))
    exact inferInstanceAs (Decidable ((x.2 = y.2 ∧ G.Adj x.1 y.1) ∨ _))

  let shift (x : Layer) (a : ZMod m) : Layer :=
    (!x.1, if x.1 then x.2 - a else x.2 + a)

  have shift_offset (x : Layer) (a : ZMod m) :
      offset x (shift x a) = a := by
    rcases x with ⟨b,i⟩
    cases b <;> simp [offset,shift]

  have shift_offset_inv (x y : Layer) (h : x.1 ≠ y.1) :
      shift x (offset x y) = y := by
    rcases x with ⟨b,i⟩
    rcases y with ⟨c,j⟩
    cases b <;> cases c <;> simp_all [offset,shift,sub_eq_add_neg]

  let neighborMap {v : V} {x : Layer}
      (hcap : d-G.degree v ≤ m) :
      G.neighborSet v ⊕ Fin (d-G.degree v) → complete.neighborSet (v,x) := fun
    | .inl a => ⟨(a.val,x), Or.inl ⟨rfl,a.property⟩⟩
    | .inr i => ⟨(v,shift x (i.val : ZMod m)), Or.inr ⟨rfl,by change x.1 ≠ Bool.not x.1; cases h : x.1 <;> simp,by
        change (offset x (shift x (i.val : ZMod m))).val < d-G.degree v
        rw [shift_offset, ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hcap)]
        exact i.isLt⟩⟩

  have neighborMap_bijective {v : V} {x : Layer}
      (hcap : d-G.degree v ≤ m) :
      Function.Bijective (neighborMap (x := x) hcap) := by
    constructor
    · intro a b h
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          apply congrArg Sum.inl
          exact Subtype.ext (congrArg (fun z => z.val.1) h)
        | inr b =>
          have he := congrArg (fun z => z.val.2.1) h
          change x.1 = Bool.not x.1 at he
          cases h : x.1 <;> simp [h] at he
      | inr a =>
        cases b with
        | inl b =>
          have he := congrArg (fun z => z.val.2.1) h
          change Bool.not x.1 = x.1 at he
          cases h : x.1 <;> simp [h] at he
        | inr b =>
          have he := congrArg (fun z => offset x z.val.2) h
          change offset x (shift x (a.val : ZMod m)) =
            offset x (shift x (b.val : ZMod m)) at he
          rw [shift_offset,shift_offset] at he
          apply congrArg Sum.inr
          apply Fin.ext
          have hv := congrArg ZMod.val he
          rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (a.isLt.trans_le hcap),
            Nat.mod_eq_of_lt (b.isLt.trans_le hcap)] at hv
    · rintro ⟨⟨w,y⟩,h⟩
      rcases h with ⟨lay,h⟩ | ⟨base,bit,small⟩
      · change x = y at lay
        subst y
        exact ⟨.inl ⟨w,h⟩,rfl⟩
      · change v = w at base
        subst w
        let i : Fin (d-G.degree v) := ⟨(offset x y).val,small⟩
        refine ⟨.inr i, Subtype.ext ?_⟩
        change (v,shift x (((offset x y).val : ℕ) : ZMod m)) = (v,y)
        rw [ZMod.natCast_zmod_val,shift_offset_inv x y bit]

  have complete_degree (x : Lift) :
      complete.degree x = d := by
    obtain ⟨v,x⟩ := x
    rw [← card_neighborSet_eq_degree, ← Fintype.card_congr
      (Equiv.ofBijective (neighborMap (x := x) (hcap v)) (neighborMap_bijective (hcap v))),
      Fintype.card_sum, card_neighborSet_eq_degree, Fintype.card_fin]
    have := hbelow v
    omega

  let layerEmbedding (x : Layer) : G ↪g complete := {
    toFun v := (v,x)
    inj' _ _ h := congrArg Prod.fst h
    map_rel_iff' := by
      intro v w
      change complete.Adj (v,x) (w,x) ↔ G.Adj v w
      simp [complete] }

  have complete_clique_le :
      complete.cliqueNum ≤ max 2 G.cliqueNum := by
    obtain ⟨s, hs⟩ := complete.exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    have iscl := hs.isClique
    by_cases same : ∀ x ∈ s, ∀ y ∈ s, x.2 = y.2
    · have hproj : G.IsClique (↑(s.image Prod.fst) : Set V) := by
        intro a ha b hb hab
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
        have adj := iscl hx hy (fun h => hab (congrArg Prod.fst h))
        rcases adj with h | h
        · exact h.2
        · exact (hab h.1).elim
      have hinj : Set.InjOn Prod.fst (↑s : Set (Lift)) :=
        fun _ hx _ hy eq => Prod.ext eq (same _ hx _ hy)
      have card := Finset.card_image_of_injOn hinj
      exact (card ▸ hproj.card_le_cliqueNum).trans (le_max_right _ _)
    · push Not at same
      obtain ⟨x,hx,y,hy,layers⟩ := same
      have xy := iscl hx hy (fun h => layers (congrArg Prod.snd h))
      have cross := xy.resolve_left (fun h => layers h.1)
      have only : s ⊆ {x,y} := by
        intro z hz
        by_cases hz' : z = x ∨ z = y
        · simpa using hz'
        · exfalso
          have xz := iscl hx hz (fun e => (not_or.mp hz').1 e.symm)
          have yz := iscl hy hz (fun e => (not_or.mp hz').2 e.symm)
          have samebase : x.1 = z.1 := by
            rcases xz with h | h
            · exact cross.1.trans (yz.resolve_left (fun hyz => layers (h.1.trans hyz.1.symm))).1
            · exact h.1
          have xb := (xz.resolve_left (fun h => G.loopless.irrefl x.1 ((samebase.symm) ▸ h.2))).2.1
          have yb := (yz.resolve_left (fun h => G.loopless.irrefl y.1
            ((cross.1.symm.trans samebase).symm ▸ h.2))).2.1
          have xyb := cross.2.1
          cases a : x.2.1 <;> cases b : y.2.1 <;> cases c : z.2.1 <;>
          simp only [a,b,c,ne_self_iff_false] at xb yb xyb
      exact (Finset.card_le_card only).trans ((by
        simp [show x ≠ y from fun eq => layers (congrArg Prod.snd eq)] : ({x,y} : Finset _).card ≤ 2).trans
        (le_max_left _ _))

  have complete_clique_ge :
      G.cliqueNum ≤ complete.cliqueNum := by
    obtain ⟨s,hs⟩ := G.exists_isNClique_cliqueNum
    let e : G ↪g complete := layerEmbedding (false,0)
    have hcl : complete.IsClique (↑(s.map e.toEmbedding) : Set (Lift)) := by
      intro a ha b hb hab
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
      apply e.toHom.map_adj
      exact hs.isClique hx hy (fun eq => hab (congrArg e eq))
    have hc := hcl.card_le_cliqueNum
    rwa [Finset.card_map, hs.card_eq] at hc

  have complete_clique_eq :
      complete.cliqueNum = G.cliqueNum := by
    have hu := complete_clique_le
    rw [max_eq_right hclique] at hu
    exact le_antisymm hu complete_clique_ge

  have complete_colorable {k : ℕ} (hk : 2 ≤ k) (h : G.Colorable k) :
      complete.Colorable k := by
    let _ : NeZero k := ⟨by omega⟩
    obtain ⟨c⟩ := h
    let z (v : V) : ZMod k := (c v).val
    have zinj {v w : V} (e : z v = z w) : c v = c w := by
      apply Fin.ext
      have eq := congrArg ZMod.val e
      change ((c v).val : ZMod k).val = ((c w).val : ZMod k).val at eq
      rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (c v).isLt,
        Nat.mod_eq_of_lt (c w).isLt] at eq
    have one : (1 : ZMod k) ≠ 0 := by
      intro h
      have d := (ZMod.natCast_eq_zero_iff 1 k).mp (by simpa only [Nat.cast_one] using h)
      have := Nat.le_of_dvd (by decide : 0 < 1) d
      omega
    let color (x : Lift) : ZMod k := z x.1 + if x.2.1 then 1 else 0
    have C : complete.Coloring (ZMod k) := Coloring.mk color (by
      intro x y adj eq
      rcases adj with ⟨lay,hvw⟩ | ⟨vert,side,_⟩
      · apply c.valid hvw
        apply zinj
        change z x.1 + (if x.2.1 then 1 else 0) = z y.1 +
          (if y.2.1 then 1 else 0) at eq
        rw [lay] at eq
        exact add_right_cancel eq
      · change z x.1 + (if x.2.1 then 1 else 0) = z y.1 +
          (if y.2.1 then 1 else 0) at eq
        rw [vert] at eq
        have lr := add_left_cancel eq
        cases hx : x.2.1 <;> cases hy : y.2.1 <;>
        simp only [hx,hy,Bool.false_eq_true,if_true,if_false,ne_self_iff_false] at side lr <;>
        first | exact side | exact one lr | exact one lr.symm)
    simpa only [ZMod.card] using C.colorable

  have complete_chromatic_eq :
      complete.chromaticNumber = G.chromaticNumber := by
    let e : G ↪g complete := layerEmbedding (false,0)
    apply le_antisymm _ (chromaticNumber_mono_of_hom e.toHom)
    have finite : G.chromaticNumber ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt G.chromaticNumber_le_card (ENat.natCast_lt_top _))
    have eq := ENat.natCast_toNat finite
    have hc : (2 : ℕ∞) ≤ G.chromaticNumber :=
      (by exact_mod_cast hclique : (2 : ℕ∞) ≤ (G.cliqueNum : ℕ∞)).trans G.cliqueNum_le_chromaticNumber
    have hnat : 2 ≤ G.chromaticNumber.toNat := by
      rw [← eq] at hc
      exact_mod_cast hc
    rw [← eq]
    exact (complete_colorable hnat G.colorable_chromaticNumber_of_fintype).chromaticNumber_le
  exact ⟨complete, inferInstance, complete_degree, complete_clique_eq, complete_chromatic_eq,
    ⟨layerEmbedding (false,0)⟩⟩

end

theorem component_degree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.ConnectedComponent) [Fintype C] [DecidableRel C.toSimpleGraph.Adj] (v : C) :
    C.toSimpleGraph.degree v = G.degree v.val := by
  let e : C.toSimpleGraph.neighborSet v ≃ G.neighborSet v.val :=
    { toFun := fun w => ⟨w.val.val,w.property⟩
      invFun := fun w => ⟨⟨w.val,C.mem_supp_of_adj_mem_supp v.property w.property⟩,w.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr e

theorem regular_maximum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty V] {d : ℕ} (reg : ∀ v, G.degree v = d) : G.maxDegree = d := by
  apply le_antisymm (G.maxDegree_le_of_forall_degree_le _ (fun v => (reg v).le))
  let v : V := Classical.choice ‹Nonempty V›
  exact (reg v).symm.le.trans (G.degree_le_maxDegree v)

/-- Color each component of a regular graph with the common bound. -/
theorem regular_component_coloring {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (lt : G.cliqueNum < d)
    (reg : ∀ v, G.degree v = d)
    (hyp : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.Connected → (∀ w, H.degree w = H.maxDegree) → H.cliqueNum < H.maxDegree →
      H.Colorable ((H.cliqueNum + H.maxDegree + 2)/2)) :
    G.Colorable ((G.cliqueNum+d+2)/2) := by
  apply G.colorable_iff_forall_connectedComponent.mpr
  intro C
  let _ : Fintype C := Fintype.ofFinite C
  let _ : DecidableRel C.toSimpleGraph.Adj := fun v w =>
    inferInstanceAs (Decidable (G.Adj v.val w.val))
  let _ : Nonempty C := C.connected_toSimpleGraph.nonempty
  have deg (v : C) : C.toSimpleGraph.degree v = d :=
    (component_degree G C v).trans (reg v.val)
  have top := regular_maximum C.toSimpleGraph deg
  have clique : C.toSimpleGraph.cliqueNum ≤ G.cliqueNum := G.cliqueNum_induce_le C.supp
  have col := hyp C.toSimpleGraph C.connected_toSimpleGraph
    (fun v => (deg v).trans top.symm) (by omega)
  exact col.mono (by rw [top]; omega)

theorem holds_of_connected_regular
    (hyp : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.Connected → (∀ w, H.degree w = H.maxDegree) → H.cliqueNum < H.maxDegree →
      H.Colorable ((H.cliqueNum + H.maxDegree + 2)/2)) :
    OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R1.H2 := by
  intro V _ _ G _ lt
  let m := max 1 (G.maxDegree-G.minDegree)
  have hm : 0 < m := by simp [m]
  let _ : NeZero m := ⟨hm.ne'⟩
  have cap (v : V) : G.maxDegree-G.degree v ≤ m :=
    (Nat.sub_le_sub_left (G.minDegree_le_degree v) _).trans (le_max_right _ _)
  obtain ⟨H,adjDec,reg,clique,chr,_⟩ := cyclic_completion G G.degree_le_maxDegree cap
    (clique_two_of_degree_pos G (by omega))
  let _ : DecidableRel H.Adj := adjDec
  have col := regular_component_coloring H (by omega) reg hyp
  rw [clique] at col
  have mult : 2*((G.cliqueNum+G.maxDegree+2)/2) ≤ G.cliqueNum+G.maxDegree+2 := by omega
  calc
    2 * G.chromaticNumber = 2 * H.chromaticNumber := by rw [chr]
    _ ≤ 2 * (((G.cliqueNum+G.maxDegree+2)/2 : ℕ) : ℕ∞) := by
      gcongr
      exact col.chromaticNumber_le
    _ ≤ (G.cliqueNum : ℕ∞) + (G.maxDegree : ℕ∞) + 2 := by exact_mod_cast mult

end ReedRegular

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R1_H2_R2

open SimpleGraph

/-- The triangle-free case for connected regular graphs. -/
def H1 : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    H.Connected → (∀ v, H.degree v = H.maxDegree) →
    H.cliqueNum ≤ 2 → H.cliqueNum < H.maxDegree →
    H.Colorable ((H.cliqueNum+H.maxDegree+2)/2)

/-- The case with a triangle for connected regular graphs. -/
def H2 : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    H.Connected → (∀ v, H.degree v = H.maxDegree) →
    3 ≤ H.cliqueNum → H.cliqueNum < H.maxDegree →
    H.Colorable ((H.cliqueNum+H.maxDegree+2)/2)

theorem main : H1 → H2 → OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R1.H2 := by
  intro tf tr
  apply ReedRegular.holds_of_connected_regular
  intro V _ _ G _ hconn hreg hlt
  by_cases h : G.cliqueNum ≤ 2
  · exact tf G hconn hreg h hlt
  · exact tr G hconn hreg (by omega) hlt

end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R1_H2_R2
