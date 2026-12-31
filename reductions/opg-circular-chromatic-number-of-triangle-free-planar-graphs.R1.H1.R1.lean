import OMAReductions.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1

/-!
# Splitting cubic circular coloring at a bridge

Deleting a bridge of a connected cubic graph yields two connected induced
subgraphs. Each has one degree-two vertex and every other vertex has degree
three. A rotation of one side's circular palette makes the two bridge
endpoints antipodal, so the side colorings combine to color the whole graph.
The remaining inputs are bridgeless cubic graphs and these one-defect sides.
-/

namespace OMA.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1_H1_R1

open SimpleGraph OMA.S_opg_circular_chromatic_number_of_triangle_free_planar_graphs
open OMA.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1

/-- The cubic case for connected graphs without a bridge. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (¬ ∃ f : Fin n → Bool, ∀ u v, G.Adj u v → f u ≠ f v) →
    IsPlanar G → G.CliqueFree 3 → (∀ v, G.degree v = 3) →
    (∀ u v, G.Adj u v → ¬ G.IsBridge s(u, v)) → ∃ c, IsCircularColoring G 20 7 c

/-- The nonbipartite connected case with exactly one degree-two vertex. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (¬ ∃ f : Fin n → Bool, ∀ u v, G.Adj u v → f u ≠ f v) →
    IsPlanar G → G.CliqueFree 3 → (∀ v, G.degree v ≤ 3) →
    (∃ x, G.degree x = 2 ∧ ∀ v, v ≠ x → G.degree v = 3) →
    ∃ c, IsCircularColoring G 20 7 c

section

private theorem circularDistance_symm {x y : ℕ}
    (h : (7 : ℤ) ≤ |(x : ℤ) - y| ∧ |(x : ℤ) - y| ≤ 20 - 7) :
    (7 : ℤ) ≤ |(y : ℤ) - x| ∧ |(y : ℤ) - x| ≤ 20 - 7 := by
  rwa [abs_sub_comm]

private theorem circularDistance_rotate {x y t : ℕ}
    (h : (7 : ℤ) ≤ |(x : ℤ) - y| ∧ |(x : ℤ) - y| ≤ 20 - 7) :
    (7 : ℤ) ≤ |(((x + t) % 20 : ℕ) : ℤ) - ((y + t) % 20 : ℕ)| ∧
      |(((x + t) % 20 : ℕ) : ℤ) - ((y + t) % 20 : ℕ)| ≤ 20 - 7 := by
  obtain ⟨hl, hu⟩ := h
  by_cases hab : (x : ℤ) ≤ y
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hl hu
    by_cases hrot : (x + t) % 20 ≤ (y + t) % 20
    · rw [abs_of_nonpos (by omega)]
      omega
    · rw [abs_of_nonneg (by omega)]
      omega
  · rw [abs_of_nonneg (by omega)] at hl hu
    by_cases hrot : (x + t) % 20 ≤ (y + t) % 20
    · rw [abs_of_nonpos (by omega)]
      omega
    · rw [abs_of_nonneg (by omega)]
      omega

private theorem color_side (cores : H2) {n : ℕ} {G K : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hP : IsPlanar G) (hT : G.CliqueFree 3)
    (hcubic : ∀ v, G.degree v = 3) (C : K.ConnectedComponent)
    {a b : Fin n} (ha : a ∈ C.supp) (hb : b ∉ C.supp) (hab : G.Adj a b)
    (hinternal : ∀ x y, x ∈ C.supp → y ∈ C.supp → (K.Adj x y ↔ G.Adj x y))
    (hout : ∀ x y, x ∈ C.supp → y ∉ C.supp → G.Adj x y → x = a ∧ y = b) :
    ∃ c : C → ℕ, IsCircularColoring C.toSimpleGraph 20 7 c := by
  classical
  let e : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  let f : Fin (Fintype.card C) → Fin n := Subtype.val ∘ e
  let J := G.comap f
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hJ : J = C.toSimpleGraph.comap e := by
    ext u v
    exact (hinternal (f u) (f v) (e u).2 (e v).2).symm
  have hconn : J.Connected := by
    rw [hJ]
    exact (SimpleGraph.Iso.comap e C.toSimpleGraph).connected_iff.mpr C.connected_toSimpleGraph
  have hdegree (v : Fin (Fintype.card C)) : J.degree v ≤ 3 :=
    (degree_comap_le hf v).trans (hcubic (f v)).le
  have hmap (v : Fin (Fintype.card C)) (w : Fin n) :
      w ∈ (J.neighborFinset v).map ⟨f, hf⟩ ↔ G.Adj (f v) w ∧ w ∈ C.supp := by
    constructor
    · intro hw
      rcases Finset.mem_map.mp hw with ⟨u, hu, rfl⟩
      exact ⟨(J.mem_neighborFinset v u).mp hu, (e u).2⟩
    · rintro ⟨hvw, hw⟩
      have he : f (e.symm ⟨w, hw⟩) = w := by simp [f]
      refine Finset.mem_map.mpr ⟨e.symm ⟨w, hw⟩, (J.mem_neighborFinset v _).mpr ?_, he⟩
      change G.Adj (f v) (f (e.symm ⟨w, hw⟩))
      rwa [he]
  let a' := e.symm ⟨a, ha⟩
  have ha' : f a' = a := by simp [f, a']
  have hall : G.neighborFinset a = insert b ((J.neighborFinset a').map ⟨f, hf⟩) := by
    ext w
    rw [mem_neighborFinset, Finset.mem_insert, hmap, ha']
    constructor
    · intro haw
      by_cases hw : w ∈ C.supp
      · exact Or.inr ⟨haw, hw⟩
      · exact Or.inl (hout a w ha hw haw).2
    · rintro (rfl | ⟨haw, _⟩)
      · exact hab
      · exact haw
  have hbm : b ∉ (J.neighborFinset a').map ⟨f, hf⟩ := fun hm => hb ((hmap a' b).mp hm).2
  have htwo : J.degree a' = 2 := by
    have hc := congrArg Finset.card hall
    rw [Finset.card_insert_of_notMem hbm, Finset.card_map, card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree, hcubic] at hc
    omega
  have hthree (v : Fin (Fintype.card C)) (hv : v ≠ a') : J.degree v = 3 := by
    have hfv : f v ≠ a := fun he => hv (hf (he.trans ha'.symm))
    have he : G.neighborFinset (f v) = (J.neighborFinset v).map ⟨f, hf⟩ := by
      ext w
      rw [mem_neighborFinset, hmap]
      exact ⟨fun h => ⟨h, by_contra fun hw => hfv (hout (f v) w (e v).2 hw h).1⟩, And.left⟩
    have hc := congrArg Finset.card he
    rwa [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
      hcubic, eq_comm] at hc
  have hcolors : ∃ c, IsCircularColoring J 20 7 c := by
    by_cases hbip : ∃ c : Fin (Fintype.card C) → Bool, ∀ u v, J.Adj u v → c u ≠ c v
    · exact bipartite_circular_20_7 hbip
    · exact cores _ J hconn hbip (isPlanar_comap hf hP) (cliqueFree_comap hf hT)
        hdegree ⟨a', htwo, hthree⟩
  rw [hJ] at hcolors
  obtain ⟨c, hc⟩ := hcolors
  exact ⟨fun v => c (e.symm v), isCircularColoring_comap_equiv e hc⟩

theorem main : H1 → H2 → OMA.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1.H1 := by
  classical
  intro bridgeless cores n G _ hconn hbip hP hT hcubic
  by_cases hno : ∀ a b, G.Adj a b → ¬ G.IsBridge s(a, b)
  · exact bridgeless n G hconn hbip hP hT hcubic hno
  push Not at hno
  obtain ⟨a, b, hab, hbridge⟩ := hno
  let K := G.deleteEdges {s(a, b)}
  let A := K.connectedComponentMk a
  let B := K.connectedComponentMk b
  have hAB : A ≠ B := fun h => isBridge_iff.mp hbridge (ConnectedComponent.eq.mp h)
  have haA : a ∈ A.supp := rfl
  have hbB : b ∈ B.supp := rfl
  have haB : a ∉ B.supp := hAB
  have hbA : b ∉ A.supp := Ne.symm hAB
  have internal (C : K.ConnectedComponent) (x y : Fin n) (hx : x ∈ C.supp) (hy : y ∈ C.supp) :
      K.Adj x y ↔ G.Adj x y := by
    change K.connectedComponentMk x = C at hx
    change K.connectedComponentMk y = C at hy
    rw [show K.Adj x y ↔ G.Adj x y ∧ s(x, y) ≠ s(a, b) by simp [K]]
    refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
    intro he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hAB (hx.trans hy.symm)
    · exact hAB (hy.trans hx.symm)
  have crosses (C : K.ConnectedComponent) (x y : Fin n) (hx : x ∈ C.supp) (hy : y ∉ C.supp)
      (h : G.Adj x y) : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    apply Sym2.eq_iff.mp
    by_contra he
    have hadj : K.Adj x y := by simpa [K, he] using h
    exact hy (C.mem_supp_of_adj_mem_supp hx hadj)
  have outA (x y : Fin n) (hx : x ∈ A.supp) (hy : y ∉ A.supp) (h : G.Adj x y) :
      x = a ∧ y = b := by
    obtain h' | ⟨rfl, _⟩ := crosses A x y hx hy h
    · exact h'
    · exact (hbA hx).elim
  have outB (x y : Fin n) (hx : x ∈ B.supp) (hy : y ∉ B.supp) (h : G.Adj x y) :
      x = b ∧ y = a := by
    obtain ⟨rfl, _⟩ | h' := crosses B x y hx hy h
    · exact (haB hx).elim
    · exact h'
  have covers_walk {x y : Fin n} (w : G.Walk x y) :
      x ∈ A.supp ∨ x ∈ B.supp → y ∈ A.supp ∨ y ∈ B.supp := by
    induction w with
    | nil => exact id
    | @cons u v w huv _ ih =>
      intro hu
      apply ih
      by_cases he : s(u, v) = s(a, b)
      · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.mp he
        · exact Or.inr hbB
        · exact Or.inl haA
      · have huv' : K.Adj u v := by simpa [K, he] using huv
        exact hu.imp (fun h => A.mem_supp_of_adj_mem_supp h huv')
          (fun h => B.mem_supp_of_adj_mem_supp h huv')
  have covers (x : Fin n) : x ∈ A.supp ∨ x ∈ B.supp :=
    covers_walk (hconn.preconnected a x).some (Or.inl haA)
  obtain ⟨cA, hA⟩ := color_side cores hP hT hcubic A haA hbA hab (internal A) outA
  obtain ⟨cB, hB⟩ := color_side cores hP hT hcubic B hbB haB hab.symm (internal B) outB
  let x := cA ⟨a, haA⟩
  let y := cB ⟨b, hbB⟩
  let shift := x + 30 - y
  let c (v : Fin n) : ℕ := if hv : v ∈ A.supp then cA ⟨v, hv⟩
    else (cB ⟨v, (covers v).resolve_left hv⟩ + shift) % 20
  have cA_eq {v : Fin n} (hv : v ∈ A.supp) : c v = cA ⟨v, hv⟩ := dif_pos hv
  have cB_eq {v : Fin n} (hv : v ∉ A.supp) (hv' : v ∈ B.supp) :
      c v = (cB ⟨v, hv'⟩ + shift) % 20 := dif_neg hv
  have bridge_col : (7 : ℤ) ≤ |(c a : ℤ) - c b| ∧ |(c a : ℤ) - c b| ≤ 20 - 7 := by
    rw [cA_eq haA, cB_eq hbA hbB]
    change (7 : ℤ) ≤ |(x : ℤ) - (((y + shift) % 20 : ℕ) : ℤ)| ∧
      |(x : ℤ) - (((y + shift) % 20 : ℕ) : ℤ)| ≤ 20 - 7
    have hx : x < 20 := hA.1 _
    have hy : y < 20 := hB.1 _
    have he : y + shift = x + 30 := by dsimp [shift]; omega
    rw [he]
    by_cases hx' : x < 10
    · have hh : (x + 30) % 20 = x + 10 := by omega
      rw [hh, abs_of_nonpos (by omega)]
      omega
    · have hh : (x + 30) % 20 = x - 10 := by omega
      rw [hh, abs_of_nonneg (by omega)]
      omega
  refine ⟨c, ?_, ?_⟩
  · intro u
    by_cases hu : u ∈ A.supp
    · rw [cA_eq hu]
      exact hA.1 _
    · rw [cB_eq hu ((covers u).resolve_left hu)]
      exact Nat.mod_lt _ (by decide)
  · intro u v huv
    by_cases hu : u ∈ A.supp <;> by_cases hv : v ∈ A.supp
    · rw [cA_eq hu, cA_eq hv]
      exact hA.2 ⟨u, hu⟩ ⟨v, hv⟩ ((internal A u v hu hv).mpr huv)
    · obtain ⟨rfl, rfl⟩ := outA u v hu hv huv
      exact bridge_col
    · obtain ⟨rfl, rfl⟩ := outA v u hv hu huv.symm
      exact circularDistance_symm bridge_col
    · have hu' := (covers u).resolve_left hu
      have hv' := (covers v).resolve_left hv
      rw [cB_eq hu hu', cB_eq hv hv']
      exact circularDistance_rotate
        (hB.2 ⟨u, hu'⟩ ⟨v, hv'⟩ ((internal B u v hu' hv').mpr huv))

end

end OMA.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1_H1_R1
