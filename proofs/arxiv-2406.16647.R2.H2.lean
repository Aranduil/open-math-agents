import OMAReductions.R_arxiv_2406_16647_R2

open OMA.S_arxiv_2406_16647 Graph Relation

theorem OMA.solution : OMA.R_arxiv_2406_16647_R2.H2 := by
  intro H G A D hA hD aAdj dAdj K hK C M v hv
  let R (a b : ℕ) := ∃ e ∈ C, K.IsLink e a b
  let T (x : ℕ) := {y | ReflTransGen R x y}
  have sym {x y : ℕ} (h : ReflTransGen R x y) : ReflTransGen R y x := by
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨e, he, h⟩ := h
      exact ih.head ⟨e, he, h.symm⟩
  have same {x y z : ℕ} (hx : z ∈ T x) (hy : z ∈ T y) : T x = T y := by
    ext w
    exact ⟨fun h => ReflTransGen.trans (ReflTransGen.trans hy (sym hx)) h,
      fun h => ReflTransGen.trans (ReflTransGen.trans hx (sym hy)) h⟩
  have bound {x : ℕ} (hx : x ∈ V(K)) : x < G.1 := by
    have hm := hK.vertexSet_mono hx
    rwa [hD, Set.mem_Iio] at hm
  let f (u : Fin H.1) : V(A) := ⟨u.val, by rw [hA]; exact u.isLt⟩
  let B (u : Fin H.1) : Set (Fin G.1) := {a | a.val ∈ (v (f u)).val}
  have rep (u : Fin H.1) : ∃ x ∈ V(K), T x = (v (f u)).val := (v (f u)).property
  refine ⟨B, ?_, ?_, ?_⟩
  · intro u
    obtain ⟨x, hx, h⟩ := rep u
    let root : B u := ⟨⟨x, bound hx⟩, show x ∈ (v (f u)).val from h ▸
      (show x ∈ T x from ReflTransGen.refl)⟩
    let P := G.2.induce (B u)
    have reach {y : ℕ} (p : ReflTransGen R x y) :
        ∃ b : B u, b.val.val = y ∧ P.Reachable root b := by
      induction p with
      | refl => exact ⟨root, rfl, .refl _⟩
      | @tail y z p e ih =>
        obtain ⟨t, ht, he⟩ := e
        obtain ⟨b, hb, hr⟩ := ih
        have hz : z ∈ (v (f u)).val := by
          rw [← h]
          exact p.tail ⟨t, ht, he⟩
        let c : B u := ⟨⟨z, bound he.right_mem⟩, hz⟩
        have edge : P.Adj b c := by
          apply (dAdj b.val c.val).mp
          rw [hb]
          exact ⟨t, he.mono hK⟩
        exact ⟨c, rfl, hr.trans edge.reachable⟩
    refine (SimpleGraph.connected_iff_exists_forall_reachable P).mpr ⟨root, fun a => ?_⟩
    have ha : a.val.val ∈ (v (f u)).val := a.property
    rw [← h] at ha
    obtain ⟨b, hb, hr⟩ := reach ha
    exact (show b = a from Subtype.ext (Fin.ext hb)) ▸ hr
  · intro u w ne
    apply Set.disjoint_left.mpr
    intro a hu hw
    obtain ⟨x, _, hx⟩ := rep u
    obtain ⟨y, _, hy⟩ := rep w
    change a.val ∈ (v (f u)).val at hu
    change a.val ∈ (v (f w)).val at hw
    rw [← hx] at hu
    rw [← hy] at hw
    have eq : f u = f w := v.injective (Subtype.ext (hx.symm.trans ((same hu hw).trans hy)))
    exact ne (Fin.ext (congrArg Subtype.val eq))
  · intro u w h
    obtain ⟨e, he⟩ := hv (f u) (f w) ((aAdj u w).mpr h)
    have hm : (K.map T).IsLink e (v (f u)) (v (f w)) := he.1
    obtain ⟨x, y, hxy, hx, hy⟩ := hm
    refine ⟨⟨x, bound hxy.left_mem⟩, ?_, ⟨y, bound hxy.right_mem⟩, ?_,
      (dAdj _ _).mp ⟨e, hxy.mono hK⟩⟩
    · change x ∈ (v (f u)).val
      rw [← hx]
      exact ReflTransGen.refl
    · change y ∈ (v (f w)).val
      rw [← hy]
      exact ReflTransGen.refl
