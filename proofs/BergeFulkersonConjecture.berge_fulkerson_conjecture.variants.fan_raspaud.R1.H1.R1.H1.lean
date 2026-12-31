import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1

-- Step BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.fan_raspaud.R1.H1.R1.H1: hypothesis H1 of reduction BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.fan_raspaud.R1.H1.R1
-- Credit: @shtorin

section

open SimpleGraph OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1

/-- A cycle has a perfect matching, given as an involution, after dropping its base point if it is odd:
position `i` in `1, ..., 2 * (length / 2)` is paired with `i + 1` (`i` odd) or `i - 1` (`i` even). -/
lemma cycle_partner {V : Type} {G : SimpleGraph V} {r : V} {p : G.Walk r r} (hp : p.IsCycle) :
    ∃ g : V → V, ∀ v ∈ p.support, ¬(Odd p.length ∧ v = r) →
      g v ∈ p.support ∧ ¬(Odd p.length ∧ g v = r) ∧ g (g v) = v ∧ G.Adj v (g v) := by
  have h3 := hp.three_le_length
  have hn := Nat.div_mul_le_self p.length 2
  let S := Set.Icc 1 (p.length / 2 * 2)
  have hS : S.InjOn p.getVert := hp.getVert_injOn.mono (Set.Icc_subset_Icc_right hn)
  let j i := i + i % 2 * 2 - 1
  let g v := p.getVert (j (Function.invFunOn p.getVert S v))
  have hg : ∀ i ∈ S, g (p.getVert i) = p.getVert (j i) := fun i hi => by
    simp only [g, hS.leftInvOn_invFunOn hi]
  refine ⟨g, fun v hv h => ?_⟩
  obtain ⟨k, hk, hkn⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  obtain ⟨i, ⟨hi1, hin⟩, rfl⟩ : ∃ i ∈ Set.Icc 1 p.length, p.getVert i = v :=
    if h0 : k = 0 then ⟨_, ⟨by omega, le_rfl⟩, by simp [← hk, h0]⟩ else ⟨k, ⟨by omega, hkn⟩, hk⟩
  have hi2 : i ≤ p.length / 2 * 2 := by
    by_contra
    exact h ⟨Nat.odd_iff.mpr (by omega), by rw [show i = p.length by omega, p.getVert_length]⟩
  have hj : j i ∈ S := by simp only [S, j, Set.mem_Icc]; omega
  rw [hg i ⟨hi1, hi2⟩]
  refine ⟨p.getVert_mem_support _, fun ⟨ho, e⟩ => ?_, ?_, ?_⟩
  · have := hp.getVert_injOn ⟨hj.1, hj.2.trans hn⟩ ⟨by omega, le_rfl⟩ (e.trans p.getVert_length.symm)
    have := hj.2
    have := Nat.odd_iff.mp ho
    omega
  · rw [hg _ hj]
    exact congrArg _ (by simp only [j]; omega)
  · rcases (show j i = i + 1 ∨ j i + 1 = i by simp only [j]; omega) with e | e
    · rw [e]
      exact p.adj_getVert_succ (by have := hj.2; omega)
    · have := (p.adj_getVert_succ (i := j i) (by omega)).symm
      rwa [e] at this

/-- The joined case: an `N`-edge `xy` joins the two odd circuits of `G - N`. -/
theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1.H1 :=
  by
  intro V _ _ G _ hcub hbr N hN h2 ⟨x, y, hxy, hox, hoy, hne⟩
  classical
  set F := G.deleteEdges N.edgeSet
  have hdeg : ∀ v, F.degree v = 2 := degree_deleteEdges_eq_two hcub hN
  have hcyc : F.IsCycles := fun v _ => by
    rw [Set.ncard_eq_toFinset_card']
    exact hdeg v
  have hodd : {F.connectedComponentMk x, F.connectedComponentMk y} =
      {c : F.ConnectedComponent | Odd c.supp.ncard} :=
    Set.eq_of_subset_of_ncard_le (Set.pair_subset hox hoy) (by rw [h2, Set.ncard_pair hne])
  have hpart : ∀ c : F.ConnectedComponent, ∃ g : V → V, ∀ v ∈ c.supp, ¬(v = x ∨ v = y) →
      g v ∈ c.supp ∧ ¬(g v = x ∨ g v = y) ∧ g (g v) = v ∧ F.Adj v (g v) := by
    intro c
    -- the base `r` of the cycle of `c` is the special vertex of `c`, if there is one
    obtain ⟨r, hr, key⟩ : ∃ r ∈ c.supp, ∀ z ∈ c.supp, z = x ∨ z = y ↔ Odd c.supp.ncard ∧ z = r := by
      by_cases h : Odd c.supp.ncard
      · have : c ∈ ({F.connectedComponentMk x, F.connectedComponentMk y} : Set _) := hodd ▸ h
        rcases this with rfl | rfl
        · exact ⟨x, rfl, fun z hz => ⟨fun h' => ⟨h, h'.resolve_right fun e => hne (e ▸ hz).symm⟩,
            fun h' => .inl h'.2⟩⟩
        · exact ⟨y, rfl, fun z hz => ⟨fun h' => ⟨h, h'.resolve_left fun e => hne (e ▸ hz)⟩,
            fun h' => .inr h'.2⟩⟩
      · obtain ⟨r, hr⟩ := c.nonempty_supp
        refine ⟨r, hr, fun z hz => iff_of_false ?_ (h ·.1)⟩
        rintro (rfl | rfl)
        exacts [h (hz ▸ hox), h (hz ▸ hoy)]
    obtain ⟨p, hp, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hr
      (degree_pos_iff_nonempty.mp (by rw [hdeg]; omega))
    have hlen : c.supp.ncard = p.length := by rw [← IsCycle_ncard_verts hp, hverts]
    have hsupp : ∀ v, v ∈ c.supp ↔ v ∈ p.support := fun v => by rw [← hverts, p.mem_verts_toSubgraph]
    obtain ⟨g, hg⟩ := cycle_partner hp
    refine ⟨g, fun v hv h => ?_⟩
    rw [key v hv, hlen] at h
    obtain ⟨h1, h2, h3, h4⟩ := hg v ((hsupp v).mp hv) h
    have h1' := (hsupp _).mpr h1
    refine ⟨h1', ?_, h3, h4⟩
    rwa [key _ h1', hlen]
  choose g hg using hpart
  let f : V → V := fun v => if v = x then y else if v = y then x else g (F.connectedComponentMk v) v
  have hf : ∀ v, f (f v) = v ∧ G.Adj v (f v) ∧ (¬(v = x ∨ v = y) → F.Adj v (f v)) := by
    intro v
    by_cases h : v = x ∨ v = y
    · rcases h with rfl | rfl <;> simp [f, hxy.ne.symm, N.adj_sub hxy, (N.adj_sub hxy).symm]
    · obtain ⟨h1, h2, h3, h4⟩ := hg _ v rfl h
      have e : f v = g (F.connectedComponentMk v) v := by simp [f, not_or.mp h]
      refine ⟨?_, e ▸ (deleteEdges_adj.mp h4).1, fun _ => e ▸ h4⟩
      rw [e]
      simp [f, not_or.mp h2, (ConnectedComponent.mem_supp_iff _ _).mp h1, h3]
  let M₁ : G.Subgraph :=
    { verts := Set.univ
      Adj := fun v w => w = f v
      adj_sub := fun h => h ▸ (hf _).2.1
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun v w h => by rw [h, (hf v).1]⟩ }
  have hM₁ : M₁.IsPerfectMatching :=
    Subgraph.isPerfectMatching_iff.mpr fun v => ⟨f v, rfl, fun w h => h⟩
  obtain ⟨M₂, hM₂, havoid⟩ := plesnik hcub hbr {s(x, y)} (by simp)
  refine ⟨![N, M₁, M₂], fun i => by fin_cases i <;> simpa, fun e ⟨h0, h1, h2⟩ => ?_⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hb : b = f a := h1
    by_cases ha : a = x ∨ a = y
    · have e : s(a, b) = s(x, y) := by
        rcases ha with rfl | rfl <;> simp [hb, f, hxy.ne.symm, Sym2.eq_swap]
      rw [e] at h2
      exact havoid _ (Finset.mem_singleton_self _) h2
    · subst hb
      exact (deleteEdges_adj.mp ((hf a).2.2 ha)).2 h0

end
