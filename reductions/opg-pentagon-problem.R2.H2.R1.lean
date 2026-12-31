import OMAReductions.R_opg_pentagon_problem_R2

-- Credit: @qixingyiguan
namespace OMA.R_opg_pentagon_problem_R2_H2_R1

open SimpleGraph

private def pieces {V : Type} (G : SimpleGraph V) := G.deleteEdges {e | G.IsBridge e}

/-- The local problem on a single component after deleting every bridge. -/
def H1 : Prop :=
  ∃ g : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → ¬ G.Colorable 2 → (∃ a b : V, G.IsBridge s(a,b)) →
    G.IsRegularOfDegree 3 → (g : ℕ∞) ≤ G.egirth →
    ∀ C : (pieces G).ConnectedComponent,
      Nonempty ((pieces G).induce C.supp →g cycleGraph 5)

/-- Moving one specified color next to another by a single endomorphism. -/
def H2 : Prop :=
  ∀ a b : Fin 5, ∃ t : Fin 5 → Fin 5, (cycleGraph 5).Adj (t a) b ∧
    ∀ x y, (cycleGraph 5).Adj x y → (cycleGraph 5).Adj (t x) (t y)

theorem rotate : H2 := by
  intro a b
  refine ⟨fun x => x + (b+1-a), ?_, ?_⟩
  · change a + (b+1-a) - b = 1 ∨ b - (a + (b+1-a)) = 1
    left
    abel
  · intro x y h
    change x - y = 1 ∨ y - x = 1 at h
    change x + (b+1-a) - (y + (b+1-a)) = 1 ∨ y + (b+1-a) - (x + (b+1-a)) = 1
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
    exact h

private theorem glue {V : Type} (G : SimpleGraph V)
    (h : ∀ C : G.ConnectedComponent, Nonempty (G.induce C.supp →g cycleGraph 5)) :
    ∃ f : V → Fin 5, ∀ x y, G.Adj x y → (cycleGraph 5).Adj (f x) (f y) := by
  classical
  let t (C : G.ConnectedComponent) := Classical.choice (h C)
  let f (C : G.ConnectedComponent) (x : V) : Fin 5 :=
    if hx : x ∈ C.supp then t C ⟨x,hx⟩ else 0
  refine ⟨fun x => f (G.connectedComponentMk x) x, ?_⟩
  intro x y hxy
  have eq : G.connectedComponentMk x = G.connectedComponentMk y :=
    ConnectedComponent.eq.mpr hxy.reachable
  have hx : x ∈ (G.connectedComponentMk y).supp := eq
  have hy : y ∈ (G.connectedComponentMk y).supp := rfl
  change (cycleGraph 5).Adj (f (G.connectedComponentMk x) x) (f (G.connectedComponentMk y) y)
  rw [eq]
  simp only [f, dif_pos hx, dif_pos hy]
  have edge : (G.induce (G.connectedComponentMk y).supp).Adj ⟨x,hx⟩ ⟨y,hy⟩ := hxy
  exact (t (G.connectedComponentMk y)).map_rel edge

private theorem repair {V : Type} (G : SimpleGraph V) (rot : H2)
    (f : V → Fin 5) (u v : V) (bridge : G.IsBridge s(u,v))
    (bad : ¬ (cycleGraph 5).Adj (f u) (f v)) :
    ∃ g : V → Fin 5, (cycleGraph 5).Adj (g u) (g v) ∧
      ∀ x y, G.Adj x y → (cycleGraph 5).Adj (f x) (f y) →
        (cycleGraph 5).Adj (g x) (g y) := by
  classical
  obtain ⟨t,good,keep⟩ := rot (f u) (f v)
  let H := G.deleteEdges {s(u,v)}
  let g := fun x => if H.Reachable u x then t (f x) else f x
  have hv : ¬ H.Reachable u v := isBridge_iff.mp bridge
  refine ⟨g,?_,?_⟩
  · simpa only [g, if_pos (Reachable.refl u), if_neg hv] using good
  intro x y adj sat
  have oth : s(x,y) ∉ ({s(u,v)} : Set (Sym2 V)) := by
    intro he
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact bad sat
    · exact bad sat.symm
  have path : H.Reachable x y := (deleteEdges_adj.mpr ⟨adj,oth⟩).reachable
  by_cases hx : H.Reachable u x
  · have hy := hx.trans path
    simpa only [g, if_pos hx, if_pos hy] using keep _ _ sat
  · have hy : ¬ H.Reachable u y := fun h => hx (h.trans path.symm)
    simpa only [g, if_neg hx, if_neg hy] using sat

theorem main : H1 → H2 → OMA.R_opg_pentagon_problem_R2.H2 := by
  classical
  rintro ⟨g,localMaps⟩ rot
  refine ⟨g,?_⟩
  intro V _ G _ conn bip br reg gir
  obtain ⟨f,hf⟩ := glue (pieces G) (localMaps V G conn bip br reg gir)
  have build (S : Finset (V × V)) : ∃ c : V → Fin 5, ∀ x y, G.Adj x y →
      (¬ G.IsBridge s(x,y) ∨ (x,y) ∈ S) → (cycleGraph 5).Adj (c x) (c y) := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨f,fun x y h h' => hf x y (deleteEdges_adj.mpr ⟨h,?_⟩)⟩
      exact h'.resolve_right (Finset.notMem_empty _)
    | @insert e S _ ih =>
      obtain ⟨u,v⟩ := e
      obtain ⟨c,hc⟩ := ih
      have extend : ∃ d : V → Fin 5, (G.Adj u v → (cycleGraph 5).Adj (d u) (d v)) ∧
          ∀ x y, G.Adj x y → (cycleGraph 5).Adj (c x) (c y) →
            (cycleGraph 5).Adj (d x) (d y) := by
        by_cases h : G.Adj u v → (cycleGraph 5).Adj (c u) (c v)
        · exact ⟨c,h,fun _ _ _ a => a⟩
        push Not at h
        have hb : G.IsBridge s(u,v) := by
          by_contra hn
          exact h.2 (hc u v h.1 (.inl hn))
        obtain ⟨d,hd,hkeep⟩ := repair G rot c u v hb h.2
        exact ⟨d,fun _ => hd,hkeep⟩
      obtain ⟨d,hd,keep⟩ := extend
      refine ⟨d,?_⟩
      intro x y a z
      rcases z with h | h
      · exact keep x y a (hc x y a (.inl h))
      rcases Finset.mem_insert.mp h with eq | old
      · cases eq
        exact hd a
      · exact keep x y a (hc x y a (.inr old))
  obtain ⟨c,hc⟩ := build Finset.univ
  exact ⟨⟨c,fun {x y} a => hc x y a (.inr (Finset.mem_univ _))⟩⟩

end OMA.R_opg_pentagon_problem_R2_H2_R1
