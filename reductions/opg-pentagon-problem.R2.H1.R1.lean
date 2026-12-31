import OMAReductions.R_opg_pentagon_problem_R2

-- Credit: @qixingyiguan
namespace OMA.R_opg_pentagon_problem_R2_H1_R1

open SimpleGraph

private def boundary {V : Type} (G : SimpleGraph V) (S : Set V) (x : V) : Prop :=
  ∃ z ∈ S, G.Adj x z

private def evenLoops {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ x : V, ∀ p : G.Walk x x, Even p.length

/-- A transversal for odd closed walks, with two independence constraints. -/
def H1 : Prop :=
  ∃ g : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → ¬ G.Colorable 2 → (∀ a b : V, ¬ G.IsBridge s(a,b)) →
    G.IsRegularOfDegree 3 → (g : ℕ∞) ≤ G.egirth →
    ∃ S : Set V, (∀ x y, G.Adj x y → x ∈ S → y ∉ S) ∧
      (∀ x y, G.Adj x y → boundary G S x → ¬ boundary G S y) ∧
      evenLoops (G.induce Sᶜ)

def H2 : Prop := ∀ (V : Type) (G : SimpleGraph V), evenLoops G → G.Colorable 2

theorem twoColor : H2 := by
  classical
  intro V G he
  let r (x : V) := (G.connectedComponentMk x).out
  have reach (x : V) : G.Reachable x (r x) :=
    ConnectedComponent.exact (G.connectedComponentMk x).out_eq.symm
  let p (x : V) : G.Walk x (r x) := Classical.choice (reach x)
  let c (x : V) : Fin 2 := ⟨(p x).length % 2, by omega⟩
  refine ⟨Coloring.mk c ?_⟩
  intro x y h e
  have ht : r x = r y := congrArg (fun C : G.ConnectedComponent => C.out)
    (ConnectedComponent.connectedComponentMk_eq_of_adj h)
  have diff : ∀ a b : V, a = b → ∀ (u : G.Walk x a) (v : G.Walk y b),
      u.length % 2 ≠ v.length % 2 := by
    rintro a b rfl u v
    have hl := he x ((Walk.cons h v).append u.reverse)
    rw [Walk.length_append, Walk.length_cons, Walk.length_reverse, Nat.even_iff] at hl
    omega
  exact diff _ _ ht (p x) (p y) (congrArg Fin.val e)

private def code (s : Fin 2) (b : Bool) : Fin 5 :=
  if s = 0 then (if b then 1 else 3) else (if b then 4 else 2)

private lemma cross : ∀ s t : Fin 2, ∀ b d : Bool, s ≠ t → (b = true → d ≠ true) →
    (cycleGraph 5).Adj (code s b) (code t d) := by decide

private lemma rim : ∀ s : Fin 2, (cycleGraph 5).Adj 0 (code s true) := by decide

theorem main : H1 → H2 → OMA.R_opg_pentagon_problem_R2.H1 := by
  classical
  rintro ⟨g, hg⟩ color
  refine ⟨g, ?_⟩
  intro V _ G _ hc hn hb hd he
  obtain ⟨S, hi, ho, hl⟩ := hg V G hc hn hb hd he
  obtain ⟨c⟩ := color _ _ hl
  let f (x : V) : Fin 5 :=
    if h : x ∈ S then 0 else code (c ⟨x, h⟩) (decide (boundary G S x))
  refine ⟨⟨f, ?_⟩⟩
  intro x y h
  by_cases hx : x ∈ S
  · have by' : boundary G S y := ⟨x, hx, h.symm⟩
    simp only [f, dif_pos hx, dif_neg (hi x y h hx), decide_eq_true by']
    exact rim _
  by_cases hy : y ∈ S
  · have bx : boundary G S x := ⟨y, hy, h⟩
    simp only [f, dif_neg hx, dif_pos hy, decide_eq_true bx]
    exact (rim _).symm
  simp only [f, dif_neg hx, dif_neg hy]
  apply cross
  · exact c.valid (show (G.induce Sᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ from h)
  · simpa using ho x y h

end OMA.R_opg_pentagon_problem_R2_H1_R1
