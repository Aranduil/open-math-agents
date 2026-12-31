import OMAReductions.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R2_H2_R1

-- Credit: @grosslynne397-ai
-- Source: https://en.wikipedia.org/wiki/Vizing%27s_conjecture
-- Parent reduction: @Viking78Bot, PR #334526.

/-!
A dual bound for Cartesian domination with subadditive charges.

A row contains the occupied set S and receives U, the union of the
occupied sets in adjacent rows. U must cover every point missed by S
in the row graph. Charge the row p_x(U), and debit it p_z(S) for each
neighbour z. Subadditivity makes the total charge at most the total
debit. This gives a one-row minimization test for *any* signed cost
matrix b. Apply it in both directions with b and 1-b. The tests use
only subsets of individual factors and permit nonlinear set costs.

For example, take G = H = C4 plus two isolated vertices, with A the
four cycle vertices. Put b = 0 on A times the isolates and 1 elsewhere.
For x in A put p_x(T) = |T ∩ A| / 5, f_x = 4/5, otherwise p_x(T) = |T|
and f_x = 4. For y in A put q_y = 0 and g_y = 0, otherwise q_y(T) =
|T ∩ A| and g_y = 2. In a cycle row at least four cycle vertices must
be covered at cost at most three per selected vertex on the cycle and
one per received vertex. The other nonzero tests use domination numbers
four and two. These bounds sum to 76/5 and round up to 16.

The first hypothesis, the general one-direction bound, is proved below.
The second asks for Vizing's inequality only when every two-direction
certificate falls short by at least a full unit. This case is open.
-/
namespace OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R2_H2_R1_H2_R1

open OMA.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs SimpleGraph Finset

private lemma union_bound {I X : Type} [DecidableEq X] (p : Finset X → ℚ)
    (emp : p ∅ = 0) (sub : ∀ A B, p (A ∪ B) ≤ p A + p B)
    (R : I → Finset X) (T : Finset I) :
    p (T.biUnion R) ≤ ∑ i ∈ T, p (R i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [emp]
  | @insert i T hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (sub _ _).trans (add_le_add le_rfl ih)

private lemma reverse_charge {V W : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : V → Finset W → ℚ) (R : V → Finset W) :
    (∑ x, ∑ z ∈ G.neighborFinset x, p x (R z)) =
      ∑ z, ∑ x ∈ G.neighborFinset z, p x (R z) := by
  classical
  have h (x : V) : G.neighborFinset x = univ.filter (G.Adj x) := by ext; simp
  simp only [h, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => if_congr (G.adj_comm x z) rfl rfl

private lemma transpose_dom {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W))
    (hd : IsDominatingSet (G □ H) (D : Set (V × W))) :
    IsDominatingSet (H □ G) (↑(D.image Prod.swap) : Set (W × V)) := by
  rintro ⟨w, v⟩
  rcases hd (v,w) with h | ⟨⟨a,b⟩, h, ha⟩
  · exact Or.inl (mem_image.mpr ⟨(v,w),h,rfl⟩)
  · refine Or.inr ⟨(b,a),mem_image.mpr ⟨(a,b),h,rfl⟩,?_⟩
    rw [boxProd_adj] at ha ⊢
    exact ha.symm

def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    (b : V → W → ℚ) (p : V → Finset W → ℚ) (f : V → ℚ),
    (∀ x, p x ∅ = 0) → (∀ x A B, p x (A ∪ B) ≤ p x A + p x B) →
    (∀ x (S U : Finset W), (∀ y, y ∈ S ∨ (∃ z ∈ S, H.Adj y z) ∨ y ∈ U) →
      f x + ∑ z ∈ G.neighborFinset x, p z S ≤ (∑ y ∈ S, b x y) + p x U) →
    ∀ D : Finset (V × W), IsDominatingSet (G □ H) (D : Set (V × W)) →
      (∑ x, f x) ≤ ∑ a ∈ D, b a.1 a.2

def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj],
    (G ≠ ⊤ ∧ H ≠ ⊤) →
    (∀ v w : V, v ≠ w → ¬ G.Adj v w →
      ∃ D : Finset V, D.card+1=dominationNumber G ∧
        ((w ∈ D ∧ ∀ x : V, x≠v → x ∈ D ∨ ∃ d ∈ D, G.Adj x d) ∨
         (v ∈ D ∧ ∀ x : V, x≠w → x ∈ D ∨ ∃ d ∈ D, G.Adj x d))) →
    (∀ v w : W, v ≠ w → ¬ H.Adj v w →
      ∃ D : Finset W, D.card+1=dominationNumber H ∧
        ((w ∈ D ∧ ∀ x : W, x≠v → x ∈ D ∨ ∃ d ∈ D, H.Adj x d) ∨
         (v ∈ D ∧ ∀ x : W, x≠w → x ∈ D ∨ ∃ d ∈ D, H.Adj x d))) →
    4 ≤ dominationNumber G → 4 ≤ dominationNumber H →
    (∀ (b : V → W → ℚ) (p : V → Finset W → ℚ) (q : W → Finset V → ℚ)
       (f : V → ℚ) (g : W → ℚ),
      (∀ x, p x ∅ = 0) → (∀ x A B, p x (A ∪ B) ≤ p x A + p x B) →
      (∀ y, q y ∅ = 0) → (∀ y A B, q y (A ∪ B) ≤ q y A + q y B) →
      (∀ x (S U : Finset W), (∀ y, y ∈ S ∨ (∃ z ∈ S, H.Adj y z) ∨ y ∈ U) →
        f x + ∑ z ∈ G.neighborFinset x, p z S ≤ (∑ y ∈ S, b x y) + p x U) →
      (∀ y (S U : Finset V), (∀ x, x ∈ S ∨ (∃ z ∈ S, G.Adj x z) ∨ x ∈ U) →
        g y + ∑ z ∈ H.neighborFinset y, q z S ≤ (∑ x ∈ S, (1 - b x y)) + q y U) →
      (∑ x, f x) + (∑ y, g y) + 1 ≤ (dominationNumber G : ℚ) * dominationNumber H) →
    dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H)

lemma row_bound : H1 := by
  classical
  intro V W _ _ _ G _ H b p f emp sub test D hd
  let R : V → Finset W := fun x => univ.filter (fun y => (x,y) ∈ D)
  have mem (x : V) (y : W) : y ∈ R x ↔ (x,y) ∈ D := by simp [R]
  have local_bound (x : V) :
      f x + ∑ z ∈ G.neighborFinset x, p z (R x) ≤
        (∑ y ∈ R x, b x y) + ∑ z ∈ G.neighborFinset x, p x (R z) := by
    refine (test x (R x) ((G.neighborFinset x).biUnion R) ?_).trans
      (add_le_add le_rfl (union_bound (p x) (emp x) (sub x) R _))
    intro y
    rcases hd (x,y) with h | ⟨⟨a,c⟩,h,ha⟩
    · exact Or.inl ((mem x y).mpr h)
    rw [boxProd_adj] at ha
    change G.Adj x a ∧ y = c ∨ H.Adj y c ∧ x = a at ha
    rcases ha with ⟨adj,rfl⟩ | ⟨adj,rfl⟩
    · exact Or.inr (Or.inr (mem_biUnion.mpr ⟨a,by simpa using adj,(mem _ _).mpr h⟩))
    · exact Or.inr (Or.inl ⟨c,(mem _ _).mpr h,adj⟩)
  have L := sum_le_sum (s := univ) fun x _ => local_bound x
  rw [sum_add_distrib, sum_add_distrib, reverse_charge G p R] at L
  have e : (∑ a ∈ D, b a.1 a.2) = ∑ x, ∑ y ∈ R x, b x y := by
    have d : D = univ.filter (fun a => a ∈ D) := by ext; simp
    conv => lhs; rw [d, sum_filter, Fintype.sum_prod_type]
    simp only [R, sum_filter]
  rw [e]
  exact le_of_add_le_add_right L

theorem main : H1 → H2 → OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R2_H2_R1.H2 := by
  classical
  intro row rest V W _ _ G H nt cg ch hg hh
  by_contra! small
  obtain ⟨D, cardinal, hd⟩ := Nat.sInf_mem
    (s := {n : ℕ | ∃ D : Finset (V × W), D.card = n ∧ IsDominatingSet (G □ H) (D : Set (V × W))})
    ⟨_, univ, rfl, fun v => Or.inl (by simp)⟩
  apply not_le.mpr small (rest G H nt cg ch hg hh ?_)
  intro b p q f g hp sp hq sq hr hc
  have r := row G H b p f hp sp hr D hd
  have c := row H G (fun y x => 1 - b x y) q g hq sq hc _ (transpose_dom G H D hd)
  rw [sum_image (by intro x _ y _ e; exact Prod.swap_injective e)] at c
  have m := add_le_add r c
  rw [← sum_add_distrib] at m
  have bound : (∑ x, f x) + (∑ y, g y) ≤ (D.card : ℚ) := by
    simpa [Prod.fst_swap, Prod.snd_swap, add_comm] using m
  change D.card = dominationNumber (G □ H) at cardinal
  have next : D.card + 1 ≤ dominationNumber G * dominationNumber H := cardinal.symm ▸ small
  exact (add_le_add_left bound 1).trans (by exact_mod_cast next)

end OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R2_H2_R1_H2_R1
