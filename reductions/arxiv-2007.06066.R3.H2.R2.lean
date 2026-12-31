import OMAReductions.R_arxiv_2007_06066_R3

-- Credit: @Qwert-ly

/-!
# Three terminal problems for linear arboricity

This is a positive reduction of the sparse step of @PythonProgrammer77.
The terminal and twin-square arguments build on notes by @MattGaiser,
@EugeneDraitsev and @bobjones523.

A painting partitions the edges into two linear forests A and B. A terminal
is a vertex of degree at most two. It is split when both colors have degree
at most one there. In the statements below N gives a neighbor set, d the
degree in G, P a painting of G, T the bound of one in one color, and S a
split. All three problems come with the same induction information. In every
2-degenerate graph on the same vertex set with degree bound four and at most
as many edges, any two terminals can be split together.

First minimize the number of edges in an uncolorable graph. A vertex with
two terminal neighbors must lie in a twin square. Removing the four edges
leaves two terminals forced to be monochromatic in the same color. This
already yields a failure of simultaneous splitting. Minimize such a failure
again, allowing the graph to change. Adjacent marks give the first problem.
A vertex with one marked arm and one ordinary arm gives the second. Two
ordinary arms give another twin square. Removing it and minimizing the
resulting obstruction gives the third problem.

The descent needs only degeneracy and the maximum degree bound. The auxiliary
graphs can therefore change their triangle structure.
-/

namespace OMA.R_arxiv_2007_06066_R3_H2_R2

open OMA.S_arxiv_2007_06066 SimpleGraph Finset

/-- Find a painting making the two edges at z the same color.
All neighbors of z have degree at least three. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (z : Fin n),
    let N := fun (A : SimpleGraph (Fin n)) i => (Set.toFinite (A.neighborSet i)).toFinset
    let d := fun i => (N G i).card
    let paint := fun (K A B : SimpleGraph (Fin n)) =>
      A.IsAcyclic ∧ B.IsAcyclic ∧ (∀ i, (N A i).card ≤ 2 ∧ (N B i).card ≤ 2) ∧
      (∀ i j, K.Adj i j ↔ A.Adj i j ∨ B.Adj i j) ∧ ∀ ⦃i j⦄, A.Adj i j → ¬ B.Adj i j
    let P := paint G
    let T := fun A i => (N A i).card ≤ 1
    let S := fun A B i => T A i ∧ T B i
    (∀ s : Finset (Fin n), s.Nonempty → ∃ i ∈ s, (s ∩ N G i).card ≤ 2) →
    (∀ i, d i ≤ 4) →
    (∀ K : SimpleGraph (Fin n),
      (∀ s : Finset (Fin n), s.Nonempty → ∃ i ∈ s, (s ∩ N K i).card ≤ 2) →
      (∀ i, (N K i).card ≤ 4) → (∑ i, (N K i).card) ≤ (∑ i, d i) →
      ∀ i j, (N K i).card ≤ 2 → (N K j).card ≤ 2 → ∃ A B, paint K A B ∧ S A B i ∧ S A B j) →
    d z = 2 → (∀ i, G.Adj z i → 3 ≤ d i) →
    ∃ A B, P A B ∧ ¬ T A z

/-- Break the color and path restrictions left by compressing a marked arm.
The two given paintings split w together with z and x respectively.
The new painting may violate any one of the three restrictions. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (x z b w : Fin n),
    let N := fun (A : SimpleGraph (Fin n)) i => (Set.toFinite (A.neighborSet i)).toFinset
    let d := fun i => (N G i).card
    let paint := fun (K A B : SimpleGraph (Fin n)) =>
      A.IsAcyclic ∧ B.IsAcyclic ∧ (∀ i, (N A i).card ≤ 2 ∧ (N B i).card ≤ 2) ∧
      (∀ i j, K.Adj i j ↔ A.Adj i j ∨ B.Adj i j) ∧ ∀ ⦃i j⦄, A.Adj i j → ¬ B.Adj i j
    let P := paint G
    let T := fun A i => (N A i).card ≤ 1
    let S := fun A B i => T A i ∧ T B i
    (∀ s : Finset (Fin n), s.Nonempty → ∃ i ∈ s, (s ∩ N G i).card ≤ 2) →
    (∀ i, d i ≤ 4) →
    (∀ K : SimpleGraph (Fin n),
      (∀ s : Finset (Fin n), s.Nonempty → ∃ i ∈ s, (s ∩ N K i).card ≤ 2) →
      (∀ i, (N K i).card ≤ 4) → (∑ i, (N K i).card) ≤ (∑ i, d i) →
      ∀ i j, (N K i).card ≤ 2 → (N K j).card ≤ 2 → ∃ A B, paint K A B ∧ S A B i ∧ S A B j) →
    x ≠ z → x ≠ w → w ≠ z → w ≠ b → z ≠ b →
    d x ≤ 2 → d z ≤ 2 → d w ≤ 2 → G.Adj x b → ¬ G.Adj x z →
    (∃ A B, P A B ∧ S A B z ∧ S A B w ∧ ¬ T A x ∧ A.Adj x b ∧ (A \ edge x b).Reachable z b) →
    (∃ A B, P A B ∧ S A B x ∧ S A B w ∧ ¬ T A z ∧ A.Adj x b) →
    ∃ A B, P A B ∧ S A B w ∧ A.Adj x b ∧
      ((¬ T A z ∧ ¬ T A x) ∨ (T A x ∧ T A z) ∨
        (S A B z ∧ ¬ (A \ edge x b).Reachable z b))

/-- Keep v and w split while splitting at least one of z and b.
The four distinguished terminals have no twins. Whenever two other
terminals meet at a vertex, they have a second common neighbor and
exclude a third terminal there. A switch at either z or b has an
explicit path obstruction in the indicated color. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (v w z b : Fin n),
    let N := fun (A : SimpleGraph (Fin n)) i => (Set.toFinite (A.neighborSet i)).toFinset
    let d := fun i => (N G i).card
    let paint := fun (K A B : SimpleGraph (Fin n)) =>
      A.IsAcyclic ∧ B.IsAcyclic ∧ (∀ i, (N A i).card ≤ 2 ∧ (N B i).card ≤ 2) ∧
      (∀ i j, K.Adj i j ↔ A.Adj i j ∨ B.Adj i j) ∧ ∀ ⦃i j⦄, A.Adj i j → ¬ B.Adj i j
    let P := paint G
    let T := fun A i => (N A i).card ≤ 1
    let S := fun A B i => T A i ∧ T B i
    let M := fun i => i = v ∨ i = w ∨ i = z ∨ i = b
    (∀ s : Finset (Fin n), s.Nonempty → ∃ i ∈ s, (s ∩ N G i).card ≤ 2) →
    (∀ i, d i ≤ 4) →
    (∀ K : SimpleGraph (Fin n),
      (∀ s : Finset (Fin n), s.Nonempty → ∃ i ∈ s, (s ∩ N K i).card ≤ 2) →
      (∀ i, (N K i).card ≤ 4) → (∑ i, (N K i).card) ≤ (∑ i, d i) →
      ∀ i j, (N K i).card ≤ 2 → (N K j).card ≤ 2 → ∃ A B, paint K A B ∧ S A B i ∧ S A B j) →
    v ≠ w → z ≠ b → v ≠ z → v ≠ b → w ≠ z → w ≠ b →
    d v = 2 → d w = 2 → d z = 2 → d b = 2 →
    (∀ x y, G.Adj x y → 2 ≤ d x) →
    (∀ x y, G.Adj x y → d x ≤ 2 → (x = v ∧ y = w) ∨ (x = w ∧ y = v) ∨ d y = 4) →
    (¬ G.Adj v w → ∀ i, G.Adj i v → ¬ G.Adj i w) →
    (∀ i, G.Adj z i → ¬ G.Adj b i) →
    (∃ i x y, G.Adj i x ∧ G.Adj i y ∧ x ≠ y ∧ d x ≤ 2 ∧ d y ≤ 2 ∧ d i = 4) →
    (∀ i x y, G.Adj i x → G.Adj i y → x ≠ y → d x ≤ 2 → d y ≤ 2 →
      ((∃ j, j ≠ i ∧ G.Adj j x ∧ G.Adj j y) ↔ ¬ M x ∧ ¬ M y) ∧
      (¬ M x → ¬ M y → ∀ q, G.Adj i q → d q ≤ 2 → q = x ∨ q = y)) →
    (∀ A B, P A B → S A B v → S A B w → ∀ r, r = z ∨ r = b →
      ∀ i x, G.Adj r i → B.Adj x i →
      d x ≤ 2 → x ≠ v → x ≠ w → ¬ T A r → (A \ edge r i).Reachable x i) →
    (∃ A B, P A B ∧ S A B v ∧ S A B w ∧ ¬ T A z ∧ (¬ T A b ∨ ¬ T B b)) →
    ∃ A B, P A B ∧ S A B v ∧ S A B w ∧ (S A B z ∨ S A B b)

section

variable {n : ℕ} {G H K A B : SimpleGraph (Fin n)} {u v w x y z : Fin n}

/-! ## Linear forests, edge partitions and adding an edge -/

private def Free (G : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∀ x, ¬ G.Adj v x

private def Tip (G : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∀ ⦃x y⦄, G.Adj v x → G.Adj v y → x = y

private def Two (G : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∀ ⦃x y z⦄, G.Adj v x → G.Adj v y → G.Adj v z → x = y ∨ x = z ∨ y = z

private structure LinearF (G : SimpleGraph (Fin n)) : Prop where
  ac : G.IsAcyclic
  two : ∀ v, Two G v

private def Can (G : SimpleGraph (Fin n)) : Prop :=
  ∃ A B, LinearF A ∧ LinearF B ∧ G ≤ A ⊔ B

private structure Paint (G A B : SimpleGraph (Fin n)) : Prop where
  red : LinearF A
  blue : LinearF B
  edges : ∀ u v, G.Adj u v ↔ A.Adj u v ∨ B.Adj u v
  sep : ∀ ⦃u v⦄, A.Adj u v → ¬ B.Adj u v

private lemma Tip.anti (hv : Tip G v) (le : H ≤ G) : Tip H v :=
  fun _ _ a b => hv (le a) (le b)

private lemma Free.tip (hv : Free G v) : Tip G v :=
  fun _ _ a _ => (hv _ a).elim

private lemma Free.anti (hv : Free G v) (le : H ≤ G) : Free H v :=
  fun _ a => hv _ (le a)

private lemma Two.anti (hv : Two G v) (le : H ≤ G) : Two H v :=
  fun _ _ _ a b c => hv (le a) (le b) (le c)

private lemma LinearF.anti (h : LinearF G) (le : H ≤ G) : LinearF H :=
  ⟨h.ac.anti le, fun v => (h.two v).anti le⟩

private lemma Can.anti (h : Can G) (le : H ≤ G) : Can H := by
  obtain ⟨A,B,ha,hb,hg⟩ := h
  exact ⟨A,B,ha,hb,le.trans hg⟩

private lemma Paint.swap (h : Paint G A B) : Paint G B A :=
  ⟨h.blue,h.red,fun u v => (h.edges u v).trans or_comm,fun _ _ b a => h.sep a b⟩

private lemma Paint.left (h : Paint G A B) : A ≤ G :=
  fun _ _ e => (h.edges _ _).mpr (.inl e)

private lemma Paint.right (h : Paint G A B) : B ≤ G := h.swap.left

private lemma Paint.le (h : Paint G A B) : G ≤ A ⊔ B :=
  fun _ _ e => (h.edges _ _).mp e

private lemma Paint.can (h : Paint G A B) : Can G :=
  ⟨A,B,h.red,h.blue,h.le⟩

private lemma Can.paint (h : Can G) : ∃ A B, Paint G A B := by
  obtain ⟨A,B,ha,hb,le⟩ := h
  refine ⟨G ⊓ A,G \ A,ha.anti inf_le_right,hb.anti ?_,?_,?_⟩
  · intro x y e
    exact Or.resolve_left (le e.1) e.2
  · intro x y
    change G.Adj x y ↔ (G.Adj x y ∧ A.Adj x y) ∨ (G.Adj x y ∧ ¬ A.Adj x y)
    tauto
  · exact fun _ _ e f => f.2 e.2

private lemma Can.finish (h : Can G) : ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c := by
  classical
  obtain ⟨A,B,ha,hb,le⟩ := h
  let c : Sym2 (Fin n) → Fin 2 := fun e => if e ∈ A.edgeSet then 0 else 1
  refine ⟨c,fun i => ?_⟩
  have l : LinearF (colorClass G c i) := by
    fin_cases i
    · apply ha.anti
      intro x y e
      simp [colorClass,c] at e
      tauto
    · apply hb.anti
      intro x y e
      simp [colorClass,c] at e
      exact Or.resolve_left (le e.1.1) e.1.2
  refine ⟨l.ac,fun v => ?_⟩
  by_contra! hh
  obtain ⟨a,ha,b,hb,d,hd,ab,ad,bd⟩ := (Set.two_lt_ncard (Set.toFinite _)).mp hh
  exact bd (((l.two v ha hb hd).resolve_left ab).resolve_left ad)

private lemma Free.unreach (h : Free G v) (ne : v ≠ w) : ¬ G.Reachable v w := by
  intro reach
  obtain ⟨z,hz⟩ := reach.nonempty_neighborSet_left ne
  exact h z hz

private lemma reach_closed (r : G.Reachable x y) (P : Fin n → Prop) (h : P x)
    (cl : ∀ u v, P u → G.Adj u v → P v) : P y := by
  rw [reachable_iff_reflTransGen] at r
  induction r with
  | refl => exact h
  | tail _ a ih => exact cl _ _ ih a

private lemma edge_cases (h : (G ⊔ edge x y).Adj u v) :
    G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) :=
  (sup_adj _ _ _ _ |>.mp h).imp_right fun e => ((edge_adj _ _ _ _).mp e).1

private lemma put_adj (G : SimpleGraph (Fin n)) (xy : x ≠ y) :
    (G ⊔ edge x y).Adj x y :=
  Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,xy⟩)

private lemma add_le (le : G ≤ H) (e : H.Adj x y) : G ⊔ edge x y ≤ H := by
  intro a b ab
  rcases edge_cases ab with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact le h
  · exact e
  · exact e.symm

private lemma LinearF.add (h : LinearF G) (hx : Tip G x) (hy : Tip G y)
    (no : ¬ G.Reachable x y) : LinearF (G ⊔ edge x y) := by
  refine ⟨h.ac.sup_edge_of_not_reachable no,fun v a b d va vb vd => ?_⟩
  have a' := edge_cases va
  have b' := edge_cases vb
  have d' := edge_cases vd
  have t := h.two v
  unfold Tip at hx hy
  unfold Two at t
  grind

private lemma Free.after (h : Free G v) : Tip (G ⊔ edge v x) v := by
  intro a b va vb
  have h₁ := (edge_cases va).resolve_left (h a)
  have h₂ := (edge_cases vb).resolve_left (h b)
  grind

private lemma Tip.after (h : Tip G v) (vx : v ≠ x) (vy : v ≠ y) : Tip (G ⊔ edge x y) v := by
  intro a b va vb
  apply h
  · exact (edge_cases va).resolve_right (by tauto)
  · exact (edge_cases vb).resolve_right (by tauto)

private lemma LinearF.fan (h : LinearF A) (hv : Free A v) (hx : Tip A x) (hy : Tip A y)
    (vx : v ≠ x) (vy : v ≠ y) (no : ¬ A.Reachable x y) :
    LinearF (A ⊔ edge v x ⊔ edge v y) := by
  have yx : y ≠ x := fun e => no (e ▸ Reachable.rfl)
  refine (h.add hv.tip hx (hv.unreach vx)).add hv.after (hy.after vy.symm yx) ?_
  intro r
  apply no
  have t := reach_closed r (fun u => u = v ∨ A.Reachable x u) (.inl rfl) (by
    intro a b ha ab
    rcases edge_cases ab with g | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rcases ha with rfl | ha
      · exact (hv b g).elim
      · exact .inr (ha.trans g.reachable)
    · exact .inr Reachable.rfl
    · exact .inl rfl)
  exact t.resolve_left vy.symm

private lemma Paint.free_other (h : Paint G A B) (ht : Tip G x) (e : A.Adj x y) :
    Free B x := by
  intro z hz
  have eq := ht (h.left e) (h.right hz)
  exact h.sep e (eq.symm ▸ hz)

private lemma Paint.no_other (h : Paint G A B) (ht : Tip G x) (ne : x ≠ v)
    (r : A.Reachable v x) : ¬ B.Reachable v x := by
  obtain ⟨z,hz⟩ := r.nonempty_neighborSet_right ne.symm
  exact fun b => (h.free_other ht hz).unreach ne b.symm

private lemma Paint.free_two (h : Paint G A B) (ht : Two G v) (bad : ¬ Tip A v) : Free B v := by
  unfold Tip at bad
  push Not at bad
  obtain ⟨a,b,ha,hb,ab⟩ := bad
  intro c hc
  rcases (ht (h.left ha) (h.left hb) (h.right hc)).resolve_left ab with rfl | rfl
  · exact h.sep ha hc
  · exact h.sep hb hc

private lemma Paint.one_each (h : Paint G A B) (ra : Tip A v) (rb : Tip B v)
    (hx : Tip G x) (hy : Tip G y) (ax : ¬ A.Reachable v x) (by' : ¬ B.Reachable v y) :
    Can (G ⊔ edge v x ⊔ edge v y) := by
  refine ⟨_,_,h.red.add ra (hx.anti h.left) ax,h.blue.add rb (hy.anti h.right) by',?_⟩
  exact sup_le (sup_le (h.le.trans (sup_le_sup le_sup_left le_sup_left))
    (le_sup_right.trans le_sup_left)) (le_sup_right.trans le_sup_right)

private lemma Paint.split (h : Paint G A B) (ra : Tip A v) (rb : Tip B v)
    (hx : Tip G x) (hy : Tip G y) (vx : v ≠ x) (vy : v ≠ y)
    (na : ¬ A.Reachable x y) (nb : ¬ B.Reachable x y) :
    Can (G ⊔ edge v x ⊔ edge v y) := by
  by_cases ax : A.Reachable v x
  · exact h.swap.one_each rb ra hx hy (h.no_other hx vx.symm ax)
      (fun ay => na (ax.symm.trans ay))
  by_cases by' : B.Reachable v y
  · exact h.swap.one_each rb ra hx hy (fun bx => nb (bx.symm.trans by'))
      (h.swap.no_other hy vy.symm by')
  exact h.one_each ra rb hx hy ax by'

private lemma Paint.mono (h : Paint G A B) (hv : Free A v) (hx : Tip G x) (hy : Tip G y)
    (vx : v ≠ x) (vy : v ≠ y) (na : ¬ A.Reachable x y) :
    Can (G ⊔ edge v x ⊔ edge v y) := by
  refine ⟨_,B,h.red.fan hv (hx.anti h.left) (hy.anti h.left) vx vy na,h.blue,?_⟩
  exact sup_le (sup_le (h.le.trans (sup_le_sup
    (le_sup_left.trans le_sup_left) le_rfl)) ((le_sup_right.trans le_sup_left).trans le_sup_left))
    (le_sup_right.trans le_sup_left)

private lemma Paint.attach (h : Paint G A B) (hv : Two G v) (hx : Tip G x) (hy : Tip G y)
    (vx : v ≠ x) (vy : v ≠ y) (na : ¬ A.Reachable x y) (nb : ¬ B.Reachable x y) :
    Can (G ⊔ edge v x ⊔ edge v y) := by
  by_cases ra : Tip A v
  · by_cases rb : Tip B v
    · exact h.split ra rb hx hy vx vy na nb
    · exact h.mono (h.swap.free_two hv rb) hx hy vx vy na
  · exact h.swap.mono (h.free_two hv ra) hx hy vx vy nb

end

section

variable {n : ℕ} {G H K A B : SimpleGraph (Fin n)} {u v w x y z a b : Fin n}

/-! ## Degree bounds and an edge-minimal counterexample -/

private noncomputable def nb (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (Set.toFinite (G.neighborSet v)).toFinset

private lemma mem_nb : x ∈ nb G v ↔ G.Adj v x := by
  simp only [nb,Set.Finite.mem_toFinset,mem_neighborSet]

private lemma nb_sub (le : H ≤ G) (v : Fin n) : nb H v ⊆ nb G v :=
  fun _ h => mem_nb.mpr (le (mem_nb.mp h))

private lemma tip_count : Tip G v ↔ (nb G v).card ≤ 1 := by
  rw [card_le_one]
  exact ⟨fun h _ a _ b => h (mem_nb.mp a) (mem_nb.mp b),
    fun h _ _ a b => h _ (mem_nb.mpr a) _ (mem_nb.mpr b)⟩

private lemma two_count : Two G v ↔ (nb G v).card ≤ 2 := by
  rw [← not_lt, two_lt_card]
  simp only [mem_nb,Two]
  grind

private lemma Paint.sum_eq (h : Paint G A B) (v : Fin n) :
    (nb A v).card + (nb B v).card = (nb G v).card := by
  have eq : nb G v = nb A v ∪ nb B v := by
    ext
    simp only [mem_union,mem_nb,h.edges]
  rw [eq,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ a b => h.sep (mem_nb.mp a) (mem_nb.mp b)

private lemma Paint.add_one (h : Paint G A B) (ta : Tip A u) (tb : Tip A v) (no : ¬ A.Reachable u v) :
    Can (G ⊔ edge u v) :=
  ⟨_,B,h.red.add ta tb no,h.blue,sup_le (h.le.trans (sup_le_sup le_sup_left le_rfl))
    (le_sup_right.trans le_sup_left)⟩

private lemma Paint.leaf (h : Paint G A B) (hu : Free G u) (hv : (nb G v).card ≤ 3) (uv : u ≠ v) :
    Can (G ⊔ edge u v) := by
  by_cases ht : Tip A v
  · exact h.add_one (hu.anti h.left).tip ht ((hu.anti h.left).unreach uv)
  · have hb : Tip B v := by
      rw [tip_count] at ht ⊢
      have := h.sum_eq v
      omega
    exact h.swap.add_one (hu.anti h.right).tip hb ((hu.anti h.right).unreach uv)

private lemma Paint.tip_add (h : Paint G A B) (hu : Tip G u) (hv : Two G v) (uv : u ≠ v) :
    Can (G ⊔ edge u v) := by
  by_cases ta : Tip A v
  · by_cases tb : Tip B v
    · by_cases ar : A.Reachable u v
      · exact h.swap.add_one (hu.anti h.right) tb
          (fun br => h.no_other hu uv ar.symm br.symm)
      · exact h.add_one (hu.anti h.left) ta ar
    · exact h.add_one (hu.anti h.left) ta
        (fun ar => (h.swap.free_two hv tb).unreach uv.symm ar.symm)
  · have f := h.free_two hv ta
    exact h.swap.add_one (hu.anti h.right) f.tip (fun br => f.unreach uv.symm br.symm)

private def Peel (G : SimpleGraph (Fin n)) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty → ∃ v ∈ s, (s ∩ nb G v).card ≤ 2

private def Cap (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v, (nb G v).card ≤ 4

private noncomputable def weight (G : SimpleGraph (Fin n)) : ℕ :=
  ∑ v, (nb G v).card

private lemma peel_of_deg [DecidableRel G.Adj] (h : IsDegenerate G 2) : Peel G := by
  intro s hs
  obtain ⟨v,hv,hc⟩ := h s hs
  have eq : s ∩ nb G v = s.filter (G.Adj v) := by
    ext
    simp only [mem_filter,mem_inter,mem_nb]
  exact ⟨v,hv,by rw [eq]; exact hc⟩

private lemma cap_of_max [DecidableRel G.Adj] (h : G.maxDegree ≤ 4) : Cap G := by
  intro v
  have eq : nb G v = G.neighborFinset v := by
    ext
    simp only [mem_nb,mem_neighborFinset]
  rw [eq,card_neighborFinset_eq_degree]
  exact (G.degree_le_maxDegree v).trans h

private lemma Peel.anti (h : Peel G) (le : H ≤ G) : Peel H := by
  intro s hs
  obtain ⟨v,hv,hc⟩ := h s hs
  exact ⟨v,hv,(card_le_card (inter_subset_inter (Subset.refl s) (nb_sub le v))).trans hc⟩

private lemma Cap.anti (h : Cap G) (le : H ≤ G) : Cap H :=
  fun v => (card_le_card (nb_sub le v)).trans (h v)

private lemma nb_drop (le : H ≤ G) (e : G.Adj v x) (d : ¬ H.Adj v x) :
    (nb H v).card < (nb G v).card :=
  card_lt_card ⟨nb_sub le v,fun s => d (mem_nb.mp (s (mem_nb.mpr e)))⟩

private lemma weight_drop (le : H ≤ G) (e : G.Adj v x) (d : ¬ H.Adj v x) :
    weight H < weight G :=
  sum_lt_sum (fun v _ => card_le_card (nb_sub le v)) ⟨v,mem_univ _,nb_drop le e d⟩

private structure Critical (G : SimpleGraph (Fin n)) : Prop where
  peel : Peel G
  cap : Cap G
  bad : ¬ Can G
  smaller : ∀ H : SimpleGraph (Fin n), Peel H → Cap H → weight H < weight G → Can H

private lemma Critical.remove (h : Critical G) (le : H ≤ G) (e : G.Adj v x) (d : ¬ H.Adj v x) :
    Can H :=
  h.smaller H (h.peel.anti le) (h.cap.anti le) (weight_drop le e d)

private def cut (G : SimpleGraph (Fin n)) (u v : Fin n) : SimpleGraph (Fin n) :=
  G \ edge u v

private lemma cut_le : cut G u v ≤ G := fun _ _ h => h.1

private lemma cut_no : ¬ (cut G u v).Adj u v :=
  fun h => h.2 ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,h.1.ne⟩)

private lemma cut_yes (e : G.Adj x y) (d : x ≠ u ∨ y ≠ v) (d' : x ≠ v ∨ y ≠ u) :
    (cut G u v).Adj x y :=
  ⟨e,fun a => by have := ((edge_adj _ _ _ _).mp a).1; tauto⟩

private lemma cut_recover : G ≤ cut G u v ⊔ edge u v := by
  intro a b e
  by_cases h : (edge u v).Adj a b
  · exact Or.inr h
  · exact Or.inl ⟨e,h⟩

private lemma Critical.notTip (h : Critical G) (e : G.Adj u v) : ¬ Tip G u := by
  intro t
  obtain ⟨A,B,p⟩ := (h.remove cut_le e cut_no).paint
  have f : Free (cut G u v) u := by
    intro z hz
    have eq := t (cut_le hz) e
    exact cut_no (eq ▸ hz)
  have lt := nb_drop (H := cut G u v) cut_le e.symm (fun e => cut_no e.symm)
  have cap := h.cap v
  exact h.bad ((p.leaf f (by omega) e.ne).anti cut_recover)

private lemma Critical.high (h : Critical G) (e : G.Adj u v) (hu : Two G u) :
    (nb G v).card = 4 := by
  by_contra ne
  obtain ⟨A,B,p⟩ := (h.remove cut_le e cut_no).paint
  have a := nb_drop (H := cut G u v) cut_le e cut_no
  have b := nb_drop (H := cut G u v) cut_le e.symm (fun e => cut_no e.symm)
  have cap := h.cap v
  rw [two_count] at hu
  exact h.bad ((p.tip_add (tip_count.mpr (by omega)) (two_count.mpr (by omega)) e.ne).anti
    cut_recover)

private lemma Critical.pivot (h : Critical G) :
    ∃ v x y, G.Adj v x ∧ G.Adj v y ∧ x ≠ y ∧ Two G x ∧ Two G y := by
  classical
  let s := univ.filter fun u => ¬ Two G u
  have mem (v) : v ∈ s ↔ ¬ Two G v := by simp [s]
  have ne : s.Nonempty := by
    by_contra hh
    apply h.bad
    have bot : LinearF (⊥ : SimpleGraph (Fin n)) :=
      ⟨isAcyclic_bot,fun _ _ _ _ e => e.elim⟩
    refine ⟨⊥,⊥,bot,bot,fun u v e => ?_⟩
    have t : Two G u := Classical.byContradiction fun ht => hh ⟨u,(mem u).mpr ht⟩
    have eq := h.high e t
    have t' : Two G v := Classical.byContradiction fun ht => hh ⟨v,(mem v).mpr ht⟩
    rw [two_count] at t'
    omega
  obtain ⟨v,hv,hc⟩ := h.peel s ne
  have big := (mem v).mp hv
  rw [two_count] at big
  have hsum := card_sdiff_add_card_inter (nb G v) s
  rw [inter_comm] at hc
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (nb G v \ s).card by omega)
  have ex := mem_nb.mp (mem_sdiff.mp hx).1
  have tx := not_not.mp (fun t => (mem_sdiff.mp hx).2 ((mem x).mpr t) : ¬¬ Two G x)
  have eq := h.high ex.symm tx
  obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp (show 1 < (nb G v \ s).card by omega)
  have arm (i) (hi : i ∈ nb G v \ s) : G.Adj v i ∧ Two G i :=
    ⟨mem_nb.mp (mem_sdiff.mp hi).1,not_not.mp (fun t => (mem_sdiff.mp hi).2 ((mem i).mpr t))⟩
  exact ⟨v,y,z,(arm y hy).1,(arm z hz).1,yz,(arm y hy).2,(arm z hz).2⟩

/-! ## Changing the color of one edge and moving an endpoint -/

private lemma Paint.grow (h : Paint G A B) (e : ¬ G.Adj x y)
    (ta : Tip A x) (tb : Tip A y) (no : ¬ A.Reachable x y) :
    Paint (G ⊔ edge x y) (A ⊔ edge x y) B := by
  refine ⟨h.red.add ta tb no,h.blue,?_,?_⟩
  · intro u v
    rw [sup_adj,sup_adj,h.edges]
    tauto
  · intro u v uv b
    rcases edge_cases uv with a | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h.sep a b
    · exact e (h.right b)
    · exact e (h.right b.symm)

private lemma added_not_old (eq : G.Adj x y) (bad : ¬ G.Adj u v) :
    ¬ (edge u v).Adj x y := by
  intro e
  rcases ((edge_adj _ _ _ _).mp e).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact bad eq
  · exact bad eq.symm

private lemma cut_eq (e : G.Adj u v) : cut G u v ⊔ edge u v = G :=
  le_antisymm (add_le cut_le e) cut_recover

private lemma remove_adj (ac : G.IsAcyclic) (e : G.Adj u v) : ¬ (cut G u v).Reachable u v := by
  have l : (cut G u v ⊔ edge u v).IsAcyclic := (cut_eq e).symm ▸ ac
  intro r
  exact cut_no (((isAcyclic_sup_fromEdgeSet_iff.mp l).2 r).resolve_left e.ne)

private lemma Paint.trim (p : Paint (H ⊔ edge u v) A B) (d : ¬ H.Adj u v) (e : A.Adj u v) :
    Paint H (cut A u v) B := by
  refine ⟨p.red.anti cut_le,p.blue,?_,fun _ _ a b => p.sep (cut_le a) b⟩
  intro x y
  constructor
  · intro xy
    rcases (p.edges x y).mp (Or.inl xy) with h | h
    · exact Or.inl ⟨h,added_not_old xy d⟩
    · exact Or.inr h
  · rintro (xy|xy)
    · exact Or.resolve_right (p.left xy.1) xy.2
    · rcases edge_cases (p.right xy) with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h
      · exact (p.sep e xy).elim
      · exact (p.sep e xy.symm).elim

private lemma Two.after_cut (t : Two A b) (e : A.Adj x b) : Tip (cut A x b) b := by
  intro p q hp hq
  rcases t (cut_le hp) (cut_le hq) e.symm with h | rfl | rfl
  · exact h
  · exact (cut_no hp.symm).elim
  · exact (cut_no hq.symm).elim

private lemma still_separate (f : Free A y) (d : x ≠ y) (no : ¬ A.Reachable x b) :
    ¬ (A ⊔ edge y b).Reachable x y := by
  intro r
  have hh := reach_closed r.symm (fun u => u = y ∨ A.Reachable b u) (.inl rfl) (by
    intro v w hv vw
    rcases edge_cases vw with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rcases hv with rfl | hv
      · exact (f w e).elim
      · exact Or.inr (hv.trans e.reachable)
    · exact Or.inr Reachable.rfl
    · exact Or.inl rfl)
  exact no (hh.resolve_left d).symm

private lemma Paint.transfer (p : Paint (H ⊔ edge x b) A B) (e : A.Adj x b)
    (d : ¬ H.Adj x b) (fy : Free H y) (xy : x ≠ y) (yb : y ≠ b) :
    ∃ R S, Paint (H ⊔ edge y b) R S ∧ ¬ R.Reachable x y ∧ ¬ S.Reachable x y := by
  have q := p.trim d e
  have f := fy.anti q.left
  exact ⟨_,_,q.grow (fy _) f.tip ((p.red.two b).after_cut e) (f.unreach yb),
    still_separate f xy (remove_adj p.red.ac e),
    fun r => (fy.anti q.right).unreach xy.symm r.symm⟩

private lemma transfer (h : Can (H ⊔ edge x b)) (d : ¬ H.Adj x b)
    (fy : Free H y) (xy : x ≠ y) (yb : y ≠ b) (xb : x ≠ b) :
    ∃ R S, Paint (H ⊔ edge y b) R S ∧ ¬ R.Reachable x y ∧ ¬ S.Reachable x y := by
  obtain ⟨A,B,p⟩ := h.paint
  rcases (p.edges x b).mp (put_adj H xb) with e | e
  · exact p.transfer e d fy xy yb
  · exact p.swap.transfer e d fy xy yb

private lemma nb_add (ne : x ≠ b) (no : ¬ H.Adj x b) (v : Fin n) :
    (nb (H ⊔ edge x b) v).card = (nb H v).card +
      (if v = x then 1 else 0) + (if v = b then 1 else 0) := by
  by_cases vx : v = x
  · subst v
    have eq : nb (H ⊔ edge x b) x = insert b (nb H x) := by
      ext
      simp only [mem_nb,mem_insert,sup_adj,edge_adj]
      grind
    rw [eq,card_insert_of_notMem (fun h => no (mem_nb.mp h)),if_neg ne,if_pos rfl,add_zero]
  by_cases vb : v = b
  · subst v
    have eq : nb (H ⊔ edge x b) b = insert x (nb H b) := by
      ext
      simp only [mem_nb,mem_insert,sup_adj,edge_adj]
      grind
    rw [eq,card_insert_of_notMem (fun h => no (mem_nb.mp h).symm),if_neg vx,if_pos rfl,add_zero]
  have eq : nb (H ⊔ edge x b) v = nb H v := by
    ext
    simp only [mem_nb,sup_adj,edge_adj]
    tauto
  rw [eq,if_neg vx,if_neg vb,add_zero,add_zero]

private lemma weight_add (ne : x ≠ b) (no : ¬ H.Adj x b) :
    weight (H ⊔ edge x b) = weight H + 2 := by
  unfold weight
  simp_rw [nb_add ne no]
  rw [sum_add_distrib,sum_add_distrib]
  simp

private lemma Peel.add_tip (h : Peel H) (t : Tip H x) (ne : x ≠ b) (no : ¬ H.Adj x b) :
    Peel (H ⊔ edge x b) := by
  intro s hs
  by_cases xs : x ∈ s
  · refine ⟨x,xs,(card_le_card inter_subset_right).trans ?_⟩
    rw [nb_add ne no,if_pos rfl,if_neg ne,add_zero]
    exact Nat.succ_le_succ (tip_count.mp t)
  obtain ⟨v,hv,hc⟩ := h s hs
  refine ⟨v,hv,le_trans (card_le_card ?_) hc⟩
  intro z hz
  obtain ⟨zs,e⟩ := mem_inter.mp hz
  refine mem_inter.mpr ⟨zs,mem_nb.mpr ?_⟩
  rcases edge_cases (mem_nb.mp e) with h | ⟨rfl,_⟩ | ⟨_,rfl⟩
  · exact h
  · exact (xs hv).elim
  · exact (xs zs).elim

private lemma cap_switch (h : Cap (H ⊔ edge y b)) (t : Tip H x)
    (ne : x ≠ b) (no : ¬ H.Adj x b) (ne' : y ≠ b) (no' : ¬ H.Adj y b) :
    Cap (H ⊔ edge x b) := by
  intro v
  rw [nb_add ne no]
  by_cases vx : v = x
  · subst v
    rw [if_pos rfl,if_neg ne]
    have := tip_count.mp t
    omega
  have c := h v
  rw [nb_add ne' no'] at c
  rw [if_neg vx]
  omega

private lemma Critical.divert (h : Critical G) (sub : H ⊔ edge y b ≤ G)
    (gone : weight (H ⊔ edge y b) < weight G)
    (t : Tip H x) (f : Free H y) (no : ¬ H.Adj x b)
    (xy : x ≠ y) (xb : x ≠ b) (yb : y ≠ b) :
    ∃ R S, Paint (H ⊔ edge y b) R S ∧ ¬ R.Reachable x y ∧ ¬ S.Reachable x y := by
  have k := (h.peel.anti (le_sup_left.trans sub)).add_tip t xb no
  have l := cap_switch (h.cap.anti sub) t xb no yb (f _)
  refine transfer (h.smaller _ k l ?_) no f xy yb xb
  rwa [weight_add xb no,← weight_add yb (f _)]

/-! ## A vertex with two terminal neighbors forces a square -/

private def detach (G : SimpleGraph (Fin n)) (v x y : Fin n) : SimpleGraph (Fin n) :=
  cut (cut G v x) v y

private lemma detach_le : detach G v x y ≤ G :=
  cut_le.trans cut_le

private lemma detach_no : ¬ (detach G v x y).Adj v x :=
  fun e => cut_no (cut_le e)

private lemma detach_no' : ¬ (detach G v x y).Adj v y := cut_no

private lemma detach_eq (e : G.Adj v x) (f : G.Adj v y) (xy : x ≠ y) :
    detach G v x y ⊔ edge v x ⊔ edge v y = G := by
  have e' := cut_yes (u := v) (v := x) f (Or.inr xy.symm) (Or.inl e.ne)
  unfold detach
  rw [sup_right_comm,cut_eq e',cut_eq e]

private lemma detach_keep (e : G.Adj a b) (av : a ≠ v) (bv : b ≠ v) :
    (detach G v x y).Adj a b :=
  cut_yes (cut_yes e (Or.inl av) (Or.inr bv)) (Or.inl av) (Or.inr bv)

private lemma Cap.center (h : Cap G) (e : G.Adj v x) (f : G.Adj v y) (xy : x ≠ y) :
    Two (detach G v x y) v := by
  have e' := cut_yes (u := v) (v := x) f (Or.inr xy.symm) (Or.inl e.ne)
  have a := nb_drop (H := cut G v x) cut_le e cut_no
  have b := nb_drop (H := detach G v x y) cut_le e' cut_no
  have c := h v
  rw [two_count]
  omega

private lemma Two.lost (t : Two G u) (sub : H ≤ G) (e : G.Adj v u) (d : ¬ H.Adj v u) :
    Tip H u := by
  have a := nb_drop sub e.symm (fun h => d h.symm)
  rw [two_count] at t
  rw [tip_count]
  omega

private lemma Critical.other (h : Critical G) (e : G.Adj v x) :
    ∃ b, G.Adj x b ∧ b ≠ v := by
  by_contra! bad
  exact h.notTip e.symm (fun _ _ a b => (bad _ a).trans (bad _ b).symm)

private lemma Critical.twin_aux (h : Critical G) (e : G.Adj v x) (f : G.Adj v y) (xy : x ≠ y)
    (tx : Two G x) (ty : Two G y) (yb : G.Adj y b) (bv : b ≠ v) : G.Adj x b := by
  have xb : x ≠ b := by
    rintro rfl
    have eq := h.high yb ty
    rw [two_count] at tx
    omega
  let H := detach G v x y
  have hy : H.Adj y b := detach_keep yb f.ne.symm bv
  have hv : Two H v := h.cap.center e f xy
  have hx : Tip H x := tx.lost detach_le e detach_no
  have ht : Tip H y := ty.lost detach_le f detach_no'
  have fy : Free (cut H y b) y := by
    intro z yz
    have eq := ht (cut_le yz) hy
    exact cut_no (eq ▸ yz)
  by_contra bad
  have sw : cut H y b ⊔ edge y b ≤ G := by rw [cut_eq hy]; exact detach_le
  have lt : weight (cut H y b ⊔ edge y b) < weight G := by
    rw [cut_eq hy]
    exact weight_drop detach_le e detach_no
  have alt := h.divert sw lt (hx.anti cut_le) fy
    (fun a => bad (detach_le (cut_le a))) xy xb yb.ne
  rw [cut_eq hy] at alt
  obtain ⟨R,S,p,nr,ns⟩ := alt
  have done := p.attach hv hx ht e.ne f.ne nr ns
  rw [show H ⊔ edge v x ⊔ edge v y = G from detach_eq e f xy] at done
  exact h.bad done

private lemma Critical.twins (h : Critical G) (e : G.Adj v x) (f : G.Adj v y) (xy : x ≠ y)
    (tx : Two G x) (ty : Two G y) (b : Fin n) : G.Adj x b ↔ G.Adj y b := by
  by_cases bv : b = v
  · subst b
    exact iff_of_true e.symm f.symm
  exact ⟨fun a => h.twin_aux f e xy.symm ty tx a bv,
    fun a => h.twin_aux e f xy tx ty a bv⟩

/-! ## Extending a painting across the four corners -/

private def square (H : SimpleGraph (Fin n)) (v w x y : Fin n) : SimpleGraph (Fin n) :=
  H ⊔ edge v x ⊔ edge v y ⊔ edge w x ⊔ edge w y

private lemma square_comm : square H v w x y = square H w v x y := by
  unfold square
  ac_rfl

private structure Corners (H : SimpleGraph (Fin n)) (v w x y : Fin n) : Prop where
  fx : Free H x
  fy : Free H y
  xy : x ≠ y
  vx : v ≠ x
  vy : v ≠ y
  wx : w ≠ x
  wy : w ≠ y
  vw : v ≠ w

private lemma Corners.swap (t : Corners H v w x y) : Corners H w v x y :=
  ⟨t.fx,t.fy,t.xy,t.wx,t.wy,t.vx,t.vy,t.vw.symm⟩

private lemma Corners.flip (t : Corners H v w x y) : Corners H v w y x :=
  ⟨t.fy,t.fx,t.xy.symm,t.vy,t.vx,t.wy,t.wx,t.vw⟩

private lemma Corners.anti (t : Corners G v w x y) (le : H ≤ G) : Corners H v w x y :=
  ⟨t.fx.anti le,t.fy.anti le,t.xy,t.vx,t.vy,t.wx,t.wy,t.vw⟩

private lemma Free.away (f : Free H y) (yx : y ≠ x) (yv : y ≠ v) :
    Free (H ⊔ edge v x) y := by
  intro a e
  rcases edge_cases e with e | ⟨eq,_⟩ | ⟨eq,_⟩
  · exact f a e
  · exact yv eq
  · exact yx eq

private lemma LinearF.leaf (l : LinearF H) (f : Free H x) (t : Tip H v) (vx : v ≠ x) :
    LinearF (H ⊔ edge v x) :=
  l.add t f.tip (fun r => f.unreach vx.symm r.symm)

private lemma Corners.parallel (t : Corners H v w x y) (l : LinearF H) (a : Tip H v) (b : Tip H w) :
    LinearF (H ⊔ edge v x ⊔ edge w y) :=
  (l.leaf t.fx a t.vx).leaf (t.fy.away t.xy.symm t.vy.symm)
    (b.after t.vw.symm t.wx) t.wy

private lemma Corners.fork (t : Corners H v w x y) (l : LinearF H) (a : Free H v) :
    LinearF (H ⊔ edge v x ⊔ edge v y) :=
  (l.leaf t.fx a.tip t.vx).leaf (t.fy.away t.xy.symm t.vy.symm) a.after t.vy

private lemma Corners.three (t : Corners H v w x y) (l : LinearF H) (a : Free H v) (b : Tip H w) :
    LinearF (H ⊔ edge w x ⊔ edge v x ⊔ edge v y) := by
  have v0 : Free (H ⊔ edge w x) v := a.away t.vx t.vw
  have x1 : Tip (H ⊔ edge w x) x := by
    intro r s er es
    have r' := (edge_cases er).resolve_left (t.fx r)
    have s' := (edge_cases es).resolve_left (t.fx s)
    have := t.wx
    grind
  exact ((l.leaf t.fx b t.wx).add v0.tip x1 (v0.unreach t.vx)).leaf
    ((t.fy.away t.xy.symm t.wy.symm).away t.xy.symm t.vy.symm) v0.after t.vy

private lemma Paint.square_two (p : Paint H A B) (t : Corners H v w x y)
    (a : Free A v) (b : Free B w) : Can (square H v w x y) := by
  refine ⟨_,_,(t.anti p.left).fork p.red a,(t.swap.anti p.right).fork p.blue b,?_⟩
  intro r s e
  simp only [square,sup_adj,p.edges] at e ⊢
  tauto

private lemma Paint.square_three (p : Paint H A B) (t : Corners H v w x y)
    (a : Free A v) (b : Tip B w) (c : Tip A w) : Can (square H v w x y) := by
  refine ⟨_,_,(t.anti p.left).three p.red a c,p.blue.leaf (t.fy.anti p.right) b t.wy,?_⟩
  intro r s e
  simp only [square,sup_adj,p.edges] at e ⊢
  tauto

private lemma Paint.square_cross (p : Paint H A B) (t : Corners H v w x y)
    (a : Tip A v) (b : Tip B w) (c : Tip A w) (d : Tip B v) :
    Can (square H v w x y) := by
  refine ⟨_,_,(t.anti p.left).parallel p.red a c,(t.flip.anti p.right).parallel p.blue d b,?_⟩
  intro r s e
  simp only [square,sup_adj,p.edges] at e ⊢
  tauto

private lemma Paint.fill (p : Paint H A B) (t : Corners H v w x y) (v2 : Two H v) (w2 : Two H w)
    (a : Tip A v) (b : Tip B w) : Can (square H v w x y) := by
  by_cases d : Tip B v
  · by_cases c : Tip A w
    · exact p.square_cross t a b c d
    · rw [square_comm]
      exact p.swap.square_three t.swap (p.free_two w2 c) a d
  · have f := p.swap.free_two v2 d
    by_cases c : Tip A w
    · exact p.square_three t f b c
    · exact p.square_two t f (p.free_two w2 c)

private def Locked (H : SimpleGraph (Fin n)) (v w : Fin n) : Prop :=
  ∀ A B, Paint H A B → (¬ Tip A v ∧ ¬ Tip A w) ∨ (¬ Tip B v ∧ ¬ Tip B w)

private lemma lock_of_bad (bad : ¬ Can (square H v w x y)) (t : Corners H v w x y)
    (v2 : Two H v) (w2 : Two H w) : Locked H v w := by
  intro A B p
  by_cases a : Tip A v
  · have bw : ¬ Tip B w := fun b => bad (p.fill t v2 w2 a b)
    have aw := (p.swap.free_two w2 bw).tip
    exact Or.inr ⟨fun bv => bad (p.swap.fill t v2 w2 bv aw),bw⟩
  · have bv := (p.free_two v2 a).tip
    exact Or.inl ⟨a,fun aw => bad (p.swap.fill t v2 w2 bv aw)⟩

private lemma Locked.swap (l : Locked H v w) : Locked H w v :=
  fun R S p => (l R S p).imp And.symm And.symm

private lemma Locked.rigid (l : Locked H v w) (t : Two H v) (p : Paint H A B)
    (bad : ¬ Tip A v) (e : H.Adj v z) : ¬ Tip B z := by
  intro bz
  have fv := p.free_two t bad
  have av := (p.edges v z).mp e |>.resolve_right (fv _)
  have pc : Paint (cut H v z) (cut A v z) B := by
    apply Paint.trim _ cut_no av
    rwa [cut_eq e]
  have q := pc.swap.grow cut_no fv.tip bz (fv.unreach e.ne)
  rw [cut_eq e] at q
  have rt := (p.red.two v).lost (H := cut A v z) cut_le av.symm (fun h => cut_no h.symm)
  rcases l _ _ q with d | d
  · exact d.1 fv.after
  · exact d.1 rt

/-! ## Deleting the square forces a monochromatic pair -/

private lemma free_of_two_cuts (t : Two G x) (e : G.Adj v x) (f : G.Adj w x) (vw : v ≠ w)
    (sub : H ≤ G) (ve : ¬ H.Adj v x) (we : ¬ H.Adj w x) : Free H x := by
  intro z xz
  rcases (t e.symm f.symm (sub xz)).resolve_left vw with eq | eq
  · exact ve (eq.symm ▸ xz.symm)
  · exact we (eq.symm ▸ xz.symm)

private structure Trap (H : SimpleGraph (Fin n)) (v w : Fin n) : Prop where
  peel : Peel H
  cap : Cap H
  can : Can H
  diff : v ≠ w
  vt : Two H v
  wt : Two H w
  locked : Locked H v w

private lemma Critical.trap (h : Critical G) :
    ∃ (H : SimpleGraph (Fin n)) (v w : Fin n), Trap H v w ∧ weight H < weight G := by
  obtain ⟨v,x,y,e,f,xy,tx,ty⟩ := h.pivot
  obtain ⟨w,xw,wv⟩ := h.other e
  have yw := (h.twins e f xy tx ty w).mp xw
  let K := detach G v x y
  let H := detach K w x y
  have sub : H ≤ G := detach_le.trans detach_le
  have d : ¬ H.Adj v x := fun a => detach_no (detach_le a)
  have d' : ¬ H.Adj v y := fun a => detach_no' (detach_le a)
  have wx : K.Adj w x := detach_keep xw.symm wv e.ne.symm
  have wy : K.Adj w y := detach_keep yw.symm wv f.ne.symm
  have fx := free_of_two_cuts tx e xw.symm wv.symm sub d detach_no
  have fy := free_of_two_cuts ty f yw.symm wv.symm sub d' detach_no'
  have c : Corners H v w x y :=
    ⟨fx,fy,xy,e.ne,f.ne,wx.ne,wy.ne,wv.symm⟩
  have v2 : Two H v := (h.cap.center e f xy).anti detach_le
  have w2 : Two H w := (h.cap.anti detach_le).center wx wy xy
  have eq : square H v w x y = G := by
    rw [square_comm]
    unfold square H
    rw [detach_eq wx wy xy]
    exact detach_eq e f xy
  have bad : ¬ Can (square H v w x y) := eq.symm ▸ h.bad
  exact ⟨H,v,w,⟨h.peel.anti sub,h.cap.anti sub,h.remove sub e d,wv.symm,v2,w2,
    lock_of_bad bad c v2 w2⟩,weight_drop sub e d⟩

private lemma Trap.coloring (t : Trap H v w) :
    ∃ A B, Paint H A B ∧ ¬ Tip A v ∧ ¬ Tip A w ∧ Free B v ∧ Free B w := by
  obtain ⟨A,B,p⟩ := t.can.paint
  rcases t.locked _ _ p with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨A,B,p,a,b,p.free_two t.vt a,p.free_two t.wt b⟩
  · exact ⟨B,A,p.swap,a,b,p.swap.free_two t.vt a,p.swap.free_two t.wt b⟩

private lemma Trap.symm (t : Trap H v w) : Trap H w v :=
  ⟨t.peel,t.cap,t.can,t.diff.symm,t.wt,t.vt,t.locked.swap⟩

private lemma Trap.degree (t : Trap H v w) : (nb H v).card = 2 := by
  obtain ⟨A,B,p,a,_⟩ := t.coloring
  have nt : ¬ Tip H v := fun h => a (h.anti p.left)
  have sm := two_count.mp t.vt
  rw [tip_count] at nt
  omega

private lemma Trap.neighbor (t : Trap H v w) (e : H.Adj v z) : 3 ≤ (nb H z).card := by
  obtain ⟨A,B,p,a,_,f,_⟩ := t.coloring
  have bz := t.locked.rigid t.vt p a e
  have av := (p.edges v z).mp e |>.resolve_right (f _)
  have non : 0 < (nb A z).card := card_pos.mpr ⟨v,mem_nb.mpr av.symm⟩
  rw [tip_count] at bz
  have := p.sum_eq z
  omega

private lemma Trap.nonadj (t : Trap H v w) : ¬ H.Adj v w := by
  intro e
  have a := t.neighbor e
  have b := t.symm.degree
  omega

private lemma critical_exists (p : Peel G) (c : Cap G) (bad : ¬ Can G) :
    ∃ H : SimpleGraph (Fin n), Critical H := by
  suffices ∀ m, ∀ J : SimpleGraph (Fin n), weight J = m → Peel J → Cap J → ¬ Can J →
      ∃ H : SimpleGraph (Fin n), Critical H from this _ G rfl p c bad
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro J eq h l b
    by_cases sm : ∀ K : SimpleGraph (Fin n), Peel K → Cap K → weight K < weight J → Can K
    · exact ⟨J,h,l,b,sm⟩
    push Not at sm
    obtain ⟨K,pk,ck,lt,nb⟩ := sm
    exact ih _ (lt.trans_eq eq) K rfl pk ck nb

private lemma suffice (unlock : ∀ {n : ℕ} {H : SimpleGraph (Fin n)} {v w : Fin n}, Trap H v w → False) :
    R_arxiv_2007_06066_R3.H2 := by
  intro n G _ p c _ _
  apply Can.finish
  by_contra bad
  obtain ⟨J,hj⟩ := critical_exists (peel_of_deg p) (cap_of_max c) bad
  obtain ⟨H,v,w,t,_⟩ := hj.trap
  exact unlock t

/-! ## Forced colors and the opposite-color switch -/

private def Rigid (H : SimpleGraph (Fin n)) (x : Fin n) : Prop :=
  ∀ A B, Paint H A B → Tip A x → Tip B x → False

private lemma Locked.rigid_left (l : Locked H v w) : Rigid H v := by
  intro A B p a b
  rcases l _ _ p with ha|hb
  · exact ha.1 a
  · exact hb.1 b

private lemma Free.missing (f : Free H x) (h : H.Adj y x) : False :=
  f _ h.symm

private lemma Free.after_rev (f : Free H x) (vx : v ≠ x) : Tip (H ⊔ edge v x) x := by
  intro r s er es
  have a := (edge_cases er).resolve_left (f r)
  have b := (edge_cases es).resolve_left (f s)
  grind

private lemma Paint.restrict (p : Paint G A B) (h : H ≤ G) : Paint H (H ⊓ A) (H ⊓ B) := by
  refine ⟨p.red.anti inf_le_right,p.blue.anti inf_le_right,?_,fun _ _ a b => p.sep a.2 b.2⟩
  intro u v
  change H.Adj u v ↔ H.Adj u v ∧ A.Adj u v ∨ H.Adj u v ∧ B.Adj u v
  exact ⟨fun a => ((p.edges u v).mp (h a)).imp (fun e => ⟨a,e⟩) (fun e => ⟨a,e⟩),
    fun e => e.elim And.left And.left⟩

private lemma Rigid.contra (r : Rigid G x) (a : LinearF A) (b : LinearF B) (le : G ≤ A ⊔ B)
    (ta : Tip A x) (tb : Tip B x) : False := by
  have hb : G \ A ≤ B := fun _ _ e => Or.resolve_left (le e.1) e.2
  have p : Paint G (G ⊓ A) (G \ A) := by
    refine ⟨a.anti inf_le_right,b.anti hb,?_,fun _ _ e f => f.2 e.2⟩
    intro u v
    change G.Adj u v ↔ G.Adj u v ∧ A.Adj u v ∨ G.Adj u v ∧ ¬ A.Adj u v
    tauto
  exact r _ _ p (ta.anti inf_le_right) (tb.anti hb)

private lemma Rigid.saturated (r : Rigid H x) (t : Two H x) (p : Paint H A B)
    (bad : ¬ Tip A x) (e : H.Adj x z) : ¬ Tip B z := by
  have lock : Locked H x x := by
    intro P Q h
    by_cases a : Tip P x
    · exact Or.inr ⟨r _ _ h a,r _ _ h a⟩
    · exact Or.inl ⟨a,a⟩
  exact lock.rigid t p bad e

private lemma Rigid.deg (r : Rigid H x) (t : Two H x) (h : Can H) : (nb H x).card = 2 := by
  obtain ⟨A,B,p⟩ := h.paint
  have nt : ¬ Tip H x := fun a => r A B p (a.anti p.left) (a.anti p.right)
  have sm := two_count.mp t
  rw [tip_count] at nt
  omega

private lemma Rigid.other (r : Rigid H x) (h : Can H) (_e : H.Adj v x) :
    ∃ b, H.Adj x b ∧ b ≠ v := by
  obtain ⟨A,B,p⟩ := h.paint
  by_contra! bad
  have t : Tip H x := fun _ _ a b => (bad _ a).trans (bad _ b).symm
  exact r A B p (t.anti p.left) (t.anti p.right)

private lemma Rigid.noCross (rx : Rigid (H ⊔ edge v x ⊔ edge v y) x)
    (ry : Rigid (H ⊔ edge v x ⊔ edge v y) y) (p : Paint H A B)
    (vx : v ≠ x) (vy : v ≠ y) (xy : x ≠ y) (tx : Tip H x) (ty : Tip H y)
    (ta : Tip A v) (tb : Tip B v) (na : ¬ A.Reachable v x) (nb : ¬ B.Reachable v y) :
    False := by
  have ha := p.red.add ta (tx.anti p.left) na
  have hb := p.blue.add tb (ty.anti p.right) nb
  have sub : H ⊔ edge v x ⊔ edge v y ≤ (A ⊔ edge v x) ⊔ (B ⊔ edge v y) :=
    sup_le (sup_le (p.le.trans (sup_le_sup le_sup_left le_sup_left))
      (le_sup_right.trans le_sup_left)) (le_sup_right.trans le_sup_right)
  have bx : Free B x := by
    intro z e
    have f := p.swap.free_other tx e
    exact rx.contra ha hb sub (f.after_rev vx) ((tx.anti p.right).after vx.symm xy)
  have ay : Free A y := by
    intro z e
    have f := p.free_other ty e
    exact ry.contra ha hb sub ((ty.anti p.left).after vy.symm xy.symm) (f.after_rev vy)
  have ha' := p.red.leaf ay ta vy
  have hb' := p.blue.leaf bx tb vx
  exact rx.contra ha' hb' (sup_le (sup_le (p.le.trans (sup_le_sup le_sup_left le_sup_left))
    (le_sup_right.trans le_sup_right)) (le_sup_right.trans le_sup_left))
    ((tx.anti p.left).after vx.symm xy) (bx.after_rev vx)

private lemma Rigid.noSplit (rx : Rigid (H ⊔ edge v x ⊔ edge v y) x)
    (ry : Rigid (H ⊔ edge v x ⊔ edge v y) y) (p : Paint H A B)
    (vx : v ≠ x) (vy : v ≠ y) (xy : x ≠ y) (tx : Tip H x) (ty : Tip H y)
    (ta : Tip A v) (tb : Tip B v) (na : ¬ A.Reachable x y) (nb : ¬ B.Reachable x y) :
    False := by
  by_cases ax : A.Reachable v x
  · exact rx.noCross ry p.swap vx vy xy tx ty tb ta (p.no_other tx vx.symm ax)
      (fun ay => na (ax.symm.trans ay))
  by_cases by' : B.Reachable v y
  · exact rx.noCross ry p.swap vx vy xy tx ty tb ta (fun bx => nb (bx.symm.trans by'))
      (p.swap.no_other ty vy.symm by')
  exact rx.noCross ry p vx vy xy tx ty ta tb ax by'

private lemma Rigid.mustSame (rx : Rigid (H ⊔ edge v x ⊔ edge v y) x)
    (p : Paint H A B) (vx : v ≠ x) (vy : v ≠ y) (xy : x ≠ y)
    (tx : Tip H x) (ty : Tip H y) (free : Free A v) (na : ¬ A.Reachable x y) :
    Free B x := by
  intro z xz
  have fx := p.swap.free_other tx xz
  have ha := p.red.fan free (tx.anti p.left) (ty.anti p.left) vx vy na
  have le : H ⊔ edge v x ⊔ edge v y ≤ (A ⊔ edge v x ⊔ edge v y) ⊔ B :=
    sup_le (sup_le (p.le.trans (sup_le_sup
      (le_sup_left.trans le_sup_left) le_rfl)) ((le_sup_right.trans le_sup_left).trans le_sup_left))
      (le_sup_right.trans le_sup_left)
  exact rx.contra ha p.blue le ((fx.after_rev vx).after vx.symm xy) (tx.anti p.right)

private lemma Rigid.mustSame' (ry : Rigid (H ⊔ edge v x ⊔ edge v y) y)
    (p : Paint H A B) (vx : v ≠ x) (vy : v ≠ y) (xy : x ≠ y)
    (tx : Tip H x) (ty : Tip H y) (free : Free A v) (na : ¬ A.Reachable x y) :
    Free B y := by
  rw [sup_right_comm] at ry
  exact ry.mustSame p vy vx xy.symm ty tx free (fun r => na r.symm)

private def Opposite (H : SimpleGraph (Fin n)) (v w : Fin n) : Prop :=
  ∀ A B, Paint H A B → (¬ Tip A v ∧ ¬ Tip B w) ∨ (¬ Tip B v ∧ ¬ Tip A w)

private lemma Opposite.rigid_left (o : Opposite H v w) : Rigid H v := by
  intro A B p a b
  rcases o _ _ p with ha|hb
  · exact ha.1 a
  · exact hb.1 b

private lemma Opposite.rigid_right (o : Opposite H v w) : Rigid H w := by
  intro A B p a b
  rcases o _ _ p with ha|hb
  · exact ha.2 b
  · exact hb.2 a

private lemma Rigid.noMeet (r : Rigid H v) (v2 : Two H v) (w2 : Two H w)
    (p : Paint H A B) (a : ¬ Tip A v) (b : ¬ Tip B w)
    (e : H.Adj v z) (f : H.Adj w z) : False := by
  have fv := p.free_two v2 a
  have fw := p.swap.free_two w2 b
  have av := ((p.edges _ _).mp e).resolve_right (fv _)
  have bw := ((p.edges _ _).mp f).resolve_left (fw _)
  have vw : v ≠ w := fun eq => fw _ (eq ▸ av)
  have ta := (p.red.two z).after_cut av
  have tb := (p.blue.two z).after_cut bw
  have fa := fw.anti (cut_le (u := v) (v := z))
  have fb := fv.anti (cut_le (u := w) (v := z))
  have ha := (p.red.anti cut_le).add fa.tip ta (fa.unreach f.ne)
  have hb := (p.blue.anti cut_le).add fb.tip tb (fb.unreach e.ne)
  have tv := (p.red.two v).lost (H := cut A v z) cut_le av.symm (fun h => cut_no h.symm)
  apply r.contra ha hb _ (tv.after vw e.ne) fb.after
  apply p.le.trans
  exact sup_le (cut_recover.trans (sup_le (le_sup_left.trans le_sup_left)
    (le_sup_right.trans le_sup_right))) (cut_recover.trans
      (sup_le (le_sup_left.trans le_sup_right) (le_sup_right.trans le_sup_left)))

private lemma Opposite.disjoint (o : Opposite H v w) (v2 : Two H v) (w2 : Two H w) (can : Can H)
    (e : H.Adj v z) (f : H.Adj w z) : False := by
  obtain ⟨A,B,p⟩ := can.paint
  rcases o _ _ p with ⟨a,b⟩ | ⟨a,b⟩
  · exact o.rigid_left.noMeet v2 w2 p a b e f
  · exact o.rigid_left.noMeet v2 w2 p.swap a b e f

/-! ## Common neighbors and compression of a forced pair -/

private lemma meet_case (rx : Rigid (H ⊔ edge y b ⊔ edge v x ⊔ edge v y) x)
    (ry : Rigid (H ⊔ edge y b ⊔ edge v x ⊔ edge v y) y)
    (tv : Two (H ⊔ edge y b) v) (tx : Tip (H ⊔ edge y b) x)
    (ty : Tip (H ⊔ edge y b) y) (fy : Free H y) (no : ¬ H.Adj x b)
    (xy : x ≠ y) (yb : y ≠ b) (vx : v ≠ x) (vy : v ≠ y) (xa : H.Adj x a)
    (p : Paint (H ⊔ edge x b) A B) (e : A.Adj x b) : ¬ Tip A x ∧ ¬ Tip B v := by
  have q := p.trim no e
  have f := fy.anti q.left
  have j := q.grow (fy _) f.tip ((p.red.two b).after_cut e) (f.unreach yb)
  have nr := still_separate f xy (remove_adj p.red.ac e)
  have ns : ¬ B.Reachable x y := fun r => (fy.anti q.right).unreach xy.symm r.symm
  have bv : ¬ Tip B v := by
    intro bv
    by_cases rv : Tip (cut A x b ⊔ edge y b) v
    · exact rx.noSplit ry j vx vy xy tx ty rv bv nr ns
    have free := j.free_two tv rv
    have fy' := ry.mustSame' j.swap vx vy xy tx ty free ns
    exact fy' _ (put_adj _ yb)
  have free := j.swap.free_two tv bv
  have bx := rx.mustSame j vx vy xy tx ty free nr
  have ax := ((p.edges x a).mp (Or.inl xa)).resolve_right (bx _)
  exact ⟨fun t => no ((t ax e) ▸ xa),bv⟩

private lemma meet_opposite (rx : Rigid (H ⊔ edge y b ⊔ edge v x ⊔ edge v y) x)
    (ry : Rigid (H ⊔ edge y b ⊔ edge v x ⊔ edge v y) y)
    (tv : Two (H ⊔ edge y b) v) (tx : Tip (H ⊔ edge y b) x)
    (ty : Tip (H ⊔ edge y b) y) (fy : Free H y) (no : ¬ H.Adj x b)
    (xy : x ≠ y) (yb : y ≠ b) (vx : v ≠ x) (vy : v ≠ y) (xa : H.Adj x a) (xb : x ≠ b) :
    Opposite (H ⊔ edge x b) x v := by
  intro A B p
  rcases (p.edges x b).mp (put_adj _ xb) with e | e
  · exact Or.inl (meet_case rx ry tv tx ty fy no xy yb vx vy xa p e)
  · exact Or.inr (meet_case rx ry tv tx ty fy no xy yb vx vy xa p.swap e)

private lemma Trap.unique (t : Trap G x y) (e : G.Adj v x) (f : G.Adj v y)
    (xb : G.Adj x b) (yb : G.Adj y b) : b = v := by
  by_contra bv
  obtain ⟨A,B,p,_,_,fx,fy⟩ := t.coloring
  have ax := ((p.edges x b).mp xb).resolve_right (fx _)
  have ay := ((p.edges y b).mp yb).resolve_right (fy _)
  have ex := ((p.edges x v).mp e.symm).resolve_right (fx _)
  have ey := ((p.edges y v).mp f.symm).resolve_right (fy _)
  have c : (cut A x b).Adj x v := cut_yes ex (.inr (Ne.symm bv)) (.inl ax.ne)
  have d : (cut A x b).Adj y v := cut_yes ey (.inl t.diff.symm) (.inr e.ne)
  have g : (cut A x b).Adj y b := cut_yes ay (.inl t.diff.symm) (.inr ax.ne.symm)
  exact remove_adj p.red.ac ax ((c.reachable.trans d.symm.reachable).trans g.reachable)

private structure Separate (H : SimpleGraph (Fin n)) (v w : Fin n) : Prop where
  peel : Peel H
  cap : Cap H
  can : Can H
  diff : v ≠ w
  vt : Two H v
  wt : Two H w
  rv : Rigid H v
  rw : Rigid H w
  apart : ∀ z, H.Adj v z → H.Adj w z → False

private lemma Trap.compress (t : Trap G x y) (e : G.Adj v x) (f : G.Adj v y)
    (ih : ∀ K : SimpleGraph (Fin n), Peel K → Cap K → weight K < weight G → Can K) :
    ∃ (K : SimpleGraph (Fin n)) (r s : Fin n), Separate K r s ∧ Opposite K r s ∧ weight K < weight G := by
  obtain ⟨a,xa,av⟩ := t.locked.rigid_left.other t.can e
  obtain ⟨b,yb,bv⟩ := t.locked.swap.rigid_left.other t.can f
  have xb : x ≠ b := fun eq => t.nonadj (eq.symm ▸ yb.symm)
  let J := detach G v x y
  let H := cut J y b
  have tx : Tip J x := t.vt.lost detach_le e detach_no
  have ty : Tip J y := t.wt.lost detach_le f detach_no'
  have tv : Two J v := t.cap.center e f t.diff
  have jx : J.Adj x a := detach_keep xa e.ne.symm av
  have jy : J.Adj y b := detach_keep yb f.ne.symm bv
  have hx : H.Adj x a := cut_yes jx (.inl t.diff) (.inl xb)
  have fy : Free H y := by
    intro u yu
    have eq := ty (cut_le yu) jy
    exact cut_no (eq ▸ yu)
  have no : ¬ H.Adj x b := fun g => bv (t.unique e f (detach_le (cut_le g)) yb)
  have eq : H ⊔ edge y b = J := cut_eq jy
  have eq' : H ⊔ edge y b ⊔ edge v x ⊔ edge v y = G := by
    rw [eq]
    exact detach_eq e f t.diff
  let K := H ⊔ edge x b
  have peel : Peel K := (t.peel.anti (cut_le.trans detach_le)).add_tip
    (tx.anti cut_le) xb no
  have cap : Cap K := cap_switch
    (by rw [eq]; exact t.cap.anti detach_le) (tx.anti cut_le) xb no yb.ne (fy _)
  have lt : weight K < weight G := by
    unfold K
    rw [weight_add xb no,← weight_add yb.ne (fy _),eq]
    exact weight_drop detach_le e detach_no
  have can := ih K peel cap lt
  have opp : Opposite K x v := by
    apply meet_opposite _ _ _ _ _ fy no t.diff yb.ne e.ne f.ne hx xb
    · rw [eq']; exact t.locked.rigid_left
    · rw [eq']; exact t.locked.swap.rigid_left
    · rw [eq]; exact tv
    · rw [eq]; exact tx
    · rw [eq]; exact ty
  have xx : Two K x := by
    rw [two_count]
    unfold K
    rw [nb_add xb no,if_pos rfl,if_neg xb]
    have := tip_count.mp (tx.anti (show H ≤ J from cut_le))
    omega
  have vv : Two K v := by
    rw [two_count]
    unfold K
    rw [nb_add xb no,if_neg e.ne,if_neg bv.symm]
    simpa using two_count.mp (tv.anti (show H ≤ J from cut_le))
  exact ⟨K,x,v,⟨peel,cap,can,e.ne.symm,xx,vv,opp.rigid_left,opp.rigid_right,
    fun _ a b => opp.disjoint xx vv can a b⟩,opp,lt⟩

private lemma Critical.separate (h : Critical G) :
    ∃ (K : SimpleGraph (Fin n)) (r s : Fin n), Separate K r s ∧
      (Locked K r s ∨ Opposite K r s) := by
  obtain ⟨H,x,y,t,lt⟩ := h.trap
  by_cases meet : ∃ v, H.Adj v x ∧ H.Adj v y
  · obtain ⟨v,e,f⟩ := meet
    obtain ⟨K,r,s,z,o,_⟩ := t.compress e f (fun J p c l => h.smaller J p c (l.trans lt))
    exact ⟨K,r,s,z,Or.inr o⟩
  exact ⟨H,x,y,⟨t.peel,t.cap,t.can,t.diff,t.vt,t.wt,t.locked.rigid_left,
    t.locked.swap.rigid_left,fun v a b => meet ⟨v,a.symm,b.symm⟩⟩,Or.inl t.locked⟩

/-! ## Moving the forced pair past a neighbor of degree at most three -/

private lemma Rigid.wide (r : Rigid H v) (t : Two H v) (h : Can H) (e : H.Adj v z) :
    3 ≤ (nb H z).card := by
  have aux (P Q : SimpleGraph (Fin n)) (p : Paint H P Q) (a : ¬ Tip P v) :
      3 ≤ (nb H z).card := by
    have bz := r.saturated t p a e
    have av := (p.edges v z).mp e |>.resolve_right (p.free_two t a _)
    have non : 0 < (nb P z).card := card_pos.mpr ⟨v,mem_nb.mpr av.symm⟩
    rw [tip_count] at bz
    have := p.sum_eq z
    omega
  obtain ⟨A,B,p⟩ := h.paint
  by_cases ta : Tip A v
  · exact aux B A p.swap (r _ _ p ta)
  · exact aux A B p ta

private lemma Rigid.penalty (r : Rigid (H ⊔ edge v x ⊔ edge v y) v) (p : Paint H A B)
    (fv : Free H v) (vx : v ≠ x) (vy : v ≠ y) (tx : Tip A x) (ty : Tip B y) : False := by
  have fa := fv.anti p.left
  have fb := fv.anti p.right
  have ha := p.red.add fa.tip tx (fa.unreach vx)
  have hb := p.blue.add fb.tip ty (fb.unreach vy)
  exact r.contra ha hb (sup_le (sup_le (p.le.trans (sup_le_sup le_sup_left le_sup_left))
    (le_sup_right.trans le_sup_left)) (le_sup_right.trans le_sup_right)) fa.after fb.after

private lemma Rigid.push_aux (r : Rigid (H ⊔ edge v x ⊔ edge v y) v)
    (fv : Free H v) (vx : v ≠ x) (vy : v ≠ y) (tx : Two H x) (cy : (nb H y).card ≤ 3) :
    Locked H x y := by
  intro A B p
  by_cases a : Tip A x
  · have by' : ¬ Tip B y := r.penalty p fv vx vy a
    have ay : Tip A y := by
      rw [tip_count] at by' ⊢
      have := p.sum_eq y
      omega
    exact Or.inr ⟨fun bx => r.penalty p.swap fv vx vy bx ay,by'⟩
  have bx := (p.free_two tx a).tip
  exact Or.inl ⟨a,r.penalty p.swap fv vx vy bx⟩

private lemma Rigid.keep_aux (r : Rigid (H ⊔ edge v x ⊔ edge v y) w) (p : Paint H A B)
    (fv : Free H v) (vx : v ≠ x) (vy : v ≠ y) (xy : x ≠ y) (wx : w ≠ x)
    (wy : w ≠ y) (wv : w ≠ v) (tx : Two H x) (cy : (nb H y).card ≤ 3)
    (ax : ¬ Tip A x) (ay : ¬ Tip A y) (aw : Tip A w) (bw : Tip B w) : False := by
  have bx := p.free_two tx ax
  have by' : Tip B y := by
    rw [tip_count] at ay ⊢
    have := p.sum_eq y
    omega
  have hb := p.blue.fan (fv.anti p.right) bx.tip by' vx vy (bx.unreach xy)
  apply r.contra p.red hb _ aw ((bw.after wv wx).after wv wy)
  exact sup_le (sup_le (p.le.trans (sup_le_sup le_rfl (le_sup_left.trans le_sup_left)))
    ((le_sup_right.trans le_sup_left).trans le_sup_right)) (le_sup_right.trans le_sup_right)

private lemma Rigid.keep (r : Rigid (H ⊔ edge v x ⊔ edge v y) w)
    (rv : Rigid (H ⊔ edge v x ⊔ edge v y) v) (fv : Free H v)
    (vx : v ≠ x) (vy : v ≠ y) (xy : x ≠ y) (wx : w ≠ x) (wy : w ≠ y) (wv : w ≠ v)
    (tx : Two H x) (cy : (nb H y).card ≤ 3) : Rigid H w := by
  intro A B p aw bw
  rcases rv.push_aux fv vx vy tx cy A B p with ⟨a,b⟩|⟨a,b⟩
  · exact r.keep_aux p fv vx vy xy wx wy wv tx cy a b aw bw
  · exact r.keep_aux p.swap fv vx vy xy wx wy wv tx cy a b bw aw

private structure Duo (H : SimpleGraph (Fin n)) (v w : Fin n) : Prop where
  peel : Peel H
  cap : Cap H
  can : Can H
  diff : v ≠ w
  vt : Two H v
  wt : Two H w
  rv : Rigid H v
  rw : Rigid H w

private lemma Duo.swap (h : Duo H v w) : Duo H w v :=
  ⟨h.peel,h.cap,h.can,h.diff.symm,h.wt,h.vt,h.rw,h.rv⟩

private lemma Trap.duo (t : Trap G x y) : Duo G x y :=
  ⟨t.peel,t.cap,t.can,t.diff,t.vt,t.wt,t.locked.rigid_left,t.locked.swap.rigid_left⟩

private lemma Separate.duo (t : Separate G x y) : Duo G x y :=
  ⟨t.peel,t.cap,t.can,t.diff,t.vt,t.wt,t.rv,t.rw⟩

private lemma Duo.nonadj (d : Duo G v w) : ¬ G.Adj v w := by
  intro e
  have big := d.rv.wide d.vt d.can e
  have small := two_count.mp d.wt
  omega

private lemma Duo.push (d : Duo G v w) (e : G.Adj v x) (small : (nb G x).card ≤ 3) :
    ∃ H : SimpleGraph (Fin n), Duo H x w ∧ weight H < weight G := by
  obtain ⟨y,f,yx⟩ := d.rv.other d.can e.symm
  have xw : x ≠ w := fun eq => d.nonadj (eq ▸ e)
  have yw : y ≠ w := fun eq => d.nonadj (eq ▸ f)
  let H := detach G v x y
  have fv : Free H v := free_of_two_cuts d.vt e.symm f.symm yx.symm detach_le
    (fun t => detach_no t.symm) (fun t => detach_no' t.symm)
  have sx := nb_drop (H := H) detach_le e.symm (fun t => detach_no t.symm)
  have sy := nb_drop (H := H) detach_le f.symm (fun t => detach_no' t.symm)
  have tx : Two H x := two_count.mpr (by omega)
  have cy : (nb H y).card ≤ 3 := by have := d.cap y; omega
  have eq : H ⊔ edge v x ⊔ edge v y = G := detach_eq e f yx.symm
  have rv : Rigid (H ⊔ edge v x ⊔ edge v y) v := eq.symm ▸ d.rv
  have rw : Rigid (H ⊔ edge v x ⊔ edge v y) w := eq.symm ▸ d.rw
  have lock := rv.push_aux fv e.ne f.ne tx cy
  have keep := rw.keep rv fv e.ne f.ne yx.symm xw.symm yw.symm d.diff.symm tx cy
  exact ⟨H,⟨d.peel.anti detach_le,d.cap.anti detach_le,d.can.anti detach_le,
    xw,tx,d.wt.anti detach_le,lock.rigid_left,keep⟩,weight_drop detach_le e detach_no⟩

/-! ## A smallest forced pair has four distinct neighbors of degree four -/

private structure MinimalDuo (G : SimpleGraph (Fin n)) (v w : Fin n) : Prop extends Duo G v w where
  colors : ∀ K : SimpleGraph (Fin n), Peel K → Cap K → weight K < weight G → Can K
  min : ∀ K : SimpleGraph (Fin n), ∀ x y, Duo K x y → weight K < weight G → False

private lemma Critical.min_pair (g : Critical G) :
    ∃ (H : SimpleGraph (Fin n)) (x y : Fin n), MinimalDuo H x y := by
  let P (i : ℕ) := ∃ (H : SimpleGraph (Fin n)) (x y : Fin n), Duo H x y ∧ weight H = i
  obtain ⟨K,v,w,t,k⟩ := g.trap
  have pk : P (weight K) := ⟨K,v,w,t.duo,rfl⟩
  have ex : ∃ i, P i := ⟨_,pk⟩
  classical
  obtain ⟨H,x,y,d,eq⟩ := Nat.find_spec ex
  have below := (Nat.find_min' ex pk).trans_lt k
  refine ⟨H,x,y,d,fun J a b l => g.smaller J a b ((l.trans_eq eq).trans below),?_⟩
  intro L r s u lt
  exact Nat.find_min ex (lt.trans_eq eq) ⟨L,r,s,u,rfl⟩

private lemma MinimalDuo.swap (d : MinimalDuo G v w) : MinimalDuo G w v :=
  ⟨d.toDuo.swap,d.colors,d.min⟩

private lemma MinimalDuo.full (d : MinimalDuo G v w) (e : G.Adj v x) :
    (nb G x).card = 4 := by
  by_contra h
  have c := d.cap x
  obtain ⟨K,a,b⟩ := d.toDuo.push e (by omega)
  exact d.min K _ _ a b

private lemma Duo.meet (d : Duo G v w) (e : G.Adj v x) (f : G.Adj w x) : Trap G v w := by
  refine ⟨d.peel,d.cap,d.can,d.diff,d.vt,d.wt,?_⟩
  intro A B p
  by_cases tv : Tip A v
  · have bv := d.rv _ _ p tv
    have bw : ¬ Tip B w := fun tw =>
      d.rv.noMeet d.vt d.wt p.swap bv (fun a => d.rw _ _ p a tw) e f
    exact Or.inr ⟨bv,bw⟩
  · have aw : ¬ Tip A w := fun tw =>
      d.rv.noMeet d.vt d.wt p tv (d.rw _ _ p tw) e f
    exact Or.inl ⟨tv,aw⟩

private lemma MinimalDuo.apart (d : MinimalDuo G v w) (e : G.Adj v x) (f : G.Adj w x) : False := by
  obtain ⟨K,a,b,s,_,lt⟩ := (d.toDuo.meet e f).compress e.symm f.symm d.colors
  exact d.min K a b s.duo lt

private lemma MinimalDuo.distinct (d : MinimalDuo G v w) :
    Disjoint (nb G v) (nb G w) :=
  disjoint_left.mpr fun _ a b => d.apart (mem_nb.mp a) (mem_nb.mp b)

private lemma MinimalDuo.four (d : MinimalDuo G v w) :
    (nb G v ∪ nb G w).card = 4 := by
  rw [card_union_of_disjoint d.distinct,d.rv.deg d.vt d.can,d.rw.deg d.wt d.can]

private lemma enough (h : ∀ {n : ℕ} {H : SimpleGraph (Fin n)} {v w : Fin n}, MinimalDuo H v w → False) :
    R_arxiv_2007_06066_R3.H2 := by
  intro n G _ p c _ _
  apply Can.finish
  by_contra bad
  obtain ⟨J,hj⟩ := critical_exists (peel_of_deg p) (cap_of_max c) bad
  obtain ⟨H,v,w,t⟩ := hj.min_pair
  exact h t

/-! ## Deleting edges away from the forced pair -/

private lemma Rigid.down_one (r : Rigid (H ⊔ edge x y) w) (p : Paint H A B)
    (wx : w ≠ x) (wy : w ≠ y) (aw : Tip A w) (bw : Tip B w)
    (tx : Tip A x) (ty : Tip A y) (no : ¬ A.Reachable x y) : False :=
  r.contra (p.red.add tx ty no) p.blue
    (sup_le (p.le.trans (sup_le_sup le_sup_left le_rfl)) (le_sup_right.trans le_sup_left))
    (aw.after wx wy) bw

private lemma Rigid.down_leaf (r : Rigid (H ⊔ edge x y) w) (wx : w ≠ x) (wy : w ≠ y)
    (fx : Free H x) (cy : (nb H y).card ≤ 3) (xy : x ≠ y) : Rigid H w := by
  intro A B p aw bw
  by_cases ty : Tip A y
  · exact r.down_one p wx wy aw bw (fx.anti p.left).tip ty ((fx.anti p.left).unreach xy)
  have tb : Tip B y := by
    rw [tip_count] at ty ⊢
    have := p.sum_eq y
    omega
  exact r.down_one p.swap wx wy bw aw (fx.anti p.right).tip tb ((fx.anti p.right).unreach xy)

private lemma Rigid.down_tip (r : Rigid (H ⊔ edge x y) w) (wx : w ≠ x) (wy : w ≠ y)
    (tx : Tip H x) (ty : Two H y) (xy : x ≠ y) : Rigid H w := by
  intro A B p aw bw
  by_cases ta : Tip A y
  · by_cases tb : Tip B y
    · by_cases ar : A.Reachable x y
      · exact r.down_one p.swap wx wy bw aw (tx.anti p.right) tb
          (fun br => p.no_other tx xy ar.symm br.symm)
      exact r.down_one p wx wy aw bw (tx.anti p.left) ta ar
    exact r.down_one p wx wy aw bw (tx.anti p.left) ta
      (fun ar => (p.swap.free_two ty tb).unreach xy.symm ar.symm)
  have f := p.free_two ty ta
  exact r.down_one p.swap wx wy bw aw (tx.anti p.right) f.tip (fun br => f.unreach xy.symm br.symm)

private lemma MinimalDuo.exclude (d : MinimalDuo G v w) (le : H ≤ G) (e : G.Adj a b)
    (gone : ¬ H.Adj a b) (rv : Rigid H v) (rw : Rigid H w) : False :=
  d.min H v w ⟨d.peel.anti le,d.cap.anti le,d.can.anti le,d.diff,
    d.vt.anti le,d.wt.anti le,rv,rw⟩ (weight_drop le e gone)

private lemma MinimalDuo.avoid (d : MinimalDuo G v w) (e : G.Adj x y) (t : Two G x) :
    v ≠ y := by
  rintro rfl
  have a := d.full e.symm
  have b := two_count.mp t
  omega

private lemma MinimalDuo.noLeaf (d : MinimalDuo G v w) (e : G.Adj x y) : ¬ Tip G x := by
  intro f
  have sm := tip_count.mp f
  have vx : v ≠ x := by
    rintro rfl
    have := d.rv.deg d.vt d.can
    omega
  have wx : w ≠ x := by
    rintro rfl
    have := d.rw.deg d.wt d.can
    omega
  have t : Two G x := two_count.mpr (by omega)
  have k : Free (cut G x y) x := by
    intro u xu
    exact cut_no ((f (cut_le xu) e) ▸ xu)
  have lt := nb_drop (H := cut G x y) cut_le e.symm (fun h => cut_no h.symm)
  have c := d.cap y
  have q : (nb (cut G x y) y).card ≤ 3 := by omega
  have rv : Rigid (cut G x y ⊔ edge x y) v := (cut_eq e).symm ▸ d.rv
  have rw : Rigid (cut G x y ⊔ edge x y) w := (cut_eq e).symm ▸ d.rw
  exact d.exclude cut_le e cut_no (rv.down_leaf vx (d.avoid e t) k q e.ne)
    (rw.down_leaf wx (d.swap.avoid e t) k q e.ne)

private lemma MinimalDuo.high (d : MinimalDuo G v w) (e : G.Adj x y) (t : Two G x) :
    (nb G y).card = 4 := by
  by_cases vx : v = x
  · subst x
    exact d.full e
  by_cases wx : w = x
  · subst x
    exact d.swap.full e
  by_contra ne
  have c := d.cap y
  have lt := nb_drop (H := cut G x y) cut_le e.symm (fun h => cut_no h.symm)
  have q : Two (cut G x y) y := two_count.mpr (by omega)
  have k : Tip (cut G x y) x := t.lost cut_le e.symm (fun h => cut_no h.symm)
  have rv : Rigid (cut G x y ⊔ edge x y) v := (cut_eq e).symm ▸ d.rv
  have rw : Rigid (cut G x y ⊔ edge x y) w := (cut_eq e).symm ▸ d.rw
  exact d.exclude cut_le e cut_no (rv.down_tip vx (d.avoid e t) k q e.ne)
    (rw.down_tip wx (d.swap.avoid e t) k q e.ne)

private lemma Rigid.cross_out (r : Rigid (H ⊔ edge z x ⊔ edge z y) w) (p : Paint H A B)
    (wz : w ≠ z) (wx : w ≠ x) (wy : w ≠ y) (aw : Tip A w) (bw : Tip B w)
    (ta : Tip A z) (tb : Tip B z) (tx : Tip H x) (ty : Tip H y)
    (na : ¬ A.Reachable z x) (nb : ¬ B.Reachable z y) : False :=
  r.contra (p.red.add ta (tx.anti p.left) na) (p.blue.add tb (ty.anti p.right) nb)
    (sup_le (sup_le (p.le.trans (sup_le_sup le_sup_left le_sup_left))
      (le_sup_right.trans le_sup_left)) (le_sup_right.trans le_sup_right))
    (aw.after wz wx) (bw.after wz wy)

private lemma Rigid.fan_out (r : Rigid (H ⊔ edge z x ⊔ edge z y) w) (p : Paint H A B)
    (wz : w ≠ z) (wx : w ≠ x) (wy : w ≠ y) (aw : Tip A w) (bw : Tip B w)
    (zx : z ≠ x) (zy : z ≠ y) (tx : Tip H x) (ty : Tip H y)
    (free : Free A z) (na : ¬ A.Reachable x y) : False :=
  r.contra (p.red.fan free (tx.anti p.left) (ty.anti p.left) zx zy na) p.blue
    (sup_le (sup_le (p.le.trans (sup_le_sup (le_sup_left.trans le_sup_left) le_rfl))
      ((le_sup_right.trans le_sup_left).trans le_sup_left)) (le_sup_right.trans le_sup_left))
    ((aw.after wz wx).after wz wy) bw

private lemma Rigid.outside (r : Rigid (H ⊔ edge z x ⊔ edge z y) w) (p : Paint H A B)
    (wz : w ≠ z) (wx : w ≠ x) (wy : w ≠ y) (aw : Tip A w) (bw : Tip B w)
    (zx : z ≠ x) (zy : z ≠ y) (tz : Two H z) (tx : Tip H x) (ty : Tip H y)
    (na : ¬ A.Reachable x y) (nb : ¬ B.Reachable x y) : False := by
  by_cases ta : Tip A z
  · by_cases tb : Tip B z
    · by_cases ax : A.Reachable z x
      · exact r.cross_out p.swap wz wx wy bw aw tb ta tx ty
          (p.no_other tx zx.symm ax) (fun ay => na (ax.symm.trans ay))
      by_cases by' : B.Reachable z y
      · exact r.cross_out p.swap wz wx wy bw aw tb ta tx ty
          (fun bx => nb (bx.symm.trans by')) (p.swap.no_other ty zy.symm by')
      exact r.cross_out p wz wx wy aw bw ta tb tx ty ax by'
    exact r.fan_out p wz wx wy aw bw zx zy tx ty (p.swap.free_two tz tb) na
  exact r.fan_out p.swap wz wx wy bw aw zx zy tx ty (p.free_two tz ta) nb

private lemma Rigid.switch_out (r : Rigid (H ⊔ edge y b ⊔ edge z x ⊔ edge z y) w)
    (wz : w ≠ z) (wx : w ≠ x) (wy : w ≠ y) (wb : w ≠ b)
    (zx : z ≠ x) (zy : z ≠ y) (xy : x ≠ y) (yb : y ≠ b) (xb : x ≠ b)
    (tz : Two (H ⊔ edge y b) z) (tx : Tip (H ⊔ edge y b) x)
    (ty : Tip (H ⊔ edge y b) y) (no : ¬ H.Adj x b) (fy : Free H y) : Rigid (H ⊔ edge x b) w := by
  have aux (A B : SimpleGraph (Fin n)) (p : Paint (H ⊔ edge x b) A B)
      (aw : Tip A w) (bw : Tip B w) (e : A.Adj x b) : False := by
    have q := p.trim no e
    have f := fy.anti q.left
    have j := q.grow (fy _) f.tip ((p.red.two b).after_cut e) (f.unreach yb)
    have nr := still_separate f xy (remove_adj p.red.ac e)
    have ns : ¬ B.Reachable x y := fun a => (fy.anti q.right).unreach xy.symm a.symm
    exact r.outside j wz wx wy ((aw.anti cut_le).after wy wb) bw zx zy tz tx ty nr ns
  intro A B p aw bw
  rcases (p.edges x b).mp (put_adj _ xb) with e|e
  · exact aux A B p aw bw e
  · exact aux B A p.swap bw aw e

private def Plain (G : SimpleGraph (Fin n)) (v w x : Fin n) : Prop :=
  Two G x ∧ v ≠ x ∧ w ≠ x

private lemma MinimalDuo.plainTwins (d : MinimalDuo G v w) (e : G.Adj z x) (f : G.Adj z y)
    (xy : x ≠ y) (px : Plain G v w x) (py : Plain G v w y)
    (yb : G.Adj y b) : G.Adj x b := by
  by_cases bv : b = z
  · exact bv.symm ▸ e.symm
  by_contra bad
  have xb : x ≠ b := by
    rintro rfl
    have a := d.high yb py.1
    have c := two_count.mp px.1
    omega
  let J := detach G z x y
  let H := cut J y b
  have tx : Tip J x := px.1.lost detach_le e detach_no
  have ty : Tip J y := py.1.lost detach_le f detach_no'
  have tz : Two J z := d.cap.center e f xy
  have jy : J.Adj y b := detach_keep yb f.ne.symm bv
  have fy : Free H y := by
    intro u yu
    have eq := ty (cut_le yu) jy
    exact cut_no (eq ▸ yu)
  have no : ¬ H.Adj x b := fun g => bad (detach_le (cut_le g))
  have eq : H ⊔ edge y b = J := cut_eq jy
  have eq' : H ⊔ edge y b ⊔ edge z x ⊔ edge z y = G := by
    rw [eq]
    exact detach_eq e f xy
  let K := H ⊔ edge x b
  have peel : Peel K := (d.peel.anti (cut_le.trans detach_le)).add_tip
    (tx.anti cut_le) xb no
  have cap : Cap K := cap_switch
    (by rw [eq]; exact d.cap.anti detach_le) (tx.anti cut_le) xb no yb.ne (fy _)
  have lt : weight K < weight G := by
    unfold K
    rw [weight_add xb no,← weight_add yb.ne (fy _),eq]
    exact weight_drop detach_le e detach_no
  have keep (r : Fin n) (gr : Rigid G r) (rt : Two G r)
      (rx : r ≠ x) (ry : r ≠ y) (rz : r ≠ z) (rb : r ≠ b) :
      Rigid K r ∧ Two K r := by
    have r' : Rigid (H ⊔ edge y b ⊔ edge z x ⊔ edge z y) r := eq'.symm ▸ gr
    refine ⟨r'.switch_out rz rx ry rb e.ne f.ne xy yb.ne xb (eq.symm ▸ tz) (eq.symm ▸ tx)
      (eq.symm ▸ ty) no fy,?_⟩
    rw [two_count]
    unfold K
    rw [nb_add xb no,if_neg rx,if_neg rb]
    simpa using two_count.mp (rt.anti (show H ≤ G from cut_le.trans detach_le))
  obtain ⟨rv,vt⟩ := keep v d.rv d.vt px.2.1 py.2.1
    (d.avoid e.symm px.1) (d.avoid yb py.1)
  obtain ⟨rw,wt⟩ := keep w d.rw d.wt px.2.2 py.2.2
    (d.swap.avoid e.symm px.1) (d.swap.avoid yb py.1)
  exact d.min K v w ⟨peel,cap,d.colors K peel cap lt,d.diff,vt,wt,rv,rw⟩ lt

private lemma MinimalDuo.other (h : MinimalDuo G v w) (e : G.Adj z x) :
    ∃ b, G.Adj x b ∧ b ≠ z := by
  by_contra! bad
  exact h.noLeaf e.symm (fun _ _ a b => (bad _ a).trans (bad _ b).symm)

private lemma MinimalDuo.twinMate (d : MinimalDuo G v w) (e : G.Adj z x) (f : G.Adj z y)
    (xy : x ≠ y) (px : Plain G v w x) (py : Plain G v w y) :
    ∃ b, G.Adj b x ∧ G.Adj b y ∧ z ≠ b ∧ v ≠ b ∧ w ≠ b := by
  obtain ⟨b,yb,bz⟩ := d.other f
  exact ⟨b,(d.plainTwins e f xy px py yb).symm,yb.symm,bz.symm,
    d.avoid yb py.1,d.swap.avoid yb py.1⟩

private lemma MinimalDuo.pivot (d : MinimalDuo G v w) :
    ∃ z x y, G.Adj z x ∧ G.Adj z y ∧ x ≠ y ∧ Two G x ∧ Two G y := by
  classical
  let s := univ.filter fun u => ¬ Two G u
  have mem (v) : v ∈ s ↔ ¬ Two G v := by simp [s]
  have ne : s.Nonempty := by
    have non := d.rv.deg d.vt d.can
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (nb G v).card by omega)
    have c := d.full (mem_nb.mp hx)
    exact ⟨x,(mem _).mpr (fun t => by have := two_count.mp t; omega)⟩
  obtain ⟨z,hz,hc⟩ := d.peel s ne
  have big := (mem z).mp hz
  rw [two_count] at big
  have hsum := card_sdiff_add_card_inter (nb G z) s
  rw [inter_comm] at hc
  have arm (i) (hi : i ∈ nb G z \ s) : G.Adj z i ∧ Two G i :=
    ⟨mem_nb.mp (mem_sdiff.mp hi).1,not_not.mp (fun t => (mem_sdiff.mp hi).2 ((mem i).mpr t))⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (nb G z \ s).card by omega)
  have eq := d.high (arm _ hx).1.symm (arm _ hx).2
  obtain ⟨y,hy,u,hu,yu⟩ := one_lt_card.mp (show 1 < (nb G z \ s).card by omega)
  exact ⟨z,y,u,(arm _ hy).1,(arm _ hu).1,yu,(arm _ hy).2,(arm _ hu).2⟩

/-! ## Restoring a square while preserving a terminal condition -/

private def Away (z v w x y : Fin n) : Prop :=
  z ≠ v ∧ z ≠ w ∧ z ≠ x ∧ z ≠ y

private lemma Away.swap (o : Away z v w x y) : Away z w v x y :=
  ⟨o.2.1,o.1,o.2.2⟩

private lemma Rigid.corners_branch (r : Rigid (square H v w x y) z) (t : Corners H v w x y)
    (o : Away z v w x y) (p : Paint H A B) (az : Tip A z) (bz : Tip B z)
    (f : Free A v) (b : Tip B w) (w2 : Two H w) : False := by
  obtain ⟨zv,zw,zx,zy⟩ := o
  by_cases c : Tip A w
  · apply r.contra ((t.anti p.left).three p.red f c) (p.blue.leaf (t.fy.anti p.right) b t.wy)
      _ (((az.after zw zx).after zv zx).after zv zy) (bz.after zw zy)
    intro u v e
    simp only [square,sup_adj,p.edges] at e ⊢
    tauto
  · apply r.contra ((t.anti p.left).fork p.red f) ((t.swap.anti p.right).fork p.blue
      (p.free_two w2 c)) _ ((az.after zv zx).after zv zy) ((bz.after zw zx).after zw zy)
    intro u v e
    simp only [square,sup_adj,p.edges] at e ⊢
    tauto

private lemma Rigid.corners_good (r : Rigid (square H v w x y) z) (t : Corners H v w x y)
    (o : Away z v w x y) (p : Paint H A B) (az : Tip A z) (bz : Tip B z)
    (v2 : Two H v) (w2 : Two H w) (a : Tip A v) (b : Tip B w) : False := by
  by_cases d : Tip B v
  · by_cases c : Tip A w
    · obtain ⟨zv,zw,zx,zy⟩ := o
      apply r.contra ((t.anti p.left).parallel p.red a c)
        ((t.flip.anti p.right).parallel p.blue d b)
        _ ((az.after zv zx).after zw zy) ((bz.after zv zy).after zw zx)
      intro u v e
      simp only [square,sup_adj,p.edges] at e ⊢
      tauto
    · rw [square_comm] at r
      exact r.corners_branch t.swap o.swap p.swap bz az (p.free_two w2 c) a v2
  · exact r.corners_branch t o p az bz (p.swap.free_two v2 d) b w2

private lemma Rigid.corners_blocked (r : Rigid (square H v w x y) z) (t : Corners H v w x y)
    (o : Away z v w x y) (v2 : Two H v) (w2 : Two H w) (p : Paint H A B)
    (az : Tip A z) (bz : Tip B z) : (¬ Tip A v ∧ ¬ Tip A w) ∨ (¬ Tip B v ∧ ¬ Tip B w) := by
  by_cases a : Tip A v
  · have bw : ¬ Tip B w := r.corners_good t o p az bz v2 w2 a
    have aw := (p.swap.free_two w2 bw).tip
    exact Or.inr ⟨fun bv => r.corners_good t o p.swap bz az v2 w2 bv aw,bw⟩
  · have bv := (p.free_two v2 a).tip
    exact Or.inl ⟨a,fun aw => r.corners_good t o p.swap bz az v2 w2 bv aw⟩

private lemma Paint.change (p : Paint H A B) (e : H.Adj v u)
    (bv : Free B v) (bu : Tip B u) : Paint H (cut A v u) (B ⊔ edge v u) := by
  have av := ((p.edges _ _).mp e).resolve_right (bv _)
  have pc : Paint (cut H v u) (cut A v u) B := by
    apply Paint.trim _ cut_no av
    rwa [cut_eq e]
  have q := pc.swap.grow cut_no bv.tip bu (bv.unreach e.ne)
  rw [cut_eq e] at q
  exact q.swap

private lemma Rigid.corners_near (r : Rigid (square H v w x y) z) (t : Corners H v w x y)
    (o : Away z v w x y) (v2 : Two H v) (w2 : Two H w) (e : H.Adj v u)
    (u2 : Two H u) (zu : z ≠ u) : Rigid H z := by
  have aux (A B : SimpleGraph (Fin n)) (p : Paint H A B) (az : Tip A z)
      (bz : Tip B z) (a : ¬ Tip A v) : False := by
    have f := p.free_two v2 a
    have av := ((p.edges _ _).mp e).resolve_right (f _)
    have bu : Tip B u := by
      by_contra bad
      exact p.swap.free_two u2 bad _ av.symm
    have q := p.change e f bu
    have tv := (p.red.two v).lost (H := cut A v u) cut_le av.symm (fun h => cut_no h.symm)
    rcases r.corners_blocked t o v2 w2 q (az.anti cut_le) (bz.after o.1 zu) with h|h
    · exact h.1 tv
    · exact h.1 f.after
  intro A B p az bz
  rcases r.corners_blocked t o v2 w2 p az bz with h|h
  · exact aux A B p az bz h.1
  · exact aux B A p.swap bz az h.1

private lemma Paint.free_side (p : Paint H A B) (tu : Tip H u) : Free A u ∨ Free B u := by
  by_cases f : Free A u
  · exact Or.inl f
  unfold Free at f
  push Not at f
  obtain ⟨z,e⟩ := f
  exact Or.inr (p.free_other tu e)

private lemma Rigid.corners_self (r : Rigid (square H v w x y) z) (t : Corners H v w x y)
    (o : Away z v w x y) (v2 : Two H v) (w2 : Two H w) (e : H.Adj v z)
    (z2 : Two H z) : Rigid (cut H v z) w := by
  have tv := v2.lost (H := cut H v z) cut_le e.symm (fun h => cut_no h.symm)
  have tz := z2.lost (H := cut H v z) cut_le e cut_no
  have aux (A B : SimpleGraph (Fin n)) (p : Paint (cut H v z) A B)
      (aw : Tip A w) (bw : Tip B w) (fz : Free A z) : False := by
    have q := p.grow cut_no (tv.anti p.left) fz.tip (fun a => fz.unreach e.ne.symm a.symm)
    rw [cut_eq e] at q
    rcases r.corners_blocked t o v2 w2 q (fz.after_rev e.ne) (tz.anti p.right) with h | h
    · exact h.2 (aw.after t.vw.symm o.2.1.symm)
    · exact h.2 bw
  intro A B p aw bw
  rcases p.free_side tz with f | f
  · exact aux A B p aw bw f
  · exact aux B A p.swap bw aw f

private lemma MinimalDuo.third_self (d : MinimalDuo G v w) (sub : H ≤ G) (lt : weight H < weight G)
    (t : Corners H z b x y) (o : Away v z b x y) (o' : Away w z b x y)
    (tz : Two H z) (tb : Two H b) (eq : square H z b x y = G) (e : H.Adj z v) : False := by
  have rv : Rigid (square H z b x y) v := eq.symm ▸ d.rv
  have rw : Rigid (square H z b x y) w := eq.symm ▸ d.rw
  have tv := d.vt.anti sub
  have forced := rv.corners_self t o tz tb e tv
  have guard := rw.corners_near t o' tz tb e tv d.diff.symm
  have c := tz.lost (H := cut H z v) cut_le e.symm (fun h => cut_no h.symm)
  have two : Two (cut H z v) v := tv.anti cut_le
  have keep : Rigid (cut H z v) w := by
    have rw' : Rigid (cut H z v ⊔ edge z v) w := (cut_eq e).symm ▸ guard
    exact rw'.down_tip o'.1 d.diff.symm c two e.ne
  have le : cut H z v ≤ G := cut_le.trans sub
  exact d.min _ b w ⟨d.peel.anti le,d.cap.anti le,d.can.anti le,o'.2.1.symm,tb.anti cut_le,
    d.wt.anti le,forced,keep⟩ ((weight_drop cut_le e cut_no).trans lt)

private lemma MinimalDuo.third (d : MinimalDuo G v w) (e : G.Adj z x) (f : G.Adj z y) (xy : x ≠ y)
    (px : Plain G v w x) (py : Plain G v w y) (g : G.Adj z u)
    (ux : u ≠ x) (uy : u ≠ y) (tu : Two G u) : False := by
  obtain ⟨b,bx,by',zb,vb,wb⟩ := d.twinMate e f xy px py
  let J := detach G z x y
  let H := detach J b x y
  have sub : H ≤ G := detach_le.trans detach_le
  have ex : ¬ H.Adj z x := fun a => detach_no (detach_le a)
  have ey : ¬ H.Adj z y := fun a => detach_no' (detach_le a)
  have jx : J.Adj b x := detach_keep bx zb.symm e.ne.symm
  have jy : J.Adj b y := detach_keep by' zb.symm f.ne.symm
  have fx := free_of_two_cuts px.1 e bx zb sub ex detach_no
  have fy := free_of_two_cuts py.1 f by' zb sub ey detach_no'
  have t : Corners H z b x y :=
    ⟨fx,fy,xy,e.ne,f.ne,bx.ne,by'.ne,zb⟩
  have tz : Two H z := (d.cap.center e f xy).anti detach_le
  have tb : Two H b := (d.cap.anti detach_le).center jx jy xy
  have eq : square H z b x y = G := by
    rw [square_comm]
    unfold square H
    rw [detach_eq jx jy xy]
    exact detach_eq e f xy
  have o : Away v z b x y := ⟨d.avoid e.symm px.1,vb,px.2.1,py.2.1⟩
  have o' : Away w z b x y := ⟨d.swap.avoid e.symm px.1,wb,px.2.2,py.2.2⟩
  have lt := weight_drop sub e ex
  have gj : J.Adj z u := cut_yes (cut_yes g (.inr ux) (.inl e.ne)) (.inr uy) (.inl f.ne)
  have gh : H.Adj z u := cut_yes (cut_yes gj (.inl zb) (.inl e.ne)) (.inl zb) (.inl f.ne)
  by_cases vu : v = u
  · subst u
    exact d.third_self sub lt t o o' tz tb eq gh
  by_cases wu : w = u
  · subst u
    exact d.swap.third_self sub lt t o' o tz tb eq gh
  have rv : Rigid (square H z b x y) v := eq.symm ▸ d.rv
  have rw : Rigid (square H z b x y) w := eq.symm ▸ d.rw
  exact d.exclude sub e ex (rv.corners_near t o tz tb gh (tu.anti sub) vu)
    (rw.corners_near t o' tz tb gh (tu.anti sub) wu)

private lemma MinimalDuo.atMostTwo (d : MinimalDuo G v w) (e : G.Adj z x) (f : G.Adj z y)
    (g : G.Adj z a) (tx : Two G x) (ty : Two G y) (ta : Two G a) :
    x = y ∨ x = a ∨ y = a := by
  by_contra! bad
  obtain ⟨xy,xa,ya⟩ := bad
  have other (i j : Fin n) (ei : G.Adj z i) (ej : G.Adj z j)
      (ij : i ≠ j) (tj : Two G j) (pi : v = i ∨ w = i) : Plain G v w j := by
    rcases pi with rfl|rfl
    · exact ⟨tj,ij,fun h => d.apart ei.symm (h.symm ▸ ej.symm)⟩
    · exact ⟨tj,fun h => d.apart (h.symm ▸ ej.symm) ei.symm,ij⟩
  by_cases mx : v = x ∨ w = x
  · exact d.third f g ya (other x y e f xy ty mx) (other x a e g xa ta mx) e xy xa tx
  by_cases my : v = y ∨ w = y
  · exact d.third e g xa (other y x f e xy.symm tx my) (other y a f g ya ta my) f xy.symm ya ty
  exact d.third e f xy ⟨tx,fun h => mx (.inl h),fun h => mx (.inr h)⟩
    ⟨ty,fun h => my (.inl h),fun h => my (.inr h)⟩ g xa.symm ya.symm ta

/-! ## Reachability after a switch and exclusion of twins -/

private lemma Rigid.mustLink (r : Rigid H v) (v2 : Two H v) (x2 : Two H x)
    (p : Paint H A B) (a : ¬ Tip A v) (e : H.Adj v z) (f : B.Adj x z) :
    (cut A v z).Reachable x z := by
  have fv := p.free_two v2 a
  have av := ((p.edges _ _).mp e).resolve_right (fv _)
  have vx : v ≠ x := fun eq => fv _ (eq.symm ▸ f)
  have ta := (p.red.two z).after_cut av
  have tb := (p.blue.two z).after_cut f
  have tx : Tip A x := x2.lost p.left (p.right f).symm (fun h => p.sep h f.symm)
  have fb := fv.anti (cut_le (u := x) (v := z))
  by_contra bad
  have ha := (p.red.anti cut_le).add (tx.anti cut_le) ta bad
  have hb := (p.blue.anti cut_le).add fb.tip tb (fb.unreach e.ne)
  have tv := (p.red.two v).lost (H := cut A v z) cut_le av.symm (fun h => cut_no h.symm)
  apply r.contra ha hb _ (tv.after vx e.ne) fb.after
  apply p.le.trans
  exact sup_le (cut_recover.trans (sup_le (le_sup_left.trans le_sup_left)
    (le_sup_right.trans le_sup_right))) (cut_recover.trans
      (sup_le (le_sup_left.trans le_sup_right) (le_sup_right.trans le_sup_left)))

private lemma Rigid.noTwinAux (r : Rigid H v) (v2 : Two H v) (x2 : Two H x)
    (p : Paint H A B) (a : ¬ Tip A v) (e : H.Adj v z) (e' : H.Adj v b)
    (f : B.Adj x z) (g : H.Adj x b) (zb : z ≠ b) (vx : v ≠ x) : False := by
  have fv := p.free_two v2 a
  have av := ((p.edges _ _).mp e').resolve_right (fv _)
  have ax : A.Adj x b := ((p.edges _ _).mp g).resolve_right fun h =>
    r.noMeet v2 x2 p a (fun t => zb (t f h)) e (p.right f)
  have tv := (p.red.two v).lost (H := cut A v z) cut_le
    (((p.edges _ _).mp e).resolve_right (fv _)).symm (fun h => cut_no h.symm)
  have tx : Tip A x := x2.lost p.left (p.right f).symm (fun h => p.sep h f.symm)
  have k : (cut A v z).Adj v b := cut_yes av (.inr zb.symm) (.inl e.ne)
  have path := r.mustLink v2 x2 p a e f
  have bad := reach_closed path (fun i => i = x ∨ i = b ∨ i = v) (.inl rfl) (by
    intro i j hj ij
    rcases hj with h|h|h <;> subst i
    · exact .inr (.inl (tx (cut_le ij) ax))
    · rcases (p.red.two b av.symm ax.symm (cut_le ij)).resolve_left vx with h|h
      · exact .inr (.inr h.symm)
      · exact .inl h.symm
    · exact .inr (.inl (tv ij k)))
  exact bad.elim f.ne.symm (fun h => h.elim zb e.ne.symm)

private lemma Rigid.noTwin (r : Rigid H v) (v2 : Two H v) (x2 : Two H x) (h : Can H)
    (e : H.Adj v z) (e' : H.Adj v b) (f : H.Adj x z) (g : H.Adj x b)
    (zb : z ≠ b) (vx : v ≠ x) : False := by
  have aux (A B : SimpleGraph (Fin n)) (p : Paint H A B) (a : ¬ Tip A v) : False := by
    have fv := p.free_two v2 a
    have av := ((p.edges _ _).mp e).resolve_right (fv _)
    have av' := ((p.edges _ _).mp e').resolve_right (fv _)
    have ax := ((p.edges _ _).mp f).resolve_right fun t =>
      r.noTwinAux v2 x2 p a e e' t g zb vx
    have ax' := ((p.edges _ _).mp g).resolve_right fun t =>
      r.noTwinAux v2 x2 p a e' e t f zb.symm vx
    apply remove_adj p.red.ac av
    have k : (cut A v z).Adj v b := cut_yes av' (.inr zb.symm) (.inl e.ne)
    have l : (cut A v z).Adj b x := cut_yes ax'.symm (.inl e'.ne.symm) (.inl zb.symm)
    have m : (cut A v z).Adj x z := cut_yes ax (.inl vx.symm) (.inl f.ne)
    exact k.reachable.trans (l.reachable.trans m.reachable)
  obtain ⟨A,B,p⟩ := h.paint
  by_cases t : Tip A v
  · exact aux B A p.swap (r _ _ p t)
  exact aux A B p t

/-! ## Restrictions on terminal colors after compression -/

private def Opens (G : SimpleGraph (Fin n)) (x : Fin n) : Prop :=
  ∃ A B, Paint G A B ∧ Tip A x ∧ Tip B x

private lemma opens_iff : Opens G x ↔ ¬ Rigid G x := by
  unfold Rigid Opens
  push Not
  simp only [and_true]

private lemma Rigid.pick (r : Rigid (H ⊔ edge z x ⊔ edge z y) x) (p : Paint H A B)
    (zx : z ≠ x) (_zy : z ≠ y) (xy : x ≠ y) (tx : Tip H x) (ty : Tip H y)
    (az : Tip A z) (bz : Tip B z) (fx : Free A x) (ny : ¬ B.Reachable z y) : False := by
  have ha := p.red.leaf fx az zx
  have hb := p.blue.add bz (ty.anti p.right) ny
  apply r.contra ha hb _ (fx.after_rev zx) ((tx.anti p.right).after zx.symm xy)
  exact sup_le (sup_le (p.le.trans (sup_le_sup le_sup_left le_sup_left))
    (le_sup_right.trans le_sup_left)) (le_sup_right.trans le_sup_right)

private def Restraint (G : SimpleGraph (Fin n)) (x z b : Fin n) : Prop :=
  ∀ A B, Paint G A B → A.Adj x b →
    (¬ Tip A z → Tip A x) ∧ (Tip A x → ¬ Tip A z) ∧
    (Tip A z → Tip B z → (cut A x b).Reachable z b)

private lemma Rigid.restrain (r : Rigid (H ⊔ edge y b ⊔ edge z x ⊔ edge z y) x)
    (tz : Two (H ⊔ edge y b) z) (tx : Tip (H ⊔ edge y b) x)
    (ty : Tip (H ⊔ edge y b) y) (fy : Free H y) (no : ¬ H.Adj x b)
    (xy : x ≠ y) (yb : y ≠ b) (zx : z ≠ x) (zy : z ≠ y) (zb : z ≠ b)
    (xa : H.Adj x a) : Restraint (H ⊔ edge x b) x z b := by
  intro A B p e
  have q := p.trim no e
  have f := fy.anti q.left
  have j := q.grow (fy _) f.tip ((p.red.two b).after_cut e) (f.unreach yb)
  have nr := still_separate f xy (remove_adj p.red.ac e)
  have ns : ¬ B.Reachable x y := fun r => (fy.anti q.right).unreach xy.symm r.symm
  have az (t : Tip A z) := (t.anti (cut_le (u := x) (v := b))).after zy zb
  have inv (t : Tip A x) : Free (cut A x b ⊔ edge y b) x := by
    have l : Free (cut A x b) x := by
      intro i h
      exact cut_no ((t (cut_le h) e) ▸ h)
    exact l.away e.ne xy
  constructor
  · intro nz
    have nz' : ¬ Tip (cut A x b ⊔ edge y b) z := by
      intro h
      apply nz
      have k := (h.anti (show cut A x b ≤ cut A x b ⊔ edge y b from le_sup_left)).after zx zb
      rwa [cut_eq e] at k
    have h := r.mustSame j.swap zx zy xy tx ty (j.free_two tz nz') ns
    have s : Free (cut A x b) x := h.anti le_sup_left
    have k := s.after (x := b)
    rwa [cut_eq e] at k
  constructor
  · intro t l
    by_cases bz : Tip B z
    · exact r.pick j zx zy xy tx ty (az l) bz (inv t)
        (fun g => (fy.anti q.right).unreach zy.symm g.symm)
    have bx := r.mustSame j zx zy xy tx ty (j.swap.free_two tz bz) nr
    have ax := ((p.edges x a).mp (Or.inl xa)).resolve_right (bx _)
    exact no ((t ax e) ▸ xa)
  · intro t s
    by_contra missing
    have nt : ¬ Tip A x := fun hx =>
      r.pick j zx zy xy tx ty (az t) s (inv hx)
        (fun g => (fy.anti q.right).unreach zy.symm g.symm)
    have hb : Free B x := by
      by_contra g
      unfold Free at g
      push Not at g
      obtain ⟨i,k⟩ := g
      have l := j.swap.free_other tx k
      have m := (l.anti (show cut A x b ≤ cut A x b ⊔ edge y b from le_sup_left)).after (x := b)
      rw [cut_eq e] at m
      exact nt m
    exact r.pick j.swap zx zy xy tx ty s (az t) hb (still_separate f zy missing)

private lemma Restraint.splits (h : Restraint G x z b) (e : G.Adj x b)
    (p : Paint G A B) (ax : Tip A x) (bx : Tip B x) (az : Tip A z) (bz : Tip B z) : False := by
  rcases (p.edges _ _).mp e with l | l
  · exact (h A B p l).2.1 ax az
  · exact (h B A p.swap l).2.1 bx bz

private structure Constricted (G : SimpleGraph (Fin n)) (x z w b : Fin n) : Prop where
  peel : Peel G
  cap : Cap G
  can : Can G
  xz : x ≠ z
  xw : x ≠ w
  zw : z ≠ w
  xt : Two G x
  zt : Two G z
  wt : Two G w
  anchor : G.Adj x b
  forced : Rigid G w
  openX : Opens G x
  openZ : Opens G z
  stop : Restraint G x z b

private lemma MinimalDuo.constrict (d : MinimalDuo G v w) (e : G.Adj z v) (f : G.Adj z y) (vy : v ≠ y)
    (ty : Two G y) (yb : G.Adj y b) (bv : b ≠ z) :
    ∃ K : SimpleGraph (Fin n), Constricted K v z w b ∧ weight K < weight G := by
  obtain ⟨a,va,az⟩ := d.other e
  have wy : w ≠ y := fun h => d.apart e.symm (h.symm ▸ f.symm)
  have wz := d.swap.avoid e.symm d.vt
  have wb := d.swap.avoid yb ty
  have vb := d.avoid yb ty
  let J := detach G z v y
  let H := cut J y b
  have tx : Tip J v := d.vt.lost detach_le e detach_no
  have t : Tip J y := ty.lost detach_le f detach_no'
  have tz : Two J z := d.cap.center e f vy
  have jx : J.Adj v a := detach_keep va e.ne.symm az
  have jy : J.Adj y b := detach_keep yb f.ne.symm bv
  have hx : H.Adj v a := cut_yes jx (.inl vy) (.inl vb)
  have fy : Free H y := by
    intro u yu
    have eq := t (cut_le yu) jy
    exact cut_no (eq ▸ yu)
  have no : ¬ H.Adj v b := fun g =>
    d.rv.noTwin d.vt ty d.can e.symm (detach_le (cut_le g)) f.symm yb bv.symm vy
  have eq : H ⊔ edge y b = J := cut_eq jy
  have eq' : H ⊔ edge y b ⊔ edge z v ⊔ edge z y = G := by
    rw [eq]
    exact detach_eq e f vy
  let K := H ⊔ edge v b
  have peel : Peel K := (d.peel.anti (cut_le.trans detach_le)).add_tip
    (tx.anti cut_le) vb no
  have cap : Cap K := cap_switch
    (by rw [eq]; exact d.cap.anti detach_le) (tx.anti cut_le) vb no yb.ne (fy _)
  have lt : weight K < weight G := by
    unfold K
    rw [weight_add vb no,← weight_add yb.ne (fy _),eq]
    exact weight_drop detach_le e detach_no
  have can := d.colors K peel cap lt
  have rv : Rigid (H ⊔ edge y b ⊔ edge z v ⊔ edge z y) v := eq'.symm ▸ d.rv
  have rw : Rigid (H ⊔ edge y b ⊔ edge z v ⊔ edge z y) w := eq'.symm ▸ d.rw
  have guard : Rigid K w := rw.switch_out wz d.diff.symm wy wb e.ne f.ne vy yb.ne vb
    (eq.symm ▸ tz) (eq.symm ▸ tx) (eq.symm ▸ t) no fy
  have stop : Restraint K v z b := rv.restrain (eq.symm ▸ tz) (eq.symm ▸ tx)
    (eq.symm ▸ t) fy no vy yb.ne e.ne f.ne bv.symm hx
  have vt : Two K v := by
    rw [two_count]
    unfold K
    rw [nb_add vb no,if_pos rfl,if_neg vb]
    have := tip_count.mp (tx.anti (show H ≤ J from cut_le))
    omega
  have zt : Two K z := by
    rw [two_count]
    unfold K
    rw [nb_add vb no,if_neg e.ne,if_neg bv.symm]
    simpa using two_count.mp (tz.anti (show H ≤ J from cut_le))
  have wt : Two K w := by
    rw [two_count]
    unfold K
    rw [nb_add vb no,if_neg d.diff.symm,if_neg wb]
    simpa using two_count.mp (d.wt.anti (show H ≤ G from cut_le.trans detach_le))
  have op (i : Fin n) (iw : i ≠ w) (it : Two K i) : Opens K i := by
    exact opens_iff.mpr fun ri =>
      d.min K i w ⟨peel,cap,can,iw,it,wt,ri,guard⟩ lt
  exact ⟨K,⟨peel,cap,can,e.ne.symm,d.diff,wz.symm,vt,zt,wt,put_adj _ vb,guard,
    op v d.diff vt,op z wz.symm zt,stop⟩,lt⟩

private lemma Constricted.witness (h : Constricted G x z w b) :
    ∃ A B, Paint G A B ∧ Tip A z ∧ Tip B z ∧ ¬ Tip A x ∧ A.Adj x b ∧
      (cut A x b).Reachable z b := by
  obtain ⟨A,B,p,s,t⟩ := h.openZ
  rcases (p.edges _ _).mp h.anchor with e|e
  · exact ⟨A,B,p,s,t,fun a => (h.stop _ _ p e).2.1 a s,e,(h.stop _ _ p e).2.2 s t⟩
  · exact ⟨B,A,p.swap,t,s,fun a => (h.stop _ _ p.swap e).2.1 a t,e,(h.stop _ _ p.swap e).2.2 t s⟩

private def BothMono (A B : SimpleGraph (Fin n)) (x y : Fin n) : Prop :=
  (¬ Tip A x ∨ ¬ Tip B x) ∧ (¬ Tip A y ∨ ¬ Tip B y)

private def SameMono (A B : SimpleGraph (Fin n)) (x y : Fin n) : Prop :=
  (¬ Tip A x ∧ ¬ Tip A y) ∨ (¬ Tip B x ∧ ¬ Tip B y)

private structure Divided (G : SimpleGraph (Fin n)) (v w z b : Fin n) : Prop where
  peel : Peel G
  cap : Cap G
  can : Can G
  vw : v ≠ w
  zb : z ≠ b
  vz : v ≠ z
  vb : v ≠ b
  wz : w ≠ z
  wb : w ≠ b
  vt : Two G v
  wt : Two G w
  zt : Two G z
  bt : Two G b
  left : Opens G v ∨ Opens G w
  right : Opens G z ∨ Opens G b
  barrier : ∀ A B, Paint G A B → BothMono A B v w ∨ SameMono A B z b

private lemma MinimalDuo.opens_one (d : MinimalDuo G v w) (le : H ≤ G) (lt : weight H < weight G)
    (xy : x ≠ y) (tx : Two H x) (ty : Two H y) : Opens H x ∨ Opens H y := by
  rw [opens_iff,opens_iff]
  by_cases r : Rigid H y
  · exact Or.inl fun q => d.min H x y ⟨d.peel.anti le,d.cap.anti le,d.can.anti le,xy,tx,ty,q,r⟩ lt
  exact Or.inr r

private lemma MinimalDuo.divide (d : MinimalDuo G v w) (e : G.Adj z x) (f : G.Adj z y)
    (xy : x ≠ y) (px : Plain G v w x) (py : Plain G v w y) :
    ∃ (H : SimpleGraph (Fin n)) (b : Fin n), Divided H v w z b ∧ weight H < weight G := by
  obtain ⟨b,bx,by',zb,vb,wb⟩ := d.twinMate e f xy px py
  let J := detach G z x y
  let H := detach J b x y
  have sub : H ≤ G := detach_le.trans detach_le
  have ex : ¬ H.Adj z x := fun a => detach_no (detach_le a)
  have ey : ¬ H.Adj z y := fun a => detach_no' (detach_le a)
  have jx : J.Adj b x := detach_keep bx zb.symm e.ne.symm
  have jy : J.Adj b y := detach_keep by' zb.symm f.ne.symm
  have fx := free_of_two_cuts px.1 e bx zb sub ex detach_no
  have fy := free_of_two_cuts py.1 f by' zb sub ey detach_no'
  have t : Corners H z b x y := ⟨fx,fy,xy,e.ne,f.ne,bx.ne,by'.ne,zb⟩
  have tz : Two H z := (d.cap.center e f xy).anti detach_le
  have tb : Two H b := (d.cap.anti detach_le).center jx jy xy
  have eq : square H z b x y = G := by
    rw [square_comm]
    unfold square H
    rw [detach_eq jx jy xy]
    exact detach_eq e f xy
  have o : Away v z b x y := ⟨d.avoid e.symm px.1,vb,px.2.1,py.2.1⟩
  have o' : Away w z b x y := ⟨d.swap.avoid e.symm px.1,wb,px.2.2,py.2.2⟩
  have lt := weight_drop sub e ex
  have rv : Rigid (square H z b x y) v := eq.symm ▸ d.rv
  have rw : Rigid (square H z b x y) w := eq.symm ▸ d.rw
  have vt := d.vt.anti sub
  have wt := d.wt.anti sub
  refine ⟨H,b,⟨d.peel.anti sub,d.cap.anti sub,d.can.anti sub,d.diff,zb,o.1,vb,o'.1,wb,vt,wt,tz,tb,
    d.opens_one sub lt d.diff vt wt,d.opens_one sub lt zb tz tb,?_⟩,lt⟩
  intro A B p
  by_cases s : SameMono A B z b
  · exact Or.inr s
  exact Or.inl ⟨or_iff_not_imp_left.mpr fun a h =>
    s (rv.corners_blocked t o tz tb p (not_not.mp a) h),
    or_iff_not_imp_left.mpr fun a h => s (rw.corners_blocked t o' tz tb p (not_not.mp a) h)⟩

private lemma Divided.witness (h : Divided G v w z b) :
    ∃ A B, Paint G A B ∧ ¬ Tip A z ∧ ¬ Tip A b ∧ ((Tip A v ∧ Tip B v) ∨ (Tip A w ∧ Tip B w)) := by
  have ex : ∃ A B, Paint G A B ∧ ((Tip A v ∧ Tip B v) ∨ (Tip A w ∧ Tip B w)) := by
    rcases h.left with ⟨A,B,p,a,c⟩|⟨A,B,p,a,c⟩
    · exact ⟨A,B,p,Or.inl ⟨a,c⟩⟩
    · exact ⟨A,B,p,Or.inr ⟨a,c⟩⟩
  obtain ⟨A,B,p,s⟩ := ex
  rcases h.barrier _ _ p with l|⟨a,c⟩|⟨a,c⟩
  · unfold BothMono at l
    tauto
  · exact ⟨A,B,p,a,c,s⟩
  · exact ⟨B,A,p.swap,a,c,s.imp And.symm And.symm⟩

private lemma MinimalDuo.smaller_forms (d : MinimalDuo G v w) :
    (∃ (K : SimpleGraph (Fin n)) (r z s b : Fin n), Constricted K r z s b ∧ weight K < weight G) ∨
      ∃ (H : SimpleGraph (Fin n)) (z b : Fin n), Divided H v w z b ∧ weight H < weight G := by
  obtain ⟨z,x,y,e,f,xy,tx,ty⟩ := d.pivot
  obtain ⟨b,g,bz⟩ := d.other f
  obtain ⟨a,k,az⟩ := d.other e
  by_cases vx : v = x
  · subst x
    obtain ⟨K,q⟩ := d.constrict e f xy ty g bz
    exact Or.inl ⟨K,v,z,w,b,q⟩
  by_cases wx : w = x
  · subst x
    obtain ⟨K,q⟩ := d.swap.constrict e f xy ty g bz
    exact Or.inl ⟨K,w,z,v,b,q⟩
  by_cases vy : v = y
  · subst y
    obtain ⟨K,q⟩ := d.constrict f e xy.symm tx k az
    exact Or.inl ⟨K,v,z,w,a,q⟩
  by_cases wy : w = y
  · subst y
    obtain ⟨K,q⟩ := d.swap.constrict f e xy.symm tx k az
    exact Or.inl ⟨K,w,z,v,a,q⟩
  obtain ⟨H,b',q⟩ := d.divide e f xy ⟨tx,vx,wx⟩ ⟨ty,vy,wy⟩
  exact Or.inr ⟨H,z,b',q⟩

/-! ## From forced colors to two terminals that cannot split together -/

private def Jointly (G : SimpleGraph (Fin n)) (v w : Fin n) : Prop :=
  ∃ A B, Paint G A B ∧ Tip A v ∧ Tip B v ∧ Tip A w ∧ Tip B w

private structure Tension (G : SimpleGraph (Fin n)) (v w : Fin n) : Prop where
  peel : Peel G
  cap : Cap G
  vw : v ≠ w
  vt : Two G v
  wt : Two G w
  left : Opens G v
  right : Opens G w
  forbid : ¬ Jointly G v w

private lemma Tension.swap (h : Tension G v w) : Tension G w v := by
  refine ⟨h.peel,h.cap,h.vw.symm,h.wt,h.vt,h.right,h.left,?_⟩
  rintro ⟨A,B,p,a,b,c,d⟩
  exact h.forbid ⟨A,B,p,c,d,a,b⟩

private lemma Constricted.tension (h : Constricted G x z w b) : Tension G x z := by
  refine ⟨h.peel,h.cap,h.xz,h.xt,h.zt,h.openX,h.openZ,?_⟩
  rintro ⟨A,B,p,a,b,c,d⟩
  exact h.stop.splits h.anchor p a b c d

private lemma Divided.tension (h : Divided G v w z b) :
    ∃ i j, Tension G i j := by
  have aux (i j : Fin n) (oi : Opens G i) (oj : Opens G j) (il : i = v ∨ i = w)
      (jr : j = z ∨ j = b) : Tension G i j := by
    have d : i ≠ j := by
      rcases il with rfl|rfl <;> rcases jr with rfl|rfl
      · exact h.vz
      · exact h.vb
      · exact h.wz
      · exact h.wb
    have ti : Two G i := il.elim (fun e => e.symm ▸ h.vt) (fun e => e.symm ▸ h.wt)
    have tj : Two G j := jr.elim (fun e => e.symm ▸ h.zt) (fun e => e.symm ▸ h.bt)
    refine ⟨h.peel,h.cap,d,ti,tj,oi,oj,?_⟩
    rintro ⟨A,B,p,a,b,c,e⟩
    rcases h.barrier A B p with l|l
    · unfold BothMono at l
      rcases il with rfl|rfl <;> tauto
    · unfold SameMono at l
      rcases jr with rfl|rfl <;> tauto
  rcases h.left with hv|hw <;> rcases h.right with hz|hb
  · exact ⟨v,z,aux v z hv hz (.inl rfl) (.inl rfl)⟩
  · exact ⟨v,b,aux v b hv hb (.inl rfl) (.inr rfl)⟩
  · exact ⟨w,z,aux w z hw hz (.inr rfl) (.inl rfl)⟩
  · exact ⟨w,b,aux w b hw hb (.inr rfl) (.inr rfl)⟩

private lemma MinimalDuo.tension (h : MinimalDuo G v w) :
    ∃ (H : SimpleGraph (Fin n)) (a b : Fin n), Tension H a b ∧ weight H < weight G := by
  rcases h.smaller_forms with ⟨K,x,z,s,b,d,lt⟩|⟨K,z,b,d,lt⟩
  · exact ⟨K,x,z,d.tension,lt⟩
  · obtain ⟨i,j,p⟩ := d.tension
    exact ⟨K,i,j,p,lt⟩

private lemma Tension.mono (h : Tension G v w) :
    ∃ A B, Paint G A B ∧ ¬ Tip A v ∧ Tip A w ∧ Tip B w := by
  obtain ⟨A,B,p,a,b⟩ := h.right
  by_cases t : Tip A v
  · exact ⟨B,A,p.swap,fun c => h.forbid ⟨A,B,p,t,c,a,b⟩,b,a⟩
  exact ⟨A,B,p,t,a,b⟩

private lemma Tension.card (h : Tension G v w) : (nb G v).card = 2 := by
  obtain ⟨A,B,p,c,_⟩ := h.mono
  have t : ¬ Tip G v := fun t => c (t.anti p.left)
  rw [tip_count] at t
  have := two_count.mp h.vt
  omega

private lemma Tension.near (h : Tension G v w) (vx : G.Adj v x) (wx : w ≠ x) :
    3 ≤ (nb G x).card := by
  obtain ⟨A,B,p,a,s,t⟩ := h.mono
  have f := p.free_two h.vt a
  have av := ((p.edges _ _).mp vx).resolve_right (f _)
  have nx : ¬ Tip B x := by
    intro r
    have q := p.change vx f r
    have k := (p.red.two v).lost (H := cut A v x) cut_le av.symm (fun h => cut_no h.symm)
    exact h.forbid ⟨_,_,q,k,f.after,s.anti cut_le,t.after h.vw.symm wx⟩
  have c := card_pos.mpr (show (nb A x).Nonempty from ⟨v,mem_nb.mpr av.symm⟩)
  rw [tip_count] at nx
  have := p.sum_eq x
  omega

private lemma enough_tension (h : ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}, Tension G x y → False) :
    R_arxiv_2007_06066_R3.H2 := by
  apply enough
  intro n G v w d
  obtain ⟨_,_,_,q,_⟩ := d.tension
  exact h q

/-! ## Minimizing a failure of simultaneous splitting -/

private lemma Jointly.swap (h : Jointly G v w) : Jointly G w v := by
  obtain ⟨_,_,p,a,b,c,d⟩ := h
  exact ⟨_,_,p,c,d,a,b⟩

private lemma Jointly.first (h : Jointly G v w) : Opens G v := by
  obtain ⟨_,_,p,a,b,_⟩ := h
  exact ⟨_,_,p,a,b⟩

private lemma Jointly.of_cover (ha : LinearF A) (hb : LinearF B) (le : G ≤ A ⊔ B)
    (av : Tip A v) (bv : Tip B v) (aw : Tip A w) (bw : Tip B w) : Jointly G v w := by
  have sub : G \ A ≤ B := fun _ _ e => Or.resolve_left (le e.1) e.2
  have p : Paint G (G ⊓ A) (G \ A) := by
    refine ⟨ha.anti inf_le_right,hb.anti sub,?_,fun _ _ e f => f.2 e.2⟩
    intro u v
    change G.Adj u v ↔ (G.Adj u v ∧ A.Adj u v) ∨ G.Adj u v ∧ ¬ A.Adj u v
    tauto
  exact ⟨_,_,p,av.anti inf_le_right,bv.anti sub,aw.anti inf_le_right,bw.anti sub⟩

private structure Reduced (G : SimpleGraph (Fin n)) : Prop where
  peel : Peel G
  cap : Cap G
  can : Can G
  smaller : ∀ (H : SimpleGraph (Fin n)), Peel H → Cap H → weight H < weight G →
    ∀ i j, Two H i → Two H j → Jointly H i j

private structure Loss (G : SimpleGraph (Fin n)) (v w : Fin n) : Prop extends Reduced G where
  vt : Two G v
  wt : Two G w
  bad : ¬ Jointly G v w

private lemma Loss.swap (h : Loss G v w) : Loss G w v :=
  ⟨h.toReduced,h.wt,h.vt,fun p => h.bad p.swap⟩

private lemma Reduced.less (d : Reduced G) (sub : H ≤ G) (e : G.Adj a b) (no : ¬ H.Adj a b)
    (tv : Two H v) (tw : Two H w) : Jointly H v w :=
  d.smaller H (d.peel.anti sub) (d.cap.anti sub) (weight_drop sub e no) _ _ tv tw

private lemma Reduced.open_less (d : Reduced G) (sub : H ≤ G) (e : G.Adj a b) (no : ¬ H.Adj a b)
    (tv : Two H v) : Opens H v := (d.less sub e no tv tv).first

private lemma Critical.loss (d : Critical G) : ∃ (H : SimpleGraph (Fin n)) (i j : Fin n), Loss H i j := by
  let P (m : ℕ) := ∃ (K : SimpleGraph (Fin n)) (i j : Fin n),
    Peel K ∧ Cap K ∧ Two K i ∧ Two K j ∧ ¬ Jointly K i j ∧ weight K = m
  obtain ⟨J,v,w,t,lt⟩ := d.trap
  have seed : P (weight J) := by
    refine ⟨J,v,w,t.peel,t.cap,t.vt,t.wt,?_,rfl⟩
    intro j
    exact opens_iff.mp j.first t.locked.rigid_left
  classical
  have ex : ∃ m, P m := ⟨_,seed⟩
  obtain ⟨H,i,j,p,c,a,b,f,eq⟩ := Nat.find_spec ex
  have lt' := (eq.trans_le (Nat.find_min' ex seed)).trans_lt lt
  refine ⟨H,i,j,⟨⟨p,c,d.smaller H p c lt',?_⟩,a,b,f⟩⟩
  intro K pk ck lk u v tu tv
  by_contra bad
  exact Nat.find_min ex (lk.trans_eq eq) ⟨K,u,v,pk,ck,tu,tv,bad,rfl⟩

private lemma Rigid.failure (r : Rigid G v) (p : Reduced G) (t : Two G v) : Loss G v v :=
  ⟨p,t,t,fun h => opens_iff.mp h.first r⟩

private lemma Loss.removeEdge (h : Loss G v w) (e : G.Adj x y) (vx : v ≠ x) (vy : v ≠ y)
    (wx : w ≠ x) (wy : w ≠ y) (p : Paint (cut G x y) A B)
    (av : Tip A v) (bv : Tip B v) (aw : Tip A w) (bw : Tip B w)
    (ax : Tip A x) (ay : Tip A y) (no : ¬ A.Reachable x y) : False := by
  have q := p.grow cut_no ax ay no
  rw [cut_eq e] at q
  exact h.bad ⟨_,_,q,av.after vx vy,bv,aw.after wx wy,bw⟩

private lemma Loss.noLoose (h : Loss G v w) (e : G.Adj x y) (vx : v ≠ x) (vy : v ≠ y)
    (wx : w ≠ x) (wy : w ≠ y) (tx : Two G x) (cy : (nb G y).card ≤ 3) : False := by
  let H := cut G x y
  have x1 : Tip H x := tx.lost cut_le e.symm (fun f => cut_no f.symm)
  have dy := nb_drop (H := H) cut_le e.symm (fun f => cut_no f.symm)
  have y2 : Two H y := two_count.mpr (by omega)
  obtain ⟨A,B,p,a,b,c,d⟩ := h.less (H := H) cut_le e cut_no (h.vt.anti cut_le) (h.wt.anti cut_le)
  by_cases ay : Tip A y
  · by_cases by' : Tip B y
    · by_cases ar : A.Reachable x y
      · exact h.removeEdge e vx vy wx wy p.swap b a d c (x1.anti p.right) by'
          (fun br => p.no_other x1 e.ne ar.symm br.symm)
      exact h.removeEdge e vx vy wx wy p a b c d (x1.anti p.left) ay ar
    exact h.removeEdge e vx vy wx wy p a b c d (x1.anti p.left) ay
      (fun ar => (p.swap.free_two y2 by').unreach e.ne.symm ar.symm)
  have f := p.free_two y2 ay
  exact h.removeEdge e vx vy wx wy p.swap b a d c (x1.anti p.right) f.tip
    (fun br => f.unreach e.ne.symm br.symm)

private lemma Loss.noEnd (h : Loss G v w) (e : G.Adj x y) (vy : v ≠ y) (wy : w ≠ y)
    (tx : Tip G x) : False := by
  let H := cut G x y
  have f : Free H x := fun _ a => cut_no ((tx (cut_le a) e) ▸ a)
  have dy := nb_drop (H := H) cut_le e.symm (fun g => cut_no g.symm)
  have cy := h.cap y
  have keep (i : Fin n) (iy : i ≠ y) (C : SimpleGraph (Fin n)) (sub : C ≤ H) (t : Tip C i) :
      Tip (C ⊔ edge x y) i := by
    by_cases ix : i = x
    · subst i
      exact (f.anti sub).after
    exact t.after ix iy
  obtain ⟨A,B,p,a,b,c,d⟩ := h.less (H := H) cut_le e cut_no (h.vt.anti cut_le) (h.wt.anti cut_le)
  by_cases t : Tip A y
  · have q := p.grow cut_no (f.anti p.left).tip t ((f.anti p.left).unreach e.ne)
    rw [cut_eq e] at q
    exact h.bad ⟨_,_,q,keep v vy A p.left a,b,keep w wy A p.left c,d⟩
  have s : Tip B y := by
    rw [tip_count] at t ⊢
    have := p.sum_eq y
    omega
  have q := p.swap.grow cut_no (f.anti p.right).tip s ((f.anti p.right).unreach e.ne)
  rw [cut_eq e] at q
  exact h.bad ⟨_,_,q,keep v vy B p.right b,a,keep w wy B p.right d,c⟩

/-! ## The graph around two nonadjacent marks -/

private lemma Loss.terminal (d : Loss G v w) (vw : ¬ G.Adj v w) (e : G.Adj v x)
    (f : G.Adj v y) (xy : x ≠ y) (p : Paint (detach G v x y) A B)
    (ax : Tip A x) (by' : Tip B y) (aw : Tip A w) (bw : Tip B w) : False := by
  have wx : w ≠ x := fun h => vw (h.symm ▸ e)
  have wy : w ≠ y := fun h => vw (h.symm ▸ f)
  have fv : Free (detach G v x y) v := free_of_two_cuts d.vt e.symm f.symm xy detach_le
    (fun h => detach_no h.symm) (fun h => detach_no' h.symm)
  have fa := fv.anti p.left
  have fb := fv.anti p.right
  have wa : Tip (A ⊔ edge v x) w := by
    by_cases h : w = v
    · exact h.symm ▸ fa.after
    exact aw.after h wx
  have wb : Tip (B ⊔ edge v y) w := by
    by_cases h : w = v
    · exact h.symm ▸ fb.after
    exact bw.after h wy
  apply d.bad
  apply Jointly.of_cover (p.red.add fa.tip ax (fa.unreach e.ne))
    (p.blue.add fb.tip by' (fb.unreach f.ne)) _ fa.after fb.after wa wb
  calc
    G = detach G v x y ⊔ edge v x ⊔ edge v y := (detach_eq e f xy).symm
    _ ≤ _ := sup_le (sup_le (p.le.trans (sup_le_sup le_sup_left le_sup_left))
      (le_sup_right.trans le_sup_left)) (le_sup_right.trans le_sup_right)

private lemma Loss.contact (d : Loss G v w) (vw : ¬ G.Adj v w) (e : G.Adj v x) :
    (nb G x).card = 4 := by
  have wx : w ≠ x := fun h => vw (h.symm ▸ e)
  obtain ⟨y,f,yx⟩ : ∃ y, G.Adj v y ∧ y ≠ x := by
    by_contra! h
    exact d.noEnd e e.ne wx (fun _ _ a b => (h _ a).trans (h _ b).symm)
  by_contra ne
  let H := detach G v x y
  have cx := d.cap x
  have cy := d.cap y
  have dx := nb_drop (H := H) detach_le e.symm (fun h => detach_no h.symm)
  have dy := nb_drop (H := H) detach_le f.symm (fun h => detach_no' h.symm)
  have tx : Two H x := two_count.mpr (by omega)
  obtain ⟨A,B,p,ax,bx,aw,bw⟩ := d.less (H := H) detach_le e detach_no tx (d.wt.anti detach_le)
  by_cases by' : Tip B y
  · exact d.terminal vw e f yx.symm p ax by' aw bw
  have ay : Tip A y := by
    rw [tip_count] at by' ⊢
    have := p.sum_eq y
    omega
  exact d.terminal vw e f yx.symm p.swap bx ay bw aw

private structure Core (G : SimpleGraph (Fin n)) : Prop extends Reduced G where
  lives : ∃ v x, G.Adj v x ∧ Two G v
  high : ∀ ⦃x y⦄, G.Adj x y → Two G x → (nb G y).card = 4
  ends : ∀ ⦃x y⦄, G.Adj x y → ¬ Tip G x

private lemma Loss.core (d : Loss G v w) (vw : ¬ G.Adj v w) : Core G := by
  have wv : ¬ G.Adj w v := fun e => vw e.symm
  have avoid (x y : Fin n) (e : G.Adj x y) (t : Two G x) : v ≠ y ∧ w ≠ y := by
    have := two_count.mp t
    constructor
    · rintro rfl
      have := d.contact vw e.symm
      omega
    · rintro rfl
      have := d.swap.contact wv e.symm
      omega
  refine ⟨d.toReduced,?_,?_,?_⟩
  · by_contra! none
    obtain ⟨A,B,p⟩ := d.can.paint
    have tv : Tip G v := (show Free G v from fun x e => none _ x e d.vt).tip
    have tw : Tip G w := (show Free G w from fun x e => none _ x e d.wt).tip
    exact d.bad ⟨_,_,p,tv.anti p.left,tv.anti p.right,tw.anti p.left,tw.anti p.right⟩
  · intro x y e t
    by_cases vx : v = x
    · subst x
      exact d.contact vw e
    by_cases wx : w = x
    · subst x
      exact d.swap.contact wv e
    obtain ⟨vy,wy⟩ := avoid x y e t
    by_contra ne
    have := d.cap y
    exact d.noLoose e vx vy wx wy t (by omega)
  · intro x y e t
    have xt := tip_count.mp t
    obtain ⟨vy,wy⟩ := avoid x y e (two_count.mpr (by omega))
    exact d.noEnd e vy wy t

private lemma Core.other (h : Core G) (e : G.Adj z x) :
    ∃ b, G.Adj x b ∧ b ≠ z := by
  by_contra! bad
  exact h.ends e.symm (fun _ _ a b => (bad _ a).trans (bad _ b).symm)

private lemma Core.avoid (h : Core G) (e : G.Adj x z) (tx : Two G x) (tv : Two G v) :
    v ≠ z := by
  rintro rfl
  have := h.high e tx
  have := two_count.mp tv
  omega

private lemma Core.pivot (d : Core G) :
    ∃ z x y, G.Adj z x ∧ G.Adj z y ∧ x ≠ y ∧ Two G x ∧ Two G y := by
  classical
  let s := univ.filter fun u => ¬ Two G u
  have mem (v) : v ∈ s ↔ ¬ Two G v := by simp [s]
  obtain ⟨u,v,uv,tu⟩ := d.lives
  have ne : s.Nonempty := by
    have c := d.high uv tu
    exact ⟨v,(mem _).mpr (fun t => by have := two_count.mp t; omega)⟩
  obtain ⟨z,hz,hc⟩ := d.peel s ne
  have big := (mem z).mp hz
  rw [two_count] at big
  have hsum := card_sdiff_add_card_inter (nb G z) s
  rw [inter_comm] at hc
  have arm (i) (hi : i ∈ nb G z \ s) : G.Adj z i ∧ Two G i :=
    ⟨mem_nb.mp (mem_sdiff.mp hi).1,not_not.mp (fun t => (mem_sdiff.mp hi).2 ((mem i).mpr t))⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (nb G z \ s).card by omega)
  have eq := d.high (arm _ hx).1.symm (arm _ hx).2
  obtain ⟨y,hy,r,hr,yr⟩ := one_lt_card.mp (show 1 < (nb G z \ s).card by omega)
  exact ⟨z,y,r,(arm _ hy).1,(arm _ hr).1,yr,(arm _ hy).2,(arm _ hr).2⟩

/-! ## Replacing a path through a terminal by one edge -/

private structure Splice (G H : SimpleGraph (Fin n)) (z x y b : Fin n) : Prop where
  sub : H ≤ G
  eq : H ⊔ edge y b ⊔ edge z x ⊔ edge z y = G
  peel : Peel (H ⊔ edge x b)
  cap : Cap (H ⊔ edge x b)
  lt : weight (H ⊔ edge x b) < weight G
  fy : Free H y
  no : ¬ H.Adj x b
  tz : Two (H ⊔ edge y b) z
  tx : Tip (H ⊔ edge y b) x
  ty : Tip (H ⊔ edge y b) y
  zx : z ≠ x
  zy : z ≠ y
  zb : z ≠ b
  xy : x ≠ y
  xb : x ≠ b
  yb : y ≠ b

private lemma Core.splice (d : Core G) (e : G.Adj z x) (f : G.Adj z y) (xy : x ≠ y)
    (tx : Two G x) (ty : Two G y) (yb : G.Adj y b) (bz : b ≠ z) (xb : ¬ G.Adj x b) :
    ∃ H, Splice G H z x y b := by
  let J := detach G z x y
  let H := cut J y b
  have sub : H ≤ G := cut_le.trans detach_le
  have x1 : Tip J x := tx.lost detach_le e detach_no
  have y1 : Tip J y := ty.lost detach_le f detach_no'
  have jy : J.Adj y b := detach_keep yb f.ne.symm bz
  have fy : Free H y := by
    intro u yu
    have eq := y1 (cut_le yu) jy
    exact cut_no (eq ▸ yu)
  have no : ¬ H.Adj x b := fun g => xb (sub g)
  have ne := d.avoid yb ty tx
  have eq : H ⊔ edge y b = J := cut_eq jy
  refine ⟨H,sub,?_,(d.peel.anti sub).add_tip (x1.anti cut_le) ne no,?_,?_,fy,no,
    eq.symm ▸ d.cap.center e f xy,eq.symm ▸ x1,eq.symm ▸ y1,e.ne,f.ne,bz.symm,xy,ne,yb.ne⟩
  · rw [eq]
    exact detach_eq e f xy
  · exact cap_switch (by rw [eq]; exact d.cap.anti detach_le) (x1.anti cut_le) ne no yb.ne (fy _)
  · rw [weight_add ne no,← weight_add yb.ne (fy _),eq]
    exact weight_drop detach_le e detach_no

private lemma Splice.x2 (s : Splice G H z x y b) : Two (H ⊔ edge x b) x := by
  rw [two_count,nb_add s.xb s.no,if_pos rfl,if_neg s.xb]
  have := tip_count.mp (s.tx.anti (show H ≤ H ⊔ edge y b from le_sup_left))
  omega

private lemma Splice.keep (s : Splice G H z x y b) (tv : Two H v) (vx : v ≠ x) (vb : v ≠ b) :
    Two (H ⊔ edge x b) v := by
  rw [two_count,nb_add s.xb s.no,if_neg vx,if_neg vb]
  simpa using two_count.mp tv

private lemma Splice.z2 (s : Splice G H z x y b) : Two (H ⊔ edge x b) z :=
  s.keep (s.tz.anti le_sup_left) s.zx s.zb

private lemma Splice.liftBoth (s : Splice G H z x y b) (p : Paint (H ⊔ edge x b) A B)
    (ax : Tip A x) (bx : Tip B x) (az : Tip A z) (bz : Tip B z) (e : A.Adj x b) :
    Jointly G x y := by
  have q := p.trim s.no e
  have fx : Free (cut A x b) x := fun _ h => cut_no ((ax (cut_le h) e) ▸ h)
  have fy := s.fy.anti q.left
  have left := q.red.add fy.tip ((p.red.two b).after_cut e) (fy.unreach s.yb)
  have l := left.leaf (fx.away s.xb s.xy) ((az.anti cut_le).after s.zy s.zb) s.zx
  have r := q.blue.leaf (s.fy.anti q.right) bz s.zy
  have y1 : Tip (cut A x b ⊔ edge y b) y := fy.after
  refine Jointly.of_cover l r ?_ ((fx.away s.xb s.xy).after_rev s.zx)
    (bx.after s.zx.symm s.xy) (y1.after s.zy.symm s.xy.symm) ((s.fy.anti q.right).after_rev s.zy)
  rw [← s.eq]
  intro i j ij
  simp only [sup_adj,q.edges] at ij ⊢
  tauto

private lemma Splice.joint (s : Splice G H z x y b) (d : Reduced G) : Jointly G x y := by
  obtain ⟨A,B,p,a,c,l,r⟩ := d.smaller _ s.peel s.cap s.lt _ _ s.x2 s.z2
  rcases (p.edges x b).mp (put_adj _ s.xb) with e|e
  · exact s.liftBoth p a c l r e
  · exact s.liftBoth p.swap c a r l e

private lemma Splice.openAway (s : Splice G H z x y b) (d : Reduced G) (tv : Two G v)
    (vz : v ≠ z) (vx : v ≠ x) (vy : v ≠ y) (vb : v ≠ b) : Opens G v := by
  apply opens_iff.mpr
  intro r
  have vt := s.keep (tv.anti s.sub) vx vb
  have op := (d.smaller _ s.peel s.cap s.lt _ _ vt vt).first
  have rr : Rigid (H ⊔ edge y b ⊔ edge z x ⊔ edge z y) v := s.eq.symm ▸ r
  exact opens_iff.mp op (rr.switch_out vz vx vy vb s.zx s.zy s.xy s.yb s.xb s.tz s.tx s.ty s.no s.fy)

/-! ## Compressing a twin square and separating the marks -/

private structure Panel (G H : SimpleGraph (Fin n)) (z b x y : Fin n) : Prop where
  sub : H ≤ G
  lt : weight H < weight G
  eq : square H z b x y = G
  corners : Corners H z b x y
  tz : Two H z
  tb : Two H b

private lemma Core.panel (d : Core G) (e : G.Adj z x) (f : G.Adj z y) (xy : x ≠ y)
    (tx : Two G x) (ty : Two G y) (xb : G.Adj x b) (yb : G.Adj y b) (bz : b ≠ z) :
    ∃ H, Panel G H z b x y := by
  let J := detach G z x y
  let H := detach J b x y
  have sub : H ≤ G := detach_le.trans detach_le
  have ex : ¬ H.Adj z x := fun a => detach_no (detach_le a)
  have ey : ¬ H.Adj z y := fun a => detach_no' (detach_le a)
  have jx : J.Adj b x := detach_keep xb.symm bz e.ne.symm
  have jy : J.Adj b y := detach_keep yb.symm bz f.ne.symm
  have fx := free_of_two_cuts tx e xb.symm bz.symm sub ex detach_no
  have fy := free_of_two_cuts ty f yb.symm bz.symm sub ey detach_no'
  refine ⟨H,sub,weight_drop sub e ex,?_,⟨fx,fy,xy,e.ne,f.ne,xb.ne.symm,yb.ne.symm,bz.symm⟩,
    (d.cap.center e f xy).anti detach_le,(d.cap.anti detach_le).center jx jy xy⟩
  rw [square_comm]
  unfold square H
  rw [detach_eq jx jy xy]
  exact detach_eq e f xy

private lemma Panel.joint (s : Panel G H z b x y) (d : Reduced G) : Jointly G x y := by
  obtain ⟨A,B,p,az,bz,ab,bb⟩ :=
    d.smaller H (d.peel.anti s.sub) (d.cap.anti s.sub) s.lt _ _ s.tz s.tb
  have t := s.corners
  have l := (t.anti p.left).parallel p.red az ab
  have r := (t.flip.anti p.right).parallel p.blue bz bb
  refine Jointly.of_cover l r ?_
    (((t.fx.anti p.left).after_rev t.vx).after t.wx.symm t.xy)
    (((t.fx.anti p.right).away t.xy t.vx.symm).after_rev t.wx)
    (((t.fy.anti p.left).away t.xy.symm t.vy.symm).after_rev t.wy)
    (((t.fy.anti p.right).after_rev t.vy).after t.wy.symm t.xy.symm)
  rw [← s.eq]
  intro i j ij
  simp only [square,sup_adj,p.edges] at ij ⊢
  tauto

private lemma Panel.openAway (s : Panel G H z b x y) (d : Reduced G) (tv : Two G v)
    (o : Away v z b x y) : Opens G v := by
  obtain ⟨A,B,p,av,bv,az,bz⟩ :=
    d.smaller H (d.peel.anti s.sub) (d.cap.anti s.sub) s.lt _ _ (tv.anti s.sub) s.tz
  apply opens_iff.mpr
  intro r
  have rr : Rigid (square H z b x y) v := s.eq.symm ▸ r
  rcases rr.corners_blocked s.corners o s.tz s.tb p av bv with h|h
  · exact h.1 az
  exact h.1 bz

private lemma Core.meet (d : Core G) (e : G.Adj z x) (f : G.Adj z y) (xy : x ≠ y)
    (tx : Two G x) (ty : Two G y) :
    Jointly G x y ∧ ∀ v, Two G v → Opens G v := by
  obtain ⟨b,yb,bz⟩ := d.other f
  have go (t : Jointly G x y)
      (q : ∀ i, Two G i → i ≠ z → i ≠ b → i ≠ x → i ≠ y → Opens G i) :
      Jointly G x y ∧ ∀ v, Two G v → Opens G v := by
    refine ⟨t,?_⟩
    intro i ti
    by_cases ix : i = x
    · exact ix.symm ▸ t.first
    by_cases iy : i = y
    · exact iy.symm ▸ t.swap.first
    exact q i ti (d.avoid e.symm tx ti) (d.avoid yb ty ti) ix iy
  by_cases xb : G.Adj x b
  · obtain ⟨H,s⟩ := d.panel e f xy tx ty xb yb bz
    exact go (s.joint d.toReduced) fun _ ti iz ib ix iy =>
      s.openAway d.toReduced ti ⟨iz,ib,ix,iy⟩
  obtain ⟨H,s⟩ := d.splice e f xy tx ty yb bz xb
  exact go (s.joint d.toReduced) fun _ ti iz ib ix iy =>
    s.openAway d.toReduced ti iz ix iy ib

private lemma Reduced.opens (d : Reduced G) (tv : Two G v) : Opens G v := by
  by_contra bad
  have r := opens_iff.not.mp bad
  have c := ((not_not.mp r).failure d tv).core (fun e => e.ne rfl)
  obtain ⟨z,x,y,e,f,xy,a,b⟩ := c.pivot
  exact bad ((c.meet e f xy a b).2 v tv)

private lemma Loss.tension (d : Loss G v w) : Tension G v w := by
  have a := d.opens d.vt
  refine ⟨d.peel,d.cap,?_,d.vt,d.wt,a,d.opens d.wt,d.bad⟩
  rintro rfl
  obtain ⟨A,B,p,s,t⟩ := a
  exact d.bad ⟨A,B,p,s,t,s,t⟩

private lemma Loss.separate (d : Loss G v w) (vw : ¬ G.Adj v w)
    (e : G.Adj z v) (f : G.Adj z w) : False :=
  d.bad (((d.core vw).meet e f d.tension.vw d.vt d.wt).1)

private lemma enough_loss (h : ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}, Loss G x y → False) :
    R_arxiv_2007_06066_R3.H2 := by
  intro n G _ p c _ _
  apply Can.finish
  by_contra bad
  obtain ⟨_,d⟩ := critical_exists (peel_of_deg p) (cap_of_max c) bad
  obtain ⟨_,_,_,q⟩ := d.loss
  exact h q

/-! ## Degree restrictions at the two marks -/

private def Opposed (H : SimpleGraph (Fin n)) (v w : Fin n) : Prop :=
  ∀ A B, Paint H A B → ¬ (Free A v ∧ Free A w)

private lemma Loss.cross (h : Loss G v w) (e : G.Adj v w) : Opposed (cut G v w) v w := by
  rintro A B p ⟨fv,fw⟩
  have q := p.grow cut_no fv.tip fw.tip (fv.unreach e.ne)
  rw [cut_eq e] at q
  have tv : Tip (cut G v w) v := h.vt.lost cut_le e.symm (fun a => cut_no a.symm)
  have tw : Tip (cut G v w) w := h.wt.lost cut_le e cut_no
  exact h.bad ⟨_,_,q,fv.after,tv.anti p.right,fw.after_rev e.ne,tw.anti p.right⟩

private lemma Opposed.edges (h : Opposed H v w) (p : Paint H A B) (v1 : Tip H v) (w1 : Tip H w)
    (av : A.Adj v a) (aw : A.Adj w b) : False :=
  h B A p.swap ⟨p.free_other v1 av,p.free_other w1 aw⟩

private lemma Opposed.forced (h : Opposed H v w) (p : Paint H A B) (v1 : Tip H v)
    (w1 : Tip H w) (av : A.Adj v a) : ¬ Tip B a := by
  intro t
  have q := p.change (p.left av) (p.free_other v1 av) t
  have fa : Free (cut A v a) v := fun _ f => cut_no ((v1 (p.left (cut_le f)) (p.left av)) ▸ f)
  exact h _ _ q ⟨fa,fun _ g => h.edges p v1 w1 av (cut_le g)⟩

private lemma Loss.side (h : Loss G v w) (e : G.Adj v w) (va : G.Adj v a) (wa : w ≠ a) :
    (nb G a).card = 4 := by
  let J := cut G v w
  let H := cut J v a
  have ja : J.Adj v a := cut_yes va (.inr wa.symm) (.inl e.ne)
  have v1 : Tip J v := h.vt.lost cut_le e.symm (fun g => cut_no g.symm)
  have w1 : Tip J w := h.wt.lost cut_le e cut_no
  have fv : Free H v := fun _ g => cut_no ((v1 (cut_le g) ja) ▸ g)
  have sub : H ≤ G := cut_le.trans cut_le
  have ca := h.cap a
  have da := nb_drop (H := H) sub va.symm (fun g => cut_no g.symm)
  by_contra ne
  have t : Two H a := two_count.mpr (by omega)
  have contradiction (A B : SimpleGraph (Fin n)) (p : Paint H A B) (ta : Tip A a)
      (tb : Tip B a) : False := by
    have q := p.grow cut_no (fv.anti p.left).tip ta ((fv.anti p.left).unreach va.ne)
    rw [cut_eq ja] at q
    exact (h.cross e).forced q v1 w1 (put_adj _ va.ne) tb
  obtain ⟨A,B,p,ta,tb⟩ := h.open_less sub va cut_no t
  exact contradiction A B p ta tb

private lemma Loss.external (h : Loss G v w) (e : G.Adj v a) (wa : w ≠ a) : (nb G a).card = 4 := by
  by_cases vw : G.Adj v w
  · exact h.side vw e wa
  exact h.contact vw e

private lemma Loss.avoids (h : Loss G v w) (e : G.Adj x y) (t : Two G x) (wx : w ≠ x) : v ≠ y := by
  rintro rfl
  have := h.external e.symm wx
  have := two_count.mp t
  omega

private lemma Loss.neighbor (h : Loss G v w) (e : G.Adj x y) (t : Two G x)
    (vx : v ≠ x) (wx : w ≠ x) : (nb G y).card = 4 := by
  by_contra ne
  have := h.cap y
  exact h.noLoose e vx (h.avoids e t wx) wx (h.swap.avoids e t vx) t (by omega)

private lemma Loss.lowEdge (h : Loss G v w) (e : G.Adj x y) (tx : Two G x) (ty : Two G y) :
    (x = v ∧ y = w) ∨ (x = w ∧ y = v) := by
  have cy := two_count.mp ty
  by_cases vx : v = x
  · refine .inl ⟨vx.symm,?_⟩
    subst x
    by_contra ne
    have := h.external e (Ne.symm ne)
    omega
  by_cases wx : w = x
  · refine .inr ⟨wx.symm,?_⟩
    subst x
    by_contra ne
    have := h.swap.external e (Ne.symm ne)
    omega
  have := h.neighbor e tx vx wx
  omega

private lemma Loss.noLeaf (h : Loss G v w) (e : G.Adj x y) : ¬ Tip G x := by
  intro tx
  have big (i : Fin n) (s : Loss G i w) (xi : x = i) : False := by
    have := s.tension.card
    rw [← xi] at this
    have := tip_count.mp tx
    omega
  have vx : v ≠ x := fun l => big v h l.symm
  have wx : w ≠ x := by
    rintro rfl
    have := h.swap.tension.card
    have := tip_count.mp tx
    omega
  have := tip_count.mp tx
  have t : Two G x := two_count.mpr (by omega)
  exact h.noEnd e (h.avoids e t wx) (h.swap.avoids e t vx) tx

private lemma Loss.other (h : Loss G v w) (e : G.Adj z x) :
    ∃ b, G.Adj x b ∧ b ≠ z := by
  by_contra! bad
  exact h.noLeaf e.symm (fun _ _ a b => (bad _ a).trans (bad _ b).symm)

/-! ## Extending a painting while keeping two marks split -/

private def Clear (w z x y : Fin n) : Prop := w ≠ z ∧ w ≠ x ∧ w ≠ y

private def Together (A B : SimpleGraph (Fin n)) (v w : Fin n) : Prop :=
  Tip A v ∧ Tip B v ∧ Tip A w ∧ Tip B w

private lemma Together.flip (h : Together A B v w) : Together B A v w :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

private lemma Together.dual (h : Together A B v w) : Together A B w v :=
  ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩

private lemma Together.after (h : Together A B v w)
    (vx : v ≠ x) (vy : v ≠ y) (wx : w ≠ x) (wy : w ≠ y) :
    Together (A ⊔ edge x y) B v w :=
  ⟨h.1.after vx vy,h.2.1,h.2.2.1.after wx wy,h.2.2.2⟩

private lemma Together.remove (h : Together A B v w) (sub : H ≤ A) : Together H B v w :=
  ⟨h.1.anti sub,h.2.1,h.2.2.1.anti sub,h.2.2.2⟩

private lemma Together.cover (h : Together A B v w) (la : LinearF A) (lb : LinearF B)
    (le : G ≤ A ⊔ B) : Jointly G v w :=
  Jointly.of_cover la lb le h.1 h.2.1 h.2.2.1 h.2.2.2

private lemma Together.cross (h : Together A B v w) (p : Paint H A B)
    (cv : Clear v z x y) (cw : Clear w z x y) (az : Tip A z) (bz : Tip B z)
    (tx : Tip H x) (ty : Tip H y) (ax : ¬ A.Reachable z x) (by' : ¬ B.Reachable z y) :
    Jointly (H ⊔ edge z x ⊔ edge z y) v w := by
  have s := (h.after cv.1 cv.2.1 cw.1 cw.2.1).flip.after cv.1 cv.2.2 cw.1 cw.2.2
  apply s.flip.cover (p.red.add az (tx.anti p.left) ax) (p.blue.add bz (ty.anti p.right) by')
  exact sup_le (sup_le (p.le.trans (sup_le_sup le_sup_left le_sup_left))
    (le_sup_right.trans le_sup_left)) (le_sup_right.trans le_sup_right)

private lemma Together.fan (h : Together A B v w) (p : Paint H A B)
    (cv : Clear v z x y) (cw : Clear w z x y) (zx : z ≠ x) (zy : z ≠ y)
    (tx : Tip H x) (ty : Tip H y) (fz : Free A z) (na : ¬ A.Reachable x y) :
    Jointly (H ⊔ edge z x ⊔ edge z y) v w := by
  have s := (h.after cv.1 cv.2.1 cw.1 cw.2.1).after cv.1 cv.2.2 cw.1 cw.2.2
  apply s.cover (p.red.fan fz (tx.anti p.left) (ty.anti p.left) zx zy na) p.blue
  exact sup_le (sup_le (p.le.trans (sup_le_sup
    (le_sup_left.trans le_sup_left) le_rfl)) ((le_sup_right.trans le_sup_left).trans le_sup_left))
      (le_sup_right.trans le_sup_left)

private lemma Together.outside (h : Together A B v w) (p : Paint H A B)
    (cv : Clear v z x y) (cw : Clear w z x y) (zx : z ≠ x) (zy : z ≠ y)
    (tz : Two H z) (tx : Tip H x) (ty : Tip H y)
    (na : ¬ A.Reachable x y) (nb : ¬ B.Reachable x y) :
    Jointly (H ⊔ edge z x ⊔ edge z y) v w := by
  by_cases ta : Tip A z
  · by_cases tb : Tip B z
    · by_cases ax : A.Reachable z x
      · exact h.flip.cross p.swap cv cw tb ta tx ty
          (p.no_other tx zx.symm ax) (fun ay => na (ax.symm.trans ay))
      by_cases by' : B.Reachable z y
      · exact h.flip.cross p.swap cv cw tb ta tx ty
          (fun bx => nb (bx.symm.trans by')) (p.swap.no_other ty zy.symm by')
      exact h.cross p cv cw ta tb tx ty ax by'
    exact h.fan p cv cw zx zy tx ty (p.swap.free_two tz tb) na
  exact h.flip.fan p.swap cv cw zx zy tx ty (p.free_two tz ta) nb

private lemma Splice.extend (s : Splice G H z x y b)
    (cv : Clear v z x y) (cw : Clear w z x y) (vb : v ≠ b) (wb : w ≠ b)
    (p : Paint (H ⊔ edge x b) A B) (t : Together A B v w) (e : A.Adj x b) :
    Jointly G v w := by
  have q := p.trim s.no e
  have f := s.fy.anti q.left
  have j := q.grow (s.fy _) f.tip ((p.red.two b).after_cut e) (f.unreach s.yb)
  have nr := still_separate f s.xy (remove_adj p.red.ac e)
  have ns : ¬ B.Reachable x y := fun a => (s.fy.anti q.right).unreach s.xy.symm a.symm
  have keep := (t.remove (cut_le (u := x) (v := b))).after cv.2.2 vb cw.2.2 wb
  rw [← s.eq]
  exact keep.outside j cv cw s.zx s.zy s.tz s.tx s.ty nr ns

private lemma Splice.noneFree (s : Splice G H z x y b) (d : Loss G v w)
    (cv : Clear v z x y) (cw : Clear w z x y) (vb : v ≠ b) (wb : w ≠ b) : False := by
  have tv := s.keep (d.vt.anti s.sub) cv.2.1 vb
  have tw := s.keep (d.wt.anti s.sub) cw.2.1 wb
  obtain ⟨A,B,p,a,c,l,r⟩ := d.smaller _ s.peel s.cap s.lt _ _ tv tw
  rcases (p.edges _ _).mp (put_adj _ s.xb) with e|e
  · exact d.bad (s.extend cv cw vb wb p ⟨a,c,l,r⟩ e)
  · exact d.bad (s.extend cv cw vb wb p.swap ⟨c,a,r,l⟩ e)

/-! ## Finding the two terminal neighbors that determine the case split -/

private lemma Reduced.reshape (d : Reduced G) (e : G.Adj z x) (f : G.Adj z y) (xy : x ≠ y)
    (tx : Two G x) (ty : Two G y) (yb : G.Adj y b) (bz : b ≠ z) (xb : ¬ G.Adj x b)
    (ne : x ≠ b) :
    ∃ H, Splice G H z x y b := by
  let J := detach G z x y
  let H := cut J y b
  have sub : H ≤ G := cut_le.trans detach_le
  have x1 : Tip J x := tx.lost detach_le e detach_no
  have y1 : Tip J y := ty.lost detach_le f detach_no'
  have jy : J.Adj y b := detach_keep yb f.ne.symm bz
  have fy : Free H y := by
    intro u yu
    have eq := y1 (cut_le yu) jy
    exact cut_no (eq ▸ yu)
  have no : ¬ H.Adj x b := fun g => xb (sub g)
  have eq : H ⊔ edge y b = J := cut_eq jy
  refine ⟨H,sub,?_,(d.peel.anti sub).add_tip (x1.anti cut_le) ne no,?_,?_,fy,no,
    eq.symm ▸ d.cap.center e f xy,eq.symm ▸ x1,eq.symm ▸ y1,e.ne,f.ne,bz.symm,xy,ne,yb.ne⟩
  · rw [eq]
    exact detach_eq e f xy
  · exact cap_switch (by rw [eq]; exact d.cap.anti detach_le) (x1.anti cut_le) ne no yb.ne (fy _)
  · rw [weight_add ne no,← weight_add yb.ne (fy _),eq]
    exact weight_drop detach_le e detach_no

private lemma Reduced.panelOut (d : Reduced G) (e : G.Adj z x) (f : G.Adj z y) (xy : x ≠ y)
    (tx : Two G x) (ty : Two G y) (xb : G.Adj x b) (yb : G.Adj y b) (bz : b ≠ z) :
    ∃ H, Panel G H z b x y := by
  let J := detach G z x y
  let H := detach J b x y
  have sub : H ≤ G := detach_le.trans detach_le
  have ex : ¬ H.Adj z x := fun a => detach_no (detach_le a)
  have ey : ¬ H.Adj z y := fun a => detach_no' (detach_le a)
  have jx : J.Adj b x := detach_keep xb.symm bz e.ne.symm
  have jy : J.Adj b y := detach_keep yb.symm bz f.ne.symm
  have fx := free_of_two_cuts tx e xb.symm bz.symm sub ex detach_no
  have fy := free_of_two_cuts ty f yb.symm bz.symm sub ey detach_no'
  refine ⟨H,sub,weight_drop sub e ex,?_,⟨fx,fy,xy,e.ne,f.ne,xb.ne.symm,yb.ne.symm,bz.symm⟩,
    (d.cap.center e f xy).anti detach_le,(d.cap.anti detach_le).center jx jy xy⟩
  rw [square_comm]
  unfold square H
  rw [detach_eq jx jy xy]
  exact detach_eq e f xy

private lemma Loss.twinned (d : Loss G v w) (e : G.Adj z x) (f : G.Adj z y) (xy : x ≠ y)
    (tx : Plain G v w x) (ty : Plain G v w y) :
    ∃ H b, Panel G H z b x y ∧ Away v z b x y ∧ Away w z b x y := by
  obtain ⟨b,yb,bz⟩ := d.other f
  have vz := d.avoids e.symm tx.1 tx.2.2
  have wz := d.swap.avoids e.symm tx.1 tx.2.1
  have vb := d.avoids yb ty.1 ty.2.2
  have wb := d.swap.avoids yb ty.1 ty.2.1
  by_cases g : G.Adj x b
  · obtain ⟨H,k⟩ := d.panelOut e f xy tx.1 ty.1 g yb bz
    exact ⟨H,b,k,⟨vz,vb,tx.2.1,ty.2.1⟩,⟨wz,wb,tx.2.2,ty.2.2⟩⟩
  have xb : x ≠ b := by
    rintro rfl
    have := d.neighbor yb ty.1 ty.2.1 ty.2.2
    have := two_count.mp tx.1
    omega
  obtain ⟨H,s⟩ := d.reshape e f xy tx.1 ty.1 yb bz g xb
  exact (s.noneFree d ⟨vz,tx.2.1,ty.2.1⟩ ⟨wz,tx.2.2,ty.2.2⟩ vb wb).elim

private lemma Loss.pivot (d : Loss G v w) :
    ∃ z x y, G.Adj z x ∧ G.Adj z y ∧ x ≠ y ∧ Two G x ∧ Two G y ∧ (nb G z).card = 4 := by
  classical
  let s := univ.filter fun u => ¬ Two G u
  have mem (v) : v ∈ s ↔ ¬ Two G v := by simp [s]
  have ne : s.Nonempty := by
    obtain ⟨x,hx,xw⟩ : ∃ x, G.Adj v x ∧ x ≠ w := by
      by_contra! h
      have t : Tip G v := fun _ _ a b => (h _ a).trans (h _ b).symm
      have := tip_count.mp t
      have := d.tension.card
      omega
    have c := d.external hx xw.symm
    exact ⟨x,(mem _).mpr (fun t => by have := two_count.mp t; omega)⟩
  obtain ⟨z,hz,hc⟩ := d.peel s ne
  have big := (mem z).mp hz
  have vz : v ≠ z := fun l => big (l ▸ d.vt)
  have wz : w ≠ z := fun l => big (l ▸ d.wt)
  rw [two_count] at big
  have hsum := card_sdiff_add_card_inter (nb G z) s
  rw [inter_comm] at hc
  have arm (i) (hi : i ∈ nb G z \ s) : G.Adj z i ∧ Two G i :=
    ⟨mem_nb.mp (mem_sdiff.mp hi).1,not_not.mp (fun t => (mem_sdiff.mp hi).2 ((mem i).mpr t))⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (nb G z \ s).card by omega)
  have eq : (nb G z).card = 4 := by
    obtain ⟨e,t⟩ := arm _ hx
    by_cases vx : v = x
    · subst x
      exact d.external e.symm wz
    by_cases wx : w = x
    · subst x
      exact d.swap.external e.symm vz
    exact d.neighbor e.symm t vx wx
  obtain ⟨y,hy,r,hr,yr⟩ := one_lt_card.mp (show 1 < (nb G z \ s).card by omega)
  exact ⟨z,y,r,(arm _ hy).1,(arm _ hr).1,yr,(arm _ hy).2,(arm _ hr).2,eq⟩

/-! ## Two unmarked neighbors give a second pair of constrained terminals -/

private lemma Together.branch (h : Together A B v w) (p : Paint H A B)
    (t : Corners H z b x y) (o : Away v z b x y) (s : Away w z b x y)
    (fa : Free A z) (tb : Tip B b) (b2 : Two H b) : Jointly (square H z b x y) v w := by
  by_cases c : Tip A b
  · have q := (((h.after o.2.1 o.2.2.1 s.2.1 s.2.2.1).after o.1 o.2.2.1 s.1 s.2.2.1).after
      o.1 o.2.2.2 s.1 s.2.2.2).flip.after o.2.1 o.2.2.2 s.2.1 s.2.2.2
    apply q.flip.cover ((t.anti p.left).three p.red fa c) (p.blue.leaf (t.fy.anti p.right) tb t.wy)
    intro i j e
    simp only [square,sup_adj,p.edges] at e ⊢
    tauto
  have q := (((h.after o.1 o.2.2.1 s.1 s.2.2.1).after o.1 o.2.2.2 s.1 s.2.2.2).flip.after
    o.2.1 o.2.2.1 s.2.1 s.2.2.1).after o.2.1 o.2.2.2 s.2.1 s.2.2.2
  apply q.flip.cover ((t.anti p.left).fork p.red fa)
    ((t.swap.anti p.right).fork p.blue (p.free_two b2 c))
  intro i j e
  simp only [square,sup_adj,p.edges] at e ⊢
  tauto

private lemma Together.corner (h : Together A B v w) (p : Paint H A B)
    (t : Corners H z b x y) (o : Away v z b x y) (s : Away w z b x y)
    (z2 : Two H z) (b2 : Two H b) (az : Tip A z) (bb : Tip B b) :
    Jointly (square H z b x y) v w := by
  by_cases bz : Tip B z
  · by_cases ab : Tip A b
    · have q := (((h.after o.1 o.2.2.1 s.1 s.2.2.1).after o.2.1 o.2.2.2 s.2.1 s.2.2.2).flip.after
        o.1 o.2.2.2 s.1 s.2.2.2).after o.2.1 o.2.2.1 s.2.1 s.2.2.1
      apply q.flip.cover ((t.anti p.left).parallel p.red az ab)
        ((t.flip.anti p.right).parallel p.blue bz bb)
      intro i j e
      simp only [square,sup_adj,p.edges] at e ⊢
      tauto
    rw [square_comm]
    exact h.flip.branch p.swap t.swap o.swap s.swap (p.free_two b2 ab) az z2
  exact h.branch p t o s (p.swap.free_two z2 bz) bb b2

private structure Wall (H : SimpleGraph (Fin n)) (v w z b : Fin n) : Prop where
  peel : Peel H
  cap : Cap H
  allPairs : ∀ i j, Two H i → Two H j → Jointly H i j
  vw : v ≠ w
  zb : z ≠ b
  vz : v ≠ z
  vb : v ≠ b
  wz : w ≠ z
  wb : w ≠ b
  vt : Two H v
  wt : Two H w
  zt : Two H z
  bt : Two H b
  blocks : ∀ A B, Paint H A B → Together A B v w → SameMono A B z b

private lemma Panel.wall (r : Panel G H z b x y) (d : Loss G v w) (o : Away v z b x y)
    (s : Away w z b x y) : Wall H v w z b := by
  have p := d.peel.anti r.sub
  have c := d.cap.anti r.sub
  refine ⟨p,c,d.smaller H p c r.lt,d.tension.vw,r.corners.vw,o.1,o.2.1,s.1,s.2.1,
    d.vt.anti r.sub,d.wt.anti r.sub,r.tz,r.tb,?_⟩
  intro A B q t
  have h : ¬ Jointly (square H z b x y) v w := r.eq.symm ▸ d.bad
  by_cases a : Tip A z
  · have bb : ¬ Tip B b := fun u => h (t.corner q r.corners o s r.tz r.tb a u)
    have ab := (q.swap.free_two r.tb bb).tip
    exact Or.inr ⟨fun bz => h (t.flip.corner q.swap r.corners o s r.tz r.tb bz ab),bb⟩
  have bz := (q.free_two r.tz a).tip
  exact Or.inl ⟨a,fun ab => h (t.flip.corner q.swap r.corners o s r.tz r.tb bz ab)⟩

private lemma Wall.mono (h : Wall H v w z b) :
    ∃ A B, Paint H A B ∧ Together A B v w ∧ ¬ Tip A z ∧ ¬ Tip A b := by
  obtain ⟨A,B,p,a,c,l,r⟩ := h.allPairs _ _ h.vt h.wt
  have t : Together A B v w := ⟨a,c,l,r⟩
  rcases h.blocks _ _ p t with u|u
  · exact ⟨A,B,p,t,u⟩
  exact ⟨B,A,p.swap,t.flip,u⟩

/-! ## One marked neighbor gives color and path constraints -/

private lemma joint_same (rx : ¬ Jointly (H ⊔ edge v x ⊔ edge v y) x w)
    (p : Paint H A B) (cw : Clear w v x y) (aw : Tip A w) (bw : Tip B w) (vx : v ≠ x) (vy : v ≠ y) (xy : x ≠ y)
    (tx : Tip H x) (ty : Tip H y) (free : Free A v) (na : ¬ A.Reachable x y) :
    Free B x := by
  intro z xz
  have fx := p.swap.free_other tx xz
  have ha := p.red.fan free (tx.anti p.left) (ty.anti p.left) vx vy na
  have le : H ⊔ edge v x ⊔ edge v y ≤ (A ⊔ edge v x ⊔ edge v y) ⊔ B :=
    sup_le (sup_le (p.le.trans (sup_le_sup
      (le_sup_left.trans le_sup_left) le_rfl)) ((le_sup_right.trans le_sup_left).trans le_sup_left))
      (le_sup_right.trans le_sup_left)
  exact rx (Jointly.of_cover ha p.blue le ((fx.after_rev vx).after vx.symm xy) (tx.anti p.right)
    ((aw.after cw.1 cw.2.1).after cw.1 cw.2.2) bw)

private lemma joint_pick (r : ¬ Jointly (H ⊔ edge z x ⊔ edge z y) x w) (p : Paint H A B)
    (cw : Clear w z x y) (aw : Tip A w) (bw : Tip B w)
    (zx : z ≠ x) (_zy : z ≠ y) (xy : x ≠ y) (tx : Tip H x) (ty : Tip H y)
    (az : Tip A z) (bz : Tip B z) (fx : Free A x) (ny : ¬ B.Reachable z y) : False := by
  have ha := p.red.leaf fx az zx
  have hb := p.blue.add bz (ty.anti p.right) ny
  apply r
  apply Jointly.of_cover ha hb _ (fx.after_rev zx) ((tx.anti p.right).after zx.symm xy)
    (aw.after cw.1 cw.2.1) (bw.after cw.1 cw.2.2)
  exact sup_le (sup_le (p.le.trans (sup_le_sup le_sup_left le_sup_left))
    (le_sup_right.trans le_sup_left)) (le_sup_right.trans le_sup_right)

private def Conditional (G : SimpleGraph (Fin n)) (x z b w : Fin n) : Prop :=
  ∀ A B, Paint G A B → Tip A w → Tip B w → A.Adj x b →
    (¬ Tip A z → Tip A x) ∧ (Tip A x → ¬ Tip A z) ∧
    (Tip A z → Tip B z → (cut A x b).Reachable z b)

private lemma joint_restrain (r : ¬ Jointly (H ⊔ edge y b ⊔ edge z x ⊔ edge z y) x w)
    (cw : Clear w z x y) (wb : w ≠ b)
    (tz : Two (H ⊔ edge y b) z) (tx : Tip (H ⊔ edge y b) x)
    (ty : Tip (H ⊔ edge y b) y) (fy : Free H y) (no : ¬ H.Adj x b)
    (xy : x ≠ y) (yb : y ≠ b) (zx : z ≠ x) (zy : z ≠ y) (zb : z ≠ b)
    (xa : H.Adj x a) : Conditional (H ⊔ edge x b) x z b w := by
  intro A B p aw bw e
  have jw := (aw.anti (cut_le (u := x) (v := b))).after cw.2.2 wb
  have q := p.trim no e
  have f := fy.anti q.left
  have j := q.grow (fy _) f.tip ((p.red.two b).after_cut e) (f.unreach yb)
  have nr := still_separate f xy (remove_adj p.red.ac e)
  have ns : ¬ B.Reachable x y := fun r => (fy.anti q.right).unreach xy.symm r.symm
  have az (t : Tip A z) := (t.anti (cut_le (u := x) (v := b))).after zy zb
  have inv (t : Tip A x) : Free (cut A x b ⊔ edge y b) x := by
    have l : Free (cut A x b) x := by
      intro i h
      exact cut_no ((t (cut_le h) e) ▸ h)
    exact l.away e.ne xy
  constructor
  · intro nz
    have nz' : ¬ Tip (cut A x b ⊔ edge y b) z := by
      intro h
      apply nz
      have k := (h.anti (show cut A x b ≤ cut A x b ⊔ edge y b from le_sup_left)).after zx zb
      rwa [cut_eq e] at k
    have h := joint_same r j.swap cw bw jw zx zy xy tx ty (j.free_two tz nz') ns
    have s : Free (cut A x b) x := h.anti le_sup_left
    have k := s.after (x := b)
    rwa [cut_eq e] at k
  constructor
  · intro t l
    by_cases bz : Tip B z
    · exact joint_pick r j cw jw bw zx zy xy tx ty (az l) bz (inv t)
        (fun g => (fy.anti q.right).unreach zy.symm g.symm)
    have bx := joint_same r j cw jw bw zx zy xy tx ty (j.swap.free_two tz bz) nr
    have ax := ((p.edges x a).mp (Or.inl xa)).resolve_right (bx _)
    exact no ((t ax e) ▸ xa)
  · intro t s
    by_contra missing
    have nt : ¬ Tip A x := fun hx =>
      joint_pick r j cw jw bw zx zy xy tx ty (az t) s (inv hx)
        (fun g => (fy.anti q.right).unreach zy.symm g.symm)
    have hb : Free B x := by
      by_contra g
      unfold Free at g
      push Not at g
      obtain ⟨i,k⟩ := g
      have l := j.swap.free_other tx k
      have m := (l.anti (show cut A x b ≤ cut A x b ⊔ edge y b from le_sup_left)).after (x := b)
      rw [cut_eq e] at m
      exact nt m
    exact joint_pick r j.swap cw bw jw zx zy xy tx ty s (az t) hb (still_separate f zy missing)

/-! ## Two witness paintings for the marked case -/

private structure Tangle (K : SimpleGraph (Fin n)) (x z b w : Fin n) : Prop where
  peel : Peel K
  cap : Cap K
  allPairs : ∀ i j, Two K i → Two K j → Jointly K i j
  xz : x ≠ z
  xw : x ≠ w
  wz : w ≠ z
  wb : w ≠ b
  zb : z ≠ b
  tx : Two K x
  tz : Two K z
  tw : Two K w
  anchor : K.Adj x b
  missing : ¬ K.Adj x z
  law : Conditional K x z b w

private lemma Splice.tangle (s : Splice G H z x y b) (d : Loss G x w)
    (e : G.Adj z x) (cw : Clear w z x y) (wb : w ≠ b) :
    Tangle (H ⊔ edge x b) x z b w := by
  have r : ¬ Jointly (H ⊔ edge y b ⊔ edge z x ⊔ edge z y) x w := s.eq.symm ▸ d.bad
  have t := s.keep (d.wt.anti s.sub) cw.2.1 wb
  obtain ⟨a,xa,az⟩ := d.other e
  have h : H.Adj x a := by
    rw [← s.eq] at xa
    have := s.zx
    have := s.xy
    have := s.xb
    rcases edge_cases xa with l | k | k
    · rcases edge_cases l with m | k | k
      · rcases edge_cases m with n | k | k
        · exact n
        all_goals tauto
      all_goals tauto
    all_goals tauto
  have n : ¬ (H ⊔ edge x b).Adj x z := by
    intro g
    rcases edge_cases g with l | k | k
    · exact az (s.tx (Or.inl h) (Or.inl l))
    · exact s.zb k.2
    exact s.xb k.1
  exact ⟨s.peel,s.cap,d.smaller _ s.peel s.cap s.lt,s.zx.symm,d.tension.vw,cw.1,wb,s.zb,
    s.x2,s.z2,t,put_adj _ s.xb,n,
    joint_restrain r cw wb s.tz s.tx s.ty s.fy s.no s.xy s.yb s.zx s.zy s.zb h⟩

private lemma Tangle.witness (t : Tangle K x z b w) :
    ∃ A B, Paint K A B ∧ Together A B z w ∧ ¬ Tip A x ∧ A.Adj x b ∧
      (cut A x b).Reachable z b := by
  obtain ⟨A,B,p,az,bz,aw,bw⟩ := t.allPairs _ _ t.tz t.tw
  rcases (p.edges _ _).mp t.anchor with e|e
  · have q := t.law _ _ p aw bw e
    exact ⟨A,B,p,⟨az,bz,aw,bw⟩,fun s => q.2.1 s az,e,q.2.2 az bz⟩
  have q := t.law _ _ p.swap bw aw e
  exact ⟨B,A,p.swap,⟨bz,az,bw,aw⟩,fun s => q.2.1 s bz,e,q.2.2 bz az⟩

private lemma Tangle.otherWitness (t : Tangle K x z b w) :
    ∃ A B, Paint K A B ∧ Together A B x w ∧ ¬ Tip A z ∧ A.Adj x b := by
  obtain ⟨A,B,p,ax,bx,aw,bw⟩ := t.allPairs _ _ t.tx t.tw
  rcases (p.edges _ _).mp t.anchor with e|e
  · exact ⟨A,B,p,⟨ax,bx,aw,bw⟩,(t.law _ _ p aw bw e).2.1 ax,e⟩
  exact ⟨B,A,p.swap,⟨bx,ax,bw,aw⟩,(t.law _ _ p.swap bw aw e).2.1 bx,e⟩

private lemma Panel.single (r : Panel G H z b x y) (p : Paint H A B) (o : Away w z b x y)
    (s : Together A B z w) (fb : Free A b) : Jointly G x w := by
  have t := r.corners
  have l := (t.swap.flip.anti p.left).three p.red fb s.1
  have q := p.blue.leaf (t.fx.anti p.right) s.2.1 t.vx
  have fx := ((t.fx.anti p.left).away t.xy t.vx.symm).away t.xy t.wx.symm
  have aw := ((s.2.2.1.after o.1 o.2.2.2).after o.2.1 o.2.2.2).after o.2.1 o.2.2.1
  refine Jointly.of_cover l q ?_ (fx.after_rev t.wx) ((t.fx.anti p.right).after_rev t.vx)
    aw (s.2.2.2.after o.1 o.2.2.1)
  rw [← r.eq]
  intro i j e
  simp only [square,sup_adj,p.edges] at e ⊢
  tauto

private lemma Panel.marked (r : Panel G H z b x y) (d : Loss G x w)
    (o : Away w z b x y) : False := by
  obtain ⟨A,B,p,az,bz,aw,bw⟩ :=
    d.smaller H (d.peel.anti r.sub) (d.cap.anti r.sub) r.lt _ _ r.tz (d.wt.anti r.sub)
  have t := r.corners
  by_cases ab : Tip A b
  · by_cases bb : Tip B b
    · have l := (t.anti p.left).parallel p.red az ab
      have q := (t.flip.anti p.right).parallel p.blue bz bb
      apply d.bad
      refine Jointly.of_cover l q ?_
        (((t.fx.anti p.left).after_rev t.vx).after t.wx.symm t.xy)
        (((t.fx.anti p.right).away t.xy t.vx.symm).after_rev t.wx)
        ((aw.after o.1 o.2.2.1).after o.2.1 o.2.2.2)
        ((bw.after o.1 o.2.2.2).after o.2.1 o.2.2.1)
      rw [← r.eq]
      intro i j e
      simp only [square,sup_adj,p.edges] at e ⊢
      tauto
    exact d.bad (r.single p o ⟨az,bz,aw,bw⟩ (p.swap.free_two r.tb bb))
  exact d.bad (r.single p.swap o ⟨bz,az,bw,aw⟩ (p.free_two r.tb ab))

private lemma Loss.marked (d : Loss G v w) (e : G.Adj z v) (f : G.Adj z y)
    (ty : Plain G v w y) : ∃ K b, Tangle K v z b w ∧ weight K < weight G := by
  obtain ⟨b,yb,bz⟩ := d.other f
  have wz := d.swap.avoids f.symm ty.1 ty.2.1
  have wb := d.swap.avoids yb ty.1 ty.2.1
  have vb := d.avoids yb ty.1 ty.2.2
  have no : ¬ G.Adj v b := by
    intro g
    obtain ⟨H,r⟩ := d.panelOut e f ty.2.1 d.vt ty.1 g yb bz
    exact r.marked d ⟨wz,wb,d.tension.vw.symm,ty.2.2⟩
  obtain ⟨H,r⟩ := d.reshape e f ty.2.1 d.vt ty.1 yb bz no vb
  exact ⟨_,b,r.tangle d e ⟨wz,d.tension.vw.symm,ty.2.2⟩ wb,r.lt⟩

/-! ## Adjacent marks on a triangle -/

private structure Always (H : SimpleGraph (Fin n)) (z : Fin n) : Prop where
  peel : Peel H
  cap : Cap H
  allPairs : ∀ i j, Two H i → Two H j → Jointly H i j
  z2 : Two H z
  full : ¬ Tip H z
  both : ∀ A B, Paint H A B → Tip A z ∧ Tip B z

private lemma single_triangle (p : Paint H A B) (fv : Free H v) (fw : Free H w)
    (vz : v ≠ z) (wz : w ≠ z) (vw : v ≠ w) (bz : Free B z) :
    Jointly (H ⊔ edge v w ⊔ edge z v ⊔ edge z w) v w := by
  have l := p.red.add (fv.anti p.left).tip (fw.anti p.left).tip ((fv.anti p.left).unreach vw)
  have r := (p.blue.leaf (fv.anti p.right) bz.tip vz.symm).leaf
    ((fw.anti p.right).away vw.symm wz) bz.after wz.symm
  refine Jointly.of_cover l r ?_ (fv.anti p.left).after
    (((fv.anti p.right).after_rev vz.symm).after vz vw)
    ((fw.anti p.left).after_rev vw) (((fw.anti p.right).away vw.symm wz).after_rev wz.symm)
  intro i j e
  simp only [sup_adj,p.edges] at e ⊢
  tauto

private lemma Loss.triangle (d : Loss G v w) (e : G.Adj z v) (f : G.Adj z w) :
    ∃ H, Always H z ∧ weight H < weight G := by
  have vw : G.Adj v w := Classical.byContradiction fun g => d.separate g e f
  let J := detach G z v w
  let H := cut J v w
  have sub : H ≤ G := cut_le.trans detach_le
  have j : J.Adj v w := detach_keep vw e.ne.symm f.ne.symm
  have t : Two H z := (d.cap.center e f vw.ne).anti cut_le
  have fv := free_of_two_cuts d.vt e vw.symm f.ne sub (fun a => detach_no (cut_le a))
    (fun a => cut_no a.symm)
  have fw := free_of_two_cuts d.wt f vw e.ne sub (fun a => detach_no' (cut_le a)) cut_no
  have lt := weight_drop sub vw cut_no
  have p := d.peel.anti sub
  have c := d.cap.anti sub
  have eq : H ⊔ edge v w ⊔ edge z v ⊔ edge z w = G := by
    unfold H
    rw [cut_eq j]
    exact detach_eq e f vw.ne
  have r : ¬ Jointly (H ⊔ edge v w ⊔ edge z v ⊔ edge z w) v w := eq.symm ▸ d.bad
  refine ⟨H,⟨p,c,d.smaller H p c lt,t,?_,?_⟩,lt⟩
  · intro u
    obtain ⟨A,B,q⟩ := (d.can.anti sub).paint
    rcases q.free_side u with free | free
    · exact r (single_triangle q.swap fv fw e.ne.symm f.ne.symm vw.ne free)
    exact r (single_triangle q fv fw e.ne.symm f.ne.symm vw.ne free)
  intro A B q
  constructor
  · by_contra bad
    exact r (single_triangle q fv fw e.ne.symm f.ne.symm vw.ne (q.free_two t bad))
  by_contra bad
  exact r (single_triangle q.swap fv fw e.ne.symm f.ne.symm vw.ne (q.swap.free_two t bad))

private def Alternative (G : SimpleGraph (Fin n)) : Prop :=
  ∃ H : SimpleGraph (Fin n), weight H < weight G ∧
    ((∃ z, Always H z) ∨ (∃ x z b w, Tangle H x z b w) ∨ (∃ v w z b, Wall H v w z b))

private lemma Loss.caseMarked (d : Loss G v w) (e : G.Adj z v) (f : G.Adj z y)
    (vy : v ≠ y) (ty : Two G y) : Alternative G := by
  by_cases wy : w = y
  · subst y
    obtain ⟨H,p,l⟩ := d.triangle e f
    exact ⟨H,l,.inl ⟨z,p⟩⟩
  obtain ⟨K,b,p,l⟩ := d.marked e f ⟨ty,vy,wy⟩
  exact ⟨K,l,.inr (.inl ⟨v,z,b,w,p⟩)⟩

private lemma Loss.alternative (d : Loss G v w) : Alternative G := by
  obtain ⟨z,x,y,e,f,xy,tx,ty,_⟩ := d.pivot
  by_cases vx : v = x
  · subst x
    exact d.caseMarked e f xy ty
  by_cases wx : w = x
  · subst x
    exact d.swap.caseMarked e f xy ty
  by_cases vy : v = y
  · subst y
    exact d.caseMarked f e xy.symm tx
  by_cases wy : w = y
  · subst y
    exact d.swap.caseMarked f e xy.symm tx
  obtain ⟨H,b,r,o,s⟩ := d.twinned e f xy ⟨tx,vx,wx⟩ ⟨ty,vy,wy⟩
  exact ⟨H,r.lt,.inr (.inr ⟨v,w,z,b,r.wall d o s⟩)⟩

private lemma enough_three
    (single : ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {z : Fin n}, Always G z → False)
    (side : ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {x z b w : Fin n}, Tangle G x z b w → False)
    (pair : ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {v w z b : Fin n}, Wall G v w z b → False) :
    R_arxiv_2007_06066_R3.H2 := by
  apply enough_loss
  intro n G v w d
  obtain ⟨H,_,⟨_,r⟩|⟨_,_,_,_,r⟩|⟨_,_,_,_,r⟩⟩ := d.alternative
  · exact single r
  · exact side r
  exact pair r

/-! ## Simultaneous splitting below the induction bound -/

private def Complete (G : SimpleGraph (Fin n)) : Prop :=
  ∀ i j, Two G i → Two G j → Jointly G i j

private structure Sound (G : SimpleGraph (Fin n)) : Prop where
  peel : Peel G
  cap : Cap G
  all : ∀ (H : SimpleGraph (Fin n)), Peel H → Cap H → weight H ≤ weight G → Complete H

private lemma Sound.full (s : Sound G) : Complete G :=
  s.all G s.peel s.cap le_rfl

private lemma Sound.smaller (s : Sound G) (p : Peel H) (c : Cap H)
    (l : weight H ≤ weight G) : Sound H :=
  ⟨p,c, fun J pj cj h => s.all J pj cj (h.trans l)⟩

private lemma Sound.sub (s : Sound G) (l : H ≤ G) : Sound H :=
  s.smaller (s.peel.anti l) (s.cap.anti l) (sum_le_sum fun i _ => card_le_card (nb_sub l i))

private lemma Reduced.sound (d : Reduced G) (p : Peel H) (c : Cap H) (l : weight H < weight G) :
    Sound H :=
  ⟨p,c,fun J pj cj h => d.smaller J pj cj (h.trans_lt l)⟩

private def Sealed (G : SimpleGraph (Fin n)) (v w z : Fin n) : Prop :=
  ∀ A B, Paint G A B → Together A B v w → Tip A z → Tip B z → False

private structure Stone (G : SimpleGraph (Fin n)) (v w z b : Fin n) : Prop where
  sound : Sound G
  vw : v ≠ w
  zb : z ≠ b
  vz : v ≠ z
  vb : v ≠ b
  wz : w ≠ z
  wb : w ≠ b
  vt : Two G v
  wt : Two G w
  zt : Two G z
  bt : Two G b
  zs : Sealed G v w z
  bs : Sealed G v w b

private lemma Wall.stone (h : Wall G v w z b) (s : Sound G) : Stone G v w z b := by
  refine ⟨s,h.vw,h.zb,h.vz,h.vb,h.wz,h.wb,h.vt,h.wt,h.zt,h.bt,?_,?_⟩
  · intro A B p t a c
    rcases h.blocks A B p t with q|q
    · exact q.1 a
    exact q.1 c
  intro A B p t a c
  rcases h.blocks A B p t with q|q
  · exact q.2 a
  exact q.2 c

private lemma Stone.flip (h : Stone G v w z b) : Stone G v w b z :=
  ⟨h.sound,h.vw,h.zb.symm,h.vb,h.vz,h.wb,h.wz,h.vt,h.wt,h.bt,h.zt,h.bs,h.zs⟩

private lemma Stone.dual (h : Stone G v w z b) : Stone G w v z b :=
  ⟨h.sound,h.vw.symm,h.zb,h.wz,h.wb,h.vz,h.vb,h.wt,h.vt,h.zt,h.bt,
    fun A B p t => h.zs A B p t.dual,fun A B p t => h.bs A B p t.dual⟩

private lemma Stone.exist (h : Stone G v w z b) :
    ∃ A B, Paint G A B ∧ Together A B v w ∧ ¬ Tip A z := by
  obtain ⟨A,B,p,av,bv,aw,bw⟩ := h.sound.full _ _ h.vt h.wt
  have t : Together A B v w := ⟨av,bv,aw,bw⟩
  by_cases az : Tip A z
  · exact ⟨B,A,p.swap,t.flip,h.zs _ _ p t az⟩
  exact ⟨A,B,p,t,az⟩

private lemma Stone.noTouch (h : Stone G v w z b) : ¬ G.Adj v z := by
  intro e
  let H := cut G v z
  have tv : Tip H v := h.vt.lost cut_le e.symm (fun g => cut_no g.symm)
  have tz : Tip H z := h.zt.lost cut_le e cut_no
  have bad (A B : SimpleGraph (Fin n)) (p : Paint H A B) (t : Together A B w b)
      (f : Free A v) : False := by
    have q := p.grow cut_no f.tip (tz.anti p.left) (f.unreach e.ne)
    rw [cut_eq e] at q
    have r := t.after h.vw.symm h.wz h.vb.symm h.zb.symm
    exact h.bs _ _ q ⟨f.after,tv.anti p.right,r.1,r.2.1⟩ r.2.2.1 r.2.2.2
  obtain ⟨A,B,p,a,c,l,r⟩ :=
    (h.sound.sub (show H ≤ G from cut_le)).full _ _ (h.wt.anti cut_le) (h.bt.anti cut_le)
  have t : Together A B w b := ⟨a,c,l,r⟩
  rcases p.free_side tv with f|f
  · exact bad _ _ p t f
  exact bad _ _ p.swap t.flip f

private lemma Sealed.saturated (r : Sealed G v w z) (tz : Two G z)
    (p : Paint G A B) (t : Together A B v w) (az : ¬ Tip A z)
    (e : G.Adj z x) (cz : v ≠ z) (jz : w ≠ z) (cx : v ≠ x) (jx : w ≠ x) :
    ¬ Tip B x := by
  intro bx
  have f := p.free_two tz az
  have q := p.change e f bx
  have ax := ((p.edges _ _).mp e).resolve_right (f _)
  have l := (t.remove (cut_le (u := z) (v := x))).flip.after cz cx jz jx
  exact r _ _ q l.flip ((p.red.two z).lost cut_le ax.symm (fun g => cut_no g.symm)) f.after

private lemma Stone.high (h : Stone G v w z b) (e : G.Adj z x) : 3 ≤ (nb G x).card := by
  obtain ⟨A,B,p,t,a⟩ := h.exist
  have vx : v ≠ x := fun eq => h.noTouch (eq.symm ▸ e.symm)
  have wx : w ≠ x := fun eq => h.dual.noTouch (eq.symm ▸ e.symm)
  have bx := h.zs.saturated h.zt p t a e h.vz h.wz vx wx
  have ax := ((p.edges _ _).mp e).resolve_right (p.free_two h.zt a _)
  have pos : 0 < (nb A x).card := card_pos.mpr ⟨z,mem_nb.mpr ax.symm⟩
  rw [tip_count] at bx
  have := p.sum_eq x
  omega

private lemma Stone.noNear (h : Stone G v w z b) : ¬ G.Adj z b := by
  intro e
  have := h.high e
  have := two_count.mp h.bt
  omega

private lemma Stone.other (h : Stone G v w z b) (_e : G.Adj z x) :
    ∃ y, G.Adj z y ∧ y ≠ x := by
  obtain ⟨A,B,p,_,a⟩ := h.exist
  by_contra! u
  have l : Tip G z := fun _ _ i j => (u _ i).trans (u _ j).symm
  exact a (l.anti p.left)

/-! ## Moving a constraint past a neighbor of degree at most three -/

private lemma Sealed.cover (s : Sealed G v w z) (ha : LinearF A) (hb : LinearF B)
    (le : G ≤ A ⊔ B) (t : Together A B v w) (a : Tip A z) (b : Tip B z) : False := by
  have sub : G \ A ≤ B := fun _ _ e => Or.resolve_left (le e.1) e.2
  have p : Paint G (G ⊓ A) (G \ A) := by
    refine ⟨ha.anti inf_le_right,hb.anti sub,?_,fun _ _ e f => f.2 e.2⟩
    intro i j
    change G.Adj i j ↔ (G.Adj i j ∧ A.Adj i j) ∨ G.Adj i j ∧ ¬ A.Adj i j
    tauto
  exact s _ _ p ((t.remove inf_le_right).flip.remove sub).flip (a.anti inf_le_right) (b.anti sub)

private lemma Sealed.cross (s : Sealed (H ⊔ edge z x ⊔ edge z y) v w z)
    (p : Paint H A B) (t : Together A B v w)
    (cv : Clear v z x y) (cw : Clear w z x y) (f : Free H z)
    (zx : z ≠ x) (zy : z ≠ y) (a : Tip A x) (b : Tip B y) : False := by
  have fa := f.anti p.left
  have fb := f.anti p.right
  have r := (t.after cv.1 cv.2.1 cw.1 cw.2.1).flip.after cv.1 cv.2.2 cw.1 cw.2.2
  refine s.cover (p.red.add fa.tip a (fa.unreach zx)) (p.blue.add fb.tip b (fb.unreach zy))
    ?_ r.flip fa.after fb.after
  exact sup_le (sup_le (p.le.trans (sup_le_sup le_sup_left le_sup_left))
    (le_sup_right.trans le_sup_left)) (le_sup_right.trans le_sup_right)

private lemma Sealed.blocked (s : Sealed (H ⊔ edge z x ⊔ edge z y) v w z)
    (p : Paint H A B) (t : Together A B v w)
    (cv : Clear v z x y) (cw : Clear w z x y) (f : Free H z)
    (zx : z ≠ x) (zy : z ≠ y) (tx : Two H x) (cy : (nb H y).card ≤ 3) :
    SameMono A B x y := by
  by_cases a : Tip A x
  · have by' : ¬ Tip B y := s.cross p t cv cw f zx zy a
    have ay : Tip A y := by
      rw [tip_count] at by' ⊢
      have := p.sum_eq y
      omega
    exact Or.inr ⟨fun bx => s.cross p.swap t.flip cv cw f zx zy bx ay,by'⟩
  have bx := (p.free_two tx a).tip
  exact Or.inl ⟨a,s.cross p.swap t.flip cv cw f zx zy bx⟩

private lemma Sealed.fan (s : Sealed (H ⊔ edge z x ⊔ edge z y) v w b)
    (p : Paint H A B) (t : Together A B v w)
    (cv : Clear v z x y) (cw : Clear w z x y) (cb : Clear b z x y) (f : Free H z)
    (zx : z ≠ x) (zy : z ≠ y) (xy : x ≠ y) (tx : Two H x) (cy : (nb H y).card ≤ 3)
    (ax : ¬ Tip A x) (ay : ¬ Tip A y) (ab : Tip A b) (bb : Tip B b) : False := by
  have bx := p.free_two tx ax
  have by' : Tip B y := by
    rw [tip_count] at ay ⊢
    have := p.sum_eq y
    omega
  have hb := p.blue.fan (f.anti p.right) bx.tip by' zx zy (bx.unreach xy)
  have r := (t.flip.after cv.1 cv.2.1 cw.1 cw.2.1).after cv.1 cv.2.2 cw.1 cw.2.2
  refine s.cover p.red hb ?_ r.flip ab ((bb.after cb.1 cb.2.1).after cb.1 cb.2.2)
  exact sup_le (sup_le (p.le.trans (sup_le_sup le_rfl (le_sup_left.trans le_sup_left)))
    ((le_sup_right.trans le_sup_left).trans le_sup_right)) (le_sup_right.trans le_sup_right)

private lemma Stone.roll (h : Stone G v w z b) (e : G.Adj z x) (small : (nb G x).card ≤ 3) :
    ∃ H : SimpleGraph (Fin n), Stone H v w x b ∧ weight H < weight G := by
  obtain ⟨y,i,yx⟩ := h.other e
  let H := detach G z x y
  have f : Free H z := free_of_two_cuts h.zt e.symm i.symm yx.symm detach_le
    (fun t => detach_no t.symm) (fun t => detach_no' t.symm)
  have sx := nb_drop (H := H) detach_le e.symm (fun t => detach_no t.symm)
  have sy := nb_drop (H := H) detach_le i.symm (fun t => detach_no' t.symm)
  have tx : Two H x := two_count.mpr (by omega)
  have cy : (nb H y).card ≤ 3 := by have := h.sound.cap y; omega
  have eq : H ⊔ edge z x ⊔ edge z y = G := detach_eq e i yx.symm
  have r : Sealed (H ⊔ edge z x ⊔ edge z y) v w z := eq.symm ▸ h.zs
  have s : Sealed (H ⊔ edge z x ⊔ edge z y) v w b := eq.symm ▸ h.bs
  have cv : Clear v z x y := ⟨h.vz,fun l => h.noTouch (l.symm ▸ e.symm),
    fun l => h.noTouch (l.symm ▸ i.symm)⟩
  have cw : Clear w z x y := ⟨h.wz,fun l => h.dual.noTouch (l.symm ▸ e.symm),
    fun l => h.dual.noTouch (l.symm ▸ i.symm)⟩
  have cb : Clear b z x y := ⟨h.zb.symm,fun l => h.noNear (l.symm ▸ e),
    fun l => h.noNear (l.symm ▸ i)⟩
  refine ⟨H,⟨h.sound.sub detach_le,h.vw,cb.2.1.symm,cv.2.1,h.vb,cw.2.1,h.wb,
    h.vt.anti detach_le,h.wt.anti detach_le,tx,h.bt.anti detach_le,?_,?_⟩,
    weight_drop detach_le e detach_no⟩
  · intro A B p t ax bx
    rcases r.blocked p t cv cw f e.ne i.ne tx cy with l|l
    · exact l.1 ax
    exact l.1 bx
  intro A B p t ab bb
  rcases r.blocked p t cv cw f e.ne i.ne tx cy with l|l
  · exact s.fan p t cv cw cb f e.ne i.ne yx.symm tx cy l.1 l.2 ab bb
  exact s.fan p.swap t.flip cv cw cb f e.ne i.ne yx.symm tx cy l.1 l.2 bb ab

/-! ## Switches that preserve both marks -/

private lemma Sealed.noCross (rx : Sealed (H ⊔ edge z x ⊔ edge z y) v w x)
    (ry : Sealed (H ⊔ edge z x ⊔ edge z y) v w y) (p : Paint H A B) (t : Together A B v w)
    (cv : Clear v z x y) (cw : Clear w z x y)
    (vx : z ≠ x) (vy : z ≠ y) (xy : x ≠ y) (tx : Tip H x) (ty : Tip H y)
    (ta : Tip A z) (tb : Tip B z) (na : ¬ A.Reachable z x) (nb : ¬ B.Reachable z y) :
    False := by
  have ha := p.red.add ta (tx.anti p.left) na
  have hb := p.blue.add tb (ty.anti p.right) nb
  have sub : H ⊔ edge z x ⊔ edge z y ≤ (A ⊔ edge z x) ⊔ (B ⊔ edge z y) :=
    sup_le (sup_le (p.le.trans (sup_le_sup le_sup_left le_sup_left))
      (le_sup_right.trans le_sup_left)) (le_sup_right.trans le_sup_right)
  have s := (t.after cv.1 cv.2.1 cw.1 cw.2.1).flip.after cv.1 cv.2.2 cw.1 cw.2.2
  have bx : Free B x := by
    intro i e
    have f := p.swap.free_other tx e
    exact rx.cover ha hb sub s.flip (f.after_rev vx) ((tx.anti p.right).after vx.symm xy)
  have ay : Free A y := by
    intro i e
    have f := p.free_other ty e
    exact ry.cover ha hb sub s.flip ((ty.anti p.left).after vy.symm xy.symm) (f.after_rev vy)
  have ha' := p.red.leaf ay ta vy
  have hb' := p.blue.leaf bx tb vx
  exact rx.cover ha' hb' (sup_le (sup_le (p.le.trans (sup_le_sup le_sup_left le_sup_left))
    (le_sup_right.trans le_sup_right)) (le_sup_right.trans le_sup_left))
    ((t.after cv.1 cv.2.2 cw.1 cw.2.2).flip.after cv.1 cv.2.1 cw.1 cw.2.1).flip
    ((tx.anti p.left).after vx.symm xy) (bx.after_rev vx)

private lemma Sealed.noSplit (rx : Sealed (H ⊔ edge z x ⊔ edge z y) v w x)
    (ry : Sealed (H ⊔ edge z x ⊔ edge z y) v w y) (p : Paint H A B) (t : Together A B v w)
    (cv : Clear v z x y) (cw : Clear w z x y)
    (vx : z ≠ x) (vy : z ≠ y) (xy : x ≠ y) (tx : Tip H x) (ty : Tip H y)
    (ta : Tip A z) (tb : Tip B z) (na : ¬ A.Reachable x y) (nb : ¬ B.Reachable x y) :
    False := by
  by_cases ax : A.Reachable z x
  · exact rx.noCross ry p.swap t.flip cv cw vx vy xy tx ty tb ta (p.no_other tx vx.symm ax)
      (fun ay => na (ax.symm.trans ay))
  by_cases by' : B.Reachable z y
  · exact rx.noCross ry p.swap t.flip cv cw vx vy xy tx ty tb ta (fun bx => nb (bx.symm.trans by'))
      (p.swap.no_other ty vy.symm by')
  exact rx.noCross ry p t cv cw vx vy xy tx ty ta tb ax by'

private lemma Sealed.mustSame (rx : Sealed (H ⊔ edge z x ⊔ edge z y) v w x)
    (p : Paint H A B) (t : Together A B v w)
    (cv : Clear v z x y) (cw : Clear w z x y) (vx : z ≠ x) (vy : z ≠ y) (xy : x ≠ y)
    (tx : Tip H x) (ty : Tip H y) (free : Free A z) (na : ¬ A.Reachable x y) :
    Free B x := by
  intro i xz
  have fx := p.swap.free_other tx xz
  have ha := p.red.fan free (tx.anti p.left) (ty.anti p.left) vx vy na
  have le : H ⊔ edge z x ⊔ edge z y ≤ (A ⊔ edge z x ⊔ edge z y) ⊔ B :=
    sup_le (sup_le (p.le.trans (sup_le_sup
      (le_sup_left.trans le_sup_left) le_rfl)) ((le_sup_right.trans le_sup_left).trans le_sup_left))
      (le_sup_right.trans le_sup_left)
  exact rx.cover ha p.blue le ((t.after cv.1 cv.2.1 cw.1 cw.2.1).after cv.1 cv.2.2 cw.1 cw.2.2)
    ((fx.after_rev vx).after vx.symm xy) (tx.anti p.right)

private lemma Sealed.mustSame' (ry : Sealed (H ⊔ edge z x ⊔ edge z y) v w y)
    (p : Paint H A B) (t : Together A B v w)
    (cv : Clear v z x y) (cw : Clear w z x y) (vx : z ≠ x) (vy : z ≠ y) (xy : x ≠ y)
    (tx : Tip H x) (ty : Tip H y) (free : Free A z) (na : ¬ A.Reachable x y) :
    Free B y := by
  rw [sup_right_comm] at ry
  exact ry.mustSame p t ⟨cv.1,cv.2.2,cv.2.1⟩ ⟨cw.1,cw.2.2,cw.2.1⟩ vy vx xy.symm ty tx free (fun r => na r.symm)

/-! ## Compressing a common neighbor of two constrained terminals -/

private lemma Sealed.noMeet (r : Sealed H v w x) (v2 : Two H x) (w2 : Two H y)
    (p : Paint H A B) (t : Together A B v w)
    (cv : Clear v z x y) (cw : Clear w z x y) (a : ¬ Tip A x) (b : ¬ Tip B y)
    (e : H.Adj x z) (f : H.Adj y z) : False := by
  have fv := p.free_two v2 a
  have fw := p.swap.free_two w2 b
  have av := ((p.edges _ _).mp e).resolve_right (fv _)
  have bw := ((p.edges _ _).mp f).resolve_left (fw _)
  have vw : x ≠ y := fun eq => fw _ (eq ▸ av)
  have ta := (p.red.two z).after_cut av
  have tb := (p.blue.two z).after_cut bw
  have fa := fw.anti (cut_le (u := x) (v := z))
  have fb := fv.anti (cut_le (u := y) (v := z))
  have ha := (p.red.anti cut_le).add fa.tip ta (fa.unreach f.ne)
  have hb := (p.blue.anti cut_le).add fb.tip tb (fb.unreach e.ne)
  have tv := (p.red.two x).lost (H := cut A x z) cut_le av.symm (fun h => cut_no h.symm)
  have l := ((t.remove (cut_le (u := x) (v := z))).flip.remove (cut_le (u := y) (v := z))).flip
  have r' := (l.after cv.2.2 cv.1 cw.2.2 cw.1).flip.after cv.2.1 cv.1 cw.2.1 cw.1
  apply r.cover ha hb _ r'.flip (tv.after vw e.ne) fb.after
  apply p.le.trans
  exact sup_le (cut_recover.trans (sup_le (le_sup_left.trans le_sup_left)
    (le_sup_right.trans le_sup_right))) (cut_recover.trans
      (sup_le (le_sup_left.trans le_sup_right) (le_sup_right.trans le_sup_left)))

private lemma sealed_meet (rx : Sealed (H ⊔ edge y b ⊔ edge z x ⊔ edge z y) v w x)
    (ry : Sealed (H ⊔ edge y b ⊔ edge z x ⊔ edge z y) v w y)
    (tv : Two (H ⊔ edge y b) z) (tx : Tip (H ⊔ edge y b) x)
    (ty : Tip (H ⊔ edge y b) y) (fy : Free H y) (no : ¬ H.Adj x b)
    (xy : x ≠ y) (yb : y ≠ b) (vx : z ≠ x) (vy : z ≠ y) (xa : H.Adj x a)
    (cv : Clear v z x y) (cw : Clear w z x y) (vb : v ≠ b) (wb : w ≠ b)
    (p : Paint (H ⊔ edge x b) A B) (t : Together A B v w) (e : A.Adj x b) : ¬ Tip A x ∧ ¬ Tip B z := by
  have q := p.trim no e
  have f := fy.anti q.left
  have j := q.grow (fy _) f.tip ((p.red.two b).after_cut e) (f.unreach yb)
  have l := (t.remove (cut_le (u := x) (v := b))).after cv.2.2 vb cw.2.2 wb
  have nr := still_separate f xy (remove_adj p.red.ac e)
  have ns : ¬ B.Reachable x y := fun r => (fy.anti q.right).unreach xy.symm r.symm
  have bv : ¬ Tip B z := by
    intro bv
    by_cases rv : Tip (cut A x b ⊔ edge y b) z
    · exact rx.noSplit ry j l cv cw vx vy xy tx ty rv bv nr ns
    have free := j.free_two tv rv
    have fy' := ry.mustSame' j.swap l.flip cv cw vx vy xy tx ty free ns
    exact fy' _ (put_adj _ yb)
  have free := j.swap.free_two tv bv
  have bx := rx.mustSame j l cv cw vx vy xy tx ty free nr
  have ax := ((p.edges x a).mp (Or.inl xa)).resolve_right (bx _)
  exact ⟨fun t => no ((t ax e) ▸ xa),bv⟩

private lemma Stone.notTwin (h : Stone G v w x y) (e : G.Adj z x) (f : G.Adj z y)
    (xb : G.Adj x b) (yb : G.Adj y b) (bz : b ≠ z) : False := by
  obtain ⟨A,B,p,t,ax⟩ := h.exist
  have vz : v ≠ z := fun l => h.noTouch (l.symm ▸ e)
  have wz : w ≠ z := fun l => h.dual.noTouch (l.symm ▸ e)
  have bx := p.free_two h.zt ax
  have ay : ¬ Tip A y := by
    intro a
    exact h.zs.noMeet h.zt h.bt p t ⟨vz,h.vz,h.vb⟩ ⟨wz,h.wz,h.wb⟩ ax
      (h.bs _ _ p t a) e.symm f.symm
  have by' := p.free_two h.bt ay
  have a1 := ((p.edges _ _).mp xb).resolve_right (bx _)
  have a2 := ((p.edges _ _).mp yb).resolve_right (by' _)
  have a3 := ((p.edges _ _).mp e.symm).resolve_right (bx _)
  have a4 := ((p.edges _ _).mp f.symm).resolve_right (by' _)
  have c : (cut A x b).Adj x z := cut_yes a3 (.inr bz.symm) (.inl a1.ne)
  have d : (cut A x b).Adj y z := cut_yes a4 (.inl h.zb.symm) (.inr e.ne)
  have g : (cut A x b).Adj y b := cut_yes a2 (.inl h.zb.symm) (.inr a1.ne.symm)
  exact remove_adj p.red.ac a1 ((c.reachable.trans d.symm.reachable).trans g.reachable)

private lemma Stone.reduce (h : Stone G v w x y) : Reduced G := by
  obtain ⟨_,_,p,_⟩ := h.exist
  exact ⟨h.sound.peel,h.sound.cap,p.can,fun K q c l => h.sound.all K q c l.le⟩

private lemma Stone.merge (h : Stone G v w x y) (e : G.Adj z x) (f : G.Adj z y) :
    ∃ K : SimpleGraph (Fin n), Stone K v w x z ∧ weight K < weight G := by
  obtain ⟨b,yb,bz⟩ := h.flip.other f.symm
  have xb : ¬ G.Adj x b := fun d => h.notTwin e f d yb bz
  have nb : x ≠ b := fun l => h.noNear (l.symm ▸ yb.symm)
  have vb : v ≠ b := fun l => h.flip.noTouch (l.symm ▸ yb.symm)
  have wb : w ≠ b := fun l => h.flip.dual.noTouch (l.symm ▸ yb.symm)
  have vz : v ≠ z := fun l => h.noTouch (l.symm ▸ e)
  have wz : w ≠ z := fun l => h.dual.noTouch (l.symm ▸ e)
  obtain ⟨H,s⟩ := h.reduce.reshape e f h.zb h.zt h.bt yb bz xb nb
  obtain ⟨a,xa,az⟩ := h.other e.symm
  have k : H.Adj x a := by
    rw [← s.eq] at xa
    have := s.zx
    have := s.xy
    have := s.xb
    rcases edge_cases xa with l|j|j
    · rcases edge_cases l with m|j|j
      · rcases edge_cases m with i|j|j
        · exact i
        all_goals tauto
      all_goals tauto
    all_goals tauto
  have r : Sealed (H ⊔ edge y b ⊔ edge z x ⊔ edge z y) v w x := s.eq.symm ▸ h.zs
  have m : Sealed (H ⊔ edge y b ⊔ edge z x ⊔ edge z y) v w y := s.eq.symm ▸ h.bs
  have aux (A B) (p : Paint (H ⊔ edge x b) A B) (t : Together A B v w) (i : A.Adj x b) :=
    sealed_meet r m s.tz s.tx s.ty s.fy s.no s.xy s.yb s.zx s.zy k
      ⟨vz,h.vz,h.vb⟩ ⟨wz,h.wz,h.wb⟩ vb wb p t i
  refine ⟨_,⟨h.sound.smaller s.peel s.cap s.lt.le,h.vw,s.zx.symm,h.vz,vz,h.wz,wz,
    s.keep (h.vt.anti s.sub) h.vz vb,s.keep (h.wt.anti s.sub) h.wz wb,s.x2,s.z2,?_,?_⟩,s.lt⟩
  · intro A B p t ax bx
    rcases (p.edges _ _).mp (put_adj _ nb) with i|i
    · exact (aux A B p t i).1 ax
    exact (aux B A p.swap t.flip i).1 bx
  intro A B p t ay by'
  rcases (p.edges _ _).mp (put_adj _ nb) with i|i
  · exact (aux A B p t i).2 by'
  exact (aux B A p.swap t.flip i).2 ay

/-! ## A minimal obstruction with four distinguished terminals -/

private structure Fort (G : SimpleGraph (Fin n)) (v w z b : Fin n) : Prop extends Stone G v w z b where
  min : ∀ (K : SimpleGraph (Fin n)) (i j r s : Fin n), Stone K i j r s → weight K < weight G → False

private lemma Stone.fort (h : Stone G v w z b) :
    ∃ (H : SimpleGraph (Fin n)) (i j r s : Fin n), Fort H i j r s ∧ weight H ≤ weight G := by
  let P (m : ℕ) := ∃ (H : SimpleGraph (Fin n)) (i j r s : Fin n), Stone H i j r s ∧ weight H = m
  have init : P (weight G) := ⟨G,v,w,z,b,h,rfl⟩
  have ex : ∃ m, P m := ⟨_,init⟩
  classical
  obtain ⟨K,i,j,r,s,p,eq⟩ := Nat.find_spec ex
  refine ⟨K,i,j,r,s,⟨p,?_⟩,eq.trans_le (Nat.find_min' ex init)⟩
  intro J l k a c g lt
  exact Nat.find_min ex (lt.trans_eq eq) ⟨_,_,_,_,_,g,rfl⟩

private lemma Fort.flip (h : Fort G v w z b) : Fort G v w b z :=
  ⟨h.toStone.flip,h.min⟩

private lemma Fort.dual (h : Fort G v w z b) : Fort G w v z b :=
  ⟨h.toStone.dual,h.min⟩

private lemma Fort.full (h : Fort G v w z b) (e : G.Adj z x) : (nb G x).card = 4 := by
  by_contra bad
  have c := h.sound.cap x
  obtain ⟨K,p,l⟩ := h.toStone.roll e (by omega)
  exact h.min K _ _ _ _ p l

private lemma Fort.apart (h : Fort G v w z b) (e : G.Adj z x) (f : G.Adj b x) : False := by
  obtain ⟨K,p,l⟩ := h.toStone.merge e.symm f.symm
  exact h.min K _ _ _ _ p l

private lemma Stone.card (h : Stone G v w z b) : (nb G z).card = 2 := by
  obtain ⟨A,B,p,_,a⟩ := h.exist
  have l : ¬ Tip G z := fun t => a (t.anti p.left)
  rw [tip_count] at l
  have := two_count.mp h.zt
  omega

private lemma Fort.four (h : Fort G v w z b) : (nb G z ∪ nb G b).card = 4 := by
  have d : Disjoint (nb G z) (nb G b) :=
    disjoint_left.mpr fun _ a c => h.apart (mem_nb.mp a) (mem_nb.mp c)
  rw [card_union_of_disjoint d,h.toStone.card,h.toStone.flip.card]

private lemma Loss.fort (h : Loss G v w) (e : G.Adj z x) (f : G.Adj z y) (xy : x ≠ y)
    (tx : Plain G v w x) (ty : Plain G v w y) :
    ∃ (H : SimpleGraph (Fin n)) (i j r s : Fin n), Fort H i j r s ∧ weight H < weight G := by
  obtain ⟨J,b,q,o,t⟩ := h.twinned e f xy tx ty
  have wall := q.wall h o t
  have st := wall.stone (h.sound wall.peel wall.cap q.lt)
  obtain ⟨K,i,j,r,s,k,l⟩ := st.fort
  exact ⟨K,i,j,r,s,k,l.trans_lt q.lt⟩

/-! ## Degree bounds at the marks and at ordinary terminals -/

private lemma Sealed.permute (r : Sealed G v w z) : Sealed G z w v :=
  fun A B p t av bv => r A B p ⟨av,bv,t.2.2⟩ t.1 t.2.1

private lemma Stone.markCard (h : Stone G v w z b) : (nb G v).card = 2 := by
  obtain ⟨A,B,p,az,bz,aw,bw⟩ := h.sound.full _ _ h.zt h.wt
  have l : ¬ Tip G v := fun t => h.zs.permute A B p ⟨az,bz,aw,bw⟩ (t.anti p.left) (t.anti p.right)
  rw [tip_count] at l
  have := two_count.mp h.vt
  omega

private lemma Sealed.replaceMark (h : Sealed G v w z) (e : G.Adj v x) (tv : Two G v)
    (vw : v ≠ w) (wx : w ≠ x) (vz : v ≠ z) (zx : z ≠ x) :
    Sealed (cut G v x) x w z := by
  let H := cut G v x
  have tv' : Tip H v := tv.lost cut_le e.symm (fun g => cut_no g.symm)
  have r : Sealed (H ⊔ edge v x) v w z := (cut_eq e).symm ▸ h
  have no (A B : SimpleGraph (Fin n)) (p : Paint H A B) (t : Together A B x w)
      (az : Tip A z) (bz : Tip B z) (av : Free A v) : False :=
    r _ _ (p.grow cut_no av.tip t.1 (av.unreach e.ne))
      ⟨av.after,tv'.anti p.right,t.2.2.1.after vw.symm wx,t.2.2.2⟩ (az.after vz.symm zx) bz
  intro A B p t az bz
  rcases p.free_side tv' with f|f
  · exact no _ _ p t az bz f
  exact no _ _ p.swap t.flip bz az f

private lemma Fort.markFull (h : Fort G v w z b) (e : G.Adj v x) (wx : w ≠ x) :
    (nb G x).card = 4 := by
  have zx : z ≠ x := fun r => h.noTouch (r.symm ▸ e)
  have bx : b ≠ x := fun r => h.toStone.flip.noTouch (r.symm ▸ e)
  have drop := nb_drop (H := cut G v x) cut_le e.symm (fun g => cut_no g.symm)
  by_contra ne
  have cap := h.sound.cap x
  have tx : Two (cut G v x) x := two_count.mpr (by omega)
  apply h.min _ x w z b _ (weight_drop cut_le e cut_no)
  exact ⟨h.sound.sub cut_le,wx.symm,h.zb,zx.symm,bx.symm,h.wz,h.wb,tx,h.wt.anti cut_le,
    h.zt.anti cut_le,h.bt.anti cut_le,h.zs.replaceMark e h.vt h.vw wx h.vz zx,
    h.bs.replaceMark e h.vt h.vw wx h.vb bx⟩

private def Remote (G : SimpleGraph (Fin n)) (v w z b x : Fin n) : Prop :=
  Two G x ∧ Away x v w z b

private lemma Fort.outside (h : Fort G v w z b) (e : G.Adj x y) (l : Remote G v w z b x) :
    Away y v w z b := by
  have t := two_count.mp l.1
  refine ⟨?_,?_,?_,?_⟩
  · intro eq
    have := h.markFull (eq ▸ e.symm) l.2.2.1.symm
    omega
  · intro eq
    have := h.dual.markFull (eq ▸ e.symm) l.2.1.symm
    omega
  · intro eq
    have := h.full (eq ▸ e.symm)
    omega
  intro eq
  have := h.flip.full (eq ▸ e.symm)
  omega

private lemma Fort.past (h : Fort G v w z b) (e : G.Adj x y)
    (az : Sealed (cut G x y) v w z) (ab : Sealed (cut G x y) v w b) : False := by
  apply h.min _ v w z b _ (weight_drop cut_le e cut_no)
  exact ⟨h.sound.sub cut_le,h.vw,h.zb,h.vz,h.vb,h.wz,h.wb,h.vt.anti cut_le,h.wt.anti cut_le,
    h.zt.anti cut_le,h.bt.anti cut_le,az,ab⟩

private lemma Sealed.down_one (r : Sealed (H ⊔ edge x y) v w z) (p : Paint H A B)
    (vx : v ≠ x) (vy : v ≠ y) (wx : w ≠ x) (wy : w ≠ y)
    (zx : z ≠ x) (zy : z ≠ y) (t : Together A B v w) (aw : Tip A z) (bw : Tip B z)
    (tx : Tip A x) (ty : Tip A y) (no : ¬ A.Reachable x y) : False :=
  r.cover (p.red.add tx ty no) p.blue
    (sup_le (p.le.trans (sup_le_sup le_sup_left le_rfl)) (le_sup_right.trans le_sup_left))
    (t.after vx vy wx wy) (aw.after zx zy) bw

private lemma Sealed.down_leaf (r : Sealed (H ⊔ edge x y) v w z) (vx : v ≠ x) (vy : v ≠ y) (wx : w ≠ x) (wy : w ≠ y)
    (zx : z ≠ x) (zy : z ≠ y)
    (fx : Free H x) (cy : (nb H y).card ≤ 3) (xy : x ≠ y) : Sealed H v w z := by
  intro A B p t aw bw
  by_cases ty : Tip A y
  · exact r.down_one p vx vy wx wy zx zy t aw bw (fx.anti p.left).tip ty ((fx.anti p.left).unreach xy)
  have tb : Tip B y := by
    rw [tip_count] at ty ⊢
    have := p.sum_eq y
    omega
  exact r.down_one p.swap vx vy wx wy zx zy t.flip bw aw (fx.anti p.right).tip tb ((fx.anti p.right).unreach xy)

private lemma Sealed.down_tip (r : Sealed (H ⊔ edge x y) v w z) (vx : v ≠ x) (vy : v ≠ y) (wx : w ≠ x) (wy : w ≠ y)
    (zx : z ≠ x) (zy : z ≠ y)
    (tx : Tip H x) (ty : Two H y) (xy : x ≠ y) : Sealed H v w z := by
  intro A B p t aw bw
  by_cases ta : Tip A y
  · by_cases tb : Tip B y
    · by_cases ar : A.Reachable x y
      · exact r.down_one p.swap vx vy wx wy zx zy t.flip bw aw (tx.anti p.right) tb
          (fun br => p.no_other tx xy ar.symm br.symm)
      exact r.down_one p vx vy wx wy zx zy t aw bw (tx.anti p.left) ta ar
    exact r.down_one p vx vy wx wy zx zy t aw bw (tx.anti p.left) ta
      (fun ar => (p.swap.free_two ty tb).unreach xy.symm ar.symm)
  have f := p.free_two ty ta
  exact r.down_one p.swap vx vy wx wy zx zy t.flip bw aw (tx.anti p.right) f.tip (fun br => f.unreach xy.symm br.symm)

private lemma Fort.remoteFull (h : Fort G v w z b) (e : G.Adj x y) (l : Remote G v w z b x) :
    (nb G y).card = 4 := by
  obtain ⟨vy,wy,zy,by'⟩ := h.outside e l
  obtain ⟨tx,vx,wx,zx,bx⟩ := l
  have q : Tip (cut G x y) x := tx.lost cut_le e.symm (fun d => cut_no d.symm)
  have drop := nb_drop (H := cut G x y) cut_le e.symm (fun g => cut_no g.symm)
  have cap := h.sound.cap y
  by_contra bad
  have ty : Two (cut G x y) y := two_count.mpr (by omega)
  have az : Sealed (cut G x y ⊔ edge x y) v w z := (cut_eq e).symm ▸ h.zs
  have ab : Sealed (cut G x y ⊔ edge x y) v w b := (cut_eq e).symm ▸ h.bs
  exact h.past e (az.down_tip vx.symm vy.symm wx.symm wy.symm zx.symm zy.symm q ty e.ne)
    (ab.down_tip vx.symm vy.symm wx.symm wy.symm bx.symm by'.symm q ty e.ne)

private lemma Fort.remoteTip (h : Fort G v w z b) (e : G.Adj x y) (l : Remote G v w z b x) :
    ¬ Tip G x := by
  obtain ⟨vy,wy,zy,by'⟩ := h.outside e l
  obtain ⟨_,vx,wx,zx,bx⟩ := l
  intro t
  have f : Free (cut G x y) x := fun i g => cut_no ((t (cut_le g) e) ▸ g)
  have drop := nb_drop (H := cut G x y) cut_le e.symm (fun g => cut_no g.symm)
  have cap := h.sound.cap y
  have c : (nb (cut G x y) y).card ≤ 3 := by omega
  have az : Sealed (cut G x y ⊔ edge x y) v w z := (cut_eq e).symm ▸ h.zs
  have ab : Sealed (cut G x y ⊔ edge x y) v w b := (cut_eq e).symm ▸ h.bs
  exact h.past e (az.down_leaf vx.symm vy.symm wx.symm wy.symm zx.symm zy.symm f c e.ne)
    (ab.down_leaf vx.symm vy.symm wx.symm wy.symm bx.symm by'.symm f c e.ne)

private lemma Fort.noLeaf (h : Fort G v w z b) (e : G.Adj x y) : ¬ Tip G x := by
  intro l
  have t := tip_count.mp l
  have d (i : Fin n) (r : (nb G i).card = 2) : x ≠ i := by
    rintro rfl
    omega
  exact h.remoteTip e ⟨two_count.mpr (by omega),d _ h.markCard,d _ h.toStone.dual.markCard,
    d _ h.card,d _ h.toStone.flip.card⟩ l

private lemma Fort.allFull (h : Fort G v w z b) (e : G.Adj x y) (t : Two G x)
    (vy : v ≠ y) (wy : w ≠ y) : (nb G y).card = 4 := by
  by_cases vx : x = v
  · exact h.markFull (vx ▸ e) wy
  by_cases wx : x = w
  · exact h.dual.markFull (wx ▸ e) vy
  by_cases zx : x = z
  · exact h.full (zx ▸ e)
  by_cases bx : x = b
  · exact h.flip.full (bx ▸ e)
  exact h.remoteFull e ⟨t,vx,wx,zx,bx⟩

/-! ## Nonadjacent marks have no common neighbor -/

private lemma Panel.blockMarks (s : Panel G H z b x y) (r : Sealed G x y v)
    (o : Away v z b x y) : Sealed H z b v := by
  intro A B p q av bv
  obtain ⟨az,bz,ab,bb⟩ := q
  obtain ⟨vz,vb,vx,vy⟩ := o
  have t := s.corners
  have l := (t.anti p.left).parallel p.red az ab
  have u := (t.flip.anti p.right).parallel p.blue bz bb
  refine r.cover l u ?_ ⟨(((t.fx.anti p.left).after_rev t.vx).after t.wx.symm t.xy),
    (((t.fx.anti p.right).away t.xy t.vx.symm).after_rev t.wx),
    (((t.fy.anti p.left).away t.xy.symm t.vy.symm).after_rev t.wy),
    (((t.fy.anti p.right).after_rev t.vy).after t.wy.symm t.xy.symm)⟩
    ((av.after vz vx).after vb vy) ((bv.after vz vy).after vb vx)
  rw [← s.eq]
  intro i j ij
  simp only [square,sup_adj,p.edges] at ij ⊢
  tauto

private lemma Splice.blockOne (s : Splice G H z x y b) (r : Sealed G x y v)
    (o : Away v z b x y) (p : Paint (H ⊔ edge x b) A B) (q : Together A B x z)
    (av : Tip A v) (bv : Tip B v) (e : A.Adj x b) : False := by
  obtain ⟨ax,bx,az,bz⟩ := q
  obtain ⟨vz,vb,vx,vy⟩ := o
  have j := p.trim s.no e
  have fx : Free (cut A x b) x := fun _ h => cut_no ((ax (cut_le h) e) ▸ h)
  have fy := s.fy.anti j.left
  have left := j.red.add fy.tip ((p.red.two b).after_cut e) (fy.unreach s.yb)
  have l := left.leaf (fx.away s.xb s.xy) ((az.anti cut_le).after s.zy s.zb) s.zx
  have u := j.blue.leaf (s.fy.anti j.right) bz s.zy
  have y1 : Tip (cut A x b ⊔ edge y b) y := fy.after
  refine r.cover l u ?_ ⟨((fx.away s.xb s.xy).after_rev s.zx),
    (bx.after s.zx.symm s.xy),(y1.after s.zy.symm s.xy.symm),((s.fy.anti j.right).after_rev s.zy)⟩
    (((av.anti cut_le).after vy vb).after vz vx) (bv.after vz vy)
  rw [← s.eq]
  intro i k ij
  simp only [sup_adj,j.edges] at ij ⊢
  tauto

private lemma Splice.blockMarks (s : Splice G H z x y b) (r : Sealed G x y v)
    (o : Away v z b x y) : Sealed (H ⊔ edge x b) x z v := by
  intro A B p q av bv
  rcases (p.edges _ _).mp (put_adj _ s.xb) with e|e
  · exact s.blockOne r o p q av bv e
  exact s.blockOne r o p.swap q.flip bv av e

private lemma Fort.other (h : Fort G v w z b) (e : G.Adj y x) :
    ∃ a, G.Adj x a ∧ a ≠ y := by
  by_contra! eq
  exact h.noLeaf e.symm fun _ _ p q => (eq _ p).trans (eq _ q).symm

private lemma Fort.noOverlap (h : Fort G x y v w) (r : ¬ G.Adj x y)
    (e : G.Adj z x) (f : G.Adj z y) : False := by
  obtain ⟨b,yb,bz⟩ := h.other f
  have vz : v ≠ z := fun p => h.noTouch (p.symm ▸ e.symm)
  have wz : w ≠ z := fun p => h.toStone.flip.noTouch (p.symm ▸ e.symm)
  have vb : v ≠ b := fun p => h.toStone.dual.noTouch (p.symm ▸ yb)
  have wb : w ≠ b := fun p => h.toStone.dual.flip.noTouch (p.symm ▸ yb)
  have o : Away v z b x y := ⟨vz,vb,h.vz.symm,h.wz.symm⟩
  have u : Away w z b x y := ⟨wz,wb,h.vb.symm,h.wb.symm⟩
  by_cases g : G.Adj x b
  · obtain ⟨H,s⟩ := h.reduce.panelOut e f h.vw h.vt h.wt g yb bz
    apply h.min _ z b v w _ s.lt
    exact ⟨h.sound.sub s.sub,bz.symm,h.zb,vz.symm,wz.symm,vb.symm,wb.symm,s.tz,s.tb,
      h.zt.anti s.sub,h.bt.anti s.sub,s.blockMarks h.zs o,s.blockMarks h.bs u⟩
  have xb : x ≠ b := fun p => r (p.symm ▸ yb.symm)
  obtain ⟨H,s⟩ := h.reduce.reshape e f h.vw h.vt h.wt yb bz g xb
  apply h.min _ x z v w _ s.lt
  exact ⟨h.sound.smaller s.peel s.cap s.lt.le,e.ne.symm,h.zb,h.vz,h.vb,vz.symm,wz.symm,
    s.x2,s.z2,s.keep (h.zt.anti s.sub) h.vz.symm vb,s.keep (h.bt.anti s.sub) h.vb.symm wb,
    s.blockMarks h.zs o,s.blockMarks h.bs u⟩

/-! ## Preserving the constraints away from a compressed path -/

private lemma Sealed.cross_out (r : Sealed (H ⊔ edge z x ⊔ edge z y) u v w) (p : Paint H A B)
    (t : Together A B u v) (l : Clear u z x y) (m : Clear v z x y)
    (wz : w ≠ z) (wx : w ≠ x) (wy : w ≠ y) (aw : Tip A w) (bw : Tip B w)
    (ta : Tip A z) (tb : Tip B z) (tx : Tip H x) (ty : Tip H y)
    (na : ¬ A.Reachable z x) (nb : ¬ B.Reachable z y) : False :=
  r.cover (p.red.add ta (tx.anti p.left) na) (p.blue.add tb (ty.anti p.right) nb)
    (sup_le (sup_le (p.le.trans (sup_le_sup le_sup_left le_sup_left))
      (le_sup_right.trans le_sup_left)) (le_sup_right.trans le_sup_right))
    ((t.after l.1 l.2.1 m.1 m.2.1).flip.after l.1 l.2.2 m.1 m.2.2).flip
    (aw.after wz wx) (bw.after wz wy)

private lemma Sealed.fan_out (r : Sealed (H ⊔ edge z x ⊔ edge z y) u v w) (p : Paint H A B)
    (t : Together A B u v) (l : Clear u z x y) (m : Clear v z x y)
    (wz : w ≠ z) (wx : w ≠ x) (wy : w ≠ y) (aw : Tip A w) (bw : Tip B w)
    (zx : z ≠ x) (zy : z ≠ y) (tx : Tip H x) (ty : Tip H y)
    (free : Free A z) (na : ¬ A.Reachable x y) : False :=
  r.cover (p.red.fan free (tx.anti p.left) (ty.anti p.left) zx zy na) p.blue
    (sup_le (sup_le (p.le.trans (sup_le_sup (le_sup_left.trans le_sup_left) le_rfl))
      ((le_sup_right.trans le_sup_left).trans le_sup_left)) (le_sup_right.trans le_sup_left))
    ((t.after l.1 l.2.1 m.1 m.2.1).after l.1 l.2.2 m.1 m.2.2)
    ((aw.after wz wx).after wz wy) bw

private lemma Sealed.outside (r : Sealed (H ⊔ edge z x ⊔ edge z y) u v w) (p : Paint H A B)
    (t : Together A B u v) (l : Clear u z x y) (m : Clear v z x y)
    (wz : w ≠ z) (wx : w ≠ x) (wy : w ≠ y) (aw : Tip A w) (bw : Tip B w)
    (zx : z ≠ x) (zy : z ≠ y) (tz : Two H z) (tx : Tip H x) (ty : Tip H y)
    (na : ¬ A.Reachable x y) (nb : ¬ B.Reachable x y) : False := by
  by_cases ta : Tip A z
  · by_cases tb : Tip B z
    · by_cases ax : A.Reachable z x
      · exact r.cross_out p.swap t.flip l m wz wx wy bw aw tb ta tx ty
          (p.no_other tx zx.symm ax) (fun ay => na (ax.symm.trans ay))
      by_cases by' : B.Reachable z y
      · exact r.cross_out p.swap t.flip l m wz wx wy bw aw tb ta tx ty
          (fun bx => nb (bx.symm.trans by')) (p.swap.no_other ty zy.symm by')
      exact r.cross_out p t l m wz wx wy aw bw ta tb tx ty ax by'
    exact r.fan_out p t l m wz wx wy aw bw zx zy tx ty (p.swap.free_two tz tb) na
  exact r.fan_out p.swap t.flip l m wz wx wy bw aw zx zy tx ty (p.free_two tz ta) nb

private lemma Sealed.switch_out (r : Sealed (H ⊔ edge y b ⊔ edge z x ⊔ edge z y) u v w)
    (l : Clear u z x y) (m : Clear v z x y) (ub : u ≠ b) (vb : v ≠ b)
    (wz : w ≠ z) (wx : w ≠ x) (wy : w ≠ y) (wb : w ≠ b)
    (zx : z ≠ x) (zy : z ≠ y) (xy : x ≠ y) (yb : y ≠ b) (xb : x ≠ b)
    (tz : Two (H ⊔ edge y b) z) (tx : Tip (H ⊔ edge y b) x)
    (ty : Tip (H ⊔ edge y b) y) (no : ¬ H.Adj x b) (fy : Free H y) : Sealed (H ⊔ edge x b) u v w := by
  have aux (A B : SimpleGraph (Fin n)) (p : Paint (H ⊔ edge x b) A B)
      (t : Together A B u v) (aw : Tip A w) (bw : Tip B w) (e : A.Adj x b) : False := by
    have q := p.trim no e
    have f := fy.anti q.left
    have j := q.grow (fy _) f.tip ((p.red.two b).after_cut e) (f.unreach yb)
    have nr := still_separate f xy (remove_adj p.red.ac e)
    have ns : ¬ B.Reachable x y := fun a => (fy.anti q.right).unreach xy.symm a.symm
    have u' := (t.remove (cut_le (u := x) (v := b))).after l.2.2 ub m.2.2 vb
    exact r.outside j u' l m wz wx wy ((aw.anti cut_le).after wy wb) bw zx zy tz tx ty nr ns
  intro A B p t aw bw
  rcases (p.edges x b).mp (put_adj _ xb) with e|e
  · exact aux A B p t aw bw e
  · exact aux B A p.swap t.flip bw aw e

/-! ## Two ordinary terminals meeting at one vertex are twins -/

private lemma Splice.remain (s : Splice G H z x y b) (r : Sealed G v w u)
    (v' : Away v z b x y) (w' : Away w z b x y) (u' : Away u z b x y) :
    Sealed (H ⊔ edge x b) v w u := by
  rw [← s.eq] at r
  exact r.switch_out ⟨v'.1,v'.2.2⟩ ⟨w'.1,w'.2.2⟩ v'.2.1 w'.2.1
    u'.1 u'.2.2.1 u'.2.2.2 u'.2.1 s.zx s.zy s.xy s.yb s.xb s.tz s.tx s.ty s.no s.fy

private lemma Fort.remoteTwins (d : Fort G v w a u) (e : G.Adj z x) (f : G.Adj z y) (xy : x ≠ y)
    (tx : Remote G v w a u x) (ty : Remote G v w a u y) :
    ∃ H b, Panel G H z b x y ∧ Away v z b x y ∧ Away w z b x y ∧ Away a z b x y ∧
      Away u z b x y := by
  obtain ⟨b,yb,bz⟩ := d.other f
  obtain ⟨zv,zw,za,zu⟩ := d.outside e.symm tx
  obtain ⟨bv,bw,ba,bu⟩ := d.outside yb ty
  have o : Away v z b x y := ⟨zv.symm,bv.symm,tx.2.1.symm,ty.2.1.symm⟩
  have j : Away w z b x y := ⟨zw.symm,bw.symm,tx.2.2.1.symm,ty.2.2.1.symm⟩
  have l : Away a z b x y := ⟨za.symm,ba.symm,tx.2.2.2.1.symm,ty.2.2.2.1.symm⟩
  have m : Away u z b x y := ⟨zu.symm,bu.symm,tx.2.2.2.2.symm,ty.2.2.2.2.symm⟩
  by_cases g : G.Adj x b
  · obtain ⟨H,k⟩ := d.reduce.panelOut e f xy tx.1 ty.1 g yb bz
    exact ⟨H,b,k,o,j,l,m⟩
  have xb : x ≠ b := by
    rintro rfl
    have := d.remoteFull yb ty
    have := two_count.mp tx.1
    omega
  obtain ⟨H,s⟩ := d.reduce.reshape e f xy tx.1 ty.1 yb bz g xb
  exfalso
  apply d.min _ v w a u _ s.lt
  exact ⟨d.sound.smaller s.peel s.cap s.lt.le,d.vw,d.zb,d.vz,d.vb,d.wz,d.wb,
    s.keep (d.vt.anti s.sub) o.2.2.1 o.2.1,s.keep (d.wt.anti s.sub) j.2.2.1 j.2.1,
    s.keep (d.zt.anti s.sub) l.2.2.1 l.2.1,s.keep (d.bt.anti s.sub) m.2.2.1 m.2.1,
    s.remain d.zs o j l,s.remain d.bs o j m⟩

private lemma Fort.pivot (d : Fort G v w a b) :
    ∃ z x y, G.Adj z x ∧ G.Adj z y ∧ x ≠ y ∧ Two G x ∧ Two G y ∧ (nb G z).card = 4 := by
  classical
  let s := univ.filter fun u => ¬ Two G u
  have mem (v) : v ∈ s ↔ ¬ Two G v := by simp [s]
  have ne : s.Nonempty := by
    obtain ⟨x,hx,xw⟩ : ∃ x, G.Adj v x ∧ x ≠ w := by
      by_contra! h
      have t : Tip G v := fun _ _ a b => (h _ a).trans (h _ b).symm
      have := tip_count.mp t
      have := d.markCard
      omega
    have c := d.markFull hx xw.symm
    exact ⟨x,(mem _).mpr (fun t => by have := two_count.mp t; omega)⟩
  obtain ⟨z,hz,hc⟩ := d.sound.peel s ne
  have big := (mem z).mp hz
  have vz : v ≠ z := fun l => big (l ▸ d.vt)
  have wz : w ≠ z := fun l => big (l ▸ d.wt)
  rw [two_count] at big
  have hsum := card_sdiff_add_card_inter (nb G z) s
  rw [inter_comm] at hc
  have arm (i) (hi : i ∈ nb G z \ s) : G.Adj z i ∧ Two G i :=
    ⟨mem_nb.mp (mem_sdiff.mp hi).1,not_not.mp (fun t => (mem_sdiff.mp hi).2 ((mem i).mpr t))⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (nb G z \ s).card by omega)
  have eq : (nb G z).card = 4 := by
    obtain ⟨e,t⟩ := arm _ hx
    exact d.allFull e.symm t vz wz
  obtain ⟨y,hy,r,hr,yr⟩ := one_lt_card.mp (show 1 < (nb G z \ s).card by omega)
  exact ⟨z,y,r,(arm _ hy).1,(arm _ hr).1,yr,(arm _ hy).2,(arm _ hr).2,eq⟩

/-! ## A conditional switch forces a path after deleting an edge -/

private lemma Sealed.mustLink (r : Sealed H u w v)
    (l : Clear u z v x) (m : Clear w z v x) (v2 : Two H v) (x2 : Two H x)
    (p : Paint H A B) (t : Together A B u w) (a : ¬ Tip A v) (e : H.Adj v z) (f : B.Adj x z) :
    (cut A v z).Reachable x z := by
  have fv := p.free_two v2 a
  have av := ((p.edges _ _).mp e).resolve_right (fv _)
  have vx : v ≠ x := fun eq => fv _ (eq.symm ▸ f)
  have ta := (p.red.two z).after_cut av
  have tb := (p.blue.two z).after_cut f
  have tx : Tip A x := x2.lost p.left (p.right f).symm (fun h => p.sep h f.symm)
  have fb := fv.anti (cut_le (u := x) (v := z))
  by_contra bad
  have ha := (p.red.anti cut_le).add (tx.anti cut_le) ta bad
  have hb := (p.blue.anti cut_le).add fb.tip tb (fb.unreach e.ne)
  have tv := (p.red.two v).lost (H := cut A v z) cut_le av.symm (fun h => cut_no h.symm)
  have q := ((t.remove (cut_le (u := v) (v := z))).flip.remove (cut_le (u := x) (v := z))).flip
  have j := (q.after l.2.2 l.1 m.2.2 m.1).flip.after l.2.1 l.1 m.2.1 m.1
  apply r.cover ha hb _ j.flip (tv.after vx e.ne) fb.after
  apply p.le.trans
  exact sup_le (cut_recover.trans (sup_le (le_sup_left.trans le_sup_left)
    (le_sup_right.trans le_sup_right))) (cut_recover.trans
      (sup_le (le_sup_left.trans le_sup_right) (le_sup_right.trans le_sup_left)))

private lemma Sealed.noTwinAux (r : Sealed H u w v)
    (l : Clear u z v x) (m : Clear w z v x) (v2 : Two H v) (x2 : Two H x)
    (p : Paint H A B) (t : Together A B u w) (a : ¬ Tip A v) (e : H.Adj v z) (e' : H.Adj v b)
    (f : B.Adj x z) (g : H.Adj x b) (zb : z ≠ b) (vx : v ≠ x) : False := by
  have fv := p.free_two v2 a
  have av := ((p.edges _ _).mp e').resolve_right (fv _)
  have ax : A.Adj x b := ((p.edges _ _).mp g).resolve_right fun h =>
    r.noMeet v2 x2 p t l m a (fun t => zb (t f h)) e (p.right f)
  have tv := (p.red.two v).lost (H := cut A v z) cut_le
    (((p.edges _ _).mp e).resolve_right (fv _)).symm (fun h => cut_no h.symm)
  have tx : Tip A x := x2.lost p.left (p.right f).symm (fun h => p.sep h f.symm)
  have k : (cut A v z).Adj v b := cut_yes av (.inr zb.symm) (.inl e.ne)
  have path := r.mustLink l m v2 x2 p t a e f
  have bad := reach_closed path (fun i => i = x ∨ i = b ∨ i = v) (.inl rfl) (by
    intro i j hj ij
    rcases hj with h|h|h <;> subst i
    · exact .inr (.inl (tx (cut_le ij) ax))
    · rcases (p.red.two b av.symm ax.symm (cut_le ij)).resolve_left vx with h|h
      · exact .inr (.inr h.symm)
      · exact .inl h.symm
    · exact .inr (.inl (tv ij k)))
  exact bad.elim f.ne.symm (fun h => h.elim zb e.ne.symm)

private lemma Sealed.noTwin (r : Sealed H u w v)
    (l : Clear u z v x) (m : Clear w z v x) (v2 : Two H v) (x2 : Two H x) (ub : u ≠ b) (wb : w ≠ b)
    (h : Jointly H u w)
    (e : H.Adj v z) (e' : H.Adj v b) (f : H.Adj x z) (g : H.Adj x b)
    (zb : z ≠ b) (vx : v ≠ x) : False := by
  have aux (A B : SimpleGraph (Fin n)) (p : Paint H A B) (t : Together A B u w) (a : ¬ Tip A v) : False := by
    have fv := p.free_two v2 a
    have av := ((p.edges _ _).mp e).resolve_right (fv _)
    have av' := ((p.edges _ _).mp e').resolve_right (fv _)
    have ax := ((p.edges _ _).mp f).resolve_right fun k =>
      r.noTwinAux l m v2 x2 p t a e e' k g zb vx
    have ax' := ((p.edges _ _).mp g).resolve_right fun k =>
      r.noTwinAux ⟨ub,l.2⟩ ⟨wb,m.2⟩ v2 x2 p t a e' e k f zb.symm vx
    apply remove_adj p.red.ac av
    have k : (cut A v z).Adj v b := cut_yes av' (.inr zb.symm) (.inl e.ne)
    have l : (cut A v z).Adj b x := cut_yes ax'.symm (.inl e'.ne.symm) (.inl zb.symm)
    have m : (cut A v z).Adj x z := cut_yes ax (.inl vx.symm) (.inl f.ne)
    exact k.reachable.trans (l.reachable.trans m.reachable)
  obtain ⟨A,B,p,au,bu,aw,bw⟩ := h
  have t : Together A B u w := ⟨au,bu,aw,bw⟩
  by_cases d : Tip A v
  · exact aux B A p.swap t.flip (r _ _ p t d)
  exact aux A B p t d

/-! ## No distinguished terminal has a degree-two twin -/

private lemma Stone.forcedTwin (d : Stone G v w z b) (e : G.Adj z a) (f : G.Adj z u)
    (r : G.Adj x a) (s : G.Adj x u) (au : a ≠ u) (zx : z ≠ x) (tx : Two G x)
    (vx : v ≠ x) (wx : w ≠ x) : False := by
  have va : v ≠ a := fun p => d.noTouch (p.symm ▸ e.symm)
  have vu : v ≠ u := fun p => d.noTouch (p.symm ▸ f.symm)
  have wa : w ≠ a := fun p => d.dual.noTouch (p.symm ▸ e.symm)
  have wu : w ≠ u := fun p => d.dual.noTouch (p.symm ▸ f.symm)
  exact d.zs.noTwin ⟨va,d.vz,vx⟩ ⟨wa,d.wz,wx⟩ d.zt tx vu wu
    (d.sound.full _ _ d.vt d.wt) e f r s au zx

private lemma Fort.markNext (d : Fort G v w z b) (r : G.Adj x a)
    (vx : v ≠ x) (tx : Two G x) : w ≠ a := by
  rintro rfl
  have := d.dual.markFull r.symm vx
  have := two_count.mp tx
  omega

private lemma Fort.markTwinExcept (d : Fort G v w z b) (e : G.Adj v a) (f : G.Adj v u)
    (r : G.Adj x a) (s : G.Adj x u) (au : a ≠ u) (vx : v ≠ x) (tx : Two G x)
    (zx : z ≠ x) (wx : w ≠ x) : False := by
  have za : z ≠ a := fun p => d.noTouch (p.symm ▸ e)
  have zu : z ≠ u := fun p => d.noTouch (p.symm ▸ f)
  have wa := d.markNext r vx tx
  have wu := d.markNext s vx tx
  exact d.zs.permute.noTwin ⟨za,d.vz.symm,zx⟩ ⟨wa,d.vw.symm,wx⟩ d.vt tx zu wu
    (d.sound.full _ _ d.zt d.wt) e f r s au vx

private lemma Fort.markTwin (d : Fort G v w z b) (e : G.Adj v a) (f : G.Adj v u)
    (r : G.Adj x a) (s : G.Adj x u) (au : a ≠ u) (vx : v ≠ x) (tx : Two G x) : False := by
  by_cases wx : w = x
  · subst x
    have no : ¬ G.Adj v w := by
      intro g
      rcases d.vt g e f with h|h|h
      · exact r.ne h
      · exact s.ne h
      exact au h
    exact d.noOverlap no e.symm r.symm
  by_cases zx : z = x
  · subst x
    exact d.flip.markTwinExcept e f r s au vx tx d.zb.symm wx
  exact d.markTwinExcept e f r s au vx tx zx wx

private lemma Fort.forcedTwin (d : Fort G v w z b) (e : G.Adj z a) (f : G.Adj z u)
    (r : G.Adj x a) (s : G.Adj x u) (au : a ≠ u) (zx : z ≠ x) (tx : Two G x) : False := by
  by_cases vx : v = x
  · subst x
    exact d.markTwin r s e f au d.vz d.zt
  by_cases wx : w = x
  · subst x
    exact d.dual.markTwin r s e f au d.wz d.zt
  exact d.toStone.forcedTwin e f r s au zx tx vx wx

/-! ## Extending across an ordinary twin square with both marks split -/

private lemma Sealed.corners_branch (r : Sealed (square H v w x y) a b z) (t : Corners H v w x y)
    (l : Away a v w x y) (m : Away b v w x y)
    (o : Away z v w x y) (p : Paint H A B) (d : Together A B a b) (az : Tip A z) (bz : Tip B z)
    (f : Free A v) (b : Tip B w) (w2 : Two H w) : False := by
  obtain ⟨zv,zw,zx,zy⟩ := o
  by_cases c : Tip A w
  · apply r.cover ((t.anti p.left).three p.red f c) (p.blue.leaf (t.fy.anti p.right) b t.wy)
      _ ((((d.after l.2.1 l.2.2.1 m.2.1 m.2.2.1).after l.1 l.2.2.1 m.1 m.2.2.1).after
        l.1 l.2.2.2 m.1 m.2.2.2).flip.after l.2.1 l.2.2.2 m.2.1 m.2.2.2).flip
      (((az.after zw zx).after zv zx).after zv zy) (bz.after zw zy)
    intro u v e
    simp only [square,sup_adj,p.edges] at e ⊢
    tauto
  · apply r.cover ((t.anti p.left).fork p.red f) ((t.swap.anti p.right).fork p.blue
      (p.free_two w2 c)) _
      ((((d.after l.1 l.2.2.1 m.1 m.2.2.1).after l.1 l.2.2.2 m.1 m.2.2.2).flip.after
        l.2.1 l.2.2.1 m.2.1 m.2.2.1).after l.2.1 l.2.2.2 m.2.1 m.2.2.2).flip
      ((az.after zv zx).after zv zy) ((bz.after zw zx).after zw zy)
    intro u v e
    simp only [square,sup_adj,p.edges] at e ⊢
    tauto

private lemma Sealed.corners_good (r : Sealed (square H v w x y) a b z) (t : Corners H v w x y)
    (l : Away a v w x y) (m : Away b v w x y)
    (o : Away z v w x y) (p : Paint H A B) (d : Together A B a b) (az : Tip A z) (bz : Tip B z)
    (v2 : Two H v) (w2 : Two H w) (a : Tip A v) (b : Tip B w) : False := by
  by_cases e : Tip B v
  · by_cases c : Tip A w
    · obtain ⟨zv,zw,zx,zy⟩ := o
      apply r.cover ((t.anti p.left).parallel p.red a c)
        ((t.flip.anti p.right).parallel p.blue e b)
        _
        ((((d.after l.1 l.2.2.1 m.1 m.2.2.1).after l.2.1 l.2.2.2 m.2.1 m.2.2.2).flip.after
          l.1 l.2.2.2 m.1 m.2.2.2).after l.2.1 l.2.2.1 m.2.1 m.2.2.1).flip
        ((az.after zv zx).after zw zy) ((bz.after zv zy).after zw zx)
      intro u v e
      simp only [square,sup_adj,p.edges] at e ⊢
      tauto
    · rw [square_comm] at r
      exact r.corners_branch t.swap l.swap m.swap o.swap p.swap d.flip bz az (p.free_two w2 c) a v2
  · exact r.corners_branch t l m o p d az bz (p.swap.free_two v2 e) b w2

private lemma Sealed.corners_blocked (r : Sealed (square H v w x y) a b z) (t : Corners H v w x y)
    (l : Away a v w x y) (m : Away b v w x y)
    (o : Away z v w x y) (v2 : Two H v) (w2 : Two H w) (p : Paint H A B)
    (d : Together A B a b) (az : Tip A z) (bz : Tip B z) : (¬ Tip A v ∧ ¬ Tip A w) ∨ (¬ Tip B v ∧ ¬ Tip B w) := by
  by_cases a : Tip A v
  · have bw : ¬ Tip B w := r.corners_good t l m o p d az bz v2 w2 a
    have aw := (p.swap.free_two w2 bw).tip
    exact Or.inr ⟨fun bv => r.corners_good t l m o p.swap d.flip bz az v2 w2 bv aw,bw⟩
  · have bv := (p.free_two v2 a).tip
    exact Or.inl ⟨a,fun aw => r.corners_good t l m o p.swap d.flip bz az v2 w2 bv aw⟩

private lemma Sealed.corners_near (r : Sealed (square H v w x y) a b z) (t : Corners H v w x y)
    (l : Away a v w x y) (m : Away b v w x y)
    (o : Away z v w x y) (v2 : Two H v) (w2 : Two H w) (e : H.Adj v u)
    (u2 : Two H u) (zu : z ≠ u) (au : a ≠ u) (bu' : b ≠ u) : Sealed H a b z := by
  have aux (A B : SimpleGraph (Fin n)) (p : Paint H A B) (d : Together A B a b) (az : Tip A z)
      (bz : Tip B z) (a : ¬ Tip A v) : False := by
    have f := p.free_two v2 a
    have av := ((p.edges _ _).mp e).resolve_right (f _)
    have bu : Tip B u := by
      by_contra bad
      exact p.swap.free_two u2 bad _ av.symm
    have q := p.change e f bu
    have tv := (p.red.two v).lost (H := cut A v u) cut_le av.symm (fun h => cut_no h.symm)
    rcases r.corners_blocked t l m o v2 w2 q
        (((d.remove (cut_le (u := v) (v := u))).flip.after l.1 au m.1 bu').flip)
        (az.anti cut_le) (bz.after o.1 zu) with h|h
    · exact h.1 tv
    · exact h.1 f.after
  intro A B p d az bz
  rcases r.corners_blocked t l m o v2 w2 p d az bz with h|h
  · exact aux A B p d az bz h.1
  · exact aux B A p.swap d.flip bz az h.1

private lemma Sealed.corners_self (r : Sealed (square H v w x y) a b z) (t : Corners H v w x y)
    (l : Away a v w x y) (m : Away b v w x y)
    (o : Away z v w x y) (v2 : Two H v) (w2 : Two H w) (e : H.Adj v z)
    (z2 : Two H z) (az : a ≠ z) (bz : b ≠ z) : Sealed (cut H v z) a b w := by
  have tv := v2.lost (H := cut H v z) cut_le e.symm (fun h => cut_no h.symm)
  have tz := z2.lost (H := cut H v z) cut_le e cut_no
  have aux (A B : SimpleGraph (Fin n)) (p : Paint (cut H v z) A B)
      (d : Together A B a b) (aw : Tip A w) (bw : Tip B w) (fz : Free A z) : False := by
    have q := p.grow cut_no (tv.anti p.left) fz.tip (fun a => fz.unreach e.ne.symm a.symm)
    rw [cut_eq e] at q
    rcases r.corners_blocked t l m o v2 w2 q (d.after l.1 az m.1 bz) (fz.after_rev e.ne)
        (tz.anti p.right) with h | h
    · exact h.2 (aw.after t.vw.symm o.2.1.symm)
    · exact h.2 bw
  intro A B p d aw bw
  rcases p.free_side tz with f | f
  · exact aux A B p d aw bw f
  · exact aux B A p.swap d.flip bw aw f

end

section

variable {n : ℕ} {G H K A B : SimpleGraph (Fin n)} {u v w x y z a b : Fin n}
variable {i j : Fin n}

/-! ## A twin square excludes a third terminal at either corner -/

private lemma Panel.keeps (s : Panel G H i j x y) (g : G.Adj i u) (ux : u ≠ x) (uy : u ≠ y) :
    H.Adj i u := by
  rw [← s.eq] at g
  have := s.corners.vx
  have := s.corners.vy
  have := s.corners.vw
  simp only [square,sup_adj,edge_adj] at g
  tauto

private lemma Panel.avoidThird (s : Panel G H i j x y) (r : Sealed G v w z)
    (l : Away v i j x y) (m : Away w i j x y) (o : Away z i j x y)
    (e : H.Adj i u) (tu : Two G u) (vu : v ≠ u) (wu : w ≠ u) (zu : z ≠ u) :
    Sealed H v w z := by
  rw [← s.eq] at r
  exact r.corners_near s.corners l m o s.tz s.tb e (tu.anti s.sub) zu vu wu

private lemma Panel.nextThird (s : Panel G H i j x y) (r : Sealed G v w z)
    (l : Away v i j x y) (m : Away w i j x y) (o : Away z i j x y)
    (e : H.Adj i z) (tz : Two G z) (vz : v ≠ z) (wz : w ≠ z) :
    Sealed (cut H i z) v w j := by
  rw [← s.eq] at r
  exact r.corners_self s.corners l m o s.tz s.tb e (tz.anti s.sub) vz wz

private lemma Fort.thirdMark (h : Fort G v w z b) (s : Panel G H i j x y)
    (l : Away v i j x y) (m : Away w i j x y) (o : Away z i j x y) (t : Away b i j x y)
    (e : H.Adj i v) : False := by
  have sub : cut H i v ≤ G := cut_le.trans s.sub
  apply h.min _ j w z b _ ((weight_drop cut_le e cut_no).trans s.lt)
  exact ⟨h.sound.sub sub,m.2.1.symm,h.zb,o.2.1.symm,t.2.1.symm,h.wz,h.wb,
    s.tb.anti cut_le,h.wt.anti sub,h.zt.anti sub,h.bt.anti sub,
    (s.nextThird h.zs.permute o m l e h.vt h.vz.symm h.vw.symm).permute,
    (s.nextThird h.bs.permute t m l e h.vt h.vb.symm h.vw.symm).permute⟩

private lemma Fort.thirdForced (h : Fort G v w z b) (s : Panel G H i j x y)
    (l : Away v i j x y) (m : Away w i j x y) (o : Away z i j x y) (t : Away b i j x y)
    (e : H.Adj i z) : False := by
  have sub : cut H i z ≤ G := cut_le.trans s.sub
  have prev := s.avoidThird h.bs l m t e h.zt h.vz h.wz h.zb.symm
  have r : Sealed (cut H i z ⊔ edge i z) v w b := (cut_eq e).symm ▸ prev
  have ti := s.tz.lost (H := cut H i z) cut_le e.symm (fun g => cut_no g.symm)
  apply h.min _ v w j b _ ((weight_drop cut_le e cut_no).trans s.lt)
  exact ⟨h.sound.sub sub,h.vw,t.2.1.symm,l.2.1,h.vb,m.2.1,h.wb,h.vt.anti sub,h.wt.anti sub,
    s.tb.anti cut_le,h.bt.anti sub,s.nextThird h.zs l m o e h.zt h.vz h.wz,
    r.down_tip l.1 h.vz m.1 h.wz t.1 h.zb.symm ti (h.zt.anti sub) e.ne⟩

private lemma Fort.thirdRemote (h : Fort G v w z b) (s : Panel G H i j x y)
    (l : Away v i j x y) (m : Away w i j x y) (o : Away z i j x y) (t : Away b i j x y)
    (e : H.Adj i u) (tu : Two G u) : False := by
  by_cases vu : v = u
  · subst u
    exact h.thirdMark s l m o t e
  by_cases wu : w = u
  · subst u
    exact h.dual.thirdMark s m l o t e
  by_cases zu : z = u
  · subst u
    exact h.thirdForced s l m o t e
  by_cases bu : b = u
  · subst u
    exact h.flip.thirdForced s l m t o e
  apply h.min _ v w z b _ s.lt
  exact ⟨h.sound.sub s.sub,h.vw,h.zb,h.vz,h.vb,h.wz,h.wb,h.vt.anti s.sub,h.wt.anti s.sub,
    h.zt.anti s.sub,h.bt.anti s.sub,s.avoidThird h.zs l m o e tu vu wu zu,
    s.avoidThird h.bs l m t e tu vu wu bu⟩

private lemma Fort.onlyTwo (h : Fort G v w z b) (e : G.Adj i x) (f : G.Adj i y)
    (g : G.Adj i u) (xy : x ≠ y) (tx : Remote G v w z b x) (ty : Remote G v w z b y)
    (tu : Two G u) : u = x ∨ u = y := by
  by_contra! bad
  obtain ⟨H,j,s,l,m,o,t⟩ := h.remoteTwins e f xy tx ty
  exact h.thirdRemote s l m o t (s.keeps g bad.1 bad.2) tu

end

section

variable {n : ℕ} {G H K A B : SimpleGraph (Fin n)} {u v w x y z a b : Fin n}

/-! ## Folding a path through adjacent marks -/

private structure Fold (G H : SimpleGraph (Fin n)) (v w b : Fin n) : Prop where
  sub : H ≤ G
  eq : H ⊔ edge w b ⊔ edge w v = G
  peel : Peel (H ⊔ edge v b)
  cap : Cap (H ⊔ edge v b)
  lt : weight (H ⊔ edge v b) < weight G
  free : Free H w
  tip : Tip H v
  no : ¬ H.Adj v b
  wv : w ≠ v
  wb : w ≠ b
  vb : v ≠ b

private lemma fold_exists (p : Peel G) (c : Cap G) (tv : Two G v) (tw : Two G w)
    (e : G.Adj v w) (f : G.Adj w b) (vb : v ≠ b) (no : ¬ G.Adj v b) :
    ∃ H, Fold G H v w b := by
  let J := cut G w v
  let H := cut J w b
  have sub : H ≤ G := cut_le.trans cut_le
  have h : ¬ H.Adj w v := fun g => cut_no (cut_le g)
  have t := tv.lost sub e.symm h
  have u := free_of_two_cuts tw e f.symm vb sub (fun g => h g.symm) (fun g => cut_no g.symm)
  have fj : J.Adj w b := cut_yes f (.inr vb.symm) (.inl e.ne.symm)
  have j : H ⊔ edge w b = J := cut_eq fj
  have r : ¬ H.Adj v b := fun g => no (sub g)
  refine ⟨H,sub,?_,(p.anti sub).add_tip t vb r,?_,?_,u,t,r,e.ne.symm,f.ne,vb⟩
  · rw [j,cut_eq e.symm]
  · exact cap_switch (by rw [j]; exact c.anti cut_le) t vb r f.ne (u _)
  rw [weight_add vb r,← weight_add f.ne (u _),j]
  exact weight_drop cut_le e.symm cut_no

private lemma Fold.two (q : Fold G H v w b) : Two (H ⊔ edge v b) v := by
  rw [two_count,nb_add q.vb q.no,if_pos rfl,if_neg q.vb,add_zero]
  exact Nat.succ_le_succ (tip_count.mp q.tip)

private lemma Fold.unfoldEdge (q : Fold G H v w b) (p : Paint (H ⊔ edge v b) A B)
    (g : A.Adj v b) :
    Paint G (cut A v b ⊔ edge w b) (B ⊔ edge w v) := by
  have t := p.trim q.no g
  have f := q.free.anti t.left
  have j := t.grow (q.free _) f.tip ((p.red.two b).after_cut g) (f.unreach q.wb)
  have h : ¬ (H ⊔ edge w b).Adj w v := by
    intro l
    exact q.vb ((q.free.after) l (put_adj _ q.wb))
  have fb := q.free.anti t.right
  rw [← q.eq]
  exact (j.swap.grow h fb.tip (q.tip.anti t.right) (fb.unreach q.wv)).swap

private lemma Fold.mono (q : Fold G H v w b) (p : Paint (H ⊔ edge v b) A B)
    (g : A.Adj v b) (f : Free B v) : Jointly G v w := by
  have j := p.trim q.no g
  exact ⟨_,_,q.unfoldEdge p g,(q.tip.anti j.left).after q.wv.symm q.vb,
    f.after_rev q.wv,(q.free.anti j.left).after,(q.free.anti j.right).after⟩

private lemma Loss.adjacent (d : Loss G v w) (e : G.Adj v w) :
    ∃ (H : SimpleGraph (Fin n)) (i : Fin n), Always H i ∧ Sound H ∧ weight H < weight G := by
  obtain ⟨b,f,bv⟩ := d.other e
  by_cases g : G.Adj v b
  · obtain ⟨H,h,l⟩ := d.triangle g.symm f.symm
    exact ⟨H,b,h,d.sound h.peel h.cap l,l⟩
  obtain ⟨H,q⟩ := fold_exists d.peel d.cap d.vt d.wt e f bv.symm g
  have s := d.sound q.peel q.cap q.lt
  have full : ¬ Tip (H ⊔ edge v b) v := by
    obtain ⟨a,k,aw⟩ := d.other e.symm
    have i : H.Adj v a := by
      rw [← q.eq] at k
      rcases edge_cases k with l|l|l
      · exact (edge_cases l).resolve_right fun r =>
          r.elim (fun z => e.ne z.1) (fun z => bv z.1.symm)
      · exact (e.ne l.1).elim
      exact (aw l.2).elim
    intro t
    exact q.no ((t (Or.inl i) (put_adj _ q.vb)) ▸ i)
  have aux (A B) (p : Paint (H ⊔ edge v b) A B) : Tip A v := by
    by_contra l
    have f' := p.free_two q.two l
    exact d.bad (q.mono p (((p.edges _ _).mp (put_adj _ q.vb)).resolve_right (f' _)) f')
  exact ⟨_,v,⟨s.peel,s.cap,s.full,q.two,full,fun A B p => ⟨aux A B p,aux B A p.swap⟩⟩,s,q.lt⟩

/-! ## A terminal that always splits has no terminal neighbor -/

private lemma Always.other (s : Always G v) (w : Fin n) : ∃ a, G.Adj v a ∧ a ≠ w := by
  by_contra! e
  exact s.full fun _ _ g h => (e _ g).trans (e _ h).symm

private lemma Always.noLeaf (s : Always G v) (d : Sound G) (e : G.Adj v w) (t : Tip G w) : False := by
  let H := cut G w v
  have tw : Free H w := fun _ g => cut_no ((t (cut_le g) e.symm) ▸ g)
  have tv : Tip H v := s.z2.lost cut_le e.symm cut_no
  obtain ⟨a,va,aw⟩ := s.other w
  have h : H.Adj v a := cut_yes va (.inl e.ne) (.inr aw)
  have aux (A B) (p : Paint H A B) (g : A.Adj v a) : False := by
    have f := tw.anti p.left
    have r := p.grow cut_no f.tip (tv.anti p.left) (f.unreach e.ne.symm)
    rw [cut_eq e.symm] at r
    exact aw ((s.both _ _ r).1 (Or.inl g) (put_adj _ e.ne.symm).symm)
  obtain ⟨A,B,p,_⟩ := (d.sub (show H ≤ G from cut_le)).full _ _
    (s.z2.anti cut_le) (s.z2.anti cut_le)
  exact ((p.edges _ _).mp h).elim (aux _ _ p) (aux _ _ p.swap)

private lemma Always.noFold (s : Always G v) (d : Sound G) (q : Fold G H v w b) : False := by
  obtain ⟨a,g,aw⟩ := s.other w
  have h : H.Adj v a := by
    rw [← q.eq] at g
    have := q.wv
    have := q.vb
    simp only [sup_adj,edge_adj] at g
    tauto
  have aux (A B) (p : Paint (H ⊔ edge v b) A B) (r : Tip A v) (f : A.Adj v b) : False := by
    have i : B.Adj v a := ((p.edges _ _).mp (Or.inl h)).resolve_left fun y =>
      q.no ((r y f) ▸ h)
    exact aw ((s.both _ _ (q.unfoldEdge p f)).2 (Or.inl i) (put_adj _ q.wv).symm)
  obtain ⟨A,B,p,t,u,_⟩ := d.all _ q.peel q.cap q.lt.le _ _ q.two q.two
  exact ((p.edges _ _).mp (put_adj _ q.vb)).elim (aux _ _ p t) (aux _ _ p.swap u)

private lemma Always.noTriangle (s : Always G v) (d : Sound G) (e : G.Adj v w)
    (g : G.Adj b v) (f : G.Adj b w) (tw : Two G w) : False := by
  let J := detach G b v w
  let H := cut J v w
  have sub : H ≤ G := cut_le.trans detach_le
  have j : J.Adj v w := detach_keep e g.ne.symm f.ne.symm
  have t : Two H b := (d.cap.center g f e.ne).anti cut_le
  have fv := free_of_two_cuts s.z2 g e.symm f.ne sub (fun a => detach_no (cut_le a))
    (fun a => cut_no a.symm)
  have fw := free_of_two_cuts tw f e g.ne sub (fun a => detach_no' (cut_le a)) cut_no
  obtain ⟨A,B,p,ab,bb,_⟩ := (d.sub sub).full _ _ t t
  have r := p.grow (fun h => fv _ h.symm) ab (fv.anti p.left).tip
    (fun h => (fv.anti p.left).unreach g.ne.symm h.symm)
  have fw' := fw.away e.ne.symm f.ne.symm
  have q := r.grow (fun h => fw' _ h.symm) ((fv.anti p.left).after_rev g.ne)
    (fw'.anti r.left).tip (fun h => (fw'.anti r.left).unreach e.ne.symm h.symm)
  have eq : H ⊔ edge b v ⊔ edge v w ⊔ edge b w = G := by
    rw [sup_right_comm H (edge b v) (edge v w),cut_eq j]
    exact detach_eq g f e.ne
  have no : ¬ (H ⊔ edge b v ⊔ edge v w).Adj b w := by
    have nb : ¬ H.Adj b w := fun h => fw _ h.symm
    have := g.ne
    have := f.ne
    have := e.ne
    simp only [sup_adj,edge_adj]
    grind
  have l := q.swap.grow no bb (fw.anti p.right).tip
    (fun h => (fw.anti p.right).unreach f.ne.symm h.symm)
  rw [eq] at l
  exact f.ne ((s.both _ _ l).2 (Or.inl (put_adj _ g.ne).symm) (put_adj _ e.ne))

private lemma Always.high (s : Always G v) (d : Sound G) (e : G.Adj v w) (t : Two G w) : False := by
  obtain ⟨b,f,bv⟩ : ∃ b, G.Adj w b ∧ b ≠ v := by
    by_contra! u
    exact s.noLeaf d e fun _ _ i j => (u _ i).trans (u _ j).symm
  by_cases g : G.Adj v b
  · exact s.noTriangle d e g.symm f.symm t
  obtain ⟨_,q⟩ := fold_exists d.peel d.cap s.z2 t e f bv.symm g
  exact s.noFold d q

/-! ## Translating the first two hypotheses into statements about paintings -/

private def Display (G A B : SimpleGraph (Fin n)) : Prop :=
  A.IsAcyclic ∧ B.IsAcyclic ∧ (∀ i, (nb A i).card ≤ 2 ∧ (nb B i).card ≤ 2) ∧
  (∀ i j, G.Adj i j ↔ A.Adj i j ∨ B.Adj i j) ∧ ∀ ⦃i j⦄, A.Adj i j → ¬ B.Adj i j

private def SplitAt (A B : SimpleGraph (Fin n)) (i : Fin n) : Prop :=
  (nb A i).card ≤ 1 ∧ (nb B i).card ≤ 1

private lemma Paint.display (p : Paint G A B) : Display G A B :=
  ⟨p.red.ac,p.blue.ac,fun i => ⟨two_count.mp (p.red.two i),two_count.mp (p.blue.two i)⟩,
    p.edges,p.sep⟩

private lemma display_paint (p : Display G A B) : Paint G A B :=
  ⟨⟨p.1,fun i => two_count.mpr (p.2.2.1 i).1⟩,⟨p.2.1,fun i => two_count.mpr (p.2.2.1 i).2⟩,
    p.2.2.2.1,p.2.2.2.2⟩

private lemma show_split (a : Tip A x) (b : Tip B x) : SplitAt A B x :=
  ⟨tip_count.mp a,tip_count.mp b⟩

private lemma read_split (a : SplitAt A B x) : Tip A x ∧ Tip B x :=
  ⟨tip_count.mpr a.1,tip_count.mpr a.2⟩

private lemma read_together (a : SplitAt A B x) (b : SplitAt A B y) : Together A B x y :=
  ⟨(read_split a).1,(read_split a).2,read_split b⟩

private lemma Sound.bound (s : Sound G) :
    ∀ K : SimpleGraph (Fin n), Peel K → Cap K → weight K ≤ weight G →
      ∀ i j, (nb K i).card ≤ 2 → (nb K j).card ≤ 2 →
      ∃ A B, Display K A B ∧ SplitAt A B i ∧ SplitAt A B j := by
  intro K p c l i j ti tj
  obtain ⟨A,B,h,a,b,d,e⟩ := s.all K p c l i j (two_count.mpr ti) (two_count.mpr tj)
  exact ⟨A,B,h.display,show_split a b,show_split d e⟩

private lemma Always.reject (r : Always G z) (s : Sound G) (h : H1) : False := by
  have a := two_count.mp r.z2
  have b : ¬ (nb G z).card ≤ 1 := fun e => r.full (tip_count.mpr e)
  have hz : (nb G z).card = 2 := by omega
  have hi (i : Fin n) (g : G.Adj z i) : 3 ≤ (nb G i).card :=
    Nat.le_of_not_gt fun t => r.high s g (two_count.mpr (by omega))
  obtain ⟨A,B,p,u⟩ := h n G z s.peel s.cap s.bound hz hi
  exact u (tip_count.mp (r.both A B (display_paint p)).1)

private lemma Tangle.reject (r : Tangle G x z b w) (s : Sound G) (h : H2) : False := by
  obtain ⟨A,B,p,t,a,e,c⟩ := r.witness
  obtain ⟨C,D,q,j,u,f⟩ := r.otherWitness
  obtain ⟨R,S,g,l,k,bad⟩ := h n G x z b w s.peel s.cap s.bound r.xz r.xw r.wz r.wb r.zb
    (two_count.mp r.tx) (two_count.mp r.tz) (two_count.mp r.tw) r.anchor r.missing
    ⟨A,B,p.display,show_split t.1 t.2.1,show_split t.2.2.1 t.2.2.2,fun i => a (tip_count.mpr i),e,c⟩
    ⟨C,D,q.display,show_split j.1 j.2.1,show_split j.2.2.1 j.2.2.2,fun i => u (tip_count.mpr i),f⟩
  have d := r.law R S (display_paint g) (read_split l).1 (read_split l).2 k
  rcases bad with ⟨az,ax⟩|⟨ax,az⟩|⟨sz,nr⟩
  · exact ax (tip_count.mp (d.1 (fun tx => az (tip_count.mp tx))))
  · exact d.2.1 (tip_count.mpr ax) (tip_count.mpr az)
  exact nr (d.2.2 (read_split sz).1 (read_split sz).2)

end

section

variable {n : ℕ} {G H K A B : SimpleGraph (Fin n)} {u v w x y z a b : Fin n}
variable {i j : Fin n}

/-! ## The four-terminal hypothesis and the final case split -/

private def Named (i v w z b : Fin n) : Prop :=
  i = v ∨ i = w ∨ i = z ∨ i = b

private lemma unnamed (r : ¬ Named x v w z b) : Away x v w z b :=
  ⟨fun e => r (.inl e),fun e => r (.inr (.inl e)),
    fun e => r (.inr (.inr (.inl e))),fun e => r (.inr (.inr (.inr e)))⟩

private lemma Fort.noClone (h : Fort G v w z b) (e : G.Adj i x) (f : G.Adj i y)
    (xy : x ≠ y) (ty : Two G y) (r : ∃ j, j ≠ i ∧ G.Adj j x ∧ G.Adj j y) :
    ¬ Named x v w z b := by
  obtain ⟨j,ji,g,k⟩ := r
  intro q
  rcases q with eq|eq|eq|eq <;> subst x
  · exact h.markTwin e.symm g.symm f.symm k.symm ji.symm xy ty
  · exact h.dual.markTwin e.symm g.symm f.symm k.symm ji.symm xy ty
  · exact h.forcedTwin e.symm g.symm f.symm k.symm ji.symm xy ty
  exact h.flip.forcedTwin e.symm g.symm f.symm k.symm ji.symm xy ty

private lemma Fort.twinsRule (h : Fort G v w z b) (i x y : Fin n)
    (e : G.Adj i x) (f : G.Adj i y) (xy : x ≠ y) (tx : (nb G x).card ≤ 2)
    (ty : (nb G y).card ≤ 2) :
    ((∃ j, j ≠ i ∧ G.Adj j x ∧ G.Adj j y) ↔ ¬ Named x v w z b ∧ ¬ Named y v w z b) ∧
      (¬ Named x v w z b → ¬ Named y v w z b →
        ∀ q, G.Adj i q → (nb G q).card ≤ 2 → q = x ∨ q = y) := by
  have l := two_count.mpr tx
  have m := two_count.mpr ty
  refine ⟨⟨fun r => ?_,fun r => ?_⟩,fun a c q g t => ?_⟩
  · obtain ⟨j,ji,p,s⟩ := r
    exact ⟨h.noClone e f xy m ⟨j,ji,p,s⟩,h.noClone f e xy.symm l ⟨j,ji,s,p⟩⟩
  · obtain ⟨H,j,s,_⟩ := h.remoteTwins e f xy ⟨l,unnamed r.1⟩ ⟨m,unnamed r.2⟩
    refine ⟨j,s.corners.vw.symm,?_,?_⟩
    · rw [← s.eq]
      exact Or.inl (put_adj _ s.corners.wx)
    rw [← s.eq]
    exact put_adj _ s.corners.wy
  exact h.onlyTwo e f g xy ⟨l,unnamed a⟩ ⟨m,unnamed c⟩ (two_count.mpr t)

private lemma Fort.degreeRule (h : Fort G v w z b) (x y : Fin n) (e : G.Adj x y)
    (l : (nb G x).card ≤ 2) :
    (x = v ∧ y = w) ∨ (x = w ∧ y = v) ∨ (nb G y).card = 4 := by
  by_cases vy : v = y
  · subst y
    by_cases wx : w = x
    · exact .inr (.inl ⟨wx.symm,rfl⟩)
    have := h.markFull e.symm wx
    omega
  by_cases wy : w = y
  · subst y
    by_cases vx : v = x
    · exact .inl ⟨vx.symm,rfl⟩
    have := h.dual.markFull e.symm vx
    omega
  exact .inr (.inr (h.allFull e (two_count.mpr l) vy wy))

private lemma Stone.switchRule (h : Stone G v w z b) (p : Display G A B)
    (sv : SplitAt A B v) (sw : SplitAt A B w) (i x : Fin n)
    (e : G.Adj z i) (f : B.Adj x i) (t : (nb G x).card ≤ 2) (xv : x ≠ v) (xw : x ≠ w)
    (a : ¬ (nb A z).card ≤ 1) : (A \ edge z i).Reachable x i := by
  have vi : v ≠ i := fun eq => h.noTouch (eq.symm ▸ e.symm)
  have wi : w ≠ i := fun eq => h.dual.noTouch (eq.symm ▸ e.symm)
  exact h.zs.mustLink ⟨vi,h.vz,xv.symm⟩ ⟨wi,h.wz,xw.symm⟩ h.zt (two_count.mpr t)
    (display_paint p) (read_together sv sw) (fun u => a (tip_count.mp u)) e f

private lemma Fort.reject (h : Fort G v w z b) (hyp : H3) : False := by
  have ll (x y) (e : G.Adj x y) : 2 ≤ (nb G x).card := by
    have l := h.noLeaf e
    rw [tip_count] at l
    omega
  obtain ⟨i,x,y,e,f,xy,tx,ty,di⟩ := h.pivot
  obtain ⟨A,B,p,t,a⟩ := h.toStone.exist
  have c : ¬ (nb A b).card ≤ 1 ∨ ¬ (nb B b).card ≤ 1 := by
    by_cases ab : Tip A b
    · exact .inr fun bb => h.bs _ _ p t ab (tip_count.mpr bb)
    exact .inl fun k => ab (tip_count.mpr k)
  have switch (C D) (g : Display G C D) (l : SplitAt C D v) (m : SplitAt C D w)
      (r : Fin n) (s : r = z ∨ r = b) :
      ∀ i x, G.Adj r i → D.Adj x i → (nb G x).card ≤ 2 → x ≠ v → x ≠ w →
        ¬ (nb C r).card ≤ 1 → (C \ edge r i).Reachable x i := by
    rcases s with rfl|rfl
    · exact h.toStone.switchRule g l m
    exact h.toStone.flip.switchRule g l m
  obtain ⟨C,D,g,l,m,u⟩ := hyp n G v w z b h.sound.peel h.sound.cap h.sound.bound
    h.vw h.zb h.vz h.vb h.wz h.wb h.toStone.markCard h.toStone.dual.markCard
    h.toStone.card h.toStone.flip.card ll h.degreeRule (fun no _ => h.noOverlap no)
    (fun _ => h.apart) ⟨i,x,y,e,f,xy,two_count.mp tx,two_count.mp ty,di⟩
    h.twinsRule switch
    ⟨A,B,p.display,show_split t.1 t.2.1,show_split t.2.2.1 t.2.2.2,
      fun k => a (tip_count.mpr k),c⟩
  rcases u with u|u
  · exact h.zs C D (display_paint g) (read_together l m) (read_split u).1 (read_split u).2
  exact h.bs C D (display_paint g) (read_together l m) (read_split u).1 (read_split u).2

private lemma Loss.rejectMarked (d : Loss G v w) (h2 : H2) (e : G.Adj i v)
    (f : G.Adj i y) (ty : Plain G v w y) : False := by
  obtain ⟨K,k,r,lt⟩ := d.marked e f ty
  exact r.reject (d.toReduced.sound r.peel r.cap lt) h2

private lemma Loss.reject (d : Loss G v w) (h1 : H1) (h2 : H2) (h3 : H3) : False := by
  by_cases g : G.Adj v w
  · obtain ⟨_,_,r,s,_⟩ := d.adjacent g
    exact r.reject s h1
  obtain ⟨i,x,y,e,f,xy,tx,ty,_⟩ := d.pivot
  by_cases vx : v = x
  · subst x
    by_cases wy : w = y
    · subst y
      exact d.separate g e f
    exact d.rejectMarked h2 e f ⟨ty,xy,wy⟩
  by_cases wx : w = x
  · subst x
    by_cases vy : v = y
    · subst y
      exact d.separate g f e
    exact d.swap.rejectMarked h2 e f ⟨ty,xy,vy⟩
  by_cases vy : v = y
  · subst y
    exact d.rejectMarked h2 f e ⟨tx,vx,wx⟩
  by_cases wy : w = y
  · subst y
    exact d.swap.rejectMarked h2 f e ⟨tx,wx,vx⟩
  obtain ⟨_,_,_,_,_,k,_⟩ := d.fort e f xy ⟨tx,vx,wx⟩ ⟨ty,vy,wy⟩
  exact k.reject h3

end

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2007_06066_R3.H2 := by
  intro h1 h2 h3
  apply enough_loss
  intro n G v w d
  exact d.reject h1 h2 h3

end OMA.R_arxiv_2007_06066_R3_H2_R2
