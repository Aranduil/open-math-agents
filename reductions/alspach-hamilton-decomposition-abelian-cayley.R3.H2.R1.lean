import OMAReductions.R_alspach_hamilton_decomposition_abelian_cayley_R3
import Mathlib

-- Credit: @Qwert-ly

namespace OMA.R_alspach_hamilton_decomposition_abelian_cayley_R3_H2_R1

open OMA.S_alspach_hamilton_decomposition_abelian_cayley SimpleGraph

/-- No two large disjoint symmetric blocks generate the same subgroup. -/
def H1 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
    4 ≤ k → 2 * k + 1 ≤ Fintype.card A →
    (0 : A) ∉ S → (∀ s ∈ S, -s ∈ S) → S.card = 2 * k → (cayley S).Connected →
    let span := fun X : Finset A => AddSubgroup.closure (X : Set A)
    let block := fun X : Finset A => (∀ x ∈ X, -x ∈ X) ∧ X.card = 2 * (X.card / 2)
    k ≤ 1 + Nat.log 2 (Fintype.card A) * (Nat.log 2 (Fintype.card A) + 1) / 2 →
    (∀ P Q : Finset A, ¬ (P ⊆ S ∧ Q ⊆ S ∧ Disjoint P Q ∧ block P ∧ block Q ∧
      8 ≤ P.card ∧ 8 ≤ Q.card ∧ span P = span Q)) →
      ∃ (u : Fin k → A) (c : ∀ i, (cayley S).Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
        (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges)

/-- One pair remains outside the two blocks spanning a common proper subgroup. -/
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
    4 ≤ k → 2 * k + 1 ≤ Fintype.card A →
    (0 : A) ∉ S → (∀ s ∈ S, -s ∈ S) → S.card = 2 * k → (cayley S).Connected →
    let span := fun X : Finset A => AddSubgroup.closure (X : Set A)
    let block := fun X : Finset A => (∀ x ∈ X, -x ∈ X) ∧ X.card = 2 * (X.card / 2)
    ∀ P Q : Finset A, P ⊆ S → Q ⊆ S → Disjoint P Q → block P → block Q →
    8 ≤ P.card → 8 ≤ Q.card → span P = span Q →
    let H := span P
    let E := S \ (P ∪ Q)
    H ≠ ⊤ → E.card = 2 → block E →
    (∀ X Y : Finset A, X ⊆ E → Y ⊆ E → Disjoint X Y → block X → block Y →
      H ⊔ span X = H ⊔ span Y → X = ∅ ∧ Y = ∅) →
    (∀ R : Finset A, R = P ∨ R = Q → ∀ [Fintype ↥H] (T : Finset ↥H),
      (∀ x : ↥H, x ∈ T ↔ (x : A) ∈ R) →
      let n := R.card / 2
      ∃ (u : Fin n → ↥H) (c : ∀ i, (cayley T).Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
        (∀ e ∈ (cayley T).edgeSet, ∃ i, e ∈ (c i).edges)) →
      ∃ (u : Fin k → A) (c : ∀ i, (cayley S).Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
        (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges)

/-- At least two pairs remain, with distinct spans over the common subgroup for disjoint blocks. -/
def H3 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
    4 ≤ k → 2 * k + 1 ≤ Fintype.card A →
    (0 : A) ∉ S → (∀ s ∈ S, -s ∈ S) → S.card = 2 * k → (cayley S).Connected →
    let span := fun X : Finset A => AddSubgroup.closure (X : Set A)
    let block := fun X : Finset A => (∀ x ∈ X, -x ∈ X) ∧ X.card = 2 * (X.card / 2)
    ∀ P Q : Finset A, P ⊆ S → Q ⊆ S → Disjoint P Q → block P → block Q →
    8 ≤ P.card → 8 ≤ Q.card → span P = span Q →
    let H := span P
    let E := S \ (P ∪ Q)
    H ≠ ⊤ → 4 ≤ E.card → block E →
    (∀ X Y : Finset A, X ⊆ E → Y ⊆ E → Disjoint X Y → block X → block Y →
      H ⊔ span X = H ⊔ span Y → X = ∅ ∧ Y = ∅) →
    (∀ R : Finset A, R = P ∨ R = Q → ∀ [Fintype ↥H] (T : Finset ↥H),
      (∀ x : ↥H, x ∈ T ↔ (x : A) ∈ R) →
      let n := R.card / 2
      ∃ (u : Fin n → ↥H) (c : ∀ i, (cayley T).Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
        (∀ e ∈ (cayley T).edgeSet, ∃ i, e ∈ (c i).edges)) →
      ∃ (u : Fin k → A) (c : ∀ i, (cayley S).Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
        (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges)

variable {A : Type} [AddCommGroup A]

private def HD [DecidableEq A] (S : Finset A) (k : ℕ) : Prop :=
  ∃ (u : Fin k → A) (c : ∀ i, (cayley S).Walk (u i) (u i)),
    (∀ i, (c i).IsHamiltonianCycle) ∧
    (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
    (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges)

private def gen (S : Finset A) : AddSubgroup A := AddSubgroup.closure (S : Set A)

private def Block (X : Finset A) : Prop :=
  (∀ x ∈ X, -x ∈ X) ∧ X.card = 2 * (X.card / 2)

private def Twin (S P Q : Finset A) : Prop :=
  P ⊆ S ∧ Q ⊆ S ∧ Disjoint P Q ∧ Block P ∧ Block Q ∧
  8 ≤ P.card ∧ 8 ≤ Q.card ∧ gen P = gen Q

private lemma gen_mono {S T : Finset A} (h : S ⊆ T) : gen S ≤ gen T :=
  AddSubgroup.closure_mono (Finset.coe_subset.mpr h)

private lemma mem_gen {S : Finset A} {x : A} (hx : x ∈ S) : x ∈ gen S :=
  AddSubgroup.subset_closure hx

private lemma gen_union [DecidableEq A] (P Q : Finset A) :
    gen (P ∪ Q) = gen P ⊔ gen Q := by
  simp only [gen, Finset.coe_union, AddSubgroup.closure_union]

private lemma adj_iff (S : Finset A) (h0 : (0 : A) ∉ S) (hs : ∀ s ∈ S, -s ∈ S)
    (x y : A) : (cayley S).Adj x y ↔ y - x ∈ S := by
  rw [cayley, fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · simpa only [neg_sub] using hs _ h
  · exact fun h => ⟨fun e => h0 (by simpa [e] using h), Or.inl h⟩

private lemma connected_gen {S : Finset A} (h0 : (0 : A) ∉ S) (hs : ∀ s ∈ S, -s ∈ S)
    (hc : (cayley S).Connected) : gen S = ⊤ := by
  have walk : ∀ {x y : A}, (cayley S).Walk x y → x ∈ gen S → y ∈ gen S := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons x y z h _ ih =>
      intro hx
      have hd := mem_gen ((adj_iff S h0 hs x y).mp h)
      exact ih (by simpa using (gen S).add_mem hd hx)
  apply top_unique
  intro x _
  obtain ⟨p⟩ := hc.preconnected 0 x
  exact walk p (gen S).zero_mem

private lemma gen_connected {S : Finset A} (h0 : (0 : A) ∉ S) (hs : ∀ s ∈ S, -s ∈ S)
    (h : gen S = ⊤) : (cayley S).Connected := by
  have reach : ∀ z ∈ AddSubgroup.closure (S : Set A), ∀ x : A, (cayley S).Reachable x (z + x) := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      intro x
      apply Adj.reachable
      rw [adj_iff S h0 hs, add_sub_cancel_right]
      exact hz
    | zero => intro x; rw [zero_add]
    | add a b _ _ ha hb =>
      intro x
      rw [add_assoc]
      exact (hb x).trans (ha (b + x))
    | neg a _ ha =>
      intro x
      have hx := ha (-a + x)
      rw [add_neg_cancel_left] at hx
      exact hx.symm
  refine ⟨?_⟩
  intro x y
  have hy : y - x ∈ gen S := by rw [h]; trivial
  simpa only [sub_add_cancel] using reach _ hy x

private lemma Block.join [DecidableEq A] {P Q : Finset A} (hp : Block P) (hq : Block Q)
    (hd : Disjoint P Q) : Block (P ∪ Q) := by
  constructor
  · intro x hx
    exact Finset.mem_union.mpr ((Finset.mem_union.mp hx).imp (hp.1 x) (hq.1 x))
  · rw [Finset.card_union_of_disjoint hd]
    have := hp.2
    have := hq.2
    omega

private lemma Block.diff [DecidableEq A] {S P : Finset A} (hs : Block S) (hp : Block P)
    (h : P ⊆ S) : Block (S \ P) := by
  constructor
  · intro x hx
    obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hs.1 x hx, fun he => hn (by simpa using hp.1 _ he)⟩
  · rw [Finset.card_sdiff_of_subset h]
    have := hs.2
    have := hp.2
    omega

private lemma order_bound [DecidableEq A] [Fintype A] {S : Finset A} (h0 : (0 : A) ∉ S) :
    S.card + 1 ≤ Fintype.card A := by
  simpa [Finset.card_insert_of_notMem h0] using (Finset.card_le_univ (insert 0 S))

omit [AddCommGroup A] in
private lemma lift_cycle [DecidableEq A] {G F : SimpleGraph A} (h : G ≤ F) {x : A}
    {p : G.Walk x x} (hp : p.IsHamiltonianCycle) : (p.mapLe h).IsHamiltonianCycle :=
  hp.map (f := Hom.ofLE h) (show Function.Bijective (@id A) from Function.bijective_id)

private lemma hd_union [DecidableEq A] {P Q : Finset A} {p q : ℕ}
    (hp : Block P) (hq : Block Q) (h0 : (0 : A) ∉ P ∪ Q) (hd : Disjoint P Q)
    (dp : HD P p) (dq : HD Q q) : HD (P ∪ Q) (p + q) := by
  have hp0 : (0 : A) ∉ P := fun h => h0 (Finset.mem_union_left _ h)
  have hq0 : (0 : A) ∉ Q := fun h => h0 (Finset.mem_union_right _ h)
  have adj (x y : A) : (cayley (P ∪ Q)).Adj x y ↔
      (cayley P).Adj x y ∨ (cayley Q).Adj x y := by
    rw [adj_iff _ h0 (hp.join hq hd).1, adj_iff _ hp0 hp.1, adj_iff _ hq0 hq.1,
      Finset.mem_union]
  have l : cayley P ≤ cayley (P ∪ Q) := fun x y h => (adj x y).mpr (.inl h)
  have r : cayley Q ≤ cayley (P ∪ Q) := fun x y h => (adj x y).mpr (.inr h)
  have sep (e : Sym2 A) : e ∈ (cayley P).edgeSet → e ∉ (cayley Q).edgeSet := by
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet, mem_edgeSet, adj_iff _ hp0 hp.1, adj_iff _ hq0 hq.1]
      exact fun a b => Finset.disjoint_left.mp hd a b
  obtain ⟨u, c, hc, dc, ec⟩ := dp
  obtain ⟨v, d, he, dd, ed⟩ := dq
  let w : Fin p ⊕ Fin q → A := Sum.elim u v
  let t : ∀ i, (cayley (P ∪ Q)).Walk (w i) (w i)
    | .inl i => (c i).mapLe l
    | .inr j => (d j).mapLe r
  have ham (i) : (t i).IsHamiltonianCycle := by
    cases i with
    | inl i => exact lift_cycle l (hc i)
    | inr j => exact lift_cycle r (he j)
  have left_edges (i : Fin p) : (t (.inl i)).edges = (c i).edges :=
    Walk.edges_mapLe_eq_edges l (c i)
  have right_edges (i : Fin q) : (t (.inr i)).edges = (d i).edges :=
    Walk.edges_mapLe_eq_edges r (d i)
  have dis (i j) (h : i ≠ j) (e) (hi : e ∈ (t i).edges) (hj : e ∈ (t j).edges) : False := by
    cases i <;> cases j <;> simp only [left_edges, right_edges] at hi hj
    · exact dc _ _ (fun eq => h (congrArg Sum.inl eq)) e hi hj
    · exact sep e (Walk.edges_subset_edgeSet _ hi) (Walk.edges_subset_edgeSet _ hj)
    · exact sep e (Walk.edges_subset_edgeSet _ hj) (Walk.edges_subset_edgeSet _ hi)
    · exact dd _ _ (fun eq => h (congrArg Sum.inr eq)) e hi hj
  have cover (e) (h : e ∈ (cayley (P ∪ Q)).edgeSet) : ∃ i, e ∈ (t i).edges := by
    induction e using Sym2.ind with
    | _ x y =>
      rcases (adj x y).mp h with h' | h'
      · obtain ⟨i, hi⟩ := ec s(x, y) h'
        exact ⟨.inl i, by rwa [left_edges]⟩
      · obtain ⟨j, hj⟩ := ed s(x, y) h'
        exact ⟨.inr j, by rwa [right_edges]⟩
  let f : Fin (p + q) ≃ Fin p ⊕ Fin q := finSumFinEquiv.symm
  refine ⟨fun i => w (f i), fun i => t (f i), fun i => ham _, ?_, ?_⟩
  · exact fun i j hij => dis _ _ (f.injective.ne hij)
  · intro e h
    obtain ⟨i, hi⟩ := cover e h
    obtain ⟨j, rfl⟩ := f.surjective i
    exact ⟨j, hi⟩

-- A specified element of an even symmetric set can be removed in a symmetric pair.
private lemma pair_in [DecidableEq A] {S : Finset A} (hs : Block S) {x : A} (hx : x ∈ S) :
    ∃ T ⊆ S, x ∈ T ∧ Block T ∧ T.card = 2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have pair (a : A) (ha : a ∈ S) (hne : a ≠ -a) :
        ({a, -a} : Finset A) ⊆ S ∧ Block ({a, -a} : Finset A) ∧
          ({a, -a} : Finset A).card = 2 := by
      refine ⟨Finset.insert_subset ha (Finset.singleton_subset_iff.mpr (hs.1 a ha)), ⟨?_, by rw [Finset.card_pair hne]⟩, Finset.card_pair hne⟩
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp
    by_cases h : x = -x
    · have other : ∃ y ∈ S, y ≠ x := by
        by_contra! he
        have hle := Finset.card_le_card (show S ⊆ {x} from
          fun y hy => Finset.mem_singleton.mpr (he y hy))
        rw [Finset.card_singleton] at hle
        have := hs.2
        have := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      obtain ⟨y, hy, hn⟩ := other
      by_cases e : y = -y
      · refine ⟨{x,y}, Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy), by simp, ⟨?_, by rw [Finset.card_pair hn.symm]⟩,
          Finset.card_pair hn.symm⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_insert.mpr (.inl h.symm)
        · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr e.symm))
      obtain ⟨sub, hb, _⟩ := pair y hy e
      have hm : x ∈ S \ {y, -y} := by
        refine Finset.mem_sdiff.mpr ⟨hx, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact fun hxy => hxy.elim hn.symm fun he => hn (by rw [h, he, neg_neg])
      have hlt : S \ {y, -y} ⊂ S :=
        ⟨Finset.sdiff_subset, fun hsub => (Finset.mem_sdiff.mp (hsub hy)).2 (by simp)⟩
      obtain ⟨T, ht, hrest⟩ := ih _ hlt (hs.diff hb sub) hm
      exact ⟨T, ht.trans Finset.sdiff_subset, hrest⟩
    · obtain ⟨sub, hb⟩ := pair x hx h
      exact ⟨{x, -x}, sub, by simp, hb⟩

private lemma double_card [Fintype A] {H K : AddSubgroup A} (hle : H ≤ K) (hne : H ≠ K) :
    2 * Nat.card H ≤ Nat.card K := by
  obtain ⟨n, hn⟩ := AddSubgroup.card_dvd_of_le hle
  have hlt : Nat.card H < Nat.card K :=
    lt_of_not_ge fun h => hne (AddSubgroup.eq_of_le_of_card_ge hle h)
  have hn2 : 2 ≤ n := by
    by_contra! hh
    have := Nat.mul_le_mul_left (Nat.card H) (show n ≤ 1 by omega)
    omega
  rw [hn, mul_comm]
  exact Nat.mul_le_mul_left _ hn2

-- Maximize the size while paying for each pair by a doubling, allowing padding to four.
private lemma small_span [Fintype A] [DecidableEq A] {S : Finset A} (hs : Block S) (hsize : 8 ≤ S.card)
    {d : ℕ} (hd : 4 ≤ d) (hb : Nat.card (gen S) < 2 ^ (d + 1)) :
    ∃ P ⊆ S, Block P ∧ 8 ≤ P.card ∧ P.card ≤ 2 * d ∧ gen P = gen S := by
  classical
  let good (P : Finset A) := Block P ∧
    (2 ^ (P.card / 2) ≤ Nat.card (gen P) ∨ (gen P = gen S ∧ P.card ≤ 8))
  let C := S.powerset.filter good
  have he : ∅ ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      ⟨by simp, by simp⟩, Or.inl ?_⟩
    rw [Finset.card_empty, Nat.zero_div, pow_zero]
    exact Nat.succ_le_of_lt Nat.card_pos
  obtain ⟨P, hP, hm⟩ := Finset.exists_max_image C Finset.card ⟨∅, he⟩
  obtain ⟨hp, hpB, hpG⟩ := Finset.mem_filter.mp hP
  have sub := Finset.mem_powerset.mp hp
  have add (x : A) (hx : x ∈ S \ P) :
      ∃ R ⊆ S, Block R ∧ R.card = P.card + 2 ∧ gen P ≤ gen R ∧ x ∈ gen R := by
    obtain ⟨T, ht, hxt, htB, hn⟩ := pair_in (hs.diff hpB sub) hx
    have hdis : Disjoint P T := Finset.disjoint_sdiff.mono_right ht
    exact ⟨P ∪ T, Finset.union_subset sub (ht.trans Finset.sdiff_subset), hpB.join htB hdis,
      by rw [Finset.card_union_of_disjoint hdis, hn], gen_mono Finset.subset_union_left,
      mem_gen (Finset.mem_union_right _ hxt)⟩
  have stop (R : Finset A) (hr : R ⊆ S) (hR : good R) (hn : R.card = P.card + 2) : False := by
    have hmR : R.card ≤ P.card := hm R (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hr, hR⟩)
    omega
  have eq : gen P = gen S := by
    refine le_antisymm (gen_mono sub) ((AddSubgroup.closure_le _).mpr ?_)
    intro x hx
    by_contra h
    obtain ⟨R, hr, hR, hn, le, hxR⟩ := add x
      (Finset.mem_sdiff.mpr ⟨hx, fun hxP => h (mem_gen hxP)⟩)
    have dbl := double_card le (fun e => h (e.symm ▸ hxR))
    refine stop R hr ?_ hn
    refine ⟨hR, Or.inl ?_⟩
    rw [show R.card / 2 = P.card / 2 + 1 by omega, pow_succ, mul_comm]
    rcases hpG with b | ⟨e, _⟩
    · exact (Nat.mul_le_mul_left 2 b).trans dbl
    · exact (h (e.symm ▸ mem_gen (S := S) hx)).elim
  refine ⟨P, sub, hpB, ?_, ?_, eq⟩
  · by_contra! h
    have hne : (S \ P).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset sub]; omega)
    obtain ⟨x, hx⟩ := hne
    obtain ⟨R, hr, hR, hn, le, _⟩ := add x hx
    have := hpB.2
    exact stop R hr ⟨hR, Or.inr ⟨le_antisymm (gen_mono hr) (eq ▸ le), by omega⟩⟩ hn
  · rcases hpG with b | ⟨_, b⟩
    · rw [eq] at b
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (b.trans_lt hb)
      have := hpB.2
      omega
    · omega

private lemma sparse_bound [Fintype A] [DecidableEq A] (d : ℕ) (hd : 3 ≤ d) {S : Finset A}
    (hs : Block S) (hb : Nat.card (gen S) < 2 ^ (d + 1))
    (ht : ∀ P Q, ¬ Twin S P Q) : S.card ≤ 2 + d * (d + 1) := by
  induction d generalizing S with
  | zero => omega
  | succ d ih =>
    by_cases h : 3 ≤ d
    · have hmul : 12 ≤ d * (d + 1) :=
        Nat.mul_le_mul h (show 4 ≤ d + 1 by omega)
      rw [show (d + 1) * (d + 1 + 1) = d * (d + 1) + 2 * (d + 1) by ring]
      by_cases hsize : 8 ≤ S.card
      · obtain ⟨P, hp, hpB, h8, hn, he⟩ := small_span hs hsize (by omega) hb
        let Q := S \ P
        have hq : Q ⊆ S := Finset.sdiff_subset
        have hqB : Block Q := hs.diff hpB hp
        have hc : Q.card = S.card - P.card := Finset.card_sdiff_of_subset hp
        by_cases hq8 : 8 ≤ Q.card
        · have ne : gen Q ≠ gen S := fun e =>
            ht P Q ⟨hp, hq, Finset.disjoint_sdiff, hpB, hqB, h8, hq8, he.trans e.symm⟩
          have db := double_card (gen_mono hq) ne
          rw [pow_succ] at hb
          have hi := ih h hqB (by omega) (by
            rintro X Y ⟨hx, hy, rest⟩
            exact ht X Y ⟨hx.trans hq, hy.trans hq, rest⟩)
          omega
        · omega
      · omega
    · have le : S.card ≤ Nat.card (gen S) := by
        let f : ↥S → ↥(gen S) := fun x => ⟨x, mem_gen x.property⟩
        have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun y : ↥(gen S) => (y : A)) e)
        simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
          Nat.card_le_card_of_injective f inj
      have := hs.2
      obtain rfl : d = 2 := by omega
      norm_num at hb ⊢
      omega

private lemma max_twin {S : Finset A} (ht : ∃ P Q, Twin S P Q) :
    ∃ P Q, Twin S P Q ∧ ∀ X Y, Twin S X Y → X.card + Y.card ≤ P.card + Q.card := by
  classical
  let C := (S.powerset ×ˢ S.powerset).filter fun t => Twin S t.1 t.2
  have mem (P Q) (h : Twin S P Q) : (P, Q) ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr h.1,
      Finset.mem_powerset.mpr h.2.1⟩, h⟩
  obtain ⟨X, Y, h⟩ := ht
  obtain ⟨⟨P, Q⟩, hp, hm⟩ := Finset.exists_max_image C (fun t => t.1.card + t.2.card)
    ⟨(X, Y), mem X Y h⟩
  exact ⟨P, Q, (Finset.mem_filter.mp hp).2, fun U V hu => hm _ (mem U V hu)⟩

private lemma rigidity [DecidableEq A] {S P Q : Finset A} (ht : Twin S P Q)
    (hm : ∀ X Y, Twin S X Y → X.card + Y.card ≤ P.card + Q.card)
    (X Y : Finset A) (hx : X ⊆ S \ (P ∪ Q)) (hy : Y ⊆ S \ (P ∪ Q))
    (d : Disjoint X Y) (bx : Block X) (by' : Block Y)
    (eq : gen P ⊔ gen X = gen P ⊔ gen Y) : X = ∅ ∧ Y = ∅ := by
  obtain ⟨hp, hq, hd, bp, bq, np, nq, he⟩ := ht
  have dx : Disjoint (P ∪ Q) X := Finset.disjoint_sdiff.mono_right hx
  have dy : Disjoint (P ∪ Q) Y := Finset.disjoint_sdiff.mono_right hy
  obtain ⟨px, qx⟩ := Finset.disjoint_union_left.mp dx
  obtain ⟨py, qy⟩ := Finset.disjoint_union_left.mp dy
  have hpx := Finset.card_union_of_disjoint px
  have hqy := Finset.card_union_of_disjoint qy
  have big : Twin S (P ∪ X) (Q ∪ Y) := by
    refine ⟨Finset.union_subset hp (hx.trans Finset.sdiff_subset),
      Finset.union_subset hq (hy.trans Finset.sdiff_subset), ?_, bp.join bx px,
      bq.join by' qy, by omega, by omega, ?_⟩
    · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hd, py⟩,
        Finset.disjoint_union_right.mpr ⟨qx.symm, d⟩⟩
    · rw [gen_union, gen_union, ← he, eq]
  have := hm _ _ big
  rw [← Finset.card_eq_zero, ← Finset.card_eq_zero]
  omega

-- Pull back the generators to their common subgroup, with any enumeration of it.
private lemma restrict_gen {R : Finset A} {H : AddSubgroup A} (he : gen R = H)
    {T : Finset ↥H} (ht : ∀ x : ↥H, x ∈ T ↔ (x : A) ∈ R) :
    T.card = R.card ∧ gen T = ⊤ := by
  have inc (x : A) (hx : x ∈ R) : x ∈ H := he ▸ mem_gen hx
  constructor
  · refine Finset.card_bij (fun x _ => (x : A)) (fun x hx => (ht x).mp hx)
      (fun _ _ _ _ e => Subtype.ext e) ?_
    exact fun y hy => ⟨⟨y, inc y hy⟩, (ht _).mpr hy, rfl⟩
  · have le : gen R ≤ (gen T).map H.subtype := by
      apply (AddSubgroup.closure_le _).mpr
      intro y hy
      exact ⟨⟨y, inc y hy⟩, mem_gen ((ht _).mpr hy), rfl⟩
    apply top_unique
    intro x _
    have hx : (x : A) ∈ gen R := by rw [he]; exact x.property
    obtain ⟨y, hy, eq⟩ := AddSubgroup.mem_map.mp (le hx)
    exact (show y = x from Subtype.ext eq) ▸ hy

private def Goal (k : ℕ) : Prop :=
  ∀ (B : Type) [AddCommGroup B] [Fintype B] [DecidableEq B] (T : Finset B),
    4 ≤ k → 2 * k + 1 ≤ Fintype.card B → (0 : B) ∉ T →
    (∀ x ∈ T, -x ∈ T) → T.card = 2 * k → (cayley T).Connected → HD T k

private lemma smaller [Fintype A] [DecidableEq A] {k : ℕ} (ih : ∀ n < k, Goal n)
    {P : Finset A} (b : Block P) (h0 : (0 : A) ∉ P)
    (hp : 8 ≤ P.card) (hlt : P.card < 2 * k) (hg : gen P = ⊤) : HD P (P.card / 2) := by
  have hc := b.2
  have ho := order_bound h0
  exact ih _ (by omega) A P (by omega) (by omega) h0 b.1 hc (gen_connected h0 b.1 hg)

private lemma local_hd [DecidableEq A] {k : ℕ} (ih : ∀ n < k, Goal n)
    {R : Finset A} (b : Block R) (h0 : (0 : A) ∉ R)
    (hr : 8 ≤ R.card) (hlt : R.card < 2 * k) {H : AddSubgroup A} (he : gen R = H)
    [Fintype ↥H] (T : Finset ↥H) (ht : ∀ x : ↥H, x ∈ T ↔ (x : A) ∈ R) :
    HD T (R.card / 2) := by
  obtain ⟨hc, hg⟩ := restrict_gen he ht
  have bt : Block T := by
    refine ⟨fun x hx => (ht _).mpr (b.1 _ ((ht x).mp hx)), ?_⟩
    rw [hc]
    exact b.2
  have ht0 : (0 : ↥H) ∉ T := fun h => h0 ((ht _).mp h)
  rw [← hc]
  exact smaller ih bt ht0 (by omega) (by omega) hg

private lemma reduce (h₁ : H1) (h₂ : H2) (h₃ : H3) (k : ℕ)
    (ih : ∀ n < k, Goal n) : Goal k := by
  intro B _ _ _ S hk ho h0 hs hc hconn
  have bs : Block S := ⟨hs, by omega⟩
  by_cases ht : ∃ P Q, Twin S P Q
  · obtain ⟨P, Q, hpq, hm⟩ := max_twin ht
    have rig := rigidity hpq hm
    obtain ⟨hp, hq, hd, bp, bq, np, nq, he⟩ := hpq
    have sub := Finset.union_subset hp hq
    let E := S \ (P ∪ Q)
    have be : Block E := bs.diff (bp.join bq hd) sub
    have cnt : E.card = S.card - (P.card + Q.card) := by
      rw [show E = S \ (P ∪ Q) from rfl, Finset.card_sdiff_of_subset sub,
        Finset.card_union_of_disjoint hd]
    have le := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint hd] at le
    have hp0 : (0 : B) ∉ P := fun h => h0 (hp h)
    have hq0 : (0 : B) ∉ Q := fun h => h0 (hq h)
    have full (h : E = ∅) : P ∪ Q = S := by
      apply Finset.eq_of_subset_of_card_le sub
      rw [Finset.card_union_of_disjoint hd]
      have : E.card = 0 := Finset.card_eq_zero.mpr h
      omega
    by_cases top : gen P = ⊤
    · have empty : Block (∅ : Finset B) := ⟨by simp, by simp⟩
      have hz : E = ∅ := (rig E ∅ (Finset.Subset.refl _) (Finset.empty_subset _)
        (by simp) be empty (by rw [top, top_sup_eq, top_sup_eq])).1
      have hu := full hz
      have dp := smaller ih bp hp0 np (by omega) top
      have dq := smaller ih bq hq0 nq (by omega) (he.symm.trans top)
      have sum := hd_union bp bq (by rwa [hu]) hd dp dq
      have hcount := Finset.card_union_of_disjoint hd
      rw [hu] at hcount
      have := bp.2
      have := bq.2
      rw [hu, show P.card / 2 + Q.card / 2 = k by omega] at sum
      exact sum
    · have hn : E.card ≠ 0 := by
        intro h
        have g := connected_gen h0 hs hconn
        rw [← full (Finset.card_eq_zero.mp h), gen_union, ← he, sup_idem] at g
        exact top g
      have loc : ∀ R : Finset B, R = P ∨ R = Q → ∀ [Fintype ↥(gen P)]
          (T : Finset ↥(gen P)), (∀ x : ↥(gen P), x ∈ T ↔ (x : B) ∈ R) →
          HD T (R.card / 2) := by
        rintro R (rfl | rfl) _ T hT
        · exact local_hd ih bp hp0 np (by omega) rfl T hT
        · exact local_hd ih bq hq0 nq (by omega) he.symm T hT
      by_cases h2 : E.card = 2
      · exact h₂ B S k hk ho h0 hs hc hconn P Q hp hq hd bp bq np nq he top h2 be rig loc
      · have := be.2
        have h4 : 4 ≤ E.card := by omega
        exact h₃ B S k hk ho h0 hs hc hconn P Q hp hq hd bp bq np nq he top h4 be rig loc
  · have no : ∀ P Q, ¬ Twin S P Q := fun P Q h => ht ⟨P, Q, h⟩
    let d := Nat.log 2 (Fintype.card B)
    have h3 : 3 ≤ d := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr
      (by norm_num; omega)
    have hb : Nat.card (gen S) < 2 ^ (d + 1) := by
      have le := Nat.card_le_card_of_injective (gen S).subtype (gen S).subtype_injective
      rw [Nat.card_eq_fintype_card (α := B)] at le
      exact le.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
    have b := sparse_bound d h3 bs hb no
    have bound : k ≤ 1 + d * (d + 1) / 2 := by omega
    exact h₁ B S k hk ho h0 hs hc hconn bound no

theorem main : H1 → H2 → H3 → OMA.R_alspach_hamilton_decomposition_abelian_cayley_R3.H2 := by
  intro h₁ h₂ h₃ A _ _ _ S k
  have all : ∀ n, Goal n := fun n => Nat.strong_induction_on n (reduce h₁ h₂ h₃)
  exact all k A S

end OMA.R_alspach_hamilton_decomposition_abelian_cayley_R3_H2_R1
