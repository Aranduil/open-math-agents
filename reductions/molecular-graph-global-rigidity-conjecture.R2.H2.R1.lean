import OMAReductions.R_molecular_graph_global_rigidity_conjecture_R2

/- In the no-order case of @EHRobinson, the partition tests need only
be proved for quotients in which every proper group of at least two
parts spans strictly fewer than 6(k-1)/5 crossing edges. -/
namespace OMA.R_molecular_graph_global_rigidity_conjecture_R2_H2_R1
open OMA.S_molecular_graph_global_rigidity_conjecture
open Finset
open scoped Classical

/-- Vertex connectivity obstruction. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 5 ≤ n → (∀ v, 2 ≤ G.degree v) →
    (¬ ∃ σ : Fin n ≃ Fin n,
      (∀ i j : Fin n, i.val < 4 → j.val < 4 → i ≠ j → (square G).Adj (σ i) (σ j)) ∧
      ∀ i : Fin n, 4 ≤ i.val →
        3 ≤ (Finset.univ.filter fun j => j < i ∧ (square G).Adj (σ i) (σ j)).card) →
    IsGloballyRigid (square G) → IsFourConnected (square G)

/-- Necessity only for partitions with sparse proper subfamilies. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 5 ≤ n → (∀ v, 2 ≤ G.degree v) →
    (¬ ∃ σ : Fin n ≃ Fin n,
      (∀ i j : Fin n, i.val < 4 → j.val < 4 → i ≠ j → (square G).Adj (σ i) (σ j)) ∧
      ∀ i : Fin n, 4 ≤ i.val →
        3 ≤ (Finset.univ.filter fun j => j < i ∧ (square G).Adj (σ i) (σ j)).card) →
    IsGloballyRigid (square G) → IsFourConnected (square G) →
    ∀ P : Finpartition (univ : Finset (Fin n)), 2 ≤ P.parts.card →
      (∀ T ⊆ P.parts, 2 ≤ T.card → T.card < P.parts.card →
        5 * ((G.edgeFinset.filter fun e => ¬ ∃ X ∈ P.parts, ∀ v ∈ e, v ∈ X).filter
          fun e => ∀ v ∈ e, v ∈ T.biUnion id).card + 6 < 6 * T.card) →
      6 * P.parts.card ≤ 5 * crossingEdges G P + 5

/-- Sufficiency only needs to recover distances not measured in the square. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 5 ≤ n → (∀ v, 2 ≤ G.degree v) →
    (¬ ∃ σ : Fin n ≃ Fin n,
      (∀ i j : Fin n, i.val < 4 → j.val < 4 → i ≠ j → (square G).Adj (σ i) (σ j)) ∧
      ∀ i : Fin n, 4 ≤ i.val →
        3 ≤ (Finset.univ.filter fun j => j < i ∧ (square G).Adj (σ i) (σ j)).card) →
    IsFourConnected (square G) → IsHighlyTreeConnected G →
    ∀ p q : Fin n → EuclideanSpace ℝ (Fin 3), IsGeneric p →
      (∀ u v, (square G).Adj u v → dist (q u) (q v) = dist (p u) (p v)) →
      ∀ u v, u ≠ v → ¬ (square G).Adj u v → dist (q u) (q v) = dist (p u) (p v)

variable {n : ℕ}

lemma contract (P : Finpartition (univ : Finset (Fin n))) (T : Finset (Finset (Fin n)))
    (sub : T ⊆ P.parts) (pos : 2 ≤ T.card) :
    ∃ Q : Finpartition (univ : Finset (Fin n)),
      Q.parts = insert (T.biUnion id) (P.parts \ T) ∧
      Q.parts.card = P.parts.card - T.card + 1 := by
  let U := T.biUnion id
  let R := insert U (P.parts \ T)
  have sep (X) (hx : X ∈ P.parts \ T) (v) (h : v ∈ X) : v ∉ U := by
    intro hv
    obtain ⟨Y,hy,vy⟩ := mem_biUnion.mp hv
    exact (mem_sdiff.mp hx).2 ((P.eq_of_mem_parts (mem_sdiff.mp hx).1 (sub hy) h vy) ▸ hy)
  obtain ⟨B,hb⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨b,bb⟩ := P.nonempty_of_mem_parts (sub hb)
  have bu : b ∈ U := mem_biUnion.mpr ⟨B,hb,bb⟩
  have fresh : U ∉ P.parts \ T := fun h => sep U h b bu bu
  have ne : ∅ ∉ R := by
    intro h
    rcases mem_insert.mp h with e|old
    · exact (show U.Nonempty from ⟨b,bu⟩).ne_empty e.symm
    · exact P.empty_notMem_parts (mem_sdiff.mp old).1
  have uniq (v) (hv : v ∈ (univ : Finset (Fin n))) : ∃! X ∈ R, v ∈ X := by
    by_cases h : v ∈ U
    · refine ⟨U,⟨mem_insert_self _ _,h⟩,?_⟩
      rintro X ⟨hx,vx⟩
      exact (mem_insert.mp hx).resolve_right (fun old => sep X old v vx h)
    obtain ⟨X,hx,vx⟩ := P.exists_mem hv
    have out : X ∉ T := fun xt => h (mem_biUnion.mpr ⟨X,xt,vx⟩)
    refine ⟨X,⟨mem_insert_of_mem (mem_sdiff.mpr ⟨hx,out⟩),vx⟩,?_⟩
    rintro Y ⟨hy,vy⟩
    rcases mem_insert.mp hy with rfl|old
    · exact (h vy).elim
    · exact P.eq_of_mem_parts (mem_sdiff.mp old).1 hx vy vx
  refine ⟨Finpartition.ofExistsUnique R (fun _ _ => subset_univ _) uniq ne,rfl,?_⟩
  change (insert U (P.parts \ T)).card = _
  rw [card_insert_of_notMem fresh,card_sdiff_of_subset sub]

lemma tests (G : SimpleGraph (Fin n)) (small :
    ∀ P : Finpartition (univ : Finset (Fin n)), 2 ≤ P.parts.card →
      (∀ T ⊆ P.parts, 2 ≤ T.card → T.card < P.parts.card →
        5 * ((G.edgeFinset.filter fun e => ¬ ∃ X ∈ P.parts, ∀ v ∈ e, v ∈ X).filter
          fun e => ∀ v ∈ e, v ∈ T.biUnion id).card + 6 < 6 * T.card) →
      6 * P.parts.card ≤ 5 * crossingEdges G P + 5) :
    IsHighlyTreeConnected G := by
  have aux (k : ℕ) : ∀ P : Finpartition (univ : Finset (Fin n)), P.parts.card = k →
      2 ≤ P.parts.card → 6 * P.parts.card ≤ 5 * crossingEdges G P + 5 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro P eq hp
      by_contra bad
      have fail := mt (small P hp) bad
      simp only [not_forall,_root_.not_imp,not_lt] at fail
      obtain ⟨T,sub,two,lt,dense⟩ := fail
      obtain ⟨Q,parts,size⟩ := contract P T sub two
      have lower := ih Q.parts.card (by omega) Q rfl (by omega)
      let C := fun A : Finpartition (univ : Finset (Fin n)) =>
        G.edgeFinset.filter fun e => ¬ ∃ X ∈ A.parts, ∀ v ∈ e, v ∈ X
      let D := (C P).filter fun e => ∀ v ∈ e, v ∈ T.biUnion id
      have union : T.biUnion id ∈ Q.parts := by rw [parts]; exact mem_insert_self _ _
      have inc : C Q ⊆ C P \ D := by
        intro e he
        obtain ⟨edge,nq⟩ := mem_filter.mp he
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨edge,?_⟩,?_⟩
        · rintro ⟨X,hx,inside⟩
          by_cases xt : X ∈ T
          · exact nq ⟨_,union,fun v hv => mem_biUnion.mpr ⟨X,xt,inside v hv⟩⟩
          · exact nq ⟨X,by rw [parts]; exact mem_insert_of_mem (mem_sdiff.mpr ⟨hx,xt⟩),inside⟩
        · intro hd
          exact nq ⟨_,union,(mem_filter.mp hd).2⟩
      have ds : D ⊆ C P := filter_subset _ _
      have count := card_le_card inc
      rw [card_sdiff_of_subset ds] at count
      have cap := card_le_card ds
      change 6 * T.card ≤ 5 * D.card + 6 at dense
      change 6 * Q.parts.card ≤ 5 * (C Q).card + 5 at lower
      change ¬ 6 * P.parts.card ≤ 5 * (C P).card + 5 at bad
      omega
  exact fun P => aux _ P rfl

theorem main : H1 → H2 → H3 → OMA.R_molecular_graph_global_rigidity_conjecture_R2.H2 := by
  intro h₁ h₂ h₃ n G hn hd no
  constructor
  · intro rigid
    have conn := h₁ n G hn hd no rigid
    exact ⟨conn,tests G (h₂ n G hn hd no rigid conn)⟩
  · rintro ⟨conn,tree⟩ p q gen same u v
    by_cases e : u = v
    · simp [e]
    by_cases adj : (square G).Adj u v
    · exact same u v adj
    exact h₃ n G hn hd no conn tree p q gen same u v e adj

end OMA.R_molecular_graph_global_rigidity_conjecture_R2_H2_R1


