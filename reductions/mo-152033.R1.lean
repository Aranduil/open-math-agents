import OMAStatements.S_mo_152033
import Mathlib
-- Credit: @iKzN with OpenAI Codex
-- Source: MathOverflow 152033. The public problem notes also discuss
-- applying Tutte after fixing two matchings. Here we fix just one.

namespace OMA.R_mo_152033_R1
open OMA.S_mo_152033 SimpleGraph SimpleGraph.Subgraph
open scoped Classical

/-- Across the three pairs, no vertex can witness agreement twice.
Rotate the matchings to put a smallest agreement first. -/
private lemma rotate {n : ℕ} {G : SimpleGraph (Fin n)} (M : Fin 3 → G.Subgraph)
    (ok : IsSolution M) :
    ∃ A B C : G.Subgraph, A.IsPerfectMatching ∧ B.IsPerfectMatching ∧ C.IsPerfectMatching ∧
      (∀ e ∈ A.edgeSet, e ∈ B.edgeSet → e ∉ C.edgeSet) ∧
      3 * ({v | ∃ w, s(v,w) ∈ A.edgeSet ∩ B.edgeSet} : Set (Fin n)).ncard ≤ n := by
  let V (i j : Fin 3) : Set (Fin n) :=
    {v | ∃ w, s(v,w) ∈ (M i).edgeSet ∩ (M j).edgeSet}
  have distinct (i j k : Fin 3) (all : ∀ a : Fin 3, a = i ∨ a = j ∨ a = k)
      (e) (hi : e ∈ (M i).edgeSet) (hj : e ∈ (M j).edgeSet) (hk : e ∈ (M k).edgeSet) :
      False := by
    obtain ⟨a,ha⟩ := ok.2 e
    rcases all a with rfl | rfl | rfl
    · exact ha hi
    · exact ha hj
    · exact ha hk
  have sep (i j k : Fin 3) (all : ∀ a : Fin 3, a = i ∨ a = j ∨ a = k) :
      Disjoint (V i j) (V j k) := by
    apply Set.disjoint_left.mpr
    rintro v ⟨w,hi,hj⟩ ⟨x,hj',hk⟩
    have eq := (ok.1 j).1.eq_of_adj_left (Subgraph.mem_edgeSet.mp hj)
      (Subgraph.mem_edgeSet.mp hj')
    subst x
    exact distinct i j k all _ hi hj hk
  have a : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have b : ∀ i : Fin 3, i = 1 ∨ i = 2 ∨ i = 0 := by decide
  have c : ∀ i : Fin 3, i = 2 ∨ i = 0 ∨ i = 1 := by decide
  have dis : Disjoint (V 0 1 ∪ V 1 2) (V 2 0) :=
    Disjoint.sup_left (sep 2 0 1 c).symm (sep 1 2 0 b)
  have size := Set.ncard_le_card ((V 0 1 ∪ V 1 2) ∪ V 2 0)
  rw [Set.ncard_union_eq dis, Set.ncard_union_eq (sep 0 1 2 a), Nat.card_fin] at size
  by_cases h : 3 * (V 0 1).ncard ≤ n
  · exact ⟨_,_,_,ok.1 0,ok.1 1,ok.1 2,distinct 0 1 2 a,h⟩
  by_cases k : 3 * (V 1 2).ncard ≤ n
  · exact ⟨_,_,_,ok.1 1,ok.1 2,ok.1 0,distinct 1 2 0 b,k⟩
  have z : 3 * (V 2 0).ncard ≤ n := by omega
  exact ⟨_,_,_,ok.1 2,ok.1 0,ok.1 1,distinct 2 0 1 c,z⟩

/-- A set hits all minimal Tutte obstructions on A exactly when some
perfect matching uses only the permitted edges of A. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A X : Set (Sym2 (Fin n))),
    (∀ F, Minimal (fun Y => Y ⊆ A ∧ ∃ u, (G.deleteEdges Y).IsTutteViolator u) F →
      ¬ Disjoint F X) ↔
    ∃ B : G.Subgraph, B.IsPerfectMatching ∧ ∀ e ∈ B.edgeSet, e ∈ A → e ∈ X

/-- Search for one matching and a small inclusion-minimal transversal
of its minimal deletion obstructions, with the other side also hitting all. -/
def H2 : Prop :=
  ∃ (yes : GraphInput → Bool) (pick : ∀ p : GraphInput, p.2.Subgraph)
    (side : ∀ p : GraphInput, Set (Sym2 (Fin p.1))),
    let code := fun p : GraphInput => yes p ::
      (encodeMatrix (pick p).Adj ++ encodeMatrix (fun v w => s(v,w) ∈ side p))
    (∃ T : Turing.TM2ComputableInTime encodeGraph id code,
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        (T.time (n*n) : ℝ) ≤ C * Real.exp (ε * n)) ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v, (G.neighborSet v).ncard = 3) → (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
      let hit (A : G.Subgraph) (X : Set (Sym2 (Fin n))) :=
        ∀ F, Minimal (fun Y => Y ⊆ A.edgeSet ∧ ∃ u, (G.deleteEdges Y).IsTutteViolator u) F →
          ¬ Disjoint F X
      let valid (A : G.Subgraph) (X : Set (Sym2 (Fin n))) :=
        A.IsPerfectMatching ∧ X ⊆ A.edgeSet ∧ Minimal (hit A) X ∧ hit A (A.edgeSet \ X) ∧
        3 * ({v | ∃ w, s(v,w) ∈ X} : Set (Fin n)).ncard ≤ n
      let p : GraphInput := ⟨n,G⟩
      (yes p = true → valid (pick p) (side p)) ∧ (yes p = false → ¬ ∃ A X, valid A X)

/-- Postprocessing for arbitrary subexponential routines on graph inputs.
Copy the first matrix and independently find two perfect matchings
subject to opposite restrictions on its edges. -/
def H3 : Prop :=
  ∀ (yes : GraphInput → Bool) (pick : ∀ p : GraphInput, p.2.Subgraph)
    (side : ∀ p : GraphInput, Set (Sym2 (Fin p.1))),
    let code := fun p : GraphInput => yes p ::
      (encodeMatrix (pick p).Adj ++ encodeMatrix (fun v w => s(v,w) ∈ side p))
    (∃ T : Turing.TM2ComputableInTime encodeGraph id code,
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        (T.time (n*n) : ℝ) ≤ C * Real.exp (ε * n)) →
    ∃ (solve : GraphInput → List Bool) (T : Turing.TM2ComputableInTime encodeGraph id solve),
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        (T.time (n*n) : ℝ) ≤ C * Real.exp (ε * n)) ∧
      ∀ p : GraphInput,
        let uses (Y : Set (Sym2 (Fin p.1))) (M : p.2.Subgraph) :=
          M.IsPerfectMatching ∧ ∀ e ∈ M.edgeSet, e ∈ (pick p).edgeSet → e ∈ Y
        let Z := (pick p).edgeSet \ side p
        (yes p = false → solve p = [false]) ∧
        (yes p = true → (∃ B, uses (side p) B) → (∃ C, uses Z C) →
          ∃ B C, uses (side p) B ∧ uses Z C ∧
            solve p = true :: encodeMatchings ![pick p,B,C])

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_152033.main := by
  rintro blockers ⟨yes,pick,side,alg⟩ finish
  obtain ⟨fast,search⟩ := alg
  obtain ⟨solve,T,time,answer⟩ := finish yes pick side fast
  refine ⟨solve,T,time,?_⟩
  intro n G cubic free
  let p : GraphInput := ⟨n,G⟩
  obtain ⟨found,absent⟩ := search n G cubic free
  obtain ⟨no,make⟩ := answer p
  cases flag : yes p with
  | false =>
    refine Or.inl ⟨no flag,?_⟩
    rintro ⟨M,ok⟩
    apply absent flag
    obtain ⟨A,B,C,ha,hb,hc,separate,bound⟩ := rotate M ok
    let hit (X : Set (Sym2 (Fin n))) :=
      ∀ F, Minimal (fun Y => Y ⊆ A.edgeSet ∧ ∃ u, (G.deleteEdges Y).IsTutteViolator u) F →
        ¬ Disjoint F X
    have big : hit (A.edgeSet ∩ B.edgeSet) :=
      (blockers n G _ _).mpr ⟨B,hb,fun _ b a => ⟨a,b⟩⟩
    obtain ⟨X,sub,small⟩ := Finite.exists_le_minimal (p := hit) big
    refine ⟨A,X,ha,fun _ hx => (sub hx).1,small,?_,?_⟩
    · apply (blockers n G _ _).mpr
      exact ⟨C,hc,fun e c a => ⟨a,fun x => separate e a (sub x).2 c⟩⟩
    · refine le_trans (Nat.mul_le_mul_left 3 (Set.ncard_le_ncard ?_)) bound
      rintro v ⟨w,hw⟩
      exact ⟨w,sub hw⟩
  | true =>
    obtain ⟨ha,_,small,other,_⟩ := found flag
    obtain ⟨B,C,hb,hc,out⟩ := make flag
      ((blockers n G _ _).mp small.1) ((blockers n G _ _).mp other)
    refine Or.inr ⟨![pick p,B,C],⟨?_,?_⟩,out⟩
    · intro i
      fin_cases i
      · exact ha
      · exact hb.1
      · exact hc.1
    · intro e
      by_cases a : e ∈ (pick p).edgeSet
      · by_cases b : e ∈ B.edgeSet
        · exact ⟨2,fun c => (hc.2 e c a).2 (hb.2 e b a)⟩
        · exact ⟨1,b⟩
      · exact ⟨0,a⟩

end OMA.R_mo_152033_R1
