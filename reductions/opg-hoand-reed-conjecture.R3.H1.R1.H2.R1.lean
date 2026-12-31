import OMAReductions.R_opg_hoand_reed_conjecture_R3_H1_R1

/-!
Credit: @qixingyiguan
The overlap condition excludes digons. Count arcs twice, first on V
and then on an out-neighborhood, to restrict the remaining density.
-/
namespace OMA.R_opg_hoand_reed_conjecture_R3_H1_R1_H2_R1
open OMA.S_opg_hoand_reed_conjecture

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ), 10 < Fintype.card V → (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
    (∀ S : Finset V, S.Nonempty → S.card < Fintype.card V →
      ∃ v ∈ S, (S.filter fun w => G.Adj v w).card < k) →
    (∀ (S T : Finset V) (r s : ℕ), S.Nonempty → T.Nonempty →
      0 < r → 0 < s → r + s = k →
      (∀ v ∈ S, r ≤ (S.filter fun w => G.Adj v w).card) →
      (∀ v ∈ T, s ≤ (T.filter fun w => G.Adj v w).card) →
      2 ≤ ((S : Set V) ∩ (T : Set V)).ncard) →
    (¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    ((∀ x y, G.Adj x y → ¬ G.Adj y x) ∧ 5 * k + 3 ≤ 2 * Fintype.card V)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ), 10 < Fintype.card V → (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
    (∀ S : Finset V, S.Nonempty → S.card < Fintype.card V →
      ∃ v ∈ S, (S.filter fun w => G.Adj v w).card < k) →
    (∀ (S T : Finset V) (r s : ℕ), S.Nonempty → T.Nonempty →
      0 < r → 0 < s → r + s = k →
      (∀ v ∈ S, r ≤ (S.filter fun w => G.Adj v w).card) →
      (∀ v ∈ T, s ≤ (T.filter fun w => G.Adj v w).card) →
      2 ≤ ((S : Set V) ∩ (T : Set V)).ncard) →
    (¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    ((∀ x y, G.Adj x y → ¬ G.Adj y x) ∧ 5 * k + 3 ≤ 2 * Fintype.card V) →
    ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1

theorem balanced {V : Type} (G : Digraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS : S.Nonempty) :
    ∃ x ∈ S, (S.filter fun y => G.Adj x y).card ≤ (S.filter fun y => G.Adj y x).card := by
  by_contra! h
  have eq := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := S) (t := S) G.Adj
  exact (Finset.sum_lt_sum_of_nonempty hS h).ne eq.symm

theorem restriction : H1 := by
  classical
  intro V _ _ G _ k size loop deg small overlap tri
  have orient : ∀ x y, G.Adj x y → ¬ G.Adj y x := by
    intro a b ab ba
    have ne : b ≠ a := fun e => loop a (e ▸ ab)
    let S : Finset V := {a,b}
    let T := Finset.univ.erase a
    have hs : S.Nonempty := ⟨a, by simp [S]⟩
    have ht : T.Nonempty := ⟨b, by simp [T, ne]⟩
    have ds : ∀ x ∈ S, 1 ≤ (S.filter fun y => G.Adj x y).card := by
      intro x hx
      apply Finset.card_pos.mpr
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨b, Finset.mem_filter.mpr ⟨by simp [S], ab⟩⟩
      · exact ⟨a, Finset.mem_filter.mpr ⟨by simp [S], ba⟩⟩
    have sc : S.card ≤ 2 := Finset.card_le_two
    obtain ⟨z, hz, low⟩ := small S hs (by omega)
    have hk := (ds z hz).trans_lt low
    have dt : ∀ x ∈ T, k-1 ≤ (T.filter fun y => G.Adj x y).card := by
      intro x _
      let A := T.filter fun y => G.Adj x y
      have sub : (Finset.univ.filter fun y => G.Adj x y) ⊆ insert a A := by
        intro y hy
        obtain ⟨yu, xy⟩ := Finset.mem_filter.mp hy
        by_cases h : y = a
        · exact Finset.mem_insert.mpr (.inl h)
        · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨h, yu⟩, xy⟩))
      have dx : k ≤ A.card + 1 :=
        (deg x).trans ((Finset.card_le_card sub).trans (Finset.card_insert_le a A))
      change k - 1 ≤ A.card
      omega
    have only (x : V) (hx : x ∈ (S : Set V) ∩ (T : Set V)) : x = b := by
      have xs : x ∈ S := hx.1
      have xt : x ∈ T := hx.2
      simp [S] at xs
      exact xs.resolve_left (Finset.mem_erase.mp xt).1
    have cut : ((S : Set V) ∩ (T : Set V)).ncard ≤ 1 :=
      (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun {x y} hx hy =>
        (only x hx).trans (only y hy).symm
    have bad := overlap S T 1 (k-1) hs ht (by decide) (by omega) (by omega) ds dt
    omega
  refine ⟨orient, ?_⟩
  by_cases hk : k = 0
  · omega
  obtain ⟨v, _, hv⟩ := balanced G Finset.univ Finset.univ_nonempty
  let A := Finset.univ.filter fun y => G.Adj v y
  let I := Finset.univ.filter fun y => G.Adj y v
  have av : k ≤ A.card := deg v
  have iv : k ≤ I.card := av.trans hv
  obtain ⟨w, hw, hw'⟩ := balanced G A (Finset.card_pos.mp (by omega))
  have vw := (Finset.mem_filter.mp hw).2
  let B := Finset.univ.filter fun y => G.Adj w y
  let D := A.filter fun y => G.Adj y w
  have bw : k ≤ B.card := deg w
  have ab : A ∩ B = A.filter fun y => G.Adj w y := by
    ext y
    simp [B]
  have db : (A ∩ B).card ≤ D.card := by rw [ab]; exact hw'
  have no : Disjoint (A ∩ B) D := by
    apply Finset.disjoint_left.mpr
    intro y hy hd
    exact orient w y (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
      (Finset.mem_filter.mp hd).2
  have sub : insert w ((A ∩ B) ∪ D) ⊆ A := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hu
    · exact hw
    rcases Finset.mem_union.mp hu with h | h
    · exact (Finset.mem_inter.mp h).1
    · exact (Finset.mem_filter.mp h).1
  have nw : w ∉ (A ∩ B) ∪ D := by simp [B, D, loop w]
  have inner := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem nw, Finset.card_union_of_disjoint no] at inner
  have sep : Disjoint (A ∪ B) I := by
    apply Finset.disjoint_left.mpr
    intro y hy hi
    have yv := (Finset.mem_filter.mp hi).2
    rcases Finset.mem_union.mp hy with h | h
    · exact orient v y (Finset.mem_filter.mp h).2 yv
    · exact tri ⟨v,w,y,vw,(Finset.mem_filter.mp h).2,yv⟩
  have nv : v ∉ (A ∪ B) ∪ I := by simp [A, B, I, loop v, orient v w vw]
  have outer := Finset.card_le_univ (insert v ((A ∪ B) ∪ I))
  rw [Finset.card_insert_of_notMem nv, Finset.card_union_of_disjoint sep] at outer
  have count := Finset.card_union_add_card_inter A B
  omega

theorem main : H1 → H2 → OMA.R_opg_hoand_reed_conjecture_R3_H1_R1.H2 := by
  intro h1 h2 V _ _ G _ k n l d s o t
  exact h2 V G k n l d s o t (h1 V G k n l d s o t)

end OMA.R_opg_hoand_reed_conjecture_R3_H1_R1_H2_R1
