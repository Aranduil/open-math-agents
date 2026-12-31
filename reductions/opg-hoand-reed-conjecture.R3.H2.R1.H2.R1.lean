import OMAReductions.R_opg_hoand_reed_conjecture_R3_H2_R1

/-!
A forced common predecessor at every edge of every directed triangle.
Credit: @qixingyiguan
The overlap condition of the parent reduction rules out minimum outdegree
k-1 after deleting both ends of the edge. H1 is proved below.
-/
namespace OMA.R_opg_hoand_reed_conjecture_R3_H2_R1_H2_R1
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
    (∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
      ∃ x, x ≠ a ∧ x ≠ b ∧ G.Adj x a ∧ G.Adj x b ∧ outdegree G x = k)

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
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
      ∃ x, x ≠ a ∧ x ≠ b ∧ G.Adj x a ∧ G.Adj x b ∧ outdegree G x = k) →
    ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1

theorem forced : H1 := by
  classical
  intro V _ _ G _ k size loop deg small overlap a b c ab bc ca
  have cb : c ≠ b := fun e => loop b (e ▸ bc)
  have ac : a ≠ c := fun e => loop c (e ▸ ca)
  let S : Finset V := {a, b, c}
  let T : Finset V := Finset.univ \ {a, b}
  have hs : S.Nonempty := ⟨a, by simp [S]⟩
  have ht : T.Nonempty := ⟨c, by simp [T, ac.symm, cb]⟩
  have ds : ∀ v ∈ S, 1 ≤ (S.filter fun w => G.Adj v w).card := by
    intro v hv
    apply Finset.card_pos.mpr
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨b, Finset.mem_filter.mpr ⟨by simp [S], ab⟩⟩
    · exact ⟨c, Finset.mem_filter.mpr ⟨by simp [S], bc⟩⟩
    · exact ⟨a, Finset.mem_filter.mpr ⟨by simp [S], ca⟩⟩
  have sc : S.card ≤ 3 :=
    (Finset.card_insert_le a {b, c}).trans (Nat.add_le_add_right Finset.card_le_two 1)
  obtain ⟨v, hv, hvk⟩ := small S hs (by omega)
  have hk : 1 < k := (ds v hv).trans_lt hvk
  have only (z : V) (hz : z ∈ (S : Set V) ∩ (T : Set V)) : z = c := by
    obtain ⟨hzs, hzt⟩ := hz
    change z ∈ S at hzs
    change z ∈ T at hzt
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hzs
    simp [T] at hzt
    exact (hzs.resolve_left hzt.1).resolve_left hzt.2
  have cut : ((S : Set V) ∩ (T : Set V)).ncard ≤ 1 :=
    (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun {x y} hx hy =>
      (only x hx).trans (only y hy).symm
  have fail : ¬ ∀ x ∈ T, k - 1 ≤ (T.filter fun w => G.Adj x w).card := by
    intro dt
    have bad := overlap S T 1 (k-1) hs ht (by decide) (by omega) (by omega) ds dt
    omega
  push Not at fail
  obtain ⟨x, hx, low⟩ := fail
  have hx' : x ≠ a ∧ x ≠ b := by simpa [T] using hx
  let U := T.filter fun w => G.Adj x w
  let B := ({a,b} : Finset V).filter fun w => G.Adj x w
  have sub : (Finset.univ.filter fun w => G.Adj x w) ⊆ U ∪ B := by
    intro w hw
    obtain ⟨hu, he⟩ := Finset.mem_filter.mp hw
    apply Finset.mem_union.mpr
    by_cases h : w ∈ ({a,b} : Finset V)
    · exact Or.inr (Finset.mem_filter.mpr ⟨h, he⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hu, h⟩, he⟩)
  have bound : outdegree G x ≤ U.card + B.card :=
    (Finset.card_le_card sub).trans (Finset.card_union_le U B)
  change U.card < k - 1 at low
  have dx := deg x
  have bs : B ⊆ ({a,b} : Finset V) := Finset.filter_subset _ _
  have bc' := Finset.card_le_card bs
  have pair : ({a,b} : Finset V).card ≤ 2 := Finset.card_le_two
  have beq := Finset.eq_of_subset_of_card_le bs (by omega)
  have edge (y : V) (hy : y ∈ ({a,b} : Finset V)) : G.Adj x y :=
    (Finset.mem_filter.mp (show y ∈ B by rwa [beq])).2
  exact ⟨x, hx'.1, hx'.2, edge a (by simp), edge b (by simp), by omega⟩

theorem main : H1 → H2 → OMA.R_opg_hoand_reed_conjecture_R3_H2_R1.H2 := by
  intro h1 h2 V _ _ G _ k size loop deg small overlap tri
  exact h2 V G k size loop deg small overlap tri (h1 V G k size loop deg small overlap)

end OMA.R_opg_hoand_reed_conjecture_R3_H2_R1_H2_R1
