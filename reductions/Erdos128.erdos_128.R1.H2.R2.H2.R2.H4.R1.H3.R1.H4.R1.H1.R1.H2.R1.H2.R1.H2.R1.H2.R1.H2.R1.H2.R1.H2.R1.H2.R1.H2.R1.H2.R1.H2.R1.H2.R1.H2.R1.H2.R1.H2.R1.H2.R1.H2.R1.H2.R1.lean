import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Charge each edge between two target classes to the deficits at its endpoints.
The two cutoffs use the same quota and the same source class. -/

open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

lemma crossDegree_add_le {V : Type} (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    (A : Finset V) {x y : V} (hxy : G.Adj x y) :
    (A.filter (G.Adj x)).card + (A.filter (G.Adj y)).card ≤ A.card := by
  classical
  have hDisj : Disjoint (A.filter (G.Adj x)) (A.filter (G.Adj y)) := by
    apply Finset.disjoint_left.mpr
    intro a hxa hya
    have hya' := (Finset.mem_filter.mp hya).2
    exact G.isIndepSet_neighborSet_of_triangleFree hTF x
      hxy (Finset.mem_filter.mp hxa).2 hya'.ne hya'
  rw [← Finset.card_union_of_disjoint hDisj]
  exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (A B C : Finset V) (r T s t : ℕ),
    let g := G.Adj
    let w x := (A.filter (g x)).card
    G.CliqueFree 3 →
    T+(∑ x ∈ B, (s-w x)) ≤ r*s → T+(∑ y ∈ C, (t-w y)) ≤ r*t →
    (s+t-A.card)*(∑ x ∈ B, (C.filter (g x)).card)+(B.card+C.card)*T ≤
      r*(C.card*s+B.card*t)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let g := G.Adj
    let n := Fintype.card V
    let E S := (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d v := (N v).ncard
    let D := ∑ v, d v^2
    let Z := {v | N v = ∅}
    let z := Z.ncard
    0 < z → G.CliqueFree 3 → 25*e < 4*n^2 → n * e ≤ 2 * D →
    11240*D + 931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 5 * I.ncard < 2 * n) → 3*n^2 < 25*e →
    (∃ col : G.Coloring (Fin 3),
      let c i := ({w : V | col w = i}).ncard
      c 2 ≤ c 1 ∧ c 1 ≤ c 0 ∧
      n < 5 * c 2 ∧ 3 * n < 10 * c 1) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, g u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ g u w → 2 * (N u ∪ N w).ncard < n) →
    10*n*e < 6*D+n^3 →
    3*n*D + 8*e^2 < 2*n^2*e + 6*(∑ v, d v^3) →
    (∀ v : V, 4 * E (Set.univ \ N v) <
      (n-1-d v) * (n-2 * d v)) → 14*z < n →
    (∀ x : V, 0 < d x → 23 * n < 200 * d x) →
    (∃ x : V, 0 < d x ∧ 200 * d x < 63 * n) →
    (∀ u v : V, g u v → n ≤ 2 * (d u + d v) ∧ 500 * (d u + d v) < 363 * n) →
    (∃ u v : V, g u v ∧
      (∀ x y : V, g x y → d x + d y ≤ d u + d v) ∧
      1000 * E (Set.univ \ (N u ∪ N v)) < 43 * n^2) →
    (∃ a b c : V, ¬ g a b ∧ ¬ g a c ∧ ¬ g b c ∧
      n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ g a b ∧ g b c ∧ g c d ∧ g d a) →
    3*n^2*(n-z)<25*e*(n-4*z) →
    let q := n/2-z
    let T := n^2/50+1
    (∀ f : V → Fin 3, (∀ x y, g x y → f x ≠ f y) →
      ∀ i : Fin 3,
      let B k := Finset.univ.filter (fun x => x ∉ Z ∧ f x = k)
      let b j := (B j).card
      let r := q-b i
      let w j x := ((B j).filter (g x)).card
      0 < r → ∃ s : Fin 3 → ℕ,
      (∀ j, i ≠ j → r ≤ b j → s j ≤ b i ∧ T+(∑ x ∈ B j, (s j-w i x)) ≤ r*s j) ∧
      ∀ j k, i ≠ j → i ≠ k → j ≠ k → r ≤ min (b j) (b k) →
        (s j+s k-b i)*(∑ x ∈ B j, w k x)+(b j+b k)*T ≤ r*(b k*s j+b j*s k)) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro joint finish V _ G
  dsimp only
  intro hz hTF hhi hD hmom hα h3density hcol hnot5 hpair hquad hcub hcomp hzcap
    hmin hlow hheavy hmax htri hcycle hdensity hquota
  refine finish V G hz hTF hhi hD hmom hα h3density hcol hnot5 hpair hquad hcub hcomp hzcap
    hmin hlow hheavy hmax htri hcycle hdensity ?_
  intro f hf i
  dsimp only
  let B k : Finset V := Finset.univ.filter (fun x => G.neighborSet x ≠ ∅ ∧ f x = k)
  let q := Fintype.card V / 2 - ({v | G.neighborSet v = ∅} : Set V).ncard
  let r := q - (B i).card
  let T := Fintype.card V ^ 2 / 50 + 1
  let w (x : V) := ((B i).filter (G.Adj x)).card
  intro (hr : 0 < r)
  have chooseCutoff (j : Fin 3) : ∃ s : ℕ, i = j ∨ (B j).card < r ∨
      (s ≤ (B i).card ∧ T + (∑ x ∈ B j, (s - w x)) ≤ r*s) := by
    by_cases hij : i = j
    · exact ⟨0, Or.inl hij⟩
    by_cases hj : (B j).card < r
    · exact ⟨0, Or.inr (Or.inl hj)⟩
    obtain ⟨s, hsa, hs, _⟩ := hquota f hf i j hij hr (Nat.le_of_not_gt hj)
    exact ⟨s, Or.inr (Or.inr ⟨hsa, hs⟩)⟩
  choose s hs using chooseCutoff
  have bounds (j : Fin 3) (hij : i ≠ j) (hj : r ≤ (B j).card) :
      s j ≤ (B i).card ∧ T + (∑ x ∈ B j, (s j - w x)) ≤ r*s j :=
    ((hs j).resolve_left hij).resolve_left (Nat.not_lt_of_ge hj)
  refine ⟨s, bounds, ?_⟩
  intro j k hij hik _ hjk
  exact joint V G (B i) (B j) (B k) r T (s j) (s k) hTF
    (bounds j hij (le_min_iff.mp hjk).1).2 (bounds k hik (le_min_iff.mp hjk).2).2

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
