import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Use the quota-th smallest cross degree to bound total degree deficits.
Triangle-freeness charges the two cross degrees of each vertex to the same budget. -/

open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (A C : Finset V) (r T : ℕ),
    let g := G.Adj
    let w x := (A.filter (g x)).card
    G.CliqueFree 3 → 0 < r → r ≤ C.card →
    (∀ U ⊆ C, U.card = r →
      T*r + r*(∑ x ∈ U, (A.filter fun y => ¬ g x y).card) ≤ A.card*r*r) →
    ∃ s ≤ A.card, T + (∑ x ∈ C, (s - w x)) ≤ r*s ∧
        ∀ y, T + (s + w y - A.card)*(C.filter (g y)).card ≤ r*s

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
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) → 3*n^2 < 25*e →
    (∃ col : G.Coloring (Fin 3),
      let c i := ({w : V | col w = i} : Set V).ncard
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
    let q := n / 2 - z
    let T := n^2 / 50 + 1
    (∀ f : V → Fin 3, (∀ x y, g x y → f x ≠ f y) →
      ∀ i j : Fin 3, i ≠ j →
      let B k := Finset.univ.filter (fun x => x ∉ Z ∧ f x = k)
      let A := B i
      let C := B j
      let r := q - A.card
      let w x := (A.filter (g x)).card
      0 < r → r ≤ C.card → ∃ s ≤ A.card, T + (∑ x ∈ C, (s - w x)) ≤ r*s ∧
        ∀ y, T + (s + w y - A.card)*(C.filter (g y)).card ≤ r*s) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro threshold finish V _ G
  dsimp only
  intro hz hTF hhi hD hmom hα h3density hcol hnot5 hpair hquad hcub hcomp hzcap
    hmin hlow hheavy hmax htri hcycle hdensity hquota
  refine finish V G hz hTF hhi hD hmom hα h3density hcol hnot5 hpair hquad hcub hcomp hzcap
    hmin hlow hheavy hmax htri hcycle hdensity ?_
  intro f hf i j hij
  dsimp only
  let B k : Finset V := Finset.univ.filter (fun x => G.neighborSet x ≠ ∅ ∧ f x = k)
  let q := Fintype.card V / 2 - ({v | G.neighborSet v = ∅} : Set V).ncard
  let r := q - (B i).card
  intro (hr : 0 < r) (hc : r ≤ (B j).card)
  refine threshold V G (B i) (B j) r _ hTF hr hc ?_
  intro U hU hUr
  have hi : (B i).card ≤ q := by dsimp [r] at hr; omega
  have h := hquota f hf i j hij hi hc U hU
  let T := Fintype.card V ^ 2 / 50 + 1
  let b (x : V) := ((B i).filter fun y => ¬ G.Adj x y).card
  change T * max r U.card + r * (∑ x ∈ U, b x) ≤ (B i).card * r * max r U.card at h
  simpa only [hUr, max_self] using h

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
