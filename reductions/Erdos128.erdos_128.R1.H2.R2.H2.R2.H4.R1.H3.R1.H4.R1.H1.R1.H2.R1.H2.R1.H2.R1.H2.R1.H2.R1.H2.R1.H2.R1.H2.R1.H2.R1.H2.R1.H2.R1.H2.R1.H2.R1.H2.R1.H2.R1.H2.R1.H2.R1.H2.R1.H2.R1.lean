import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Charge cross edges using the maximum cross-degree in each target class. -/

open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (A B C : Finset V) (r T s t : ℕ),
    let g := G.Adj
    let w x := (A.filter (g x)).card
    let m := B.sup fun x => (C.filter (g x)).card
    let k := C.sup fun y => (B.filter (g y)).card
    G.CliqueFree 3 →
    T+(∑ x ∈ B, (s-w x)) ≤ r*s → T+(∑ y ∈ C, (t-w y)) ≤ r*t →
    (s+t-A.card)*(∑ x ∈ B, (C.filter (g x)).card)+(m+k)*T ≤ r*(m*s+k*t)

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
    (∀ f : V → Fin 3, (∀ x y, g x y → f x≠f y) →
      ∀ i : Fin 3,
      let B k := Finset.univ.filter (fun x => x∉Z ∧ f x=k)
      let b j := (B j).card
      let r := q-b i
      let w j x := ((B j).filter (g x)).card
      let m j k := (B j).sup (w k)
      0 < r → ∃ s : Fin 3 → ℕ,
      (∀ j, i ≠ j → r ≤ b j → s j ≤ b i ∧ T+(∑ x ∈ B j, (s j-w i x)) ≤ r*s j) ∧
      ∀ j k, i ≠ j → i ≠ k → j ≠ k → r ≤ min (b j) (b k) →
        (s j+s k-b i)*(∑ x ∈ B j, w k x)+(m j k+m k j)*T ≤ r*(m j k*s j+m k j*s k)) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro charge finish V _ G
  dsimp only
  intro hz hTF hhi hD hmom hα h3density hcol hnot5 hpair hquad hcub hcomp hzcap
    hmin hlow hheavy hmax htri hcycle hdensity hquota
  refine finish V G hz hTF hhi hD hmom hα h3density hcol hnot5 hpair hquad hcub hcomp hzcap
    hmin hlow hheavy hmax htri hcycle hdensity ?_
  intro f hf i
  dsimp only
  intro hr
  obtain ⟨s, hs, _⟩ := hquota f hf i hr
  refine ⟨s, hs, ?_⟩
  intro j k hij hik _ hjk
  let B l : Finset V := Finset.univ.filter (fun x => G.neighborSet x ≠ ∅ ∧ f x = l)
  let r := Fintype.card V / 2 - ({v | G.neighborSet v = ∅} : Set V).ncard - (B i).card
  let T := Fintype.card V ^ 2 / 50 + 1
  exact charge V G (B i) (B j) (B k) r T (s j) (s k) hTF
    (hs j hij (le_min_iff.mp hjk).1).2 (hs k hik (le_min_iff.mp hjk).2).2

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
