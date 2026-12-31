import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Use the deficit budgets to lower-bound the size of the independent set. -/

open scoped BigOperators
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G f i j k r T s t a b
  dsimp only
  intro hTF hf hjk hα hs ht ha hb hab
  let Z : Set V := {x | G.neighborSet x = ∅}
  let F (l : Fin 3) := univ.filter (fun x => x ∉ Z ∧ f x = l)
  let A := F i
  let B := F j
  let C := F k
  let w (x : V) := (A.filter (G.Adj x)).card
  let u (x : V) := s - w x
  let v (y : V) := t - w y
  let X := B.filter (fun x => u x < a)
  let Y := C.filter (fun y => v y < b)
  have card_lower (F : Finset V) (d : V → ℕ) (k budget : ℕ)
      (hk : 0 < k) (hbudget : (∑ x ∈ F, d x) ≤ budget) :
      F.card - budget / k ≤ (F.filter (fun x => d x < k)).card := by
    let L := F.filter (fun x => ¬ d x < k)
    have hmul : L.card * k ≤ budget := calc
      _ = ∑ _x ∈ L, k := by simp
      _ ≤ ∑ x ∈ L, d x :=
        Finset.sum_le_sum fun x hx => Nat.le_of_not_gt (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x ∈ F, d x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ budget := hbudget
    have hcard := (Nat.le_div_iff_mul_le hk).2 hmul
    have hpartition : (F.filter (fun x => d x < k)).card + L.card = F.card :=
      Finset.card_filter_add_card_filter_not (s := F) (p := fun x => d x < k)
    omega
  have hu : (∑ x ∈ B, u x) ≤ r*s-T := by
    change T + (∑ x ∈ B, u x) ≤ r*s at hs
    omega
  have hv : (∑ y ∈ C, v y) ≤ r*t-T := by
    change T + (∑ y ∈ C, v y) ≤ r*t at ht
    omega
  have hX : B.card-(r*s-T)/a ≤ X.card := card_lower B u a _ ha hu
  have hY : C.card-(r*t-T)/b ≤ Y.card := card_lower C v b _ hb hv
  have hmem (l : Fin 3) {x : V} (hx : x ∈ F l) : x ∉ Z ∧ f x = l :=
    (mem_filter.mp hx).2
  have hleft {x : V} (hx : x ∈ X) : x ∉ Z ∧ f x = j :=
    hmem j (mem_filter.mp hx).1
  have hright {y : V} (hy : y ∈ Y) : y ∉ Z ∧ f y = k :=
    hmem k (mem_filter.mp hy).1
  have hcross {x y : V} (hx : x ∈ X) (hy : y ∈ Y) : ¬ G.Adj x y := by
    intro hxy
    have hsum := OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.crossDegree_add_le G hTF A hxy
    change w x + w y ≤ A.card at hsum
    have hx' : s - w x < a := (mem_filter.mp hx).2
    have hy' : t - w y < b := (mem_filter.mp hy).2
    change a + b ≤ s + t - A.card + 1 at hab
    omega
  let I := Z ∪ ((X : Set V) ∪ (Y : Set V))
  have hIsol {x y : V} (hx : x ∈ Z) : ¬ G.Adj x y := by
    intro hxy
    have he : G.neighborSet x = ∅ := hx
    have hy : y ∈ G.neighborSet x := hxy
    rw [he] at hy
    exact hy
  have hind : G.IsIndepSet I := by
    rw [G.isIndepSet_iff]
    intro x hx y hy _
    rcases hx with hx | hx
    · exact hIsol hx
    rcases hy with hy | hy
    · exact fun hxy => hIsol hy hxy.symm
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact fun hxy => hf x y hxy ((hleft hx).2.trans (hleft hy).2.symm)
    · exact hcross hx hy
    · exact fun hxy => hcross hy hx hxy.symm
    · exact fun hxy => hf x y hxy ((hright hx).2.trans (hright hy).2.symm)
  have hdisj : Disjoint (X : Set V) (Y : Set V) :=
    Set.disjoint_left.mpr fun _ hx hy => hjk ((hleft hx).2.symm.trans (hright hy).2)
  have hdisjZ : Disjoint Z ((X : Set V) ∪ (Y : Set V)) :=
    Set.disjoint_left.mpr fun _ hz h => h.elim (fun hx => (hleft hx).1 hz) (fun hy => (hright hy).1 hz)
  have hbound := hα I hind
  change 5 * (Z ∪ ((X : Set V) ∪ (Y : Set V))).ncard < 2 * Fintype.card V at hbound
  rw [Set.ncard_union_eq hdisjZ, Set.ncard_union_eq hdisj, Set.ncard_coe_finset,
    Set.ncard_coe_finset] at hbound
  change 5 * (Z.ncard + (B.card - (r*s-T)/a) + (C.card - (r*t-T)/b)) < 2 * Fintype.card V
  omega
