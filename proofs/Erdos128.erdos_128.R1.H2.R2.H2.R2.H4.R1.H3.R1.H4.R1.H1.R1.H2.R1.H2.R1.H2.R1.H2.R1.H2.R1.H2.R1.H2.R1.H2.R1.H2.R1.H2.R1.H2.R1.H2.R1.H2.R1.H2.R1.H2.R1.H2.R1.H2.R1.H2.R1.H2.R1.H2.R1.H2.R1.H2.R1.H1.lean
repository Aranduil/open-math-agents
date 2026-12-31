import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count the lost capacity of rows whose neighbors avoid the other cutoff set. -/

open scoped BigOperators
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V G A B C r T s t a b c
  dsimp only
  intro hTF hs ht ha hb hab hcap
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
  have hrow (x : V) (hx : x ∈ B) :
      (C.filter (G.Adj x)).card + (if x ∈ X then c+Y.card-C.card else 0) ≤ c := by
    have hdeg := hcap x hx
    by_cases h : x ∈ X
    · rw [if_pos h]
      have hd : Disjoint (C.filter (G.Adj x)) Y := by
        refine Finset.disjoint_left.mpr ?_
        intro y hy hyY
        have hxy := (Finset.mem_filter.mp hy).2
        have hsum := OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.crossDegree_add_le G hTF A hxy
        change w x + w y ≤ A.card at hsum
        have hx' : u x < a := (Finset.mem_filter.mp h).2
        have hy' : v y < b := (Finset.mem_filter.mp hyY).2
        dsimp [u, v] at hx' hy'
        omega
      have hcards : (C.filter (G.Adj x)).card + Y.card ≤ C.card := by
        rw [← Finset.card_union_of_disjoint hd]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      omega
    · rw [if_neg h, Nat.add_zero]
      exact hdeg
  have hterm : (∑ x ∈ B, if x ∈ X then c+Y.card-C.card else 0) = X.card * (c+Y.card-C.card) := by
    rw [← Finset.sum_filter]
    have heq : B.filter (fun x => x ∈ X) = X :=
      Finset.filter_mem_eq_inter |>.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
    rw [heq]
    simp
  have htotal := Finset.sum_le_sum hrow
  rw [Finset.sum_add_distrib, hterm, Finset.sum_const, nsmul_eq_mul] at htotal
  have hcost : c+(C.card-(r*t-T)/b)-C.card ≤ c+Y.card-C.card :=
    Nat.sub_le_sub_right (Nat.add_le_add_left hY c) C.card
  exact (Nat.add_le_add_left (Nat.mul_le_mul hX hcost) _).trans htotal
