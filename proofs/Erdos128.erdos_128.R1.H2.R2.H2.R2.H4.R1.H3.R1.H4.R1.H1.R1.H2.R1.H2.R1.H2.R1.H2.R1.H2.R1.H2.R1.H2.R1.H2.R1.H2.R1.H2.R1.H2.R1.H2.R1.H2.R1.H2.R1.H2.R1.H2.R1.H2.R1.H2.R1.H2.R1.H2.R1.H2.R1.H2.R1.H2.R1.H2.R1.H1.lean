import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Sum the capacity lost at the cutoffs that apply to each row. -/

open scoped BigOperators
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V G A B C r T s t c h F weight
  dsimp only
  intro hTF hs ht hh hcap hweight
  let w (x : V) := (A.filter (G.Adj x)).card
  let u (x : V) := s - w x
  let v (y : V) := t - w y
  let q (x : V) := (C.filter (G.Adj x)).card
  let X (a : ℕ) := B.filter (fun x => u x < a)
  let Y (b : ℕ) := C.filter (fun y => v y < b)
  let L (a : ℕ) := B.card-(r*s-T)/a
  let K (b : ℕ) := c+(C.card-(r*t-T)/b)-C.card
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
  have cutoff (a' b' : ℕ) (hb' : 0 < b') (hab' : a'+b' ≤ s+t-A.card+1)
      (x : V) (hx : x ∈ X a') : q x + K b' ≤ c := by
    have hd : Disjoint (C.filter (G.Adj x)) (Y b') := by
      refine Finset.disjoint_left.mpr ?_
      intro y hy hyY
      have hxy := (Finset.mem_filter.mp hy).2
      have hsum := OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.crossDegree_add_le G hTF A hxy
      change w x + w y ≤ A.card at hsum
      have hx' : u x < a' := (Finset.mem_filter.mp hx).2
      have hy' : v y < b' := (Finset.mem_filter.mp hyY).2
      dsimp [u, v] at hx' hy'
      omega
    have hcards : q x + (Y b').card ≤ C.card := by
      rw [show q x = (C.filter (G.Adj x)).card from rfl, ← Finset.card_union_of_disjoint hd]
      exact Finset.card_le_card
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hy := card_lower C v b' _ hb' hv
    change C.card-(r*t-T)/b' ≤ (Y b').card at hy
    have hq := hcap x (Finset.mem_filter.mp hx).1
    change q x ≤ c at hq
    dsimp [K]
    omega
  let active (x : V) := F.filter (fun b => u x < h-b)
  have row (x : V) (hx : x ∈ B) :
      q x + (∑ b ∈ active x, weight b) ≤ c := by
    by_cases hne : (active x).Nonempty
    · let b := (active x).max' hne
      have hbmem : b ∈ active x := Finset.max'_mem _ _
      obtain ⟨hbF, hxb⟩ := Finset.mem_filter.mp hbmem
      obtain ⟨hb, hbh, hw⟩ := hweight b hbF
      have hsubset : active x ⊆ F.filter (· ≤ b) := by
        intro j hj
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hj).1, Finset.le_max' _ _ hj⟩
      have hsum : (∑ j ∈ active x, weight j) ≤ K b :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => Nat.zero_le _)).trans hw
      have hxX : x ∈ X (h-b) := Finset.mem_filter.mpr ⟨hx, hxb⟩
      exact (Nat.add_le_add_left hsum _).trans
        (cutoff (h-b) b hb (by omega) x hxX)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, Nat.add_zero]
      exact hcap x hx
  have sum_weight :
      (∑ x ∈ B, ∑ b ∈ active x, weight b) = ∑ b ∈ F, (X (h-b)).card * weight b := by
    simp only [active, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_filter]
    simp [X]
  have htotal := Finset.sum_le_sum row
  rw [Finset.sum_add_distrib, sum_weight, Finset.sum_const, nsmul_eq_mul] at htotal
  refine (Nat.add_le_add_left (Finset.sum_le_sum ?_) _).trans htotal
  intro b hb
  exact Nat.mul_le_mul_right _ (card_lower B u (h-b) _ (by have := (hweight b hb).2.1; omega) hu)
