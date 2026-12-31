import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count capacity lost at two cutoffs without counting either loss twice. -/

open scoped BigOperators
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V G A B C r T s t a b c δ
  dsimp only
  intro hTF hs ht ha hb hab hδ hcap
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
  let K₁ := K b
  let K₂ := K (b-δ)
  have row (x : V) (hx : x ∈ B) :
      q x + (if x ∈ X (a+δ) then K₂ else 0) +
        (if x ∈ X a then K₁-K₂ else 0) ≤ c := by
    have hq := hcap x hx
    change q x ≤ c at hq
    by_cases h₁ : x ∈ X a
    · have h₂ : x ∈ X (a+δ) := Finset.mem_filter.mpr
        ⟨hx, lt_of_lt_of_le (Finset.mem_filter.mp h₁).2 (Nat.le_add_right a δ)⟩
      have hc₁ := cutoff a b hb hab x h₁
      have hc₂ := cutoff (a+δ) (b-δ) (by omega) (by omega) x h₂
      change q x + K₁ ≤ c at hc₁
      change q x + K₂ ≤ c at hc₂
      rw [if_pos h₁, if_pos h₂]
      omega
    · rw [if_neg h₁, Nat.add_zero]
      by_cases h₂ : x ∈ X (a+δ)
      · rw [if_pos h₂]
        exact cutoff (a+δ) (b-δ) (by omega) (by omega) x h₂
      · simpa [h₂] using hq
  have sum_cut (a' k : ℕ) : (∑ x ∈ B, if x ∈ X a' then k else 0) = (X a').card*k := by
    rw [← Finset.sum_filter]
    have heq : B.filter (fun x => x ∈ X a') = X a' :=
      Finset.filter_mem_eq_inter |>.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
    rw [heq]
    simp
  have htotal := Finset.sum_le_sum row
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_cut, sum_cut,
    Finset.sum_const, nsmul_eq_mul] at htotal
  have hX₁ : L a ≤ (X a).card := card_lower B u a _ ha hu
  have hX₂ : L (a+δ) ≤ (X (a+δ)).card := card_lower B u (a+δ) _ (by omega) hu
  exact (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right K₂ hX₂) _)
    (Nat.mul_le_mul_right (K₁-K₂) hX₁)).trans htotal
