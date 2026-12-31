import OMAReductions.R_Erdos128_erdos_128_R4_H2_R2
import Mathlib

-- Step Erdos128.erdos_128.R4.H2.R2.H1: hypothesis H1 of reduction Erdos128.erdos_128.R4.H2.R2
-- Credit: @mattdax
-- H1 := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],  G.CliqueFree 3 → Even (Fintype.card V) →  (∀u v : V, u ≠ v → ¬G.Adj u v → ∃z,G.Adj u z ∧ G.Adj v z) →  (∀ R : Finset V, R.card < Fintype.card V → ∃ S : Finset V, S ⊆ R ∧ 2*S.card+1 ≥ R.card ∧    50*(G.induce (S : Set V)).edgeSet.ncard ≤ R.card^2) →  (∀ S : Finset V, 2*S.card = Fintype.card V → Fintype.card V^2 < 50*(G.induce (S : Set V)).edgeSet.ncard) →  let cross (A B : Finset V) : ℕ := ∑ x ∈ A, (B.filter (G.Adj x)).card  let dev (A : Finset V) (c : ℕ) : ℕ := ∑ x ∈ A, Nat.dist ((A.filter (G.Adj x)).card) c  (∀ (A B : Finset V) (m k : ℕ), Disjoint A B → A ∪ B = Finset.univ →    A.card = 2*m → B.card = 2*k → 0 < m → 0 < k →    A.card*B.card < 25*cross A B ∧ ∀c d:ℕ, 4*(A.card*B.card) < 25*(cross A B+dev A c+dev B d)) ∧  (∀ A B : Finset V, Disjoint A B → A ∪ B = Finset.univ → 0 < A.card → A.card ≤ B.card →   let k := A.card/2   let pay := if A.card%2=0 then 0 else k/2   A.card*B.card+25*(k-pay) < 25*cross A B)

/-!
# Sparse halves and edges across a cut

We count each edge of an induced graph twice. Two sparse halves give a lower bound on
the edges between them. For even shores we add the four bounds obtained by taking a
half or its complement on either shore. For odd shores, triangle-freeness controls the
cost of taking an extra vertex, and maximality forces further edges outside the chosen cut.

The cut estimates were proposed by @damred. We use @faddat's R4 reduction, including
the induced edge count identity originally due to @iskamag.
-/

open Finset OMA.R_Erdos128_erdos_128_R4 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R4_H2_R2.H1 := by
  intro V _ _ G _ ht he hm hp hd cross dev
  have comm (A B) : cross A B = cross B A := by
    simp only [cross, card_filter]
    rw [sum_comm]
    simp only [G.adj_comm]
  have mono {X Y A B : Finset V} (hx : X ⊆ A) (hy : Y ⊆ B) : cross X Y ≤ cross A B :=
    (sum_le_sum fun x _ ↦ card_le_card (filter_subset_filter _ hy)).trans (sum_le_sum_of_subset hx)
  have union {A B : Finset V} (h : Disjoint A B) (C) : cross (A ∪ B) C = cross A C + cross B C :=
    sum_union h
  have split {A X : Finset V} (hx : X ⊆ A) (B) : cross (A \ X) B + cross X B = cross A B :=
    sum_sdiff hx
  have splitr {A X : Finset V} (hx : X ⊆ A) (B) : cross B (A \ X) + cross B X = cross B A := by
    simp only [comm B, split hx]
  have self {A B : Finset V} (h : Disjoint A B) :
      cross (A ∪ B) (A ∪ B) = cross A A + cross B B + 2 * cross A B := by
    rw [union h, comm A, comm B, union h, union h, comm B A]
    omega
  have edges (S : Finset V) : 2 * _ = cross S S := two_mul_induce_edgeSet_ncard G S
  have total {A B : Finset V} (h : Disjoint A B) (hu : A ∪ B = univ) :
      #A + #B = Fintype.card V := by
    rw [← card_union_of_disjoint h, hu, card_univ]
  have sparse (A : Finset V) (ha : #A < Fintype.card V) :
      ∃ X ⊆ A, #X = #A / 2 ∧ 25 * cross X X ≤ #A ^ 2 := by
    obtain ⟨S, hs, hsize, hbound⟩ := hp A ha
    obtain ⟨X, hx, hX⟩ := exists_subset_card_eq (show #A / 2 ≤ #S by omega)
    have := mono hx hx
    have := edges S
    exact ⟨X, hx.trans hs, hX, by omega⟩
  have dense (X Y : Finset V) (h : Disjoint X Y) (hs : 2 * (#X + #Y) = Fintype.card V) :
      Fintype.card V ^ 2 < 25 * (cross X X + cross Y Y + 2 * cross X Y) := by
    have := hd (X ∪ Y) (by rwa [card_union_of_disjoint h])
    have := edges (X ∪ Y)
    rw [← self h]
    omega
  have cb {X A : Finset V} (hx : X ⊆ A) (hs : #(A \ X) = #X) (c) :
      cross (A \ X) (A \ X) ≤ cross X X + dev A c := by
    have h1 := sum_le_sum fun x (_ : x ∈ A \ X) ↦ Nat.dist_tri_right' #(A.filter (G.Adj x)) c
    have h2 := sum_le_sum fun x (_ : x ∈ X) ↦ Nat.dist_tri_right #(A.filter (G.Adj x)) c
    simp only [sum_add_distrib, sum_const, hs] at h1 h2
    have : _ = dev A c := sum_sdiff hx
    have : _ = cross (A \ X) A := Eq.refl (∑ x ∈ A \ X, #(A.filter (G.Adj x)))
    have : _ = cross X A := Eq.refl (∑ x ∈ X, #(A.filter (G.Adj x)))
    have := splitr hx (A \ X)
    have := splitr hx X
    have := comm (A \ X) X
    omega
  refine ⟨fun A B m k h hu ha hb hm' hk ↦ ?_, fun A B h hu ha hab ↦ ?_⟩
  · have hn := total h hu
    obtain ⟨X, hx, hxs, hxe⟩ := sparse A (by omega)
    obtain ⟨Y, hy, hys, hye⟩ := sparse B (by omega)
    have f (Z) (hz : Z ⊆ A) (W) (hw : W ⊆ B) (hzs : #Z = m) (hws : #W = k) :=
      dense Z W (h.mono hz hw) (by omega)
    have hX : #(A \ X) = m := by rw [card_sdiff_of_subset hx]; omega
    have hY : #(B \ Y) = k := by rw [card_sdiff_of_subset hy]; omega
    have h1 := f X hx Y hy (by omega) (by omega)
    have h2 := f X hx _ (sdiff_subset (t := Y)) (by omega) hY
    have h3 := f _ (sdiff_subset (t := X)) Y hy hX (by omega)
    have h4 := f _ (sdiff_subset (t := X)) _ (sdiff_subset (t := Y)) hX hY
    rw [← hn, add_sq, mul_assoc] at h1 h2 h3 h4
    refine ⟨by have := mono hx hy; omega, fun c d ↦ ?_⟩
    have := cb hx (by omega) c
    have := cb hy (by omega) d
    rw [← split hx, ← splitr hy (A \ X), ← splitr hy X]
    omega
  · intro k pay
    have hn := total h hu
    have hk : k = #A / 2 := rfl
    have hpk : pay ≤ k := by simp only [pay]; split <;> omega
    obtain ⟨X, hx, hxs, hxe⟩ : ∃ X ⊆ A, #X + k = #A ∧ 25 * cross X X ≤ #A ^ 2 + 50 * pay := by
      obtain ⟨S, hs, hsize, hbound⟩ := sparse A (by omega)
      by_cases hpar : #A % 2 = 0
      · exact ⟨S, hs, by omega, by omega⟩
      rw [show pay = k / 2 from if_neg hpar]
      by_cases hed : ∃ u ∈ A \ S, ∃ v ∈ A \ S, G.Adj u v
      · obtain ⟨u, hu', v, hv, huv⟩ := hed
        obtain ⟨x, hx, hc⟩ : ∃ x ∈ A \ S, #(S.filter (G.Adj x)) ≤ #S / 2 := by
          have h : Disjoint (S.filter (G.Adj u)) (S.filter (G.Adj v)) :=
            disjoint_filter.mpr fun w _ h1 h2 ↦ not_adj_of_cliqueFree_three ht huv h2 h1
          have := card_le_card (union_subset (filter_subset (G.Adj u) S) (filter_subset (G.Adj v) S))
          rw [card_union_of_disjoint h] at this
          exact if h : #(S.filter (G.Adj u)) ≤ #S / 2 then ⟨u, hu', h⟩ else ⟨v, hv, by omega⟩
        obtain ⟨hxA, hxS⟩ := mem_sdiff.mp hx
        have hdis := disjoint_singleton_left.mpr hxS
        refine ⟨{x} ∪ S, union_subset (singleton_subset_iff.mpr hxA) hs,
          by rw [card_union_of_disjoint hdis, card_singleton]; omega, ?_⟩
        have : cross {x} {x} = 0 := by simp [cross]
        have : cross {x} S = #(S.filter (G.Adj x)) := by simp [cross]
        rw [self hdis]
        omega
      · refine ⟨A \ S, sdiff_subset, by rw [card_sdiff_of_subset hs]; omega, ?_⟩
        have : cross (A \ S) (A \ S) = 0 := sum_eq_zero fun x hx ↦
          card_eq_zero.mpr (filter_eq_empty_iff.mpr fun y hy hxy ↦ hed ⟨x, hx, y, hy, hxy⟩)
        omega
    obtain ⟨Y, hy, hys, hye⟩ := sparse B (by omega)
    have := dense X Y (h.mono hx hy) (by obtain ⟨r, hr⟩ := he; omega)
    rw [← hn, add_sq, mul_assoc] at this
    have ex {A B X Y : Finset V} (h : ∀ x ∈ A, ∃ y ∈ B, G.Adj x y) (hx : X ⊆ A) (hy : Y ⊆ B) :
        cross X Y + #(A \ X) ≤ cross A B := by
      have : #(A \ X) ≤ cross (A \ X) B :=
        (card_eq_sum_ones _).trans_le (sum_le_sum fun x hx ↦
          card_pos.mpr (filter_nonempty_iff.mpr (h x (mem_sdiff.mp hx).1)))
      have := split hx B
      have := mono (Subset.refl X) hy
      omega
    have : cross X Y + k ≤ cross A B := by
      by_cases h₀ : ∀ x ∈ A, ∃ y ∈ B, G.Adj x y
      · have := ex h₀ hx hy
        rw [card_sdiff_of_subset hx] at this
        omega
      push Not at h₀
      obtain ⟨x, hxA, h₀⟩ := h₀
      have := ex (A := B) (B := A) (fun y hy' ↦ by
        obtain ⟨z, hxz, hyz⟩ := hm x y (fun e ↦ disjoint_left.mp h hxA (e ▸ hy')) (h₀ y hy')
        exact ⟨z, (mem_union.mp (hu ▸ mem_univ z)).resolve_right (h₀ z · hxz), hyz⟩) hy hx
      rw [comm Y, comm B, card_sdiff_of_subset hy] at this
      omega
    omega
