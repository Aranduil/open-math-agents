import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! The two clipped deficits on each edge cover the cutoff gap. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V G A X Y s t
  dsimp only
  intro hTF
  let q (D : Finset V) (x : V) := (D.filter (G.Adj x)).card
  let c := s + t - A.card
  let l (x : V) := min c (s - q A x)
  let r (y : V) := min c (t - q A y)
  refine ⟨?_, ?_⟩
  · change c * (∑ x ∈ X, q Y x) ≤ (∑ x ∈ X, q Y x * l x) + (∑ y ∈ Y, q X y * r y)
    have cover {x y : V} (hxy : G.Adj x y) : c ≤ l x + r y := by
      have hdis : Disjoint (A.filter (G.Adj x)) (A.filter (G.Adj y)) := by
        apply Finset.disjoint_left.mpr
        intro a hxa hya
        have hxa' := (Finset.mem_filter.mp hxa).2
        exact G.isIndepSet_neighborSet_of_triangleFree hTF x
          hxy hxa' (Finset.mem_filter.mp hya).2.ne (Finset.mem_filter.mp hya).2
      have hq : q A x + q A y ≤ A.card := by
        dsimp only [q]
        rw [← Finset.card_union_of_disjoint hdis]
        exact Finset.card_le_card
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      dsimp only [l, r, c]
      omega
    have count (D : Finset V) (x : V) (a : ℕ) :
        (∑ y ∈ D, if G.Adj x y then a else 0) = q D x * a := by
      rw [← Finset.sum_filter]
      simp [q]
    calc
      _ = ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then c else 0 := by
        simp_rw [count, Finset.mul_sum, Nat.mul_comm c]
      _ ≤ ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then l x + r y else 0 := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        split_ifs with h
        · exact cover h
        · exact le_rfl
      _ = _ := by
        have expand (x y : V) :
            (if G.Adj x y then l x + r y else 0) =
              (if G.Adj x y then l x else 0) + (if G.Adj x y then r y else 0) := by
          split_ifs <;> simp
        simp_rw [expand, Finset.sum_add_distrib]
        congr 1
        · simp_rw [count]
        · rw [Finset.sum_comm]
          simp_rw [G.adj_comm, count]
  · have block (D F : Finset V) (cutoff : ℕ) :
        (∑ x ∈ D, q F x * min c (cutoff - q A x)) ≤
          D.sup (q F) * (∑ x ∈ D, (cutoff - q A x)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x hx =>
        Nat.mul_le_mul (Finset.le_sup hx) (min_le_right _ _)
    exact Nat.add_le_add (block X Y s) (block Y X t)
