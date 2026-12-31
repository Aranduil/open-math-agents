import OMAReductions.R_Erdos749_erdos_749_R1_H2_R1_H2_R2

-- Credit: @ordinarybob

/-!
# Thickening approximate dyadic sumset coverage

Proves `OMA.R_Erdos749_erdos_749_R1_H2_R1_H2_R2.H1`: given `A : Set ℕ` with `sumRep A n ≤ C`
and dyadic approximate coverage within `[0, L)`, thickening `A` to `B = ⋃_{r < L} (A + r)`
keeps `sumRep B n ≤ L^2 * C` while yielding exact coverage of density at least `(k - 1) / k`
on every prefix `[0, N)`.
-/

namespace OMA.P_Erdos749_erdos_749_R1_H2_R1_H2_R2_H1

open AdditiveCombinatorics Finset
open scoped Classical Pointwise

private lemma main_proof : OMA.R_Erdos749_erdos_749_R1_H2_R1_H2_R2.H1 := by
  intro k C L hk hL A hcap hdyad
  let B : Set ℕ := {z | ∃ a ∈ A, ∃ r < L, z = a + r}
  refine ⟨B, ?_, ?_⟩
  · intro n
    rw [sumRep_def]
    let P := (HasAntidiagonal.antidiagonal n).filter fun p : ℕ × ℕ => p.1 ∈ B ∧ p.2 ∈ B
    let Q := fun r : ℕ × ℕ =>
      ((HasAntidiagonal.antidiagonal (n - (r.1 + r.2))).filter
        fun q : ℕ × ℕ => q.1 ∈ A ∧ q.2 ∈ A).image (fun q => (q.1 + r.1, q.2 + r.2))
    have hsub : P ⊆ (range L ×ˢ range L).biUnion Q := by
      intro p hp
      obtain ⟨hanti, hp1, hp2⟩ := mem_filter.mp hp
      have hsum : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.mp hanti
      obtain ⟨a1, ha1, r1, hr1, hp1_eq⟩ := hp1
      obtain ⟨a2, ha2, r2, hr2, hp2_eq⟩ := hp2
      refine mem_biUnion.mpr ⟨(r1, r2), mem_product.mpr ⟨mem_range.mpr hr1, mem_range.mpr hr2⟩, ?_⟩
      refine mem_image.mpr ⟨(a1, a2), mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr ?_, ha1, ha2⟩, ?_⟩
      · omega
      · ext <;> dsimp only <;> omega
    have hQ : ∀ r : ℕ × ℕ, (Q r).card ≤ C := by
      intro r
      calc (Q r).card
          ≤ ((HasAntidiagonal.antidiagonal (n - (r.1 + r.2))).filter
              fun q : ℕ × ℕ => q.1 ∈ A ∧ q.2 ∈ A).card := card_image_le
        _ = sumRep A (n - (r.1 + r.2)) := (sumRep_def A _).symm
        _ ≤ C := hcap _
    calc P.card
        ≤ ((range L ×ˢ range L).biUnion Q).card := card_le_card hsub
      _ ≤ ∑ r ∈ range L ×ˢ range L, (Q r).card := card_biUnion_le
      _ ≤ ∑ _ ∈ range L ×ˢ range L, C := sum_le_sum fun r _ => hQ r
      _ = L ^ 2 * C := by simp [sq]
  · intro N
    by_cases hN0 : N = 0
    · subst hN0
      simp
    have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    let j : ℕ := Nat.log 2 (N - 1) + 1
    have hN_le : N ≤ 2 ^ j := by
      have hlt : N - 1 < 2 ^ j := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N - 1)
      omega
    have hpow_le : 2 ^ j ≤ 2 * N := by
      by_cases hN1 : N = 1
      · subst hN1
        decide
      · have hle : 2 ^ Nat.log 2 (N - 1) ≤ N - 1 := Nat.pow_log_le_self 2 (by omega)
        have : 2 ^ j = 2 * 2 ^ Nat.log 2 (N - 1) := by
          unfold j
          rw [pow_succ']
        omega
    let Hit := (range N).filter fun n => n ∈ B + B
    let Miss := (range N).filter fun n => ¬ (n ∈ B + B)
    let MissJ := (range (2 ^ j)).filter fun n =>
      ¬ ∃ x ∈ A, ∃ y ∈ A, x + y ≤ n ∧ n < x + y + L
    have hMiss_sub : Miss ⊆ MissJ := by
      intro n hn
      obtain ⟨hn_lt, hnot⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp hn_lt) hN_le), ?_⟩
      rintro ⟨x, hx, y, hy, hlo, hhi⟩
      apply hnot
      refine Set.mem_add.mpr ⟨x, ⟨x, hx, 0, hL, by omega⟩, y + (n - (x + y)),
        ⟨y, hy, n - (x + y), by omega, rfl⟩, by omega⟩
    have hMiss_card : Miss.card ≤ MissJ.card := card_le_card hMiss_sub
    have hdyad_j : 2 * k * MissJ.card ≤ 2 ^ j := hdyad j
    have hk_miss : k * Miss.card ≤ N := by
      have h1 : 2 * (k * Miss.card) ≤ 2 * N := by
        calc 2 * (k * Miss.card) = 2 * k * Miss.card := by ring
          _ ≤ 2 * k * MissJ.card := Nat.mul_le_mul_left (2 * k) hMiss_card
          _ ≤ 2 ^ j := hdyad_j
          _ ≤ 2 * N := hpow_le
      omega
    have hpart : Hit.card + Miss.card = N := by
      have hdisj : Disjoint Hit Miss :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : Hit ∪ Miss = range N := by
        ext n
        simp only [Hit, Miss, mem_union, mem_filter]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion, card_range]
    have hmul : k * Hit.card + k * Miss.card = k * N := by
      rw [← mul_add, hpart]
    have hkn : (k - 1) * N + N = k * N := by
      calc (k - 1) * N + N = (k - 1 + 1) * N := by ring
        _ = k * N := by rw [Nat.sub_add_cancel (by omega)]
    change (k - 1) * N ≤ k * Hit.card
    omega

end OMA.P_Erdos749_erdos_749_R1_H2_R1_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos749_erdos_749_R1_H2_R1_H2_R2.H1 :=
  OMA.P_Erdos749_erdos_749_R1_H2_R1_H2_R2_H1.main_proof
