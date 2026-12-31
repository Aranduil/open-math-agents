import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1
import Mathlib

/-!
Reduction `Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R3.H4.R1.H1.R1`:
proves that in a `K4`-free graph with no lone edges, the union of any two independent sets is free,
yielding the all-order chromatic-pair inequality `2 * n ≤ q * (Erdos151.H n - 1)` for every
`q`-coloring (`2 ≤ q`). This closes the `H(n) = 14` no-lone-edge case from `R(3,14) ≥ 66` (`H1`)
and 10-colorability of `K4`-free graphs with maximum degree at most 13 (`H2`, Kostochka 1980),
leaving `15 ≤ H(n)` (`H3`) strengthened with the chromatic-pair bound.
-/

-- Reduction Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R3.H4.R1.H1.R1
-- Credit: @hkalodner

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H1_R1

private lemma union_indep_free_of_no_lone {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hnoLone : ∀ a b, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b)
    {A B : Finset (Fin n)} (hA : G.IsIndepSet (A : Set (Fin n)))
    (hB : G.IsIndepSet (B : Set (Fin n))) :
    ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ A ∪ B := by
  rw [Erdos151.Pack_FullNeighborhood_Threshold13Support_free_iff_no_tri_no_lone hG]
  refine ⟨?_, fun a _ b _ hab => hnoLone a b hab⟩
  intro a ha b hb c hc ⟨hab, hac, hbc⟩
  rcases mem_union.mp ha with haA | haB
  · rcases mem_union.mp hb with hbA | hbB
    · exact hA haA hbA hab.ne hab
    · rcases mem_union.mp hc with hcA | hcB
      · exact hA haA hcA hac.ne hac
      · exact hB hbB hcB hbc.ne hbc
  · rcases mem_union.mp hb with hbA | hbB
    · rcases mem_union.mp hc with hcA | hcB
      · exact hA hbA hcA hbc.ne hbc
      · exact hB haB hcB hac.ne hac
    · exact hB haB hbB hab.ne hab

private lemma chromatic_pair_bound_of_no_lone {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hnoLone : ∀ a b, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b)
    (hnoH : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) →
      U.card ≤ Erdos151.H n - 1)
    {q : ℕ} (hq : 2 ≤ q) (hcol : G.Colorable q) :
    2 * n ≤ q * (Erdos151.H n - 1) := by
  classical
  obtain ⟨c⟩ := hcol
  let C (i : Fin q) : Finset (Fin n) := univ.filter (fun v => c v = i)
  have hCind : ∀ i : Fin q, G.IsIndepSet ((C i : Finset (Fin n)) : Set (Fin n)) := by
    intro i x hx y hy _ hadj
    have hx' : c x = i := (mem_filter.mp hx).2
    have hy' : c y = i := (mem_filter.mp hy).2
    exact c.valid hadj (hx'.trans hy'.symm)
  have hCdis : ∀ i j : Fin q, i ≠ j → Disjoint (C i) (C j) := by
    intro i j hij
    refine disjoint_left.mpr fun v hvi hvj => hij ?_
    exact (mem_filter.mp hvi).2.symm.trans (mem_filter.mp hvj).2
  have hpair : ∀ i : Fin q, ∀ j ∈ (univ : Finset (Fin q)).erase i,
      (C i).card + (C j).card ≤ Erdos151.H n - 1 := by
    intro i j hj
    have hij : i ≠ j := (ne_of_mem_erase hj).symm
    have hfree := union_indep_free_of_no_lone G hG hnoLone (hCind i) (hCind j)
    have hle := hnoH (C i ∪ C j) hfree
    rw [card_union_of_disjoint (hCdis i j hij)] at hle
    exact hle
  have hsumC : (∑ i : Fin q, (C i).card) = n := by
    have hpart : (univ : Finset (Fin q)).biUnion C = univ := by
      ext v
      simp only [C, mem_biUnion, mem_univ, true_and, mem_filter, iff_true]
      exact ⟨c v, rfl⟩
    have hpw : ((univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint C :=
      fun i _ j _ hij => hCdis i j hij
    have hcard := card_biUnion hpw
    rw [hpart, card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  have htot : ∑ i : Fin q, ∑ j ∈ (univ : Finset (Fin q)).erase i, ((C i).card + (C j).card) ≤
      ∑ _i : Fin q, ∑ _j ∈ (univ : Finset (Fin q)).erase _i, (Erdos151.H n - 1) :=
    sum_le_sum fun i _ => sum_le_sum fun j hj => hpair i j hj
  have hrhs : (∑ i : Fin q, ∑ _j ∈ (univ : Finset (Fin q)).erase i, (Erdos151.H n - 1)) =
      q * ((q - 1) * (Erdos151.H n - 1)) := by
    simp [card_erase_of_mem]
  have hlhs : (∑ i : Fin q, ∑ j ∈ (univ : Finset (Fin q)).erase i, ((C i).card + (C j).card)) =
      2 * (q - 1) * n := by
    have h1 : ∀ i : Fin q, (∑ j ∈ (univ : Finset (Fin q)).erase i, ((C i).card + (C j).card)) =
        (q - 1) * (C i).card + (n - (C i).card) := by
      intro i
      rw [sum_add_distrib, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
        smul_eq_mul]
      have herase : (∑ j ∈ (univ : Finset (Fin q)).erase i, (C j).card) + (C i).card = n := by
        rw [Finset.sum_erase_add _ _ (mem_univ i), hsumC]
      omega
    have hle_n : ∀ i : Fin q, (C i).card ≤ n := fun i => by
      have := card_le_univ (C i)
      rwa [Fintype.card_fin] at this
    calc (∑ i : Fin q, ∑ j ∈ (univ : Finset (Fin q)).erase i, ((C i).card + (C j).card))
        = ∑ i : Fin q, ((q - 1) * (C i).card + (n - (C i).card)) := sum_congr rfl fun i _ => h1 i
      _ = (∑ i : Fin q, (q - 1) * (C i).card) + ∑ i : Fin q, (n - (C i).card) := sum_add_distrib
      _ = (q - 1) * n + (q * n - n) := by
          rw [← mul_sum, hsumC]
          congr 1
          have hsub : (∑ i : Fin q, (n - (C i).card)) + (∑ i : Fin q, (C i).card) =
              ∑ _i : Fin q, n := by
            rw [← sum_add_distrib]
            exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hle_n i)
          rw [hsumC, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsub
          omega
      _ = 2 * (q - 1) * n := by
          have : q * n - n = (q - 1) * n := by
            cases q with
            | zero => omega
            | succ k => simp [Nat.succ_mul]
          rw [this]
          ring
  rw [hlhs, hrhs] at htot
  have hmul : (q - 1) * (2 * n) ≤ (q - 1) * (q * (Erdos151.H n - 1)) := by
    calc (q - 1) * (2 * n) = 2 * (q - 1) * n := by ring
      _ ≤ q * ((q - 1) * (Erdos151.H n - 1)) := htot
      _ = (q - 1) * (q * (Erdos151.H n - 1)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Ramsey lower bound `R(3, 14) ≥ 66`. -/
def H1 : Prop :=
  ∀ n : ℕ, 14 ≤ Erdos151.H n → 66 ≤ n

/-- Kostochka's chromatic bound for `K4`-free graphs of maximum degree at most 13. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card ≤ 13) → G.Colorable 10

/-- Higher thresholds `15 ≤ H(n)` with no lone edges and the chromatic-pair bound. -/
def H3 : Prop :=
  ∀ n : ℕ, 15 ≤ Erdos151.H n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ a b, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) →
    (∀ v, 2 * n +
      (let N := univ.filter (G.Adj v)
       ∑ x ∈ N, (N.filter (G.Adj x)).card) ≤
      (univ.sup (fun x => (univ.filter (G.Adj x)).card) + 2) * (Erdos151.H n - 1)) →
    (∀ q : ℕ, 2 ≤ q → G.Colorable q → 2 * n ≤ q * (Erdos151.H n - 1)) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1.H1 := by
  classical
  intro hR14 hCol10 hGe15 n hn14 G hG hdeg hcommon hnoLone hlinks
  by_contra! hfail
  have hnoH : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) →
      U.card ≤ Erdos151.H n - 1 := by
    intro U hU
    have hlt : U.card < Erdos151.H n := by
      by_contra! hge
      exact hfail.not_ge
        (Erdos151.Pack_FullNeighborhood_Threshold13Support_transversal_le_of_free G U hge hU)
    omega
  have hchrom : ∀ q : ℕ, 2 ≤ q → G.Colorable q → 2 * n ≤ q * (Erdos151.H n - 1) :=
    fun q hq hcol => chromatic_pair_bound_of_no_lone G hG hnoLone hnoH hq hcol
  by_cases h15 : 15 ≤ Erdos151.H n
  · exact hfail.not_ge (hGe15 n h15 G hG hdeg hcommon hnoLone hlinks hchrom)
  · have hH14 : Erdos151.H n = 14 := by omega
    have hn66 : 66 ≤ n := hR14 n hn14
    have hdeg13 : ∀ v, (univ.filter (G.Adj v)).card ≤ 13 := fun v => by
      have := hdeg v
      omega
    have h2n := hchrom 10 (by omega) (hCol10 n G hG hdeg13)
    omega

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H1_R1
