import FormalConjectures.ErdosProblems.«128»
import Mathlib
/-!
# Stronger linear independent-set expansion in a vertex-minimal counterexample.

If a nonempty independent set has size a and its open neighbourhood has size b,
a vertex-minimal triangle-free sparse-half counterexample of order N satisfies
**70 b > 80 a + 3 N**. This follows by combining hereditary Hall surplus,
Razborov's independence cap, and the exact all-fraction antineighbourhood bound.
The scalar proof has the three intervals a≤ N/6, N/6≤ a≤3N/10, and a≥3N/10.
Both residuals retain the earlier Hall and fractional profiles. It is an actual
finite reduction, not a proof of the unrestricted Erdős #128 conjecture.

Credit @iskamag (merged R2, Razborov large independence), @faddat (R4 hereditary
Hall surplus), @bigdegenenergy (finite rounding), @ashnewmanjones (edge counts),
and @damred (all-fraction antineighbourhood proof and present strict scalar
improvement). Inlined accepted OMA source is Apache-2.0, copyright 2026
Guillaume Baud and contributors.
-/
namespace OMA.R_Erdos128_erdos_128_R15
open Finset SimpleGraph

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
 (∀I:Set V,G.IsIndepSet I→5*I.ncard<2*Fintype.card V) →
 (∀I:Set V,I.Nonempty→ G.IsIndepSet I→23*I.ncard+2*Fintype.card V<25*({v|∃u∈I,G.Adj u v}:Set V).ncard) →
 (∀I:Set V,I.Nonempty→ G.IsIndepSet I→80*I.ncard+3*Fintype.card V<70*({v|∃u∈I,G.Adj u v}:Set V).ncard) →
 (∀I:Set V,G.IsIndepSet I→∀a:ℝ,0≤ a→ a≤(I.ncard:ℝ)→5*((Fintype.card V:ℝ)-(({v|∃u∈I,G.Adj u v}:Set V).ncard:ℝ)-a)*(10*a-(Fintype.card V:ℝ))<2*(Fintype.card V:ℝ)^2) →
 (∀I:Set V,G.IsIndepSet I→10*I.ncard<3*Fintype.card V) →
 ∃S:Set V,2*S.ncard+1≥ Fintype.card V∧50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
 (∀I:Set V,G.IsIndepSet I→5*I.ncard<2*Fintype.card V) →
 (∀I:Set V,I.Nonempty→ G.IsIndepSet I→23*I.ncard+2*Fintype.card V<25*({v|∃u∈I,G.Adj u v}:Set V).ncard) →
 (∀I:Set V,I.Nonempty→ G.IsIndepSet I→80*I.ncard+3*Fintype.card V<70*({v|∃u∈I,G.Adj u v}:Set V).ncard) →
 (∀I:Set V,G.IsIndepSet I→∀a:ℝ,0≤ a→ a≤(I.ncard:ℝ)→5*((Fintype.card V:ℝ)-(({v|∃u∈I,G.Adj u v}:Set V).ncard:ℝ)-a)*(10*a-(Fintype.card V:ℝ))<2*(Fintype.card V:ℝ)^2) →
 (∃I:Set V,G.IsIndepSet I∧3*Fintype.card V≤10*I.ncard) →
 ∃S:Set V,2*S.ncard+1≥ Fintype.card V∧50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2

namespace RazborovExpansion15
open Finset SimpleGraph
lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

/-- Directed edge count in a union of a disjoint independent set I and a set S. -/
lemma sum_adj_union_indep {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I S : Finset V}
    (hdisj : Disjoint I S)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    ∑ u ∈ I ∪ S, #((I ∪ S).filter (G.Adj u)) =
      2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  rw [Finset.sum_union hdisj]
  have hfilter : ∀ u, #((I ∪ S).filter (G.Adj u)) = #(I.filter (G.Adj u)) + #(S.filter (G.Adj u)) := by
    intro u
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  simp_rw [hfilter, Finset.sum_add_distrib]
  have hII : ∑ u ∈ I, #(I.filter (G.Adj u)) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv
    exact hI u hu v hv
  have hIS : ∑ u ∈ I, #(S.filter (G.Adj u)) = ∑ w ∈ S, #(I.filter (G.Adj w)) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro u _
    simp [G.adj_comm]
  omega

/-- Number of r-subsets of R containing a fixed element w ∈ R. -/
lemma card_powersetCard_mem {V : Type} [DecidableEq V]
    (R : Finset V) {r : ℕ} {w : V} (hw : w ∈ R) (hr : 1 ≤ r) :
    #((R.powersetCard r).filter (w ∈ ·)) = (#R - 1).choose (r - 1) := by
  have hbij : #((R.powersetCard r).filter (w ∈ ·)) = #((R.erase w).powersetCard (r - 1)) := by
    refine Finset.card_bij (fun S _ => S.erase w) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.erase_subset_erase w hS.1.1, by rw [Finset.card_erase_of_mem hS.2, hS.1.2]⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hwT : w ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      refine ⟨insert w T, ?_, Finset.erase_insert hwT⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
      refine ⟨Finset.insert_subset hw (hT.1.trans (Finset.erase_subset _ _)), ?_⟩
      rw [Finset.card_insert_of_notMem hwT, hT.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hw]

/-- Number of r-subsets of R containing two distinct fixed elements u, v ∈ R. -/
lemma card_powersetCard_mem_pair {V : Type} [DecidableEq V]
    (R : Finset V) {r : ℕ} {u v : V}
    (hu : u ∈ R) (hv : v ∈ R) (huv : u ≠ v) (hr : 2 ≤ r) :
    #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) = (#R - 2).choose (r - 2) := by
  have hv' : v ∈ R.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hbij : #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) =
      #(((R.erase u).erase v).powersetCard (r - 2)) := by
    refine Finset.card_bij (fun S _ => (S.erase u).erase v) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      have hvS : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS.2.2⟩
      refine ⟨Finset.erase_subset_erase v (Finset.erase_subset_erase u hS.1.1), ?_⟩
      rw [Finset.card_erase_of_mem hvS, Finset.card_erase_of_mem hS.2.1, hS.1.2]
      omega
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      have hv1 : v ∈ S₁.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₁.2.2⟩
      have hv2 : v ∈ S₂.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₂.2.2⟩
      have heq1 : S₁.erase u = S₂.erase u := by
        rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
      rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, heq1]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      have huT : u ∉ insert v T := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | h'
        · exact huv rfl
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h')).2).1 rfl
      refine ⟨insert u (insert v T), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, or_true, and_true]
        refine ⟨Finset.insert_subset hu (Finset.insert_subset hv
          (hT.1.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))), ?_⟩
        rw [Finset.card_insert_of_notMem huT, Finset.card_insert_of_notMem hvT, hT.2]
        omega
      · rw [Finset.erase_insert huT, Finset.erase_insert hvT]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu,
    show #R - 1 - 1 = #R - 2 by omega]

/-- Master exact averaging identity over all r-subsets S ⊆ R added to a disjoint independent set I. -/
lemma avg_indep_union_ge {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I R : Finset V} {r T : ℕ}
    (hdisj : Disjoint I R)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hr1 : 1 ≤ r) (hrR : r ≤ #R) (hR2 : 2 ≤ #R)
    (hbound : ∀ S ∈ R.powersetCard r, T ≤ 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) :
    T * #R * (#R - 1) ≤
      2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by
  have hsum_le : (#R).choose r * T ≤
      ∑ S ∈ R.powersetCard r, 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard := by
    calc (#R).choose r * T
        = ∑ _S ∈ R.powersetCard r, T := by rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hbound
  have hsum_eq : ∑ S ∈ R.powersetCard r, 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard =
      2 * (#R - 1).choose (r - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      (if 2 ≤ r then (#R - 2).choose (r - 2) * (∑ u ∈ R, #(R.filter (G.Adj u))) else 0) := by
    have hstep : ∀ S ∈ R.powersetCard r,
        2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard =
        2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u)) := by
      intro S hS
      rw [two_mul_induce_edgeSet_ncard]
      exact sum_adj_union_indep G (hdisj.mono_right (Finset.mem_powersetCard.mp hS).1) hI
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · have h1 : ∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w)) =
          ∑ w ∈ R, #((R.powersetCard r).filter (w ∈ ·)) * #(I.filter (G.Adj w)) := by
        calc ∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w))
            = ∑ S ∈ R.powersetCard r, ∑ w ∈ R, if w ∈ S then #(I.filter (G.Adj w)) else 0 := by
              apply Finset.sum_congr rfl
              intro S hS
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hS).1]
          _ = ∑ w ∈ R, ∑ S ∈ R.powersetCard r, if w ∈ S then #(I.filter (G.Adj w)) else 0 := Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl
              intro w _
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [h1, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      rw [card_powersetCard_mem R hw hr1]
    · by_cases hr2 : 2 ≤ r
      · rw [if_pos hr2]
        have h2 : ∑ S ∈ R.powersetCard r, ∑ u ∈ S, #(S.filter (G.Adj u)) =
            ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) := by
          calc ∑ S ∈ R.powersetCard r, ∑ u ∈ S, #(S.filter (G.Adj u))
              = ∑ S ∈ R.powersetCard r, ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u),
                  if u ∈ S ∧ v ∈ S then 1 else 0 := by
                apply Finset.sum_congr rfl
                intro S hS
                have hSR := (Finset.mem_powersetCard.mp hS).1
                calc ∑ u ∈ S, #(S.filter (G.Adj u))
                    = ∑ u ∈ R, if u ∈ S then #(S.filter (G.Adj u)) else 0 := by
                      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSR]
                  _ = ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), if u ∈ S ∧ v ∈ S then 1 else 0 := by
                      apply Finset.sum_congr rfl
                      intro u _
                      by_cases hu : u ∈ S
                      · simp only [hu, true_and, if_true, ← Finset.card_filter]
                        congr 1
                        ext v
                        simp only [Finset.mem_filter]
                        exact ⟨fun ⟨hv, hadj⟩ => ⟨⟨hSR hv, hadj⟩, hv⟩, fun ⟨⟨_, hadj⟩, hv⟩ => ⟨hv, hadj⟩⟩
                      · simp [hu]
            _ = ∑ u ∈ R, ∑ S ∈ R.powersetCard r, ∑ v ∈ R.filter (G.Adj u),
                  if u ∈ S ∧ v ∈ S then 1 else 0 := Finset.sum_comm
            _ = ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), ∑ S ∈ R.powersetCard r,
                  if u ∈ S ∧ v ∈ S then 1 else 0 := by
                apply Finset.sum_congr rfl
                intro u _
                exact Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl
                intro u _
                apply Finset.sum_congr rfl
                intro v _
                rw [← Finset.card_filter]
        rw [h2, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        have hinner : ∑ v ∈ R.filter (G.Adj u), #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) =
            ∑ _v ∈ R.filter (G.Adj u), (#R - 2).choose (r - 2) := by
          apply Finset.sum_congr rfl
          intro v hv
          have hv' := Finset.mem_filter.mp hv
          exact card_powersetCard_mem_pair R hu hv'.1 (G.ne_of_adj hv'.2) hr2
        rw [hinner, Finset.sum_const, smul_eq_mul, mul_comm]
      · rw [if_neg hr2]
        have hr_eq : r = 1 := by omega
        apply Finset.sum_eq_zero
        intro S hS
        have hScard : #S = 1 := by rw [(Finset.mem_powersetCard.mp hS).2, hr_eq]
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hScard
        simp
  rw [hsum_eq] at hsum_le
  have hpos : 0 < (#R).choose r := Nat.choose_pos hrR
  have hc1 : (#R).choose r * r = #R * (#R - 1).choose (r - 1) := by
    have := Nat.add_one_mul_choose_eq (#R - 1) (r - 1)
    rw [show #R - 1 + 1 = #R by omega, show r - 1 + 1 = r by omega] at this
    linarith
  have hc2 : 2 ≤ r → (#R).choose r * r * (r - 1) = #R * (#R - 1) * (#R - 2).choose (r - 2) := by
    intro hr2
    have hstep1 : (#R - 1).choose (r - 1) * (r - 1) = (#R - 1) * (#R - 2).choose (r - 2) := by
      have := Nat.add_one_mul_choose_eq (#R - 2) (r - 2)
      rw [show #R - 2 + 1 = #R - 1 by omega, show r - 2 + 1 = r - 1 by omega] at this
      linarith
    calc (#R).choose r * r * (r - 1)
        = (#R * (#R - 1).choose (r - 1)) * (r - 1) := by rw [hc1]
      _ = #R * ((#R - 1).choose (r - 1) * (r - 1)) := by ring
      _ = #R * ((#R - 1) * (#R - 2).choose (r - 2)) := by rw [hstep1]
      _ = #R * (#R - 1) * (#R - 2).choose (r - 2) := by ring
  have hmul := Nat.mul_le_mul_left (#R * (#R - 1)) hsum_le
  by_cases hr2 : 2 ≤ r
  · rw [if_pos hr2] at hmul
    have hkey : (#R).choose r * (T * #R * (#R - 1)) ≤
        (#R).choose r * (2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
          r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := by
      calc (#R).choose r * (T * #R * (#R - 1))
          = #R * (#R - 1) * ((#R).choose r * T) := by ring
        _ ≤ #R * (#R - 1) * (2 * (#R - 1).choose (r - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
              (#R - 2).choose (r - 2) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := hmul
        _ = 2 * (#R * (#R - 1).choose (r - 1)) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
            (#R * (#R - 1) * (#R - 2).choose (r - 2)) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by ring
        _ = 2 * ((#R).choose r * r) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
            ((#R).choose r * r * (r - 1)) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by rw [← hc1, ← hc2 hr2]
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hkey hpos
  · rw [if_neg hr2, add_zero] at hmul
    have hr_eq : r = 1 := by omega
    subst hr_eq
    have hkey : (#R).choose 1 * (T * #R * (#R - 1)) ≤
        (#R).choose 1 * (2 * 1 * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
          1 * (1 - 1) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := by
      calc (#R).choose 1 * (T * #R * (#R - 1))
          = #R * (#R - 1) * ((#R).choose 1 * T) := by ring
        _ ≤ #R * (#R - 1) * (2 * (#R - 1).choose (1 - 1) * (∑ w ∈ R, #(I.filter (G.Adj w)))) := hmul
        _ = 2 * (#R * (#R - 1).choose (1 - 1)) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) := by ring
        _ = 2 * ((#R).choose 1 * 1) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) := by rw [← hc1]
        _ = _ := by simp; ring
    exact Nat.le_of_mul_le_mul_left hkey hpos

/-- Strict version of the master averaging lemma. -/
lemma avg_indep_union_gt {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I R : Finset V} {r T : ℕ}
    (hdisj : Disjoint I R)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hr1 : 1 ≤ r) (hrR : r ≤ #R) (hR2 : 2 ≤ #R)
    (hbound : ∀ S ∈ R.powersetCard r, T < 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) :
    T * #R * (#R - 1) <
      2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by
  have hge := avg_indep_union_ge G hdisj hI hr1 hrR hR2 (fun S hS => Nat.succ_le_of_lt (hbound S hS))
  have hpos : 0 < #R * (#R - 1) := Nat.mul_pos (by omega) (by omega)
  nlinarith

/-- In a triangle-free graph, no three pairwise adjacent vertices exist. -/
lemma not_adj_of_cliqueFree_three {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    False := by
  classical
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ac : a ≠ c := G.ne_of_adj hac
  apply hTF {a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_bc]
    · simp [hne_ab, hne_ac]

/-- In a triangle-free graph, every neighborhood (filtered to any set) is an independent set. -/
lemma filter_adj_indep {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (A : Finset V) (v : V) :
    ∀ x ∈ A.filter (G.Adj v), ∀ y ∈ A.filter (G.Adj v), ¬ G.Adj x y := by
  intro x hx y hy hxy
  exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2

/-- Theorem A (Master α < 2n/5 theorem): 12-line elementary all-finite-n proof of Razborov (2021). -/
theorem five_mul_indep_lt_two_mul_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (I₀ : Set V) (hI₀ : G.IsIndepSet I₀) :
    5 * I₀.ncard < 2 * Fintype.card V := by
  classical
  by_contra hge
  push Not at hge
  set n := Fintype.card V
  set k := n / 2
  have hk_cond : ∀ S : Finset V, #S = k → 50 * (G.induce (S : Set V)).edgeSet.ncard > n ^ 2 := by
    intro S hS
    apply hH (S : Set V)
    rw [Set.ncard_coe_finset, hS]
    omega
  -- Pick maximum independent Finset I
  let indepSets : Finset (Finset V) :=
    Finset.univ.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  have hI₀_mem : I₀.toFinset ∈ indepSets := by
    simp only [indepSets, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
    intro x hx y hy hadj
    exact hI₀ hx hy (G.ne_of_adj hadj) hadj
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image indepSets Finset.card ⟨I₀.toFinset, hI₀_mem⟩
  have hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := (Finset.mem_filter.mp hI_mem).2
  have hI_le : ∀ J : Finset V, (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → #J ≤ #I := by
    intro J hJ
    exact hI_max J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)
  set α := #I
  have h5a : 2 * n ≤ 5 * α := by
    have hcard : I₀.ncard = #I₀.toFinset := Set.ncard_eq_toFinset_card' I₀
    have hle : #I₀.toFinset ≤ α := hI_max I₀.toFinset hI₀_mem
    omega
  -- Step 1: α < k (else k-subset of I has 0 edges)
  have hα_lt_k : α < k := by
    by_contra hka
    push Not at hka
    obtain ⟨S, hSI, hScard⟩ := Finset.exists_subset_card_eq hka
    have hpos := hk_cond S hScard
    have hzero : 2 * (G.induce (S : Set V)).edgeSet.ncard = 0 := by
      rw [two_mul_induce_edgeSet_ncard]
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      exact hI u (hSI hu) v (hSI hv)
    omega
  set r := k - α
  have hr1 : 1 ≤ r := by omega
  have hα_pos : 0 < α := by omega
  -- Step 2: every k-subset has 2 * e > α * r
  have h_gt_ar : ∀ S : Finset V, #S = k → α * r < 2 * (G.induce (S : Set V)).edgeSet.ncard := by
    intro S hS
    have h50 := hk_cond S hS
    have h50ar : 50 * (α * r) ≤ 2 * n ^ 2 := by
      have h2r : 2 * r + 2 * α ≤ n := by omega
      have h1 : (0 : ℤ) ≤ (5 * (α : ℤ) - 2 * n) * (10 * α - n) :=
        mul_nonneg (by omega) (by omega)
      zify
      nlinarith
    omega
  -- Step 3: Partition V \ I into R₁ (high deg into I) and R₀ (low deg into I)
  let R₁ : Finset V := (Finset.univ \ I).filter (fun v => α < 2 * #(I.filter (G.Adj v)))
  let R₀ : Finset V := (Finset.univ \ I).filter (fun v => 2 * #(I.filter (G.Adj v)) ≤ α)
  have hR₁_indep : ∀ u ∈ R₁, ∀ v ∈ R₁, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have hdisj : Disjoint (I.filter (G.Adj u)) (I.filter (G.Adj v)) := by
      rw [Finset.disjoint_left]
      intro x hxu hxv
      exact not_adj_of_cliqueFree_three hTF huv (Finset.mem_filter.mp hxv).2 (Finset.mem_filter.mp hxu).2
    have hunion : #(I.filter (G.Adj u)) + #(I.filter (G.Adj v)) ≤ #I := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    omega
  set m₁ := #R₁
  set m₀ := #R₀
  have hm₁_le : m₁ ≤ α := hI_le R₁ hR₁_indep
  have hdisj_IR₀ : Disjoint I R₀ := by
    rw [Finset.disjoint_left]
    intro x hx hx0
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx0).1).2 hx
  have hdisj_IR₁ : Disjoint I R₁ := by
    rw [Finset.disjoint_left]
    intro x hx hx1
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 hx
  have hdisj_R₁R₀ : Disjoint R₁ R₀ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx0
    have h1 := (Finset.mem_filter.mp hx1).2
    have h0 := (Finset.mem_filter.mp hx0).2
    omega
  have hpart : α + m₁ + m₀ = n := by
    have hR : m₁ + m₀ = #(Finset.univ \ I) := by
      rw [← Finset.card_union_of_disjoint hdisj_R₁R₀]
      congr 1
      ext x
      simp only [R₁, R₀, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases h : α < 2 * #(I.filter (G.Adj x))
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hsdiff : #(Finset.univ \ I) + α = n := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I), Finset.card_univ]
    omega
  set r₁ := k - m₁
  have hr_le_r₁ : r ≤ r₁ := by omega
  have hr_sum : r + r₁ ≤ m₀ := by omega
  have hm₀_ge_2r : 2 * r ≤ m₀ := by omega
  -- Step 4: Max independent subset J ⊆ R₀
  let indepR₀ : Finset (Finset V) :=
    R₀.powerset.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  have hEmpty_R₀ : (∅ : Finset V) ∈ indepR₀ := by
    simp [indepR₀]
  obtain ⟨J, hJ_mem, hJ_max⟩ := Finset.exists_max_image indepR₀ Finset.card ⟨∅, hEmpty_R₀⟩
  have hJ_sub : J ⊆ R₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ_mem).1
  have hJ_indep : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := (Finset.mem_filter.mp hJ_mem).2
  set β := #J
  -- Case 1: r ≤ β
  by_cases hβ : r ≤ β
  · obtain ⟨S, hSJ, hScard⟩ := Finset.exists_subset_card_eq hβ
    have hSR₀ : S ⊆ R₀ := hSJ.trans hJ_sub
    have hS_indep : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := fun x hx y hy => hJ_indep x (hSJ hx) y (hSJ hy)
    have hcard_IS : #(I ∪ S) = k := by
      rw [Finset.card_union_of_disjoint (hdisj_IR₀.mono_right hSR₀), hScard]
      omega
    have hgt := h_gt_ar (I ∪ S) hcard_IS
    rw [two_mul_induce_edgeSet_ncard, sum_adj_union_indep G (hdisj_IR₀.mono_right hSR₀) hI] at hgt
    have hSS : ∑ u ∈ S, #(S.filter (G.Adj u)) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      exact hS_indep u hu v hv
    have hIS : 2 * ∑ w ∈ S, #(I.filter (G.Adj w)) ≤ r * α := by
      calc 2 * ∑ w ∈ S, #(I.filter (G.Adj w))
          = ∑ w ∈ S, 2 * #(I.filter (G.Adj w)) := Finset.mul_sum _ _ _
        _ ≤ ∑ _w ∈ S, α := Finset.sum_le_sum (fun w hw => (Finset.mem_filter.mp (hSR₀ hw)).2)
        _ = r * α := by rw [Finset.sum_const, hScard, smul_eq_mul]
    nlinarith
  -- Case 2: β < r
  · push Not at hβ
    -- Show 1 ≤ β (hence 2 ≤ r and 4 ≤ m₀)
    have hβ_pos : 1 ≤ β := by
      have hm₀_pos : 0 < #R₀ := by omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hm₀_pos
      have hw_mem : ({w} : Finset V) ∈ indepR₀ := by
        simp only [indepR₀, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff,
          Finset.mem_singleton]
        refine ⟨hw, ?_⟩
        rintro _ rfl _ rfl
        exact G.loopless.irrefl _
      have := hJ_max {w} hw_mem
      simpa using this
    have hr2 : 2 ≤ r := by omega
    have hm₀2 : 2 ≤ m₀ := by omega
    set e₁ := ∑ w ∈ R₀, #(I.filter (G.Adj w))
    set e₂ := ∑ w ∈ R₀, #(R₁.filter (G.Adj w))
    set d₀ := ∑ u ∈ R₀, #(R₀.filter (G.Adj u))
    -- (F1): e₁ + e₂ + d₀ ≤ m₀ * α
    have hF1 : e₁ + e₂ + d₀ ≤ m₀ * α := by
      have hsum : e₁ + e₂ + d₀ =
          ∑ w ∈ R₀, (#(I.filter (G.Adj w)) + #(R₁.filter (G.Adj w)) + #(R₀.filter (G.Adj w))) := by
        simp only [e₁, e₂, d₀, Finset.sum_add_distrib]
      rw [hsum]
      calc ∑ w ∈ R₀, (#(I.filter (G.Adj w)) + #(R₁.filter (G.Adj w)) + #(R₀.filter (G.Adj w)))
          ≤ ∑ _w ∈ R₀, α := by
            apply Finset.sum_le_sum
            intro w _
            have hd1 : Disjoint (I.filter (G.Adj w)) (R₁.filter (G.Adj w)) :=
              hdisj_IR₁.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hd2 : Disjoint (I.filter (G.Adj w) ∪ R₁.filter (G.Adj w)) (R₀.filter (G.Adj w)) :=
              (Finset.disjoint_union_left.mpr ⟨hdisj_IR₀, hdisj_R₁R₀⟩).mono
                (Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _))
                (Finset.filter_subset _ _)
            rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
            have hsub : I.filter (G.Adj w) ∪ R₁.filter (G.Adj w) ∪ R₀.filter (G.Adj w) ⊆
                Finset.univ.filter (G.Adj w) := by
              intro x hx
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              rcases hx with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> exact h
            exact (Finset.card_le_card hsub).trans (hI_le _ (filter_adj_indep hTF Finset.univ w))
        _ = m₀ * α := by rw [Finset.sum_const, smul_eq_mul]
    -- (F2): e₁ ≤ α * (r - 1)
    have hF2 : e₁ ≤ α * (r - 1) := by
      have hswap : e₁ = ∑ x ∈ I, #(R₀.filter (G.Adj x)) := by
        simp only [e₁, Finset.card_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro w _
        simp [G.adj_comm]
      rw [hswap]
      calc ∑ x ∈ I, #(R₀.filter (G.Adj x))
          ≤ ∑ _x ∈ I, (r - 1) := by
            apply Finset.sum_le_sum
            intro x _
            have hmem : R₀.filter (G.Adj x) ∈ indepR₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
                filter_adj_indep hTF R₀ x⟩
            have hle := hJ_max _ hmem
            omega
        _ = α * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
    -- (F3): averaging over r-subsets S ⊆ R₀ added to I
    have hF3_raw : α * r * m₀ * (m₀ - 1) < 2 * r * (m₀ - 1) * e₁ + r * (r - 1) * d₀ := by
      refine avg_indep_union_gt G hdisj_IR₀ hI hr1 (by omega) hm₀2 ?_
      intro S hS
      apply h_gt_ar (I ∪ S)
      rw [Finset.card_union_of_disjoint (hdisj_IR₀.mono_right (Finset.mem_powersetCard.mp hS).1),
        (Finset.mem_powersetCard.mp hS).2]
      omega
    have hF3 : α * m₀ * (m₀ - 1) < 2 * (m₀ - 1) * e₁ + (r - 1) * d₀ := by
      have hrpos : 0 < r := by omega
      nlinarith
    -- (F4): averaging over r₁-subsets S' ⊆ R₀ added to R₁
    have hF4 : α * r * m₀ * (m₀ - 1) < 2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ := by
      refine avg_indep_union_gt G hdisj_R₁R₀ hR₁_indep (by omega) (by omega) hm₀2 ?_
      intro S hS
      apply h_gt_ar (R₁ ∪ S)
      rw [Finset.card_union_of_disjoint (hdisj_R₁R₀.mono_right (Finset.mem_powersetCard.mp hS).1),
        (Finset.mem_powersetCard.mp hS).2]
      omega
    -- Exact integer cancellation ending in d² + (r+d)*s + 2r + 3d > 0
    have hfinal : False := by
      have hA : (0 : ℤ) < (α : ℤ) := Nat.cast_pos.mpr hα_pos
      have hR : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
      have hRR1 : (r : ℤ) ≤ (r₁ : ℤ) := Nat.cast_le.mpr hr_le_r₁
      have hsumR : (r : ℤ) + (r₁ : ℤ) ≤ (m₀ : ℤ) := by exact_mod_cast hr_sum
      have hD0 : (0 : ℤ) ≤ (d₀ : ℤ) := Nat.cast_nonneg d₀
      have h1z : (e₁ : ℤ) + (e₂ : ℤ) + (d₀ : ℤ) ≤ (m₀ : ℤ) * (α : ℤ) := by exact_mod_cast hF1
      have h2z : (e₁ : ℤ) ≤ (α : ℤ) * ((r : ℤ) - 1) := by
        have : (e₁ : ℤ) ≤ ((α * (r - 1) : ℕ) : ℤ) := Nat.cast_le.mpr hF2
        rw [Nat.cast_mul, Nat.cast_sub (by omega)] at this
        simpa using this
      have h3z : (α : ℤ) * (m₀ : ℤ) * ((m₀ : ℤ) - 1) <
          2 * ((m₀ : ℤ) - 1) * (e₁ : ℤ) + ((r : ℤ) - 1) * (d₀ : ℤ) := by
        have : ((α * m₀ * (m₀ - 1) : ℕ) : ℤ) < ((2 * (m₀ - 1) * e₁ + (r - 1) * d₀ : ℕ) : ℤ) :=
          Nat.cast_lt.mpr hF3
        push_cast [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_sub (show 1 ≤ r by omega)] at this
        simpa using this
      have h4z : (α : ℤ) * (r : ℤ) * (m₀ : ℤ) * ((m₀ : ℤ) - 1) <
          2 * (r₁ : ℤ) * ((m₀ : ℤ) - 1) * (e₂ : ℤ) + (r₁ : ℤ) * ((r₁ : ℤ) - 1) * (d₀ : ℤ) := by
        have : ((α * r * m₀ * (m₀ - 1) : ℕ) : ℤ) <
            ((2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ : ℕ) : ℤ) :=
          Nat.cast_lt.mpr hF4
        push_cast [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_sub (show 1 ≤ r₁ by omega)] at this
        simpa using this
      set A : ℤ := (α : ℤ)
      set M : ℤ := (m₀ : ℤ)
      set R : ℤ := (r : ℤ)
      set R1 : ℤ := (r₁ : ℤ)
      set E1 : ℤ := (e₁ : ℤ)
      set E2 : ℤ := (e₂ : ℤ)
      set D0 : ℤ := (d₀ : ℤ)
      have hM1 : 0 < M - 1 := by linarith
      have hMpos : 0 < M := by linarith
      have hR1pos : 0 < R1 := by linarith
      have hR1m : 0 < R - 1 := by linarith
      have hw1 : 0 < R1 * (M + R - 1) := mul_pos hR1pos (by linarith)
      have hc1 := mul_lt_mul_of_pos_left h3z hw1
      have hc2 := mul_lt_mul_of_pos_left h4z hR1m
      have hadd : R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) <
          R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
          (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) := add_lt_add hc1 hc2
      have hnn1 : 0 ≤ 2 * (M - 1) * R1 * (R - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1.le) hR1pos.le) hR1m.le
      have hnn2 : 0 ≤ 2 * (M - 1) * R1 * M :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1.le) hR1pos.le) hMpos.le
      have hnn3 : 0 ≤ (R - 1) * R1 * D0 :=
        mul_nonneg (mul_nonneg hR1m.le hR1pos.le) hD0
      have hterm1 : 2 * (M - 1) * R1 * (R - 1) * (E1 + E2 + D0) ≤
          2 * (M - 1) * R1 * (R - 1) * (M * A) := mul_le_mul_of_nonneg_left h1z hnn1
      have hterm2 : 2 * (M - 1) * R1 * M * E1 ≤ 2 * (M - 1) * R1 * M * (A * (R - 1)) :=
        mul_le_mul_of_nonneg_left h2z hnn2
      have hterm3 : (R - 1) * R1 * D0 * (R + R1 - M) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hnn3 (by linarith)
      have hrhs : R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
          (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) ≤
          4 * A * M * (M - 1) * R1 * (R - 1) := by
        have hid : R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
            (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) =
            2 * (M - 1) * R1 * (R - 1) * (E1 + E2 + D0) +
            2 * (M - 1) * R1 * M * E1 +
            (R - 1) * R1 * D0 * (R + R1 - M) := by ring
        have hsum4 : 2 * (M - 1) * R1 * (R - 1) * (M * A) +
            2 * (M - 1) * R1 * M * (A * (R - 1)) = 4 * A * M * (M - 1) * R1 * (R - 1) := by ring
        linarith
      have hcore : 0 < R1 * (M - 3 * R + 3) + R * (R - 1) := by
        have hdecomp : R1 * (M - 3 * R + 3) + R * (R - 1) =
            (R1 - R) ^ 2 + R1 * (M - R - R1) + 2 * R + 3 * (R1 - R) := by ring
        have hnonneg1 : 0 ≤ (R1 - R) ^ 2 := sq_nonneg _
        have hnonneg2 : 0 ≤ R1 * (M - R - R1) := mul_nonneg hR1pos.le (by linarith)
        linarith
      have hlhs : 4 * A * M * (M - 1) * R1 * (R - 1) <
          R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) := by
        have hid2 : R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) -
            4 * A * M * (M - 1) * R1 * (R - 1) =
            (A * M * (M - 1)) * (R1 * (M - 3 * R + 3) + R * (R - 1)) := by ring
        have hpos_f : 0 < A * M * (M - 1) := mul_pos (mul_pos hA hMpos) hM1
        have := mul_pos hpos_f hcore
        linarith
      linarith
    exact hfinal


end RazborovExpansion15

namespace ErdosCycleFrame
open Finset SimpleGraph
lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩


end ErdosCycleFrame


/-! Real specialization of the two-coordinate pipage rounding in @bigdegenenergy #260573 and the general-cost variant in merged @damred #344721. The unordered edge count uses @iskamag. This is infrastructure for transporting irrational certified capacities to actual integer halves. -/
namespace ErdosRealRounding
open Finset SimpleGraph
theorem quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) {a b : V} (hab : a ≠ b) (t : ℝ) :
    let xt : V → ℝ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℝ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℝ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

end ErdosRealRounding


/-! Real specialization of the two-coordinate pipage rounding in @bigdegenenergy #260573 and the general-cost variant in merged @damred #344721. The unordered edge count uses @iskamag. This is infrastructure for transporting irrational certified capacities to actual integer halves. -/
namespace ErdosRealRounding
open Finset SimpleGraph
theorem fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℝ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℝ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℝ) = (k : ℝ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℝ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℝ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℝ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℝ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℝ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℝ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℝ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) < (1 : ℝ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℝ := min (x a) (1 - x b)
      let d2 : ℝ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℝ → (V → ℝ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℝ, ∑ v : V, step t v = (k : ℝ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℝ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℝ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℝ → ℝ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℝ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℝ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

end ErdosRealRounding


/-! Real specialization of the two-coordinate pipage rounding in @bigdegenenergy #260573 and the general-cost variant in merged @damred #344721. The unordered edge count uses @iskamag. This is infrastructure for transporting irrational certified capacities to actual integer halves. -/
namespace ErdosRealRounding
open Finset SimpleGraph
theorem round_to {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (L:ℝ) (hL:0≤ L)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm:(Fintype.card V:ℝ)/2≤∑v:V,x v)
    (hedge : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤ 2*L) :
    ∃ S : Finset V, S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤ L := by
  have hh : (2:ℕ)*(Fintype.card V/2) ≤ Fintype.card V := Nat.mul_div_le _ _
  have hhq : (2:ℝ)*((Fintype.card V/2:ℕ):ℝ)≤(Fintype.card V:ℝ):=by exact_mod_cast hh
  have hsum : ((Fintype.card V/2:ℕ):ℝ)≤∑v:V,x v:=by linarith
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw[hk0];rfl, ?_⟩
    have eq:=ErdosCycleFrame.two_mul_induce_edgeSet_ncard G (∅:Finset V)
    simp only [sum_empty] at eq
    have he:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by omega
    rw[he];exact_mod_cast hL
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℝ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℝ := (k : ℝ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℝ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℝ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨S,hSk,?_⟩
    have eq: (2:ℝ)*((G.induce (S:Set V)).edgeSet.ncard:ℝ)=((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ):=by
      exact_mod_cast ErdosCycleFrame.two_mul_induce_edgeSet_ncard G S
    linarith [hSQ,hy_edge,hedge]
end ErdosRealRounding


namespace GraphAnti29
open Finset SimpleGraph
theorem weightedFill {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
 (w:V→ℝ)(nn:∀i,0≤ w i)(pos:0<(∑i,w i))(target r:ℝ)
 (tp:0< target)(tc:target≤(∑i,w i))(hq:target*(∑i,w i)+r^2≤2*r*(∑i,w i)):
 ∃x:V→ℝ,(∀i,0≤ x i ∧ x i≤ w i)∧(∑i,x i)=target∧
  (∑i,∑j,if G.Adj i j then x i*x j else 0)≤ r^2:=by
 classical
 let T:=∑i,w i
 let d (i:V):ℝ:=∑j,if G.Adj i j then w j else 0
 have ne:(univ:Finset V).Nonempty:=by
  by_contra ng
  have em:(univ:Finset V)=∅:=not_nonempty_iff_eq_empty.mp ng
  have z:T=0:=by dsimp only[T];rw[em,sum_empty]
  exact (ne_of_gt pos) z
 obtain ⟨k,_,maxi⟩:=univ.exists_max_image d ne
 let S:=univ.filter (G.Adj k)
 let D:ℝ:=d k
 have dm:(∑j∈S,w j)=D:=by unfold S D d;rw[sum_filter]
 have non:0≤ D:=by rw[←dm];exact sum_nonneg fun i _=> nn i
 have total:(∑i,∑j,if G.Adj i j then w i*w j else 0)≤ D*T:=by
  calc
   _=∑i,w i*d i:=by
    apply sum_congr rfl;intro i _;unfold d;rw[mul_sum]
    apply sum_congr rfl;intro j _;by_cases e:G.Adj i j <;> simp[e]
   _≤∑i,w i*D:=sum_le_sum fun i _=> mul_le_mul_of_nonneg_left (maxi i (mem_univ i)) (nn i)
   _=_:=by rw[←sum_mul,mul_comm]
 have ind (i:V)(hi:i∈S)(j:V)(hj:j∈S):¬G.Adj i j:=by
  intro ed
  exact tri {k,i,j} (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,ed⟩)
 by_cases big:target≤ D
 · have dp:0< D:=by linarith
   let c:ℝ:=target/D
   let x:V→ℝ:=fun i=> if i∈S then c*w i else 0
   have c0:0≤ c:=div_nonneg tp.le dp.le
   have c1:c≤1:=(div_le_one₀ dp).mpr big
   refine ⟨x,?_ ,?_ ,?_⟩
   · intro i;by_cases h:i∈S
     · simp[x,h,mul_nonneg c0 (nn i),mul_le_of_le_one_left (nn i) c1]
     · simp[x,h,nn i]
   · unfold x;rw[←sum_filter,←mul_sum]
     have eq:univ.filter (fun i:V=> i∈S)=S:=by ext i;simp
     rw[eq,dm];exact div_mul_cancel₀ _ dp.ne'
   · have zero:(∑i:V,∑j:V,if G.Adj i j then x i*x j else 0)=0:=by
      apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
      by_cases a:i∈S <;> by_cases b:j∈S <;> simp[x,a,b,ind]
     rw[zero];positivity
 · have dp:0< T-D:=by dsimp only[T];linarith
   let t:= (target-D)/(T-D)
   have t0:0≤ t:=div_nonneg (by linarith) dp.le
   have t1:t≤1:= (div_le_one₀ dp).mpr (by dsimp only[T];linarith)
   let x:V→ℝ:=fun i=> if i∈S then w i else t*w i
   have tsum:t*(T-D)=target-D:=by dsimp only[t];field_simp
   have boundScalar:t*D*T≤ r^2:=by
    have mul:=mul_le_mul_of_nonneg_right hq non
    have sq:=mul_nonneg pos.le (sq_nonneg (D-r))
    have hh:D*(target-D)*T≤ r^2*(T-D):=by dsimp only[T]at *;nlinarith only[mul,sq]
    unfold t
    rw[show ((target-D)/(T-D))*D*T=D*(target-D)*T/(T-D) by ring]
    exact (div_le_iff₀ dp).mpr hh
   refine ⟨x,?_ ,?_ ,?_⟩
   · intro i;by_cases h:i∈S <;> simp[x,h,nn,mul_nonneg t0 (nn i),mul_le_of_le_one_left (nn i) t1]
   · rw[←sum_add_sum_compl S x]
     have f1:(∑i∈S,x i)=D:=by
      rw[←dm];apply sum_congr rfl;intro i hi;simp[x,hi]
     have f2:(∑i∈Sᶜ,x i)=t*(∑i∈Sᶜ,w i):=by
      rw[mul_sum];apply sum_congr rfl;intro i hi;simp[x,mem_compl.mp hi]
     rw[f1,f2]
     have hz:(∑i∈Sᶜ,w i)=T-D:=by
      have q:=sum_add_sum_compl S w;rw[dm]at q;change D+_ =T at q;linarith
     rw[hz];linarith only[tsum]
   · have qle:(∑i,∑j,if G.Adj i j then x i*x j else 0)≤ t*(∑i,∑j,if G.Adj i j then w i*w j else 0):=by
      simp only[mul_sum];apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
      by_cases e:G.Adj i j
      · by_cases s:i∈S <;> by_cases r:j∈S
        · exact False.elim (ind i s j r e)
        · simp[x,s,r,e];nlinarith only
        · simp[x,s,r,e];nlinarith only
        · simp only[x,s,r,if_false,e,if_true];nlinarith only[mul_le_mul_of_nonneg_right (show t*t≤ t by nlinarith only[mul_nonneg t0 (sub_nonneg.mpr t1)]) (mul_nonneg (nn i) (nn j))]
      · simp[e]
     have h:=mul_le_mul_of_nonneg_left total t0
     nlinarith only[qle,h,boundScalar]

theorem sparseOfAnticomplete {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
 (u v:V→ℝ)(un:∀i,0≤ u i)(vn:∀i,0≤ v i)(box:∀i,u i+v i≤1)
 (ind:∀i j,G.Adj i j→ u i*u j=0)(anti:∀i j,G.Adj i j→ u i*v j=0)
 (condition:2*(Fintype.card V:ℝ)^2≤5*(∑i,v i)*(10*(∑i,u i)-(Fintype.card V:ℝ))):
 ∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 let N:ℝ:=Fintype.card V
 let a:=∑i,u i
 let c:=∑i,v i
 have finish (x:V→ℝ)(b:∀i,0≤ x i∧x i≤1)(sz:(∑i,x i)=N/2)
  (pay:25*(∑i,∑j,if G.Adj i j then x i*x j else 0)≤ N^2):
  ∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
  obtain ⟨S,ss,cost⟩:=ErdosRealRounding.round_to G x (N^2/50) (by positivity) b (by linarith) (by linarith only[pay])
  refine ⟨S,ss,?_⟩
  have q:50*((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤ N^2:=by linarith only[cost]
  dsimp only[N]at q;exact_mod_cast q
 by_cases zero:N=0
 · exact finish (fun _=>0) (fun _=> by norm_num) (by simp[zero]) (by simp[zero])
 have np:0< N:=lt_of_le_of_ne (by dsimp only[N];positivity) (Ne.symm zero)
 have ub (i):u i≤1:=by linarith only[box i,vn i]
 by_cases big:N/2≤ a
 · have ap:0< a:=by linarith
   let z:=N/(2*a)
   have z0:0≤ z:=by dsimp only[z];positivity
   have z1:z≤1:=(div_le_one₀ (by positivity)).mpr (by linarith)
   let x:V→ℝ:=fun i=> z*u i
   refine finish x (fun i=>⟨mul_nonneg z0 (un i),(mul_le_of_le_one_left (un i) z1).trans (ub i)⟩) ?_ ?_
   · dsimp only[x];rw[←mul_sum];change z*a=N/2;dsimp only[z];field_simp
   · have q:(∑i,∑j,if G.Adj i j then x i*x j else 0)=0:=by
      apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
      by_cases e:G.Adj i j
      · simp only[e,if_true,x];have h:=ind i j e;nlinarith only[congrArg (fun r:ℝ=> z*z*r) h]
      · simp[e]
     rw[q,mul_zero];positivity
 let d:=N/2-a
 let r:=N/5
 have dpos:0< d:=by dsimp only[d];linarith
 have cnon:0≤ c:=sum_nonneg fun i _=> vn i
 have sc:0< c*(a-N/10):=by change 2*N^2≤5*c*(10*a-N) at condition;nlinarith only[condition,sq_pos_of_pos np]
 have cp:0< c:=by
  by_contra! h
  have z:c=0:=le_antisymm h cnon
  rw[z,zero_mul]at sc;exact lt_irrefl _ sc
 have ap:0< a-N/10:=by by_contra! h;exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos cnon h)) sc
 have dc:d≤ c:=by
  by_contra! nb
  have mul:=mul_lt_mul_of_pos_right nb ap
  have sq:=sq_nonneg (a-3*N/10)
  dsimp only[d]at mul;change 2*N^2≤5*c*(10*a-N) at condition;nlinarith only[condition,mul,sq]
 have hq:d*c+r^2≤2*r*c:=by dsimp only[d,r];change 2*N^2≤5*c*(10*a-N) at condition;nlinarith only[condition]
 obtain ⟨y,yb,ym,yc⟩:=weightedFill G tri v vn cp d r dpos dc hq
 let x:V→ℝ:=fun i=> u i+y i
 have uny (i j)(e:G.Adj i j):u i*y j=0:=by
  rcases mul_eq_zero.mp (anti i j e) with z|z
  · simp[z]
  · have yz:y j=0:=le_antisymm (by simpa only[z] using (yb j).2) (yb j).1
    rw[yz,mul_zero]
 have eq:(∑i,∑j,if G.Adj i j then x i*x j else 0)=(∑i,∑j,if G.Adj i j then y i*y j else 0):=by
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  by_cases e:G.Adj i j
  · simp only[e,if_true,x];nlinarith only[ind i j e,uny i j e,uny j i e.symm]
  · simp[e]
 refine finish x (fun i=>⟨add_nonneg (un i) (yb i).1,by dsimp only[x];linarith only[box i,(yb i).2]⟩) ?_ ?_
 · dsimp only[x];rw[sum_add_distrib,ym];change a+d=N/2;dsimp only[d];ring
 · rw[eq];dsimp only[r]at yc;nlinarith only[yc]

theorem independentProfile {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)
 (bad:∀S:Set V,2*S.ncard+1≥ Fintype.card V→(Fintype.card V)^2<50*(G.induce S).edgeSet.ncard)
 (I:Set V)(hind:G.IsIndepSet I)(a:ℝ)(an:0≤ a)(ac:a≤(I.ncard:ℝ)):
 5*((Fintype.card V:ℝ)-(({v|∃u∈I,G.Adj u v}:Set V).ncard:ℝ)-a)*(10*a-(Fintype.card V:ℝ))<2*(Fintype.card V:ℝ)^2:=by
 classical
 let N:ℝ:=Fintype.card V
 let B:Finset V:=univ.filter (fun v=>∃u∈I,G.Adj u v)
 let J:=Bᶜ
 have inc:∀u∈I,u∈J:=by
  intro u hu;apply mem_compl.mpr;intro hb
  obtain ⟨v,hv,ed⟩:=(mem_filter.mp hb).2
  exact hind hv hu ed.ne ed
 have bb:B.card=({v|∃u∈I,G.Adj u v}:Set V).ncard:=by
  have eq:(B:Set V)={v|∃u∈I,G.Adj u v}:=by ext v;simp[B]
  rw[←eq,Set.ncard_coe_finset]
 let f:ℝ:=a/(I.ncard:ℝ)
 have f0:0≤ f:=div_nonneg an (by positivity)
 have f1:f≤1:=by
  by_cases hz:I.ncard=0
  · simp[f,hz]
  · exact (div_le_one₀ (by exact_mod_cast Nat.pos_of_ne_zero hz)).mpr ac
 let u:V→ℝ:=fun i=> if i∈I then f else 0
 let v:V→ℝ:=fun i=>(if i∈J then 1 else 0)-u i
 have un (i):0≤ u i:=by by_cases h:i∈I <;> simp[u,h,f0]
 have vn (i):0≤ v i:=by
  by_cases h:i∈I
  · simp[v,u,h,inc i h,f1]
  · simp[v,u,h];split <;> norm_num
 have box (i):u i+v i≤1:=by dsimp only[v];rw[add_sub_cancel];split <;> norm_num
 have ind (i j)(e:G.Adj i j):u i*u j=0:=by
  by_cases h:i∈I <;> by_cases q:j∈I <;> simp[u,h,q]
  exact False.elim (hind h q e.ne e)
 have cross (i j)(e:G.Adj i j):u i*v j=0:=by
  by_cases h:i∈I
  · have b:j∈B:=mem_filter.mpr ⟨mem_univ _,i,h,e⟩
    have cj:j∉J:=fun q=> mem_compl.mp q b
    have ij:j∉I:=fun q=> hind h q e.ne e
    simp[u,v,h,cj,ij]
  · simp[u,h]
 have um:(∑i,u i)=a:=by
  unfold u;rw[←sum_filter]
  have eq:univ.filter (fun i:V=> i∈I)=I.toFinset:=by ext i;simp
  rw[eq];simp only[sum_const,nsmul_eq_mul,←Set.ncard_eq_toFinset_card']
  change (I.ncard:ℝ)*f=a
  by_cases hz:I.ncard=0
  · have z:a=0:=le_antisymm (by simpa[hz]using ac) an
    simp[hz,z]
  · dsimp only[f];field_simp
 have vm:(∑i,v i)=N-(B.card:ℝ)-a:=by
  unfold v;rw[sum_sub_distrib,um,←sum_filter]
  have eq:univ.filter (fun i:V=> i∈J)=J:=by ext i;simp
  rw[eq];simp only[sum_const,nsmul_eq_mul,mul_one,J,card_compl]
  have hbcard:B.card≤ Fintype.card V:=card_le_univ B
  rw[Nat.cast_sub hbcard]
 by_contra! h
 rw[←bb]at h
 obtain ⟨S,sz,pay⟩:=sparseOfAnticomplete G tri u v un vn box ind cross (by rw[um,vm];exact h)
 exact (not_lt_of_ge pay) (bad (S:Set V) (by rw[Set.ncard_coe_finset,sz];omega))
end GraphAnti29

namespace ErdosExactR4Helpers26
open Finset SimpleGraph RazborovExpansion15
lemma lift_half {V : Type} [Fintype V] (G : SimpleGraph V) (R : Finset V)
    (h : ∃ T : Set (R : Set V), 2 * T.ncard + 1 ≥ Fintype.card (R : Set V) ∧
      50 * ((G.induce (R : Set V)).induce T).edgeSet.ncard ≤ Fintype.card (R : Set V) ^ 2) :
    ∃ S : Finset V, S ⊆ R ∧ 2 * S.card + 1 ≥ R.card ∧
      50 * (G.induce (S : Set V)).edgeSet.ncard ≤ R.card ^ 2 := by
  classical
  obtain ⟨T, hsize, hedges⟩ := h
  let U : Set V := Subtype.val '' T
  let e : (G.induce (R : Set V)).induce T ≃g G.induce U :=
    { toEquiv := Equiv.Set.image Subtype.val T Subtype.val_injective
      map_rel_iff' := Iff.rfl }
  have hcount : ((G.induce (R : Set V)).induce T).edgeSet.ncard =
      (G.induce U).edgeSet.ncard := by
    simpa only [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset] using e.card_edgeFinset_eq
  have hR : Fintype.card (R : Set V) = R.card := Fintype.card_coe R
  have hU : U.ncard = T.ncard := Set.ncard_image_of_injective _ Subtype.val_injective
  refine ⟨U.toFinset, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨x, _, rfl⟩ := (Set.mem_toFinset.mp hv : v ∈ U)
    exact x.property
  · rwa [← Set.ncard_eq_toFinset_card', hU, ← hR]
  · rwa [Set.coe_toFinset, ← hcount, ← hR]

lemma blocking_set {V : Type} [Fintype V] [DecidableEq V] (I N : Finset V)
    (hNI : Disjoint N I) (hsmall : 2 * I.card ≤ Fintype.card V) :
    ∃ D : Finset V, Disjoint I D ∧ D.card = I.card ∧ (N \ D).card = N.card - I.card := by
  have hsub : N ⊆ Iᶜ := fun x hx => mem_compl.mpr (disjoint_left.mp hNI hx)
  by_cases h : I.card ≤ N.card
  · obtain ⟨D, hd, hc⟩ := Finset.exists_subset_card_eq h
    exact ⟨D, hNI.symm.mono_right hd, hc, by rw [card_sdiff_of_subset hd, hc]⟩
  · obtain ⟨D, hn, hd, hc⟩ := Finset.exists_subsuperset_card_eq hsub (by omega)
      (by rw [card_compl]; omega : I.card ≤ Iᶜ.card)
    have hdis : Disjoint I D := disjoint_left.mpr fun x hx hd' => (mem_compl.mp (hd hd')) hx
    exact ⟨D, hdis, hc, by rw [sdiff_eq_empty_iff_subset.mpr hn, card_empty]; omega⟩

lemma residual_edges {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hbad : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hsmaller : ∀ R : Finset V, R.card < Fintype.card V →
      ∃ S : Finset V, S ⊆ R ∧ 2 * S.card + 1 ≥ R.card ∧
        50 * (G.induce (S : Set V)).edgeSet.ncard ≤ R.card ^ 2)
    (I D : Finset V) (hne : I.Nonempty) (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hdis : Disjoint I D) (heq : D.card = I.card) :
    2 * I.card * (Fintype.card V - I.card) <
      25 * ∑ w ∈ (I ∪ D)ᶜ, (I.filter (G.Adj w)).card := by
  let R := (I ∪ D)ᶜ
  have hrn : R.card + 2 * I.card = Fintype.card V := by
    have h := Finset.card_add_card_compl (I ∪ D)
    rw [card_union_of_disjoint hdis, heq] at h
    change (I ∪ D)ᶜ.card + 2 * I.card = _
    omega
  have hpos := Finset.card_pos.mpr hne
  obtain ⟨S, hs, hsc, hse⟩ := hsmaller R (by omega)
  have hIS : Disjoint I S := disjoint_left.mpr fun x hx hxS =>
    (mem_compl.mp (hs hxS)) (mem_union_left D hx)
  have hc : 2 * (I ∪ S).card + 1 ≥ Fintype.card V := by
    rw [card_union_of_disjoint hIS]; omega
  have hb := hbad ((I ∪ S : Finset V) : Set V) (by rwa [Set.ncard_coe_finset])
  have hcount := two_mul_induce_edgeSet_ncard G (I ∪ S)
  rw [sum_adj_union_indep G hIS hi, ← two_mul_induce_edgeSet_ncard G S] at hcount
  have hsum : (∑ w ∈ S, (I.filter (G.Adj w)).card) ≤ ∑ w ∈ R, (I.filter (G.Adj w)).card :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
  change 2 * I.card * (Fintype.card V - I.card) < 25 * ∑ w ∈ R, (I.filter (G.Adj w)).card
  rw [← hrn, show R.card + 2 * I.card - I.card = R.card + I.card by omega]
  rw [← hrn] at hb
  nlinarith only [hb, hcount, hse, hsum]

lemma expansion {V : Type} [Fintype V] (G : SimpleGraph V)
    (hbad : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (hsmaller : ∀ R : Finset V, R.card < Fintype.card V →
      ∃ S : Finset V, S ⊆ R ∧ 2 * S.card + 1 ≥ R.card ∧
        50 * (G.induce (S : Set V)).edgeSet.ncard ≤ R.card ^ 2)
    (I : Finset V) (hne : I.Nonempty) (hI : G.IsIndepSet (I : Set V)) :
    23 * I.card + 2 * Fintype.card V <
      25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard := by
  classical
  let N := ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).toFinset
  have hi : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
    intro x hx y hy ha
    exact hI hx hy ha.ne ha
  have hNI : Disjoint N I := by
    refine disjoint_left.mpr ?_
    intro x hx hxI
    obtain ⟨y, hy, ha⟩ := Set.mem_toFinset.mp hx
    exact hi y hy x hxI ha
  have hsmall : 2 * I.card ≤ Fintype.card V := by
    by_contra! h
    have he : 2 * (G.induce (I : Set V)).edgeSet.ncard = 0 := by
      rw [two_mul_induce_edgeSet_ncard]
      apply Finset.sum_eq_zero
      intro w hw
      rw [card_eq_zero, filter_eq_empty_iff]
      exact hi w hw
    have hb := hbad (I : Set V) (by rw [Set.ncard_coe_finset]; omega)
    omega
  obtain ⟨D, hdis, heq, hdiff⟩ := blocking_set I N hNI hsmall
  have hlow := residual_edges G hbad hsmaller I D hne hi hdis heq
  let R := (I ∪ D)ᶜ
  have hfilter : ∀ w ∈ R, w ∉ N \ D → (I.filter (G.Adj w)).card = 0 := by
    intro w hw hnot
    rw [card_eq_zero, filter_eq_empty_iff]
    intro y hy hadj
    have hwD : w ∉ D := fun h => (mem_compl.mp hw) (mem_union_right I h)
    exact hnot (mem_sdiff.mpr ⟨Set.mem_toFinset.mpr ⟨y, hy, hadj.symm⟩, hwD⟩)
  have hsum : (∑ w ∈ R, (I.filter (G.Adj w)).card) ≤ (N \ D).card * I.card := by
    calc
      _ = ∑ w ∈ R.filter (· ∈ N \ D), (I.filter (G.Adj w)).card := by
        symm
        apply Finset.sum_subset (filter_subset _ _)
        intro w hw hnot
        exact hfilter w hw (fun h => hnot (mem_filter.mpr ⟨hw, h⟩))
      _ ≤ ∑ _w ∈ R.filter (· ∈ N \ D), I.card :=
        Finset.sum_le_sum (fun _ _ => card_filter_le _ _)
      _ ≤ (N \ D).card * I.card := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card (fun _ hw => (mem_filter.mp hw).2))
  have hmul : (2 * (Fintype.card V - I.card)) * I.card < (25 * (N \ D).card) * I.card := by
    change 2 * I.card * (Fintype.card V - I.card) < 25 * ∑ w ∈ R, (I.filter (G.Adj w)).card at hlow
    calc
      _ = 2 * I.card * (Fintype.card V - I.card) := by ring
      _ < _ := hlow
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 25 hsum
  have hlt := Nat.lt_of_mul_lt_mul_right hmul
  rw [hdiff] at hlt
  change 23 * I.card + 2 * Fintype.card V < 25 * _
  rw [Set.ncard_eq_toFinset_card']
  change 23 * I.card + 2 * Fintype.card V < 25 * N.card
  omega
end ErdosExactR4Helpers26

namespace SparseStrongExpansion29
theorem strong(T a b:ℝ)(tp:0< T)(ac:5*a≤2*T)(hall:23*a+2*T<25*b)
 (anti:∀t:ℝ,0≤ t→ t≤ a→5*(T-b-t)*(10*t-T)<2*T^2):80*a+3*T<70*b:=by
 by_cases low:a≤ T/6
 · linarith only[hall,low]
 · by_cases mid:a≤3*T/10
   · have ap:0≤ a:=by linarith only[tp,low]
     have f:=anti a ap le_rfl
     by_contra! h
     have c:T-b-a≥(67*T-150*a)/70:=by linarith only[h]
     have g:0≤10*a-T:=by linarith only[tp,low]
     have p:=mul_le_mul_of_nonneg_right c g
     have k:=mul_nonneg (show 0≤ a-T/6 by linarith only[low]) (show 0≤19*T/50-a by linarith only[mid,tp])
     nlinarith only[f,p,k]
   · have f:=anti (3*T/10) (by linarith only[tp]) (le_of_not_ge mid)
     have h:T/2< b:=by
      by_contra! no
      have z:=mul_nonneg (show 0≤ T/2-b by linarith only[no]) tp.le
      nlinarith only[f,z]
     linarith only[h,ac]

end SparseStrongExpansion29

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → type_of% @Erdos128.erdos_128 :=by
 intro low high V _ G bad tri
 classical
 have all(n:ℕ):∀(U:Type)[Fintype U](H:SimpleGraph U),Fintype.card U=n→ H.CliqueFree 3→
  ∃S:Set U,2*S.ncard+1≥ Fintype.card U∧50*(H.induce S).edgeSet.ncard≤(Fintype.card U)^2:=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    intro U _ H sz tr
    by_contra ng
    have hb:∀S:Set U,2*S.ncard+1≥ Fintype.card U→50*(H.induce S).edgeSet.ncard>(Fintype.card U)^2:=by
     intro S hs;exact lt_of_not_ge (fun cheap=> ng ⟨S,hs,cheap⟩)
    have hp:0< Fintype.card U:=by
     by_contra! h;have hz:Fintype.card U=0:=by omega
     have z:=hb (∅:Set U) (by simp[hz]);simp[hz]at z
     have empty:(H.induce (∅:Set U)).edgeSet=∅:=by
      rw[Set.eq_empty_iff_forall_notMem];intro e;induction e using Sym2.inductionOn with
      | hf a b=> exact False.elim a.property
     simp[empty]at z
    have smaller:∀R:Finset U,R.card< Fintype.card U→∃T:Finset U,T⊆R∧2*T.card+1≥ R.card∧50*(H.induce (T:Set U)).edgeSet.ncard≤ R.card^2:=by
     intro R hr
     apply ErdosExactR4Helpers26.lift_half H R
     apply ih R.card (hr.trans_eq sz) (R:Set U) (H.induce (R:Set U)) (Fintype.card_coe R)
     intro S hs;obtain ⟨a,b,c,ab,ac,bc,_⟩:=is3Clique_iff.mp hs
     exact tr {a.val,b.val,c.val} (is3Clique_iff.mpr ⟨a.val,b.val,c.val,ab,ac,bc,rfl⟩)
    have ac:∀I:Set U,H.IsIndepSet I→5*I.ncard<2*Fintype.card U:=fun I hi=> RazborovExpansion15.five_mul_indep_lt_two_mul_card H tr hb I hi
    have old:∀I:Set U,I.Nonempty→ H.IsIndepSet I→23*I.ncard+2*Fintype.card U<25*({v|∃u∈I,H.Adj u v}:Set U).ncard:=by
     intro I ine hi
     have e:((I.toFinset:Finset U):Set U)=I:=by simp
     have q:=ErdosExactR4Helpers26.expansion H hb smaller I.toFinset (by obtain ⟨i,hi⟩:=ine;exact ⟨i,Set.mem_toFinset.mpr hi⟩) (by rwa[e])
     have eq:({v:U|∃u∈I.toFinset,H.Adj u v}:Set U)={v|∃u∈I,H.Adj u v}:=by ext v;simp[Set.mem_toFinset]
     rw[←Set.ncard_eq_toFinset_card',eq]at q;exact q
    have anti:∀I:Set U,H.IsIndepSet I→∀a:ℝ,0≤ a→ a≤(I.ncard:ℝ)→5*((Fintype.card U:ℝ)-(({v|∃u∈I,H.Adj u v}:Set U).ncard:ℝ)-a)*(10*a-(Fintype.card U:ℝ))<2*(Fintype.card U:ℝ)^2:=fun I hi a an ab=> GraphAnti29.independentProfile H tr (fun S hs=> by have q:=hb S hs;omega) I hi a an ab
    have improved:∀I:Set U,I.Nonempty→ H.IsIndepSet I→80*I.ncard+3*Fintype.card U<70*({v|∃u∈I,H.Adj u v}:Set U).ncard:=by
     intro I ine hi
     have cap:5*(I.ncard:ℝ)≤2*(Fintype.card U:ℝ):=by exact_mod_cast (ac I hi).le
     have hall:23*(I.ncard:ℝ)+2*(Fintype.card U:ℝ)<25*(({v|∃u∈I,H.Adj u v}:Set U).ncard:ℝ):=by exact_mod_cast old I ine hi
     have p:=SparseStrongExpansion29.strong (Fintype.card U:ℝ) (I.ncard:ℝ) (({v|∃u∈I,H.Adj u v}:Set U).ncard:ℝ) (by exact_mod_cast hp) cap hall (anti I hi)
     exact_mod_cast p
    by_cases small:∀I:Set U,H.IsIndepSet I→10*I.ncard<3*Fintype.card U
    · exact ng (low U H tr ac old improved anti small)
    · push Not at small
      exact ng (high U H tr ac old improved anti small)
 obtain ⟨S,ss,pay⟩:=all (Fintype.card V) V G rfl tri
 exact (not_lt_of_ge pay) (bad S ss)
end OMA.R_Erdos128_erdos_128_R15
