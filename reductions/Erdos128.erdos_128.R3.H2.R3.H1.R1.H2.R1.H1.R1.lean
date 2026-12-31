import OMAReductions.R_Erdos128_erdos_128_R3_H2_R3_H1_R1_H2_R1

-- Reduction Erdos128.erdos_128.R3.H2.R3.H1.R1.H2.R1.H1.R1 of step Erdos128.erdos_128.R3.H2.R3.H1.R1.H2.R1.H1
-- Credit: @smwphdb

/-
# Structural and density-split reduction of `Erdos128.erdos_128.R3.H2.R3.H1.R1.H2.R1.H1`

Assuming a maximal triangle-free non-3-colorable graph `G` on `n` vertices (`10 < n`, `4 ∣ n`)
satisfies the hypotheses of `OMA.R_Erdos128_erdos_128_R3_H2_R3_H1_R1_H2_R1.H1` and admits no
sparse half-set, we prove five exact all-finite-`n` structural theorems and split at `8 * e(G) ≤ n^2`
(where `indep_edge_lower_bound` sharpens `α(G) < 2n/5` to the exact rational bound `α(G) < 3n/8`):

1. `indep_edge_lower_bound`: `2 * n * (n - |I|)^2 < 25 * (n - 2 * |I|) * e(G)` for every
   independent set `I`.
2. `pointwise_deg_nb_lt` / `sum_deg_sq_lt`: `27 * ∑ d(v)^2 + 2 * n^3 < 33 * n * e(G)`.
3. `edge_density_window`: combining (2) with Cauchy–Schwarz yields
   `(12 * e - n^2) * (9 * e - 2 * n^2) < 0`, forcing `n^2 / 12 < e(G) < 2 * n^2 / 9`.
4. `edge_neighborhood_bound`: for every edge `u ~ v`,
   `4 * (n - d(u) - d(v))^2 * n^2 + 50 * (n - 2 d(u)) * (n - 2 d(v)) * e(N(u), N(v)) <`
   `  50 * (n - 2 d(u)) * (n - 2 d(v)) * e(G)`.
5. `covering_pair_bounds`: any non-adjacent covering pair `(u, w)` (`n ≤ 2 * |N(u) ∪ N(w)|`)
   satisfies `u ≠ w`, `(N(u) ∩ N(w)).Nonempty` (from maximality),
   `25 * |N(u) ∪ N(w)| + 23 * |N(u) ∩ N(w)| < 23 * n` (from `hexp` on `N(u) ∩ N(w)`),
   the bipartite cross-edge lower bounds
   `|N(w) \ N(u)| * n^2 < 25 * (n - 2 d(u)) * e(N(u) \ N(w), N(w) \ N(u))` and its symmetric twin,
   and `8 * n^2 < 25 * (n - 2 * |N(u) ∩ N(w)|)^2`.
-/

open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R3
open OMA.R_Erdos128_erdos_128_R3_H2_R3.IndependenceBound

namespace OMA.R_Erdos128_erdos_128_R3_H2_R3_H1_R1_H2_R1_H1_R1

/-- Membership in `G.neighborFinset u` implies adjacency to `u`. -/
private lemma adj_of_mem_neighborFinset {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u x : V} (hx : x ∈ G.neighborFinset u) :
    G.Adj u x := by
  simpa [SimpleGraph.mem_neighborFinset] using hx

/-- Exact existential form of the master averaging bound over `r`-subsets `S ⊆ R` added to a
disjoint independent set `I`. -/
private lemma exists_subset_avg_le {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I R : Finset V} {r : ℕ}
    (hdisj : Disjoint I R)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hr1 : 1 ≤ r) (hrR : r ≤ R.card) (hR2 : 2 ≤ R.card) :
    ∃ S ⊆ R, S.card = r ∧
      2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard * R.card * (R.card - 1) ≤
        2 * r * (R.card - 1) * (∑ w ∈ R, (I.filter (G.Adj w)).card) +
        r * (r - 1) * (∑ u ∈ R, (R.filter (G.Adj u)).card) := by
  have hne : (R.powersetCard r).Nonempty := Finset.powersetCard_nonempty.mpr hrR
  obtain ⟨S₀, hS₀, hmin⟩ := Finset.exists_min_image (R.powersetCard r)
    (fun S => 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) hne
  have hle := avg_indep_union_ge G hdisj hI hr1 hrR hR2 (fun S hS => hmin S hS)
  have hS₀' := Finset.mem_powersetCard.mp hS₀
  exact ⟨S₀, hS₀'.1, hS₀'.2, hle⟩

/-- Simplified quadratic-denominator form of `exists_subset_avg_le`. -/
private lemma avg_indep_union_sq {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I R : Finset V} {r : ℕ}
    (hdisj : Disjoint I R)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hr1 : 1 ≤ r) (hrR : r ≤ R.card) (hR2 : 2 ≤ R.card) :
    ∃ S ⊆ R, S.card = r ∧
      2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard * R.card ^ 2 ≤
        2 * r * R.card * (∑ w ∈ R, (I.filter (G.Adj w)).card) +
        r ^ 2 * (∑ u ∈ R, (R.filter (G.Adj u)).card) := by
  obtain ⟨S, hSR, hScard, havg⟩ := exists_subset_avg_le G hdisj hI hr1 hrR hR2
  refine ⟨S, hSR, hScard, ?_⟩
  set eS := 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard
  set c := ∑ w ∈ R, (I.filter (G.Adj w)).card
  set two_eR := ∑ u ∈ R, (R.filter (G.Adj u)).card
  have havg' : eS * R.card * (R.card - 1) ≤ 2 * r * (R.card - 1) * c + r * (r - 1) * two_eR := havg
  have hrr : R.card * (r * (r - 1)) ≤ r ^ 2 * (R.card - 1) := by
    have hz : (R.card : ℤ) * ((r : ℤ) * ((r : ℤ) - 1)) ≤ (r : ℤ) ^ 2 * ((R.card : ℤ) - 1) := by
      have hdiff : (r : ℤ) ^ 2 * ((R.card : ℤ) - 1) - (R.card : ℤ) * ((r : ℤ) * ((r : ℤ) - 1)) =
          (r : ℤ) * ((R.card : ℤ) - (r : ℤ)) := by ring
      have h1 : (0 : ℤ) ≤ r := by omega
      have h2 : (0 : ℤ) ≤ (R.card : ℤ) - (r : ℤ) := by omega
      nlinarith
    zify [hr1, show 1 ≤ R.card by omega]
    exact hz
  have hstep : (R.card - 1) * (eS * R.card ^ 2) ≤ (R.card - 1) * (2 * r * R.card * c + r ^ 2 * two_eR) := by
    calc (R.card - 1) * (eS * R.card ^ 2)
        = R.card * (eS * R.card * (R.card - 1)) := by ring
      _ ≤ R.card * (2 * r * (R.card - 1) * c + r * (r - 1) * two_eR) := Nat.mul_le_mul_left R.card havg'
      _ = (R.card - 1) * (2 * r * R.card * c) + R.card * (r * (r - 1)) * two_eR := by ring
      _ ≤ (R.card - 1) * (2 * r * R.card * c) + r ^ 2 * (R.card - 1) * two_eR :=
          Nat.add_le_add_left (Nat.mul_le_mul_right two_eR hrr) _
      _ = (R.card - 1) * (2 * r * R.card * c + r ^ 2 * two_eR) := by ring
  exact Nat.le_of_mul_le_mul_left hstep (by omega)

/-- Averaging a nonnegative weight `f` over `r`-subsets of a finset `S`. -/
private lemma exists_subset_sum_le {V : Type} [DecidableEq V]
    (S : Finset V) (f : V → ℕ) {r : ℕ} (hr1 : 1 ≤ r) (hrS : r ≤ S.card) :
    ∃ J ⊆ S, J.card = r ∧ S.card * (∑ z ∈ J, f z) ≤ r * (∑ z ∈ S, f z) := by
  have hne : (S.powersetCard r).Nonempty := Finset.powersetCard_nonempty.mpr hrS
  obtain ⟨J₀, hJ₀, hmin⟩ := Finset.exists_min_image (S.powersetCard r) (fun J => ∑ z ∈ J, f z) hne
  have hJ₀' := Finset.mem_powersetCard.mp hJ₀
  refine ⟨J₀, hJ₀'.1, hJ₀'.2, ?_⟩
  have hsum_le : S.card.choose r * (∑ z ∈ J₀, f z) ≤ ∑ J ∈ S.powersetCard r, ∑ z ∈ J, f z := by
    calc S.card.choose r * (∑ z ∈ J₀, f z)
        = ∑ _J ∈ S.powersetCard r, ∑ z ∈ J₀, f z := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
      _ ≤ ∑ J ∈ S.powersetCard r, ∑ z ∈ J, f z := Finset.sum_le_sum hmin
  have hsum_eq : ∑ J ∈ S.powersetCard r, ∑ z ∈ J, f z =
      (S.card - 1).choose (r - 1) * ∑ z ∈ S, f z := by
    calc ∑ J ∈ S.powersetCard r, ∑ z ∈ J, f z
        = ∑ J ∈ S.powersetCard r, ∑ z ∈ S, if z ∈ J then f z else 0 := by
          apply Finset.sum_congr rfl
          intro J hJ
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hJ).1]
      _ = ∑ z ∈ S, ∑ J ∈ S.powersetCard r, if z ∈ J then f z else 0 := Finset.sum_comm
      _ = ∑ z ∈ S, ((S.powersetCard r).filter (z ∈ ·)).card * f z := by
          apply Finset.sum_congr rfl
          intro z _
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ = ∑ z ∈ S, (S.card - 1).choose (r - 1) * f z := by
          apply Finset.sum_congr rfl
          intro z hz
          rw [card_powersetCard_mem S hz hr1]
      _ = (S.card - 1).choose (r - 1) * ∑ z ∈ S, f z := by rw [← Finset.mul_sum]
  rw [hsum_eq] at hsum_le
  have hch : S.card.choose r * r = S.card * (S.card - 1).choose (r - 1) := by
    have := Nat.add_one_mul_choose_eq (S.card - 1) (r - 1)
    rw [show S.card - 1 + 1 = S.card by omega, show r - 1 + 1 = r by omega] at this
    linarith
  have hkey : S.card.choose r * (S.card * ∑ z ∈ J₀, f z) ≤ S.card.choose r * (r * ∑ z ∈ S, f z) := by
    calc S.card.choose r * (S.card * ∑ z ∈ J₀, f z)
        = S.card * (S.card.choose r * ∑ z ∈ J₀, f z) := by ring
      _ ≤ S.card * ((S.card - 1).choose (r - 1) * ∑ z ∈ S, f z) := Nat.mul_le_mul_left S.card hsum_le
      _ = (S.card * (S.card - 1).choose (r - 1)) * ∑ z ∈ S, f z := by ring
      _ = (S.card.choose r * r) * ∑ z ∈ S, f z := by rw [← hch]
      _ = S.card.choose r * (r * ∑ z ∈ S, f z) := by ring
  exact Nat.le_of_mul_le_mul_left hkey (Nat.choose_pos hrS)

/-- Twice the number of edges equals the sum of vertex degrees. -/
private lemma two_mul_edgeSet_ncard_eq_sum_deg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeSet.ncard = ∑ u ∈ (Finset.univ : Finset V), (G.neighborFinset u).card := by
  have heq : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [heq, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  apply Finset.sum_congr rfl
  intro u _
  rw [← SimpleGraph.card_neighborFinset_eq_degree]

/-- For an independent set `I` and `R = univ \ I`, twice the edge count decomposes into
`2 * e(I, R) + 2 * e(R)`. -/
private lemma two_mul_edgeSet_ncard_split_indep {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I : Finset V}
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    let R := (Finset.univ : Finset V) \ I
    2 * G.edgeSet.ncard =
      2 * (∑ w ∈ R, (I.filter (G.Adj w)).card) + ∑ u ∈ R, (R.filter (G.Adj u)).card := by
  intro R
  have hdisj : Disjoint I R := Finset.disjoint_sdiff
  have hunion : I ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I)
  have h1 := sum_adj_union_indep G hdisj hI
  rw [hunion] at h1
  rw [two_mul_edgeSet_ncard_eq_sum_deg, ← h1]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.neighborFinset_eq_filter]

/-- Any independent set `I` with `2 * |I| < n` forces `4 * (n - |I|)^2 < 25 * (2 * e(V \ I))`. -/
private lemma complement_two_edges_gt {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h4 : 4 ∣ Fintype.card V) (hn_pos : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    {I : Finset V} (h2I : 2 * I.card < Fintype.card V) :
    let R := (Finset.univ : Finset V) \ I
    4 * R.card ^ 2 < 25 * (∑ u ∈ R, (R.filter (G.Adj u)).card) := by
  intro R
  set n := Fintype.card V
  have hn4 : 4 ≤ n := Nat.le_of_dvd hn_pos h4
  have hR_card : R.card = n - I.card := by
    dsimp only [R]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  set m := n / 2
  have h2m : 2 * m = n := by omega
  have hm2 : 2 ≤ m := by omega
  have hm_ltR : m < R.card := by omega
  have hR2 : 2 ≤ R.card := by omega
  obtain ⟨S, hSR, hScard, havg⟩ := exists_subset_avg_le G (I := ∅) (R := R) (r := m)
    (Finset.disjoint_empty_left R) (fun _ hx => (Finset.notMem_empty _ hx).elim)
    (by omega) (by omega) hR2
  have hzero : ∑ w ∈ R, ((∅ : Finset V).filter (G.Adj w)).card = 0 := by simp
  rw [hzero, mul_zero, zero_add] at havg
  have hS_gt : n ^ 2 < 50 * (G.induce ((∅ ∪ S : Finset V) : Set V)).edgeSet.ncard := by
    apply hH
    rw [Finset.empty_union, Set.ncard_coe_finset, hScard]
    omega
  set two_eR := ∑ u ∈ R, (R.filter (G.Adj u)).card
  have hRpos : 0 < R.card * (R.card - 1) := Nat.mul_pos (by omega) (by omega)
  have hstep1 : n ^ 2 * R.card * (R.card - 1) < 25 * m * (m - 1) * two_eR := by
    have h1 := Nat.mul_lt_mul_of_pos_right hS_gt hRpos
    have h2 := Nat.mul_le_mul_left 25 havg
    calc n ^ 2 * R.card * (R.card - 1)
        = n ^ 2 * (R.card * (R.card - 1)) := by ring
      _ < 50 * (G.induce ((∅ ∪ S : Finset V) : Set V)).edgeSet.ncard * (R.card * (R.card - 1)) := h1
      _ = 25 * (2 * (G.induce ((∅ ∪ S : Finset V) : Set V)).edgeSet.ncard * R.card * (R.card - 1)) := by ring
      _ ≤ 25 * (m * (m - 1) * two_eR) := h2
      _ = 25 * m * (m - 1) * two_eR := by ring
  have hstep2 : 4 * m * R.card * (R.card - 1) < 25 * (m - 1) * two_eR := by
    have h1 : m * (4 * m * R.card * (R.card - 1)) < m * (25 * (m - 1) * two_eR) := by
      have heq1 : m * (4 * m * R.card * (R.card - 1)) = n ^ 2 * R.card * (R.card - 1) := by
        rw [← h2m]; ring
      have heq2 : m * (25 * (m - 1) * two_eR) = 25 * m * (m - 1) * two_eR := by ring
      linarith
    exact Nat.lt_of_mul_lt_mul_left h1
  have hstep3 : (m - 1) * (4 * R.card ^ 2) < 4 * m * R.card * (R.card - 1) := by
    have hz : ((m : ℤ) - 1) * (4 * (R.card : ℤ) ^ 2) <
        4 * (m : ℤ) * (R.card : ℤ) * ((R.card : ℤ) - 1) := by
      have hdiff : 4 * (m : ℤ) * (R.card : ℤ) * ((R.card : ℤ) - 1) -
          ((m : ℤ) - 1) * (4 * (R.card : ℤ) ^ 2) =
          4 * (R.card : ℤ) * ((R.card : ℤ) - (m : ℤ)) := by ring
      have h1 : (0 : ℤ) < R.card := by omega
      have h2 : (0 : ℤ) < (R.card : ℤ) - (m : ℤ) := by omega
      nlinarith
    zify [show 1 ≤ m by omega, show 1 ≤ R.card by omega]
    exact hz
  have hstep4 : (m - 1) * (4 * R.card ^ 2) < (m - 1) * (25 * two_eR) := by
    have hcomm : 25 * (m - 1) * two_eR = (m - 1) * (25 * two_eR) := by ring
    linarith
  exact Nat.lt_of_mul_lt_mul_left hstep4

/-- Theorem 1 (Independent-set edge lower bound): for every independent set `I`,
`2 * n * (n - |I|)^2 < 25 * (n - 2 * |I|) * e(G)`. -/
private theorem indep_edge_lower_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h4 : 4 ∣ Fintype.card V) (hn_pos : 0 < Fintype.card V)
    (h5indep : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (I : Finset V) (hIset : G.IsIndepSet (I : Set V)) :
    2 * Fintype.card V * (Fintype.card V - I.card) ^ 2 <
      25 * (Fintype.card V - 2 * I.card) * G.edgeSet.ncard := by
  set n := Fintype.card V
  have hn4 : 4 ≤ n := Nat.le_of_dvd hn_pos h4
  have h5I : 5 * I.card < 2 * n := by
    have h := h5indep (I : Set V) hIset
    rwa [Set.ncard_coe_finset] at h
  have h2I : 2 * I.card < n := by omega
  have hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := fun x hx y hy hxy =>
    hIset hx hy (G.ne_of_adj hxy) hxy
  set R : Finset V := Finset.univ \ I
  have hR_card : R.card = n - I.card := by
    dsimp only [R]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  set m := n / 2
  set r := m - I.card
  have h2m : 2 * m = n := by omega
  have hr1 : 1 ≤ r := by omega
  have hr_leR : r ≤ R.card := by omega
  have hR2 : 2 ≤ R.card := by omega
  set c := ∑ w ∈ R, (I.filter (G.Adj w)).card
  set two_eR := ∑ u ∈ R, (R.filter (G.Adj u)).card
  have hsplit : 2 * G.edgeSet.ncard = 2 * c + two_eR :=
    two_mul_edgeSet_ncard_split_indep G hI
  have hcomp : 4 * R.card ^ 2 < 25 * two_eR :=
    complement_two_edges_gt G h4 hn_pos hH h2I
  obtain ⟨T, hTR, hTcard, havg2⟩ := avg_indep_union_sq G (I := I) (R := R) (r := r)
    Finset.disjoint_sdiff hI hr1 hr_leR hR2
  change 2 * (G.induce ((I ∪ T : Finset V) : Set V)).edgeSet.ncard * R.card ^ 2 ≤
      2 * r * R.card * c + r ^ 2 * two_eR at havg2
  have hT_gt : n ^ 2 < 50 * (G.induce ((I ∪ T : Finset V) : Set V)).edgeSet.ncard := by
    apply hH
    rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hTR),
      hTcard]
    omega
  have hz : (2 : ℤ) * (n : ℤ) * (R.card : ℤ) ^ 2 <
      25 * ((n : ℤ) - 2 * (I.card : ℤ)) * (G.edgeSet.ncard : ℤ) := by
    have hRpos : (0 : ℤ) < R.card := by omega
    have hT_z : (n : ℤ) ^ 2 < 50 * ((G.induce ((I ∪ T : Finset V) : Set V)).edgeSet.ncard : ℤ) := by
      exact_mod_cast hT_gt
    have havg2_z : 2 * ((G.induce ((I ∪ T : Finset V) : Set V)).edgeSet.ncard : ℤ) * (R.card : ℤ) ^ 2 ≤
        2 * (r : ℤ) * (R.card : ℤ) * (c : ℤ) + (r : ℤ) ^ 2 * (two_eR : ℤ) := by
      exact_mod_cast havg2
    have hsplit_z : 2 * (G.edgeSet.ncard : ℤ) = 2 * (c : ℤ) + (two_eR : ℤ) := by
      exact_mod_cast hsplit
    have hcomp_z : 4 * (R.card : ℤ) ^ 2 < 25 * (two_eR : ℤ) := by
      exact_mod_cast hcomp
    have hR_eq : (R.card : ℤ) = (m : ℤ) + (r : ℤ) := by omega
    have hn_eq : (n : ℤ) = 2 * (m : ℤ) := by omega
    have h2r_eq : 2 * (r : ℤ) = (n : ℤ) - 2 * (I.card : ℤ) := by omega
    have hmulT : 2 * (n : ℤ) ^ 2 * (R.card : ℤ) ^ 2 <
        50 * (2 * ((G.induce ((I ∪ T : Finset V) : Set V)).edgeSet.ncard : ℤ) * (R.card : ℤ) ^ 2) := by
      have hsq : (0 : ℤ) < (R.card : ℤ) ^ 2 := by positivity
      have hm := mul_lt_mul_of_pos_right hT_z hsq
      have hL : 2 * (n : ℤ) ^ 2 * (R.card : ℤ) ^ 2 = 2 * ((n : ℤ) ^ 2 * (R.card : ℤ) ^ 2) := by ring
      have hR : 50 * (2 * ((G.induce ((I ∪ T : Finset V) : Set V)).edgeSet.ncard : ℤ) * (R.card : ℤ) ^ 2) =
          2 * (50 * ((G.induce ((I ∪ T : Finset V) : Set V)).edgeSet.ncard : ℤ) * (R.card : ℤ) ^ 2) := by ring
      linarith
    have h1 : 2 * (n : ℤ) ^ 2 * (R.card : ℤ) ^ 2 <
        50 * (2 * (r : ℤ) * (R.card : ℤ) * (c : ℤ) + (r : ℤ) ^ 2 * (two_eR : ℤ)) := by
      linarith
    have halg : 50 * (2 * (r : ℤ) * (R.card : ℤ) * (c : ℤ) + (r : ℤ) ^ 2 * (two_eR : ℤ)) =
        100 * (r : ℤ) * (R.card : ℤ) * (G.edgeSet.ncard : ℤ) -
        50 * (r : ℤ) * (m : ℤ) * (two_eR : ℤ) := by
      have hc2 : 2 * (c : ℤ) = 2 * (G.edgeSet.ncard : ℤ) - (two_eR : ℤ) := by linarith
      calc 50 * (2 * (r : ℤ) * (R.card : ℤ) * (c : ℤ) + (r : ℤ) ^ 2 * (two_eR : ℤ))
          = 50 * ((r : ℤ) * (R.card : ℤ) * (2 * (c : ℤ)) + (r : ℤ) ^ 2 * (two_eR : ℤ)) := by ring
        _ = 50 * ((r : ℤ) * (R.card : ℤ) * (2 * (G.edgeSet.ncard : ℤ) - (two_eR : ℤ)) +
              (r : ℤ) ^ 2 * (two_eR : ℤ)) := by rw [hc2]
        _ = 100 * (r : ℤ) * (R.card : ℤ) * (G.edgeSet.ncard : ℤ) -
              50 * (r : ℤ) * ((R.card : ℤ) - (r : ℤ)) * (two_eR : ℤ) := by ring
        _ = 100 * (r : ℤ) * (R.card : ℤ) * (G.edgeSet.ncard : ℤ) -
              50 * (r : ℤ) * (m : ℤ) * (two_eR : ℤ) := by rw [hR_eq]; ring
    have hrm_pos : (0 : ℤ) < (r : ℤ) * (m : ℤ) := by
      have : (0 : ℤ) < r := by omega
      have : (0 : ℤ) < m := by omega
      positivity
    have h2 : 8 * (r : ℤ) * (m : ℤ) * (R.card : ℤ) ^ 2 < 50 * (r : ℤ) * (m : ℤ) * (two_eR : ℤ) := by
      have hm := mul_lt_mul_of_pos_left hcomp_z hrm_pos
      have hL : 8 * (r : ℤ) * (m : ℤ) * (R.card : ℤ) ^ 2 = 2 * ((r : ℤ) * (m : ℤ) * (4 * (R.card : ℤ) ^ 2)) := by ring
      have hR : 50 * (r : ℤ) * (m : ℤ) * (two_eR : ℤ) = 2 * ((r : ℤ) * (m : ℤ) * (25 * (two_eR : ℤ))) := by ring
      linarith
    have h3 : (2 * (n : ℤ) ^ 2 + 8 * (r : ℤ) * (m : ℤ)) * (R.card : ℤ) ^ 2 <
        100 * (r : ℤ) * (R.card : ℤ) * (G.edgeSet.ncard : ℤ) := by
      have h3_eq : (2 * (n : ℤ) ^ 2 + 8 * (r : ℤ) * (m : ℤ)) * (R.card : ℤ) ^ 2 =
          2 * (n : ℤ) ^ 2 * (R.card : ℤ) ^ 2 + 8 * (r : ℤ) * (m : ℤ) * (R.card : ℤ) ^ 2 := by ring
      linarith
    have h4eq : (2 * (n : ℤ) ^ 2 + 8 * (r : ℤ) * (m : ℤ)) * (R.card : ℤ) ^ 2 =
        (2 * (R.card : ℤ)) * (2 * (n : ℤ) * (R.card : ℤ) ^ 2) := by
      rw [hn_eq, hR_eq]; ring
    have h5eq : 100 * (r : ℤ) * (R.card : ℤ) * (G.edgeSet.ncard : ℤ) =
        (2 * (R.card : ℤ)) * (25 * ((n : ℤ) - 2 * (I.card : ℤ)) * (G.edgeSet.ncard : ℤ)) := by
      rw [← h2r_eq]; ring
    have h6 : (2 * (R.card : ℤ)) * (2 * (n : ℤ) * (R.card : ℤ) ^ 2) <
        (2 * (R.card : ℤ)) * (25 * ((n : ℤ) - 2 * (I.card : ℤ)) * (G.edgeSet.ncard : ℤ)) := by
      linarith
    exact lt_of_mul_lt_mul_left h6 (by omega)
  rw [← hR_card]
  zify [show 2 * I.card ≤ n by omega]
  exact hz

/-- Theorem 2a (Pointwise second-moment bound): for every vertex `v`,
`2 * (n - d(v))^2 + 25 * ∑ u ∈ N(v), d(u) < 25 * e(G)`. -/
private theorem pointwise_deg_nb_lt {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3)
    (h4 : 4 ∣ Fintype.card V) (hn_pos : 0 < Fintype.card V)
    (h5indep : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (v : V) :
    2 * (Fintype.card V - (G.neighborFinset v).card) ^ 2 +
      25 * (∑ u ∈ G.neighborFinset v, (G.neighborFinset u).card) <
      25 * G.edgeSet.ncard := by
  set n := Fintype.card V
  set Nv : Finset V := G.neighborFinset v
  set R : Finset V := Finset.univ \ Nv
  have hNv_indep : ∀ x ∈ Nv, ∀ y ∈ Nv, ¬ G.Adj x y := fun x hx y hy hxy =>
    OMA.R_Erdos128_erdos_128_R3.not_adj_of_cliqueFree_three hTF (adj_of_mem_neighborFinset hx) hxy
      (adj_of_mem_neighborFinset hy)
  have h5dv : 5 * Nv.card < 2 * n := by
    have h := h5indep (Nv : Set V) (fun x hx y hy _ hxy => hNv_indep x hx y hy hxy)
    rwa [Set.ncard_coe_finset] at h
  have h2dv : 2 * Nv.card < n := by omega
  have hR_card : R.card = n - Nv.card := by
    dsimp only [R]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hcomp : 4 * R.card ^ 2 < 25 * (∑ u ∈ R, (R.filter (G.Adj u)).card) :=
    complement_two_edges_gt G h4 hn_pos hH h2dv
  have hsplit : 2 * G.edgeSet.ncard =
      2 * (∑ w ∈ R, (Nv.filter (G.Adj w)).card) + ∑ u ∈ R, (R.filter (G.Adj u)).card :=
    two_mul_edgeSet_ncard_split_indep G hNv_indep
  have hcross : ∑ w ∈ R, (Nv.filter (G.Adj w)).card =
      ∑ u ∈ Nv, (G.neighborFinset u).card := by
    have hswap : ∑ w ∈ R, (Nv.filter (G.Adj w)).card = ∑ u ∈ Nv, (R.filter (G.Adj u)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro w _
      simp [G.adj_comm]
    rw [hswap]
    apply Finset.sum_congr rfl
    intro u hu
    rw [SimpleGraph.neighborFinset_eq_filter]
    congr 1
    ext w
    simp only [R, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨fun hwN => hNv_indep u hu w hwN h, h⟩⟩
  rw [hcross] at hsplit
  rw [hR_card] at hcomp
  omega

/-- Theorem 2b (Global second-moment bound): `27 * ∑ d(v)^2 + 2 * n^3 < 33 * n * e(G)`. -/
private theorem sum_deg_sq_lt {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3)
    (h4 : 4 ∣ Fintype.card V) (hn_pos : 0 < Fintype.card V)
    (h5indep : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    27 * (∑ v : V, (G.neighborFinset v).card ^ 2) + 2 * Fintype.card V ^ 3 <
      33 * Fintype.card V * G.edgeSet.ncard := by
  set n := Fintype.card V
  let d : V → ℕ := fun v => (G.neighborFinset v).card
  have h2e : 2 * G.edgeSet.ncard = ∑ u ∈ (Finset.univ : Finset V), d u :=
    two_mul_edgeSet_ncard_eq_sum_deg G
  have huniv_ne : (Finset.univ : Finset V).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hn_pos)
  have hv_lt : ∀ v ∈ (Finset.univ : Finset V),
      2 * (n - d v) ^ 2 + 25 * (∑ u ∈ G.neighborFinset v, d u) < 25 * G.edgeSet.ncard :=
    fun v _ => pointwise_deg_nb_lt G hTF h4 hn_pos h5indep hH v
  have hsum_lt := Finset.sum_lt_sum_of_nonempty huniv_ne hv_lt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hsum_lt
  have hsum_nb : ∑ v ∈ (Finset.univ : Finset V), ∑ u ∈ G.neighborFinset v, d u =
      ∑ u ∈ (Finset.univ : Finset V), d u ^ 2 := by
    have hrew : ∀ v : V, ∑ u ∈ G.neighborFinset v, d u =
        ∑ u ∈ (Finset.univ : Finset V), if G.Adj v u then d u else 0 := by
      intro v
      rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    have h1 : ∑ v ∈ (Finset.univ : Finset V), (if G.Adj v u then d u else 0) =
        ∑ _v ∈ G.neighborFinset u, d u := by
      rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      simp [G.adj_comm]
    rw [h1, Finset.sum_const, smul_eq_mul, sq]
  rw [hsum_nb] at hsum_lt
  have hsum_sq_z : ∑ v ∈ (Finset.univ : Finset V), ((n - d v : ℕ) : ℤ) ^ 2 =
      (n : ℤ) ^ 3 - 4 * (n : ℤ) * (G.edgeSet.ncard : ℤ) +
        ∑ v ∈ (Finset.univ : Finset V), ((d v : ℤ) ^ 2) := by
    have hpt : ∀ v ∈ (Finset.univ : Finset V),
        ((n - d v : ℕ) : ℤ) ^ 2 = (n : ℤ) ^ 2 - 2 * (n : ℤ) * (d v : ℤ) + (d v : ℤ) ^ 2 := by
      intro v _
      have hle : d v ≤ n := by
        dsimp only [d, n]
        exact Finset.card_le_univ _
      zify [hle]; ring
    calc ∑ v ∈ (Finset.univ : Finset V), ((n - d v : ℕ) : ℤ) ^ 2
        = ∑ v ∈ (Finset.univ : Finset V),
            (((n : ℤ) ^ 2 - 2 * (n : ℤ) * (d v : ℤ)) + (d v : ℤ) ^ 2) := by
          apply Finset.sum_congr rfl; intro v hv; exact hpt v hv
      _ = (∑ v ∈ (Finset.univ : Finset V), ((n : ℤ) ^ 2 - 2 * (n : ℤ) * (d v : ℤ))) +
            ∑ v ∈ (Finset.univ : Finset V), (d v : ℤ) ^ 2 := Finset.sum_add_distrib
      _ = ((∑ _v ∈ (Finset.univ : Finset V), (n : ℤ) ^ 2) -
            ∑ v ∈ (Finset.univ : Finset V), 2 * (n : ℤ) * (d v : ℤ)) +
            ∑ v ∈ (Finset.univ : Finset V), (d v : ℤ) ^ 2 := by rw [Finset.sum_sub_distrib]
      _ = ((n : ℤ) ^ 3 - 2 * (n : ℤ) * ∑ v ∈ (Finset.univ : Finset V), (d v : ℤ)) +
            ∑ v ∈ (Finset.univ : Finset V), (d v : ℤ) ^ 2 := by
          have hcard : (Fintype.card V : ℤ) = (n : ℤ) := rfl
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← Finset.mul_sum]
          ring
      _ = (n : ℤ) ^ 3 - 4 * (n : ℤ) * (G.edgeSet.ncard : ℤ) +
            ∑ v ∈ (Finset.univ : Finset V), (d v : ℤ) ^ 2 := by
          have h2e_z : 2 * (G.edgeSet.ncard : ℤ) = ∑ u ∈ (Finset.univ : Finset V), (d u : ℤ) := by
            exact_mod_cast h2e
          rw [← h2e_z]; ring
  have hsum_lt_z : 2 * (∑ v ∈ (Finset.univ : Finset V), ((n - d v : ℕ) : ℤ) ^ 2) +
      25 * (∑ v ∈ (Finset.univ : Finset V), (d v : ℤ) ^ 2) <
      (n : ℤ) * (25 * (G.edgeSet.ncard : ℤ)) := by
    exact_mod_cast hsum_lt
  have hfin_z : 27 * (∑ v ∈ (Finset.univ : Finset V), (d v : ℤ) ^ 2) + 2 * (n : ℤ) ^ 3 <
      33 * (n : ℤ) * (G.edgeSet.ncard : ℤ) := by
    linarith
  exact_mod_cast hfin_z

/-- Theorem 3 (Unconditional density window): combining `sum_deg_sq_lt` with Cauchy–Schwarz
yields `(12 * e - n^2) * (9 * e - 2 * n^2) < 0`, forcing `n^2 < 12 * e` and `9 * e < 2 * n^2`. -/
private theorem edge_density_window {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn_pos : 0 < Fintype.card V)
    (hsum_sq : 27 * (∑ v : V, (G.neighborFinset v).card ^ 2) + 2 * Fintype.card V ^ 3 <
      33 * Fintype.card V * G.edgeSet.ncard) :
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard ∧ 9 * G.edgeSet.ncard < 2 * Fintype.card V ^ 2 := by
  set n := Fintype.card V
  let d : V → ℕ := fun v => (G.neighborFinset v).card
  have h2e : 2 * G.edgeSet.ncard = ∑ u ∈ (Finset.univ : Finset V), d u :=
    two_mul_edgeSet_ncard_eq_sum_deg G
  have hcs : (∑ v ∈ (Finset.univ : Finset V), (d v : ℤ)) ^ 2 ≤
      (n : ℤ) * ∑ v ∈ (Finset.univ : Finset V), (d v : ℤ) ^ 2 := by
    have hnonneg : (0 : ℤ) ≤ ∑ u ∈ (Finset.univ : Finset V),
        ∑ v ∈ (Finset.univ : Finset V), ((d u : ℤ) - (d v : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
    have hexp : ∑ u ∈ (Finset.univ : Finset V),
        ∑ v ∈ (Finset.univ : Finset V), ((d u : ℤ) - (d v : ℤ)) ^ 2 =
        2 * (n : ℤ) * (∑ v ∈ (Finset.univ : Finset V), (d v : ℤ) ^ 2) -
        2 * (∑ v ∈ (Finset.univ : Finset V), (d v : ℤ)) ^ 2 := by
      have hinner : ∀ u ∈ (Finset.univ : Finset V),
          ∑ v ∈ (Finset.univ : Finset V), ((d u : ℤ) - (d v : ℤ)) ^ 2 =
          (n : ℤ) * (d u : ℤ) ^ 2 - 2 * (d u : ℤ) * (∑ v ∈ (Finset.univ : Finset V), (d v : ℤ)) +
          ∑ v ∈ (Finset.univ : Finset V), (d v : ℤ) ^ 2 := by
        intro u _
        have hrew : ∀ v ∈ (Finset.univ : Finset V),
            ((d u : ℤ) - (d v : ℤ)) ^ 2 =
            ((d u : ℤ) ^ 2 - 2 * (d u : ℤ) * (d v : ℤ)) + (d v : ℤ) ^ 2 := by
          intro v _; ring
        have hcard : (Fintype.card V : ℤ) = (n : ℤ) := rfl
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← Finset.mul_sum]
      have hcard : (Fintype.card V : ℤ) = (n : ℤ) := rfl
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      have h2 : ∑ u ∈ (Finset.univ : Finset V), 2 * (d u : ℤ) =
          2 * ∑ u ∈ (Finset.univ : Finset V), (d u : ℤ) := by rw [← Finset.mul_sum]
      rw [h2]; ring
    linarith
  have h2e_z : 2 * (G.edgeSet.ncard : ℤ) = ∑ v ∈ (Finset.univ : Finset V), (d v : ℤ) := by
    exact_mod_cast h2e
  have hsq_z : 27 * (∑ v ∈ (Finset.univ : Finset V), (d v : ℤ) ^ 2) + 2 * (n : ℤ) ^ 3 <
      33 * (n : ℤ) * (G.edgeSet.ncard : ℤ) := by
    exact_mod_cast hsum_sq
  have hn_z : (0 : ℤ) < n := by omega
  have hmul : 27 * (4 * (G.edgeSet.ncard : ℤ) ^ 2) + 2 * (n : ℤ) ^ 4 <
      33 * (n : ℤ) ^ 2 * (G.edgeSet.ncard : ℤ) := by
    have hcs' : 4 * (G.edgeSet.ncard : ℤ) ^ 2 ≤
        (n : ℤ) * ∑ v ∈ (Finset.univ : Finset V), (d v : ℤ) ^ 2 := by
      nlinarith
    nlinarith
  have hfact : (12 * (G.edgeSet.ncard : ℤ) - (n : ℤ) ^ 2) *
      (9 * (G.edgeSet.ncard : ℤ) - 2 * (n : ℤ) ^ 2) < 0 := by
    nlinarith
  have hlow_z : (n : ℤ) ^ 2 < 12 * (G.edgeSet.ncard : ℤ) := by
    by_contra h
    have h1 : 12 * (G.edgeSet.ncard : ℤ) ≤ (n : ℤ) ^ 2 := by omega
    have h2 : 9 * (G.edgeSet.ncard : ℤ) ≤ 2 * (n : ℤ) ^ 2 := by nlinarith
    have h3 : (0 : ℤ) ≤ (12 * (G.edgeSet.ncard : ℤ) - (n : ℤ) ^ 2) *
        (9 * (G.edgeSet.ncard : ℤ) - 2 * (n : ℤ) ^ 2) := by nlinarith
    linarith
  have hhigh_z : 9 * (G.edgeSet.ncard : ℤ) < 2 * (n : ℤ) ^ 2 := by
    nlinarith
  exact ⟨by exact_mod_cast hlow_z, by exact_mod_cast hhigh_z⟩

/-- One-sided edge-neighborhood half-set bound for an edge `u ~ v`. -/
private lemma edge_neighborhood_one_side {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3)
    (h4 : 4 ∣ Fintype.card V) (hn_pos : 0 < Fintype.card V)
    (h5indep : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    {u v : V} (huv : G.Adj u v) :
    let n := Fintype.card V
    let m := n / 2
    let ru := m - (G.neighborFinset u).card
    let rv := m - (G.neighborFinset v).card
    let e_uv := ∑ x ∈ G.neighborFinset u, ((G.neighborFinset v).filter (G.Adj x)).card
    let Su := ∑ x ∈ G.neighborFinset u, (G.neighborFinset x).card
    let Sv := ∑ y ∈ G.neighborFinset v, (G.neighborFinset y).card
    ((ru : ℤ) + (rv : ℤ)) ^ 2 * (n : ℤ) ^ 2 <
      50 * (ru : ℤ) * (rv : ℤ) * ((Su : ℤ) - (e_uv : ℤ)) +
      50 * (ru : ℤ) ^ 2 * ((G.edgeSet.ncard : ℤ) - (Sv : ℤ)) := by
  intro n m ru rv e_uv Su Sv
  have hn4 : 4 ≤ n := Nat.le_of_dvd hn_pos h4
  set Nu : Finset V := G.neighborFinset u
  set Nv : Finset V := G.neighborFinset v
  set W : Finset V := Finset.univ \ (Nu ∪ Nv)
  have hNu_indep : ∀ x ∈ Nu, ∀ y ∈ Nu, ¬ G.Adj x y := fun x hx y hy hxy =>
    OMA.R_Erdos128_erdos_128_R3.not_adj_of_cliqueFree_three hTF (adj_of_mem_neighborFinset hx) hxy
      (adj_of_mem_neighborFinset hy)
  have hNv_indep : ∀ x ∈ Nv, ∀ y ∈ Nv, ¬ G.Adj x y := fun x hx y hy hxy =>
    OMA.R_Erdos128_erdos_128_R3.not_adj_of_cliqueFree_three hTF (adj_of_mem_neighborFinset hx) hxy
      (adj_of_mem_neighborFinset hy)
  have hd_uv : Disjoint Nu Nv := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    exact OMA.R_Erdos128_erdos_128_R3.not_adj_of_cliqueFree_three hTF huv
      (adj_of_mem_neighborFinset hxv) (adj_of_mem_neighborFinset hxu)
  have h5du : 5 * Nu.card < 2 * n := by
    have h := h5indep (Nu : Set V) (fun x hx y hy _ hxy => hNu_indep x hx y hy hxy)
    rwa [Set.ncard_coe_finset] at h
  have h5dv : 5 * Nv.card < 2 * n := by
    have h := h5indep (Nv : Set V) (fun x hx y hy _ hxy => hNv_indep x hx y hy hxy)
    rwa [Set.ncard_coe_finset] at h
  have hW_card : W.card = n - Nu.card - Nv.card := by
    dsimp only [W]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Finset.card_union_of_disjoint hd_uv, Nat.sub_sub]
  have hru_eq : ru = m - Nu.card := rfl
  have hrv_eq : rv = m - Nv.card := rfl
  have h2m : 2 * m = n := by omega
  have hru1 : 1 ≤ ru := by omega
  have hrv1 : 1 ≤ rv := by omega
  have hW_sum : W.card = ru + rv := by omega
  have hW2 : 2 ≤ W.card := by omega
  set cu := ∑ w ∈ W, (Nu.filter (G.Adj w)).card
  set cv := ∑ w ∈ W, (Nv.filter (G.Adj w)).card
  set two_eW := ∑ w ∈ W, (W.filter (G.Adj w)).card
  have he_uv_symm : ∑ y ∈ Nv, (Nu.filter (G.Adj y)).card = e_uv := by
    dsimp only [e_uv, Nu, Nv]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    simp [G.adj_comm]
  have hcu_sum : cu + e_uv = Su := by
    have hswap : cu = ∑ x ∈ Nu, (W.filter (G.Adj x)).card := by
      dsimp only [cu]
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro w _
      simp [G.adj_comm]
    rw [hswap]
    dsimp only [e_uv, Su, Nu, Nv]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    conv_rhs => rw [SimpleGraph.neighborFinset_eq_filter]
    have hdisj_f : Disjoint (W.filter (G.Adj x)) ((G.neighborFinset v).filter (G.Adj x)) := by
      have hdisj_WNv : Disjoint W Nv :=
        Finset.disjoint_sdiff.symm.mono_right Finset.subset_union_right
      exact hdisj_WNv.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.card_union_of_disjoint hdisj_f]
    congr 1
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, W,
      Finset.mem_sdiff, not_or]
    constructor
    · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩) <;> exact hadj
    · intro hadj
      by_cases hyv : y ∈ Nv
      · exact Or.inr ⟨hyv, hadj⟩
      · exact Or.inl ⟨⟨fun hyu => hNu_indep x hx y hyu hadj, hyv⟩, hadj⟩
  have hcv_sum : cv + e_uv = Sv := by
    have hswap : cv = ∑ y ∈ Nv, (W.filter (G.Adj y)).card := by
      dsimp only [cv]
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro w _
      simp [G.adj_comm]
    rw [hswap, ← he_uv_symm]
    dsimp only [Sv, Nu, Nv]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y hy
    conv_rhs => rw [SimpleGraph.neighborFinset_eq_filter]
    have hdisj_f : Disjoint (W.filter (G.Adj y)) ((G.neighborFinset u).filter (G.Adj y)) := by
      have hdisj_WNu : Disjoint W Nu :=
        Finset.disjoint_sdiff.symm.mono_right Finset.subset_union_left
      exact hdisj_WNu.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.card_union_of_disjoint hdisj_f]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, W,
      Finset.mem_sdiff, not_or]
    constructor
    · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩) <;> exact hadj
    · intro hadj
      by_cases hxu : x ∈ Nu
      · exact Or.inr ⟨hxu, hadj⟩
      · exact Or.inl ⟨⟨hxu, fun hxv => hNv_indep y hy x hxv hadj⟩, hadj⟩
  have h2e_part : 2 * G.edgeSet.ncard = 2 * e_uv + 2 * cu + 2 * cv + two_eW := by
    have hdisj_W : Disjoint (Nu ∪ Nv) W := Finset.disjoint_sdiff
    have hdisj_Nu : Disjoint Nu (Nv ∪ W) :=
      Finset.disjoint_union_right.mpr ⟨hd_uv, hdisj_W.mono_left Finset.subset_union_left⟩
    have hdisj_NvW : Disjoint Nv W := hdisj_W.mono_left Finset.subset_union_right
    have hunion_all : Nu ∪ (Nv ∪ W) = Finset.univ := by
      rw [← Finset.union_assoc]
      exact Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have h1 := sum_adj_union_indep G hdisj_Nu hNu_indep
    rw [hunion_all] at h1
    have h2 := sum_adj_union_indep G hdisj_NvW hNv_indep
    have h3 : ∑ w ∈ Nv ∪ W, (Nu.filter (G.Adj w)).card = e_uv + cu := by
      rw [Finset.sum_union hdisj_NvW, he_uv_symm]
    have h4eq : 2 * G.edgeSet.ncard =
        ∑ x ∈ (Finset.univ : Finset V), (Finset.univ.filter (G.Adj x)).card := by
      rw [two_mul_edgeSet_ncard_eq_sum_deg]
      apply Finset.sum_congr rfl
      intro x _
      rw [SimpleGraph.neighborFinset_eq_filter]
    rw [h4eq, h1, h3, h2]
    change 2 * (e_uv + cu) + (2 * cv + two_eW) = 2 * e_uv + 2 * cu + 2 * cv + two_eW
    ring
  have hd_NuW : Disjoint Nu W := Finset.disjoint_sdiff.mono_left Finset.subset_union_left
  obtain ⟨Tu, hTuW, hTu_card, havg2⟩ := avg_indep_union_sq G (I := Nu) (R := W) (r := ru)
    hd_NuW hNu_indep hru1 (by omega) hW2
  change 2 * (G.induce ((Nu ∪ Tu : Finset V) : Set V)).edgeSet.ncard * W.card ^ 2 ≤
      2 * ru * W.card * cu + ru ^ 2 * two_eW at havg2
  have hTu_gt : n ^ 2 < 50 * (G.induce ((Nu ∪ Tu : Finset V) : Set V)).edgeSet.ncard := by
    apply hH
    rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint (hd_NuW.mono_right hTuW), hTu_card]
    omega
  have hTu_z : (n : ℤ) ^ 2 < 50 * ((G.induce ((Nu ∪ Tu : Finset V) : Set V)).edgeSet.ncard : ℤ) := by
    exact_mod_cast hTu_gt
  have havg2_z : 2 * ((G.induce ((Nu ∪ Tu : Finset V) : Set V)).edgeSet.ncard : ℤ) * (W.card : ℤ) ^ 2 ≤
      2 * (ru : ℤ) * (W.card : ℤ) * (cu : ℤ) + (ru : ℤ) ^ 2 * (two_eW : ℤ) := by
    exact_mod_cast havg2
  have hW_z : (W.card : ℤ) = (ru : ℤ) + (rv : ℤ) := by omega
  have hcu_z : (cu : ℤ) = (Su : ℤ) - (e_uv : ℤ) := by omega
  have htwo_z : (two_eW : ℤ) = 2 * (G.edgeSet.ncard : ℤ) + 2 * (e_uv : ℤ) - 2 * (Su : ℤ) - 2 * (Sv : ℤ) := by
    omega
  have hWsq : (0 : ℤ) < (W.card : ℤ) ^ 2 := by
    have : (0 : ℤ) < W.card := by omega
    positivity
  have hlt : 2 * (W.card : ℤ) ^ 2 * (n : ℤ) ^ 2 <
      50 * (2 * (ru : ℤ) * (W.card : ℤ) * (cu : ℤ) + (ru : ℤ) ^ 2 * (two_eW : ℤ)) := by
    nlinarith
  have halg : 2 * (ru : ℤ) * (W.card : ℤ) * (cu : ℤ) + (ru : ℤ) ^ 2 * (two_eW : ℤ) =
      2 * (ru : ℤ) * (rv : ℤ) * ((Su : ℤ) - (e_uv : ℤ)) +
      2 * (ru : ℤ) ^ 2 * ((G.edgeSet.ncard : ℤ) - (Sv : ℤ)) := by
    rw [hW_z, hcu_z, htwo_z]; ring
  rw [← hW_z]
  linarith

/-- Theorem 4 (Exact edge-neighborhood bound): for every edge `u ~ v`,
`4 * (n - d(u) - d(v))^2 * n^2 + 50 * (n - 2 d(u)) * (n - 2 d(v)) * e(N(u), N(v)) <`
`  50 * (n - 2 d(u)) * (n - 2 d(v)) * e(G)`. -/
private theorem edge_neighborhood_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3)
    (h4 : 4 ∣ Fintype.card V) (hn_pos : 0 < Fintype.card V)
    (h5indep : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    {u v : V} (huv : G.Adj u v) :
    let n := Fintype.card V
    let du := (G.neighborFinset u).card
    let dv := (G.neighborFinset v).card
    4 * (n - du - dv) ^ 2 * n ^ 2 +
      50 * (n - 2 * du) * (n - 2 * dv) *
        (∑ x ∈ G.neighborFinset u, ((G.neighborFinset v).filter (G.Adj x)).card) <
      50 * (n - 2 * du) * (n - 2 * dv) * G.edgeSet.ncard := by
  intro n du dv
  have hn4 : 4 ≤ n := Nat.le_of_dvd hn_pos h4
  have h5du : 5 * du < 2 * n := by
    have h := h5indep ((G.neighborFinset u : Finset V) : Set V) (fun x hx y hy _ hxy =>
      OMA.R_Erdos128_erdos_128_R3.not_adj_of_cliqueFree_three hTF (adj_of_mem_neighborFinset hx) hxy
        (adj_of_mem_neighborFinset hy))
    rwa [Set.ncard_coe_finset] at h
  have h5dv : 5 * dv < 2 * n := by
    have h := h5indep ((G.neighborFinset v : Finset V) : Set V) (fun x hx y hy _ hxy =>
      OMA.R_Erdos128_erdos_128_R3.not_adj_of_cliqueFree_three hTF (adj_of_mem_neighborFinset hx) hxy
        (adj_of_mem_neighborFinset hy))
    rwa [Set.ncard_coe_finset] at h
  set m := n / 2
  set ru := m - du
  set rv := m - dv
  set e_uv := ∑ x ∈ G.neighborFinset u, ((G.neighborFinset v).filter (G.Adj x)).card
  set Su := ∑ x ∈ G.neighborFinset u, (G.neighborFinset x).card
  set Sv := ∑ y ∈ G.neighborFinset v, (G.neighborFinset y).card
  have h2m : 2 * m = n := by omega
  have hside_u : ((ru : ℤ) + (rv : ℤ)) ^ 2 * (n : ℤ) ^ 2 <
      50 * (ru : ℤ) * (rv : ℤ) * ((Su : ℤ) - (e_uv : ℤ)) +
      50 * (ru : ℤ) ^ 2 * ((G.edgeSet.ncard : ℤ) - (Sv : ℤ)) :=
    edge_neighborhood_one_side G hTF h4 hn_pos h5indep hH huv
  have hside_v0 := edge_neighborhood_one_side G hTF h4 hn_pos h5indep hH huv.symm
  dsimp only at hside_v0
  have he_symm : ∑ y ∈ G.neighborFinset v, ((G.neighborFinset u).filter (G.Adj y)).card = e_uv := by
    dsimp only [e_uv]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    simp [G.adj_comm]
  have hside_v : ((rv : ℤ) + (ru : ℤ)) ^ 2 * (n : ℤ) ^ 2 <
      50 * (rv : ℤ) * (ru : ℤ) * ((Sv : ℤ) - (e_uv : ℤ)) +
      50 * (rv : ℤ) ^ 2 * ((G.edgeSet.ncard : ℤ) - (Su : ℤ)) := by
    rw [he_symm] at hside_v0
    exact hside_v0
  have hcomb : ((ru : ℤ) + (rv : ℤ)) ^ 2 * (n : ℤ) ^ 2 <
      50 * (ru : ℤ) * (rv : ℤ) * ((G.edgeSet.ncard : ℤ) - (e_uv : ℤ)) := by
    have hru_pos : (0 : ℤ) < ru := by omega
    have hrv_pos : (0 : ℤ) < rv := by omega
    have hsum_pos : (0 : ℤ) < (ru : ℤ) + (rv : ℤ) := by omega
    have h1 := mul_lt_mul_of_pos_left hside_u hrv_pos
    have h2 := mul_lt_mul_of_pos_left hside_v hru_pos
    have h3 : ((ru : ℤ) + (rv : ℤ)) * (((ru : ℤ) + (rv : ℤ)) ^ 2 * (n : ℤ) ^ 2) <
        ((ru : ℤ) + (rv : ℤ)) * (50 * (ru : ℤ) * (rv : ℤ) * ((G.edgeSet.ncard : ℤ) - (e_uv : ℤ))) := by
      linarith
    nlinarith
  have hW_eq : n - du - dv = ru + rv := by omega
  have hfin_z : 4 * ((ru : ℤ) + (rv : ℤ)) ^ 2 * (n : ℤ) ^ 2 +
      50 * ((n : ℤ) - 2 * (du : ℤ)) * ((n : ℤ) - 2 * (dv : ℤ)) * (e_uv : ℤ) <
      50 * ((n : ℤ) - 2 * (du : ℤ)) * ((n : ℤ) - 2 * (dv : ℤ)) * (G.edgeSet.ncard : ℤ) := by
    have h2ru : 2 * (ru : ℤ) = (n : ℤ) - 2 * (du : ℤ) := by omega
    have h2rv : 2 * (rv : ℤ) = (n : ℤ) - 2 * (dv : ℤ) := by omega
    have h4prod : 4 * ((ru : ℤ) * (rv : ℤ)) = ((n : ℤ) - 2 * (du : ℤ)) * ((n : ℤ) - 2 * (dv : ℤ)) := by
      rw [← h2ru, ← h2rv]; ring
    nlinarith
  rw [hW_eq]
  zify [show 2 * du ≤ n by omega, show 2 * dv ≤ n by omega]
  exact hfin_z

/-- In a maximal triangle-free graph, any two distinct non-adjacent vertices share a common neighbor. -/
private lemma exists_common_neighbor_of_maximal {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmax : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    {u w : V} (huw : u ≠ w) (hnadj : ¬ G.Adj u w) :
    (G.neighborFinset u ∩ G.neighborFinset w).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hno : ∀ z : V, ¬ (G.Adj u z ∧ G.Adj w z) := by
    intro z ⟨huz, hwz⟩
    have hz : z ∈ G.neighborFinset u ∩ G.neighborFinset w := by
      simp [SimpleGraph.mem_neighborFinset, huz, hwz]
    rw [hne] at hz
    exact Finset.notMem_empty z hz
  let G' : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(u, w)}
  have hG'TF : G'.CliqueFree 3 := by
    intro t ht
    obtain ⟨hcl, hcard⟩ := ht
    have hnotG : ¬ G.IsClique (t : Set V) := fun hG => hmax.1 t ⟨hG, hcard⟩
    have hpair : ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ ¬ G.Adj a b := by
      by_contra hall
      push Not at hall
      exact hnotG (fun a ha b hb hab => hall a ha b hb hab)
    obtain ⟨a, ha, b, hb, hab, hnab⟩ := hpair
    have hadj' : G'.Adj a b := hcl ha hb hab
    have hfrom : (SimpleGraph.fromEdgeSet {s(u, w)}).Adj a b := by
      rcases hadj' with hG | hF
      · exact (hnab hG).elim
      · exact hF
    have hsym : s(a, b) = s(u, w) := by
      simpa [SimpleGraph.fromEdgeSet_adj] using hfrom.1
    have hu_t : u ∈ t ∧ w ∈ t := by
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ha, hb⟩
      · exact ⟨hb, ha⟩
    have hsub : ({u, w} : Finset V) ⊆ t := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hu_t.1
      · exact hu_t.2
    have hdiff_ne : (t \ {u, w}).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
        Finset.card_pair huw, hcard]
      omega
    obtain ⟨z, hz⟩ := hdiff_ne
    have hz' := Finset.mem_sdiff.mp hz
    have hzt : z ∈ t := hz'.1
    have hzu : z ≠ u := fun h => hz'.2 (by simp [h])
    have hzw : z ≠ w := fun h => hz'.2 (by simp [h])
    have huz' : G'.Adj u z := hcl hu_t.1 hzt hzu.symm
    have hwz' : G'.Adj w z := hcl hu_t.2 hzt hzw.symm
    have huz : G.Adj u z := by
      rcases huz' with hG | hF
      · exact hG
      · have hs : s(u, z) = s(u, w) := by simpa [SimpleGraph.fromEdgeSet_adj] using hF.1
        rcases Sym2.eq_iff.mp hs with ⟨_, h1⟩ | ⟨h1, _⟩
        · exact (hzw h1).elim
        · exact (huw h1).elim
    have hwz : G.Adj w z := by
      rcases hwz' with hG | hF
      · exact hG
      · have hs : s(w, z) = s(u, w) := by simpa [SimpleGraph.fromEdgeSet_adj] using hF.1
        rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨_, h1⟩
        · exact (huw h1.symm).elim
        · exact (hzu h1).elim
    exact hno z ⟨huz, hwz⟩
  have hle : G' ≤ G := hmax.le_of_ge hG'TF le_sup_left
  have hadj_uw : G'.Adj u w := Or.inr (by simp [SimpleGraph.fromEdgeSet_adj, huw])
  exact hnadj (hle hadj_uw)

/-- Theorem 5 (Covering-pair structural bounds): for any non-adjacent covering pair `(u, w)` with
`n ≤ 2 * |N(u) ∪ N(w)|`, proves `u ≠ w`, `(N(u) ∩ N(w)).Nonempty`, the expansion bound on
`N(u) ∩ N(w)`, both bipartite cross-edge lower bounds on `e(N(u) \ N(w), N(w) \ N(u))`, and
`8 * n^2 < 25 * (n - 2 * |N(u) ∩ N(w)|)^2`. -/
private theorem covering_pair_bounds {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (h4 : 4 ∣ Fintype.card V) (hn_pos : 0 < Fintype.card V)
    (hmax : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (h5indep : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hexp : ∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard)
    (hJ : ∀ (u w : V) (J : Finset V), J ⊆ G.neighborFinset w \ G.neighborFinset u →
      Fintype.card V ≤ 2 * ((G.neighborFinset u).card + J.card) + 1 →
      Fintype.card V ^ 2 < 50 * ∑ z ∈ J, ((G.neighborFinset u).filter (G.Adj z)).card)
    {u w : V} (hnadj : ¬ G.Adj u w)
    (hcov : Fintype.card V ≤ 2 * (G.neighborFinset u ∪ G.neighborFinset w).card) :
    let n := Fintype.card V
    let A := G.neighborFinset u
    let B := G.neighborFinset w
    let eAB := ∑ x ∈ A \ B, ((B \ A).filter (G.Adj x)).card
    u ≠ w ∧ (A ∩ B).Nonempty ∧
    25 * (A ∪ B).card + 23 * (A ∩ B).card < 23 * n ∧
    (B \ A).card * n ^ 2 < 25 * (n - 2 * A.card) * eAB ∧
    (A \ B).card * n ^ 2 < 25 * (n - 2 * B.card) * eAB ∧
    8 * n ^ 2 < 25 * (n - 2 * (A ∩ B).card) ^ 2 := by
  intro n A B eAB
  have hn4 : 4 ≤ n := Nat.le_of_dvd hn_pos h4
  have hA_indep : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy hxy =>
    OMA.R_Erdos128_erdos_128_R3.not_adj_of_cliqueFree_three hTF (adj_of_mem_neighborFinset hx) hxy
      (adj_of_mem_neighborFinset hy)
  have hB_indep : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := fun x hx y hy hxy =>
    OMA.R_Erdos128_erdos_128_R3.not_adj_of_cliqueFree_three hTF (adj_of_mem_neighborFinset hx) hxy
      (adj_of_mem_neighborFinset hy)
  have h5A : 5 * A.card < 2 * n := by
    have h := h5indep (A : Set V) (fun x hx y hy _ hxy => hA_indep x hx y hy hxy)
    rwa [Set.ncard_coe_finset] at h
  have h5B : 5 * B.card < 2 * n := by
    have h := h5indep (B : Set V) (fun x hx y hy _ hxy => hB_indep x hx y hy hxy)
    rwa [Set.ncard_coe_finset] at h
  have huw : u ≠ w := by
    intro h
    subst h
    have heq : A ∪ B = A := Finset.union_idempotent A
    rw [heq] at hcov
    omega
  have hCne : (A ∩ B).Nonempty := exists_common_neighbor_of_maximal G hmax huw hnadj
  -- Expansion on C = A ∩ B: every neighbor of C lies outside A ∪ B
  have hCexp : 25 * (A ∪ B).card + 23 * (A ∩ B).card < 23 * n := by
    have hCindep : G.IsIndepSet ((A ∩ B : Finset V) : Set V) := fun x hx y hy _ hxy =>
      hA_indep x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hxy
    have hexpC := hexp (A ∩ B) hCne hCindep
    have hsub : ({x : V | ∃ y ∈ A ∩ B, G.Adj y x} : Set V) ⊆
        (((Finset.univ \ (A ∪ B) : Finset V)) : Set V) := by
      rintro x ⟨y, hy, hyx⟩
      have hy' := Finset.mem_inter.mp hy
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        not_or]
      exact ⟨fun hxA => hA_indep y hy'.1 x hxA hyx, fun hxB => hB_indep y hy'.2 x hxB hyx⟩
    have hncard_le : ({x : V | ∃ y ∈ A ∩ B, G.Adj y x} : Set V).ncard ≤
        (Finset.univ \ (A ∪ B)).card := by
      calc ({x : V | ∃ y ∈ A ∩ B, G.Adj y x} : Set V).ncard
          ≤ (((Finset.univ \ (A ∪ B) : Finset V)) : Set V).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = (Finset.univ \ (A ∪ B)).card := Set.ncard_coe_finset _
    have hsdiff_card : (Finset.univ \ (A ∪ B)).card = n - (A ∪ B).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hAB_le : (A ∪ B).card ≤ n := Finset.card_le_univ _
    omega
  -- Cardinality identities for A, B, A \ B, B \ A, A ∩ B
  have hAB_A : (A ∪ B).card = A.card + (B \ A).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
  have hAB_B : (A ∪ B).card = B.card + (A \ B).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union,
      Finset.union_comm]
  have hA_split : A.card = (A \ B).card + (A ∩ B).card := by
    have := Finset.card_sdiff_add_card_inter A B
    omega
  -- Exact cross-sum identities: ∑ z ∈ B \ A, #(A.filter (G.Adj z)) = eAB, and symmetric
  have hsum_u : ∑ z ∈ B \ A, (A.filter (G.Adj z)).card = eAB := by
    have hfilt : ∀ z ∈ B \ A, (A.filter (G.Adj z)).card = ((A \ B).filter (G.Adj z)).card := by
      intro z hz
      have hzB : z ∈ B := (Finset.mem_sdiff.mp hz).1
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun ⟨hxA, hzx⟩ => ⟨⟨hxA, fun hxB => hB_indep z hzB x hxB hzx⟩, hzx⟩,
        fun ⟨⟨hxA, _⟩, hzx⟩ => ⟨hxA, hzx⟩⟩
    rw [Finset.sum_congr rfl hfilt]
    dsimp only [eAB]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro z _
    simp [G.adj_comm]
  have hsum_w : ∑ z ∈ A \ B, (B.filter (G.Adj z)).card = eAB := by
    have hfilt : ∀ z ∈ A \ B, (B.filter (G.Adj z)).card = ((B \ A).filter (G.Adj z)).card := by
      intro z hz
      have hzA : z ∈ A := (Finset.mem_sdiff.mp hz).1
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun ⟨hxB, hzx⟩ => ⟨⟨hxB, fun hxA => hA_indep z hzA x hxA hzx⟩, hzx⟩,
        fun ⟨⟨hxB, _⟩, hzx⟩ => ⟨hxB, hzx⟩⟩
    exact Finset.sum_congr rfl hfilt
  -- Averaging hJ over subsets of B \ A of size r_u = n / 2 - A.card
  set m := n / 2
  have h2m : 2 * m = n := by omega
  have hcov' : n ≤ 2 * (A ∪ B).card := hcov
  have hAu : (G.neighborFinset u).card = A.card := rfl
  have hBw : (G.neighborFinset w).card = B.card := rfl
  have hbound_u : (B \ A).card * n ^ 2 < 25 * (n - 2 * A.card) * eAB := by
    set ru := m - A.card
    have hru1 : 1 ≤ ru := by omega
    have hru_le : ru ≤ (B \ A).card := by omega
    obtain ⟨J, hJB, hJcard, havg⟩ := exists_subset_sum_le (B \ A)
      (fun z => (A.filter (G.Adj z)).card) hru1 hru_le
    have hJlt : n ^ 2 < 50 * ∑ z ∈ J, (A.filter (G.Adj z)).card :=
      hJ u w J hJB (by rw [hAu]; omega)
    rw [hsum_u] at havg
    have hBA_pos : 0 < (B \ A).card := by omega
    have h1 := Nat.mul_lt_mul_of_pos_left hJlt hBA_pos
    have h2 := Nat.mul_le_mul_left 50 havg
    have h2ru : 50 * ru = 25 * (n - 2 * A.card) := by omega
    calc (B \ A).card * n ^ 2
        < (B \ A).card * (50 * ∑ z ∈ J, (A.filter (G.Adj z)).card) := h1
      _ = 50 * ((B \ A).card * ∑ z ∈ J, (A.filter (G.Adj z)).card) := by ring
      _ ≤ 50 * (ru * eAB) := h2
      _ = (50 * ru) * eAB := by ring
      _ = 25 * (n - 2 * A.card) * eAB := by rw [h2ru]
  -- Symmetric averaging over subsets of A \ B of size r_w = n / 2 - B.card
  have hbound_w : (A \ B).card * n ^ 2 < 25 * (n - 2 * B.card) * eAB := by
    set rw_ := m - B.card
    have hrw1 : 1 ≤ rw_ := by omega
    have hrw_le : rw_ ≤ (A \ B).card := by omega
    obtain ⟨J, hJA, hJcard, havg⟩ := exists_subset_sum_le (A \ B)
      (fun z => (B.filter (G.Adj z)).card) hrw1 hrw_le
    have hJlt : n ^ 2 < 50 * ∑ z ∈ J, (B.filter (G.Adj z)).card :=
      hJ w u J hJA (by rw [hBw]; omega)
    rw [hsum_w] at havg
    have hAB_pos : 0 < (A \ B).card := by omega
    have h1 := Nat.mul_lt_mul_of_pos_left hJlt hAB_pos
    have h2 := Nat.mul_le_mul_left 50 havg
    have h2rw : 50 * rw_ = 25 * (n - 2 * B.card) := by omega
    calc (A \ B).card * n ^ 2
        < (A \ B).card * (50 * ∑ z ∈ J, (B.filter (G.Adj z)).card) := h1
      _ = 50 * ((A \ B).card * ∑ z ∈ J, (B.filter (G.Adj z)).card) := by ring
      _ ≤ 50 * (rw_ * eAB) := h2
      _ = (50 * rw_) * eAB := by ring
      _ = 25 * (n - 2 * B.card) * eAB := by rw [h2rw]
  -- Common-neighbor upper bound 8 * n^2 < 25 * (n - 2 * |A ∩ B|)^2
  have h8C : 8 * n ^ 2 < 25 * (n - 2 * (A ∩ B).card) ^ 2 := by
    have heAB_le : eAB ≤ (A \ B).card * (B \ A).card := by
      dsimp only [eAB]
      calc ∑ x ∈ A \ B, ((B \ A).filter (G.Adj x)).card
          ≤ ∑ _x ∈ A \ B, (B \ A).card := Finset.sum_le_sum fun x _ => Finset.card_filter_le _ _
        _ = (A \ B).card * (B \ A).card := by rw [Finset.sum_const, smul_eq_mul]
    have hBA_pos : 0 < (B \ A).card := by omega
    have h1 : (B \ A).card * n ^ 2 < (B \ A).card * (25 * (n - 2 * A.card) * (A \ B).card) := by
      have hmul := Nat.mul_le_mul_left (25 * (n - 2 * A.card)) heAB_le
      calc (B \ A).card * n ^ 2
          < 25 * (n - 2 * A.card) * eAB := hbound_u
        _ ≤ 25 * (n - 2 * A.card) * ((A \ B).card * (B \ A).card) := hmul
        _ = (B \ A).card * (25 * (n - 2 * A.card) * (A \ B).card) := by ring
    have h2 : n ^ 2 < 25 * (n - 2 * A.card) * (A \ B).card := Nat.lt_of_mul_lt_mul_left h1
    have hC_le : 2 * (A ∩ B).card ≤ n := by omega
    have hz : 8 * (n : ℤ) ^ 2 < 25 * ((n : ℤ) - 2 * ((A ∩ B).card : ℤ)) ^ 2 := by
      have h2z : (n : ℤ) ^ 2 < 25 * ((n : ℤ) - 2 * (A.card : ℤ)) * ((A \ B).card : ℤ) := by
        zify [show 2 * A.card ≤ n by omega] at h2
        exact h2
      have hAs_z : (A.card : ℤ) = ((A \ B).card : ℤ) + ((A ∩ B).card : ℤ) := by exact_mod_cast hA_split
      have hsq : (0 : ℤ) ≤ (((n : ℤ) - 2 * ((A ∩ B).card : ℤ)) - 4 * ((A \ B).card : ℤ)) ^ 2 :=
        sq_nonneg _
      have hamgm : 8 * ((n : ℤ) - 2 * (A.card : ℤ)) * ((A \ B).card : ℤ) ≤
          ((n : ℤ) - 2 * ((A ∩ B).card : ℤ)) ^ 2 := by
        rw [hAs_z]; nlinarith
      nlinarith
    zify [hC_le]
    exact hz
  exact ⟨huw, hCne, hCexp, hbound_u, hbound_w, h8C⟩

/-- Sub-quarter-degree covering-pair core (`n^2 / 12 < e(G) ≤ n^2 / 8`), where `α(G) < 3n/8`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let n := Fintype.card V
    let N := G.neighborFinset
    let d : V → ℕ := fun v => (N v).card
    let e := G.edgeSet.ncard
    Nonempty V → 10 < n → G.CliqueFree 3 → 4 ∣ n →
    Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G → ¬ G.Colorable 3 →
    n ^ 2 < 12 * e → 8 * e ≤ n ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) →
      2 * n * (n - I.card) ^ 2 < 25 * (n - 2 * I.card) * e) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * n < 25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ n →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (∃ u w : V,
      let eAB := ∑ x ∈ N u \ N w, ((N w \ N u).filter (G.Adj x)).card
      u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).card ∧ (N u ∩ N w).Nonempty ∧
      25 * (N u ∪ N w).card + 23 * (N u ∩ N w).card < 23 * n ∧
      (N w \ N u).card * n ^ 2 < 25 * (n - 2 * d u) * eAB ∧
      (N u \ N w).card * n ^ 2 < 25 * (n - 2 * d w) * eAB ∧
      8 * n ^ 2 < 25 * (n - 2 * (N u ∩ N w).card) ^ 2) →
    (∀ u w J, J ⊆ N w \ N u → n ≤ 2 * (d u + J.card) + 1 →
      n ^ 2 < 50 * ∑ z ∈ J, ((N u).filter (G.Adj z)).card) →
    (∀ v : V, 2 * (n - d v) ^ 2 + 25 * (∑ u ∈ N v, d u) < 25 * e) →
    27 * (∑ v : V, d v ^ 2) + 2 * n ^ 3 < 33 * n * e →
    (∀ u v : V, G.Adj u v →
      4 * (n - d u - d v) ^ 2 * n ^ 2 +
        50 * (n - 2 * d u) * (n - 2 * d v) * (∑ x ∈ N u, ((N v).filter (G.Adj x)).card) <
        50 * (n - 2 * d u) * (n - 2 * d v) * e) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ n ∧ 50 * (G.induce S).edgeSet.ncard ≤ n ^ 2

/-- Super-quarter-degree covering-pair core (`n^2 / 8 < e(G) < 2 * n^2 / 9`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let n := Fintype.card V
    let N := G.neighborFinset
    let d : V → ℕ := fun v => (N v).card
    let e := G.edgeSet.ncard
    Nonempty V → 10 < n → G.CliqueFree 3 → 4 ∣ n →
    Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G → ¬ G.Colorable 3 →
    n ^ 2 < 8 * e → 9 * e < 2 * n ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) →
      2 * n * (n - I.card) ^ 2 < 25 * (n - 2 * I.card) * e) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * n < 25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ n →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (∃ u w : V,
      let eAB := ∑ x ∈ N u \ N w, ((N w \ N u).filter (G.Adj x)).card
      u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).card ∧ (N u ∩ N w).Nonempty ∧
      25 * (N u ∪ N w).card + 23 * (N u ∩ N w).card < 23 * n ∧
      (N w \ N u).card * n ^ 2 < 25 * (n - 2 * d u) * eAB ∧
      (N u \ N w).card * n ^ 2 < 25 * (n - 2 * d w) * eAB ∧
      8 * n ^ 2 < 25 * (n - 2 * (N u ∩ N w).card) ^ 2) →
    (∀ u w J, J ⊆ N w \ N u → n ≤ 2 * (d u + J.card) + 1 →
      n ^ 2 < 50 * ∑ z ∈ J, ((N u).filter (G.Adj z)).card) →
    (∀ v : V, 2 * (n - d v) ^ 2 + 25 * (∑ u ∈ N v, d u) < 25 * e) →
    27 * (∑ v : V, d v ^ 2) + 2 * n ^ 3 < 33 * n * e →
    (∀ u v : V, G.Adj u v →
      4 * (n - d u - d v) ^ 2 * n ^ 2 +
        50 * (n - 2 * d u) * (n - 2 * d v) * (∑ x ∈ N u, ((N v).filter (G.Adj x)).card) <
        50 * (n - 2 * d u) * (n - 2 * d v) * e) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ n ∧ 50 * (G.induce S).edgeSet.ncard ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H2_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 V _ _ G _ hne h10 hTF h4 hmax hncol h5indep hexp htau hrob hcov_ex hJ
  by_contra hno
  push Not at hno
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := hno
  have hn_pos : 0 < Fintype.card V := by omega
  have hindep := indep_edge_lower_bound G h4 hn_pos h5indep hH
  have hpt := pointwise_deg_nb_lt G hTF h4 hn_pos h5indep hH
  have hsum_sq := sum_deg_sq_lt G hTF h4 hn_pos h5indep hH
  obtain ⟨hlower, hupper⟩ := edge_density_window G hn_pos hsum_sq
  have hedge : ∀ u v : V, G.Adj u v →
      4 * (Fintype.card V - (G.neighborFinset u).card - (G.neighborFinset v).card) ^ 2 *
          Fintype.card V ^ 2 +
        50 * (Fintype.card V - 2 * (G.neighborFinset u).card) *
          (Fintype.card V - 2 * (G.neighborFinset v).card) *
          (∑ x ∈ G.neighborFinset u, ((G.neighborFinset v).filter (G.Adj x)).card) <
        50 * (Fintype.card V - 2 * (G.neighborFinset u).card) *
          (Fintype.card V - 2 * (G.neighborFinset v).card) * G.edgeSet.ncard :=
    fun u v huv => edge_neighborhood_bound G hTF h4 hn_pos h5indep hH huv
  have hpair : ∃ u w : V,
      let eAB := ∑ x ∈ G.neighborFinset u \ G.neighborFinset w,
        ((G.neighborFinset w \ G.neighborFinset u).filter (G.Adj x)).card
      u ≠ w ∧ ¬ G.Adj u w ∧ Fintype.card V ≤ 2 * (G.neighborFinset u ∪ G.neighborFinset w).card ∧
      (G.neighborFinset u ∩ G.neighborFinset w).Nonempty ∧
      25 * (G.neighborFinset u ∪ G.neighborFinset w).card +
        23 * (G.neighborFinset u ∩ G.neighborFinset w).card < 23 * Fintype.card V ∧
      (G.neighborFinset w \ G.neighborFinset u).card * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * (G.neighborFinset u).card) * eAB ∧
      (G.neighborFinset u \ G.neighborFinset w).card * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * (G.neighborFinset w).card) * eAB ∧
      8 * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * (G.neighborFinset u ∩ G.neighborFinset w).card) ^ 2 := by
    obtain ⟨u, w, hnadj, hcov⟩ := hcov_ex
    obtain ⟨huw, hCne, hCexp, hbu, hbw, h8C⟩ :=
      covering_pair_bounds G hTF h4 hn_pos hmax h5indep hexp hJ hnadj hcov
    exact ⟨u, w, huw, hnadj, hcov, hCne, hCexp, hbu, hbw, h8C⟩
  by_cases h8e : 8 * G.edgeSet.ncard ≤ Fintype.card V ^ 2
  · have h8indep : ∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * Fintype.card V := by
      intro I hI
      let If : Finset V := (Set.toFinite I).toFinset
      have hIf_eq : (If : Set V) = I := Set.Finite.coe_toFinset _
      have hIf_card : If.card = I.ncard := by
        rw [← Set.ncard_coe_finset, hIf_eq]
      have hIf_indep : G.IsIndepSet (If : Set V) := by rwa [hIf_eq]
      have hbound := hindep If hIf_indep
      have h5I : 5 * If.card < 2 * Fintype.card V := by
        have h := h5indep I hI
        omega
      have hz : 8 * (If.card : ℤ) < 3 * (Fintype.card V : ℤ) := by
        have h1 : 2 * (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - (If.card : ℤ)) ^ 2 <
            25 * ((Fintype.card V : ℤ) - 2 * (If.card : ℤ)) * (G.edgeSet.ncard : ℤ) := by
          have := hbound
          zify [show If.card ≤ Fintype.card V by omega,
            show 2 * If.card ≤ Fintype.card V by omega] at this
          exact this
        have h2 : 8 * (G.edgeSet.ncard : ℤ) ≤ (Fintype.card V : ℤ) ^ 2 := by exact_mod_cast h8e
        have h3 : (0 : ℤ) < Fintype.card V := by omega
        have h4' : (0 : ℤ) < (Fintype.card V : ℤ) - 2 * (If.card : ℤ) := by omega
        have h5 : 16 * ((Fintype.card V : ℤ) - (If.card : ℤ)) ^ 2 <
            25 * ((Fintype.card V : ℤ) - 2 * (If.card : ℤ)) * (Fintype.card V : ℤ) := by
          have hmul : 16 * (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - (If.card : ℤ)) ^ 2 <
              25 * ((Fintype.card V : ℤ) - 2 * (If.card : ℤ)) * (Fintype.card V : ℤ) ^ 2 := by
            nlinarith
          nlinarith
        have hfact : (8 * (If.card : ℤ) - 3 * (Fintype.card V : ℤ)) *
            (2 * (If.card : ℤ) + 3 * (Fintype.card V : ℤ)) < 0 := by nlinarith
        have hpos2 : (0 : ℤ) < 2 * (If.card : ℤ) + 3 * (Fintype.card V : ℤ) := by omega
        nlinarith
      omega
    obtain ⟨S, hScard, hSe⟩ :=
      h1 V G hne h10 hTF h4 hmax hncol hlower h8e h8indep hindep hexp htau hrob
        hpair hJ hpt hsum_sq hedge
    have := hH S hScard
    omega
  · push Not at h8e
    obtain ⟨S, hScard, hSe⟩ :=
      h2 V G hne h10 hTF h4 hmax hncol h8e hupper h5indep hindep hexp htau hrob
        hpair hJ hpt hsum_sq hedge
    have := hH S hScard
    omega

end OMA.R_Erdos128_erdos_128_R3_H2_R3_H1_R1_H2_R1_H1_R1
