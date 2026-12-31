import OMAReductions.R_opg_3_flow_conjecture_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Tutte's 3-Flow Conjecture: Ten Odd-Degree Vertices on 10 Vertices (`|V| ≤ 10`, `|O| ≥ 10`)

Proves `OMA.R_opg_3_flow_conjecture_R1_H1_R1_H1_R1_H2_R1.H1`.

## Proof Overview
1. Since `|V| ≤ 10` and `10 ≤ |O|`, we have `|V| = 10` and every vertex has odd degree `≥ 5`.
2. **Cut-Monotone Splitting-Off (`reduce_ten_odd_to_five_reg`):** Repeatedly splitting off
   4-edge-connectivity-preserving pairs at vertices of degree `≥ 6` reduces the graph to a
   5-regular 4-edge-connected multigraph `G₀` on 10 vertices with `cut G₀ S ≤ cut G S` for all `S`.
3. **Parallel-Edge Reduction (`five_reg_ten_digon_ori`):** If `G₀` has a parallel edge `w u v ≥ 2`,
   contracting `{u, v}` yields a 4-edge-connected 9-vertex multigraph with exactly 8 odd-degree
   vertices (`deg z ∈ {4, 6}`), which admits a `{-3, 0, +3}`-orientation by `exists_goodOri_eight_odd`;
   expanding `{u, v}` lifts this to a `{-3, +3}`-orientation of `G₀`.
4. **Simple 5-Regular Case (`five_reg_ten_simple_bisection`):** Every simple 5-regular graph on
   10 vertices admits a balanced 5-vs-5 bisection `X` with at most 4 internal edges (`intE X ≤ 8`,
   `cut G₀ X ≥ 17`), which immediately discharges the cut inequality for all `2 ≤ |S| ≤ 5`.

Author: Xavier Butler (with AI research assistance).
-/

namespace ThreeFlowTenOdd

open Finset

/- Section 1: Weighted Multigraphs and Cut Identities -/

structure WG (n : ℕ) where
  w : Fin n → Fin n → ℕ
  symm : ∀ u v, w u v = w v u
  diag : ∀ u, w u u = 0

private def cross {n : ℕ} (G : WG n) (A B : Finset (Fin n)) : ℕ :=
  ∑ u ∈ A, ∑ v ∈ B, G.w u v

private def cut {n : ℕ} (G : WG n) (S : Finset (Fin n)) : ℕ :=
  cross G S Sᶜ

private def deg {n : ℕ} (G : WG n) (u : Fin n) : ℕ :=
  ∑ v : Fin n, G.w u v

private def totalW {n : ℕ} (G : WG n) : ℕ :=
  ∑ u : Fin n, ∑ v : Fin n, G.w u v

private def Is4EC {n : ℕ} (G : WG n) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 4 ≤ cut G S

private lemma cross_symm {n : ℕ} (G : WG n) (A B : Finset (Fin n)) :
    cross G A B = cross G B A := by
  unfold cross
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => G.symm u v

private lemma cross_union_left {n : ℕ} (G : WG n) {A B C : Finset (Fin n)} (h : Disjoint A B) :
    cross G (A ∪ B) C = cross G A C + cross G B C :=
  Finset.sum_union h

private lemma cross_union_right {n : ℕ} (G : WG n) {A B C : Finset (Fin n)} (h : Disjoint B C) :
    cross G A (B ∪ C) = cross G A B + cross G A C := by
  rw [cross_symm, cross_union_left G h, cross_symm G B A, cross_symm G C A]

private lemma cross_empty_left {n : ℕ} (G : WG n) (B : Finset (Fin n)) :
    cross G ∅ B = 0 := by
  simp [cross]

private lemma cross_empty_right {n : ℕ} (G : WG n) (A : Finset (Fin n)) :
    cross G A ∅ = 0 := by
  simp [cross]

private lemma cut_compl {n : ℕ} (G : WG n) (S : Finset (Fin n)) :
    cut G Sᶜ = cut G S := by
  unfold cut
  rw [compl_compl, cross_symm]

private lemma cut_singleton {n : ℕ} (G : WG n) (u : Fin n) :
    cut G {u} = deg G u := by
  unfold cut cross deg
  rw [Finset.sum_singleton]
  have h := Finset.sum_erase_add (s := univ) (f := fun v => G.w u v) (a := u) (mem_univ u)
  rw [G.diag u, add_zero] at h
  have hc : ({u} : Finset (Fin n))ᶜ = univ.erase u := by
    ext v; simp [ne_comm]
  rw [hc, h]

private lemma deg_ge_four_of_is4EC {n : ℕ} (G : WG n) (h4 : Is4EC G) (hn : 2 ≤ n) (u : Fin n) :
    4 ≤ deg G u := by
  rw [← cut_singleton]
  apply h4 {u} (singleton_nonempty u)
  intro h
  have hc := congrArg Finset.card h
  simp only [card_singleton, card_univ, Fintype.card_fin] at hc
  omega

private lemma cut_union_disjoint {n : ℕ} (G : WG n) {A B : Finset (Fin n)} (h : Disjoint A B) :
    cut G (A ∪ B) + 2 * cross G A B = cut G A + cut G B := by
  unfold cut
  have hAc : Aᶜ = B ∪ (A ∪ B)ᶜ := by
    ext x; simp only [mem_compl, mem_union]
    constructor
    · intro hx; by_cases hb : x ∈ B
      · exact Or.inl hb
      · exact Or.inr (fun h1 => h1.elim hx hb)
    · rintro (hb | hab)
      · exact Finset.disjoint_right.mp h hb
      · exact fun ha => hab (Or.inl ha)
  have hBc : Bᶜ = A ∪ (A ∪ B)ᶜ := by
    ext x; simp only [mem_compl, mem_union]
    constructor
    · intro hx; by_cases ha : x ∈ A
      · exact Or.inl ha
      · exact Or.inr (fun h1 => h1.elim ha hx)
    · rintro (ha | hab)
      · exact Finset.disjoint_left.mp h ha
      · exact fun hb => hab (Or.inr hb)
  have hd1 : Disjoint B (A ∪ B)ᶜ := by
    rw [Finset.disjoint_right]; intro x hx hb; exact (mem_compl.mp hx) (mem_union_right A hb)
  have hd2 : Disjoint A (A ∪ B)ᶜ := by
    rw [Finset.disjoint_right]; intro x hx ha; exact (mem_compl.mp hx) (mem_union_left B ha)
  rw [cross_union_left G h, hAc, hBc, cross_union_right G hd1, cross_union_right G hd2,
      cross_symm G B A]
  omega

private lemma cut_submod_eq {n : ℕ} (G : WG n) (A B : Finset (Fin n)) :
    cut G (A ∪ B) + cut G (A ∩ B) + 2 * cross G (A \ B) (B \ A) = cut G A + cut G B := by
  have h1 : A = (A \ B) ∪ (A ∩ B) := by ext x; simp; tauto
  have h2 : B = (B \ A) ∪ (A ∩ B) := by ext x; simp; tauto
  have h3 : A ∪ B = ((A \ B) ∪ (B \ A)) ∪ (A ∩ B) := by ext x; simp; tauto
  have hd1 : Disjoint (A \ B) (A ∩ B) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (mem_sdiff.mp hx1).2 (mem_inter.mp hx2).2
  have hd2 : Disjoint (B \ A) (A ∩ B) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (mem_sdiff.mp hx1).2 (mem_inter.mp hx2).1
  have hd3 : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (mem_sdiff.mp hx1).2 (mem_sdiff.mp hx2).1
  have hd4 : Disjoint ((A \ B) ∪ (B \ A)) (A ∩ B) := Finset.disjoint_union_left.mpr ⟨hd1, hd2⟩
  have eqA := cut_union_disjoint G hd1
  rw [← h1] at eqA
  have eqB := cut_union_disjoint G hd2
  rw [← h2] at eqB
  have eqAB := cut_union_disjoint G hd4
  rw [← h3, cross_union_left G hd3] at eqAB
  have eqSym := cut_union_disjoint G hd3
  omega

private lemma cut_cosubmod_eq {n : ℕ} (G : WG n) (A B : Finset (Fin n)) :
    cut G (A \ B) + cut G (B \ A) + 2 * cross G (A ∩ B) (A ∪ B)ᶜ = cut G A + cut G B := by
  have h := cut_submod_eq G A Bᶜ
  have h1 : A \ Bᶜ = A ∩ B := by ext x; simp
  have h2 : Bᶜ \ A = (A ∪ B)ᶜ := by ext x; simp; tauto
  have h3 : A ∪ Bᶜ = (B \ A)ᶜ := by ext x; simp; tauto
  have h4 : A ∩ Bᶜ = A \ B := by ext x; simp
  rw [h1, h2, h3, h4, cut_compl G (B \ A), cut_compl G B] at h
  omega

private lemma edgeConnected_cut_ge {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (k : ℕ) (hec : OMA.S_opg_3_flow_conjecture.EdgeConnected tail head k)
    (S : Finset V) (hS : S.Nonempty) (hSc : S ≠ univ) :
    k ≤ (univ.filter (fun e => ¬ (tail e ∈ S ↔ head e ∈ S))).card := by
  classical
  by_contra hlt
  have hlt' : (univ.filter (fun e => ¬ (tail e ∈ S ↔ head e ∈ S))).card < k := lt_of_not_ge hlt
  obtain ⟨u, hu⟩ := hS
  have hnc : ∃ w, w ∉ S := by
    by_contra hall
    push Not at hall
    exact hSc (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨w, hw⟩ := hnc
  let cutE := univ.filter (fun e => ¬ (tail e ∈ S ↔ head e ∈ S))
  have hreach := hec cutE hlt' u w
  have hstay : ∀ x y, Relation.ReflTransGen
      (OMA.S_opg_3_flow_conjecture.AdjAvoiding tail head cutE) x y → x ∈ S → y ∈ S := by
    intro x y hr
    induction hr with
    | refl => exact id
    | tail _ hstep ih =>
      intro hx
      have hy := ih hx
      obtain ⟨e, henot, hdir⟩ := hstep
      have heq : tail e ∈ S ↔ head e ∈ S := by
        by_contra hne
        exact henot (mem_filter.mpr ⟨mem_univ e, hne⟩)
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact heq.mp hy
      · exact heq.mpr hy
  exact hw (hstay u w hreach hu)

/- Section 2: Orientations and Bisection Extraction -/

private def IsOri {n : ℕ} (G : WG n) (f : Fin n → Fin n → ℤ) : Prop :=
  (∀ u v, f u v = -f v u) ∧
  (∀ u v, |f u v| ≤ (G.w u v : ℤ)) ∧
  (∀ u v, (2 : ℤ) ∣ (G.w u v : ℤ) - f u v)

private def netOut {n : ℕ} (f : Fin n → Fin n → ℤ) (u : Fin n) : ℤ :=
  ∑ v : Fin n, f u v

private def IsGoodOri {n : ℕ} (G : WG n) (f : Fin n → Fin n → ℤ) : Prop :=
  IsOri G f ∧
  ∀ u : Fin n,
    (Even (deg G u) → netOut f u = 0) ∧
    (Odd (deg G u) → netOut f u = 3 ∨ netOut f u = -3)

private lemma sum_skew_zero {n : ℕ} (f : Fin n → Fin n → ℤ) (hskew : ∀ u v, f u v = -f v u)
    (S : Finset (Fin n)) :
    ∑ u ∈ S, ∑ v ∈ S, f u v = 0 := by
  have h : ∑ u ∈ S, ∑ v ∈ S, f u v = -(∑ u ∈ S, ∑ v ∈ S, f u v) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => hskew v u
  omega

private lemma sum_netOut_eq_cross {n : ℕ} (f : Fin n → Fin n → ℤ)
    (hskew : ∀ u v, f u v = -f v u) (S : Finset (Fin n)) :
    ∑ u ∈ S, netOut f u = ∑ u ∈ S, ∑ v ∈ Sᶜ, f u v := by
  have hsplit : ∀ u ∈ S, netOut f u = (∑ v ∈ S, f u v) + ∑ v ∈ Sᶜ, f u v := fun u _ => by
    unfold netOut
    rw [← Finset.sum_union disjoint_compl_right, union_compl]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, sum_skew_zero f hskew S, zero_add]

private lemma sum_netOut_univ {n : ℕ} (f : Fin n → Fin n → ℤ)
    (hskew : ∀ u v, f u v = -f v u) :
    ∑ u : Fin n, netOut f u = 0 := by
  exact sum_skew_zero f hskew univ

private lemma abs_sum_netOut_le_cut {n : ℕ} (G : WG n) (f : Fin n → Fin n → ℤ)
    (hori : IsOri G f) (S : Finset (Fin n)) :
    |∑ u ∈ S, netOut f u| ≤ (cut G S : ℤ) := by
  rw [sum_netOut_eq_cross f hori.1 S]
  unfold cut cross
  push_cast
  calc |∑ u ∈ S, ∑ v ∈ Sᶜ, f u v|
      ≤ ∑ u ∈ S, |∑ v ∈ Sᶜ, f u v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, |f u v| :=
        Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, (G.w u v : ℤ) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hori.2.1 u v

private lemma ori_implies_bisection {n : ℕ} (G : WG n) (f : Fin n → Fin n → ℤ)
    (hgood : IsGoodOri G f) :
    let O := univ.filter (fun u : Fin n => Odd (deg G u))
    ∃ X ⊆ O, 2 * X.card = O.card ∧
      ∀ S : Finset (Fin n),
        3 * |2 * ((S ∩ X).card : ℤ) - ((S ∩ O).card : ℤ)| ≤ (cut G S : ℤ) ∧
        (2 : ℤ) ∣ (cut G S : ℤ) - 3 * (2 * ((S ∩ X).card : ℤ) - ((S ∩ O).card : ℤ)) := by
  classical
  intro O
  let X := O.filter (fun u => netOut f u = 3)
  have hXO : X ⊆ O := filter_subset _ _
  have hsumS : ∀ S : Finset (Fin n),
      ∑ u ∈ S, netOut f u = 3 * (2 * ((S ∩ X).card : ℤ) - ((S ∩ O).card : ℤ)) := by
    intro S
    have h1 : ∑ u ∈ S, netOut f u = ∑ u ∈ S ∩ O, netOut f u := by
      symm
      refine Finset.sum_subset inter_subset_left fun u hu huO => ?_
      have hnot : ¬ Odd (deg G u) := by
        intro hodd
        exact huO (mem_inter.mpr ⟨hu, mem_filter.mpr ⟨mem_univ u, hodd⟩⟩)
      exact (hgood.2 u).1 (Nat.not_odd_iff_even.mp hnot)
    rw [h1]
    have hpart : S ∩ O = (S ∩ X) ∪ ((S ∩ O) \ (S ∩ X)) := by
      ext u; simp only [mem_inter, mem_union, mem_sdiff]
      constructor
      · intro h; by_cases hx : u ∈ X
        · exact Or.inl ⟨h.1, hx⟩
        · exact Or.inr ⟨h, fun h' => hx h'.2⟩
      · rintro (⟨h1, h2⟩ | ⟨h, _⟩)
        · exact ⟨h1, hXO h2⟩
        · exact h
    have hdisj : Disjoint (S ∩ X) ((S ∩ O) \ (S ∩ X)) := disjoint_sdiff
    have hsub : S ∩ X ⊆ S ∩ O := inter_subset_inter_left hXO
    have hcard : ((S ∩ O) \ (S ∩ X)).card = (S ∩ O).card - (S ∩ X).card :=
      card_sdiff_of_subset hsub
    have hle : (S ∩ X).card ≤ (S ∩ O).card := card_le_card hsub
    rw [hpart, Finset.sum_union hdisj]
    have hpos : ∑ u ∈ S ∩ X, netOut f u = ∑ _u ∈ S ∩ X, (3 : ℤ) :=
      Finset.sum_congr rfl fun u hu => (mem_filter.mp (mem_inter.mp hu).2).2
    have hneg : ∑ u ∈ (S ∩ O) \ (S ∩ X), netOut f u = ∑ _u ∈ (S ∩ O) \ (S ∩ X), (-3 : ℤ) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have huO := (mem_inter.mp (mem_sdiff.mp hu).1).2
      have hodd := (mem_filter.mp huO).2
      have hne : netOut f u ≠ 3 := fun heq =>
        (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hu).1).1,
          mem_filter.mpr ⟨huO, heq⟩⟩)
      rcases (hgood.2 u).2 hodd with h3 | hm3
      · exact absurd h3 hne
      · exact hm3
    rw [hpos, hneg, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard]
    rw [← hpart]
    omega
  refine ⟨X, hXO, ?_, ?_⟩
  · have hu := hsumS univ
    rw [sum_netOut_univ f hgood.1.1, univ_inter, univ_inter] at hu
    omega
  · intro S
    refine ⟨?_, ?_⟩
    · have hle := abs_sum_netOut_le_cut G f hgood.1 S
      rw [hsumS S, abs_mul, show |(3 : ℤ)| = 3 by norm_num] at hle
      exact hle
    · rw [← hsumS S, sum_netOut_eq_cross f hgood.1.1 S]
      unfold cut cross
      push_cast
      have hsub : (∑ u ∈ S, ∑ v ∈ Sᶜ, (G.w u v : ℤ)) - ∑ u ∈ S, ∑ v ∈ Sᶜ, f u v =
          ∑ u ∈ S, ∑ v ∈ Sᶜ, ((G.w u v : ℤ) - f u v) := by
        simp only [Finset.sum_sub_distrib]
      rw [hsub]
      exact Finset.dvd_sum fun u _ => Finset.dvd_sum fun v _ => hgood.1.2.2 u v

/- Section 3: Four-Edge-Connected Splitting-Off and Degree Reduction -/

private def splitOff {n : ℕ} (G : WG n) (s u₁ u₂ : Fin n) : WG n where
  w := fun x y =>
    if u₁ = u₂ then
      if (x = s ∧ y = u₁) ∨ (x = u₁ ∧ y = s) then G.w x y - 2 else G.w x y
    else
      if (x = s ∧ y = u₁) ∨ (x = u₁ ∧ y = s) ∨ (x = s ∧ y = u₂) ∨ (x = u₂ ∧ y = s) then G.w x y - 1
      else if (x = u₁ ∧ y = u₂) ∨ (x = u₂ ∧ y = u₁) then G.w x y + 1
      else G.w x y
  symm := by
    intro x y
    by_cases h12 : u₁ = u₂
    · simp only [h12, ↓reduceIte]
      by_cases h : (x = s ∧ y = u₂) ∨ (x = u₂ ∧ y = s)
      · have h' : (y = s ∧ x = u₂) ∨ (y = u₂ ∧ x = s) := by tauto
        simp [h, h', G.symm x y]
      · have h' : ¬ ((y = s ∧ x = u₂) ∨ (y = u₂ ∧ x = s)) := by tauto
        simp [h, h', G.symm x y]
    · simp only [h12, ↓reduceIte]
      by_cases hA : (x = s ∧ y = u₁) ∨ (x = u₁ ∧ y = s) ∨ (x = s ∧ y = u₂) ∨ (x = u₂ ∧ y = s)
      · have hA' : (y = s ∧ x = u₁) ∨ (y = u₁ ∧ x = s) ∨ (y = s ∧ x = u₂) ∨ (y = u₂ ∧ x = s) := by
          tauto
        simp [hA, hA', G.symm x y]
      · have hA' : ¬ ((y = s ∧ x = u₁) ∨ (y = u₁ ∧ x = s) ∨ (y = s ∧ x = u₂) ∨ (y = u₂ ∧ x = s)) := by
          tauto
        by_cases hB : (x = u₁ ∧ y = u₂) ∨ (x = u₂ ∧ y = u₁)
        · have hB' : (y = u₁ ∧ x = u₂) ∨ (y = u₂ ∧ x = u₁) := by tauto
          simp [hA, hA', hB, hB', G.symm x y]
        · have hB' : ¬ ((y = u₁ ∧ x = u₂) ∨ (y = u₂ ∧ x = u₁)) := by tauto
          simp [hA, hA', hB, hB', G.symm x y]
  diag := by
    intro x
    by_cases h12 : u₁ = u₂
    · simp only [h12, ↓reduceIte]
      split_ifs <;> simp [G.diag x]
    · simp only [h12, ↓reduceIte]
      split_ifs with h1 h2
      · simp [G.diag x]
      · rcases h2 with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact absurd h h12
        · exact absurd h.symm h12
      · exact G.diag x

private lemma splitOff_w_int {n : ℕ} (G : WG n) {s u₁ u₂ : Fin n}
    (hs1 : s ≠ u₁) (hs2 : s ≠ u₂)
    (hw : if u₁ = u₂ then 2 ≤ G.w s u₁ else 1 ≤ G.w s u₁ ∧ 1 ≤ G.w s u₂) (x y : Fin n) :
    ((splitOff G s u₁ u₂).w x y : ℤ) = (G.w x y : ℤ)
      - (if (x = s ∧ y = u₁) ∨ (x = u₁ ∧ y = s) then 1 else 0)
      - (if (x = s ∧ y = u₂) ∨ (x = u₂ ∧ y = s) then 1 else 0)
      + (if u₁ ≠ u₂ ∧ ((x = u₁ ∧ y = u₂) ∨ (x = u₂ ∧ y = u₁)) then 1 else 0) := by
  by_cases h12 : u₁ = u₂
  · subst h12
    simp only [↓reduceIte] at hw
    simp only [splitOff, ↓reduceIte, ne_eq, not_true_eq_false, false_and, add_zero]
    by_cases h : (x = s ∧ y = u₁) ∨ (x = u₁ ∧ y = s)
    · have hwxy : 2 ≤ G.w x y := by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hw
        · rw [G.symm]; exact hw
      simp only [h, ↓reduceIte]
      omega
    · simp only [h, ↓reduceIte]; omega
  · simp only [h12, ↓reduceIte] at hw
    simp only [splitOff, h12, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    by_cases h1 : (x = s ∧ y = u₁) ∨ (x = u₁ ∧ y = s)
    · have h2 : ¬ ((x = s ∧ y = u₂) ∨ (x = u₂ ∧ y = s)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rcases h1 with ⟨_, h⟩ | ⟨h, _⟩
          · exact h12 h.symm
          · exact hs1 h
        · rcases h1 with ⟨h, _⟩ | ⟨h, _⟩
          · exact hs2 h.symm
          · exact h12 h.symm
      have h3 : ¬ ((x = u₁ ∧ y = u₂) ∨ (x = u₂ ∧ y = u₁)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rcases h1 with ⟨h, _⟩ | ⟨_, h⟩
          · exact hs1 h.symm
          · exact hs2 h.symm
        · rcases h1 with ⟨h, _⟩ | ⟨_, h⟩
          · exact hs2 h.symm
          · exact hs1 h.symm
      have hwxy : 1 ≤ G.w x y := by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hw.1
        · rw [G.symm]; exact hw.1
      have hdisj : x = s ∧ y = u₁ ∨ x = u₁ ∧ y = s ∨ x = s ∧ y = u₂ ∨ x = u₂ ∧ y = s := by tauto
      rw [if_pos hdisj, if_pos h1, if_neg h2, if_neg h3]; omega
    · by_cases h2 : (x = s ∧ y = u₂) ∨ (x = u₂ ∧ y = s)
      · have h3 : ¬ ((x = u₁ ∧ y = u₂) ∨ (x = u₂ ∧ y = u₁)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · rcases h2 with ⟨h, _⟩ | ⟨_, h⟩
            · exact hs1 h.symm
            · exact hs2 h.symm
          · rcases h2 with ⟨h, _⟩ | ⟨_, h⟩
            · exact hs2 h.symm
            · exact hs1 h.symm
        have hwxy : 1 ≤ G.w x y := by
          rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hw.2
          · rw [G.symm]; exact hw.2
        have hdisj : x = s ∧ y = u₁ ∨ x = u₁ ∧ y = s ∨ x = s ∧ y = u₂ ∨ x = u₂ ∧ y = s := by tauto
        rw [if_pos hdisj, if_neg h1, if_pos h2, if_neg h3]; omega
      · have hndisj : ¬ (x = s ∧ y = u₁ ∨ x = u₁ ∧ y = s ∨ x = s ∧ y = u₂ ∨ x = u₂ ∧ y = s) :=
          by tauto
        by_cases h3 : (x = u₁ ∧ y = u₂) ∨ (x = u₂ ∧ y = u₁)
        · rw [if_neg hndisj, if_pos h3, if_neg h1, if_neg h2, if_pos h3]; omega
        · rw [if_neg hndisj, if_neg h3, if_neg h1, if_neg h2, if_neg h3]; omega

private lemma splitOff_cut_of_notMem {n : ℕ} (G : WG n) {s u₁ u₂ : Fin n}
    (hs1 : s ≠ u₁) (hs2 : s ≠ u₂)
    (hw : if u₁ = u₂ then 2 ≤ G.w s u₁ else 1 ≤ G.w s u₁ ∧ 1 ≤ G.w s u₂)
    (S : Finset (Fin n)) (hsS : s ∉ S) :
    (cut (splitOff G s u₁ u₂) S : ℤ) = (cut G S : ℤ) -
      if u₁ ∈ S ∧ u₂ ∈ S then 2 else 0 := by
  have hterm : ∀ x ∈ S, ∀ y ∈ Sᶜ,
      ((splitOff G s u₁ u₂).w x y : ℤ) = (G.w x y : ℤ)
        - (if x = u₁ ∧ y = s then 1 else 0)
        - (if x = u₂ ∧ y = s then 1 else 0)
        + (if u₁ ≠ u₂ ∧ ((x = u₁ ∧ y = u₂) ∨ (x = u₂ ∧ y = u₁)) then 1 else 0) := by
    intro x hx y hy
    have hxs : x ≠ s := fun h => hsS (h ▸ hx)
    rw [splitOff_w_int G hs1 hs2 hw x y]
    simp [hxs]
  unfold cut cross
  push_cast
  have hsum : (∑ x ∈ S, ∑ y ∈ Sᶜ, ((splitOff G s u₁ u₂).w x y : ℤ)) =
      ∑ x ∈ S, ∑ y ∈ Sᶜ, ((G.w x y : ℤ)
        - (if x = u₁ ∧ y = s then 1 else 0)
        - (if x = u₂ ∧ y = s then 1 else 0)
        + (if u₁ ≠ u₂ ∧ ((x = u₁ ∧ y = u₂) ∨ (x = u₂ ∧ y = u₁)) then 1 else 0)) :=
    Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hterm x hx y hy
  rw [hsum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsSc : s ∈ Sᶜ := mem_compl.mpr hsS
  have hsum1 : (∑ x ∈ S, ∑ y ∈ Sᶜ, (if x = u₁ ∧ y = s then (1 : ℤ) else 0)) =
      if u₁ ∈ S then 1 else 0 := by
    have : ∀ x ∈ S, (∑ y ∈ Sᶜ, (if x = u₁ ∧ y = s then (1 : ℤ) else 0)) =
        if x = u₁ then 1 else 0 := by
      intro x _
      by_cases hx : x = u₁ <;> simp [hx, hsSc]
    rw [Finset.sum_congr rfl this]; simp
  have hsum2 : (∑ x ∈ S, ∑ y ∈ Sᶜ, (if x = u₂ ∧ y = s then (1 : ℤ) else 0)) =
      if u₂ ∈ S then 1 else 0 := by
    have : ∀ x ∈ S, (∑ y ∈ Sᶜ, (if x = u₂ ∧ y = s then (1 : ℤ) else 0)) =
        if x = u₂ then 1 else 0 := by
      intro x _
      by_cases hx : x = u₂ <;> simp [hx, hsSc]
    rw [Finset.sum_congr rfl this]; simp
  have hsum3 : (∑ x ∈ S, ∑ y ∈ Sᶜ,
      (if u₁ ≠ u₂ ∧ ((x = u₁ ∧ y = u₂) ∨ (x = u₂ ∧ y = u₁)) then (1 : ℤ) else 0)) =
      (if u₁ ∈ S ∧ u₂ ∉ S then 1 else 0) + (if u₂ ∈ S ∧ u₁ ∉ S then 1 else 0) := by
    by_cases h12 : u₁ = u₂
    · subst h12; simp
    · have hsep : ∀ x ∈ S, ∀ y ∈ Sᶜ,
          (if u₁ ≠ u₂ ∧ ((x = u₁ ∧ y = u₂) ∨ (x = u₂ ∧ y = u₁)) then (1 : ℤ) else 0) =
          (if x = u₁ ∧ y = u₂ then 1 else 0) + (if x = u₂ ∧ y = u₁ then 1 else 0) := by
        intro x _ y _
        by_cases ha : x = u₁ ∧ y = u₂
        · have hb : ¬ (x = u₂ ∧ y = u₁) := fun hb => h12 (ha.1.symm.trans hb.1)
          simp [h12, ha]
        · by_cases hb : x = u₂ ∧ y = u₁ <;> simp [h12, ha, hb]
      rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hsep x hx y hy]
      simp only [Finset.sum_add_distrib]
      have ha : (∑ x ∈ S, ∑ y ∈ Sᶜ, (if x = u₁ ∧ y = u₂ then (1 : ℤ) else 0)) =
          if u₁ ∈ S ∧ u₂ ∉ S then 1 else 0 := by
        have : ∀ x ∈ S, (∑ y ∈ Sᶜ, (if x = u₁ ∧ y = u₂ then (1 : ℤ) else 0)) =
            if x = u₁ ∧ u₂ ∉ S then 1 else 0 := by
          intro x _; by_cases hx : x = u₁ <;> by_cases hy : u₂ ∈ S <;> simp [hx, hy]
        rw [Finset.sum_congr rfl this]
        by_cases h1 : u₁ ∈ S <;> by_cases h2 : u₂ ∈ S <;> simp [h1, h2]
      have hb : (∑ x ∈ S, ∑ y ∈ Sᶜ, (if x = u₂ ∧ y = u₁ then (1 : ℤ) else 0)) =
          if u₂ ∈ S ∧ u₁ ∉ S then 1 else 0 := by
        have : ∀ x ∈ S, (∑ y ∈ Sᶜ, (if x = u₂ ∧ y = u₁ then (1 : ℤ) else 0)) =
            if x = u₂ ∧ u₁ ∉ S then 1 else 0 := by
          intro x _; by_cases hx : x = u₂ <;> by_cases hy : u₁ ∈ S <;> simp [hx, hy]
        rw [Finset.sum_congr rfl this]
        by_cases h1 : u₂ ∈ S <;> by_cases h2 : u₁ ∈ S <;> simp [h1, h2]
      rw [ha, hb]
  rw [hsum1, hsum2, hsum3]
  by_cases h1 : u₁ ∈ S <;> by_cases h2 : u₂ ∈ S
  · simp only [h1, h2, and_self, not_true_eq_false, and_false, ↓reduceIte, add_zero]; omega
  · simp only [h1, h2, and_false, not_true_eq_false, not_false_eq_true, and_self,
      ↓reduceIte, sub_zero, add_zero]; omega
  · simp only [h1, h2, false_and, not_true_eq_false, not_false_eq_true, and_self,
      ↓reduceIte, sub_zero, zero_add]; omega
  · simp only [h1, h2, and_false, false_and, ↓reduceIte, sub_zero, add_zero]

private lemma splitOff_deg {n : ℕ} (G : WG n) {s u₁ u₂ : Fin n}
    (hs1 : s ≠ u₁) (hs2 : s ≠ u₂)
    (hw : if u₁ = u₂ then 2 ≤ G.w s u₁ else 1 ≤ G.w s u₁ ∧ 1 ≤ G.w s u₂) (v : Fin n) :
    (deg (splitOff G s u₁ u₂) v : ℤ) = (deg G v : ℤ) -
      (if v = s then 2 else 0) -
      (if u₁ = u₂ ∧ v = u₁ then 2 else 0) := by
  by_cases hvs : v = s
  · subst hvs
    rw [← cut_singleton, ← cut_singleton, ← cut_compl _ {v}, ← cut_compl G {v}]
    have h := splitOff_cut_of_notMem G hs1 hs2 hw {v}ᶜ (by simp)
    have h1 : u₁ ∈ ({v} : Finset (Fin n))ᶜ := by simp [hs1.symm]
    have h2 : u₂ ∈ ({v} : Finset (Fin n))ᶜ := by simp [hs2.symm]
    simp only [h1, h2, and_self, ↓reduceIte] at h
    rw [h]
    have hne : ¬ (u₁ = u₂ ∧ v = u₁) := fun h' => hs1 h'.2
    simp [hne]
  · rw [← cut_singleton, ← cut_singleton]
    have h := splitOff_cut_of_notMem G hs1 hs2 hw {v} (by simp [Ne.symm hvs])
    have hcond : (u₁ ∈ ({v} : Finset (Fin n)) ∧ u₂ ∈ ({v} : Finset (Fin n))) ↔
        (u₁ = u₂ ∧ v = u₁) := by
      simp only [mem_singleton]; constructor
      · rintro ⟨rfl, h⟩; exact ⟨h.symm, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    rw [h]; simp only [hcond, hvs, ↓reduceIte, sub_zero]

private lemma splitOff_totalW_lt {n : ℕ} (G : WG n) {s u₁ u₂ : Fin n}
    (hs1 : s ≠ u₁) (hs2 : s ≠ u₂)
    (hw : if u₁ = u₂ then 2 ≤ G.w s u₁ else 1 ≤ G.w s u₁ ∧ 1 ≤ G.w s u₂) :
    totalW (splitOff G s u₁ u₂) < totalW G := by
  have hsum : (totalW (splitOff G s u₁ u₂) : ℤ) < (totalW G : ℤ) := by
    unfold totalW
    have h1 : (∑ u : Fin n, ∑ v : Fin n, (splitOff G s u₁ u₂).w u v : ℤ) =
        ∑ u : Fin n, (deg (splitOff G s u₁ u₂) u : ℤ) := by
      simp [deg]
    have h2 : (∑ u : Fin n, ∑ v : Fin n, G.w u v : ℤ) = ∑ u : Fin n, (deg G u : ℤ) := by
      simp [deg]
    push_cast
    rw [h1, h2]
    have hsub : ∑ u : Fin n, (deg (splitOff G s u₁ u₂) u : ℤ) =
        ∑ u : Fin n, ((deg G u : ℤ) - (if u = s then 2 else 0) -
          (if u₁ = u₂ ∧ u = u₁ then 2 else 0)) :=
      Finset.sum_congr rfl fun u _ => splitOff_deg G hs1 hs2 hw u
    rw [hsub]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    have hnonneg : (0 : ℤ) ≤ ∑ u : Fin n, (if u₁ = u₂ ∧ u = u₁ then (2 : ℤ) else 0) :=
      Finset.sum_nonneg fun u _ => by split_ifs <;> norm_num
    omega
  exact_mod_cast hsum

private lemma splitOff_lift_ori {n : ℕ} (G : WG n) {s u₁ u₂ : Fin n}
    (hs1 : s ≠ u₁) (hs2 : s ≠ u₂)
    (hw : if u₁ = u₂ then 2 ≤ G.w s u₁ else 1 ≤ G.w s u₁ ∧ 1 ≤ G.w s u₂)
    (f' : Fin n → Fin n → ℤ) (hori : IsOri (splitOff G s u₁ u₂) f') :
    ∃ f : Fin n → Fin n → ℤ, IsOri G f ∧ ∀ v, netOut f v = netOut f' v := by
  by_cases h12 : u₁ = u₂
  · refine ⟨f', ⟨hori.1, ?_, ?_⟩, fun _ => rfl⟩
    · intro x y
      have hle := hori.2.1 x y
      have hwle : ((splitOff G s u₁ u₂).w x y : ℤ) ≤ (G.w x y : ℤ) := by
        rw [splitOff_w_int G hs1 hs2 hw x y]
        simp only [h12, ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
        split_ifs <;> omega
      omega
    · intro x y
      have hdiv := hori.2.2 x y
      rw [splitOff_w_int G hs1 hs2 hw x y] at hdiv
      simp only [h12, ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero] at hdiv
      obtain ⟨k, hk⟩ := hdiv
      by_cases h : (x = s ∧ y = u₂) ∨ (x = u₂ ∧ y = s)
      · simp only [h, ↓reduceIte] at hk
        exact ⟨k + 1, by omega⟩
      · simp only [h, ↓reduceIte] at hk
        exact ⟨k, by omega⟩
  · -- u₁ ≠ u₂: redirect 1 unit along the 3-cycle u₁ → s → u₂ → u₁
    let δ : ℤ := if 0 < f' u₁ u₂ then 1 else -1
    have hδ : δ = 1 ∨ δ = -1 := by by_cases h : 0 < f' u₁ u₂ <;> simp [δ, h]
    let adj : Fin n → Fin n → ℤ := fun x y =>
      (if x = u₁ ∧ y = u₂ then -δ else 0) +
      (if x = u₂ ∧ y = u₁ then δ else 0) +
      (if x = u₁ ∧ y = s then δ else 0) +
      (if x = s ∧ y = u₁ then -δ else 0) +
      (if x = s ∧ y = u₂ then δ else 0) +
      (if x = u₂ ∧ y = s then -δ else 0)
    let f : Fin n → Fin n → ℤ := fun x y => f' x y + adj x y
    have hadj_skew : ∀ x y, adj x y = -adj y x := by
      intro x y
      have hsub : ∀ a b : Fin n, ∀ c : ℤ,
          (if x = a ∧ y = b then -c else 0) + (if x = b ∧ y = a then c else 0) =
          -((if y = a ∧ x = b then -c else 0) + (if y = b ∧ x = a then c else 0)) := by
        intro a b c
        by_cases h1 : x = a ∧ y = b <;> by_cases h2 : x = b ∧ y = a
        · have h1' : y = b ∧ x = a := ⟨h1.2, h1.1⟩
          have h2' : y = a ∧ x = b := ⟨h2.2, h2.1⟩
          rw [if_pos h1, if_pos h2, if_pos h2', if_pos h1']; ring
        · have h1' : y = b ∧ x = a := ⟨h1.2, h1.1⟩
          have h2' : ¬ (y = a ∧ x = b) := fun h => h2 ⟨h.2, h.1⟩
          rw [if_pos h1, if_neg h2, if_neg h2', if_pos h1']; ring
        · have h1' : ¬ (y = b ∧ x = a) := fun h => h1 ⟨h.2, h.1⟩
          have h2' : y = a ∧ x = b := ⟨h2.2, h2.1⟩
          rw [if_neg h1, if_pos h2, if_pos h2', if_neg h1']; ring
        · have h1' : ¬ (y = b ∧ x = a) := fun h => h1 ⟨h.2, h.1⟩
          have h2' : ¬ (y = a ∧ x = b) := fun h => h2 ⟨h.2, h.1⟩
          rw [if_neg h1, if_neg h2, if_neg h2', if_neg h1']; ring
      have p1 := hsub u₁ u₂ δ
      have p2 := hsub s u₁ δ
      have p3 := hsub u₂ s δ
      simp only [adj]
      linarith
    have hadj_sum : ∀ v, ∑ y : Fin n, adj v y = 0 := by
      intro v
      simp only [adj, Finset.sum_add_distrib]
      have hterm : ∀ a b : Fin n, ∀ c : ℤ,
          (∑ y : Fin n, if v = a ∧ y = b then c else 0) = if v = a then c else 0 := by
        intro a b c; by_cases hv : v = a <;> simp [hv]
      rw [hterm u₁ u₂ (-δ), hterm u₂ u₁ δ, hterm u₁ s δ, hterm s u₁ (-δ),
          hterm s u₂ δ, hterm u₂ s (-δ)]
      split_ifs <;> ring
    refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x y; simp only [f, hori.1 x y, hadj_skew x y]; omega
    · intro x y
      have hle := hori.2.1 x y
      have hdiv := hori.2.2 x y
      have hwi := splitOff_w_int G hs1 hs2 hw x y
      by_cases h1 : x = u₁ ∧ y = u₂
      · obtain ⟨hx, hy⟩ := h1; subst x; subst y
        have hadj_val : adj u₁ u₂ = -δ := by simp [adj, h12, hs1.symm, hs2.symm]
        simp [h12, hs1.symm, hs2.symm] at hwi
        rw [hwi] at hle hdiv
        obtain ⟨k, hk⟩ := hdiv
        simp only [f, hadj_val, δ]
        rw [abs_le] at hle ⊢
        by_cases hp : 0 < f' u₁ u₂ <;> simp only [hp, ↓reduceIte] <;> omega
      · by_cases h2 : x = u₂ ∧ y = u₁
        · obtain ⟨hx, hy⟩ := h2; subst x; subst y
          have hadj_val : adj u₂ u₁ = δ := by simp [adj, h12, Ne.symm h12, hs1.symm, hs2.symm]
          have hle' := hori.2.1 u₁ u₂
          have hdiv' := hori.2.2 u₁ u₂
          have hwi' := splitOff_w_int G hs1 hs2 hw u₁ u₂
          simp [h12, hs1.symm, hs2.symm] at hwi'
          rw [hwi'] at hle' hdiv'
          obtain ⟨k, hk⟩ := hdiv'
          rw [G.symm u₂ u₁]
          simp only [f, hori.1 u₂ u₁, hadj_val, δ]
          rw [abs_le] at hle' ⊢
          by_cases hp : 0 < f' u₁ u₂ <;> simp only [hp, ↓reduceIte] <;> omega
        · by_cases h3 : x = u₁ ∧ y = s
          · obtain ⟨hx, hy⟩ := h3; subst x; subst y
            have hadj_val : adj u₁ s = δ := by simp [adj, h12, hs1.symm, hs2]
            simp [h12, hs1.symm, hs2] at hwi
            rw [hwi] at hle
            simp only [f, hadj_val]; rw [abs_le] at hle ⊢
            rcases hδ with hδ' | hδ' <;> rw [hδ'] <;> omega
          · by_cases h4 : x = s ∧ y = u₁
            · obtain ⟨hx, hy⟩ := h4; subst x; subst y
              have hadj_val : adj s u₁ = -δ := by simp [adj, h12, hs1, hs2, hs1.symm]
              simp [h12, hs1, hs2] at hwi
              rw [hwi] at hle
              simp only [f, hadj_val]; rw [abs_le] at hle ⊢
              rcases hδ with hδ' | hδ' <;> rw [hδ'] <;> omega
            · by_cases h5 : x = s ∧ y = u₂
              · obtain ⟨hx, hy⟩ := h5; subst x; subst y
                have hadj_val : adj s u₂ = δ := by simp [adj, Ne.symm h12, hs1, hs2, hs2.symm]
                simp [h12, hs1, hs2, hs2.symm] at hwi
                rw [hwi] at hle
                simp only [f, hadj_val]; rw [abs_le] at hle ⊢
                rcases hδ with hδ' | hδ' <;> rw [hδ'] <;> omega
              · by_cases h6 : x = u₂ ∧ y = s
                · obtain ⟨hx, hy⟩ := h6; subst x; subst y
                  have hadj_val : adj u₂ s = -δ := by simp [adj, Ne.symm h12, hs1, hs2.symm]
                  simp [h12, Ne.symm h12, hs1, hs2.symm] at hwi
                  rw [hwi] at hle
                  simp only [f, hadj_val]; rw [abs_le] at hle ⊢
                  rcases hδ with hδ' | hδ' <;> rw [hδ'] <;> omega
                · have hadj_val : adj x y = 0 := by simp [adj, h1, h2, h3, h4, h5, h6]
                  have hwi0 : ((splitOff G s u₁ u₂).w x y : ℤ) = (G.w x y : ℤ) := by
                    rw [hwi]; simp [h1, h2, h3, h4, h5, h6]
                  rw [hwi0] at hle
                  simp only [f, hadj_val, add_zero]; exact hle
    · intro x y
      have hdiv := hori.2.2 x y
      have hwi := splitOff_w_int G hs1 hs2 hw x y
      rw [hwi] at hdiv
      obtain ⟨k, hk⟩ := hdiv
      by_cases h1 : x = u₁ ∧ y = u₂
      · obtain ⟨hx, hy⟩ := h1; subst x; subst y
        have hadj_val : adj u₁ u₂ = -δ := by simp [adj, h12, hs1.symm, hs2.symm]
        simp [h12, hs1.symm, hs2.symm] at hk
        simp only [f, hadj_val]; rcases hδ with hδ' | hδ' <;> rw [hδ']
        · exact ⟨k, by omega⟩
        · exact ⟨k - 1, by omega⟩
      · by_cases h2 : x = u₂ ∧ y = u₁
        · obtain ⟨hx, hy⟩ := h2; subst x; subst y
          have hadj_val : adj u₂ u₁ = δ := by simp [adj, h12, Ne.symm h12, hs1.symm, hs2.symm]
          simp [h12, hs1.symm, hs2.symm] at hk
          simp only [f, hadj_val]; rcases hδ with hδ' | hδ' <;> rw [hδ']
          · exact ⟨k - 1, by omega⟩
          · exact ⟨k, by omega⟩
        · by_cases h3 : x = u₁ ∧ y = s
          · obtain ⟨hx, hy⟩ := h3; subst x; subst y
            have hadj_val : adj u₁ s = δ := by simp [adj, h12, hs1.symm, hs2]
            simp [h12, hs1.symm, hs2] at hk
            simp only [f, hadj_val]; rcases hδ with hδ' | hδ' <;> rw [hδ']
            · exact ⟨k, by omega⟩
            · exact ⟨k + 1, by omega⟩
          · by_cases h4 : x = s ∧ y = u₁
            · obtain ⟨hx, hy⟩ := h4; subst x; subst y
              have hadj_val : adj s u₁ = -δ := by simp [adj, h12, hs1, hs2, hs1.symm]
              simp [h12, hs1, hs2] at hk
              simp only [f, hadj_val]; rcases hδ with hδ' | hδ' <;> rw [hδ']
              · exact ⟨k + 1, by omega⟩
              · exact ⟨k, by omega⟩
            · by_cases h5 : x = s ∧ y = u₂
              · obtain ⟨hx, hy⟩ := h5; subst x; subst y
                have hadj_val : adj s u₂ = δ := by simp [adj, Ne.symm h12, hs1, hs2, hs2.symm]
                simp [h12, hs1, hs2, hs2.symm] at hk
                simp only [f, hadj_val]; rcases hδ with hδ' | hδ' <;> rw [hδ']
                · exact ⟨k, by omega⟩
                · exact ⟨k + 1, by omega⟩
              · by_cases h6 : x = u₂ ∧ y = s
                · obtain ⟨hx, hy⟩ := h6; subst x; subst y
                  have hadj_val : adj u₂ s = -δ := by simp [adj, Ne.symm h12, hs1, hs2.symm]
                  simp [h12, Ne.symm h12, hs1, hs2.symm] at hk
                  simp only [f, hadj_val]; rcases hδ with hδ' | hδ' <;> rw [hδ']
                  · exact ⟨k + 1, by omega⟩
                  · exact ⟨k, by omega⟩
                · have hadj_val : adj x y = 0 := by simp [adj, h1, h2, h3, h4, h5, h6]
                  simp [h1, h2, h3, h4, h5, h6] at hk
                  simp only [f, hadj_val, add_zero]; exact ⟨k, hk⟩
    · intro v; unfold netOut; simp only [f, Finset.sum_add_distrib, hadj_sum v, add_zero]

/- Frank's k=4 splitting-off lemma: exact parity + submodularity contradiction -/

private lemma exists_valid_split_pair {n : ℕ} (G : WG n) (_hn : 4 ≤ n) (h4 : Is4EC G)
    (s : Fin n) (hdeg : deg G s = 4 ∨ 6 ≤ deg G s) :
    ∃ u₁ u₂ : Fin n, s ≠ u₁ ∧ s ≠ u₂ ∧
      (if u₁ = u₂ then 2 ≤ G.w s u₁ else 1 ≤ G.w s u₁ ∧ 1 ≤ G.w s u₂) ∧
      ∀ S : Finset (Fin n), s ∉ S → S.Nonempty → S ≠ {s}ᶜ →
        4 ≤ cut (splitOff G s u₁ u₂) S := by
  classical
  let V' : Finset (Fin n) := {s}ᶜ
  let Dang (X : Finset (Fin n)) : Prop := X ⊆ V' ∧ X.Nonempty ∧ X ≠ V' ∧ cut G X ≤ 5
  have hvalid : ∀ u₁ u₂ : Fin n, s ≠ u₁ → s ≠ u₂ →
      (if u₁ = u₂ then 2 ≤ G.w s u₁ else 1 ≤ G.w s u₁ ∧ 1 ≤ G.w s u₂) →
      (∀ X, Dang X → ¬ (u₁ ∈ X ∧ u₂ ∈ X)) →
      ∀ S : Finset (Fin n), s ∉ S → S.Nonempty → S ≠ V' →
        4 ≤ cut (splitOff G s u₁ u₂) S := by
    intro u₁ u₂ hs1 hs2 hw hno S hsS hSne hSV
    have hS4 : 4 ≤ cut G S := h4 S hSne (fun hu => hsS (hu ▸ mem_univ s))
    have hcut := splitOff_cut_of_notMem G hs1 hs2 hw S hsS
    by_cases h12 : u₁ ∈ S ∧ u₂ ∈ S
    · have hgt5 : 5 < cut G S := by
        by_contra hle; push Not at hle
        exact hno S ⟨fun x hx => mem_compl.mpr (by simp; rintro rfl; exact hsS hx), hSne, hSV, hle⟩ h12
      simp only [h12] at hcut
      omega
    · simp only [h12, ↓reduceIte, sub_zero] at hcut
      omega
  by_contra hnone
  push Not at hnone
  have hblocked : ∀ u₁ u₂ : Fin n, s ≠ u₁ → s ≠ u₂ →
      (if u₁ = u₂ then 2 ≤ G.w s u₁ else 1 ≤ G.w s u₁ ∧ 1 ≤ G.w s u₂) →
      ∃ X, Dang X ∧ u₁ ∈ X ∧ u₂ ∈ X := by
    intro u₁ u₂ hs1 hs2 hw
    by_contra hno
    push Not at hno
    obtain ⟨S, hsS, hSne, hSV, hlt⟩ := hnone u₁ u₂ hs1 hs2 hw
    have hno' : ∀ X, Dang X → ¬ (u₁ ∈ X ∧ u₂ ∈ X) := fun X hX ⟨h1, h2⟩ => hno X hX h1 h2
    exact absurd (hvalid u₁ u₂ hs1 hs2 hw hno' S hsS hSne hSV) (not_le_of_gt hlt)
  -- Helper: cross G {s} X < deg G s for any dangerous X
  have hdang_lt_deg : ∀ X, Dang X → cross G {s} X < deg G s := by
    intro X ⟨hXV, _, hXne, hXle⟩
    have hcomp : (V' \ X).Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
      exact hXne (Subset.antisymm hXV hem)
    have hsX : s ∉ X := fun hs => by simpa [V'] using hXV hs
    have hBne : (V' \ X) ≠ univ := fun hu => by
      have : s ∈ V' \ X := hu ▸ mem_univ s
      simp [V'] at this
    have hB4 : 4 ≤ cut G (V' \ X) := h4 (V' \ X) hcomp hBne
    have hdisj : Disjoint {s} (V' \ X) := by
      rw [Finset.disjoint_left]; intro x hx; simp at hx; subst hx; simp [V']
    have hunion : ({s} ∪ (V' \ X)) = Xᶜ := by
      ext x; simp only [mem_union, mem_singleton, mem_sdiff, mem_compl, V']
      by_cases hxs : x = s
      · subst hxs; simp [hsX]
      · simp [hxs]
    have heq := cut_union_disjoint G hdisj
    rw [hunion, cut_compl G X, cut_singleton G s] at heq
    -- cross G {s} X + cross G {s} (V' \ X) = deg G s
    have hpart : X ∪ (V' \ X) = V' := union_sdiff_of_subset hXV
    have hdj : Disjoint X (V' \ X) := disjoint_sdiff
    have hsum : cross G {s} X + cross G {s} (V' \ X) = deg G s := by
      rw [← cross_union_right G hdj, hpart]
      exact cut_singleton G s
    omega
  -- Find an initial pair of edges at s to produce a dangerous set with cross G {s} X >= 2
  have hex_pair : ∃ u₁ u₂ : Fin n, s ≠ u₁ ∧ s ≠ u₂ ∧
      (if u₁ = u₂ then 2 ≤ G.w s u₁ else 1 ≤ G.w s u₁ ∧ 1 ≤ G.w s u₂) := by
    have hsum : ∑ v ∈ V', G.w s v = deg G s := by
      have := cut_singleton G s; unfold cut cross at this; rwa [Finset.sum_singleton] at this
    have hdge4 : 4 ≤ deg G s := by omega
    by_cases h2 : ∃ u ∈ V', 2 ≤ G.w s u
    · obtain ⟨u, hu, hwu⟩ := h2
      have hsu : s ≠ u := by simp [V'] at hu; exact Ne.symm hu
      exact ⟨u, u, hsu, hsu, by simp [hwu]⟩
    · push Not at h2
      have hpos : (V'.filter fun u => 1 ≤ G.w s u).card ≥ 2 := by
        have hle : ∑ v ∈ V', G.w s v ≤ (V'.filter fun u => 1 ≤ G.w s u).card := by
          calc ∑ v ∈ V', G.w s v
              = ∑ v ∈ V'.filter (fun u => 1 ≤ G.w s u), G.w s v := by
                symm; refine Finset.sum_subset (filter_subset _ _) fun v hv hnv => ?_
                simp only [mem_filter, not_and, not_le] at hnv
                have := hnv hv; omega
            _ ≤ ∑ _v ∈ V'.filter (fun u => 1 ≤ G.w s u), 1 :=
                Finset.sum_le_sum fun v hv => by have := h2 v (mem_filter.mp hv).1; omega
            _ = _ := by simp
        omega
      obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (V'.filter fun u => 1 ≤ G.w s u).card)
      have h1 := mem_filter.mp hu₁; have h2' := mem_filter.mp hu₂
      have hs1 : s ≠ u₁ := by simp [V'] at h1; exact Ne.symm h1.1
      have hs2 : s ≠ u₂ := by simp [V'] at h2'; exact Ne.symm h2'.1
      exact ⟨u₁, u₂, hs1, hs2, by simp [hne, h1.2, h2'.2]⟩
  obtain ⟨u₁₀, u₂₀, hs1₀, hs2₀, hw₀⟩ := hex_pair
  obtain ⟨X₀, hX₀d, hu₁₀X, hu₂₀X⟩ := hblocked u₁₀ u₂₀ hs1₀ hs2₀ hw₀
  -- Pick a maximal dangerous set A containing X₀
  let Dset := univ.filter (fun X : Finset (Fin n) => Dang X ∧ X₀ ⊆ X)
  have hDne : Dset.Nonempty := ⟨X₀, mem_filter.mpr ⟨mem_univ _, hX₀d, Subset.rfl⟩⟩
  obtain ⟨A, hAmem, hAmax⟩ := exists_max_image Dset Finset.card hDne
  obtain ⟨hAd, hX₀A⟩ := (mem_filter.mp hAmem).2
  have hwu1 : 1 ≤ G.w s u₁₀ := by
    by_cases h12 : u₁₀ = u₂₀
    · subst h12; simp only [↓reduceIte] at hw₀; omega
    · simp only [h12, ↓reduceIte] at hw₀; omega
  have hAs_ge1 : 1 ≤ cross G {s} A := by
    have hu1A : u₁₀ ∈ A := hX₀A hu₁₀X
    calc 1 ≤ G.w s u₁₀ := hwu1
      _ ≤ ∑ v ∈ A, G.w s v := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu1A
      _ = cross G {s} A := by simp [cross]
  -- Since cross G {s} A < deg G s, there is w ∈ V' \ A with G.w s w ≥ 1
  have hltA := hdang_lt_deg A hAd
  have hex_w : ∃ w ∈ V' \ A, 1 ≤ G.w s w := by
    have hsum : cross G {s} A + cross G {s} (V' \ A) = deg G s := by
      rw [← cross_union_right G disjoint_sdiff, union_sdiff_of_subset hAd.1]
      exact cut_singleton G s
    have hpos : 0 < ∑ v ∈ V' \ A, G.w s v := by
      have : cross G {s} (V' \ A) = ∑ v ∈ V' \ A, G.w s v := by simp [cross]
      omega
    obtain ⟨w, hwmem, hww⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    exact ⟨w, hwmem, Nat.pos_of_ne_zero hww⟩
  obtain ⟨w, hwmem, hww⟩ := hex_w
  have hsw : s ≠ w := by
    have := (mem_sdiff.mp hwmem).1; simp [V'] at this; exact Ne.symm this
  have hwA : w ∉ A := (mem_sdiff.mp hwmem).2
  have hu1A : u₁₀ ∈ A := hX₀A hu₁₀X
  have hu1w : u₁₀ ≠ w := fun h => hwA (h ▸ hu1A)
  obtain ⟨B, hBd, hu1B, hwB⟩ := hblocked u₁₀ w hs1₀ hsw (by simp [hu1w, hwu1, hww])
  -- Now derive the 10-line parity + submodularity contradiction!
  have hBAne : (B \ A).Nonempty := ⟨w, mem_sdiff.mpr ⟨hwB, hwA⟩⟩
  have hABne : (A \ B).Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
    have hBmem : B ∈ Dset := mem_filter.mpr ⟨mem_univ _, hBd, hX₀A.trans hem⟩
    have hle := hAmax B hBmem
    have hlt : A.card < B.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hem, fun heq => hwA (heq ▸ hwB)⟩)
    omega
  have hs_not_A : s ∉ A := fun hs => by simpa [V'] using hAd.1 hs
  have hs_not_B : s ∉ B := fun hs => by simpa [V'] using hBd.1 hs
  have hAB4 : 4 ≤ cut G (A \ B) :=
    h4 (A \ B) hABne (fun hu => hs_not_A (mem_sdiff.mp (hu ▸ mem_univ s)).1)
  have hBA4 : 4 ≤ cut G (B \ A) :=
    h4 (B \ A) hBAne (fun hu => hs_not_B (mem_sdiff.mp (hu ▸ mem_univ s)).1)
  have hcosub := cut_cosubmod_eq G A B
  have hcross_ge1 : 1 ≤ cross G (A ∩ B) (A ∪ B)ᶜ := by
    have hs_in : s ∈ (A ∪ B)ᶜ := by simp [hs_not_A, hs_not_B]
    have hu_in : u₁₀ ∈ A ∩ B := mem_inter.mpr ⟨hu1A, hu1B⟩
    unfold cross
    calc 1 ≤ G.w u₁₀ s := by rw [G.symm]; exact hwu1
      _ ≤ ∑ v ∈ (A ∪ B)ᶜ, G.w u₁₀ v := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs_in
      _ ≤ ∑ u ∈ A ∩ B, ∑ v ∈ (A ∪ B)ᶜ, G.w u v :=
          Finset.single_le_sum (f := fun u => ∑ v ∈ (A ∪ B)ᶜ, G.w u v) (fun _ _ => Nat.zero_le _) hu_in
  have hKA5 : cut G A = 5 := by have := hAd.2.2.2; have := hBd.2.2.2; omega
  have hKB5 : cut G B = 5 := by have := hAd.2.2.2; have := hBd.2.2.2; omega
  have hKAB4 : cut G (A \ B) = 4 := by have := hAd.2.2.2; have := hBd.2.2.2; omega
  -- Cut identity on A = (A \ B) ∪ (A ∩ B) forces cut G (A ∩ B) to be ODD and >= 5!
  have hA_split : (A \ B) ∪ (A ∩ B) = A := by ext x; simp; tauto
  have hA_disj : Disjoint (A \ B) (A ∩ B) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (mem_sdiff.mp hx1).2 (mem_inter.mp hx2).2
  have hcutA_eq := cut_union_disjoint G hA_disj
  rw [hA_split, hKA5, hKAB4] at hcutA_eq
  have hAiB_ne : (A ∩ B).Nonempty := ⟨u₁₀, mem_inter.mpr ⟨hu1A, hu1B⟩⟩
  have hAiB_4 : 4 ≤ cut G (A ∩ B) :=
    h4 (A ∩ B) hAiB_ne (fun hu => hs_not_A (mem_inter.mp (hu ▸ mem_univ s)).1)
  have hAiB_ge5 : 5 ≤ cut G (A ∩ B) := by omega
  -- Submodularity on A, B
  have hsub := cut_submod_eq G A B
  rw [hKA5, hKB5] at hsub
  by_cases hUV : A ∪ B = V'
  · have hcutUV : cut G (A ∪ B) = deg G s := by
      rw [hUV, cut_compl G {s}, cut_singleton G s]
    rw [hcutUV] at hsub
    rcases hdeg with hd4 | hd6
    · omega
    · omega
  · have hUV_d : Dang (A ∪ B) :=
      ⟨union_subset hAd.1 hBd.1, hAd.2.1.mono subset_union_left, hUV, by omega⟩
    have hUV_mem : A ∪ B ∈ Dset :=
      mem_filter.mpr ⟨mem_univ _, hUV_d, hX₀A.trans subset_union_left⟩
    have hle := hAmax (A ∪ B) hUV_mem
    have hlt : A.card < (A ∪ B).card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_union_left, fun heq => hwA (heq ▸ mem_union_right A hwB)⟩)
    omega

/- Suppressing a degree-2 vertex (after one split at a degree-4 vertex) -/

private def deleteVertex {n : ℕ} (G : WG (n + 1)) (s : Fin (n + 1)) : WG n where
  w := fun i j => G.w (s.succAbove i) (s.succAbove j)
  symm := fun _ _ => G.symm _ _
  diag := fun _ => G.diag _

private lemma deleteVertex_cut_of_deg_zero {n : ℕ} (G : WG (n + 1)) (s : Fin (n + 1))
    (hs0 : deg G s = 0) (S : Finset (Fin n)) :
    cut (deleteVertex G s) S = cut G (S.map s.succAboveEmb) := by
  have hws : ∀ y, G.w s y = 0 := fun y =>
    Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ y)).trans hs0.le)
  have hsw : ∀ x, G.w x s = 0 := fun x => by rw [G.symm]; exact hws x
  unfold cut cross deleteVertex
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcompl : (S.map s.succAboveEmb)ᶜ = insert s (Sᶜ.map s.succAboveEmb) := by
    ext x
    simp only [mem_compl, mem_map, mem_insert, Fin.succAboveEmb_apply]
    by_cases hxs : x = s
    · subst hxs
      simp only [true_or, iff_true, not_exists, not_and]
      intro a _; exact Fin.succAbove_ne x a
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxs
      simp [Fin.succAbove_ne, (Fin.succAbove_right_injective).eq_iff]
  rw [hcompl, Finset.sum_insert]
  · rw [hsw, zero_add, Finset.sum_map]; rfl
  · simp [Fin.succAbove_ne]

private lemma deleteVertex_deg_of_deg_zero {n : ℕ} (G : WG (n + 1)) (s : Fin (n + 1))
    (hs0 : deg G s = 0) (i : Fin n) :
    deg (deleteVertex G s) i = deg G (s.succAbove i) := by
  rw [← cut_singleton, ← cut_singleton, deleteVertex_cut_of_deg_zero G s hs0 {i}]
  simp

private lemma deleteVertex_totalW_of_deg_zero {n : ℕ} (G : WG (n + 1)) (s : Fin (n + 1))
    (hs0 : deg G s = 0) :
    totalW (deleteVertex G s) = totalW G := by
  have h1 : totalW (deleteVertex G s) = ∑ i : Fin n, deg (deleteVertex G s) i := rfl
  have h2 : totalW G = ∑ u : Fin (n + 1), deg G u := rfl
  rw [h1, h2, Fin.sum_univ_succAbove _ s, hs0, zero_add]
  exact Finset.sum_congr rfl fun i _ => deleteVertex_deg_of_deg_zero G s hs0 i

private lemma deleteVertex_lift_ori {n : ℕ} (G : WG (n + 1)) (s : Fin (n + 1))
    (hs0 : deg G s = 0) (f' : Fin n → Fin n → ℤ) (hori : IsOri (deleteVertex G s) f') :
    ∃ f : Fin (n + 1) → Fin (n + 1) → ℤ, IsOri G f ∧
      netOut f s = 0 ∧ ∀ i : Fin n, netOut f (s.succAbove i) = netOut f' i := by
  classical
  have hws : ∀ y, G.w s y = 0 := fun y =>
    Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ y)).trans hs0.le)
  have hsw : ∀ x, G.w x s = 0 := fun x => by rw [G.symm]; exact hws x
  let f : Fin (n + 1) → Fin (n + 1) → ℤ := fun x y =>
    if hx : x = s then 0
    else if hy : y = s then 0
    else f' (Classical.choose (Fin.exists_succAbove_eq hx))
            (Classical.choose (Fin.exists_succAbove_eq hy))
  have hf_succ : ∀ i j : Fin n, f (s.succAbove i) (s.succAbove j) = f' i j := by
    intro i j
    have hi : s.succAbove i ≠ s := Fin.succAbove_ne s i
    have hj : s.succAbove j ≠ s := Fin.succAbove_ne s j
    simp only [f, hi, hj, ↓reduceDIte]
    have hci : Classical.choose (Fin.exists_succAbove_eq hi) = i :=
      Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hi))
    have hcj : Classical.choose (Fin.exists_succAbove_eq hj) = j :=
      Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hj))
    rw [hci, hcj]
  have hf_s1 : ∀ y, f s y = 0 := fun y => by simp [f]
  have hf_s2 : ∀ x, f x s = 0 := fun x => by by_cases hx : x = s <;> simp [f, hx]
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x y
    by_cases hx : x = s
    · subst hx; simp [hf_s1, hf_s2]
    · by_cases hy : y = s
      · subst hy; simp [hf_s1, hf_s2]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hy
        rw [hf_succ, hf_succ, hori.1]
  · intro x y
    by_cases hx : x = s
    · subst hx; simp [hf_s1]
    · by_cases hy : y = s
      · subst hy; simp [hf_s2]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hy
        rw [hf_succ]; exact hori.2.1 i j
  · intro x y
    by_cases hx : x = s
    · subst hx; simp [hf_s1, hws]
    · by_cases hy : y = s
      · subst hy; simp [hf_s2, hsw]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hy
        rw [hf_succ]; exact hori.2.2 i j
  · unfold netOut; simp [hf_s1]
  · intro i
    unfold netOut
    rw [Fin.sum_univ_succAbove _ s, hf_s2, zero_add]
    exact Finset.sum_congr rfl fun j _ => hf_succ i j

private lemma eliminate_deg_four {n : ℕ} (G : WG (n + 1)) (hn : 4 ≤ n + 1) (h4 : Is4EC G)
    (s : Fin (n + 1)) (hs4 : deg G s = 4) :
    ∃ G' : WG n, Is4EC G' ∧ totalW G' < totalW G ∧
      (∀ i : Fin n, Even (deg G' i) ↔ Even (deg G (s.succAbove i))) ∧
      (∀ f', IsGoodOri G' f' → ∃ f, IsGoodOri G f) := by
  -- Step 1: Split off one valid pair (u₁, u₂) at s
  obtain ⟨u₁, u₂, hs1, hs2, hw1, hcut1⟩ := exists_valid_split_pair G hn h4 s (Or.inl hs4)
  let G₁ := splitOff G s u₁ u₂
  have hdeg1_s : deg G₁ s = 2 := by
    have := splitOff_deg G hs1 hs2 hw1 s
    have hne : ¬ (u₁ = u₂ ∧ s = u₁) := fun h => hs1 h.2
    simp only [↓reduceIte, hne, sub_zero, hs4] at this
    change (deg G₁ s : ℤ) = (4 : ℕ) - 2 at this
    omega
  -- Step 2: Split off the remaining 2 edges at s to make deg s = 0
  have hex2 : ∃ v₁ v₂ : Fin (n + 1), s ≠ v₁ ∧ s ≠ v₂ ∧
      (if v₁ = v₂ then 2 ≤ G₁.w s v₁ else 1 ≤ G₁.w s v₁ ∧ 1 ≤ G₁.w s v₂) := by
    have hsum : ∑ v ∈ ({s} : Finset (Fin (n + 1)))ᶜ, G₁.w s v = 2 := by
      have := cut_singleton G₁ s; unfold cut cross at this
      rw [Finset.sum_singleton] at this; omega
    by_cases h2 : ∃ u ∈ ({s} : Finset (Fin (n + 1)))ᶜ, 2 ≤ G₁.w s u
    · obtain ⟨u, hu, hwu⟩ := h2
      have hsu : s ≠ u := by simp at hu; exact Ne.symm hu
      exact ⟨u, u, hsu, hsu, by simp [hwu]⟩
    · push Not at h2
      have hpos : (({s} : Finset (Fin (n + 1)))ᶜ.filter fun u => 1 ≤ G₁.w s u).card ≥ 2 := by
        have hle : ∑ v ∈ ({s} : Finset (Fin (n + 1)))ᶜ, G₁.w s v ≤
            (({s} : Finset (Fin (n + 1)))ᶜ.filter fun u => 1 ≤ G₁.w s u).card := by
          calc ∑ v ∈ ({s} : Finset (Fin (n + 1)))ᶜ, G₁.w s v
              = ∑ v ∈ ({s} : Finset (Fin (n + 1)))ᶜ.filter (fun u => 1 ≤ G₁.w s u), G₁.w s v := by
                symm; refine Finset.sum_subset (filter_subset _ _) fun v hv hnv => ?_
                simp only [mem_filter, not_and, not_le] at hnv; have := hnv hv; omega
            _ ≤ ∑ _v ∈ ({s} : Finset (Fin (n + 1)))ᶜ.filter (fun u => 1 ≤ G₁.w s u), 1 :=
                Finset.sum_le_sum fun v hv => by have := h2 v (mem_filter.mp hv).1; omega
            _ = _ := by simp
        omega
      obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp (by omega :
        1 < (({s} : Finset (Fin (n + 1)))ᶜ.filter fun u => 1 ≤ G₁.w s u).card)
      have h1' := mem_filter.mp hv₁; have h2' := mem_filter.mp hv₂
      have hsv1 : s ≠ v₁ := by simp at h1'; exact Ne.symm h1'.1
      have hsv2 : s ≠ v₂ := by simp at h2'; exact Ne.symm h2'.1
      exact ⟨v₁, v₂, hsv1, hsv2, by simp [hne, h1'.2, h2'.2]⟩
  obtain ⟨v₁, v₂, hsv1, hsv2, hw2⟩ := hex2
  let G₂ := splitOff G₁ s v₁ v₂
  have hdeg2_s : deg G₂ s = 0 := by
    have := splitOff_deg G₁ hsv1 hsv2 hw2 s
    have hne : ¬ (v₁ = v₂ ∧ s = v₁) := fun h => hsv1 h.2
    simp only [↓reduceIte, hne, sub_zero, hdeg1_s] at this
    change (deg G₂ s : ℤ) = (2 : ℕ) - 2 at this
    omega
  let G' := deleteVertex G₂ s
  have hpar_all : ∀ i : Fin n, Even (deg G' i) ↔ Even (deg G (s.succAbove i)) := by
    intro i
    rw [deleteVertex_deg_of_deg_zero G₂ s hdeg2_s i]
    have hd2 : (deg G₂ (s.succAbove i) : ℤ) = (deg G₁ (s.succAbove i) : ℤ) -
        (if v₁ = v₂ ∧ s.succAbove i = v₁ then 2 else 0) := by
      have := splitOff_deg G₁ hsv1 hsv2 hw2 (s.succAbove i)
      simp only [Fin.succAbove_ne s i, ↓reduceIte, sub_zero] at this
      exact this
    have hd1 : (deg G₁ (s.succAbove i) : ℤ) = (deg G (s.succAbove i) : ℤ) -
        (if u₁ = u₂ ∧ s.succAbove i = u₁ then 2 else 0) := by
      have := splitOff_deg G hs1 hs2 hw1 (s.succAbove i)
      simp only [Fin.succAbove_ne s i, ↓reduceIte, sub_zero] at this
      exact this
    have hdiff : (2 : ℤ) ∣ (deg G (s.succAbove i) : ℤ) - (deg G₂ (s.succAbove i) : ℤ) := by
      split_ifs at hd1 hd2
      · exact ⟨2, by omega⟩
      · exact ⟨1, by omega⟩
      · exact ⟨1, by omega⟩
      · exact ⟨0, by omega⟩
    obtain ⟨d, hd⟩ := hdiff
    constructor <;> rintro ⟨k, hk⟩
    · refine ⟨(deg G (s.succAbove i)) / 2, ?_⟩; omega
    · refine ⟨(deg G₂ (s.succAbove i)) / 2, ?_⟩; omega
  refine ⟨G', ?_, ?_, hpar_all, ?_⟩
  · -- Is4EC G'
    intro S hSne hSuniv
    rw [deleteVertex_cut_of_deg_zero G₂ s hdeg2_s S]
    let T := S.map s.succAboveEmb
    have hsT : s ∉ T := by simp [T, Fin.succAbove_ne]
    have hTne : T.Nonempty := hSne.map
    have hTneV' : T ≠ ({s} : Finset (Fin (n + 1)))ᶜ := by
      intro heq
      apply hSuniv
      ext i
      simp only [mem_univ, iff_true]
      have hmem : s.succAbove i ∈ T := heq ▸ by simp [Fin.succAbove_ne]
      simpa [T] using hmem
    have hcut2 : (cut G₂ T : ℤ) = (cut G₁ T : ℤ) - if v₁ ∈ T ∧ v₂ ∈ T then 2 else 0 :=
      splitOff_cut_of_notMem G₁ hsv1 hsv2 hw2 T hsT
    by_cases hv : v₁ ∈ T ∧ v₂ ∈ T
    · -- Both remaining edges at s go into T, so cut G₁ T = cut G₁ (V' \ T) + 2!
      let U := ({s} : Finset (Fin (n + 1)))ᶜ \ T
      have hsU : s ∉ U := by simp [U]
      have hUne : U.Nonempty := by
        by_contra hem
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
        apply hTneV'
        exact Subset.antisymm (fun x hx => by simp; rintro rfl; exact hsT hx) hem
      have hUneV' : U ≠ ({s} : Finset (Fin (n + 1)))ᶜ := by
        intro heq
        obtain ⟨x, hx⟩ := hTne
        have : x ∈ U := heq ▸ by simp; rintro rfl; exact hsT hx
        exact (mem_sdiff.mp this).2 hx
      have hU4 : 4 ≤ cut G₁ U := hcut1 U hsU hUne hUneV'
      have hdisj : Disjoint {s} U := by
        rw [Finset.disjoint_left]; intro x hx; simp at hx; subst hx; exact hsU
      have hunion : {s} ∪ U = Tᶜ := by
        ext x; simp only [mem_union, mem_singleton, mem_sdiff, mem_compl, U]
        by_cases hxs : x = s
        · subst hxs; simp [hsT]
        · simp [hxs]
      have heq := cut_union_disjoint G₁ hdisj
      rw [hunion, cut_compl G₁ T, cut_singleton G₁ s, hdeg1_s] at heq
      -- cross G₁ {s} U = 0 because both edges of s (total deg 2) go to v₁, v₂ ∈ T!
      have hcrossT : 2 ≤ cross G₁ {s} T := by
        unfold cross; rw [Finset.sum_singleton]
        by_cases hv12 : v₁ = v₂
        · subst hv12; simp only [↓reduceIte] at hw2
          exact hw2.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv.1)
        · simp only [hv12, ↓reduceIte] at hw2
          have hpair : {v₁, v₂} ⊆ T := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> tauto
          calc 2 ≤ G₁.w s v₁ + G₁.w s v₂ := by omega
            _ = ∑ y ∈ ({v₁, v₂} : Finset (Fin (n + 1))), G₁.w s y := by rw [Finset.sum_pair hv12]
            _ ≤ ∑ y ∈ T, G₁.w s y := Finset.sum_le_sum_of_subset hpair
      have hcross_sum : cross G₁ {s} T + cross G₁ {s} U = 2 := by
        have hdj : Disjoint T U := disjoint_sdiff
        have hTU : T ∪ U = ({s} : Finset (Fin (n + 1)))ᶜ :=
          union_sdiff_of_subset (fun x hx => by simp; rintro rfl; exact hsT hx)
        rw [← cross_union_right G₁ hdj, hTU, ← hdeg1_s]; exact cut_singleton G₁ s
      have hcrossU0 : cross G₁ {s} U = 0 := by omega
      rw [hcrossU0] at heq
      simp only [hv] at hcut2
      change 4 ≤ cut G₂ T
      omega
    · simp only [hv, ↓reduceIte, sub_zero] at hcut2
      have hT4 : 4 ≤ cut G₁ T := hcut1 T hsT hTne hTneV'
      change 4 ≤ cut G₂ T
      omega
  · -- totalW G' < totalW G
    rw [deleteVertex_totalW_of_deg_zero G₂ s hdeg2_s]
    exact (splitOff_totalW_lt G₁ hsv1 hsv2 hw2).trans (splitOff_totalW_lt G hs1 hs2 hw1)
  · -- Lift IsGoodOri
    intro f' hgood'
    obtain ⟨f₂, hori₂, hns₂, hni₂⟩ := deleteVertex_lift_ori G₂ s hdeg2_s f' hgood'.1
    obtain ⟨f₁, hori₁, hnet₁⟩ := splitOff_lift_ori G₁ hsv1 hsv2 hw2 f₂ hori₂
    obtain ⟨f, hori, hnet⟩ := splitOff_lift_ori G hs1 hs2 hw1 f₁ hori₁
    refine ⟨f, hori, fun v => ?_⟩
    have hnv : netOut f v = netOut f₂ v := (hnet v).trans (hnet₁ v)
    by_cases hvs : v = s
    · subst hvs
      rw [hnv, hns₂, hs4]
      exact ⟨fun _ => rfl, fun hodd => absurd hodd (by decide)⟩
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hvs
      rw [hnv, hni₂ i]
      have hpar := hpar_all i
      have hpar_odd : Odd (deg G' i) ↔ Odd (deg G (s.succAbove i)) := by
        rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, hpar]
      exact ⟨fun he => (hgood'.2 i).1 (hpar.mpr he), fun ho => (hgood'.2 i).2 (hpar_odd.mpr ho)⟩

/- Section 4: ZMod 3-Connectedness and Base Case for 5-Regular 8-Vertex Graphs -/

private def Z3Conn {n : ℕ} (G : WG n) : Prop :=
  ∀ b : Fin n → ZMod 3, (∑ v : Fin n, b v) = 0 →
    ∃ f : Fin n → Fin n → ℤ, IsOri G f ∧ ∀ v, ((netOut f v : ℤ) : ZMod 3) = b v

private lemma exists_int_zmod3_of_ge_two (m : ℕ) (hm : 2 ≤ m) (r : ZMod 3) :
    ∃ x : ℤ, |x| ≤ (m : ℤ) ∧ (2 : ℤ) ∣ (m : ℤ) - x ∧ (x : ZMod 3) = r := by
  have h1 : (m : ZMod 3) = r ∨ ((m : ℤ) - 2 : ZMod 3) = r ∨ ((m : ℤ) - 4 : ZMod 3) = r := by
    have hfin : ∀ a b : ZMod 3, a = b ∨ a - 2 = b ∨ a - 4 = b := by decide
    simpa using hfin (m : ZMod 3) r
  have hmZ : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  rcases h1 with h | h | h
  · exact ⟨(m : ℤ), by rw [abs_le]; omega, ⟨0, by omega⟩, by simpa using h⟩
  · exact ⟨(m : ℤ) - 2, by rw [abs_le]; omega, ⟨1, by omega⟩, by simpa using h⟩
  · exact ⟨(m : ℤ) - 4, by rw [abs_le]; omega, ⟨2, by omega⟩, by simpa using h⟩

private lemma split_ori_sum {α : Type} [DecidableEq α] (S : Finset α) (c : α → ℕ) (z : ℤ)
    (hle : |z| ≤ (∑ x ∈ S, c x : ℕ)) (hpar : (2 : ℤ) ∣ ((∑ x ∈ S, c x : ℕ) : ℤ) - z) :
    ∃ g : α → ℤ, (∀ x ∈ S, |g x| ≤ (c x : ℤ) ∧ (2 : ℤ) ∣ (c x : ℤ) - g x) ∧
      ∑ x ∈ S, g x = z := by
  induction S using Finset.induction_on generalizing z with
  | empty =>
    simp only [Finset.sum_empty, Nat.cast_zero] at hle
    have hz : z = 0 := by rw [abs_le] at hle; omega
    exact ⟨fun _ => 0, fun _ h => absurd h (notMem_empty _), by simp [hz]⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hle hpar
    have hle' : |z| ≤ (c a : ℤ) + ((∑ x ∈ s, c x : ℕ) : ℤ) := by exact_mod_cast hle
    have hpar' : (2 : ℤ) ∣ (c a : ℤ) + ((∑ x ∈ s, c x : ℕ) : ℤ) - z := by exact_mod_cast hpar
    set M : ℤ := ((∑ x ∈ s, c x : ℕ) : ℤ)
    have hM0 : 0 ≤ M := Nat.cast_nonneg _
    have hca0 : (0 : ℤ) ≤ (c a : ℤ) := Nat.cast_nonneg _
    rw [abs_le] at hle'
    set lo : ℤ := max (-(c a : ℤ)) (z - M)
    set hi : ℤ := min (c a : ℤ) (z + M)
    have hlo1 : -(c a : ℤ) ≤ lo := le_max_left _ _
    have hlo2 : z - M ≤ lo := le_max_right _ _
    have hhi1 : hi ≤ (c a : ℤ) := min_le_left _ _
    have hhi2 : hi ≤ z + M := min_le_right _ _
    have hlo_le : lo ≤ hi := by
      rw [le_min_iff, max_le_iff, max_le_iff]; omega
    have hex_ga : ∃ ga : ℤ, |ga| ≤ (c a : ℤ) ∧ (2 : ℤ) ∣ (c a : ℤ) - ga ∧ |z - ga| ≤ M := by
      obtain ⟨k, hk⟩ := hpar'
      by_cases h1 : (2 : ℤ) ∣ (c a : ℤ) - lo
      · exact ⟨lo, by rw [abs_le]; omega, h1, by rw [abs_le]; omega⟩
      · have h2 : (2 : ℤ) ∣ (c a : ℤ) - (lo + 1) := by omega
        have hlt : lo < hi := by
          by_contra hge
          have heq : lo = hi := le_antisymm hlo_le (not_lt.mp hge)
          have hlo_cases : lo = -(c a : ℤ) ∨ lo = z - M := max_choice _ _
          have hhi_cases : hi = (c a : ℤ) ∨ hi = z + M := min_choice _ _
          rcases hlo_cases with hca1 | hlom
          · exact h1 ⟨c a, by omega⟩
          · rcases hhi_cases with hca2 | hhim
            · rw [heq, hca2] at h1; exact h1 ⟨0, by omega⟩
            · have hM0' : M = 0 := by omega
              have hloz : lo = z := by omega
              exact h1 ⟨k, by omega⟩
        exact ⟨lo + 1, by rw [abs_le]; omega, h2, by rw [abs_le]; omega⟩
    obtain ⟨ga, hga_le, hga_par, hrem_le⟩ := hex_ga
    have hrem_par : (2 : ℤ) ∣ ((∑ x ∈ s, c x : ℕ) : ℤ) - (z - ga) := by
      obtain ⟨k1, hk1⟩ := hpar'; obtain ⟨k2, hk2⟩ := hga_par
      exact ⟨k1 - k2, by omega⟩
    obtain ⟨gs, hgs_ok, hgs_sum⟩ := ih (z - ga) hrem_le hrem_par
    refine ⟨fun x => if x = a then ga else gs x, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hxs
      · simp [hga_le, hga_par]
      · have hxa : x ≠ a := fun h => ha (h ▸ hxs)
        simp [hxa, hgs_ok x hxs]
    · rw [Finset.sum_insert ha, if_pos rfl]
      have hcongr : ∑ x ∈ s, (if x = a then ga else gs x) = ∑ x ∈ s, gs x :=
        Finset.sum_congr rfl fun x hx => if_neg (fun h => ha (by rw [← h]; exact hx))
      rw [hcongr, hgs_sum]; ring

private lemma z3Conn_card_one (G : WG 1) : Z3Conn G := by
  intro b hb
  refine ⟨fun _ _ => 0, ⟨fun _ _ => by simp, fun u v => by simp, fun u v => by
    fin_cases u; fin_cases v; simp [G.diag]⟩, fun v => ?_⟩
  have hv0 : v = 0 := Subsingleton.elim v 0
  subst hv0
  have hb0 : b 0 = 0 := by simpa using hb
  simp [netOut, hb0]

private lemma z3Conn_mono {n : ℕ} (G₁ G₂ : WG n) (hle : ∀ u v, G₁.w u v ≤ G₂.w u v)
    (h1 : Z3Conn G₁) : Z3Conn G₂ := by
  -- Orient the extra edges (G₂.w - G₁.w) from smaller index to larger index, then cancel with G₁!
  let d : Fin n → Fin n → ℤ := fun u v =>
    if u < v then ((G₂.w u v - G₁.w u v : ℕ) : ℤ)
    else if v < u then -((G₂.w u v - G₁.w u v : ℕ) : ℤ)
    else 0
  have hd_skew : ∀ u v, d u v = -d v u := by
    intro u v
    rcases lt_trichotomy u v with h | rfl | h
    · have hnv : ¬ v < u := not_lt.mpr h.le
      simp [d, h, hnv, G₁.symm u v, G₂.symm u v]
    · simp [d]
    · have hnu : ¬ u < v := not_lt.mpr h.le
      simp [d, h, hnu, G₁.symm u v, G₂.symm u v]
  intro b hb
  let b₁ : Fin n → ZMod 3 := fun u => b u - ((netOut d u : ℤ) : ZMod 3)
  have hb₁ : ∑ u : Fin n, b₁ u = 0 := by
    simp only [b₁, Finset.sum_sub_distrib, hb, zero_sub]
    have hs : (∑ u : Fin n, ((netOut d u : ℤ) : ZMod 3)) = ((∑ u : Fin n, netOut d u : ℤ) : ZMod 3) := by
      push_cast; rfl
    rw [hs, sum_netOut_univ d hd_skew]; simp
  obtain ⟨f₁, hori₁, hnet₁⟩ := h1 b₁ hb₁
  refine ⟨fun u v => f₁ u v + d u v, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u v; dsimp only; rw [hori₁.1 u v, hd_skew u v]; ring
  · intro u v
    have h1le := hori₁.2.1 u v
    have hwl := hle u v
    have hdle : |d u v| ≤ ((G₂.w u v - G₁.w u v : ℕ) : ℤ) := by
      rcases lt_trichotomy u v with h | rfl | h
      · simp [d, h]
      · simp [d]
      · have hnu : ¬ u < v := not_lt.mpr h.le
        simp [d, h, hnu]
    have htri := abs_add_le (f₁ u v) (d u v)
    have hcast : ((G₂.w u v - G₁.w u v : ℕ) : ℤ) = (G₂.w u v : ℤ) - (G₁.w u v : ℤ) :=
      Nat.cast_sub (hle u v)
    linarith
  · intro u v
    obtain ⟨k, hk⟩ := hori₁.2.2 u v
    have hcast : ((G₂.w u v - G₁.w u v : ℕ) : ℤ) = (G₂.w u v : ℤ) - (G₁.w u v : ℤ) :=
      Nat.cast_sub (hle u v)
    rcases lt_trichotomy u v with h | rfl | h
    · simp only [d, h, ↓reduceIte]
      exact ⟨k, by omega⟩
    · simp only [d, lt_irrefl, ↓reduceIte, G₂.diag u, G₁.diag u] at hk ⊢
      exact ⟨k, by omega⟩
    · have hnu : ¬ u < v := not_lt.mpr h.le
      simp only [d, hnu, h, ↓reduceIte]
      exact ⟨k + ((G₂.w u v - G₁.w u v : ℕ) : ℤ), by omega⟩
  · intro v
    have hadd : netOut (fun u w => f₁ u w + d u w) v = netOut f₁ v + netOut d v := by
      unfold netOut; exact Finset.sum_add_distrib
    rw [hadd, Int.cast_add, hnet₁ v]
    simp [b₁]

private lemma z3Conn_digon (G : WG 2) (hw : 2 ≤ G.w 0 1) : Z3Conn G := by
  intro b hb
  obtain ⟨x, hxle, hxpar, hxr⟩ := exists_int_zmod3_of_ge_two (G.w 0 1) hw (b 0)
  let f : Fin 2 → Fin 2 → ℤ := fun u v =>
    if u = 0 ∧ v = 1 then x else if u = 1 ∧ v = 0 then -x else 0
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u v; fin_cases u <;> fin_cases v <;> simp [f]
  · intro u v; fin_cases u <;> fin_cases v <;> simp [f, G.symm 1 0, hxle]
  · intro u v; fin_cases u <;> fin_cases v
    · simp [f, G.diag]
    · simp [f, hxpar]
    · change (2 : ℤ) ∣ (G.w 1 0 : ℤ) - (-x)
      rw [G.symm 1 0]
      obtain ⟨k, hk⟩ := hxpar; exact ⟨(G.w 0 1 : ℤ) - k, by linarith⟩
    · simp [f, G.diag]
  · intro v
    have hb1 : b 1 = -b 0 := by
      rw [Fin.sum_univ_two] at hb
      exact eq_neg_of_add_eq_zero_right hb
    fin_cases v
    · simp [netOut, f, hxr]
    · simp [netOut, f, hb1, hxr]

private lemma w4_rim_exists :
    ∀ b₁ b₂ b₃ b₄ : ZMod 3, ∃ r₁ r₂ r₃ r₄ : Bool,
      let val := fun c : Bool => if c then (1 : ZMod 3) else 2
      val r₁ - val r₄ ≠ b₁ ∧ val r₂ - val r₁ ≠ b₂ ∧
      val r₃ - val r₂ ≠ b₃ ∧ val r₄ - val r₃ ≠ b₄ := by
  decide

private def W4 : WG 5 where
  w := ![![0, 1, 1, 1, 1],
         ![1, 0, 1, 0, 1],
         ![1, 1, 0, 1, 0],
         ![1, 0, 1, 0, 1],
         ![1, 1, 0, 1, 0]]
  symm := by intro u v; fin_cases u <;> fin_cases v <;> rfl
  diag := by intro u; fin_cases u <;> rfl

private def w4Flow (s1 s2 s3 s4 r1 r2 r3 r4 : ℤ) : Fin 5 → Fin 5 → ℤ :=
  ![![0, -s1, -s2, -s3, -s4],
    ![s1, 0, r1, 0, -r4],
    ![s2, -r1, 0, r2, 0],
    ![s3, 0, -r2, 0, r3],
    ![s4, r4, 0, -r3, 0]]

private lemma fin5_cases (u : Fin 5) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by
  fin_cases u <;> simp

private lemma w4Flow_ori (s1 s2 s3 s4 r1 r2 r3 r4 : ℤ)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    (hs3 : s3 = 1 ∨ s3 = -1) (hs4 : s4 = 1 ∨ s4 = -1)
    (hr1 : r1 = 1 ∨ r1 = -1) (hr2 : r2 = 1 ∨ r2 = -1)
    (hr3 : r3 = 1 ∨ r3 = -1) (hr4 : r4 = 1 ∨ r4 = -1) :
    IsOri W4 (w4Flow s1 s2 s3 s4 r1 r2 r3 r4) := by
  have hpm_le : ∀ x : ℤ, (x = 1 ∨ x = -1) → |x| ≤ ((1 : ℕ) : ℤ) ∧ |-x| ≤ ((1 : ℕ) : ℤ) := by
    intro x h; rcases h with rfl | rfl <;> norm_num
  have hpm_par : ∀ x : ℤ, (x = 1 ∨ x = -1) →
      (2 : ℤ) ∣ ((1 : ℕ) : ℤ) - x ∧ (2 : ℤ) ∣ ((1 : ℕ) : ℤ) - (-x) := by
    intro x h; rcases h with rfl | rfl
    · exact ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩
    · exact ⟨⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩
  have h0le : |(0 : ℤ)| ≤ ((0 : ℕ) : ℤ) := by norm_num
  have h0par : (2 : ℤ) ∣ ((0 : ℕ) : ℤ) - 0 := ⟨0, by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases v with rfl | rfl | rfl | rfl | rfl <;>
      simp only [w4Flow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
  · intro u v
    rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases v with rfl | rfl | rfl | rfl | rfl <;>
      simp only [w4Flow, W4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      first
      | exact h0le
      | exact (hpm_le _ hs1).1 | exact (hpm_le _ hs1).2
      | exact (hpm_le _ hs2).1 | exact (hpm_le _ hs2).2
      | exact (hpm_le _ hs3).1 | exact (hpm_le _ hs3).2
      | exact (hpm_le _ hs4).1 | exact (hpm_le _ hs4).2
      | exact (hpm_le _ hr1).1 | exact (hpm_le _ hr1).2
      | exact (hpm_le _ hr2).1 | exact (hpm_le _ hr2).2
      | exact (hpm_le _ hr3).1 | exact (hpm_le _ hr3).2
      | exact (hpm_le _ hr4).1 | exact (hpm_le _ hr4).2
  · intro u v
    rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases v with rfl | rfl | rfl | rfl | rfl <;>
      simp only [w4Flow, W4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      first
      | exact h0par
      | exact (hpm_par _ hs1).1 | exact (hpm_par _ hs1).2
      | exact (hpm_par _ hs2).1 | exact (hpm_par _ hs2).2
      | exact (hpm_par _ hs3).1 | exact (hpm_par _ hs3).2
      | exact (hpm_par _ hs4).1 | exact (hpm_par _ hs4).2
      | exact (hpm_par _ hr1).1 | exact (hpm_par _ hr1).2
      | exact (hpm_par _ hr2).1 | exact (hpm_par _ hr2).2
      | exact (hpm_par _ hr3).1 | exact (hpm_par _ hr3).2
      | exact (hpm_par _ hr4).1 | exact (hpm_par _ hr4).2

private lemma w4Flow_netOut (s1 s2 s3 s4 r1 r2 r3 r4 : ℤ) :
    netOut (w4Flow s1 s2 s3 s4 r1 r2 r3 r4) 0 = -(s1 + s2 + s3 + s4) ∧
    netOut (w4Flow s1 s2 s3 s4 r1 r2 r3 r4) 1 = s1 + r1 - r4 ∧
    netOut (w4Flow s1 s2 s3 s4 r1 r2 r3 r4) 2 = s2 + r2 - r1 ∧
    netOut (w4Flow s1 s2 s3 s4 r1 r2 r3 r4) 3 = s3 + r3 - r2 ∧
    netOut (w4Flow s1 s2 s3 s4 r1 r2 r3 r4) 4 = s4 + r4 - r3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold netOut; rw [Fin.sum_univ_five]; simp only [w4Flow, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring)

private lemma z3Conn_W4 : Z3Conn W4 := by
  intro b hb
  obtain ⟨r₁, r₂, r₃, r₄, h1, h2, h3, h4⟩ := w4_rim_exists (b 1) (b 2) (b 3) (b 4)
  let rv : Bool → ℤ := fun c => if c then 1 else -1
  have hrv_z : ∀ c : Bool, ((rv c : ℤ) : ZMod 3) = if c then (1 : ZMod 3) else 2 := by
    intro c; cases c <;> decide
  let r1 := rv r₁; let r2 := rv r₂; let r3 := rv r₃; let r4 := rv r₄
  let z3_to_pm1 : ZMod 3 → ℤ := fun z => if z = 1 then 1 else -1
  have hz3_ok : ∀ z : ZMod 3, z ≠ 0 →
      (z3_to_pm1 z = 1 ∨ z3_to_pm1 z = -1) ∧ ((z3_to_pm1 z : ℤ) : ZMod 3) = z := by
    intro z hz
    have hcases : z = 0 ∨ z = 1 ∨ z = 2 := by
      have : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      exact this z
    rcases hcases with rfl | rfl | rfl
    · exact absurd rfl hz
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr rfl, by decide⟩
  have hs1_ne : b 1 - (((r1 - r4 : ℤ) : ZMod 3)) ≠ 0 := by
    rw [Int.cast_sub, hrv_z, hrv_z]; exact sub_ne_zero.mpr (Ne.symm h1)
  have hs2_ne : b 2 - (((r2 - r1 : ℤ) : ZMod 3)) ≠ 0 := by
    rw [Int.cast_sub, hrv_z, hrv_z]; exact sub_ne_zero.mpr (Ne.symm h2)
  have hs3_ne : b 3 - (((r3 - r2 : ℤ) : ZMod 3)) ≠ 0 := by
    rw [Int.cast_sub, hrv_z, hrv_z]; exact sub_ne_zero.mpr (Ne.symm h3)
  have hs4_ne : b 4 - (((r4 - r3 : ℤ) : ZMod 3)) ≠ 0 := by
    rw [Int.cast_sub, hrv_z, hrv_z]; exact sub_ne_zero.mpr (Ne.symm h4)
  let s1 := z3_to_pm1 (b 1 - ((r1 - r4 : ℤ) : ZMod 3))
  let s2 := z3_to_pm1 (b 2 - ((r2 - r1 : ℤ) : ZMod 3))
  let s3 := z3_to_pm1 (b 3 - ((r3 - r2 : ℤ) : ZMod 3))
  let s4 := z3_to_pm1 (b 4 - ((r4 - r3 : ℤ) : ZMod 3))
  have hs1 := hz3_ok _ hs1_ne; have hs2 := hz3_ok _ hs2_ne
  have hs3 := hz3_ok _ hs3_ne; have hs4 := hz3_ok _ hs4_ne
  have hr_pm : ∀ c : Bool, rv c = 1 ∨ rv c = -1 := fun c => by cases c <;> simp [rv]
  have hr1 := hr_pm r₁; have hr2 := hr_pm r₂; have hr3 := hr_pm r₃; have hr4 := hr_pm r₄
  have hnet := w4Flow_netOut s1 s2 s3 s4 r1 r2 r3 r4
  refine ⟨w4Flow s1 s2 s3 s4 r1 r2 r3 r4,
    w4Flow_ori s1 s2 s3 s4 r1 r2 r3 r4 hs1.1 hs2.1 hs3.1 hs4.1 hr1 hr2 hr3 hr4, fun v => ?_⟩
  fin_cases v
  · change ((netOut _ 0 : ℤ) : ZMod 3) = b 0
    rw [hnet.1, Int.cast_neg, Int.cast_add, Int.cast_add, Int.cast_add,
        hs1.2, hs2.2, hs3.2, hs4.2]
    rw [Fin.sum_univ_five] at hb
    have : b 0 = -(b 1 + b 2 + b 3 + b 4) := by
      have h' : b 0 + (b 1 + b 2 + b 3 + b 4) = 0 := by linear_combination hb
      exact eq_neg_of_add_eq_zero_left h'
    rw [this]; push_cast; ring
  · change ((netOut _ 1 : ℤ) : ZMod 3) = b 1
    rw [hnet.2.1, show s1 + r1 - r4 = s1 + (r1 - r4) by ring, Int.cast_add, hs1.2]; ring
  · change ((netOut _ 2 : ℤ) : ZMod 3) = b 2
    rw [hnet.2.2.1, show s2 + r2 - r1 = s2 + (r2 - r1) by ring, Int.cast_add, hs2.2]; ring
  · change ((netOut _ 3 : ℤ) : ZMod 3) = b 3
    rw [hnet.2.2.2.1, show s3 + r3 - r2 = s3 + (r3 - r2) by ring, Int.cast_add, hs3.2]; ring
  · change ((netOut _ 4 : ℤ) : ZMod 3) = b 4
    rw [hnet.2.2.2.2, show s4 + r4 - r3 = s4 + (r4 - r3) by ring, Int.cast_add, hs4.2]; ring

/- Contracting a ZMod 3-connected induced subgraph S ⊆ Fin n -/

private lemma z3Conn_of_contract {n k : ℕ} (G : WG n) (hk : 1 ≤ k)
    (eS : Fin k ↪ Fin n)
    (hSconn : Z3Conn { w := fun i j => G.w (eS i) (eS j),
                       symm := fun _ _ => G.symm _ _,
                       diag := fun _ => G.diag _ })
    (m : ℕ) (hm : m = n - k + 1)
    (hrest : ∀ G' : WG m,
        (∀ T : Finset (Fin m), T.Nonempty → T ≠ univ →
          ∃ U : Finset (Fin n), U.Nonempty ∧ U ≠ univ ∧ cut G' T = cut G U) →
        (∃ i₀ : Fin m, ∀ j : Fin m, j ≠ i₀ → ∃ y : Fin n, deg G' j = deg G y) →
        Z3Conn G') :
    Z3Conn G := by
  classical
  let S : Finset (Fin n) := univ.map eS
  have hScard : S.card = k := by simp [S]
  have hk_le : k ≤ n := by
    calc k = S.card := hScard.symm
      _ ≤ (univ : Finset (Fin n)).card := card_le_univ S
      _ = n := by simp
  have hScompl_card : Sᶜ.card = n - k := by
    rw [card_compl, Fintype.card_fin, hScard]
  have hm_pos : 0 < m := by omega
  let embC : Fin (n - k) ↪o Fin n := Sᶜ.orderEmbOfFin hScompl_card
  -- Define quotient map q : Fin n → Fin m (S ↦ 0, Sᶜ ↦ 1..m-1)
  let q : Fin n → Fin m := fun x =>
    if hx : x ∈ S then ⟨0, hm_pos⟩
    else
      let idx := (Sᶜ.orderIsoOfFin hScompl_card).symm ⟨x, mem_compl.mpr hx⟩
      ⟨idx.val + 1, by omega⟩
  have hq_S : ∀ x ∈ S, q x = ⟨0, hm_pos⟩ := fun x hx => by simp [q, hx]
  have hq_notS : ∀ x, x ∉ S → q x ≠ ⟨0, hm_pos⟩ := by
    intro x hx; simp [q, hx, Fin.ext_iff]
  have hq_surj : Function.Surjective q := by
    intro j
    by_cases hj : j.val = 0
    · refine ⟨eS ⟨0, hk⟩, ?_⟩
      have hmem : eS ⟨0, hk⟩ ∈ S := mem_map.mpr ⟨⟨0, hk⟩, mem_univ _, rfl⟩
      rw [hq_S _ hmem]; exact Fin.ext hj.symm
    · let idx : Fin (n - k) := ⟨j.val - 1, by omega⟩
      let x := (Sᶜ.orderIsoOfFin hScompl_card idx).val
      have hxC : x ∈ Sᶜ := (Sᶜ.orderIsoOfFin hScompl_card idx).property
      have hxnot : x ∉ S := mem_compl.mp hxC
      refine ⟨x, ?_⟩
      simp only [q, hxnot, ↓reduceDIte]
      have hsym : ((Sᶜ.orderIsoOfFin hScompl_card).symm ⟨x, hxC⟩).val = idx.val :=
        congrArg Fin.val ((Sᶜ.orderIsoOfFin hScompl_card).symm_apply_apply idx)
      exact Fin.ext (by dsimp only [idx] at hsym ⊢; omega)
  have hq_inj_off : ∀ x y, x ∉ S → y ∉ S → q x = q y → x = y := by
    intro x y hx hy heq
    simp only [q, hx, hy, ↓reduceDIte, Fin.mk.injEq] at heq
    have hidx : (Sᶜ.orderIsoOfFin hScompl_card).symm ⟨x, mem_compl.mpr hx⟩ =
        (Sᶜ.orderIsoOfFin hScompl_card).symm ⟨y, mem_compl.mpr hy⟩ :=
      Fin.ext (by omega)
    have hsub := (Sᶜ.orderIsoOfFin hScompl_card).symm.injective hidx
    exact congrArg Subtype.val hsub
  let fib : Fin m → Finset (Fin n) := fun i => univ.filter (fun x => q x = i)
  have hfib0 : fib ⟨0, hm_pos⟩ = S := by
    ext x; simp only [fib, mem_filter, mem_univ, true_and]
    constructor
    · intro h; by_contra hx; exact hq_notS x hx h
    · exact hq_S x
  have hfib_sing : ∀ j : Fin m, j ≠ ⟨0, hm_pos⟩ → ∃ y, y ∉ S ∧ fib j = {y} := by
    intro j hj
    obtain ⟨y, hy⟩ := hq_surj j
    have hyS : y ∉ S := fun h => hj (hy.symm.trans (hq_S y h))
    refine ⟨y, hyS, ?_⟩
    ext x; simp only [fib, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hx
      have hxS : x ∉ S := fun h => hj (hx.symm.trans (hq_S x h))
      exact hq_inj_off x y hxS hyS (hx.trans hy.symm)
    · rintro rfl; exact hy
  let G' : WG m := {
    w := fun i j => if i = j then 0 else ∑ x ∈ fib i, ∑ y ∈ fib j, G.w x y
    symm := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, Ne.symm hij, ↓reduceIte]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => G.symm x y
    diag := fun i => by simp
  }
  have hG'_conn : Z3Conn G' := by
    apply hrest G'
    · intro T hTne hTuniv
      let U := univ.filter (fun x => q x ∈ T)
      have hUne : U.Nonempty := by
        obtain ⟨j, hj⟩ := hTne; obtain ⟨x, rfl⟩ := hq_surj j
        exact ⟨x, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
      have hUuniv : U ≠ univ := by
        intro hu
        apply hTuniv
        ext j; simp only [mem_univ, iff_true]
        obtain ⟨x, rfl⟩ := hq_surj j
        have hxU : x ∈ U := hu ▸ mem_univ x
        exact (mem_filter.mp hxU).2
      refine ⟨U, hUne, hUuniv, ?_⟩
      unfold cut cross
      have hsum_G' : ∑ i ∈ T, ∑ j ∈ Tᶜ, G'.w i j =
          ∑ i ∈ T, ∑ j ∈ Tᶜ, ∑ x ∈ fib i, ∑ y ∈ fib j, G.w x y := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        have hij : i ≠ j := fun h => (mem_compl.mp hj) (h ▸ hi)
        simp [G', hij]
      rw [hsum_G']
      have hU_bi : U = T.biUnion fib := by
        ext x; simp [U, fib]
      have hUc_bi : Uᶜ = Tᶜ.biUnion fib := by
        ext x; simp [U, fib]
      have hdisj : ∀ A : Finset (Fin m), (A : Set (Fin m)).PairwiseDisjoint fib := by
        intro A i _ j _ hij
        simp only [Function.onFun]
        rw [Finset.disjoint_left]; intro x hxi hxj
        exact hij ((mem_filter.mp hxi).2.symm.trans (mem_filter.mp hxj).2)
      rw [hUc_bi, hU_bi, Finset.sum_biUnion (hdisj T)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_biUnion (hdisj Tᶜ)]
    · refine ⟨⟨0, hm_pos⟩, fun j hj => ?_⟩
      obtain ⟨y, hyS, hfy⟩ := hfib_sing j hj
      refine ⟨y, ?_⟩
      rw [← cut_singleton, ← cut_singleton]
      unfold cut cross
      rw [Finset.sum_singleton, Finset.sum_singleton]
      have hsum_G' : ∑ i ∈ ({j} : Finset (Fin m))ᶜ, G'.w j i =
          ∑ i ∈ ({j} : Finset (Fin m))ᶜ, ∑ x ∈ fib j, ∑ z ∈ fib i, G.w x z := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hji : j ≠ i := fun h => (mem_compl.mp hi) (by simp [h])
        simp [G', hji]
      rw [hsum_G']
      have hdisj : (({j}ᶜ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint fib := by
        intro a _ b' _ hab
        simp only [Function.onFun]
        rw [Finset.disjoint_left]; intro x h1 h2
        exact hab ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hbi : ({j} : Finset (Fin m))ᶜ.biUnion fib = ({y} : Finset (Fin n))ᶜ := by
        ext z; simp only [mem_biUnion, mem_compl, mem_singleton, fib, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨i, hij, rfl⟩ hzy; subst hzy
          have hzf : z ∈ fib j := hfy ▸ mem_singleton_self z
          have : q z = j := (mem_filter.mp hzf).2
          exact hij this
        · intro hzy
          refine ⟨q z, ?_, rfl⟩
          intro hqz
          have : z ∈ fib j := mem_filter.mpr ⟨mem_univ _, hqz⟩
          rw [hfy] at this; exact hzy (mem_singleton.mp this)
      rw [← hbi, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hfy, Finset.sum_singleton]
  -- Now lift Z3Conn from G' and S to G
  intro b hb
  let b' : Fin m → ZMod 3 := fun i => ∑ x ∈ fib i, b x
  have hb' : ∑ i : Fin m, b' i = 0 := by
    have huniv : (univ : Finset (Fin n)) = (univ : Finset (Fin m)).biUnion fib := by
      ext x; simp [fib]
    have hdisj : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint fib := by
      intro i _ j _ hij; simp only [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
      exact hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    change ∑ i ∈ (univ : Finset (Fin m)), ∑ x ∈ fib i, b x = 0
    rw [← Finset.sum_biUnion hdisj, ← huniv]; exact hb
  obtain ⟨f', hori', hnet'⟩ := hG'_conn b' hb'
  -- For each y ∉ S, distribute f' 0 (q y) across x ∈ S
  have hdist : ∀ y : Fin n, y ∉ S →
      ∃ g : Fin n → ℤ,
        (∀ x ∈ S, |g x| ≤ (G.w x y : ℤ) ∧ (2 : ℤ) ∣ (G.w x y : ℤ) - g x) ∧
        ∑ x ∈ S, g x = f' ⟨0, hm_pos⟩ (q y) := by
    intro y hy
    have hqne : q y ≠ ⟨0, hm_pos⟩ := hq_notS y hy
    obtain ⟨y', _, hfy⟩ := hfib_sing (q y) hqne
    have hyy' : y = y' := by
      have : y ∈ fib (q y) := mem_filter.mpr ⟨mem_univ _, rfl⟩
      simpa [hfy] using this
    subst hyy'
    have hw_eq : G'.w ⟨0, hm_pos⟩ (q y) = ∑ x ∈ S, G.w x y := by
      simp [G', Ne.symm hqne, hfib0, hfy]
    have hle := hori'.2.1 ⟨0, hm_pos⟩ (q y)
    have hpar := hori'.2.2 ⟨0, hm_pos⟩ (q y)
    rw [hw_eq] at hle hpar
    exact split_ori_sum S (fun x => G.w x y) (f' ⟨0, hm_pos⟩ (q y)) hle hpar
  let gOut : Fin n → Fin n → ℤ := fun x y =>
    if hy : y ∉ S then Classical.choose (hdist y hy) x else 0
  have hgOut_ok : ∀ y, ∀ hy : y ∉ S, ∀ x ∈ S,
      |gOut x y| ≤ (G.w x y : ℤ) ∧ (2 : ℤ) ∣ (G.w x y : ℤ) - gOut x y := by
    intro y hy x hx; simp only [gOut, hy]
    exact (Classical.choose_spec (hdist y hy)).1 x hx
  have hgOut_sum : ∀ y, ∀ hy : y ∉ S, ∑ x ∈ S, gOut x y = f' ⟨0, hm_pos⟩ (q y) := by
    intro y hy; simp only [gOut, hy]
    exact (Classical.choose_spec (hdist y hy)).2
  -- Residual boundary on S (indexed by Fin k via eS)
  let bS : Fin k → ZMod 3 := fun i =>
    b (eS i) - ∑ y ∈ Sᶜ, ((gOut (eS i) y : ℤ) : ZMod 3)
  have hbS : ∑ i : Fin k, bS i = 0 := by
    simp only [bS, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin k, b (eS i) = b' ⟨0, hm_pos⟩ := by
      change ∑ i ∈ univ, b (eS i) = ∑ x ∈ fib ⟨0, hm_pos⟩, b x
      rw [hfib0, Finset.sum_map]
    have h2 : ∑ i : Fin k, ∑ y ∈ Sᶜ, ((gOut (eS i) y : ℤ) : ZMod 3) =
        ((netOut f' ⟨0, hm_pos⟩ : ℤ) : ZMod 3) := by
      rw [Finset.sum_comm]
      have hin : ∀ y ∈ Sᶜ, ∑ i : Fin k, ((gOut (eS i) y : ℤ) : ZMod 3) =
          ((f' ⟨0, hm_pos⟩ (q y) : ℤ) : ZMod 3) := by
        intro y hy
        have hyn : y ∉ S := mem_compl.mp hy
        have hmap : ∑ i : Fin k, ((gOut (eS i) y : ℤ) : ZMod 3) =
            ((∑ x ∈ S, gOut x y : ℤ) : ZMod 3) := by
          push_cast; rw [Finset.sum_map]
        rw [hmap, hgOut_sum y hyn]
      rw [Finset.sum_congr rfl hin]
      -- Sum over y ∈ Sᶜ of f' 0 (q y) equals netOut f' 0 (since f' 0 0 = 0 and q is bijection Sᶜ → univ.erase 0)
      have hbij : ∑ y ∈ Sᶜ, ((f' ⟨0, hm_pos⟩ (q y) : ℤ) : ZMod 3) =
          ∑ j ∈ (univ : Finset (Fin m)).erase ⟨0, hm_pos⟩, ((f' ⟨0, hm_pos⟩ j : ℤ) : ZMod 3) := by
        refine Finset.sum_bij (fun y _ => q y) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro y hy; exact mem_erase.mpr ⟨hq_notS y (mem_compl.mp hy), mem_univ _⟩
        · intro x hx y hy heq; exact hq_inj_off x y (mem_compl.mp hx) (mem_compl.mp hy) heq
        · intro j hj
          obtain ⟨y, hyS, hfy⟩ := hfib_sing j (mem_erase.mp hj).1
          have hyf : y ∈ fib j := hfy ▸ mem_singleton_self y
          have hyq : q y = j := (mem_filter.mp hyf).2
          exact ⟨y, mem_compl.mpr hyS, hyq⟩
      rw [hbij]
      have hf00 : f' ⟨0, hm_pos⟩ ⟨0, hm_pos⟩ = 0 := by
        have := hori'.1 ⟨0, hm_pos⟩ ⟨0, hm_pos⟩; omega
      unfold netOut
      rw [← Finset.sum_erase_add (a := ⟨0, hm_pos⟩) (h := mem_univ _), hf00, add_zero]
      push_cast; rfl
    rw [h1, h2, hnet' ⟨0, hm_pos⟩, sub_self]
  obtain ⟨fS, horiS, hnetS⟩ := hSconn bS hbS
  -- Assemble full f on Fin n
  let invS : ∀ x, x ∈ S → Fin k := fun x hx => Classical.choose (mem_map.mp hx)
  have hinvS : ∀ x (hx : x ∈ S), eS (invS x hx) = x := fun x hx =>
    (Classical.choose_spec (mem_map.mp hx)).2
  have hinvS_eS : ∀ i : Fin k, ∀ hx : eS i ∈ S, invS (eS i) hx = i := fun i hx =>
    eS.injective (hinvS (eS i) hx)
  let f : Fin n → Fin n → ℤ := fun x y =>
    if hx : x ∈ S then
      if hy : y ∈ S then fS (invS x hx) (invS y hy)
      else gOut x y
    else
      if hy : y ∈ S then -gOut y x
      else f' (q x) (q y)
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x y
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · simp only [f, hx, hy, ↓reduceDIte]; exact horiS.1 _ _
      · simp only [f, hx, hy, ↓reduceDIte]; ring
    · by_cases hy : y ∈ S
      · simp only [f, hx, hy, ↓reduceDIte]
      · simp only [f, hx, hy, ↓reduceDIte]; exact hori'.1 _ _
  · intro x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp only [f, hx, hy, ↓reduceDIte]
    · have := horiS.2.1 (invS x hx) (invS y hy); dsimp only at this; rwa [hinvS x hx, hinvS y hy] at this
    · exact (hgOut_ok y hy x hx).1
    · rw [abs_neg, G.symm x y]; exact (hgOut_ok x hx y hy).1
    · by_cases hxy : x = y
      · subst hxy
        have hf0 : f' (q x) (q x) = 0 := by have := hori'.1 (q x) (q x); omega
        simp [hf0]
      · have hqne : q x ≠ q y := fun h => hxy (hq_inj_off x y hx hy h)
        obtain ⟨x', _, hfx⟩ := hfib_sing (q x) (hq_notS x hx)
        obtain ⟨y', _, hfy⟩ := hfib_sing (q y) (hq_notS y hy)
        have hxx' : x = x' := by
          have hmem : x ∈ fib (q x) := mem_filter.mpr ⟨mem_univ x, rfl⟩
          rw [hfx] at hmem; exact mem_singleton.mp hmem
        have hyy' : y = y' := by
          have hmem : y ∈ fib (q y) := mem_filter.mpr ⟨mem_univ y, rfl⟩
          rw [hfy] at hmem; exact mem_singleton.mp hmem
        have hw' : G'.w (q x) (q y) = G.w x y := by
          simp only [G', hqne, ↓reduceIte, hfx, hfy, Finset.sum_singleton, ← hxx', ← hyy']
        have := hori'.2.1 (q x) (q y); rwa [hw'] at this
  · intro x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp only [f, hx, hy, ↓reduceDIte]
    · have := horiS.2.2 (invS x hx) (invS y hy); dsimp only at this; rwa [hinvS x hx, hinvS y hy] at this
    · exact (hgOut_ok y hy x hx).2
    · rw [G.symm x y]; obtain ⟨r, hr⟩ := (hgOut_ok x hx y hy).2
      exact ⟨(G.w y x : ℤ) - r, by omega⟩
    · by_cases hxy : x = y
      · subst hxy
        have hf0 : f' (q x) (q x) = 0 := by have := hori'.1 (q x) (q x); omega
        simp [hf0, G.diag]
      · have hqne : q x ≠ q y := fun h => hxy (hq_inj_off x y hx hy h)
        obtain ⟨x', _, hfx⟩ := hfib_sing (q x) (hq_notS x hx)
        obtain ⟨y', _, hfy⟩ := hfib_sing (q y) (hq_notS y hy)
        have hxx' : x = x' := by
          have hmem : x ∈ fib (q x) := mem_filter.mpr ⟨mem_univ x, rfl⟩
          rw [hfx] at hmem; exact mem_singleton.mp hmem
        have hyy' : y = y' := by
          have hmem : y ∈ fib (q y) := mem_filter.mpr ⟨mem_univ y, rfl⟩
          rw [hfy] at hmem; exact mem_singleton.mp hmem
        have hw' : G'.w (q x) (q y) = G.w x y := by
          simp only [G', hqne, ↓reduceIte, hfx, hfy, Finset.sum_singleton, ← hxx', ← hyy']
        have := hori'.2.2 (q x) (q y); rwa [hw'] at this
  · intro x
    unfold netOut
    have hunion : (univ : Finset (Fin n)) = S ∪ Sᶜ := (union_compl S).symm
    rw [hunion, Finset.sum_union disjoint_compl_right]
    by_cases hx : x ∈ S
    · let i := invS x hx
      have hxi : eS i = x := hinvS x hx
      have h1 : ∑ y ∈ S, f x y = netOut fS i := by
        rw [show S = univ.map eS from rfl, Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : eS j ∈ S := mem_map.mpr ⟨j, mem_univ _, rfl⟩
        simp only [f, hx, hj, ↓reduceDIte, hinvS_eS j hj]; rfl
      have h2 : ∑ y ∈ Sᶜ, f x y = ∑ y ∈ Sᶜ, gOut x y :=
        Finset.sum_congr rfl fun y hy => by simp [f, hx, mem_compl.mp hy]
      rw [h1, h2, Int.cast_add, hnetS i]
      simp only [bS, hxi, Int.cast_sum]; ring
    · have h1 : ∑ y ∈ S, f x y = f' (q x) ⟨0, hm_pos⟩ := by
        have hcon : ∑ y ∈ S, f x y = -(∑ y ∈ S, gOut y x) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun y hy => by simp [f, hx, hy]
        rw [hcon, hgOut_sum x hx, hori'.1 (q x) ⟨0, hm_pos⟩]
      have h2 : ∑ y ∈ Sᶜ, f x y = ∑ j ∈ (univ : Finset (Fin m)).erase ⟨0, hm_pos⟩, f' (q x) j := by
        have hcon : ∑ y ∈ Sᶜ, f x y = ∑ y ∈ Sᶜ, f' (q x) (q y) :=
          Finset.sum_congr rfl fun y hy => by simp [f, hx, mem_compl.mp hy]
        rw [hcon]
        refine Finset.sum_bij (fun y _ => q y) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro y hy; exact mem_erase.mpr ⟨hq_notS y (mem_compl.mp hy), mem_univ _⟩
        · intro a ha b' hb' heq; exact hq_inj_off a b' (mem_compl.mp ha) (mem_compl.mp hb') heq
        · intro j hj
          obtain ⟨y, hyS, hfy⟩ := hfib_sing j (mem_erase.mp hj).1
          have hyf : y ∈ fib j := hfy ▸ mem_singleton_self y
          exact ⟨y, mem_compl.mpr hyS, (mem_filter.mp hyf).2⟩
      rw [h1, h2]
      have htot : f' (q x) ⟨0, hm_pos⟩ + ∑ j ∈ (univ : Finset (Fin m)).erase ⟨0, hm_pos⟩, f' (q x) j =
          netOut f' (q x) := by
        unfold netOut; rw [add_comm, Finset.sum_erase_add _ _ (mem_univ _)]
      rw [htot, hnet' (q x)]
      obtain ⟨x', _, hfx⟩ := hfib_sing (q x) (hq_notS x hx)
      have hxx' : x = x' := by
        have hmem : x ∈ fib (q x) := mem_filter.mpr ⟨mem_univ x, rfl⟩
        rw [hfx] at hmem; exact mem_singleton.mp hmem
      simp [b', hfx, ← hxx']

/- Helper: contract a W4 (5 distinct vertices) inside WG n to WG (n - 4) -/

private lemma z3Conn_of_W4_sub {n : ℕ} (G : WG n) (v₀ v₁ v₂ v₃ v₄ : Fin n)
    (hnd : [v₀, v₁, v₂, v₃, v₄].Nodup)
    (hs1 : 1 ≤ G.w v₀ v₁) (hs2 : 1 ≤ G.w v₀ v₂) (hs3 : 1 ≤ G.w v₀ v₃) (hs4 : 1 ≤ G.w v₀ v₄)
    (hr1 : 1 ≤ G.w v₁ v₂) (hr2 : 1 ≤ G.w v₂ v₃) (hr3 : 1 ≤ G.w v₃ v₄) (hr4 : 1 ≤ G.w v₄ v₁)
    (m : ℕ) (hm : m = n - 5 + 1)
    (hrest : ∀ G' : WG m,
        (∀ T : Finset (Fin m), T.Nonempty → T ≠ univ →
          ∃ U : Finset (Fin n), U.Nonempty ∧ U ≠ univ ∧ cut G' T = cut G U) →
        (∃ i₀ : Fin m, ∀ j : Fin m, j ≠ i₀ → ∃ y : Fin n, deg G' j = deg G y) →
        Z3Conn G') :
    Z3Conn G := by
  let vec : Fin 5 → Fin n := ![v₀, v₁, v₂, v₃, v₄]
  have hinj : Function.Injective vec := by
    intro i j hij
    have h01 : v₀ ≠ v₁ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.1
    have h02 : v₀ ≠ v₂ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.1
    have h03 : v₀ ≠ v₃ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.2.1
    have h04 : v₀ ≠ v₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.2.2.1
    have h12 : v₁ ≠ v₂ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.1
    have h13 : v₁ ≠ v₃ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.2.1
    have h14 : v₁ ≠ v₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.2.2.1
    have h23 : v₂ ≠ v₃ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.1.1
    have h24 : v₂ ≠ v₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.1.2.1
    have h34 : v₃ ≠ v₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.2.1.1
    fin_cases i <;> fin_cases j <;> simp [vec] at hij ⊢ <;>
      first | rfl | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03 |
        exact absurd hij h04 | exact absurd hij h12 | exact absurd hij h13 |
        exact absurd hij h14 | exact absurd hij h23 | exact absurd hij h24 |
        exact absurd hij h34 | exact absurd hij.symm h01 | exact absurd hij.symm h02 |
        exact absurd hij.symm h03 | exact absurd hij.symm h04 | exact absurd hij.symm h12 |
        exact absurd hij.symm h13 | exact absurd hij.symm h14 | exact absurd hij.symm h23 |
        exact absurd hij.symm h24 | exact absurd hij.symm h34
  apply z3Conn_of_contract G (by decide : 1 ≤ 5) ⟨vec, hinj⟩ _ m hm hrest
  apply z3Conn_mono W4 _ _ z3Conn_W4
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [W4, vec, hs1, hs2, hs3, hs4, hr1, hr2, hr3, hr4,
      G.symm v₁ v₀, G.symm v₂ v₀, G.symm v₃ v₀, G.symm v₄ v₀,
      G.symm v₂ v₁, G.symm v₃ v₂, G.symm v₄ v₃, G.symm v₁ v₄]

/- Helper: contract a digon (2 distinct vertices with w u v >= 2) inside WG n to WG (n - 1) -/

private lemma z3Conn_of_digon_sub {n : ℕ} (G : WG n) (u v : Fin n) (huv : u ≠ v)
    (hw : 2 ≤ G.w u v) (m : ℕ) (hm : m = n - 2 + 1)
    (hrest : ∀ G' : WG m,
        (∀ T : Finset (Fin m), T.Nonempty → T ≠ univ →
          ∃ U : Finset (Fin n), U.Nonempty ∧ U ≠ univ ∧ cut G' T = cut G U) →
        (∃ i₀ : Fin m, ∀ j : Fin m, j ≠ i₀ → ∃ y : Fin n, deg G' j = deg G y) →
        Z3Conn G') :
    Z3Conn G := by
  let vec : Fin 2 → Fin n := ![u, v]
  have hinj : Function.Injective vec := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [vec] at hij ⊢
    · exact absurd hij huv
    · exact absurd hij.symm huv
  apply z3Conn_of_contract G (by decide : 1 ≤ 2) ⟨vec, hinj⟩ _ m hm hrest
  exact z3Conn_digon _ (by simpa [vec] using hw)

/- Helper: in any 4-vertex set where every vertex misses at most 1 of the other 3, there is a 4-cycle -/

private lemma nodup4 {α : Type} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : [a, b, c, d].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩

private lemma finset4_acbd {α : Type} [DecidableEq α] (a b c d : α) :
    ({a, c, b, d} : Finset α) = {a, b, c, d} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma finset4_acdb {α : Type} [DecidableEq α] (a b c d : α) :
    ({a, c, d, b} : Finset α) = {a, b, c, d} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma exists_C4_of_four_verts {n : ℕ} (G : WG n) (a b c d : Fin n)
    (hnd : [a, b, c, d].Nodup)
    (hdeg : ∀ x ∈ ({a, b, c, d} : Finset (Fin n)),
      (({a, b, c, d} : Finset (Fin n)).filter fun y => y ≠ x ∧ G.w x y = 0).card ≤ 1) :
    ∃ x₁ x₂ x₃ x₄ : Fin n, ({x₁, x₂, x₃, x₄} : Finset (Fin n)) = {a, b, c, d} ∧
      [x₁, x₂, x₃, x₄].Nodup ∧
      1 ≤ G.w x₁ x₂ ∧ 1 ≤ G.w x₂ x₃ ∧ 1 ≤ G.w x₃ x₄ ∧ 1 ≤ G.w x₄ x₁ := by
  classical
  have hab : a ≠ b := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.1
  have hac : a ≠ c := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.1
  have had : a ≠ d := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.2.1
  have hbc : b ≠ c := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.1
  have hbd : b ≠ d := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.2.1
  have hcd : c ≠ d := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.1.1
  have hatmost : ∀ x y z : Fin n, x ∈ ({a, b, c, d} : Finset (Fin n)) →
      y ∈ ({a, b, c, d} : Finset (Fin n)) → z ∈ ({a, b, c, d} : Finset (Fin n)) →
      y ≠ x → z ≠ x → y ≠ z → 1 ≤ G.w x y ∨ 1 ≤ G.w x z := by
    intro x y z hx hy hz hyx hzx hyz
    by_contra h
    push Not at h
    have h1 : G.w x y = 0 := by omega
    have h2 : G.w x z = 0 := by omega
    have hsub : {y, z} ⊆ ({a, b, c, d} : Finset (Fin n)).filter (fun u => u ≠ x ∧ G.w x u = 0) := by
      intro u hu; simp at hu
      rcases hu with rfl | rfl
      · exact mem_filter.mpr ⟨hy, hyx, h1⟩
      · exact mem_filter.mpr ⟨hz, hzx, h2⟩
    have hc2 := card_le_card hsub
    rw [card_pair hyz] at hc2
    have := hdeg x hx
    omega
  have ha : a ∈ ({a, b, c, d} : Finset (Fin n)) := by simp
  have hb : b ∈ ({a, b, c, d} : Finset (Fin n)) := by simp
  have hc : c ∈ ({a, b, c, d} : Finset (Fin n)) := by simp
  have hd : d ∈ ({a, b, c, d} : Finset (Fin n)) := by simp
  by_cases h_ac : G.w a c = 0
  · -- a misses c, so a is adj to b and d; c misses a (by symm), so c is adj to b and d!
    have h_ab : 1 ≤ G.w a b := (hatmost a b c ha hb hc hab.symm hac.symm hbc).resolve_right (by omega)
    have h_ad : 1 ≤ G.w a d := (hatmost a d c ha hd hc had.symm hac.symm hcd.symm).resolve_right (by omega)
    have h_ca : G.w c a = 0 := by rw [G.symm]; exact h_ac
    have h_cb : 1 ≤ G.w c b := (hatmost c b a hc hb ha hbc hac hab.symm).resolve_right (by omega)
    have h_cd : 1 ≤ G.w c d := (hatmost c d a hc hd ha hcd.symm hac had.symm).resolve_right (by omega)
    exact ⟨a, b, c, d, rfl, hnd, h_ab, by rw [G.symm]; exact h_cb, h_cd, by rw [G.symm]; exact h_ad⟩
  · by_cases h_bd : G.w b d = 0
    · have h_ba : 1 ≤ G.w b a := (hatmost b a d hb ha hd hab hbd.symm had).resolve_right (by omega)
      have h_bc : 1 ≤ G.w b c := (hatmost b c d hb hc hd hbc.symm hbd.symm hcd).resolve_right (by omega)
      have h_db : G.w d b = 0 := by rw [G.symm]; exact h_bd
      have h_da : 1 ≤ G.w d a := (hatmost d a b hd ha hb had hbd hab).resolve_right (by omega)
      have h_dc : 1 ≤ G.w d c := (hatmost d c b hd hc hb hcd hbd hbc.symm).resolve_right (by omega)
      exact ⟨a, b, c, d, rfl, hnd, by rw [G.symm]; exact h_ba, h_bc, by rw [G.symm]; exact h_dc, h_da⟩
    · -- Both a-c and b-d are edges! Now check a-b, a-d, c-b, c-d:
      -- Order (a, c, b, d) needs c-b and d-a; order (a, c, d, b) needs c-d and b-a!
      have h1 : 1 ≤ G.w a c := by omega
      have h2 : 1 ≤ G.w b d := by omega
      by_cases h_ab : G.w a b = 0
      · have h_ad : 1 ≤ G.w a d := (hatmost a d b ha hd hb had.symm hab.symm hbd.symm).resolve_right (by omega)
        have h_ba : G.w b a = 0 := by rw [G.symm]; exact h_ab
        have h_bc : 1 ≤ G.w b c := (hatmost b c a hb hc ha hbc.symm hab hac.symm).resolve_right (by omega)
        exact ⟨a, c, b, d, finset4_acbd a b c d, nodup4 hac hab had hbc.symm hcd hbd,
          h1, by rw [G.symm]; exact h_bc, h2, by rw [G.symm]; exact h_ad⟩
      · by_cases h_cd : G.w c d = 0
        · have h_cb : 1 ≤ G.w c b := (hatmost c b d hc hb hd hbc hcd.symm hbd).resolve_right (by omega)
          have h_dc : G.w d c = 0 := by rw [G.symm]; exact h_cd
          have h_da : 1 ≤ G.w d a := (hatmost d a c hd ha hc had hcd hac).resolve_right (by omega)
          exact ⟨a, c, b, d, finset4_acbd a b c d, nodup4 hac hab had hbc.symm hcd hbd,
            h1, h_cb, h2, h_da⟩
        · exact ⟨a, c, d, b, finset4_acdb a b c d, nodup4 hac had hab hcd hbc.symm hbd.symm,
            h1, by omega, by rw [G.symm]; exact h2, by rw [G.symm]; omega⟩

/- Every 4-edge-connected multigraph on n ≤ 6 vertices is Z3Conn! -/

private lemma z3Conn_of_le_six : ∀ n : ℕ, 1 ≤ n → n ≤ 6 → ∀ G : WG n, Is4EC G → Z3Conn G := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn1 hn6 G h4
    by_cases h1 : n = 1
    · subst h1; exact z3Conn_card_one G
    have hn2 : 2 ≤ n := by omega
    by_cases hpar : ∃ u v : Fin n, u ≠ v ∧ 2 ≤ G.w u v
    · obtain ⟨u, v, huv, hw⟩ := hpar
      apply z3Conn_of_digon_sub G u v huv hw (n - 1) (by omega)
      intro G' hcut' _
      apply ih (n - 1) (by omega) (by omega) (by omega) G'
      intro T hTne hTu
      obtain ⟨U, hUne, hUu, hEq⟩ := hcut' T hTne hTu
      rw [hEq]; exact h4 U hUne hUu
    · push Not at hpar
      -- G is simple (w u v ≤ 1 for all u, v) with deg ≥ 4!
      have hsimple : ∀ u v : Fin n, G.w u v ≤ 1 := by
        intro u v
        by_cases huv : u = v
        · subst huv; rw [G.diag]; omega
        · have := hpar u v huv; omega
      have hdeg_le : ∀ u : Fin n, deg G u ≤ n - 1 := by
        intro u
        unfold deg
        rw [← Finset.sum_erase_add _ _ (mem_univ u), G.diag u, add_zero]
        calc ∑ v ∈ univ.erase u, G.w u v
            ≤ ∑ _v ∈ univ.erase u, 1 := Finset.sum_le_sum fun v _ => hsimple u v
          _ = n - 1 := by simp
      have hn5 : 5 ≤ n := by
        have := deg_ge_four_of_is4EC G h4 hn2 ⟨0, by omega⟩
        have := hdeg_le ⟨0, by omega⟩
        omega
      -- Pick v₀ = 0; its neighborhood N has size ≥ 4; pick 4 distinct neighbors a,b,c,d!
      let v₀ : Fin n := ⟨0, by omega⟩
      let N := univ.filter (fun u : Fin n => 1 ≤ G.w v₀ u)
      have hNcard : 4 ≤ N.card := by
        have h40 := deg_ge_four_of_is4EC G h4 hn2 v₀
        have hle : deg G v₀ ≤ N.card := by
          unfold deg
          calc ∑ u : Fin n, G.w v₀ u
              = ∑ u ∈ N, G.w v₀ u := by
                symm; refine Finset.sum_subset (subset_univ _) fun u _ hnu => ?_
                simp only [N, mem_filter, mem_univ, true_and, not_le] at hnu; omega
            _ ≤ ∑ _u ∈ N, 1 := Finset.sum_le_sum fun u _ => hsimple v₀ u
            _ = N.card := by simp
        omega
      -- Every vertex in G has at most n - 5 ≤ 1 non-neighbors (other than itself)!
      have hmiss : ∀ x : Fin n, (univ.filter fun y => y ≠ x ∧ G.w x y = 0).card ≤ 1 := by
        intro x
        have hdx := deg_ge_four_of_is4EC G h4 hn2 x
        let nbrs := univ.filter (fun y : Fin n => 1 ≤ G.w x y)
        have hnc : 4 ≤ nbrs.card := by
          have hle : deg G x ≤ nbrs.card := by
            unfold deg
            calc ∑ y : Fin n, G.w x y
                = ∑ y ∈ nbrs, G.w x y := by
                  symm; refine Finset.sum_subset (subset_univ _) fun y _ hny => ?_
                  simp only [nbrs, mem_filter, mem_univ, true_and, not_le] at hny; omega
              _ ≤ ∑ _y ∈ nbrs, 1 := Finset.sum_le_sum fun y _ => hsimple x y
              _ = nbrs.card := by simp
          omega
        have hdisj : Disjoint (univ.filter fun y => y ≠ x ∧ G.w x y = 0) (insert x nbrs) := by
          rw [Finset.disjoint_left]; intro y hy1 hy2
          obtain ⟨hyx, hw0⟩ := (mem_filter.mp hy1).2
          rcases mem_insert.mp hy2 with rfl | hyn
          · exact hyx rfl
          · have := (mem_filter.mp hyn).2; omega
        have hxnot : x ∉ nbrs := by simp [nbrs, G.diag]
        have hcard_u : ((univ.filter fun y => y ≠ x ∧ G.w x y = 0) ∪ insert x nbrs).card ≤ n := by
          calc _ ≤ (univ : Finset (Fin n)).card := card_le_univ _
            _ = n := by simp
        rw [card_union_of_disjoint hdisj, card_insert_of_notMem hxnot] at hcard_u
        omega
      -- Extract 4 distinct elements a, b, c, d from N
      obtain ⟨T4, hT4sub, hT4card⟩ := Finset.exists_subset_card_eq hNcard
      have hT4list : T4.toList.length = 4 := by rw [Finset.length_toList, hT4card]
      obtain ⟨a, b, c, d, hlist⟩ : ∃ a b c d, T4.toList = [a, b, c, d] := by
        cases hL : T4.toList with
        | nil => simp [hL] at hT4list
        | cons a l1 =>
          cases l1 with
          | nil => simp [hL] at hT4list
          | cons b l2 =>
            cases l2 with
            | nil => simp [hL] at hT4list
            | cons c l3 =>
              cases l3 with
              | nil => simp [hL] at hT4list
              | cons d l4 =>
                cases l4 with
                | nil => exact ⟨a, b, c, d, rfl⟩
                | cons e l5 => simp [hL] at hT4list
      have hnd4 : [a, b, c, d].Nodup := by rw [← hlist]; exact T4.nodup_toList
      have hT4eq : ({a, b, c, d} : Finset (Fin n)) = T4 := by
        ext x; rw [← Finset.mem_toList (s := T4), hlist]; simp
      have hdeg4 : ∀ x ∈ ({a, b, c, d} : Finset (Fin n)),
          (({a, b, c, d} : Finset (Fin n)).filter fun y => y ≠ x ∧ G.w x y = 0).card ≤ 1 := by
        intro x _
        exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hmiss x)
      obtain ⟨x₁, x₂, x₃, x₄, hxeq, hxnd, h12, h23, h34, h41⟩ :=
        exists_C4_of_four_verts G a b c d hnd4 hdeg4
      have hx_in_N : ∀ x ∈ ({x₁, x₂, x₃, x₄} : Finset (Fin n)), 1 ≤ G.w v₀ x := by
        intro x hx; rw [hxeq, hT4eq] at hx; exact (mem_filter.mp (hT4sub hx)).2
      have hv0_not : v₀ ∉ ({x₁, x₂, x₃, x₄} : Finset (Fin n)) := by
        intro hv; have := hx_in_N v₀ hv; rw [G.diag] at this; omega
      have hnd5 : [v₀, x₁, x₂, x₃, x₄].Nodup := by
        rw [List.nodup_cons]
        exact ⟨fun hm => hv0_not (by simpa using hm), hxnd⟩
      apply z3Conn_of_W4_sub G v₀ x₁ x₂ x₃ x₄ hnd5
        (hx_in_N x₁ (by simp)) (hx_in_N x₂ (by simp)) (hx_in_N x₃ (by simp)) (hx_in_N x₄ (by simp))
        h12 h23 h34 h41 (n - 4) (by omega)
      intro G' hcut' _
      apply ih (n - 4) (by omega) (by omega) (by omega) G'
      intro T hTne hTu
      obtain ⟨U, hUne, hUu, hEq⟩ := hcut' T hTne hTu
      rw [hEq]; exact h4 U hUne hUu

/- 7-vertex 4-edge-connected multigraph with at least 6 vertices of degree ≥ 5 is Z3Conn! -/

private lemma z3Conn_seven_high_deg (G : WG 7) (h4 : Is4EC G)
    (h5 : (univ.filter fun v : Fin 7 => 5 ≤ deg G v).card ≥ 6) : Z3Conn G := by
  classical
  by_cases hpar : ∃ u v : Fin 7, u ≠ v ∧ 2 ≤ G.w u v
  · obtain ⟨u, v, huv, hw⟩ := hpar
    apply z3Conn_of_digon_sub G u v huv hw 6 (by decide)
    intro G' hcut' _
    apply z3Conn_of_le_six 6 (by decide) (by decide) G'
    intro T hTne hTu
    obtain ⟨U, hUne, hUu, hEq⟩ := hcut' T hTne hTu
    rw [hEq]; exact h4 U hUne hUu
  · push Not at hpar
    have hsimple : ∀ u v : Fin 7, G.w u v ≤ 1 := by
      intro u v; by_cases huv : u = v
      · subst huv; rw [G.diag]; omega
      · have := hpar u v huv; omega
    let High := univ.filter (fun v : Fin 7 => 5 ≤ deg G v)
    have hHcard : 6 ≤ High.card := h5
    have hHne : High.Nonempty := card_pos.mp (by omega)
    obtain ⟨v₀, hv₀H⟩ := hHne
    have hdv0 : 5 ≤ deg G v₀ := (mem_filter.mp hv₀H).2
    let N := univ.filter (fun u : Fin 7 => 1 ≤ G.w v₀ u)
    have hNcard : 5 ≤ N.card := by
      have hle : deg G v₀ ≤ N.card := by
        unfold deg
        calc ∑ u : Fin 7, G.w v₀ u
            = ∑ u ∈ N, G.w v₀ u := by
              symm; refine Finset.sum_subset (subset_univ _) fun u _ hnu => ?_
              simp only [N, mem_filter, mem_univ, true_and, not_le] at hnu; omega
          _ ≤ ∑ _u ∈ N, 1 := Finset.sum_le_sum fun u _ => hsimple v₀ u
          _ = N.card := by simp
      omega
    -- At least 4 vertices of N belong to High (since |High| ≥ 6 on Fin 7)!
    have hNH_card : 4 ≤ (N ∩ High).card := by
      have hu := card_union_add_card_inter N High
      have hle7 : (N ∪ High).card ≤ 7 := by
        calc (N ∪ High).card ≤ (univ : Finset (Fin 7)).card := card_le_univ _
          _ = 7 := by simp
      omega
    obtain ⟨T4, hT4sub, hT4card⟩ := Finset.exists_subset_card_eq hNH_card
    have hT4list : T4.toList.length = 4 := by rw [Finset.length_toList, hT4card]
    obtain ⟨a, b, c, d, hlist⟩ : ∃ a b c d, T4.toList = [a, b, c, d] := by
      cases hL : T4.toList with
      | nil => simp [hL] at hT4list
      | cons a l1 =>
        cases l1 with
        | nil => simp [hL] at hT4list
        | cons b l2 =>
          cases l2 with
          | nil => simp [hL] at hT4list
          | cons c l3 =>
            cases l3 with
            | nil => simp [hL] at hT4list
            | cons d l4 =>
              cases l4 with
              | nil => exact ⟨a, b, c, d, rfl⟩
              | cons e l5 => simp [hL] at hT4list
    have hnd4 : [a, b, c, d].Nodup := by rw [← hlist]; exact T4.nodup_toList
    have hT4eq : ({a, b, c, d} : Finset (Fin 7)) = T4 := by
      ext x; rw [← Finset.mem_toList (s := T4), hlist]; simp
    have hdeg4 : ∀ x ∈ ({a, b, c, d} : Finset (Fin 7)),
        (({a, b, c, d} : Finset (Fin 7)).filter fun y => y ≠ x ∧ G.w x y = 0).card ≤ 1 := by
      intro x hx
      rw [hT4eq] at hx
      have hxH : 5 ≤ deg G x := (mem_filter.mp (mem_inter.mp (hT4sub hx)).2).2
      let nbrs := univ.filter (fun y : Fin 7 => 1 ≤ G.w x y)
      have hnc : 5 ≤ nbrs.card := by
        have hle : deg G x ≤ nbrs.card := by
          unfold deg
          calc ∑ y : Fin 7, G.w x y
              = ∑ y ∈ nbrs, G.w x y := by
                symm; refine Finset.sum_subset (subset_univ _) fun y _ hny => ?_
                simp only [nbrs, mem_filter, mem_univ, true_and, not_le] at hny; omega
            _ ≤ ∑ _y ∈ nbrs, 1 := Finset.sum_le_sum fun y _ => hsimple x y
            _ = nbrs.card := by simp
        omega
      have hdisj : Disjoint (univ.filter fun y => y ≠ x ∧ G.w x y = 0) (insert x nbrs) := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        obtain ⟨hyx, hw0⟩ := (mem_filter.mp hy1).2
        rcases mem_insert.mp hy2 with rfl | hyn
        · exact hyx rfl
        · have := (mem_filter.mp hyn).2; omega
      have hxnot : x ∉ nbrs := by simp [nbrs, G.diag]
      have hcard_u : ((univ.filter fun y => y ≠ x ∧ G.w x y = 0) ∪ insert x nbrs).card ≤ 7 := by
        calc _ ≤ (univ : Finset (Fin 7)).card := card_le_univ _
          _ = 7 := by simp
      rw [card_union_of_disjoint hdisj, card_insert_of_notMem hxnot] at hcard_u
      exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (by omega)
    obtain ⟨x₁, x₂, x₃, x₄, hxeq, hxnd, h12, h23, h34, h41⟩ :=
      exists_C4_of_four_verts G a b c d hnd4 hdeg4
    have hx_in_N : ∀ x ∈ ({x₁, x₂, x₃, x₄} : Finset (Fin 7)), 1 ≤ G.w v₀ x := by
      intro x hx; rw [hxeq, hT4eq] at hx; exact (mem_filter.mp (mem_inter.mp (hT4sub hx)).1).2
    have hv0_not : v₀ ∉ ({x₁, x₂, x₃, x₄} : Finset (Fin 7)) := by
      intro hv; have := hx_in_N v₀ hv; rw [G.diag] at this; omega
    have hnd5 : [v₀, x₁, x₂, x₃, x₄].Nodup := by
      rw [List.nodup_cons]
      exact ⟨fun hm => hv0_not (by simpa using hm), hxnd⟩
    apply z3Conn_of_W4_sub G v₀ x₁ x₂ x₃ x₄ hnd5
      (hx_in_N x₁ (by simp)) (hx_in_N x₂ (by simp)) (hx_in_N x₃ (by simp)) (hx_in_N x₄ (by simp))
      h12 h23 h34 h41 3 (by decide)
    intro G' hcut' _
    apply z3Conn_of_le_six 3 (by decide) (by decide) G'
    intro T hTne hTu
    obtain ⟨U, hUne, hUu, hEq⟩ := hcut' T hTne hTu
    rw [hEq]; exact h4 U hUne hUu

/- Explicit `{-3, +3}`-orientation for `K₈ - (C₄ ∪ C₄)` -/

private def k8NonEdge (i j : Fin 8) : Bool :=
  i == j ||
  (i == 0 && j == 1) || (i == 1 && j == 0) ||
  (i == 1 && j == 2) || (i == 2 && j == 1) ||
  (i == 2 && j == 3) || (i == 3 && j == 2) ||
  (i == 3 && j == 0) || (i == 0 && j == 3) ||
  (i == 4 && j == 5) || (i == 5 && j == 4) ||
  (i == 5 && j == 6) || (i == 6 && j == 5) ||
  (i == 6 && j == 7) || (i == 7 && j == 6) ||
  (i == 7 && j == 4) || (i == 4 && j == 7)

private def k8Flow (i j : Fin 8) : ℤ :=
  if i == 0 && j == 2 then 1 else if i == 2 && j == 0 then -1
  else if i == 1 && j == 3 then 1 else if i == 3 && j == 1 then -1
  else if i == 4 && j == 6 then -1 else if i == 6 && j == 4 then 1
  else if i == 5 && j == 7 then -1 else if i == 7 && j == 5 then 1
  else if i.val < 4 && 4 ≤ j.val then
    if (i == 0 && j == 4) || (i == 1 && j == 5) then -1 else 1
  else if 4 ≤ i.val && j.val < 4 then
    if (j == 0 && i == 4) || (j == 1 && i == 5) then 1 else -1
  else 0

private lemma k8Flow_skew : ∀ i j : Fin 8, k8Flow i j = -k8Flow j i := by decide
private lemma k8Flow_sum : ∀ i : Fin 8, (∑ j : Fin 8, k8Flow i j) = if i.val < 4 then 3 else -3 := by decide
private lemma k8Flow_abs : ∀ i j : Fin 8, |k8Flow i j| = if k8NonEdge i j then 0 else 1 := by decide

private lemma ori_K8_minus_2C4 (G : WG 8) (hsimple : ∀ u v, G.w u v ≤ 1)
    (e : Equiv.Perm (Fin 8))
    (hnon1 : G.w (e 0) (e 1) = 0 ∧ G.w (e 1) (e 2) = 0 ∧ G.w (e 2) (e 3) = 0 ∧ G.w (e 3) (e 0) = 0)
    (hnon2 : G.w (e 4) (e 5) = 0 ∧ G.w (e 5) (e 6) = 0 ∧ G.w (e 6) (e 7) = 0 ∧ G.w (e 7) (e 4) = 0)
    (hreg : ∀ u : Fin 8, deg G u = 5) :
    ∃ f : Fin 8 → Fin 8 → ℤ, IsGoodOri G f := by
  have hsym : ∀ a b, G.w (e a) (e b) = 0 → G.w (e b) (e a) = 0 := fun a b h => by
    rw [G.symm]; exact h
  have hzero_of_ne : ∀ i j : Fin 8, k8NonEdge i j = true → G.w (e i) (e j) = 0 := by
    intro i j hne
    fin_cases i <;> fin_cases j <;> simp_all [k8NonEdge, G.diag, hnon1.1, hnon1.2.1, hnon1.2.2.1,
      hnon1.2.2.2, hnon2.1, hnon2.2.1, hnon2.2.2.1, hnon2.2.2.2,
      hsym 0 1 hnon1.1, hsym 1 2 hnon1.2.1, hsym 2 3 hnon1.2.2.1, hsym 3 0 hnon1.2.2.2,
      hsym 4 5 hnon2.1, hsym 5 6 hnon2.2.1, hsym 6 7 hnon2.2.2.1, hsym 7 4 hnon2.2.2.2]
  have hedge : ∀ i j : Fin 8, k8NonEdge i j = false → G.w (e i) (e j) = 1 := by
    intro i j hne
    have hsum : ∑ k : Fin 8, G.w (e i) (e k) = 5 := by
      have := hreg (e i); unfold deg at this
      rwa [← Equiv.sum_comp e (fun v => G.w (e i) v)] at this
    by_contra hne1
    have hwj0 : G.w (e i) (e j) = 0 := by have := hsimple (e i) (e j); omega
    let Z := univ.filter fun k : Fin 8 => G.w (e i) (e k) = 0
    have h3z : (univ.filter fun k : Fin 8 => k8NonEdge i k = true).card = 3 := by
      have hall : ∀ i' : Fin 8, (univ.filter fun k : Fin 8 => k8NonEdge i' k = true).card = 3 := by
        decide
      exact hall i
    have hsub3 : (univ.filter fun k : Fin 8 => k8NonEdge i k = true) ⊆ Z := by
      intro k hk; exact mem_filter.mpr ⟨mem_univ _, hzero_of_ne i k (mem_filter.mp hk).2⟩
    have hjnot : j ∉ univ.filter (fun k : Fin 8 => k8NonEdge i k = true) := by simp [hne]
    have hsub4 : insert j (univ.filter fun k : Fin 8 => k8NonEdge i k = true) ⊆ Z := by
      intro k hk; rcases mem_insert.mp hk with rfl | hk'
      · exact mem_filter.mpr ⟨mem_univ _, hwj0⟩
      · exact hsub3 hk'
    have h4z : 4 ≤ Z.card := by
      have := card_le_card hsub4
      rw [card_insert_of_notMem hjnot, h3z] at this; exact this
    have hsum_le : ∑ k : Fin 8, G.w (e i) (e k) ≤ 8 - Z.card := by
      calc ∑ k : Fin 8, G.w (e i) (e k)
          = ∑ k ∈ Zᶜ, G.w (e i) (e k) := by
            symm; refine Finset.sum_subset (subset_univ _) fun k _ hk => ?_
            have hkz : k ∈ Z := by simpa using hk
            exact (mem_filter.mp hkz).2
        _ ≤ ∑ _k ∈ Zᶜ, 1 := Finset.sum_le_sum fun k _ => hsimple (e i) (e k)
        _ = 8 - Z.card := by simp [card_compl]
    omega
  let f : Fin 8 → Fin 8 → ℤ := fun u v => k8Flow (e.symm u) (e.symm v)
  have hw_eq : ∀ u v : Fin 8, (G.w u v : ℤ) = |f u v| := by
    intro u v
    have hu : u = e (e.symm u) := (e.apply_symm_apply u).symm
    have hv : v = e (e.symm v) := (e.apply_symm_apply v).symm
    let i := e.symm u; let j := e.symm v
    change (G.w u v : ℤ) = |k8Flow i j|
    rw [k8Flow_abs i j]
    cases hne : k8NonEdge i j
    · rw [if_neg (by simp), hu, hv]
      exact_mod_cast hedge i j hne
    · rw [if_pos rfl, hu, hv]
      exact_mod_cast hzero_of_ne i j hne
  refine ⟨f, ⟨fun u v => k8Flow_skew _ _, fun u v => by rw [hw_eq u v], fun u v => ?_⟩, fun u => ?_⟩
  · rw [hw_eq u v]
    rcases abs_choice (f u v) with h | h <;> rw [h]
    · exact ⟨0, by ring⟩
    · exact ⟨-f u v, by ring⟩
  · have hnet : netOut f u = if (e.symm u).val < 4 then 3 else -3 := by
      unfold netOut
      change ∑ v : Fin 8, k8Flow (e.symm u) (e.symm v) = _
      rw [Equiv.sum_comp e.symm (fun j => k8Flow (e.symm u) j)]
      exact k8Flow_sum (e.symm u)
    rw [hreg u, hnet]
    refine ⟨fun hev => absurd hev (by decide), fun _ => ?_⟩
    split_ifs <;> simp

/- Base case: Every 5-regular 4-edge-connected WG 8 has an IsGoodOri! -/

private lemma z3Conn_implies_five_reg_goodOri {n : ℕ} (G : WG n) (hreg : ∀ u, deg G u = 5)
    (hconn : Z3Conn G) : ∃ f, IsGoodOri G f := by
  obtain ⟨f, hori, hnet⟩ := hconn (fun _ => 0) (by simp)
  refine ⟨f, hori, fun u => ?_⟩
  rw [hreg u]
  refine ⟨fun hev => absurd hev (by decide), fun _ => ?_⟩
  have hle : |netOut f u| ≤ 5 := by
    have := abs_sum_netOut_le_cut G f hori {u}
    rw [Finset.sum_singleton, cut_singleton, hreg u] at this
    exact this
  have hpar : (2 : ℤ) ∣ (5 : ℤ) - netOut f u := by
    have hsum : (deg G u : ℤ) - netOut f u = ∑ v : Fin n, ((G.w u v : ℤ) - f u v) := by
      unfold deg netOut; push_cast; rw [Finset.sum_sub_distrib]
    have h5 : (deg G u : ℤ) = 5 := by exact_mod_cast hreg u
    rw [← h5, hsum]
    exact Finset.dvd_sum fun v _ => hori.2.2 u v
  have hdiv3 : (3 : ℤ) ∣ netOut f u := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (hnet u)
  obtain ⟨a, ha⟩ := hpar
  obtain ⟨b, hb⟩ := hdiv3
  rw [abs_le] at hle
  omega

private def nbrC8 (G : WG 8) (u : Fin 8) : Finset (Fin 8) :=
  univ.filter (fun v => v ≠ u ∧ G.w u v = 0)

private lemma five_reg_eight_C3 (G : WG 8) (h4 : Is4EC G) (hreg : ∀ u : Fin 8, deg G u = 5)
    (hnbrC_card : ∀ u : Fin 8, (nbrC8 G u).card = 2)
    (v₀ v₁ v₂ : Fin 8) (hv0_ne1 : v₀ ≠ v₁) (hv1_ne2 : v₁ ≠ v₂) (hv2_ne0 : v₂ ≠ v₀)
    (hT3closed : ∀ x ∈ ({v₀, v₁, v₂} : Finset (Fin 8)), nbrC8 G x ⊆ {v₀, v₁, v₂}) :
    ∃ f : Fin 8 → Fin 8 → ℤ, IsGoodOri G f := by
  classical
  have hCsymm : ∀ u v : Fin 8, v ∈ nbrC8 G u ↔ u ∈ nbrC8 G v := by
    intro u v; simp only [nbrC8, mem_filter, mem_univ, true_and, ne_comm, G.symm u v]
  have hedge_of_notC : ∀ u v : Fin 8, u ≠ v → v ∉ nbrC8 G u → 1 ≤ G.w u v := by
    intro u v huv hnot
    simp only [nbrC8, mem_filter, mem_univ, true_and, not_and] at hnot
    have hne0 : G.w u v ≠ 0 := hnot huv.symm
    omega
  let T3 : Finset (Fin 8) := {v₀, v₁, v₂}
  have hT3card : T3.card = 3 := by
    rw [card_insert_of_notMem (by simp [hv0_ne1, hv2_ne0.symm]),
        card_insert_of_notMem (by simp [hv1_ne2]), card_singleton]
  have hT3c_card : T3ᶜ.card = 5 := by rw [card_compl, Fintype.card_fin, hT3card]
  obtain ⟨w₀, hw0⟩ := card_pos.mp (by omega : 0 < T3ᶜ.card)
  obtain ⟨w₁, w₄, hw14, hNw0⟩ := Finset.card_eq_two.mp (hnbrC_card w₀)
  have hw0_notT3 : w₀ ∉ T3 := mem_compl.mp hw0
  have hw_notT3 : ∀ y ∈ nbrC8 G w₀, y ∉ T3 := fun y hy hyT =>
    hw0_notT3 (hT3closed y hyT ((hCsymm w₀ y).mp hy))
  have hw1_notT3 : w₁ ∉ T3 := hw_notT3 w₁ (by rw [hNw0]; simp)
  have hw4_notT3 : w₄ ∉ T3 := hw_notT3 w₄ (by rw [hNw0]; simp)
  have hw01 : w₀ ≠ w₁ := (mem_filter.mp (by rw [hNw0]; simp : w₁ ∈ nbrC8 G w₀)).2.1.symm
  have hw04 : w₀ ≠ w₄ := (mem_filter.mp (by rw [hNw0]; simp : w₄ ∈ nbrC8 G w₀)).2.1.symm
  let Rem := T3ᶜ \ {w₀, w₁, w₄}
  have hRem_card : Rem.card = 2 := by
    have hsub : ({w₀, w₁, w₄} : Finset (Fin 8)) ⊆ T3ᶜ := by
      intro x hx; simp at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_compl.mpr hw0_notT3
      · exact mem_compl.mpr hw1_notT3
      · exact mem_compl.mpr hw4_notT3
    have hc3 : ({w₀, w₁, w₄} : Finset (Fin 8)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hw01, hw04]),
          card_insert_of_notMem (by simp [hw14]), card_singleton]
    rw [card_sdiff_of_subset hsub, hT3c_card, hc3]
  obtain ⟨w₂, w₃, hw23, hRemEq⟩ := Finset.card_eq_two.mp hRem_card
  have hw2_mem : w₂ ∈ Rem := by rw [hRemEq]; simp
  have hw3_mem : w₃ ∈ Rem := by rw [hRemEq]; simp
  have hw2_notT3 : w₂ ∉ T3 := mem_compl.mp (mem_sdiff.mp hw2_mem).1
  have hw3_notT3 : w₃ ∉ T3 := mem_compl.mp (mem_sdiff.mp hw3_mem).1
  have hw2_notN : w₂ ∉ nbrC8 G w₀ := by
    rw [hNw0]; intro h; exact (mem_sdiff.mp hw2_mem).2 (by simp at h ⊢; tauto)
  have hw3_notN : w₃ ∉ nbrC8 G w₀ := by
    rw [hNw0]; intro h; exact (mem_sdiff.mp hw3_mem).2 (by simp at h ⊢; tauto)
  have hw02 : w₀ ≠ w₂ := fun h => (mem_sdiff.mp hw2_mem).2 (by simp [h])
  have hw03 : w₀ ≠ w₃ := fun h => (mem_sdiff.mp hw3_mem).2 (by simp [h])
  have hnd5 : [w₀, v₀, w₂, v₁, w₃].Nodup := by
    have hv0T : v₀ ∈ T3 := by simp [T3]
    have hv1T : v₁ ∈ T3 := by simp [T3]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨fun h => hw0_notT3 (by rw [h]; exact hv0T), hw02,
      fun h => hw0_notT3 (by rw [h]; exact hv1T), hw03⟩,
      ⟨fun h => hw2_notT3 (by rw [← h]; exact hv0T), hv0_ne1,
      fun h => hw3_notT3 (by rw [← h]; exact hv0T)⟩,
      ⟨fun h => hw2_notT3 (by rw [h]; exact hv1T), hw23⟩,
      fun h => hw3_notT3 (by rw [← h]; exact hv1T)⟩
  have hcross_T3 : ∀ x ∈ T3, ∀ y ∉ T3, 1 ≤ G.w x y := fun x hx y hy =>
    hedge_of_notC x y (fun h => hy (by rw [← h]; exact hx)) (fun h => hy (hT3closed x hx h))
  apply z3Conn_implies_five_reg_goodOri G hreg
  apply z3Conn_of_W4_sub G w₀ v₀ w₂ v₁ w₃ hnd5
    (by rw [G.symm]; exact hcross_T3 v₀ (by simp [T3]) w₀ hw0_notT3)
    (hedge_of_notC w₀ w₂ hw02 hw2_notN)
    (by rw [G.symm]; exact hcross_T3 v₁ (by simp [T3]) w₀ hw0_notT3)
    (hedge_of_notC w₀ w₃ hw03 hw3_notN)
    (hcross_T3 v₀ (by simp [T3]) w₂ hw2_notT3)
    (by rw [G.symm]; exact hcross_T3 v₁ (by simp [T3]) w₂ hw2_notT3)
    (hcross_T3 v₁ (by simp [T3]) w₃ hw3_notT3)
    (by rw [G.symm]; exact hcross_T3 v₀ (by simp [T3]) w₃ hw3_notT3)
    4 (by decide)
  intro G' hcut' _
  apply z3Conn_of_le_six 4 (by decide) (by decide) G'
  intro T hTne hTu
  obtain ⟨U, hUne, hUu, hEq⟩ := hcut' T hTne hTu
  rw [hEq]; exact h4 U hUne hUu

private lemma five_reg_eight_2C4 (G : WG 8) (hsimple : ∀ u v, G.w u v ≤ 1)
    (hreg : ∀ u : Fin 8, deg G u = 5)
    (hnbrC_card : ∀ u : Fin 8, (nbrC8 G u).card = 2)
    (v₀ v₁ v₂ v₃ : Fin 8)
    (hv0_ne1 : v₀ ≠ v₁) (hv1_ne2 : v₁ ≠ v₂) (hv2_ne0 : v₂ ≠ v₀)
    (hv30 : v₃ ≠ v₀) (hv3_ne1 : v₃ ≠ v₁) (hv2_ne3 : v₂ ≠ v₃)
    (hv1_0 : v₁ ∈ nbrC8 G v₀) (hv2_1 : v₂ ∈ nbrC8 G v₁)
    (hv3_2 : v₃ ∈ nbrC8 G v₂) (hv0_3 : v₀ ∈ nbrC8 G v₃)
    (hQclosed : ∀ x ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin 8)), nbrC8 G x ⊆ {v₀, v₁, v₂, v₃}) :
    ∃ f : Fin 8 → Fin 8 → ℤ, IsGoodOri G f := by
  classical
  have hCsymm : ∀ u v : Fin 8, v ∈ nbrC8 G u ↔ u ∈ nbrC8 G v := by
    intro u v; simp only [nbrC8, mem_filter, mem_univ, true_and, ne_comm, G.symm u v]
  let Q : Finset (Fin 8) := {v₀, v₁, v₂, v₃}
  have hQcard : Q.card = 4 := by
    rw [card_insert_of_notMem (by simp [hv0_ne1, hv2_ne0.symm, Ne.symm hv30]),
        card_insert_of_notMem (by simp [hv1_ne2, Ne.symm hv3_ne1]),
        card_insert_of_notMem (by simp [hv2_ne3]), card_singleton]
  have hQc_card : Qᶜ.card = 4 := by rw [card_compl, Fintype.card_fin, hQcard]
  obtain ⟨u₀, hu0⟩ := card_pos.mp (by omega : 0 < Qᶜ.card)
  have hu0_notQ : u₀ ∉ Q := mem_compl.mp hu0
  have hu_notQ : ∀ x ∉ Q, ∀ y ∈ nbrC8 G x, y ∉ Q := fun x hx y hy hyQ =>
    hx (hQclosed y hyQ ((hCsymm x y).mp hy))
  obtain ⟨u₁, u₃, hu13, hNu0⟩ := Finset.card_eq_two.mp (hnbrC_card u₀)
  have hu1_in : u₁ ∈ nbrC8 G u₀ := by rw [hNu0]; simp
  have hu3_in : u₃ ∈ nbrC8 G u₀ := by rw [hNu0]; simp
  have hu01 : u₀ ≠ u₁ := (mem_filter.mp hu1_in).2.1.symm
  have hu03 : u₀ ≠ u₃ := (mem_filter.mp hu3_in).2.1.symm
  have hu1_notQ : u₁ ∉ Q := hu_notQ u₀ hu0_notQ u₁ hu1_in
  have hu3_notQ : u₃ ∉ Q := hu_notQ u₀ hu0_notQ u₃ hu3_in
  let Rem := Qᶜ \ {u₀, u₁, u₃}
  have hRem_card : Rem.card = 1 := by
    have hsub : ({u₀, u₁, u₃} : Finset (Fin 8)) ⊆ Qᶜ := by
      intro x hx; simp at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_compl.mpr hu0_notQ
      · exact mem_compl.mpr hu1_notQ
      · exact mem_compl.mpr hu3_notQ
    have hc3 : ({u₀, u₁, u₃} : Finset (Fin 8)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hu01, hu03]),
          card_insert_of_notMem (by simp [hu13]), card_singleton]
    rw [card_sdiff_of_subset hsub, hQc_card, hc3]
  obtain ⟨u₂, hRemEq⟩ := Finset.card_eq_one.mp hRem_card
  have hu2_mem : u₂ ∈ Rem := by rw [hRemEq]; simp
  have hu2_notQ : u₂ ∉ Q := mem_compl.mp (mem_sdiff.mp hu2_mem).1
  have hu2_not013 : u₂ ≠ u₀ ∧ u₂ ≠ u₁ ∧ u₂ ≠ u₃ := by
    have := (mem_sdiff.mp hu2_mem).2; simp at this; tauto
  have hu2_sub : nbrC8 G u₂ ⊆ {u₁, u₃} := by
    intro y hy
    have hyQc : y ∈ Qᶜ := mem_compl.mpr (hu_notQ u₂ hu2_notQ y hy)
    have hy_ne2 : y ≠ u₂ := (mem_filter.mp hy).2.1
    have hy_ne0 : y ≠ u₀ := by
      intro hy0; subst y
      have h02 : u₂ ∈ nbrC8 G u₀ := (hCsymm u₂ u₀).mp hy
      rw [hNu0] at h02; simp at h02
      rcases h02 with h | h <;> [exact hu2_not013.2.1 h; exact hu2_not013.2.2 h]
    have hy_in : y ∈ ({u₀, u₁, u₃} : Finset (Fin 8)) := by
      by_contra hnot
      have : y ∈ Rem := mem_sdiff.mpr ⟨hyQc, hnot⟩
      rw [hRemEq] at this; exact hy_ne2 (mem_singleton.mp this)
    simp at hy_in ⊢; tauto
  have hu2_eq : nbrC8 G u₂ = {u₁, u₃} := by
    apply Finset.eq_of_subset_of_card_le hu2_sub
    rw [hnbrC_card u₂, card_pair hu13]
  let L8 : List (Fin 8) := [v₀, v₁, v₂, v₃, u₀, u₁, u₂, u₃]
  let vec : Fin 8 → Fin 8 := fun i => L8.get ⟨i.val, i.isLt⟩
  have hnd8 : L8.Nodup := by
    have hvQ : v₀ ∈ Q ∧ v₁ ∈ Q ∧ v₂ ∈ Q ∧ v₃ ∈ Q := by simp [Q]
    simp only [L8, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨hv0_ne1, hv2_ne0.symm, Ne.symm hv30,
        fun h => hu0_notQ (by rw [← h]; exact hvQ.1),
        fun h => hu1_notQ (by rw [← h]; exact hvQ.1),
        fun h => hu2_notQ (by rw [← h]; exact hvQ.1),
        fun h => hu3_notQ (by rw [← h]; exact hvQ.1)⟩,
      ⟨hv1_ne2, Ne.symm hv3_ne1,
        fun h => hu0_notQ (by rw [← h]; exact hvQ.2.1),
        fun h => hu1_notQ (by rw [← h]; exact hvQ.2.1),
        fun h => hu2_notQ (by rw [← h]; exact hvQ.2.1),
        fun h => hu3_notQ (by rw [← h]; exact hvQ.2.1)⟩,
      ⟨hv2_ne3,
        fun h => hu0_notQ (by rw [← h]; exact hvQ.2.2.1),
        fun h => hu1_notQ (by rw [← h]; exact hvQ.2.2.1),
        fun h => hu2_notQ (by rw [← h]; exact hvQ.2.2.1),
        fun h => hu3_notQ (by rw [← h]; exact hvQ.2.2.1)⟩,
      ⟨fun h => hu0_notQ (by rw [← h]; exact hvQ.2.2.2),
        fun h => hu1_notQ (by rw [← h]; exact hvQ.2.2.2),
        fun h => hu2_notQ (by rw [← h]; exact hvQ.2.2.2),
        fun h => hu3_notQ (by rw [← h]; exact hvQ.2.2.2)⟩,
      ⟨hu01, hu2_not013.1.symm, hu03⟩,
      ⟨hu2_not013.2.1.symm, hu13⟩, hu2_not013.2.2⟩
  have hinj : Function.Injective vec := by
    intro i j hij
    have hget := (List.nodup_iff_injective_get.mp hnd8) hij
    exact Fin.ext (congrArg Fin.val hget)
  let e : Equiv.Perm (Fin 8) := Equiv.ofBijective vec (Finite.injective_iff_bijective.mp hinj)
  have hzero_of_C : ∀ x y : Fin 8, y ∈ nbrC8 G x → G.w x y = 0 := fun x y h =>
    (mem_filter.mp h).2.2
  apply ori_K8_minus_2C4 G hsimple e
  · exact ⟨hzero_of_C _ _ hv1_0, hzero_of_C _ _ hv2_1, hzero_of_C _ _ hv3_2, hzero_of_C _ _ hv0_3⟩
  · refine ⟨hzero_of_C _ _ hu1_in,
           hzero_of_C _ _ ((hCsymm u₂ u₁).mp (by rw [hu2_eq]; simp)),
           hzero_of_C _ _ ?_,
           hzero_of_C _ _ ((hCsymm u₀ u₃).mp hu3_in)⟩
    change u₃ ∈ nbrC8 G u₂; rw [hu2_eq]; simp
  · exact hreg

private lemma five_reg_eight_C5 (G : WG 8) (h4 : Is4EC G) (hreg : ∀ u : Fin 8, deg G u = 5)
    (v₀ v₁ v₂ v₃ v₄ : Fin 8)
    (hv0_ne1 : v₀ ≠ v₁) (hv1_ne2 : v₁ ≠ v₂) (hv2_ne0 : v₂ ≠ v₀)
    (hv30 : v₃ ≠ v₀) (hv3_ne1 : v₃ ≠ v₁) (hv2_ne3 : v₂ ≠ v₃)
    (hv40 : v₄ ≠ v₀) (hv4_ne1 : v₄ ≠ v₁) (hv4_ne2 : v₄ ≠ v₂) (hv3_ne4 : v₃ ≠ v₄)
    (h0eq : nbrC8 G v₀ = {v₁, v₄})
    (hP5closed : ∀ x ∈ ({v₀, v₁, v₂, v₃, v₄} : Finset (Fin 8)), nbrC8 G x ⊆ {v₀, v₁, v₂, v₃, v₄}) :
    ∃ f : Fin 8 → Fin 8 → ℤ, IsGoodOri G f := by
  classical
  have hedge_of_notC : ∀ u v : Fin 8, u ≠ v → v ∉ nbrC8 G u → 1 ≤ G.w u v := by
    intro u v huv hnot
    simp only [nbrC8, mem_filter, mem_univ, true_and, not_and] at hnot
    have hne0 : G.w u v ≠ 0 := hnot huv.symm
    omega
  let P5 : Finset (Fin 8) := {v₀, v₁, v₂, v₃, v₄}
  have hP5card : P5.card = 5 := by
    rw [card_insert_of_notMem (by simp [hv0_ne1, hv2_ne0.symm, Ne.symm hv30, Ne.symm hv40]),
        card_insert_of_notMem (by simp [hv1_ne2, Ne.symm hv3_ne1, Ne.symm hv4_ne1]),
        card_insert_of_notMem (by simp [hv2_ne3, Ne.symm hv4_ne2]),
        card_insert_of_notMem (by simp [hv3_ne4]), card_singleton]
  have hP5c_card : P5ᶜ.card = 3 := by rw [card_compl, Fintype.card_fin, hP5card]
  obtain ⟨u₀, hu0, u₁, hu1, hu01⟩ := Finset.one_lt_card.mp (by omega : 1 < P5ᶜ.card)
  have hu0_not : u₀ ∉ P5 := mem_compl.mp hu0
  have hu1_not : u₁ ∉ P5 := mem_compl.mp hu1
  have hv2_notN0 : v₂ ∉ nbrC8 G v₀ := by rw [h0eq]; simp [hv1_ne2.symm, hv4_ne2.symm]
  have hv3_notN0 : v₃ ∉ nbrC8 G v₀ := by rw [h0eq]; simp [hv3_ne1, hv3_ne4]
  have hcross_P5 : ∀ x ∈ P5, ∀ y ∉ P5, 1 ≤ G.w x y := fun x hx y hy =>
    hedge_of_notC x y (fun h => hy (by rw [← h]; exact hx)) (fun h => hy (hP5closed x hx h))
  have hnd5 : [v₀, u₀, v₂, u₁, v₃].Nodup := by
    have hmem : v₀ ∈ P5 ∧ v₂ ∈ P5 ∧ v₃ ∈ P5 := by simp [P5]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨fun h => hu0_not (by rw [← h]; exact hmem.1), hv2_ne0.symm,
        fun h => hu1_not (by rw [← h]; exact hmem.1), Ne.symm hv30⟩,
      ⟨fun h => hu0_not (by rw [h]; exact hmem.2.1), hu01,
        fun h => hu0_not (by rw [h]; exact hmem.2.2)⟩,
      ⟨fun h => hu1_not (by rw [← h]; exact hmem.2.1), hv2_ne3⟩,
      fun h => hu1_not (by rw [h]; exact hmem.2.2)⟩
  apply z3Conn_implies_five_reg_goodOri G hreg
  apply z3Conn_of_W4_sub G v₀ u₀ v₂ u₁ v₃ hnd5
    (hcross_P5 v₀ (by simp [P5]) u₀ hu0_not)
    (hedge_of_notC v₀ v₂ hv2_ne0.symm hv2_notN0)
    (hcross_P5 v₀ (by simp [P5]) u₁ hu1_not)
    (hedge_of_notC v₀ v₃ (Ne.symm hv30) hv3_notN0)
    (by rw [G.symm]; exact hcross_P5 v₂ (by simp [P5]) u₀ hu0_not)
    (hcross_P5 v₂ (by simp [P5]) u₁ hu1_not)
    (by rw [G.symm]; exact hcross_P5 v₃ (by simp [P5]) u₁ hu1_not)
    (hcross_P5 v₃ (by simp [P5]) u₀ hu0_not)
    4 (by decide)
  intro G' hcut' _
  apply z3Conn_of_le_six 4 (by decide) (by decide) G'
  intro T hTne hTu
  obtain ⟨U, hUne, hUu, hEq⟩ := hcut' T hTne hTu
  rw [hEq]; exact h4 U hUne hUu

private lemma no_closed_card_ge_six (G : WG 8)
    (hnbrC_card : ∀ u : Fin 8, (nbrC8 G u).card = 2)
    (S : Finset (Fin 8)) (hSc : S.card = 6 ∨ S.card = 7)
    (hclosed : ∀ x ∈ S, nbrC8 G x ⊆ S) : False := by
  classical
  have hCsymm : ∀ u v : Fin 8, v ∈ nbrC8 G u ↔ u ∈ nbrC8 G v := by
    intro u v; simp only [nbrC8, mem_filter, mem_univ, true_and, ne_comm, G.symm u v]
  have hSc_card : Sᶜ.card ≤ 2 ∧ 0 < Sᶜ.card := by
    rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨z, hz⟩ := card_pos.mp hSc_card.2
  have hsub : insert z (nbrC8 G z) ⊆ Sᶜ := by
    intro y hy; rcases mem_insert.mp hy with rfl | hyN
    · exact hz
    · exact mem_compl.mpr fun hyS => (mem_compl.mp hz) (hclosed y hyS ((hCsymm z y).mp hyN))
  have hznot : z ∉ nbrC8 G z := by simp [nbrC8]
  have hc3 := card_le_card hsub
  rw [card_insert_of_notMem hznot, hnbrC_card z] at hc3
  omega

private lemma five_reg_eight_C8 (G : WG 8) (h4 : Is4EC G) (hreg : ∀ u : Fin 8, deg G u = 5)
    (hnbrC_card : ∀ u : Fin 8, (nbrC8 G u).card = 2)
    (v₀ v₁ v₂ v₃ v₄ v₅ : Fin 8)
    (hv0_ne1 : v₀ ≠ v₁) (hv1_ne2 : v₁ ≠ v₂) (hv2_ne0 : v₂ ≠ v₀)
    (hv30 : v₃ ≠ v₀) (hv3_ne1 : v₃ ≠ v₁) (hv2_ne3 : v₂ ≠ v₃)
    (hv40 : v₄ ≠ v₀) (hv4_ne1 : v₄ ≠ v₁) (hv4_ne2 : v₄ ≠ v₂) (hv3_ne4 : v₃ ≠ v₄)
    (hv50 : v₅ ≠ v₀) (hv5_ne1 : v₅ ≠ v₁) (hv5_ne2 : v₅ ≠ v₂) (hv5_ne3 : v₅ ≠ v₃) (hv4_ne5 : v₄ ≠ v₅)
    (hv1_0 : v₁ ∈ nbrC8 G v₀)
    (hN1 : nbrC8 G v₁ = {v₀, v₂}) (hN2 : nbrC8 G v₂ = {v₁, v₃})
    (hN3 : nbrC8 G v₃ = {v₂, v₄}) (hN4 : nbrC8 G v₄ = {v₃, v₅}) :
    ∃ f : Fin 8 → Fin 8 → ℤ, IsGoodOri G f := by
  classical
  have hCsymm : ∀ u v : Fin 8, v ∈ nbrC8 G u ↔ u ∈ nbrC8 G v := by
    intro u v; simp only [nbrC8, mem_filter, mem_univ, true_and, ne_comm, G.symm u v]
  have hother : ∀ u a : Fin 8, a ∈ nbrC8 G u → ∃ b : Fin 8, b ≠ a ∧ nbrC8 G u = {a, b} := by
    intro u a ha
    obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp (hnbrC_card u)
    rw [hEq] at ha; simp at ha
    rcases ha with rfl | rfl
    · exact ⟨y, Ne.symm hxy, hEq⟩
    · exact ⟨x, hxy, by rw [hEq, pair_comm]⟩
  have hedge_of_notC : ∀ u v : Fin 8, u ≠ v → v ∉ nbrC8 G u → 1 ≤ G.w u v := by
    intro u v huv hnot
    simp only [nbrC8, mem_filter, mem_univ, true_and, not_and] at hnot
    have hne0 : G.w u v ≠ 0 := hnot huv.symm
    omega
  have hv5_4 : v₅ ∈ nbrC8 G v₄ := by rw [hN4]; simp
  have hv4_5 : v₄ ∈ nbrC8 G v₅ := (hCsymm v₄ v₅).mp hv5_4
  obtain ⟨v₆, hv6_ne4, hN5⟩ := hother v₅ v₄ hv4_5
  have hv6_5 : v₆ ∈ nbrC8 G v₅ := by rw [hN5]; simp
  have hv5_ne6 : v₅ ≠ v₆ := (mem_filter.mp hv6_5).2.1.symm
  have hv6_ne1 : v₆ ≠ v₁ := by
    intro h6; subst v₆; have : v₅ ∈ nbrC8 G v₁ := (hCsymm v₅ v₁).mp hv6_5
    rw [hN1] at this; simp at this; rcases this with h | h <;> [exact hv50 h; exact hv5_ne2 h]
  have hv6_ne2 : v₆ ≠ v₂ := by
    intro h6; subst v₆; have : v₅ ∈ nbrC8 G v₂ := (hCsymm v₅ v₂).mp hv6_5
    rw [hN2] at this; simp at this; rcases this with h | h <;> [exact hv5_ne1 h; exact hv5_ne3 h]
  have hv6_ne3 : v₆ ≠ v₃ := by
    intro h6; subst v₆; have : v₅ ∈ nbrC8 G v₃ := (hCsymm v₅ v₃).mp hv6_5
    rw [hN3] at this; simp at this; rcases this with h | h <;> [exact hv5_ne2 h; exact hv4_ne5 h.symm]
  have hC6card : ({v₀, v₁, v₂, v₃, v₄, v₅} : Finset (Fin 8)).card = 6 := by
    rw [card_insert_of_notMem (by simp [hv0_ne1, hv2_ne0.symm, Ne.symm hv30, Ne.symm hv40, Ne.symm hv50]),
        card_insert_of_notMem (by simp [hv1_ne2, Ne.symm hv3_ne1, Ne.symm hv4_ne1, Ne.symm hv5_ne1]),
        card_insert_of_notMem (by simp [hv2_ne3, Ne.symm hv4_ne2, Ne.symm hv5_ne2]),
        card_insert_of_notMem (by simp [hv3_ne4, Ne.symm hv5_ne3]),
        card_insert_of_notMem (by simp [hv4_ne5]), card_singleton]
  have hv6_ne0 : v₆ ≠ v₀ := by
    intro h6
    apply no_closed_card_ge_six G hnbrC_card {v₀, v₁, v₂, v₃, v₄, v₅} (Or.inl hC6card)
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with hx | hx | hx | hx | hx | hx
    · rw [hx]
      have hv5_0 : v₅ ∈ nbrC8 G v₀ := (hCsymm v₅ v₀).mp (h6 ▸ hv6_5)
      obtain ⟨b, _, hEq⟩ := hother v₀ v₁ hv1_0
      rw [hEq] at hv5_0; simp at hv5_0
      rcases hv5_0 with h | rfl
      · exact absurd h hv5_ne1
      · rw [hEq]; intro y hy; simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> simp
    · rw [hx, hN1]; intro y hy; simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> simp
    · rw [hx, hN2]; intro y hy; simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> simp
    · rw [hx, hN3]; intro y hy; simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> simp
    · rw [hx, hN4]; intro y hy; simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> simp
    · rw [hx, hN5, h6]; intro y hy; simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> simp
  have hC7card : ({v₀, v₁, v₂, v₃, v₄, v₅, v₆} : Finset (Fin 8)).card = 7 := by
    have hnot : v₆ ∉ ({v₀, v₁, v₂, v₃, v₄, v₅} : Finset (Fin 8)) := by
      simp [hv6_ne0, hv6_ne1, hv6_ne2, hv6_ne3, hv6_ne4, hv5_ne6.symm]
    have heq : ({v₀, v₁, v₂, v₃, v₄, v₅, v₆} : Finset (Fin 8)) =
        insert v₆ {v₀, v₁, v₂, v₃, v₄, v₅} := by
      ext x; simp only [mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    rw [heq, card_insert_of_notMem hnot, hC6card]
  have hv7_0 : ∀ x ∈ ({v₂, v₃, v₄, v₅, v₆} : Finset (Fin 8)), x ∉ nbrC8 G v₀ := by
    intro x hx hxN
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with hx | hx | hx | hx | hx
    · rw [hx] at hxN
      have : v₀ ∈ nbrC8 G v₂ := (hCsymm v₀ v₂).mp hxN
      rw [hN2] at this; simp at this; rcases this with h | h <;> [exact hv0_ne1 h; exact hv30 h.symm]
    · rw [hx] at hxN
      have : v₀ ∈ nbrC8 G v₃ := (hCsymm v₀ v₃).mp hxN
      rw [hN3] at this; simp at this; rcases this with h | h <;> [exact hv2_ne0 h.symm; exact hv40 h.symm]
    · rw [hx] at hxN
      have : v₀ ∈ nbrC8 G v₄ := (hCsymm v₀ v₄).mp hxN
      rw [hN4] at this; simp at this; rcases this with h | h <;> [exact hv30 h.symm; exact hv50 h.symm]
    · rw [hx] at hxN
      have : v₀ ∈ nbrC8 G v₅ := (hCsymm v₀ v₅).mp hxN
      rw [hN5] at this; simp at this; rcases this with h | h <;> [exact hv40 h.symm; exact hv6_ne0 h.symm]
    · rw [hx] at hxN
      apply no_closed_card_ge_six G hnbrC_card {v₀, v₁, v₂, v₃, v₄, v₅, v₆} (Or.inr hC7card)
      intro y hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with hy | hy | hy | hy | hy | hy | hy
      · rw [hy]
        obtain ⟨b, _, hEq⟩ := hother v₀ v₁ hv1_0
        rw [hEq] at hxN; simp at hxN
        rcases hxN with h | rfl
        · exact absurd h hv6_ne1
        · rw [hEq]; intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> simp
      · rw [hy, hN1]; intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> simp
      · rw [hy, hN2]; intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> simp
      · rw [hy, hN3]; intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> simp
      · rw [hy, hN4]; intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> simp
      · rw [hy, hN5]; intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> simp
      · rw [hy]
        obtain ⟨b, _, hEq⟩ := hother v₆ v₅ ((hCsymm v₅ v₆).mp hv6_5)
        have hv0_6 : v₀ ∈ nbrC8 G v₆ := (hCsymm v₀ v₆).mp hxN
        rw [hEq] at hv0_6; simp at hv0_6
        rcases hv0_6 with h | rfl
        · exact absurd h.symm hv50
        · rw [hEq]; intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> simp
  have hnd5 : [v₀, v₂, v₅, v₃, v₆].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hv2_ne0.symm, Ne.symm hv50, Ne.symm hv30, Ne.symm hv6_ne0⟩,
      ⟨hv5_ne2.symm, hv2_ne3, hv6_ne2.symm⟩,
      ⟨hv5_ne3, hv5_ne6⟩, hv6_ne3.symm⟩
  have hv5_notN2 : v₅ ∉ nbrC8 G v₂ := by rw [hN2]; simp [hv5_ne1, hv5_ne3]
  have hv3_notN5 : v₃ ∉ nbrC8 G v₅ := by rw [hN5]; simp [hv3_ne4, hv6_ne3.symm]
  have hv6_notN3 : v₆ ∉ nbrC8 G v₃ := by rw [hN3]; simp [hv6_ne2, hv6_ne4]
  have hv2_notN6 : v₂ ∉ nbrC8 G v₆ := fun h => by
    have h62 := (hCsymm v₂ v₆).mpr h; rw [hN2] at h62; simp at h62
    rcases h62 with h | h <;> [exact hv6_ne1 h; exact hv6_ne3 h]
  apply z3Conn_implies_five_reg_goodOri G hreg
  apply z3Conn_of_W4_sub G v₀ v₂ v₅ v₃ v₆ hnd5
    (hedge_of_notC v₀ v₂ hv2_ne0.symm (hv7_0 v₂ (by simp)))
    (hedge_of_notC v₀ v₅ (Ne.symm hv50) (hv7_0 v₅ (by simp)))
    (hedge_of_notC v₀ v₃ (Ne.symm hv30) (hv7_0 v₃ (by simp)))
    (hedge_of_notC v₀ v₆ (Ne.symm hv6_ne0) (hv7_0 v₆ (by simp)))
    (hedge_of_notC v₂ v₅ hv5_ne2.symm hv5_notN2)
    (hedge_of_notC v₅ v₃ hv5_ne3 hv3_notN5)
    (hedge_of_notC v₃ v₆ hv6_ne3.symm hv6_notN3)
    (hedge_of_notC v₆ v₂ hv6_ne2 hv2_notN6)
    4 (by decide)
  intro G' hcut' _
  apply z3Conn_of_le_six 4 (by decide) (by decide) G'
  intro T hTne hTu
  obtain ⟨U, hUne, hUu, hEq⟩ := hcut' T hTne hTu
  rw [hEq]; exact h4 U hUne hUu

private lemma five_reg_eight_ori (G : WG 8) (h4 : Is4EC G) (hreg : ∀ u : Fin 8, deg G u = 5) :
    ∃ f : Fin 8 → Fin 8 → ℤ, IsGoodOri G f := by
  classical
  by_cases hpar : ∃ u v : Fin 8, u ≠ v ∧ 2 ≤ G.w u v
  · obtain ⟨u, v, huv, hw⟩ := hpar
    apply z3Conn_implies_five_reg_goodOri G hreg
    apply z3Conn_of_digon_sub G u v huv hw 7 (by decide)
    intro G' hcut' hdeg'
    have h4' : Is4EC G' := by
      intro T hTne hTu
      obtain ⟨U, hUne, hUu, hEq⟩ := hcut' T hTne hTu
      rw [hEq]; exact h4 U hUne hUu
    apply z3Conn_seven_high_deg G' h4'
    obtain ⟨i₀, hi₀⟩ := hdeg'
    have hsub : (univ : Finset (Fin 7)).erase i₀ ⊆ univ.filter (fun j : Fin 7 => 5 ≤ deg G' j) := by
      intro j hj
      obtain ⟨y, hy⟩ := hi₀ j (mem_erase.mp hj).1
      exact mem_filter.mpr ⟨mem_univ _, by rw [hy, hreg y]⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin] at hc
    exact hc
  · push Not at hpar
    have hsimple : ∀ u v : Fin 8, G.w u v ≤ 1 := by
      intro u v; by_cases huv : u = v
      · subst huv; rw [G.diag]; omega
      · have := hpar u v huv; omega
    have hnbrC_card : ∀ u : Fin 8, (nbrC8 G u).card = 2 := by
      intro u
      let N := univ.filter (fun v : Fin 8 => 1 ≤ G.w u v)
      have hN5 : N.card = 5 := by
        have hsum : deg G u = N.card := by
          unfold deg
          calc ∑ v : Fin 8, G.w u v
              = ∑ v ∈ N, G.w u v := by
                symm; refine Finset.sum_subset (subset_univ _) fun v _ hnv => ?_
                simp only [N, mem_filter, mem_univ, true_and, not_le] at hnv; omega
            _ = ∑ _v ∈ N, 1 := Finset.sum_congr rfl fun v hv => by
                have := (mem_filter.mp hv).2; have := hsimple u v; omega
            _ = N.card := by simp
        rw [← hsum, hreg u]
      have hpart : (nbrC8 G u) ∪ insert u N = univ := by
        ext v; simp only [mem_union, mem_insert, nbrC8, N, mem_filter, mem_univ, true_and, iff_true]
        by_cases hvu : v = u
        · exact Or.inr (Or.inl hvu)
        · by_cases hw0 : G.w u v = 0
          · exact Or.inl ⟨hvu, hw0⟩
          · exact Or.inr (Or.inr (by omega))
      have hdisj : Disjoint (nbrC8 G u) (insert u N) := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        obtain ⟨hvu, hw0⟩ := (mem_filter.mp hv1).2
        rcases mem_insert.mp hv2 with rfl | hvN
        · exact hvu rfl
        · have := (mem_filter.mp hvN).2; omega
      have hunot : u ∉ N := by simp [N, G.diag]
      have hc := congrArg Finset.card hpart
      rw [card_union_of_disjoint hdisj, card_insert_of_notMem hunot, hN5] at hc
      simp only [card_univ, Fintype.card_fin] at hc
      omega
    have hother : ∀ u a : Fin 8, a ∈ nbrC8 G u → ∃ b : Fin 8, b ≠ a ∧ nbrC8 G u = {a, b} := by
      intro u a ha
      obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp (hnbrC_card u)
      rw [hEq] at ha; simp at ha
      rcases ha with rfl | rfl
      · exact ⟨y, Ne.symm hxy, hEq⟩
      · exact ⟨x, hxy, by rw [hEq, pair_comm]⟩
    have hCsymm : ∀ u v : Fin 8, v ∈ nbrC8 G u ↔ u ∈ nbrC8 G v := by
      intro u v; simp only [nbrC8, mem_filter, mem_univ, true_and, ne_comm, G.symm u v]
    let v₀ : Fin 8 := 0
    obtain ⟨v₁, _, _, hN0⟩ := Finset.card_eq_two.mp (hnbrC_card v₀)
    have hv1_0 : v₁ ∈ nbrC8 G v₀ := by rw [hN0]; simp
    have hv0_1 : v₀ ∈ nbrC8 G v₁ := (hCsymm v₀ v₁).mp hv1_0
    obtain ⟨v₂, hv2_ne0, hN1⟩ := hother v₁ v₀ hv0_1
    have hv2_1 : v₂ ∈ nbrC8 G v₁ := by rw [hN1]; simp
    have hv1_2 : v₁ ∈ nbrC8 G v₂ := (hCsymm v₁ v₂).mp hv2_1
    obtain ⟨v₃, hv3_ne1, hN2⟩ := hother v₂ v₁ hv1_2
    have hv0_ne1 : v₀ ≠ v₁ := (mem_filter.mp hv1_0).2.1.symm
    have hv1_ne2 : v₁ ≠ v₂ := (mem_filter.mp hv2_1).2.1.symm
    by_cases hv30 : v₃ = v₀
    · refine five_reg_eight_C3 G h4 hreg hnbrC_card v₀ v₁ v₂ hv0_ne1 hv1_ne2 hv2_ne0 ?_
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · have hv2_0 : v₂ ∈ nbrC8 G v₀ := (hCsymm v₂ v₀).mp (by rw [hN2, hv30]; simp)
        obtain ⟨b, _, hEq⟩ := hother v₀ v₁ hv1_0
        rw [hEq] at hv2_0; simp at hv2_0
        rcases hv2_0 with h | rfl
        · exact absurd h hv1_ne2.symm
        · rw [hEq]; intro y hy; simp at hy ⊢; tauto
      · rw [hN1]; intro y hy; simp at hy ⊢; tauto
      · rw [hN2, hv30]; intro y hy; simp at hy ⊢; tauto
    · have hv3_2 : v₃ ∈ nbrC8 G v₂ := by rw [hN2]; simp
      have hv2_ne3 : v₂ ≠ v₃ := (mem_filter.mp hv3_2).2.1.symm
      have hv2_3 : v₂ ∈ nbrC8 G v₃ := (hCsymm v₂ v₃).mp hv3_2
      obtain ⟨v₄, hv4_ne2, hN3⟩ := hother v₃ v₂ hv2_3
      by_cases hv40 : v₄ = v₀
      · refine five_reg_eight_2C4 G hsimple hreg hnbrC_card v₀ v₁ v₂ v₃
          hv0_ne1 hv1_ne2 hv2_ne0 hv30 hv3_ne1 hv2_ne3 hv1_0 hv2_1 hv3_2
          (by rw [hN3, hv40]; simp) ?_
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · have hv3_0 : v₃ ∈ nbrC8 G v₀ := (hCsymm v₃ v₀).mp (by rw [hN3, hv40]; simp)
          obtain ⟨b, _, hEq⟩ := hother v₀ v₁ hv1_0
          rw [hEq] at hv3_0; simp at hv3_0
          rcases hv3_0 with h | rfl
          · exact absurd h hv3_ne1
          · rw [hEq]; intro y hy; simp at hy ⊢; tauto
        · rw [hN1]; intro y hy; simp at hy ⊢; tauto
        · rw [hN2]; intro y hy; simp at hy ⊢; tauto
        · rw [hN3, hv40]; intro y hy; simp at hy ⊢; tauto
      · have hv4_3 : v₄ ∈ nbrC8 G v₃ := by rw [hN3]; simp
        have hv3_ne4 : v₃ ≠ v₄ := (mem_filter.mp hv4_3).2.1.symm
        have hv4_ne1 : v₄ ≠ v₁ := by
          intro h41
          have : v₃ ∈ nbrC8 G v₁ := (hCsymm v₃ v₁).mp (h41 ▸ hv4_3)
          rw [hN1] at this; simp at this
          rcases this with h | h <;> [exact hv30 h; exact hv2_ne3 h.symm]
        have hv3_4 : v₃ ∈ nbrC8 G v₄ := (hCsymm v₃ v₄).mp hv4_3
        obtain ⟨v₅, hv5_ne3, hN4⟩ := hother v₄ v₃ hv3_4
        have hv5_4 : v₅ ∈ nbrC8 G v₄ := by rw [hN4]; simp
        have hv4_ne5 : v₄ ≠ v₅ := (mem_filter.mp hv5_4).2.1.symm
        have hv5_ne1 : v₅ ≠ v₁ := by
          intro h51; have : v₄ ∈ nbrC8 G v₁ := (hCsymm v₄ v₁).mp (h51 ▸ hv5_4)
          rw [hN1] at this; simp at this; rcases this with h | h <;> [exact hv40 h; exact hv4_ne2 h]
        have hv5_ne2 : v₅ ≠ v₂ := by
          intro h52; have : v₄ ∈ nbrC8 G v₂ := (hCsymm v₄ v₂).mp (h52 ▸ hv5_4)
          rw [hN2] at this; simp at this; rcases this with h | h <;> [exact hv4_ne1 h; exact hv3_ne4 h.symm]
        by_cases hv50 : v₅ = v₀
        · have hv4_0 : v₄ ∈ nbrC8 G v₀ := (hCsymm v₄ v₀).mp (by rw [hN4, hv50]; simp)
          have h0eq : nbrC8 G v₀ = {v₁, v₄} := by
            obtain ⟨b, _, hEq⟩ := hother v₀ v₁ hv1_0
            rw [hEq] at hv4_0; simp at hv4_0
            rcases hv4_0 with h | rfl
            · exact absurd h hv4_ne1
            · exact hEq
          refine five_reg_eight_C5 G h4 hreg v₀ v₁ v₂ v₃ v₄
            hv0_ne1 hv1_ne2 hv2_ne0 hv30 hv3_ne1 hv2_ne3 hv40 hv4_ne1 hv4_ne2 hv3_ne4 h0eq ?_
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · rw [h0eq]; intro y hy; simp at hy ⊢; tauto
          · rw [hN1]; intro y hy; simp at hy ⊢; tauto
          · rw [hN2]; intro y hy; simp at hy ⊢; tauto
          · rw [hN3]; intro y hy; simp at hy ⊢; tauto
          · rw [hN4, hv50]; intro y hy; simp at hy ⊢; tauto
        · exact five_reg_eight_C8 G h4 hreg hnbrC_card v₀ v₁ v₂ v₃ v₄ v₅
            hv0_ne1 hv1_ne2 hv2_ne0 hv30 hv3_ne1 hv2_ne3 hv40 hv4_ne1 hv4_ne2 hv3_ne4
            hv50 hv5_ne1 hv5_ne2 hv5_ne3 hv4_ne5 hv1_0 hN1 hN2 hN3 hN4

/- Section 5: Master Induction for Any 4-Edge-Connected Graph with 8 Odd-Degree Vertices -/

private lemma exists_goodOri_eight_odd :
    ∀ M : ℕ, ∀ (n : ℕ) (G : WG n),
      totalW G ≤ M → Is4EC G →
      (univ.filter fun v : Fin n => Odd (deg G v)).card = 8 →
      ∃ f : Fin n → Fin n → ℤ, IsGoodOri G f := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro n G hM h4 hO8
    have hn8 : 8 ≤ n := by
      calc 8 = (univ.filter fun v : Fin n => Odd (deg G v)).card := hO8.symm
        _ ≤ (univ : Finset (Fin n)).card := card_le_univ _
        _ = n := by simp
    -- Case 1: Some vertex has degree ≥ 6 -> split off a pair (preserves n, drops totalW!)
    by_cases hge6 : ∃ s : Fin n, 6 ≤ deg G s
    · obtain ⟨s, hs6⟩ := hge6
      obtain ⟨u₁, u₂, hs1, hs2, hw, hcut⟩ := exists_valid_split_pair G (by omega) h4 s (Or.inr hs6)
      let G' := splitOff G s u₁ u₂
      have h4' : Is4EC G' := by
        intro S hSne hSu
        by_cases hsS : s ∈ S
        · rw [← cut_compl G' S]
          have hSc_ne : Sᶜ.Nonempty := by
            by_contra hem; rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at hem; exact hSu hem
          by_cases hScV' : Sᶜ = {s}ᶜ
          · have hSeq : S = {s} := compl_injective hScV'
            rw [cut_compl G' S, hSeq, cut_singleton]
            have hd : (deg G' s : ℤ) = (deg G s : ℤ) - 2 := by
              have h := splitOff_deg G hs1 hs2 hw s
              have hne : ¬ (u₁ = u₂ ∧ s = u₁) := fun h' => hs1 h'.2
              simp [hne] at h; exact h
            omega
          · exact hcut Sᶜ (by simp [hsS]) hSc_ne hScV'
        · by_cases hSV' : S = {s}ᶜ
          · rw [hSV', cut_compl G' {s}, cut_singleton]
            have hd : (deg G' s : ℤ) = (deg G s : ℤ) - 2 := by
              have h := splitOff_deg G hs1 hs2 hw s
              have hne : ¬ (u₁ = u₂ ∧ s = u₁) := fun h' => hs1 h'.2
              simp [hne] at h; exact h
            omega
          · exact hcut S hsS hSne hSV'
      have hpar : ∀ v : Fin n, Odd (deg G' v) ↔ Odd (deg G v) := by
        intro v
        have hd : (deg G' v : ℤ) = (deg G v : ℤ) - (if v = s then 2 else 0) -
            (if u₁ = u₂ ∧ v = u₁ then 2 else 0) := splitOff_deg G hs1 hs2 hw v
        rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd]
        constructor <;> intro h hev <;> apply h <;> rcases hev with ⟨k, hk⟩
        · refine ⟨(deg G' v) / 2, ?_⟩; split_ifs at hd <;> omega
        · refine ⟨(deg G v) / 2, ?_⟩; split_ifs at hd <;> omega
      have hO8' : (univ.filter fun v : Fin n => Odd (deg G' v)).card = 8 := by
        rw [← hO8]; congr 1; ext v; simp [hpar v]
      have hlt : totalW G' < M := (splitOff_totalW_lt G hs1 hs2 hw).trans_le hM
      obtain ⟨f', hgood'⟩ := ih (totalW G') hlt n G' le_rfl h4' hO8'
      obtain ⟨f, hori, hnet⟩ := splitOff_lift_ori G hs1 hs2 hw f' hgood'.1
      refine ⟨f, hori, fun v => ?_⟩
      rw [hnet v]
      have hev : Even (deg G' v) ↔ Even (deg G v) := by
        rw [← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even, hpar v]
      exact ⟨fun h => (hgood'.2 v).1 (hev.mpr h), fun h => (hgood'.2 v).2 ((hpar v).mpr h)⟩
    · -- Case 2: Some vertex has degree 4 -> eliminate it (n drops by 1, totalW drops!)
      push Not at hge6
      by_cases hdeg4 : ∃ s : Fin n, deg G s = 4
      · obtain ⟨s, hs4⟩ := hdeg4
        cases n with
        | zero => omega
        | succ n' =>
          obtain ⟨G', h4', hlt', hpar', hlift'⟩ := eliminate_deg_four G (by omega) h4 s hs4
          have hO8' : (univ.filter fun i : Fin n' => Odd (deg G' i)).card = 8 := by
            have hpar_odd : ∀ i : Fin n', Odd (deg G' i) ↔ Odd (deg G (s.succAbove i)) := fun i => by
              rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, hpar' i]
            have hmap : (univ.filter fun i : Fin n' => Odd (deg G' i)).map s.succAboveEmb =
                univ.filter fun v : Fin (n' + 1) => Odd (deg G v) := by
              ext v
              simp only [mem_map, mem_filter, mem_univ, true_and, Fin.succAboveEmb_apply]
              by_cases hvs : v = s
              · rw [hvs]; constructor
                · rintro ⟨i, _, hi⟩; exact absurd hi (Fin.succAbove_ne s i)
                · intro hodd; rw [hs4] at hodd; exact absurd hodd (by decide)
              · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hvs
                constructor
                · rintro ⟨j, hj, hji⟩
                  have : j = i := Fin.succAbove_right_injective hji
                  subst this; exact (hpar_odd j).mp hj
                · intro hi; exact ⟨i, (hpar_odd i).mpr hi, rfl⟩
            rw [← card_map s.succAboveEmb, hmap, hO8]
          obtain ⟨f', hgood'⟩ := ih (totalW G') (hlt'.trans_le hM) n' G' le_rfl h4' hO8'
          exact hlift' f' hgood'
      · -- Case 3: Every vertex has degree 5 (since ≥ 4, ≤ 5, and ≠ 4) -> n = 8 and 5-regular!
        push Not at hdeg4
        have hreg5 : ∀ v : Fin n, deg G v = 5 := fun v => by
          have h4v := deg_ge_four_of_is4EC G h4 (by omega) v
          have h5v := hge6 v
          have hne4 := hdeg4 v
          omega
        have hn_eq8 : n = 8 := by
          have hall : (univ.filter fun v : Fin n => Odd (deg G v)) = univ := by
            ext v; simp only [mem_filter, mem_univ, true_and, iff_true, hreg5 v]; decide
          rw [hall, card_univ, Fintype.card_fin] at hO8
          exact hO8
        subst hn_eq8
        exact five_reg_eight_ori G h4 hreg5

/- Section 6: 10-Vertex All-Odd Case (`|V| = 10`, `|O| = 10`) -/

private lemma splitOff_cut_le {n : ℕ} (G : WG n) {s u₁ u₂ : Fin n}
    (hs1 : s ≠ u₁) (hs2 : s ≠ u₂)
    (hw : if u₁ = u₂ then 2 ≤ G.w s u₁ else 1 ≤ G.w s u₁ ∧ 1 ≤ G.w s u₂)
    (S : Finset (Fin n)) :
    cut (splitOff G s u₁ u₂) S ≤ cut G S := by
  by_cases hsS : s ∈ S
  · rw [← cut_compl (splitOff G s u₁ u₂) S, ← cut_compl G S]
    have h := splitOff_cut_of_notMem G hs1 hs2 hw Sᶜ (by simp [hsS])
    split_ifs at h <;> omega
  · have h := splitOff_cut_of_notMem G hs1 hs2 hw S hsS
    split_ifs at h <;> omega

private lemma reduce_ten_odd_to_five_reg :
    ∀ M : ℕ, ∀ G : WG 10,
      totalW G ≤ M → Is4EC G → (∀ v : Fin 10, Odd (deg G v)) →
      ∃ G₀ : WG 10, Is4EC G₀ ∧ (∀ v : Fin 10, deg G₀ v = 5) ∧
        (∀ S : Finset (Fin 10), cut G₀ S ≤ cut G S) := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro G hM h4 hOdd
    by_cases hge6 : ∃ s : Fin 10, 6 ≤ deg G s
    · obtain ⟨s, hs6⟩ := hge6
      obtain ⟨u₁, u₂, hs1, hs2, hw, hcut⟩ :=
        exists_valid_split_pair G (by decide) h4 s (Or.inr hs6)
      let G' := splitOff G s u₁ u₂
      have h4' : Is4EC G' := by
        intro S hSne hSu
        by_cases hsS : s ∈ S
        · rw [← cut_compl G' S]
          have hSc_ne : Sᶜ.Nonempty := by
            by_contra hem
            rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at hem
            exact hSu hem
          by_cases hScV' : Sᶜ = {s}ᶜ
          · have hSeq : S = {s} := compl_injective hScV'
            rw [cut_compl G' S, hSeq, cut_singleton]
            have hd : (deg G' s : ℤ) = (deg G s : ℤ) - 2 := by
              have h := splitOff_deg G hs1 hs2 hw s
              have hne : ¬ (u₁ = u₂ ∧ s = u₁) := fun h' => hs1 h'.2
              simp [hne] at h; exact h
            omega
          · exact hcut Sᶜ (by simp [hsS]) hSc_ne hScV'
        · by_cases hSV' : S = {s}ᶜ
          · rw [hSV', cut_compl G' {s}, cut_singleton]
            have hd : (deg G' s : ℤ) = (deg G s : ℤ) - 2 := by
              have h := splitOff_deg G hs1 hs2 hw s
              have hne : ¬ (u₁ = u₂ ∧ s = u₁) := fun h' => hs1 h'.2
              simp [hne] at h; exact h
            omega
          · exact hcut S hsS hSne hSV'
      have hOdd' : ∀ v : Fin 10, Odd (deg G' v) := by
        intro v
        have hd : (deg G' v : ℤ) = (deg G v : ℤ) - (if v = s then 2 else 0) -
            (if u₁ = u₂ ∧ v = u₁ then 2 else 0) := splitOff_deg G hs1 hs2 hw v
        rw [← Nat.not_even_iff_odd]
        rintro ⟨k, hk⟩
        have hnot : ¬ Even (deg G v) := Nat.not_even_iff_odd.mpr (hOdd v)
        apply hnot
        refine ⟨(deg G v) / 2, ?_⟩
        split_ifs at hd <;> omega
      have hlt : totalW G' < M := (splitOff_totalW_lt G hs1 hs2 hw).trans_le hM
      obtain ⟨G₀, h4₀, hreg₀, hle₀⟩ := ih (totalW G') hlt G' le_rfl h4' hOdd'
      exact ⟨G₀, h4₀, hreg₀, fun S => (hle₀ S).trans (splitOff_cut_le G hs1 hs2 hw S)⟩
    · push Not at hge6
      refine ⟨G, h4, fun v => ?_, fun _ => le_rfl⟩
      have h4v := deg_ge_four_of_is4EC G h4 (by decide) v
      have h5v := hge6 v
      obtain ⟨k, hk⟩ := hOdd v
      omega

/- Parallel-edge case for 5-regular 4-EC `WG 10`: contract digon `{u, v}` to `WG 9` with 8 odd vertices -/

private lemma five_reg_ten_digon_ori (G : WG 10) (h4 : Is4EC G) (hreg : ∀ v : Fin 10, deg G v = 5)
    (u v : Fin 10) (huv : u ≠ v) (hw : 2 ≤ G.w u v) :
    ∃ f : Fin 10 → Fin 10 → ℤ, IsGoodOri G f := by
  classical
  let S : Finset (Fin 10) := {u, v}
  have hScard : S.card = 2 := card_pair huv
  have hScompl_card : Sᶜ.card = 8 := by rw [card_compl, Fintype.card_fin, hScard]
  have hcutS_eq : cut G S = 10 - 2 * G.w u v := by
    have hsum : cut G S + 2 * G.w u v = deg G u + deg G v := by
      unfold cut cross deg
      have hu_part : ∑ y : Fin 10, G.w u y = G.w u v + ∑ y ∈ Sᶜ, G.w u y := by
        have hun : (univ : Finset (Fin 10)) = S ∪ Sᶜ := (union_compl S).symm
        rw [hun, Finset.sum_union disjoint_compl_right, show S = {u, v} from rfl,
            Finset.sum_pair huv, G.diag, zero_add]
      have hv_part : ∑ y : Fin 10, G.w v y = G.w u v + ∑ y ∈ Sᶜ, G.w v y := by
        have hun : (univ : Finset (Fin 10)) = S ∪ Sᶜ := (union_compl S).symm
        rw [hun, Finset.sum_union disjoint_compl_right, show S = {u, v} from rfl,
            Finset.sum_pair huv, G.diag, add_zero, G.symm v u]
      rw [Finset.sum_pair huv, hu_part, hv_part]; omega
    have hdu := hreg u; have hdv := hreg v
    omega
  have hcutS_ge4 : 4 ≤ cut G S := by
    apply h4 S ⟨u, by simp [S]⟩
    intro hu_univ
    have hc := congrArg Finset.card hu_univ
    simp [hScard] at hc
  have hw_le3 : G.w u v ≤ 3 := by omega
  -- Quotient map q : Fin 10 → Fin 9 sending S ↦ 0 and Sᶜ ↦ 1..8
  let q : Fin 10 → Fin 9 := fun x =>
    if hx : x ∈ S then 0
    else
      let idx := (Sᶜ.orderIsoOfFin hScompl_card).symm ⟨x, mem_compl.mpr hx⟩
      ⟨idx.val + 1, by omega⟩
  have hq_S : ∀ x ∈ S, q x = 0 := fun x hx => by simp [q, hx]
  have hq_notS : ∀ x, x ∉ S → q x ≠ 0 := by
    intro x hx h0
    simp only [q, hx, ↓reduceDIte] at h0
    have hval := congrArg Fin.val h0
    dsimp only at hval
    omega
  have hq_surj : Function.Surjective q := by
    intro j
    by_cases hj : j.val = 0
    · exact ⟨u, by rw [hq_S u (by simp [S])]; exact Fin.ext hj.symm⟩
    · let idx : Fin 8 := ⟨j.val - 1, by omega⟩
      let x := (Sᶜ.orderIsoOfFin hScompl_card idx).val
      have hxC : x ∈ Sᶜ := (Sᶜ.orderIsoOfFin hScompl_card idx).property
      have hxnot : x ∉ S := mem_compl.mp hxC
      refine ⟨x, ?_⟩
      simp only [q, hxnot, ↓reduceDIte]
      have hsym : ((Sᶜ.orderIsoOfFin hScompl_card).symm ⟨x, hxC⟩).val = idx.val :=
        congrArg Fin.val ((Sᶜ.orderIsoOfFin hScompl_card).symm_apply_apply idx)
      exact Fin.ext (by dsimp only [idx] at hsym ⊢; omega)
  have hq_inj_off : ∀ x y, x ∉ S → y ∉ S → q x = q y → x = y := by
    intro x y hx hy heq
    simp only [q, hx, hy, ↓reduceDIte, Fin.mk.injEq] at heq
    have hidx : (Sᶜ.orderIsoOfFin hScompl_card).symm ⟨x, mem_compl.mpr hx⟩ =
        (Sᶜ.orderIsoOfFin hScompl_card).symm ⟨y, mem_compl.mpr hy⟩ :=
      Fin.ext (by omega)
    exact congrArg Subtype.val ((Sᶜ.orderIsoOfFin hScompl_card).symm.injective hidx)
  let fib : Fin 9 → Finset (Fin 10) := fun i => univ.filter (fun x => q x = i)
  have hfib0 : fib 0 = S := by
    ext x; simp only [fib, mem_filter, mem_univ, true_and]
    constructor
    · intro h; by_contra hx; exact hq_notS x hx h
    · exact hq_S x
  have hfib_sing : ∀ j : Fin 9, j ≠ 0 → ∃ y, y ∉ S ∧ fib j = {y} := by
    intro j hj
    obtain ⟨y, hy⟩ := hq_surj j
    have hyS : y ∉ S := fun h => hj (hy.symm.trans (hq_S y h))
    refine ⟨y, hyS, ?_⟩
    ext x; simp only [fib, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hx
      have hxS : x ∉ S := fun h => hj (hx.symm.trans (hq_S x h))
      exact hq_inj_off x y hxS hyS (hx.trans hy.symm)
    · rintro rfl; exact hy
  let G₁ : WG 9 := {
    w := fun i j => if i = j then 0 else ∑ x ∈ fib i, ∑ y ∈ fib j, G.w x y
    symm := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, Ne.symm hij, ↓reduceIte]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => G.symm x y
    diag := fun i => by simp
  }
  have hcut_G₁ : ∀ T : Finset (Fin 9),
      cut G₁ T = cut G (univ.filter fun x => q x ∈ T) := by
    intro T
    let U := univ.filter (fun x => q x ∈ T)
    unfold cut cross
    have hsum_G1 : ∑ i ∈ T, ∑ j ∈ Tᶜ, G₁.w i j =
        ∑ i ∈ T, ∑ j ∈ Tᶜ, ∑ x ∈ fib i, ∑ y ∈ fib j, G.w x y := by
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := fun h => (mem_compl.mp hj) (h ▸ hi)
      simp [G₁, hij]
    rw [hsum_G1]
    change _ = ∑ x ∈ U, ∑ y ∈ Uᶜ, G.w x y
    have hU_bi : U = T.biUnion fib := by ext x; simp [U, fib]
    have hUc_bi : Uᶜ = Tᶜ.biUnion fib := by ext x; simp [U, fib]
    have hdisj : ∀ A : Finset (Fin 9), (A : Set (Fin 9)).PairwiseDisjoint fib := by
      intro A i _ j _ hij; simp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x h1 h2; exact hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hUc_bi, hU_bi, Finset.sum_biUnion (hdisj T)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_biUnion (hdisj Tᶜ)]
  have hG₁_4 : Is4EC G₁ := by
    intro T hTne hTu
    rw [hcut_G₁ T]
    apply h4
    · obtain ⟨j, hj⟩ := hTne; obtain ⟨x, rfl⟩ := hq_surj j
      exact ⟨x, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    · intro hu; apply hTu; ext j; simp only [mem_univ, iff_true]
      obtain ⟨x, rfl⟩ := hq_surj j
      have hx : x ∈ univ.filter (fun x => q x ∈ T) := by rw [hu]; exact mem_univ x
      exact (mem_filter.mp hx).2
  have hdeg0 : deg G₁ 0 = cut G S := by
    rw [← cut_singleton, hcut_G₁ {0}]
    congr 1; ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => by by_contra hx; exact hq_notS x hx h, hq_S x⟩
  have hdeg_pos : ∀ j : Fin 9, j ≠ 0 → deg G₁ j = 5 := by
    intro j hj
    obtain ⟨y, _, hfy⟩ := hfib_sing j hj
    rw [← cut_singleton, hcut_G₁ {j}]
    have hfilt : (univ.filter fun x : Fin 10 => q x ∈ ({j} : Finset (Fin 9))) = {y} := by
      simpa [fib] using hfy
    rw [hfilt, cut_singleton, hreg y]
  have hO8 : (univ.filter fun j : Fin 9 => Odd (deg G₁ j)).card = 8 := by
    have heq : (univ.filter fun j : Fin 9 => Odd (deg G₁ j)) = (univ : Finset (Fin 9)).erase 0 := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
      by_cases hj : j = 0
      · subst hj; simp only [ne_eq, not_true_eq_false, iff_false]
        rw [hdeg0, hcutS_eq, ← Nat.not_even_iff_odd]
        exact fun h => h ⟨5 - G.w u v, by omega⟩
      · rw [hdeg_pos j hj]; exact ⟨fun _ => hj, fun _ => by decide⟩
    rw [heq, card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fin]
  -- Apply our already-proved 8-odd-vertex theorem to G₁!
  obtain ⟨f₁, hgood₁⟩ := exists_goodOri_eight_odd (totalW G₁) 9 G₁ le_rfl hG₁_4 hO8
  have hnet0 : netOut f₁ 0 = 0 := by
    apply (hgood₁.2 0).1
    rw [hdeg0, hcutS_eq]; exact ⟨5 - G.w u v, by omega⟩
  -- Distribute f₁ 0 (q w) across x ∈ {u, v} for each w ∉ S
  have hdist : ∀ w : Fin 10, w ∉ S →
      ∃ g : Fin 10 → ℤ,
        (∀ x ∈ S, |g x| ≤ (G.w x w : ℤ) ∧ (2 : ℤ) ∣ (G.w x w : ℤ) - g x) ∧
        ∑ x ∈ S, g x = f₁ 0 (q w) := by
    intro w hwS
    have hqne : q w ≠ 0 := hq_notS w hwS
    obtain ⟨w', _, hfw⟩ := hfib_sing (q w) hqne
    have hww' : w = w' := by
      have hmem : w ∈ fib (q w) := mem_filter.mpr ⟨mem_univ w, rfl⟩
      rw [hfw] at hmem; exact mem_singleton.mp hmem
    have hw_eq : G₁.w 0 (q w) = ∑ x ∈ S, G.w x w := by
      simp only [G₁, Ne.symm hqne, ↓reduceIte, hfib0, hfw, Finset.sum_singleton, ← hww']
    have hle := hgood₁.1.2.1 0 (q w)
    have hpar := hgood₁.1.2.2 0 (q w)
    rw [hw_eq] at hle hpar
    exact split_ori_sum S (fun x => G.w x w) (f₁ 0 (q w)) hle hpar
  let gOut : Fin 10 → Fin 10 → ℤ := fun x w =>
    if hwS : w ∉ S then Classical.choose (hdist w hwS) x else 0
  have hgOut_ok : ∀ w, ∀ hwS : w ∉ S, ∀ x ∈ S,
      |gOut x w| ≤ (G.w x w : ℤ) ∧ (2 : ℤ) ∣ (G.w x w : ℤ) - gOut x w := by
    intro w hwS x hx; simp only [gOut, hwS]
    exact (Classical.choose_spec (hdist w hwS)).1 x hx
  have hgOut_sum : ∀ w, ∀ hwS : w ∉ S, gOut u w + gOut v w = f₁ 0 (q w) := by
    intro w hwS
    have h := (Classical.choose_spec (hdist w hwS)).2
    rw [Finset.sum_pair huv] at h
    simpa [gOut, hwS] using h
  -- Sum of outflows from u and v into Sᶜ
  let a : ℤ := ∑ w ∈ Sᶜ, gOut u w
  let b : ℤ := ∑ w ∈ Sᶜ, gOut v w
  have hab : a + b = 0 := by
    have hsum : a + b = ∑ w ∈ Sᶜ, f₁ 0 (q w) := by
      dsimp only [a, b]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w hw => hgOut_sum w (mem_compl.mp hw)
    have hbij : ∑ w ∈ Sᶜ, f₁ 0 (q w) = ∑ j ∈ (univ : Finset (Fin 9)).erase 0, f₁ 0 j := by
      refine Finset.sum_bij (fun w _ => q w) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro w hw; exact mem_erase.mpr ⟨hq_notS w (mem_compl.mp hw), mem_univ _⟩
      · intro x hx y hy heq; exact hq_inj_off x y (mem_compl.mp hx) (mem_compl.mp hy) heq
      · intro j hj
        obtain ⟨y, hyS, hfy⟩ := hfib_sing j (mem_erase.mp hj).1
        have hyf : y ∈ fib j := hfy ▸ mem_singleton_self y
        exact ⟨y, mem_compl.mpr hyS, (mem_filter.mp hyf).2⟩
    have hf00 : f₁ 0 0 = 0 := by have := hgood₁.1.1 0 0; omega
    have htot : ∑ j ∈ (univ : Finset (Fin 9)).erase 0, f₁ 0 j = netOut f₁ 0 := by
      unfold netOut; rw [← Finset.sum_erase_add _ _ (mem_univ 0), hf00, add_zero]
    rw [hsum, hbij, htot, hnet0]
  have hu_cap : (∑ w ∈ Sᶜ, (G.w u w : ℤ)) = 5 - (G.w u v : ℤ) := by
    have h5 : (deg G u : ℤ) = 5 := by exact_mod_cast hreg u
    have hun : (univ : Finset (Fin 10)) = S ∪ Sᶜ := (union_compl S).symm
    have hsplit : deg G u = G.w u v + ∑ w ∈ Sᶜ, G.w u w := by
      unfold deg; rw [hun, Finset.sum_union disjoint_compl_right, show S = {u, v} from rfl,
          Finset.sum_pair huv, G.diag, zero_add]
    have hsplitZ : (deg G u : ℤ) = (G.w u v : ℤ) + ∑ w ∈ Sᶜ, (G.w u w : ℤ) := by
      exact_mod_cast hsplit
    omega
  have ha_le : |a| ≤ 5 - (G.w u v : ℤ) := by
    calc |a| ≤ ∑ w ∈ Sᶜ, |gOut u w| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w ∈ Sᶜ, (G.w u w : ℤ) :=
          Finset.sum_le_sum fun w hw => (hgOut_ok w (mem_compl.mp hw) u (by simp [S])).1
      _ = 5 - (G.w u v : ℤ) := hu_cap
  have ha_par : (2 : ℤ) ∣ (5 - (G.w u v : ℤ)) - a := by
    rw [← hu_cap]
    have hsub : (∑ w ∈ Sᶜ, (G.w u w : ℤ)) - a = ∑ w ∈ Sᶜ, ((G.w u w : ℤ) - gOut u w) := by
      dsimp only [a]; rw [Finset.sum_sub_distrib]
    rw [hsub]
    exact Finset.dvd_sum fun w hw => (hgOut_ok w (mem_compl.mp hw) u (by simp [S])).2
  -- Choose flow x across the parallel edge u → v so that a + x ∈ {-3, +3}
  let x : ℤ :=
    if G.w u v = 2 then (if a = 1 then 2 else if a = -1 then -2 else 0)
    else (if a = 2 then 1 else if a = -2 then -1 else 3)
  have hx_ok : |x| ≤ (G.w u v : ℤ) ∧ (2 : ℤ) ∣ (G.w u v : ℤ) - x ∧ (a + x = 3 ∨ a + x = -3) := by
    rw [abs_le] at ha_le
    obtain ⟨k, hk⟩ := ha_par
    by_cases hw2 : G.w u v = 2
    · simp only [x, hw2, ↓reduceIte]
      have ha_cases : a = 3 ∨ a = 1 ∨ a = -1 ∨ a = -3 := by omega
      rcases ha_cases with h | h | h | h <;> rw [h] <;> norm_num
    · have hw3 : G.w u v = 3 := by omega
      simp only [x, hw3]
      have ha_cases : a = 2 ∨ a = 0 ∨ a = -2 := by omega
      rcases ha_cases with h | h | h <;> rw [h] <;> norm_num
  -- Assemble full orientation f on Fin 10
  let f : Fin 10 → Fin 10 → ℤ := fun p r =>
    if p = u ∧ r = v then x
    else if p = v ∧ r = u then -x
    else if hp : p ∈ S then
      if hr : r ∈ S then 0 else gOut p r
    else
      if hr : r ∈ S then -gOut r p else f₁ (q p) (q r)
  have hf_ori : IsOri G f := by
    refine ⟨?_, ?_, ?_⟩
    · intro p r
      by_cases h1 : p = u ∧ r = v
      · obtain ⟨hp, hr⟩ := h1; subst p; subst r; simp [f, huv, Ne.symm huv]
      · by_cases h2 : p = v ∧ r = u
        · obtain ⟨hp, hr⟩ := h2; subst p; subst r; simp [f, huv, Ne.symm huv]
        · have h1' : ¬ (r = u ∧ p = v) := fun h => h2 ⟨h.2, h.1⟩
          have h2' : ¬ (r = v ∧ p = u) := fun h => h1 ⟨h.2, h.1⟩
          by_cases hp : p ∈ S
          · by_cases hr : r ∈ S
            · simp [f, h1, h2, h1', h2', hp, hr]
            · simp [f, h1, h2, h1', h2', hp, hr]
          · by_cases hr : r ∈ S
            · simp [f, h1, h2, h1', h2', hp, hr]
            · simp only [f, h1, h2, h1', h2', hp, hr, ↓reduceIte, ↓reduceDIte]
              exact hgood₁.1.1 (q p) (q r)
    · intro p r
      by_cases h1 : p = u ∧ r = v
      · obtain ⟨hp, hr⟩ := h1; subst p; subst r; simp [f, hx_ok.1]
      · by_cases h2 : p = v ∧ r = u
        · obtain ⟨hp, hr⟩ := h2; subst p; subst r; simp [f, Ne.symm huv, G.symm v u, hx_ok.1]
        · by_cases hp : p ∈ S
          · by_cases hr : r ∈ S
            · simp [f, h1, h2, hp, hr]
            · simp only [f, h1, h2, hp, hr, ↓reduceIte, ↓reduceDIte]
              exact (hgOut_ok r hr p hp).1
          · by_cases hr : r ∈ S
            · simp only [f, h1, h2, hp, hr, ↓reduceIte, ↓reduceDIte, abs_neg, G.symm p r]
              exact (hgOut_ok p hp r hr).1
            · simp only [f, h1, h2, hp, hr, ↓reduceIte, ↓reduceDIte]
              by_cases hpr : p = r
              · subst hpr
                have hf0 : f₁ (q p) (q p) = 0 := by have := hgood₁.1.1 (q p) (q p); omega
                simp [hf0]
              · have hqne : q p ≠ q r := fun h => hpr (hq_inj_off p r hp hr h)
                obtain ⟨p', _, hfp⟩ := hfib_sing (q p) (hq_notS p hp)
                obtain ⟨r', _, hfr⟩ := hfib_sing (q r) (hq_notS r hr)
                have hpp' : p = p' := by
                  have hm : p ∈ fib (q p) := mem_filter.mpr ⟨mem_univ p, rfl⟩
                  rw [hfp] at hm; exact mem_singleton.mp hm
                have hrr' : r = r' := by
                  have hm : r ∈ fib (q r) := mem_filter.mpr ⟨mem_univ r, rfl⟩
                  rw [hfr] at hm; exact mem_singleton.mp hm
                have hw' : G₁.w (q p) (q r) = G.w p r := by
                  simp only [G₁, hqne, ↓reduceIte, hfp, hfr, Finset.sum_singleton, ← hpp', ← hrr']
                have := hgood₁.1.2.1 (q p) (q r); rwa [hw'] at this
    · intro p r
      by_cases h1 : p = u ∧ r = v
      · obtain ⟨hp, hr⟩ := h1; subst p; subst r; simp [f, hx_ok.2.1]
      · by_cases h2 : p = v ∧ r = u
        · obtain ⟨hp, hr⟩ := h2; subst p; subst r
          simp only [f, Ne.symm huv, false_and, ↓reduceIte, and_self, G.symm v u]
          obtain ⟨k, hk⟩ := hx_ok.2.1; exact ⟨(G.w u v : ℤ) - k, by omega⟩
        · by_cases hp : p ∈ S
          · by_cases hr : r ∈ S
            · have hpr : p = r := by
                simp only [S, mem_insert, mem_singleton] at hp hr
                rcases hp with rfl | rfl <;> rcases hr with rfl | rfl
                · rfl
                · exact absurd ⟨rfl, rfl⟩ h1
                · exact absurd ⟨rfl, rfl⟩ h2
                · rfl
              subst hpr; simp [f, h1, h2, hp, G.diag]
            · simp only [f, h1, h2, hp, hr, ↓reduceIte, ↓reduceDIte]
              exact (hgOut_ok r hr p hp).2
          · by_cases hr : r ∈ S
            · simp only [f, h1, h2, hp, hr, ↓reduceIte, ↓reduceDIte, G.symm p r]
              obtain ⟨k, hk⟩ := (hgOut_ok p hp r hr).2
              exact ⟨(G.w r p : ℤ) - k, by omega⟩
            · simp only [f, h1, h2, hp, hr, ↓reduceIte, ↓reduceDIte]
              by_cases hpr : p = r
              · subst hpr
                have hf0 : f₁ (q p) (q p) = 0 := by have := hgood₁.1.1 (q p) (q p); omega
                simp [hf0, G.diag]
              · have hqne : q p ≠ q r := fun h => hpr (hq_inj_off p r hp hr h)
                obtain ⟨p', _, hfp⟩ := hfib_sing (q p) (hq_notS p hp)
                obtain ⟨r', _, hfr⟩ := hfib_sing (q r) (hq_notS r hr)
                have hpp' : p = p' := by
                  have hm : p ∈ fib (q p) := mem_filter.mpr ⟨mem_univ p, rfl⟩
                  rw [hfp] at hm; exact mem_singleton.mp hm
                have hrr' : r = r' := by
                  have hm : r ∈ fib (q r) := mem_filter.mpr ⟨mem_univ r, rfl⟩
                  rw [hfr] at hm; exact mem_singleton.mp hm
                have hw' : G₁.w (q p) (q r) = G.w p r := by
                  simp only [G₁, hqne, ↓reduceIte, hfp, hfr, Finset.sum_singleton, ← hpp', ← hrr']
                have := hgood₁.1.2.2 (q p) (q r); rwa [hw'] at this
  refine ⟨f, hf_ori, fun p => ?_⟩
  rw [hreg p]
  refine ⟨fun hev => absurd hev (by decide), fun _ => ?_⟩
  have hun : (univ : Finset (Fin 10)) = S ∪ Sᶜ := (union_compl S).symm
  by_cases hp : p ∈ S
  · simp only [S, mem_insert, mem_singleton] at hp
    rcases hp with hp | hp
    · rw [hp]
      have hnetu : netOut f u = a + x := by
        unfold netOut; rw [hun, Finset.sum_union disjoint_compl_right]
        have h1 : ∑ r ∈ S, f u r = x := by
          rw [show S = {u, v} from rfl, Finset.sum_pair huv]; simp [f, huv, S]
        have h2 : ∑ r ∈ Sᶜ, f u r = a := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrn : r ∉ S := mem_compl.mp hr
          have hrv : r ≠ v := fun h => hrn (by simp [S, h])
          have hru : r ≠ u := fun h => hrn (by simp [S, h])
          have huS : u ∈ S := by simp [S]
          simp [f, hrv, hru, huS, hrn]
        rw [h1, h2]; ring
      rw [hnetu]; exact hx_ok.2.2
    · rw [hp]
      have hnetv : netOut f v = b - x := by
        unfold netOut; rw [hun, Finset.sum_union disjoint_compl_right]
        have h1 : ∑ r ∈ S, f v r = -x := by
          rw [show S = {u, v} from rfl, Finset.sum_pair huv]; simp [f, huv, Ne.symm huv, S]
        have h2 : ∑ r ∈ Sᶜ, f v r = b := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrn : r ∉ S := mem_compl.mp hr
          have hru : r ≠ u := fun h => hrn (by simp [S, h])
          have hrv : r ≠ v := fun h => hrn (by simp [S, h])
          have hvS : v ∈ S := by simp [S]
          simp [f, hru, hrv, hvS, hrn]
        rw [h1, h2]; ring
      rw [hnetv]; rcases hx_ok.2.2 with h | h <;> [right; left] <;> omega
  · have hnetp : netOut f p = netOut f₁ (q p) := by
      unfold netOut; rw [hun, Finset.sum_union disjoint_compl_right]
      have hpu : p ≠ u := fun h => hp (by simp [S, h])
      have hpv : p ≠ v := fun h => hp (by simp [S, h])
      have huS : u ∈ S := by simp [S]
      have hvS : v ∈ S := by simp [S]
      have h1 : ∑ r ∈ S, f p r = f₁ (q p) 0 := by
        rw [show S = {u, v} from rfl, Finset.sum_pair huv]
        have hfpu : f p u = -gOut u p := by simp [f, hpu, hpv, hp, huS]
        have hfpv : f p v = -gOut v p := by simp [f, hpu, hpv, hp, hvS]
        rw [hfpu, hfpv, show -gOut u p + -gOut v p = -(gOut u p + gOut v p) by ring,
            hgOut_sum p hp, hgood₁.1.1 (q p) 0]
      have h2 : ∑ r ∈ Sᶜ, f p r = ∑ j ∈ (univ : Finset (Fin 9)).erase 0, f₁ (q p) j := by
        have hcon : ∑ r ∈ Sᶜ, f p r = ∑ r ∈ Sᶜ, f₁ (q p) (q r) :=
          Finset.sum_congr rfl fun r hr => by simp [f, hpu, hpv, hp, mem_compl.mp hr]
        rw [hcon]
        refine Finset.sum_bij (fun r _ => q r) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro r hr; exact mem_erase.mpr ⟨hq_notS r (mem_compl.mp hr), mem_univ _⟩
        · intro r1 hr1 r2 hr2 heq; exact hq_inj_off r1 r2 (mem_compl.mp hr1) (mem_compl.mp hr2) heq
        · intro j hj
          obtain ⟨y, hyS, hfy⟩ := hfib_sing j (mem_erase.mp hj).1
          have hyf : y ∈ fib j := hfy ▸ mem_singleton_self y
          exact ⟨y, mem_compl.mpr hyS, (mem_filter.mp hyf).2⟩
      rw [h1, h2, add_comm, Finset.sum_erase_add _ _ (mem_univ 0)]
    rw [hnetp]
    exact (hgood₁.2 (q p)).2 (by rw [hdeg_pos (q p) (hq_notS p hp)]; decide)

/- Simple 5-regular 10-vertex case: 15-line proof of a balanced bisection `X` with `intE X ≤ 8` -/

private def intE {n : ℕ} (G : WG n) (S : Finset (Fin n)) : ℕ :=
  ∑ x ∈ S, ∑ y ∈ S, G.w x y

private lemma cut_add_intE {n : ℕ} (G : WG n) (S : Finset (Fin n)) :
    cut G S + intE G S = ∑ x ∈ S, deg G x := by
  unfold cut cross intE deg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hun : (univ : Finset (Fin n)) = Sᶜ ∪ S := by rw [union_comm, union_compl]
  rw [← Finset.sum_union disjoint_compl_left, ← hun]

private lemma intE_le_simple {n : ℕ} (G : WG n) (hsimple : ∀ u v, G.w u v ≤ 1)
    (S : Finset (Fin n)) : intE G S ≤ S.card * (S.card - 1) := by
  unfold intE
  calc ∑ x ∈ S, ∑ y ∈ S, G.w x y
      = ∑ x ∈ S, ∑ y ∈ S.erase x, G.w x y := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [← Finset.sum_erase_add _ _ hx, G.diag x, add_zero]
    _ ≤ ∑ x ∈ S, ∑ _y ∈ S.erase x, 1 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hsimple x y
    _ = ∑ x ∈ S, (S.card - 1) := Finset.sum_congr rfl fun x hx => by
        simp [card_erase_of_mem hx]
    _ = S.card * (S.card - 1) := by simp

private lemma intE_union {n : ℕ} (G : WG n) {A B : Finset (Fin n)} (hdj : Disjoint A B) :
    intE G (A ∪ B) = intE G A + intE G B + 2 * cross G A B := by
  unfold intE cross
  rw [Finset.sum_union hdj]
  have h1 : ∑ x ∈ A, ∑ y ∈ A ∪ B, G.w x y =
      (∑ x ∈ A, ∑ y ∈ A, G.w x y) + ∑ x ∈ A, ∑ y ∈ B, G.w x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_union hdj
  have h2 : ∑ x ∈ B, ∑ y ∈ A ∪ B, G.w x y =
      (∑ x ∈ B, ∑ y ∈ A, G.w x y) + ∑ x ∈ B, ∑ y ∈ B, G.w x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_union hdj
  have hsym : ∑ x ∈ B, ∑ y ∈ A, G.w x y = ∑ x ∈ A, ∑ y ∈ B, G.w x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => G.symm y x
  rw [h1, h2, hsym]; omega

private lemma intE_insert {n : ℕ} (G : WG n) {x : Fin n} {A : Finset (Fin n)} (hx : x ∉ A) :
    intE G (insert x A) = intE G A + 2 * cross G {x} A := by
  have hdj : Disjoint ({x} : Finset (Fin n)) A := disjoint_singleton_left.mpr hx
  have hu : insert x A = {x} ∪ A := by simp
  rw [hu, intE_union G hdj]
  have h0 : intE G {x} = 0 := by simp [intE, G.diag]
  omega

private lemma intE_mono {n : ℕ} (G : WG n) {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    intE G A ≤ intE G B := by
  unfold intE
  calc ∑ x ∈ A, ∑ y ∈ A, G.w x y
      ≤ ∑ x ∈ A, ∑ y ∈ B, G.w x y :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset hAB
    _ ≤ ∑ x ∈ B, ∑ y ∈ B, G.w x y := Finset.sum_le_sum_of_subset hAB

private lemma cross_le_card_simple {n : ℕ} (G : WG n) (hsimple : ∀ u v, G.w u v ≤ 1)
    (x : Fin n) (A : Finset (Fin n)) : cross G {x} A ≤ A.card := by
  unfold cross; rw [Finset.sum_singleton]
  calc ∑ y ∈ A, G.w x y ≤ ∑ _y ∈ A, 1 := Finset.sum_le_sum fun y _ => hsimple x y
    _ = A.card := by simp

private lemma exists_balanced_small_intE (G : WG 10) (hsimple : ∀ u v, G.w u v ≤ 1)
    (hreg : ∀ v : Fin 10, deg G v = 5) :
    ∃ X : Finset (Fin 10), X.card = 5 ∧ intE G X ≤ 8 := by
  classical
  let v₀ : Fin 10 := 0
  let N : Finset (Fin 10) := univ.filter (fun u => 1 ≤ G.w v₀ u)
  have hv0_notN : v₀ ∉ N := by simp [N, G.diag]
  have hNcard : N.card = 5 := by
    have hsum : deg G v₀ = N.card := by
      unfold deg
      calc ∑ u : Fin 10, G.w v₀ u
          = ∑ u ∈ N, G.w v₀ u := by
            symm; refine Finset.sum_subset (subset_univ _) fun u _ hnu => ?_
            simp only [N, mem_filter, mem_univ, true_and, not_le] at hnu; omega
        _ = ∑ _u ∈ N, 1 := Finset.sum_congr rfl fun u hu => by
            have := (mem_filter.mp hu).2; have := hsimple v₀ u; omega
        _ = N.card := by simp
    rw [← hsum, hreg v₀]
  let R : Finset (Fin 10) := (insert v₀ N)ᶜ
  have hRcard : R.card = 4 := by
    rw [card_compl, Fintype.card_fin, card_insert_of_notMem hv0_notN, hNcard]
  have hv0_notR : v₀ ∉ R := by simp [R]
  have hdj_NR : Disjoint N R := by
    rw [Finset.disjoint_left]; intro x hxN hxR
    exact (mem_compl.mp hxR) (mem_insert_of_mem hxN)
  have hv0_R_zero : ∀ r ∈ R, G.w v₀ r = 0 := by
    intro r hr
    have hnot : r ∉ N := fun h => (mem_compl.mp hr) (mem_insert_of_mem h)
    simp only [N, mem_filter, mem_univ, true_and, not_le] at hnot; omega
  have hv0_N_one : ∀ u ∈ N, G.w v₀ u = 1 := fun u hu => by
    have := (mem_filter.mp hu).2; have := hsimple v₀ u; omega
  have hcross_v0_R : cross G {v₀} R = 0 := by
    unfold cross; rw [Finset.sum_singleton]
    exact Finset.sum_eq_zero fun r hr => hv0_R_zero r hr
  -- Case 1: intE G R ≤ 8 -> X = insert v₀ R!
  by_cases hR8 : intE G R ≤ 8
  · refine ⟨insert v₀ R, by rw [card_insert_of_notMem hv0_notR, hRcard], ?_⟩
    rw [intE_insert G hv0_notR, hcross_v0_R]; omega
  · -- intE G R is even and ≤ 4 * 3 = 12, so intE G R = 10 or intE G R = 12!
    have hR_le12 : intE G R ≤ 12 := by
      have := intE_le_simple G hsimple R; rw [hRcard] at this; exact this
    have hcutR_add : cut G R + intE G R = 20 := by
      have h := cut_add_intE G R
      have hsum : ∑ x ∈ R, deg G x = 20 := by
        rw [Finset.sum_congr rfl fun x _ => hreg x]; simp [hRcard]
      omega
    have hcutR_eq : cut G R = cross G R N := by
      have hRc : Rᶜ = {v₀} ∪ N := by rw [compl_compl, singleton_union]
      unfold cut; rw [hRc, cross_union_right G (disjoint_singleton_left.mpr hv0_notN)]
      have h0 : cross G R {v₀} = 0 := by
        rw [cross_symm]; exact hcross_v0_R
      omega
    have hR_even : Even (intE G R) := by
      have hsym : ∀ S : Finset (Fin 10), Even (intE G S) := by
        intro S
        have hlt : intE G S = 2 * ∑ x ∈ S, ∑ y ∈ S.filter (fun y => x < y), G.w x y := by
          have hpart : ∀ x ∈ S, ∑ y ∈ S, G.w x y =
              (∑ y ∈ S.filter (fun y => x < y), G.w x y) +
              (∑ y ∈ S.filter (fun y => y < x), G.w x y) := by
            intro x hx
            rw [← Finset.sum_erase_add _ _ hx, G.diag x, add_zero]
            have hdisj : Disjoint (S.filter fun y => x < y) (S.filter fun y => y < x) := by
              rw [Finset.disjoint_left]; intro y h1 h2
              have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
            have hun : S.erase x = (S.filter fun y => x < y) ∪ (S.filter fun y => y < x) := by
              ext y; simp only [mem_erase, mem_union, mem_filter]
              constructor
              · intro ⟨hyx, hyS⟩; rcases lt_or_gt_of_ne hyx with h | h
                · exact Or.inr ⟨hyS, h⟩
                · exact Or.inl ⟨hyS, h⟩
              · rintro (⟨hyS, h⟩ | ⟨hyS, h⟩) <;> exact ⟨by omega, hyS⟩
            rw [hun, Finset.sum_union hdisj]
          unfold intE
          rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib]
          have heq : ∑ x ∈ S, ∑ y ∈ S.filter (fun y => y < x), G.w x y =
              ∑ x ∈ S, ∑ y ∈ S.filter (fun y => x < y), G.w x y := by
            have h1 : ∀ x ∈ S, ∑ y ∈ S.filter (fun y => y < x), G.w x y =
                ∑ y ∈ S, if y < x then G.w x y else 0 := fun x _ => by rw [Finset.sum_filter]
            have h2 : ∀ x ∈ S, ∑ y ∈ S.filter (fun y => x < y), G.w x y =
                ∑ y ∈ S, if x < y then G.w x y else 0 := fun x _ => by rw [Finset.sum_filter]
            rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
              split_ifs <;> [exact G.symm x y; rfl]
          rw [heq, two_mul]
        exact ⟨_, by rw [hlt, two_mul]⟩
      exact hsym R
    -- Case 2: intE G R = 10 -> R has a non-edge {b, c}, drop a third vertex a ∈ R!
    by_cases hR10 : intE G R = 10
    · have hex_ne : ∃ b ∈ R, ∃ c ∈ R, b ≠ c ∧ G.w b c = 0 := by
        by_contra h
        push Not at h
        have h12 : intE G R = 12 := by
          unfold intE
          have hrow : ∀ x ∈ R, ∑ y ∈ R, G.w x y = 3 := by
            intro x hx
            rw [← Finset.sum_erase_add _ _ hx, G.diag x, add_zero]
            calc ∑ y ∈ R.erase x, G.w x y
                = ∑ _y ∈ R.erase x, 1 := Finset.sum_congr rfl fun y hy => by
                  have hne : x ≠ y := (mem_erase.mp hy).1.symm
                  have hpos := h x hx y (mem_erase.mp hy).2 hne
                  have hle := hsimple x y; omega
              _ = 3 := by simp [card_erase_of_mem hx, hRcard]
          rw [Finset.sum_congr rfl hrow]; simp [hRcard]
        omega
      obtain ⟨b, hbR, c, hcR, hbc, hwbc0⟩ := hex_ne
      have hrem_pos : 0 < (R \ {b, c}).card := by
        have hsub : ({b, c} : Finset (Fin 10)) ⊆ R := by
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        rw [card_sdiff_of_subset hsub, hRcard, card_pair hbc]; decide
      obtain ⟨a, ha_rem⟩ := card_pos.mp hrem_pos
      have haR : a ∈ R := (mem_sdiff.mp ha_rem).1
      have ha_ne : a ≠ b ∧ a ≠ c := by have := (mem_sdiff.mp ha_rem).2; simp at this; exact this
      let T := R.erase a
      have hTcard : T.card = 3 := by rw [card_erase_of_mem haR, hRcard]
      have hTsub : T ⊆ R := erase_subset a R
      have hbT : b ∈ T := mem_erase.mpr ⟨ha_ne.1.symm, hbR⟩
      have hcT : c ∈ T := mem_erase.mpr ⟨ha_ne.2.symm, hcR⟩
      have hTint : intE G T ≤ 4 := by
        -- T has 3 vertices and b ≠ c in T have G.w b c = 0 = G.w c b
        have hsum : intE G T + 2 ≤ 6 := by
          have hb_row : ∑ y ∈ T, G.w b y ≤ 1 := by
            rw [← Finset.sum_erase_add _ _ hbT, G.diag b, add_zero]
            have hcTe : c ∈ T.erase b := mem_erase.mpr ⟨hbc.symm, hcT⟩
            rw [← Finset.sum_erase_add _ _ hcTe, hwbc0, add_zero]
            calc ∑ y ∈ (T.erase b).erase c, G.w b y
                ≤ ∑ _y ∈ (T.erase b).erase c, 1 := Finset.sum_le_sum fun y _ => hsimple b y
              _ = 1 := by simp [card_erase_of_mem hcTe, card_erase_of_mem hbT, hTcard]
          have hc_row : ∑ y ∈ T, G.w c y ≤ 1 := by
            rw [← Finset.sum_erase_add _ _ hcT, G.diag c, add_zero]
            have hbTe : b ∈ T.erase c := mem_erase.mpr ⟨hbc, hbT⟩
            rw [← Finset.sum_erase_add _ _ hbTe, G.symm c b, hwbc0, add_zero]
            calc ∑ y ∈ (T.erase c).erase b, G.w c y
                ≤ ∑ _y ∈ (T.erase c).erase b, 1 := Finset.sum_le_sum fun y _ => hsimple c y
              _ = 1 := by simp [card_erase_of_mem hbTe, card_erase_of_mem hcT, hTcard]
          have hrest : ∀ x ∈ (T.erase b).erase c, ∑ y ∈ T, G.w x y ≤ 2 := by
            intro x hx
            have hxT : x ∈ T := mem_of_mem_erase (mem_of_mem_erase hx)
            rw [← Finset.sum_erase_add _ _ hxT, G.diag x, add_zero]
            calc ∑ y ∈ T.erase x, G.w x y ≤ ∑ _y ∈ T.erase x, 1 :=
                  Finset.sum_le_sum fun y _ => hsimple x y
              _ = 2 := by simp [card_erase_of_mem hxT, hTcard]
          unfold intE
          rw [← Finset.sum_erase_add _ _ hbT, ← Finset.sum_erase_add _ _ (mem_erase.mpr ⟨hbc.symm, hcT⟩)]
          have hcard1 : ((T.erase b).erase c).card = 1 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hbc.symm, hcT⟩), card_erase_of_mem hbT, hTcard]
          have hsum1 : ∑ x ∈ (T.erase b).erase c, ∑ y ∈ T, G.w x y ≤ 2 := by
            calc _ ≤ ∑ _x ∈ (T.erase b).erase c, 2 := Finset.sum_le_sum hrest
              _ = 2 := by simp [hcard1]
          omega
        omega
      -- Every non-edge in R besides {b,c} would drop intE G R below 10, so a has 3 neighbors in R!
      have ha_in_R : cross G {a} T = 3 := by
        have hR_split : intE G R = intE G T + 2 * cross G {a} T := by
          have := intE_insert G (notMem_erase a R)
          rwa [insert_erase haR] at this
        have hle3 := cross_le_card_simple G hsimple a T
        rw [hTcard] at hle3
        omega
      have ha_to_N : cross G {a} N = 2 := by
        have hdeg : deg G a = cross G {a} T + cross G {a} N := by
          have hun : (univ : Finset (Fin 10)) = insert a T ∪ insert v₀ N := by
            rw [insert_erase haR, union_comm]; exact (union_compl (insert v₀ N)).symm
          have hdj : Disjoint (insert a T) (insert v₀ N) := by
            rw [insert_erase haR]; exact disjoint_compl_left
          unfold deg cross
          rw [Finset.sum_singleton, Finset.sum_singleton, hun, Finset.sum_union hdj,
              Finset.sum_insert (notMem_erase a R), G.diag a, zero_add,
              Finset.sum_insert hv0_notN, G.symm a v₀, hv0_R_zero a haR, zero_add]
        have hda := hreg a
        omega
      have hT_to_N : cross G T N = 8 := by
        have hRN : cross G R N = 10 := by omega
        have hsplit : cross G R N = cross G {a} N + cross G T N := by
          have hR_eq : R = {a} ∪ T := by rw [← insert_eq, insert_erase haR]
          rw [hR_eq, cross_union_left G (disjoint_singleton_left.mpr (notMem_erase a R))]
        omega
      -- By pigeonhole (8 < 2 * 5), some u ∈ N has cross G {u} T ≤ 1!
      have hex_u : ∃ u ∈ N, cross G {u} T ≤ 1 := by
        by_contra h
        push Not at h
        have hge10 : 10 ≤ cross G N T := by
          have hsum : cross G N T = ∑ u ∈ N, cross G {u} T := by
            unfold cross; refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_singleton]
          rw [hsum]
          calc 10 = ∑ _u ∈ N, 2 := by simp [hNcard]
            _ ≤ ∑ u ∈ N, cross G {u} T := Finset.sum_le_sum fun u hu => h u hu
        rw [cross_symm] at hge10; omega
      obtain ⟨u, huN, huT⟩ := hex_u
      have hu_notT : u ∉ T := fun h => (Finset.disjoint_left.mp hdj_NR) huN (hTsub h)
      have hv0_notuT : v₀ ∉ insert u T := by
        simp only [mem_insert, not_or]
        exact ⟨fun h => hv0_notN (h ▸ huN), fun h => hv0_notR (hTsub h)⟩
      refine ⟨insert v₀ (insert u T), ?_, ?_⟩
      · rw [card_insert_of_notMem hv0_notuT, card_insert_of_notMem hu_notT, hTcard]
      · rw [intE_insert G hv0_notuT, intE_insert G hu_notT]
        have hcv0 : cross G {v₀} (insert u T) = 1 := by
          unfold cross; rw [Finset.sum_singleton, Finset.sum_insert hu_notT, hv0_N_one u huN]
          have h0 : ∑ r ∈ T, G.w v₀ r = 0 :=
            Finset.sum_eq_zero fun r hr => hv0_R_zero r (hTsub hr)
          omega
        omega
    · -- Case 3: intE G R = 12 -> cross G R N = 8!
      have hR12 : intE G R = 12 := by obtain ⟨k, hk⟩ := hR_even; omega
      have hNR8 : cross G N R = 8 := by rw [cross_symm, ← hcutR_eq]; omega
      by_cases hex0 : ∃ u ∈ N, cross G {u} R = 0
      · obtain ⟨u, huN, huR0⟩ := hex0
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ R.card by omega)
        have hu_notT : u ∉ T := fun h => (Finset.disjoint_left.mp hdj_NR) huN (hTsub h)
        have hv0_notuT : v₀ ∉ insert u T := by
          simp only [mem_insert, not_or]
          exact ⟨fun h => hv0_notN (h ▸ huN), fun h => hv0_notR (hTsub h)⟩
        refine ⟨insert v₀ (insert u T), ?_, ?_⟩
        · rw [card_insert_of_notMem hv0_notuT, card_insert_of_notMem hu_notT, hTcard]
        · rw [intE_insert G hv0_notuT, intE_insert G hu_notT]
          have hTint : intE G T ≤ 6 := by
            have := intE_le_simple G hsimple T; rw [hTcard] at this; exact this
          have huT0 : cross G {u} T = 0 := by
            have hle : cross G {u} T ≤ cross G {u} R := by
              unfold cross; rw [Finset.sum_singleton, Finset.sum_singleton]
              exact Finset.sum_le_sum_of_subset hTsub
            omega
          have hcv0 : cross G {v₀} (insert u T) = 1 := by
            unfold cross; rw [Finset.sum_singleton, Finset.sum_insert hu_notT, hv0_N_one u huN]
            have h0 : ∑ r ∈ T, G.w v₀ r = 0 :=
              Finset.sum_eq_zero fun r hr => hv0_R_zero r (hTsub hr)
            omega
          omega
      · push Not at hex0
        -- Every u ∈ N has cross G {u} R ≥ 1, and sum over 5 vertices is 8 -> ≥ 2 have cross = 1!
        let N1 := N.filter (fun u => cross G {u} R = 1)
        have hN1_ge2 : 2 ≤ N1.card := by
          by_contra hlt
          have hN1_le1 : N1.card ≤ 1 := by omega
          have hsum : cross G N R = (∑ u ∈ N1, cross G {u} R) + ∑ u ∈ N \ N1, cross G {u} R := by
            have hun : N = N1 ∪ (N \ N1) := (union_sdiff_of_subset (filter_subset _ _)).symm
            have h1 : cross G N R = ∑ u ∈ N, cross G {u} R := by
              unfold cross; exact Finset.sum_congr rfl fun u _ => (Finset.sum_singleton _ _).symm
            rw [h1]; conv_lhs => rw [hun]
            exact Finset.sum_union disjoint_sdiff
          have hsum1 : ∑ u ∈ N1, cross G {u} R = N1.card := by
            calc _ = ∑ _u ∈ N1, 1 := Finset.sum_congr rfl fun u hu => (mem_filter.mp hu).2
              _ = N1.card := by simp
          have hsum2 : 2 * (N \ N1).card ≤ ∑ u ∈ N \ N1, cross G {u} R := by
            calc 2 * (N \ N1).card = ∑ _u ∈ N \ N1, 2 := by simp [mul_comm]
              _ ≤ ∑ u ∈ N \ N1, cross G {u} R := Finset.sum_le_sum fun u hu => by
                have huN : u ∈ N := (mem_sdiff.mp hu).1
                have hne1 : cross G {u} R ≠ 1 := fun h =>
                  (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨huN, h⟩)
                have hpos := hex0 u huN
                omega
          have hsd : (N \ N1).card = 5 - N1.card := by
            rw [card_sdiff_of_subset (filter_subset _ _), hNcard]
          omega
        obtain ⟨u, hu1, w, hw1, huw⟩ := Finset.one_lt_card.mp (by omega : 1 < N1.card)
        have huN : u ∈ N := (mem_filter.mp hu1).1
        have hwN : w ∈ N := (mem_filter.mp hw1).1
        have hu_c1 : cross G {u} R = 1 := (mem_filter.mp hu1).2
        have hw_c1 : cross G {w} R = 1 := (mem_filter.mp hw1).2
        let Bad := R.filter (fun r => 1 ≤ G.w u r ∨ 1 ≤ G.w w r)
        have hBad_le2 : Bad.card ≤ 2 := by
          have hsub : Bad ⊆ R.filter (fun r => 1 ≤ G.w u r) ∪ R.filter (fun r => 1 ≤ G.w w r) := by
            intro r hr; simp only [Bad, mem_filter, mem_union] at hr ⊢
            rcases hr.2 with h | h <;> [exact Or.inl ⟨hr.1, h⟩; exact Or.inr ⟨hr.1, h⟩]
          have hcu : (R.filter fun r => 1 ≤ G.w u r).card ≤ 1 := by
            have hle : (R.filter fun r => 1 ≤ G.w u r).card ≤ cross G {u} R := by
              unfold cross; rw [Finset.sum_singleton]
              calc (R.filter fun r => 1 ≤ G.w u r).card
                  = ∑ _r ∈ R.filter (fun r => 1 ≤ G.w u r), 1 := by simp
                _ ≤ ∑ r ∈ R.filter (fun r => 1 ≤ G.w u r), G.w u r :=
                    Finset.sum_le_sum fun r hr => (mem_filter.mp hr).2
                _ ≤ ∑ r ∈ R, G.w u r := Finset.sum_le_sum_of_subset (filter_subset _ _)
            omega
          have hcw : (R.filter fun r => 1 ≤ G.w w r).card ≤ 1 := by
            have hle : (R.filter fun r => 1 ≤ G.w w r).card ≤ cross G {w} R := by
              unfold cross; rw [Finset.sum_singleton]
              calc (R.filter fun r => 1 ≤ G.w w r).card
                  = ∑ _r ∈ R.filter (fun r => 1 ≤ G.w w r), 1 := by simp
                _ ≤ ∑ r ∈ R.filter (fun r => 1 ≤ G.w w r), G.w w r :=
                    Finset.sum_le_sum fun r hr => (mem_filter.mp hr).2
                _ ≤ ∑ r ∈ R, G.w w r := Finset.sum_le_sum_of_subset (filter_subset _ _)
            omega
          exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
        have hGood_ge2 : 2 ≤ (R \ Bad).card := by
          have hBad_sub : Bad ⊆ R := filter_subset _ _
          rw [card_sdiff_of_subset hBad_sub, hRcard]; omega
        obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hGood_ge2
        have hDR : D ⊆ R := hDsub.trans sdiff_subset
        have hD_zero : ∀ r ∈ D, G.w u r = 0 ∧ G.w w r = 0 := by
          intro r hr
          have hnot : r ∉ Bad := (mem_sdiff.mp (hDsub hr)).2
          simp only [Bad, mem_filter, hDR hr, true_and, not_or, not_le] at hnot
          exact ⟨by omega, by omega⟩
        have hu_notD : u ∉ D := fun h => (Finset.disjoint_left.mp hdj_NR) huN (hDR h)
        have hw_notD : w ∉ D := fun h => (Finset.disjoint_left.mp hdj_NR) hwN (hDR h)
        have hdj_uw_D : Disjoint ({u, w} : Finset (Fin 10)) D := by
          rw [Finset.disjoint_left]; intro x hx hxD
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> [exact hu_notD hxD; exact hw_notD hxD]
        have hv0_not : v₀ ∉ ({u, w} : Finset (Fin 10)) ∪ D := by
          simp only [mem_union, mem_insert, mem_singleton, not_or]
          exact ⟨⟨fun h => hv0_notN (h ▸ huN), fun h => hv0_notN (h ▸ hwN)⟩,
            fun h => hv0_notR (hDR h)⟩
        refine ⟨insert v₀ ({u, w} ∪ D), ?_, ?_⟩
        · rw [card_insert_of_notMem hv0_not, card_union_of_disjoint hdj_uw_D,
              card_pair huw, hDcard]
        · rw [intE_insert G hv0_not, intE_union G hdj_uw_D]
          have h1 : intE G {u, w} ≤ 2 := by
            have := intE_le_simple G hsimple {u, w}; rw [card_pair huw] at this; exact this
          have h2 : intE G D ≤ 2 := by
            have := intE_le_simple G hsimple D; rw [hDcard] at this; exact this
          have h3 : cross G {u, w} D = 0 := by
            unfold cross; rw [Finset.sum_pair huw]
            have ha0 : ∑ r ∈ D, G.w u r = 0 := Finset.sum_eq_zero fun r hr => (hD_zero r hr).1
            have hb0 : ∑ r ∈ D, G.w w r = 0 := Finset.sum_eq_zero fun r hr => (hD_zero r hr).2
            omega
          have h4' : cross G {v₀} ({u, w} ∪ D) = 2 := by
            rw [cross_union_right G hdj_uw_D]
            have ha : cross G {v₀} {u, w} = 2 := by
              unfold cross; rw [Finset.sum_singleton, Finset.sum_pair huw,
                hv0_N_one u huN, hv0_N_one w hwN]
            have hb : cross G {v₀} D = 0 := by
              unfold cross; rw [Finset.sum_singleton]
              exact Finset.sum_eq_zero fun r hr => hv0_R_zero r (hDR hr)
            omega
          omega

private lemma five_reg_ten_simple_bisection (G : WG 10) (h4 : Is4EC G)
    (hsimple : ∀ u v, G.w u v ≤ 1) (hreg : ∀ v : Fin 10, deg G v = 5) :
    ∃ X : Finset (Fin 10), 2 * X.card = 10 ∧
      ∀ S : Finset (Fin 10), 2 ≤ S.card → 2 * S.card ≤ 10 →
        (cut G S : ℤ) < 3 * (S.card : ℤ) →
        3 * |2 * ((S ∩ X).card : ℤ) - (S.card : ℤ)| ≤ (cut G S : ℤ) := by
  classical
  obtain ⟨X, hX5, hXint⟩ := exists_balanced_small_intE G hsimple hreg
  have hXc5 : Xᶜ.card = 5 := by rw [card_compl, Fintype.card_fin, hX5]
  have hXc_int : intE G Xᶜ ≤ 8 := by
    have h1 := cut_add_intE G X
    have h2 := cut_add_intE G Xᶜ
    have hs1 : ∑ x ∈ X, deg G x = 25 := by
      rw [Finset.sum_congr rfl fun x _ => hreg x]; simp [hX5]
    have hs2 : ∑ x ∈ Xᶜ, deg G x = 25 := by
      rw [Finset.sum_congr rfl fun x _ => hreg x]; simp [hXc5]
    rw [cut_compl G X] at h2
    omega
  refine ⟨X, by omega, fun S hS2 hS5 hlt => ?_⟩
  have hcut_int : cut G S + intE G S = 5 * S.card := by
    have h := cut_add_intE G S
    have hs : ∑ x ∈ S, deg G x = 5 * S.card := by
      rw [Finset.sum_congr rfl fun x _ => hreg x]; simp [mul_comm]
    omega
  have hS_le5 : S.card ≤ 5 := by omega
  have hSX_le : (S ∩ X).card ≤ S.card := card_le_card inter_subset_left
  interval_cases hSc : S.card
  · have := intE_le_simple G hsimple S; rw [hSc] at this; omega
  · have := intE_le_simple G hsimple S; rw [hSc] at this; omega
  · have hcut8 : 8 ≤ cut G S := by
      have := intE_le_simple G hsimple S; rw [hSc] at this; omega
    by_cases hk4 : (S ∩ X).card = 4
    · have hSX : S ⊆ X := by
        have hEq : S ∩ X = S := Finset.eq_of_subset_of_card_le inter_subset_left (by omega)
        intro x hx; rw [← hEq] at hx; exact (mem_inter.mp hx).2
      have := intE_mono G hSX; omega
    · by_cases hk0 : (S ∩ X).card = 0
      · have hSXc : S ⊆ Xᶜ := by
          intro x hx; refine mem_compl.mpr fun hxX => ?_
          have hmem : x ∈ S ∩ X := mem_inter.mpr ⟨hx, hxX⟩
          rw [card_eq_zero.mp hk0] at hmem; exact notMem_empty _ hmem
        have := intE_mono G hSXc; omega
      · have habs : |2 * ((S ∩ X).card : ℤ) - ((4 : ℕ) : ℤ)| ≤ 2 := by rw [abs_le]; omega
        omega
  · have hcut4 : 4 ≤ cut G S := by
      apply h4 S (card_pos.mp (by omega))
      intro hu; have := congrArg Finset.card hu; simp [hSc] at this
    by_cases hk5 : (S ∩ X).card = 5
    · have hEq : S = X := by
        have h1 : S ∩ X = S := Finset.eq_of_subset_of_card_le inter_subset_left (by omega)
        have h2 : S ∩ X = X := Finset.eq_of_subset_of_card_le inter_subset_right (by omega)
        exact h1.symm.trans h2
      subst hEq; omega
    · by_cases hk0 : (S ∩ X).card = 0
      · have hSXc : S ⊆ Xᶜ := by
          intro x hx; refine mem_compl.mpr fun hxX => ?_
          have hmem : x ∈ S ∩ X := mem_inter.mpr ⟨hx, hxX⟩
          rw [card_eq_zero.mp hk0] at hmem; exact notMem_empty _ hmem
        have hEq : S = Xᶜ := Finset.eq_of_subset_of_card_le hSXc (by omega)
        subst hEq; omega
      · by_cases hk4 : (S ∩ X).card = 4
        · have hsd : (S \ (S ∩ X)).card = 1 := by
            rw [card_sdiff_of_subset inter_subset_left, hSc, hk4]
          obtain ⟨b, hbEq⟩ := Finset.card_eq_one.mp hsd
          have hb_not : b ∉ S ∩ X := by
            have : b ∈ S \ (S ∩ X) := by rw [hbEq]; simp
            exact (mem_sdiff.mp this).2
          have hS_eq : S = insert b (S ∩ X) := by
            have hu : (S ∩ X) ∪ (S \ (S ∩ X)) = S := union_sdiff_of_subset inter_subset_left
            rw [hbEq, union_comm, singleton_union] at hu; exact hu.symm
          have hint_le : intE G S ≤ 16 := by
            rw [hS_eq, intE_insert G hb_not]
            have h1 : intE G (S ∩ X) ≤ intE G X := intE_mono G inter_subset_right
            have h2 : cross G {b} (S ∩ X) ≤ 4 := by
              have := cross_le_card_simple G hsimple b (S ∩ X); omega
            omega
          have habs : |2 * ((S ∩ X).card : ℤ) - ((5 : ℕ) : ℤ)| = 3 := by rw [hk4]; norm_num
          rw [habs]; omega
        · by_cases hk1 : (S ∩ X).card = 1
          · have hSXc_card : (S ∩ Xᶜ).card = 4 := by
              have hpart : (S ∩ X) ∪ (S ∩ Xᶜ) = S := by
                ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
              have hdj : Disjoint (S ∩ X) (S ∩ Xᶜ) := by
                rw [Finset.disjoint_left]; intro x h1 h2
                exact (mem_compl.mp (mem_inter.mp h2).2) (mem_inter.mp h1).2
              have hc := congrArg Finset.card hpart
              rw [card_union_of_disjoint hdj, hk1, hSc] at hc; omega
            have hsd : (S \ (S ∩ Xᶜ)).card = 1 := by
              rw [card_sdiff_of_subset inter_subset_left, hSc, hSXc_card]
            obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp hsd
            have ha_not : a ∉ S ∩ Xᶜ := by
              have : a ∈ S \ (S ∩ Xᶜ) := by rw [haEq]; simp
              exact (mem_sdiff.mp this).2
            have hS_eq : S = insert a (S ∩ Xᶜ) := by
              have hu : (S ∩ Xᶜ) ∪ (S \ (S ∩ Xᶜ)) = S := union_sdiff_of_subset inter_subset_left
              rw [haEq, union_comm, singleton_union] at hu; exact hu.symm
            have hint_le : intE G S ≤ 16 := by
              rw [hS_eq, intE_insert G ha_not]
              have h1 : intE G (S ∩ Xᶜ) ≤ intE G Xᶜ := intE_mono G inter_subset_right
              have h2 : cross G {a} (S ∩ Xᶜ) ≤ 4 := by
                have := cross_le_card_simple G hsimple a (S ∩ Xᶜ); omega
              omega
            have habs : |2 * ((S ∩ X).card : ℤ) - ((5 : ℕ) : ℤ)| = 3 := by rw [hk1]; norm_num
            rw [habs]; omega
          · have habs : |2 * ((S ∩ X).card : ℤ) - ((5 : ℕ) : ℤ)| ≤ 1 := by rw [abs_le]; omega
            omega

private lemma main_ten_odd
    (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V)
    (hV10 : Fintype.card V ≤ 10)
    (h4 : OMA.S_opg_3_flow_conjecture.EdgeConnected tail head 4)
    (hloop : ∀ e : E, tail e ≠ head e)
    (K : Finset V → ℤ) (O : Finset V)
    (hK : ∀ S, K S = ((univ.filter (fun e => ¬ (tail e ∈ S ↔ head e ∈ S))).card : ℤ))
    (hO : ∀ v, v ∈ O ↔ ¬ (2 : ℤ) ∣ K {v})
    (hO10 : 10 ≤ O.card) :
    ∃ X ⊆ O, 2 * X.card = O.card ∧
      ∀ S : Finset V, 2 ≤ (S ∩ O).card → 2 * (S ∩ O).card ≤ O.card →
        K S < 3 * ((S ∩ O).card : ℤ) →
        3 * |2 * ((S ∩ X).card : ℤ) - (S ∩ O).card| ≤ K S := by
  classical
  have hcardV : Fintype.card V = 10 := by
    have hle : O.card ≤ Fintype.card V := card_le_univ O
    omega
  have hOcard : O.card = 10 := by
    have hle : O.card ≤ Fintype.card V := card_le_univ O
    omega
  have hOuniv : O = univ := Finset.eq_univ_of_card O (by rw [hOcard, hcardV])
  let eV : V ≃ Fin 10 := Fintype.equivFinOfCardEq hcardV
  let G : WG 10 := {
    w := fun u v =>
      (univ.filter fun e : E =>
        (eV (tail e) = u ∧ eV (head e) = v) ∨ (eV (tail e) = v ∧ eV (head e) = u)).card
    symm := fun u v => by
      congr 1; ext e; simp only [mem_filter, mem_univ, true_and]; tauto
    diag := fun u => by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro e _
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hloop e (eV.injective (h1.trans h2.symm))
      · exact hloop e (eV.injective (h1.trans h2.symm))
  }
  have hcut_eq : ∀ S : Finset (Fin 10),
      (cut G S : ℤ) = K (S.map eV.symm.toEmbedding) := by
    intro S
    let SV := S.map eV.symm.toEmbedding
    rw [hK SV]
    norm_cast
    unfold cut cross
    have hdisj_pair : ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ ≠ u₂ →
        Disjoint (univ.filter fun e : E => eV (tail e) = u₁ ∧ eV (head e) ∈ Sᶜ ∨
                                           eV (head e) = u₁ ∧ eV (tail e) ∈ Sᶜ)
                 (univ.filter fun e : E => eV (tail e) = u₂ ∧ eV (head e) ∈ Sᶜ ∨
                                           eV (head e) = u₂ ∧ eV (tail e) ∈ Sᶜ) := by
      intro u₁ hu₁ u₂ hu₂ hne
      rw [Finset.disjoint_left]; intro e he1 he2
      have h1 := (mem_filter.mp he1).2
      have h2 := (mem_filter.mp he2).2
      rcases h1 with ⟨ht1, hh1⟩ | ⟨hh1, ht1⟩ <;> rcases h2 with ⟨ht2, hh2⟩ | ⟨hh2, ht2⟩
      · exact hne (ht1.symm.trans ht2)
      · exact (mem_compl.mp ht2) (ht1 ▸ hu₁)
      · exact (mem_compl.mp hh2) (hh1 ▸ hu₁)
      · exact hne (hh1.symm.trans hh2)
    have hpart_inner : ∀ u ∈ S,
        ∑ v ∈ Sᶜ, G.w u v =
          (univ.filter fun e : E => (eV (tail e) = u ∧ eV (head e) ∈ Sᶜ) ∨
                                    (eV (head e) = u ∧ eV (tail e) ∈ Sᶜ)).card := by
      intro u hu
      let P : Fin 10 → Finset E := fun v =>
        univ.filter fun e : E =>
          (eV (tail e) = u ∧ eV (head e) = v) ∨ (eV (tail e) = v ∧ eV (head e) = u)
      have hdisj : ((Sᶜ : Finset (Fin 10)) : Set (Fin 10)).PairwiseDisjoint P := by
        intro v₁ hv₁ v₂ hv₂ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]; intro e he1 he2
        have h1 := (mem_filter.mp he1).2
        have h2 := (mem_filter.mp he2).2
        rcases h1 with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rcases h2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
        · exact hne (hh1.symm.trans hh2)
        · exact (mem_compl.mp hv₂) (ht2 ▸ ht1 ▸ hu)
        · exact (mem_compl.mp hv₁) (ht1 ▸ ht2 ▸ hu)
        · exact hne (ht1.symm.trans ht2)
      have hunion : Sᶜ.biUnion P = univ.filter fun e : E =>
          (eV (tail e) = u ∧ eV (head e) ∈ Sᶜ) ∨ (eV (head e) = u ∧ eV (tail e) ∈ Sᶜ) := by
        ext e; simp only [mem_biUnion, P, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨v, hv, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
          · exact Or.inl ⟨ht, hh ▸ hv⟩
          · exact Or.inr ⟨hh, ht ▸ hv⟩
        · rintro (⟨ht, hh⟩ | ⟨hh, ht⟩)
          · exact ⟨eV (head e), hh, Or.inl ⟨ht, rfl⟩⟩
          · exact ⟨eV (tail e), ht, Or.inr ⟨rfl, hh⟩⟩
      rw [← hunion, Finset.card_biUnion hdisj]
    rw [Finset.sum_congr rfl hpart_inner]
    let Q : Fin 10 → Finset E := fun u =>
      univ.filter fun e : E =>
        (eV (tail e) = u ∧ eV (head e) ∈ Sᶜ) ∨ (eV (head e) = u ∧ eV (tail e) ∈ Sᶜ)
    have hdisjQ : (S : Set (Fin 10)).PairwiseDisjoint Q := fun u₁ hu₁ u₂ hu₂ hne =>
      hdisj_pair u₁ hu₁ u₂ hu₂ hne
    rw [← Finset.card_biUnion hdisjQ]
    congr 1
    ext e
    simp only [mem_biUnion, Q, mem_filter, mem_univ, true_and, mem_compl, SV, mem_map,
      Equiv.coe_toEmbedding]
    have hmem_iff : ∀ x : V, (∃ a ∈ S, eV.symm a = x) ↔ eV x ∈ S := fun x => by
      constructor
      · rintro ⟨a, ha, rfl⟩; simpa using ha
      · intro hx; exact ⟨eV x, hx, eV.symm_apply_apply x⟩
    rw [hmem_iff (tail e), hmem_iff (head e)]
    constructor
    · rintro ⟨u, hu, ⟨ht, hh⟩ | ⟨hh, ht⟩⟩
      · rw [ht]; intro hiff; exact hh (hiff.mp hu)
      · rw [hh]; intro hiff; exact ht (hiff.mpr hu)
    · intro hne
      by_cases ht : eV (tail e) ∈ S
      · have hh : eV (head e) ∉ S := fun hh => hne ⟨fun _ => hh, fun _ => ht⟩
        exact ⟨eV (tail e), ht, Or.inl ⟨rfl, hh⟩⟩
      · have hh : eV (head e) ∈ S := by
          by_contra hh; exact hne ⟨fun h => absurd h ht, fun h => absurd h hh⟩
        exact ⟨eV (head e), hh, Or.inr ⟨rfl, ht⟩⟩
  have hG4 : Is4EC G := by
    intro S hSne hSu
    have hEq := hcut_eq S
    rw [hK (S.map eV.symm.toEmbedding)] at hEq
    have hmap_ne : (S.map eV.symm.toEmbedding).Nonempty := hSne.map
    have hmap_nu : S.map eV.symm.toEmbedding ≠ univ := by
      intro hu; apply hSu; ext i; simp only [mem_univ, iff_true]
      have : eV.symm i ∈ S.map eV.symm.toEmbedding := hu ▸ mem_univ _
      simpa using this
    have hge := edgeConnected_cut_ge tail head 4 h4 _ hmap_ne hmap_nu
    omega
  have hOddG : ∀ u : Fin 10, Odd (deg G u) := by
    intro u
    have hmem : eV.symm u ∈ O := by rw [hOuniv]; exact mem_univ _
    have hnot := (hO (eV.symm u)).mp hmem
    have hc := hcut_eq {u}
    rw [cut_singleton] at hc
    have hmap : ({u} : Finset (Fin 10)).map eV.symm.toEmbedding = {eV.symm u} := by simp
    rw [hmap] at hc
    rw [← hc] at hnot
    rw [← Nat.not_even_iff_odd]
    rintro ⟨k, hk⟩
    exact hnot ⟨k, by omega⟩
  obtain ⟨G₀, hG₀_4, hG₀_reg, hG₀_le⟩ :=
    reduce_ten_odd_to_five_reg (totalW G) G le_rfl hG4 hOddG
  have hbisect : ∃ X₀ : Finset (Fin 10), 2 * X₀.card = 10 ∧
      ∀ S : Finset (Fin 10), 2 ≤ S.card → 2 * S.card ≤ 10 →
        (cut G₀ S : ℤ) < 3 * (S.card : ℤ) →
        3 * |2 * ((S ∩ X₀).card : ℤ) - (S.card : ℤ)| ≤ (cut G₀ S : ℤ) := by
    by_cases hpar : ∃ u v : Fin 10, u ≠ v ∧ 2 ≤ G₀.w u v
    · obtain ⟨u, v, huv, hw⟩ := hpar
      obtain ⟨f, hgood⟩ := five_reg_ten_digon_ori G₀ hG₀_4 hG₀_reg u v huv hw
      obtain ⟨X₀, _, h2X₀, hbound⟩ := ori_implies_bisection G₀ f hgood
      have hOG : (univ.filter fun u : Fin 10 => Odd (deg G₀ u)) = univ := by
        ext x; simp only [mem_filter, mem_univ, true_and, iff_true, hG₀_reg x]; decide
      rw [hOG, card_univ, Fintype.card_fin] at h2X₀
      refine ⟨X₀, h2X₀, fun S _ _ _ => ?_⟩
      have hb := (hbound S).1
      rw [hOG, inter_univ] at hb
      exact hb
    · push Not at hpar
      have hsimple : ∀ u v : Fin 10, G₀.w u v ≤ 1 := by
        intro u v; by_cases huv : u = v
        · subst huv; rw [G₀.diag]; omega
        · have := hpar u v huv; omega
      exact five_reg_ten_simple_bisection G₀ hG₀_4 hsimple hG₀_reg
  obtain ⟨X₀, h2X₀, hbound₀⟩ := hbisect
  let X := X₀.map eV.symm.toEmbedding
  refine ⟨X, by rw [hOuniv]; exact subset_univ _, ?_, ?_⟩
  · rw [hOuniv, card_univ, hcardV, card_map]; exact h2X₀
  · intro S hS2 hS5 hlt
    rw [hOuniv, inter_univ] at hS2 hS5 hlt ⊢
    let S₀ := S.map eV.toEmbedding
    have hS0_map : S₀.map eV.symm.toEmbedding = S := by ext x; simp [S₀]
    have hS0_card : S₀.card = S.card := by simp [S₀]
    have hSX : (S ∩ X).card = (S₀ ∩ X₀).card := by
      have : (S₀ ∩ X₀).map eV.symm.toEmbedding = S ∩ X := by ext x; simp [S₀, X]
      rw [← this, card_map]
    have hcutS : (cut G S₀ : ℤ) = K S := by rw [hcut_eq S₀, hS0_map]
    have hle_cut : (cut G₀ S₀ : ℤ) ≤ (cut G S₀ : ℤ) := by exact_mod_cast hG₀_le S₀
    rw [hSX, ← hS0_card, ← hcutS]
    have hS5' : 2 * S₀.card ≤ 10 := by
      rw [card_univ, hcardV] at hS5; rw [hS0_card]; exact hS5
    have hlt0 : (cut G₀ S₀ : ℤ) < 3 * (S₀.card : ℤ) := by
      rw [← hS0_card, ← hcutS] at hlt; omega
    exact (hbound₀ S₀ (by omega) hS5' hlt0).trans hle_cut

end ThreeFlowTenOdd

theorem OMA.solution : OMA.R_opg_3_flow_conjecture_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro V E _ _ _ tail head hV10 _ h4 _ hloop _ K O hK hO hO10
  exact ThreeFlowTenOdd.main_ten_odd V E tail head hV10 h4 hloop K O hK hO hO10
