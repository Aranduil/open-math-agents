import OMAStatements.S_g_conforti_cornuejols
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Conforti–Cornuéjols: the 0/1 capacities are free; what is open is capacity ≥ 2

MFMC asks, for every capacity `c : Fin n → ℕ`, for an integral flow and a cover of
equal value.  This reduction separates the capacities by size.

**Every `c` with values in `{0, 1}` is PROVED here from the packing hypothesis.**
Let `U` be the set of capacity-`0` elements and take the deletion minor
`minor F U ∅`.  Because `F` is a clutter, that minor is exactly the set of edges of
`F` disjoint from `U`, so it is proper and, by hypothesis, it packs: there are
pairwise disjoint edges `P` and a cover `S` of the minor with `|P| = |S|`.  The
cover of `F` is `S ∪ U`.  Edges meeting `U` are hit by `U`, all others lie in the
minor and are hit by `S`.  Its cost is `|S \ U|`, since capacity is `0` on `U` and
`1` elsewhere.  Since `|S \ U| ≤ |S| = |P|`, take any `Q ⊆ P` with exactly
`|S \ U|` edges and put one unit of flow on each.  This flow is feasible:
disjointness gives load at most `1` everywhere, and load `0` on `U` because the
edges avoid `U`.  Its value equals the cost of the cover.

What remains is the genuinely non-trivial capacities, `c x ≥ 2` for some `x`.
These are the ones that force the replicated clutter, which is where the
conjecture lives: packing is not known to be preserved under replicating an
element.  They are split by size of the ground set:

* `H1` — ground sets with `n ≤ 10`.  Known: the conjecture is verified up to ten
  elements (Abdi–Schwarcz, 2026), so this is a formalisation target.
* `H2` — ground sets with `n > 10`.  Open.

References: G. Cornuéjols, *Combinatorial Optimization: Packing and Covering*
(SIAM, 2001); A. Abdi and Schwarcz, verification to ten elements (2026).
-/

namespace OMA.R_g_conforti_cornuejols_R1

open OMA.S_g_conforti_cornuejols Finset

/-- The packing property: every proper minor packs. -/
private def PackingProp {n : ℕ} (F : Family n) : Prop :=
  ∀ U V, Disjoint U V → properEdges (minor F U V) → packs (minor F U V)

/-- The MFMC condition for one capacity vector. -/
private def MFMCAt {n : ℕ} (F : Family n) (c : Fin n → ℕ) : Prop :=
  ∃ (y : Finset (Fin n) → ℕ) (S : Finset (Fin n)),
    hits F S ∧ (∀ x, (∑ E ∈ F.filter (fun E => x ∈ E), y E) ≤ c x) ∧
    (∑ E ∈ F, y E) = ∑ x ∈ S, c x

private lemma mem_deletion {n : ℕ} (F : Family n) (hF : clutter F)
    (U : Finset (Fin n)) (E : Finset (Fin n)) :
    E ∈ minor F U ∅ ↔ E ∈ F ∧ Disjoint E U := by
  constructor
  · intro hE
    simp only [minor, Finset.mem_filter, Finset.mem_image, Finset.sdiff_empty] at hE
    obtain ⟨⟨E', ⟨hE'F, hE'U⟩, rfl⟩, _⟩ := hE
    exact ⟨hE'F, hE'U⟩
  · rintro ⟨hEF, hEU⟩
    simp only [minor, Finset.mem_filter, Finset.mem_image, Finset.sdiff_empty]
    refine ⟨⟨E, ⟨hEF, hEU⟩, rfl⟩, ?_⟩
    intro D hD hDE
    obtain ⟨D', ⟨hD'F, _⟩, rfl⟩ := hD
    exact hF.2 D' hD'F E hEF hDE

private lemma zero_one_case {n : ℕ} (F : Family n) (hF : clutter F)
    (hpack : PackingProp F) (c : Fin n → ℕ) (hc : ∀ x, c x ≤ 1) : MFMCAt F c := by
  classical
  set U : Finset (Fin n) := Finset.univ.filter (fun x => c x = 0) with hU
  have hmem := mem_deletion F hF U
  have hprop : properEdges (minor F U ∅) := fun E hE => hF.1 E ((hmem E).mp hE).1
  obtain ⟨P, S, hPsub, hPdisj, hS, hcard⟩ :=
    hpack U ∅ (Finset.disjoint_empty_right U) hprop
  have hle : (S \ U).card ≤ P.card := by
    rw [hcard]; exact Finset.card_le_card Finset.sdiff_subset
  obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq hle
  have hQF : Q ⊆ F := fun E hE => ((hmem E).mp (hPsub (hQP hE))).1
  have hQU : ∀ E ∈ Q, Disjoint E U := fun E hE => ((hmem E).mp (hPsub (hQP hE))).2
  refine ⟨fun E => if E ∈ Q then 1 else 0, S ∪ U, ?_, ?_, ?_⟩
  · intro E hEF
    by_cases hEU : Disjoint E U
    · obtain ⟨x, hx, hxS⟩ := hS E ((hmem E).mpr ⟨hEF, hEU⟩)
      exact ⟨x, hx, Finset.mem_union_left _ hxS⟩
    · rw [Finset.not_disjoint_iff] at hEU
      obtain ⟨x, hxE, hxU⟩ := hEU
      exact ⟨x, hxE, Finset.mem_union_right _ hxU⟩
  · intro x
    rw [← Finset.card_filter]
    try simp only [Nat.cast_id]
    by_cases hx0 : c x = 0
    · have hxU : x ∈ U := by simp [hU, hx0]
      rw [hx0, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro E hE hEQ
      have hxE : x ∈ E := (Finset.mem_filter.mp hE).2
      exact Finset.disjoint_left.mp (hQU E hEQ) hxE hxU
    · have hx1 : c x = 1 := by have := hc x; omega
      rw [hx1, Finset.card_le_one]
      intro E hE D hD
      simp only [Finset.mem_filter] at hE hD
      by_contra hne
      exact Finset.disjoint_left.mp (hPdisj E (hQP hE.2) D (hQP hD.2) hne) hE.1.2 hD.1.2
  · rw [← Finset.card_filter]
    try simp only [Nat.cast_id]
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hQF, hQcard]
    rw [← Finset.sdiff_union_self_eq_union,
      Finset.sum_union Finset.sdiff_disjoint]
    have hU0 : ∑ x ∈ U, c x = 0 :=
      Finset.sum_eq_zero (fun x hx => (Finset.mem_filter.mp hx).2)
    have hS1 : ∑ x ∈ S \ U, c x = ∑ x ∈ S \ U, 1 := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hxU : x ∉ U := (Finset.mem_sdiff.mp hx).2
      have : c x ≠ 0 := fun h => hxU (by simp [hU, h])
      have := hc x
      omega
    rw [hU0, hS1, add_zero]
    simp

/-- **Capacities with a value at least 2, small ground sets.**  Known (verified to
ten elements). -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 10 → ∀ F : Family n, clutter F → PackingProp F →
    ∀ c : Fin n → ℕ, (∃ x, 2 ≤ c x) → MFMCAt F c

/-- **Capacities with a value at least 2, large ground sets.**  Open. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 < n → ∀ F : Family n, clutter F → PackingProp F →
    ∀ c : Fin n → ℕ, (∃ x, 2 ≤ c x) → MFMCAt F c

theorem main : H1 → H2 → type_of% @OMA.S_g_conforti_cornuejols.main := by
  intro h1 h2 n F hF hpack c
  by_cases hc : ∃ x, 2 ≤ c x
  · rcases le_or_gt n 10 with hn | hn
    · exact h1 n hn F hF hpack c hc
    · exact h2 n hn F hF hpack c hc
  · push_neg at hc
    exact zero_one_case F hF hpack c (fun x => by have := hc x; omega)

end OMA.R_g_conforti_cornuejols_R1
