import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R2
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-
# Reduction Erdos128.erdos_128.R3.H1.R1.H2.R1.H1.R2.H1.R1

Sharpens the sub-Petersen 3-colorable half-covering core
(`Erdos128.erdos_128.R3.H1.R1.H2.R1.H1.R2.H1`, where `3n^2/25 < e(G) <= 3n^2/20`)
via five unconditional all-finite-n theorems proved directly in Lean 4:
1. Sub-Petersen color-class and bipartite-edge tightening:
   - `18 * |C₁| < 7 * n` and `19 * n < 90 * |C₂|`,
   - `3 * n^2 < 100 * e(C₁, C₂) < 7 * n^2` and `2 * n^2 < 25 * (e(C₀, C₁) + e(C₀, C₂)) < 3 * n^2`.
2. Exact cross-degree product lower bounds (`color_product_lower_bound`):
   for each color class `Cᵢ` with complementary classes `Cⱼ, Cₖ` and
   `Qᵢ = ∑ x ∈ Cᵢ, dⱼ(x) * dₖ(x)`,
     `Cᵢ.card * n^4 < 625 * (n - 2 * Cⱼ.card) * (n - 2 * Cₖ.card) * Qᵢ`.
3. Exact triangle-free complement identities (`color_complement_edge_identity`):
     `Qⱼ + Qₖ + ∑ v ∈ Cᵢ, e(Cⱼ \ N(v), Cₖ \ N(v)) = Cᵢ.card * e(Cⱼ, Cₖ)`,
   yielding `Q₁ + Q₂ ≤ C₀.card * e₁₂`, `Q₀ + Q₂ ≤ C₁.card * e₀₂`, `Q₀ + Q₁ ≤ C₂.card * e₀₁`.
4. Exact C₄ common-neighbor second-moment bounds (`common_neighbor_sq_lower_bound`):
     `4 * Qᵢ^2 ≤ (Cⱼ.card * Cₖ.card - eⱼₖ) * ∑ v ∈ Cᵢ, ∑ x ∈ Cᵢ, |N(v) ∩ N(x)|^2`.
5. Exact box-weighted neighborhood half-set bounds (`neighborhood_bot_weighted`):
   for every `i ∈ {0, 1, 2}` and every `v ∈ Cᵢ` with `n ≤ 2 * (|Cᵢ| + deg(v))`,
   letting `S_X(v) = ∑ x ∈ Cᵢ, |N(v) ∩ N(x)|` and `S_X2(v) = ∑ x ∈ Cᵢ, |N(v) ∩ N(x)|^2`:
   - if `(|Cᵢ| + deg(v) - n / 2) * deg(v) ≤ S_X(v)`:
       `n^2 * S_X(v) + 50 * (|Cᵢ| + deg(v) - n / 2) * S_X2(v) < 50 * S_X(v)^2`,
   - if `S_X(v) ≤ (|Cᵢ| + deg(v) - n / 2) * deg(v)`:
       `n^2 * (|Cᵢ| * deg(v) - S_X(v)) + 50 * (n / 2 - deg(v)) * S_X2(v) < 50 * (n / 2 - deg(v)) * deg(v) * S_X(v)`.

Splits `R2.H1` at the color-class balance threshold `8 * |C₀| ≤ 3 * n`:
- H1: Balanced sub-Petersen core (`n ≤ 4 * |C₂|` and `8 * |C₀| ≤ 3 * n`, so every color
  class lies in `[n/4, 3n/8]`, strictly excluding Petersen's `2n/5`).
- H2: Near-Petersen unbalanced core (`3 * n < 8 * |C₀| < 16n/5`), which additionally proves
  `2 * n^2 < 15 * e(G)`, `n^2 < 10 * (e₀₁ + e₀₂)`, and `20 * e₁₂ < n^2`.
-/

-- Reduction Erdos128.erdos_128.R3.H1.R1.H2.R1.H1.R2.H1.R1 of step Erdos128.erdos_128.R3.H1.R1.H2.R1.H1.R2.H1
-- Credit: @smwphdb

namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R2_H1_R1

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R2

/-- Balanced sub-Petersen 3-colorable core (`n / 4 ≤ |C₂| ≤ |C₁| ≤ |C₀| ≤ 3n / 8`)
    with cross-degree product bounds, complement edge identities, C₄ second-moment bounds,
    and box-weighted neighborhood half-set inequalities. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  let n := Fintype.card V; let N := G.neighborSet
  let d := fun (A : Finset V) u => (A.filter (G.Adj u)).card
  let cn := fun u v => (univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card
  G.CliqueFree 3 → 4 ∣ n →
  (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
  (¬ ∃ φ : V → Fin 8, ∀ u v, G.Adj u v → φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
  3*n^2 < 25*G.edgeSet.ncard → 20*G.edgeSet.ncard ≤ 3*n^2 →
  (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*n) →
  (∃ C₀ C₁ C₂ : Finset V,
    Disjoint C₀ C₁ ∧ Disjoint C₀ C₂ ∧ Disjoint C₁ C₂ ∧ C₀ ∪ C₁ ∪ C₂ = univ ∧
    G.IsIndepSet (C₀ : Set V) ∧ G.IsIndepSet (C₁ : Set V) ∧ G.IsIndepSet (C₂ : Set V) ∧
    let a := C₀.card; let b := C₁.card; let c := C₂.card
    let p := n - 2*a; let q := n - 2*b; let r := n - 2*c
    let e01 := ∑ u ∈ C₀, d C₁ u; let e02 := ∑ u ∈ C₀, d C₂ u; let e12 := ∑ u ∈ C₁, d C₂ u
    let Q := fun A B C => ∑ x ∈ A, d B x * d C x
    let Q0 := Q C₀ C₁ C₂; let Q1 := Q C₁ C₀ C₂; let Q2 := Q C₂ C₀ C₁
    let s2 := fun A => ∑ v ∈ A, ∑ x ∈ A, cn v x ^ 2
    c ≤ b ∧ b ≤ a ∧ 8*a ≤ 3*n ∧ n ≤ 4*c ∧
    b*n^2 < 25*p*e01 ∧ c*n^2 < 25*p*e02 ∧ c*n^2 < 25*q*e12 ∧
    a*n^4 < 625*q*r*Q0 ∧ b*n^4 < 625*p*r*Q1 ∧ c*n^4 < 625*p*q*Q2 ∧
    Q1+Q2 ≤ a*e12 ∧ Q0+Q2 ≤ b*e02 ∧ Q0+Q1 ≤ c*e01 ∧
    4*Q0^2 ≤ (b*c - e12)*s2 C₀ ∧ 4*Q1^2 ≤ (a*c - e02)*s2 C₁ ∧ 4*Q2^2 ≤ (a*b - e01)*s2 C₂ ∧
    (∀ v ∈ C₀, let dv := d univ v; let sx := ∑ x ∈ C₀, cn v x; let sx2 := ∑ x ∈ C₀, cn v x ^ 2
      let r1 := a + dv - n/2; let r2 := n/2 - dv
      n ≤ 2*(a+dv) → (r1*dv ≤ sx → n^2*sx + 50*r1*sx2 < 50*sx^2) ∧
        (sx ≤ r1*dv → n^2*(a*dv - sx) + 50*r2*sx2 < 50*r2*dv*sx))) →
  (∃ x y : V, x ≠ y ∧ n ≤ 2*(N x ∪ N y).ncard ∧ 8*n^2 < 25*(n - 2*(N x ∩ N y).ncard)^2) →
  ∃ S : Set V, 2*S.ncard + 1 ≥ n ∧ 50*(G.induce S).edgeSet.ncard ≤ n^2

/-- Near-Petersen unbalanced sub-Petersen 3-colorable core (`3n / 8 < |C₀| < 2n / 5`,
    forcing `2n^2 / 15 < e(G) ≤ 3n^2 / 20`, `e₀₁ + e₀₂ > n^2 / 10`, and `e₁₂ < n^2 / 20`)
    with cross-degree product bounds, complement edge identities, C₄ second-moment bounds,
    and box-weighted neighborhood half-set inequalities. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  let n := Fintype.card V; let N := G.neighborSet
  let d := fun (A : Finset V) u => (A.filter (G.Adj u)).card
  let cn := fun u v => (univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card
  G.CliqueFree 3 → 4 ∣ n →
  (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
  (¬ ∃ φ : V → Fin 8, ∀ u v, G.Adj u v → φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
  2*n^2 < 15*G.edgeSet.ncard → 20*G.edgeSet.ncard ≤ 3*n^2 →
  (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*n) →
  (∃ C₀ C₁ C₂ : Finset V,
    Disjoint C₀ C₁ ∧ Disjoint C₀ C₂ ∧ Disjoint C₁ C₂ ∧ C₀ ∪ C₁ ∪ C₂ = univ ∧
    G.IsIndepSet (C₀ : Set V) ∧ G.IsIndepSet (C₁ : Set V) ∧ G.IsIndepSet (C₂ : Set V) ∧
    let a := C₀.card; let b := C₁.card; let c := C₂.card
    let p := n - 2*a; let q := n - 2*b; let r := n - 2*c
    let e01 := ∑ u ∈ C₀, d C₁ u; let e02 := ∑ u ∈ C₀, d C₂ u; let e12 := ∑ u ∈ C₁, d C₂ u
    let Q := fun A B C => ∑ x ∈ A, d B x * d C x
    let Q0 := Q C₀ C₁ C₂; let Q1 := Q C₁ C₀ C₂; let Q2 := Q C₂ C₀ C₁
    let s2 := fun A => ∑ v ∈ A, ∑ x ∈ A, cn v x ^ 2
    c ≤ b ∧ b ≤ a ∧ 3*n < 8*a ∧ 5*a < 2*n ∧ 18*b < 7*n ∧ 19*n < 90*c ∧
    b*n^2 < 25*p*e01 ∧ c*n^2 < 25*p*e02 ∧ c*n^2 < 25*q*e12 ∧ 20*e12 < n^2 ∧ n^2 < 10*(e01+e02) ∧
    a*n^4 < 625*q*r*Q0 ∧ b*n^4 < 625*p*r*Q1 ∧ c*n^4 < 625*p*q*Q2 ∧
    Q1+Q2 ≤ a*e12 ∧ Q0+Q2 ≤ b*e02 ∧ Q0+Q1 ≤ c*e01 ∧
    4*Q0^2 ≤ (b*c - e12)*s2 C₀ ∧ 4*Q1^2 ≤ (a*c - e02)*s2 C₁ ∧ 4*Q2^2 ≤ (a*b - e01)*s2 C₂ ∧
    (∀ v ∈ C₀, let dv := d univ v; let sx := ∑ x ∈ C₀, cn v x; let sx2 := ∑ x ∈ C₀, cn v x ^ 2
      let r1 := a + dv - n/2; let r2 := n/2 - dv
      n ≤ 2*(a+dv) → (r1*dv ≤ sx → n^2*sx + 50*r1*sx2 < 50*sx^2) ∧
        (sx ≤ r1*dv → n^2*(a*dv - sx) + 50*r2*sx2 < 50*r2*dv*sx))) →
  (∃ x y : V, x ≠ y ∧ n ≤ 2*(N x ∪ N y).ncard ∧ 8*n^2 < 25*(n - 2*(N x ∩ N y).ncard)^2) →
  ∃ S : Set V, 2*S.ncard + 1 ≥ n ∧ 50*(G.induce S).edgeSet.ncard ≤ n^2

section Helpers

/-- Selecting a subset `T ⊆ A` of cardinality `r` minimizing `∑ x ∈ T, f x` yields a
    threshold `m` separating `T` from `A \ T`. -/
lemma exists_min_subset_threshold {V : Type} [DecidableEq V]
    (A : Finset V) (f : V → ℕ) {r : ℕ} (hr0 : 0 < r) (hrA : r ≤ A.card) :
    ∃ T ⊆ A, T.card = r ∧ ∃ m : ℕ,
      (∀ x ∈ T, f x ≤ m) ∧ (∀ x ∈ A \ T, m ≤ f x) := by
  have hne : (A.powersetCard r).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard]
    exact Nat.choose_pos hrA
  obtain ⟨T, hT_mem, hT_min⟩ := Finset.exists_min_image (A.powersetCard r)
    (fun S => ∑ x ∈ S, f x) hne
  have hTA : T ⊆ A := (Finset.mem_powersetCard.mp hT_mem).1
  have hTcard : T.card = r := (Finset.mem_powersetCard.mp hT_mem).2
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x0, hx0T, hx0max⟩ := Finset.exists_max_image T f hTne
  refine ⟨T, hTA, hTcard, f x0, hx0max, ?_⟩
  intro y hy
  have hyA : y ∈ A := (Finset.mem_sdiff.mp hy).1
  have hyT : y ∉ T := (Finset.mem_sdiff.mp hy).2
  let T' := insert y (T.erase x0)
  have hy_not_er : y ∉ T.erase x0 := fun h => hyT (Finset.mem_of_mem_erase h)
  have hT'_mem : T' ∈ A.powersetCard r := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hyA
      · exact hTA (Finset.mem_of_mem_erase hz)
    · rw [Finset.card_insert_of_notMem hy_not_er, Finset.card_erase_of_mem hx0T, hTcard]
      omega
  have hle : ∑ x ∈ T, f x ≤ ∑ x ∈ T', f x := hT_min T' hT'_mem
  have hsumT' : ∑ x ∈ T', f x = f y + ∑ x ∈ T.erase x0, f x :=
    Finset.sum_insert hy_not_er
  have hsumT : ∑ x ∈ T, f x = f x0 + ∑ x ∈ T.erase x0, f x :=
    (Finset.add_sum_erase T f hx0T).symm
  omega

/-- Box-weighted subset bound: given `c : V → ℕ` with `0 ≤ c x ≤ D` on `A` and
    `∑ x ∈ A, c x = r * D`, there exists `T ⊆ A` of size `r` with
    `D * ∑ x ∈ T, f x ≤ ∑ x ∈ A, c x * f x`. -/
lemma box_weighted_subset_le {V : Type} [DecidableEq V]
    (A : Finset V) (f c : V → ℕ) {r D : ℕ}
    (hr0 : 0 < r) (hrA : r ≤ A.card)
    (hc_le : ∀ x ∈ A, c x ≤ D)
    (hc_sum : ∑ x ∈ A, c x = r * D) :
    ∃ T ⊆ A, T.card = r ∧ D * ∑ x ∈ T, f x ≤ ∑ x ∈ A, c x * f x := by
  obtain ⟨T, hTA, hTcard, m, hle_m, hge_m⟩ := exists_min_subset_threshold A f hr0 hrA
  refine ⟨T, hTA, hTcard, ?_⟩
  have hpart : ∀ g : V → ℕ, ∑ x ∈ A, g x = ∑ x ∈ T, g x + ∑ x ∈ A \ T, g x := by
    intro g
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hTA]
  have hT_bound : ∑ x ∈ T, (D - c x) * f x ≤ ∑ x ∈ T, (D - c x) * m := by
    apply Finset.sum_le_sum
    intro x hx
    exact Nat.mul_le_mul_left _ (hle_m x hx)
  have hout_bound : ∑ x ∈ A \ T, c x * m ≤ ∑ x ∈ A \ T, c x * f x := by
    apply Finset.sum_le_sum
    intro x hx
    exact Nat.mul_le_mul_left _ (hge_m x hx)
  have hT_expand : ∑ x ∈ T, (D - c x) * f x + ∑ x ∈ T, c x * f x = D * ∑ x ∈ T, f x := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hcx : c x ≤ D := hc_le x (hTA hx)
    zify [hcx]
    ring
  have hT_m_expand : ∑ x ∈ T, (D - c x) * m + ∑ x ∈ T, c x * m = r * D * m := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ x ∈ T, (D - c x) * m + c x * m = D * m := by
      intro x hx
      have hcx : c x ≤ D := hc_le x (hTA hx)
      zify [hcx]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hTcard, smul_eq_mul]
    ring
  have hsum_cm : ∑ x ∈ T, c x * m + ∑ x ∈ A \ T, c x * m = r * D * m := by
    rw [← hpart (fun x => c x * m), ← Finset.sum_mul, hc_sum]
  have hsum_cf : ∑ x ∈ A, c x * f x = ∑ x ∈ T, c x * f x + ∑ x ∈ A \ T, c x * f x :=
    hpart (fun x => c x * f x)
  omega

/-- Induced edge count of a disjoint union of two independent sets `I` and `T` is
    exactly `∑ x ∈ T, |I ∩ N(x)|`. -/
lemma induce_edgeSet_ncard_bipartite {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {I T : Finset V} (hdisj : Disjoint I T)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hT : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) :
    (G.induce ((I ∪ T : Finset V) : Set V)).edgeSet.ncard =
      ∑ x ∈ T, (I.filter (G.Adj x)).card := by
  have h2 := two_mul_induce_edgeSet_ncard G (I ∪ T)
  rw [sum_adj_union_indep G hdisj hI] at h2
  have hTT : ∑ u ∈ T, (T.filter (G.Adj u)).card = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv
    exact hT u hu v hv
  omega

/-- Theorem 2 (Exact cross-degree product lower bound): for a 3-partition into independent sets
    `A, B, C` with `2 ∣ n` and `2|A|, 2|B|, 2|C| < n` in a sparse-half counterexample,
    `A.card * n^4 < 625 * (n - 2 * B.card) * (n - 2 * C.card) * ∑ x ∈ A, d_B(x) * d_C(x)`. -/
lemma color_product_lower_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : 2 ∣ Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    {A B C : Finset V}
    (hdAB : Disjoint A B) (hdAC : Disjoint A C) (hdBC : Disjoint B C)
    (hsum_card : A.card + B.card + C.card = Fintype.card V)
    (hIA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hIB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hIC : ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y)
    (h2A : 2 * A.card < Fintype.card V)
    (h2B : 2 * B.card < Fintype.card V)
    (h2C : 2 * C.card < Fintype.card V) :
    A.card * Fintype.card V ^ 4 <
      625 * (Fintype.card V - 2 * B.card) * (Fintype.card V - 2 * C.card) *
        (∑ x ∈ A, (B.filter (G.Adj x)).card * (C.filter (G.Adj x)).card) := by
  set n := Fintype.card V
  set rB := n / 2 - B.card
  set rC := n / 2 - C.card
  have hrB_pos : 0 < rB := by omega
  have hrC_pos : 0 < rC := by omega
  have hr_sum : rB + rC = A.card := by omega
  have hrB_le : rB ≤ A.card := by omega
  have hrC_le : rC ≤ A.card := by omega
  let dB : V → ℕ := fun x => (B.filter (G.Adj x)).card
  let dC : V → ℕ := fun x => (C.filter (G.Adj x)).card
  obtain ⟨TB, hTBA, hTBcard, mB, hTB_le, hTB_ge⟩ :=
    exists_min_subset_threshold A dB hrB_pos hrB_le
  obtain ⟨TC, hTCA, hTCcard, mC, hTC_le, hTC_ge⟩ :=
    exists_min_subset_threshold A dC hrC_pos hrC_le
  have hTB_edges : 50 * (∑ x ∈ TB, dB x) > n ^ 2 := by
    have hdisj : Disjoint B TB := hdAB.symm.mono_right hTBA
    have hITB : ∀ x ∈ TB, ∀ y ∈ TB, ¬ G.Adj x y := fun x hx y hy => hIA x (hTBA hx) y (hTBA hy)
    have hcard : 2 * ((B ∪ TB : Finset V) : Set V).ncard + 1 ≥ n := by
      rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj, hTBcard]
      omega
    have hlt := hH ((B ∪ TB : Finset V) : Set V) hcard
    rw [induce_edgeSet_ncard_bipartite G hdisj hIB hITB] at hlt
    exact hlt
  have hTC_edges : 50 * (∑ x ∈ TC, dC x) > n ^ 2 := by
    have hdisj : Disjoint C TC := hdAC.symm.mono_right hTCA
    have hITC : ∀ x ∈ TC, ∀ y ∈ TC, ¬ G.Adj x y := fun x hx y hy => hIA x (hTCA hx) y (hTCA hy)
    have hcard : 2 * ((C ∪ TC : Finset V) : Set V).ncard + 1 ≥ n := by
      rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj, hTCcard]
      omega
    have hlt := hH ((C ∪ TC : Finset V) : Set V) hcard
    rw [induce_edgeSet_ncard_bipartite G hdisj hIC hITC] at hlt
    exact hlt
  have hmB_gt : 50 * rB * mB > n ^ 2 := by
    have hle : ∑ x ∈ TB, dB x ≤ rB * mB := by
      calc ∑ x ∈ TB, dB x ≤ ∑ _x ∈ TB, mB := Finset.sum_le_sum (fun x hx => hTB_le x hx)
        _ = rB * mB := by rw [Finset.sum_const, hTBcard, smul_eq_mul]
    nlinarith
  have hmC_gt : 50 * rC * mC > n ^ 2 := by
    have hle : ∑ x ∈ TC, dC x ≤ rC * mC := by
      calc ∑ x ∈ TC, dC x ≤ ∑ _x ∈ TC, mC := Finset.sum_le_sum (fun x hx => hTC_le x hx)
        _ = rC * mC := by rw [Finset.sum_const, hTCcard, smul_eq_mul]
    nlinarith
  -- Pointwise lower bound in ℤ summed over A
  have hQ_ge : mC * (∑ x ∈ TB, dB x) + mB * (∑ x ∈ TC, dC x) ≤ ∑ x ∈ A, dB x * dC x := by
    have hpt : ∀ x ∈ A,
        (if x ∈ TB then (mC : ℤ) * (dB x : ℤ) else 0) +
        (if x ∈ TC then (mB : ℤ) * (dC x : ℤ) else 0) +
        (mB : ℤ) * (mC : ℤ) *
          (1 - (if x ∈ TB then (1 : ℤ) else 0) - (if x ∈ TC then (1 : ℤ) else 0)) ≤
        (dB x : ℤ) * (dC x : ℤ) := by
      intro x hxA
      by_cases hxB : x ∈ TB <;> by_cases hxC : x ∈ TC
      · have h1 : (dB x : ℤ) ≤ mB := Nat.cast_le.mpr (hTB_le x hxB)
        have h2 : (dC x : ℤ) ≤ mC := Nat.cast_le.mpr (hTC_le x hxC)
        simp only [hxB, hxC, ↓reduceIte]
        nlinarith
      · have h2 : (mC : ℤ) ≤ dC x := Nat.cast_le.mpr (hTC_ge x (Finset.mem_sdiff.mpr ⟨hxA, hxC⟩))
        have h1 : (0 : ℤ) ≤ dB x := Nat.cast_nonneg _
        simp only [hxB, hxC, ↓reduceIte]
        nlinarith
      · have h1 : (mB : ℤ) ≤ dB x := Nat.cast_le.mpr (hTB_ge x (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩))
        have h2 : (0 : ℤ) ≤ dC x := Nat.cast_nonneg _
        simp only [hxB, hxC, ↓reduceIte]
        nlinarith
      · have h1 : (mB : ℤ) ≤ dB x := Nat.cast_le.mpr (hTB_ge x (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩))
        have h2 : (mC : ℤ) ≤ dC x := Nat.cast_le.mpr (hTC_ge x (Finset.mem_sdiff.mpr ⟨hxA, hxC⟩))
        simp only [hxB, hxC, ↓reduceIte]
        nlinarith
    have hsum := Finset.sum_le_sum hpt
    have hsum1 : ∑ x ∈ A, (if x ∈ TB then (mC : ℤ) * (dB x : ℤ) else 0) =
        (mC : ℤ) * ∑ x ∈ TB, (dB x : ℤ) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hTBA,
        ← Finset.mul_sum]
    have hsum2 : ∑ x ∈ A, (if x ∈ TC then (mB : ℤ) * (dC x : ℤ) else 0) =
        (mB : ℤ) * ∑ x ∈ TC, (dC x : ℤ) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hTCA,
        ← Finset.mul_sum]
    have hsum3 : ∑ x ∈ A,
        (mB : ℤ) * (mC : ℤ) *
          (1 - (if x ∈ TB then (1 : ℤ) else 0) - (if x ∈ TC then (1 : ℤ) else 0)) = 0 := by
      rw [← Finset.mul_sum]
      have hz : ∑ x ∈ A,
          ((1 : ℤ) - (if x ∈ TB then (1 : ℤ) else 0) - (if x ∈ TC then (1 : ℤ) else 0)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hTBA,
          Finset.sum_const, nsmul_eq_mul, mul_one, hTBcard,
          ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hTCA,
          Finset.sum_const, nsmul_eq_mul, mul_one, hTCcard]
        omega
      rw [hz, mul_zero]
    simp only [Finset.sum_add_distrib] at hsum
    rw [hsum1, hsum2, hsum3, add_zero] at hsum
    exact_mod_cast hsum
  have h2rB : n - 2 * B.card = 2 * rB := by omega
  have h2rC : n - 2 * C.card = 2 * rC := by omega
  rw [h2rB, h2rC]
  have hmul1 : rB * n ^ 4 < rB * (50 * rC * mC) * (50 * ∑ x ∈ TB, dB x) := by
    have h1 : n ^ 2 * n ^ 2 < (50 * rC * mC) * (50 * ∑ x ∈ TB, dB x) :=
      Nat.mul_lt_mul_of_lt_of_lt hmC_gt hTB_edges
    have h2 : rB * (n ^ 2 * n ^ 2) < rB * ((50 * rC * mC) * (50 * ∑ x ∈ TB, dB x)) :=
      Nat.mul_lt_mul_of_pos_left h1 hrB_pos
    have h3 : rB * n ^ 4 = rB * (n ^ 2 * n ^ 2) := by ring
    have h4 : rB * ((50 * rC * mC) * (50 * ∑ x ∈ TB, dB x)) =
        rB * (50 * rC * mC) * (50 * ∑ x ∈ TB, dB x) := by ring
    omega
  have hmul2 : rC * n ^ 4 < rC * (50 * rB * mB) * (50 * ∑ x ∈ TC, dC x) := by
    have h1 : n ^ 2 * n ^ 2 < (50 * rB * mB) * (50 * ∑ x ∈ TC, dC x) :=
      Nat.mul_lt_mul_of_lt_of_lt hmB_gt hTC_edges
    have h2 : rC * (n ^ 2 * n ^ 2) < rC * ((50 * rB * mB) * (50 * ∑ x ∈ TC, dC x)) :=
      Nat.mul_lt_mul_of_pos_left h1 hrC_pos
    have h3 : rC * n ^ 4 = rC * (n ^ 2 * n ^ 2) := by ring
    have h4 : rC * ((50 * rB * mB) * (50 * ∑ x ∈ TC, dC x)) =
        rC * (50 * rB * mB) * (50 * ∑ x ∈ TC, dC x) := by ring
    omega
  have hstep : 625 * (2 * rB) * (2 * rC) * (mC * (∑ x ∈ TB, dB x) + mB * (∑ x ∈ TC, dC x)) =
      rB * (50 * rC * mC) * (50 * ∑ x ∈ TB, dB x) +
      rC * (50 * rB * mB) * (50 * ∑ x ∈ TC, dC x) := by ring
  have hmon : 625 * (2 * rB) * (2 * rC) * (mC * (∑ x ∈ TB, dB x) + mB * (∑ x ∈ TC, dC x)) ≤
      625 * (2 * rB) * (2 * rC) * (∑ x ∈ A, dB x * dC x) :=
    Nat.mul_le_mul_left _ hQ_ge
  have hAeq : A.card * n ^ 4 = rB * n ^ 4 + rC * n ^ 4 := by
    rw [← hr_sum]; ring
  change A.card * n ^ 4 < 625 * (2 * rB) * (2 * rC) * (∑ x ∈ A, dB x * dC x)
  linarith only [hmul1, hmul2, hstep, hmon, hAeq]

/-- Theorem 3 (Triangle-free complement upper bound): for disjoint `A, B, C` in a triangle-free
    graph, `Q_B + Q_C ≤ |A| * e(B, C)`. -/
lemma color_complement_le {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3)
    (A B C : Finset V) :
    (∑ y ∈ B, (A.filter (G.Adj y)).card * (C.filter (G.Adj y)).card) +
    (∑ z ∈ C, (A.filter (G.Adj z)).card * (B.filter (G.Adj z)).card) ≤
      A.card * (∑ y ∈ B, (C.filter (G.Adj y)).card) := by
  have hsum_edges : ∀ (f : V → V → ℕ),
      ∑ y ∈ B, ∑ z ∈ C.filter (G.Adj y), f y z =
        ∑ p ∈ (B ×ˢ C).filter (fun p => G.Adj p.1 p.2), f p.1 p.2 := by
    intro f
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_filter]
  have hQB : ∑ y ∈ B, (A.filter (G.Adj y)).card * (C.filter (G.Adj y)).card =
      ∑ p ∈ (B ×ˢ C).filter (fun p => G.Adj p.1 p.2), (A.filter (G.Adj p.1)).card := by
    rw [← hsum_edges (fun y _ => (A.filter (G.Adj y)).card)]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hQC : ∑ z ∈ C, (A.filter (G.Adj z)).card * (B.filter (G.Adj z)).card =
      ∑ p ∈ (B ×ˢ C).filter (fun p => G.Adj p.1 p.2), (A.filter (G.Adj p.2)).card := by
    rw [← hsum_edges (fun _ z => (A.filter (G.Adj z)).card)]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    have h1 : ∑ y ∈ B, (if G.Adj y z then (A.filter (G.Adj z)).card else 0) =
        ∑ y ∈ B.filter (G.Adj z), (A.filter (G.Adj z)).card := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      simp [G.adj_comm]
    rw [h1, Finset.sum_const, smul_eq_mul, mul_comm]
  have heBC : A.card * (∑ y ∈ B, (C.filter (G.Adj y)).card) =
      ∑ p ∈ (B ×ˢ C).filter (fun p => G.Adj p.1 p.2), A.card := by
    rw [← hsum_edges (fun _ _ => A.card), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hQB, hQC, heBC, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
  have hdisj : Disjoint (A.filter (G.Adj p.1)) (A.filter (G.Adj p.2)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    exact not_adj_of_cliqueFree_three hTF
      (Finset.mem_filter.mp ha1).2.symm hadj (Finset.mem_filter.mp ha2).2.symm
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))

/-- Theorem 4a (Exact C₄ common-neighbor second-moment lower bound): for a 3-partition
    `A, B, C` into disjoint independent sets of a triangle-free graph,
    `4 * Q_A^2 ≤ (|B| * |C| - e(B, C)) * ∑ v ∈ A, ∑ x ∈ A, |N(v) ∩ N(x)|^2`. -/
lemma common_neighbor_sq_lower_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3)
    {A B C : Finset V}
    (hdAB : Disjoint A B) (hdAC : Disjoint A C) (hdBC : Disjoint B C)
    (huniv : A ∪ B ∪ C = Finset.univ)
    (hIA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) :
    4 * (∑ x ∈ A, (B.filter (G.Adj x)).card * (C.filter (G.Adj x)).card) ^ 2 ≤
      (B.card * C.card - ∑ y ∈ B, (C.filter (G.Adj y)).card) *
        (∑ v ∈ A, ∑ x ∈ A,
          (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card ^ 2) := by
  let NE : Finset (V × V) := (B ×ˢ C).filter (fun p => ¬ G.Adj p.1 p.2)
  let cA : V × V → ℕ := fun p => (A.filter (fun x => G.Adj x p.1 ∧ G.Adj x p.2)).card
  have hNE_card : NE.card = B.card * C.card - ∑ y ∈ B, (C.filter (G.Adj y)).card := by
    have hE_card : ((B ×ˢ C).filter (fun p => G.Adj p.1 p.2)).card =
        ∑ y ∈ B, (C.filter (G.Adj y)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.card_filter]
    have htot : ((B ×ˢ C).filter (fun p => G.Adj p.1 p.2)).card + NE.card = (B ×ˢ C).card := by
      simp only [NE, Finset.card_filter, ← Finset.sum_add_distrib]
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : G.Adj p.1 p.2 <;> simp [h]
    rw [hE_card, Finset.card_product] at htot
    omega
  -- Sum of cA over NE equals Q_A
  have hsum_cA : ∑ p ∈ NE, cA p =
      ∑ x ∈ A, (B.filter (G.Adj x)).card * (C.filter (G.Adj x)).card := by
    have hNE_eq : ∑ p ∈ NE, cA p = ∑ p ∈ B ×ˢ C, cA p := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hadj : G.Adj p.1 p.2
      · rw [if_neg (not_not.mpr hadj)]
        symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ h
        exact not_adj_of_cliqueFree_three hTF h.1 hadj h.2
      · rw [if_pos hadj]
    rw [hNE_eq]
    simp only [cA, Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_product]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj x z <;> simp [h1, h2]
  -- Sum of cA^2 over NE equals ∑ v, x ∈ A, uB(v, x) * uC(v, x)
  have hsum_cA_sq : ∑ p ∈ NE, cA p ^ 2 =
      ∑ v ∈ A, ∑ x ∈ A,
        (B.filter (fun y => G.Adj v y ∧ G.Adj x y)).card *
        (C.filter (fun z => G.Adj v z ∧ G.Adj x z)).card := by
    have hNE_eq : ∑ p ∈ NE, cA p ^ 2 = ∑ p ∈ B ×ˢ C, cA p ^ 2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hadj : G.Adj p.1 p.2
      · rw [if_neg (not_not.mpr hadj)]
        have hz : cA p = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x _ h
          exact not_adj_of_cliqueFree_three hTF h.1 hadj h.2
        simp [hz]
      · rw [if_pos hadj]
    rw [hNE_eq]
    have hsq : ∀ p : V × V, cA p ^ 2 =
        ∑ v ∈ A, ∑ x ∈ A,
          if (G.Adj v p.1 ∧ G.Adj x p.1) ∧ (G.Adj v p.2 ∧ G.Adj x p.2) then 1 else 0 := by
      intro p
      rw [sq]
      simp only [cA, Finset.card_filter]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h1 : G.Adj v p.1 <;> by_cases h2 : G.Adj v p.2 <;>
        by_cases h3 : G.Adj x p.1 <;> by_cases h4 : G.Adj x p.2 <;>
        simp [h1, h2, h3, h4]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_product]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h1 : G.Adj v y ∧ G.Adj x y <;> by_cases h2 : G.Adj v z ∧ G.Adj x z <;> simp [h1, h2]
  -- Pointwise 4 * uB * uC ≤ (uB + uC)^2 = |N(v) ∩ N(x)|^2
  have h4le : 4 * (∑ p ∈ NE, cA p ^ 2) ≤
      ∑ v ∈ A, ∑ x ∈ A,
        (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card ^ 2 := by
    rw [hsum_cA_sq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    have hcard_eq : (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card =
        (B.filter (fun y => G.Adj v y ∧ G.Adj x y)).card +
        (C.filter (fun z => G.Adj v z ∧ G.Adj x z)).card := by
      have hAzero : (A.filter (fun w => G.Adj v w ∧ G.Adj x w)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw h
        exact hIA v hv w hw h.1
      have hd1 : Disjoint (A.filter (fun w => G.Adj v w ∧ G.Adj x w))
          (B.filter (fun w => G.Adj v w ∧ G.Adj x w)) :=
        hdAB.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hd2 : Disjoint ((A ∪ B).filter (fun w => G.Adj v w ∧ G.Adj x w))
          (C.filter (fun w => G.Adj v w ∧ G.Adj x w)) :=
        (Finset.disjoint_union_left.mpr ⟨hdAC, hdBC⟩).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [← huniv, Finset.filter_union, Finset.card_union_of_disjoint hd2,
        Finset.filter_union, Finset.card_union_of_disjoint hd1, hAzero, zero_add]
    rw [hcard_eq]
    nlinarith [sq_nonneg ((B.filter (fun y => G.Adj v y ∧ G.Adj x y)).card : ℤ) ,
      sq_nonneg ((B.filter (fun y => G.Adj v y ∧ G.Adj x y)).card -
        (C.filter (fun z => G.Adj v z ∧ G.Adj x z)).card : ℤ)]
  -- Cauchy-Schwarz on NE
  have hcs : (∑ p ∈ NE, cA p) ^ 2 ≤ NE.card * ∑ p ∈ NE, cA p ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ p ∈ NE, ∑ q ∈ NE, ((cA p : ℤ) - (cA q : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ p ∈ NE, ∑ q ∈ NE, ((cA p : ℤ) - (cA q : ℤ)) ^ 2 =
        2 * ((NE.card : ℤ) * ∑ p ∈ NE, (cA p : ℤ) ^ 2 - (∑ p ∈ NE, (cA p : ℤ)) ^ 2) := by
      have h1 : ∀ p ∈ NE, ∑ q ∈ NE, ((cA p : ℤ) - (cA q : ℤ)) ^ 2 =
          (NE.card : ℤ) * (cA p : ℤ) ^ 2 - 2 * (cA p : ℤ) * (∑ q ∈ NE, (cA q : ℤ)) +
          ∑ q ∈ NE, (cA q : ℤ) ^ 2 := by
        intro p _
        have h2 : ∀ q ∈ NE, ((cA p : ℤ) - (cA q : ℤ)) ^ 2 =
            (cA p : ℤ) ^ 2 - 2 * (cA p : ℤ) * (cA q : ℤ) + (cA q : ℤ) ^ 2 := fun q _ => by ring
        rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hmid : ∑ p ∈ NE, 2 * (cA p : ℤ) * ∑ q ∈ NE, (cA q : ℤ) =
          2 * (∑ p ∈ NE, (cA p : ℤ)) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
      rw [hmid]
      ring
    have hz : (∑ p ∈ NE, (cA p : ℤ)) ^ 2 ≤ (NE.card : ℤ) * ∑ p ∈ NE, (cA p : ℤ) ^ 2 := by
      linarith
    exact_mod_cast hz
  rw [← hsum_cA, ← hNE_card]
  have hmul := Nat.mul_le_mul_left 4 hcs
  have hmul2 := Nat.mul_le_mul_left NE.card h4le
  linarith

/-- Theorem 4b (Box-weighted neighborhood half-set bounds): for `v ∈ A` (independent class)
    with `2 ∣ n`, `2 * |A| < n`, `2 * d(v) < n`, and `n ≤ 2 * (|A| + d(v))`, both the uniform
    and the two-branch box-weighted bounds on `S_X(v)` and `S_X2(v)` hold. -/
lemma neighborhood_bot_weighted {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3)
    (heven : 2 ∣ Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    {A : Finset V} (hIA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (h2A : 2 * A.card < Fintype.card V)
    {v : V} (hvA : v ∈ A)
    (h2dv : 2 * (Finset.univ.filter (G.Adj v)).card < Fintype.card V)
    (hcov : Fintype.card V ≤ 2 * (A.card + (Finset.univ.filter (G.Adj v)).card)) :
    let n := Fintype.card V
    let dv := (Finset.univ.filter (G.Adj v)).card
    let sx := ∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card
    let sx2 := ∑ x ∈ A, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card ^ 2
    A.card * n ^ 2 < 25 * (n - 2 * dv) * sx ∧
    ((A.card + dv - n / 2) * dv ≤ sx →
      n ^ 2 * sx + 50 * (A.card + dv - n / 2) * sx2 < 50 * sx ^ 2) ∧
    (sx ≤ (A.card + dv - n / 2) * dv →
      n ^ 2 * (A.card * dv - sx) + 50 * (n / 2 - dv) * sx2 <
        50 * (n / 2 - dv) * dv * sx) := by
  set n := Fintype.card V
  let Nv : Finset V := Finset.univ.filter (G.Adj v)
  set dv := Nv.card
  let X : V → ℕ := fun x => (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card
  set sx := ∑ x ∈ A, X x
  set sx2 := ∑ x ∈ A, X x ^ 2
  have hNv_indep : ∀ x ∈ Nv, ∀ y ∈ Nv, ¬ G.Adj x y := fun x hx y hy hxy =>
    not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2
  have hdisj : Disjoint Nv A := by
    rw [Finset.disjoint_left]
    intro w hwN hwA
    exact hIA v hvA w hwA (Finset.mem_filter.mp hwN).2
  have hX_eq : ∀ x, X x = (Nv.filter (G.Adj x)).card := by
    intro x
    dsimp only [X]
    congr 1
    ext w
    simp [Nv]
  have hX_le : ∀ x, X x ≤ dv := by
    intro x
    rw [hX_eq]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hXv : X v = dv := by
    rw [hX_eq]
    exact congrArg Finset.card (by ext w; simp [Nv])
  have hdv_pos : 0 < dv := by omega
  have hsx_pos : 0 < sx := by
    have hle : X v ≤ sx := Finset.single_le_sum (f := X) (fun _ _ => Nat.zero_le _) hvA
    omega
  set r2 := n / 2 - dv
  set r1 := A.card + dv - n / 2
  have hr2_pos : 0 < r2 := by omega
  have hr2_le : r2 ≤ A.card := by omega
  have hr12 : r1 + r2 = A.card := by omega
  have hT_edge : ∀ T ⊆ A, T.card = r2 → n ^ 2 < 50 * ∑ x ∈ T, X x := by
    intro T hTA hTcard
    have hdT : Disjoint Nv T := hdisj.mono_right hTA
    have hIT : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y := fun x hx y hy => hIA x (hTA hx) y (hTA hy)
    have hcard : 2 * ((Nv ∪ T : Finset V) : Set V).ncard + 1 ≥ n := by
      rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdT, hTcard]
      omega
    have hlt := hH ((Nv ∪ T : Finset V) : Set V) hcard
    rw [induce_edgeSet_ncard_bipartite G hdT hNv_indep hIT] at hlt
    simp_rw [← hX_eq] at hlt
    exact hlt
  -- 1. Uniform bound via box_weighted_subset_le with c(x) = r2, D = A.card
  have hunif : A.card * n ^ 2 < 25 * (n - 2 * dv) * sx := by
    obtain ⟨T, hTA, hTcard, hle⟩ := box_weighted_subset_le A X (fun _ => r2) hr2_pos hr2_le
      (fun _ _ => hr2_le) (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
    have hgt := hT_edge T hTA hTcard
    have hApos : 0 < A.card := by omega
    have h1 : A.card * n ^ 2 < 50 * (A.card * ∑ x ∈ T, X x) := by
      have := Nat.mul_lt_mul_of_pos_left hgt hApos
      linarith
    have h2 : ∑ x ∈ A, r2 * X x = r2 * sx := by rw [← Finset.mul_sum]
    rw [h2] at hle
    have h2r2 : n - 2 * dv = 2 * r2 := by omega
    rw [h2r2]
    nlinarith
  -- 2. Case 1: r1 * dv ≤ sx
  have hcase1 : r1 * dv ≤ sx → n ^ 2 * sx + 50 * r1 * sx2 < 50 * sx ^ 2 := by
    intro hle1
    let c : V → ℕ := fun x => sx - r1 * X x
    have hc_le : ∀ x ∈ A, c x ≤ sx := fun x _ => Nat.sub_le _ _
    have hc_sum : ∑ x ∈ A, c x = r2 * sx := by
      have hterm : ∀ x ∈ A, c x + r1 * X x = sx := fun x _ =>
        Nat.sub_add_cancel (le_trans (Nat.mul_le_mul_left r1 (hX_le x)) hle1)
      have hadd : ∑ x ∈ A, c x + ∑ x ∈ A, r1 * X x = ∑ _x ∈ A, sx := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hterm
      rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hadd
      change ∑ x ∈ A, c x + r1 * sx = A.card * sx at hadd
      nlinarith
    obtain ⟨T, hTA, hTcard, hle⟩ := box_weighted_subset_le A X c hr2_pos hr2_le hc_le hc_sum
    have hgt := hT_edge T hTA hTcard
    have hcf_expand : ∑ x ∈ A, c x * X x + r1 * sx2 = sx ^ 2 := by
      have hterm : ∀ x ∈ A, c x * X x + r1 * X x ^ 2 = sx * X x := by
        intro x _
        dsimp only [c]
        have hsub : r1 * X x ≤ sx := le_trans (Nat.mul_le_mul_left r1 (hX_le x)) hle1
        zify [hsub]
        ring
      have hadd : ∑ x ∈ A, c x * X x + ∑ x ∈ A, r1 * X x ^ 2 = ∑ x ∈ A, sx * X x := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hterm
      rw [← Finset.mul_sum, ← Finset.mul_sum] at hadd
      change ∑ x ∈ A, c x * X x + r1 * sx2 = sx * sx at hadd
      rw [sq]
      exact hadd
    have h1 : n ^ 2 * sx < 50 * (sx * ∑ x ∈ T, X x) := by
      have := Nat.mul_lt_mul_of_pos_right hgt hsx_pos
      linarith
    nlinarith
  -- 3. Case 2: sx ≤ r1 * dv
  have hcase2 : sx ≤ r1 * dv →
      n ^ 2 * (A.card * dv - sx) + 50 * r2 * sx2 < 50 * r2 * dv * sx := by
    intro hle2
    set D := A.card * dv - sx
    have hlt_D : sx < A.card * dv := by
      have hpos_prod : 0 < r2 * dv := Nat.mul_pos hr2_pos hdv_pos
      have hmul_eq : r1 * dv + r2 * dv = A.card * dv := by
        rw [← add_mul, hr12]
      omega
    have hD_pos : 0 < D := by omega
    let c : V → ℕ := fun x => r2 * (dv - X x)
    have hc_le : ∀ x ∈ A, c x ≤ D := by
      intro x _
      dsimp only [c]
      have h1 : r2 * (dv - X x) ≤ r2 * dv := Nat.mul_le_mul_left r2 (Nat.sub_le _ _)
      have h2 : r2 * dv + sx ≤ A.card * dv := by
        have hmul_eq : r1 * dv + r2 * dv = A.card * dv := by
          rw [← add_mul, hr12]
        omega
      omega
    have hc_sum : ∑ x ∈ A, c x = r2 * D := by
      have hsum_sub : ∑ x ∈ A, (dv - X x) + sx = A.card * dv := by
        have h1 : ∑ x ∈ A, (dv - X x) + ∑ x ∈ A, X x = ∑ _x ∈ A, dv := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun x _ => Nat.sub_add_cancel (hX_le x))
        rw [Finset.sum_const, smul_eq_mul] at h1
        exact h1
      have h2 : ∑ x ∈ A, c x = r2 * ∑ x ∈ A, (dv - X x) := by
        rw [← Finset.mul_sum]
      rw [h2]
      have h3 : ∑ x ∈ A, (dv - X x) = D := by omega
      rw [h3]
    obtain ⟨T, hTA, hTcard, hle⟩ := box_weighted_subset_le A X c hr2_pos hr2_le hc_le hc_sum
    have hgt := hT_edge T hTA hTcard
    have hcf_expand : ∑ x ∈ A, c x * X x + r2 * sx2 = r2 * dv * sx := by
      have hterm : ∀ x ∈ A, c x * X x + r2 * X x ^ 2 = r2 * dv * X x := by
        intro x _
        dsimp only [c]
        have hsub : X x ≤ dv := hX_le x
        zify [hsub]
        ring
      have hadd : ∑ x ∈ A, c x * X x + ∑ x ∈ A, r2 * X x ^ 2 = ∑ x ∈ A, r2 * dv * X x := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hterm
      rw [← Finset.mul_sum, ← Finset.mul_sum] at hadd
      exact hadd
    have h1 : n ^ 2 * D < 50 * (D * ∑ x ∈ T, X x) := by
      have := Nat.mul_lt_mul_of_pos_right hgt hD_pos
      linarith
    nlinarith
  exact ⟨hunif, hcase1, hcase2⟩

/-- Algebraic tightening for the sub-Petersen 3-colorable core (`20 * e ≤ 3 * n^2`). -/
lemma sub_petersen_algebra {n a b c e01 e02 e12 : ℕ}
    (hsum : a + b + c = n)
    (hcb : c ≤ b) (hba : b ≤ a)
    (h5a : 5 * a < 2 * n)
    (hb01 : b * n ^ 2 < 25 * (n - 2 * a) * e01)
    (hb02 : c * n ^ 2 < 25 * (n - 2 * a) * e02)
    (hb12 : c * n ^ 2 < 25 * (n - 2 * b) * e12)
    (hpet : 20 * (e01 + e02 + e12) ≤ 3 * n ^ 2) :
    18 * b < 7 * n ∧ 19 * n < 90 * c ∧
    3 * n ^ 2 < 100 * e12 ∧ 100 * e12 < 7 * n ^ 2 ∧
    2 * n ^ 2 < 25 * (e01 + e02) ∧ 25 * (e01 + e02) < 3 * n ^ 2 := by
  have hn_pos : 0 < n := by omega
  have h2a_lt : 2 * a < n := by omega
  have h2b_lt : 2 * b < n := by omega
  have hna_pos : 0 < n - 2 * a := by omega
  have hnb_pos : 0 < n - 2 * b := by omega
  -- 1. 18 * b < 7 * n via the exact polynomial identity
  have h18b : 18 * b < 7 * n := by
    by_contra hge
    push Not at hge
    have h012 : (b + c) * n ^ 2 < 25 * (n - 2 * a) * (e01 + e02) := by linarith
    have hcomb1 : (n - 2 * b) * ((b + c) * n ^ 2) <
        (n - 2 * b) * (25 * (n - 2 * a) * (e01 + e02)) :=
      Nat.mul_lt_mul_of_pos_left h012 hnb_pos
    have hcomb2 : (n - 2 * a) * (c * n ^ 2) <
        (n - 2 * a) * (25 * (n - 2 * b) * e12) :=
      Nat.mul_lt_mul_of_pos_left hb12 hna_pos
    have hcomb : ((n - 2 * b) * (b + c) + (n - 2 * a) * c) * n ^ 2 <
        25 * (n - 2 * a) * (n - 2 * b) * (e01 + e02 + e12) := by
      linarith
    have hupper : 4 * (25 * (n - 2 * a) * (n - 2 * b) * (e01 + e02 + e12)) ≤
        15 * (n - 2 * a) * (n - 2 * b) * n ^ 2 := by
      have h1 := Nat.mul_le_mul_left (5 * (n - 2 * a) * (n - 2 * b)) hpet
      linarith
    have hlt_n2 : 4 * ((n - 2 * b) * (b + c) + (n - 2 * a) * c) * n ^ 2 <
        15 * (n - 2 * a) * (n - 2 * b) * n ^ 2 := by linarith
    have hlt_core : 4 * ((n - 2 * b) * (b + c) + (n - 2 * a) * c) <
        15 * (n - 2 * a) * (n - 2 * b) :=
      Nat.lt_of_mul_lt_mul_right hlt_n2
    -- In ℤ, LHS - RHS = (n - 2b)(18b - 7n + 14(a - b)) + 8(a - b)^2 ≥ 0
    have hz : (15 : ℤ) * ((n : ℤ) - 2 * a) * ((n : ℤ) - 2 * b) ≤
        4 * (((n : ℤ) - 2 * b) * (b + c) + ((n : ℤ) - 2 * a) * c) := by
      have hdiff : 4 * (((n : ℤ) - 2 * b) * (b + c) + ((n : ℤ) - 2 * a) * c) -
          15 * ((n : ℤ) - 2 * a) * ((n : ℤ) - 2 * b) =
          ((n : ℤ) - 2 * b) * ((18 * (b : ℤ) - 7 * n) + 14 * ((a : ℤ) - b)) +
          8 * ((a : ℤ) - b) ^ 2 := by
        have hc_eq : (c : ℤ) = (n : ℤ) - a - b := by omega
        rw [hc_eq]; ring
      have h1 : (0 : ℤ) ≤ (n : ℤ) - 2 * b := by omega
      have h2 : (0 : ℤ) ≤ 18 * (b : ℤ) - 7 * n := by omega
      have h3 : (0 : ℤ) ≤ (a : ℤ) - b := by omega
      nlinarith [sq_nonneg ((a : ℤ) - b)]
    have hnat : 15 * (n - 2 * a) * (n - 2 * b) ≤
        4 * ((n - 2 * b) * (b + c) + (n - 2 * a) * c) := by
      zify [le_of_lt h2a_lt, le_of_lt h2b_lt]
      exact hz
    omega
  -- 2. 19 * n < 90 * c
  have h19c : 19 * n < 90 * c := by omega
  -- 3. 3 * n^2 < 100 * e12
  have h3_100 : 3 * n ^ 2 < 100 * e12 := by
    have h34 : 3 * (n - 2 * b) < 4 * c := by omega
    have h1 : 3 * (n - 2 * b) * n ^ 2 < 4 * c * n ^ 2 :=
      Nat.mul_lt_mul_of_pos_right h34 (by positivity)
    have h2 : 4 * (c * n ^ 2) < 4 * (25 * (n - 2 * b) * e12) :=
      Nat.mul_lt_mul_of_pos_left hb12 (by omega)
    have h3 : (n - 2 * b) * (3 * n ^ 2) < (n - 2 * b) * (100 * e12) := by linarith
    exact Nat.lt_of_mul_lt_mul_left h3
  -- 4. 2 * n^2 < 25 * (e01 + e02)
  have h2_25 : 2 * n ^ 2 < 25 * (e01 + e02) := by
    have h012 : (b + c) * n ^ 2 < 25 * (n - 2 * a) * (e01 + e02) := by linarith
    have h2bc : 2 * (n - 2 * a) ≤ b + c := by omega
    have h1 : 2 * (n - 2 * a) * n ^ 2 ≤ (b + c) * n ^ 2 :=
      Nat.mul_le_mul_right _ h2bc
    have h3 : (n - 2 * a) * (2 * n ^ 2) < (n - 2 * a) * (25 * (e01 + e02)) := by linarith
    exact Nat.lt_of_mul_lt_mul_left h3
  -- 5. Upper bounds from 20 * (e01 + e02 + e12) ≤ 3 * n^2
  have h100_7 : 100 * e12 < 7 * n ^ 2 := by omega
  have h25_3 : 25 * (e01 + e02) < 3 * n ^ 2 := by omega
  exact ⟨h18b, h19c, h3_100, h100_7, h2_25, h25_3⟩

/-- Extra density bounds in the near-Petersen unbalanced branch (`3 * n < 8 * a`). -/
lemma near_petersen_algebra {n a b c e01 e02 e12 : ℕ}
    (hsum : a + b + c = n)
    (h5a : 5 * a < 2 * n)
    (h3_8 : 3 * n < 8 * a)
    (hb01 : b * n ^ 2 < 25 * (n - 2 * a) * e01)
    (hb02 : c * n ^ 2 < 25 * (n - 2 * a) * e02)
    (hparam : n ^ 3 * (n - a) < 50 * a * (n - 2 * a) * (e01 + e02 + e12))
    (hpet : 20 * (e01 + e02 + e12) ≤ 3 * n ^ 2) :
    2 * n ^ 2 < 15 * (e01 + e02 + e12) ∧ n ^ 2 < 10 * (e01 + e02) ∧ 20 * e12 < n ^ 2 := by
  have hn_pos : 0 < n := by omega
  have h2a_lt : 2 * a < n := by omega
  have hna_pos : 0 < n - 2 * a := by omega
  -- 1. 2 * n^2 < 15 * e from parametric bound: 20 * a * (n - 2a) < 3 * n * (n - a)
  have h2_15 : 2 * n ^ 2 < 15 * (e01 + e02 + e12) := by
    have hfac : 20 * a * (n - 2 * a) < 3 * n * (n - a) := by
      have hz : (20 : ℤ) * a * ((n : ℤ) - 2 * a) < 3 * (n : ℤ) * ((n : ℤ) - a) := by
        have hdiff : 3 * (n : ℤ) * ((n : ℤ) - a) - 20 * a * ((n : ℤ) - 2 * a) =
            (8 * (a : ℤ) - 3 * n) * (5 * (a : ℤ) - n) := by ring
        have h1 : (0 : ℤ) < 8 * (a : ℤ) - 3 * n := by omega
        have h2 : (0 : ℤ) < 5 * (a : ℤ) - n := by omega
        nlinarith
      zify [le_of_lt h2a_lt, show a ≤ n by omega]
      exact hz
    have h1 : 100 * a * (n - 2 * a) * n ^ 2 < 15 * (n ^ 3 * (n - a)) := by
      have := Nat.mul_lt_mul_of_pos_right hfac (show 0 < 5 * n ^ 2 by positivity)
      linarith
    have h2 : 15 * (n ^ 3 * (n - a)) < 15 * (50 * a * (n - 2 * a) * (e01 + e02 + e12)) :=
      Nat.mul_lt_mul_of_pos_left hparam (by omega)
    have h3 : (50 * a * (n - 2 * a)) * (2 * n ^ 2) <
        (50 * a * (n - 2 * a)) * (15 * (e01 + e02 + e12)) := by linarith
    exact Nat.lt_of_mul_lt_mul_left h3
  -- 2. n^2 < 10 * (e01 + e02)
  have h1_10 : n ^ 2 < 10 * (e01 + e02) := by
    have h012 : (b + c) * n ^ 2 < 25 * (n - 2 * a) * (e01 + e02) := by linarith
    have h52 : 5 * (n - 2 * a) < 2 * (b + c) := by omega
    have h1 : 5 * (n - 2 * a) * n ^ 2 < 2 * (b + c) * n ^ 2 :=
      Nat.mul_lt_mul_of_pos_right h52 (by positivity)
    have h2 : 2 * ((b + c) * n ^ 2) < 2 * (25 * (n - 2 * a) * (e01 + e02)) :=
      Nat.mul_lt_mul_of_pos_left h012 (by omega)
    have h3 : (5 * (n - 2 * a)) * n ^ 2 < (5 * (n - 2 * a)) * (10 * (e01 + e02)) := by linarith
    exact Nat.lt_of_mul_lt_mul_left h3
  -- 3. 20 * e12 < n^2
  have h20_1 : 20 * e12 < n ^ 2 := by omega
  exact ⟨h2_15, h1_10, h20_1⟩

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R2.H1 := by
  intro h1 h2 V _ G n hcf h4 hcol hC5 hAnd3 hdeg h3_25 hpet h5indep hexp hmatch hdel hC hxy
  classical
  by_contra hno
  push Not at hno
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 :=
    fun V' hV' => hno V' hV'
  have heven : 2 ∣ n := dvd_trans (by decide : 2 ∣ 4) h4
  obtain ⟨C₀, C₁, C₂, hd01, hd02, hd12, huniv, hi0, hi1, hi2, h21, h10, h5C0, h5C2,
    hb01, hb02, hb12, hparam⟩ := hC
  have hsum_cards : C₀.card + C₁.card + C₂.card = n := by
    rw [← Finset.card_union_of_disjoint hd01,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      huniv, Finset.card_univ]
  have hI0 : ∀ x ∈ C₀, ∀ y ∈ C₀, ¬ G.Adj x y := fun x hx y hy hxy =>
    hi0 (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) (G.ne_of_adj hxy) hxy
  have hI1 : ∀ x ∈ C₁, ∀ y ∈ C₁, ¬ G.Adj x y := fun x hx y hy hxy =>
    hi1 (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) (G.ne_of_adj hxy) hxy
  have hI2 : ∀ x ∈ C₂, ∀ y ∈ C₂, ¬ G.Adj x y := fun x hx y hy hxy =>
    hi2 (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) (G.ne_of_adj hxy) hxy
  set e01 := ∑ u ∈ C₀, (C₁.filter (G.Adj u)).card
  set e02 := ∑ u ∈ C₀, (C₂.filter (G.Adj u)).card
  set e12 := ∑ u ∈ C₁, (C₂.filter (G.Adj u)).card
  have he_decomp : G.edgeSet.ncard = e01 + e02 + e12 :=
    edgeSet_ncard_three_indep G hd01 hd02 hd12 huniv hI0 hI1 hI2
  have hpet' : 20 * (e01 + e02 + e12) ≤ 3 * n ^ 2 := by rwa [← he_decomp]
  have hparam' : n ^ 3 * (n - C₀.card) < 50 * C₀.card * (n - 2 * C₀.card) * (e01 + e02 + e12) := by
    rwa [← he_decomp]
  -- 1. Sub-Petersen algebraic tightening
  obtain ⟨h18C1, h19C2, h3_100, h100_7, h2_25, h25_3⟩ :=
    sub_petersen_algebra hsum_cards h21 h10 h5C0 hb01 hb02 hb12 hpet'
  -- 2. Exact cross-degree product lower bounds Q0, Q1, Q2
  have h2C0 : 2 * C₀.card < n := by omega
  have h2C1 : 2 * C₁.card < n := by omega
  have h2C2 : 2 * C₂.card < n := by omega
  have hQ0_lb := color_product_lower_bound G heven hH hd01 hd02 hd12 hsum_cards
    hI0 hI1 hI2 h2C0 h2C1 h2C2
  have hQ1_lb := color_product_lower_bound G heven hH hd01.symm hd12 hd02 (by omega)
    hI1 hI0 hI2 h2C1 h2C0 h2C2
  have hQ2_lb := color_product_lower_bound G heven hH hd02.symm hd12.symm hd01 (by omega)
    hI2 hI0 hI1 h2C2 h2C0 h2C1
  -- 3. Triangle-free complement upper bounds
  have hcomp0 := color_complement_le G hcf C₀ C₁ C₂
  have hcomp1 := color_complement_le G hcf C₁ C₀ C₂
  have hcomp2 := color_complement_le G hcf C₂ C₀ C₁
  -- Align factor orders in hcomp1 and hcomp2
  have hcomp1' :
      (∑ x ∈ C₀, (C₁.filter (G.Adj x)).card * (C₂.filter (G.Adj x)).card) +
      (∑ z ∈ C₂, (C₀.filter (G.Adj z)).card * (C₁.filter (G.Adj z)).card) ≤
        C₁.card * e02 := by
    convert hcomp1 using 1
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    ring
  have hcomp2' :
      (∑ x ∈ C₀, (C₁.filter (G.Adj x)).card * (C₂.filter (G.Adj x)).card) +
      (∑ y ∈ C₁, (C₀.filter (G.Adj y)).card * (C₂.filter (G.Adj y)).card) ≤
        C₂.card * e01 := by
    convert hcomp2 using 1
    congr 1
    · apply Finset.sum_congr rfl; intro x _; ring
    · apply Finset.sum_congr rfl; intro y _; ring
  -- 4. Exact C4 common-neighbor second-moment bounds
  have huniv1 : C₁ ∪ C₀ ∪ C₂ = Finset.univ := by
    rw [← huniv]; ext x; simp only [Finset.mem_union]; tauto
  have huniv2 : C₂ ∪ C₀ ∪ C₁ = Finset.univ := by
    rw [← huniv]; ext x; simp only [Finset.mem_union]; tauto
  have hc4_0 := common_neighbor_sq_lower_bound G hcf hd01 hd02 hd12 huniv hI0
  have hc4_1 := common_neighbor_sq_lower_bound G hcf hd01.symm hd12 hd02 huniv1 hI1
  have hc4_2 := common_neighbor_sq_lower_bound G hcf hd02.symm hd12.symm hd01 huniv2 hI2
  -- 5. Box-weighted neighborhood half-set bounds for v ∈ C₀
  have hnb0 : ∀ v ∈ C₀,
      let dv := (Finset.univ.filter (G.Adj v)).card
      let sx := ∑ x ∈ C₀, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card
      let sx2 := ∑ x ∈ C₀, (Finset.univ.filter (fun w => G.Adj v w ∧ G.Adj x w)).card ^ 2
      n ≤ 2 * (C₀.card + dv) →
        ((C₀.card + dv - n / 2) * dv ≤ sx →
          n ^ 2 * sx + 50 * (C₀.card + dv - n / 2) * sx2 < 50 * sx ^ 2) ∧
        (sx ≤ (C₀.card + dv - n / 2) * dv →
          n ^ 2 * (C₀.card * dv - sx) + 50 * (n / 2 - dv) * sx2 <
            50 * (n / 2 - dv) * dv * sx) := by
    intro v hv0 dv sx sx2 hcov
    have h2dv : 2 * dv < n := by
      have h5 := h5indep (G.neighborSet v) (by
        intro a ha b hb _ hab
        exact not_adj_of_cliqueFree_three hcf ha hab hb)
      have hcard : (G.neighborSet v).ncard = dv := by
        have hset : G.neighborSet v = ((Finset.univ.filter (G.Adj v) : Finset V) : Set V) := by
          ext w; simp
        rw [hset, Set.ncard_coe_finset]
      omega
    exact (neighborhood_bot_weighted G hcf heven hH hI0 h2C0 hv0 h2dv hcov).2
  -- 6. Dispatch at the color-class balance threshold 8 * |C₀| ≤ 3 * n
  by_cases hbal : 8 * C₀.card ≤ 3 * n
  · have h4C2 : n ≤ 4 * C₂.card := by omega
    obtain ⟨S, hS1, hS2⟩ :=
      h1 V G hcf h4 hC5 hAnd3 h3_25 hpet h5indep
        ⟨C₀, C₁, C₂, hd01, hd02, hd12, huniv, hi0, hi1, hi2, h21, h10, hbal, h4C2,
          hb01, hb02, hb12,
          hQ0_lb, hQ1_lb, hQ2_lb, hcomp0, hcomp1', hcomp2', hc4_0, hc4_1, hc4_2, hnb0⟩ hxy
    exact not_lt_of_ge hS2 (hH S hS1)
  · push Not at hbal
    obtain ⟨h2_15', h1_10, h20_1⟩ :=
      near_petersen_algebra hsum_cards h5C0 hbal hb01 hb02 hparam' hpet'
    have h2_15 : 2 * n ^ 2 < 15 * G.edgeSet.ncard := by rwa [he_decomp]
    obtain ⟨S, hS1, hS2⟩ :=
      h2 V G hcf h4 hC5 hAnd3 h2_15 hpet h5indep
        ⟨C₀, C₁, C₂, hd01, hd02, hd12, huniv, hi0, hi1, hi2, h21, h10, hbal, h5C0, h18C1, h19C2,
          hb01, hb02, hb12, h20_1, h1_10,
          hQ0_lb, hQ1_lb, hQ2_lb, hcomp0, hcomp1', hcomp2', hc4_0, hc4_1, hc4_2, hnb0⟩ hxy
    exact not_lt_of_ge hS2 (hH S hS1)

end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R1_H1_R2_H1_R1
