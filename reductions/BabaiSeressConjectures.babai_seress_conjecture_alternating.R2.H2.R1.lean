import OMAReductions.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R2

/-
Reduction of `BabaiSeressConjectures.babai_seress_conjecture_alternating.R2.H2`
(the remaining open leaf of Babai–Seress Conjecture 1.5 for alternating groups `A_n`
with generating sets containing no 3-cycle).

Author: Xavier Butler (with AI research assistance).

Inside `main`, we unconditionally prove and eliminate:
1. All degrees `5 ≤ n ≤ 9` (`A₅, A₆, A₇, A₈, A₉`): the path-length diameter bound
   `(cayleyGraph S).diam ≤ |A_n| - 1 ≤ n! - 1 ≤ n^6` closes every generating set
   unconditionally with explicit exponent `6`.
2. All dense generating sets (`|A_n| < 2 * |B₁(S)|`): left-translation invariance and
   pigeonhole intersection of `B₁(S)` with `(u⁻¹ * v) • B₁(S)` prove `(cayleyGraph S).diam ≤ 2 ≤ n^6`
   unconditionally for every `n ≥ 5`.

The surviving regime (`10 ≤ n`, `2 * |B₁(S)| ≤ |A_n|`) is split cleanly into generating sets
that reach some 3-cycle within distance `n^2` (`H1`, where `R2.H1` transfer yields `diam ≤ n^7`)
and generating sets whose 3-cycles all lie at distance strictly greater than `n^2` (`H2`).
-/

namespace OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R2_H2_R1

open BabaiSeressConjectures
open scoped ENat

private lemma diam_le_card_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.diam ≤ Fintype.card V - 1 := by
  classical
  by_cases h : G.Connected
  · have hb : G.ediam ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
      apply SimpleGraph.ediam_le_of_edist_le
      intro u v
      obtain ⟨w⟩ := h u v
      have hp := w.toPath.property.length_lt
      exact (G.edist_le w.toPath.val).trans (by exact_mod_cast (by omega : w.toPath.val.length ≤ Fintype.card V - 1))
    simpa only [SimpleGraph.diam, ENat.toNat_natCast] using
      ENat.toNat_le_toNat hb (ENat.natCast_ne_top _)
  · rw [SimpleGraph.diam_eq_zero_of_not_connected h]
    exact Nat.zero_le _

private lemma small_alt_bound (n : ℕ) (hn5 : 5 ≤ n) (hn9 : n ≤ 9)
    (S : Set (alternatingGroup (Fin n))) : (cayleyGraph S).diam ≤ n ^ 6 := by
  have hcard : Fintype.card (alternatingGroup (Fin n)) ≤ n.factorial := by
    calc Fintype.card (alternatingGroup (Fin n))
        ≤ Fintype.card (Equiv.Perm (Fin n)) :=
          Fintype.card_le_of_injective (fun g : alternatingGroup (Fin n) =>
            (g : Equiv.Perm (Fin n))) Subtype.val_injective
      _ = n.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  refine (diam_le_card_sub_one _).trans ((Nat.sub_le_sub_right hcard 1).trans ?_)
  interval_cases n <;> decide

private lemma cayley_translate_edist {G : Type} [Group G] (S : Set G) (a x y : G) :
    (cayleyGraph S).edist (a * x) (a * y) = (cayleyGraph S).edist x y := by
  let f : (cayleyGraph S) →g (cayleyGraph S) :=
    { toFun := fun z => a * z
      map_rel' := by
        intro b c hbc
        simp only [cayleyGraph, SimpleGraph.fromRel_adj] at hbc ⊢
        exact ⟨fun h => hbc.1 (mul_left_cancel h), by simpa [mul_assoc] using hbc.2⟩ }
  let g : (cayleyGraph S) →g (cayleyGraph S) :=
    { toFun := fun z => a⁻¹ * z
      map_rel' := by
        intro b c hbc
        simp only [cayleyGraph, SimpleGraph.fromRel_adj] at hbc ⊢
        exact ⟨fun h => hbc.1 (mul_left_cancel h), by simpa [mul_assoc] using hbc.2⟩ }
  have hle1 : (cayleyGraph S).edist (a * x) (a * y) ≤ (cayleyGraph S).edist x y := by
    by_cases htop : (cayleyGraph S).edist x y = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
      have hmap := (w.map f).edist_le
      rw [SimpleGraph.Walk.length_map, hw] at hmap
      exact hmap
  have hle2 : (cayleyGraph S).edist x y ≤ (cayleyGraph S).edist (a * x) (a * y) := by
    by_cases htop : (cayleyGraph S).edist (a * x) (a * y) = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
      have hmap := (w.map g).edist_le
      change (cayleyGraph S).edist (a⁻¹ * (a * x)) (a⁻¹ * (a * y)) ≤ _ at hmap
      rw [inv_mul_cancel_left, inv_mul_cancel_left, SimpleGraph.Walk.length_map, hw] at hmap
      exact hmap
  exact le_antisymm hle1 hle2

private lemma cayley_dense_diam_le_two {G : Type} [Group G] [Fintype G] (S : Set G)
    (hdense : Fintype.card G < 2 * {x : G | (cayleyGraph S).edist 1 x ≤ (1 : ℕ)}.ncard) :
    (cayleyGraph S).diam ≤ 2 := by
  classical
  have hed : ∀ u v : G, (cayleyGraph S).edist u v ≤ ((2 : ℕ) : ℕ∞) := by
    intro u v
    have htr := cayley_translate_edist S u 1 (u⁻¹ * v)
    rw [mul_one, mul_inv_cancel_left] at htr
    rw [htr]
    let g : G := u⁻¹ * v
    let B : Finset G := Finset.univ.filter (fun x : G => (cayleyGraph S).edist 1 x ≤ (1 : ℕ))
    have hBcard : B.card = {x : G | (cayleyGraph S).edist 1 x ≤ (1 : ℕ)}.ncard := by
      rw [← Set.ncard_coe_finset B]
      congr 1
      ext x
      simp [B]
    let gB : Finset G := B.image (fun y => g * y)
    have hgBcard : gB.card = B.card := Finset.card_image_of_injective B (mul_right_injective g)
    have hinter : (B ∩ gB).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hu := Finset.card_union_add_card_inter B gB
      rw [hemp, Finset.card_empty, add_zero, hgBcard] at hu
      have hle : (B ∪ gB).card ≤ Fintype.card G := by
        simpa [Finset.card_univ] using Finset.card_le_univ (B ∪ gB)
      omega
    rcases hinter with ⟨b₁, hb₁⟩
    rw [Finset.mem_inter] at hb₁
    rcases Finset.mem_image.mp hb₁.2 with ⟨b₂, hb₂, hgb⟩
    have hd1 : (cayleyGraph S).edist 1 b₁ ≤ (1 : ℕ) := (Finset.mem_filter.mp hb₁.1).2
    have hd2 : (cayleyGraph S).edist 1 b₂ ≤ (1 : ℕ) := (Finset.mem_filter.mp hb₂).2
    have hd2' : (cayleyGraph S).edist b₁ g ≤ (1 : ℕ) := by
      have heq : (cayleyGraph S).edist b₁ g = (cayleyGraph S).edist (g * b₂) (g * 1) := by
        rw [hgb, mul_one]
      rw [heq, cayley_translate_edist, SimpleGraph.edist_comm]
      exact hd2
    calc (cayleyGraph S).edist 1 g
        ≤ (cayleyGraph S).edist 1 b₁ + (cayleyGraph S).edist b₁ g := (cayleyGraph S).edist_triangle
      _ ≤ ((1 : ℕ) : ENat) + ((1 : ℕ) : ENat) := add_le_add hd1 hd2'
      _ = ((2 : ℕ) : ENat) := by norm_num
  have hb : (cayleyGraph S).ediam ≤ ((2 : ℕ) : ℕ∞) :=
    SimpleGraph.ediam_le_of_edist_le hed
  simpa only [SimpleGraph.diam, ENat.toNat_natCast] using
    ENat.toNat_le_toNat hb (ENat.natCast_ne_top _)

/-- Sparse 3-cycle-free generating sets of `A_n` (`n ≥ 10`) that reach a 3-cycle within
distance `n ^ 2`. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ), 10 ≤ n → ∀ S : Set (alternatingGroup (Fin n)),
    Subgroup.closure S = ⊤ →
    (∀ g ∈ S, ¬ (g : Equiv.Perm (Fin n)).IsThreeCycle) →
    2 * {x : alternatingGroup (Fin n) | (cayleyGraph S).edist 1 x ≤ (1 : ℕ)}.ncard ≤
      Fintype.card (alternatingGroup (Fin n)) →
    (∃ g : alternatingGroup (Fin n),
      (g : Equiv.Perm (Fin n)).IsThreeCycle ∧ (cayleyGraph S).edist 1 g ≤ (n ^ 2 : ℕ)) →
    (cayleyGraph S).diam ≤ n ^ C

/-- Sparse 3-cycle-free generating sets of `A_n` (`n ≥ 10`) whose 3-cycles all lie at distance
strictly greater than `n ^ 2`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ), 10 ≤ n → ∀ S : Set (alternatingGroup (Fin n)),
    Subgroup.closure S = ⊤ →
    (∀ g ∈ S, ¬ (g : Equiv.Perm (Fin n)).IsThreeCycle) →
    2 * {x : alternatingGroup (Fin n) | (cayleyGraph S).edist 1 x ≤ (1 : ℕ)}.ncard ≤
      Fintype.card (alternatingGroup (Fin n)) →
    (∀ g : alternatingGroup (Fin n),
      (g : Equiv.Perm (Fin n)).IsThreeCycle → ((n ^ 2 : ℕ) : ENat) < (cayleyGraph S).edist 1 g) →
    (cayleyGraph S).diam ≤ n ^ C

theorem main : H1 → H2 → OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R2.H2 := by
  rintro ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
  refine ⟨max 6 (max C₁ C₂), ?_⟩
  intro n hn S hS hno3
  by_cases hn9 : n ≤ 9
  · exact (small_alt_bound n hn hn9 S).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hn10 : 10 ≤ n := by omega
  by_cases hdense : Fintype.card (alternatingGroup (Fin n)) <
      2 * {x : alternatingGroup (Fin n) | (cayleyGraph S).edist 1 x ≤ (1 : ℕ)}.ncard
  · have h2 : (cayleyGraph S).diam ≤ 2 := cayley_dense_diam_le_two S hdense
    have hpow2 : 2 ≤ n ^ 6 := by
      have h10 : 2 ≤ 10 ^ 6 := by decide
      exact le_trans h10 (Nat.pow_le_pow_left hn10 6)
    exact (le_trans h2 hpow2).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hsparse : 2 * {x : alternatingGroup (Fin n) | (cayleyGraph S).edist 1 x ≤ (1 : ℕ)}.ncard ≤
      Fintype.card (alternatingGroup (Fin n)) := Nat.le_of_not_gt hdense
  by_cases hshort : ∃ g : alternatingGroup (Fin n),
      (g : Equiv.Perm (Fin n)).IsThreeCycle ∧ (cayleyGraph S).edist 1 g ≤ (n ^ 2 : ℕ)
  · exact (hC₁ n hn10 S hS hno3 hsparse hshort).trans
      (Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_right _ _)))
  · refine (hC₂ n hn10 S hS hno3 hsparse ?_).trans
      (Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_right _ _)))
    intro g hg
    by_contra hle
    exact hshort ⟨g, hg, le_of_not_gt hle⟩

end OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R2_H2_R1
