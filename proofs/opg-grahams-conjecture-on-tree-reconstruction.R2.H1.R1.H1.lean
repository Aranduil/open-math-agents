import OMAReductions.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1
import Mathlib

namespace OMA.Proof_R2_H1_R1_H1

open OMA.S_opg_grahams_conjecture_on_tree_reconstruction SimpleGraph Finset
open scoped Classical

private abbrev Gr := Σ V : Type, SimpleGraph V

private noncomputable def deg (X : Gr) (v : X.1) : ℕ :=
  Nat.card (X.2.neighborSet v)

private noncomputable def exc (X : Gr) (v : X.1) : ℤ :=
  (deg X v : ℤ) - 2

private lemma lineStep_finite (X : Gr) [Finite X.1] : Finite (lineStep X).1 := by
  change Finite X.2.edgeSet
  infer_instance

private lemma lineStep_iter_finite (X : Gr) [Finite X.1] :
    ∀ k : ℕ, Finite (lineStep^[k] X).1
  | 0 => ‹Finite X.1›
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      have := lineStep_iter_finite X k
      exact lineStep_finite _

private lemma deg_eq_degree (X : Gr) [Fintype X.1] [DecidableRel X.2.Adj] (v : X.1) :
    deg X v = X.2.degree v := by
  unfold deg
  rw [Nat.card_eq_fintype_card, X.2.card_neighborSet_eq_degree]

private lemma deg_mk_eq_degree {V : Type} (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : deg ⟨V, G⟩ v = G.degree v := by
  unfold deg
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]

private lemma lineDeg_aux {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) :
    (G.lineGraph.degree ⟨s(u, v), h⟩ : ℤ) =
      ((G.degree u : ℤ) - 1) + ((G.degree v : ℤ) - 1) := by
  let e : G.edgeSet := ⟨s(u, v), h⟩
  let T := G.lineGraph.neighborFinset e
  have ht : (T.image Subtype.val) = (G.incidenceFinset u ∪ G.incidenceFinset v).erase s(u, v) := by
    ext z
    rw [mem_image, mem_erase, mem_union, G.incidenceFinset_eq_filter, G.incidenceFinset_eq_filter,
      mem_filter, mem_filter, mem_edgeFinset]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨ne, t, ht, htw⟩ := lineGraph_adj_iff_exists.mp ((G.lineGraph.mem_neighborFinset e w).mp hw)
      refine ⟨fun eq => ne (Subtype.ext eq.symm), ?_⟩
      rcases Sym2.mem_iff.mp ht with rfl | rfl
      · exact Or.inl ⟨w.property, htw⟩
      · exact Or.inr ⟨w.property, htw⟩
    · rintro ⟨ne, ⟨he, hu⟩ | ⟨he, hv⟩⟩
      · exact ⟨⟨z, he⟩, (G.lineGraph.mem_neighborFinset _ _).mpr
          (lineGraph_adj_iff_exists.mpr ⟨fun t => ne (congrArg Subtype.val t.symm),
            u, Sym2.mem_iff.mpr (.inl rfl), hu⟩), rfl⟩
      · exact ⟨⟨z, he⟩, (G.lineGraph.mem_neighborFinset _ _).mpr
          (lineGraph_adj_iff_exists.mpr ⟨fun t => ne (congrArg Subtype.val t.symm),
            v, Sym2.mem_iff.mpr (.inr rfl), hv⟩), rfl⟩
  have hi : G.incidenceFinset u ∩ G.incidenceFinset v = {s(u, v)} := by
    ext z
    rw [mem_inter, mem_singleton, G.incidenceFinset_eq_filter, G.incidenceFinset_eq_filter,
      mem_filter, mem_filter, mem_edgeFinset]
    exact ⟨fun hh => (Sym2.mem_and_mem_iff h.ne).mp ⟨hh.1.2, hh.2.2⟩,
      by rintro rfl; exact ⟨⟨h, Sym2.mem_iff.mpr (.inl rfl)⟩, ⟨h, Sym2.mem_iff.mpr (.inr rfl)⟩⟩⟩
  have hc := card_union_add_card_inter (G.incidenceFinset u) (G.incidenceFinset v)
  rw [hi, card_singleton, G.card_incidenceFinset_eq_degree, G.card_incidenceFinset_eq_degree] at hc
  have hm : s(u, v) ∈ G.incidenceFinset u ∪ G.incidenceFinset v :=
    mem_union_left _ ((G.mem_incidenceFinset _ _).mpr ((G.mem_incidenceSet _ _).mpr h))
  have eq := congrArg Finset.card ht
  rw [card_image_of_injective _ Subtype.val_injective, card_erase_of_mem hm] at eq
  change (T.card : ℤ) = _
  have := card_pos.mpr ⟨_, hm⟩
  omega

private lemma deg_lineStep (X : Gr) [Finite X.1] {u v : X.1} (h : X.2.Adj u v) :
    (deg (lineStep X) ⟨s(u, v), h⟩ : ℤ) = (deg X u : ℤ) + (deg X v : ℤ) - 2 := by
  have := Fintype.ofFinite X.1
  have := lineStep_finite X
  have := Fintype.ofFinite (lineStep X).1
  rw [deg_eq_degree X u, deg_eq_degree X v]
  change (Nat.card (X.2.lineGraph.neighborSet ⟨s(u, v), h⟩) : ℤ) = _
  rw [Nat.card_eq_fintype_card, X.2.lineGraph.card_neighborSet_eq_degree]
  have h1 := lineDeg_aux X.2 h
  omega

private lemma exc_lineStep (X : Gr) [Finite X.1] {u v : X.1} (h : X.2.Adj u v) :
    exc (lineStep X) ⟨s(u, v), h⟩ = exc X u + exc X v := by
  unfold exc
  rw [deg_lineStep X h]
  omega

private lemma handshake_bound (X : Gr) [Finite X.1] (B : ℝ)
    (hB : ∀ v : X.1, (deg X v : ℝ) ≤ B) :
    2 * (Nat.card (lineStep X).1 : ℝ) ≤ B * (Nat.card X.1 : ℝ) := by
  have := Fintype.ofFinite X.1
  have hs : (∑ v : X.1, (X.2.degree v : ℝ)) = 2 * (Nat.card (lineStep X).1 : ℝ) := by
    change _ = 2 * (Nat.card X.2.edgeSet : ℝ)
    rw [Nat.card_eq_fintype_card, card_edgeSet]
    exact_mod_cast X.2.sum_degrees_eq_twice_card_edges
  calc
    2 * (Nat.card (lineStep X).1 : ℝ) = ∑ v : X.1, (X.2.degree v : ℝ) := hs.symm
    _ = ∑ v : X.1, (deg X v : ℝ) := by
          refine sum_congr rfl fun v _ => ?_
          rw [deg_eq_degree]
    _ ≤ ∑ _v : X.1, B := sum_le_sum fun v _ => hB v
    _ = B * (Nat.card X.1 : ℝ) := by
          rw [sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, mul_comm]

private lemma adj_deg_pos (X : Gr) [Finite X.1] {u v : X.1} (h : X.2.Adj u v) :
    1 ≤ deg X u := by
  have := Fintype.ofFinite X.1
  rw [deg_eq_degree]
  exact (X.2.degree_pos_iff_exists_adj u).mpr ⟨v, h⟩

private lemma adj_exc_ge (X : Gr) [Finite X.1] {u v : X.1} (h : X.2.Adj u v) :
    -1 ≤ exc X u := by
  have := adj_deg_pos X h
  unfold exc
  omega

private lemma deg_le_two_step (X : Gr) [Finite X.1]
    (h : ∀ v : X.1, deg X v ≤ 2) :
    ∀ e : (lineStep X).1, deg (lineStep X) e ≤ 2 := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
      have huv : X.2.Adj u v := he
      have hd := deg_lineStep X huv
      have hu := h u
      have hv := h v
      omega

private lemma deg_le_two_iter (X : Gr) [Finite X.1] (N : ℕ)
    (h : ∀ v : (lineStep^[N] X).1, deg (lineStep^[N] X) v ≤ 2) :
    ∀ k ≥ N, ∀ v : (lineStep^[k] X).1, deg (lineStep^[k] X) v ≤ 2 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
      rw [Function.iterate_succ_apply']
      have := lineStep_iter_finite X k
      exact deg_le_two_step (lineStep^[k] X) ih

private lemma lineGraph_adj_of_share_left (X : Gr) {a b c : X.1}
    (hab : X.2.Adj a b) (hac : X.2.Adj a c) (hbc : b ≠ c) :
    (lineStep X).2.Adj ⟨s(a, b), hab⟩ ⟨s(a, c), hac⟩ := by
  refine lineGraph_adj_iff_exists.mpr ⟨?_, a, Sym2.mem_iff.mpr (.inl rfl), Sym2.mem_iff.mpr (.inl rfl)⟩
  intro heq
  have hsym : s(a, b) = s(a, c) := congrArg Subtype.val heq
  rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, h⟩
  · exact hbc h
  · exact hab.ne h.symm

private lemma lineGraph_adj_of_share_mid (X : Gr) {a b c : X.1}
    (hab : X.2.Adj a b) (hbc : X.2.Adj b c) (hac : a ≠ c) :
    (lineStep X).2.Adj ⟨s(a, b), hab⟩ ⟨s(b, c), hbc⟩ := by
  refine lineGraph_adj_iff_exists.mpr ⟨?_, b, Sym2.mem_iff.mpr (.inr rfl), Sym2.mem_iff.mpr (.inl rfl)⟩
  intro heq
  have hsym : s(a, b) = s(b, c) := congrArg Subtype.val heq
  rcases Sym2.eq_iff.mp hsym with ⟨h, _⟩ | ⟨h, _⟩
  · exact hab.ne h
  · exact hac h

private def HasTri (X : Gr) (t : ℤ) : Prop :=
  ∃ a b c : X.1, X.2.Adj a b ∧ X.2.Adj b c ∧ X.2.Adj c a ∧
    t ≤ exc X a ∧ t ≤ exc X b ∧ t ≤ exc X c

private lemma HasTri.step {X : Gr} [Finite X.1] {t : ℤ} (h : HasTri X t) :
    HasTri (lineStep X) (2 * t) := by
  obtain ⟨a, b, c, hab, hbc, hca, ha, hb, hc⟩ := h
  refine ⟨⟨s(a, b), hab⟩, ⟨s(b, c), hbc⟩, ⟨s(c, a), hca⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lineGraph_adj_of_share_mid X hab hbc hca.ne.symm
  · exact lineGraph_adj_of_share_mid X hbc hca hab.ne.symm
  · exact lineGraph_adj_of_share_mid X hca hab hbc.ne.symm
  · rw [exc_lineStep X hab]; omega
  · rw [exc_lineStep X hbc]; omega
  · rw [exc_lineStep X hca]; omega

private lemma HasTri.iter {X : Gr} [Finite X.1] {t : ℤ} (h : HasTri X t) :
    ∀ m : ℕ, HasTri (lineStep^[m] X) ((2 : ℤ) ^ m * t)
  | 0 => by simpa using h
  | m + 1 => by
      rw [Function.iterate_succ_apply']
      have := lineStep_iter_finite X m
      have ih := HasTri.iter h m
      have hs := ih.step
      simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hs

private lemma HasTri.mono {X : Gr} {t₁ t₂ : ℤ} (h : HasTri X t₁) (hle : t₂ ≤ t₁) :
    HasTri X t₂ := by
  obtain ⟨a, b, c, hab, hbc, hca, ha, hb, hc⟩ := h
  exact ⟨a, b, c, hab, hbc, hca, hle.trans ha, hle.trans hb, hle.trans hc⟩

private lemma hasTri_of_deg_ge_four (X : Gr) [Finite X.1] (v : X.1) (hd : 4 ≤ deg X v) :
    HasTri (lineStep X) ((deg X v : ℤ) - 3) := by
  have := Fintype.ofFinite X.1
  have hcard : 3 ≤ (X.2.neighborFinset v).card := by
    rw [X.2.card_neighborFinset_eq_degree, ← deg_eq_degree]
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
  rw [Finset.card_eq_three] at hScard
  obtain ⟨w₁, w₂, w₃, h12, h13, h23, rfl⟩ := hScard
  have hw₁ : X.2.Adj v w₁ := (X.2.mem_neighborFinset v w₁).mp (hSsub (by simp))
  have hw₂ : X.2.Adj v w₂ := (X.2.mem_neighborFinset v w₂).mp (hSsub (by simp))
  have hw₃ : X.2.Adj v w₃ := (X.2.mem_neighborFinset v w₃).mp (hSsub (by simp))
  refine ⟨⟨s(v, w₁), hw₁⟩, ⟨s(v, w₂), hw₂⟩, ⟨s(v, w₃), hw₃⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lineGraph_adj_of_share_left X hw₁ hw₂ h12
  · exact lineGraph_adj_of_share_left X hw₂ hw₃ h23
  · exact lineGraph_adj_of_share_left X hw₃ hw₁ h13.symm
  · rw [exc_lineStep X hw₁]; have := adj_exc_ge X hw₁.symm; unfold exc at *; omega
  · rw [exc_lineStep X hw₂]; have := adj_exc_ge X hw₂.symm; unfold exc at *; omega
  · rw [exc_lineStep X hw₃]; have := adj_exc_ge X hw₃.symm; unfold exc at *; omega

private lemma hasTri_three_of_deg3_adj_deg2 (X : Gr) [Finite X.1]
    {v₀ w₁ : X.1} (hvw : X.2.Adj v₀ w₁) (hv₀ : 3 ≤ deg X v₀) (hw₁ : 2 ≤ deg X w₁) :
    HasTri (lineStep^[3] X) 1 := by
  have := Fintype.ofFinite X.1
  have hw₁_mem : w₁ ∈ X.2.neighborFinset v₀ := (X.2.mem_neighborFinset v₀ w₁).mpr hvw
  have hcard1 : 2 ≤ ((X.2.neighborFinset v₀).erase w₁).card := by
    rw [card_erase_of_mem hw₁_mem, X.2.card_neighborFinset_eq_degree, ← deg_eq_degree]
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard1
  rw [Finset.card_eq_two] at hScard
  obtain ⟨w₂, w₃, h23, rfl⟩ := hScard
  have hw₂_er : w₂ ∈ (X.2.neighborFinset v₀).erase w₁ := hSsub (by simp)
  have hw₃_er : w₃ ∈ (X.2.neighborFinset v₀).erase w₁ := hSsub (by simp)
  have h21 : w₂ ≠ w₁ := (mem_erase.mp hw₂_er).1
  have h31 : w₃ ≠ w₁ := (mem_erase.mp hw₃_er).1
  have hw₂ : X.2.Adj v₀ w₂ := (X.2.mem_neighborFinset v₀ w₂).mp (mem_erase.mp hw₂_er).2
  have hw₃ : X.2.Adj v₀ w₃ := (X.2.mem_neighborFinset v₀ w₃).mp (mem_erase.mp hw₃_er).2
  have hv₀_mem : v₀ ∈ X.2.neighborFinset w₁ := (X.2.mem_neighborFinset w₁ v₀).mpr hvw.symm
  have hcard2 : 1 ≤ ((X.2.neighborFinset w₁).erase v₀).card := by
    rw [card_erase_of_mem hv₀_mem, X.2.card_neighborFinset_eq_degree, ← deg_eq_degree]
    omega
  obtain ⟨z, hz_er⟩ := Finset.card_pos.mp (by omega : 0 < ((X.2.neighborFinset w₁).erase v₀).card)
  have hzv₀ : z ≠ v₀ := (mem_erase.mp hz_er).1
  have hz : X.2.Adj w₁ z := (X.2.mem_neighborFinset w₁ z).mp (mem_erase.mp hz_er).2
  let X₁ := lineStep X
  have : Finite X₁.1 := lineStep_finite X
  let e₁ : X₁.1 := ⟨s(v₀, w₁), hvw⟩
  let e₂ : X₁.1 := ⟨s(v₀, w₂), hw₂⟩
  let e₃ : X₁.1 := ⟨s(v₀, w₃), hw₃⟩
  let e₄ : X₁.1 := ⟨s(w₁, z), hz⟩
  have he12 : X₁.2.Adj e₁ e₂ := lineGraph_adj_of_share_left X hvw hw₂ h21.symm
  have he13 : X₁.2.Adj e₁ e₃ := lineGraph_adj_of_share_left X hvw hw₃ h31.symm
  have he23 : X₁.2.Adj e₂ e₃ := lineGraph_adj_of_share_left X hw₂ hw₃ h23
  have he14 : X₁.2.Adj e₁ e₄ := lineGraph_adj_of_share_mid X hvw hz hzv₀.symm
  have hne42 : e₄ ≠ e₂ := by
    intro h
    have hv_in : v₀ ∈ s(w₁, z) := by
      have : s(w₁, z) = s(v₀, w₂) := congrArg Subtype.val h
      rw [this]; exact Sym2.mem_iff.mpr (.inl rfl)
    rcases Sym2.mem_iff.mp hv_in with h1 | h1
    · exact hvw.ne h1
    · exact hzv₀ h1.symm
  have hne43 : e₄ ≠ e₃ := by
    intro h
    have hv_in : v₀ ∈ s(w₁, z) := by
      have : s(w₁, z) = s(v₀, w₃) := congrArg Subtype.val h
      rw [this]; exact Sym2.mem_iff.mpr (.inl rfl)
    rcases Sym2.mem_iff.mp hv_in with h1 | h1
    · exact hvw.ne h1
    · exact hzv₀ h1.symm
  have hex1 : 1 ≤ exc X₁ e₁ := by
    rw [exc_lineStep X hvw]; unfold exc; omega
  have hex2 : 0 ≤ exc X₁ e₂ := by
    rw [exc_lineStep X hw₂]; have := adj_exc_ge X hw₂.symm; unfold exc at *; omega
  have hex3 : 0 ≤ exc X₁ e₃ := by
    rw [exc_lineStep X hw₃]; have := adj_exc_ge X hw₃.symm; unfold exc at *; omega
  have hex4 : -1 ≤ exc X₁ e₄ := by
    rw [exc_lineStep X hz]; have := adj_exc_ge X hz.symm; unfold exc at *; omega
  let X₂ := lineStep X₁
  have : Finite X₂.1 := lineStep_finite X₁
  let f₂ : X₂.1 := ⟨s(e₁, e₂), he12⟩
  let f₃ : X₂.1 := ⟨s(e₁, e₃), he13⟩
  let f₄ : X₂.1 := ⟨s(e₁, e₄), he14⟩
  let f₂₃ : X₂.1 := ⟨s(e₂, e₃), he23⟩
  have hf23 : X₂.2.Adj f₂ f₃ := lineGraph_adj_of_share_left X₁ he12 he13 he23.ne
  have hf24 : X₂.2.Adj f₂ f₄ := lineGraph_adj_of_share_left X₁ he12 he14 hne42.symm
  have hf2_23 : X₂.2.Adj f₂ f₂₃ := lineGraph_adj_of_share_mid X₁ he12 he23 he13.ne
  have hne_f34 : f₃ ≠ f₄ := by
    intro h
    have hsym : s(e₁, e₃) = s(e₁, e₄) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hsym with ⟨_, h'⟩ | ⟨_, h'⟩
    · exact hne43 h'.symm
    · exact he13.ne h'.symm
  have hne_f3_23 : f₃ ≠ f₂₃ := by
    intro h
    have hm : e₁ ∈ s(e₂, e₃) := by
      have : s(e₁, e₃) = s(e₂, e₃) := congrArg Subtype.val h
      rw [← this]; exact Sym2.mem_iff.mpr (.inl rfl)
    rcases Sym2.mem_iff.mp hm with h1 | h1
    · exact he12.ne h1
    · exact he13.ne h1
  have hne_f4_23 : f₄ ≠ f₂₃ := by
    intro h
    have hm : e₁ ∈ s(e₂, e₃) := by
      have : s(e₁, e₄) = s(e₂, e₃) := congrArg Subtype.val h
      rw [← this]; exact Sym2.mem_iff.mpr (.inl rfl)
    rcases Sym2.mem_iff.mp hm with h1 | h1
    · exact he12.ne h1
    · exact he13.ne h1
  have hfx2 : 1 ≤ exc X₂ f₂ := by rw [exc_lineStep X₁ he12]; omega
  have hfx3 : 1 ≤ exc X₂ f₃ := by rw [exc_lineStep X₁ he13]; omega
  have hfx4 : 0 ≤ exc X₂ f₄ := by rw [exc_lineStep X₁ he14]; omega
  have hfx23 : 0 ≤ exc X₂ f₂₃ := by rw [exc_lineStep X₁ he23]; omega
  change HasTri (lineStep X₂) 1
  refine ⟨⟨s(f₂, f₃), hf23⟩, ⟨s(f₂, f₄), hf24⟩, ⟨s(f₂, f₂₃), hf2_23⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lineGraph_adj_of_share_left X₂ hf23 hf24 hne_f34
  · exact lineGraph_adj_of_share_left X₂ hf24 hf2_23 hne_f4_23
  · exact lineGraph_adj_of_share_left X₂ hf2_23 hf23 hne_f3_23.symm
  · rw [exc_lineStep X₂ hf23]; omega
  · rw [exc_lineStep X₂ hf24]; omega
  · rw [exc_lineStep X₂ hf2_23]; omega

-- Local maximum and neighborhood excess deficit lemmas

private def IsLocalMax (X : Gr) (v : X.1) : Prop :=
  ∀ w : X.1, X.2.Adj v w → exc X w ≤ exc X v

private def GoodAt (X : Gr) (v : X.1) (d : ℕ) : Prop :=
  d + 3 ≤ Nat.card { w : X.1 // X.2.Adj v w ∧ exc X v - exc X w ≤ (d : ℤ) }

private lemma localMax_parent (X : Gr) [Finite X.1] {x y : X.1} (hxy : X.2.Adj x y)
    (hlm : IsLocalMax (lineStep X) ⟨s(x, y), hxy⟩) :
    ∀ w : X.1, X.2.Adj x w → exc X w ≤ exc X y := by
  intro w hxw
  by_cases hwy : w = y
  · subst hwy; exact le_rfl
  · have hadj := lineGraph_adj_of_share_left X hxy hxw (Ne.symm hwy)
    have hle := hlm ⟨s(x, w), hxw⟩ hadj
    rw [exc_lineStep X hxy, exc_lineStep X hxw] at hle
    omega

private lemma goodAt_lineStep_base (X : Gr) [Finite X.1]
    {p q : X.1} (hpq : X.2.Adj p q)
    (he : 5 ≤ exc (lineStep X) ⟨s(p, q), hpq⟩) :
    ∃ d : ℕ, (d : ℤ) < exc (lineStep X) ⟨s(p, q), hpq⟩ ∧
      GoodAt (lineStep X) ⟨s(p, q), hpq⟩ d := by
  have := Fintype.ofFinite X.1
  have := lineStep_finite X
  have := Fintype.ofFinite (lineStep X).1
  suffices hsym : ∀ {a b : X.1} (hab : X.2.Adj a b),
      exc X b ≤ exc X a → 5 ≤ exc (lineStep X) ⟨s(a, b), hab⟩ →
      ∃ d : ℕ, (d : ℤ) < exc (lineStep X) ⟨s(a, b), hab⟩ ∧
        GoodAt (lineStep X) ⟨s(a, b), hab⟩ d by
    by_cases hle : exc X q ≤ exc X p
    · exact hsym hpq hle he
    · have hswap : (⟨s(p, q), hpq⟩ : (lineStep X).1) = ⟨s(q, p), hpq.symm⟩ :=
        Subtype.ext Sym2.eq_swap
      rw [hswap] at he ⊢
      exact hsym hpq.symm (by omega) he
  intro a b hab hba heab
  have heu : exc (lineStep X) ⟨s(a, b), hab⟩ = exc X a + exc X b := exc_lineStep X hab
  by_cases hb2 : 2 ≤ exc X b
  · let d : ℕ := deg (lineStep X) ⟨s(a, b), hab⟩ - 3
    have hdeg_u : (deg (lineStep X) ⟨s(a, b), hab⟩ : ℤ) = exc (lineStep X) ⟨s(a, b), hab⟩ + 2 := by
      unfold exc; omega
    have hd_cast : (d : ℤ) = exc (lineStep X) ⟨s(a, b), hab⟩ - 1 := by
      dsimp only [d]; omega
    refine ⟨d, by omega, ?_⟩
    unfold GoodAt
    have hall : ∀ w : (lineStep X).1, (lineStep X).2.Adj ⟨s(a, b), hab⟩ w →
        exc (lineStep X) ⟨s(a, b), hab⟩ - exc (lineStep X) w ≤ (d : ℤ) := by
      intro w huw
      obtain ⟨_, z, hzu, hzw⟩ := lineGraph_adj_iff_exists.mp huw
      rcases w with ⟨e, he_mem⟩
      induction e using Sym2.ind with
      | _ r s =>
          have hrs : X.2.Adj r s := he_mem
          have hzr : z = r ∨ z = s := Sym2.mem_iff.mp hzw
          have hza : z = a ∨ z = b := Sym2.mem_iff.mp hzu
          have hz_ge : 2 ≤ exc X z := by
            rcases hza with rfl | rfl <;> omega
          have hex_w : 1 ≤ exc (lineStep X) ⟨s(r, s), hrs⟩ := by
            rw [exc_lineStep X hrs]
            rcases hzr with rfl | rfl
            · have := adj_exc_ge X hrs.symm; omega
            · have := adj_exc_ge X hrs; omega
          omega
    have hcard_eq :
        Nat.card { w : (lineStep X).1 // (lineStep X).2.Adj ⟨s(a, b), hab⟩ w ∧
          exc (lineStep X) ⟨s(a, b), hab⟩ - exc (lineStep X) w ≤ (d : ℤ) } =
        deg (lineStep X) ⟨s(a, b), hab⟩ := by
      unfold deg
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun x => ⟨x.1, x.2.1⟩
          invFun := fun x => ⟨x.1, x.2, hall x.1 x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcard_eq]
    omega
  · have ha4 : 4 ≤ exc X a := by omega
    refine ⟨2, by omega, ?_⟩
    unfold GoodAt
    let f : { x : X.1 // X.2.Adj a x ∧ x ≠ b } →
        { w : (lineStep X).1 // (lineStep X).2.Adj ⟨s(a, b), hab⟩ w ∧
          exc (lineStep X) ⟨s(a, b), hab⟩ - exc (lineStep X) w ≤ ((2 : ℕ) : ℤ) } :=
      fun x => ⟨⟨s(a, x.1), x.2.1⟩,
        lineGraph_adj_of_share_left X hab x.2.1 (Ne.symm x.2.2), by
          rw [exc_lineStep X hab, exc_lineStep X x.2.1]
          have := adj_exc_ge X x.2.1.symm
          omega⟩
    have hfinj : Function.Injective f := by
      rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
      have hsym : s(a, x₁) = s(a, x₂) := congrArg (fun t => t.1.1) heq
      ext
      rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd h.symm hx₁.1.ne
    have hle_card : Nat.card { x : X.1 // X.2.Adj a x ∧ x ≠ b } ≤
        Nat.card { w : (lineStep X).1 // (lineStep X).2.Adj ⟨s(a, b), hab⟩ w ∧
          exc (lineStep X) ⟨s(a, b), hab⟩ - exc (lineStep X) w ≤ ((2 : ℕ) : ℤ) } := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective f hfinj
    have hcard_dom : Nat.card { x : X.1 // X.2.Adj a x ∧ x ≠ b } = deg X a - 1 := by
      rw [Nat.card_eq_fintype_card, deg_eq_degree]
      have hbij : Fintype.card { x : X.1 // X.2.Adj a x ∧ x ≠ b } =
          ((X.2.neighborFinset a).erase b).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr ?_
        exact
          { toFun := fun x => ⟨x.1, mem_erase.mpr ⟨x.2.2, (X.2.mem_neighborFinset a x.1).mpr x.2.1⟩⟩
            invFun := fun x => ⟨x.1, (X.2.mem_neighborFinset a x.1).mp (mem_erase.mp x.2).2,
              (mem_erase.mp x.2).1⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hbij, card_erase_of_mem ((X.2.mem_neighborFinset a b).mpr hab),
        X.2.card_neighborFinset_eq_degree]
    have hdeg_a : 6 ≤ deg X a := by unfold exc at ha4; omega
    omega

private lemma goodAt_step_strict (X : Gr) [Finite X.1] {x y : X.1} (hxy : X.2.Adj x y)
    (hlm : IsLocalMax (lineStep X) ⟨s(x, y), hxy⟩)
    (hlt : exc X y < exc X x) {d : ℕ} (hgood : GoodAt X x d) :
    ∃ d' : ℕ, d' < d ∧ GoodAt (lineStep X) ⟨s(x, y), hxy⟩ d' := by
  have := Fintype.ofFinite X.1
  have := lineStep_finite X
  have := Fintype.ofFinite (lineStep X).1
  have hmax : ∀ w : X.1, X.2.Adj x w → exc X w ≤ exc X y := localMax_parent X hxy hlm
  let S : Finset X.1 := univ.filter (fun w => X.2.Adj x w ∧ exc X x - exc X w ≤ (d : ℤ))
  have hScard : d + 3 ≤ S.card := by
    have : Nat.card { w : X.1 // X.2.Adj x w ∧ exc X x - exc X w ≤ (d : ℤ) } = S.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact this ▸ hgood
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hw₀' := (mem_filter.mp hw₀).2
  have hr_le : exc X x - exc X y ≤ (d : ℤ) := by
    have := hmax w₀ hw₀'.1
    omega
  let r : ℕ := (exc X x - exc X y).toNat
  have hr_cast : (r : ℤ) = exc X x - exc X y := Int.toNat_of_nonneg (by omega)
  have hr_pos : 1 ≤ r := by omega
  have hr_le_d : r ≤ d := by omega
  let d' : ℕ := d - r
  have hd'_lt : d' < d := by omega
  have hd'_cast : (d' : ℤ) = (d : ℤ) - (exc X x - exc X y) := by omega
  refine ⟨d', hd'_lt, ?_⟩
  unfold GoodAt
  let u : (lineStep X).1 := ⟨s(x, y), hxy⟩
  let f : { w : X.1 // w ∈ S.erase y } →
      { e : (lineStep X).1 // (lineStep X).2.Adj u e ∧
        exc (lineStep X) u - exc (lineStep X) e ≤ (d' : ℤ) } :=
    fun w =>
      have hw_er := mem_erase.mp w.2
      have hw_S := (mem_filter.mp hw_er.2).2
      ⟨⟨s(x, w.1), hw_S.1⟩,
        lineGraph_adj_of_share_left X hxy hw_S.1 (Ne.symm hw_er.1), by
          rw [exc_lineStep X hxy, exc_lineStep X hw_S.1]
          omega⟩
  have hfinj : Function.Injective f := by
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
    have hsym : s(x, w₁) = s(x, w₂) := congrArg (fun t => t.1.1) heq
    have hw₁_adj : X.2.Adj x w₁ := (mem_filter.mp (mem_erase.mp hw₁).2).2.1
    ext
    rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact absurd h.symm hw₁_adj.ne
  have hle_card : Nat.card { w : X.1 // w ∈ S.erase y } ≤
      Nat.card { e : (lineStep X).1 // (lineStep X).2.Adj u e ∧
        exc (lineStep X) u - exc (lineStep X) e ≤ (d' : ℤ) } := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective f hfinj
  dsimp only [u] at hle_card
  have hcard_er : (S.erase y).card = Nat.card { w : X.1 // w ∈ S.erase y } := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hS_er_ge : S.card - 1 ≤ (S.erase y).card := by
    by_cases hy : y ∈ S
    · rw [card_erase_of_mem hy]
    · rw [erase_eq_of_notMem hy]; omega
  omega

private lemma goodAt_step_eq (X : Gr) [Finite X.1] {x y : X.1} (hxy : X.2.Adj x y)
    (heq : exc X x = exc X y) {dx dy : ℕ} (hx : GoodAt X x dx) (hy : GoodAt X y dy) :
    GoodAt (lineStep X) ⟨s(x, y), hxy⟩ (max dx dy) := by
  have := Fintype.ofFinite X.1
  have := lineStep_finite X
  have := Fintype.ofFinite (lineStep X).1
  let d' := max dx dy
  let u : (lineStep X).1 := ⟨s(x, y), hxy⟩
  let Sx : Finset X.1 := (univ.filter (fun w => X.2.Adj x w ∧ exc X x - exc X w ≤ (dx : ℤ))).erase y
  let Sy : Finset X.1 := (univ.filter (fun z => X.2.Adj y z ∧ exc X y - exc X z ≤ (dy : ℤ))).erase x
  have hSx_card : dx + 2 ≤ Sx.card := by
    have h0 : dx + 3 ≤ (univ.filter (fun w => X.2.Adj x w ∧ exc X x - exc X w ≤ (dx : ℤ))).card := by
      have : Nat.card { w : X.1 // X.2.Adj x w ∧ exc X x - exc X w ≤ (dx : ℤ) } =
          (univ.filter (fun w => X.2.Adj x w ∧ exc X x - exc X w ≤ (dx : ℤ))).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact this ▸ hx
    by_cases hm : y ∈ univ.filter (fun w => X.2.Adj x w ∧ exc X x - exc X w ≤ (dx : ℤ))
    · rw [show Sx.card = _ from card_erase_of_mem hm]; omega
    · rw [show Sx = _ from erase_eq_of_notMem hm]; omega
  have hSy_card : dy + 2 ≤ Sy.card := by
    have h0 : dy + 3 ≤ (univ.filter (fun z => X.2.Adj y z ∧ exc X y - exc X z ≤ (dy : ℤ))).card := by
      have : Nat.card { z : X.1 // X.2.Adj y z ∧ exc X y - exc X z ≤ (dy : ℤ) } =
          (univ.filter (fun z => X.2.Adj y z ∧ exc X y - exc X z ≤ (dy : ℤ))).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact this ▸ hy
    by_cases hm : x ∈ univ.filter (fun z => X.2.Adj y z ∧ exc X y - exc X z ≤ (dy : ℤ))
    · rw [show Sy.card = _ from card_erase_of_mem hm]; omega
    · rw [show Sy = _ from erase_eq_of_notMem hm]; omega
  let T := { e : (lineStep X).1 // (lineStep X).2.Adj u e ∧
    exc (lineStep X) u - exc (lineStep X) e ≤ (d' : ℤ) }
  let f : { w // w ∈ Sx } ⊕ { z // z ∈ Sy } → T := fun s =>
    match s with
    | Sum.inl w =>
        have hw_er := mem_erase.mp w.2
        have hw_f := (mem_filter.mp hw_er.2).2
        ⟨⟨s(x, w.1), hw_f.1⟩,
          lineGraph_adj_of_share_left X hxy hw_f.1 (Ne.symm hw_er.1), by
            rw [exc_lineStep X hxy, exc_lineStep X hw_f.1]
            have : (dx : ℤ) ≤ (d' : ℤ) := by exact_mod_cast le_max_left dx dy
            omega⟩
    | Sum.inr z =>
        have hz_er := mem_erase.mp z.2
        have hz_f := (mem_filter.mp hz_er.2).2
        have hswap : (⟨s(x, y), hxy⟩ : (lineStep X).1) = ⟨s(y, x), hxy.symm⟩ :=
          Subtype.ext Sym2.eq_swap
        ⟨⟨s(y, z.1), hz_f.1⟩, by
          dsimp only [u]; rw [hswap]
          exact lineGraph_adj_of_share_left X hxy.symm hz_f.1 (Ne.symm hz_er.1), by
            rw [exc_lineStep X hxy, exc_lineStep X hz_f.1]
            have : (dy : ℤ) ≤ (d' : ℤ) := by exact_mod_cast le_max_right dx dy
            omega⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    rcases a with ⟨w₁, hw₁⟩ | ⟨z₁, hz₁⟩ <;> rcases b with ⟨w₂, hw₂⟩ | ⟨z₂, hz₂⟩
    · have hsym : s(x, w₁) = s(x, w₂) := congrArg (fun t => t.1.1) hab
      have hw₁_adj : X.2.Adj x w₁ := (mem_filter.mp (mem_erase.mp hw₁).2).2.1
      congr 1; ext
      rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd h.symm hw₁_adj.ne
    · exfalso
      have hsym : s(x, w₁) = s(y, z₂) := congrArg (fun t => t.1.1) hab
      have hx_in : x ∈ s(y, z₂) := by rw [← hsym]; exact Sym2.mem_iff.mpr (.inl rfl)
      rcases Sym2.mem_iff.mp hx_in with h1 | h1
      · exact hxy.ne h1
      · exact (mem_erase.mp hz₂).1 h1.symm
    · exfalso
      have hsym : s(y, z₁) = s(x, w₂) := congrArg (fun t => t.1.1) hab
      have hy_in : y ∈ s(x, w₂) := by rw [← hsym]; exact Sym2.mem_iff.mpr (.inl rfl)
      rcases Sym2.mem_iff.mp hy_in with h1 | h1
      · exact hxy.ne h1.symm
      · exact (mem_erase.mp hw₂).1 h1.symm
    · have hsym : s(y, z₁) = s(y, z₂) := congrArg (fun t => t.1.1) hab
      have hz₁_adj : X.2.Adj y z₁ := (mem_filter.mp (mem_erase.mp hz₁).2).2.1
      congr 1; ext
      rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd h.symm hz₁_adj.ne
  unfold GoodAt
  have hle_card : Nat.card ({ w // w ∈ Sx } ⊕ { z // z ∈ Sy }) ≤ Nat.card T := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective f hfinj
  have hdom : Nat.card ({ w // w ∈ Sx } ⊕ { z // z ∈ Sy }) = Sx.card + Sy.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  rw [hdom] at hle_card
  dsimp only [T, u, d'] at hle_card
  have hmax_le : d' ≤ dx + dy := max_le (Nat.le_add_right dx dy) (Nat.le_add_left dy dx)
  omega

-- Maximum excess and eventual doubling theorem

private noncomputable def maxExc (X : Gr) : ℤ :=
  if h : Finite X.1 ∧ Nonempty X.1 then
    letI := h.1
    letI := Fintype.ofFinite X.1
    letI := h.2
    (Finset.univ.image (exc X)).max' (Finset.image_nonempty.mpr Finset.univ_nonempty)
  else 0

private lemma exc_le_maxExc (X : Gr) [Finite X.1] [Nonempty X.1] (v : X.1) :
    exc X v ≤ maxExc X := by
  have h : Finite X.1 ∧ Nonempty X.1 := ⟨‹_›, ‹_›⟩
  unfold maxExc
  rw [dif_pos h]
  let _ := Fintype.ofFinite X.1
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem (exc X) (Finset.mem_univ v))

private lemma exists_exc_eq_maxExc (X : Gr) [Finite X.1] [Nonempty X.1] :
    ∃ v : X.1, exc X v = maxExc X := by
  have h : Finite X.1 ∧ Nonempty X.1 := ⟨‹_›, ‹_›⟩
  unfold maxExc
  rw [dif_pos h]
  let _ := Fintype.ofFinite X.1
  have hmem := Finset.max'_mem (Finset.univ.image (exc X))
    (Finset.image_nonempty.mpr Finset.univ_nonempty)
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
  exact ⟨v, hv⟩

private lemma maxExc_lineStep_le (X : Gr) [Finite X.1] [Nonempty X.1]
    [Nonempty (lineStep X).1] :
    maxExc (lineStep X) ≤ 2 * maxExc X := by
  have := lineStep_finite X
  obtain ⟨⟨e, he⟩, hmax⟩ := exists_exc_eq_maxExc (lineStep X)
  rw [← hmax]
  induction e using Sym2.ind with
  | _ u v =>
      have huv : X.2.Adj u v := he
      rw [exc_lineStep X huv]
      have hu := exc_le_maxExc X u
      have hv := exc_le_maxExc X v
      omega

private def IsBigAt (k : ℕ) (Y : Gr) (v : Y.1) : Prop :=
  IsLocalMax Y v ∧ (2 : ℤ) ^ (k - 3) ≤ exc Y v

private def BadAt (Y : Gr) (v : Y.1) (D : ℕ) : Prop :=
  ∀ d < D, ¬ GoodAt Y v d

private lemma step_parent_lineStep (Z : Gr) [Finite Z.1] (k : ℕ) (hk : 6 ≤ k)
    (v : (lineStep Z).1) (hv : IsBigAt (k + 1) (lineStep Z) v) :
    ∃ x y : Z.1,
      exc Z y ≤ exc Z x ∧
      exc (lineStep Z) v = exc Z x + exc Z y ∧
      IsBigAt k Z x ∧
      (exc Z x = exc Z y → IsBigAt k Z y) ∧
      (∀ d, exc Z y < exc Z x → GoodAt Z x d →
        ∃ d' < d, GoodAt (lineStep Z) v d') ∧
      (∀ dx dy, exc Z x = exc Z y → GoodAt Z x dx → GoodAt Z y dy →
        GoodAt (lineStep Z) v (max dx dy)) := by
  rcases v with ⟨e, he⟩
  rcases hv with ⟨hlm, hbig⟩
  induction e using Sym2.ind with
  | _ p q =>
      have hpq : Z.2.Adj p q := he
      have hcore : ∀ {x y : Z.1} (hxy : Z.2.Adj x y),
          IsLocalMax (lineStep Z) ⟨s(x, y), hxy⟩ →
          (2 : ℤ) ^ (k + 1 - 3) ≤ exc (lineStep Z) ⟨s(x, y), hxy⟩ →
          exc Z y ≤ exc Z x →
          ∃ x' y' : Z.1,
            exc Z y' ≤ exc Z x' ∧
            exc (lineStep Z) ⟨s(x, y), hxy⟩ = exc Z x' + exc Z y' ∧
            IsBigAt k Z x' ∧
            (exc Z x' = exc Z y' → IsBigAt k Z y') ∧
            (∀ d, exc Z y' < exc Z x' → GoodAt Z x' d →
              ∃ d' < d, GoodAt (lineStep Z) ⟨s(x, y), hxy⟩ d') ∧
            (∀ dx dy, exc Z x' = exc Z y' → GoodAt Z x' dx → GoodAt Z y' dy →
              GoodAt (lineStep Z) ⟨s(x, y), hxy⟩ (max dx dy)) := by
        intro x y hxy hlm' hbig' hle
        have hex : exc (lineStep Z) ⟨s(x, y), hxy⟩ = exc Z x + exc Z y :=
          exc_lineStep Z hxy
        have hpow : (2 : ℤ) ^ (k + 1 - 3) = 2 * (2 : ℤ) ^ (k - 3) := by
          have : k + 1 - 3 = (k - 3) + 1 := by omega
          rw [this, pow_succ, mul_comm]
        have hpar_x : ∀ w, Z.2.Adj x w → exc Z w ≤ exc Z y :=
          localMax_parent Z hxy hlm'
        have hlm_x : IsLocalMax Z x := fun w hxw => (hpar_x w hxw).trans hle
        have hbig_x : (2 : ℤ) ^ (k - 3) ≤ exc Z x := by omega
        refine ⟨x, y, hle, hex, ⟨hlm_x, hbig_x⟩, ?_, ?_, ?_⟩
        · intro heq_xy
          have hswap : (⟨s(x, y), hxy⟩ : (lineStep Z).1) = ⟨s(y, x), hxy.symm⟩ :=
            Subtype.ext Sym2.eq_swap
          have hpar_y : ∀ w, Z.2.Adj y w → exc Z w ≤ exc Z x :=
            localMax_parent Z hxy.symm (hswap ▸ hlm')
          exact ⟨fun w hyw => (hpar_y w hyw).trans (le_of_eq heq_xy), by omega⟩
        · intro d hlt hgx
          exact goodAt_step_strict Z hxy hlm' hlt hgx
        · intro dx dy heq_xy hgx hgy
          exact goodAt_step_eq Z hxy heq_xy hgx hgy
      by_cases hle : exc Z q ≤ exc Z p
      · exact hcore hpq hlm hbig hle
      · have hswap : (⟨s(p, q), hpq⟩ : (lineStep Z).1) = ⟨s(q, p), hpq.symm⟩ :=
          Subtype.ext Sym2.eq_swap
        rw [hswap] at hlm hbig ⊢
        exact hcore hpq.symm hlm hbig (by omega)

private lemma step_parent_eq {Z Y : Gr} [Finite Z.1] (hY : Y = lineStep Z)
    (k : ℕ) (hk : 6 ≤ k) (v : Y.1) (hv : IsBigAt (k + 1) Y v) :
    ∃ x y : Z.1,
      exc Z y ≤ exc Z x ∧
      exc Y v = exc Z x + exc Z y ∧
      IsBigAt k Z x ∧
      (exc Z x = exc Z y → IsBigAt k Z y) ∧
      (∀ d, exc Z y < exc Z x → GoodAt Z x d → ∃ d' < d, GoodAt Y v d') ∧
      (∀ dx dy, exc Z x = exc Z y → GoodAt Z x dx → GoodAt Z y dy →
        GoodAt Y v (max dx dy)) := by
  subst hY
  exact step_parent_lineStep Z k hk v hv

private lemma goodAt_base_eq {Z Y : Gr} [Finite Z.1] (hY : Y = lineStep Z)
    (v : Y.1) (h5 : 5 ≤ exc Y v) :
    ∃ d : ℕ, (d : ℤ) < exc Y v ∧ GoodAt Y v d := by
  subst hY
  rcases v with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ p q => exact goodAt_lineStep_base Z he h5

private theorem eventual_doubling (X₀ : Gr) [Finite X₀.1]
    (htri : HasTri (lineStep^[3] X₀) 1) :
    ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ k ≥ N,
      let X := lineStep^[k] X₀
      (∀ v : X.1, (deg X v : ℝ) ≤ 2 + 2 ^ k * a) ∧
      (∃ v : X.1, (deg X v : ℝ) = 2 + 2 ^ k * a) := by
  let X : ℕ → Gr := fun k => lineStep^[k] X₀
  have hfin : ∀ k, Finite (X k).1 := fun k => lineStep_iter_finite X₀ k
  have htri_k : ∀ k ≥ 3, HasTri (X k) ((2 : ℤ) ^ (k - 3)) := by
    intro k hk
    have h1 := htri.iter (k - 3)
    have hadd : (k - 3) + 3 = k := Nat.sub_add_cancel hk
    have hcomp : lineStep^[k - 3] (lineStep^[3] X₀) = X k := by
      dsimp only [X]
      rw [← Function.iterate_add_apply, hadd]
    rw [hcomp, mul_one] at h1
    exact h1
  have hne : ∀ k ≥ 3, Nonempty (X k).1 := by
    intro k hk
    obtain ⟨a, _, _, _, _, _, _, _, _⟩ := htri_k k hk
    exact ⟨a⟩
  let M : ℕ → ℤ := fun k => maxExc (X k)
  let r : ℕ → ℝ := fun k => (M k : ℝ) / (2 : ℝ) ^ k
  have hM_ge : ∀ k ≥ 3, (2 : ℤ) ^ (k - 3) ≤ M k := by
    intro k hk
    have := hfin k
    have := hne k hk
    obtain ⟨a, _, _, _, _, _, ha, _, _⟩ := htri_k k hk
    exact ha.trans (exc_le_maxExc (X k) a)
  have hr_ge : ∀ k ≥ 3, (1 / 8 : ℝ) ≤ r k := by
    intro k hk
    have h1 : ((2 : ℝ) ^ (k - 3)) ≤ (M k : ℝ) := by exact_mod_cast hM_ge k hk
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 3) * 8 := by
      have : k = (k - 3) + 3 := (Nat.sub_add_cancel hk).symm
      conv_lhs => rw [this, pow_add]
      norm_num
    unfold r
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k), hpow]
    linarith
  have hM_step : ∀ k ≥ 3, M (k + 1) ≤ 2 * M k := by
    intro k hk
    have := hfin k
    have := hne k hk
    have : Nonempty (lineStep (X k)).1 := by
      have hne' := hne (k + 1) (by omega)
      simpa [X, Function.iterate_succ_apply'] using hne'
    have := maxExc_lineStep_le (X k)
    simpa [M, X, Function.iterate_succ_apply'] using this
  have hr_anti : ∀ k ≥ 3, r (k + 1) ≤ r k := by
    intro k hk
    unfold r
    rw [pow_succ, ← div_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2)]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)]
    have h1 : (M (k + 1) : ℝ) ≤ 2 * (M k : ℝ) := by exact_mod_cast hM_step k hk
    have h2 : (M k : ℝ) / (2 : ℝ) ^ k * 2 * (2 : ℝ) ^ k = 2 * (M k : ℝ) := by
      field_simp
    linarith
  have hr_anti_le : ∀ {j k}, 3 ≤ j → j ≤ k → r k ≤ r j := by
    intro j k hj hjk
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hjk ih => exact (hr_anti k (hj.trans hjk)).trans ih
  let S : Set ℝ := Set.range (fun n : ℕ => r (6 + n))
  have hS_ne : S.Nonempty := ⟨r 6, 0, rfl⟩
  have hS_bdd : BddBelow S := ⟨1 / 8, by rintro _ ⟨n, rfl⟩; exact hr_ge (6 + n) (by omega)⟩
  let a : ℝ := sInf S
  have ha_ge : (1 / 8 : ℝ) ≤ a :=
    le_csInf hS_ne (by rintro _ ⟨n, rfl⟩; exact hr_ge (6 + n) (by omega))
  have ha_pos : 0 < a := by linarith
  have ha_le : ∀ k ≥ 6, a ≤ r k := by
    intro k hk
    have hmem : r k ∈ S := ⟨k - 6, by dsimp only; rw [Nat.add_sub_of_le hk]⟩
    exact csInf_le hS_bdd hmem
  have ha_approx : ∀ μ : ℝ, a < μ → ∃ N ≥ 6, ∀ k ≥ N, r k < μ := by
    intro μ hμ
    obtain ⟨y, ⟨n, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hS_ne hμ
    refine ⟨6 + n, by omega, fun k hk => ?_⟩
    exact (hr_anti_le (by omega) hk).trans_lt hy
  by_cases hreach : ∃ N ≥ 6, r N = a
  · obtain ⟨N, hN6, hNa⟩ := hreach
    refine ⟨a, ha_pos, N, fun k hk => ?_⟩
    have := hfin k
    have := hne k (by omega)
    have hrk : r k = a := le_antisymm (hNa ▸ hr_anti_le (by omega) hk) (ha_le k (by omega))
    have hMk : (M k : ℝ) = (2 : ℝ) ^ k * a := by
      unfold r at hrk
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      calc
        (M k : ℝ) = ((M k : ℝ) / (2 : ℝ) ^ k) * (2 : ℝ) ^ k := (div_mul_cancel₀ _ hpos.ne').symm
        _ = a * (2 : ℝ) ^ k := by rw [hrk]
        _ = (2 : ℝ) ^ k * a := mul_comm _ _
    constructor
    · intro v
      have hle : (exc (X k) v : ℝ) ≤ (M k : ℝ) := by exact_mod_cast exc_le_maxExc (X k) v
      have hdeg : (deg (X k) v : ℝ) = (exc (X k) v : ℝ) + 2 := by
        unfold exc; push_cast; ring
      linarith
    · obtain ⟨v, hv⟩ := exists_exc_eq_maxExc (X k)
      refine ⟨v, ?_⟩
      have hdeg : (deg (X k) v : ℝ) = (exc (X k) v : ℝ) + 2 := by
        unfold exc; push_cast; ring
      have hvR : (exc (X k) v : ℝ) = (M k : ℝ) := by exact_mod_cast hv
      linarith
  exfalso
  have ha_lt : ∀ k ≥ 6, a < r k := fun k hk =>
    lt_of_le_of_ne (ha_le k hk) (fun h => hreach ⟨k, hk, h.symm⟩)
  let Dmax : ℕ := (M 6).toNat
  have hM6_pos : 8 ≤ M 6 := by
    have := hM_ge 6 (by omega)
    norm_num at this
    exact this
  have hDmax_cast : (Dmax : ℤ) = M 6 := Int.toNat_of_nonneg (by omega)
  have hnot_bad_Dmax : ∀ k ≥ 6, ∀ v : (X k).1, IsBigAt k (X k) v → ¬ BadAt (X k) v Dmax := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
        intro v hv hbad
        have := hfin 5
        have := hfin 6
        have := hne 6 (by omega)
        have hv_le : exc (X 6) v ≤ M 6 := exc_le_maxExc (X 6) v
        have hv_ge : 5 ≤ exc (X 6) v := by
          have := hv.2; norm_num at this; omega
        have heq6 : X 6 = lineStep (X 5) := Function.iterate_succ_apply' lineStep 5 X₀
        obtain ⟨d, hdl, hgd⟩ := goodAt_base_eq heq6 v hv_ge
        exact hbad d (by omega) hgd
    | succ k hk ih =>
        intro v hv hbad
        have := hfin k
        have heqk : X (k + 1) = lineStep (X k) := Function.iterate_succ_apply' lineStep k X₀
        obtain ⟨x, y, hle, _, hbig_x, hbig_y, hstrict, heq_step⟩ :=
          step_parent_eq heqk k hk v hv
        have hnotx := ih x hbig_x
        dsimp only [BadAt] at hnotx
        push Not at hnotx
        obtain ⟨dx, hdx_lt, hgx⟩ := hnotx
        by_cases hlt : exc (X k) y < exc (X k) x
        · obtain ⟨d', hd'_lt, hgv⟩ := hstrict dx hlt hgx
          exact hbad d' (hd'_lt.trans hdx_lt) hgv
        · have heq_xy : exc (X k) x = exc (X k) y := by omega
          have hnoty := ih y (hbig_y heq_xy)
          dsimp only [BadAt] at hnoty
          push Not at hnoty
          obtain ⟨dy, hdy_lt, hgy⟩ := hnoty
          exact hbad (max dx dy) (max_lt hdx_lt hdy_lt) (heq_step dx dy heq_xy hgx hgy)
  have hdown : ∀ m : ℕ, m ≤ Dmax →
      ∃ N ≥ 6, ∀ k ≥ N, ∀ v : (X k).1,
        IsBigAt k (X k) v → BadAt (X k) v (Dmax - m) → (exc (X k) v : ℝ) / (2 : ℝ) ^ k ≤ a := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨6, le_rfl, fun k hk v hv hbad => ?_⟩
        exact absurd hbad (hnot_bad_Dmax k hk v hv)
    | succ m ih =>
        intro hm
        obtain ⟨N₁, hN₁6, hN₁⟩ := ih (by omega)
        let D : ℕ := Dmax - (m + 1)
        have hDsucc : D + 1 = Dmax - m := by omega
        have := hfin N₁
        let _ := Fintype.ofFinite (X N₁).1
        let F : Finset ℝ :=
          (Finset.univ.filter fun u : (X N₁).1 =>
            IsBigAt N₁ (X N₁) u ∧ BadAt (X N₁) u D ∧
              a < (exc (X N₁) u : ℝ) / (2 : ℝ) ^ N₁).image
          (fun u => (exc (X N₁) u : ℝ) / (2 : ℝ) ^ N₁)
        have hinF : ∀ k ≥ N₁, ∀ v : (X k).1,
            IsBigAt k (X k) v → BadAt (X k) v D →
            a < (exc (X k) v : ℝ) / (2 : ℝ) ^ k →
            (exc (X k) v : ℝ) / (2 : ℝ) ^ k ∈ F := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base =>
              intro v hv hbad hgt
              exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ v, hv, hbad, hgt⟩)
          | succ k hk ihk =>
              intro v hv hbad hgt
              have hk6 : 6 ≤ k := le_trans hN₁6 hk
              have := hfin k
              have heqk : X (k + 1) = lineStep (X k) := Function.iterate_succ_apply' lineStep k X₀
              obtain ⟨x, y, hle, hex, hbig_x, hbig_y, hstrict, heq_step⟩ :=
                step_parent_eq heqk k hk6 v hv
              by_cases hlt : exc (X k) y < exc (X k) x
              · have hbad_x : BadAt (X k) x (D + 1) := by
                  intro d hd hgx
                  obtain ⟨d', hd'_lt, hgv⟩ := hstrict d hlt hgx
                  exact hbad d' (by omega) hgv
                rw [hDsucc] at hbad_x
                have hx_le : (exc (X k) x : ℝ) / (2 : ℝ) ^ k ≤ a := hN₁ k hk x hbig_x hbad_x
                have hv_le : (exc (X (k + 1)) v : ℝ) / (2 : ℝ) ^ (k + 1) ≤
                    (exc (X k) x : ℝ) / (2 : ℝ) ^ k := by
                  have h1 : (exc (X (k + 1)) v : ℝ) ≤ 2 * (exc (X k) x : ℝ) := by
                    have : exc (X (k + 1)) v ≤ 2 * exc (X k) x := by omega
                    exact_mod_cast this
                  rw [pow_succ, ← div_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2)]
                  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
                  have h2 : (exc (X k) x : ℝ) / (2 : ℝ) ^ k * 2 * (2 : ℝ) ^ k =
                      2 * (exc (X k) x : ℝ) := by field_simp
                  linarith
                linarith
              · have heq_xy : exc (X k) x = exc (X k) y := by omega
                have hrate_x : (exc (X (k + 1)) v : ℝ) / (2 : ℝ) ^ (k + 1) =
                    (exc (X k) x : ℝ) / (2 : ℝ) ^ k := by
                  have h1 : (exc (X (k + 1)) v : ℝ) = 2 * (exc (X k) x : ℝ) := by
                    have : exc (X (k + 1)) v = 2 * exc (X k) x := by omega
                    exact_mod_cast this
                  rw [h1, pow_succ]
                  field_simp
                have hrate_y : (exc (X (k + 1)) v : ℝ) / (2 : ℝ) ^ (k + 1) =
                    (exc (X k) y : ℝ) / (2 : ℝ) ^ k := by
                  rw [hrate_x, heq_xy]
                by_cases hbx : BadAt (X k) x D
                · rw [hrate_x] at hgt ⊢
                  exact ihk x hbig_x hbx hgt
                · have hby : BadAt (X k) y D := by
                    intro dy hdy hgy
                    dsimp only [BadAt] at hbx
                    push Not at hbx
                    obtain ⟨dx, hdx, hgx⟩ := hbx
                    exact hbad (max dx dy) (max_lt hdx hdy) (heq_step dx dy heq_xy hgx hgy)
                  rw [hrate_y] at hgt ⊢
                  exact ihk y (hbig_y heq_xy) hby hgt
        by_cases hFne : F.Nonempty
        · let μ : ℝ := F.min' hFne
          have hμ_gt : a < μ := by
            have hmem := Finset.min'_mem F hFne
            obtain ⟨u, hu, heq_u⟩ := mem_image.mp hmem
            dsimp only [μ]
            rw [← heq_u]
            exact (mem_filter.mp hu).2.2.2
          obtain ⟨N₂, hN₂6, hN₂⟩ := ha_approx μ hμ_gt
          refine ⟨max N₁ N₂, by omega, fun k hk v hv hbad => ?_⟩
          by_contra hgt
          push Not at hgt
          have hmem : (exc (X k) v : ℝ) / (2 : ℝ) ^ k ∈ F :=
            hinF k (le_trans (le_max_left _ _) hk) v hv hbad hgt
          have hge_μ : μ ≤ (exc (X k) v : ℝ) / (2 : ℝ) ^ k := Finset.min'_le F _ hmem
          have := hfin k
          have := hne k (by omega)
          have hle_rk : (exc (X k) v : ℝ) / (2 : ℝ) ^ k ≤ r k := by
            unfold r
            gcongr
            exact_mod_cast exc_le_maxExc (X k) v
          have hrk_lt : r k < μ := hN₂ k (le_trans (le_max_right _ _) hk)
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hFne
          refine ⟨N₁, hN₁6, fun k hk v hv hbad => ?_⟩
          by_contra hgt
          push Not at hgt
          have hmem : (exc (X k) v : ℝ) / (2 : ℝ) ^ k ∈ F := hinF k hk v hv hbad hgt
          rw [hFne] at hmem
          exact Finset.notMem_empty _ hmem
  obtain ⟨N, hN6, hN⟩ := hdown Dmax le_rfl
  have := hfin N
  have := hne N (by omega)
  obtain ⟨v, hv⟩ := exists_exc_eq_maxExc (X N)
  have hv_big : IsBigAt N (X N) v :=
    ⟨fun w _ => (exc_le_maxExc (X N) w).trans_eq hv.symm, hv.symm ▸ hM_ge N (by omega)⟩
  have hv_bad0 : BadAt (X N) v (Dmax - Dmax) := by
    rw [Nat.sub_self]
    intro d hd
    omega
  have hle_a : (exc (X N) v : ℝ) / (2 : ℝ) ^ N ≤ a := hN N le_rfl v hv_big hv_bad0
  have heq_r : (exc (X N) v : ℝ) / (2 : ℝ) ^ N = r N := by
    unfold r M; rw [hv]
  have hlt := ha_lt N hN6
  linarith

private lemma propagate {V : Type} (G : SimpleGraph V) (hc : G.Connected)
    (P : V → Prop) (u : V) (hu : P u)
    (step : ∀ a b, P a → G.Adj a b → P b) (v : V) : P v := by
  have t := (reachable_iff_reflTransGen u v).mp (hc.preconnected u v)
  induction t with
  | refl => exact hu
  | tail _ h ih => exact step _ _ ih h

end OMA.Proof_R2_H1_R1_H1

theorem OMA.solution : OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1.H1 := by
  open OMA.S_opg_grahams_conjecture_on_tree_reconstruction OMA.Proof_R2_H1_R1_H1 in
  intro V _ G _ htree
  let X₀ : Gr := ⟨V, G⟩
  have hdeg0 : ∀ (v : V) [Fintype (G.neighborSet v)], deg X₀ v = G.degree v :=
    fun v _ => deg_mk_eq_degree G v
  have hfin : ∀ k, Finite (lineStep^[k] X₀).1 := fun k => lineStep_iter_finite X₀ k
  by_cases hle2 : ∀ v : V, G.degree v ≤ 2
  · refine ⟨0, le_rfl, ?_, 0, ?_⟩
    · intro v
      have : (G.degree v : ℝ) ≤ 2 := by exact_mod_cast hle2 v
      linarith
    · intro k _
      have h0 : ∀ v : (lineStep^[0] X₀).1, deg (lineStep^[0] X₀) v ≤ 2 := by
        intro (v : V)
        have hdv : deg X₀ v = G.degree v := hdeg0 v
        have hle := hle2 v
        change deg X₀ v ≤ 2
        omega
      have hk := deg_le_two_iter X₀ 0 h0 k (Nat.zero_le k)
      have := hfin k
      have hdeg_bd : ∀ v : (lineStep^[k] X₀).1, (deg (lineStep^[k] X₀) v : ℝ) ≤ 2 + 2 ^ k * 0 := by
        intro v
        have : (deg (lineStep^[k] X₀) v : ℝ) ≤ 2 := by exact_mod_cast hk v
        linarith
      refine ⟨?_, hdeg_bd, fun h0 => absurd h0 (lt_irrefl 0)⟩
      have hb := handshake_bound (lineStep^[k] X₀) (2 + 2 ^ k * 0) hdeg_bd
      simpa [lineSeq, Function.iterate_succ_apply'] using hb
  push Not at hle2
  have finish_prolific : HasTri (lineStep^[3] X₀) 1 →
      ∃ a : ℝ, 0 ≤ a ∧ (∀ v, (G.degree v : ℝ) ≤ 2 * a + 3) ∧
        ∃ N : ℕ, ∀ k ≥ N,
          let n := lineSeq ⟨V, G⟩
          let X := lineStep^[k] ⟨V, G⟩
          2 * (n (k + 1) : ℝ) ≤ (2 + 2 ^ k * a) * n k ∧
          (∀ v : X.1, (Nat.card (X.2.neighborSet v) : ℝ) ≤ 2 + 2 ^ k * a) ∧
          (0 < a → ∃ v : X.1, (Nat.card (X.2.neighborSet v) : ℝ) = 2 + 2 ^ k * a) := by
    intro htri
    obtain ⟨a, ha_pos, N, hN⟩ := eventual_doubling X₀ htri
    refine ⟨a, ha_pos.le, ?_, N, ?_⟩
    · intro v
      by_cases hv4 : 4 ≤ G.degree v
      · have hdv : 4 ≤ deg X₀ v := by rw [hdeg0]; exact hv4
        have ht1 : HasTri (lineStep X₀) ((deg X₀ v : ℤ) - 3) :=
          hasTri_of_deg_ge_four X₀ v hdv
        let k := max N 1
        have hkN : N ≤ k := le_max_left _ _
        have hk1 : 1 ≤ k := le_max_right _ _
        have htk : HasTri (lineStep^[k] X₀) ((2 : ℤ) ^ (k - 1) * ((deg X₀ v : ℤ) - 3)) := by
          have := lineStep_finite X₀
          have h := ht1.iter (k - 1)
          have hadd : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
          have hcomp : lineStep^[k - 1] (lineStep X₀) = lineStep^[k] X₀ := by
            rw [← Function.iterate_succ_apply, ← hadd]
            rfl
          simpa [hcomp] using h
        obtain ⟨u, _, _, _, _, _, hu, _, _⟩ := htk
        have hub := (hN k hkN).1 u
        have huR : (2 : ℝ) ^ (k - 1) * ((G.degree v : ℝ) - 3) ≤ (exc (lineStep^[k] X₀) u : ℝ) := by
          have hdeg_eq : (deg X₀ v : ℤ) = (G.degree v : ℤ) := by rw [hdeg0]
          rw [hdeg_eq] at hu
          exact_mod_cast hu
        have hdeg_u : (deg (lineStep^[k] X₀) u : ℝ) = (exc (lineStep^[k] X₀) u : ℝ) + 2 := by
          unfold exc; push_cast; ring
        have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
          have : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
          conv_lhs => rw [this, pow_succ]
        rw [hpow] at hub
        have hmul : (2 : ℝ) ^ (k - 1) * ((G.degree v : ℝ) - 3) ≤ (2 : ℝ) ^ (k - 1) * (2 * a) := by
          linarith
        have hle := le_of_mul_le_mul_left hmul (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k - 1))
        linarith
      · have : (G.degree v : ℝ) ≤ 3 := by
          have : G.degree v ≤ 3 := by omega
          exact_mod_cast this
        linarith
    · intro k hk
      have := hfin k
      obtain ⟨hub, hex⟩ := hN k hk
      refine ⟨?_, hub, fun _ => hex⟩
      have hb := handshake_bound (lineStep^[k] X₀) (2 + 2 ^ k * a) hub
      simpa [lineSeq, Function.iterate_succ_apply'] using hb
  by_cases hge4 : ∃ v₀ : V, 4 ≤ G.degree v₀
  · obtain ⟨v₀, hv₀⟩ := hge4
    have hdv₀ : 4 ≤ deg X₀ v₀ := by rw [hdeg0]; exact hv₀
    have ht1 : HasTri (lineStep X₀) 1 :=
      (hasTri_of_deg_ge_four X₀ v₀ hdv₀).mono (by omega)
    have := lineStep_finite X₀
    have ht3 : HasTri (lineStep^[3] X₀) 1 := by
      have h := (ht1.iter 2).mono (by norm_num : (1 : ℤ) ≤ (2 : ℤ) ^ 2 * 1)
      simpa [Function.iterate_succ_apply] using h
    exact finish_prolific ht3
  push Not at hge4
  obtain ⟨v₀, hv₀_gt⟩ := hle2
  have hv₀_eq : G.degree v₀ = 3 := by have := hge4 v₀; omega
  by_cases hclaw : ∀ w : V, G.Adj v₀ w → G.degree w = 1
  · have hcover : ∀ x : V, x = v₀ ∨ (G.Adj v₀ x ∧ G.degree x = 1) := by
      intro x
      refine propagate G htree.connected (fun z => z = v₀ ∨ (G.Adj v₀ z ∧ G.degree z = 1))
        v₀ (.inl rfl) ?_ x
      intro a b ha hab
      rcases ha with rfl | ⟨hva, hda⟩
      · exact .inr ⟨hab, hclaw b hab⟩
      · have huniq := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hda
        exact .inl (huniq.unique hab hva.symm)
    have h1_le2 : ∀ e : (lineStep^[1] X₀).1, deg (lineStep^[1] X₀) e ≤ 2 := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
          have huv : G.Adj u v := he
          have hd : (deg (lineStep X₀) ⟨s(u, v), huv⟩ : ℤ) =
              (deg X₀ u : ℤ) + (deg X₀ v : ℤ) - 2 := deg_lineStep X₀ huv
          have hdu_eq : deg X₀ u = G.degree u := hdeg0 u
          have hdv_eq : deg X₀ v = G.degree v := hdeg0 v
          change deg (lineStep X₀) ⟨s(u, v), huv⟩ ≤ 2
          rcases hcover u with hu | ⟨hvu, hdu⟩
          · subst hu
            have hdv := hclaw v huv
            omega
          · rcases hcover v with hv | ⟨hvv, hdv⟩
            · subst hv
              omega
            · omega
    refine ⟨0, le_rfl, ?_, 1, ?_⟩
    · intro v
      have : (G.degree v : ℝ) ≤ 3 := by
        have := hge4 v
        exact_mod_cast (by omega : G.degree v ≤ 3)
      linarith
    · intro k hk
      have hk2 := deg_le_two_iter X₀ 1 h1_le2 k hk
      have := hfin k
      have hdeg_bd : ∀ v : (lineStep^[k] X₀).1, (deg (lineStep^[k] X₀) v : ℝ) ≤ 2 + 2 ^ k * 0 := by
        intro v
        have : (deg (lineStep^[k] X₀) v : ℝ) ≤ 2 := by exact_mod_cast hk2 v
        linarith
      refine ⟨?_, hdeg_bd, fun h0 => absurd h0 (lt_irrefl 0)⟩
      have hb := handshake_bound (lineStep^[k] X₀) (2 + 2 ^ k * 0) hdeg_bd
      simpa [lineSeq, Function.iterate_succ_apply'] using hb
  · push Not at hclaw
    obtain ⟨w₁, hw₁_adj, hw₁_ne1⟩ := hclaw
    have hw₁_pos : 1 ≤ G.degree w₁ := (G.degree_pos_iff_exists_adj w₁).mpr ⟨v₀, hw₁_adj.symm⟩
    have hw₁_ge2 : 2 ≤ deg X₀ w₁ := by
      have h1 : deg X₀ w₁ = G.degree w₁ := hdeg0 w₁
      omega
    have hv₀_ge3 : 3 ≤ deg X₀ v₀ := by
      have h1 : deg X₀ v₀ = G.degree v₀ := hdeg0 v₀
      omega
    exact finish_prolific (hasTri_three_of_deg3_adj_deg2 X₀ hw₁_adj hv₀_ge3 hw₁_ge2)
