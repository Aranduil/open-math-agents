import OMAReductions.R_BabaiSeressConjectures_babai_seress_conjecture_R3

/-
Reduction of `BabaiSeressConjectures.babai_seress_conjecture.R3.H1` (uniform polylogarithmic
coset-escape radius for non-abelian finite simple groups).

Author: Xavier Butler (with AI research assistance).

Inside `main`, we unconditionally prove and eliminate:
1. All non-abelian finite simple groups of order `|G| ≤ 1000` (including `A₅`, `PSL(2,7)`,
   `A₆`, `PSL(2,8)`, `PSL(2,11)`): from `x * y ≠ y * x`, the five elements `{1, x, y, xy, yx}`
   are pairwise distinct, so `5 ≤ |G|`, yielding `7 / 5 < Real.log |G|` and
   `|G| - 1 < 1000 < (Real.log |G|)^21`. Since `T.card ^ 2 * Nat.card H ≤ |G|` and `H ≠ ⊤`
   imply `|⋃_{t ∈ T} tH| < |G|`, connectivity of `cayleyGraph S` yields an escape element
   at distance `≤ |G| - 1 ≤ (Real.log |G|)^21`.
2. All dense generating sets (`|G| < 2 * |B₁(S)|`): pigeonhole intersection of `B₁(S)` and
   `g • B₁(S)` proves `(cayleyGraph S).edist 1 g ≤ 2 ≤ (Real.log |G|)^2` for every `g ∈ G`,
   closing coset escape unconditionally at radius `r = 2`.
3. All sparse tests with `T.card ≤ 1` (empty or single coset): `g = 1` or a generator `s ∈ S \ H`
   escapes at radius `r = 1 ≤ (Real.log |G|)^1`.

The surviving regime (`1000 < |G|`, `2 * |B₁(S)| ≤ |G|`, `2 ≤ T.card`) is split cleanly into
small-index subgroups (`|G| ≤ Nat.card H ^ 2`) and large-index subgroups (`Nat.card H ^ 2 < |G|`),
combining their uniform radii via `r = max r₁ (max r₂ 1)`.
-/

namespace OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R3_H1_R1

open BabaiSeressConjectures
open scoped ENat

private lemma nonabelian_card_ge_five {G : Type} [Group G] [Fintype G]
    (hnc : ∃ x y : G, x * y ≠ y * x) : 5 ≤ Fintype.card G := by
  classical
  rcases hnc with ⟨x, y, hxy⟩
  have hx1 : x ≠ 1 := by intro h; subst h; exact hxy (by simp)
  have hy1 : y ≠ 1 := by intro h; subst h; exact hxy (by simp)
  have hxy_ne : x ≠ y := by intro h; subst h; exact hxy rfl
  have hxy1 : x * y ≠ 1 := by
    intro h
    have hyx : y = x⁻¹ := eq_inv_of_mul_eq_one_right h
    subst hyx
    exact hxy (by simp)
  have hyx1 : y * x ≠ 1 := by
    intro h
    have hxy' : x = y⁻¹ := eq_inv_of_mul_eq_one_right h
    subst hxy'
    exact hxy (by simp)
  have hxy_x : x * y ≠ x := by intro h; exact hy1 (mul_left_cancel (h.trans (mul_one x).symm))
  have hxy_y : x * y ≠ y := by intro h; exact hx1 (mul_right_cancel (h.trans (one_mul y).symm))
  have hyx_x : y * x ≠ x := by intro h; exact hy1 (mul_right_cancel (h.trans (one_mul x).symm))
  have hyx_y : y * x ≠ y := by intro h; exact hx1 (mul_left_cancel (h.trans (mul_one y).symm))
  let F : Finset G := {1, x, y, x * y, y * x}
  have hFcard : F.card = 5 := by
    dsimp only [F]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hxy]
    · simp [hxy_y.symm, hyx_y.symm]
    · simp [hxy_ne, hxy_x.symm, hyx_x.symm]
    · simp [hx1.symm, hy1.symm, hxy1.symm, hyx1.symm]
  have hle : F.card ≤ Fintype.card G := by
    simpa [Finset.card_univ] using Finset.card_le_univ F
  omega

private lemma log_five_gt : (7 : ℝ) / 5 < Real.log 5 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 5)]
  have h1 : (4 : ℝ) / 5 ≤ Real.exp (-(1 / 5 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 5 : ℝ))
    linarith
  have h2 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
    have hpos : (0 : ℝ) < Real.exp (1 / 5 : ℝ) := Real.exp_pos _
    have hmul : Real.exp (1 / 5 : ℝ) * Real.exp (-(1 / 5 : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    have h45 : (4 : ℝ) / 5 * Real.exp (1 / 5 : ℝ) ≤ 1 := by
      calc (4 : ℝ) / 5 * Real.exp (1 / 5 : ℝ)
          ≤ Real.exp (-(1 / 5 : ℝ)) * Real.exp (1 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
        _ = 1 := by rw [mul_comm]; exact hmul
    linarith
  have h7 : Real.exp (7 / 5 : ℝ) = (Real.exp (1 / 5 : ℝ)) ^ 7 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [h7]
  have hpow : (Real.exp (1 / 5 : ℝ)) ^ 7 ≤ ((5 : ℝ) / 4) ^ 7 :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h2 7
  have hnum : ((5 : ℝ) / 4) ^ 7 < 5 := by norm_num
  linarith

private lemma log_card_gt {G : Type} [Group G] [Fintype G]
    (hnc : ∃ x y : G, x * y ≠ y * x) : (7 : ℝ) / 5 < Real.log (Fintype.card G) := by
  have h5 : (5 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast nonabelian_card_ge_five hnc
  exact lt_of_lt_of_le log_five_gt (Real.log_le_log (by norm_num) h5)

private lemma cayley_translate_edist {G : Type} [Group G] (S : Set G) (a x y : G) :
    (cayleyGraph S).edist (a * x) (a * y) = (cayleyGraph S).edist x y := by
  let f : (cayleyGraph S) →g (cayleyGraph S) :=
    { toFun := fun z => a * z
      map_rel' := by
        intro b c hbc
        simp only [cayleyGraph, SimpleGraph.fromRel_adj] at hbc ⊢
        refine ⟨fun h => hbc.1 (mul_left_cancel h), ?_⟩
        simpa [mul_assoc] using hbc.2 }
  let g : (cayleyGraph S) →g (cayleyGraph S) :=
    { toFun := fun z => a⁻¹ * z
      map_rel' := by
        intro b c hbc
        simp only [cayleyGraph, SimpleGraph.fromRel_adj] at hbc ⊢
        refine ⟨fun h => hbc.1 (mul_left_cancel h), ?_⟩
        simpa [mul_assoc] using hbc.2 }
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

private lemma cayley_gen_edist_le_one {G : Type} [Group G] {S : Set G} {s : G} (hs : s ∈ S) :
    (cayleyGraph S).edist 1 s ≤ (1 : ℕ) := by
  rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
  by_cases h : (1 : G) = s
  · exact Or.inr h
  · exact Or.inl (by
      rw [cayleyGraph, SimpleGraph.fromRel_adj]
      exact ⟨h, Or.inl (by simpa using hs)⟩)

private lemma cayley_connected {G : Type} [Group G] {S : Set G} (hS : Subgroup.closure S = ⊤) :
    (cayleyGraph S).Connected := by
  have hreach1 : ∀ g : G, (cayleyGraph S).Reachable 1 g := by
    intro g
    have hg : g ∈ Subgroup.closure S := by rw [hS]; trivial
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · intro s hs
      have hd := cayley_gen_edist_le_one hs
      have hne : (cayleyGraph S).edist 1 s ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt hd (ENat.natCast_lt_top _))
      obtain ⟨w, _⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
      exact ⟨w⟩
    · exact SimpleGraph.Reachable.refl 1
    · intro a b _ _ ha hb
      let f : (cayleyGraph S) →g (cayleyGraph S) :=
        { toFun := fun z => a * z
          map_rel' := by
            intro u v huv
            simp only [cayleyGraph, SimpleGraph.fromRel_adj] at huv ⊢
            exact ⟨fun h => huv.1 (mul_left_cancel h), by simpa [mul_assoc] using huv.2⟩ }
      have hab : (cayleyGraph S).Reachable a (a * b) := by
        simpa [f] using hb.map f
      exact ha.trans hab
    · intro a _ ha
      let f : (cayleyGraph S) →g (cayleyGraph S) :=
        { toFun := fun z => a⁻¹ * z
          map_rel' := by
            intro u v huv
            simp only [cayleyGraph, SimpleGraph.fromRel_adj] at huv ⊢
            exact ⟨fun h => huv.1 (mul_left_cancel h), by simpa [mul_assoc] using huv.2⟩ }
      have ha1 : (cayleyGraph S).Reachable a⁻¹ 1 := by
        simpa [f] using ha.map f
      exact ha1.symm
  refine ⟨fun u v => (hreach1 u).symm.trans (hreach1 v)⟩

private lemma cayley_edist_le_card_sub_one {G : Type} [Group G] [Fintype G]
    {S : Set G} (hS : Subgroup.closure S = ⊤) (u v : G) :
    (cayleyGraph S).edist u v ≤ (Fintype.card G - 1 : ℕ) := by
  classical
  obtain ⟨w⟩ := cayley_connected hS u v
  have hp := w.toPath.property.length_lt
  exact ((cayleyGraph S).edist_le w.toPath.val).trans (by exact_mod_cast (by omega : w.toPath.val.length ≤ Fintype.card G - 1))

private lemma cayley_dense_edist_le_two {G : Type} [Group G] [Fintype G] (S : Set G)
    (hdense : Fintype.card G < 2 * {x : G | (cayleyGraph S).edist 1 x ≤ (1 : ℕ)}.ncard)
    (g : G) : (cayleyGraph S).edist 1 g ≤ (2 : ℕ) := by
  classical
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

private lemma exists_outside_cosets {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (T : Finset G) (hH : H ≠ ⊤)
    (hsparse : T.card ^ 2 * Nat.card H ≤ Fintype.card G) :
    ∃ g : G, ∀ t ∈ T, t⁻¹ * g ∉ H := by
  classical
  let U : Finset G := T.biUnion (fun t => Finset.univ.filter (fun g : G => t⁻¹ * g ∈ H))
  have hcoset : ∀ t : G, (Finset.univ.filter (fun g : G => t⁻¹ * g ∈ H)).card = Nat.card H := by
    intro t
    have heq : (Finset.univ.filter (fun g : G => t⁻¹ * g ∈ H)).card =
        (Finset.univ.filter (fun h : G => h ∈ H)).card := by
      refine Finset.card_bij (fun g _ => t⁻¹ * g) ?_ ?_ ?_
      · intro g hg
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩
      · intro a _ b _ hab
        exact mul_left_cancel hab
      · intro h hh
        refine ⟨t * h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_mul_cancel_left t h⟩
        simpa using (Finset.mem_filter.mp hh).2
    rw [heq, Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab; exact congrArg Subtype.val hab
    · intro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hUle : U.card ≤ T.card * Nat.card H := by
    calc U.card ≤ ∑ t ∈ T, (Finset.univ.filter (fun g : G => t⁻¹ * g ∈ H)).card :=
          Finset.card_biUnion_le
      _ = ∑ _t ∈ T, Nat.card H := Finset.sum_congr rfl (fun t _ => hcoset t)
      _ = T.card * Nat.card H := by simp
  have hHpos : 0 < Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨⟨1, H.one_mem⟩⟩
  have hHlt : Nat.card H < Fintype.card G := by
    have hle : Nat.card H ≤ Fintype.card G := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    refine lt_of_le_of_ne hle ?_
    intro heq
    apply hH
    rw [eq_top_iff]
    intro g _
    have hcard : Fintype.card ↥H = Fintype.card G := by rwa [← Nat.card_eq_fintype_card]
    have hbij : Function.Bijective (Subtype.val : ↥H → G) :=
      (Fintype.bijective_iff_injective_and_card (Subtype.val : ↥H → G)).mpr
        ⟨Subtype.val_injective, hcard⟩
    rcases hbij.2 g with ⟨⟨x, hx⟩, rfl⟩
    exact hx
  have hUlt : U.card < Fintype.card G := by
    by_cases h0 : T.card = 0
    · rw [h0, zero_mul] at hUle
      have hGpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
      omega
    · by_cases h1 : T.card = 1
      · rw [h1, one_mul] at hUle
        omega
      · have hsq : T.card < T.card ^ 2 := by
          have h2 : 2 ≤ T.card := by omega
          rw [sq]
          nlinarith
        have hmul : T.card * Nat.card H < T.card ^ 2 * Nat.card H :=
          Nat.mul_lt_mul_of_pos_right hsq hHpos
        omega
  have hne : (Finset.univ \ U).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  rcases hne with ⟨g, hg⟩
  refine ⟨g, fun t ht hmem => ?_⟩
  have hgU : g ∈ U :=
    Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
  exact (Finset.mem_sdiff.mp hg).2 hgU

private lemma escape_card_le_one {G : Type} [Group G] {S : Set G} (hS : Subgroup.closure S = ⊤)
    (H : Subgroup G) (T : Finset G) (hH : H ≠ ⊤) (hT : T.card ≤ 1) :
    ∃ g : G, (cayleyGraph S).edist 1 g ≤ (1 : ℕ) ∧ ∀ t ∈ T, t⁻¹ * g ∉ H := by
  by_cases h0 : T.card = 0
  · refine ⟨1, by simp, fun t ht => ?_⟩
    rw [Finset.card_eq_zero] at h0
    subst h0
    exact (Finset.notMem_empty t ht).elim
  · have h1 : T.card = 1 := by omega
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp h1
    by_cases htH : t ∈ H
    · have hexS : ∃ s ∈ S, s ∉ H := by
        by_contra hall
        have hsub : S ⊆ (H : Set G) := fun s hs => by
          by_contra hns
          exact hall ⟨s, hs, hns⟩
        have hle : Subgroup.closure S ≤ H := (Subgroup.closure_le H).mpr hsub
        rw [hS] at hle
        exact hH (top_unique hle)
      rcases hexS with ⟨s, hsS, hsH⟩
      refine ⟨s, cayley_gen_edist_le_one hsS, fun u hu => ?_⟩
      rw [Finset.mem_singleton.mp hu]
      intro hmem
      have : s ∈ H := by
        have := H.mul_mem htH hmem
        simpa [mul_assoc] using this
      exact hsH this
    · refine ⟨1, by simp, fun u hu => ?_⟩
      rw [Finset.mem_singleton.mp hu, mul_one]
      intro hmem
      exact htH (by simpa using H.inv_mem hmem)

/-- Uniform polylogarithmic coset-escape radius for large non-abelian finite simple groups
(`1000 < |G|`), sparse generating sets (`2 * |B₁| ≤ |G|`), `2 ≤ T.card`, and small-index
subgroups (`|G| ≤ Nat.card H ^ 2`). -/
def H1 : Prop :=
  ∃ a : ℕ, ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
    (∃ x y : G, x * y ≠ y * x) → 1000 < Fintype.card G →
    ∀ S : Set G, Subgroup.closure S = ⊤ →
    2 * {x : G | (cayleyGraph S).edist 1 x ≤ (1 : ℕ)}.ncard ≤ Fintype.card G →
    ∃ r : ℕ, (r : ℝ) ≤ Real.log (Fintype.card G) ^ a ∧
      ∀ (H : Subgroup G) (T : Finset G), H ≠ ⊤ → 2 ≤ T.card →
        Fintype.card G ≤ Nat.card H ^ 2 →
        T.card ^ 2 * Nat.card H ≤ Fintype.card G →
        ∃ g : G, (cayleyGraph S).edist 1 g ≤ r ∧ ∀ t ∈ T, t⁻¹ * g ∉ H

/-- Uniform polylogarithmic coset-escape radius for large non-abelian finite simple groups
(`1000 < |G|`), sparse generating sets (`2 * |B₁| ≤ |G|`), `2 ≤ T.card`, and large-index
subgroups (`Nat.card H ^ 2 < |G|`). -/
def H2 : Prop :=
  ∃ a : ℕ, ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
    (∃ x y : G, x * y ≠ y * x) → 1000 < Fintype.card G →
    ∀ S : Set G, Subgroup.closure S = ⊤ →
    2 * {x : G | (cayleyGraph S).edist 1 x ≤ (1 : ℕ)}.ncard ≤ Fintype.card G →
    ∃ r : ℕ, (r : ℝ) ≤ Real.log (Fintype.card G) ^ a ∧
      ∀ (H : Subgroup G) (T : Finset G), H ≠ ⊤ → 2 ≤ T.card →
        Nat.card H ^ 2 < Fintype.card G →
        T.card ^ 2 * Nat.card H ≤ Fintype.card G →
        ∃ g : G, (cayleyGraph S).edist 1 g ≤ r ∧ ∀ t ∈ T, t⁻¹ * g ∉ H

theorem main : H1 → H2 → OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R3.H1 := by
  rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
  refine ⟨max 21 (max a₁ a₂), ?_⟩
  intro G _ _ _ hnc S hS
  have hlog : (7 : ℝ) / 5 < Real.log (Fintype.card G) := log_card_gt hnc
  have hlog1 : (1 : ℝ) ≤ Real.log (Fintype.card G) := by linarith
  by_cases hsmall : Fintype.card G ≤ 1000
  · refine ⟨Fintype.card G - 1, ?_, ?_⟩
    · have hpow21 : (1000 : ℝ) ≤ Real.log (Fintype.card G) ^ 21 := by
        have h1 : ((7 : ℝ) / 5) ^ 21 ≤ Real.log (Fintype.card G) ^ 21 :=
          pow_le_pow_left₀ (by norm_num) (le_of_lt hlog) 21
        have hnum : (1000 : ℝ) ≤ ((7 : ℝ) / 5) ^ 21 := by norm_num
        linarith
      have hcardR : ((Fintype.card G - 1 : ℕ) : ℝ) ≤ (1000 : ℝ) := by
        exact_mod_cast (by omega : Fintype.card G - 1 ≤ 1000)
      have hmono : Real.log (Fintype.card G) ^ 21 ≤ Real.log (Fintype.card G) ^ max 21 (max a₁ a₂) :=
        pow_le_pow_right₀ hlog1 (le_max_left _ _)
      linarith
    · intro H T hH hsparse
      obtain ⟨g, hg⟩ := exists_outside_cosets H T hH hsparse
      exact ⟨g, cayley_edist_le_card_sub_one hS 1 g, hg⟩
  have hbig : 1000 < Fintype.card G := Nat.lt_of_not_ge hsmall
  by_cases hdense : Fintype.card G < 2 * {x : G | (cayleyGraph S).edist 1 x ≤ (1 : ℕ)}.ncard
  · refine ⟨2, ?_, ?_⟩
    · have h2 : (2 : ℝ) ≤ Real.log (Fintype.card G) ^ 21 := by
        have h1 : ((7 : ℝ) / 5) ^ 21 ≤ Real.log (Fintype.card G) ^ 21 :=
          pow_le_pow_left₀ (by norm_num) (le_of_lt hlog) 21
        have hnum : (2 : ℝ) ≤ ((7 : ℝ) / 5) ^ 21 := by norm_num
        linarith
      have hmono : Real.log (Fintype.card G) ^ 21 ≤ Real.log (Fintype.card G) ^ max 21 (max a₁ a₂) :=
        pow_le_pow_right₀ hlog1 (le_max_left _ _)
      norm_num
      linarith
    · intro H T hH hsparse
      obtain ⟨g, hg⟩ := exists_outside_cosets H T hH hsparse
      exact ⟨g, cayley_dense_edist_le_two S hdense g, hg⟩
  have hsparseS : 2 * {x : G | (cayleyGraph S).edist 1 x ≤ (1 : ℕ)}.ncard ≤ Fintype.card G :=
    Nat.le_of_not_gt hdense
  obtain ⟨r₁, hr₁_bd, hr₁⟩ := ha₁ G hnc hbig S hS hsparseS
  obtain ⟨r₂, hr₂_bd, hr₂⟩ := ha₂ G hnc hbig S hS hsparseS
  refine ⟨max r₁ (max r₂ 1), ?_, ?_⟩
  · have hmax_le : ((max r₁ (max r₂ 1) : ℕ) : ℝ) ≤
        Real.log (Fintype.card G) ^ max 21 (max a₁ a₂) := by
      have hm1 : Real.log (Fintype.card G) ^ a₁ ≤ Real.log (Fintype.card G) ^ max 21 (max a₁ a₂) :=
        pow_le_pow_right₀ hlog1 (le_trans (le_max_left _ _) (le_max_right _ _))
      have hm2 : Real.log (Fintype.card G) ^ a₂ ≤ Real.log (Fintype.card G) ^ max 21 (max a₁ a₂) :=
        pow_le_pow_right₀ hlog1 (le_trans (le_max_right _ _) (le_max_right _ _))
      have hm0 : (1 : ℝ) ≤ Real.log (Fintype.card G) ^ max 21 (max a₁ a₂) :=
        one_le_pow₀ hlog1
      rw [Nat.cast_max, Nat.cast_max, Nat.cast_one]
      exact max_le (le_trans hr₁_bd hm1) (max_le (le_trans hr₂_bd hm2) hm0)
    exact hmax_le
  · intro H T hH hsparse
    by_cases hT1 : T.card ≤ 1
    · obtain ⟨g, hg1, hgH⟩ := escape_card_le_one hS H T hH hT1
      refine ⟨g, le_trans hg1 ?_, hgH⟩
      exact_mod_cast (le_trans (le_max_right r₂ 1) (le_max_right r₁ _))
    have hT2 : 2 ≤ T.card := by omega
    by_cases hidx : Fintype.card G ≤ Nat.card H ^ 2
    · obtain ⟨g, hgr, hgH⟩ := hr₁ H T hH hT2 hidx hsparse
      refine ⟨g, le_trans hgr ?_, hgH⟩
      exact_mod_cast le_max_left r₁ (max r₂ 1)
    · obtain ⟨g, hgr, hgH⟩ := hr₂ H T hH hT2 (Nat.lt_of_not_ge hidx) hsparse
      refine ⟨g, le_trans hgr ?_, hgH⟩
      exact_mod_cast le_trans (le_max_left r₂ 1) (le_max_right r₁ _)

end OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R3_H1_R1
