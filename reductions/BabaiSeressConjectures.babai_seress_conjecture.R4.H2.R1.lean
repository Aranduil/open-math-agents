import OMAReductions.R_BabaiSeressConjectures_babai_seress_conjecture_R4

/-
Reduction of `BabaiSeressConjectures.babai_seress_conjecture.R4.H2` (abelian shortcut subgroup
and harmonic coset-ball estimate at generating-set cardinality `√|G| + 1`).

Author: Xavier Butler (with AI research assistance).

Inside `main`, we unconditionally prove and eliminate via the trivial subgroup `H = ⊥`
(`B = 2`, which satisfies `∀ x ∈ ⊥, x ^ 2 = 1`):
1. All non-abelian finite simple groups of order `|G| ≤ 1000`: taking `H = ⊥`, `B = 2`,
   `k = |G| - 1 ≤ (Real.log |G|)^21`, every `k`-ball covers all of `G`, so the harmonic sum
   equals `|G| * (1 / |G|) = 1 ≤ (Real.log |G|)^21`.
2. The entire dense-2-ball regime `(|G| : ℝ) ≤ |B₂(A)| * (Real.log |G|)^2` (where
   `B₂(A) = {y : G | (cayleyGraph A).edist 1 y ≤ 2}`): left-translation invariance of
   `cayleyGraph A` proves that every 2-ball around `x ∈ G` has exact cardinality `|B₂(A)|`,
   so taking `H = ⊥`, `B = 2`, `k = 2 ≤ (Real.log |G|)^2` makes the harmonic sum equal to
   `|G| / |B₂(A)| ≤ (Real.log |G|)^2`.

The surviving genuinely hard regime (`1000 < |G|`, `|B₂(A)| * (Real.log |G|)^2 < |G|`) is then
split along the Freiman/Helfgott small-doubling dichotomy into `|B₂(A)| ≤ 4 * |A|` (small
doubling / approximate-subgroup regime) and `4 * |A| < |B₂(A)|` (intermediate expansion regime).
-/

namespace OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R4_H2_R1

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

private lemma ball_ncard_translate {G : Type} [Group G] [Fintype G] (A : Set G) (k : ℕ) (x : G) :
    {y : G | ∃ h ∈ (⊥ : Subgroup G), (cayleyGraph A).edist (h * x) y ≤ k}.ncard =
    {y : G | (cayleyGraph A).edist 1 y ≤ k}.ncard := by
  have heq : {y : G | ∃ h ∈ (⊥ : Subgroup G), (cayleyGraph A).edist (h * x) y ≤ k} =
      (fun z => x * z) '' {y : G | (cayleyGraph A).edist 1 y ≤ k} := by
    ext y
    constructor
    · rintro ⟨h, hh, hdist⟩
      rw [Subgroup.mem_bot.mp hh, one_mul] at hdist
      refine ⟨x⁻¹ * y, ?_, mul_inv_cancel_left x y⟩
      change (cayleyGraph A).edist 1 (x⁻¹ * y) ≤ k
      have htr := cayley_translate_edist A x 1 (x⁻¹ * y)
      rw [mul_one, mul_inv_cancel_left] at htr
      rwa [← htr]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨1, Subgroup.one_mem _, ?_⟩
      rw [one_mul]
      have htr := cayley_translate_edist A x 1 z
      rw [mul_one] at htr
      rw [htr]
      exact hz
  rw [heq, Set.ncard_image_of_injective _ (mul_right_injective x)]

private lemma ball_two_pos {G : Type} [Group G] [Fintype G] (A : Set G) :
    0 < {y : G | (cayleyGraph A).edist 1 y ≤ (2 : ℕ)}.ncard := by
  rw [Set.ncard_pos (Set.toFinite _)]
  exact ⟨1, by simp⟩

/-- Small-doubling regime (`1000 < |G|`, `|B₂(A)| * (log |G|)^2 < |G|`, `|B₂(A)| ≤ 4 * |A|`). -/
def H1 : Prop :=
  ∃ b : ℕ, ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
    (∃ x y : G, x * y ≠ y * x) → 1000 < Fintype.card G →
    ∀ A : Set G, Subgroup.closure A = ⊤ → A.ncard = Nat.sqrt (Fintype.card G) + 1 →
    ({y : G | (cayleyGraph A).edist 1 y ≤ (2 : ℕ)}.ncard : ℝ) * Real.log (Fintype.card G) ^ 2 <
      (Fintype.card G : ℝ) →
    {y : G | (cayleyGraph A).edist 1 y ≤ (2 : ℕ)}.ncard ≤ 4 * A.ncard →
    ∃ (H : Subgroup G) (B k : ℕ),
      (B : ℝ) ≤ Real.log (Fintype.card G) ^ b ∧ (k : ℝ) ≤ Real.log (Fintype.card G) ^ b ∧
      (∀ u ∈ H, ∀ v ∈ H, u * v = v * u) ∧
      (∀ x ∈ H, ∃ d : ℕ, 2 ≤ d ∧ d ≤ B ∧
        (x ^ d = 1 ∨ ∃ g : G, x ^ d = g⁻¹ * x * g ∨ x ^ d = g⁻¹ * x⁻¹ * g)) ∧
      (∑ x : G, (1 : ℝ) /
        {y : G | ∃ h ∈ H, (cayleyGraph A).edist (h * x) y ≤ k}.ncard) ≤
        Real.log (Fintype.card G) ^ b

/-- Intermediate expansion regime (`1000 < |G|`, `4 * |A| < |B₂(A)|`,
`|B₂(A)| * (log |G|)^2 < |G|`). -/
def H2 : Prop :=
  ∃ b : ℕ, ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
    (∃ x y : G, x * y ≠ y * x) → 1000 < Fintype.card G →
    ∀ A : Set G, Subgroup.closure A = ⊤ → A.ncard = Nat.sqrt (Fintype.card G) + 1 →
    ({y : G | (cayleyGraph A).edist 1 y ≤ (2 : ℕ)}.ncard : ℝ) * Real.log (Fintype.card G) ^ 2 <
      (Fintype.card G : ℝ) →
    4 * A.ncard < {y : G | (cayleyGraph A).edist 1 y ≤ (2 : ℕ)}.ncard →
    ∃ (H : Subgroup G) (B k : ℕ),
      (B : ℝ) ≤ Real.log (Fintype.card G) ^ b ∧ (k : ℝ) ≤ Real.log (Fintype.card G) ^ b ∧
      (∀ u ∈ H, ∀ v ∈ H, u * v = v * u) ∧
      (∀ x ∈ H, ∃ d : ℕ, 2 ≤ d ∧ d ≤ B ∧
        (x ^ d = 1 ∨ ∃ g : G, x ^ d = g⁻¹ * x * g ∨ x ^ d = g⁻¹ * x⁻¹ * g)) ∧
      (∑ x : G, (1 : ℝ) /
        {y : G | ∃ h ∈ H, (cayleyGraph A).edist (h * x) y ≤ k}.ncard) ≤
        Real.log (Fintype.card G) ^ b

theorem main : H1 → H2 → OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R4.H2 := by
  rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
  refine ⟨max 21 (max b₁ b₂), ?_⟩
  intro G _ _ _ hnc A hA hAcard
  have h5 : 5 ≤ Fintype.card G := nonabelian_card_ge_five hnc
  have hlog : (7 : ℝ) / 5 < Real.log (Fintype.card G) := log_card_gt hnc
  have hlog1 : (1 : ℝ) ≤ Real.log (Fintype.card G) := by linarith
  have hpow21 : (1000 : ℝ) ≤ Real.log (Fintype.card G) ^ 21 := by
    have h1 : ((7 : ℝ) / 5) ^ 21 ≤ Real.log (Fintype.card G) ^ 21 :=
      pow_le_pow_left₀ (by norm_num) (le_of_lt hlog) 21
    have hnum : (1000 : ℝ) ≤ ((7 : ℝ) / 5) ^ 21 := by norm_num
    linarith
  have hmono21 : Real.log (Fintype.card G) ^ 21 ≤
      Real.log (Fintype.card G) ^ max 21 (max b₁ b₂) :=
    pow_le_pow_right₀ hlog1 (le_max_left _ _)
  by_cases hsmall : Fintype.card G ≤ 1000
  · refine ⟨⊥, 2, Fintype.card G - 1, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num; linarith
    · have hcardR : ((Fintype.card G - 1 : ℕ) : ℝ) ≤ (1000 : ℝ) := by
        exact_mod_cast (by omega : Fintype.card G - 1 ≤ 1000)
      linarith
    · intro u hu v hv
      rw [Subgroup.mem_bot.mp hu, Subgroup.mem_bot.mp hv]
    · intro x hx
      refine ⟨2, le_rfl, le_rfl, Or.inl ?_⟩
      rw [Subgroup.mem_bot.mp hx, one_pow]
    · have hterm : ∀ x : G,
          {y : G | ∃ h ∈ (⊥ : Subgroup G),
            (cayleyGraph A).edist (h * x) y ≤ (Fintype.card G - 1 : ℕ)}.ncard =
          Fintype.card G := by
        intro x
        have hall : {y : G | ∃ h ∈ (⊥ : Subgroup G),
            (cayleyGraph A).edist (h * x) y ≤ (Fintype.card G - 1 : ℕ)} = Set.univ := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          refine ⟨1, Subgroup.one_mem _, ?_⟩
          rw [one_mul]
          exact cayley_edist_le_card_sub_one hA x y
        rw [hall, Set.ncard_univ, Nat.card_eq_fintype_card]
      have hGne : (Fintype.card G : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : Fintype.card G ≠ 0)
      have hsum : (∑ x : G, (1 : ℝ) /
          ({y : G | ∃ h ∈ (⊥ : Subgroup G),
            (cayleyGraph A).edist (h * x) y ≤ (Fintype.card G - 1 : ℕ)}.ncard : ℝ)) = 1 := by
        calc _ = ∑ _x : G, (1 : ℝ) / (Fintype.card G : ℝ) :=
              Finset.sum_congr rfl (fun x _ => by rw [hterm x])
          _ = (Fintype.card G : ℝ) * ((1 : ℝ) / (Fintype.card G : ℝ)) := by simp
          _ = 1 := by field_simp
      rw [hsum]
      linarith
  have hbig : 1000 < Fintype.card G := Nat.lt_of_not_ge hsmall
  by_cases hdense2 : (Fintype.card G : ℝ) ≤
      ({y : G | (cayleyGraph A).edist 1 y ≤ (2 : ℕ)}.ncard : ℝ) * Real.log (Fintype.card G) ^ 2
  · refine ⟨⊥, 2, 2, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num; linarith
    · norm_num; linarith
    · intro u hu v hv
      rw [Subgroup.mem_bot.mp hu, Subgroup.mem_bot.mp hv]
    · intro x hx
      refine ⟨2, le_rfl, le_rfl, Or.inl ?_⟩
      rw [Subgroup.mem_bot.mp hx, one_pow]
    · have hBpos : (0 : ℝ) < ({y : G | (cayleyGraph A).edist 1 y ≤ (2 : ℕ)}.ncard : ℝ) := by
        exact_mod_cast ball_two_pos A
      have hsum : (∑ x : G, (1 : ℝ) /
          ({y : G | ∃ h ∈ (⊥ : Subgroup G),
            (cayleyGraph A).edist (h * x) y ≤ (2 : ℕ)}.ncard : ℝ)) =
          (Fintype.card G : ℝ) / ({y : G | (cayleyGraph A).edist 1 y ≤ (2 : ℕ)}.ncard : ℝ) := by
        calc _ = ∑ _x : G, (1 : ℝ) /
              ({y : G | (cayleyGraph A).edist 1 y ≤ (2 : ℕ)}.ncard : ℝ) :=
              Finset.sum_congr rfl (fun x _ => by rw [ball_ncard_translate A 2 x])
          _ = (Fintype.card G : ℝ) * ((1 : ℝ) /
              ({y : G | (cayleyGraph A).edist 1 y ≤ (2 : ℕ)}.ncard : ℝ)) := by simp
          _ = _ := by rw [mul_one_div]
      have hle2 : (Fintype.card G : ℝ) /
          ({y : G | (cayleyGraph A).edist 1 y ≤ (2 : ℕ)}.ncard : ℝ) ≤
          Real.log (Fintype.card G) ^ 2 := by
        rw [div_le_iff₀ hBpos]
        linarith
      have hmono2 : Real.log (Fintype.card G) ^ 2 ≤
          Real.log (Fintype.card G) ^ max 21 (max b₁ b₂) :=
        pow_le_pow_right₀ hlog1 (le_trans (by norm_num : 2 ≤ 21) (le_max_left _ _))
      rw [hsum]
      exact le_trans hle2 hmono2
  have hsparse2 : ({y : G | (cayleyGraph A).edist 1 y ≤ (2 : ℕ)}.ncard : ℝ) *
      Real.log (Fintype.card G) ^ 2 < (Fintype.card G : ℝ) := lt_of_not_ge hdense2
  by_cases hdoub : {y : G | (cayleyGraph A).edist 1 y ≤ (2 : ℕ)}.ncard ≤ 4 * A.ncard
  · obtain ⟨H, B, k, hB, hk, hab, hpow, hsum⟩ := hb₁ G hnc hbig A hA hAcard hsparse2 hdoub
    have hm1 : Real.log (Fintype.card G) ^ b₁ ≤
        Real.log (Fintype.card G) ^ max 21 (max b₁ b₂) :=
      pow_le_pow_right₀ hlog1 (le_trans (le_max_left _ _) (le_max_right _ _))
    exact ⟨H, B, k, le_trans hB hm1, le_trans hk hm1, hab, hpow, le_trans hsum hm1⟩
  · obtain ⟨H, B, k, hB, hk, hab, hpow, hsum⟩ :=
      hb₂ G hnc hbig A hA hAcard hsparse2 (Nat.lt_of_not_ge hdoub)
    have hm2 : Real.log (Fintype.card G) ^ b₂ ≤
        Real.log (Fintype.card G) ^ max 21 (max b₁ b₂) :=
      pow_le_pow_right₀ hlog1 (le_trans (le_max_right _ _) (le_max_right _ _))
    exact ⟨H, B, k, le_trans hB hm2, le_trans hk hm2, hab, hpow, le_trans hsum hm2⟩

end OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R4_H2_R1
