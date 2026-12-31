import OMAStatements.S_arxiv_2107_05744_c2

-- Reduction arxiv-2107.05744-c2.R1 of The apparent structure of dense Sidon sets
-- (Sean Eberhard and Freddie Manners, arXiv:2107.05744, Conjecture 5.1)
-- Credit: @para1lel
--
-- Exact logical equivalence `main <-> H1 /\ H2` proved unconditionally:
-- (1) Difference characterization of `IsSidon`, exact off-diagonal difference injection,
--     fundamental upper bound `|S| * (|S| - 1) + 1 <= |G|`, translation/subset/epsilon
--     invariance of `IsSidon` and `ArisesFromPlane`, and extension of any Sidon set to a
--     maximal Sidon set containing `0`.
-- (2) Complete unconditional Singer / development projective plane construction
--     (`arisesFromPlane_of_planarDifferenceSet`): every planar difference set
--     (`|S| * (|S| - 1) + 1 = |G|`, `3 <= |S|`) yields a `Configuration.ProjectivePlane G G`
--     with regular collineation action and `|P| = |G|` (zero size error for every `eps > 0`).
-- (3) Converse Proposition 2.1 of Eberhard and Manners (`isSidon_of_plane_action`): any
--     collineation action on a projective plane with trivial point/line stabilizers yields a
--     Sidon set `{g | g +v p in l}`.
-- (4) Exact equivalence `main <-> H1 /\ H2` on maximal non-planar-difference Sidon sets
--     containing `0`, splitting cyclic groups (`IsAddCyclic G`, `H1`: Singer/Bose-Chowla/Ruzsa
--     regime) from non-cyclic finite abelian groups (`not IsAddCyclic G`, `H2`: Bose/Hughes/
--     Ganley/F_p^2 regime).

namespace OMA.R_arxiv_2107_05744_c2_R1

open OMA.S_arxiv_2107_05744_c2

/-! ### Part 1: Difference Characterization, Fundamental Sidon Bound, and Invariance -/

private lemma isSidon_iff_diff {G : Type} [AddCommGroup G] (S : Finset G) :
    IsSidon S ↔
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x ≠ y → x - y = z - w → x = z ∧ y = w := by
  constructor
  · intro hS x hx y hy z hz w hw hxy hdiff
    have hsum : x + w = z + y := by
      have := congrArg (· + (y + w)) hdiff
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
    rcases hS x hx w hw z hz y hy hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd rfl hxy
  · intro hdiff x hx y hy z hz w hw hsum
    by_cases hxz : x = z
    · subst hxz
      exact Or.inl ⟨rfl, add_left_cancel hsum⟩
    · have hsub : x - z = w - y := by
        calc x - z = (x + y) - (z + y) := by abel
          _ = (z + w) - (z + y) := by rw [hsum]
          _ = w - y := by abel
      obtain ⟨hxw, hzy⟩ := hdiff x hx z hz w hw y hy hxz hsub
      exact Or.inr ⟨hxw, hzy.symm⟩

private lemma isSidon_subset {G : Type} [AddCommGroup G] {T S : Finset G}
    (hTS : T ⊆ S) (hS : IsSidon S) : IsSidon T :=
  fun x hx y hy z hz w hw h => hS x (hTS hx) y (hTS hy) z (hTS hz) w (hTS hw) h

private lemma isSidon_translate {G : Type} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (t : G) :
    IsSidon (S.image (· + t)) ↔ IsSidon S := by
  constructor
  · intro h x hx y hy z hz w hw hsum
    have hsum' : (x + t) + (y + t) = (z + t) + (w + t) := by
      calc (x + t) + (y + t) = (x + y) + (t + t) := by abel
        _ = (z + w) + (t + t) := by rw [hsum]
        _ = (z + t) + (w + t) := by abel
    rcases h (x + t) (Finset.mem_image_of_mem _ hx) (y + t) (Finset.mem_image_of_mem _ hy)
        (z + t) (Finset.mem_image_of_mem _ hz) (w + t) (Finset.mem_image_of_mem _ hw) hsum' with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨add_right_cancel h1, add_right_cancel h2⟩
    · exact Or.inr ⟨add_right_cancel h1, add_right_cancel h2⟩
  · intro h x hx y hy z hz w hw hsum
    rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
    rcases Finset.mem_image.mp hz with ⟨z', hz', rfl⟩
    rcases Finset.mem_image.mp hw with ⟨w', hw', rfl⟩
    have hsum' : x' + y' = z' + w' := by
      apply add_right_cancel (b := t + t)
      calc (x' + y') + (t + t) = (x' + t) + (y' + t) := by abel
        _ = (z' + t) + (w' + t) := hsum
        _ = (z' + w') + (t + t) := by abel
    rcases h x' hx' y' hy' z' hz' w' hw' hsum' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

private lemma arisesFromPlane_subset {G : Type} [AddCommGroup G] {ε : ℝ}
    {T S : Finset G} (hTS : T ⊆ S) (hS : ArisesFromPlane ε S) :
    ArisesFromPlane ε T := by
  rcases hS with ⟨P, L, hfin, hmem, hpp, hactP, hactL, hcard, hcoll, p, l, hstabP, hstabL, hinc⟩
  exact ⟨P, L, hfin, hmem, hpp, hactP, hactL, hcard, hcoll, p, l, hstabP, hstabL,
    fun g hg => hinc g (hTS hg)⟩

private lemma arisesFromPlane_translate {G : Type} [AddCommGroup G] [DecidableEq G]
    {ε : ℝ} {S : Finset G} (t : G) :
    ArisesFromPlane ε (S.image (· + t)) → ArisesFromPlane ε S := by
  rintro ⟨P, L, hfin, hmem, hpp, hactP, hactL, hcard, hcoll, p, l, hstabP, hstabL, hinc⟩
  refine ⟨P, L, hfin, hmem, hpp, hactP, hactL, hcard, hcoll, t +ᵥ p, l, ?_, hstabL, ?_⟩
  · intro g hg
    apply hstabP g
    have h1 : t +ᵥ (g +ᵥ p) = t +ᵥ p := by
      rw [vadd_vadd, add_comm t g, ← vadd_vadd]
      exact hg
    have h2 := congrArg ((-t) +ᵥ ·) h1
    simpa [vadd_vadd] using h2
  · intro g hg
    have hmem' := hinc (g + t) (Finset.mem_image_of_mem _ hg)
    rwa [← vadd_vadd] at hmem'

private lemma sidon_offDiag_injOn {G : Type} [AddCommGroup G] {S : Finset G}
    (hS : IsSidon S) :
    Set.InjOn (fun p : G × G => p.1 - p.2) (S.offDiag : Set (G × G)) := by
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_offDiag] at ha hb
  obtain ⟨h1, h2⟩ := (isSidon_iff_diff S).mp hS a.1 ha.1 a.2 ha.2.1 b.1 hb.1 b.2 hb.2.1 ha.2.2 hab
  exact Prod.ext h1 h2

private lemma sidon_card_bound {G : Type} [AddCommGroup G] [Finite G]
    (S : Finset G) (hS : IsSidon S) :
    S.card * (S.card - 1) + 1 ≤ Nat.card G := by
  classical
  have := Fintype.ofFinite G
  let diffs : Finset G := S.offDiag.image (fun p : G × G => p.1 - p.2)
  have hcard_diffs : diffs.card = S.card * (S.card - 1) := by
    rw [Finset.card_image_of_injOn (sidon_offDiag_injOn hS), Finset.offDiag_card]
    have h1 : S.card * S.card - S.card = S.card * (S.card - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    exact h1
  have hzero_not_mem : (0 : G) ∉ diffs := by
    intro h0
    rcases Finset.mem_image.mp h0 with ⟨p, hp, heq⟩
    rw [Finset.mem_offDiag] at hp
    exact hp.2.2 (sub_eq_zero.mp heq)
  have hsub : insert (0 : G) diffs ⊆ Finset.univ := Finset.subset_univ _
  have hcard_le : (insert (0 : G) diffs).card ≤ Fintype.card G := by
    simpa [Finset.card_univ] using Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hzero_not_mem, hcard_diffs, ← Nat.card_eq_fintype_card] at hcard_le
  omega

private lemma exists_maximal_sidon {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G]
    (S : Finset G) (hS : IsSidon S) :
    ∃ T : Finset G, S ⊆ T ∧ IsSidon T ∧ ∀ g : G, g ∉ T → ¬ IsSidon (insert g T) := by
  classical
  have := Fintype.ofFinite G
  suffices ∀ k : ℕ, ∀ A : Finset G, Fintype.card G - A.card ≤ k → IsSidon A →
      ∃ T : Finset G, A ⊆ T ∧ IsSidon T ∧ ∀ g : G, g ∉ T → ¬ IsSidon (insert g T) by
    exact this (Fintype.card G - S.card) S le_rfl hS
  intro k
  induction k with
  | zero =>
    intro A hle hA
    refine ⟨A, Finset.Subset.refl A, hA, fun g hg _ => ?_⟩
    have hcard : A.card = Fintype.card G := by
      have := Finset.card_le_univ A
      omega
    have huniv : A = Finset.univ := Finset.eq_univ_of_card A hcard
    exact hg (huniv ▸ Finset.mem_univ g)
  | succ k ih =>
    intro A hle hA
    by_cases hmax : ∀ g : G, g ∉ A → ¬ IsSidon (insert g A)
    · exact ⟨A, Finset.Subset.refl A, hA, hmax⟩
    · push Not at hmax
      rcases hmax with ⟨g, hg, hAg⟩
      have hcard_ins : (insert g A).card = A.card + 1 := Finset.card_insert_of_notMem hg
      have hle' : Fintype.card G - (insert g A).card ≤ k := by omega
      obtain ⟨T, hAT, hT, hTmax⟩ := ih (insert g A) hle' hAg
      exact ⟨T, (Finset.subset_insert g A).trans hAT, hT, hTmax⟩

/-! ### Part 2: Unconditional Projective Plane Construction for All Planar Difference Sets -/

private lemma planar_diff_exists {G : Type} [AddCommGroup G] [Finite G]
    (S : Finset G) (hS : IsSidon S) (hplan : S.card * (S.card - 1) + 1 = Nat.card G) :
    ∀ g : G, g ≠ 0 → ∃ x ∈ S, ∃ y ∈ S, x - y = g := by
  classical
  have := Fintype.ofFinite G
  let diffs : Finset G := S.offDiag.image (fun p : G × G => p.1 - p.2)
  have hcard_diffs : diffs.card = S.card * (S.card - 1) := by
    rw [Finset.card_image_of_injOn (sidon_offDiag_injOn hS), Finset.offDiag_card,
      Nat.mul_sub_left_distrib, mul_one]
  have hzero_not_mem : (0 : G) ∉ diffs := by
    intro h0
    rcases Finset.mem_image.mp h0 with ⟨p, hp, heq⟩
    rw [Finset.mem_offDiag] at hp
    exact hp.2.2 (sub_eq_zero.mp heq)
  have hcard_ins : (insert (0 : G) diffs).card = Fintype.card G := by
    rw [Finset.card_insert_of_notMem hzero_not_mem, hcard_diffs, ← Nat.card_eq_fintype_card]
    omega
  have huniv : insert (0 : G) diffs = Finset.univ := Finset.eq_univ_of_card _ hcard_ins
  intro g hg
  have hmem : g ∈ insert (0 : G) diffs := huniv ▸ Finset.mem_univ g
  have hmem_diffs : g ∈ diffs := (Finset.mem_insert.mp hmem).resolve_left hg
  rcases Finset.mem_image.mp hmem_diffs with ⟨⟨x, y⟩, hxy, heq⟩
  rw [Finset.mem_offDiag] at hxy
  exact ⟨x, hxy.1, y, hxy.2.1, heq⟩

private lemma arisesFromPlane_of_planarDifferenceSet {G : Type} [AddCommGroup G] [Finite G]
    {ε : ℝ} (hε : 0 < ε) (S : Finset G) (hS : IsSidon S)
    (hcard3 : 3 ≤ S.card) (hplan : S.card * (S.card - 1) + 1 = Nat.card G) :
    ArisesFromPlane ε S := by
  classical
  have := Fintype.ofFinite G
  let instMem : Membership G G := ⟨fun l p => p - l ∈ S⟩
  have hmem_iff : ∀ (p l : G), instMem.mem l p ↔ p - l ∈ S := fun _ _ => Iff.rfl
  have hcardG : Fintype.card G = S.card * (S.card - 1) + 1 := by
    rw [← Nat.card_eq_fintype_card, hplan]
  have h2mul : 2 * S.card ≤ S.card * (S.card - 1) := by
    simpa [mul_comm] using Nat.mul_le_mul_left S.card (by omega : 2 ≤ S.card - 1)
  have hltG : S.card < Fintype.card G := by omega
  have h2ltG : 2 * S.card - 1 < Fintype.card G := by omega
  have hdiff := planar_diff_exists S hS hplan
  have hnondeg : @Configuration.Nondegenerate G G instMem :=
    { exists_point := fun l => by
        let pts : Finset G := S.image (· + l)
        have hcard_pts : pts.card = S.card :=
          Finset.card_image_of_injective S (add_left_injective l)
        have hne : pts ≠ Finset.univ := by
          intro h
          have := congrArg Finset.card h
          rw [hcard_pts, Finset.card_univ] at this
          omega
        obtain ⟨p, hp⟩ : ∃ p : G, p ∉ pts := by
          by_contra hall
          push Not at hall
          exact hne (Finset.eq_univ_iff_forall.mpr hall)
        refine ⟨p, fun hmem => hp ?_⟩
        exact Finset.mem_image.mpr ⟨p - l, hmem, sub_add_cancel p l⟩
      exists_line := fun p => by
        let lines : Finset G := S.image (fun s => p - s)
        have hcard_lines : lines.card = S.card :=
          Finset.card_image_of_injective S (fun a b hab => sub_right_injective hab)
        have hne : lines ≠ Finset.univ := by
          intro h
          have := congrArg Finset.card h
          rw [hcard_lines, Finset.card_univ] at this
          omega
        obtain ⟨l, hl⟩ : ∃ l : G, l ∉ lines := by
          by_contra hall
          push Not at hall
          exact hne (Finset.eq_univ_iff_forall.mpr hall)
        refine ⟨l, fun hmem => hl ?_⟩
        exact Finset.mem_image.mpr ⟨p - l, hmem, sub_sub_cancel p l⟩
      eq_or_eq := fun {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ => by
        have hsum : (p₁ - l₁) + (p₂ - l₂) = (p₂ - l₁) + (p₁ - l₂) := by abel
        rcases hS (p₁ - l₁) h₁₁ (p₂ - l₂) h₂₂ (p₂ - l₁) h₂₁ (p₁ - l₂) h₁₂ hsum with
            ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl (sub_left_injective h1)
        · exact Or.inr (sub_right_injective h1) }
  have hhasPts : @Configuration.HasPoints G G instMem :=
    { toNondegenerate := hnondeg
      mkPoint := fun {l₁ l₂} hl =>
        let hex := hdiff (l₂ - l₁) (sub_ne_zero.mpr hl.symm)
        l₁ + hex.choose
      mkPoint_ax := fun {l₁ l₂} hl => by
        let hex := hdiff (l₂ - l₁) (sub_ne_zero.mpr hl.symm)
        let x := hex.choose
        have hx : x ∈ S := hex.choose_spec.1
        have hy_ex := hex.choose_spec.2
        let y := hy_ex.choose
        have hy : y ∈ S := hy_ex.choose_spec.1
        have hxy : x - y = l₂ - l₁ := hy_ex.choose_spec.2
        refine ⟨?_, ?_⟩
        · show (l₁ + x) - l₁ ∈ S
          simpa using hx
        · show (l₁ + x) - l₂ ∈ S
          have heq : l₁ + x - l₂ = y := by
            calc l₁ + x - l₂ = (x - y) - (l₂ - l₁) + y := by abel
              _ = 0 + y := by rw [hxy, sub_self]
              _ = y := zero_add y
          rwa [heq] }
  have hhasLines : @Configuration.HasLines G G instMem :=
    { toNondegenerate := hnondeg
      mkLine := fun {p₁ p₂} hp =>
        let hex := hdiff (p₁ - p₂) (sub_ne_zero.mpr hp)
        p₁ - hex.choose
      mkLine_ax := fun {p₁ p₂} hp => by
        let hex := hdiff (p₁ - p₂) (sub_ne_zero.mpr hp)
        let x := hex.choose
        have hx : x ∈ S := hex.choose_spec.1
        have hy_ex := hex.choose_spec.2
        let y := hy_ex.choose
        have hy : y ∈ S := hy_ex.choose_spec.1
        have hxy : x - y = p₁ - p₂ := hy_ex.choose_spec.2
        refine ⟨?_, ?_⟩
        · show p₁ - (p₁ - x) ∈ S
          simpa using hx
        · show p₂ - (p₁ - x) ∈ S
          have heq : p₂ - (p₁ - x) = y := by
            calc p₂ - (p₁ - x) = (x - y) - (p₁ - p₂) + y := by abel
              _ = 0 + y := by rw [hxy, sub_self]
              _ = y := zero_add y
          rwa [heq] }
  have hexists_cfg : ∃ (p₁ p₂ p₃ : G) (l₁ l₂ l₃ : G),
      ¬ instMem.mem l₂ p₁ ∧ ¬ instMem.mem l₃ p₁ ∧
      ¬ instMem.mem l₁ p₂ ∧ instMem.mem l₂ p₂ ∧ instMem.mem l₃ p₂ ∧
      ¬ instMem.mem l₁ p₃ ∧ instMem.mem l₂ p₃ ∧ ¬ instMem.mem l₃ p₃ := by
    have hcard1 : 0 < S.card := by omega
    obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp hcard1
    have hcard2 : 0 < (S.erase s₁).card := by rw [Finset.card_erase_of_mem hs₁]; omega
    obtain ⟨s₂, hs₂'⟩ := Finset.card_pos.mp hcard2
    have hs₂ : s₂ ∈ S := Finset.mem_of_mem_erase hs₂'
    have h12 : s₂ ≠ s₁ := Finset.ne_of_mem_erase hs₂'
    have hcard3' : 0 < ((S.erase s₁).erase s₂).card := by
      rw [Finset.card_erase_of_mem hs₂', Finset.card_erase_of_mem hs₁]
      omega
    obtain ⟨s₃, hs₃''⟩ := Finset.card_pos.mp hcard3'
    have hs₃' : s₃ ∈ S.erase s₁ := Finset.mem_of_mem_erase hs₃''
    have hs₃ : s₃ ∈ S := Finset.mem_of_mem_erase hs₃'
    have h31 : s₃ ≠ s₁ := Finset.ne_of_mem_erase hs₃'
    let l₂ : G := 0
    let p₂ : G := s₁
    let p₃ : G := s₂
    let l₃ : G := s₁ - s₃
    have hp2_l2 : instMem.mem l₂ p₂ := by show s₁ - 0 ∈ S; simpa using hs₁
    have hp3_l2 : instMem.mem l₂ p₃ := by show s₂ - 0 ∈ S; simpa using hs₂
    have hp2_l3 : instMem.mem l₃ p₂ := by show s₁ - (s₁ - s₃) ∈ S; simpa using hs₃
    have hl3_ne_l2 : l₃ ≠ l₂ := sub_ne_zero.mpr h31.symm
    have hp3_not_l3 : ¬ instMem.mem l₃ p₃ := by
      intro hmem3
      rcases hnondeg.eq_or_eq hp2_l2 hp3_l2 hp2_l3 hmem3 with hpeq | hleq
      · exact h12 hpeq.symm
      · exact hl3_ne_l2 hleq.symm
    let badPts : Finset G := S.image (· + l₂) ∪ S.image (· + l₃)
    have hp2_inter : p₂ ∈ S.image (· + l₂) ∩ S.image (· + l₃) := by
      rw [Finset.mem_inter]
      exact ⟨Finset.mem_image.mpr ⟨s₁, hs₁, by simp [p₂, l₂]⟩,
        Finset.mem_image.mpr ⟨s₃, hs₃, by simp [p₂, l₃]⟩⟩
    have hbadPts_card : badPts.card ≤ 2 * S.card - 1 := by
      have h1 : badPts.card + (S.image (· + l₂) ∩ S.image (· + l₃)).card =
          (S.image (· + l₂)).card + (S.image (· + l₃)).card :=
        Finset.card_union_add_card_inter (S.image (· + l₂)) (S.image (· + l₃))
      have hc1 : (S.image (· + l₂)).card = S.card :=
        Finset.card_image_of_injective S (add_left_injective l₂)
      have hc2 : (S.image (· + l₃)).card = S.card :=
        Finset.card_image_of_injective S (add_left_injective l₃)
      have hpos : 1 ≤ (S.image (· + l₂) ∩ S.image (· + l₃)).card :=
        Finset.card_pos.mpr ⟨p₂, hp2_inter⟩
      omega
    obtain ⟨p₁, hp₁⟩ : ∃ p₁ : G, p₁ ∉ badPts := by
      by_contra hall
      push Not at hall
      have huniv : badPts = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      have := congrArg Finset.card huniv
      rw [Finset.card_univ] at this
      omega
    have hp1_not_l2 : ¬ instMem.mem l₂ p₁ := fun h =>
      hp₁ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p₁ - l₂, h, sub_add_cancel p₁ l₂⟩))
    have hp1_not_l3 : ¬ instMem.mem l₃ p₁ := fun h =>
      hp₁ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p₁ - l₃, h, sub_add_cancel p₁ l₃⟩))
    let badLines : Finset G := S.image (fun s => p₂ - s) ∪ S.image (fun s => p₃ - s)
    have hl2_inter : l₂ ∈ S.image (fun s => p₂ - s) ∩ S.image (fun s => p₃ - s) := by
      rw [Finset.mem_inter]
      exact ⟨Finset.mem_image.mpr ⟨s₁, hs₁, by simp [p₂, l₂]⟩,
        Finset.mem_image.mpr ⟨s₂, hs₂, by simp [p₃, l₂]⟩⟩
    have hbadLines_card : badLines.card ≤ 2 * S.card - 1 := by
      have h1 : badLines.card + (S.image (fun s => p₂ - s) ∩ S.image (fun s => p₃ - s)).card =
          (S.image (fun s => p₂ - s)).card + (S.image (fun s => p₃ - s)).card :=
        Finset.card_union_add_card_inter
          (S.image (fun s => p₂ - s)) (S.image (fun s => p₃ - s))
      have hc1 : (S.image (fun s => p₂ - s)).card = S.card :=
        Finset.card_image_of_injective S (fun a b hab => sub_right_injective hab)
      have hc2 : (S.image (fun s => p₃ - s)).card = S.card :=
        Finset.card_image_of_injective S (fun a b hab => sub_right_injective hab)
      have hpos : 1 ≤ (S.image (fun s => p₂ - s) ∩ S.image (fun s => p₃ - s)).card :=
        Finset.card_pos.mpr ⟨l₂, hl2_inter⟩
      omega
    obtain ⟨l₁, hl₁⟩ : ∃ l₁ : G, l₁ ∉ badLines := by
      by_contra hall
      push Not at hall
      have huniv : badLines = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      have := congrArg Finset.card huniv
      rw [Finset.card_univ] at this
      omega
    have hp2_not_l1 : ¬ instMem.mem l₁ p₂ := fun h =>
      hl₁ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p₂ - l₁, h, sub_sub_cancel p₂ l₁⟩))
    have hp3_not_l1 : ¬ instMem.mem l₁ p₃ := fun h =>
      hl₁ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p₃ - l₁, h, sub_sub_cancel p₃ l₁⟩))
    exact ⟨p₁, p₂, p₃, l₁, l₂, l₃, hp1_not_l2, hp1_not_l3, hp2_not_l1, hp2_l2, hp2_l3,
      hp3_not_l1, hp3_l2, hp3_not_l3⟩
  let hpp : @Configuration.ProjectivePlane G G instMem :=
    { toHasPoints := hhasPts
      mkLine := hhasLines.mkLine
      mkLine_ax := hhasLines.mkLine_ax
      exists_config := hexists_cfg }
  refine ⟨G, G, inferInstance, instMem, hpp, inferInstance, inferInstance, ?_, ?_, 0, 0, ?_, ?_, ?_⟩
  · simp only [sub_self, abs_zero]
    positivity
  · intro g p l
    show (g + p) - (g + l) ∈ S ↔ p - l ∈ S
    have : (g + p) - (g + l) = p - l := by abel
    rw [this]
  · intro g hg
    simpa using hg
  · intro g hg
    simpa using hg
  · intro g hg
    show (g + 0) - 0 ∈ S
    simpa using hg

/-! ### Part 3: Converse Proposition 2.1 (Collineation Actions Always Produce Sidon Sets) -/

private lemma isSidon_of_plane_action {G P L : Type} [AddCommGroup G]
    [Membership P L] [Configuration.ProjectivePlane P L]
    [AddAction G P] [AddAction G L]
    (hcoll : ∀ (g : G) (p : P) (l : L), g +ᵥ p ∈ g +ᵥ l ↔ p ∈ l)
    (p : P) (l : L)
    (hstabP : ∀ g : G, g +ᵥ p = p → g = 0)
    (hstabL : ∀ g : G, g +ᵥ l = l → g = 0)
    (S : Finset G) (hS : ∀ g ∈ S, g +ᵥ p ∈ l) :
    IsSidon S := by
  intro x hx y hy z hz w hw hsum
  by_cases hxz : x = z
  · subst hxz
    exact Or.inl ⟨rfl, add_left_cancel hsum⟩
  · by_cases hxw : x = w
    · subst hxw
      exact Or.inr ⟨rfl, by
        have := congrArg (· - x) hsum
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this⟩
    · exfalso
      have hp_ne : x +ᵥ p ≠ z +ᵥ p := by
        intro heq
        have h0 : (x - z) +ᵥ p = p := by
          have := congrArg ((-z) +ᵥ ·) heq
          simpa [vadd_vadd, sub_eq_add_neg, add_comm] using this
        exact hxz (sub_eq_zero.mp (hstabP (x - z) h0))
      have hdiff_eq : x - w = z - y := by
        have := congrArg (· - (w + y)) hsum
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
      have hx_in_l' : x +ᵥ p ∈ (x - w) +ᵥ l := by
        have : x +ᵥ p = (x - w) +ᵥ (w +ᵥ p) := by
          rw [vadd_vadd, sub_add_cancel]
        rw [this, hcoll]
        exact hS w hw
      have hz_in_l' : z +ᵥ p ∈ (x - w) +ᵥ l := by
        have : z +ᵥ p = (x - w) +ᵥ (y +ᵥ p) := by
          rw [hdiff_eq, vadd_vadd, sub_add_cancel]
        rw [this, hcoll]
        exact hS y hy
      rcases Configuration.Nondegenerate.eq_or_eq (hS x hx) (hS z hz) hx_in_l' hz_in_l' with
          hpeq | hleq
      · exact hp_ne hpeq
      · exact hxw (sub_eq_zero.mp (hstabL (x - w) hleq.symm))

/-! ### Part 4: Cyclic vs Non-Cyclic Split on Maximal Non-Planar Sidon Sets Containing `0` -/

/-- Cyclic-group regime (`IsAddCyclic G`): maximal non-planar-difference Sidon sets containing `0`
(encompassing the Singer, Bose-Chowla, and Ruzsa families). -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
    ∀ (G : Type) [AddCommGroup G] [Finite G], IsAddCyclic G → N ≤ Nat.card G →
      ∀ S : Finset G, IsSidon S → (0 : G) ∈ S →
        (∀ T : Finset G, S ⊂ T → ¬ IsSidon T) →
        S.card * (S.card - 1) + 1 < Nat.card G →
        (1 - δ) * Real.sqrt (Nat.card G : ℝ) ≤ (S.card : ℝ) → ArisesFromPlane ε S

/-- Non-cyclic abelian-group regime (`¬ IsAddCyclic G`): maximal non-planar-difference Sidon sets
containing `0` (encompassing the Bose, Hughes, Ganley, and `𝔽_p²` Conjecture 5.3 families). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
    ∀ (G : Type) [AddCommGroup G] [Finite G], ¬ IsAddCyclic G → N ≤ Nat.card G →
      ∀ S : Finset G, IsSidon S → (0 : G) ∈ S →
        (∀ T : Finset G, S ⊂ T → ¬ IsSidon T) →
        S.card * (S.card - 1) + 1 < Nat.card G →
        (1 - δ) * Real.sqrt (Nat.card G : ℝ) ≤ (S.card : ℝ) → ArisesFromPlane ε S

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2107_05744_c2.main := by
  intro h1 h2 ε hε
  obtain ⟨δ₁, N₁, hδ₁, hcyc⟩ := h1 ε hε
  obtain ⟨δ₂, N₂, hδ₂, hnoncyc⟩ := h2 ε hε
  let δ : ℝ := min (min δ₁ δ₂) (1 / 2)
  let N : ℕ := max (max N₁ N₂) 36
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by norm_num)
  have hδ_le1 : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_le2 : δ ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  refine ⟨δ, N, hδ_pos, ?_⟩
  intro G _ _ hNG S hS hdense
  classical
  have hN1 : N₁ ≤ Nat.card G := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNG
  have hN2 : N₂ ≤ Nat.card G := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNG
  have hN36 : 36 ≤ Nat.card G := le_trans (le_max_right _ _) hNG
  obtain ⟨S', hSS', hS'_sidon, hS'_max⟩ := exists_maximal_sidon S hS
  have hcard_S'_ge : (S.card : ℝ) ≤ (S'.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hSS'
  have hsqrt6 : (6 : ℝ) ≤ Real.sqrt (Nat.card G : ℝ) := by
    have h36 : (36 : ℝ) ≤ (Nat.card G : ℝ) := by exact_mod_cast hN36
    calc (6 : ℝ) = Real.sqrt 36 := by norm_num
      _ ≤ Real.sqrt (Nat.card G : ℝ) := Real.sqrt_le_sqrt h36
  have hcard_S'_3 : 3 ≤ S'.card := by
    have h1 : (3 : ℝ) ≤ (S'.card : ℝ) := by nlinarith
    exact_mod_cast h1
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < S'.card)
  let T : Finset G := S'.image (· + (-x₀))
  have hT_sidon : IsSidon T := (isSidon_translate S' (-x₀)).mpr hS'_sidon
  have h0_mem : (0 : G) ∈ T :=
    Finset.mem_image.mpr ⟨x₀, hx₀, add_neg_cancel x₀⟩
  have hT_card : T.card = S'.card :=
    Finset.card_image_of_injective S' (add_left_injective (-x₀))
  have hT_max : ∀ U : Finset G, T ⊂ U → ¬ IsSidon U := by
    intro U hTU hU
    obtain ⟨g, hgU, hgT⟩ := Finset.exists_of_ssubset hTU
    have hg' : g + x₀ ∉ S' := by
      intro hmem
      exact hgT (Finset.mem_image.mpr ⟨g + x₀, hmem, by abel⟩)
    have hsub : insert g T ⊆ U := Finset.insert_subset hgU hTU.subset
    have hins : IsSidon (insert g T) := isSidon_subset hsub hU
    have himg : (insert (g + x₀) S').image (· + (-x₀)) = insert g T := by
      ext y
      simp only [Finset.mem_image, Finset.mem_insert, T]
      constructor
      · rintro ⟨a, rfl | ha, rfl⟩
        · exact Or.inl (by abel)
        · exact Or.inr ⟨a, ha, rfl⟩
      · rintro (hy | ⟨a, ha, rfl⟩)
        · rw [hy]
          exact ⟨g + x₀, Or.inl rfl, by abel⟩
        · exact ⟨a, Or.inr ha, rfl⟩
    have hins' : IsSidon (insert (g + x₀) S') :=
      (isSidon_translate (insert (g + x₀) S') (-x₀)).mp (by rwa [himg])
    exact hS'_max (g + x₀) hg' hins'
  have hT_dense : (1 - δ) * Real.sqrt (Nat.card G : ℝ) ≤ (T.card : ℝ) := by
    rw [hT_card]
    linarith
  have hT_plane : ArisesFromPlane ε T := by
    have hbound := sidon_card_bound T hT_sidon
    rcases lt_or_eq_of_le hbound with hlt | heq
    · by_cases hc : IsAddCyclic G
      · have hd1 : (1 - δ₁) * Real.sqrt (Nat.card G : ℝ) ≤ (T.card : ℝ) := by
          have : 0 ≤ Real.sqrt (Nat.card G : ℝ) := Real.sqrt_nonneg _
          nlinarith
        exact hcyc G hc hN1 T hT_sidon h0_mem hT_max hlt hd1
      · have hd2 : (1 - δ₂) * Real.sqrt (Nat.card G : ℝ) ≤ (T.card : ℝ) := by
          have : 0 ≤ Real.sqrt (Nat.card G : ℝ) := Real.sqrt_nonneg _
          nlinarith
        exact hnoncyc G hc hN2 T hT_sidon h0_mem hT_max hlt hd2
    · exact arisesFromPlane_of_planarDifferenceSet hε T hT_sidon (by omega) heq
  exact arisesFromPlane_subset hSS' (arisesFromPlane_translate (-x₀) hT_plane)

private theorem main_implies : type_of% @OMA.S_arxiv_2107_05744_c2.main → H1 ∧ H2 := by
  intro hm
  constructor
  · intro ε hε
    obtain ⟨δ, N, hδ, hG⟩ := hm ε hε
    exact ⟨δ, N, hδ, fun G _ _ _ hN S hS _ _ _ hdense => hG G hN S hS hdense⟩
  · intro ε hε
    obtain ⟨δ, N, hδ, hG⟩ := hm ε hε
    exact ⟨δ, N, hδ, fun G _ _ _ hN S hS _ _ _ hdense => hG G hN S hS hdense⟩

end OMA.R_arxiv_2107_05744_c2_R1
