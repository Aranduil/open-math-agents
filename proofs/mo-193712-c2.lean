import OMAStatements.S_mo_193712_c2

namespace OMA.P_mo_193712_c2

open scoped BigOperators Classical

/-! ### Part 1: General lower bound `|G · ω| ≤ |H|` -/

private lemma lower_bound {G Ω : Type} [Group G] [Fintype G] [Fintype Ω] [MulAction G Ω]
    (τ : MulAction.orbitRel.Quotient G Ω → Ω) (H : Finset G)
    (hcov : OMA.S_mo_193712_c2.Covers τ H) (ω : Ω) :
    Nat.card (MulAction.orbit G ω) ≤ H.card := by
  let q : MulAction.orbitRel.Quotient G Ω := ⟦ω⟧
  have hsub : (Finset.univ.filter fun x : Ω => x ∈ MulAction.orbit G ω) ⊆
      H.image (fun h : G => h • τ q) := by
    intro x hx
    have hx_orb : x ∈ MulAction.orbit G ω := (Finset.mem_filter.mp hx).2
    rcases hcov.2 x with ⟨h, hhH, q', hq'⟩
    have hq'_eq : q' = q := by
      have h1 : (⟦τ q'⟧ : MulAction.orbitRel.Quotient G Ω) = q' := hcov.1 q'
      have h2 : (⟦h • τ q'⟧ : MulAction.orbitRel.Quotient G Ω) = ⟦τ q'⟧ :=
        Quotient.sound ⟨h, rfl⟩
      have h3 : (⟦x⟧ : MulAction.orbitRel.Quotient G Ω) = ⟦ω⟧ := by
        rcases hx_orb with ⟨g, rfl⟩
        exact Quotient.sound ⟨g, rfl⟩
      rw [← h1, ← h2, hq', h3]
    subst hq'_eq
    exact Finset.mem_image.mpr ⟨h, hhH, hq'⟩
  have hcard_orb : Nat.card (MulAction.orbit G ω) =
      (Finset.univ.filter fun x : Ω => x ∈ MulAction.orbit G ω).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard_orb]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-! ### Part 2: General greedy logarithmic upper bound `N(G) ≤ m * (⌊log |Ω|⌋₊ + 1)` -/

private lemma greedy_step {G Ω : Type} [Group G] [Fintype G] [Fintype Ω] [MulAction G Ω]
    (m : ℕ) (hm_orb : ∀ ω : Ω, Nat.card (MulAction.orbit G ω) ≤ m)
    (τ : MulAction.orbitRel.Quotient G Ω → Ω) (hτ : ∀ q, ⟦τ q⟧ = q)
    (U : Finset Ω) :
    ∃ g : G, m * (U.filter fun ω => ¬ ∃ q, g • τ q = ω).card ≤ (m - 1) * U.card := by
  by_cases hm0 : m = 0
  · subst hm0; exact ⟨1, by simp⟩
  have hsum_ge : U.card * Fintype.card G ≤
      m * ∑ g : G, (U.filter fun ω => ∃ q, g • τ q = ω).card := by
    have hswap : (∑ g : G, (U.filter fun ω => ∃ q, g • τ q = ω).card) =
        ∑ ω ∈ U, (Finset.univ.filter fun g : G => ∃ q, g • τ q = ω).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ ω ∈ U, Fintype.card G ≤
        m * (Finset.univ.filter fun g : G => ∃ q, g • τ q = ω).card := by
      intro ω _
      let q : MulAction.orbitRel.Quotient G Ω := ⟦ω⟧
      have hsame : (⟦τ q⟧ : MulAction.orbitRel.Quotient G Ω) = ⟦ω⟧ := hτ q
      have hex0 : ∃ g₀ : G, g₀ • τ q = ω := by
        have hrel := Quotient.exact hsame
        rcases hrel with ⟨g₀, hg₀⟩
        exact ⟨g₀⁻¹, by rw [← hg₀, inv_smul_smul]⟩
      rcases hex0 with ⟨g₀, hg₀⟩
      have hcard_stab : (Finset.univ.filter fun g : G => ∃ q', g • τ q' = ω).card =
          Nat.card (MulAction.stabilizer G (τ q)) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        refine Finset.card_bij (fun g _ => g₀⁻¹ * g) ?_ ?_ ?_
        · intro g hg
          rcases (Finset.mem_filter.mp hg).2 with ⟨q', hq'⟩
          have hq'_eq : q' = q := by
            have h1 : (⟦τ q'⟧ : MulAction.orbitRel.Quotient G Ω) = q' := hτ q'
            have h2 : (⟦g • τ q'⟧ : MulAction.orbitRel.Quotient G Ω) = ⟦τ q'⟧ :=
              Quotient.sound ⟨g, rfl⟩
            rw [← h1, ← h2, hq']
          subst hq'_eq
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [MulAction.mem_stabilizer_iff, mul_smul, hq', ← hg₀, inv_smul_smul]
        · intro a _ b _ h; exact mul_left_cancel h
        · intro s hs
          have hs' : s • τ q = τ q := MulAction.mem_stabilizer_iff.mp (Finset.mem_filter.mp hs).2
          refine ⟨g₀ * s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨q, ?_⟩⟩, by simp⟩
          rw [mul_smul, hs', hg₀]
      rw [hcard_stab]
      have horb_stab := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G (τ q)
      rw [← horb_stab, ← Nat.card_eq_fintype_card (α := MulAction.orbit G (τ q)),
          ← Nat.card_eq_fintype_card (α := MulAction.stabilizer G (τ q))]
      exact Nat.mul_le_mul_right _ (hm_orb (τ q))
    calc U.card * Fintype.card G
        = ∑ _ω ∈ U, Fintype.card G := by simp
      _ ≤ ∑ ω ∈ U, m * (Finset.univ.filter fun g : G => ∃ q, g • τ q = ω).card :=
          Finset.sum_le_sum hterm
  -- By averaging, there exists g : G with U.card ≤ m * (U.filter (∃ q, g • τ q = ω)).card
  have hex_g : ∃ g : G, U.card ≤ m * (U.filter fun ω => ∃ q, g • τ q = ω).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ g : G, m * (U.filter fun ω => ∃ q, g • τ q = ω).card < ∑ _g : G, U.card := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun g _ => hall g
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hlt
    linarith
  rcases hex_g with ⟨g, hg⟩
  refine ⟨g, ?_⟩
  have hpart : (U.filter fun ω => ∃ q, g • τ q = ω).card +
      (U.filter fun ω => ¬ ∃ q, g • τ q = ω).card = U.card := by
    have := Finset.sum_filter_add_sum_filter_not U (fun ω => ∃ q, g • τ q = ω) (fun _ => 1)
    simpa using this
  have hm1 : m = (m - 1) + 1 := by omega
  nlinarith

private lemma upper_bound {G Ω : Type} [Group G] [Fintype G] [Fintype Ω] [Nonempty Ω]
    [MulAction G Ω] (m : ℕ) (hm : 1 ≤ m) (hm_orb : ∀ ω : Ω, Nat.card (MulAction.orbit G ω) ≤ m)
    (τ : MulAction.orbitRel.Quotient G Ω → Ω) (hτ : ∀ q, ⟦τ q⟧ = q) :
    ∃ H : Finset G, OMA.S_mo_193712_c2.Covers τ H ∧
      H.card ≤ m * (Nat.floor (Real.log (Fintype.card Ω : ℝ)) + 1) := by
  -- Induction on t: there is H with H.card ≤ t and m^t * |uncovered(H)| ≤ (m - 1)^t * |Ω|
  have hind : ∀ t : ℕ, ∃ H : Finset G, H.card ≤ t ∧
      m ^ t * (Finset.univ.filter fun ω : Ω => ¬ ∃ h ∈ H, ∃ q, h • τ q = ω).card ≤
        (m - 1) ^ t * Fintype.card Ω := by
    intro t
    induction t with
    | zero =>
      refine ⟨∅, by simp, ?_⟩
      simp
    | succ t ih =>
      rcases ih with ⟨H, hH_card, hH_unc⟩
      let U := Finset.univ.filter fun ω : Ω => ¬ ∃ h ∈ H, ∃ q, h • τ q = ω
      obtain ⟨g, hg⟩ := greedy_step m hm_orb τ hτ U
      refine ⟨insert g H, ?_, ?_⟩
      · exact (Finset.card_insert_le g H).trans (Nat.add_le_add_right hH_card 1)
      · have hsub : (Finset.univ.filter fun ω : Ω => ¬ ∃ h ∈ insert g H, ∃ q, h • τ q = ω) ⊆
            (U.filter fun ω => ¬ ∃ q, g • τ q = ω) := by
          intro ω hω
          have hnot := (Finset.mem_filter.mp hω).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rintro ⟨h, hhH, q, hq⟩; exact hnot ⟨h, Finset.mem_insert_of_mem hhH, q, hq⟩
          · rintro ⟨q, hq⟩; exact hnot ⟨g, Finset.mem_insert_self g H, q, hq⟩
        have hle1 : (Finset.univ.filter fun ω : Ω => ¬ ∃ h ∈ insert g H, ∃ q, h • τ q = ω).card ≤
            (U.filter fun ω => ¬ ∃ q, g • τ q = ω).card := Finset.card_le_card hsub
        calc m ^ (t + 1) * (Finset.univ.filter fun ω : Ω => ¬ ∃ h ∈ insert g H, ∃ q, h • τ q = ω).card
            = m ^ t * (m * (Finset.univ.filter fun ω : Ω => ¬ ∃ h ∈ insert g H, ∃ q, h • τ q = ω).card) := by
                rw [pow_succ]; ring
          _ ≤ m ^ t * (m * (U.filter fun ω => ¬ ∃ q, g • τ q = ω).card) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle1)
          _ ≤ m ^ t * ((m - 1) * U.card) := Nat.mul_le_mul_left _ hg
          _ = (m - 1) * (m ^ t * U.card) := by ring
          _ ≤ (m - 1) * ((m - 1) ^ t * Fintype.card Ω) := Nat.mul_le_mul_left _ hH_unc
          _ = (m - 1) ^ (t + 1) * Fintype.card Ω := by rw [pow_succ]; ring
  set t := m * (Nat.floor (Real.log (Fintype.card Ω : ℝ)) + 1)
  obtain ⟨H, hH_card, hH_unc⟩ := hind t
  have hlt : (m - 1) ^ t * Fintype.card Ω < m ^ t := by
    have hΩ_pos : 0 < Fintype.card Ω := Fintype.card_pos
    have ht_pos : 0 < t := Nat.mul_pos (by omega) (Nat.succ_pos _)
    by_cases hm1 : m = 1
    · subst hm1
      simp [zero_pow (ne_of_gt ht_pos)]
    · have hm2 : 2 ≤ m := by omega
      have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hΩ_posR : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr hΩ_pos
      have hsub_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
      have hratio_nn : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_posR)
      have hratio_le : ((m - 1 : ℕ) : ℝ) / (m : ℝ) ≤ Real.exp (-(1 : ℝ) / (m : ℝ)) := by
        have h1 : ((m - 1 : ℕ) : ℝ) / (m : ℝ) = -(1 : ℝ) / (m : ℝ) + 1 := by
          rw [hsub_cast]; field_simp [ne_of_gt hm_posR]; ring
        rw [h1]
        exact Real.add_one_le_exp (-(1 : ℝ) / (m : ℝ))
      have hpow_le : (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ t ≤ Real.exp (-(t : ℝ) / (m : ℝ)) := by
        calc (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ t
            ≤ (Real.exp (-(1 : ℝ) / (m : ℝ))) ^ t := pow_le_pow_left₀ hratio_nn hratio_le t
          _ = Real.exp ((t : ℝ) * (-(1 : ℝ) / (m : ℝ))) := (Real.exp_nat_mul _ t).symm
          _ = Real.exp (-(t : ℝ) / (m : ℝ)) := by congr 1; ring
      have hlog_lt : Real.log (Fintype.card Ω : ℝ) < (t : ℝ) / (m : ℝ) := by
        have ht_div : (t : ℝ) / (m : ℝ) = (Nat.floor (Real.log (Fintype.card Ω : ℝ)) : ℝ) + 1 := by
          dsimp only [t]
          push_cast
          field_simp [ne_of_gt hm_posR]
        rw [ht_div]
        exact Nat.lt_floor_add_one _
      have hexp_lt : Real.exp (-(t : ℝ) / (m : ℝ)) < (Fintype.card Ω : ℝ)⁻¹ := by
        rw [← Real.exp_log hΩ_posR, ← Real.exp_neg]
        apply Real.exp_lt_exp.mpr
        rw [neg_div]
        linarith
      have hprod_lt : (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ t * (Fintype.card Ω : ℝ) < 1 := by
        calc (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ t * (Fintype.card Ω : ℝ)
            ≤ Real.exp (-(t : ℝ) / (m : ℝ)) * (Fintype.card Ω : ℝ) :=
              mul_le_mul_of_nonneg_right hpow_le (le_of_lt hΩ_posR)
          _ < (Fintype.card Ω : ℝ)⁻¹ * (Fintype.card Ω : ℝ) :=
              mul_lt_mul_of_pos_right hexp_lt hΩ_posR
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hΩ_posR)
      have hmt_pos : (0 : ℝ) < (m : ℝ) ^ t := pow_pos hm_posR t
      have hltR : ((m - 1 : ℕ) : ℝ) ^ t * (Fintype.card Ω : ℝ) < (m : ℝ) ^ t := by
        have h1 := mul_lt_mul_of_pos_right hprod_lt hmt_pos
        rw [one_mul, div_pow] at h1
        have h2 : ((m - 1 : ℕ) : ℝ) ^ t / (m : ℝ) ^ t * (Fintype.card Ω : ℝ) * (m : ℝ) ^ t =
            ((m - 1 : ℕ) : ℝ) ^ t * (Fintype.card Ω : ℝ) := by
          field_simp [ne_of_gt hmt_pos]
        linarith
      exact_mod_cast hltR
  have hunc0 : (Finset.univ.filter fun ω : Ω => ¬ ∃ h ∈ H, ∃ q, h • τ q = ω).card = 0 := by
    by_contra hne0
    have hge1 : 1 ≤ (Finset.univ.filter fun ω : Ω => ¬ ∃ h ∈ H, ∃ q, h • τ q = ω).card :=
      Nat.pos_of_ne_zero hne0
    have : m ^ t ≤ m ^ t * (Finset.univ.filter fun ω : Ω => ¬ ∃ h ∈ H, ∃ q, h • τ q = ω).card :=
      Nat.le_mul_of_pos_right _ hge1
    omega
  refine ⟨H, ⟨hτ, ?_⟩, hH_card⟩
  intro ω
  by_contra hnot
  have hmem : ω ∈ Finset.univ.filter fun ω : Ω => ¬ ∃ h ∈ H, ∃ q, h • τ q = ω :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
  rw [Finset.card_eq_zero.mp hunc0] at hmem
  exact Finset.notMem_empty _ hmem

/-! ### Part 3: Alex Ravsky's nontrivial family `G = (Fin ℓ → ZMod 2)` with `N(G) = 2^ℓ - 1` -/

private lemma add_self_zmod2 {ℓ : ℕ} (x : Fin ℓ → ZMod 2) : x + x = 0 := by
  ext i; simp only [Pi.add_apply, Pi.zero_apply]
  exact (by decide : ∀ a : ZMod 2, a + a = 0) (x i)

private lemma ravsky_family (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    (∀ ω : OMA.S_mo_193712_c2.RavskyOmega ℓ,
      Nat.card (MulAction.orbit (Multiplicative (Fin ℓ → ZMod 2)) ω) = 2 ^ (ℓ - 1)) ∧
    IsLeast
      {k : ℕ | ∃ (τ : MulAction.orbitRel.Quotient (Multiplicative (Fin ℓ → ZMod 2))
          (OMA.S_mo_193712_c2.RavskyOmega ℓ) → OMA.S_mo_193712_c2.RavskyOmega ℓ)
        (H : Finset (Multiplicative (Fin ℓ → ZMod 2))),
        OMA.S_mo_193712_c2.Covers τ H ∧ H.card = k}
      (2 ^ ℓ - 1) := by
  let G := Multiplicative (Fin ℓ → ZMod 2)
  have hG_card : Fintype.card G = 2 ^ ℓ := by
    simp [G, Fintype.card_pi]
  constructor
  · -- Orbit size = 2^(ℓ - 1)
    rintro ⟨⟨g, hg⟩, q⟩
    refine Quotient.inductionOn q fun y => ?_
    have hstab : (Finset.univ.filter fun a : G => a ∈ MulAction.stabilizer G (⟨⟨g, hg⟩, ⟦y⟧⟩ : OMA.S_mo_193712_c2.RavskyOmega ℓ)) =
        {Multiplicative.ofAdd (0 : Fin ℓ → ZMod 2), Multiplicative.ofAdd g} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, MulAction.mem_stabilizer_iff,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ha
        have hq : (⟦Multiplicative.toAdd a + y⟧ : Quotient (OMA.S_mo_193712_c2.cosetSetoid g)) = ⟦y⟧ :=
          eq_of_heq (Sigma.mk.inj ha).2
        rcases Quotient.exact hq with h1 | h2
        · left
          have h0 : Multiplicative.toAdd a = 0 := by
            have := congrArg (· + y) h1
            simp only [add_assoc, add_self_zmod2, add_zero] at this
            exact this
          exact Multiplicative.toAdd.injective (by simpa using h0)
        · right
          have hg_eq : Multiplicative.toAdd a = g := by
            have := congrArg (· + y) h2
            have hyy : y + (g + y) = g := by rw [add_comm g y, ← add_assoc, add_self_zmod2, zero_add]
            simp only [add_assoc, add_self_zmod2, add_zero] at this
            rw [this, hyy]
          exact Multiplicative.toAdd.injective (by simpa using hg_eq)
      · rintro (rfl | ha)
        · exact one_smul G _
        · rw [ha]
          refine Sigma.ext rfl (heq_of_eq ?_)
          exact Quotient.sound (Or.inr (by simp [add_comm]))
    have hstab_card : Nat.card (MulAction.stabilizer G (⟨⟨g, hg⟩, ⟦y⟧⟩ : OMA.S_mo_193712_c2.RavskyOmega ℓ)) = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hstab, Finset.card_pair]
      intro h
      exact hg (Multiplicative.ofAdd.injective h).symm
    have horb_stab := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G
      (⟨⟨g, hg⟩, ⟦y⟧⟩ : OMA.S_mo_193712_c2.RavskyOmega ℓ)
    rw [← Nat.card_eq_fintype_card (α := MulAction.orbit G _),
        ← Nat.card_eq_fintype_card (α := MulAction.stabilizer G _),
        hstab_card, hG_card] at horb_stab
    have hpow : 2 ^ ℓ = 2 ^ (ℓ - 1) * 2 := by
      have : ℓ = (ℓ - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    rw [hpow] at horb_stab
    exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2) horb_stab
  · -- IsLeast ... (2 ^ ℓ - 1)
    constructor
    · -- Achievable with H = univ.erase 1 and any transversal τ
      let τ : MulAction.orbitRel.Quotient G (OMA.S_mo_193712_c2.RavskyOmega ℓ) →
          OMA.S_mo_193712_c2.RavskyOmega ℓ := fun q => Quotient.out q
      let H : Finset G := Finset.univ.erase 1
      have hH_card : H.card = 2 ^ ℓ - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, hG_card]
      refine ⟨τ, H, ⟨fun q => Quotient.out_eq q, ?_⟩, hH_card⟩
      intro ω
      let q : MulAction.orbitRel.Quotient G (OMA.S_mo_193712_c2.RavskyOmega ℓ) := ⟦ω⟧
      have hsame : (⟦τ q⟧ : MulAction.orbitRel.Quotient G (OMA.S_mo_193712_c2.RavskyOmega ℓ)) = ⟦ω⟧ :=
        Quotient.out_eq q
      rcases Quotient.exact hsame with ⟨a, ha⟩
      -- a • ω = τ q, so a⁻¹ • τ q = ω
      have ha' : a⁻¹ • τ q = ω := by rw [← ha, inv_smul_smul]
      by_cases h1 : a⁻¹ = 1
      · -- Then τ q = ω; act instead by g = ω.1.1 ≠ 0, which fixes ω!
        rcases ω with ⟨⟨g, hg⟩, r⟩
        refine ⟨Multiplicative.ofAdd g, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, q, ?_⟩
        · intro heq; exact hg (Multiplicative.ofAdd.injective heq)
        · rw [h1, one_smul] at ha'
          rw [ha']
          refine Sigma.ext rfl (heq_of_eq ?_)
          refine Quotient.inductionOn r fun y => ?_
          exact Quotient.sound (Or.inr (by simp [add_comm]))
      · exact ⟨a⁻¹, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩, q, ha'⟩
    · -- Lower bound: every covering H has card ≥ 2^ℓ - 1
      rintro k ⟨τ, H, hcov, rfl⟩
      by_contra hlt
      push Not at hlt
      have hsdiff_card : 2 ≤ (Finset.univ \ H).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hG_card]
        omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le Nat.one_lt_two hsdiff_card)
      have hx_notH : x ∉ H := (Finset.mem_sdiff.mp hx).2
      have hy_notH : y ∉ H := (Finset.mem_sdiff.mp hy).2
      let g : Fin ℓ → ZMod 2 := Multiplicative.toAdd y + Multiplicative.toAdd x
      have hg_ne0 : g ≠ 0 := by
        intro h0
        have heq : Multiplicative.toAdd y = Multiplicative.toAdd x := by
          have := congrArg (· + Multiplicative.toAdd x) h0
          simp only [g, add_assoc, add_self_zmod2, add_zero, zero_add] at this
          exact this
        exact hxy (Multiplicative.toAdd.injective heq).symm
      -- Look at component g
      let ω₀ : OMA.S_mo_193712_c2.RavskyOmega ℓ := ⟨⟨g, hg_ne0⟩, ⟦0⟧⟩
      let q₀ : MulAction.orbitRel.Quotient G (OMA.S_mo_193712_c2.RavskyOmega ℓ) := ⟦ω₀⟧
      -- τ q₀ lies in component g
      have hsame0 : (⟦τ q₀⟧ : MulAction.orbitRel.Quotient G (OMA.S_mo_193712_c2.RavskyOmega ℓ)) = ⟦ω₀⟧ :=
        hcov.1 q₀
      rcases Quotient.exact hsame0 with ⟨a₀, ha₀⟩
      have hτ_fst : (τ q₀).1 = ⟨g, hg_ne0⟩ := by
        have := congrArg Sigma.fst ha₀
        exact this.symm
      -- Write τ q₀ = ⟨⟨g, hg_ne0⟩, ⟦c⟧⟩
      obtain ⟨c, hc⟩ : ∃ c : Fin ℓ → ZMod 2, τ q₀ = ⟨⟨g, hg_ne0⟩, ⟦c⟧⟩ := by
        rcases hτ_eq : τ q₀ with ⟨g', r⟩
        have hg' : g' = ⟨g, hg_ne0⟩ := by rw [← hτ_fst, hτ_eq]
        subst hg'
        refine Quotient.inductionOn r fun c => ⟨c, rfl⟩
      -- Target element x • τ q₀ = ⟨⟨g, hg_ne0⟩, ⟦toAdd x + c⟧⟩ must be covered by some h ∈ H
      let target : OMA.S_mo_193712_c2.RavskyOmega ℓ := x • τ q₀
      rcases hcov.2 target with ⟨h, hhH, q', hq'⟩
      have hq'_eq : q' = q₀ := by
        have h1 : (⟦τ q'⟧ : MulAction.orbitRel.Quotient G (OMA.S_mo_193712_c2.RavskyOmega ℓ)) = q' := hcov.1 q'
        have h2 : (⟦h • τ q'⟧ : MulAction.orbitRel.Quotient G (OMA.S_mo_193712_c2.RavskyOmega ℓ)) = ⟦τ q'⟧ :=
          Quotient.sound ⟨h, rfl⟩
        have h3 : (⟦target⟧ : MulAction.orbitRel.Quotient G (OMA.S_mo_193712_c2.RavskyOmega ℓ)) = ⟦τ q₀⟧ :=
          Quotient.sound ⟨x, rfl⟩
        rw [← h1, ← h2, hq', h3, hcov.1 q₀]
      subst hq'_eq
      dsimp only [target] at hq'
      rw [hc] at hq'
      have hq_eq : (⟦Multiplicative.toAdd h + c⟧ : Quotient (OMA.S_mo_193712_c2.cosetSetoid g)) =
          ⟦Multiplicative.toAdd x + c⟧ :=
        eq_of_heq (Sigma.mk.inj hq').2
      rcases Quotient.exact hq_eq with h1 | h2
      · have hhx : Multiplicative.toAdd h = Multiplicative.toAdd x := by
          have := congrArg (· + c) h1
          simp only [add_assoc, add_self_zmod2, add_zero] at this
          exact this
        exact hx_notH (Multiplicative.toAdd.injective hhx ▸ hhH)
      · have hhy : Multiplicative.toAdd h = Multiplicative.toAdd y := by
          have := congrArg (· + c) h2
          have hxc : Multiplicative.toAdd x + (c + (g + c)) = Multiplicative.toAdd y := by
            calc Multiplicative.toAdd x + (c + (g + c))
                = Multiplicative.toAdd x + (Multiplicative.toAdd y + Multiplicative.toAdd x) + (c + c) := by
                    dsimp only [g]; abel
              _ = Multiplicative.toAdd y + (Multiplicative.toAdd x + Multiplicative.toAdd x) + 0 := by
                    rw [add_self_zmod2]; abel
              _ = Multiplicative.toAdd y := by rw [add_self_zmod2, add_zero, add_zero]
          simp only [add_assoc, add_self_zmod2, add_zero] at this
          rw [this, hxc]
        exact hy_notH (Multiplicative.toAdd.injective hhy ▸ hhH)

private theorem main_proof : type_of% @OMA.S_mo_193712_c2.main :=
  ⟨fun τ H hcov ω => lower_bound τ H hcov ω,
   fun m hm hm_orb τ hτ => upper_bound m hm hm_orb τ hτ,
   fun ℓ hℓ => ravsky_family ℓ hℓ⟩

end OMA.P_mo_193712_c2

theorem OMA.solution : type_of% @OMA.S_mo_193712_c2.main :=
  @OMA.P_mo_193712_c2.main_proof
