import OMAStatements.S_mo_161038_c2

namespace OMA.P_mo_161038_c2

open OMA.S_mo_161038_c2

/-! ### Section 1: Parts 1, 2, 3 (Involution, Mod-2 Boundary, Two-Torsion) -/

private lemma nonempty_of_face {V : Type} {K : AbstractSimplicialComplex V} (σ : K.faces) :
    σ.1.Nonempty :=
  (K.isRelLowerSet_faces σ.2).1

private lemma mem_faces_of_subset {V : Type} {K : AbstractSimplicialComplex V}
    {σ : K.faces} {τ : Finset V} (hsub : τ ⊆ σ.1) (hne : τ.Nonempty) :
    τ ∈ K.faces :=
  (K.isRelLowerSet_faces σ.2).2 hsub hne

private lemma neg_one_pow_card_sub_one {V : Type} {s : Finset V} (hs : s.Nonempty) :
    (-1 : ℤ) ^ (s.card - 1) = -((-1 : ℤ) ^ s.card) := by
  have hpos : 1 ≤ s.card := Finset.card_pos.mpr hs
  cases hc : s.card with
  | zero => omega
  | succ k => simp [pow_succ]

private lemma alternating_powerset_sum {V : Type} [DecidableEq V] (s : Finset V) :
    ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h1 : ∑ t ∈ s.powerset, (-1 : ℤ) ^ (insert a t).card =
            - ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun t ht => ?_
          have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
          rw [Finset.card_insert_of_notMem hat, pow_succ]
          ring
        rw [h1]
        simp [Finset.insert_ne_empty]
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 : a ∉ t₁ := fun h => ha (Finset.mem_powerset.mp ht₁ h)
        have h2 : a ∉ t₂ := fun h => ha (Finset.mem_powerset.mp ht₂ h)
        have := congrArg (fun u => u.erase a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      rcases Finset.mem_image.mp hu₂ with ⟨t, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hu₁ (Finset.mem_insert_self a t))

private lemma alternating_interval_sum {V : Type} [DecidableEq V] {ρ σ : Finset V} (h : ρ ⊆ σ) :
    ∑ τ ∈ σ.powerset.filter (ρ ⊆ ·), (-1 : ℤ) ^ τ.card =
      if ρ = σ then (-1 : ℤ) ^ σ.card else 0 := by
  have hbij : ∑ τ ∈ σ.powerset.filter (ρ ⊆ ·), (-1 : ℤ) ^ τ.card =
      ∑ t ∈ (σ \ ρ).powerset, (-1 : ℤ) ^ (ρ ∪ t).card := by
    refine (Finset.sum_nbij (fun t => ρ ∪ t) ?_ ?_ ?_ ?_).symm
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_powerset]
      have ht' : t ⊆ σ \ ρ := Finset.mem_powerset.mp ht
      exact ⟨Finset.union_subset h (ht'.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      dsimp only at heq
      have hd₁ : Disjoint ρ t₁ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp ht₁)
      have hd₂ : Disjoint ρ t₂ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp ht₂)
      ext x
      constructor
      · intro hx
        have hmem : x ∈ ρ ∪ t₂ := by rw [← heq]; exact Finset.mem_union_right ρ hx
        rcases Finset.mem_union.mp hmem with hρ | ht₂'
        · exact (Finset.disjoint_left.mp hd₁ hρ hx).elim
        · exact ht₂'
      · intro hx
        have hmem : x ∈ ρ ∪ t₁ := by rw [heq]; exact Finset.mem_union_right ρ hx
        rcases Finset.mem_union.mp hmem with hρ | ht₁'
        · exact (Finset.disjoint_left.mp hd₂ hρ hx).elim
        · exact ht₁'
    · intro τ hτ
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hτ
      refine ⟨τ \ ρ, ?_, Finset.union_sdiff_of_subset hτ.2⟩
      rw [Finset.mem_coe, Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff hτ.1 (Finset.Subset.refl ρ)
    · intro _ _; rfl
  rw [hbij]
  have hfac : ∑ t ∈ (σ \ ρ).powerset, (-1 : ℤ) ^ (ρ ∪ t).card =
      (-1 : ℤ) ^ ρ.card * ∑ t ∈ (σ \ ρ).powerset, (-1 : ℤ) ^ t.card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hd : Disjoint ρ t := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp ht)
    rw [Finset.card_union_of_disjoint hd, pow_add]
  rw [hfac, alternating_powerset_sum]
  by_cases hEq : ρ = σ
  · subst hEq; simp
  · have hne : σ \ ρ ≠ ∅ := by
      intro hemp
      exact hEq (Finset.Subset.antisymm h (Finset.sdiff_eq_empty_iff_subset.mp hemp))
    simp [hEq, hne]

private lemma I_single {V : Type} (K : AbstractSimplicialComplex V) (σ : K.faces) :
    open Classical in
    I K (Finsupp.single σ 1) =
      ∑ τ ∈ σ.1.powerset.subtype (· ∈ K.faces), Finsupp.single τ ((-1 : ℤ) ^ (τ.1.card - 1)) := by
  classical
  simp [I]

private lemma I_comp_I {V : Type} (K : AbstractSimplicialComplex V) (x : K.faces →₀ ℤ) :
    I K (I K x) = x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ c =>
    have hc : Finsupp.single σ c = c • Finsupp.single σ (1 : ℤ) := by simp
    rw [hc, map_smul, map_smul]
    congr 1
    rw [I_single, map_sum]
    have hstep : ∀ τ ∈ σ.1.powerset.subtype (· ∈ K.faces),
        I K (Finsupp.single τ ((-1 : ℤ) ^ (τ.1.card - 1))) =
          ∑ ρ ∈ τ.1.powerset.subtype (· ∈ K.faces),
            Finsupp.single ρ ((-1 : ℤ) ^ (τ.1.card - 1) * (-1 : ℤ) ^ (ρ.1.card - 1)) := by
      intro τ _
      have h1 : Finsupp.single τ ((-1 : ℤ) ^ (τ.1.card - 1)) =
          ((-1 : ℤ) ^ (τ.1.card - 1)) • Finsupp.single τ (1 : ℤ) := by simp
      rw [h1, map_smul, I_single, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finsupp.smul_single, smul_eq_mul]
    rw [Finset.sum_congr rfl hstep]
    ext ρ
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
    by_cases hsub : ρ.1 ⊆ σ.1
    · have hinner : ∀ τ ∈ σ.1.powerset.subtype (· ∈ K.faces),
          (∑ η ∈ τ.1.powerset.subtype (· ∈ K.faces),
            if η = ρ then (-1 : ℤ) ^ (τ.1.card - 1) * (-1 : ℤ) ^ (η.1.card - 1) else 0) =
            if ρ.1 ⊆ τ.1 then (-1 : ℤ) ^ (τ.1.card - 1) * (-1 : ℤ) ^ (ρ.1.card - 1) else 0 := by
        intro τ _
        by_cases hρτ : ρ.1 ⊆ τ.1
        · have hmem : ρ ∈ τ.1.powerset.subtype (· ∈ K.faces) := by
            simp [Finset.mem_subtype, Finset.mem_powerset, hρτ]
          rw [Finset.sum_eq_single ρ]
          · simp [hρτ]
          · intro η _ hne; simp [hne]
          · intro habs; exact (habs hmem).elim
        · rw [if_neg hρτ]
          refine Finset.sum_eq_zero fun η hη => ?_
          have hne : η ≠ ρ := by
            intro heq
            subst heq
            simp only [Finset.mem_subtype, Finset.mem_powerset] at hη
            exact hρτ hη
          simp [hne]
      rw [Finset.sum_congr rfl hinner]
      have hsum : (∑ τ ∈ σ.1.powerset.subtype (· ∈ K.faces),
          if ρ.1 ⊆ τ.1 then (-1 : ℤ) ^ (τ.1.card - 1) * (-1 : ℤ) ^ (ρ.1.card - 1) else 0) =
          (∑ τ ∈ σ.1.powerset.filter (ρ.1 ⊆ ·), (-1 : ℤ) ^ τ.card) *
            (-((-1 : ℤ) ^ (ρ.1.card - 1))) := by
        rw [Finset.sum_mul, ← Finset.sum_filter]
        refine Finset.sum_nbij (fun τ => τ.1) ?_ ?_ ?_ ?_
        · intro τ hτ
          simp only [Finset.mem_filter, Finset.mem_subtype, Finset.mem_powerset] at hτ ⊢
          exact hτ
        · intro τ₁ _ τ₂ _ heq; exact Subtype.ext heq
        · intro τ hτ
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hτ
          have hne : τ.Nonempty := (nonempty_of_face ρ).mono hτ.2
          have hmem : τ ∈ K.faces := mem_faces_of_subset hτ.1 hne
          refine ⟨⟨τ, hmem⟩, ?_, rfl⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_subtype, Finset.mem_powerset]
          exact ⟨hτ.1, hτ.2⟩
        · intro τ _
          rw [neg_one_pow_card_sub_one (nonempty_of_face τ)]
          ring
      rw [hsum, alternating_interval_sum hsub]
      by_cases hEq : ρ = σ
      · subst hEq
        simp only [ite_true]
        rw [neg_one_pow_card_sub_one (nonempty_of_face ρ)]
        have : ((-1 : ℤ) ^ ρ.1.card) * ((-1 : ℤ) ^ ρ.1.card) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]
          norm_num
        linarith
      · have hne : ρ.1 ≠ σ.1 := fun h => hEq (Subtype.ext h)
        simp [hne, Ne.symm hEq]
    · have hne : σ ≠ ρ := fun h => hsub (h ▸ Finset.Subset.refl _)
      rw [if_neg hne]
      refine Finset.sum_eq_zero fun τ hτ => Finset.sum_eq_zero fun η hη => ?_
      have hηne : η ≠ ρ := by
        intro heq
        subst heq
        simp only [Finset.mem_subtype, Finset.mem_powerset] at hτ hη
        exact hsub (hη.trans hτ)
      simp [hηne]

private lemma dMinus_comp_dPlus {V : Type} (K : AbstractSimplicialComplex V) :
    (dMinus K).comp (dPlus K) = 0 := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, dMinus, dPlus, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.id_apply, map_add, I_comp_I, LinearMap.zero_apply]
  abel

private lemma dPlus_comp_dMinus {V : Type} (K : AbstractSimplicialComplex V) :
    (dPlus K).comp (dMinus K) = 0 := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, dMinus, dPlus, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.id_apply, map_sub, I_comp_I, LinearMap.zero_apply]
  abel

private lemma bdryMod2_comp_bdryMod2 {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ) :
    (bdryMod2 K n).comp (bdryMod2 K (n + 1)) = 0 := by
  classical
  refine LinearMap.ext fun x => ?_
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hx hy ⊢
    rw [map_add, map_add, hx, hy, add_zero]
  | single σ c =>
    have hc : Finsupp.single σ c = c • Finsupp.single σ (1 : ZMod 2) := by simp
    rw [hc, map_smul, LinearMap.zero_apply]
    suffices h0 : bdryMod2 K n (bdryMod2 K (n + 1) (Finsupp.single σ 1)) = 0 by
      simp [LinearMap.comp_apply, h0]
    have h1 : bdryMod2 K (n + 1) (Finsupp.single σ 1) =
        ∑ v ∈ σ.1.1.attach,
          Finsupp.single
            ⟨⟨σ.1.1.erase v.1,
              mem_faces_of_subset (Finset.erase_subset v.1 σ.1.1)
                (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem v.2, σ.2]; omega))⟩,
              by rw [Finset.card_erase_of_mem v.2, σ.2]; omega⟩
            (1 : ZMod 2) := by
      simp [bdryMod2]
    rw [h1, map_sum]
    ext τ
    simp only [Finsupp.finsetSum_apply, Finsupp.zero_apply]
    have h2 : ∀ v ∈ σ.1.1.attach,
        (bdryMod2 K n (Finsupp.single
          ⟨⟨σ.1.1.erase v.1,
            mem_faces_of_subset (Finset.erase_subset v.1 σ.1.1)
              (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem v.2, σ.2]; omega))⟩,
            by rw [Finset.card_erase_of_mem v.2, σ.2]; omega⟩
          (1 : ZMod 2))) τ =
          ∑ w ∈ (σ.1.1.erase v.1).attach,
            if (σ.1.1.erase v.1).erase w.1 = τ.1.1 then (1 : ZMod 2) else 0 := by
      intro v _
      simp only [bdryMod2, Finsupp.linearCombination_single, one_smul,
        Finsupp.finsetSum_apply, Finsupp.single_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hcard : ((σ.1.1.erase v.1).erase w.1).card = n + 1 := by
        rw [Finset.card_erase_of_mem w.2, Finset.card_erase_of_mem v.2, σ.2]; omega
      have hmem : (σ.1.1.erase v.1).erase w.1 ∈ K.faces :=
        mem_faces_of_subset ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
          (Finset.card_pos.mp (by omega))
      have heq : (⟨⟨(σ.1.1.erase v.1).erase w.1, hmem⟩, hcard⟩ : SimplicesOfDim K n) = τ ↔
          (σ.1.1.erase v.1).erase w.1 = τ.1.1 := by
        constructor
        · intro h; exact congrArg (fun z => z.1.1) h
        · intro h; exact Subtype.ext (Subtype.ext h)
      simp [heq]
    rw [Finset.sum_congr rfl h2]
    have h3 : ∀ v ∈ σ.1.1.attach,
        (∑ w ∈ (σ.1.1.erase v.1).attach,
          if (σ.1.1.erase v.1).erase w.1 = τ.1.1 then (1 : ZMod 2) else 0) =
          ∑ w ∈ σ.1.1.erase v.1, if (σ.1.1.erase v.1).erase w = τ.1.1 then (1 : ZMod 2) else 0 := by
      intro v _
      exact Finset.sum_attach (σ.1.1.erase v.1)
        (fun w => if (σ.1.1.erase v.1).erase w = τ.1.1 then (1 : ZMod 2) else 0)
    rw [Finset.sum_congr rfl h3]
    rw [Finset.sum_attach σ.1.1 (fun v =>
      ∑ w ∈ σ.1.1.erase v, if (σ.1.1.erase v).erase w = τ.1.1 then (1 : ZMod 2) else 0)]
    have hsym : ∀ (s : Finset V) (f : V → V → ZMod 2), (∀ x y, f x y = f y x) →
        ∑ v ∈ s, ∑ w ∈ s.erase v, f v w = 0 := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.erase_insert ha]
        have hrest : ∑ v ∈ s, ∑ w ∈ (insert a s).erase v, f v w =
            (∑ v ∈ s, f v a) + ∑ v ∈ s, ∑ w ∈ s.erase v, f v w := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hav : a ≠ v := fun h => ha (h ▸ hv)
          rw [Finset.erase_insert_of_ne hav,
            Finset.sum_insert (fun h => ha (Finset.mem_of_mem_erase h))]
        rw [hrest, ih, add_zero]
        have hflip : ∑ v ∈ s, f v a = ∑ w ∈ s, f a w :=
          Finset.sum_congr rfl fun v _ => hf v a
        rw [hflip]
        exact CharTwo.add_self_eq_zero _
    exact hsym σ.1.1 (fun v w => if (σ.1.1.erase v).erase w = τ.1.1 then (1 : ZMod 2) else 0)
      (fun x y => by rw [Finset.erase_right_comm])

private lemma HPerEven_two_torsion {V : Type} (K : AbstractSimplicialComplex V)
    (x : HPerEven K) : x + x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H a =>
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
    rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
    refine ⟨a.1, ?_⟩
    have ha : dMinus K a.1 = 0 := a.2
    have hI : I K a.1 = a.1 := by
      have : a.1 - I K a.1 = 0 := ha
      exact (sub_eq_zero.mp this).symm
    change a.1 + I K a.1 = a.1 + a.1
    rw [hI]

private lemma HPerOdd_two_torsion {V : Type} (K : AbstractSimplicialComplex V)
    (x : HPerOdd K) : x + x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H a =>
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
    rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
    refine ⟨a.1, ?_⟩
    have ha : dPlus K a.1 = 0 := a.2
    have hI : I K a.1 = -a.1 := by
      have : a.1 + I K a.1 = 0 := ha
      exact eq_neg_of_add_eq_zero_right this
    change a.1 - I K a.1 = a.1 + a.1
    rw [hI, sub_neg_eq_add]

/-! ### Section 2: Abstract 2-Periodic Homology Helpers -/

private abbrev H2 {A : Type*} [AddCommGroup A] (d0 d1 : A →ₗ[ℤ] A) : Type _ :=
  LinearMap.ker d0 ⧸ (LinearMap.range d1).comap (LinearMap.ker d0).subtype

private noncomputable def connectingEquiv
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {dA0 dA1 : A →ₗ[ℤ] A} {dB0 dB1 : B →ₗ[ℤ] B} {dC0 dC1 : C →ₗ[ℤ] C}
    (ι : A →ₗ[ℤ] B) (π : B →ₗ[ℤ] C)
    (hι_inj : Function.Injective ι)
    (hπ_surj : Function.Surjective π)
    (hexact_seq : LinearMap.ker π = LinearMap.range ι)
    (hι0 : ∀ a, dB0 (ι a) = ι (dA0 a))
    (hι1 : ∀ a, dB1 (ι a) = ι (dA1 a))
    (hπ0 : ∀ b, dC0 (π b) = π (dB0 b))
    (hπ1 : ∀ b, dC1 (π b) = π (dB1 b))
    (hdB01 : ∀ b, dB0 (dB1 b) = 0)
    (hdB10 : ∀ b, dB1 (dB0 b) = 0)
    (hB0 : ∀ b, dB0 b = 0 → ∃ b', dB1 b' = b)
    (hB1 : ∀ b, dB1 b = 0 → ∃ b', dB0 b' = b) :
    H2 dC0 dC1 ≃+ H2 dA1 dA0 := by
  have exists_conn : ∀ c : LinearMap.ker dC0,
      ∃ a : LinearMap.ker dA1, ∃ b : B, π b = c.1 ∧ dB0 b = ι a.1 := by
    intro c
    obtain ⟨b, hb⟩ := hπ_surj c.1
    have hmem : dB0 b ∈ LinearMap.range ι := by
      rw [← hexact_seq, LinearMap.mem_ker, ← hπ0, hb]
      exact c.2
    obtain ⟨a, ha⟩ := hmem
    have ha1 : dA1 a = 0 := by
      apply hι_inj
      rw [← hι1, ha, hdB10, map_zero]
    exact ⟨⟨a, ha1⟩, b, hb, ha.symm⟩
  have conn_welldef : ∀ (c : C) (b₁ b₂ : B) (a₁ a₂ : LinearMap.ker dA1),
      π b₁ = c → dB0 b₁ = ι a₁.1 → π b₂ = c → dB0 b₂ = ι a₂.1 →
      (Submodule.Quotient.mk a₁ : H2 dA1 dA0) = Submodule.Quotient.mk a₂ := by
    intro c b₁ b₂ a₁ a₂ hb₁ ha₁ hb₂ ha₂
    rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
    have hdiff : b₁ - b₂ ∈ LinearMap.range ι := by
      rw [← hexact_seq, LinearMap.mem_ker, map_sub, hb₁, hb₂, sub_self]
    obtain ⟨a', ha'⟩ := hdiff
    refine ⟨a', ?_⟩
    apply hι_inj
    rw [← hι0, ha', map_sub, ha₁, ha₂]
    exact (map_sub ι a₁.1 a₂.1).symm
  let toKer : LinearMap.ker dC0 →+ H2 dA1 dA0 :=
    { toFun := fun c => Submodule.Quotient.mk (exists_conn c).choose
      map_zero' := by
        rcases (exists_conn 0).choose_spec with ⟨b, hb, ha⟩
        exact conn_welldef 0 b 0 (exists_conn 0).choose 0 hb ha (map_zero π) (by simp)
      map_add' := fun c₁ c₂ => by
        rcases (exists_conn c₁).choose_spec with ⟨b₁, hb₁, ha₁⟩
        rcases (exists_conn c₂).choose_spec with ⟨b₂, hb₂, ha₂⟩
        rcases (exists_conn (c₁ + c₂)).choose_spec with ⟨b₃, hb₃, ha₃⟩
        rw [← Submodule.Quotient.mk_add]
        exact conn_welldef (c₁ + c₂).1 b₃ (b₁ + b₂) (exists_conn (c₁ + c₂)).choose
          ((exists_conn c₁).choose + (exists_conn c₂).choose) hb₃ ha₃
          (by rw [map_add, hb₁, hb₂]; rfl)
          (by rw [map_add, ha₁, ha₂, ← map_add]; rfl) }
  let toHom : H2 dC0 dC1 →+ H2 dA1 dA0 :=
    QuotientAddGroup.lift _ toKer (by
      intro c hc
      rw [Submodule.mem_toAddSubgroup, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range] at hc
      obtain ⟨c', hc'⟩ := hc
      obtain ⟨b', hb'⟩ := hπ_surj c'
      rcases (exists_conn c).choose_spec with ⟨b, hb, ha⟩
      exact conn_welldef c.1 b (dB1 b') (exists_conn c).choose 0 hb ha
        (by rw [← hπ1, hb', hc'])
        (by rw [hdB01]; simp))
  refine AddEquiv.ofBijective toHom ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H c =>
      intro hx
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range]
      rcases (exists_conn c).choose_spec with ⟨b, hb, ha⟩
      have hzero : (Submodule.Quotient.mk (exists_conn c).choose : H2 dA1 dA0) = 0 := hx
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range] at hzero
      obtain ⟨a', ha'⟩ := hzero
      have hker : dB0 (b - ι a') = 0 := by
        rw [map_sub, ha, hι0, ha', sub_self]
      obtain ⟨b', hb'⟩ := hB0 (b - ι a') hker
      refine ⟨π b', ?_⟩
      rw [hπ1, hb', map_sub, hb]
      have hπι : π (ι a') = 0 := by
        have : ι a' ∈ LinearMap.ker π := by rw [hexact_seq]; exact ⟨a', rfl⟩
        exact this
      rw [hπι, sub_zero]
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | H a =>
      have hker : dB1 (ι a.1) = 0 := by rw [hι1, a.2, map_zero]
      obtain ⟨b, hb⟩ := hB1 (ι a.1) hker
      have hc : dC0 (π b) = 0 := by
        rw [hπ0, hb]
        have : ι a.1 ∈ LinearMap.ker π := by rw [hexact_seq]; exact ⟨a.1, rfl⟩
        exact this
      refine ⟨Submodule.Quotient.mk ⟨π b, hc⟩, ?_⟩
      change toKer ⟨π b, hc⟩ = Submodule.Quotient.mk a
      rcases (exists_conn ⟨π b, hc⟩).choose_spec with ⟨b', hb', ha'⟩
      exact conn_welldef (π b) b' b (exists_conn ⟨π b, hc⟩).choose a hb' ha' rfl hb

private noncomputable def qisoEquiv
    {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    {dB0 dB1 : B →ₗ[ℤ] B} {dC0 dC1 : C →ₗ[ℤ] C}
    (ε : B →ₗ[ℤ] C)
    (hε_surj : Function.Surjective ε)
    (hε0 : ∀ b, dC0 (ε b) = ε (dB0 b))
    (hε1 : ∀ b, dC1 (ε b) = ε (dB1 b))
    (hdB01 : ∀ b, dB0 (dB1 b) = 0)
    (hdB10 : ∀ b, dB1 (dB0 b) = 0)
    (hK0 : ∀ b, ε b = 0 → dB0 b = 0 → ∃ b', ε b' = 0 ∧ dB1 b' = b)
    (hK1 : ∀ b, ε b = 0 → dB1 b = 0 → ∃ b', ε b' = 0 ∧ dB0 b' = b) :
    H2 dB0 dB1 ≃+ H2 dC0 dC1 := by
  let toKer : LinearMap.ker dB0 →+ H2 dC0 dC1 :=
    { toFun := fun b => Submodule.Quotient.mk ⟨ε b.1, by rw [LinearMap.mem_ker, hε0, b.2, map_zero]⟩
      map_zero' := by
        change (Submodule.Quotient.mk (⟨ε 0, _⟩ : LinearMap.ker dC0) : H2 dC0 dC1) = 0
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
          LinearMap.mem_range]
        exact ⟨0, by simp⟩
      map_add' := fun b₁ b₂ => by
        rw [← Submodule.Quotient.mk_add]
        congr 1
        ext
        exact map_add ε b₁.1 b₂.1 }
  let toHom : H2 dB0 dB1 →+ H2 dC0 dC1 :=
    QuotientAddGroup.lift _ toKer (by
      intro b hb
      rw [Submodule.mem_toAddSubgroup, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range] at hb
      obtain ⟨b', hb'⟩ := hb
      change (Submodule.Quotient.mk (⟨ε b.1, _⟩ : LinearMap.ker dC0) : H2 dC0 dC1) = 0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range]
      exact ⟨ε b', by rw [hε1, hb']⟩)
  refine AddEquiv.ofBijective toHom ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H b =>
      intro hx
      have hx' : (Submodule.Quotient.mk
          (⟨ε b.1, by rw [LinearMap.mem_ker, hε0, b.2, map_zero]⟩ : LinearMap.ker dC0) :
          H2 dC0 dC1) = 0 := hx
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range] at hx'
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range]
      obtain ⟨c', hc'⟩ := hx'
      obtain ⟨b', hb'⟩ := hε_surj c'
      have hkerε : ε (b.1 - dB1 b') = 0 := by
        rw [map_sub, ← hε1, hb', hc', sub_self]
      have hkerd : dB0 (b.1 - dB1 b') = 0 := by
        rw [map_sub, b.2, hdB01, sub_self]
      obtain ⟨y, _, hy⟩ := hK0 (b.1 - dB1 b') hkerε hkerd
      refine ⟨y + b', ?_⟩
      rw [map_add, hy, sub_add_cancel]
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | H c =>
      obtain ⟨b₀, hb₀⟩ := hε_surj c.1
      have hkerε : ε (dB0 b₀) = 0 := by rw [← hε0, hb₀]; exact c.2
      have hkerd : dB1 (dB0 b₀) = 0 := hdB10 b₀
      obtain ⟨y, hyε, hyd⟩ := hK1 (dB0 b₀) hkerε hkerd
      have hb : dB0 (b₀ - y) = 0 := by rw [map_sub, hyd, sub_self]
      refine ⟨Submodule.Quotient.mk ⟨b₀ - y, hb⟩, ?_⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk c
      congr 1
      ext
      simp [map_sub, hb₀, hyε]

/-! ### Section 3: Flags and Generic 2-Periodic Total Complex -/

private structure Flag {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ) where
  toFun : Fin (p + 1) → K.faces
  strictMono : StrictMono (fun i => (toFun i).1)

private lemma Flag.ext {V : Type} {K : AbstractSimplicialComplex V} {p : ℕ}
    {f g : Flag K p} (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f; cases g; congr; funext i; exact h i

private def Flag.bot {V : Type} {K : AbstractSimplicialComplex V} {p : ℕ} (f : Flag K p) :
    K.faces :=
  f.toFun 0

private def Flag.top {V : Type} {K : AbstractSimplicialComplex V} {p : ℕ} (f : Flag K p) :
    K.faces :=
  f.toFun (Fin.last p)

private def Flag.flag0 {V : Type} {K : AbstractSimplicialComplex V} (σ : K.faces) : Flag K 0 where
  toFun := fun _ => σ
  strictMono := fun a b h => by omega

private def Flag.face {V : Type} {K : AbstractSimplicialComplex V} {p : ℕ}
    (f : Flag K (p + 1)) (j : Fin (p + 2)) : Flag K p where
  toFun := fun i => f.toFun (j.succAbove i)
  strictMono := f.strictMono.comp (Fin.strictMono_succAbove j)

private lemma Flag.bot_subset_face_bot {V : Type} {K : AbstractSimplicialComplex V} {p : ℕ}
    (f : Flag K (p + 1)) (j : Fin (p + 2)) :
    f.bot.1 ⊆ (f.face j).bot.1 :=
  f.strictMono.monotone (Fin.zero_le (j.succAbove 0))

private lemma Flag.face_top_subset_top {V : Type} {K : AbstractSimplicialComplex V} {p : ℕ}
    (f : Flag K (p + 1)) (j : Fin (p + 2)) :
    (f.face j).top.1 ⊆ f.top.1 :=
  f.strictMono.monotone (Fin.le_last (j.succAbove (Fin.last p)))

private def Flag.prepend {V : Type} {K : AbstractSimplicialComplex V} {p : ℕ}
    (τ : K.faces) (f : Flag K p) (h : τ.1 ⊂ f.bot.1) : Flag K (p + 1) where
  toFun := fun i => if hi : i.1 = 0 then τ else f.toFun ⟨i.1 - 1, by omega⟩
  strictMono := by
    intro a b hab
    change (if ha : a.1 = 0 then τ else f.toFun ⟨a.1 - 1, by omega⟩).1 ⊂
      (if hb : b.1 = 0 then τ else f.toFun ⟨b.1 - 1, by omega⟩).1
    split_ifs with ha hb
    · omega
    · exact lt_of_lt_of_le h (f.strictMono.monotone (Fin.zero_le _))
    · omega
    · exact f.strictMono (Fin.lt_def.mpr (by dsimp only; omega))

private lemma Flag.prepend_top {V : Type} {K : AbstractSimplicialComplex V} {p : ℕ}
    (τ : K.faces) (f : Flag K p) (h : τ.1 ⊂ f.bot.1) :
    (f.prepend τ h).top = f.top := by
  simp [Flag.top, Flag.prepend, Fin.last]

private lemma Flag.prepend_face_zero {V : Type} {K : AbstractSimplicialComplex V} {p : ℕ}
    (τ : K.faces) (f : Flag K p) (h : τ.1 ⊂ f.bot.1) :
    (f.prepend τ h).face 0 = f := by
  apply Flag.ext
  intro i
  simp [Flag.face, Flag.prepend, Fin.succAbove]

private lemma Flag.prepend_face_succ {V : Type} {K : AbstractSimplicialComplex V} {p : ℕ}
    (τ : K.faces) (f : Flag K (p + 1)) (h : τ.1 ⊂ f.bot.1) (j : Fin (p + 2)) :
    (f.prepend τ h).face j.succ =
      (f.face j).prepend τ (lt_of_lt_of_le h (f.bot_subset_face_bot j)) := by
  apply Flag.ext
  intro i
  by_cases hi : i.1 = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst hi0
    simp [Flag.face, Flag.prepend, Fin.succAbove]
  · simp only [Flag.face, Flag.prepend]
    have hs : (j.succ.succAbove i).1 ≠ 0 := by
      simp only [Fin.succAbove]
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
    rw [dif_neg hs, dif_neg hi]
    congr 1
    apply Fin.ext
    simp only [Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

private lemma Flag.prepend_face_zero_self {V : Type} {K : AbstractSimplicialComplex V} {p : ℕ}
    (f : Flag K (p + 1)) :
    (f.face 0).prepend f.bot (f.strictMono (Fin.lt_def.mpr (by simp [Fin.succAbove]))) = f := by
  apply Flag.ext
  intro i
  by_cases hi : i.1 = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst hi0
    simp [Flag.prepend, Flag.bot]
  · simp only [Flag.prepend, Flag.face, dif_neg hi, Fin.succAbove]
    congr 1
    apply Fin.ext
    simp only [Fin.lt_def]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero] at * <;> omega

private def Flag.snoc {V : Type} {K : AbstractSimplicialComplex V} {p : ℕ}
    (f : Flag K p) (σ : K.faces) (h : f.top.1 ⊂ σ.1) : Flag K (p + 1) where
  toFun := fun i => if hi : i.1 ≤ p then f.toFun ⟨i.1, Nat.lt_succ_of_le hi⟩ else σ
  strictMono := by
    intro a b hab
    change (if ha : a.1 ≤ p then f.toFun ⟨a.1, Nat.lt_succ_of_le ha⟩ else σ).1 ⊂
      (if hb : b.1 ≤ p then f.toFun ⟨b.1, Nat.lt_succ_of_le hb⟩ else σ).1
    split_ifs with ha hb
    · exact f.strictMono (Fin.lt_def.mpr hab)
    · exact lt_of_le_of_lt (f.strictMono.monotone (Fin.le_last _)) h
    · omega
    · omega

private lemma Flag.snoc_top {V : Type} {K : AbstractSimplicialComplex V} {p : ℕ}
    (f : Flag K p) (σ : K.faces) (h : f.top.1 ⊂ σ.1) :
    (f.snoc σ h).top = σ := by
  simp [Flag.top, Flag.snoc, Fin.last]

private lemma Flag.snoc_face_last {V : Type} {K : AbstractSimplicialComplex V} {p : ℕ}
    (f : Flag K p) (σ : K.faces) (h : f.top.1 ⊂ σ.1) :
    (f.snoc σ h).face (Fin.last (p + 1)) = f := by
  apply Flag.ext
  intro i
  simp [Flag.face, Flag.snoc, Fin.succAbove, Nat.le_of_lt_succ i.2]

private lemma Flag.snoc_face_castSucc {V : Type} {K : AbstractSimplicialComplex V} {p : ℕ}
    (f : Flag K (p + 1)) (σ : K.faces) (h : f.top.1 ⊂ σ.1) (j : Fin (p + 2)) :
    (f.snoc σ h).face j.castSucc =
      (f.face j).snoc σ (lt_of_le_of_lt (f.face_top_subset_top j) h) := by
  apply Flag.ext
  intro i
  by_cases hi : i.1 ≤ p
  · have hs : (j.castSucc.succAbove i).1 ≤ p + 1 := by
      simp only [Fin.succAbove, Fin.lt_def]
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
    simp only [Flag.face, Flag.snoc, dif_pos hs, dif_pos hi]
    congr 1
    apply Fin.ext
    simp only [Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
  · have hi_eq : i.1 = p + 1 := by omega
    have hs : ¬ (j.castSucc.succAbove i).1 ≤ p + 1 := by
      simp only [Fin.succAbove, Fin.lt_def]
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
    simp [Flag.face, Flag.snoc, dif_neg hs, dif_neg hi]

private lemma Flag.snoc_face_last_self {V : Type} {K : AbstractSimplicialComplex V} {p : ℕ}
    (f : Flag K (p + 1)) :
    (f.face (Fin.last (p + 1))).snoc f.top (f.strictMono (by
      simp [Fin.succAbove, Fin.last])) = f := by
  apply Flag.ext
  intro i
  by_cases hi : i.1 ≤ p
  · simp only [Flag.snoc, Flag.face, dif_pos hi]
    congr 1
    apply Fin.ext
    simp only [Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at *
    all_goals omega
  · have hi_eq : i = Fin.last (p + 1) := Fin.ext (by simp [Fin.last]; omega)
    subst hi_eq
    simp [Flag.snoc, Flag.top, Fin.last]

private lemma Flag.card_top_ge {V : Type} {K : AbstractSimplicialComplex V} {p : ℕ}
    (f : Flag K p) : p + 1 ≤ f.top.1.card := by
  have haux : ∀ k (hk : k < p + 1), k + 1 ≤ (f.toFun ⟨k, hk⟩).1.card := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact Finset.card_pos.mpr (nonempty_of_face (f.toFun ⟨0, hk⟩))
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.lt_of_succ_lt hk)
      have h2 : (f.toFun ⟨k, Nat.lt_of_succ_lt hk⟩).1.card < (f.toFun ⟨k + 1, hk⟩).1.card :=
        Finset.card_lt_card (f.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self k)))
      omega
  exact haux p (Nat.lt_succ_self p)

private lemma Flag.face_face_swap {V : Type} {K : AbstractSimplicialComplex V} {p : ℕ}
    (f : Flag K (p + 2)) (j : Fin (p + 3)) (i : Fin (p + 2)) (hij : i.1 < j.1) :
    (f.face j).face i = (f.face ⟨i.1, by omega⟩).face ⟨j.1 - 1, by omega⟩ := by
  apply Flag.ext
  intro k
  simp only [Flag.face]
  congr 1
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

private lemma simplicial_alternating_sum_zero {A : Type*} [AddCommGroup A] {p : ℕ}
    (F : Fin (p + 3) → Fin (p + 2) → A)
    (hswap : ∀ (j : Fin (p + 3)) (i : Fin (p + 2)), i.1 < j.1 →
      F j i = F ⟨i.1, by omega⟩ ⟨j.1 - 1, by omega⟩) :
    ∑ j : Fin (p + 3), ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (j.1 + i.1)) • F j i = 0 := by
  rw [← Finset.sum_product', Finset.univ_product_univ]
  let S₁ : Finset (Fin (p + 3) × Fin (p + 2)) := Finset.univ.filter (fun x => x.2.1 < x.1.1)
  let S₂ : Finset (Fin (p + 3) × Fin (p + 2)) := Finset.univ.filter (fun x => ¬ x.2.1 < x.1.1)
  have hunion : (Finset.univ : Finset (Fin (p + 3) × Fin (p + 2))) = S₁ ∪ S₂ := by
    ext x
    simp only [S₁, S₂, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact Classical.em _
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [S₁, S₂, Finset.mem_filter] at h1 h2
    exact h2.2 h1.2
  rw [hunion, Finset.sum_union hdisj]
  have hbij : ∑ x ∈ S₂, ((-1 : ℤ) ^ (x.1.1 + x.2.1)) • F x.1 x.2 =
      - ∑ x ∈ S₁, ((-1 : ℤ) ^ (x.1.1 + x.2.1)) • F x.1 x.2 := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_nbij
      (fun x : Fin (p + 3) × Fin (p + 2) =>
        if h : x.2.1 < x.1.1 then
          ((⟨x.2.1, by omega⟩ : Fin (p + 3)), (⟨x.1.1 - 1, by omega⟩ : Fin (p + 2)))
        else x)
      ?_ ?_ ?_ ?_).symm
    · intro x hx
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [dif_pos hx]
      simp only
      omega
    · intro x hx y hy heq
      simp only [S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      dsimp only at heq
      rw [dif_pos hx, dif_pos hy] at heq
      have h1 := congrArg (fun z => z.1.1) heq
      have h2 := congrArg (fun z => z.2.1) heq
      simp only at h1 h2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext h1)
    · intro y hy
      simp only [S₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨(⟨y.2.1 + 1, by omega⟩, ⟨y.1.1, by omega⟩), ?_, ?_⟩
      · simp only [S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · have hlt : y.1.1 < y.2.1 + 1 := by omega
        dsimp only
        rw [dif_pos hlt]
        exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
    · intro x hx
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [dif_pos hx]
      dsimp only
      rw [← hswap x.1 x.2 hx]
      have hpow : (-1 : ℤ) ^ (x.1.1 + x.2.1) = -((-1 : ℤ) ^ (x.2.1 + (x.1.1 - 1))) := by
        have heq : x.1.1 + x.2.1 = x.2.1 + (x.1.1 - 1) + 1 := by omega
        rw [heq, pow_succ]
        ring
      rw [hpow, neg_smul, neg_neg]
  rw [hbij, add_neg_cancel]

private def sgn (b : Bool) : ℤ := if b then 1 else -1

private lemma sgn_not (b : Bool) : sgn (!b) = - sgn b := by cases b <;> rfl

private lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> rfl

section GenericTot

variable {F G : ℕ → Type}

private lemma ds_of_same {M : ℕ → Type*} [∀ p, AddCommGroup (M p)] (q : ℕ) (x : M q) :
    (DirectSum.of M q x) q = x :=
  DirectSum.of_eq_same q x

private lemma ds_of_ne {M : ℕ → Type*} [∀ p, AddCommGroup (M p)] {q p : ℕ} (x : M q) (h : q ≠ p) :
    (DirectSum.of M q x) p = 0 :=
  DirectSum.of_eq_of_ne q p x h.symm

private lemma ds_finsetSum_apply {M : ℕ → Type*} [∀ p, AddCommGroup (M p)] {α : Type*}
    (s : Finset α) (f : α → DirectSum ℕ M) (p : ℕ) :
    (∑ a ∈ s, f a) p = ∑ a ∈ s, (f a) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private noncomputable def dTot
    (dh : ∀ p, (F (p + 1) →₀ ℤ) →ₗ[ℤ] (F p →₀ ℤ))
    (J : ∀ p, (F p →₀ ℤ) →ₗ[ℤ] (F p →₀ ℤ))
    (b : Bool) :
    DirectSum ℕ (fun p => F p →₀ ℤ) →ₗ[ℤ] DirectSum ℕ (fun p => F p →₀ ℤ) :=
  DirectSum.toModule ℤ ℕ (DirectSum ℕ (fun p => F p →₀ ℤ)) fun p =>
    match p with
    | 0 =>
      (DirectSum.lof ℤ ℕ (fun q => F q →₀ ℤ) 0).comp (LinearMap.id + sgn b • J 0)
    | q + 1 =>
      (DirectSum.lof ℤ ℕ (fun r => F r →₀ ℤ) q).comp (dh q) +
        (DirectSum.lof ℤ ℕ (fun r => F r →₀ ℤ) (q + 1)).comp
          (((-1 : ℤ) ^ (q + 1)) • LinearMap.id + sgn b • J (q + 1))

private lemma dTot_apply
    (dh : ∀ p, (F (p + 1) →₀ ℤ) →ₗ[ℤ] (F p →₀ ℤ))
    (J : ∀ p, (F p →₀ ℤ) →ₗ[ℤ] (F p →₀ ℤ))
    (b : Bool) (z : DirectSum ℕ (fun p => F p →₀ ℤ)) (p : ℕ) :
    (dTot dh J b z) p = dh p (z (p + 1)) + ((-1 : ℤ) ^ p) • z p + sgn b • J p (z p) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, DirectSum.add_apply, hx, hy, smul_add]
    abel
  | of q x =>
    rw [← DirectSum.lof_eq_of ℤ, dTot, DirectSum.toModule_lof]
    cases q with
    | zero =>
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
        LinearMap.smul_apply, DirectSum.lof_eq_of]
      by_cases hp : p = 0
      · subst hp
        simp only [ds_of_same, ds_of_ne _ (Nat.zero_ne_add_one 0), map_zero, zero_add,
          pow_zero, one_smul]
      · simp only [ds_of_ne _ (Ne.symm hp), ds_of_ne _ (Nat.zero_ne_add_one p),
          map_zero, smul_zero, add_zero]
    | succ r =>
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply, DirectSum.add_apply, DirectSum.lof_eq_of]
      by_cases hpr : p = r
      · subst hpr
        simp only [ds_of_same, ds_of_ne _ (by omega : p + 1 ≠ p), map_zero, smul_zero, add_zero]
      · by_cases hp1 : p = r + 1
        · subst hp1
          simp only [ds_of_same, ds_of_ne _ (by omega : r ≠ r + 1),
            ds_of_ne _ (by omega : r + 1 ≠ r + 2), map_zero, zero_add]
        · simp only [ds_of_ne _ (Ne.symm hpr), ds_of_ne _ (Ne.symm hp1),
            ds_of_ne _ (by omega : r + 1 ≠ p + 1), map_zero, smul_zero, add_zero]

private lemma dTot_comp_dTot
    (dh : ∀ p, (F (p + 1) →₀ ℤ) →ₗ[ℤ] (F p →₀ ℤ))
    (J : ∀ p, (F p →₀ ℤ) →ₗ[ℤ] (F p →₀ ℤ))
    (hdh : ∀ p x, dh p (dh (p + 1) x) = 0)
    (hJJ : ∀ p x, J p (J p x) = x)
    (hJdh : ∀ p x, J p (dh p x) = dh p (J (p + 1) x))
    (b : Bool) (z : DirectSum ℕ (fun p => F p →₀ ℤ)) :
    dTot dh J (!b) (dTot dh J b z) = 0 := by
  refine DFinsupp.ext fun p => ?_
  rw [dTot_apply, DirectSum.zero_apply, dTot_apply, dTot_apply]
  simp only [map_add, map_smul, hdh, hJdh, hJJ, sgn_not, smul_add, smul_smul]
  have hp1 : (-1 : ℤ) ^ (p + 1) = -((-1 : ℤ) ^ p) := by rw [pow_succ]; ring
  have h1 : (-1 : ℤ) ^ p * (-1 : ℤ) ^ p + (-sgn b) * sgn b = 0 := by
    have hsq : (-1 : ℤ) ^ p * (-1 : ℤ) ^ p = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hsq, neg_mul, sgn_mul_self, add_neg_cancel]
  have h2 : (-1 : ℤ) ^ p * sgn b + (-sgn b) * (-1 : ℤ) ^ p = 0 := by ring
  calc (0 + (-1 : ℤ) ^ (p + 1) • dh p (z (p + 1)) + sgn b • dh p (J (p + 1) (z (p + 1)))) +
        ((-1 : ℤ) ^ p • dh p (z (p + 1)) + ((-1 : ℤ) ^ p * (-1 : ℤ) ^ p) • z p +
          ((-1 : ℤ) ^ p * sgn b) • J p (z p)) +
        ((-sgn b) • dh p (J (p + 1) (z (p + 1))) + ((-sgn b) * (-1 : ℤ) ^ p) • J p (z p) +
          ((-sgn b) * sgn b) • z p)
      = ((-1 : ℤ) ^ (p + 1) • dh p (z (p + 1)) + (-1 : ℤ) ^ p • dh p (z (p + 1))) +
        (sgn b • dh p (J (p + 1) (z (p + 1))) + (-sgn b) • dh p (J (p + 1) (z (p + 1)))) +
        (((-1 : ℤ) ^ p * (-1 : ℤ) ^ p) • z p + ((-sgn b) * sgn b) • z p) +
        (((-1 : ℤ) ^ p * sgn b) • J p (z p) + ((-sgn b) * (-1 : ℤ) ^ p) • J p (z p)) := by abel
    _ = 0 := by
        rw [hp1, neg_smul, neg_add_cancel, neg_smul, add_neg_cancel, ← add_smul, h1, zero_smul,
          ← add_smul, h2, zero_smul]
        abel

private lemma dTot_comp_dTot'
    (dh : ∀ p, (F (p + 1) →₀ ℤ) →ₗ[ℤ] (F p →₀ ℤ))
    (J : ∀ p, (F p →₀ ℤ) →ₗ[ℤ] (F p →₀ ℤ))
    (hdh : ∀ p x, dh p (dh (p + 1) x) = 0)
    (hJJ : ∀ p x, J p (J p x) = x)
    (hJdh : ∀ p x, J p (dh p x) = dh p (J (p + 1) x))
    (b : Bool) (z : DirectSum ℕ (fun p => F p →₀ ℤ)) :
    dTot dh J b (dTot dh J (!b) z) = 0 := by
  cases b
  · exact dTot_comp_dTot dh J hdh hJJ hJdh true z
  · exact dTot_comp_dTot dh J hdh hJJ hJdh false z

private noncomputable def mapTot (φ : ∀ p, (F p →₀ ℤ) →ₗ[ℤ] (G p →₀ ℤ)) :
    DirectSum ℕ (fun p => F p →₀ ℤ) →ₗ[ℤ] DirectSum ℕ (fun p => G p →₀ ℤ) :=
  DirectSum.toModule ℤ ℕ (DirectSum ℕ (fun p => G p →₀ ℤ)) fun p =>
    (DirectSum.lof ℤ ℕ (fun q => G q →₀ ℤ) p).comp (φ p)

private lemma mapTot_apply (φ : ∀ p, (F p →₀ ℤ) →ₗ[ℤ] (G p →₀ ℤ))
    (z : DirectSum ℕ (fun p => F p →₀ ℤ)) (p : ℕ) :
    (mapTot φ z) p = φ p (z p) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | of q x =>
    rw [← DirectSum.lof_eq_of ℤ, mapTot, DirectSum.toModule_lof]
    simp only [LinearMap.comp_apply, DirectSum.lof_eq_of]
    by_cases h : q = p
    · subst h; rw [ds_of_same, ds_of_same]
    · rw [ds_of_ne _ h, ds_of_ne _ h, map_zero]

private lemma mapTot_comm_dTot
    (dhF : ∀ p, (F (p + 1) →₀ ℤ) →ₗ[ℤ] (F p →₀ ℤ)) (JF : ∀ p, (F p →₀ ℤ) →ₗ[ℤ] (F p →₀ ℤ))
    (dhG : ∀ p, (G (p + 1) →₀ ℤ) →ₗ[ℤ] (G p →₀ ℤ)) (JG : ∀ p, (G p →₀ ℤ) →ₗ[ℤ] (G p →₀ ℤ))
    (φ : ∀ p, (F p →₀ ℤ) →ₗ[ℤ] (G p →₀ ℤ))
    (hφ_dh : ∀ p x, dhG p (φ (p + 1) x) = φ p (dhF p x))
    (hφ_J : ∀ p x, JG p (φ p x) = φ p (JF p x))
    (b : Bool) (z : DirectSum ℕ (fun p => F p →₀ ℤ)) :
    dTot dhG JG b (mapTot φ z) = mapTot φ (dTot dhF JF b z) := by
  refine DFinsupp.ext fun p => ?_
  simp only [dTot_apply, mapTot_apply, map_add, map_smul, hφ_dh, hφ_J]

end GenericTot

/-! ### Section 4: Bicomplexes Sign, PPlus, P and Step A (Acyclicity of Tot(P^+)) -/

private abbrev PPlusBasis {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ) : Type :=
  { x : Flag K p × Finset V // x.2 ⊆ x.1.bot.1 }

private abbrev PBasis {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ) : Type :=
  { x : Flag K p × K.faces // x.2.1 ⊆ x.1.bot.1 }

private abbrev TotSign {V : Type} (K : AbstractSimplicialComplex V) : Type :=
  DirectSum ℕ (fun p => Flag K p →₀ ℤ)

private abbrev TotPPlus {V : Type} (K : AbstractSimplicialComplex V) : Type :=
  DirectSum ℕ (fun p => PPlusBasis K p →₀ ℤ)

private abbrev TotP {V : Type} (K : AbstractSimplicialComplex V) : Type :=
  DirectSum ℕ (fun p => PBasis K p →₀ ℤ)

private noncomputable def dhSign {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ) :
    (Flag K (p + 1) →₀ ℤ) →ₗ[ℤ] (Flag K p →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun f : Flag K (p + 1) =>
    ∑ j : Fin (p + 2), ((-1 : ℤ) ^ j.1) • Finsupp.single (f.face j) (1 : ℤ)

private noncomputable def JSign {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ) :
    (Flag K p →₀ ℤ) →ₗ[ℤ] (Flag K p →₀ ℤ) :=
  -LinearMap.id

private noncomputable def dhPPlus {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ) :
    (PPlusBasis K (p + 1) →₀ ℤ) →ₗ[ℤ] (PPlusBasis K p →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x : PPlusBasis K (p + 1) =>
    ∑ j : Fin (p + 2), ((-1 : ℤ) ^ j.1) •
      Finsupp.single ⟨(x.1.1.face j, x.1.2), x.2.trans (x.1.1.bot_subset_face_bot j)⟩ (1 : ℤ)

private noncomputable def JPPlus {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ) :
    (PPlusBasis K p →₀ ℤ) →ₗ[ℤ] (PPlusBasis K p →₀ ℤ) := by
  classical
  exact Finsupp.linearCombination ℤ fun x : PPlusBasis K p =>
    ∑ η ∈ x.1.2.powerset.attach,
      (-((-1 : ℤ) ^ η.1.card)) •
        Finsupp.single ⟨(x.1.1, η.1), (Finset.mem_powerset.mp η.2).trans x.2⟩ (1 : ℤ)

private noncomputable def dhP {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ) :
    (PBasis K (p + 1) →₀ ℤ) →ₗ[ℤ] (PBasis K p →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x : PBasis K (p + 1) =>
    ∑ j : Fin (p + 2), ((-1 : ℤ) ^ j.1) •
      Finsupp.single ⟨(x.1.1.face j, x.1.2), x.2.trans (x.1.1.bot_subset_face_bot j)⟩ (1 : ℤ)

private noncomputable def JP {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ) :
    (PBasis K p →₀ ℤ) →ₗ[ℤ] (PBasis K p →₀ ℤ) := by
  classical
  exact Finsupp.linearCombination ℤ fun x : PBasis K p =>
    ∑ η ∈ (x.1.2.1.powerset.subtype (· ∈ K.faces)).attach,
      ((-1 : ℤ) ^ (η.1.1.card - 1)) •
        Finsupp.single ⟨(x.1.1, η.1), (Finset.mem_powerset.mp (Finset.mem_subtype.mp η.2)).trans x.2⟩
          (1 : ℤ)

private lemma dhSign_dhSign {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ)
    (x : Flag K (p + 2) →₀ ℤ) :
    dhSign K p (dhSign K (p + 1) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single f c =>
    have hc : Finsupp.single f c = c • Finsupp.single f (1 : ℤ) := by simp
    rw [hc, map_smul, map_smul]
    suffices h : dhSign K p (dhSign K (p + 1) (Finsupp.single f 1)) = 0 by simp [h]
    simp only [dhSign, Finsupp.linearCombination_single, map_sum, map_smul,
      Finset.smul_sum, smul_smul, one_mul, ← pow_add]
    exact simplicial_alternating_sum_zero (fun j i => Finsupp.single ((f.face j).face i) (1 : ℤ))
      (fun j i hij => by rw [Flag.face_face_swap f j i hij])

private lemma dhPPlus_dhPPlus {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ)
    (x : PPlusBasis K (p + 2) →₀ ℤ) :
    dhPPlus K p (dhPPlus K (p + 1) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single u c =>
    have hc : Finsupp.single u c = c • Finsupp.single u (1 : ℤ) := by simp
    rw [hc, map_smul, map_smul]
    suffices h : dhPPlus K p (dhPPlus K (p + 1) (Finsupp.single u 1)) = 0 by simp [h]
    simp only [dhPPlus, Finsupp.linearCombination_single, map_sum, map_smul,
      Finset.smul_sum, smul_smul, one_mul, ← pow_add]
    refine simplicial_alternating_sum_zero
      (fun j i => Finsupp.single
        (⟨((u.1.1.face j).face i, u.1.2),
          (u.2.trans (u.1.1.bot_subset_face_bot j)).trans ((u.1.1.face j).bot_subset_face_bot i)⟩ :
          PPlusBasis K p)
        (1 : ℤ))
      (fun j i hij => ?_)
    congr 1
    exact Subtype.ext (Prod.ext (Flag.face_face_swap u.1.1 j i hij) rfl)

private lemma dhP_dhP {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ)
    (x : PBasis K (p + 2) →₀ ℤ) :
    dhP K p (dhP K (p + 1) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single u c =>
    have hc : Finsupp.single u c = c • Finsupp.single u (1 : ℤ) := by simp
    rw [hc, map_smul, map_smul]
    suffices h : dhP K p (dhP K (p + 1) (Finsupp.single u 1)) = 0 by simp [h]
    simp only [dhP, Finsupp.linearCombination_single, map_sum, map_smul,
      Finset.smul_sum, smul_smul, one_mul, ← pow_add]
    refine simplicial_alternating_sum_zero
      (fun j i => Finsupp.single
        (⟨((u.1.1.face j).face i, u.1.2),
          (u.2.trans (u.1.1.bot_subset_face_bot j)).trans ((u.1.1.face j).bot_subset_face_bot i)⟩ :
          PBasis K p)
        (1 : ℤ))
      (fun j i hij => ?_)
    congr 1
    exact Subtype.ext (Prod.ext (Flag.face_face_swap u.1.1 j i hij) rfl)

private lemma JPPlus_JPPlus {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ)
    (x : PPlusBasis K p →₀ ℤ) :
    JPPlus K p (JPPlus K p x) = x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single u c =>
    have hc : Finsupp.single u c = c • Finsupp.single u (1 : ℤ) := by simp
    rw [hc, map_smul, map_smul]
    congr 1
    simp only [JPPlus, Finsupp.linearCombination_single, map_sum, map_smul,
      Finset.smul_sum, smul_smul, one_mul]
    ext v
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    by_cases hf : u.1.1 = v.1.1
    · by_cases hsub : v.1.2 ⊆ u.1.2
      · have hinner : ∀ τ ∈ u.1.2.powerset.attach,
            (∑ η ∈ τ.1.powerset.attach,
              if (⟨(u.1.1, η.1), (Finset.mem_powerset.mp η.2).trans ((Finset.mem_powerset.mp τ.2).trans u.2)⟩ : PPlusBasis K p) = v
              then -((-1 : ℤ) ^ τ.1.card) * -((-1 : ℤ) ^ η.1.card) else 0) =
              if v.1.2 ⊆ τ.1 then (-1 : ℤ) ^ τ.1.card * (-1 : ℤ) ^ v.1.2.card else 0 := by
          intro τ _
          by_cases hvτ : v.1.2 ⊆ τ.1
          · have hvmem : v.1.2 ∈ τ.1.powerset := Finset.mem_powerset.mpr hvτ
            rw [Finset.sum_eq_single ⟨v.1.2, hvmem⟩]
            · have heq : (⟨(u.1.1, v.1.2), (Finset.mem_powerset.mp hvmem).trans
                  ((Finset.mem_powerset.mp τ.2).trans u.2)⟩ : PPlusBasis K p) = v :=
                Subtype.ext (Prod.ext hf rfl)
              simp [heq, hvτ]
            · intro η _ hne
              have hne' : (⟨(u.1.1, η.1), (Finset.mem_powerset.mp η.2).trans
                  ((Finset.mem_powerset.mp τ.2).trans u.2)⟩ : PPlusBasis K p) ≠ v := by
                intro h
                apply hne
                exact Subtype.ext (congrArg (fun z => z.1.2) h)
              simp [hne']
            · intro habs; exact (habs (Finset.mem_attach _ _)).elim
          · rw [if_neg hvτ]
            refine Finset.sum_eq_zero fun η _ => ?_
            have hne' : (⟨(u.1.1, η.1), (Finset.mem_powerset.mp η.2).trans
                ((Finset.mem_powerset.mp τ.2).trans u.2)⟩ : PPlusBasis K p) ≠ v := by
              intro h
              have h2 : η.1 = v.1.2 := congrArg (fun z => z.1.2) h
              exact hvτ (h2 ▸ Finset.mem_powerset.mp η.2)
            simp [hne']
        rw [Finset.sum_congr rfl hinner]
        rw [Finset.sum_attach u.1.2.powerset (fun τ =>
          if v.1.2 ⊆ τ then (-1 : ℤ) ^ τ.card * (-1 : ℤ) ^ v.1.2.card else 0)]
        rw [← Finset.sum_filter, ← Finset.sum_mul, alternating_interval_sum hsub]
        by_cases hEq : u = v
        · subst hEq
          have : (-1 : ℤ) ^ u.1.2.card * (-1 : ℤ) ^ u.1.2.card = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          simp [this]
        · have hne2 : v.1.2 ≠ u.1.2 := by
            intro h
            exact hEq (Subtype.ext (Prod.ext hf h.symm))
          simp [hEq, hne2]
      · have hne : u ≠ v := fun h => hsub (h ▸ Finset.Subset.refl _)
        rw [if_neg hne]
        refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun η _ => ?_
        have hne' : (⟨(u.1.1, η.1), (Finset.mem_powerset.mp η.2).trans
            ((Finset.mem_powerset.mp τ.2).trans u.2)⟩ : PPlusBasis K p) ≠ v := by
          intro h
          have h2 : η.1 = v.1.2 := congrArg (fun z => z.1.2) h
          exact hsub (h2 ▸ (Finset.mem_powerset.mp η.2).trans (Finset.mem_powerset.mp τ.2))
        simp [hne']
    · have hne : u ≠ v := fun h => hf (congrArg (fun z => z.1.1) h)
      rw [if_neg hne]
      refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun η _ => ?_
      have hne' : (⟨(u.1.1, η.1), (Finset.mem_powerset.mp η.2).trans
          ((Finset.mem_powerset.mp τ.2).trans u.2)⟩ : PPlusBasis K p) ≠ v := fun h =>
        hf (congrArg (fun z => z.1.1) h)
      simp [hne']

private lemma JPPlus_dhPPlus {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ)
    (x : PPlusBasis K (p + 1) →₀ ℤ) :
    JPPlus K p (dhPPlus K p x) = dhPPlus K p (JPPlus K (p + 1) x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single u c =>
    have hc : Finsupp.single u c = c • Finsupp.single u (1 : ℤ) := by simp
    rw [hc, map_smul, map_smul, map_smul, map_smul]
    congr 1
    simp only [dhPPlus, JPPlus, Finsupp.linearCombination_single, map_sum, map_smul,
      Finset.smul_sum, smul_smul, one_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun η _ => ?_
    rw [mul_comm]

private noncomputable def ιLevel {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ) :
    (Flag K p →₀ ℤ) →ₗ[ℤ] (PPlusBasis K p →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun f : Flag K p =>
    Finsupp.single ⟨(f, ∅), Finset.empty_subset _⟩ (1 : ℤ)

private noncomputable def πLevel {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ) :
    (PPlusBasis K p →₀ ℤ) →ₗ[ℤ] (PBasis K p →₀ ℤ) := by
  classical
  exact Finsupp.linearCombination ℤ fun x : PPlusBasis K p =>
    if h : x.1.2.Nonempty then
      Finsupp.single ⟨(x.1.1, ⟨x.1.2, mem_faces_of_subset x.2 h⟩), x.2⟩ (1 : ℤ)
    else 0

private noncomputable def sectLevel {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ) :
    (PBasis K p →₀ ℤ) →ₗ[ℤ] (PPlusBasis K p →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x : PBasis K p =>
    Finsupp.single ⟨(x.1.1, x.1.2.1), x.2⟩ (1 : ℤ)

private lemma πLevel_sectLevel {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ)
    (x : PBasis K p →₀ ℤ) :
    πLevel K p (sectLevel K p x) = x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single u c =>
    have hc : Finsupp.single u c = c • Finsupp.single u (1 : ℤ) := by simp
    rw [hc, map_smul, map_smul]
    congr 1
    simp [sectLevel, πLevel, nonempty_of_face u.1.2]

private lemma ιLevel_injective {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ) :
    Function.Injective (ιLevel K p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  ext f
  have hval : (ιLevel K p x) ⟨(f, ∅), Finset.empty_subset _⟩ = 0 := by rw [hx]; rfl
  rw [Finsupp.zero_apply, ← hval]
  clear hx hval
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single g c =>
    have hc : Finsupp.single g c = c • Finsupp.single g (1 : ℤ) := by simp
    rw [hc, map_smul, Finsupp.smul_apply]
    simp only [ιLevel, Finsupp.linearCombination_single, one_smul, smul_eq_mul]
    by_cases hgf : g = f
    · subst hgf; simp
    · have hne : (⟨(g, ∅), Finset.empty_subset _⟩ : PPlusBasis K p) ≠
          ⟨(f, ∅), Finset.empty_subset _⟩ := fun h => hgf (congrArg (fun z => z.1.1) h)
      simp [hgf, hne]

private lemma ker_πLevel_eq_range_ιLevel {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ) :
    LinearMap.ker (πLevel K p) = LinearMap.range (ιLevel K p) := by
  classical
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hx
    have hsplit : ∀ y : PPlusBasis K p →₀ ℤ,
        y - sectLevel K p (πLevel K p y) ∈ LinearMap.range (ιLevel K p) := by
      intro y
      induction y using Finsupp.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add a b ha hb =>
        rw [map_add, map_add, add_sub_add_comm]
        exact Submodule.add_mem _ ha hb
      | single u c =>
        have hc : Finsupp.single u c = c • Finsupp.single u (1 : ℤ) := by simp
        rw [hc, map_smul, map_smul, ← smul_sub]
        refine Submodule.smul_mem _ c ?_
        simp only [πLevel, Finsupp.linearCombination_single, one_smul]
        by_cases hne : u.1.2.Nonempty
        · rw [dif_pos hne]
          simp [sectLevel]
        · rw [dif_neg hne, map_zero, sub_zero]
          have hemp : u.1.2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          refine ⟨Finsupp.single u.1.1 1, ?_⟩
          simp only [ιLevel, Finsupp.linearCombination_single, one_smul]
          congr 1
          exact Subtype.ext (Prod.ext rfl hemp.symm)
    have hmem := hsplit x
    rw [hx, map_zero, sub_zero] at hmem
    exact hmem
  · rintro ⟨a, rfl⟩
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | single f c =>
      have hc : Finsupp.single f c = c • Finsupp.single f (1 : ℤ) := by simp
      rw [hc, map_smul, map_smul]
      simp [ιLevel, πLevel]

private lemma ιLevel_comm_dh {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ)
    (x : Flag K (p + 1) →₀ ℤ) :
    dhPPlus K p (ιLevel K (p + 1) x) = ιLevel K p (dhSign K p x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single f c =>
    have hc : Finsupp.single f c = c • Finsupp.single f (1 : ℤ) := by simp
    rw [hc, map_smul, map_smul, map_smul, map_smul]
    congr 1
    simp [ιLevel, dhPPlus, dhSign]

private lemma ιLevel_comm_J {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ)
    (x : Flag K p →₀ ℤ) :
    JPPlus K p (ιLevel K p x) = ιLevel K p (JSign K p x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single f c =>
    have hc : Finsupp.single f c = c • Finsupp.single f (1 : ℤ) := by simp
    rw [hc, map_smul, map_smul, map_smul, map_smul]
    congr 1
    simp only [ιLevel, JPPlus, JSign, Finsupp.linearCombination_single, one_smul,
      LinearMap.neg_apply, LinearMap.id_apply, map_neg, Finset.powerset_empty]
    have : (∑ η ∈ ({∅} : Finset (Finset V)).attach,
        (-((-1 : ℤ) ^ η.1.card)) •
          Finsupp.single (⟨(f, η.1), (Finset.mem_powerset.mp (Finset.powerset_empty.symm ▸ η.2)).trans (Finset.empty_subset _)⟩ : PPlusBasis K p) (1 : ℤ)) =
        - Finsupp.single (⟨(f, ∅), Finset.empty_subset _⟩ : PPlusBasis K p) (1 : ℤ) := by
      rw [Finset.sum_eq_single ⟨∅, Finset.mem_singleton_self ∅⟩]
      · simp
      · intro η _ hne
        exact (hne (Subtype.ext (Finset.mem_singleton.mp η.2))).elim
      · intro habs; exact (habs (Finset.mem_attach _ _)).elim
    exact this

private lemma πLevel_comm_dh {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ)
    (x : PPlusBasis K (p + 1) →₀ ℤ) :
    dhP K p (πLevel K (p + 1) x) = πLevel K p (dhPPlus K p x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single u c =>
    have hc : Finsupp.single u c = c • Finsupp.single u (1 : ℤ) := by simp
    rw [hc, map_smul, map_smul, map_smul, map_smul]
    congr 1
    simp only [πLevel, dhPPlus, Finsupp.linearCombination_single, one_smul, map_sum, map_smul]
    by_cases hne : u.1.2.Nonempty
    · rw [dif_pos hne]
      simp [dhP, hne]
    · rw [dif_neg hne, map_zero]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hne]

private lemma πLevel_comm_J {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ)
    (x : PPlusBasis K p →₀ ℤ) :
    JP K p (πLevel K p x) = πLevel K p (JPPlus K p x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single u c =>
    have hc : Finsupp.single u c = c • Finsupp.single u (1 : ℤ) := by simp
    rw [hc, map_smul, map_smul, map_smul, map_smul]
    congr 1
    simp only [πLevel, JPPlus, Finsupp.linearCombination_single, one_smul, map_sum, map_smul]
    by_cases hne : u.1.2.Nonempty
    · rw [dif_pos hne]
      simp only [JP, Finsupp.linearCombination_single, one_smul]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not u.1.2.powerset.attach (fun η => η.1.Nonempty)]
      have hzero : ∑ η ∈ u.1.2.powerset.attach.filter (fun η => ¬ η.1.Nonempty),
          (-((-1 : ℤ) ^ η.1.card)) •
            (if h : η.1.Nonempty then
              Finsupp.single (⟨(u.1.1, ⟨η.1, mem_faces_of_subset ((Finset.mem_powerset.mp η.2).trans u.2) h⟩),
                (Finset.mem_powerset.mp η.2).trans u.2⟩ : PBasis K p) (1 : ℤ)
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun η hη => ?_
        rw [Finset.mem_filter] at hη
        simp [hη.2]
      rw [hzero, add_zero]
      refine Finset.sum_nbij
        (fun η =>
          if h : η.1.Nonempty then
            ⟨⟨η.1, mem_faces_of_subset ((Finset.mem_powerset.mp η.2).trans u.2) h⟩,
              Finset.mem_subtype.mpr η.2⟩
          else
            ⟨⟨u.1.2, mem_faces_of_subset u.2 hne⟩,
              Finset.mem_subtype.mpr (Finset.mem_powerset.mpr (Finset.Subset.refl _))⟩)
        ?_ ?_ ?_ ?_
      · intro η _; exact Finset.mem_attach _ _
      · intro η₁ hη₁ η₂ hη₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hη₁ hη₂
        dsimp only at heq
        rw [dif_pos hη₁.2, dif_pos hη₂.2] at heq
        exact Subtype.ext (congrArg (fun z => z.1.1) heq)
      · intro τ _
        have hτsub : τ.1.1 ⊆ u.1.2 := Finset.mem_powerset.mp (Finset.mem_subtype.mp τ.2)
        have hτne : τ.1.1.Nonempty := nonempty_of_face τ.1
        refine ⟨⟨τ.1.1, Finset.mem_powerset.mpr hτsub⟩, ?_, ?_⟩
        · simp [hτne]
        · dsimp only
          rw [dif_pos hτne]
      · intro η hη
        rw [Finset.mem_filter] at hη
        rw [dif_pos hη.2, dif_pos hη.2, neg_one_pow_card_sub_one hη.2]
    · rw [dif_neg hne, map_zero]
      have hemp : u.1.2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      symm
      refine Finset.sum_eq_zero fun η _ => ?_
      have hη : η.1 = ∅ := Finset.subset_empty.mp (hemp ▸ Finset.mem_powerset.mp η.2)
      simp [hη]

private lemma JP_JP {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ)
    (x : PBasis K p →₀ ℤ) :
    JP K p (JP K p x) = x := by
  have hx := (πLevel_sectLevel K p x).symm
  rw [hx, πLevel_comm_J, πLevel_comm_J, JPPlus_JPPlus]

private lemma JP_dhP {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ)
    (x : PBasis K (p + 1) →₀ ℤ) :
    JP K p (dhP K p x) = dhP K p (JP K (p + 1) x) := by
  have hx := (πLevel_sectLevel K (p + 1) x).symm
  rw [hx, πLevel_comm_dh, πLevel_comm_J, πLevel_comm_J, πLevel_comm_dh, JPPlus_dhPPlus]

-- Contracting homotopy on PPlusBasis K p
private noncomputable def pickV {V : Type} {K : AbstractSimplicialComplex V} {p : ℕ}
    (f : Flag K p) : V :=
  (nonempty_of_face f.bot).choose

private lemma pickV_mem {V : Type} {K : AbstractSimplicialComplex V} {p : ℕ}
    (f : Flag K p) : pickV f ∈ f.bot.1 :=
  (nonempty_of_face f.bot).choose_spec

private noncomputable def tPPlus {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ) :
    (PPlusBasis K p →₀ ℤ) →ₗ[ℤ] (PPlusBasis K p →₀ ℤ) := by
  classical
  exact Finsupp.linearCombination ℤ fun x : PPlusBasis K p =>
    if pickV x.1.1 ∈ x.1.2 then 0
    else Finsupp.single ⟨(x.1.1, insert (pickV x.1.1) x.1.2),
      Finset.insert_subset (pickV_mem x.1.1) x.2⟩ (1 : ℤ)

private noncomputable def sPPlus {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ) :
    (PPlusBasis K p →₀ ℤ) →ₗ[ℤ] (PPlusBasis K p →₀ ℤ) := by
  classical
  exact Finsupp.linearCombination ℤ fun x : PPlusBasis K p =>
    if pickV x.1.1 ∈ x.1.2 then 0
    else tPPlus K p (JPPlus K p (Finsupp.single x (1 : ℤ)))

private lemma JPPlus_insert_pickV {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ)
    (x : PPlusBasis K p) (hv : pickV x.1.1 ∉ x.1.2) :
    open Classical in
    JPPlus K p (Finsupp.single ⟨(x.1.1, insert (pickV x.1.1) x.1.2),
      Finset.insert_subset (pickV_mem x.1.1) x.2⟩ (1 : ℤ)) =
      JPPlus K p (Finsupp.single x (1 : ℤ)) - tPPlus K p (JPPlus K p (Finsupp.single x (1 : ℤ))) := by
  classical
  simp only [JPPlus, Finsupp.linearCombination_single, one_smul, map_sum, map_smul]
  have hL : (∑ η ∈ (insert (pickV x.1.1) x.1.2).powerset.attach,
      (-((-1 : ℤ) ^ η.1.card)) •
        Finsupp.single (⟨(x.1.1, η.1), (Finset.mem_powerset.mp η.2).trans (Finset.insert_subset (pickV_mem x.1.1) x.2)⟩ : PPlusBasis K p) (1 : ℤ)) =
      ∑ η ∈ (insert (pickV x.1.1) x.1.2).powerset,
        if h : η ⊆ x.1.1.bot.1 then (-((-1 : ℤ) ^ η.card)) • Finsupp.single (⟨(x.1.1, η), h⟩ : PPlusBasis K p) (1 : ℤ) else 0 := by
    rw [← Finset.sum_attach (insert (pickV x.1.1) x.1.2).powerset]
    refine Finset.sum_congr rfl fun η _ => ?_
    have hsub : η.1 ⊆ x.1.1.bot.1 :=
      (Finset.mem_powerset.mp η.2).trans (Finset.insert_subset (pickV_mem x.1.1) x.2)
    rw [dif_pos hsub]
  rw [hL, Finset.powerset_insert, Finset.sum_union]
  · have hA : (∑ η ∈ x.1.2.powerset,
        if h : η ⊆ x.1.1.bot.1 then (-((-1 : ℤ) ^ η.card)) • Finsupp.single (⟨(x.1.1, η), h⟩ : PPlusBasis K p) (1 : ℤ) else 0) =
        ∑ η ∈ x.1.2.powerset.attach,
          (-((-1 : ℤ) ^ η.1.card)) •
            Finsupp.single (⟨(x.1.1, η.1), (Finset.mem_powerset.mp η.2).trans x.2⟩ : PPlusBasis K p) (1 : ℤ) := by
      rw [← Finset.sum_attach x.1.2.powerset]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [dif_pos ((Finset.mem_powerset.mp η.2).trans x.2)]
    have hB : (∑ η ∈ x.1.2.powerset.image (insert (pickV x.1.1)),
        if h : η ⊆ x.1.1.bot.1 then (-((-1 : ℤ) ^ η.card)) • Finsupp.single (⟨(x.1.1, η), h⟩ : PPlusBasis K p) (1 : ℤ) else 0) =
        - ∑ η ∈ x.1.2.powerset.attach,
          (-((-1 : ℤ) ^ η.1.card)) •
            tPPlus K p (Finsupp.single (⟨(x.1.1, η.1), (Finset.mem_powerset.mp η.2).trans x.2⟩ : PPlusBasis K p) (1 : ℤ)) := by
      rw [Finset.sum_image]
      · rw [← Finset.sum_neg_distrib, ← Finset.sum_attach x.1.2.powerset]
        refine Finset.sum_congr rfl fun η _ => ?_
        have hnot : pickV x.1.1 ∉ η.1 := fun h => hv (Finset.mem_powerset.mp η.2 h)
        have hsub : insert (pickV x.1.1) η.1 ⊆ x.1.1.bot.1 :=
          Finset.insert_subset (pickV_mem x.1.1) ((Finset.mem_powerset.mp η.2).trans x.2)
        rw [dif_pos hsub, Finset.card_insert_of_notMem hnot]
        simp only [tPPlus, Finsupp.linearCombination_single, one_smul, if_neg hnot]
        rw [pow_succ, ← neg_smul]
        congr 1
        ring
      · intro s₁ hs₁ s₂ hs₂ heq
        have h1 : pickV x.1.1 ∉ s₁ := fun h => hv (Finset.mem_powerset.mp hs₁ h)
        have h2 : pickV x.1.1 ∉ s₂ := fun h => hv (Finset.mem_powerset.mp hs₂ h)
        have := congrArg (fun u => u.erase (pickV x.1.1)) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [hA, hB, sub_eq_add_neg]
  · rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rcases Finset.mem_image.mp hs₂ with ⟨t, _, rfl⟩
    exact hv (Finset.mem_powerset.mp hs₁ (Finset.mem_insert_self _ _))

private lemma sPPlus_tPPlus {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ)
    (y : PPlusBasis K p →₀ ℤ) :
    sPPlus K p (tPPlus K p y) = 0 := by
  classical
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single u c =>
    have hc : Finsupp.single u c = c • Finsupp.single u (1 : ℤ) := by simp
    rw [hc, map_smul, map_smul]
    simp only [tPPlus, Finsupp.linearCombination_single, one_smul]
    split_ifs with hv
    · simp
    · simp [sPPlus]

private lemma sPPlus_JPPlus_notMem {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ)
    (x : PPlusBasis K p) (hv : pickV x.1.1 ∉ x.1.2) :
    sPPlus K p (JPPlus K p (Finsupp.single x (1 : ℤ))) = tPPlus K p (Finsupp.single x (1 : ℤ)) := by
  classical
  have heq : sPPlus K p (JPPlus K p (Finsupp.single x (1 : ℤ))) =
      tPPlus K p (JPPlus K p (JPPlus K p (Finsupp.single x (1 : ℤ)))) := by
    conv_lhs =>
      rw [JPPlus, Finsupp.linearCombination_single, one_smul, map_sum]
    conv_rhs =>
      rw [JPPlus, Finsupp.linearCombination_single, one_smul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    have hnot : pickV x.1.1 ∉ η.1 := fun h => hv (Finset.mem_powerset.mp η.2 h)
    rw [map_smul, map_smul, map_smul]
    congr 1
    simp only [sPPlus, Finsupp.linearCombination_single, one_smul, if_neg hnot]
    simp only [JPPlus, Finsupp.linearCombination_single, one_smul]
  rw [heq, JPPlus_JPPlus]

private lemma JPPlus_sPPlus_add {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ)
    (y : PPlusBasis K p →₀ ℤ) :
    JPPlus K p (sPPlus K p y) + sPPlus K p (JPPlus K p y) = y := by
  classical
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add]
    calc JPPlus K p (sPPlus K p a) + JPPlus K p (sPPlus K p b) +
          (sPPlus K p (JPPlus K p a) + sPPlus K p (JPPlus K p b))
        = (JPPlus K p (sPPlus K p a) + sPPlus K p (JPPlus K p a)) +
          (JPPlus K p (sPPlus K p b) + sPPlus K p (JPPlus K p b)) := by abel
      _ = a + b := by rw [ha, hb]
  | single x c =>
    have hc : Finsupp.single x c = c • Finsupp.single x (1 : ℤ) := by simp
    rw [hc, map_smul, map_smul, map_smul, map_smul, ← smul_add]
    congr 1
    by_cases hv : pickV x.1.1 ∈ x.1.2
    · have hs0 : sPPlus K p (Finsupp.single x (1 : ℤ)) = 0 := by
        simp [sPPlus, hv]
      rw [hs0, map_zero, zero_add]
      let x' : PPlusBasis K p := ⟨(x.1.1, x.1.2.erase (pickV x.1.1)),
        (Finset.erase_subset _ _).trans x.2⟩
      have hv' : pickV x'.1.1 ∉ x'.1.2 := Finset.notMem_erase _ _
      have hx : x = ⟨(x'.1.1, insert (pickV x'.1.1) x'.1.2),
          Finset.insert_subset (pickV_mem x'.1.1) x'.2⟩ :=
        Subtype.ext (Prod.ext rfl (Finset.insert_erase hv).symm)
      conv_lhs => rw [hx]
      rw [JPPlus_insert_pickV K p x' hv', map_sub, sPPlus_tPPlus, sub_zero,
        sPPlus_JPPlus_notMem K p x' hv']
      simp only [tPPlus, Finsupp.linearCombination_single, one_smul, if_neg hv']
      rw [← hx]
    · have hs : sPPlus K p (Finsupp.single x (1 : ℤ)) =
          tPPlus K p (JPPlus K p (Finsupp.single x (1 : ℤ))) := by
        simp [sPPlus, hv]
      rw [hs, sPPlus_JPPlus_notMem K p x hv]
      have hJ : JPPlus K p (tPPlus K p (JPPlus K p (Finsupp.single x (1 : ℤ)))) =
          JPPlus K p (JPPlus K p (Finsupp.single x (1 : ℤ))) -
            tPPlus K p (JPPlus K p (JPPlus K p (Finsupp.single x (1 : ℤ)))) := by
        have hinner : ∀ η ∈ x.1.2.powerset.attach,
            JPPlus K p (tPPlus K p (Finsupp.single
              (⟨(x.1.1, η.1), (Finset.mem_powerset.mp η.2).trans x.2⟩ : PPlusBasis K p) (1 : ℤ))) =
              JPPlus K p (Finsupp.single
                (⟨(x.1.1, η.1), (Finset.mem_powerset.mp η.2).trans x.2⟩ : PPlusBasis K p) (1 : ℤ)) -
              tPPlus K p (JPPlus K p (Finsupp.single
                (⟨(x.1.1, η.1), (Finset.mem_powerset.mp η.2).trans x.2⟩ : PPlusBasis K p) (1 : ℤ))) := by
          intro η _
          have hnot : pickV x.1.1 ∉ η.1 := fun h => hv (Finset.mem_powerset.mp η.2 h)
          simp only [tPPlus, Finsupp.linearCombination_single, one_smul, if_neg hnot]
          exact JPPlus_insert_pickV K p ⟨(x.1.1, η.1), (Finset.mem_powerset.mp η.2).trans x.2⟩ hnot
        have hExpand : JPPlus K p (Finsupp.single x (1 : ℤ)) =
            ∑ η ∈ x.1.2.powerset.attach, (-((-1 : ℤ) ^ η.1.card)) •
              Finsupp.single (⟨(x.1.1, η.1), (Finset.mem_powerset.mp η.2).trans x.2⟩ : PPlusBasis K p) (1 : ℤ) := by
          simp [JPPlus]
        rw [hExpand, map_sum, map_sum, map_sum, map_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun η hη => ?_
        rw [map_smul, map_smul, map_smul, map_smul, ← smul_sub, hinner η hη]
      rw [hJ, JPPlus_JPPlus, sub_add_cancel]

private lemma totPPlus_exact {V : Type} (K : AbstractSimplicialComplex V) (b : Bool)
    (z : TotPPlus K) (hz : dTot (dhPPlus K) (JPPlus K) b z = 0) :
    ∃ w : TotPPlus K, dTot (dhPPlus K) (JPPlus K) (!b) w = z := by
  classical
  have hex : ∀ N : ℕ, ∀ z : TotPPlus K, (∀ p ≥ N, z p = 0) →
      dTot (dhPPlus K) (JPPlus K) b z = 0 →
      ∃ w : TotPPlus K, dTot (dhPPlus K) (JPPlus K) (!b) w = z := by
    intro N
    induction N with
    | zero =>
      intro z h0 _
      refine ⟨0, ?_⟩
      refine DFinsupp.ext fun p => ?_
      rw [map_zero, DirectSum.zero_apply, h0 p (Nat.zero_le p)]
    | succ N ih =>
      intro z hbound hdz
      have hvN : ((-1 : ℤ) ^ N) • z N + sgn b • JPPlus K N (z N) = 0 := by
        have h1 := congrArg (fun u => u N) hdz
        rw [dTot_apply, DirectSum.zero_apply, hbound (N + 1) (le_refl _), map_zero, zero_add] at h1
        exact h1
      have hJ : JPPlus K N (z N) = (-((-1 : ℤ) ^ N * sgn b)) • z N := by
        have h1 : sgn b • JPPlus K N (z N) = -(((-1 : ℤ) ^ N) • z N) :=
          eq_neg_of_add_eq_zero_right hvN
        have h2 := congrArg (fun u => sgn b • u) h1
        simp only [smul_smul, sgn_mul_self, one_smul, smul_neg] at h2
        rw [h2, ← neg_smul, mul_comm]
      let uN : PPlusBasis K N →₀ ℤ := (-sgn b) • sPPlus K N (z N)
      have hvu : ((-1 : ℤ) ^ N) • uN + sgn (!b) • JPPlus K N uN = z N := by
        simp only [uN, map_smul, sgn_not, smul_smul]
        have hJS := JPPlus_sPPlus_add K N (z N)
        have hJeq : JPPlus K N (sPPlus K N (z N)) = z N - sPPlus K N (JPPlus K N (z N)) :=
          eq_sub_of_add_eq hJS
        rw [hJeq, hJ, map_smul, smul_sub, smul_smul]
        have h1 : -sgn b * -sgn b = 1 := by rw [neg_mul_neg, sgn_mul_self]
        have h3 : (-1 : ℤ) ^ N * -sgn b = -((-1 : ℤ) ^ N * sgn b) := by ring
        rw [h1, one_smul, one_mul, h3]
        abel
      let w₁ : TotPPlus K := DirectSum.of (fun p => PPlusBasis K p →₀ ℤ) N uN
      let z' : TotPPlus K := z - dTot (dhPPlus K) (JPPlus K) (!b) w₁
      have hz'_bound : ∀ p ≥ N, z' p = 0 := by
        intro p hp
        simp only [z', DirectSum.sub_apply, dTot_apply, w₁]
        by_cases hpN : p = N
        · rcases hpN with rfl
          rw [ds_of_ne _ (by omega : p ≠ p + 1), map_zero, zero_add, ds_of_same, hvu, sub_self]
        · have hgt : N + 1 ≤ p := by omega
          rw [hbound p hgt, ds_of_ne _ (by omega : N ≠ p + 1), map_zero, zero_add,
            ds_of_ne _ (by omega : N ≠ p), smul_zero, map_zero, smul_zero, add_zero, sub_self]
      have hz'_dz : dTot (dhPPlus K) (JPPlus K) b z' = 0 := by
        simp only [z', map_sub, hdz, zero_sub, neg_eq_zero]
        exact dTot_comp_dTot' (dhPPlus K) (JPPlus K) (dhPPlus_dhPPlus K)
          (JPPlus_JPPlus K) (JPPlus_dhPPlus K) b w₁
      obtain ⟨w', hw'⟩ := ih z' hz'_bound hz'_dz
      refine ⟨w' + w₁, ?_⟩
      rw [map_add, hw']
      simp [z']
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ p ≥ N, z p = 0 := by
    refine ⟨(z.support.sup id) + 1, fun p hp => ?_⟩
    by_contra hne
    have hmem : p ∈ z.support := DFinsupp.mem_support_iff.mpr hne
    have hle : p ≤ z.support.sup id := Finset.le_sup (f := id) hmem
    omega
  exact hex N z hN hz

private noncomputable def totP_equiv_totSign {V : Type} (K : AbstractSimplicialComplex V) (b : Bool) :
    H2 (dTot (dhP K) (JP K) b) (dTot (dhP K) (JP K) (!b)) ≃+
      H2 (dTot (dhSign K) (JSign K) (!b)) (dTot (dhSign K) (JSign K) b) := by
  refine connectingEquiv
    (dB0 := dTot (dhPPlus K) (JPPlus K) b) (dB1 := dTot (dhPPlus K) (JPPlus K) (!b))
    (mapTot (ιLevel K)) (mapTot (πLevel K)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x y hxy
    refine DFinsupp.ext fun p => ?_
    exact ιLevel_injective K p (by simpa [mapTot_apply] using congrArg (fun u => u p) hxy)
  · intro z
    refine ⟨mapTot (sectLevel K) z, ?_⟩
    refine DFinsupp.ext fun p => ?_
    rw [mapTot_apply, mapTot_apply, πLevel_sectLevel]
  · ext z
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hz
      have hcomp : ∀ p, ∃ a : Flag K p →₀ ℤ, ιLevel K p a = z p := by
        intro p
        have hp : z p ∈ LinearMap.ker (πLevel K p) := by
          rw [LinearMap.mem_ker, ← mapTot_apply, hz, DirectSum.zero_apply]
        rw [ker_πLevel_eq_range_ιLevel] at hp
        exact hp
      classical
      let aTot : TotSign K :=
        ∑ p ∈ z.support, DirectSum.of (fun q => Flag K q →₀ ℤ) p (hcomp p).choose
      refine ⟨aTot, ?_⟩
      refine DFinsupp.ext fun p => ?_
      rw [mapTot_apply]
      have ha : aTot p = if p ∈ z.support then (hcomp p).choose else 0 := by
        dsimp only [aTot]
        rw [ds_finsetSum_apply]
        by_cases hp : p ∈ z.support
        · rw [if_pos hp, Finset.sum_eq_single p]
          · exact ds_of_same p _
          · intro q _ hqp; exact ds_of_ne _ hqp
          · intro habs; exact (habs hp).elim
        · rw [if_neg hp]
          refine Finset.sum_eq_zero fun q hq => ?_
          have hqp : q ≠ p := fun h => hp (h ▸ hq)
          exact ds_of_ne _ hqp
      rw [ha]
      by_cases hp : p ∈ z.support
      · rw [if_pos hp]; exact (hcomp p).choose_spec
      · rw [if_neg hp, map_zero]
        exact (DFinsupp.notMem_support_iff.mp hp).symm
    · rintro ⟨a, rfl⟩
      refine DFinsupp.ext fun p => ?_
      rw [mapTot_apply, mapTot_apply, DirectSum.zero_apply]
      have : ιLevel K p (a p) ∈ LinearMap.ker (πLevel K p) := by
        rw [ker_πLevel_eq_range_ιLevel]; exact ⟨a p, rfl⟩
      exact this
  · intro a
    exact mapTot_comm_dTot (dhSign K) (JSign K) (dhPPlus K) (JPPlus K) (ιLevel K)
      (ιLevel_comm_dh K) (ιLevel_comm_J K) b a
  · intro a
    exact mapTot_comm_dTot (dhSign K) (JSign K) (dhPPlus K) (JPPlus K) (ιLevel K)
      (ιLevel_comm_dh K) (ιLevel_comm_J K) (!b) a
  · intro x
    exact mapTot_comm_dTot (dhPPlus K) (JPPlus K) (dhP K) (JP K) (πLevel K)
      (πLevel_comm_dh K) (πLevel_comm_J K) b x
  · intro x
    exact mapTot_comm_dTot (dhPPlus K) (JPPlus K) (dhP K) (JP K) (πLevel K)
      (πLevel_comm_dh K) (πLevel_comm_J K) (!b) x
  · intro x
    exact dTot_comp_dTot' (dhPPlus K) (JPPlus K) (dhPPlus_dhPPlus K) (JPPlus_JPPlus K)
      (JPPlus_dhPPlus K) b x
  · intro x
    exact dTot_comp_dTot (dhPPlus K) (JPPlus K) (dhPPlus_dhPPlus K) (JPPlus_JPPlus K)
      (JPPlus_dhPPlus K) b x
  · intro x hx
    exact totPPlus_exact K b x hx
  · intro x hx
    obtain ⟨w, hw⟩ := totPPlus_exact K (!b) x hx
    cases b <;> exact ⟨w, hw⟩

/-! ### Section 5: Step B (Augmentation `ε : Tot(P) → P(K)` is a Quasi-Isomorphism) -/

private noncomputable def dPer {V : Type} (K : AbstractSimplicialComplex V) (b : Bool) :
    (K.faces →₀ ℤ) →ₗ[ℤ] (K.faces →₀ ℤ) :=
  LinearMap.id + sgn b • I K

private lemma dPer_false {V : Type} (K : AbstractSimplicialComplex V) :
    dPer K false = dMinus K := by
  ext σ τ
  simp [dPer, dMinus, sgn, sub_eq_add_neg]

private lemma dPer_true {V : Type} (K : AbstractSimplicialComplex V) :
    dPer K true = dPlus K := by
  ext σ τ
  simp [dPer, dPlus, sgn]

private noncomputable def eps0 {V : Type} (K : AbstractSimplicialComplex V) :
    (PBasis K 0 →₀ ℤ) →ₗ[ℤ] (K.faces →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x : PBasis K 0 => Finsupp.single x.1.2 (1 : ℤ)

private noncomputable def epsTot {V : Type} (K : AbstractSimplicialComplex V) :
    TotP K →ₗ[ℤ] (K.faces →₀ ℤ) :=
  (eps0 K).comp (DirectSum.component ℤ ℕ (fun p => PBasis K p →₀ ℤ) 0)

private lemma epsTot_apply {V : Type} (K : AbstractSimplicialComplex V) (z : TotP K) :
    epsTot K z = eps0 K (z 0) := rfl

private lemma eps0_dhP0 {V : Type} (K : AbstractSimplicialComplex V) (x : PBasis K 1 →₀ ℤ) :
    eps0 K (dhP K 0 x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single u c =>
    have hc : Finsupp.single u c = c • Finsupp.single u (1 : ℤ) := by simp
    rw [hc, map_smul, map_smul]
    simp [dhP, eps0, Fin.sum_univ_two]

private lemma eps0_JP0 {V : Type} (K : AbstractSimplicialComplex V) (x : PBasis K 0 →₀ ℤ) :
    eps0 K (JP K 0 x) = I K (eps0 K x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single u c =>
    have hc : Finsupp.single u c = c • Finsupp.single u (1 : ℤ) := by simp
    rw [hc, map_smul, map_smul, map_smul, map_smul]
    congr 1
    simp only [JP, eps0, Finsupp.linearCombination_single, one_smul, map_sum, map_smul, I_single]
    rw [← Finset.sum_attach (u.1.2.1.powerset.subtype (· ∈ K.faces))]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma epsTot_comm_dTot {V : Type} (K : AbstractSimplicialComplex V) (b : Bool) (z : TotP K) :
    dPer K b (epsTot K z) = epsTot K (dTot (dhP K) (JP K) b z) := by
  rw [epsTot_apply, epsTot_apply, dTot_apply]
  simp only [dPer, pow_zero, one_smul, map_add, map_smul, eps0_dhP0, zero_add, eps0_JP0,
    LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply]

private lemma epsTot_surjective {V : Type} (K : AbstractSimplicialComplex V) :
    Function.Surjective (epsTot K) := by
  intro y
  let lift : (K.faces →₀ ℤ) →ₗ[ℤ] (PBasis K 0 →₀ ℤ) :=
    Finsupp.linearCombination ℤ fun τ : K.faces =>
      Finsupp.single ⟨(Flag.flag0 τ, τ), Finset.Subset.refl _⟩ (1 : ℤ)
  refine ⟨DirectSum.of (fun p => PBasis K p →₀ ℤ) 0 (lift y), ?_⟩
  rw [epsTot_apply, ds_of_same]
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single τ c =>
    have hc : Finsupp.single τ c = c • Finsupp.single τ (1 : ℤ) := by simp
    rw [hc, map_smul, map_smul]
    simp [lift, eps0]

-- Horizontal contracting homotopy hP on PBasis K p
private noncomputable def hP {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ) :
    (PBasis K p →₀ ℤ) →ₗ[ℤ] (PBasis K (p + 1) →₀ ℤ) := by
  classical
  exact Finsupp.linearCombination ℤ fun x : PBasis K p =>
    if h : x.1.2.1 ⊂ x.1.1.bot.1 then
      Finsupp.single ⟨(x.1.1.prepend x.1.2 h, x.1.2), by simp [Flag.bot, Flag.prepend]⟩ (1 : ℤ)
    else 0

private lemma dhP_hP_zero {V : Type} (K : AbstractSimplicialComplex V) (x : PBasis K 0 →₀ ℤ)
    (hx : eps0 K x = 0) :
    dhP K 0 (hP K 0 x) = x := by
  classical
  let diag : (K.faces →₀ ℤ) →ₗ[ℤ] (PBasis K 0 →₀ ℤ) :=
    Finsupp.linearCombination ℤ fun τ : K.faces =>
      Finsupp.single ⟨(Flag.flag0 τ, τ), Finset.Subset.refl _⟩ (1 : ℤ)
  have hgen : ∀ y : PBasis K 0 →₀ ℤ, dhP K 0 (hP K 0 y) = y - diag (eps0 K y) := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]; abel
    | single u c =>
      have hc : Finsupp.single u c = c • Finsupp.single u (1 : ℤ) := by simp
      rw [hc, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
      congr 1
      simp only [hP, eps0, diag, Finsupp.linearCombination_single, one_smul]
      by_cases hlt : u.1.2.1 ⊂ u.1.1.bot.1
      · rw [dif_pos hlt]
        simp only [dhP, Finsupp.linearCombination_single, one_smul]
        rw [Fin.sum_univ_two]
        simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
        have hf0 : (u.1.1.prepend u.1.2 hlt).face 0 = u.1.1 := Flag.prepend_face_zero u.1.2 u.1.1 hlt
        have hf1 : (u.1.1.prepend u.1.2 hlt).face 1 = Flag.flag0 u.1.2 := by
          apply Flag.ext
          intro i
          have hi : i = 0 := Fin.eq_zero i
          subst hi
          simp [Flag.face, Flag.prepend, Flag.flag0, Fin.succAbove]
        have hsub0 : u.1.2.1 ⊆ ((u.1.1.prepend u.1.2 hlt).face 0).bot.1 := by
          rw [hf0]; exact u.2
        have hsub1 : u.1.2.1 ⊆ ((u.1.1.prepend u.1.2 hlt).face 1).bot.1 := by
          rw [hf1]; exact Finset.Subset.refl _
        have h1 : (⟨((u.1.1.prepend u.1.2 hlt).face 0, u.1.2), hsub0⟩ : PBasis K 0) = u :=
          Subtype.ext (Prod.ext hf0 rfl)
        have h2 : (⟨((u.1.1.prepend u.1.2 hlt).face 1, u.1.2), hsub1⟩ : PBasis K 0) =
            ⟨(Flag.flag0 u.1.2, u.1.2), Finset.Subset.refl _⟩ :=
          Subtype.ext (Prod.ext hf1 rfl)
        rw [h1, h2, sub_eq_add_neg]
      · rw [dif_neg hlt, map_zero]
        have heq : u.1.2 = u.1.1.bot := Subtype.ext ((lt_or_eq_of_le u.2).resolve_left hlt)
        have hflag : u.1.1 = Flag.flag0 u.1.2 := by
          apply Flag.ext
          intro i
          have hi : i = 0 := Fin.eq_zero i
          subst hi
          exact heq.symm
        have hu : u = ⟨(Flag.flag0 u.1.2, u.1.2), Finset.Subset.refl _⟩ :=
          Subtype.ext (Prod.ext hflag rfl)
        rw [← hu, sub_self]
  rw [hgen x, hx, map_zero, sub_zero]

private lemma dhP_hP_succ {V : Type} (K : AbstractSimplicialComplex V) (p : ℕ)
    (x : PBasis K (p + 1) →₀ ℤ) :
    dhP K (p + 1) (hP K (p + 1) x) + hP K p (dhP K p x) = x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add]
    calc dhP K (p + 1) (hP K (p + 1) a) + dhP K (p + 1) (hP K (p + 1) b) +
          (hP K p (dhP K p a) + hP K p (dhP K p b))
        = (dhP K (p + 1) (hP K (p + 1) a) + hP K p (dhP K p a)) +
          (dhP K (p + 1) (hP K (p + 1) b) + hP K p (dhP K p b)) := by abel
      _ = a + b := by rw [ha, hb]
  | single u c =>
    have hc : Finsupp.single u c = c • Finsupp.single u (1 : ℤ) := by simp
    rw [hc, map_smul, map_smul, map_smul, map_smul, ← smul_add]
    congr 1
    by_cases hlt : u.1.2.1 ⊂ u.1.1.bot.1
    · have h1 : dhP K (p + 1) (hP K (p + 1) (Finsupp.single u (1 : ℤ))) =
          Finsupp.single u (1 : ℤ) +
            ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j.1 + 1)) •
              Finsupp.single
                (⟨((u.1.1.face j).prepend u.1.2 (lt_of_lt_of_le hlt (u.1.1.bot_subset_face_bot j)), u.1.2),
                  by simp [Flag.bot, Flag.prepend]⟩ : PBasis K (p + 1)) (1 : ℤ) := by
        simp only [hP, Finsupp.linearCombination_single, one_smul, dif_pos hlt, dhP]
        rw [Fin.sum_univ_succ]
        congr 1
        · simp only [Fin.val_zero, pow_zero, one_smul]
          congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Fin.val_succ]
          congr 2
          exact Subtype.ext (Prod.ext (Flag.prepend_face_succ u.1.2 u.1.1 hlt j) rfl)
      have h2 : hP K p (dhP K p (Finsupp.single u (1 : ℤ))) =
          ∑ j : Fin (p + 2), ((-1 : ℤ) ^ j.1) •
            Finsupp.single
              (⟨((u.1.1.face j).prepend u.1.2 (lt_of_lt_of_le hlt (u.1.1.bot_subset_face_bot j)), u.1.2),
                by simp [Flag.bot, Flag.prepend]⟩ : PBasis K (p + 1)) (1 : ℤ) := by
        simp only [dhP, Finsupp.linearCombination_single, one_smul, map_sum, map_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hltj : u.1.2.1 ⊂ (u.1.1.face j).bot.1 :=
          lt_of_lt_of_le hlt (u.1.1.bot_subset_face_bot j)
        simp only [hP, Finsupp.linearCombination_single, one_smul, dif_pos hltj]
      rw [h1, h2, add_assoc]
      have hcancel : (∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j.1 + 1)) •
          Finsupp.single
            (⟨((u.1.1.face j).prepend u.1.2 (lt_of_lt_of_le hlt (u.1.1.bot_subset_face_bot j)), u.1.2),
              by simp [Flag.bot, Flag.prepend]⟩ : PBasis K (p + 1)) (1 : ℤ)) +
        (∑ j : Fin (p + 2), ((-1 : ℤ) ^ j.1) •
          Finsupp.single
            (⟨((u.1.1.face j).prepend u.1.2 (lt_of_lt_of_le hlt (u.1.1.bot_subset_face_bot j)), u.1.2),
              by simp [Flag.bot, Flag.prepend]⟩ : PBasis K (p + 1)) (1 : ℤ)) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
      rw [hcancel, add_zero]
    · have heq : u.1.2 = u.1.1.bot := Subtype.ext ((lt_or_eq_of_le u.2).resolve_left hlt)
      have h1 : dhP K (p + 1) (hP K (p + 1) (Finsupp.single u (1 : ℤ))) = 0 := by
        simp only [hP, Finsupp.linearCombination_single, one_smul, dif_neg hlt, map_zero]
      rw [h1, zero_add]
      simp only [dhP, Finsupp.linearCombination_single, one_smul, map_sum, map_smul]
      rw [Fin.sum_univ_succ]
      have hfirst : ((-1 : ℤ) ^ (0 : Fin (p + 2)).1) •
          hP K p (Finsupp.single (⟨(u.1.1.face 0, u.1.2), u.2.trans (u.1.1.bot_subset_face_bot 0)⟩ : PBasis K p) (1 : ℤ)) =
          Finsupp.single u (1 : ℤ) := by
        have hlt0 : u.1.2.1 ⊂ (u.1.1.face 0).bot.1 := by
          rw [heq]
          exact u.1.1.strictMono (Fin.lt_def.mpr (by simp [Fin.succAbove]))
        simp only [Fin.val_zero, pow_zero, one_smul, hP, Finsupp.linearCombination_single,
          dif_pos hlt0]
        congr 1
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        have hprep : (u.1.1.face 0).prepend u.1.2 hlt0 =
            (u.1.1.face 0).prepend u.1.1.bot (u.1.1.strictMono (Fin.lt_def.mpr (by simp [Fin.succAbove]))) := by
          apply Flag.ext
          intro i
          simp only [Flag.prepend]
          split_ifs
          · exact heq
          · rfl
        change (u.1.1.face 0).prepend u.1.2 hlt0 = u.1.1
        rw [hprep, Flag.prepend_face_zero_self]
      have hrest : ∑ j : Fin (p + 1), ((-1 : ℤ) ^ j.succ.1) •
          hP K p (Finsupp.single (⟨(u.1.1.face j.succ, u.1.2), u.2.trans (u.1.1.bot_subset_face_bot j.succ)⟩ : PBasis K p) (1 : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hbot : (u.1.1.face j.succ).bot = u.1.1.bot := by
          simp [Flag.bot, Flag.face, Fin.succAbove]
        have hnot : ¬ u.1.2.1 ⊂ (u.1.1.face j.succ).bot.1 := by
          rw [hbot, heq]
          exact lt_irrefl _
        simp only [hP, Finsupp.linearCombination_single, dif_neg hnot, smul_zero]
      rw [hfirst, hrest, add_zero]

private def topCardBound {V : Type} {K : AbstractSimplicialComplex V} (z : TotP K) (M : ℕ) : Prop :=
  ∀ p : ℕ, ∀ u ∈ (z p).support, u.1.1.top.1.card ≤ M

private lemma hP_preserves_topCard {V : Type} (K : AbstractSimplicialComplex V) (p M : ℕ)
    (x : PBasis K p →₀ ℤ) (hx : ∀ u ∈ x.support, u.1.1.top.1.card ≤ M) :
    ∀ v ∈ (hP K p x).support, v.1.1.top.1.card ≤ M := by
  classical
  intro v hv
  rw [Finsupp.mem_support_iff] at hv
  by_contra hgt
  apply hv
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun u hu => ?_
  have hle : u.1.1.top.1.card ≤ M := hx u hu
  have hc : Finsupp.single u (x u) = (x u) • Finsupp.single u (1 : ℤ) := by simp
  rw [hc, map_smul, Finsupp.smul_apply]
  simp only [hP, Finsupp.linearCombination_single, one_smul]
  split_ifs with hlt
  · rw [Finsupp.single_apply, if_neg]
    · simp
    · intro heq
      have htop : (u.1.1.prepend u.1.2 hlt).top = v.1.1.top :=
        congrArg (fun z => z.1.1.top) heq
      rw [Flag.prepend_top] at htop
      rw [← htop] at hgt
      exact hgt hle
  · simp

private lemma JP_preserves_topCard {V : Type} (K : AbstractSimplicialComplex V) (p M : ℕ)
    (x : PBasis K p →₀ ℤ) (hx : ∀ u ∈ x.support, u.1.1.top.1.card ≤ M) :
    ∀ v ∈ (JP K p x).support, v.1.1.top.1.card ≤ M := by
  classical
  intro v hv
  rw [Finsupp.mem_support_iff] at hv
  by_contra hgt
  apply hv
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun u hu => ?_
  have hle : u.1.1.top.1.card ≤ M := hx u hu
  have hc : Finsupp.single u (x u) = (x u) • Finsupp.single u (1 : ℤ) := by simp
  rw [hc, map_smul, Finsupp.smul_apply]
  simp only [JP, Finsupp.linearCombination_single, one_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_zero]
  · simp
  · intro η _
    rw [if_neg]
    · simp
    · intro heq
      have htop : u.1.1.top = v.1.1.top := congrArg (fun z => z.1.1.top) heq
      rw [← htop] at hgt
      exact hgt hle

private lemma ker_epsTot_exact {V : Type} (K : AbstractSimplicialComplex V) (b : Bool)
    (z : TotP K) (hε : epsTot K z = 0) (hdz : dTot (dhP K) (JP K) b z = 0) :
    ∃ w : TotP K, epsTot K w = 0 ∧ dTot (dhP K) (JP K) (!b) w = z := by
  classical
  let M : ℕ := z.support.sup fun p => (z p).support.sup fun u => u.1.1.top.1.card
  have hM : topCardBound z M := by
    intro p u hu
    have hp : p ∈ z.support := by
      rw [DFinsupp.mem_support_iff]
      intro h0
      rw [h0] at hu
      simp at hu
    have h1 : u.1.1.top.1.card ≤ (z p).support.sup (fun v => v.1.1.top.1.card) :=
      Finset.le_sup (f := fun v : PBasis K p => v.1.1.top.1.card) hu
    have h2 : (z p).support.sup (fun v => v.1.1.top.1.card) ≤ M :=
      Finset.le_sup (f := fun q => (z q).support.sup fun v => v.1.1.top.1.card) hp
    exact h1.trans h2
  have helim : ∀ k : ℕ, ∃ w : TotP K, epsTot K w = 0 ∧
      topCardBound (z - dTot (dhP K) (JP K) (!b) w) M ∧
      ∀ q < k, (z - dTot (dhP K) (JP K) (!b) w) q = 0 := by
    intro k
    induction k with
    | zero =>
      exact ⟨0, by simp, by simpa using hM, fun q hq => by omega⟩
    | succ k ih =>
      rcases ih with ⟨w, hwε, hwM, hwzero⟩
      let r : TotP K := z - dTot (dhP K) (JP K) (!b) w
      have hrε : epsTot K r = 0 := by
        simp only [r, map_sub, hε, zero_sub, neg_eq_zero]
        rw [← epsTot_comm_dTot, hwε, map_zero]
      have hrd : dTot (dhP K) (JP K) b r = 0 := by
        simp only [r, map_sub, hdz, zero_sub, neg_eq_zero]
        exact dTot_comp_dTot' (dhP K) (JP K) (dhP_dhP K) (JP_JP K) (JP_dhP K) b w
      have hdh_hk : dhP K k (hP K k (r k)) = r k := by
        cases k with
        | zero =>
          exact dhP_hP_zero K (r 0) hrε
        | succ m =>
          have hdh_r : dhP K m (r (m + 1)) = 0 := by
            have h1 := congrArg (fun u => u m) hrd
            rw [dTot_apply, DirectSum.zero_apply, hwzero m (Nat.lt_succ_self m), smul_zero,
              map_zero, smul_zero, add_zero, add_zero] at h1
            exact h1
          have := dhP_hP_succ K m (r (m + 1))
          rw [hdh_r, map_zero, add_zero] at this
          exact this
      let dw : TotP K := DirectSum.of (fun p => PBasis K p →₀ ℤ) (k + 1) (hP K k (r k))
      refine ⟨w + dw, ?_, ?_, ?_⟩
      · rw [map_add, hwε, zero_add, epsTot_apply]
        dsimp only [dw]
        rw [ds_of_ne _ (Nat.succ_ne_zero k), map_zero]
      · have hsub : z - dTot (dhP K) (JP K) (!b) (w + dw) = r - dTot (dhP K) (JP K) (!b) dw := by
          simp only [r, map_add]; abel
        rw [hsub]
        have hhkM : ∀ v ∈ (hP K k (r k)).support, v.1.1.top.1.card ≤ M :=
          hP_preserves_topCard K k M (r k) (hwM k)
        intro p v hv
        have hmem_or : v ∈ (r p).support ∨ v ∈ ((dTot (dhP K) (JP K) (!b) dw) p).support := by
          rw [DirectSum.sub_apply] at hv
          by_contra hnot
          push Not at hnot
          rw [Finsupp.mem_support_iff] at hv
          rw [Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hnot
          apply hv
          simp [hnot.1, hnot.2]
        rcases hmem_or with hv1 | hv2
        · exact hwM p v hv1
        · rw [dTot_apply] at hv2
          by_cases hpk : p = k
          · rcases hpk with rfl
            dsimp only [dw] at hv2
            rw [ds_of_same, ds_of_ne _ (by omega : p + 1 ≠ p), smul_zero, map_zero, smul_zero,
              add_zero, add_zero, hdh_hk] at hv2
            exact hwM p v hv2
          · by_cases hp1 : p = k + 1
            · rcases hp1 with rfl
              dsimp only [dw] at hv2
              rw [ds_of_ne _ (by omega : k + 1 ≠ k + 2), map_zero, zero_add, ds_of_same] at hv2
              have hmem2 : v ∈ (((-1 : ℤ) ^ (k + 1)) • hP K k (r k)).support ∨
                  v ∈ (sgn (!b) • JP K (k + 1) (hP K k (r k))).support := by
                by_contra hnot
                push Not at hnot
                rw [Finsupp.mem_support_iff] at hv2
                rw [Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hnot
                apply hv2
                rw [Finsupp.add_apply, hnot.1, hnot.2, add_zero]
              rcases hmem2 with h1 | h2
              · exact hhkM v (Finsupp.support_smul h1)
              · exact JP_preserves_topCard K (k + 1) M _ hhkM v (Finsupp.support_smul h2)
            · dsimp only [dw] at hv2
              rw [ds_of_ne _ (by omega : k + 1 ≠ p + 1), ds_of_ne _ (by omega : k + 1 ≠ p)] at hv2
              simp at hv2
      · intro q hq
        have hsub : z - dTot (dhP K) (JP K) (!b) (w + dw) = r - dTot (dhP K) (JP K) (!b) dw := by
          simp only [r, map_add]; abel
        rw [hsub, DirectSum.sub_apply, dTot_apply]
        dsimp only [dw]
        by_cases hqk : q = k
        · rcases hqk with rfl
          rw [ds_of_same, ds_of_ne _ (by omega : q + 1 ≠ q), smul_zero, map_zero, smul_zero,
            add_zero, add_zero, hdh_hk, sub_self]
        · have hlt : q < k := by omega
          rw [ds_of_ne _ (by omega : k + 1 ≠ q + 1), ds_of_ne _ (by omega : k + 1 ≠ q),
            hwzero q hlt]
          simp
  rcases helim M with ⟨w, hwε, hwM, hwzero⟩
  refine ⟨w, hwε, ?_⟩
  suffices h0 : z - dTot (dhP K) (JP K) (!b) w = 0 by exact (sub_eq_zero.mp h0).symm
  refine DFinsupp.ext fun p => ?_
  rw [DirectSum.zero_apply]
  by_cases hp : p < M
  · exact hwzero p hp
  · ext u
    rw [Finsupp.zero_apply]
    by_contra hne
    have hmem : u ∈ ((z - dTot (dhP K) (JP K) (!b) w) p).support :=
      Finsupp.mem_support_iff.mpr hne
    have hle : u.1.1.top.1.card ≤ M := hwM p u hmem
    have hge : p + 1 ≤ u.1.1.top.1.card := u.1.1.card_top_ge
    omega

private noncomputable def totP_equiv_HPer {V : Type} (K : AbstractSimplicialComplex V) (b : Bool) :
    H2 (dTot (dhP K) (JP K) b) (dTot (dhP K) (JP K) (!b)) ≃+
      H2 (dPer K b) (dPer K (!b)) := by
  refine qisoEquiv (epsTot K) (epsTot_surjective K)
    (epsTot_comm_dTot K b) (epsTot_comm_dTot K (!b)) ?_ ?_ ?_ ?_
  · intro x
    exact dTot_comp_dTot' (dhP K) (JP K) (dhP_dhP K) (JP_JP K) (JP_dhP K) b x
  · intro x
    exact dTot_comp_dTot (dhP K) (JP K) (dhP_dhP K) (JP_JP K) (JP_dhP K) b x
  · intro x hx hdx
    exact ker_epsTot_exact K b x hx hdx
  · intro x hx hdx
    obtain ⟨w, hwε, hwd⟩ := ker_epsTot_exact K (!b) x hx hdx
    cases b <;> exact ⟨w, hwε, hwd⟩

/-! ### Section 6: Step C (`H(Tot(Sign))` ≅ Periodic Mod-2 Homology of `sd(K)`) -/

private lemma finsupp_zmod2_add_self {α : Type*} (x : α →₀ ZMod 2) : x + x = 0 := by
  ext a
  simp [CharTwo.add_self_eq_zero]

private lemma finsupp_zmod2_neg {α : Type*} (x : α →₀ ZMod 2) : -x = x := by
  ext a
  simp [CharTwo.neg_eq]

private lemma finsupp_zmod2_sub {α : Type*} (x y : α →₀ ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg, finsupp_zmod2_neg]

private lemma zsmul_neg_one_pow_zmod2 {α : Type*} (k : ℕ) (x : α →₀ ZMod 2) :
    ((-1 : ℤ) ^ k) • x = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_neg_one, neg_smul, ih, finsupp_zmod2_neg]

private abbrev ChainSd {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ) : Type :=
  Flag K n →₀ ZMod 2

private noncomputable def bdrySd {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ) :
    ChainSd K (n + 1) →ₗ[ZMod 2] ChainSd K n :=
  Finsupp.linearCombination (ZMod 2) fun f : Flag K (n + 1) =>
    ∑ j : Fin (n + 2), Finsupp.single (f.face j) (1 : ZMod 2)

private noncomputable def cyclesSd {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ) :
    Submodule (ZMod 2) (ChainSd K n) :=
  match n with
  | 0 => ⊤
  | k + 1 => LinearMap.ker (bdrySd K k)

private abbrev HSd {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ) : Type :=
  ↥(cyclesSd K n) ⧸
    ((LinearMap.range (bdrySd K n)).comap (cyclesSd K n).subtype).toAddSubgroup

private lemma bdrySd_comp_bdrySd {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ)
    (x : ChainSd K (n + 2)) :
    bdrySd K n (bdrySd K (n + 1) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single f c =>
    have hc : Finsupp.single f c = c • Finsupp.single f (1 : ZMod 2) := by simp
    rw [hc, map_smul, map_smul]
    suffices h0 : bdrySd K n (bdrySd K (n + 1) (Finsupp.single f (1 : ZMod 2))) = 0 by simp [h0]
    simp only [bdrySd, Finsupp.linearCombination_single, one_smul, map_sum]
    have hrew : (∑ j : Fin (n + 3), ∑ i : Fin (n + 2), Finsupp.single ((f.face j).face i) (1 : ZMod 2)) =
        ∑ j : Fin (n + 3), ∑ i : Fin (n + 2),
          ((-1 : ℤ) ^ (j.1 + i.1)) • Finsupp.single ((f.face j).face i) (1 : ZMod 2) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      exact (zsmul_neg_one_pow_zmod2 (j.1 + i.1) _).symm
    rw [hrew]
    exact simplicial_alternating_sum_zero
      (fun j i => Finsupp.single ((f.face j).face i) (1 : ZMod 2))
      (fun j i hij => by rw [Flag.face_face_swap f j i hij])

private noncomputable def redMod2 {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ) :
    (Flag K n →₀ ℤ) →+ ChainSd K n :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2))

private lemma redMod2_apply {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ)
    (x : Flag K n →₀ ℤ) (f : Flag K n) :
    redMod2 K n x f = (x f : ZMod 2) := rfl

private lemma redMod2_single {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ)
    (f : Flag K n) (c : ℤ) :
    redMod2 K n (Finsupp.single f c) = Finsupp.single f (c : ZMod 2) := by
  classical
  ext g
  simp [redMod2_apply, Finsupp.single_apply]

private lemma redMod2_zsmul {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ)
    (c : ℤ) (x : Flag K n →₀ ℤ) :
    redMod2 K n (c • x) = (c : ZMod 2) • redMod2 K n x := by
  ext f
  simp [redMod2_apply]

private lemma redMod2_two_smul {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ)
    (x : Flag K n →₀ ℤ) :
    redMod2 K n ((2 : ℤ) • x) = 0 := by
  rw [redMod2_zsmul]
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [h2, zero_smul]

private lemma redMod2_dhSign {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ)
    (x : Flag K (n + 1) →₀ ℤ) :
    redMod2 K n (dhSign K n x) = bdrySd K n (redMod2 K (n + 1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single f c =>
    have hc : Finsupp.single f c = c • Finsupp.single f (1 : ℤ) := by simp
    rw [hc, map_smul, redMod2_zsmul, redMod2_zsmul, map_smul]
    congr 1
    simp only [dhSign, bdrySd, Finsupp.linearCombination_single, one_smul, redMod2_single,
      Int.cast_one, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [redMod2_zsmul, redMod2_single, Int.cast_one]
    have hpow : (((-1 : ℤ) ^ j.1 : ℤ) : ZMod 2) = 1 := by
      rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
      have hneg : (-1 : ZMod 2) = 1 := by decide
      rw [hneg, one_pow]
    rw [hpow, one_smul]

private noncomputable def liftZ {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ)
    (c : ChainSd K n) : Flag K n →₀ ℤ :=
  c.mapRange (fun a : ZMod 2 => (a.val : ℤ)) (by simp)

private lemma liftZ_zero {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ) :
    liftZ K n 0 = 0 := by
  ext f; simp [liftZ]

private lemma redMod2_liftZ {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ)
    (c : ChainSd K n) :
    redMod2 K n (liftZ K n c) = c := by
  ext f
  simp [redMod2_apply, liftZ]

private noncomputable def divTwo {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ)
    (x : Flag K n →₀ ℤ) : Flag K n →₀ ℤ :=
  x.mapRange (fun a : ℤ => a / 2) (by norm_num)

private lemma divTwo_zero {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ) :
    divTwo K n 0 = 0 := by
  ext f; simp [divTwo]

private lemma two_smul_divTwo_of_redMod2_eq_zero {V : Type} (K : AbstractSimplicialComplex V)
    (n : ℕ) (x : Flag K n →₀ ℤ) (hx : redMod2 K n x = 0) :
    (2 : ℤ) • divTwo K n x = x := by
  ext f
  simp only [Finsupp.smul_apply, smul_eq_mul, divTwo, Finsupp.mapRange_apply]
  have hf : ((x f : ℤ) : ZMod 2) = 0 := by
    have := congrArg (fun u => u f) hx
    simpa [redMod2_apply] using this
  have hdvd : (2 : ℤ) ∣ x f := (ZMod.intCast_zmod_eq_zero_iff_dvd (x f) 2).mp hf
  exact Int.mul_ediv_cancel' hdvd

private lemma two_smul_cancel {V : Type} (K : AbstractSimplicialComplex V) (n : ℕ)
    {x y : Flag K n →₀ ℤ} (h : (2 : ℤ) • x = (2 : ℤ) • y) : x = y := by
  ext f
  have hf := congrArg (fun u => u f) h
  simp only [Finsupp.smul_apply, smul_eq_mul] at hf
  omega

private lemma dTotSign_false_even {V : Type} (K : AbstractSimplicialComplex V)
    (z : TotSign K) (k : ℕ) :
    (dTot (dhSign K) (JSign K) false z) (2 * k) =
      dhSign K (2 * k) (z (2 * k + 1)) + (2 : ℤ) • z (2 * k) := by
  rw [dTot_apply]
  simp only [JSign, sgn, Bool.false_eq_true, ↓reduceIte, LinearMap.neg_apply, LinearMap.id_apply,
    neg_smul, one_smul, neg_neg]
  have hpow : (-1 : ℤ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  rw [hpow, one_smul, add_assoc, two_smul]

private lemma dTotSign_false_odd {V : Type} (K : AbstractSimplicialComplex V)
    (z : TotSign K) (k : ℕ) :
    (dTot (dhSign K) (JSign K) false z) (2 * k + 1) =
      dhSign K (2 * k + 1) (z (2 * k + 2)) := by
  rw [dTot_apply]
  simp only [JSign, sgn, Bool.false_eq_true, ↓reduceIte, LinearMap.neg_apply, LinearMap.id_apply,
    neg_smul, one_smul, neg_neg]
  have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hpow, neg_smul, one_smul, add_assoc, neg_add_cancel, add_zero]

private lemma dTotSign_true_even {V : Type} (K : AbstractSimplicialComplex V)
    (z : TotSign K) (k : ℕ) :
    (dTot (dhSign K) (JSign K) true z) (2 * k) =
      dhSign K (2 * k) (z (2 * k + 1)) := by
  rw [dTot_apply]
  simp only [JSign, sgn, ↓reduceIte, LinearMap.neg_apply, LinearMap.id_apply, one_smul]
  have hpow : (-1 : ℤ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  rw [hpow, one_smul, add_assoc, add_neg_cancel, add_zero]

private lemma dTotSign_true_odd {V : Type} (K : AbstractSimplicialComplex V)
    (z : TotSign K) (k : ℕ) :
    (dTot (dhSign K) (JSign K) true z) (2 * k + 1) =
      dhSign K (2 * k + 1) (z (2 * k + 2)) - (2 : ℤ) • z (2 * k + 1) := by
  rw [dTot_apply]
  simp only [JSign, sgn, ↓reduceIte, LinearMap.neg_apply, LinearMap.id_apply, one_smul]
  have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hpow, neg_smul, one_smul, add_assoc, two_smul, sub_eq_add_neg, neg_add]

private lemma redMod2_cycle_of_ker_true {V : Type} (K : AbstractSimplicialComplex V)
    (z : LinearMap.ker (dTot (dhSign K) (JSign K) true)) (k : ℕ) :
    redMod2 K (2 * k) (z.1 (2 * k)) ∈ cyclesSd K (2 * k) := by
  cases k with
  | zero =>
    trivial
  | succ m =>
    have hz : (dTot (dhSign K) (JSign K) true z.1) (2 * m + 1) = 0 := by
      rw [z.2, DirectSum.zero_apply]
    rw [dTotSign_true_odd] at hz
    have heq : dhSign K (2 * m + 1) (z.1 (2 * m + 2)) = (2 : ℤ) • z.1 (2 * m + 1) :=
      sub_eq_zero.mp hz
    change bdrySd K (2 * m + 1) (redMod2 K (2 * m + 2) (z.1 (2 * m + 2))) = 0
    rw [← redMod2_dhSign, heq, redMod2_two_smul]

private lemma redMod2_cycle_of_ker_false {V : Type} (K : AbstractSimplicialComplex V)
    (z : LinearMap.ker (dTot (dhSign K) (JSign K) false)) (k : ℕ) :
    redMod2 K (2 * k + 1) (z.1 (2 * k + 1)) ∈ cyclesSd K (2 * k + 1) := by
  have hz : (dTot (dhSign K) (JSign K) false z.1) (2 * k) = 0 := by
    rw [z.2, DirectSum.zero_apply]
  rw [dTotSign_false_even] at hz
  have heq : dhSign K (2 * k) (z.1 (2 * k + 1)) = -((2 : ℤ) • z.1 (2 * k)) :=
    eq_neg_of_add_eq_zero_left hz
  change bdrySd K (2 * k) (redMod2 K (2 * k + 1) (z.1 (2 * k + 1))) = 0
  rw [← redMod2_dhSign, heq, map_neg, redMod2_two_smul, neg_zero]

private noncomputable def totSignOddEquiv {V : Type} (K : AbstractSimplicialComplex V) :
    H2 (dTot (dhSign K) (JSign K) true) (dTot (dhSign K) (JSign K) false) ≃+
      DirectSum ℕ (fun k => HSd K (2 * k)) := by
  classical
  let mkComp (z : LinearMap.ker (dTot (dhSign K) (JSign K) true)) (k : ℕ) : HSd K (2 * k) :=
    QuotientAddGroup.mk ⟨redMod2 K (2 * k) (z.1 (2 * k)), redMod2_cycle_of_ker_true K z k⟩
  let toFun (z : LinearMap.ker (dTot (dhSign K) (JSign K) true)) :
      DirectSum ℕ (fun k => HSd K (2 * k)) :=
    ∑ k ∈ z.1.support.image (· / 2), DirectSum.of (fun j => HSd K (2 * j)) k (mkComp z k)
  have toFun_apply : ∀ z k, (toFun z) k = mkComp z k := by
    intro z k
    dsimp only [toFun]
    rw [ds_finsetSum_apply]
    by_cases hk : k ∈ z.1.support.image (· / 2)
    · rw [Finset.sum_eq_single k]
      · exact ds_of_same k _
      · intro j _ hjk; exact ds_of_ne _ hjk
      · intro habs; exact (habs hk).elim
    · rw [Finset.sum_eq_zero]
      · have hnot : 2 * k ∉ z.1.support := by
          intro hmem
          apply hk
          exact Finset.mem_image.mpr ⟨2 * k, hmem, by omega⟩
        have hz0 : z.1 (2 * k) = 0 := DFinsupp.notMem_support_iff.mp hnot
        symm
        change (QuotientAddGroup.mk ⟨redMod2 K (2 * k) (z.1 (2 * k)), _⟩ : HSd K (2 * k)) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        rw [Submodule.mem_toAddSubgroup, Submodule.mem_comap, Submodule.coe_subtype,
          LinearMap.mem_range]
        exact ⟨0, by simp [hz0]⟩
      · intro j hj
        have hjk : j ≠ k := fun h => hk (h ▸ hj)
        exact ds_of_ne _ hjk
  let toKer : LinearMap.ker (dTot (dhSign K) (JSign K) true) →+
      DirectSum ℕ (fun k => HSd K (2 * k)) :=
    { toFun := toFun
      map_zero' := by
        refine DFinsupp.ext fun k => ?_
        rw [toFun_apply, DirectSum.zero_apply]
        change (QuotientAddGroup.mk ⟨redMod2 K (2 * k) 0, _⟩ : HSd K (2 * k)) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        rw [Submodule.mem_toAddSubgroup, Submodule.mem_comap, Submodule.coe_subtype,
          LinearMap.mem_range]
        exact ⟨0, by simp⟩
      map_add' := fun z₁ z₂ => by
        refine DFinsupp.ext fun k => ?_
        rw [DirectSum.add_apply, toFun_apply, toFun_apply, toFun_apply]
        change QuotientAddGroup.mk _ = QuotientAddGroup.mk _ + QuotientAddGroup.mk _
        rw [← QuotientAddGroup.mk_add]
        congr 1
        ext f
        simp [map_add] }
  let toHom : H2 (dTot (dhSign K) (JSign K) true) (dTot (dhSign K) (JSign K) false) →+
      DirectSum ℕ (fun k => HSd K (2 * k)) :=
    QuotientAddGroup.lift _ toKer (by
      intro z hz
      rw [Submodule.mem_toAddSubgroup, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range] at hz
      obtain ⟨w, hw⟩ := hz
      refine DFinsupp.ext fun k => ?_
      change (toFun z) k = 0
      rw [toFun_apply]
      change (QuotientAddGroup.mk ⟨redMod2 K (2 * k) (z.1 (2 * k)), _⟩ : HSd K (2 * k)) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      rw [Submodule.mem_toAddSubgroup, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range]
      refine ⟨redMod2 K (2 * k + 1) (w (2 * k + 1)), ?_⟩
      change bdrySd K (2 * k) (redMod2 K (2 * k + 1) (w (2 * k + 1))) =
        redMod2 K (2 * k) (z.1 (2 * k))
      have hzk : z.1 (2 * k) = dhSign K (2 * k) (w (2 * k + 1)) + (2 : ℤ) • w (2 * k) := by
        rw [← hw, dTotSign_false_even]
      rw [hzk, map_add, redMod2_dhSign, redMod2_two_smul, add_zero])
  refine AddEquiv.ofBijective toHom ⟨?_, ?_⟩
  · -- injective
    rw [injective_iff_map_eq_zero]
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H z =>
      intro hx
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range]
      have hex_b : ∀ k : ℕ, ∃ b : ChainSd K (2 * k + 1),
          bdrySd K (2 * k) b = redMod2 K (2 * k) (z.1 (2 * k)) := by
        intro k
        have hxk : (toFun z) k = 0 := congrArg (fun u => u k) hx
        rw [toFun_apply] at hxk
        change (QuotientAddGroup.mk ⟨redMod2 K (2 * k) (z.1 (2 * k)), _⟩ : HSd K (2 * k)) = 0 at hxk
        rw [QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
          Submodule.coe_subtype, LinearMap.mem_range] at hxk
        exact hxk
      let wOdd (k : ℕ) : Flag K (2 * k + 1) →₀ ℤ :=
        if z.1 (2 * k) = 0 then 0 else liftZ K (2 * k + 1) (hex_b k).choose
      let wEven (k : ℕ) : Flag K (2 * k) →₀ ℤ :=
        divTwo K (2 * k) (z.1 (2 * k) - dhSign K (2 * k) (wOdd k))
      have hwEven_two : ∀ k, (2 : ℤ) • wEven k = z.1 (2 * k) - dhSign K (2 * k) (wOdd k) := by
        intro k
        refine two_smul_divTwo_of_redMod2_eq_zero K (2 * k) _ ?_
        rw [map_sub, redMod2_dhSign]
        by_cases hz0 : z.1 (2 * k) = 0
        · simp [wOdd, hz0]
        · simp only [wOdd, if_neg hz0, redMod2_liftZ, (hex_b k).choose_spec, sub_self]
      have hwOdd_zero : ∀ k, z.1 (2 * k) = 0 → wOdd k = 0 := fun k h => if_pos h
      have hwEven_zero : ∀ k, z.1 (2 * k) = 0 → wEven k = 0 := by
        intro k h
        simp [wEven, hwOdd_zero k h, divTwo_zero, h]
      let S : Finset ℕ := z.1.support.image (· / 2)
      let w : TotSign K :=
        ∑ k ∈ S, (DirectSum.of (fun p => Flag K p →₀ ℤ) (2 * k) (wEven k) +
          DirectSum.of (fun p => Flag K p →₀ ℤ) (2 * k + 1) (wOdd k))
      have hw_even : ∀ k, w (2 * k) = wEven k := by
        intro k
        dsimp only [w]
        rw [ds_finsetSum_apply]
        by_cases hk : k ∈ S
        · rw [Finset.sum_eq_single k]
          · rw [DirectSum.add_apply, ds_of_same, ds_of_ne _ (by omega : 2 * k + 1 ≠ 2 * k), add_zero]
          · intro j _ hjk
            rw [DirectSum.add_apply, ds_of_ne _ (by omega : 2 * j ≠ 2 * k),
              ds_of_ne _ (by omega : 2 * j + 1 ≠ 2 * k), add_zero]
          · intro habs; exact (habs hk).elim
        · rw [Finset.sum_eq_zero]
          · have hnot : 2 * k ∉ z.1.support := fun hm => hk (Finset.mem_image.mpr ⟨2 * k, hm, by omega⟩)
            exact (hwEven_zero k (DFinsupp.notMem_support_iff.mp hnot)).symm
          · intro j hj
            have hjk : j ≠ k := fun h => hk (h ▸ hj)
            rw [DirectSum.add_apply, ds_of_ne _ (by omega : 2 * j ≠ 2 * k),
              ds_of_ne _ (by omega : 2 * j + 1 ≠ 2 * k), add_zero]
      have hw_odd : ∀ k, w (2 * k + 1) = wOdd k := by
        intro k
        dsimp only [w]
        rw [ds_finsetSum_apply]
        by_cases hk : k ∈ S
        · rw [Finset.sum_eq_single k]
          · rw [DirectSum.add_apply, ds_of_ne _ (by omega : 2 * k ≠ 2 * k + 1), ds_of_same, zero_add]
          · intro j _ hjk
            rw [DirectSum.add_apply, ds_of_ne _ (by omega : 2 * j ≠ 2 * k + 1),
              ds_of_ne _ (by omega : 2 * j + 1 ≠ 2 * k + 1), add_zero]
          · intro habs; exact (habs hk).elim
        · rw [Finset.sum_eq_zero]
          · have hnot : 2 * k ∉ z.1.support := fun hm => hk (Finset.mem_image.mpr ⟨2 * k, hm, by omega⟩)
            exact (hwOdd_zero k (DFinsupp.notMem_support_iff.mp hnot)).symm
          · intro j hj
            have hjk : j ≠ k := fun h => hk (h ▸ hj)
            rw [DirectSum.add_apply, ds_of_ne _ (by omega : 2 * j ≠ 2 * k + 1),
              ds_of_ne _ (by omega : 2 * j + 1 ≠ 2 * k + 1), add_zero]
      refine ⟨w, ?_⟩
      refine DFinsupp.ext fun p => ?_
      rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
      · rw [dTotSign_false_even, hw_odd, hw_even, hwEven_two]
        abel
      · rw [dTotSign_false_odd]
        change dhSign K (2 * k + 1) (w (2 * (k + 1))) = z.1 (2 * k + 1)
        rw [hw_even]
        apply two_smul_cancel K (2 * k + 1)
        rw [← map_smul, hwEven_two, map_sub]
        have hdh0 : dhSign K (2 * k + 1) (dhSign K (2 * (k + 1)) (wOdd (k + 1))) = 0 :=
          dhSign_dhSign K (2 * k + 1) (wOdd (k + 1))
        rw [hdh0, sub_zero]
        have hz_odd : (dTot (dhSign K) (JSign K) true z.1) (2 * k + 1) = 0 := by
          rw [z.2, DirectSum.zero_apply]
        rw [dTotSign_true_odd] at hz_odd
        exact sub_eq_zero.mp hz_odd
  · -- surjective
    intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero toHom⟩
    | add y₁ y₂ h₁ h₂ =>
      obtain ⟨x₁, hx₁⟩ := h₁
      obtain ⟨x₂, hx₂⟩ := h₂
      exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩
    | of k q =>
      induction q using QuotientAddGroup.induction_on with
      | H c =>
        let yEven : Flag K (2 * k) →₀ ℤ := liftZ K (2 * k) c.1
        cases k with
        | zero =>
          let z0 : TotSign K := DirectSum.of (fun p => Flag K p →₀ ℤ) 0 yEven
          have hz0 : dTot (dhSign K) (JSign K) true z0 = 0 := by
            refine DFinsupp.ext fun p => ?_
            rw [DirectSum.zero_apply]
            rcases Nat.even_or_odd' p with ⟨j, rfl | rfl⟩
            · rw [dTotSign_true_even]
              dsimp only [z0]
              rw [ds_of_ne _ (by omega : 0 ≠ 2 * j + 1), map_zero]
            · rw [dTotSign_true_odd]
              dsimp only [z0]
              rw [ds_of_ne _ (by omega : 0 ≠ 2 * j + 2), ds_of_ne _ (by omega : 0 ≠ 2 * j + 1)]
              simp
          refine ⟨Submodule.Quotient.mk ⟨z0, hz0⟩, ?_⟩
          refine DFinsupp.ext fun j => ?_
          change (toFun ⟨z0, hz0⟩) j = (DirectSum.of (fun i => HSd K (2 * i)) 0 (QuotientAddGroup.mk c)) j
          rw [toFun_apply]
          cases j with
          | zero =>
            rw [ds_of_same]
            change QuotientAddGroup.mk ⟨redMod2 K 0 (z0 0), _⟩ = QuotientAddGroup.mk c
            congr 1
            ext f
            dsimp only [z0]
            rw [ds_of_same, redMod2_liftZ]
          | succ j' =>
            rw [ds_of_ne _ (Nat.zero_ne_add_one j')]
            change (QuotientAddGroup.mk ⟨redMod2 K (2 * (j' + 1)) (z0 (2 * (j' + 1))), _⟩ : HSd K (2 * (j' + 1))) = 0
            rw [QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
              Submodule.coe_subtype, LinearMap.mem_range]
            refine ⟨0, ?_⟩
            change bdrySd K (2 * (j' + 1)) 0 = redMod2 K (2 * (j' + 1)) (z0 (2 * (j' + 1)))
            dsimp only [z0]
            rw [ds_of_ne _ (by omega : 0 ≠ 2 * (j' + 1)), map_zero, map_zero]
        | succ m =>
          have hred0 : redMod2 K (2 * m + 1) (dhSign K (2 * m + 1) yEven) = 0 := by
            rw [redMod2_dhSign]
            change bdrySd K (2 * m + 1) (redMod2 K (2 * (m + 1)) (liftZ K (2 * (m + 1)) c.1)) = 0
            rw [redMod2_liftZ]
            exact c.2
          let yOdd : Flag K (2 * m + 1) →₀ ℤ := divTwo K (2 * m + 1) (dhSign K (2 * m + 1) yEven)
          have h2yOdd : (2 : ℤ) • yOdd = dhSign K (2 * m + 1) yEven :=
            two_smul_divTwo_of_redMod2_eq_zero K (2 * m + 1) _ hred0
          have hdh_yOdd : dhSign K (2 * m) yOdd = 0 := by
            apply two_smul_cancel K (2 * m)
            rw [← map_smul, h2yOdd, smul_zero]
            exact dhSign_dhSign K (2 * m) yEven
          let z1 : TotSign K :=
            DirectSum.of (fun p => Flag K p →₀ ℤ) (2 * (m + 1)) yEven +
              DirectSum.of (fun p => Flag K p →₀ ℤ) (2 * m + 1) yOdd
          have hz1 : dTot (dhSign K) (JSign K) true z1 = 0 := by
            refine DFinsupp.ext fun p => ?_
            rw [DirectSum.zero_apply]
            rcases Nat.even_or_odd' p with ⟨j, rfl | rfl⟩
            · rw [dTotSign_true_even]
              dsimp only [z1]
              rw [DirectSum.add_apply, ds_of_ne _ (by omega : 2 * (m + 1) ≠ 2 * j + 1), zero_add]
              by_cases hjm : j = m
              · rcases hjm with rfl
                rw [ds_of_same, hdh_yOdd]
              · rw [ds_of_ne _ (by omega : 2 * m + 1 ≠ 2 * j + 1), map_zero]
            · rw [dTotSign_true_odd]
              dsimp only [z1]
              rw [DirectSum.add_apply, DirectSum.add_apply,
                ds_of_ne _ (by omega : 2 * m + 1 ≠ 2 * j + 2), add_zero,
                ds_of_ne _ (by omega : 2 * (m + 1) ≠ 2 * j + 1), zero_add]
              by_cases hjm : j = m
              · rcases hjm with rfl
                change dhSign K (2 * j + 1)
                  ((DirectSum.of (fun p => Flag K p →₀ ℤ) (2 * (j + 1)) yEven) (2 * (j + 1))) -
                  (2 : ℤ) • ((DirectSum.of (fun p => Flag K p →₀ ℤ) (2 * j + 1) yOdd) (2 * j + 1)) = 0
                rw [ds_of_same, ds_of_same, h2yOdd, sub_self]
              · rw [ds_of_ne _ (by omega : 2 * (m + 1) ≠ 2 * j + 2),
                  ds_of_ne _ (by omega : 2 * m + 1 ≠ 2 * j + 1)]
                simp
          refine ⟨Submodule.Quotient.mk ⟨z1, hz1⟩, ?_⟩
          refine DFinsupp.ext fun j => ?_
          change (toFun ⟨z1, hz1⟩) j =
            (DirectSum.of (fun i => HSd K (2 * i)) (m + 1) (QuotientAddGroup.mk c)) j
          rw [toFun_apply]
          by_cases hjm : j = m + 1
          · rcases hjm with rfl
            rw [ds_of_same]
            change QuotientAddGroup.mk ⟨redMod2 K (2 * (m + 1)) (z1 (2 * (m + 1))), _⟩ =
              QuotientAddGroup.mk c
            congr 1
            ext f
            dsimp only [z1]
            rw [DirectSum.add_apply, ds_of_same,
              ds_of_ne _ (by omega : 2 * m + 1 ≠ 2 * (m + 1)), add_zero, redMod2_liftZ]
          · rw [ds_of_ne _ (Ne.symm hjm)]
            change (QuotientAddGroup.mk ⟨redMod2 K (2 * j) (z1 (2 * j)), _⟩ : HSd K (2 * j)) = 0
            rw [QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
              Submodule.coe_subtype, LinearMap.mem_range]
            refine ⟨0, ?_⟩
            change bdrySd K (2 * j) 0 = redMod2 K (2 * j) (z1 (2 * j))
            dsimp only [z1]
            rw [DirectSum.add_apply, ds_of_ne _ (by omega : 2 * (m + 1) ≠ 2 * j),
              ds_of_ne _ (by omega : 2 * m + 1 ≠ 2 * j), add_zero, map_zero, map_zero]

private noncomputable def totSignEvenEquiv {V : Type} (K : AbstractSimplicialComplex V) :
    H2 (dTot (dhSign K) (JSign K) false) (dTot (dhSign K) (JSign K) true) ≃+
      DirectSum ℕ (fun k => HSd K (2 * k + 1)) := by
  classical
  let mkComp (z : LinearMap.ker (dTot (dhSign K) (JSign K) false)) (k : ℕ) : HSd K (2 * k + 1) :=
    QuotientAddGroup.mk ⟨redMod2 K (2 * k + 1) (z.1 (2 * k + 1)), redMod2_cycle_of_ker_false K z k⟩
  let toFun (z : LinearMap.ker (dTot (dhSign K) (JSign K) false)) :
      DirectSum ℕ (fun k => HSd K (2 * k + 1)) :=
    ∑ k ∈ z.1.support.image (· / 2), DirectSum.of (fun j => HSd K (2 * j + 1)) k (mkComp z k)
  have toFun_apply : ∀ z k, (toFun z) k = mkComp z k := by
    intro z k
    dsimp only [toFun]
    rw [ds_finsetSum_apply]
    by_cases hk : k ∈ z.1.support.image (· / 2)
    · rw [Finset.sum_eq_single k]
      · exact ds_of_same k _
      · intro j _ hjk; exact ds_of_ne _ hjk
      · intro habs; exact (habs hk).elim
    · rw [Finset.sum_eq_zero]
      · have hnot : 2 * k + 1 ∉ z.1.support := by
          intro hmem
          apply hk
          exact Finset.mem_image.mpr ⟨2 * k + 1, hmem, by omega⟩
        have hz0 : z.1 (2 * k + 1) = 0 := DFinsupp.notMem_support_iff.mp hnot
        symm
        change (QuotientAddGroup.mk ⟨redMod2 K (2 * k + 1) (z.1 (2 * k + 1)), _⟩ :
          HSd K (2 * k + 1)) = 0
        rw [QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
          Submodule.coe_subtype, LinearMap.mem_range]
        exact ⟨0, by simp [hz0]⟩
      · intro j hj
        have hjk : j ≠ k := fun h => hk (h ▸ hj)
        exact ds_of_ne _ hjk
  let toKer : LinearMap.ker (dTot (dhSign K) (JSign K) false) →+
      DirectSum ℕ (fun k => HSd K (2 * k + 1)) :=
    { toFun := toFun
      map_zero' := by
        refine DFinsupp.ext fun k => ?_
        rw [toFun_apply, DirectSum.zero_apply]
        change (QuotientAddGroup.mk ⟨redMod2 K (2 * k + 1) 0, _⟩ : HSd K (2 * k + 1)) = 0
        rw [QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
          Submodule.coe_subtype, LinearMap.mem_range]
        exact ⟨0, by simp⟩
      map_add' := fun z₁ z₂ => by
        refine DFinsupp.ext fun k => ?_
        rw [DirectSum.add_apply, toFun_apply, toFun_apply, toFun_apply]
        change QuotientAddGroup.mk _ = QuotientAddGroup.mk _ + QuotientAddGroup.mk _
        rw [← QuotientAddGroup.mk_add]
        congr 1
        ext f
        simp [map_add] }
  let toHom : H2 (dTot (dhSign K) (JSign K) false) (dTot (dhSign K) (JSign K) true) →+
      DirectSum ℕ (fun k => HSd K (2 * k + 1)) :=
    QuotientAddGroup.lift _ toKer (by
      intro z hz
      rw [Submodule.mem_toAddSubgroup, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range] at hz
      obtain ⟨w, hw⟩ := hz
      refine DFinsupp.ext fun k => ?_
      change (toFun z) k = 0
      rw [toFun_apply]
      change (QuotientAddGroup.mk ⟨redMod2 K (2 * k + 1) (z.1 (2 * k + 1)), _⟩ :
        HSd K (2 * k + 1)) = 0
      rw [QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
        Submodule.coe_subtype, LinearMap.mem_range]
      refine ⟨redMod2 K (2 * k + 2) (w (2 * k + 2)), ?_⟩
      change bdrySd K (2 * k + 1) (redMod2 K (2 * k + 2) (w (2 * k + 2))) =
        redMod2 K (2 * k + 1) (z.1 (2 * k + 1))
      have hzk : z.1 (2 * k + 1) = dhSign K (2 * k + 1) (w (2 * k + 2)) - (2 : ℤ) • w (2 * k + 1) := by
        rw [← hw, dTotSign_true_odd]
      rw [hzk, map_sub, redMod2_dhSign, redMod2_two_smul, sub_zero])
  refine AddEquiv.ofBijective toHom ⟨?_, ?_⟩
  · -- injective
    rw [injective_iff_map_eq_zero]
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H z =>
      intro hx
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range]
      have hex_b : ∀ k : ℕ, ∃ b : ChainSd K (2 * k + 2),
          bdrySd K (2 * k + 1) b = redMod2 K (2 * k + 1) (z.1 (2 * k + 1)) := by
        intro k
        have hxk : (toFun z) k = 0 := congrArg (fun u => u k) hx
        rw [toFun_apply] at hxk
        change (QuotientAddGroup.mk ⟨redMod2 K (2 * k + 1) (z.1 (2 * k + 1)), _⟩ :
          HSd K (2 * k + 1)) = 0 at hxk
        rw [QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
          Submodule.coe_subtype, LinearMap.mem_range] at hxk
        exact hxk
      let wEvenHi (k : ℕ) : Flag K (2 * k + 2) →₀ ℤ :=
        if z.1 (2 * k + 1) = 0 then 0 else liftZ K (2 * k + 2) (hex_b k).choose
      let wOdd (k : ℕ) : Flag K (2 * k + 1) →₀ ℤ :=
        divTwo K (2 * k + 1) (dhSign K (2 * k + 1) (wEvenHi k) - z.1 (2 * k + 1))
      have hwOdd_two : ∀ k, (2 : ℤ) • wOdd k = dhSign K (2 * k + 1) (wEvenHi k) - z.1 (2 * k + 1) := by
        intro k
        refine two_smul_divTwo_of_redMod2_eq_zero K (2 * k + 1) _ ?_
        rw [map_sub, redMod2_dhSign]
        by_cases hz0 : z.1 (2 * k + 1) = 0
        · simp [wEvenHi, hz0]
        · simp only [wEvenHi, if_neg hz0, redMod2_liftZ, (hex_b k).choose_spec, sub_self]
      have hwEvenHi_zero : ∀ k, z.1 (2 * k + 1) = 0 → wEvenHi k = 0 := fun k h => if_pos h
      have hwOdd_zero : ∀ k, z.1 (2 * k + 1) = 0 → wOdd k = 0 := by
        intro k h
        simp [wOdd, hwEvenHi_zero k h, divTwo_zero, h]
      let S : Finset ℕ := z.1.support.image (· / 2)
      let w : TotSign K :=
        ∑ k ∈ S, (DirectSum.of (fun p => Flag K p →₀ ℤ) (2 * k + 2) (wEvenHi k) +
          DirectSum.of (fun p => Flag K p →₀ ℤ) (2 * k + 1) (wOdd k))
      have hw_evenHi : ∀ k, w (2 * k + 2) = wEvenHi k := by
        intro k
        dsimp only [w]
        rw [ds_finsetSum_apply]
        by_cases hk : k ∈ S
        · rw [Finset.sum_eq_single k]
          · rw [DirectSum.add_apply, ds_of_same, ds_of_ne _ (by omega : 2 * k + 1 ≠ 2 * k + 2),
              add_zero]
          · intro j _ hjk
            rw [DirectSum.add_apply, ds_of_ne _ (by omega : 2 * j + 2 ≠ 2 * k + 2),
              ds_of_ne _ (by omega : 2 * j + 1 ≠ 2 * k + 2), add_zero]
          · intro habs; exact (habs hk).elim
        · rw [Finset.sum_eq_zero]
          · have hnot : 2 * k + 1 ∉ z.1.support :=
              fun hm => hk (Finset.mem_image.mpr ⟨2 * k + 1, hm, by omega⟩)
            exact (hwEvenHi_zero k (DFinsupp.notMem_support_iff.mp hnot)).symm
          · intro j hj
            have hjk : j ≠ k := fun h => hk (h ▸ hj)
            rw [DirectSum.add_apply, ds_of_ne _ (by omega : 2 * j + 2 ≠ 2 * k + 2),
              ds_of_ne _ (by omega : 2 * j + 1 ≠ 2 * k + 2), add_zero]
      have hw_odd : ∀ k, w (2 * k + 1) = wOdd k := by
        intro k
        dsimp only [w]
        rw [ds_finsetSum_apply]
        by_cases hk : k ∈ S
        · rw [Finset.sum_eq_single k]
          · rw [DirectSum.add_apply, ds_of_ne _ (by omega : 2 * k + 2 ≠ 2 * k + 1), ds_of_same,
              zero_add]
          · intro j _ hjk
            rw [DirectSum.add_apply, ds_of_ne _ (by omega : 2 * j + 2 ≠ 2 * k + 1),
              ds_of_ne _ (by omega : 2 * j + 1 ≠ 2 * k + 1), add_zero]
          · intro habs; exact (habs hk).elim
        · rw [Finset.sum_eq_zero]
          · have hnot : 2 * k + 1 ∉ z.1.support :=
              fun hm => hk (Finset.mem_image.mpr ⟨2 * k + 1, hm, by omega⟩)
            exact (hwOdd_zero k (DFinsupp.notMem_support_iff.mp hnot)).symm
          · intro j hj
            have hjk : j ≠ k := fun h => hk (h ▸ hj)
            rw [DirectSum.add_apply, ds_of_ne _ (by omega : 2 * j + 2 ≠ 2 * k + 1),
              ds_of_ne _ (by omega : 2 * j + 1 ≠ 2 * k + 1), add_zero]
      refine ⟨w, ?_⟩
      refine DFinsupp.ext fun p => ?_
      rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
      · rw [dTotSign_true_even, hw_odd]
        apply two_smul_cancel K (2 * k)
        rw [← map_smul, hwOdd_two, map_sub, dhSign_dhSign, zero_sub]
        have hz_even : (dTot (dhSign K) (JSign K) false z.1) (2 * k) = 0 := by
          rw [z.2, DirectSum.zero_apply]
        rw [dTotSign_false_even] at hz_even
        exact (eq_neg_of_add_eq_zero_right hz_even).symm
      · rw [dTotSign_true_odd, hw_evenHi, hw_odd, hwOdd_two]
        abel
  · -- surjective
    intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero toHom⟩
    | add y₁ y₂ h₁ h₂ =>
      obtain ⟨x₁, hx₁⟩ := h₁
      obtain ⟨x₂, hx₂⟩ := h₂
      exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩
    | of k q =>
      induction q using QuotientAddGroup.induction_on with
      | H c =>
        let yOdd : Flag K (2 * k + 1) →₀ ℤ := liftZ K (2 * k + 1) c.1
        have hred0 : redMod2 K (2 * k) (dhSign K (2 * k) yOdd) = 0 := by
          rw [redMod2_dhSign, redMod2_liftZ]
          exact c.2
        let yEven : Flag K (2 * k) →₀ ℤ := - divTwo K (2 * k) (dhSign K (2 * k) yOdd)
        have h2yEven : (2 : ℤ) • yEven = - dhSign K (2 * k) yOdd := by
          simp only [yEven, smul_neg]
          rw [two_smul_divTwo_of_redMod2_eq_zero K (2 * k) _ hred0]
        let z1 : TotSign K :=
          DirectSum.of (fun p => Flag K p →₀ ℤ) (2 * k + 1) yOdd +
            DirectSum.of (fun p => Flag K p →₀ ℤ) (2 * k) yEven
        have hz1 : dTot (dhSign K) (JSign K) false z1 = 0 := by
          refine DFinsupp.ext fun p => ?_
          rw [DirectSum.zero_apply]
          rcases Nat.even_or_odd' p with ⟨j, rfl | rfl⟩
          · rw [dTotSign_false_even]
            dsimp only [z1]
            rw [DirectSum.add_apply, DirectSum.add_apply,
              ds_of_ne _ (by omega : 2 * k ≠ 2 * j + 1), add_zero,
              ds_of_ne _ (by omega : 2 * k + 1 ≠ 2 * j), zero_add]
            by_cases hjk : j = k
            · rcases hjk with rfl
              rw [ds_of_same, ds_of_same, h2yEven, add_neg_cancel]
            · rw [ds_of_ne _ (by omega : 2 * k + 1 ≠ 2 * j + 1),
                ds_of_ne _ (by omega : 2 * k ≠ 2 * j)]
              simp
          · rw [dTotSign_false_odd]
            dsimp only [z1]
            rw [DirectSum.add_apply, ds_of_ne _ (by omega : 2 * k + 1 ≠ 2 * j + 2), zero_add]
            by_cases hjk : 2 * k = 2 * j + 2
            · have hk_eq : k = j + 1 := by omega
              rcases hk_eq with rfl
              change dhSign K (2 * j + 1)
                ((DirectSum.of (fun p => Flag K p →₀ ℤ) (2 * (j + 1)) yEven) (2 * (j + 1))) = 0
              rw [ds_of_same]
              apply two_smul_cancel K (2 * j + 1)
              rw [← map_smul, h2yEven, map_neg, smul_zero, neg_eq_zero]
              exact dhSign_dhSign K (2 * j + 1) yOdd
            · rw [ds_of_ne _ hjk, map_zero]
        refine ⟨Submodule.Quotient.mk ⟨z1, hz1⟩, ?_⟩
        refine DFinsupp.ext fun j => ?_
        change (toFun ⟨z1, hz1⟩) j =
          (DirectSum.of (fun i => HSd K (2 * i + 1)) k (QuotientAddGroup.mk c)) j
        rw [toFun_apply]
        by_cases hjk : j = k
        · rcases hjk with rfl
          rw [ds_of_same]
          change QuotientAddGroup.mk ⟨redMod2 K (2 * j + 1) (z1 (2 * j + 1)), _⟩ =
            QuotientAddGroup.mk c
          congr 1
          ext f
          dsimp only [z1]
          rw [DirectSum.add_apply, ds_of_same,
            ds_of_ne _ (by omega : 2 * j ≠ 2 * j + 1), add_zero, redMod2_liftZ]
        · rw [ds_of_ne _ (Ne.symm hjk)]
          change (QuotientAddGroup.mk ⟨redMod2 K (2 * j + 1) (z1 (2 * j + 1)), _⟩ :
            HSd K (2 * j + 1)) = 0
          rw [QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
            Submodule.coe_subtype, LinearMap.mem_range]
          refine ⟨0, ?_⟩
          change bdrySd K (2 * j + 1) 0 = redMod2 K (2 * j + 1) (z1 (2 * j + 1))
          dsimp only [z1]
          rw [DirectSum.add_apply, ds_of_ne _ (by omega : 2 * k + 1 ≠ 2 * j + 1),
            ds_of_ne _ (by omega : 2 * k ≠ 2 * j + 1), add_zero, map_zero, map_zero]

/-! ### Section 7: Step D (`HSd K n ≃+ HMod2 K n`) and Final Assembly -/

private lemma fin_exists_succAbove_eq {n : ℕ} {j x : Fin (n + 2)} (h : x ≠ j) :
    ∃ y : Fin (n + 1), j.succAbove y = x := by
  by_cases hlt : x.1 < j.1
  · refine ⟨⟨x.1, by omega⟩, ?_⟩
    apply Fin.ext
    simp only [Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at *
    all_goals omega
  · refine ⟨⟨x.1 - 1, by omega⟩, ?_⟩
    apply Fin.ext
    have hgt : j.1 < x.1 := by
      have hne : x.1 ≠ j.1 := fun heq => h (Fin.ext heq)
      omega
    simp only [Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at *
    all_goals omega

section StepD

variable {V : Type} [LinearOrder V]

private lemma bdryMod2_single (K : AbstractSimplicialComplex V) (n : ℕ)
    (σ : SimplicesOfDim K (n + 1)) :
    bdryMod2 K n (Finsupp.single σ (1 : ZMod 2)) =
      ∑ v ∈ σ.1.1.attach, Finsupp.single
        ⟨⟨σ.1.1.erase v.1, mem_faces_of_subset (Finset.erase_subset v.1 σ.1.1)
          (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem v.2, σ.2]; omega))⟩,
          by rw [Finset.card_erase_of_mem v.2, σ.2]; omega⟩ (1 : ZMod 2) := by
  simp only [bdryMod2, Finsupp.linearCombination_single, one_smul]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  ext w
  simp [Finset.mem_erase]

private def minV {K : AbstractSimplicialComplex V} (σ : K.faces) : V :=
  σ.1.min' (nonempty_of_face σ)

private lemma minV_mem {K : AbstractSimplicialComplex V} (σ : K.faces) :
    minV σ ∈ σ.1 :=
  Finset.min'_mem _ _

private lemma minV_le {K : AbstractSimplicialComplex V} (σ : K.faces) {v : V} (hv : v ∈ σ.1) :
    minV σ ≤ v :=
  Finset.min'_le _ _ hv

private def flagVerts {K : AbstractSimplicialComplex V} {n : ℕ} (f : Flag K n) : Fin (n + 1) → V :=
  fun i => minV (f.toFun i)

private def flagImg {K : AbstractSimplicialComplex V} {n : ℕ} (f : Flag K n) : Finset V :=
  Finset.univ.image (flagVerts f)

private lemma flagImg_subset_top {K : AbstractSimplicialComplex V} {n : ℕ} (f : Flag K n) :
    flagImg f ⊆ f.top.1 := by
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
  exact f.strictMono.monotone (Fin.le_last i) (minV_mem (f.toFun i))

private noncomputable def piSd (K : AbstractSimplicialComplex V) (n : ℕ) :
    ChainSd K n →ₗ[ZMod 2] ChainMod2 K n :=
  Finsupp.linearCombination (ZMod 2) fun f : Flag K n =>
    if h : (flagImg f).card = n + 1 then
      Finsupp.single
        ⟨⟨flagImg f, mem_faces_of_subset (flagImg_subset_top f) (Finset.card_pos.mp (by omega))⟩, h⟩
        (1 : ZMod 2)
    else 0

private lemma flagImg_card_eq_iff_injective {K : AbstractSimplicialComplex V} {n : ℕ}
    (f : Flag K n) :
    (flagImg f).card = n + 1 ↔ Function.Injective (flagVerts f) := by
  constructor
  · intro hcard
    have h1 : (Finset.univ.image (flagVerts f)).card = (Finset.univ : Finset (Fin (n + 1))).card := by
      simpa [flagImg] using hcard
    have hinjOn := Finset.injOn_of_card_image_eq h1
    intro a b hab
    exact hinjOn (Finset.mem_univ a) (Finset.mem_univ b) hab
  · intro hinj
    rw [flagImg, Finset.card_image_of_injective _ hinj]
    simp

private lemma bdryMod2_piSd (K : AbstractSimplicialComplex V) (n : ℕ) (x : ChainSd K (n + 1)) :
    bdryMod2 K n (piSd K (n + 1) x) = piSd K n (bdrySd K n x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single f c =>
    have hc : Finsupp.single f c = c • Finsupp.single f (1 : ZMod 2) := by simp
    rw [hc, map_smul, map_smul, map_smul, map_smul]
    congr 1
    by_cases hinj : Function.Injective (flagVerts f)
    · have hcard : (flagImg f).card = n + 2 := (flagImg_card_eq_iff_injective f).mpr hinj
      simp only [piSd, bdrySd, Finsupp.linearCombination_single, one_smul, dif_pos hcard, map_sum]
      rw [bdryMod2_single]
      refine (Finset.sum_nbij (fun j : Fin (n + 2) =>
        (⟨flagVerts f j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩ : {v // v ∈ flagImg f}))
        ?_ ?_ ?_ ?_).symm
      · intro j _; exact Finset.mem_attach _ _
      · intro j₁ _ j₂ _ heq
        exact hinj (congrArg Subtype.val heq)
      · intro w _
        rcases Finset.mem_image.mp w.2 with ⟨j, _, hj⟩
        exact ⟨j, Finset.mem_coe.mpr (Finset.mem_univ j), Subtype.ext hj⟩
      · intro j _
        have hinj_j : Function.Injective (flagVerts (f.face j)) :=
          hinj.comp (Fin.succAbove_right_injective)
        have hcard_j : (flagImg (f.face j)).card = n + 1 :=
          (flagImg_card_eq_iff_injective (f.face j)).mpr hinj_j
        rw [dif_pos hcard_j]
        congr 1
        apply Subtype.ext
        apply Subtype.ext
        dsimp only
        ext v
        simp only [flagImg, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨i, rfl⟩
          refine ⟨fun heq => Fin.succAbove_ne j i (hinj heq), j.succAbove i, rfl⟩
        · rintro ⟨hne, x, rfl⟩
          have hxj : x ≠ j := fun h => hne (congrArg (flagVerts f) h)
          obtain ⟨i, hi⟩ := fin_exists_succAbove_eq hxj
          exact ⟨i, by simp [flagVerts, Flag.face, hi]⟩
    · have hnotcard : (flagImg f).card ≠ n + 2 := by
        intro h
        exact hinj ((flagImg_card_eq_iff_injective f).mp h)
      simp only [piSd, bdrySd, Finsupp.linearCombination_single, one_smul, dif_neg hnotcard,
        map_zero, map_sum]
      symm
      have hex_ab : ∃ a b : Fin (n + 2), a ≠ b ∧ flagVerts f a = flagVerts f b := by
        unfold Function.Injective at hinj
        push Not at hinj
        rcases hinj with ⟨a, b, hv, hne⟩
        exact ⟨a, b, hne, hv⟩
      rcases hex_ab with ⟨a, b, hab, hvab⟩
      have hother : ∀ j : Fin (n + 2), j ≠ a → j ≠ b →
          (if h : (flagImg (f.face j)).card = n + 1 then
            Finsupp.single
              (⟨⟨flagImg (f.face j), mem_faces_of_subset (flagImg_subset_top (f.face j))
                (Finset.card_pos.mp (by omega))⟩, h⟩ : SimplicesOfDim K n) (1 : ZMod 2)
          else 0) = 0 := by
        intro j hja hjb
        rw [dif_neg]
        intro hcardj
        have hinj_j := (flagImg_card_eq_iff_injective (f.face j)).mp hcardj
        obtain ⟨a', ha'⟩ := fin_exists_succAbove_eq hja.symm
        obtain ⟨b', hb'⟩ := fin_exists_succAbove_eq hjb.symm
        have heq_ab' : a' = b' := hinj_j (by
          change flagVerts f (j.succAbove a') = flagVerts f (j.succAbove b')
          rw [ha', hb', hvab])
        exact hab (by rw [← ha', ← hb', heq_ab'])
      have himg_a : flagImg (f.face a) = flagImg f := by
        ext v
        simp only [flagImg, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨a.succAbove i, rfl⟩
        · rintro ⟨x, rfl⟩
          by_cases hxa : x = a
          · subst hxa
            obtain ⟨i, hi⟩ := fin_exists_succAbove_eq hab.symm
            exact ⟨i, by change flagVerts f (x.succAbove i) = flagVerts f x; rw [hi, hvab]⟩
          · obtain ⟨i, hi⟩ := fin_exists_succAbove_eq hxa
            exact ⟨i, by change flagVerts f (a.succAbove i) = flagVerts f x; rw [hi]⟩
      have himg_b : flagImg (f.face b) = flagImg f := by
        ext v
        simp only [flagImg, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨b.succAbove i, rfl⟩
        · rintro ⟨x, rfl⟩
          by_cases hxb : x = b
          · subst hxb
            obtain ⟨i, hi⟩ := fin_exists_succAbove_eq hab
            exact ⟨i, by change flagVerts f (x.succAbove i) = flagVerts f x; rw [hi, hvab]⟩
          · obtain ⟨i, hi⟩ := fin_exists_succAbove_eq hxb
            exact ⟨i, by change flagVerts f (b.succAbove i) = flagVerts f x; rw [hi]⟩
      have heq_ab_term :
          (if h : (flagImg (f.face a)).card = n + 1 then
            Finsupp.single
              (⟨⟨flagImg (f.face a), mem_faces_of_subset (flagImg_subset_top (f.face a))
                (Finset.card_pos.mp (by omega))⟩, h⟩ : SimplicesOfDim K n) (1 : ZMod 2)
          else 0) =
          (if h : (flagImg (f.face b)).card = n + 1 then
            Finsupp.single
              (⟨⟨flagImg (f.face b), mem_faces_of_subset (flagImg_subset_top (f.face b))
                (Finset.card_pos.mp (by omega))⟩, h⟩ : SimplicesOfDim K n) (1 : ZMod 2)
          else 0) := by
        by_cases hc : (flagImg f).card = n + 1
        · have ha' : (flagImg (f.face a)).card = n + 1 := by rw [himg_a]; exact hc
          have hb' : (flagImg (f.face b)).card = n + 1 := by rw [himg_b]; exact hc
          rw [dif_pos ha', dif_pos hb']
          congr 1
          exact Subtype.ext (Subtype.ext (himg_a.trans himg_b.symm))
        · have ha' : (flagImg (f.face a)).card ≠ n + 1 := by rw [himg_a]; exact hc
          have hb' : (flagImg (f.face b)).card ≠ n + 1 := by rw [himg_b]; exact hc
          rw [dif_neg ha', dif_neg hb']
      let T (j : Fin (n + 2)) : ChainMod2 K n :=
        if h : (flagImg (f.face j)).card = n + 1 then
          Finsupp.single
            (⟨⟨flagImg (f.face j), mem_faces_of_subset (flagImg_subset_top (f.face j))
              (Finset.card_pos.mp (by omega))⟩, h⟩ : SimplicesOfDim K n) (1 : ZMod 2)
        else 0
      change ∑ j : Fin (n + 2), T j = 0
      rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin (n + 2))))]
      · rw [Finset.sum_pair hab]
        dsimp only [T]
        rw [heq_ab_term]
        exact finsupp_zmod2_add_self _
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact hother j hj.1 hj.2

private noncomputable def coneSd (K : AbstractSimplicialComplex V) (σ : K.faces) (n : ℕ) :
    ChainSd K n →ₗ[ZMod 2] ChainSd K (n + 1) :=
  Finsupp.linearCombination (ZMod 2) fun g : Flag K n =>
    if h : g.top.1 ⊂ σ.1 then Finsupp.single (g.snoc σ h) (1 : ZMod 2) else 0

private lemma coneSd_support (K : AbstractSimplicialComplex V) (σ : K.faces) (n : ℕ)
    (c : ChainSd K n) (f : Flag K (n + 1)) (hf : f ∈ (coneSd K σ n c).support) :
    f.top = σ := by
  classical
  rw [Finsupp.mem_support_iff] at hf
  by_contra hne
  apply hf
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun g _ => ?_
  have hc : Finsupp.single g (c g) = (c g) • Finsupp.single g (1 : ZMod 2) := by simp
  rw [hc, map_smul, Finsupp.smul_apply]
  simp only [coneSd, Finsupp.linearCombination_single, one_smul]
  split_ifs with hlt
  · rw [Finsupp.single_apply, if_neg]
    · simp
    · intro heq
      apply hne
      have := congrArg Flag.top heq
      rw [Flag.snoc_top] at this
      exact this.symm
  · simp

private lemma bdrySd_coneSd_zero_single (K : AbstractSimplicialComplex V) (σ : K.faces)
    (g : Flag K 0) (hsub : g.top.1 ⊆ σ.1) :
    bdrySd K 0 (coneSd K σ 0 (Finsupp.single g (1 : ZMod 2))) =
      Finsupp.single g (1 : ZMod 2) + Finsupp.single (Flag.flag0 σ) (1 : ZMod 2) := by
  by_cases hlt : g.top.1 ⊂ σ.1
  · simp only [coneSd, Finsupp.linearCombination_single, one_smul, dif_pos hlt, bdrySd]
    rw [Fin.sum_univ_two]
    have hf0 : (g.snoc σ hlt).face 0 = Flag.flag0 σ := by
      apply Flag.ext
      intro i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp [Flag.face, Flag.snoc, Flag.flag0, Fin.succAbove]
    have hf1 : (g.snoc σ hlt).face 1 = g := Flag.snoc_face_last g σ hlt
    rw [hf0, hf1, add_comm]
  · simp only [coneSd, Finsupp.linearCombination_single, one_smul, dif_neg hlt, map_zero]
    have heq : g.top = σ := Subtype.ext ((lt_or_eq_of_le hsub).resolve_left hlt)
    have hgf : g = Flag.flag0 σ := by
      apply Flag.ext
      intro i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      exact heq
    rw [hgf, finsupp_zmod2_add_self]

private lemma bdrySd_coneSd_succ_single (K : AbstractSimplicialComplex V) (σ : K.faces) (n : ℕ)
    (g : Flag K (n + 1)) (hsub : g.top.1 ⊆ σ.1) :
    bdrySd K (n + 1) (coneSd K σ (n + 1) (Finsupp.single g (1 : ZMod 2))) +
      coneSd K σ n (bdrySd K n (Finsupp.single g (1 : ZMod 2))) =
      Finsupp.single g (1 : ZMod 2) := by
  by_cases hlt : g.top.1 ⊂ σ.1
  · have h1 : bdrySd K (n + 1) (coneSd K σ (n + 1) (Finsupp.single g (1 : ZMod 2))) =
        (∑ j : Fin (n + 2), Finsupp.single
          ((g.face j).snoc σ (lt_of_le_of_lt (g.face_top_subset_top j) hlt)) (1 : ZMod 2)) +
        Finsupp.single g (1 : ZMod 2) := by
      simp only [coneSd, Finsupp.linearCombination_single, one_smul, dif_pos hlt, bdrySd]
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Flag.snoc_face_castSucc]
      · rw [Flag.snoc_face_last]
    have h2 : coneSd K σ n (bdrySd K n (Finsupp.single g (1 : ZMod 2))) =
        ∑ j : Fin (n + 2), Finsupp.single
          ((g.face j).snoc σ (lt_of_le_of_lt (g.face_top_subset_top j) hlt)) (1 : ZMod 2) := by
      simp only [bdrySd, Finsupp.linearCombination_single, one_smul, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hltj : (g.face j).top.1 ⊂ σ.1 := lt_of_le_of_lt (g.face_top_subset_top j) hlt
      simp only [coneSd, Finsupp.linearCombination_single, one_smul, dif_pos hltj]
    rw [h1, h2]
    calc (∑ j : Fin (n + 2), Finsupp.single ((g.face j).snoc σ _) (1 : ZMod 2)) +
          Finsupp.single g (1 : ZMod 2) +
          (∑ j : Fin (n + 2), Finsupp.single ((g.face j).snoc σ _) (1 : ZMod 2))
        = ((∑ j : Fin (n + 2), Finsupp.single ((g.face j).snoc σ _) (1 : ZMod 2)) +
            (∑ j : Fin (n + 2), Finsupp.single ((g.face j).snoc σ _) (1 : ZMod 2))) +
          Finsupp.single g (1 : ZMod 2) := by abel
      _ = Finsupp.single g (1 : ZMod 2) := by rw [finsupp_zmod2_add_self, zero_add]
  · have heq : g.top = σ := Subtype.ext ((lt_or_eq_of_le hsub).resolve_left hlt)
    have h1 : bdrySd K (n + 1) (coneSd K σ (n + 1) (Finsupp.single g (1 : ZMod 2))) = 0 := by
      simp only [coneSd, Finsupp.linearCombination_single, one_smul, dif_neg hlt, map_zero]
    rw [h1, zero_add]
    simp only [bdrySd, Finsupp.linearCombination_single, one_smul, map_sum]
    rw [Fin.sum_univ_castSucc]
    have hrest : ∑ j : Fin (n + 1), coneSd K σ n (Finsupp.single (g.face j.castSucc) (1 : ZMod 2)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have htop : (g.face j.castSucc).top = g.top := by
        simp only [Flag.top, Flag.face]
        congr 1
        apply Fin.ext
        simp only [Fin.succAbove, Fin.lt_def]
        split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at *
        all_goals omega
      have hnot : ¬ (g.face j.castSucc).top.1 ⊂ σ.1 := by
        rw [htop, heq]
        exact lt_irrefl _
      simp only [coneSd, Finsupp.linearCombination_single, one_smul, dif_neg hnot]
    have hlast : coneSd K σ n (Finsupp.single (g.face (Fin.last (n + 1))) (1 : ZMod 2)) =
        Finsupp.single g (1 : ZMod 2) := by
      have hlt_last : (g.face (Fin.last (n + 1))).top.1 ⊂ σ.1 := by
        rw [← heq]
        exact g.strictMono (by simp [Fin.succAbove, Fin.last])
      simp only [coneSd, Finsupp.linearCombination_single, one_smul, dif_pos hlt_last]
      congr 1
      have hsnoc : (g.face (Fin.last (n + 1))).snoc σ hlt_last =
          (g.face (Fin.last (n + 1))).snoc g.top (g.strictMono (by simp [Fin.succAbove, Fin.last])) := by
        apply Flag.ext
        intro i
        simp only [Flag.snoc]
        split_ifs
        · rfl
        · exact heq.symm
      rw [hsnoc, Flag.snoc_face_last_self]
    rw [hrest, zero_add, hlast]

private lemma bdrySd_coneSd_succ (K : AbstractSimplicialComplex V) (σ : K.faces) (n : ℕ)
    (c : ChainSd K (n + 1)) (hc : ∀ g ∈ c.support, g.top.1 ⊆ σ.1) :
    bdrySd K (n + 1) (coneSd K σ (n + 1) c) + coneSd K σ n (bdrySd K n c) = c := by
  classical
  conv_lhs => rw [← Finsupp.sum_single c]
  conv_rhs => rw [← Finsupp.sum_single c]
  simp only [Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g hg => ?_
  have h1 : Finsupp.single g (c g) = (c g) • Finsupp.single g (1 : ZMod 2) := by simp
  rw [h1, map_smul, map_smul, map_smul, map_smul, ← smul_add,
    bdrySd_coneSd_succ_single K σ n g (hc g hg)]

private noncomputable def sdMap (K : AbstractSimplicialComplex V) :
    ∀ n : ℕ, ChainMod2 K n →ₗ[ZMod 2] ChainSd K n
  | 0 => Finsupp.linearCombination (ZMod 2) fun σ : SimplicesOfDim K 0 =>
      Finsupp.single (Flag.flag0 σ.1) (1 : ZMod 2)
  | n + 1 => Finsupp.linearCombination (ZMod 2) fun σ : SimplicesOfDim K (n + 1) =>
      coneSd K σ.1 n (sdMap K n (bdryMod2 K n (Finsupp.single σ (1 : ZMod 2))))

private lemma sdMap_support (K : AbstractSimplicialComplex V) (n : ℕ)
    (σ : SimplicesOfDim K n) (f : Flag K n)
    (hf : f ∈ (sdMap K n (Finsupp.single σ (1 : ZMod 2))).support) :
    f.top = σ.1 := by
  classical
  cases n with
  | zero =>
    simp only [sdMap, Finsupp.linearCombination_single, one_smul] at hf
    rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hf
    have heq : Flag.flag0 σ.1 = f := by
      by_contra hne
      rw [if_neg hne] at hf
      exact hf rfl
    rw [← heq]
    rfl
  | succ m =>
    simp only [sdMap, Finsupp.linearCombination_single, one_smul] at hf
    exact coneSd_support K σ.1 m _ f hf

private lemma bdrySd_sdMap (K : AbstractSimplicialComplex V) :
    ∀ (n : ℕ) (x : ChainMod2 K (n + 1)),
      bdrySd K n (sdMap K (n + 1) x) = sdMap K n (bdryMod2 K n x)
  | 0, x => by
    classical
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single σ c =>
      have hc : Finsupp.single σ c = c • Finsupp.single σ (1 : ZMod 2) := by simp
      rw [hc, map_smul, map_smul, map_smul, map_smul]
      congr 1
      simp only [sdMap, Finsupp.linearCombination_single, one_smul]
      rw [bdryMod2_single, map_sum, map_sum, map_sum]
      have hterm : ∀ v ∈ σ.1.1.attach,
          bdrySd K 0 (coneSd K σ.1 0 (Finsupp.linearCombination (ZMod 2)
            (fun τ : SimplicesOfDim K 0 => Finsupp.single (Flag.flag0 τ.1) (1 : ZMod 2))
            (Finsupp.single
              ⟨⟨σ.1.1.erase v.1, mem_faces_of_subset (Finset.erase_subset v.1 σ.1.1)
                (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem v.2, σ.2]; omega))⟩,
                by rw [Finset.card_erase_of_mem v.2, σ.2]⟩ (1 : ZMod 2)))) =
            Finsupp.single (Flag.flag0 ⟨σ.1.1.erase v.1,
              mem_faces_of_subset (Finset.erase_subset v.1 σ.1.1)
                (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem v.2, σ.2]; omega))⟩) (1 : ZMod 2) +
            Finsupp.single (Flag.flag0 σ.1) (1 : ZMod 2) := by
        intro v _
        simp only [Finsupp.linearCombination_single, one_smul]
        exact bdrySd_coneSd_zero_single K σ.1 _ (Finset.erase_subset v.1 σ.1.1)
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach]
      have h2 : σ.1.1.card • Finsupp.single (Flag.flag0 σ.1) (1 : ZMod 2) = 0 := by
        rw [σ.2, two_nsmul]; exact finsupp_zmod2_add_self _
      rw [h2, add_zero]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp
  | n + 1, x => by
    classical
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single σ c =>
      have hc : Finsupp.single σ c = c • Finsupp.single σ (1 : ZMod 2) := by simp
      rw [hc, map_smul, map_smul, map_smul, map_smul]
      congr 1
      simp only [sdMap, Finsupp.linearCombination_single, one_smul]
      set y := sdMap K (n + 1) (bdryMod2 K (n + 1) (Finsupp.single σ (1 : ZMod 2)))
      have hy_supp : ∀ g ∈ y.support, g.top.1 ⊆ σ.1.1 := by
        intro g hg
        rw [Finsupp.mem_support_iff] at hg
        by_contra hnot
        apply hg
        simp only [y, bdryMod2_single, map_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun v _ => ?_
        by_contra hne
        have hmem := Finsupp.mem_support_iff.mpr hne
        have htop := sdMap_support K (n + 1) _ g hmem
        apply hnot
        rw [htop]
        exact Finset.erase_subset v.1 σ.1.1
      have hcone := bdrySd_coneSd_succ K σ.1 n y hy_supp
      have hbdry_y : bdrySd K n y = 0 := by
        dsimp only [y]
        rw [bdrySd_sdMap K n]
        have hbb := congrArg (fun f => f (Finsupp.single σ (1 : ZMod 2)))
          (bdryMod2_comp_bdryMod2 K n)
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hbb
        rw [hbb, map_zero]
      rw [hbdry_y, map_zero, add_zero] at hcone
      exact hcone

private lemma piSd_sdMap (K : AbstractSimplicialComplex V) :
    ∀ (n : ℕ) (x : ChainMod2 K n), piSd K n (sdMap K n x) = x
  | 0, x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single σ c =>
      have hc : Finsupp.single σ c = c • Finsupp.single σ (1 : ZMod 2) := by simp
      rw [hc, map_smul, map_smul]
      congr 1
      simp only [sdMap, piSd, Finsupp.linearCombination_single, one_smul]
      have himg : flagImg (Flag.flag0 σ.1) = σ.1.1 := by
        have h1 : σ.1.1.card = 1 := σ.2
        rcases Finset.card_eq_one.mp h1 with ⟨w, hw⟩
        have hmin : minV σ.1 = w := by
          have hm := minV_mem σ.1
          rw [hw, Finset.mem_singleton] at hm
          exact hm
        rw [hw]
        ext v
        simp [flagImg, flagVerts, Flag.flag0, hmin]
      have hcard : (flagImg (Flag.flag0 σ.1)).card = 1 := by rw [himg]; exact σ.2
      rw [dif_pos hcard]
      congr 1
      exact Subtype.ext (Subtype.ext himg)
  | n + 1, x => by
    classical
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single σ c =>
      have hc : Finsupp.single σ c = c • Finsupp.single σ (1 : ZMod 2) := by simp
      rw [hc, map_smul, map_smul]
      congr 1
      simp only [sdMap, Finsupp.linearCombination_single, one_smul]
      rw [bdryMod2_single, map_sum, map_sum, map_sum]
      let m : V := minV σ.1
      have hm_mem : m ∈ σ.1.1 := minV_mem σ.1
      rw [Finset.sum_eq_single ⟨m, hm_mem⟩]
      · -- v = m: lift_σ (piSd n (sdMap n (single τ 1))) = single σ 1
        let τ : SimplicesOfDim K n :=
          ⟨⟨σ.1.1.erase m, mem_faces_of_subset (Finset.erase_subset m σ.1.1)
            (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hm_mem, σ.2]; omega))⟩,
            by rw [Finset.card_erase_of_mem hm_mem, σ.2]; omega⟩
        let liftσ : ChainMod2 K n →ₗ[ZMod 2] ChainMod2 K (n + 1) :=
          (Finsupp.lapply τ).smulRight (Finsupp.single σ (1 : ZMod 2))
        have hlift_single : ∀ g : Flag K n, g.top = τ.1 →
            piSd K (n + 1) (coneSd K σ.1 n (Finsupp.single g (1 : ZMod 2))) =
              liftσ (piSd K n (Finsupp.single g (1 : ZMod 2))) := by
          intro g hg
          have hlt : g.top.1 ⊂ σ.1.1 := by
            rw [hg]
            exact Finset.erase_ssubset hm_mem
          simp only [coneSd, piSd, Finsupp.linearCombination_single, one_smul, dif_pos hlt]
          have hsub_g : flagImg g ⊆ τ.1.1 := by
            rw [← hg]; exact flagImg_subset_top g
          have hm_not : m ∉ flagImg g := fun h => Finset.notMem_erase m σ.1.1 (hsub_g h)
          have himg_snoc : flagImg (g.snoc σ.1 hlt) = insert m (flagImg g) := by
            ext v
            simp only [flagImg, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨i, rfl⟩
              by_cases hi : i.1 ≤ n
              · right; exact ⟨⟨i.1, Nat.lt_succ_of_le hi⟩, by simp [flagVerts, Flag.snoc, hi]⟩
              · left; simp [flagVerts, Flag.snoc, hi, m]
            · rintro (rfl | ⟨i, rfl⟩)
              · exact ⟨Fin.last (n + 1), by simp [flagVerts, Flag.snoc, Fin.last, m]⟩
              · exact ⟨i.castSucc, by simp [flagVerts, Flag.snoc, Nat.le_of_lt_succ i.2]⟩
          have hcard_snoc : (flagImg (g.snoc σ.1 hlt)).card = (flagImg g).card + 1 := by
            rw [himg_snoc, Finset.card_insert_of_notMem hm_not]
          by_cases hc : (flagImg g).card = n + 1
          · have hc2 : (flagImg (g.snoc σ.1 hlt)).card = n + 2 := by omega
            rw [dif_pos hc2, dif_pos hc]
            have hg_eq : flagImg g = τ.1.1 :=
              Finset.eq_of_subset_of_card_le hsub_g (by rw [τ.2, hc])
            have hsnoc_eq : flagImg (g.snoc σ.1 hlt) = σ.1.1 := by
              rw [himg_snoc, hg_eq]
              exact Finset.insert_erase hm_mem
            have hτ_eq : (⟨⟨flagImg g, mem_faces_of_subset (flagImg_subset_top g)
                (Finset.card_pos.mp (by omega))⟩, hc⟩ : SimplicesOfDim K n) = τ :=
              Subtype.ext (Subtype.ext hg_eq)
            have hσ_eq : (⟨⟨flagImg (g.snoc σ.1 hlt), mem_faces_of_subset
                (flagImg_subset_top (g.snoc σ.1 hlt)) (Finset.card_pos.mp (by omega))⟩, hc2⟩ :
                SimplicesOfDim K (n + 1)) = σ :=
              Subtype.ext (Subtype.ext hsnoc_eq)
            rw [hτ_eq, hσ_eq]
            simp [liftσ]
          · have hc2 : (flagImg (g.snoc σ.1 hlt)).card ≠ n + 2 := by omega
            rw [dif_neg hc2, dif_neg hc, map_zero]
        have hlift_gen : ∀ y : ChainSd K n, (∀ g ∈ y.support, g.top = τ.1) →
            piSd K (n + 1) (coneSd K σ.1 n y) = liftσ (piSd K n y) := by
          intro y hy
          conv_lhs => rw [← Finsupp.sum_single y]
          conv_rhs => rw [← Finsupp.sum_single y]
          simp only [Finsupp.sum, map_sum]
          refine Finset.sum_congr rfl fun g hg => ?_
          have h1 : Finsupp.single g (y g) = (y g) • Finsupp.single g (1 : ZMod 2) := by simp
          rw [h1, map_smul, map_smul, map_smul, map_smul, hlift_single g (hy g hg)]
        change piSd K (n + 1) (coneSd K σ.1 n (sdMap K n (Finsupp.single τ (1 : ZMod 2)))) = _
        rw [hlift_gen _ (sdMap_support K n τ), piSd_sdMap K n]
        simp [liftσ]
      · -- v ≠ m: minV (σ.erase v) = m = minV σ, so piSd kills cone
        intro v _ hvm
        have hvne : v.1 ≠ m := fun h => hvm (Subtype.ext h)
        let τv : SimplicesOfDim K n :=
          ⟨⟨σ.1.1.erase v.1, mem_faces_of_subset (Finset.erase_subset v.1 σ.1.1)
            (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem v.2, σ.2]; omega))⟩,
            by rw [Finset.card_erase_of_mem v.2, σ.2]; omega⟩
        change piSd K (n + 1) (coneSd K σ.1 n (sdMap K n (Finsupp.single τv (1 : ZMod 2)))) = 0
        set y := sdMap K n (Finsupp.single τv (1 : ZMod 2))
        rw [← Finsupp.sum_single y, Finsupp.sum, map_sum, map_sum]
        refine Finset.sum_eq_zero fun g hg => ?_
        have h1 : Finsupp.single g (y g) = (y g) • Finsupp.single g (1 : ZMod 2) := by simp
        rw [h1, map_smul, map_smul]
        suffices h0 : piSd K (n + 1) (coneSd K σ.1 n (Finsupp.single g (1 : ZMod 2))) = 0 by
          simp [h0]
        have htop : g.top = τv.1 := sdMap_support K n τv g hg
        have hlt : g.top.1 ⊂ σ.1.1 := by
          rw [htop]; exact Finset.erase_ssubset v.2
        simp only [coneSd, piSd, Finsupp.linearCombination_single, one_smul, dif_pos hlt]
        rw [dif_neg]
        intro hcard
        have hinj := (flagImg_card_eq_iff_injective (g.snoc σ.1 hlt)).mp hcard
        have hm_in_τv : m ∈ τv.1.1 := Finset.mem_erase.mpr ⟨hvne.symm, hm_mem⟩
        have hmin_τv : minV τv.1 = m := by
          apply le_antisymm
          · exact minV_le τv.1 hm_in_τv
          · exact minV_le σ.1 (Finset.erase_subset v.1 σ.1.1 (minV_mem τv.1))
        have hsame : flagVerts (g.snoc σ.1 hlt) (Fin.last n).castSucc =
            flagVerts (g.snoc σ.1 hlt) (Fin.last (n + 1)) := by
          simp only [flagVerts, Flag.snoc, Fin.val_castSucc, Fin.val_last, le_refl, ↓reduceDIte]
          have hnotle : ¬ n + 1 ≤ n := by omega
          rw [dif_neg hnotle]
          change minV g.top = minV σ.1
          rw [htop, hmin_τv]
        have heq_idx := hinj hsame
        have hval := congrArg Fin.val heq_idx
        simp at hval
      · intro habs; exact (habs (Finset.mem_attach _ _)).elim

private noncomputable def homotopySd (K : AbstractSimplicialComplex V) :
    ∀ n : ℕ, ChainSd K n →ₗ[ZMod 2] ChainSd K (n + 1)
  | 0 => Finsupp.linearCombination (ZMod 2) fun f : Flag K 0 =>
      coneSd K f.top 0 (sdMap K 0 (piSd K 0 (Finsupp.single f (1 : ZMod 2))) +
        Finsupp.single f (1 : ZMod 2))
  | n + 1 => Finsupp.linearCombination (ZMod 2) fun f : Flag K (n + 1) =>
      coneSd K f.top (n + 1)
        (sdMap K (n + 1) (piSd K (n + 1) (Finsupp.single f (1 : ZMod 2))) +
          Finsupp.single f (1 : ZMod 2) +
          homotopySd K n (bdrySd K n (Finsupp.single f (1 : ZMod 2))))

private lemma homotopySd_support (K : AbstractSimplicialComplex V) (n : ℕ)
    (f : Flag K n) (g : Flag K (n + 1))
    (hg : g ∈ (homotopySd K n (Finsupp.single f (1 : ZMod 2))).support) :
    g.top = f.top := by
  cases n with
  | zero =>
    simp only [homotopySd, Finsupp.linearCombination_single, one_smul] at hg
    exact coneSd_support K f.top 0 _ g hg
  | succ m =>
    simp only [homotopySd, Finsupp.linearCombination_single, one_smul] at hg
    exact coneSd_support K f.top (m + 1) _ g hg

private lemma bdrySd_homotopySd_zero (K : AbstractSimplicialComplex V) (c : ChainSd K 0) :
    bdrySd K 0 (homotopySd K 0 c) = sdMap K 0 (piSd K 0 c) + c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    abel
  | single f r =>
    have hr : Finsupp.single f r = r • Finsupp.single f (1 : ZMod 2) := by simp
    rw [hr, map_smul, map_smul, map_smul, map_smul, ← smul_add]
    apply congrArg (r • ·)
    simp only [homotopySd, Finsupp.linearCombination_single, one_smul]
    have himg : flagImg f = {minV f.top} := by
      ext v
      simp only [flagImg, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        rfl
      · rintro rfl
        exact ⟨0, rfl⟩
    have hcard : (flagImg f).card = 1 := by rw [himg]; simp
    let σf : K.faces := ⟨flagImg f, mem_faces_of_subset (flagImg_subset_top f)
      (Finset.card_pos.mp (by omega))⟩
    have hpi : piSd K 0 (Finsupp.single f (1 : ZMod 2)) =
        Finsupp.single (⟨σf, hcard⟩ : SimplicesOfDim K 0) (1 : ZMod 2) := by
      simp [piSd, dif_pos hcard, σf]
    rw [hpi]
    simp only [sdMap, Finsupp.linearCombination_single, one_smul, map_add]
    rw [bdrySd_coneSd_zero_single K f.top (Flag.flag0 σf) (flagImg_subset_top f),
      bdrySd_coneSd_zero_single K f.top f (Finset.Subset.refl _)]
    calc (Finsupp.single (Flag.flag0 σf) (1 : ZMod 2) + Finsupp.single (Flag.flag0 f.top) (1 : ZMod 2)) +
          (Finsupp.single f (1 : ZMod 2) + Finsupp.single (Flag.flag0 f.top) (1 : ZMod 2))
        = (Finsupp.single (Flag.flag0 σf) (1 : ZMod 2) + Finsupp.single f (1 : ZMod 2)) +
          (Finsupp.single (Flag.flag0 f.top) (1 : ZMod 2) + Finsupp.single (Flag.flag0 f.top) (1 : ZMod 2)) := by
          abel
      _ = Finsupp.single (Flag.flag0 σf) (1 : ZMod 2) + Finsupp.single f (1 : ZMod 2) := by
          rw [finsupp_zmod2_add_self, add_zero]

private lemma bdrySd_homotopySd_succ (K : AbstractSimplicialComplex V) :
    ∀ (n : ℕ) (c : ChainSd K (n + 1)),
      bdrySd K (n + 1) (homotopySd K (n + 1) c) + homotopySd K n (bdrySd K n c) =
        sdMap K (n + 1) (piSd K (n + 1) c) + c
  | n, c => by
    classical
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add]
      calc bdrySd K (n + 1) (homotopySd K (n + 1) a) + bdrySd K (n + 1) (homotopySd K (n + 1) b) +
            (homotopySd K n (bdrySd K n a) + homotopySd K n (bdrySd K n b))
          = (bdrySd K (n + 1) (homotopySd K (n + 1) a) + homotopySd K n (bdrySd K n a)) +
            (bdrySd K (n + 1) (homotopySd K (n + 1) b) + homotopySd K n (bdrySd K n b)) := by abel
        _ = (sdMap K (n + 1) (piSd K (n + 1) a) + a) + (sdMap K (n + 1) (piSd K (n + 1) b) + b) := by
            rw [ha, hb]
        _ = sdMap K (n + 1) (piSd K (n + 1) a) + sdMap K (n + 1) (piSd K (n + 1) b) + (a + b) := by
            abel
    | single f r =>
      have hr : Finsupp.single f r = r • Finsupp.single f (1 : ZMod 2) := by simp
      rw [hr, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_add]
      apply congrArg (r • ·)
      set x : ChainSd K (n + 1) :=
        sdMap K (n + 1) (piSd K (n + 1) (Finsupp.single f (1 : ZMod 2))) +
          Finsupp.single f (1 : ZMod 2) +
          homotopySd K n (bdrySd K n (Finsupp.single f (1 : ZMod 2)))
      have hx_supp : ∀ g ∈ x.support, g.top.1 ⊆ f.top.1 := by
        intro g hg
        rw [Finsupp.mem_support_iff] at hg
        by_contra hnot
        apply hg
        have h1 : (sdMap K (n + 1) (piSd K (n + 1) (Finsupp.single f (1 : ZMod 2)))) g = 0 := by
          simp only [piSd, Finsupp.linearCombination_single, one_smul]
          split_ifs with hcard
          · by_contra hne
            have htop := sdMap_support K (n + 1) _ g (Finsupp.mem_support_iff.mpr hne)
            apply hnot
            rw [htop]
            exact flagImg_subset_top f
          · simp
        have h2 : (Finsupp.single f (1 : ZMod 2)) g = 0 := by
          rw [Finsupp.single_apply, if_neg]
          intro heq
          apply hnot
          rw [heq]
        have h3 : (homotopySd K n (bdrySd K n (Finsupp.single f (1 : ZMod 2)))) g = 0 := by
          simp only [bdrySd, Finsupp.linearCombination_single, one_smul, map_sum,
            Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          by_contra hne
          have htop := homotopySd_support K n (f.face j) g (Finsupp.mem_support_iff.mpr hne)
          apply hnot
          rw [htop]
          exact f.face_top_subset_top j
        simp [x, h1, h2, h3]
      have hbdry_x : bdrySd K n x = 0 := by
        dsimp only [x]
        rw [map_add, map_add, bdrySd_sdMap, bdryMod2_piSd]
        have hH : bdrySd K n (homotopySd K n (bdrySd K n (Finsupp.single f (1 : ZMod 2)))) =
            sdMap K n (piSd K n (bdrySd K n (Finsupp.single f (1 : ZMod 2)))) +
              bdrySd K n (Finsupp.single f (1 : ZMod 2)) := by
          cases n with
          | zero => exact bdrySd_homotopySd_zero K _
          | succ m =>
            have hih := bdrySd_homotopySd_succ K m (bdrySd K (m + 1) (Finsupp.single f (1 : ZMod 2)))
            rw [bdrySd_comp_bdrySd K m, map_zero, add_zero] at hih
            exact hih
        rw [hH]
        exact finsupp_zmod2_add_self _
      have hcone := bdrySd_coneSd_succ K f.top n x hx_supp
      rw [hbdry_x, map_zero, add_zero] at hcone
      have hHdef : homotopySd K (n + 1) (Finsupp.single f (1 : ZMod 2)) = coneSd K f.top (n + 1) x := by
        simp [homotopySd, x]
      rw [hHdef, hcone]
      dsimp only [x]
      rw [add_assoc, finsupp_zmod2_add_self, add_zero]

private noncomputable def stepD_equiv (K : AbstractSimplicialComplex V) (n : ℕ) :
    HSd K n ≃+ HMod2 K n := by
  have hpi_cyc : ∀ z : cyclesSd K n, piSd K n z.1 ∈ cyclesMod2 K n := by
    intro z
    cases n with
    | zero => trivial
    | succ k =>
      change bdryMod2 K k (piSd K (k + 1) z.1) = 0
      rw [bdryMod2_piSd, z.2, map_zero]
  have hsd_cyc : ∀ z : cyclesMod2 K n, sdMap K n z.1 ∈ cyclesSd K n := by
    intro z
    cases n with
    | zero => trivial
    | succ k =>
      change bdrySd K k (sdMap K (k + 1) z.1) = 0
      rw [bdrySd_sdMap, z.2, map_zero]
  let piKer : ↥(cyclesSd K n) →+ HMod2 K n :=
    { toFun := fun z => QuotientAddGroup.mk ⟨piSd K n z.1, hpi_cyc z⟩
      map_zero' := by
        change (QuotientAddGroup.mk (⟨piSd K n 0, _⟩ : ↥(cyclesMod2 K n)) : HMod2 K n) = 0
        rw [QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
          Submodule.coe_subtype, LinearMap.mem_range]
        exact ⟨0, by simp⟩
      map_add' := fun z₁ z₂ => by
        rw [← QuotientAddGroup.mk_add]
        congr 1; ext f; simp [map_add] }
  let sdKer : ↥(cyclesMod2 K n) →+ HSd K n :=
    { toFun := fun z => QuotientAddGroup.mk ⟨sdMap K n z.1, hsd_cyc z⟩
      map_zero' := by
        change (QuotientAddGroup.mk (⟨sdMap K n 0, _⟩ : ↥(cyclesSd K n)) : HSd K n) = 0
        rw [QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
          Submodule.coe_subtype, LinearMap.mem_range]
        exact ⟨0, by simp⟩
      map_add' := fun z₁ z₂ => by
        rw [← QuotientAddGroup.mk_add]
        congr 1; ext f; simp [map_add] }
  let piHom : HSd K n →+ HMod2 K n :=
    QuotientAddGroup.lift _ piKer (by
      intro z hz
      rw [Submodule.mem_toAddSubgroup, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range] at hz
      obtain ⟨w, hw⟩ := hz
      change (QuotientAddGroup.mk (⟨piSd K n z.1, _⟩ : ↥(cyclesMod2 K n)) : HMod2 K n) = 0
      rw [QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
        Submodule.coe_subtype, LinearMap.mem_range]
      exact ⟨piSd K (n + 1) w, by rw [bdryMod2_piSd, hw]⟩)
  let sdHom : HMod2 K n →+ HSd K n :=
    QuotientAddGroup.lift _ sdKer (by
      intro z hz
      rw [Submodule.mem_toAddSubgroup, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range] at hz
      obtain ⟨w, hw⟩ := hz
      change (QuotientAddGroup.mk (⟨sdMap K n z.1, _⟩ : ↥(cyclesSd K n)) : HSd K n) = 0
      rw [QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
        Submodule.coe_subtype, LinearMap.mem_range]
      exact ⟨sdMap K (n + 1) w, by rw [bdrySd_sdMap, hw]⟩)
  refine
    { toFun := piHom
      invFun := sdHom
      map_add' := piHom.map_add
      left_inv := fun x => by
        induction x using QuotientAddGroup.induction_on with
        | H z =>
          change QuotientAddGroup.mk ⟨sdMap K n (piSd K n z.1), _⟩ = QuotientAddGroup.mk z
          rw [QuotientAddGroup.eq, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
            Submodule.coe_subtype, LinearMap.mem_range]
          refine ⟨homotopySd K n z.1, ?_⟩
          change bdrySd K n (homotopySd K n z.1) = -(sdMap K n (piSd K n z.1)) + z.1
          rw [finsupp_zmod2_neg]
          cases n with
          | zero => exact bdrySd_homotopySd_zero K z.1
          | succ k =>
            have h := bdrySd_homotopySd_succ K k z.1
            have hz0 : bdrySd K k z.1 = 0 := z.2
            rw [hz0, map_zero, add_zero] at h
            exact h
      right_inv := fun x => by
        induction x using QuotientAddGroup.induction_on with
        | H z =>
          change QuotientAddGroup.mk ⟨piSd K n (sdMap K n z.1), _⟩ = QuotientAddGroup.mk z
          congr 1
          exact Subtype.ext (piSd_sdMap K n z.1) }

end StepD

private noncomputable def directSumMapEquiv {A B : ℕ → Type*}
    [∀ k, AddCommGroup (A k)] [∀ k, AddCommGroup (B k)]
    (e : ∀ k, A k ≃+ B k) :
    DirectSum ℕ A ≃+ DirectSum ℕ B :=
  let fwd : DirectSum ℕ A →+ DirectSum ℕ B :=
    DirectSum.toAddMonoid fun k => (DirectSum.of B k).comp (e k).toAddMonoidHom
  let inv : DirectSum ℕ B →+ DirectSum ℕ A :=
    DirectSum.toAddMonoid fun k => (DirectSum.of A k).comp (e k).symm.toAddMonoidHom
  { toFun := fwd
    invFun := inv
    map_add' := fwd.map_add
    left_inv := fun x => by
      induction x using DirectSum.induction_on with
      | zero => simp [fwd, inv]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | of k a => simp [fwd, inv]
    right_inv := fun x => by
      induction x using DirectSum.induction_on with
      | zero => simp [fwd, inv]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | of k a => simp [fwd, inv] }

private noncomputable def mainEvenEquiv {V : Type} (K : AbstractSimplicialComplex V) :
    HPerEven K ≃+ HMod2Even K := by
  letI : LinearOrder V := by classical exact linearOrderOfSTO WellOrderingRel
  have h1 : HPerEven K ≃+ H2 (dPer K false) (dPer K true) := by
    rw [dPer_false, dPer_true]
  exact h1.trans
    ((totP_equiv_HPer K false).symm.trans
      ((totP_equiv_totSign K false).trans
        ((totSignOddEquiv K).trans
          (directSumMapEquiv fun k => stepD_equiv K (2 * k)))))

private noncomputable def mainOddEquiv {V : Type} (K : AbstractSimplicialComplex V) :
    HPerOdd K ≃+ HMod2Odd K := by
  letI : LinearOrder V := by classical exact linearOrderOfSTO WellOrderingRel
  have h1 : HPerOdd K ≃+ H2 (dPer K true) (dPer K false) := by
    rw [dPer_true, dPer_false]
  exact h1.trans
    ((totP_equiv_HPer K true).symm.trans
      ((totP_equiv_totSign K true).trans
        ((totSignEvenEquiv K).trans
          (directSumMapEquiv fun k => stepD_equiv K (2 * k + 1)))))

end OMA.P_mo_161038_c2

theorem OMA.solution : type_of% @OMA.S_mo_161038_c2.main := by
  intro V K
  exact ⟨OMA.P_mo_161038_c2.I_comp_I K,
    ⟨OMA.P_mo_161038_c2.dMinus_comp_dPlus K, OMA.P_mo_161038_c2.dPlus_comp_dMinus K⟩,
    OMA.P_mo_161038_c2.bdryMod2_comp_bdryMod2 K,
    ⟨OMA.P_mo_161038_c2.HPerEven_two_torsion K, OMA.P_mo_161038_c2.HPerOdd_two_torsion K⟩,
    ⟨OMA.P_mo_161038_c2.mainEvenEquiv K⟩,
    ⟨OMA.P_mo_161038_c2.mainOddEquiv K⟩⟩

