import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1

-- Credit: @theoppositeface

open Finset MvPolynomial
open scoped Classical

private lemma deg2 {m : Fin 2 →₀ ℕ} : m.sum (fun _ k => k) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private lemma le_td {F : MvPolynomial (Fin 2) ℝ} {m : Fin 2 →₀ ℕ} (h : m ∈ F.support) :
    m 0 + m 1 ≤ F.totalDegree := deg2 ▸ le_totalDegree h

open Polynomial in
private lemma natDegree_aeval_line (c b : ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    (aeval ![Polynomial.C c * Polynomial.X + Polynomial.C b, Polynomial.X] F).natDegree ≤
      F.totalDegree := by
  conv_lhs => rw [F.as_sum, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : (Polynomial.C c * Polynomial.X + Polynomial.C b).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))
  have hdeg : ((Polynomial.C (MvPolynomial.coeff s F) : Polynomial ℝ) *
      ((Polynomial.C c * Polynomial.X + Polynomial.C b) ^ s 0 * Polynomial.X ^ s 1)).natDegree ≤ s 0 + s 1 := by
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have hp1 := (natDegree_pow_le (p := Polynomial.C c * Polynomial.X + Polynomial.C b) (n := s 0)).trans (Nat.mul_le_mul_left _ h1)
    have hp2 := (natDegree_pow_le (p := (Polynomial.X : Polynomial ℝ)) (n := s 1)).trans (Nat.mul_le_mul_left _ natDegree_X_le)
    simp only [mul_one] at hp1 hp2; omega
  exact (by simpa [mul_assoc] using hdeg.trans (le_td hs))

private lemma totalDegree_add_one_le_mul_linear_x (u1 u2 u3 : ℝ) (hu1 : u1 ≠ 0)
    (G : MvPolynomial (Fin 2) ℝ) (hG : G ≠ 0) :
    G.totalDegree + 1 ≤ ((C u1 * X 0 + C u2 * X 1 + C u3) * G).totalDegree := by
  have hne : G.support.Nonempty := support_nonempty.mpr hG
  let top := G.support.filter fun m => m 0 + m 1 = G.totalDegree
  have htop_ne : top.Nonempty := by
    obtain ⟨m, hm, hmeq⟩ := exists_mem_eq_sup G.support hne (fun m : Fin 2 →₀ ℕ => m.sum fun _ k => k)
    exact ⟨m, mem_filter.mpr ⟨hm, by rw [← deg2]; exact hmeq.symm⟩⟩
  obtain ⟨m, hm_top, hm_max⟩ := exists_max_image top (fun m => m 0) htop_ne
  obtain ⟨hm_supp, hm_deg⟩ := mem_filter.mp hm_top
  let m' : Fin 2 →₀ ℕ := m + Finsupp.single 0 1
  have hm'_deg : m' 0 + m' 1 = G.totalDegree + 1 := by
    simp [m', Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]; omega
  have hcoeff_m' : coeff m' G = 0 := by
    by_contra hne0; have := le_td (mem_support_iff.mpr hne0); omega
  have hcoeff_X0 : coeff m' (X 0 * G) = coeff m G := by
    rw [show m' = Finsupp.single 0 1 + m by simp [m', add_comm], coeff_X_mul]
  have hcoeff_X1 : coeff m' (X 1 * G) = 0 := by
    by_cases h1 : 1 ≤ m 1
    · let m'' : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0 + 1, m 1 - 1]
      have hm'_eq : m' = Finsupp.single 1 1 + m'' := by
        ext i; fin_cases i
        · simp [m', m'']
        · simp [m', m'']; omega
      rw [hm'_eq, coeff_X_mul]
      by_contra hne0
      have hle := hm_max m'' (mem_filter.mpr ⟨mem_support_iff.mpr hne0, by simp [m'']; omega⟩)
      simp [m''] at hle
    · rw [coeff_mul]
      refine sum_eq_zero fun x hx => ?_
      simp at hx
      by_cases hx1 : x.1 = Finsupp.single 1 1
      · have h := congrArg (· 1) hx
        simp [hx1, m', Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h; omega
      · rw [coeff_X, if_neg (Ne.symm hx1), zero_mul]
  have hprod : coeff m' ((C u1 * X 0 + C u2 * X 1 + C u3) * G) = u1 * coeff m G := by
    rw [add_mul, add_mul, coeff_add, coeff_add, mul_assoc, mul_assoc,
      coeff_C_mul, coeff_C_mul, coeff_C_mul, hcoeff_X0, hcoeff_X1, hcoeff_m']; ring
  have := le_td (mem_support_iff.mpr (by rw [hprod]; exact mul_ne_zero hu1 (mem_support_iff.mp hm_supp)))
  omega

private lemma factor_line_x (u1 u2 u3 : ℝ) (hu1 : u1 ≠ 0)
    (F : MvPolynomial (Fin 2) ℝ) (S : Finset (ℝ × ℝ))
    (hS_line : ∀ p ∈ S, u1 * p.1 + u2 * p.2 + u3 = 0)
    (hS_zero : ∀ p ∈ S, aeval ![p.1, p.2] F = 0)
    (hS_card : F.totalDegree < S.card) :
    ∃ G : MvPolynomial (Fin 2) ℝ, F = (C u1 * X 0 + C u2 * X 1 + C u3) * G := by
  let c : ℝ := -u2 / u1
  let b : ℝ := -u3 / u1
  let q : MvPolynomial (Fin 1) ℝ := C c * X 0 + C b
  let P : Polynomial (MvPolynomial (Fin 1) ℝ) := finSuccEquiv ℝ 1 F
  let toPoly : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] Polynomial ℝ :=
    aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℝ))
  let g : Polynomial ℝ := toPoly (Polynomial.eval q P)
  have hg_eq : g = aeval ![Polynomial.C c * Polynomial.X + Polynomial.C b, Polynomial.X] F := by
    let φ₁ : MvPolynomial (Fin 2) ℝ →+* Polynomial ℝ :=
      toPoly.toRingHom.comp ((Polynomial.evalRingHom q).comp (finSuccEquiv ℝ 1).toRingHom)
    let φ₂ : MvPolynomial (Fin 2) ℝ →+* Polynomial ℝ :=
      (aeval ![Polynomial.C c * Polynomial.X + Polynomial.C b, Polynomial.X]).toRingHom
    refine RingHom.congr_fun (MvPolynomial.ringHom_ext (f := φ₁) (g := φ₂) (fun r => ?_) (fun i => ?_)) F
    · simp only [φ₁, φ₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_ringEquiv, Polynomial.coe_evalRingHom, aeval_C]
      rw [show (C r : MvPolynomial (Fin 2) ℝ) = algebraMap ℝ _ r from rfl,
        (finSuccEquiv ℝ 1).commutes r]
      simp [toPoly, IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin 1) ℝ) (Polynomial (MvPolynomial (Fin 1) ℝ))]
    · fin_cases i
      · simp only [φ₁, φ₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_ringEquiv, Polynomial.coe_evalRingHom,
          aeval_X, Fin.zero_eta, Matrix.cons_val_zero]
        rw [finSuccEquiv_X_zero, Polynomial.eval_X]; simp [toPoly, q]
      · simp only [φ₁, φ₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_ringEquiv, Polynomial.coe_evalRingHom,
          aeval_X, Fin.mk_one, Matrix.cons_val_one]
        rw [show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,
          finSuccEquiv_X_succ (j := (0 : Fin 1)), Polynomial.eval_C]; simp [toPoly]
  have hg_eval : ∀ t : ℝ, g.eval t = aeval ![c * t + b, t] F := fun t => by
    rw [hg_eq]
    change ((Polynomial.aeval t).comp (aeval ![Polynomial.C c * Polynomial.X + Polynomial.C b, Polynomial.X])) F = _
    congr 1; exact algHom_ext fun i => by fin_cases i <;> simp
  have hg_zero : g = 0 := by
    by_contra hg_ne
    have hp1 : ∀ p ∈ S, p.1 = c * p.2 + b := fun p hp => by
      have := hS_line p hp; dsimp [c, b]; field_simp [hu1]; linarith
    have hinj : Set.InjOn Prod.snd (S : Set (ℝ × ℝ)) := fun p₁ hp₁ p₂ hp₂ heq =>
      Prod.ext (by rw [hp1 p₁ hp₁, hp1 p₂ hp₂, heq]) heq
    have hsub : S.image Prod.snd ⊆ g.roots.toFinset := fun t ht => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot.def, hg_eval, ← hp1 p hp]
      exact hS_zero p hp
    have hcard_le : S.card ≤ g.natDegree :=
      (card_image_of_injOn hinj).symm.trans_le
        ((card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' g)))
    have := natDegree_aeval_line c b F
    rw [← hg_eq] at this; omega
  have hroot : Polynomial.eval q P = 0 := by
    have hid : (Polynomial.aeval (X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ)).comp toPoly = AlgHom.id ℝ _ :=
      algHom_ext fun i => by fin_cases i; simp [toPoly]
    have hinv := AlgHom.congr_fun hid (Polynomial.eval q P)
    change Polynomial.aeval (X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) g = Polynomial.eval q P at hinv
    rw [← hinv, hg_zero, map_zero]
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  let G' : MvPolynomial (Fin 2) ℝ := (finSuccEquiv ℝ 1).symm Q
  have hF_eq : F = (X 0 - (C c * X 1 + C b)) * G' := (finSuccEquiv ℝ 1).injective <| by
    rw [map_mul, AlgEquiv.apply_symm_apply]
    have hlin : finSuccEquiv ℝ 1 (X 0 - (C c * X 1 + C b)) = Polynomial.X - Polynomial.C q := by
      have hX1 : finSuccEquiv ℝ 1 (X (1 : Fin 2)) = Polynomial.C (X (0 : Fin 1)) :=
        finSuccEquiv_X_succ (j := (0 : Fin 1))
      have hC : ∀ r : ℝ, finSuccEquiv ℝ 1 (C r) = Polynomial.C (C r) := fun r =>
        (finSuccEquiv ℝ 1).commutes r
      simp only [map_sub, map_add, map_mul, finSuccEquiv_X_zero, hC, hX1, q]
    rw [hlin]; exact hQ
  refine ⟨C u1⁻¹ * G', ?_⟩
  have hlin_eq : (C u1 * X 0 + C u2 * X 1 + C u3 : MvPolynomial (Fin 2) ℝ) =
      C u1 * (X 0 - (C c * X 1 + C b)) := by
    have hc : u1 * c = -u2 := by dsimp [c]; field_simp [hu1]
    have hb : u1 * b = -u3 := by dsimp [b]; field_simp [hu1]
    calc (C u1 * X (0 : Fin 2) + C u2 * X (1 : Fin 2) + C u3 : MvPolynomial (Fin 2) ℝ)
        = C u1 * X 0 - C (u1 * c) * X 1 - C (u1 * b) := by rw [hc, hb]; simp [map_neg, sub_eq_add_neg]
      _ = C u1 * (X 0 - (C c * X 1 + C b)) := by simp only [map_mul]; ring
  rw [hlin_eq]
  calc F = (X 0 - (C c * X 1 + C b)) * G' := hF_eq
    _ = C (u1 * u1⁻¹) * ((X 0 - (C c * X 1 + C b)) * G') := by rw [mul_inv_cancel₀ hu1, map_one, one_mul]
    _ = C u1 * (X 0 - (C c * X 1 + C b)) * (C u1⁻¹ * G') := by rw [map_mul]; ring

private lemma factor_line (u1 u2 u3 : ℝ) (hu : u1 ≠ 0 ∨ u2 ≠ 0)
    (F : MvPolynomial (Fin 2) ℝ) (S : Finset (ℝ × ℝ))
    (hS_line : ∀ p ∈ S, u1 * p.1 + u2 * p.2 + u3 = 0)
    (hS_zero : ∀ p ∈ S, aeval ![p.1, p.2] F = 0)
    (hS_card : F.totalDegree < S.card) :
    ∃ G : MvPolynomial (Fin 2) ℝ,
      F = (C u1 * X 0 + C u2 * X 1 + C u3) * G ∧ (G ≠ 0 → G.totalDegree + 1 ≤ F.totalDegree) := by
  rcases hu with hu1 | hu2
  · obtain ⟨G, hG⟩ := factor_line_x u1 u2 u3 hu1 F S hS_line hS_zero hS_card
    exact ⟨G, hG, fun hne => hG ▸ totalDegree_add_one_le_mul_linear_x u1 u2 u3 hu1 G hne⟩
  · let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let swA := renameEquiv ℝ sw
    have hdeg : ∀ P : MvPolynomial (Fin 2) ℝ, (swA P).totalDegree = P.totalDegree := totalDegree_renameEquiv sw
    have hS'_card : (swA F).totalDegree < (S.image Prod.swap).card := by
      rwa [hdeg, card_image_of_injective S Prod.swap_injective]
    have hS'_line : ∀ p ∈ S.image Prod.swap, u2 * p.1 + u1 * p.2 + u3 = 0 := fun p hp => by
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp; simp; linarith [hS_line q hq]
    have hS'_zero : ∀ p ∈ S.image Prod.swap, aeval ![p.1, p.2] (swA F) = 0 := fun p hp => by
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      change aeval ![q.2, q.1] (rename sw F) = 0
      rw [aeval_rename]
      exact (show aeval (![q.2, q.1] ∘ sw) F = aeval ![q.1, q.2] F by
        congr 2; funext i; fin_cases i <;> simp [sw]).trans (hS_zero q hq)
    obtain ⟨G', hG'⟩ := factor_line_x u2 u1 u3 hu2 (swA F) (S.image Prod.swap) hS'_line hS'_zero hS'_card
    have hinv : ∀ P, swA (swA P) = P := fun P => by
      dsimp [swA]; rw [renameEquiv_apply, renameEquiv_apply, rename_rename,
        show (sw : Fin 2 → Fin 2) ∘ sw = id by funext i; fin_cases i <;> simp [sw], rename_id]; rfl
    have hF_eq : F = (C u1 * X 0 + C u2 * X 1 + C u3) * swA G' := by
      have h1 := congrArg swA hG'
      rw [hinv, map_mul, show swA (C u2 * X 0 + C u1 * X 1 + C u3) = C u1 * X 0 + C u2 * X 1 + C u3 by simp [swA, sw]; ring] at h1
      exact h1
    refine ⟨swA G', hF_eq, fun hne => ?_⟩
    have hd := totalDegree_add_one_le_mul_linear_x u2 u1 u3 hu2 G' (fun h0 => hne (by simp [h0]))
    rwa [← hG', hdeg, ← hdeg G'] at hd

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  unfold OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2
  dsimp only
  intro X N hNX y z I hIL hyI hzI d F hdeg hyF hzF hNF
  let L : Finset (ℝ × ℝ) → Prop := fun l => ∃ u : ℝ × ℝ × ℝ,
    (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
  let ev : ℝ × ℝ → MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ := fun p => aeval ![p.1, p.2]
  have aux : ∀ k : ℕ, ∀ (I : Finset (Finset (ℝ × ℝ))) (F : MvPolynomial (Fin 2) ℝ),
      F.totalDegree ≤ k → (∀ l ∈ I, L l) → y ∉ I.biUnion id → z ∉ I.biUnion id →
      F.totalDegree + I.card ≤ d → ev y F ≠ 0 → ev z F ≠ 0 → (∀ p ∈ N \ I.biUnion id, ev p F = 0) →
      ∃ J, I ⊆ J ∧ J.card ≤ d ∧ y ∉ J.biUnion id ∧ z ∉ J.biUnion id ∧
        (∀ l ∈ J, L l) ∧ ∀ l, L l → (l ∩ (N \ J.biUnion id)).card + J.card ≤ d := by
    intro k; induction k with
    | zero =>
      intro I F hFk hIL' hyI' hzI' hdeg' hyF' hzF' hNF'
      by_cases hex : ∃ l, L l ∧ d < (l ∩ (N \ I.biUnion id)).card + I.card
      · obtain ⟨l, ⟨u, hu, hl_eq⟩, hlt⟩ := hex
        obtain ⟨G, hFG, hGdeg⟩ := factor_line u.1 u.2.1 u.2.2 hu F (l ∩ (N \ I.biUnion id))
          (fun p hp => by have hpx := (mem_inter.mp hp).1; rw [hl_eq] at hpx; exact (mem_filter.mp hpx).2)
          (fun p hp => hNF' p (mem_inter.mp hp).2) (by omega)
        have hGne : G ≠ 0 := fun h0 => by subst h0; simp at hFG; subst hFG; simp at hyF'
        have := hGdeg hGne; omega
      · push Not at hex; exact ⟨I, Subset.rfl, by omega, hyI', hzI', hIL', hex⟩
    | succ k ih =>
      intro I F hFk hIL' hyI' hzI' hdeg' hyF' hzF' hNF'
      by_cases hex : ∃ l, L l ∧ d < (l ∩ (N \ I.biUnion id)).card + I.card
      · obtain ⟨l, ⟨u, hu, hl_eq⟩, hlt⟩ := hex
        let S := l ∩ (N \ I.biUnion id)
        obtain ⟨G, hFG, hGdeg⟩ := factor_line u.1 u.2.1 u.2.2 hu F S
          (fun p hp => by have hpx := (mem_inter.mp hp).1; rw [hl_eq] at hpx; exact (mem_filter.mp hpx).2)
          (fun p hp => hNF' p (mem_inter.mp hp).2) (by dsimp only [S]; omega)
        let ℓ : MvPolynomial (Fin 2) ℝ := C u.1 * MvPolynomial.X 0 + C u.2.1 * MvPolynomial.X 1 + C u.2.2
        have hev_l : ∀ p : ℝ × ℝ, ev p ℓ = u.1 * p.1 + u.2.1 * p.2 + u.2.2 := fun p => by simp [ev, ℓ]
        have hyp : ev y ℓ * ev y G ≠ 0 := by rw [← map_mul, ← hFG]; exact hyF'
        have hzp : ev z ℓ * ev z G ≠ 0 := by rw [← map_mul, ← hFG]; exact hzF'
        have hG_le : G.totalDegree + 1 ≤ F.totalDegree := hGdeg fun h0 => by subst h0; simp at hyp
        have hl_not : l ∉ I := fun hlI => by
          obtain ⟨p, hp⟩ := card_pos.mp (show 0 < S.card by dsimp only [S]; omega)
          exact (mem_sdiff.mp (mem_inter.mp hp).2).2 (mem_biUnion.mpr ⟨l, hlI, (mem_inter.mp hp).1⟩)
        have hI'card : (insert l I).card = I.card + 1 := card_insert_of_notMem hl_not
        have hI'L : ∀ l' ∈ insert l I, L l' := fun l' hl' =>
          (mem_insert.mp hl').elim (· ▸ ⟨u, hu, hl_eq⟩) (hIL' l')
        have hyI'2 : y ∉ (insert l I).biUnion id := by
          rw [biUnion_insert, mem_union]
          rintro (h | h)
          · exact left_ne_zero_of_mul hyp (by rw [hev_l]; change y ∈ l at h; rw [hl_eq] at h; exact (mem_filter.mp h).2)
          · exact hyI' h
        have hzI'2 : z ∉ (insert l I).biUnion id := by
          rw [biUnion_insert, mem_union]
          rintro (h | h)
          · exact left_ne_zero_of_mul hzp (by rw [hev_l]; change z ∈ l at h; rw [hl_eq] at h; exact (mem_filter.mp h).2)
          · exact hzI' h
        have hNG : ∀ p ∈ N \ (insert l I).biUnion id, ev p G = 0 := fun p hp => by
          rw [mem_sdiff, biUnion_insert, mem_union, not_or] at hp
          have hpF := hNF' p (mem_sdiff.mpr ⟨hp.1, hp.2.2⟩)
          rw [hFG, map_mul] at hpF
          exact (mul_eq_zero.mp hpF).resolve_left fun h0 =>
            hp.2.1 (hl_eq.symm ▸ mem_filter.mpr ⟨hNX hp.1, by rw [← hev_l]; exact h0⟩)
        obtain ⟨J, hI'J, hJd, hyJ, hzJ, hJL, hJb⟩ :=
          ih (insert l I) G (by omega) hI'L hyI'2 hzI'2 (by omega) (right_ne_zero_of_mul hyp) (right_ne_zero_of_mul hzp) hNG
        exact ⟨J, (subset_insert l I).trans hI'J, hJd, hyJ, hzJ, hJL, hJb⟩
      · push Not at hex; exact ⟨I, Subset.rfl, by omega, hyI', hzI', hIL', hex⟩
  exact aux F.totalDegree I F le_rfl hIL hyI hzI hdeg hyF hzF hNF
