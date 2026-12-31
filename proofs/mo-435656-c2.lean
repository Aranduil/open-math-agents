import OMAStatements.S_mo_435656_c2

open scoped commutatorElement
open Subgroup

namespace OMA.P_mo_435656_c2

private lemma normal_of_le_center {G : Type*} [Group G] {H : Subgroup G} (hle : H ≤ center G) :
    H.Normal :=
  ⟨fun x hx g => by
    have hc : g * x = x * g := mem_center_iff.mp (hle hx) g
    rwa [hc, mul_inv_cancel_right]⟩

/-- If `y ∈ P` is central modulo `Z(P)`, then the set `{⁅y, g⁆ | g : P}` is a subgroup of
`commutator P ⊓ center P` of cardinality at most `Nat.card (commutatorSet P)`. -/
private lemma commutator_subgroup_of_mem_center_mod {P : Type*} [Group P] [Finite P]
    {y : P} (hy : ∀ g : P, ⁅y, g⁆ ∈ center P) :
    ∃ B : Subgroup P,
      (B : Set P) = {x : P | ∃ g : P, ⁅y, g⁆ = x} ∧
      B ≤ commutator P ⊓ center P ∧
      B.Normal ∧
      Nat.card B ≤ Nat.card (commutatorSet P) := by
  have hmul : ∀ g h : P, ⁅y, g * h⁆ = ⁅y, g⁆ * ⁅y, h⁆ := by
    intro g h
    have hc : Commute g ⁅y, h⁆ := (mem_center_iff.mp (hy h) g)
    calc ⁅y, g * h⁆
        = y * (g * h) * y⁻¹ * (g * h)⁻¹ := rfl
      _ = y * g * y⁻¹ * g⁻¹ * (g * (y * h * y⁻¹ * h⁻¹) * g⁻¹) := by group
      _ = ⁅y, g⁆ * (g * ⁅y, h⁆ * g⁻¹) := by rfl
      _ = ⁅y, g⁆ * ⁅y, h⁆ := by rw [hc.eq]; group
  let φ : P →* P :=
    { toFun := fun g => ⁅y, g⁆
      map_one' := by simp [commutatorElement_def]
      map_mul' := hmul }
  refine ⟨φ.range, ?_, ?_, ?_, ?_⟩
  · ext x; simp [φ]
  · rintro _ ⟨g, rfl⟩
    exact ⟨commutator_mem_commutator (mem_top y) (mem_top g), hy g⟩
  · refine normal_of_le_center ?_
    rintro _ ⟨g, rfl⟩; exact hy g
  · have hsub : (φ.range : Set P) ⊆ commutatorSet P := by
      rintro _ ⟨g, rfl⟩
      exact ⟨y, g, rfl⟩
    exact Nat.card_mono (Set.toFinite _) hsub

/-- Finite `p`-group bound: if `Nat.card (P ⧸ center P) = p ^ j` (`p` prime) and
`Nat.card (commutatorSet P) ≤ n` (`1 ≤ n`), then `Nat.card (commutator P) ≤ n ^ (j - 1)`. -/
private lemma card_commutator_le_pow_of_pgroup {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    ∀ j : ℕ, ∀ (P : Type*) [Group P] [Finite P],
      Nat.card (P ⧸ center P) = p ^ j →
      Nat.card (commutatorSet P) ≤ n →
      Nat.card (commutator P) ≤ n ^ (j - 1) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  cases j with
  | zero =>
    intro P _ _ hcard _
    have h1 : Nat.card (P ⧸ center P) = 1 := by simpa using hcard
    have htop : center P = ⊤ := by
      rw [eq_top_iff]
      intro g _
      have hq : (QuotientGroup.mk' (center P)) g = 1 := by
        have : Subsingleton (P ⧸ center P) := Finite.card_le_one_iff_subsingleton.mp h1.le
        exact Subsingleton.elim _ _
      exact (QuotientGroup.eq_one_iff g).mp hq
    have hbot : commutator P = ⊥ := by
      rw [eq_bot_iff, _root_.commutator_eq_closure]
      refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨a, b, rfl⟩
      have ha : a ∈ center P := htop ▸ mem_top a
      simp [commutatorElement_def, (mem_center_iff.mp ha b).symm]
    rw [hbot, Subgroup.card_bot]; simp
  | succ j =>
    intro P _ _ hcard hcomm
    have : Fact p.Prime := ⟨hp⟩
    have hQ_card : Nat.card (P ⧸ center P) = p ^ (j + 1) := hcard
    have hQ_pg : IsPGroup p (P ⧸ center P) := IsPGroup.of_card hQ_card
    have : Nontrivial (P ⧸ center P) := by
      refine Finite.one_lt_card_iff_nontrivial.mp ?_
      rw [hQ_card]
      exact one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero j)
    have hZQ_nt : Nontrivial (center (P ⧸ center P)) := hQ_pg.center_nontrivial
    have hZQ_pg : IsPGroup p (center (P ⧸ center P)) := hQ_pg.to_subgroup _
    have hZQ_dvd : p ∣ Nat.card (center (P ⧸ center P)) := by
      obtain ⟨r, hr⟩ := hZQ_pg.exists_card_eq
      have hr_pos : 0 < r := by
        by_contra h0; push Not at h0
        have hr0 : r = 0 := by omega
        rw [hr0, pow_zero] at hr
        exact not_subsingleton _ (Finite.card_le_one_iff_subsingleton.mp hr.le)
      rw [hr]; exact dvd_pow_self p hr_pos.ne'
    obtain ⟨⟨z, hz_mem⟩, hz_ord⟩ := exists_prime_orderOf_dvd_card' p hZQ_dvd
    have hz_ord' : orderOf z = p := by
      simpa [Subgroup.orderOf_mk] using hz_ord
    obtain ⟨y, hy_eq⟩ := QuotientGroup.mk'_surjective (center P) z
    have hy_mod : ∀ g : P, ⁅y, g⁆ ∈ center P := by
      intro g
      rw [← QuotientGroup.eq_one_iff]
      change (QuotientGroup.mk' (center P)) ⁅y, g⁆ = 1
      rw [map_commutatorElement, hy_eq]
      have hc := mem_center_iff.mp hz_mem ((QuotientGroup.mk' (center P)) g)
      exact commutatorElement_eq_one_iff_commute.mpr hc.symm
    obtain ⟨B, hB_eq, hB_le, hB_norm, hB_card⟩ := commutator_subgroup_of_mem_center_mod hy_mod
    have : B.Normal := hB_norm
    let π := QuotientGroup.mk' B
    let P' := P ⧸ B
    have hB_le_c : B ≤ commutator P := hB_le.trans inf_le_left
    have hcard_split : Nat.card (commutator P) = Nat.card B * Nat.card (commutator P') := by
      have hmap : (commutator P).map π = commutator P' := by
        rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
            Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective B)]
      have hker : B.subgroupOf (commutator P) = (π.domRestrict (commutator P)).ker := by
        ext ⟨x, hx⟩; simp [π]
      have h1 := Subgroup.card_mul_index (B.subgroupOf (commutator P))
      have h2 : Nat.card (B.subgroupOf (commutator P)) = Nat.card B := by
        refine Nat.card_congr ?_
        exact
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, hB_le_c x.2⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have h3 : (B.subgroupOf (commutator P)).index = Nat.card (commutator P') := by
        rw [hker, Subgroup.index_ker]
        have hrange : (π.domRestrict (commutator P)).range = (commutator P).map π := by
          ext q; simp
        rw [hrange, hmap]
      rw [h2, h3] at h1
      exact h1.symm
    -- Show `y B ∈ center P'` and `Nat.card (P' ⧸ center P') = p ^ j'` with `j' ≤ j`
    have hyB : π y ∈ center P' := by
      rw [mem_center_iff]
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective B q
      have hmem : ⁅y, g⁆ ∈ B := by
        rw [← SetLike.mem_coe, hB_eq]
        exact ⟨g, rfl⟩
      have h1 : π ⁅y, g⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
      rw [map_commutatorElement] at h1
      have := commutatorElement_eq_one_iff_commute.mp h1
      exact this.symm.eq
    let Zlift : Subgroup P :=
      { carrier := {x : P | ∃ c ∈ center P, ∃ k : ℤ, x = c * y ^ k}
        one_mem' := ⟨1, one_mem _, 0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨c1, hc1, k1, rfl⟩ ⟨c2, hc2, k2, rfl⟩
          refine ⟨c1 * c2, mul_mem hc1 hc2, k1 + k2, ?_⟩
          have hc : y ^ k1 * c2 = c2 * y ^ k1 := mem_center_iff.mp hc2 (y ^ k1)
          rw [zpow_add]
          calc c1 * y ^ k1 * (c2 * y ^ k2) = c1 * (y ^ k1 * c2) * y ^ k2 := by group
            _ = c1 * (c2 * y ^ k1) * y ^ k2 := by rw [hc]
            _ = c1 * c2 * (y ^ k1 * y ^ k2) := by group
        inv_mem' := by
          rintro _ ⟨c, hc, k, rfl⟩
          refine ⟨c⁻¹, inv_mem hc, -k, ?_⟩
          have hc' : (y ^ k)⁻¹ * c⁻¹ = c⁻¹ * (y ^ k)⁻¹ := mem_center_iff.mp (inv_mem hc) (y ^ k)⁻¹
          rw [mul_inv_rev, hc', zpow_neg] }
    have hZ_sub : center P ≤ Zlift := fun c hc => ⟨c, hc, 0, by simp⟩
    have hy_Z : y ∈ Zlift := ⟨1, one_mem _, 1, by simp⟩
    have hZlift_le : Zlift.map π ≤ center P' := by
      rintro _ ⟨_, ⟨c, hc, k, rfl⟩, rfl⟩
      rw [map_mul, map_zpow]
      refine mul_mem ?_ (zpow_mem hyB k)
      rw [mem_center_iff]
      intro q; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective B q
      change π g * π c = π c * π g
      rw [← map_mul, ← map_mul, mem_center_iff.mp hc g]
    have : Zlift.Normal := by
      refine ⟨fun x hx g => ?_⟩
      obtain ⟨c, hc, k, rfl⟩ := hx
      have hc' : g * c * g⁻¹ = c := by rw [mem_center_iff.mp hc g, mul_inv_cancel_right]
      have hy' : g * y * g⁻¹ ∈ Zlift := by
        have h1 : g * y * g⁻¹ = ⁅y, g⁆⁻¹ * y := by simp [commutatorElement_def]; group
        rw [h1]
        exact Zlift.mul_mem (Zlift.inv_mem (hZ_sub (hy_mod g))) hy_Z
      have hgk : g * y ^ k * g⁻¹ = (g * y * g⁻¹) ^ k := by
        simp
      rw [show g * (c * y ^ k) * g⁻¹ = (g * c * g⁻¹) * (g * y ^ k * g⁻¹) by group, hc', hgk]
      exact Zlift.mul_mem (hZ_sub hc) (Zlift.zpow_mem hy' k)
    have hZlift_card_dvd : Nat.card (P' ⧸ center P') ∣ p ^ j := by
      -- Map `P ⧸ center P → P' ⧸ center P'` has kernel containing `zpowers z` of order `p`
      let ψ : P →* P' ⧸ center P' := (QuotientGroup.mk' (center P')).comp π
      have hker_le : Zlift ≤ ψ.ker := by
        intro x hx
        exact (QuotientGroup.eq_one_iff (π x)).mpr (hZlift_le ⟨x, hx, rfl⟩)
      have hcard_q : Nat.card (P' ⧸ center P') ∣ Nat.card (P ⧸ Zlift) := by
        let θ : P ⧸ Zlift →* P' ⧸ center P' := QuotientGroup.lift Zlift ψ hker_le
        have hsurj : Function.Surjective θ := by
          intro w
          obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective (center P') w
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective B q
          exact ⟨QuotientGroup.mk' Zlift g, rfl⟩
        have := Subgroup.card_dvd_of_surjective θ hsurj
        exact this
      have hZ_quot : Nat.card (P ⧸ Zlift) = p ^ j := by
        have hkerZ : (center P) ≤ (QuotientGroup.mk' Zlift).ker := by
          intro x hx; exact (QuotientGroup.eq_one_iff x).mpr (hZ_sub hx)
        let α : P ⧸ center P →* P ⧸ Zlift := QuotientGroup.lift (center P) (QuotientGroup.mk' Zlift) hkerZ
        have hα_surj : Function.Surjective α := by
          intro w; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Zlift w
          exact ⟨QuotientGroup.mk' (center P) g, rfl⟩
        have hα_ker : α.ker = Subgroup.zpowers z := by
          ext w
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (center P) w
          change (QuotientGroup.mk' Zlift) g = 1 ↔ (QuotientGroup.mk' (center P)) g ∈ Subgroup.zpowers z
          rw [show (QuotientGroup.mk' Zlift) g = 1 ↔ g ∈ Zlift from QuotientGroup.eq_one_iff g]
          constructor
          · rintro ⟨c, hc, k, rfl⟩
            refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
            have hc1 : (QuotientGroup.mk' (center P)) c = 1 := (QuotientGroup.eq_one_iff c).mpr hc
            rw [map_mul, hc1, one_mul, map_zpow, hy_eq]
          · intro hz
            obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hz
            refine ⟨g * (y ^ k)⁻¹, ?_, k, by group⟩
            rw [← QuotientGroup.eq_one_iff]
            change (QuotientGroup.mk' (center P)) (g * (y ^ k)⁻¹) = 1
            rw [map_mul, map_inv, map_zpow, hy_eq, hk, mul_inv_cancel]
        have hmul := Subgroup.card_mul_index α.ker
        have hrangeα : α.range = ⊤ := MonoidHom.range_eq_top.mpr hα_surj
        rw [Subgroup.index_ker, hrangeα, show Nat.card (⊤ : Subgroup (P ⧸ Zlift)) = Nat.card (P ⧸ Zlift) from Nat.card_congr Subgroup.topEquiv.toEquiv, hα_ker, Nat.card_zpowers, hz_ord', hQ_card] at hmul
        rw [pow_succ'] at hmul
        exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
      rw [← hZ_quot]
      exact hcard_q
    obtain ⟨j', hj'_le, hj'_eq⟩ := (Nat.dvd_prime_pow hp).mp hZlift_card_dvd
    have hP'_comm : Nat.card (commutatorSet P') ≤ n := by
      have himg : commutatorSet P' ⊆ π '' commutatorSet P := by
        rintro _ ⟨a, b, rfl⟩
        obtain ⟨a', rfl⟩ := QuotientGroup.mk'_surjective B a
        obtain ⟨b', rfl⟩ := QuotientGroup.mk'_surjective B b
        exact ⟨⁅a', b'⁆, ⟨a', b', rfl⟩, map_commutatorElement π a' b'⟩
      calc Nat.card (commutatorSet P')
          ≤ Nat.card (π '' commutatorSet P) := Nat.card_mono (Set.toFinite _) himg
        _ ≤ Nat.card (commutatorSet P) := Nat.card_image_le (Set.toFinite _)
        _ ≤ n := hcomm
    have hIH := ih j' (by omega) P' hj'_eq hP'_comm
    have hB_le_n : Nat.card B ≤ n := hB_card.trans hcomm
    rw [hcard_split]
    cases j with
    | zero =>
      have hj'0 : j' = 0 := by omega
      subst hj'0
      have : Nat.card (commutator P') ≤ 1 := by simpa using hIH
      calc Nat.card B * Nat.card (commutator P') ≤ 1 * 1 := by
            have hB1 : Nat.card B ≤ 1 := by
              -- `P' / center P'` trivial means `y ∈ center P`? Wait: `P / center P` has order `p`, so `P` is abelian!
              have hcyc : IsCyclic (P ⧸ center P) := isCyclic_of_prime_card (by simpa using hQ_card)
              have hPab : ∀ a b : P, a * b = b * a := by
                intro a b
                obtain ⟨g, hg⟩ := hcyc.exists_generator
                obtain ⟨ka, hka⟩ := Subgroup.mem_zpowers_iff.mp (hg (QuotientGroup.mk' (center P) a))
                obtain ⟨kb, hkb⟩ := Subgroup.mem_zpowers_iff.mp (hg (QuotientGroup.mk' (center P) b))
                obtain ⟨g0, rfl⟩ := QuotientGroup.mk'_surjective (center P) g
                have ha_c : a * (g0 ^ ka)⁻¹ ∈ center P := by
                  rw [← QuotientGroup.eq_one_iff]
                  change (QuotientGroup.mk' (center P)) (a * (g0 ^ ka)⁻¹) = 1
                  rw [map_mul, map_inv, map_zpow, hka, mul_inv_cancel]
                have hb_c : b * (g0 ^ kb)⁻¹ ∈ center P := by
                  rw [← QuotientGroup.eq_one_iff]
                  change (QuotientGroup.mk' (center P)) (b * (g0 ^ kb)⁻¹) = 1
                  rw [map_mul, map_inv, map_zpow, hkb, mul_inv_cancel]
                set ca := a * (g0 ^ ka)⁻¹
                set cb := b * (g0 ^ kb)⁻¹
                have ha_eq : a = ca * g0 ^ ka := by simp [ca]
                have hb_eq : b = cb * g0 ^ kb := by simp [cb]
                rw [ha_eq, hb_eq]
                have hc1 := mem_center_iff.mp ha_c
                have hc2 := mem_center_iff.mp hb_c
                calc ca * g0 ^ ka * (cb * g0 ^ kb)
                    = ca * (g0 ^ ka * cb) * g0 ^ kb := by group
                  _ = ca * (cb * g0 ^ ka) * g0 ^ kb := by rw [hc2 (g0 ^ ka)]
                  _ = (ca * cb) * (g0 ^ ka * g0 ^ kb) := by group
                  _ = (cb * ca) * (g0 ^ kb * g0 ^ ka) := by
                      rw [(hc1 cb).symm, ← zpow_add, add_comm, zpow_add]
                  _ = cb * (ca * g0 ^ kb) * g0 ^ ka := by group
                  _ = cb * (g0 ^ kb * ca) * g0 ^ ka := by rw [(hc1 (g0 ^ kb)).symm]
                  _ = cb * g0 ^ kb * (ca * g0 ^ ka) := by group
              have hbot : commutator P = ⊥ := by
                rw [eq_bot_iff, _root_.commutator_eq_closure]
                refine (Subgroup.closure_le _).mpr ?_
                rintro _ ⟨a, b, rfl⟩; simp [commutatorElement_def, hPab a b]
              exact (Nat.card_mono (Set.toFinite _) (show (B : Set P) ⊆ (⊥ : Subgroup P) by
                intro x hx; exact hbot ▸ hB_le_c hx)).trans (by simp)
            exact Nat.mul_le_mul hB1 this
        _ = n ^ 0 := by simp
    | succ k =>
      calc Nat.card B * Nat.card (commutator P')
          ≤ n * n ^ (j' - 1) := Nat.mul_le_mul hB_le_n hIH
        _ = n ^ (j' - 1 + 1) := by rw [pow_succ']
        _ ≤ n ^ (k + 1) := Nat.pow_le_pow_right hn (by omega)

/-- For any finite group `Q` with `m := (center Q).index` (`2 ≤ m`) and `Nat.card (commutatorSet Q) ≤ n`
(`2 ≤ n`), we have `Nat.card (commutator Q) ≤ n ^ (m.primeFactors.sum (fun p => m.factorization p - 1)) * m`. -/
private lemma card_commutator_le_finite {Q : Type*} [Group Q] [Finite Q] {n : ℕ} (hn : 2 ≤ n)
    (hcomm : Nat.card (commutatorSet Q) ≤ n) :
    let m := (center Q).index
    2 ≤ m →
    Nat.card (commutator Q) ≤
      n ^ (∑ p ∈ m.primeFactors, (m.factorization p - 1)) * m := by
  intro m hm2
  set A : Subgroup Q := center Q ⊓ commutator Q
  have hA_le_c : A ≤ commutator Q := inf_le_right
  have hA_le_z : A ≤ center Q := inf_le_left
  have hA_norm : A.Normal := normal_of_le_center hA_le_z
  have : A.Normal := hA_norm
  have hsplit : Nat.card (commutator Q) = Nat.card A * (A.subgroupOf (commutator Q)).index := by
    have h1 := Subgroup.card_mul_index (A.subgroupOf (commutator Q))
    have h2 : Nat.card (A.subgroupOf (commutator Q)) = Nat.card A := by
      refine Nat.card_congr ?_
      exact
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hA_le_c x.2⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h2] at h1
    exact h1.symm
  have hidx_le : (A.subgroupOf (commutator Q)).index ≤ m := by
    have h1 : A.subgroupOf (commutator Q) = (center Q).subgroupOf (commutator Q) := by
      ext ⟨x, hx⟩; simp [A]
    rw [h1]
    have hdvd := Subgroup.relIndex_dvd_index_of_normal (center Q) (commutator Q)
    exact Nat.le_of_dvd (by omega) hdvd
  -- Bound `p`-part of `Nat.card A` for every prime `p`
  have hA_p_bound : ∀ p : ℕ, p.Prime →
      p ^ ((Nat.card A).factorization p) ≤ n ^ (m.factorization p - 1) ∧
      (p ∣ Nat.card A → p ∣ m) := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    -- Let `Ap'` be the subgroup of elements of `A` of order coprime to `p`
    let Ap' : Subgroup Q :=
      { carrier := {x : Q | x ∈ A ∧ Nat.Coprime (orderOf x) p}
        mul_mem' := by
          rintro a b ⟨ha, hca⟩ ⟨hb, hcb⟩
          refine ⟨A.mul_mem ha hb, ?_⟩
          have hcomm_ab : Commute a b := mem_center_iff.mp (hA_le_z ha) b |>.symm
          exact (Nat.Coprime.mul_left hca hcb).coprime_dvd_left hcomm_ab.orderOf_mul_dvd_mul_orderOf
        one_mem' := ⟨A.one_mem, by simp⟩
        inv_mem' := by
          rintro a ⟨ha, hca⟩
          exact ⟨A.inv_mem ha, by simpa using hca⟩ }
    have hAp'_le_A : Ap' ≤ A := fun _ hx => hx.1
    have hAp'_norm : Ap'.Normal := normal_of_le_center (hAp'_le_A.trans hA_le_z)
    have : Ap'.Normal := hAp'_norm
    let K := Q ⧸ Ap'
    let π := QuotientGroup.mk' Ap'
    have hK_comm : Nat.card (commutatorSet K) ≤ n := by
      have himg : commutatorSet K ⊆ π '' commutatorSet Q := by
        rintro _ ⟨a, b, rfl⟩
        obtain ⟨a', rfl⟩ := QuotientGroup.mk'_surjective Ap' a
        obtain ⟨b', rfl⟩ := QuotientGroup.mk'_surjective Ap' b
        exact ⟨⁅a', b'⁆, ⟨a', b', rfl⟩, map_commutatorElement π a' b'⟩
      exact (Nat.card_mono (Set.toFinite _) himg).trans ((Nat.card_image_le (Set.toFinite _)).trans hcomm)
    have hK_idx_dvd : (center K).index ∣ m := by
      have hZ_map : (center Q).map π ≤ center K := by
        rintro _ ⟨z, hz, rfl⟩
        rw [mem_center_iff]; intro q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Ap' q
        change π g * π z = π z * π g
        rw [← map_mul, ← map_mul, mem_center_iff.mp hz g]
      let θ : Q ⧸ center Q →* K ⧸ center K :=
        QuotientGroup.lift (center Q) ((QuotientGroup.mk' (center K)).comp π) (fun z hz =>
          (QuotientGroup.eq_one_iff (π z)).mpr (hZ_map ⟨z, hz, rfl⟩))
      have hsurj : Function.Surjective θ := by
        intro w
        obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective (center K) w
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Ap' q
        exact ⟨QuotientGroup.mk' (center Q) g, rfl⟩
      exact Subgroup.card_dvd_of_surjective θ hsurj
    let P : Sylow p K := default
    have hP_idx_dvd : (center P).index ∣ m := by
      have hZ_le : (center K).subgroupOf P ≤ center P := by
        intro x hx; rw [mem_center_iff]; intro g
        ext; exact mem_center_iff.mp hx g.1
      have h1 : (center P).index ∣ ((center K).subgroupOf P).index := by
        rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
        let θ : P ⧸ (center K).subgroupOf P →* P ⧸ center P :=
          QuotientGroup.lift _ (QuotientGroup.mk' (center P)) (fun x hx =>
            (QuotientGroup.eq_one_iff x).mpr (hZ_le hx))
        exact Subgroup.card_dvd_of_surjective θ (fun w => by
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (center P) w
          exact ⟨QuotientGroup.mk' _ g, rfl⟩)
      have h2 : ((center K).subgroupOf P).index ∣ (center K).index :=
        Subgroup.relIndex_dvd_index_of_normal (center K) P
      exact h1.trans (h2.trans hK_idx_dvd)
    obtain ⟨j, hj_card⟩ := (P.isPGroup'.to_quotient (center P)).exists_card_eq
    have hP_comm_le : Nat.card (commutatorSet P) ≤ n := by
      have himg : (P : Subgroup K).subtype '' commutatorSet P ⊆ commutatorSet K := by
        rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
        exact ⟨a.1, b.1, map_commutatorElement (P : Subgroup K).subtype a b⟩
      calc Nat.card (commutatorSet P)
          = Nat.card ((P : Subgroup K).subtype '' commutatorSet P) :=
            (Nat.card_image_of_injective Subtype.val_injective _).symm
        _ ≤ Nat.card (commutatorSet K) := Nat.card_mono (Set.toFinite _) himg
        _ ≤ n := hK_comm
    have hP'_bound : Nat.card (commutator P) ≤ n ^ (j - 1) :=
      card_commutator_le_pow_of_pgroup hp (by omega) j P hj_card hP_comm_le
    have hjp_dvd : p ^ j ∣ m := by
      rw [← hj_card]; exact hP_idx_dvd
    have hj_le : j ≤ m.factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp hjp_dvd
    -- Show `A.map π ≤ (commutator P).map P.subtype` and `p ^ v_p(|A|) = Nat.card (A.map π)`
    have hAmap_le : A.map π ≤ (commutator P).map (P : Subgroup K).subtype := by
      -- First note every element of `A.map π` of `p`-power order lies in `P` and in `commutator P`!
      -- Even simpler: let `Ap := {x ∈ A | ∃ r, x ^ (p ^ r) = 1}`
      rintro _ ⟨a, ha, rfl⟩
      -- Decompose `a = a_p * a_p'`? Actually work with `Ap := Sylow p A` directly!
      have : Finite A := inferInstance
      let s := (orderOf a).factorization p
      let t := orderOf a / p ^ s
      have hord_pos : 0 < orderOf a := orderOf_pos a
      have hp_dvd : p ^ s ∣ orderOf a := Nat.ordProj_dvd _ _
      have hcop : Nat.Coprime (p ^ s) t := by
        rw [Nat.Coprime]
        by_contra hne
        obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
        have hqp : q = p := by
          have := hq_prime.dvd_of_dvd_pow (hq_dvd.trans (Nat.gcd_dvd_left _ _))
          exact (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp this
        subst q
        have : p ^ (s + 1) ∣ orderOf a := by
          rw [pow_succ, ← Nat.mul_div_cancel' hp_dvd]
          exact Nat.mul_dvd_mul_left _ (hq_dvd.trans (Nat.gcd_dvd_right _ _))
        have := (hp.pow_dvd_iff_le_factorization hord_pos.ne').mp this
        omega
      set u := Nat.gcdA (p ^ s) t
      set v := Nat.gcdB (p ^ s) t
      have huv := Nat.gcd_eq_gcd_ab (p ^ s) t
      have hgcd1 : (Nat.gcd (p ^ s) t : ℤ) = 1 := by exact_mod_cast hcop.gcd_eq_one
      rw [hgcd1] at huv
      have hap_eq : π a = π (a ^ ((t : ℤ) * v)) := by
        have hdecomp : a = a ^ ((t : ℤ) * v) * a ^ ((p : ℤ) ^ s * u) := by
          have huv' : (p : ℤ) ^ s * u + (t : ℤ) * v = 1 := by push_cast at huv; exact huv.symm
          rw [← zpow_add, add_comm, huv', zpow_one]
        conv_lhs => rw [hdecomp]
        rw [map_mul]
        have hmem_ap' : a ^ ((p : ℤ) ^ s * u) ∈ Ap' := by
          refine ⟨A.zpow_mem ha _, ?_⟩
          have hd : orderOf (a ^ ((p : ℤ) ^ s * u)) ∣ t := by
            refine orderOf_dvd_of_pow_eq_one ?_
            rw [← zpow_natCast, ← zpow_mul,
                show (p : ℤ) ^ s * u * (t : ℤ) = (orderOf a : ℤ) * u by
                  have hst : p ^ s * t = orderOf a := Nat.mul_div_cancel' hp_dvd
                  have hstZ : (p : ℤ) ^ s * (t : ℤ) = (orderOf a : ℤ) := by exact_mod_cast hst
                  calc (p : ℤ) ^ s * u * (t : ℤ) = ((p : ℤ) ^ s * (t : ℤ)) * u := by ring
                    _ = (orderOf a : ℤ) * u := by rw [hstZ],
                zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
          have hct : Nat.Coprime t p := (Nat.Coprime.coprime_dvd_left (dvd_refl t)
            (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr fun hdvd => by
              have : p ^ (s + 1) ∣ orderOf a := by
                rw [pow_succ, ← Nat.mul_div_cancel' hp_dvd]
                exact Nat.mul_dvd_mul_left _ hdvd
              have := (hp.pow_dvd_iff_le_factorization hord_pos.ne').mp this
              omega)))
          exact hct.coprime_dvd_left hd
        have h1 : π (a ^ ((p : ℤ) ^ s * u)) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem_ap'
        rw [h1, mul_one]
      set b := a ^ ((t : ℤ) * v)
      have hb_A : b ∈ A := A.zpow_mem ha _
      have hb_pow : (π b) ^ (p ^ s) = 1 := by
        rw [← map_pow, ← zpow_natCast, ← zpow_mul,
            show (t : ℤ) * v * ((p ^ s : ℕ) : ℤ) = (orderOf a : ℤ) * v by
              have hst : p ^ s * t = orderOf a := Nat.mul_div_cancel' hp_dvd
              have hstZ : ((p ^ s : ℕ) : ℤ) * (t : ℤ) = (orderOf a : ℤ) := by exact_mod_cast hst
              calc (t : ℤ) * v * ((p ^ s : ℕ) : ℤ) = (((p ^ s : ℕ) : ℤ) * (t : ℤ)) * v := by ring
                _ = (orderOf a : ℤ) * v := by rw [hstZ],
            zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, map_one]
      have hb_center : π b ∈ center K := by
        rw [mem_center_iff]; intro q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Ap' q
        change π g * π b = π b * π g
        rw [← map_mul, ← map_mul, mem_center_iff.mp (hA_le_z hb_A) g]
      have hb_comm : π b ∈ commutator K := by
        have hmap : (commutator Q).map π = commutator K := by
          rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
              Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective Ap')]
        rw [← hmap]
        exact ⟨b, hA_le_c hb_A, rfl⟩
      have hb_P : π b ∈ P := by
        have hpg : IsPGroup p (Subgroup.zpowers (π b)) := by
          intro ⟨x, hx⟩
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
          refine ⟨s, Subtype.ext ?_⟩
          change (π b ^ k) ^ (p ^ s) = 1
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hb_pow, one_zpow]
        let Zb : Subgroup K := Subgroup.zpowers (π b)
        let SP : Subgroup K :=
          { carrier := {x : K | ∃ u ∈ Zb, ∃ v ∈ (P : Subgroup K), x = u * v}
            one_mem' := ⟨1, one_mem _, 1, one_mem _, by simp⟩
            mul_mem' := by
              rintro _ _ ⟨u1, hu1, v1, hv1, rfl⟩ ⟨u2, hu2, v2, hv2, rfl⟩
              have hc : v1 * u2 = u2 * v1 := by
                obtain ⟨m0, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu2
                exact (Commute.zpow_right (mem_center_iff.mp hb_center v1) m0).eq
              exact ⟨u1 * u2, mul_mem hu1 hu2, v1 * v2, mul_mem hv1 hv2, by
                calc u1 * v1 * (u2 * v2) = u1 * (v1 * u2) * v2 := by group
                  _ = u1 * (u2 * v1) * v2 := by rw [hc]
                  _ = u1 * u2 * (v1 * v2) := by group⟩
            inv_mem' := by
              rintro _ ⟨u, hu, v, hv, rfl⟩
              have hc : v⁻¹ * u⁻¹ = u⁻¹ * v⁻¹ := by
                obtain ⟨m0, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
                exact (Commute.zpow_right (mem_center_iff.mp hb_center v⁻¹) m0).inv_right.eq
              exact ⟨u⁻¹, inv_mem hu, v⁻¹, inv_mem hv, by rw [mul_inv_rev, hc]⟩ }
        have hSP_pg : IsPGroup p SP := by
          rintro ⟨_, u, hu, v, hv, rfl⟩
          obtain ⟨ku, hku⟩ := hpg ⟨u, hu⟩
          obtain ⟨kv, hkv⟩ := P.isPGroup' ⟨v, hv⟩
          have hku' : u ^ (p ^ ku) = 1 := congrArg Subtype.val hku
          have hkv' : v ^ (p ^ kv) = 1 := congrArg Subtype.val hkv
          have hcomm_uv : Commute u v := by
            obtain ⟨m0, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
            exact (Commute.zpow_left ((mem_center_iff.mp hb_center v).symm) m0)
          refine ⟨max ku kv, Subtype.ext ?_⟩
          change (u * v) ^ (p ^ max ku kv) = 1
          rw [hcomm_uv.mul_pow]
          have h1 : u ^ (p ^ max ku kv) = 1 := by
            rw [show p ^ max ku kv = p ^ ku * p ^ (max ku kv - ku) by rw [← pow_add]; congr 1; omega,
                pow_mul, hku', one_pow]
          have h2 : v ^ (p ^ max ku kv) = 1 := by
            rw [show p ^ max ku kv = p ^ kv * p ^ (max ku kv - kv) by rw [← pow_add]; congr 1; omega,
                pow_mul, hkv', one_pow]
          rw [h1, h2, one_mul]
        have hP_le_SP : (P : Subgroup K) ≤ SP := fun v hv => ⟨1, one_mem _, v, hv, (one_mul v).symm⟩
        have heq_P : SP = (P : Subgroup K) := P.is_maximal' hSP_pg hP_le_SP
        have hmem_SP : π b ∈ SP := ⟨π b, Subgroup.mem_zpowers (π b), 1, one_mem _, (mul_one _).symm⟩
        rwa [heq_P] at hmem_SP
      -- Apply transfer `V : K →* Abelianization P`!
      let V : K →* Abelianization P := MonoidHom.transfer (Abelianization.of : P →* Abelianization P)
      have hVa_one : V (π b) = 1 := Abelianization.commutator_subset_ker V hb_comm
      have hVa_pow : V (π b) = (Abelianization.of ⟨π b, hb_P⟩) ^ (P : Subgroup K).index := by
        have hkey : ∀ (k : ℕ) (g₀ : K), g₀⁻¹ * (π b) ^ k * g₀ ∈ (P : Subgroup K) →
            g₀⁻¹ * (π b) ^ k * g₀ = (π b) ^ k := by
          intro k g₀ _
          have hc : g₀ * (π b) ^ k = (π b) ^ k * g₀ :=
            (Commute.pow_right (mem_center_iff.mp hb_center g₀) k)
          rw [show g₀⁻¹ * (π b) ^ k * g₀ = g₀⁻¹ * ((π b) ^ k * g₀) by group, ← hc, inv_mul_cancel_left]
        have htr := MonoidHom.transfer_eq_pow (Abelianization.of : P →* Abelianization P) (π b) hkey
        have hsub_eq : (⟨(π b) ^ (P : Subgroup K).index, MonoidHom.transfer_eq_pow_aux (π b) hkey⟩ : P) =
            (⟨π b, hb_P⟩ : P) ^ (P : Subgroup K).index := Subtype.ext rfl
        rw [show V (π b) = MonoidHom.transfer (Abelianization.of : P →* Abelianization P) (π b) from rfl,
            htr, hsub_eq, map_pow]
      rw [hVa_pow] at hVa_one
      have hcop_idx : Nat.Coprime (orderOf (Abelianization.of (⟨π b, hb_P⟩ : P))) (P : Subgroup K).index := by
        have hd1 : orderOf (Abelianization.of (⟨π b, hb_P⟩ : P)) ∣ p ^ s :=
          orderOf_dvd_of_pow_eq_one (by rw [← map_pow]; exact congrArg Abelianization.of (Subtype.ext (show (π b) ^ (p ^ s) = 1 from hb_pow)))
        have hndvd : ¬ p ∣ (P : Subgroup K).index := P.not_dvd_index
        exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left s |>.coprime_dvd_left hd1
      have hab_one : Abelianization.of (⟨π b, hb_P⟩ : P) = 1 := by
        have hdvd_idx : orderOf (Abelianization.of (⟨π b, hb_P⟩ : P)) ∣ (P : Subgroup K).index :=
          orderOf_dvd_of_pow_eq_one hVa_one
        exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop_idx (dvd_refl _) hdvd_idx)
      have hmem_cP : (⟨π b, hb_P⟩ : P) ∈ commutator P :=
        (QuotientGroup.eq_one_iff (N := commutator P) _).mp hab_one
      rw [hap_eq]
      exact ⟨⟨π b, hb_P⟩, hmem_cP, rfl⟩
    have hAmap_card : p ^ ((Nat.card A).factorization p) = Nat.card (A.map π) := by
      have hker : Ap'.subgroupOf A = (π.domRestrict A).ker := by
        ext ⟨x, hx⟩; simp [π]
      have hmul := Subgroup.card_mul_index (Ap'.subgroupOf A)
      rw [hker, Subgroup.index_ker] at hmul
      have hrange : (π.domRestrict A).range = A.map π := by ext q; simp
      rw [hrange] at hmul
      have hAp'_ndvd : ¬ p ∣ Nat.card (Ap'.subgroupOf A) := by
        intro hdvd
        obtain ⟨⟨⟨x, hxA⟩, hxAp'⟩, hord⟩ := exists_prime_orderOf_dvd_card' p hdvd
        have hordx : orderOf x = p := by simpa [Subgroup.orderOf_mk] using hord
        have hcop : (orderOf x).Coprime p := hxAp'.2
        rw [hordx] at hcop
        exact hp.ne_one (by simpa using hcop)
      have hAmap_pg : IsPGroup p (A.map π) := by
        rintro ⟨_, ⟨a, ha, rfl⟩⟩
        refine ⟨(orderOf a).factorization p, Subtype.ext ?_⟩
        change (π a) ^ (p ^ (orderOf a).factorization p) = 1
        rw [← map_pow]; refine (QuotientGroup.eq_one_iff _).mpr ?_
        refine ⟨A.pow_mem ha _, ?_⟩
        have hord_pos : 0 < orderOf a := orderOf_pos a
        have hdvd := Nat.ordProj_dvd (orderOf a) p
        have hord_pow : orderOf (a ^ p ^ (orderOf a).factorization p) =
            orderOf a / p ^ (orderOf a).factorization p := by
          rw [orderOf_pow' a (pow_ne_zero _ hp.ne_zero), Nat.gcd_eq_right hdvd]
        rw [hord_pow]
        refine Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr fun h => ?_)
        have : p ^ ((orderOf a).factorization p + 1) ∣ orderOf a := by
          rw [pow_succ]
          calc p ^ (orderOf a).factorization p * p
              ∣ p ^ (orderOf a).factorization p * (orderOf a / p ^ (orderOf a).factorization p) :=
                Nat.mul_dvd_mul_left _ h
            _ = orderOf a := Nat.mul_div_cancel' hdvd
        have := (hp.pow_dvd_iff_le_factorization hord_pos.ne').mp this
        omega
      obtain ⟨r, hr⟩ := IsPGroup.exists_card_eq hAmap_pg
      rw [← hmul, ← hker, hr, Nat.factorization_mul (Nat.card_pos.ne') (pow_ne_zero _ hp.ne_zero),
          Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hAp'_ndvd, zero_add,
          Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
    have hA_le_P' : p ^ ((Nat.card A).factorization p) ≤ Nat.card (commutator P) := by
      rw [hAmap_card]
      exact (Nat.card_mono (Set.toFinite _) hAmap_le).trans
        (Nat.card_image_of_injective Subtype.val_injective _).le
    refine ⟨hA_le_P'.trans (hP'_bound.trans (Nat.pow_le_pow_right (by omega) (by omega))), ?_⟩
    intro hpdvd
    have hpos : 0 < (Nat.card A).factorization p :=
      (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp (by simpa using hpdvd)
    have hgt1 : 1 < Nat.card (commutator P) := by
      calc 1 < p := hp.one_lt
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ ((Nat.card A).factorization p) := Nat.pow_le_pow_right hp.pos hpos
        _ ≤ Nat.card (commutator P) := hA_le_P'
    have hj_ge2 : 2 ≤ j := by
      by_contra hlt
      have : n ^ (j - 1) ≤ 1 := by
        rw [show j - 1 = 0 by omega, pow_zero]
      omega
    exact (dvd_pow_self p (by omega : j ≠ 0)).trans hjp_dvd
  -- Product over prime factors of `m`!
  have hA_card_eq : Nat.card A = ∏ p ∈ m.primeFactors, p ^ ((Nat.card A).factorization p) := by
    have hsub : (Nat.card A).primeFactors ⊆ m.primeFactors := by
      intro p hp_mem
      have hp_p := Nat.prime_of_mem_primeFactors hp_mem
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp_mem
      exact Nat.mem_primeFactors.mpr ⟨hp_p, (hA_p_bound p hp_p).2 hp_dvd, by omega⟩
    have hprod : Nat.card A = ∏ p ∈ (Nat.card A).primeFactors, p ^ ((Nat.card A).factorization p) := by
      have h1 := (Nat.prod_factorization_pow_eq_self (Nat.card_pos (α := A)).ne').symm
      rwa [Finsupp.prod, Nat.support_factorization] at h1
    conv_lhs => rw [hprod]
    exact Finset.prod_subset hsub (fun p hp_m hp_not => by
      have hndvd : ¬ p ∣ Nat.card A := fun hd =>
        hp_not (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp_m, hd, Nat.card_pos.ne'⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero])
  have hA_le : Nat.card A ≤ n ^ (∑ p ∈ m.primeFactors, (m.factorization p - 1)) := by
    rw [hA_card_eq, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' fun p hp_mem => (hA_p_bound p (Nat.prime_of_mem_primeFactors hp_mem)).1
  rw [hsplit]
  exact Nat.mul_le_mul hA_le hidx_le

private lemma main_bound (G : Type) [Group G] [Finite (commutatorSet G)] :
    let n := Nat.card (commutatorSet G)
    (n = 1 → commutator G = ⊥) ∧
    (2 ≤ n →
      Finite (commutator G) ∧
      (Nat.card (commutator G) : ℝ) ≤
        (n : ℝ) ^ (2 * (n : ℝ) * (Real.log (n : ℝ) / Real.log 2 + 1) - 1) ∧
      (Nat.card (commutator G) : ℝ) <
        (n : ℝ) ^ (2 * (n : ℝ) ^ 2 * (Real.log (n : ℝ) / Real.log 2))) := by
  intro n
  constructor
  · intro hn1
    have hsub : Subsingleton (commutatorSet G) := Finite.card_le_one_iff_subsingleton.mp hn1.le
    rw [eq_bot_iff, _root_.commutator_eq_closure]
    refine (Subgroup.closure_le _).mpr ?_
    rintro x hx
    have h1 : (⟨x, hx⟩ : commutatorSet G) = ⟨1, ⟨1, 1, by simp⟩⟩ :=
      Subsingleton.elim _ _
    exact congrArg Subtype.val h1
  · intro hn2
    let H := closureCommutatorRepresentatives G
    have hH_comm : Nat.card (commutatorSet H) = n :=
      card_commutatorSet_closureCommutatorRepresentatives
    have hH_der : Nat.card (commutator H) = Nat.card (commutator G) :=
      card_commutator_closureCommutatorRepresentatives
    have hH_m_le : (center H).index ≤ n ^ (2 * n) := by
      refine (Subgroup.index_center_le_pow H).trans ?_
      rw [hH_comm]
      exact Nat.pow_le_pow_right (by omega) (rank_closureCommutatorRepresentatives_le G)
    have : FiniteIndex (center H) := inferInstance
    -- Build torsion-free finite-index subgroup `F ≤ center H`
    have : Group.FG H := inferInstance
    have : Group.FG (center H) := Subgroup.fg_of_index_ne_zero (center H)
    let _ : CommGroup (center H) :=
      { mul_comm := fun a b => Subtype.ext (mem_center_iff.mp a.2 b.1).symm }
    have : AddGroup.FG (Additive (center H)) := by
      classical
      obtain ⟨s, hs⟩ := ‹Group.FG (center H)›.out
      refine ⟨⟨s.image Additive.ofMul, ?_⟩⟩
      rw [eq_top_iff]
      intro x _
      have hsub : ∀ g : center H, g ∈ Subgroup.closure (s : Set (center H)) →
          Additive.ofMul g ∈ AddSubgroup.closure ((s.image Additive.ofMul : Finset _) : Set (Additive (center H))) := by
        intro g hg
        induction hg using Subgroup.closure_induction with
        | mem g hg =>
          exact AddSubgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg))
        | one => exact AddSubgroup.zero_mem _
        | mul _ _ _ _ ha hb => exact AddSubgroup.add_mem _ ha hb
        | inv _ _ ha => exact AddSubgroup.neg_mem _ ha
      exact hsub (Additive.toMul x) (hs.symm ▸ Subgroup.mem_top _)
    obtain ⟨r, ι, _, p, _, e, ⟨equiv⟩⟩ :=
      AddCommGroup.equiv_free_prod_directSum_zmod (Additive (center H))
    let F : Subgroup H :=
      { carrier := {h : H | ∃ hh : h ∈ center H, (equiv (Additive.ofMul ⟨h, hh⟩)).2 = 0}
        one_mem' := ⟨one_mem _, (congrArg Prod.snd (equiv.map_zero)).trans rfl⟩
        mul_mem' := by
          rintro a b ⟨ha, hfa⟩ ⟨hb, hfb⟩
          refine ⟨mul_mem ha hb, ?_⟩
          have hadd : equiv (Additive.ofMul (⟨a, ha⟩ * ⟨b, hb⟩ : center H)) = equiv (Additive.ofMul ⟨a, ha⟩) + equiv (Additive.ofMul ⟨b, hb⟩) := equiv.map_add _ _
          exact (congrArg Prod.snd hadd).trans (by change _ + _ = 0; rw [hfa, hfb, add_zero])
        inv_mem' := by
          rintro a ⟨ha, hfa⟩
          refine ⟨inv_mem ha, ?_⟩
          change (equiv (Additive.ofMul ⟨a, ha⟩⁻¹)).2 = 0
          simp [hfa] }
    have hF_le_Z : F ≤ center H := fun _ hx => hx.1
    have : F.Normal := normal_of_le_center hF_le_Z
    have hF_disj : F ⊓ commutator H = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨⟨hxZ, hx0⟩, hxC⟩
      have hpow : x ^ (center H).index = 1 := by
        have h1 : ((MonoidHom.transferCenterPow H) x : H) = 1 :=
          congrArg Subtype.val (Abelianization.commutator_subset_ker (MonoidHom.transferCenterPow H) hxC)
        rwa [MonoidHom.transferCenterPow_apply] at h1
      have heq0 : (center H).index • equiv (Additive.ofMul ⟨x, hxZ⟩) = 0 := by
        rw [← map_nsmul]
        have : (center H).index • Additive.ofMul (⟨x, hxZ⟩ : center H) = 0 := by
          change Additive.ofMul ((⟨x, hxZ⟩ : center H) ^ (center H).index) = 0
          rw [show (⟨x, hxZ⟩ : center H) ^ (center H).index = 1 from Subtype.ext hpow]; rfl
        rw [this, map_zero]
      have hf1 : (center H).index • (equiv (Additive.ofMul ⟨x, hxZ⟩)).1 = 0 :=
        congrArg Prod.fst heq0
      have h1_zero : (equiv (Additive.ofMul ⟨x, hxZ⟩)).1 = 0 := by
        ext i
        have hi := congrFun (congrArg DFunLike.coe hf1) i
        simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at hi
        exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr FiniteIndex.index_ne_zero)
      have hall : equiv (Additive.ofMul ⟨x, hxZ⟩) = 0 := Prod.ext h1_zero hx0
      have h1 : (⟨x, hxZ⟩ : center H) = 1 := by
        have := equiv.injective (hall.trans (map_zero equiv).symm)
        exact Additive.ofMul.injective this
      exact congrArg Subtype.val h1
    have : Finite (H ⧸ F) := by
      have : Finite (H ⧸ center H) := Subgroup.finite_quotient_of_finiteIndex
      have : Finite (center H ⧸ F.subgroupOf (center H)) := by
        let qf : Additive (center H) →+ DirectSum ι (fun i => ZMod (p i ^ e i)) :=
          (AddMonoidHom.snd _ _).comp equiv.toAddMonoidHom
        have hker : ∀ x : center H, x ∈ F.subgroupOf (center H) ↔ qf (Additive.ofMul x) = 0 :=
          fun x => ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩
        have hinj : Function.Injective (fun q : center H ⧸ F.subgroupOf (center H) =>
            Quotient.liftOn' q (fun x => qf (Additive.ofMul x)) (fun a b hab => by
              have hmem : a⁻¹ * b ∈ F.subgroupOf (center H) :=
                QuotientGroup.leftRel_apply.mp hab
              have h0 := (hker (a⁻¹ * b)).mp hmem
              change qf (Additive.ofMul a) = qf (Additive.ofMul b)
              rw [show Additive.ofMul (a⁻¹ * b) = Additive.ofMul b - Additive.ofMul a by
                simp [sub_eq_add_neg, add_comm]] at h0
              exact (sub_eq_zero.mp (by rwa [map_sub] at h0)).symm)) := by
          intro q1 q2 h
          obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ q1
          obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ q2
          refine QuotientGroup.eq.mpr ?_
          apply (hker (a⁻¹ * b)).mpr
          rw [show Additive.ofMul (a⁻¹ * b) = Additive.ofMul b - Additive.ofMul a by
            simp [sub_eq_add_neg, add_comm], map_sub, sub_eq_zero]
          exact h.symm
        have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (‹∀ i, Nat.Prime (p i)› i).ne_zero⟩
        have : Finite (DirectSum ι fun i => ZMod (p i ^ e i)) :=
          Finite.of_equiv (∀ i, ZMod (p i ^ e i)) (DFinsupp.equivFunOnFintype).symm
        exact Finite.of_injective _ hinj
      have hidx_ne : F.index ≠ 0 := by
        have hmul : F.relIndex (center H) * (center H).index = F.index :=
          Subgroup.relIndex_mul_index hF_le_Z
        rw [← hmul]
        exact mul_ne_zero Subgroup.index_ne_zero_of_finite Subgroup.index_ne_zero_of_finite
      have : F.FiniteIndex := ⟨hidx_ne⟩
      infer_instance
    let Q := H ⧸ F
    let π := QuotientGroup.mk' F
    have hQ_der : Nat.card (commutator Q) = Nat.card (commutator G) := by
      rw [← hH_der]
      have hmap : (commutator H).map π = commutator Q := by
        rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
            Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective F)]
      rw [← hmap]
      symm
      refine Nat.card_congr ?_
      refine Equiv.ofBijective (fun x => ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩) ⟨?_, ?_⟩
      · intro a b hab
        have hmem : a.1⁻¹ * b.1 ∈ F := (QuotientGroup.eq.mp (congrArg Subtype.val hab))
        have hmemC : a.1⁻¹ * b.1 ∈ commutator H := mul_mem (inv_mem a.2) b.2
        have h1 : a.1⁻¹ * b.1 ∈ (⊥ : Subgroup H) := hF_disj ▸ (show a.1⁻¹ * b.1 ∈ F ⊓ commutator H from ⟨hmem, hmemC⟩)
        exact Subtype.ext (eq_of_inv_mul_eq_one h1)
      · rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
    have hQ_comm : Nat.card (commutatorSet Q) ≤ n := by
      have himg : commutatorSet Q ⊆ π '' commutatorSet H := by
        rintro _ ⟨a, b, rfl⟩
        obtain ⟨a', rfl⟩ := QuotientGroup.mk'_surjective F a
        obtain ⟨b', rfl⟩ := QuotientGroup.mk'_surjective F b
        exact ⟨⁅a', b'⁆, ⟨a', b', rfl⟩, map_commutatorElement π a' b'⟩
      exact (Nat.card_mono (Set.toFinite _) himg).trans
        ((Nat.card_image_le (Set.toFinite _)).trans hH_comm.le)
    have hQ_m_le : (center Q).index ≤ n ^ (2 * n) := by
      have hZ_map : (center H).map π ≤ center Q := by
        rintro _ ⟨z, hz, rfl⟩; rw [mem_center_iff]; intro q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective F q
        change π g * π z = π z * π g
        rw [← map_mul, ← map_mul, mem_center_iff.mp hz g]
      let θ : H ⧸ center H →* Q ⧸ center Q :=
        QuotientGroup.lift (center H) ((QuotientGroup.mk' (center Q)).comp π)
          (fun z hz => (QuotientGroup.eq_one_iff (π z)).mpr (hZ_map ⟨z, hz, rfl⟩))
      have hsurj : Function.Surjective θ := fun w => by
        obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective (center Q) w
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective F q
        exact ⟨QuotientGroup.mk' (center H) g, rfl⟩
      have hdvd := Subgroup.card_dvd_of_surjective θ hsurj
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero FiniteIndex.index_ne_zero) hdvd).trans hH_m_le
    have hbound_real : (Nat.card (commutator G) : ℝ) ≤
        (n : ℝ) ^ (2 * (n : ℝ) * (Real.log (n : ℝ) / Real.log 2 + 1) - 1) := by
      rw [← hQ_der]
      set m := (center Q).index
      have hm_pos : 0 < m := Nat.pos_of_ne_zero FiniteIndex.index_ne_zero
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
      have hlog_ratio_ge1 : 1 ≤ Real.log (n : ℝ) / Real.log 2 := by
        rw [one_le_div hlog2_pos]; exact hlogn_ge
      by_cases hm1 : m = 1
      · -- `Q` is abelian, so `|Q'| = 1`
        have htop : center Q = ⊤ := by
          rw [eq_top_iff]; intro q _
          have : Subsingleton (Q ⧸ center Q) := Finite.card_le_one_iff_subsingleton.mp hm1.le
          exact (QuotientGroup.eq_one_iff q).mp (Subsingleton.elim _ _)
        have hbot : commutator Q = ⊥ := by
          rw [eq_bot_iff, _root_.commutator_eq_closure]; refine (Subgroup.closure_le _).mpr ?_
          rintro _ ⟨a, b, rfl⟩
          simp [commutatorElement_def, (mem_center_iff.mp (htop ▸ mem_top a) b).symm]
        rw [hbot, Subgroup.card_bot, Nat.cast_one]
        exact Real.one_le_rpow hn_ge1 (by nlinarith)
      · have hm2 : 2 ≤ m := by omega
        have hnat := card_commutator_le_finite hn2 hQ_comm hm2
        set E := ∑ p ∈ m.primeFactors, (m.factorization p - 1)
        set S := ∑ p ∈ m.primeFactors, m.factorization p
        have hE_le : E + 1 ≤ S := by
          have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
          obtain ⟨p0, hp0⟩ := hne
          have h1 : 1 ≤ m.factorization p0 :=
            ((Nat.prime_of_mem_primeFactors hp0).pow_dvd_iff_le_factorization hm_pos.ne').mp
              (by simpa using Nat.dvd_of_mem_primeFactors hp0)
          have hsum_eq : ∑ p ∈ m.primeFactors, ((m.factorization p - 1) + if p = p0 then 1 else 0) ≤ S := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp1 : 1 ≤ m.factorization p :=
              ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hm_pos.ne').mp
                (by simpa using Nat.dvd_of_mem_primeFactors hp)
            split_ifs <;> omega
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ _ (fun _ => 1), if_pos hp0] at hsum_eq
          exact hsum_eq
        have h2pow_le_m : 2 ^ S ≤ m := by
          calc 2 ^ S = ∏ p ∈ m.primeFactors, 2 ^ (m.factorization p) := (Finset.prod_pow_eq_pow_sum _ _ _).symm
            _ ≤ ∏ p ∈ m.primeFactors, p ^ (m.factorization p) :=
                Finset.prod_le_prod' fun p hp => Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _
            _ = m := Nat.prod_factorization_pow_eq_self hm_pos.ne'
        have hS_real : (S : ℝ) ≤ 2 * (n : ℝ) * (Real.log (n : ℝ) / Real.log 2) := by
          have h1 : (2 : ℝ) ^ S ≤ (n : ℝ) ^ (2 * n) := by exact_mod_cast h2pow_le_m.trans hQ_m_le
          have h2 : Real.log ((2 : ℝ) ^ S) ≤ Real.log ((n : ℝ) ^ (2 * n)) :=
            Real.log_le_log (by positivity) h1
          rw [Real.log_pow, Real.log_pow] at h2
          rw [show 2 * (n : ℝ) * (Real.log (n : ℝ) / Real.log 2) = (2 * (n : ℝ) * Real.log (n : ℝ)) / Real.log 2 by ring,
              le_div_iff₀ hlog2_pos]
          push_cast at h2; linarith
        have hnat_r : (Nat.card (commutator Q) : ℝ) ≤ (n : ℝ) ^ E * (n : ℝ) ^ (2 * n) := by
          have : Nat.card (commutator Q) ≤ n ^ E * n ^ (2 * n) :=
            hnat.trans (Nat.mul_le_mul_left _ hQ_m_le)
          exact_mod_cast this
        calc (Nat.card (commutator Q) : ℝ)
            ≤ (n : ℝ) ^ E * (n : ℝ) ^ (2 * n) := hnat_r
          _ = (n : ℝ) ^ (((E + 2 * n : ℕ) : ℝ)) := by
              rw [← pow_add, Real.rpow_natCast]
          _ ≤ (n : ℝ) ^ (2 * (n : ℝ) * (Real.log (n : ℝ) / Real.log 2 + 1) - 1) := by
              apply Real.rpow_le_rpow_of_exponent_le hn_ge1
              have hEr : (E : ℝ) + 1 ≤ (S : ℝ) := by exact_mod_cast hE_le
              push_cast; linarith
    refine ⟨inferInstance, hbound_real, hbound_real.trans_lt ?_⟩
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlr : 1 ≤ Real.log (n : ℝ) / Real.log 2 := by
      rw [one_le_div hlog2_pos]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
    apply Real.rpow_lt_rpow_of_exponent_lt hn_gt1
    have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    set L : ℝ := Real.log (n : ℝ) / Real.log 2
    have h1 : 2 * (n : ℝ) ≤ 2 * (n : ℝ) * L := by nlinarith
    have h2 : 4 * (n : ℝ) * L ≤ 2 * (n : ℝ) ^ 2 * L := by nlinarith
    linarith

end OMA.P_mo_435656_c2

theorem OMA.solution : type_of% @OMA.S_mo_435656_c2.main := by
  refine ⟨OMA.P_mo_435656_c2.main_bound, ?_, ?_⟩
  · intro G _ ⟨c, hc⟩
    have hc1 : c = 1 := by simpa [commutatorElement_def] using (hc 1 1).symm
    rw [eq_bot_iff, _root_.commutator_eq_closure]
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨a, b, rfl⟩
    rw [hc a b, hc1]; exact one_mem _
  · simp [Real.log_one]
