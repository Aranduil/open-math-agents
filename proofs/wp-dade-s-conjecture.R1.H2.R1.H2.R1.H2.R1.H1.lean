-- Author: Xavier Butler (with AI research assistance).
-- Full OMA.solution proof of Dade's Conjecture for all finite non-solvable groups
-- of order <= 100 with v_p(|G|) = 1 (classifying G ~= A5, all 5 irreps of A5,
-- Sylow normalizers N(S3) ~= D6 and N(S5) ~= D10, and exact 3- and 5-block counts).
import OMAReductions.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Index
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt

namespace DadeA5Proof

-- ===== DadePart1 =====


private lemma isSolvable_of_isPGroup {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hP : IsPGroup p G) : Group.IsSolvable G := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent G := hP.isNilpotent
  exact inferInstance

private lemma sign_involution_aux {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (k : ℕ) (σ : Equiv.Perm α),
      (∀ x, σ (σ x) = x) → σ.support.card = 2 * k →
      Equiv.Perm.sign σ = (-1 : ℤˣ) ^ k
  | 0, σ, _, hcard => by
    have hsupp : σ.support = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
    have h1 : σ = 1 := Equiv.Perm.support_eq_empty_iff.mp hsupp
    simp [h1]
  | k + 1, σ, hinv, hcard => by
    have hne : σ.support.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne
    have hab : σ a ≠ a := Equiv.Perm.mem_support.mp ha
    have hba : a ≠ σ a := hab.symm
    let b := σ a
    have hb : b ∈ σ.support := by
      rw [Equiv.Perm.mem_support]
      intro h; exact hab (by simpa [b, hinv a] using h.symm)
    let τ : Equiv.Perm α := σ * Equiv.swap a b
    have hτ_a : τ a = a := by simp [τ, b, hinv a]
    have hτ_b : τ b = b := by simp [τ, b, Equiv.swap_apply_right]
    have hτ_other : ∀ x, x ≠ a → x ≠ b → τ x = σ x := by
      intro x hxa hxb
      simp [τ, Equiv.swap_apply_of_ne_of_ne hxa hxb]
    have hτ_inv : ∀ x, τ (τ x) = x := by
      intro x
      by_cases hxa : x = a
      · subst hxa; simp [hτ_a]
      · by_cases hxb : x = b
        · subst hxb; simp [hτ_b]
        · have hσxa : σ x ≠ a := fun h => hxb (by
            have : σ (σ x) = σ a := congrArg σ h
            simpa [b, hinv x] using this)
          have hσxb : σ x ≠ b := fun h => hxa (by
            have : σ (σ x) = σ b := congrArg σ h
            simpa [b, hinv] using this)
          rw [hτ_other x hxa hxb, hτ_other (σ x) hσxa hσxb, hinv x]
    have hτ_supp : τ.support = (σ.support.erase a).erase b := by
      ext x
      simp only [Equiv.Perm.mem_support, Finset.mem_erase]
      by_cases hxa : x = a
      · subst hxa; simp [hτ_a]
      · by_cases hxb : x = b
        · subst hxb; simp [hτ_b]
        · simp [hxa, hxb, hτ_other x hxa hxb]
    have hτ_card : τ.support.card = 2 * k := by
      rw [hτ_supp, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, hb⟩),
        Finset.card_erase_of_mem ha]
      omega
    have hih := sign_involution_aux k τ hτ_inv hτ_card
    have hσeq : σ = τ * Equiv.swap a b := by
      simp [τ, mul_assoc]
    rw [hσeq, map_mul, hih, Equiv.Perm.sign_swap hba, pow_succ]

private lemma exists_index_two_of_two_mul_odd {G : Type*} [Group G] [Finite G]
    (h2 : 2 ∣ Nat.card G) (h4 : ¬ 4 ∣ Nat.card G) :
    ∃ N : Subgroup G, N.Normal ∧ N.index = 2 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have h2f : 2 ∣ Fintype.card G := by rwa [← Nat.card_eq_fintype_card]
  have h4f : ¬ 4 ∣ Fintype.card G := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨m, hm⟩ := h2f
  have hm_odd : Odd m := by
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    rcases hnot with ⟨r, hr⟩
    exact h4f ⟨r, by omega⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 2 (by omega : 2 ∣ Fintype.card G)
  let φ : G →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom G G)
  have hsign : φ g = -1 := by
    let σ : Equiv.Perm G := MulAction.toPerm g
    have hg2 : g * g = 1 := by
      have hpow := pow_orderOf_eq_one g
      rw [hg, sq] at hpow
      exact hpow
    have hinv : ∀ x : G, σ (σ x) = x := by
      intro x
      change g * (g * x) = x
      rw [← mul_assoc, hg2, one_mul]
    have hne : g ≠ 1 := by
      intro h1; rw [h1, orderOf_one] at hg; norm_num at hg
    have hsupp : σ.support = Finset.univ := by
      ext x
      simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
      intro hx
      have hgx : g * x = 1 * x := by simpa [σ, MulAction.toPerm_apply] using hx
      exact hne (mul_right_cancel hgx)
    have hcard : σ.support.card = 2 * m := by
      rw [hsupp, Finset.card_univ, hm]
    change Equiv.Perm.sign σ = -1
    rw [sign_involution_aux m σ hinv hcard]
    exact hm_odd.neg_one_pow
  refine ⟨φ.ker, φ.normal_ker, ?_⟩
  have hsurj : Function.Surjective φ := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one φ⟩
    · exact ⟨g, hsign⟩
  have hcard_q : Nat.card (G ⧸ φ.ker) = Nat.card ℤˣ :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
  rw [Subgroup.index_eq_card, hcard_q, Nat.card_eq_fintype_card]
  decide

private lemma isSolvable_of_normal_subgroup {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hN : Group.IsSolvable N) (hQ : Group.IsSolvable (G ⧸ N)) : Group.IsSolvable G := by
  exact Group.isSolvable_of_ker_le_range N.subtype (QuotientGroup.mk' N) (by
    rw [QuotientGroup.ker_mk', Subgroup.range_subtype])

private lemma sylow_card_fact {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (P : Sylow p G) : Nat.card P.toSubgroup = p ^ (Nat.card G).factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  exact P.card_eq_multiplicity

private lemma not_dvd_factorial_of_simple_sylow {G : Type*} [Group G] [Finite G]
    (hsimple : IsSimpleGroup G) (hnsolv : ¬ Group.IsSolvable G) (p : ℕ) (hp : p.Prime)
    (hpG : p ∣ Nat.card G) :
    let k := Nat.card (Sylow p G)
    1 < k ∧ k ∣ Nat.card G / p ^ (Nat.card G).factorization p ∧
      k ≡ 1 [MOD p] ∧ Nat.card G ∣ k.factorial := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype G := Fintype.ofFinite G
  set k := Nat.card (Sylow p G)
  set d := p ^ (Nat.card G).factorization p
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  have hP_card : Nat.card P.toSubgroup = d := sylow_card_fact hp P
  have hfac_pos : 0 < (Nat.card G).factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp Nat.card_pos.ne' hpG
  have hP_ne_bot : P.toSubgroup ≠ ⊥ := by
    intro hbot
    have h1 : Nat.card P.toSubgroup = 1 := by
      have : Nat.card P.toSubgroup = Nat.card (⊥ : Subgroup G) :=
        congrArg (fun H : Subgroup G => Nat.card H) hbot
      simpa using this
    have hgt : 1 < d := one_lt_pow₀ hp.one_lt hfac_pos.ne'
    omega
  have hP_ne_top : P.toSubgroup ≠ ⊤ := by
    intro htop
    have hcard_eq : Nat.card P.toSubgroup = Nat.card G := by
      have : Nat.card P.toSubgroup = Nat.card (⊤ : Subgroup G) :=
        congrArg (fun H : Subgroup G => Nat.card H) htop
      simpa using this
    have hPG : IsPGroup p G := IsPGroup.of_card (hcard_eq.symm.trans hP_card)
    exact hnsolv (isSolvable_of_isPGroup hp hPG)
  have hk_ne_one : k ≠ 1 := by
    intro hk1
    have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hk1).1
    have hnorm : P.toSubgroup.Normal := P.normal_of_subsingleton
    rcases hsimple.eq_bot_or_eq_top_of_normal P.toSubgroup hnorm with h | h
    · exact hP_ne_bot h
    · exact hP_ne_top h
  have hk_pos : 0 < k := Nat.card_pos
  have hk_gt : 1 < k := by omega
  have hmod : k ≡ 1 [MOD p] := card_sylow_modEq_one p G
  have hdvd_full : k ∣ Nat.card G := by
    have hk_idx : k = (Subgroup.normalizer (P : Set G)).index := by
      rw [Subgroup.index_eq_card]
      exact Sylow.card_eq_card_quotient_normalizer P
    rw [hk_idx]
    exact Subgroup.index_dvd_card _
  have hcop : Nat.Coprime k d := by
    apply Nat.Coprime.pow_right
    exact (hp.coprime_iff_not_dvd.mpr (not_dvd_card_sylow p G)).symm
  have hdvd_quot : k ∣ Nat.card G / d := by
    have hpp : d ∣ Nat.card G := Nat.ordProj_dvd (Nat.card G) p
    have : k * d ∣ Nat.card G := hcop.mul_dvd_of_dvd_of_dvd hdvd_full hpp
    rcases this with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hpos : 0 < d := pow_pos hp.pos _
    have hmul : Nat.card G / d * d = k * q * d := by
      rw [Nat.div_mul_cancel hpp, hq]; ring
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  let act : G →* Equiv.Perm (Sylow p G) := MulAction.toPermHom G (Sylow p G)
  have hker_ne_top : act.ker ≠ ⊤ := by
    intro htop
    have : Nontrivial (Sylow p G) := Finite.one_lt_card_iff_nontrivial.mp hk_gt
    obtain ⟨Q, hQ⟩ := exists_ne P
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
    have hmem : g ∈ act.ker := by rw [htop]; trivial
    have hfix : act g P = P := by
      rw [MonoidHom.mem_ker] at hmem
      rw [hmem]; rfl
    exact hQ (hg.symm.trans hfix)
  have hker_bot : act.ker = ⊥ :=
    (hsimple.eq_bot_or_eq_top_of_normal act.ker act.normal_ker).resolve_right hker_ne_top
  have hinj : Function.Injective act := (MonoidHom.ker_eq_bot_iff act).mp hker_bot
  have hdvd_fact : Nat.card G ∣ k.factorial := by
    have hcard_perm : Nat.card (Equiv.Perm (Sylow p G)) = k.factorial := by
      let _ : Fintype (Sylow p G) := Fintype.ofFinite (Sylow p G)
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card]
    rw [← hcard_perm]
    have hrange : Nat.card act.range = Nat.card G :=
      Nat.card_congr (Equiv.ofBijective act.rangeRestrict
        ⟨fun a b h => hinj (congrArg Subtype.val h), act.rangeRestrict_surjective⟩).symm
    rw [← hrange]
    exact Subgroup.card_subgroup_dvd_card act.range
  exact ⟨hk_gt, hdvd_quot, hmod, hdvd_fact⟩

private lemma card_subtype_ne_one {α : Type*} [One α] [Fintype α] [DecidableEq α]
    {m : ℕ} (hcard : Fintype.card α = m + 1) :
    Fintype.card {x : α // x ≠ 1} = m := by
  have h1 : Fintype.card {x : α // x = 1} = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨1, rfl⟩, fun ⟨y, hy⟩ => Subtype.ext hy⟩
  have hsum : Fintype.card {x : α // x ≠ 1} = Fintype.card α - Fintype.card {x : α // x = 1} :=
    Fintype.card_subtype_compl (fun x : α => x = 1)
  omega

private lemma factor_56_7 : (56 : ℕ).factorization 7 = 1 := by
  have : (56 : ℕ) = 7 ^ 1 * 8 := by norm_num
  rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.Prime.factorization_pow (by decide : Nat.Prime 7), Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 7 ∣ 8)]

private lemma factor_56_2 : (56 : ℕ).factorization 2 = 3 := by
  have : (56 : ℕ) = 2 ^ 3 * 7 := by norm_num
  rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 7)]

private lemma factor_60_2 : (60 : ℕ).factorization 2 = 2 := by
  have : (60 : ℕ) = 2 ^ 2 * 15 := by norm_num
  rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 15)]

private lemma factor_60_5 : (60 : ℕ).factorization 5 = 1 := by
  have : (60 : ℕ) = 5 ^ 1 * 12 := by norm_num
  rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.Prime.factorization_pow (by decide : Nat.Prime 5), Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 12)]

private lemma orderOf_dvd_of_mem_subgroup {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} {m : ℕ} (hcard : Nat.card H = m) {x : G} (hx : x ∈ H) :
    orderOf x ∣ m := by
  have hdvd : orderOf (⟨x, hx⟩ : H) ∣ Nat.card H := orderOf_dvd_natCard (⟨x, hx⟩ : H)
  rwa [← Subgroup.orderOf_coe, hcard] at hdvd

private lemma simple_card_ne_56 {G : Type*} [Group G] [Finite G]
    (hsimple : IsSimpleGroup G) (hnsolv : ¬ Group.IsSolvable G) : Nat.card G ≠ 56 := by
  intro h56
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h7 := not_dvd_factorial_of_simple_sylow hsimple hnsolv 7 (by decide) (by omega)
  rw [h56, factor_56_7] at h7
  have hk7 : Nat.card (Sylow 7 G) = 8 := by
    rcases h7 with ⟨hgt, hdvd, hmod, _⟩
    have hle : Nat.card (Sylow 7 G) ≤ 8 := Nat.le_of_dvd (by decide) hdvd
    change Nat.card (Sylow 7 G) % 7 = 1 % 7 at hmod
    omega
  have hcard_sylow7 : ∀ P : Sylow 7 G, Nat.card P.toSubgroup = 7 := fun P => by
    have := sylow_card_fact (by decide : Nat.Prime 7) P
    rw [h56, factor_56_7] at this
    simpa using this
  have hinter : ∀ P Q : Sylow 7 G, P ≠ Q → ∀ x : G, x ∈ P → x ∈ Q → x = 1 := by
    intro P Q hPQ x hxP hxQ
    by_contra hx1
    have hdvdP : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) ∣ 7 := by
      have hsub := Subgroup.card_dvd_of_le (inf_le_left : P.toSubgroup ⊓ Q.toSubgroup ≤ P.toSubgroup)
      rwa [hcard_sylow7 P] at hsub
    have hgt1 : 1 < Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) := by
      have : Nontrivial (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) :=
        ⟨⟨⟨x, hxP, hxQ⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩⟩
      exact Finite.one_lt_card
    have heq7 : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = 7 := by
      rcases (Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 7) _ hdvdP) with h1 | h7'
      · omega
      · exact h7'
    have hinfP : P.toSubgroup ⊓ Q.toSubgroup = P.toSubgroup :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [heq7, hcard_sylow7 P])
    have hinfQ : P.toSubgroup ⊓ Q.toSubgroup = Q.toSubgroup :=
      Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [heq7, hcard_sylow7 Q])
    exact hPQ (Sylow.ext (hinfP.symm.trans hinfQ))
  let S7 : Finset G := Finset.univ.filter (fun x : G => orderOf x = 7)
  have hS7_ge : 48 ≤ S7.card := by
    let _ : Fintype (Sylow 7 G) := Fintype.ofFinite (Sylow 7 G)
    let f : (Σ P : Sylow 7 G, {x : P.toSubgroup // x ≠ 1}) → S7 := fun p =>
      ⟨p.2.1.1, by
        simp only [S7, Finset.mem_filter, Finset.mem_univ, true_and]
        have hx1 : (p.2.1 : G) ≠ 1 := fun h => p.2.2 (Subtype.ext h)
        have hdvd : orderOf (p.2.1 : G) ∣ 7 := orderOf_dvd_of_mem_subgroup (hcard_sylow7 p.1) p.2.1.2
        rcases (Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 7) _ hdvd) with h1 | h7'
        · exact False.elim (hx1 (orderOf_eq_one_iff.mp h1))
        · exact h7'⟩
    have hf_inj : Function.Injective f := by
      intro ⟨P, ⟨x, hx⟩⟩ ⟨Q, ⟨y, hy⟩⟩ hxy
      have hval : (x : G) = (y : G) := congrArg Subtype.val hxy
      have hx1 : (x : G) ≠ 1 := fun h => hx (Subtype.ext h)
      have hPQ : P = Q := by
        by_contra hne
        exact hx1 (hinter P Q hne x x.2 (hval ▸ y.2))
      subst hPQ
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext hval)))
    have hcard_dom : Fintype.card (Σ P : Sylow 7 G, {x : P.toSubgroup // x ≠ 1}) = 48 := by
      rw [Fintype.card_sigma]
      have hterm : ∀ P : Sylow 7 G, Fintype.card {x : P.toSubgroup // x ≠ 1} = 6 := fun P =>
        card_subtype_ne_one (by rw [← Nat.card_eq_fintype_card]; exact hcard_sylow7 P)
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have : Fintype.card (Sylow 7 G) = 8 := by rw [← Nat.card_eq_fintype_card]; exact hk7
      omega
    have hle := Fintype.card_le_of_injective f hf_inj
    rw [hcard_dom, Fintype.card_coe] at hle
    exact hle
  have h2_info := not_dvd_factorial_of_simple_sylow hsimple hnsolv 2 Nat.prime_two (by omega)
  have : Nontrivial (Sylow 2 G) := Finite.one_lt_card_iff_nontrivial.mp h2_info.1
  obtain ⟨P2, Q2, hne2⟩ := exists_pair_ne (Sylow 2 G)
  have hP2_card : Nat.card P2.toSubgroup = 8 := by
    have := sylow_card_fact Nat.prime_two P2
    rw [h56, factor_56_2] at this
    simpa using this
  have hQ2_card : Nat.card Q2.toSubgroup = 8 := by
    have := sylow_card_fact Nat.prime_two Q2
    rw [h56, factor_56_2] at this
    simpa using this
  let U : Finset G := Finset.univ.filter (fun x : G => x ∈ P2.toSubgroup ∨ x ∈ Q2.toSubgroup)
  have hU_disj : Disjoint U S7 := by
    rw [Finset.disjoint_left]
    intro x hxU hxS
    simp only [U, S7, Finset.mem_filter, Finset.mem_univ, true_and] at hxU hxS
    rcases hxU with hxP | hxQ
    · have hdvd : orderOf x ∣ 8 := orderOf_dvd_of_mem_subgroup hP2_card hxP
      rw [hxS] at hdvd; norm_num at hdvd
    · have hdvd : orderOf x ∣ 8 := orderOf_dvd_of_mem_subgroup hQ2_card hxQ
      rw [hxS] at hdvd; norm_num at hdvd
  have hU_gt : 8 < U.card := by
    let P2s : Finset G := Finset.univ.filter (fun x : G => x ∈ P2.toSubgroup)
    have hP2s_card : P2s.card = 8 := by
      have hsub : P2s.card = Fintype.card P2.toSubgroup := (Fintype.card_subtype _).symm
      rw [hsub, ← Nat.card_eq_fintype_card]
      exact hP2_card
    have hsub : P2s ⊂ U := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => by
        simp only [P2s, U, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact Or.inl hx, ?_⟩
      intro heq
      apply hne2
      apply Sylow.ext
      have hQleP : Q2.toSubgroup ≤ P2.toSubgroup := by
        intro y hy
        have hyU : y ∈ U := by
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inr hy
        rw [← heq] at hyU
        simp only [P2s, Finset.mem_filter, Finset.mem_univ, true_and] at hyU
        exact hyU
      exact (Subgroup.eq_of_le_of_card_ge hQleP (by rw [hQ2_card, hP2_card])).symm
    have := Finset.card_lt_card hsub
    omega
  have htot : U.card + S7.card ≤ Fintype.card G := by
    rw [← Finset.card_union_of_disjoint hU_disj]
    exact Finset.card_le_univ _
  have hG56 : Fintype.card G = 56 := by rw [← Nat.card_eq_fintype_card]; exact h56
  omega

private def maxPrimePowFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f + 1, p, n => if 1 < p ∧ p ∣ n then p * maxPrimePowFuel f p (n / p) else 1

private lemma maxPrimePowFuel_eq (p : ℕ) (hp : p.Prime) :
    ∀ (f n : ℕ), 0 < n → n.factorization p ≤ f → maxPrimePowFuel f p n = p ^ n.factorization p
  | 0, n, _, hle => by
    have h0 : n.factorization p = 0 := by omega
    simp [maxPrimePowFuel, h0]
  | f + 1, n, hn, hle => by
    simp only [maxPrimePowFuel]
    by_cases hd : p ∣ n
    · have hcond : 1 < p ∧ p ∣ n := ⟨hp.one_lt, hd⟩
      rw [if_pos hcond]
      rcases hd with ⟨m, rfl⟩
      have hm_pos : 0 < m := by
        by_contra h0; simp [show m = 0 by omega] at hn
      have hdiv : p * m / p = m := Nat.mul_div_cancel_left m hp.pos
      have hfac : (p * m).factorization p = m.factorization p + 1 := by
        rw [Nat.factorization_mul hp.ne_zero hm_pos.ne', Finsupp.add_apply, hp.factorization_self, add_comm]
      rw [hdiv, maxPrimePowFuel_eq p hp f m hm_pos (by omega), hfac, pow_succ']
    · have hcond : ¬ (1 < p ∧ p ∣ n) := fun h => hd h.2
      rw [if_neg hcond, Nat.factorization_eq_zero_of_not_dvd hd, pow_zero]

private lemma factorization_le_seven {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hle : n ≤ 100) :
    n.factorization p ≤ 7 := by
  have hpow_le : p ^ n.factorization p ≤ n := Nat.le_of_dvd hn (Nat.ordProj_dvd n p)
  have h2pow : 2 ^ n.factorization p ≤ p ^ n.factorization p := Nat.pow_le_pow_left hp.two_le _
  by_contra hgt
  have h8 : 8 ≤ n.factorization p := by omega
  have h256 : 256 ≤ 2 ^ n.factorization p := by
    calc (256 : ℕ) = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ n.factorization p := Nat.pow_le_pow_right (by decide) h8
  omega

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def pickPrime (n : ℕ) : ℕ :=
  if n == 12 || n == 24 || n == 48 || n == 80 || n == 96 then 2
  else if n == 36 || n == 72 then 3
  else (smallPrimes.reverse.find? (fun p => n % p == 0)).getD 2

private def checkNoSylowK (n p q : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let ok := !(1 < k + 1 && (q % (k + 1) == 0) && ((k + 1) % p == 1 % p) && ((k + 1).factorial % n == 0))
    ok && checkNoSylowK n p q k

private lemma checkNoSylowK_true {n p q : ℕ} :
    ∀ (m : ℕ), checkNoSylowK n p q m = true →
      ∀ k : ℕ, k ≤ m → 1 < k → k ∣ q → k % p = 1 % p → ¬ (n ∣ k.factorial)
  | 0, _, k, hk, hk1, _, _, _ => by omega
  | m + 1, hchk, k, hk, hk1, hkdvd, hkmod, hkfact => by
    simp only [checkNoSylowK, Bool.and_eq_true] at hchk
    by_cases hkm : k = m + 1
    · subst hkm
      have hbad := hchk.1
      have h2 : (q % (m + 1) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hkdvd)
      have h3 : ((m + 1) % p == 1 % p) = true := beq_iff_eq.mpr hkmod
      have h4 : ((m + 1).factorial % n == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hkfact)
      simp [h2, h3, h4] at hbad
      omega
    · exact checkNoSylowK_true m hchk.2 k (by omega) hk1 hkdvd hkmod hkfact

private def isPrimePowLe100 (n : ℕ) : Bool :=
  smallPrimes.any (fun p => [0, 1, 2, 3, 4, 5, 6].any (fun a => n == p ^ a))

private def checkSimpleOrder (n : ℕ) : Bool :=
  let is2Odd := (n % 2 == 0) && !(n % 4 == 0)
  if n == 0 || n == 60 || n == 56 || isPrimePowLe100 n || is2Odd then true
  else
    let p := pickPrime n
    let q := n / maxPrimePowFuel 7 p n
    p.Prime && (n % p == 0) && checkNoSylowK n p q q

private lemma checkSimpleOrder_all : (List.range 101).all checkSimpleOrder = true := by
  decide

private lemma simple_card_eq_60_of_le_100 {G : Type*} [Group G] [Finite G]
    (hsimple : IsSimpleGroup G) (hnsolv : ¬ Group.IsSolvable G) (hle : Nat.card G ≤ 100) :
    Nat.card G = 60 := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hnot_pp : ∀ p : ℕ, p.Prime → ∀ a : ℕ, Nat.card G ≠ p ^ a := by
    intro p hp a hpa
    exact hnsolv (isSolvable_of_isPGroup hp (IsPGroup.of_card hpa))
  have hnot_2odd : ¬ (2 ∣ Nat.card G ∧ ¬ 4 ∣ Nat.card G) := by
    intro ⟨h2, h4⟩
    obtain ⟨N, hNnorm, hNidx⟩ := exists_index_two_of_two_mul_odd h2 h4
    rcases hsimple.eq_bot_or_eq_top_of_normal N hNnorm with rfl | rfl
    · rw [Subgroup.index_bot] at hNidx
      exact hnot_pp 2 Nat.prime_two 1 (by simpa using hNidx)
    · rw [Subgroup.index_top] at hNidx
      omega
  have hne56 : Nat.card G ≠ 56 := simple_card_ne_56 hsimple hnsolv
  by_contra hne60
  set n := Nat.card G
  have hchk : checkSimpleOrder n = true := by
    have hall := List.all_eq_true.mp checkSimpleOrder_all
    exact hall n (List.mem_range.mpr (by omega))
  have hnot_isPP : isPrimePowLe100 n = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    simp only [isPrimePowLe100, List.any_eq_true] at htrue
    rcases htrue with ⟨p, hp_mem, a, _, ha_eq⟩
    have hp_all : smallPrimes.all (fun q => q.Prime) = true := by decide
    have hp : p.Prime := of_decide_eq_true (List.all_eq_true.mp hp_all p hp_mem)
    exact hnot_pp p hp a (beq_iff_eq.mp ha_eq)
  have hnot_2odd_b : ((n % 2 == 0) && !(n % 4 == 0)) = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    rw [Bool.and_eq_true, Bool.not_eq_true'] at htrue
    apply hnot_2odd
    refine ⟨Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp htrue.1), fun h4 => ?_⟩
    have : n % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
    rw [this] at htrue
    simp at htrue
  simp only [checkSimpleOrder] at hchk
  have hcond_false : ((n == 0) || (n == 60) || (n == 56) || isPrimePowLe100 n ||
      ((n % 2 == 0) && !(n % 4 == 0))) = false := by
    rw [hnot_isPP, hnot_2odd_b]
    simp [Nat.ne_of_gt hpos, hne60, hne56]
  rw [hcond_false] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  set p := pickPrime n
  set q := n / maxPrimePowFuel 7 p n
  have hp : p.Prime := of_decide_eq_true hchk.1.1
  have hpG : p ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hchk.1.2)
  have hsylow := not_dvd_factorial_of_simple_sylow hsimple hnsolv p hp hpG
  set k := Nat.card (Sylow p G)
  rcases hsylow with ⟨hk1, hkdvd, hkmod, hkfact⟩
  have hmp : maxPrimePowFuel 7 p n = p ^ n.factorization p :=
    maxPrimePowFuel_eq p hp 7 n hpos (factorization_le_seven hp hpos hle)
  have hkdvd_q : k ∣ q := by change k ∣ n / maxPrimePowFuel 7 p n; rw [hmp]; exact hkdvd
  have hq_pos : 0 < q := by
    change 0 < n / maxPrimePowFuel 7 p n
    rw [hmp]
    exact Nat.div_pos (Nat.le_of_dvd hpos (Nat.ordProj_dvd n p)) (pow_pos hp.pos _)
  have hk_le_q : k ≤ q := Nat.le_of_dvd hq_pos hkdvd_q
  exact checkNoSylowK_true q hchk.2 k hk_le_q hk1 hkdvd_q hkmod hkfact

private lemma isSolvable_of_card_lt_60 :
    ∀ (m : ℕ) (G : Type) [Group G] [Finite G], Nat.card G ≤ m → m < 60 → Group.IsSolvable G := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ _ hle hm
    by_contra hnsolv
    by_cases hsimple : IsSimpleGroup G
    · have h60 := simple_card_eq_60_of_le_100 hsimple hnsolv (by omega)
      omega
    · have hnt : Nontrivial G := by
        by_contra hsub
        rw [not_nontrivial_iff_subsingleton] at hsub
        exact hnsolv inferInstance
      have hex : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
        by_contra hall
        push Not at hall
        exact hsimple ⟨fun N hN => by
          by_cases hb : N = ⊥
          · exact Or.inl hb
          · exact Or.inr (hall N hN hb)⟩
      obtain ⟨N, hN, hNbot, hNtop⟩ := hex
      have : N.Normal := hN
      have hNlt : Nat.card N < Nat.card G := by
        have hdvd := Subgroup.card_subgroup_dvd_card N
        have hleN := Nat.le_of_dvd Nat.card_pos hdvd
        have hneN : Nat.card N ≠ Nat.card G := fun heq =>
          hNtop (Subgroup.eq_top_of_card_eq N (by
            let _ : Fintype G := Fintype.ofFinite G
            let _ : Fintype N := Fintype.ofFinite N
            simpa [Nat.card_eq_fintype_card] using heq))
        omega
      have hQlt : Nat.card (G ⧸ N) < Nat.card G := by
        have hmul := Subgroup.card_mul_index N
        rw [Subgroup.index_eq_card] at hmul
        have hNgt : 1 < Nat.card N := by
          have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNbot
          exact Finite.one_lt_card
        have hQpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
        nlinarith
      have hNsolv : Group.IsSolvable N := ih (Nat.card N) (by omega) N le_rfl (by omega)
      have hQsolv : Group.IsSolvable (G ⧸ N) := ih (Nat.card (G ⧸ N)) (by omega) (G ⧸ N) le_rfl (by omega)
      exact hnsolv (isSolvable_of_normal_subgroup N hNsolv hQsolv)

private lemma isSimpleGroup_and_card_60_of_non_solvable_le_100
    (G : Type) [Group G] [Finite G] (hle : Nat.card G ≤ 100) (hnsolv : ¬ Group.IsSolvable G) :
    IsSimpleGroup G ∧ Nat.card G = 60 := by
  have hsimple : IsSimpleGroup G := by
    have hnt : Nontrivial G := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hnsolv inferInstance
    refine ⟨fun N hN => ?_⟩
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hNbot, hNtop⟩
    have : N.Normal := hN
    have hmul : Nat.card N * Nat.card (G ⧸ N) = Nat.card G := by
      rw [← Subgroup.index_eq_card]
      exact Subgroup.card_mul_index N
    have hNgt : 1 < Nat.card N := by
      have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNbot
      exact Finite.one_lt_card
    have hQgt : 1 < Nat.card (G ⧸ N) := by
      by_contra hle1
      have hQ1 : Nat.card (G ⧸ N) = 1 := by
        have : 0 < Nat.card (G ⧸ N) := Nat.card_pos
        omega
      have hNcard : Nat.card N = Nat.card G := by nlinarith
      exact hNtop (Subgroup.eq_top_of_card_eq N (by
        let _ : Fintype G := Fintype.ofFinite G
        let _ : Fintype N := Fintype.ofFinite N
        simpa [Nat.card_eq_fintype_card] using hNcard))
    have hNlt60 : Nat.card N < 60 := by nlinarith
    have hQlt60 : Nat.card (G ⧸ N) < 60 := by nlinarith
    have hNsolv : Group.IsSolvable N := isSolvable_of_card_lt_60 (Nat.card N) N le_rfl hNlt60
    have hQsolv : Group.IsSolvable (G ⧸ N) := isSolvable_of_card_lt_60 (Nat.card (G ⧸ N)) (G ⧸ N) le_rfl hQlt60
    exact hnsolv (isSolvable_of_normal_subgroup N hNsolv hQsolv)
  exact ⟨hsimple, simple_card_eq_60_of_le_100 hsimple hnsolv hle⟩

private lemma iso_A5_of_index_five {G : Type} [Group G] [Finite G]
    (hsimple : IsSimpleGroup G) (h60 : Nat.card G = 60)
    (H : Subgroup G) (hH : H.index = 5) : Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  classical
  have hcard_q : Nat.card (G ⧸ H) = 5 := by rwa [← Subgroup.index_eq_card]
  have heq_fin : Nonempty ((G ⧸ H) ≃ Fin 5) := by
    rw [← Nat.card_fin 5] at hcard_q
    exact Finite.card_eq.mp hcard_q
  obtain ⟨e⟩ := heq_fin
  let permCongrHom : Equiv.Perm (G ⧸ H) →* Equiv.Perm (Fin 5) :=
    { toFun := Equiv.permCongr e
      map_one' := by ext x; simp [Equiv.permCongr_apply]
      map_mul' := fun σ τ => Equiv.permCongr_mul e σ τ }
  let act : G →* Equiv.Perm (Fin 5) :=
    permCongrHom.comp (MulAction.toPermHom G (G ⧸ H))
  have hker_ne_top : act.ker ≠ ⊤ := by
    intro htop
    have hH_ne_top : H ≠ ⊤ := by
      intro ht; rw [ht, Subgroup.index_top] at hH; omega
    obtain ⟨g, hg⟩ : ∃ g : G, g ∉ H := by
      by_contra hall; push Not at hall
      exact hH_ne_top (eq_top_iff.mpr fun x _ => hall x)
    have hmem : g ∈ act.ker := by rw [htop]; trivial
    rw [MonoidHom.mem_ker] at hmem
    let q1 : G ⧸ H := QuotientGroup.mk (1 : G)
    have hfix : act g (e q1) = e q1 := by rw [hmem]; rfl
    have hfix' : g • q1 = q1 := by
      apply e.injective
      simpa [act, permCongrHom, Equiv.permCongr_apply] using hfix
    have hqeq : (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk (1 : G) := by
      simpa [q1] using hfix'
    rw [QuotientGroup.eq] at hqeq
    exact hg (by simpa using H.inv_mem hqeq)
  have hker_bot : act.ker = ⊥ :=
    (hsimple.eq_bot_or_eq_top_of_normal act.ker act.normal_ker).resolve_right hker_ne_top
  have hinj : Function.Injective act := (MonoidHom.ker_eq_bot_iff act).mp hker_bot
  let sgn : G →* ℤˣ := Equiv.Perm.sign.comp act
  have hsgn_ker : sgn.ker = ⊤ := by
    rcases hsimple.eq_bot_or_eq_top_of_normal sgn.ker sgn.normal_ker with hbot | htop
    · have hsgn_inj : Function.Injective sgn := (MonoidHom.ker_eq_bot_iff sgn).mp hbot
      have hle2 : Nat.card G ≤ Nat.card ℤˣ := Nat.card_le_card_of_injective sgn hsgn_inj
      have h2 : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
      omega
    · exact htop
  have hmemA : ∀ g : G, act g ∈ alternatingGroup (Fin 5) := fun g => by
    rw [Equiv.Perm.mem_alternatingGroup]
    have : g ∈ sgn.ker := by rw [hsgn_ker]; trivial
    exact MonoidHom.mem_ker.mp this
  let φ : G →* alternatingGroup (Fin 5) := act.codRestrict (alternatingGroup (Fin 5)) hmemA
  have hφ_inj : Function.Injective φ := fun a b h => hinj (congrArg Subtype.val h)
  have hcardA5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    have h2 := two_mul_nat_card_alternatingGroup (α := Fin 5)
    have h120 : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
    omega
  have hφ_bij : Function.Bijective φ := by
    let _ : Fintype G := Fintype.ofFinite G
    let _ : Fintype (alternatingGroup (Fin 5)) := Fintype.ofFinite _
    refine ⟨hφ_inj, (Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq (by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h60, hcardA5]))).mp hφ_inj⟩
  exact ⟨MulEquiv.ofBijective φ hφ_bij⟩

private theorem non_solvable_card_le_100_iso_A5
    (G : Type) [Group G] [Finite G] (hle : Nat.card G ≤ 100) (hnsolv : ¬ Group.IsSolvable G) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨hsimple, h60⟩ := isSimpleGroup_and_card_60_of_non_solvable_le_100 G hle hnsolv
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h2 := not_dvd_factorial_of_simple_sylow hsimple hnsolv 2 Nat.prime_two (by omega)
  rw [h60, factor_60_2] at h2
  have hk2 : Nat.card (Sylow 2 G) = 5 ∨ Nat.card (Sylow 2 G) = 15 := by
    rcases h2 with ⟨hgt, hdvd, _, hfact⟩
    have hle15 : Nat.card (Sylow 2 G) ≤ 15 := Nat.le_of_dvd (by decide) hdvd
    have hne3 : Nat.card (Sylow 2 G) ≠ 3 := by
      intro h3; rw [h3] at hfact; norm_num [Nat.factorial] at hfact
    have hcases : Nat.card (Sylow 2 G) = 3 ∨ Nat.card (Sylow 2 G) = 5 ∨ Nat.card (Sylow 2 G) = 15 := by
      have : ∀ k : Fin 16, 1 < k.1 → k.1 ∣ 15 → k.1 = 3 ∨ k.1 = 5 ∨ k.1 = 15 := by decide
      exact this ⟨Nat.card (Sylow 2 G), by omega⟩ hgt hdvd
    rcases hcases with h3 | h5 | h15
    · exact False.elim (hne3 h3)
    · exact Or.inl h5
    · exact Or.inr h15
  rcases hk2 with hk5 | hk15
  · obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 G))
    have hidx : (Subgroup.normalizer (P : Set G)).index = 5 := by
      rw [Subgroup.index_eq_card]
      exact (Sylow.card_eq_card_quotient_normalizer P).symm.trans hk5
    exact iso_A5_of_index_five hsimple h60 (Subgroup.normalizer (P : Set G)) hidx
  · have hcard_sylow2 : ∀ P : Sylow 2 G, Nat.card P.toSubgroup = 4 := fun P => by
      have := sylow_card_fact Nat.prime_two P
      rw [h60, factor_60_2] at this
      simpa using this
    by_cases hinter : ∃ P Q : Sylow 2 G, P ≠ Q ∧ P.toSubgroup ⊓ Q.toSubgroup ≠ ⊥
    · obtain ⟨P, Q, hPQ, hne_bot⟩ := hinter
      let H : Subgroup G := P.toSubgroup ⊓ Q.toSubgroup
      have hP_comm : IsMulCommutative P.toSubgroup :=
        IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [hcard_sylow2 P]; norm_num)
      have hQ_comm : IsMulCommutative Q.toSubgroup :=
        IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [hcard_sylow2 Q]; norm_num)
      have hP_le : P.toSubgroup ≤ Subgroup.normalizer (H : Set G) := by
        intro x hx
        rw [Subgroup.mem_normalizer_iff]
        intro y
        constructor
        · intro hy
          have hcomm : x * y = y * x := by
            have := congrArg Subtype.val (hP_comm.is_comm.comm ⟨x, hx⟩ ⟨y, hy.1⟩)
            simpa using this
          simpa [hcomm, mul_assoc] using hy
        · intro hy
          have hxinv : x⁻¹ ∈ P.toSubgroup := P.toSubgroup.inv_mem hx
          have hcomm : x⁻¹ * (x * y * x⁻¹) = (x * y * x⁻¹) * x⁻¹ := by
            have := congrArg Subtype.val (hP_comm.is_comm.comm ⟨x⁻¹, hxinv⟩ ⟨x * y * x⁻¹, hy.1⟩)
            simpa using this
          have : y = x * y * x⁻¹ := by
            calc y = x⁻¹ * (x * y * x⁻¹) * x := by group
              _ = (x * y * x⁻¹) * x⁻¹ * x := by rw [hcomm]
              _ = x * y * x⁻¹ := by group
          rwa [this]
      have hQ_le : Q.toSubgroup ≤ Subgroup.normalizer (H : Set G) := by
        intro x hx
        rw [Subgroup.mem_normalizer_iff]
        intro y
        constructor
        · intro hy
          have hcomm : x * y = y * x := by
            have := congrArg Subtype.val (hQ_comm.is_comm.comm ⟨x, hx⟩ ⟨y, hy.2⟩)
            simpa using this
          simpa [hcomm, mul_assoc] using hy
        · intro hy
          have hxinv : x⁻¹ ∈ Q.toSubgroup := Q.toSubgroup.inv_mem hx
          have hcomm : x⁻¹ * (x * y * x⁻¹) = (x * y * x⁻¹) * x⁻¹ := by
            have := congrArg Subtype.val (hQ_comm.is_comm.comm ⟨x⁻¹, hxinv⟩ ⟨x * y * x⁻¹, hy.2⟩)
            simpa using this
          have : y = x * y * x⁻¹ := by
            calc y = x⁻¹ * (x * y * x⁻¹) * x := by group
              _ = (x * y * x⁻¹) * x⁻¹ * x := by rw [hcomm]
              _ = x * y * x⁻¹ := by group
          rwa [this]
      let N := Subgroup.normalizer (H : Set G)
      have hN_ne_top : N ≠ ⊤ := by
        intro htop
        have hHnorm : H.Normal := Subgroup.normalizer_eq_top_iff.mp htop
        rcases hsimple.eq_bot_or_eq_top_of_normal H hHnorm with hbot | hHtop
        · exact hne_bot hbot
        · have h4_60 : Nat.card H = 60 := by rw [hHtop]; simpa using h60
          have hle4 : Nat.card H ≤ 4 := Nat.le_of_dvd (by decide) (by
            have hsub := Subgroup.card_dvd_of_le (inf_le_left : H ≤ P.toSubgroup)
            rwa [hcard_sylow2 P] at hsub)
          omega
      have h4_dvd_N : 4 ∣ Nat.card N := by
        have hsub := Subgroup.card_dvd_of_le hP_le
        rwa [hcard_sylow2 P] at hsub
      have hN_dvd_60 : Nat.card N ∣ 60 := by
        rw [← h60]; exact Subgroup.card_subgroup_dvd_card N
      have hN_gt_4 : 4 < Nat.card N := by
        have hneP : P.toSubgroup ≠ N := by
          intro heq
          have hQleP : Q.toSubgroup ≤ P.toSubgroup := heq ▸ hQ_le
          have heqPQ : Q.toSubgroup = P.toSubgroup :=
            Subgroup.eq_of_le_of_card_ge hQleP (by rw [hcard_sylow2 Q, hcard_sylow2 P])
          exact hPQ (Sylow.ext heqPQ.symm)
        have hleN : 4 ≤ Nat.card N := Nat.le_of_dvd Nat.card_pos h4_dvd_N
        have hneN : 4 ≠ Nat.card N := fun heq =>
          hneP (Subgroup.eq_of_le_of_card_ge hP_le (by rw [hcard_sylow2 P, heq]))
        omega
      have hN_lt_60 : Nat.card N < 60 := by
        have hle60 := Nat.le_of_dvd (by decide) hN_dvd_60
        have hne60 : Nat.card N ≠ 60 := fun heq =>
          hN_ne_top (Subgroup.eq_top_of_card_eq N (heq.trans h60.symm))
        omega
      have hN_cases : Nat.card N = 12 ∨ Nat.card N = 20 := by
        have : ∀ k : Fin 60, 4 < k.1 → 4 ∣ k.1 → k.1 ∣ 60 → k.1 = 12 ∨ k.1 = 20 := by decide
        exact this ⟨Nat.card N, hN_lt_60⟩ hN_gt_4 h4_dvd_N hN_dvd_60
      rcases hN_cases with hN12 | hN20
      · have hidx : N.index = 5 := by
          have hmul := Subgroup.card_mul_index N
          rw [hN12, h60] at hmul
          omega
        exact iso_A5_of_index_five hsimple h60 N hidx
      · have hidx : N.index = 3 := by
          have hmul := Subgroup.card_mul_index N
          rw [hN20, h60] at hmul
          omega
        have hcard_q : Nat.card (G ⧸ N) = 3 := by rwa [← Subgroup.index_eq_card]
        let act : G →* Equiv.Perm (G ⧸ N) := MulAction.toPermHom G (G ⧸ N)
        have hker_ne_top : act.ker ≠ ⊤ := by
          intro htop
          obtain ⟨g, hg⟩ : ∃ g : G, g ∉ N := by
            by_contra hall; push Not at hall
            exact hN_ne_top (eq_top_iff.mpr fun x _ => hall x)
          have hmem : g ∈ act.ker := by rw [htop]; trivial
          let q1 : G ⧸ N := QuotientGroup.mk (1 : G)
          have hfix : g • q1 = q1 := by
            change act g q1 = q1
            rw [MonoidHom.mem_ker.mp hmem]; rfl
          have hqeq : (QuotientGroup.mk g : G ⧸ N) = QuotientGroup.mk (1 : G) := by
            simpa [q1] using hfix
          rw [QuotientGroup.eq] at hqeq
          exact hg (by simpa using N.inv_mem hqeq)
        have hker_bot : act.ker = ⊥ :=
          (hsimple.eq_bot_or_eq_top_of_normal act.ker act.normal_ker).resolve_right hker_ne_top
        have hinj : Function.Injective act := (MonoidHom.ker_eq_bot_iff act).mp hker_bot
        have hle6 : Nat.card G ≤ Nat.card (Equiv.Perm (G ⧸ N)) :=
          Nat.card_le_card_of_injective act hinj
        have hperm6 : Nat.card (Equiv.Perm (G ⧸ N)) = 6 := by
          let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
          rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, hcard_q]
          decide
        omega
    · push Not at hinter
      have h5 := not_dvd_factorial_of_simple_sylow hsimple hnsolv 5 (by decide) (by omega)
      rw [h60, factor_60_5] at h5
      have hk5 : Nat.card (Sylow 5 G) = 6 := by
        rcases h5 with ⟨hgt, hdvd, hmod, _⟩
        have hdvd12 : Nat.card (Sylow 5 G) ∣ 12 := by simpa using hdvd
        have hle12 : Nat.card (Sylow 5 G) ≤ 12 := Nat.le_of_dvd (by decide) hdvd12
        change Nat.card (Sylow 5 G) % 5 = 1 % 5 at hmod
        have h11 : Nat.card (Sylow 5 G) ≠ 11 := by
          intro h11; rw [h11] at hdvd12; norm_num at hdvd12
        omega
      have hcard_sylow5 : ∀ P : Sylow 5 G, Nat.card P.toSubgroup = 5 := fun P => by
        have := sylow_card_fact (by decide : Nat.Prime 5) P
        rw [h60, factor_60_5] at this
        simpa using this
      let S2 : Finset G := Finset.univ.filter (fun x : G => x ≠ 1 ∧ orderOf x ∣ 4)
      let S5 : Finset G := Finset.univ.filter (fun x : G => orderOf x = 5)
      have hS2_ge : 45 ≤ S2.card := by
        let _ : Fintype (Sylow 2 G) := Fintype.ofFinite (Sylow 2 G)
        let f : (Σ P : Sylow 2 G, {x : P.toSubgroup // x ≠ 1}) → S2 := fun p =>
          ⟨p.2.1.1, by
            simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => p.2.2 (Subtype.ext h), orderOf_dvd_of_mem_subgroup (hcard_sylow2 p.1) p.2.1.2⟩⟩
        have hf_inj : Function.Injective f := by
          intro ⟨P, ⟨x, hx⟩⟩ ⟨Q, ⟨y, hy⟩⟩ hxy
          have hval : (x : G) = (y : G) := congrArg Subtype.val hxy
          have hx1 : (x : G) ≠ 1 := fun h => hx (Subtype.ext h)
          have hPQ : P = Q := by
            by_contra hne
            have hbot := hinter P Q hne
            have hmem : (x : G) ∈ P.toSubgroup ⊓ Q.toSubgroup := ⟨x.2, hval ▸ y.2⟩
            rw [hbot] at hmem
            exact hx1 hmem
          subst hPQ
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext hval)))
        have hcard_dom : Fintype.card (Σ P : Sylow 2 G, {x : P.toSubgroup // x ≠ 1}) = 45 := by
          rw [Fintype.card_sigma]
          have hterm : ∀ P : Sylow 2 G, Fintype.card {x : P.toSubgroup // x ≠ 1} = 3 := fun P =>
            card_subtype_ne_one (by rw [← Nat.card_eq_fintype_card]; exact hcard_sylow2 P)
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
          have : Fintype.card (Sylow 2 G) = 15 := by rw [← Nat.card_eq_fintype_card]; exact hk15
          omega
        have hle := Fintype.card_le_of_injective f hf_inj
        rw [hcard_dom, Fintype.card_coe] at hle
        exact hle
      have hS5_ge : 24 ≤ S5.card := by
        let _ : Fintype (Sylow 5 G) := Fintype.ofFinite (Sylow 5 G)
        have hinter5 : ∀ P Q : Sylow 5 G, P ≠ Q → ∀ x : G, x ∈ P → x ∈ Q → x = 1 := by
          intro P Q hPQ x hxP hxQ
          by_contra hx1
          have hdvdP : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) ∣ 5 := by
            have hsub := Subgroup.card_dvd_of_le (inf_le_left : P.toSubgroup ⊓ Q.toSubgroup ≤ P.toSubgroup)
            rwa [hcard_sylow5 P] at hsub
          have hgt1 : 1 < Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) := by
            have : Nontrivial (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) :=
              ⟨⟨⟨x, hxP, hxQ⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩⟩
            exact Finite.one_lt_card
          have heq5 : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = 5 := by
            rcases (Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 5) _ hdvdP) with h1 | h5'
            · omega
            · exact h5'
          have hinfP := Subgroup.eq_of_le_of_card_ge (H := P.toSubgroup ⊓ Q.toSubgroup) inf_le_left (by rw [heq5, hcard_sylow5 P])
          have hinfQ := Subgroup.eq_of_le_of_card_ge (H := P.toSubgroup ⊓ Q.toSubgroup) inf_le_right (by rw [heq5, hcard_sylow5 Q])
          exact hPQ (Sylow.ext (hinfP.symm.trans hinfQ))
        let f : (Σ P : Sylow 5 G, {x : P.toSubgroup // x ≠ 1}) → S5 := fun p =>
          ⟨p.2.1.1, by
            simp only [S5, Finset.mem_filter, Finset.mem_univ, true_and]
            have hx1 : (p.2.1 : G) ≠ 1 := fun h => p.2.2 (Subtype.ext h)
            have hdvd : orderOf (p.2.1 : G) ∣ 5 := orderOf_dvd_of_mem_subgroup (hcard_sylow5 p.1) p.2.1.2
            rcases (Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 5) _ hdvd) with h1 | h5'
            · exact False.elim (hx1 (orderOf_eq_one_iff.mp h1))
            · exact h5'⟩
        have hf_inj : Function.Injective f := by
          intro ⟨P, ⟨x, hx⟩⟩ ⟨Q, ⟨y, hy⟩⟩ hxy
          have hval : (x : G) = (y : G) := congrArg Subtype.val hxy
          have hx1 : (x : G) ≠ 1 := fun h => hx (Subtype.ext h)
          have hPQ : P = Q := by
            by_contra hne
            exact hx1 (hinter5 P Q hne x x.2 (hval ▸ y.2))
          subst hPQ
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext hval)))
        have hcard_dom : Fintype.card (Σ P : Sylow 5 G, {x : P.toSubgroup // x ≠ 1}) = 24 := by
          rw [Fintype.card_sigma]
          have hterm : ∀ P : Sylow 5 G, Fintype.card {x : P.toSubgroup // x ≠ 1} = 4 := fun P =>
            card_subtype_ne_one (by rw [← Nat.card_eq_fintype_card]; exact hcard_sylow5 P)
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
          have : Fintype.card (Sylow 5 G) = 6 := by rw [← Nat.card_eq_fintype_card]; exact hk5
          omega
        have hle := Fintype.card_le_of_injective f hf_inj
        rw [hcard_dom, Fintype.card_coe] at hle
        exact hle
      have hdisj : Disjoint S2 S5 := by
        rw [Finset.disjoint_left]
        intro x hx2 hx5
        simp only [S2, S5, Finset.mem_filter, Finset.mem_univ, true_and] at hx2 hx5
        rw [hx5] at hx2
        norm_num at hx2
      have htot : S2.card + S5.card ≤ Fintype.card G := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_univ _
      have hG60 : Fintype.card G = 60 := by rw [← Nat.card_eq_fintype_card]; exact h60
      omega

-- ===== DadePart2 =====


open OMA.S_wp_dade_s_conjecture
open scoped BigOperators MonoidAlgebra

private lemma rep_comp_isIrreducible {G K : Type*} [Group G] [Group K] {d : ℕ}
    (e : G ≃* K) (ρ : Representation ℂ G (Fin d → ℂ)) (hρ : ρ.IsIrreducible) :
    Representation.IsIrreducible (ρ.comp e.symm.toMonoidHom) := by
  let σ : Representation ℂ K (Fin d → ℂ) := ρ.comp e.symm.toMonoidHom
  let f : Subrepresentation σ ≃o Subrepresentation ρ :=
    { toFun := fun W =>
        { toSubmodule := W.toSubmodule
          apply_mem_toSubmodule := fun g _ hv => by
            have h := W.apply_mem_toSubmodule (e g) hv
            simpa [σ] using h }
      invFun := fun W =>
        { toSubmodule := W.toSubmodule
          apply_mem_toSubmodule := fun k _ hv => W.apply_mem_toSubmodule (e.symm k) hv }
      left_inv := fun W => by cases W; rfl
      right_inv := fun W => by cases W; rfl
      map_rel_iff' := fun {W₁ W₂} => Iff.rfl }
  exact (OrderIso.isSimpleOrder_iff f).mpr hρ

private def mapIrrep {G K : Type*} [Group G] [Group K] (e : G ≃* K)
    (χ : IrreducibleCharacter G) : IrreducibleCharacter K where
  degree := χ.degree
  positive := χ.positive
  values := fun k => χ.values (e.symm k)
  realized := by
    rcases χ.realized with ⟨ρ, hρ, hval⟩
    refine ⟨ρ.comp e.symm.toMonoidHom, rep_comp_isIrreducible e ρ hρ, ?_⟩
    ext k
    simp [hval, Representation.character]

private def mapIrrepEquiv {G K : Type*} [Group G] [Group K] (e : G ≃* K) :
    IrreducibleCharacter G ≃ IrreducibleCharacter K where
  toFun := mapIrrep e
  invFun := mapIrrep e.symm
  left_inv := fun χ => by
    cases χ
    simp [mapIrrep]
  right_inv := fun χ => by
    cases χ
    simp [mapIrrep]

private lemma isConj_map_iff {G K : Type*} [Group G] [Group K] (e : G ≃* K) (a b : G) :
    IsConj (e a) (e b) ↔ IsConj a b := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨Units.map e.symm.toMonoidHom u, ?_⟩
    have h1 := congrArg e.symm hu
    simpa [SemiconjBy] using h1
  · rintro ⟨u, hu⟩
    refine ⟨Units.map e.toMonoidHom u, ?_⟩
    have h1 := congrArg e hu
    simpa [SemiconjBy] using h1

private lemma centralValue_mapIrrep {G K : Type*} [Group G] [Group K]
    (e : G ≃* K) (χ : IrreducibleCharacter G) (g : G) :
    centralValue (mapIrrep e χ) (e g) = centralValue χ g := by
  unfold centralValue mapIrrep
  dsimp only
  rw [e.symm_apply_apply]
  have hcard : Nat.card {h : K // IsConj (e g) h} = Nat.card {h : G // IsConj g h} := by
    apply Nat.card_congr
    exact
      { toFun := fun ⟨h, hh⟩ => ⟨e.symm h, (isConj_map_iff e g (e.symm h)).mp (by simpa using hh)⟩
        invFun := fun ⟨h, hh⟩ => ⟨e h, (isConj_map_iff e g h).mpr hh⟩
        left_inv := fun ⟨h, _⟩ => Subtype.ext (e.apply_symm_apply h)
        right_inv := fun ⟨h, _⟩ => Subtype.ext (e.symm_apply_apply h) }
  rw [hcard]

private lemma sameBlock_mapIrrep_iff {G K : Type*} [Group G] [Group K]
    (P : Ideal AlgebraicIntegers) (e : G ≃* K) (θ χ : IrreducibleCharacter G) :
    SameBlock P (mapIrrep e θ) (mapIrrep e χ) ↔ SameBlock P θ χ := by
  constructor
  · intro h g
    have hg := h (e g)
    rwa [centralValue_mapIrrep, centralValue_mapIrrep] at hg
  · intro h k
    have hk := h (e.symm k)
    have h1 : e (e.symm k) = k := e.apply_symm_apply k
    rw [← h1, centralValue_mapIrrep, centralValue_mapIrrep]
    exact hk

private lemma subgroupMap_normalizer {G K : Type*} [Group G] [Group K]
    (e : G ≃* K) (H : Subgroup G) :
    Subgroup.map e.toMonoidHom (Subgroup.normalizer (H : Set G)) =
      Subgroup.normalizer ((Subgroup.map e.toMonoidHom H : Subgroup K) : Set K) := by
  ext k
  simp only [Subgroup.mem_map, Subgroup.mem_normalizer_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩ y
    constructor
    · rintro ⟨h, hh, rfl⟩
      refine ⟨g * h * g⁻¹, (hg h).mp hh, ?_⟩
      simp
    · rintro ⟨h, hh, heq⟩
      have h1 : e.symm y = g⁻¹ * h * g := by
        have hsym := congrArg e.symm heq
        simp only [map_mul, map_inv, MulEquiv.coe_toMonoidHom, e.symm_apply_apply] at hsym
        calc e.symm y = g⁻¹ * (g * e.symm y * g⁻¹) * g := by group
          _ = g⁻¹ * h * g := by rw [← hsym]
      have hmem : e.symm y ∈ H := by
        have h2 := (hg (g⁻¹ * h * g)).mpr (by simpa [mul_assoc] using hh)
        rwa [← h1] at h2
      exact ⟨e.symm y, hmem, e.apply_symm_apply y⟩
  · intro hk
    refine ⟨e.symm k, ?_, e.apply_symm_apply k⟩
    intro h
    have hke := hk (e h)
    constructor
    · intro hh
      have h1 : e (e.symm k * h * (e.symm k)⁻¹) ∈ Subgroup.map e.toMonoidHom H := by
        have hmem : e h ∈ Subgroup.map e.toMonoidHom H := ⟨h, hh, rfl⟩
        have hres := hke.mp hmem
        simpa [map_mul, map_inv, e.apply_symm_apply] using hres
      rcases h1 with ⟨x, hx, hxeq⟩
      have : x = e.symm k * h * (e.symm k)⁻¹ := e.injective hxeq
      rwa [← this]
    · intro hh
      have hmem : k * e h * k⁻¹ ∈ Subgroup.map e.toMonoidHom H :=
        ⟨e.symm k * h * (e.symm k)⁻¹, hh, by simp⟩
      rcases hke.mpr hmem with ⟨x, hx, hxeq⟩
      have : x = h := e.injective hxeq
      rwa [← this]

private lemma restrictedCentralValue_mapIrrep {G K : Type*} [Group G] [Group K]
    [Finite G] [Finite K] (e : G ≃* K) (H : Subgroup G)
    (φ : IrreducibleCharacter H) (g : G) :
    restrictedCentralValue (Subgroup.map e.toMonoidHom H)
      (mapIrrep (e.subgroupMap H) φ) (e g) = restrictedCentralValue H φ g := by
  classical
  unfold restrictedCentralValue
  dsimp only [mapIrrep]
  congr 1
  let eH : H ≃* Subgroup.map e.toMonoidHom H := e.subgroupMap H
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (Subgroup.map e.toMonoidHom H) := Fintype.ofFinite _
  refine Fintype.sum_equiv eH.symm _ _ ?_
  intro y
  have hy_coe : (y : K) = e (eH.symm y : G) := by
    have : eH (eH.symm y) = y := eH.apply_symm_apply y
    exact (congrArg Subtype.val this).symm
  rw [hy_coe, isConj_map_iff]
  rfl

private lemma inducesToBlock_mapIrrep_iff {G K : Type*} [Group G] [Group K]
    [Finite G] [Finite K] (P : Ideal AlgebraicIntegers) (e : G ≃* K) (H : Subgroup G)
    (φ : IrreducibleCharacter H) (χ : IrreducibleCharacter G) :
    InducesToBlock P (Subgroup.map e.toMonoidHom H) (mapIrrep (e.subgroupMap H) φ) (mapIrrep e χ) ↔
      InducesToBlock P H φ χ := by
  constructor
  · intro h g
    have hg := h (e g)
    rwa [restrictedCentralValue_mapIrrep, centralValue_mapIrrep] at hg
  · intro h k
    have hk := h (e.symm k)
    have h1 : e (e.symm k) = k := e.apply_symm_apply k
    rw [← h1, restrictedCentralValue_mapIrrep, centralValue_mapIrrep]
    exact hk

private lemma dade_transfer_mulEquiv {G K : Type*} [Group G] [Group K] [Finite G] [Finite K]
    (e : G ≃* K) {p : ℕ} (S : Sylow p G) (P : Ideal AlgebraicIntegers)
    (χ : IrreducibleCharacter G)
    (hK : ∀ (S' : Sylow p K) (χ' : IrreducibleCharacter K), χ'.degree = χ.degree →
      Nat.card {θ : IrreducibleCharacter K // SameBlock P θ χ'} =
        Nat.card {φ : IrreducibleCharacter (Subgroup.normalizer (S'.toSubgroup : Set K)) //
          InducesToBlock P (Subgroup.normalizer (S'.toSubgroup : Set K)) φ χ'}) :
    Nat.card {θ : IrreducibleCharacter G // SameBlock P θ χ} =
      Nat.card {φ : IrreducibleCharacter (Subgroup.normalizer (S.toSubgroup : Set G)) //
        InducesToBlock P (Subgroup.normalizer (S.toSubgroup : Set G)) φ χ} := by
  let S' : Sylow p K :=
    { toSubgroup := Subgroup.map e.toMonoidHom S.toSubgroup
      isPGroup' := S.isPGroup'.map e.toMonoidHom
      is_maximal' := fun {H} hH hle => by
        have hpre : S.toSubgroup ≤ Subgroup.comap e.toMonoidHom H := by
          intro x hx; exact hle ⟨x, hx, rfl⟩
        have hpreP : IsPGroup p (Subgroup.comap e.toMonoidHom H) := by
          have : Subgroup.comap e.toMonoidHom H = Subgroup.map e.symm.toMonoidHom H := by
            ext x
            simp only [Subgroup.mem_comap, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
            constructor
            · intro hx; exact ⟨e x, hx, e.symm_apply_apply x⟩
            · rintro ⟨y, hy, rfl⟩; simpa using hy
          rw [this]
          exact hH.map e.symm.toMonoidHom
        have hmax : Subgroup.comap e.toMonoidHom H = S.toSubgroup := S.is_maximal' hpreP hpre
        ext y
        constructor
        · intro hy
          have hmem : e.symm y ∈ Subgroup.comap e.toMonoidHom H := by simpa using hy
          rw [hmax] at hmem
          exact ⟨e.symm y, hmem, e.apply_symm_apply y⟩
        · intro hy; exact hle hy }
  let χ' : IrreducibleCharacter K := mapIrrep e χ
  have hmain := hK S' χ' rfl
  have hlhs : Nat.card {θ : IrreducibleCharacter G // SameBlock P θ χ} =
      Nat.card {θ : IrreducibleCharacter K // SameBlock P θ χ'} := by
    apply Nat.card_congr
    exact
      { toFun := fun ⟨θ, hθ⟩ => ⟨mapIrrep e θ, (sameBlock_mapIrrep_iff P e θ χ).mpr hθ⟩
        invFun := fun ⟨θ, hθ⟩ => ⟨mapIrrep e.symm θ, (sameBlock_mapIrrep_iff P e (mapIrrep e.symm θ) χ).mp (by
          have hround : mapIrrep e (mapIrrep e.symm θ) = θ := (mapIrrepEquiv e).apply_symm_apply θ
          rwa [hround])⟩
        left_inv := fun ⟨θ, _⟩ => Subtype.ext ((mapIrrepEquiv e).symm_apply_apply θ)
        right_inv := fun ⟨θ, _⟩ => Subtype.ext ((mapIrrepEquiv e).apply_symm_apply θ) }
  have hnorm_eq : Subgroup.map e.toMonoidHom (Subgroup.normalizer (S.toSubgroup : Set G)) =
      Subgroup.normalizer (S'.toSubgroup : Set K) := subgroupMap_normalizer e S.toSubgroup
  have hrhs : Nat.card {φ : IrreducibleCharacter (Subgroup.normalizer (S.toSubgroup : Set G)) //
      InducesToBlock P (Subgroup.normalizer (S.toSubgroup : Set G)) φ χ} =
      Nat.card {φ : IrreducibleCharacter (Subgroup.normalizer (S'.toSubgroup : Set K)) //
        InducesToBlock P (Subgroup.normalizer (S'.toSubgroup : Set K)) φ χ'} := by
    let N := Subgroup.normalizer (S.toSubgroup : Set G)
    let N' := Subgroup.normalizer (S'.toSubgroup : Set K)
    have hstep1 : Nat.card {φ : IrreducibleCharacter N // InducesToBlock P N φ χ} =
        Nat.card {φ : IrreducibleCharacter (Subgroup.map e.toMonoidHom N) //
          InducesToBlock P (Subgroup.map e.toMonoidHom N) φ χ'} := by
      let eN : N ≃* Subgroup.map e.toMonoidHom N := e.subgroupMap N
      apply Nat.card_congr
      exact
        { toFun := fun ⟨φ, hφ⟩ => ⟨mapIrrep eN φ,
            (inducesToBlock_mapIrrep_iff P e N φ χ).mpr hφ⟩
          invFun := fun ⟨φ, hφ⟩ => ⟨mapIrrep eN.symm φ,
            (inducesToBlock_mapIrrep_iff P e N (mapIrrep eN.symm φ) χ).mp (by
              have hround : mapIrrep eN (mapIrrep eN.symm φ) = φ :=
                (mapIrrepEquiv eN).apply_symm_apply φ
              change InducesToBlock P (Subgroup.map e.toMonoidHom N) (mapIrrep eN (mapIrrep eN.symm φ)) χ'
              rwa [hround])⟩
          left_inv := fun ⟨φ, _⟩ => Subtype.ext ((mapIrrepEquiv eN).symm_apply_apply φ)
          right_inv := fun ⟨φ, _⟩ => Subtype.ext ((mapIrrepEquiv eN).apply_symm_apply φ) }
    rw [hstep1]
    exact congrArg (fun M : Subgroup K => Nat.card {φ : IrreducibleCharacter M // InducesToBlock P M φ χ'}) hnorm_eq
  rw [hlhs, hrhs]
  exact hmain

private lemma dade_sylow_conj_invariant {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (S₀ S : Sylow p G) (P : Ideal AlgebraicIntegers) (χ : IrreducibleCharacter G) :
    Nat.card {φ : IrreducibleCharacter (Subgroup.normalizer (S.toSubgroup : Set G)) //
      InducesToBlock P (Subgroup.normalizer (S.toSubgroup : Set G)) φ χ} =
    Nat.card {φ : IrreducibleCharacter (Subgroup.normalizer (S₀.toSubgroup : Set G)) //
      InducesToBlock P (Subgroup.normalizer (S₀.toSubgroup : Set G)) φ χ} := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S S₀
  let e : G ≃* G := MulAut.conj g
  have hSmap : Subgroup.map e.toMonoidHom S.toSubgroup = S₀.toSubgroup := by
    rw [← hg]
    ext x
    simp only [Subgroup.mem_map, e]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
  have hχ_eq : mapIrrep e χ = χ := by
    rcases χ with ⟨deg, hpos, vals, ⟨ρ, hρ, hval⟩⟩
    simp only [mapIrrep]
    congr 1
    ext k
    rw [hval]
    have : e.symm k = g⁻¹ * k * (g⁻¹)⁻¹ := by simp [e, MulAut.conj_symm_apply]
    rw [this, Representation.char_conj]
  have hnorm_eq : Subgroup.map e.toMonoidHom (Subgroup.normalizer (S.toSubgroup : Set G)) =
      Subgroup.normalizer (S₀.toSubgroup : Set G) := by
    rw [subgroupMap_normalizer e S.toSubgroup, hSmap]
  let N := Subgroup.normalizer (S.toSubgroup : Set G)
  have hstep1 : Nat.card {φ : IrreducibleCharacter N // InducesToBlock P N φ χ} =
      Nat.card {φ : IrreducibleCharacter (Subgroup.map e.toMonoidHom N) //
        InducesToBlock P (Subgroup.map e.toMonoidHom N) φ (mapIrrep e χ)} := by
    let eN : N ≃* Subgroup.map e.toMonoidHom N := e.subgroupMap N
    apply Nat.card_congr
    exact
      { toFun := fun ⟨φ, hφ⟩ => ⟨mapIrrep eN φ,
          (inducesToBlock_mapIrrep_iff P e N φ χ).mpr hφ⟩
        invFun := fun ⟨φ, hφ⟩ => ⟨mapIrrep eN.symm φ,
          (inducesToBlock_mapIrrep_iff P e N (mapIrrep eN.symm φ) χ).mp (by
            have hround : mapIrrep eN (mapIrrep eN.symm φ) = φ :=
              (mapIrrepEquiv eN).apply_symm_apply φ
            change InducesToBlock P (Subgroup.map e.toMonoidHom N) (mapIrrep eN (mapIrrep eN.symm φ)) (mapIrrep e χ)
            rwa [hround])⟩
        left_inv := fun ⟨φ, _⟩ => Subtype.ext ((mapIrrepEquiv eN).symm_apply_apply φ)
        right_inv := fun ⟨φ, _⟩ => Subtype.ext ((mapIrrepEquiv eN).apply_symm_apply φ) }
  rw [hstep1, hχ_eq]
  exact congrArg (fun M : Subgroup G => Nat.card {φ : IrreducibleCharacter M // InducesToBlock P M φ χ}) hnorm_eq

-- Generic character-theory engine

private lemma irrep_values_one {G : Type*} [Group G] (χ : IrreducibleCharacter G) :
    χ.values 1 = (χ.degree : ℂ) := by
  rcases χ.realized with ⟨ρ, _, hval⟩
  rw [hval, Representation.char_one, Module.finrank_fin_fun]

private lemma irrep_values_conj {G : Type*} [Group G] (χ : IrreducibleCharacter G)
    {g h : G} (hconj : IsConj g h) : χ.values g = χ.values h := by
  rcases χ.realized with ⟨ρ, _, hval⟩
  rcases hconj with ⟨u, hu⟩
  rw [hval]
  have heq : h = (u : G) * g * (u : G)⁻¹ := by
    have : (u : G) * g = h * (u : G) := hu
    calc h = h * (u : G) * (u : G)⁻¹ := by group
      _ = (u : G) * g * (u : G)⁻¹ := by rw [← this]
  rw [heq, Representation.char_conj]

private lemma irrep_ext {G : Type*} [Group G] {χ ψ : IrreducibleCharacter G}
    (h : χ.values = ψ.values) : χ = ψ := by
  have hdeg : χ.degree = ψ.degree := by
    have h1 : (χ.degree : ℂ) = (ψ.degree : ℂ) := by
      rw [← irrep_values_one χ, ← irrep_values_one ψ, h]
    exact Nat.cast_injective h1
  cases χ
  cases ψ
  simp only at h hdeg
  subst hdeg
  subst h
  rfl

private lemma isIrreducible_of_char_norm_one {G : Type*} [Group G] [Fintype G] {d : ℕ} (hd : 0 < d)
    (ρ : Representation ℂ G (Fin d → ℂ))
    (hnorm : ∑ g : G, ρ.character g * ρ.character g⁻¹ = (Nat.card G : ℂ)) :
    ρ.IsIrreducible := by
  have hcard_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have : NeZero (Nat.card G : ℂ) := ⟨hcard_ne⟩
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hcard_ne
  have hfr_int : Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) = 1 := by
    have heq := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
    rw [hnorm, inv_mul_cancel₀ hcard_ne] at heq
    exact Nat.cast_injective (R := ℂ) (by simpa using heq.symm)
  have hfr_end : Module.finrank ℂ (Module.End ℂ[G] ρ.asModule) = 1 := by
    have eqv : Representation.IntertwiningMap ρ ρ ≃ₗ[ℂ] Module.End ℂ[G] ρ.asModule :=
      Representation.IntertwiningMap.equivLinearMapAsModule ρ ρ
    rw [← eqv.finrank_eq, hfr_int]
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  rw [isSimpleModule_iff]
  have hnt : Nontrivial (Submodule ℂ[G] ρ.asModule) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro hbt
    have h0 : (Pi.single ⟨0, hd⟩ (1 : ℂ) : Fin d → ℂ) ≠ 0 := by
      intro h; have := congrFun h ⟨0, hd⟩; simp at this
    have hmem : (ρ.asModuleEquiv.symm (Pi.single ⟨0, hd⟩ (1 : ℂ))) ∈ (⊤ : Submodule ℂ[G] ρ.asModule) := trivial
    rw [← hbt] at hmem
    have : ρ.asModuleEquiv (ρ.asModuleEquiv.symm (Pi.single ⟨0, hd⟩ (1 : ℂ))) = 0 := by
      simpa using congrArg ρ.asModuleEquiv hmem
    simp at this
  refine ⟨fun p => ?_⟩
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hp_bot, hp_top⟩
  obtain ⟨g, hg⟩ := MonoidAlgebra.exists_leftInverse_of_injective (k := ℂ) (G := G)
    (V := p) (W := ρ.asModule) p.subtype (Submodule.ker_subtype p)
  let e₁ : Module.End ℂ[G] ρ.asModule := p.subtype.comp g
  let e₂ : Module.End ℂ[G] ρ.asModule := LinearMap.id - e₁
  have he₁_mem : ∀ v ∈ p, e₁ v = v := fun v hv => by
    have hgv : g (p.subtype ⟨v, hv⟩) = ⟨v, hv⟩ := LinearMap.congr_fun hg ⟨v, hv⟩
    change p.subtype (g v) = v
    simpa using congrArg Subtype.val hgv
  have he₁_range : ∀ v, e₁ v ∈ p := fun v => (g v).2
  have he₁_idem : ∀ v, e₁ (e₁ v) = e₁ v := fun v => he₁_mem _ (he₁_range v)
  obtain ⟨v, hv_mem, hv_ne⟩ : ∃ v ∈ p, v ≠ 0 := by
    by_contra hall; push Not at hall
    exact hp_bot (eq_bot_iff.mpr fun x hx => hall x hx)
  obtain ⟨w, hw_nmem⟩ : ∃ w : ρ.asModule, w ∉ p := by
    by_contra hall; push Not at hall
    exact hp_top (eq_top_iff.mpr fun x _ => hall x)
  have he₂w_ne : e₂ w ≠ 0 := by
    intro h0
    have hweq : w = e₁ w := sub_eq_zero.mp h0
    exact hw_nmem (hweq ▸ he₁_range w)
  have he₁_e₂w : e₁ (e₂ w) = 0 := by
    change e₁ (w - e₁ w) = 0
    rw [map_sub, he₁_idem, sub_self]
  have he₂_e₂w : e₂ (e₂ w) = e₂ w := by
    change e₂ w - e₁ (e₂ w) = e₂ w
    rw [he₁_e₂w, sub_zero]
  have he₂_v : e₂ v = 0 := by
    change v - e₁ v = 0
    rw [he₁_mem v hv_mem, sub_self]
  let eqv : Representation.IntertwiningMap ρ ρ ≃ₗ[ℂ] Module.End ℂ[G] ρ.asModule :=
    Representation.IntertwiningMap.equivLinearMapAsModule ρ ρ
  let pair : Fin 2 → Representation.IntertwiningMap ρ ρ := ![eqv.symm e₁, eqv.symm e₂]
  have hli : LinearIndependent ℂ pair := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum_int : c 0 • eqv.symm e₁ + c 1 • eqv.symm e₂ = 0 := by
      simpa [Fin.sum_univ_two, pair] using hc
    have hsum : c 0 • e₁ + c 1 • e₂ = 0 := by
      have := congrArg eqv hsum_int
      simpa [map_add, map_smul, map_zero] using this
    have h0 : c 0 = 0 := by
      have h1 := LinearMap.congr_fun hsum v
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        he₁_mem v hv_mem, he₂_v, smul_zero, add_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_right hv_ne
    have h1 : c 1 = 0 := by
      have h2 := LinearMap.congr_fun hsum (e₂ w)
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        he₁_e₂w, he₂_e₂w, smul_zero, zero_add] at h2
      exact (smul_eq_zero.mp h2).resolve_right he₂w_ne
    fin_cases i
    · exact h0
    · exact h1
  have h2le : 2 ≤ Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) := by
    have hle := hli.fintype_card_le_finrank
    simpa using hle
  omega

private lemma irrep_eq_one_of_complete_list {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : ℕ} (reps : Fin k → G) (cls : G → Fin k)
    (hcls_conj : ∀ g : G, IsConj (reps (cls g)) g)
    (hinv_conj : ∀ g : G, IsConj g g⁻¹)
    (chars : Fin k → IrreducibleCharacter G)
    (hdistinct : Function.Injective (fun i => (chars i).values)) :
    ∀ χ : IrreducibleCharacter G, ∃ i : Fin k, χ = chars i := by
  intro χ
  by_contra hnone
  push Not at hnone
  have hcard_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hcard_ne
  -- Orthogonality between any two IrreducibleCharacters
  have horth : ∀ (α β : IrreducibleCharacter G), α ≠ β →
      ∑ g : G, α.values g * β.values g = 0 := by
    intro α β hne
    rcases α.realized with ⟨ρ, hρ, hα⟩
    rcases β.realized with ⟨σ, hσ, hβ⟩
    have : ρ.IsIrreducible := hρ
    have : σ.IsIrreducible := hσ
    have hnoiso : ¬ Nonempty (σ.Equiv ρ) := by
      rintro ⟨φ⟩
      apply hne
      apply irrep_ext
      rw [hα, hβ]
      exact (Representation.char_iso φ).symm
    have h0 := Representation.char_orthonormal ρ σ
    rw [if_neg hnoiso] at h0
    have hsum0 : ∑ g : G, ρ.character g * σ.character g⁻¹ = 0 :=
      (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hcard_ne)
    rw [← hsum0]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hα, hβ]
    congr 1
    rw [← hβ]
    exact irrep_values_conj β (hinv_conj g)
  have hnorm : ∀ (α : IrreducibleCharacter G),
      ∑ g : G, α.values g * α.values g = (Nat.card G : ℂ) := by
    intro α
    rcases α.realized with ⟨ρ, hρ, hα⟩
    have : ρ.IsIrreducible := hρ
    have h1 := Representation.char_orthonormal ρ ρ
    rw [if_pos ⟨Representation.Equiv.refl ρ⟩] at h1
    have hsum1 : ∑ g : G, ρ.character g * ρ.character g⁻¹ = (Nat.card G : ℂ) := by
      have := congrArg (fun z => (Nat.card G : ℂ) * z) h1
      simpa [← mul_assoc, mul_inv_cancel₀ hcard_ne] using this
    rw [← hsum1]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hα]
    congr 1
    rw [← hα]
    exact irrep_values_conj α (hinv_conj g)
  -- Class-sum bilinear form on Fin k → ℂ
  let c : Fin k → ℂ := fun j => ((Finset.univ.filter (fun g : G => cls g = j)).card : ℂ)
  let B : (Fin k → ℂ) → (Fin k → ℂ) → ℂ := fun u v => ∑ j : Fin k, c j * u j * v j
  have hsum_eq_B : ∀ (α β : IrreducibleCharacter G),
      ∑ g : G, α.values g * β.values g =
        B (fun j => α.values (reps j)) (fun j => β.values (reps j)) := by
    intro α β
    rw [← Finset.sum_fiberwise_of_maps_to (g := cls) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hconst : ∀ g ∈ Finset.univ.filter (fun g : G => cls g = j),
        α.values g * β.values g = α.values (reps j) * β.values (reps j) := by
      intro g hg
      have hcg : cls g = j := (Finset.mem_filter.mp hg).2
      have hcj : IsConj (reps j) g := hcg ▸ hcls_conj g
      rw [irrep_values_conj α hcj.symm, irrep_values_conj β hcj.symm]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    simp [c, mul_assoc]
  let v : Fin k → (Fin k → ℂ) := fun i j => (chars i).values (reps j)
  let w : Fin k → ℂ := fun j => χ.values (reps j)
  have hB_vv : ∀ i l : Fin k, B (v i) (v l) = if i = l then (Nat.card G : ℂ) else 0 := by
    intro i l
    rw [← hsum_eq_B (chars i) (chars l)]
    by_cases hil : i = l
    · subst hil; simp [hnorm]
    · rw [if_neg hil]
      exact horth (chars i) (chars l) (fun h => hil (hdistinct (congrArg IrreducibleCharacter.values h)))
  have hB_wv : ∀ l : Fin k, B w (v l) = 0 := fun l => by
    rw [← hsum_eq_B χ (chars l)]
    exact horth χ (chars l) (hnone l)
  have hB_lin : ∀ (α : Fin k → ℂ) (u : Fin k → (Fin k → ℂ)) (z : Fin k → ℂ),
      B (∑ i : Fin k, α i • u i) z = ∑ i : Fin k, α i * B (u i) z := by
    intro α u z
    simp only [B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro α hα l
    have h0 : B (∑ i : Fin k, α i • v i) (v l) = 0 := by
      rw [hα]
      simp [B]
    rw [hB_lin] at h0
    simp_rw [hB_vv] at h0
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    exact (mul_eq_zero.mp h0).resolve_right hcard_ne
  have : Nonempty (Fin k) := ⟨cls 1⟩
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp)
  have hw_mem : w ∈ Submodule.span ℂ (Set.range v) := by rw [hspan]; trivial
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hw_mem
  rcases hw_mem with ⟨αf, hαf⟩
  let α : Fin k → ℂ := fun i => αf i
  have hα : ∑ i : Fin k, α i • v i = w := by
    simpa [α, Finsupp.sum_fintype] using hαf
  have hα0 : ∀ l : Fin k, α l = 0 := fun l => by
    have h0 : B (∑ i : Fin k, α i • v i) (v l) = 0 := by rw [hα]; exact hB_wv l
    rw [hB_lin] at h0
    simp_rw [hB_vv] at h0
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    exact (mul_eq_zero.mp h0).resolve_right hcard_ne
  have hw0 : w = 0 := by
    rw [← hα]
    simp [hα0]
  have h1_zero : χ.values 1 = 0 := by
    have hconj1 : IsConj (reps (cls 1)) 1 := hcls_conj 1
    rw [irrep_values_conj χ hconj1.symm]
    exact congrFun hw0 (cls 1)
  rw [irrep_values_one] at h1_zero
  have : χ.degree = 0 := Nat.cast_injective (R := ℂ) (by simpa using h1_zero)
  have := χ.positive
  omega

-- ===== DadePart3A =====


open OMA.S_wp_dade_s_conjecture
open scoped BigOperators Matrix

private abbrev A5 := alternatingGroup (Fin 5)

-- Fast 5-tuple representation of permutations of Fin 5 for instant O(1) decidability
private abbrev T5 := Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5

private def applyT5 (t : T5) (i : Fin 5) : Fin 5 :=
  match i with
  | ⟨0, _⟩ => t.1
  | ⟨1, _⟩ => t.2.1
  | ⟨2, _⟩ => t.2.2.1
  | ⟨3, _⟩ => t.2.2.2.1
  | ⟨4, _⟩ => t.2.2.2.2

private def toT5 (g : A5) : T5 :=
  (g.1 0, g.1 1, g.1 2, g.1 3, g.1 4)

private lemma applyT5_toT5 (g : A5) (i : Fin 5) : applyT5 (toT5 g) i = g.1 i := by
  fin_cases i <;> rfl

private lemma toT5_injective : Function.Injective toT5 := by
  intro a b h
  apply Subtype.ext
  ext i
  rw [← applyT5_toT5 a i, ← applyT5_toT5 b i, h]

private def mulT5 (a b : T5) : T5 :=
  (applyT5 a b.1, applyT5 a b.2.1, applyT5 a b.2.2.1, applyT5 a b.2.2.2.1, applyT5 a b.2.2.2.2)

private lemma toT5_mul (g h : A5) : toT5 (g * h) = mulT5 (toT5 g) (toT5 h) := by
  simp only [toT5, mulT5, Subgroup.coe_mul, Equiv.Perm.mul_apply]
  refine Prod.ext (applyT5_toT5 g _).symm (Prod.ext (applyT5_toT5 g _).symm
    (Prod.ext (applyT5_toT5 g _).symm (Prod.ext (applyT5_toT5 g _).symm (applyT5_toT5 g _).symm)))

private def invT5 (a : T5) : T5 :=
  let findInv (y : Fin 5) : Fin 5 :=
    if a.1 = y then 0
    else if a.2.1 = y then 1
    else if a.2.2.1 = y then 2
    else if a.2.2.2.1 = y then 3
    else 4
  (findInv 0, findInv 1, findInv 2, findInv 3, findInv 4)

private lemma toT5_inv (g : A5) : toT5 g⁻¹ = invT5 (toT5 g) := by
  have hspec : ∀ (y x : Fin 5), g.1 x = y ↔ x = g.1⁻¹ y := fun y x =>
    ⟨fun h => by rw [← h]; exact (g.1.symm_apply_apply x).symm,
     fun h => by rw [h]; exact g.1.apply_symm_apply y⟩
  have hfind : ∀ y : Fin 5,
      (if g.1 0 = y then (0 : Fin 5)
       else if g.1 1 = y then 1
       else if g.1 2 = y then 2
       else if g.1 3 = y then 3
       else 4) = g.1⁻¹ y := by
    intro y
    by_cases h0 : g.1 0 = y
    · rw [if_pos h0]; exact (hspec y 0).mp h0
    · rw [if_neg h0]
      by_cases h1 : g.1 1 = y
      · rw [if_pos h1]; exact (hspec y 1).mp h1
      · rw [if_neg h1]
        by_cases h2 : g.1 2 = y
        · rw [if_pos h2]; exact (hspec y 2).mp h2
        · rw [if_neg h2]
          by_cases h3 : g.1 3 = y
          · rw [if_pos h3]; exact (hspec y 3).mp h3
          · rw [if_neg h3]
            have hne0 : (0 : Fin 5) ≠ g.1⁻¹ y := fun h => h0 ((hspec y 0).mpr h)
            have hne1 : (1 : Fin 5) ≠ g.1⁻¹ y := fun h => h1 ((hspec y 1).mpr h)
            have hne2 : (2 : Fin 5) ≠ g.1⁻¹ y := fun h => h2 ((hspec y 2).mpr h)
            have hne3 : (3 : Fin 5) ≠ g.1⁻¹ y := fun h => h3 ((hspec y 3).mpr h)
            generalize g.1⁻¹ y = z at hne0 hne1 hne2 hne3 ⊢
            fin_cases z <;> simp_all
  refine Prod.ext (hfind 0).symm (Prod.ext (hfind 1).symm (Prod.ext (hfind 2).symm
    (Prod.ext (hfind 3).symm (hfind 4).symm)))

private def mkA5 (σ : Equiv.Perm (Fin 5)) (h : Equiv.Perm.sign σ = 1) : A5 :=
  ⟨σ, Equiv.Perm.mem_alternatingGroup.mpr h⟩

-- Concrete elements of A5
private def r0 : A5 := 1
private def r1 : A5 := mkA5 (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide)
private def r1b : A5 := mkA5 (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide)
private def r1c : A5 := mkA5 (Equiv.swap 0 3 * Equiv.swap 1 2) (by decide)
private def r2 : A5 := mkA5 (Equiv.swap 0 1 * Equiv.swap 1 2) (by decide)
private def r3 : A5 := mkA5 (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4) (by decide)
private def r4 : A5 := mkA5 (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 4 3) (by decide)

private def repsA5 : Fin 5 → A5 := ![r0, r1, r2, r3, r4]

-- Explicit 60-element enumeration of A5 = V4 * C3 * C5 (4 * 3 * 5 = 60)
private def v4List : List A5 := [1, r1, r1b, r1c]
private def c3List : List A5 := [1, r2, r2 * r2]
private def c5List : List A5 := [1, r3, r3 * r3, r3 * r3 * r3, r3 * r3 * r3 * r3]

private def a5List : List A5 :=
  v4List.flatMap fun a => c3List.flatMap fun b => c5List.map fun c => a * b * c

-- Parallel T5 list (literally identical to a5List.map toT5, computed with zero Equiv overhead!)
private def t0 : T5 := (0, 1, 2, 3, 4)
private def t1 : T5 := (1, 0, 3, 2, 4)
private def t1b : T5 := (2, 3, 0, 1, 4)
private def t1c : T5 := (3, 2, 1, 0, 4)
private def t2 : T5 := (1, 2, 0, 3, 4)
private def t3 : T5 := (1, 2, 3, 4, 0)
private def t4 : T5 := (1, 2, 4, 0, 3)

private lemma toT5_gens :
    toT5 r0 = t0 ∧ toT5 r1 = t1 ∧ toT5 r1b = t1b ∧ toT5 r1c = t1c ∧
    toT5 r2 = t2 ∧ toT5 r3 = t3 ∧ toT5 r4 = t4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [toT5, r0, r1, r1b, r1c, r2, r3, r4, mkA5, t0, t1, t1b, t1c, t2, t3, t4] <;> decide

private def v4T5 : List T5 := [t0, t1, t1b, t1c]
private def c3T5 : List T5 := [t0, t2, mulT5 t2 t2]
private def c5T5 : List T5 := [t0, t3, mulT5 t3 t3, mulT5 (mulT5 t3 t3) t3, mulT5 (mulT5 (mulT5 t3 t3) t3) t3]

private def a5T5 : List T5 :=
  v4T5.flatMap fun a => c3T5.flatMap fun b => c5T5.map fun c => mulT5 (mulT5 a b) c

private lemma a5List_map_toT5 : a5List.map toT5 = a5T5 := by
  rcases toT5_gens with ⟨h0, h1, h1b, h1c, h2, h3, h4⟩
  simp only [a5List, a5T5, v4List, c3List, c5List, v4T5, c3T5, c5T5,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
    List.map_append, toT5_mul, show toT5 (1 : A5) = t0 from h0, h1, h1b, h1c, h2, h3]

private lemma a5T5_length : a5T5.length = 60 := by decide
private lemma a5T5_nodup : a5T5.Nodup := by decide

private lemma a5List_length : a5List.length = 60 := by
  rw [← List.length_map toT5, a5List_map_toT5, a5T5_length]

private lemma a5List_nodup : a5List.Nodup := by
  have h : (a5List.map toT5).Nodup := a5List_map_toT5 ▸ a5T5_nodup
  exact h.of_map toT5

private lemma nat_card_A5 : Nat.card A5 = 60 := by
  have h2 : 2 * Nat.card A5 = Nat.card (Equiv.Perm (Fin 5)) :=
    two_mul_nat_card_alternatingGroup (α := Fin 5)
  have h120 : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  omega

private lemma fintype_card_A5 : Fintype.card A5 = 60 := by
  rw [← Nat.card_eq_fintype_card]; exact nat_card_A5

private lemma a5List_toFinset : a5List.toFinset = (Finset.univ : Finset A5) := by
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup a5List_nodup, a5List_length, fintype_card_A5]

private lemma mem_a5List (g : A5) : g ∈ a5List := by
  have : g ∈ a5List.toFinset := by rw [a5List_toFinset]; exact Finset.mem_univ g
  exact List.mem_toFinset.mp this

private lemma mem_a5T5 (g : A5) : toT5 g ∈ a5T5 := by
  rw [← a5List_map_toT5]
  exact List.mem_map_of_mem (mem_a5List g)

private lemma exists_of_mem_a5T5 {t : T5} (ht : t ∈ a5T5) : ∃ g : A5, toT5 g = t := by
  rw [← a5List_map_toT5, List.mem_map] at ht
  rcases ht with ⟨g, _, rfl⟩
  exact ⟨g, rfl⟩

-- O(1) computable class classifier on T5!
private def repsT5 : Fin 5 → T5 := ![t0, t1, t2, t3, t4]

private lemma toT5_repsA5 (j : Fin 5) : toT5 (repsA5 j) = repsT5 j := by
  rcases toT5_gens with ⟨h0, h1, _, _, h2, h3, h4⟩
  fin_cases j <;> simp [repsA5, repsT5, h0, h1, h2, h3, h4]

private def fiveCycleEvenT5 (t : T5) : Bool :=
  let a0 : Fin 5 := 0
  let a1 : Fin 5 := applyT5 t a0
  let a2 : Fin 5 := applyT5 t a1
  let a3 : Fin 5 := applyT5 t a2
  let a4 : Fin 5 := applyT5 t a3
  let arr : Fin 5 → Fin 5 := ![a0, a1, a2, a3, a4]
  let invs := ((List.finRange 5).flatMap fun i =>
    (List.finRange 5).filter fun j => i < j ∧ arr j < arr i).length
  invs % 2 == 0

private def clsT5 (t : T5) : Fin 5 :=
  if t = t0 then 0
  else if mulT5 t t = t0 then 1
  else if mulT5 (mulT5 t t) t = t0 then 2
  else if fiveCycleEvenT5 t then 3
  else 4

private def clsA5 (g : A5) : Fin 5 := clsT5 (toT5 g)

private lemma clsA5_conj : ∀ g : A5, IsConj (repsA5 (clsA5 g)) g := by
  have hcheck : a5T5.all (fun t => a5T5.any (fun u =>
      decide (mulT5 (mulT5 u (repsT5 (clsT5 t))) (invT5 u) = t))) = true := by decide
  intro g
  have h1 := List.all_eq_true.mp hcheck (toT5 g) (mem_a5T5 g)
  rw [List.any_eq_true] at h1
  rcases h1 with ⟨u, hu_mem, hu_eq⟩
  obtain ⟨h, rfl⟩ := exists_of_mem_a5T5 hu_mem
  have hteq : toT5 (h * repsA5 (clsA5 g) * h⁻¹) = toT5 g := by
    rw [toT5_mul, toT5_mul, toT5_inv, toT5_repsA5]
    exact of_decide_eq_true hu_eq
  have hheq : h * repsA5 (clsA5 g) * h⁻¹ = g := toT5_injective hteq
  refine ⟨Units.mk h h⁻¹ (mul_inv_cancel h) (inv_mul_cancel h), ?_⟩
  change h * repsA5 (clsA5 g) = g * h
  calc h * repsA5 (clsA5 g) = (h * repsA5 (clsA5 g) * h⁻¹) * h := by group
    _ = g * h := by rw [hheq]

private lemma inv_conj_A5 : ∀ g : A5, IsConj g g⁻¹ := by
  have hcheck : a5T5.all (fun t => a5T5.any (fun u =>
      decide (mulT5 (mulT5 u t) (invT5 u) = invT5 t))) = true := by decide
  intro g
  have h1 := List.all_eq_true.mp hcheck (toT5 g) (mem_a5T5 g)
  rw [List.any_eq_true] at h1
  rcases h1 with ⟨u, hu_mem, hu_eq⟩
  obtain ⟨h, rfl⟩ := exists_of_mem_a5T5 hu_mem
  have hteq : toT5 (h * g * h⁻¹) = toT5 g⁻¹ := by
    rw [toT5_mul, toT5_mul, toT5_inv, toT5_inv]
    exact of_decide_eq_true hu_eq
  have hheq : h * g * h⁻¹ = g⁻¹ := toT5_injective hteq
  refine ⟨Units.mk h h⁻¹ (mul_inv_cancel h) (inv_mul_cancel h), ?_⟩
  change h * g = g⁻¹ * h
  calc h * g = (h * g * h⁻¹) * h := by group
    _ = g⁻¹ * h := by rw [hheq]

private lemma clsA5_reps :
    clsA5 r0 = 0 ∧ clsA5 r1 = 1 ∧ clsA5 r2 = 2 ∧ clsA5 r3 = 3 ∧ clsA5 r4 = 4 := by
  rcases toT5_gens with ⟨h0, h1, _, _, h2, h3, h4⟩
  simp only [clsA5, h0, h1, h2, h3, h4]
  decide

private lemma clsA5_conj_invar (j : Fin 5) (u : A5) : clsA5 (u * repsA5 j * u⁻¹) = j := by
  have hcheck : a5T5.all (fun ut => (List.finRange 5).all (fun j =>
      decide (clsT5 (mulT5 (mulT5 ut (repsT5 j)) (invT5 ut)) = j))) = true := by decide
  have h1 := List.all_eq_true.mp hcheck (toT5 u) (mem_a5T5 u)
  have h2 := of_decide_eq_true (List.all_eq_true.mp h1 j (List.mem_finRange j))
  simpa [clsA5, toT5_mul, toT5_inv, toT5_repsA5] using h2

private lemma isConj_repsA5_iff (j : Fin 5) (h : A5) : IsConj (repsA5 j) h ↔ clsA5 h = j := by
  constructor
  · rintro ⟨u, hu⟩
    have hheq : (u : A5) * repsA5 j * (u : A5)⁻¹ = h := by
      have : (u : A5) * repsA5 j = h * (u : A5) := hu
      calc (u : A5) * repsA5 j * (u : A5)⁻¹ = h * (u : A5) * (u : A5)⁻¹ := by rw [this]
        _ = h := by group
    rw [← hheq]
    exact clsA5_conj_invar j u
  · intro hcj
    rw [← hcj]
    exact clsA5_conj h

private lemma card_filter_clsA5 (i : Fin 5) :
    (Finset.univ.filter (fun h : A5 => clsA5 h = i)).card = (![1, 15, 20, 12, 12] : Fin 5 → ℕ) i := by
  have hfilt : Finset.univ.filter (fun h : A5 => clsA5 h = i) =
      (a5List.filter (fun h => clsA5 h == i)).toFinset := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
      beq_iff_eq]
    exact ⟨fun hh => ⟨mem_a5List h, hh⟩, fun hh => hh.2⟩
  rw [hfilt, List.toFinset_card_of_nodup (a5List_nodup.filter _)]
  have hlen : (a5List.filter (fun h => clsA5 h == i)).length =
      (a5T5.filter (fun t => clsT5 t == i)).length := by
    rw [← a5List_map_toT5, List.filter_map, List.length_map]
    rfl
  rw [hlen]
  have hdec : ∀ j : Fin 5,
      (a5T5.filter (fun t => clsT5 t == j)).length = (![1, 15, 20, 12, 12] : Fin 5 → ℕ) j := by
    decide
  exact hdec i

private lemma card_conjClass_A5 (i : Fin 5) :
    Nat.card {h : A5 // IsConj (repsA5 i) h} = (![1, 15, 20, 12, 12] : Fin 5 → ℕ) i := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hcard_eq : Fintype.card {h : A5 // IsConj (repsA5 i) h} =
      (Finset.univ.filter (fun h : A5 => clsA5 h = i)).card := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (isConj_repsA5_iff i))
  rw [hcard_eq, card_filter_clsA5 i]

private lemma sum_class_func_A5 (f : A5 → ℂ) (hf : ∀ g h : A5, IsConj g h → f g = f h) :
    ∑ g : A5, f g = f r0 + 15 * f r1 + 20 * f r2 + 12 * f r3 + 12 * f r4 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := clsA5) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hterm : ∀ j : Fin 5,
      ∑ g ∈ Finset.univ.filter (fun g : A5 => clsA5 g = j), f g =
        ((![1, 15, 20, 12, 12] : Fin 5 → ℕ) j : ℂ) * f (repsA5 j) := by
    intro j
    have hconst : ∀ g ∈ Finset.univ.filter (fun g : A5 => clsA5 g = j), f g = f (repsA5 j) := by
      intro g hg
      have hcg : clsA5 g = j := (Finset.mem_filter.mp hg).2
      exact (hf (repsA5 j) g (hcg ▸ clsA5_conj g)).symm
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_filter_clsA5 j]
  simp_rw [hterm]
  rw [Fin.sum_univ_five]
  simp [repsA5]

-- Matrix representation helpers
private lemma trace_toLin'_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    LinearMap.trace ℂ (Fin d → ℂ) (Matrix.toLin' M) = M.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin d))]
  congr 1
  ext i j
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

private noncomputable def repOfMatrixHom {G : Type*} [Group G] {d : ℕ}
    (M : G →* Matrix (Fin d) (Fin d) ℂ) : Representation ℂ G (Fin d → ℂ) where
  toFun g := Matrix.toLin' (M g)
  map_one' := by
    rw [map_one]
    apply LinearMap.ext; intro v; ext i
    simp
  map_mul' g h := by
    rw [map_mul, Matrix.toLin'_mul]
    rfl

private lemma repOfMatrixHom_character {G : Type*} [Group G] {d : ℕ}
    (M : G →* Matrix (Fin d) (Fin d) ℂ) (g : G) :
    (repOfMatrixHom M).character g = (M g).trace := by
  change LinearMap.trace ℂ (Fin d → ℂ) (Matrix.toLin' (M g)) = (M g).trace
  exact trace_toLin'_eq (M g)

private def castMatHom {G : Type*} [Group G] {d : ℕ} (M : G →* Matrix (Fin d) (Fin d) ℤ) :
    G →* Matrix (Fin d) (Fin d) ℂ where
  toFun g := (M g).map (Int.castRingHom ℂ)
  map_one' := by
    rw [map_one]
    ext i j
    simp [Matrix.one_apply]
  map_mul' g h := by
    rw [map_mul]
    exact Matrix.map_mul

private lemma castMatHom_trace {G : Type*} [Group G] {d : ℕ} (M : G →* Matrix (Fin d) (Fin d) ℤ) (g : G) :
    (castMatHom M g).trace = ((M g).trace : ℂ) := by
  simp [castMatHom, Matrix.trace]

-- Permutation augmentation matrix hom: Perm (Fin (d + 1)) →* Matrix (Fin d) (Fin d) ℤ
private def augMatInt {d : ℕ} (σ : Equiv.Perm (Fin (d + 1))) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j =>
    (if σ j.castSucc = i.castSucc then (1 : ℤ) else 0) -
    (if σ (Fin.last d) = i.castSucc then (1 : ℤ) else 0)

private lemma augMatInt_one {d : ℕ} : augMatInt (d := d) 1 = 1 := by
  ext i j
  simp only [augMatInt, Matrix.of_apply, Equiv.Perm.one_apply, Matrix.one_apply]
  have hne : Fin.last d ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
  simp only [hne, ↓reduceIte, sub_zero, Fin.castSucc_inj]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

private lemma augMatInt_mul {d : ℕ} (σ τ : Equiv.Perm (Fin (d + 1))) :
    augMatInt (σ * τ) = augMatInt σ * augMatInt τ := by
  ext i j
  simp only [augMatInt, Matrix.of_apply, Matrix.mul_apply, Equiv.Perm.mul_apply]
  have hsum : ∀ (a : Fin (d + 1)),
      ∑ k : Fin d,
        ((if σ k.castSucc = i.castSucc then (1 : ℤ) else 0) -
         (if σ (Fin.last d) = i.castSucc then 1 else 0)) *
        (if a = k.castSucc then 1 else 0) =
      (if σ a = i.castSucc then (1 : ℤ) else 0) -
        (if σ (Fin.last d) = i.castSucc then 1 else 0) := by
    intro a
    refine Fin.lastCases ?_ ?_ a
    · have hzero : ∀ k : Fin d, (if Fin.last d = k.castSucc then (1 : ℤ) else 0) = 0 := fun k =>
        if_neg (Fin.castSucc_lt_last k).ne'
      simp_rw [hzero, mul_zero, Finset.sum_const_zero, sub_self]
    · intro k0
      have hite : ∀ k : Fin d,
          ((if σ k.castSucc = i.castSucc then (1 : ℤ) else 0) -
           (if σ (Fin.last d) = i.castSucc then 1 else 0)) *
          (if k0.castSucc = k.castSucc then 1 else 0) =
          if k = k0 then
            (if σ k0.castSucc = i.castSucc then (1 : ℤ) else 0) -
            (if σ (Fin.last d) = i.castSucc then 1 else 0)
          else 0 := fun k => by
        by_cases hk : k = k0
        · subst hk; simp
        · have hne : k0.castSucc ≠ k.castSucc := fun h => hk (Fin.castSucc_injective d h).symm
          simp [hk, hne]
      simp_rw [hite]
      simp
  have hsplit :
      ∑ k : Fin d,
        ((if σ k.castSucc = i.castSucc then (1 : ℤ) else 0) -
         (if σ (Fin.last d) = i.castSucc then 1 else 0)) *
        ((if τ j.castSucc = k.castSucc then (1 : ℤ) else 0) -
         (if τ (Fin.last d) = k.castSucc then 1 else 0)) =
      (∑ k : Fin d,
        ((if σ k.castSucc = i.castSucc then (1 : ℤ) else 0) -
         (if σ (Fin.last d) = i.castSucc then 1 else 0)) *
        (if τ j.castSucc = k.castSucc then 1 else 0)) -
      (∑ k : Fin d,
        ((if σ k.castSucc = i.castSucc then (1 : ℤ) else 0) -
         (if σ (Fin.last d) = i.castSucc then 1 else 0)) *
        (if τ (Fin.last d) = k.castSucc then 1 else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit, hsum (τ j.castSucc), hsum (τ (Fin.last d))]
  exact (sub_sub_sub_cancel_right (if σ (τ j.castSucc) = i.castSucc then (1 : ℤ) else 0)
    (if σ (τ (Fin.last d)) = i.castSucc then 1 else 0)
    (if σ (Fin.last d) = i.castSucc then 1 else 0)).symm

private def augMatHom {d : ℕ} : Equiv.Perm (Fin (d + 1)) →* Matrix (Fin d) (Fin d) ℤ where
  toFun := augMatInt
  map_one' := augMatInt_one
  map_mul' := augMatInt_mul

-- Helper: character norm sum on A5
private lemma char_norm_A5_of_reps {d : ℕ} (ρ : Representation ℂ A5 (Fin d → ℂ)) :
    ∑ g : A5, ρ.character g * ρ.character g⁻¹ =
      ρ.character r0 ^ 2 + 15 * ρ.character r1 ^ 2 + 20 * ρ.character r2 ^ 2 +
      12 * ρ.character r3 ^ 2 + 12 * ρ.character r4 ^ 2 := by
  have hinv : ∀ g : A5, ρ.character g⁻¹ = ρ.character g := fun g => by
    rcases inv_conj_A5 g with ⟨u, hu⟩
    have heq : g⁻¹ = (u : A5) * g * (u : A5)⁻¹ := by
      have : (u : A5) * g = g⁻¹ * (u : A5) := hu
      calc g⁻¹ = g⁻¹ * (u : A5) * (u : A5)⁻¹ := by group
        _ = (u : A5) * g * (u : A5)⁻¹ := by rw [← this]
    rw [heq, Representation.char_conj]
  have hconj : ∀ g h : A5, IsConj g h →
      ρ.character g * ρ.character g⁻¹ = ρ.character h * ρ.character h⁻¹ := fun g h hgh => by
    rw [hinv g, hinv h]
    rcases hgh with ⟨u, hu⟩
    have heq : h = (u : A5) * g * (u : A5)⁻¹ := by
      have : (u : A5) * g = h * (u : A5) := hu
      calc h = h * (u : A5) * (u : A5)⁻¹ := by group
        _ = (u : A5) * g * (u : A5)⁻¹ := by rw [← this]
    rw [heq, Representation.char_conj]
  rw [sum_class_func_A5 _ hconj]
  simp_rw [hinv, sq]

-- Irrep 1: Trivial (deg 1)
private noncomputable def rho1A5 : Representation ℂ A5 (Fin 1 → ℂ) :=
  Representation.trivial ℂ A5 (Fin 1 → ℂ)

private lemma rho1A5_char (g : A5) : rho1A5.character g = 1 := by
  simp [rho1A5, Representation.character, Representation.trivial]

private noncomputable def chi1A5 : IrreducibleCharacter A5 where
  degree := 1
  positive := by decide
  values := rho1A5.character
  realized := ⟨rho1A5, isIrreducible_of_char_norm_one (by decide) rho1A5 (by
    rw [char_norm_A5_of_reps, nat_card_A5]
    simp [rho1A5_char]
    norm_num), rfl⟩

-- Irrep 4: Standard 4D rep of A5
private def mat4A5 : A5 →* Matrix (Fin 4) (Fin 4) ℤ := augMatHom.comp (alternatingGroup (Fin 5)).subtype

private def mat4T5 (t : T5) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j =>
    (if applyT5 t j.castSucc = i.castSucc then (1 : ℤ) else 0) -
    (if applyT5 t (Fin.last 4) = i.castSucc then (1 : ℤ) else 0)

private lemma mat4A5_eq_mat4T5 (g : A5) : mat4A5 g = mat4T5 (toT5 g) := by
  ext i j
  simp only [mat4A5, MonoidHom.comp_apply, Subgroup.coe_subtype, augMatHom, augMatInt,
    MonoidHom.coe_mk, OneHom.coe_mk, mat4T5, Matrix.of_apply, applyT5_toT5]

private noncomputable def rho4A5 : Representation ℂ A5 (Fin 4 → ℂ) :=
  repOfMatrixHom (castMatHom mat4A5)

private lemma rho4A5_char_reps :
    rho4A5.character r0 = 4 ∧ rho4A5.character r1 = 0 ∧ rho4A5.character r2 = 1 ∧
      rho4A5.character r3 = -1 ∧ rho4A5.character r4 = -1 := by
  rcases toT5_gens with ⟨h0, h1, _, _, h2, h3, h4⟩
  simp only [rho4A5, repOfMatrixHom_character, castMatHom_trace, mat4A5_eq_mat4T5, h0, h1, h2, h3, h4]
  have e0 : (mat4T5 t0).trace = 4 := by decide
  have e1 : (mat4T5 t1).trace = 0 := by decide
  have e2 : (mat4T5 t2).trace = 1 := by decide
  have e3 : (mat4T5 t3).trace = -1 := by decide
  have e4 : (mat4T5 t4).trace = -1 := by decide
  rw [e0, e1, e2, e3, e4]
  norm_num

private noncomputable def chi4A5 : IrreducibleCharacter A5 where
  degree := 4
  positive := by decide
  values := rho4A5.character
  realized := ⟨rho4A5, isIrreducible_of_char_norm_one (by decide) rho4A5 (by
    rw [char_norm_A5_of_reps, nat_card_A5]
    rcases rho4A5_char_reps with ⟨c0, c1, c2, c3, c4⟩
    rw [c0, c1, c2, c3, c4]
    norm_num), rfl⟩

-- Irrep 5: 5D rep from conjugation action of A5 on the 6 Sylow 5-subgroups (computed in T5!)
private def sylow5T5 : Fin 6 → T5 :=
  ![(1, 2, 3, 4, 0),
    (1, 2, 4, 0, 3),
    (1, 3, 4, 2, 0),
    (1, 3, 0, 4, 2),
    (1, 4, 3, 0, 2),
    (1, 4, 0, 2, 3)]

private def inZpowers5T5 (gen x : T5) : Bool :=
  let g2 := mulT5 gen gen
  let g3 := mulT5 g2 gen
  let g4 := mulT5 g3 gen
  (x == t0) || (x == gen) || (x == g2) || (x == g3) || (x == g4)

private def act6T5 (t : T5) (i : Fin 6) : Fin 6 :=
  let c := mulT5 (mulT5 t (sylow5T5 i)) (invT5 t)
  ((List.finRange 6).find? (fun j => inZpowers5T5 (sylow5T5 j) c)).getD 0

private lemma act6T5_one (i : Fin 6) : act6T5 t0 i = i := by
  revert i; decide

private lemma act6T5_spec (t : T5) (ht : t ∈ a5T5) (i : Fin 6) :
    inZpowers5T5 (sylow5T5 (act6T5 t i)) (mulT5 (mulT5 t (sylow5T5 i)) (invT5 t)) = true := by
  have hcheck : a5T5.all (fun t => (List.finRange 6).all (fun i =>
      inZpowers5T5 (sylow5T5 (act6T5 t i)) (mulT5 (mulT5 t (sylow5T5 i)) (invT5 t)))) = true := by
    decide
  exact List.all_eq_true.mp (List.all_eq_true.mp hcheck t ht) i (List.mem_finRange i)

private lemma sylow5T5_disj (i j : Fin 6) (x : T5) (hx : x ∈ a5T5) :
    x ≠ t0 → inZpowers5T5 (sylow5T5 i) x = true → inZpowers5T5 (sylow5T5 j) x = true → i = j := by
  have hcheck : a5T5.all (fun x => (List.finRange 6).all (fun i => (List.finRange 6).all (fun j =>
      !((x != t0) && inZpowers5T5 (sylow5T5 i) x && inZpowers5T5 (sylow5T5 j) x) || (i == j)))) = true := by
    decide
  intro hx0 hi hj
  have h1 := List.all_eq_true.mp hcheck x hx
  have h2 := List.all_eq_true.mp h1 i (List.mem_finRange i)
  have h3 := List.all_eq_true.mp h2 j (List.mem_finRange j)
  have hne : (x != t0) = true := bne_iff_ne.mpr hx0
  simp [hne, hi, hj] at h3
  exact h3

private lemma sylow5T5_pow_closed (i : Fin 6) (x : T5) (hx : x ∈ a5T5) :
    inZpowers5T5 (sylow5T5 i) x = true → x ≠ t0 →
      ∀ y : T5, y ∈ a5T5 → (inZpowers5T5 (sylow5T5 i) y = true ↔ inZpowers5T5 x y = true) := by
  have hcheck : a5T5.all (fun x => (List.finRange 6).all (fun i =>
      !(inZpowers5T5 (sylow5T5 i) x && (x != t0)) ||
      a5T5.all (fun y => inZpowers5T5 (sylow5T5 i) y == inZpowers5T5 x y))) = true := by
    decide
  intro hi hx0 y hy
  have h1 := List.all_eq_true.mp hcheck x hx
  have h2 := List.all_eq_true.mp h1 i (List.mem_finRange i)
  have hne : (x != t0) = true := bne_iff_ne.mpr hx0
  simp only [hi, hne, Bool.and_self, Bool.not_true, Bool.false_or] at h2
  have h3 := beq_iff_eq.mp (List.all_eq_true.mp h2 y hy)
  rw [h3]

private lemma act6Fun_mul (g h : A5) (i : Fin 6) :
    act6T5 (toT5 (g * h)) i = act6T5 (toT5 g) (act6T5 (toT5 h) i) := by
  set j := act6T5 (toT5 h) i
  set k := act6T5 (toT5 g) j
  set l := act6T5 (toT5 (g * h)) i
  have htoT5_one : toT5 (1 : A5) = t0 := toT5_gens.1
  have hmem_gen : ∀ m : Fin 6, ∃ s : A5, toT5 s = sylow5T5 m ∧ s ≠ 1 := by
    have hcheck : (List.finRange 6).all (fun m => decide (sylow5T5 m ∈ a5T5) && (sylow5T5 m != t0)) = true := by
      decide
    intro m
    have hm := List.all_eq_true.mp hcheck m (List.mem_finRange m)
    rw [Bool.and_eq_true] at hm
    obtain ⟨s, hs⟩ := exists_of_mem_a5T5 (of_decide_eq_true hm.1)
    refine ⟨s, hs, fun h1 => ?_⟩
    have ht0 : sylow5T5 m = t0 := by rw [← hs, h1, htoT5_one]
    exact (bne_iff_ne.mp hm.2) ht0
  obtain ⟨si, hsi, hsi_ne⟩ := hmem_gen i
  obtain ⟨sj, hsj, hsj_ne⟩ := hmem_gen j
  have hconj_in : ∀ (a x y : A5), inZpowers5T5 (toT5 x) (toT5 y) = true →
      inZpowers5T5 (toT5 (a * x * a⁻¹)) (toT5 (a * y * a⁻¹)) = true := by
    intro a x y hxy
    simp only [inZpowers5T5, Bool.or_eq_true, beq_iff_eq] at hxy ⊢
    have h2 : ∀ p : A5, mulT5 (toT5 (a * x * a⁻¹)) (toT5 (a * p * a⁻¹)) = toT5 (a * (x * p) * a⁻¹) := by
      intro p; rw [← toT5_mul]; congr 1; group
    have h2r : ∀ p : A5, mulT5 (toT5 (a * p * a⁻¹)) (toT5 (a * x * a⁻¹)) = toT5 (a * (p * x) * a⁻¹) := by
      intro p; rw [← toT5_mul]; congr 1; group
    rcases hxy with (((h0 | hx1) | hx2) | hx3) | hx4
    · left; left; left; left
      have : y = 1 := toT5_injective (h0.trans htoT5_one.symm)
      subst this; rw [mul_one, mul_inv_cancel, htoT5_one]
    · left; left; left; right
      have : y = x := toT5_injective hx1
      subst this; rfl
    · left; left; right
      have : y = x * x := toT5_injective (hx2.trans (toT5_mul x x).symm)
      subst this; rw [h2 x]
    · left; right
      have : y = x * x * x := toT5_injective (hx3.trans (by rw [toT5_mul, toT5_mul]))
      subst this; rw [h2 x, h2r (x * x)]
    · right
      have : y = x * x * x * x := toT5_injective (hx4.trans (by rw [toT5_mul, toT5_mul, toT5_mul]))
      subst this; rw [h2 x, h2r (x * x), h2r (x * x * x)]
  have h1 : inZpowers5T5 (toT5 sj) (toT5 (h * si * h⁻¹)) = true := by
    rw [hsj, toT5_mul, toT5_mul, toT5_inv, hsi]
    exact act6T5_spec (toT5 h) (mem_a5T5 h) i
  have h2 : inZpowers5T5 (sylow5T5 k) (toT5 (g * sj * g⁻¹)) = true := by
    rw [toT5_mul, toT5_mul, toT5_inv, hsj]
    exact act6T5_spec (toT5 g) (mem_a5T5 g) j
  have hne2 : toT5 (g * sj * g⁻¹) ≠ t0 := by
    intro h0
    apply hsj_ne
    have h1' : g * sj * g⁻¹ = 1 := toT5_injective (h0.trans htoT5_one.symm)
    calc sj = g⁻¹ * (g * sj * g⁻¹) * g := by group
      _ = g⁻¹ * 1 * g := by rw [h1']
      _ = 1 := by group
  have hgh_eq : (g * h) * si * (g * h)⁻¹ = g * (h * si * h⁻¹) * g⁻¹ := by group
  have hmem_k : inZpowers5T5 (sylow5T5 k) (toT5 ((g * h) * si * (g * h)⁻¹)) = true := by
    rw [sylow5T5_pow_closed k (toT5 (g * sj * g⁻¹)) (mem_a5T5 _) h2 hne2 _ (mem_a5T5 _), hgh_eq]
    exact hconj_in g sj (h * si * h⁻¹) h1
  have hmem_l : inZpowers5T5 (sylow5T5 l) (toT5 ((g * h) * si * (g * h)⁻¹)) = true := by
    rw [toT5_mul, toT5_mul, toT5_inv, hsi]
    exact act6T5_spec (toT5 (g * h)) (mem_a5T5 (g * h)) i
  have hne_gh : toT5 ((g * h) * si * (g * h)⁻¹) ≠ t0 := by
    intro h0
    apply hsi_ne
    have h1' : (g * h) * si * (g * h)⁻¹ = 1 := toT5_injective (h0.trans htoT5_one.symm)
    calc si = (g * h)⁻¹ * ((g * h) * si * (g * h)⁻¹) * (g * h) := by group
      _ = (g * h)⁻¹ * 1 * (g * h) := by rw [h1']
      _ = 1 := by group
  exact sylow5T5_disj l k _ (mem_a5T5 _) hne_gh hmem_l hmem_k

private def act6Hom : A5 →* Equiv.Perm (Fin 6) where
  toFun g :=
    { toFun := act6T5 (toT5 g)
      invFun := act6T5 (toT5 g⁻¹)
      left_inv := fun i => by
        rw [← act6Fun_mul, inv_mul_cancel, show toT5 (1 : A5) = t0 from toT5_gens.1, act6T5_one]
      right_inv := fun i => by
        rw [← act6Fun_mul, mul_inv_cancel, show toT5 (1 : A5) = t0 from toT5_gens.1, act6T5_one] }
  map_one' := by
    apply Equiv.ext; intro i
    change act6T5 (toT5 (1 : A5)) i = i
    rw [show toT5 (1 : A5) = t0 from toT5_gens.1, act6T5_one]
  map_mul' g h := by
    apply Equiv.ext; intro i
    exact act6Fun_mul g h i

private def mat5A5 : A5 →* Matrix (Fin 5) (Fin 5) ℤ := augMatHom.comp act6Hom

private def mat5T5 (t : T5) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j =>
    (if act6T5 t j.castSucc = i.castSucc then (1 : ℤ) else 0) -
    (if act6T5 t (Fin.last 5) = i.castSucc then (1 : ℤ) else 0)

private lemma mat5A5_eq_mat5T5 (g : A5) : mat5A5 g = mat5T5 (toT5 g) := by
  ext i j
  rfl

private noncomputable def rho5A5 : Representation ℂ A5 (Fin 5 → ℂ) :=
  repOfMatrixHom (castMatHom mat5A5)

private lemma rho5A5_char_reps :
    rho5A5.character r0 = 5 ∧ rho5A5.character r1 = 1 ∧ rho5A5.character r2 = -1 ∧
      rho5A5.character r3 = 0 ∧ rho5A5.character r4 = 0 := by
  rcases toT5_gens with ⟨h0, h1, _, _, h2, h3, h4⟩
  simp only [rho5A5, repOfMatrixHom_character, castMatHom_trace, mat5A5_eq_mat5T5, h0, h1, h2, h3, h4]
  have e0 : (mat5T5 t0).trace = 5 := by decide
  have e1 : (mat5T5 t1).trace = 1 := by decide
  have e2 : (mat5T5 t2).trace = -1 := by decide
  have e3 : (mat5T5 t3).trace = 0 := by decide
  have e4 : (mat5T5 t4).trace = 0 := by decide
  rw [e0, e1, e2, e3, e4]
  norm_num

private noncomputable def chi5A5 : IrreducibleCharacter A5 where
  degree := 5
  positive := by decide
  values := rho5A5.character
  realized := ⟨rho5A5, isIrreducible_of_char_norm_one (by decide) rho5A5 (by
    rw [char_norm_A5_of_reps, nat_card_A5]
    rcases rho5A5_char_reps with ⟨c0, c1, c2, c3, c4⟩
    rw [c0, c1, c2, c3, c4]
    norm_num), rfl⟩

-- Exterior square Λ²(mat4A5) -> 6D integer matrix hom, then class-sum idempotent split into 3D+3D!
private def pairI : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
private def pairJ : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

private def ext2Mat (A : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun p q =>
    A (pairI p) (pairI q) * A (pairJ p) (pairJ q) -
    A (pairI p) (pairJ q) * A (pairJ p) (pairI q)

private lemma ext2Mat_one : ext2Mat 1 = 1 := by
  ext p q
  fin_cases p <;> fin_cases q <;> decide

private lemma ext2Mat_mul (A B : Matrix (Fin 4) (Fin 4) ℤ) : ext2Mat (A * B) = ext2Mat A * ext2Mat B := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp only [ext2Mat, pairI, pairJ, Matrix.of_apply, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring

private def mat6A5 : A5 →* Matrix (Fin 6) (Fin 6) ℤ where
  toFun g := ext2Mat (mat4A5 g)
  map_one' := by simp [map_one, ext2Mat_one]
  map_mul' g h := by simp [map_mul, ext2Mat_mul]

private def mat6T5 (t : T5) : Matrix (Fin 6) (Fin 6) ℤ := ext2Mat (mat4T5 t)

private lemma mat6A5_eq_mat6T5 (g : A5) : mat6A5 g = mat6T5 (toT5 g) := by
  simp only [mat6A5, MonoidHom.coe_mk, OneHom.coe_mk, mat6T5, mat4A5_eq_mat4T5]

private def c5aT5 : List T5 := a5T5.filter (fun t => clsT5 t == 3)

private def Z6Int : Matrix (Fin 6) (Fin 6) ℤ := (c5aT5.map mat6T5).sum

private lemma Z6Int_eq_finset_sum :
    Z6Int = ∑ g ∈ Finset.univ.filter (fun g : A5 => clsA5 g = 3), mat6A5 g := by
  have hfilt : Finset.univ.filter (fun g : A5 => clsA5 g = 3) =
      (a5List.filter (fun g => clsA5 g == 3)).toFinset := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
      beq_iff_eq]
    exact ⟨fun hh => ⟨mem_a5List g, hh⟩, fun hh => hh.2⟩
  rw [hfilt, List.sum_toFinset _ (a5List_nodup.filter _)]
  have hmap : (a5List.filter (fun g => clsA5 g == 3)).map mat6A5 = c5aT5.map mat6T5 := by
    rw [c5aT5, ← a5List_map_toT5, List.filter_map, List.map_map]
    refine List.map_congr_left fun g _ => ?_
    exact mat6A5_eq_mat6T5 g
  simp only [Z6Int, ← hmap]

private lemma Z6Int_comm (h : A5) : mat6A5 h * Z6Int = Z6Int * mat6A5 h := by
  rw [Z6Int_eq_finset_sum]
  have hmem_conj : ∀ g : A5, clsA5 (h * g * h⁻¹) = clsA5 g := by
    intro g
    have h1 := (isConj_repsA5_iff (clsA5 g) (h * g * h⁻¹)).mp
    have h2 : IsConj (repsA5 (clsA5 g)) (h * g * h⁻¹) := by
      apply (clsA5_conj g).trans
      exact ⟨Units.mk h h⁻¹ (mul_inv_cancel h) (inv_mul_cancel h), by
        change h * g = h * g * h⁻¹ * h; group⟩
    exact h1 h2
  have hmul : ∀ g : A5, mat6A5 h * mat6A5 g = mat6A5 (h * g * h⁻¹) * mat6A5 h := fun g => by
    rw [← map_mul, ← map_mul]
    congr 1; group
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [hmul]
  refine Finset.sum_bij (fun g _ => h * g * h⁻¹) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [hmem_conj, hg]
  · intro a _ b _ hab
    calc a = h⁻¹ * (h * a * h⁻¹) * h := by group
      _ = h⁻¹ * (h * b * h⁻¹) * h := by rw [hab]
      _ = b := by group
  · intro b hb
    refine ⟨h⁻¹ * b * h, ?_, by group⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    have := hmem_conj (h⁻¹ * b * h)
    have hsimp : h * (h⁻¹ * b * h) * h⁻¹ = b := by group
    rw [hsimp, hb] at this
    exact this.symm
  · intro g _; rfl

private lemma Z6Int_sq : Z6Int * Z6Int = (4 : ℤ) • Z6Int + (16 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
  decide

private lemma Z6Int_traces :
    Z6Int.trace = 12 ∧
    (mat6T5 t0).trace = 6 ∧ (Z6Int * mat6T5 t0).trace = 12 ∧
    (mat6T5 t1).trace = -2 ∧ (Z6Int * mat6T5 t1).trace = -4 ∧
    (mat6T5 t2).trace = 0 ∧ (Z6Int * mat6T5 t2).trace = 0 ∧
    (mat6T5 t3).trace = 1 ∧ (Z6Int * mat6T5 t3).trace = 12 ∧
    (mat6T5 t4).trace = 1 ∧ (Z6Int * mat6T5 t4).trace = -8 := by
  decide

-- Generic idempotent subrepresentation of a matrix representation
private lemma trace_prodMap_zero {U W : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (f : U →ₗ[ℂ] U) :
    LinearMap.trace ℂ (U × W) (LinearMap.prodMap f (0 : W →ₗ[ℂ] W)) = LinearMap.trace ℂ U f := by
  let bU := Module.finBasis ℂ U
  let bW := Module.finBasis ℂ W
  let b := bU.prod bW
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ bU]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  have hW : ∀ j, LinearMap.toMatrix b b (LinearMap.prodMap f (0 : W →ₗ[ℂ] W)) (Sum.inr j) (Sum.inr j) = 0 := by
    intro j
    simp [LinearMap.toMatrix_apply, b, Module.Basis.prod_apply]
  simp_rw [hW, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [LinearMap.toMatrix_apply, b, Module.Basis.prod_apply]

private lemma idempotent_trace_range_and_subrep {G : Type*} [Group G] {n d : ℕ}
    (M : G →* Matrix (Fin n) (Fin n) ℂ) (P : Matrix (Fin n) (Fin n) ℂ)
    (hP2 : P * P = P) (hcomm : ∀ g : G, M g * P = P * M g) (htr : P.trace = (d : ℂ)) :
    ∃ ρ : Representation ℂ G (Fin d → ℂ), ∀ g : G, ρ.character g = (P * M g).trace := by
  let T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := Matrix.toLin' P
  have hT2 : T ∘ₗ T = T := by
    rw [← Matrix.toLin'_mul, hP2]
  have hT_idem : ∀ v, T (T v) = T v := fun v => LinearMap.congr_fun hT2 v
  have hcompl : IsCompl (LinearMap.range T) (LinearMap.ker T) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [eq_bot_iff]
      rintro v ⟨⟨x, rfl⟩, hv_ker⟩
      rw [Submodule.mem_bot]
      have h0 : T (T x) = 0 := LinearMap.mem_ker.mp hv_ker
      rwa [hT_idem x] at h0
    · rw [eq_top_iff]
      intro v _
      rw [Submodule.mem_sup]
      refine ⟨T v, ⟨v, rfl⟩, v - T v, ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub, hT_idem, sub_self]
  let e : (Fin n → ℂ) ≃ₗ[ℂ] LinearMap.range T × LinearMap.ker T :=
    (Submodule.prodEquivOfIsCompl (LinearMap.range T) (LinearMap.ker T) hcompl).symm
  have he_symm : ∀ (u : LinearMap.range T) (w : LinearMap.ker T), e.symm (u, w) = u.1 + w.1 :=
    fun _ _ => rfl
  have he_apply : ∀ v, e v = (⟨T v, v, rfl⟩, ⟨v - T v, by
      rw [LinearMap.mem_ker, map_sub, hT_idem, sub_self]⟩) := fun v => by
    apply e.symm.injective
    rw [e.symm_apply_apply, he_symm]
    module
  have htrace_block : ∀ (A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
      (hAT : A ∘ₗ T = T ∘ₗ A),
      ∃ (hA : ∀ v ∈ LinearMap.range T, A v ∈ LinearMap.range T),
        LinearMap.trace ℂ (Fin n → ℂ) (T ∘ₗ A) =
          LinearMap.trace ℂ (LinearMap.range T) (A.restrict hA) := by
    intro A hAT
    have hA : ∀ v ∈ LinearMap.range T, A v ∈ LinearMap.range T := by
      rintro v ⟨x, rfl⟩
      refine ⟨A x, ?_⟩
      exact (LinearMap.congr_fun hAT x).symm
    refine ⟨hA, ?_⟩
    have hconj : e.conj (T ∘ₗ A) =
        LinearMap.prodMap (A.restrict hA) (0 : LinearMap.ker T →ₗ[ℂ] LinearMap.ker T) := by
      apply LinearMap.ext
      rintro ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
      apply Prod.ext
      · apply Subtype.ext
        simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.prodMap_apply,
          LinearEquiv.coe_coe, he_symm, he_apply, LinearMap.restrict_apply]
        rw [map_add, map_add]
        have hTAu : T (A u) = A u := by
          rcases hA u hu with ⟨z, hz⟩
          rw [← hz, hT_idem]
        have hTAw : T (A w) = 0 := by
          have : T (A w) = A (T w) := (LinearMap.congr_fun hAT w).symm
          rw [this, LinearMap.mem_ker.mp hw, map_zero]
        rw [hTAu, hTAw, add_zero, hTAu]
      · apply Subtype.ext
        simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.prodMap_apply,
          LinearEquiv.coe_coe, he_symm, he_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero]
        rw [hT_idem, sub_self]
    have htr_eq : LinearMap.trace ℂ (LinearMap.range T × LinearMap.ker T) (e.conj (T ∘ₗ A)) =
        LinearMap.trace ℂ (Fin n → ℂ) (T ∘ₗ A) := LinearMap.trace_conj' (T ∘ₗ A) e
    rw [← htr_eq, hconj, trace_prodMap_zero]
  have hfr : Module.finrank ℂ (LinearMap.range T) = d := by
    obtain ⟨h1, htr1⟩ := htrace_block LinearMap.id (by simp)
    have htr_id : LinearMap.trace ℂ (Fin n → ℂ) T = (d : ℂ) := by
      simpa [T, trace_toLin'_eq] using htr
    have hrest_id : (LinearMap.id : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)).restrict h1 = LinearMap.id := by
      ext ⟨v, hv⟩; rfl
    rw [LinearMap.comp_id, htr_id, hrest_id, LinearMap.trace_id] at htr1
    exact Nat.cast_injective (R := ℂ) htr1.symm
  let b : Module.Basis (Fin d) ℂ (LinearMap.range T) := Module.finBasisOfFinrankEq ℂ _ hfr
  let f : LinearMap.range T ≃ₗ[ℂ] (Fin d → ℂ) := b.equivFun
  have hMg_comm : ∀ g : G, Matrix.toLin' (M g) ∘ₗ T = T ∘ₗ Matrix.toLin' (M g) := fun g => by
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hcomm g]
  have hMg_range : ∀ (g : G) (v : Fin n → ℂ), v ∈ LinearMap.range T →
      Matrix.toLin' (M g) v ∈ LinearMap.range T := by
    rintro g v ⟨x, rfl⟩
    refine ⟨Matrix.toLin' (M g) x, ?_⟩
    exact (LinearMap.congr_fun (hMg_comm g) x).symm
  let ρ : Representation ℂ G (Fin d → ℂ) :=
    { toFun := fun g => f.conj ((Matrix.toLin' (M g)).restrict (hMg_range g))
      map_one' := by
        apply LinearMap.ext; intro v
        simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, Module.End.one_apply,
          LinearEquiv.coe_coe]
        have h1 : (Matrix.toLin' (M 1)).restrict (hMg_range 1) = LinearMap.id := by
          ext ⟨u, hu⟩; simp [map_one]
        rw [h1, LinearMap.id_apply, f.apply_symm_apply]
      map_mul' := fun g h => by
        apply LinearMap.ext; intro v
        simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, Module.End.mul_apply,
          LinearEquiv.coe_coe]
        have hmul : (Matrix.toLin' (M (g * h))).restrict (hMg_range (g * h)) =
            ((Matrix.toLin' (M g)).restrict (hMg_range g)) ∘ₗ
            ((Matrix.toLin' (M h)).restrict (hMg_range h)) := by
          ext ⟨u, hu⟩
          simp [map_mul, Matrix.toLin'_mul]
        rw [hmul, LinearMap.comp_apply, f.symm_apply_apply] }
  refine ⟨ρ, fun g => ?_⟩
  obtain ⟨hAg, htrg⟩ := htrace_block (Matrix.toLin' (M g)) (hMg_comm g)
  have hchar : ρ.character g = LinearMap.trace ℂ (LinearMap.range T) ((Matrix.toLin' (M g)).restrict hAg) := by
    change LinearMap.trace ℂ (Fin d → ℂ) (f.conj ((Matrix.toLin' (M g)).restrict (hMg_range g))) = _
    exact LinearMap.trace_conj' ((Matrix.toLin' (M g)).restrict (hMg_range g)) f
  rw [hchar, ← htrg, ← Matrix.toLin'_mul, trace_toLin'_eq]

-- Golden ratio constants in ℂ
private noncomputable def s5 : ℂ := ((Real.sqrt 5 : ℝ) : ℂ)
private noncomputable def phiC : ℂ := (1 + s5) / 2
private noncomputable def phiBarC : ℂ := (1 - s5) / 2

private lemma s5_sq : s5 ^ 2 = 5 := by
  simp only [s5, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

private lemma s5_ne_zero : s5 ≠ 0 := by
  intro h
  have h2 := s5_sq
  rw [h] at h2
  norm_num at h2

private noncomputable def Z6C : Matrix (Fin 6) (Fin 6) ℂ := Z6Int.map (Int.castRingHom ℂ)

private lemma Z6Int_sq_entry : ∀ i j : Fin 6,
    (Z6Int * Z6Int) i j = 4 * Z6Int i j + (if i = j then (16 : ℤ) else 0) := by
  decide

private lemma Z6C_sq : Z6C * Z6C = (4 : ℂ) • Z6C + (16 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  ext i j
  have hmul : (Z6C * Z6C) i j = ((Z6Int * Z6Int) i j : ℂ) := by
    have hm : (Z6Int * Z6Int).map (Int.castRingHom ℂ) = Z6C * Z6C := Matrix.map_mul
    rw [← hm]; rfl
  rw [hmul, Z6Int_sq_entry i j]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  split_ifs <;> simp [Z6C]

private lemma Z6C_comm (g : A5) : castMatHom mat6A5 g * Z6C = Z6C * castMatHom mat6A5 g := by
  have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℤ => M.map (Int.castRingHom ℂ)) (Z6Int_comm g)
  have hL : (mat6A5 g * Z6Int).map (Int.castRingHom ℂ) = castMatHom mat6A5 g * Z6C := Matrix.map_mul
  have hR : (Z6Int * mat6A5 g).map (Int.castRingHom ℂ) = Z6C * castMatHom mat6A5 g := Matrix.map_mul
  rw [hL, hR] at h
  exact h

private noncomputable def PaMat : Matrix (Fin 6) (Fin 6) ℂ :=
  (1 / (4 * s5)) • (Z6C - (4 * phiBarC) • (1 : Matrix (Fin 6) (Fin 6) ℂ))

private noncomputable def PbMat : Matrix (Fin 6) (Fin 6) ℂ :=
  (1 / (4 * s5)) • ((4 * phiC) • (1 : Matrix (Fin 6) (Fin 6) ℂ) - Z6C)

private lemma PaMat_idem : PaMat * PaMat = PaMat := by
  have hs := s5_sq
  have hne := s5_ne_zero
  unfold PaMat phiBarC
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Z6C_sq, Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  field_simp [hne]
  linear_combination -16 * (if i = j then (1 : ℂ) else 0) * hs

private lemma PbMat_idem : PbMat * PbMat = PbMat := by
  have hs := s5_sq
  have hne := s5_ne_zero
  unfold PbMat phiC
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Z6C_sq, Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  field_simp [hne]
  linear_combination -16 * (if i = j then (1 : ℂ) else 0) * hs

private lemma PaMat_comm (g : A5) : castMatHom mat6A5 g * PaMat = PaMat * castMatHom mat6A5 g := by
  unfold PaMat
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Z6C_comm g,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

private lemma PbMat_comm (g : A5) : castMatHom mat6A5 g * PbMat = PbMat * castMatHom mat6A5 g := by
  unfold PbMat
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Z6C_comm g,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

private lemma PaMat_trace : PaMat.trace = 3 := by
  have hne := s5_ne_zero
  have htrZ : Z6C.trace = 12 := by
    have : Z6C.trace = (Z6Int.trace : ℂ) := by simp [Z6C, Matrix.trace]
    rw [this, Z6Int_traces.1]; norm_num
  unfold PaMat phiBarC
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, htrZ, Matrix.trace_one, Fintype.card_fin]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  field_simp [hne]
  ring

private lemma PbMat_trace : PbMat.trace = 3 := by
  have hne := s5_ne_zero
  have htrZ : Z6C.trace = 12 := by
    have : Z6C.trace = (Z6Int.trace : ℂ) := by simp [Z6C, Matrix.trace]
    rw [this, Z6Int_traces.1]; norm_num
  unfold PbMat phiC
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, htrZ, Matrix.trace_one, Fintype.card_fin]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  field_simp [hne]
  ring

private noncomputable def rho3aA5 : Representation ℂ A5 (Fin 3 → ℂ) :=
  Classical.choose (idempotent_trace_range_and_subrep (castMatHom mat6A5) PaMat PaMat_idem PaMat_comm PaMat_trace)

private lemma rho3aA5_char_eq (g : A5) : rho3aA5.character g = (PaMat * castMatHom mat6A5 g).trace :=
  Classical.choose_spec (idempotent_trace_range_and_subrep (castMatHom mat6A5) PaMat PaMat_idem PaMat_comm PaMat_trace) g

private noncomputable def rho3bA5 : Representation ℂ A5 (Fin 3 → ℂ) :=
  Classical.choose (idempotent_trace_range_and_subrep (castMatHom mat6A5) PbMat PbMat_idem PbMat_comm PbMat_trace)

private lemma rho3bA5_char_eq (g : A5) : rho3bA5.character g = (PbMat * castMatHom mat6A5 g).trace :=
  Classical.choose_spec (idempotent_trace_range_and_subrep (castMatHom mat6A5) PbMat PbMat_idem PbMat_comm PbMat_trace) g

private lemma trace_Pa_mul (g : A5) :
    (PaMat * castMatHom mat6A5 g).trace =
      (1 / (4 * s5)) * (((Z6Int * mat6T5 (toT5 g)).trace : ℂ) - 4 * phiBarC * ((mat6T5 (toT5 g)).trace : ℂ)) := by
  unfold PaMat
  rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul]
  have h1 : (Z6C * castMatHom mat6A5 g).trace = ((Z6Int * mat6A5 g).trace : ℂ) := by
    have : Z6C * castMatHom mat6A5 g = (Z6Int * mat6A5 g).map (Int.castRingHom ℂ) := Matrix.map_mul.symm
    rw [this]; simp [Matrix.trace]
  rw [h1, castMatHom_trace, mat6A5_eq_mat6T5]
  simp only [smul_eq_mul]

private lemma trace_Pb_mul (g : A5) :
    (PbMat * castMatHom mat6A5 g).trace =
      (1 / (4 * s5)) * (4 * phiC * ((mat6T5 (toT5 g)).trace : ℂ) - ((Z6Int * mat6T5 (toT5 g)).trace : ℂ)) := by
  unfold PbMat
  rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul]
  have h1 : (Z6C * castMatHom mat6A5 g).trace = ((Z6Int * mat6A5 g).trace : ℂ) := by
    have : Z6C * castMatHom mat6A5 g = (Z6Int * mat6A5 g).map (Int.castRingHom ℂ) := Matrix.map_mul.symm
    rw [this]; simp [Matrix.trace]
  rw [h1, castMatHom_trace, mat6A5_eq_mat6T5]
  simp only [smul_eq_mul]

private lemma rho3aA5_char_reps :
    rho3aA5.character r0 = 3 ∧ rho3aA5.character r1 = -1 ∧ rho3aA5.character r2 = 0 ∧
      rho3aA5.character r3 = phiC ∧ rho3aA5.character r4 = phiBarC := by
  have hs := s5_sq
  have hne := s5_ne_zero
  rcases toT5_gens with ⟨h0, h1, _, _, h2, h3, h4⟩
  rcases Z6Int_traces with ⟨_, t0, z0, t1, z1, t2, z2, t3, z3, t4, z4⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [rho3aA5_char_eq, trace_Pa_mul, h0, t0, z0]; unfold phiBarC; field_simp [hne]; ring
  · rw [rho3aA5_char_eq, trace_Pa_mul, h1, t1, z1]; unfold phiBarC; field_simp [hne]; ring
  · rw [rho3aA5_char_eq, trace_Pa_mul, h2, t2, z2]; unfold phiBarC; field_simp [hne]; ring
  · rw [rho3aA5_char_eq, trace_Pa_mul, h3, t3, z3]; unfold phiC phiBarC; field_simp [hne]; linear_combination -4 * hs
  · rw [rho3aA5_char_eq, trace_Pa_mul, h4, t4, z4]; unfold phiBarC; field_simp [hne]; linear_combination 4 * hs

private lemma rho3bA5_char_reps :
    rho3bA5.character r0 = 3 ∧ rho3bA5.character r1 = -1 ∧ rho3bA5.character r2 = 0 ∧
      rho3bA5.character r3 = phiBarC ∧ rho3bA5.character r4 = phiC := by
  have hs := s5_sq
  have hne := s5_ne_zero
  rcases toT5_gens with ⟨h0, h1, _, _, h2, h3, h4⟩
  rcases Z6Int_traces with ⟨_, t0, z0, t1, z1, t2, z2, t3, z3, t4, z4⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [rho3bA5_char_eq, trace_Pb_mul, h0, t0, z0]; unfold phiC; field_simp [hne]; ring
  · rw [rho3bA5_char_eq, trace_Pb_mul, h1, t1, z1]; unfold phiC; field_simp [hne]; ring
  · rw [rho3bA5_char_eq, trace_Pb_mul, h2, t2, z2]; unfold phiC; field_simp [hne]; ring
  · rw [rho3bA5_char_eq, trace_Pb_mul, h3, t3, z3]; unfold phiC phiBarC; field_simp [hne]; linear_combination 4 * hs
  · rw [rho3bA5_char_eq, trace_Pb_mul, h4, t4, z4]; unfold phiC; field_simp [hne]; linear_combination -4 * hs

private noncomputable def chi3aA5 : IrreducibleCharacter A5 where
  degree := 3
  positive := by decide
  values := rho3aA5.character
  realized := ⟨rho3aA5, isIrreducible_of_char_norm_one (by decide) rho3aA5 (by
    rw [char_norm_A5_of_reps, nat_card_A5]
    rcases rho3aA5_char_reps with ⟨c0, c1, c2, c3, c4⟩
    rw [c0, c1, c2, c3, c4]
    have hs := s5_sq
    unfold phiC phiBarC
    linear_combination 6 * hs), rfl⟩

private noncomputable def chi3bA5 : IrreducibleCharacter A5 where
  degree := 3
  positive := by decide
  values := rho3bA5.character
  realized := ⟨rho3bA5, isIrreducible_of_char_norm_one (by decide) rho3bA5 (by
    rw [char_norm_A5_of_reps, nat_card_A5]
    rcases rho3bA5_char_reps with ⟨c0, c1, c2, c3, c4⟩
    rw [c0, c1, c2, c3, c4]
    have hs := s5_sq
    unfold phiC phiBarC
    linear_combination 6 * hs), rfl⟩

private noncomputable def allCharsA5 : Fin 5 → IrreducibleCharacter A5
  | 0 => chi1A5
  | 1 => chi3aA5
  | 2 => chi3bA5
  | 3 => chi4A5
  | 4 => chi5A5

private lemma allCharsA5_injective : Function.Injective (fun i => (allCharsA5 i).values) := by
  have hphi_ne : phiC ≠ phiBarC := by
    intro h
    have : s5 = 0 := by unfold phiC phiBarC at h; linear_combination h
    exact s5_ne_zero this
  have hdeg : ∀ i : Fin 5, (allCharsA5 i).values r0 = (![(1 : ℂ), 3, 3, 4, 5] : Fin 5 → ℂ) i := by
    intro i; fin_cases i
    · exact rho1A5_char r0
    · exact rho3aA5_char_reps.1
    · exact rho3bA5_char_reps.1
    · exact rho4A5_char_reps.1
    · exact rho5A5_char_reps.1
  intro i j hij
  have h0 : (allCharsA5 i).values r0 = (allCharsA5 j).values r0 := congrFun hij r0
  rw [hdeg i, hdeg j] at h0
  have h3 : (allCharsA5 i).values r3 = (allCharsA5 j).values r3 := congrFun hij r3
  have h3a : chi3aA5.values r3 = phiC := rho3aA5_char_reps.2.2.2.1
  have h3b : chi3bA5.values r3 = phiBarC := rho3bA5_char_reps.2.2.2.1
  fin_cases i <;> fin_cases j <;> dsimp only [allCharsA5] at h0 h3 ⊢
  all_goals first
    | rfl
    | (norm_num at h0; done)
    | exact False.elim (hphi_ne (h3a.symm.trans (h3.trans h3b)))
    | exact False.elim (hphi_ne (h3a.symm.trans (h3.symm.trans h3b)))

private theorem irrep_A5_complete (χ : IrreducibleCharacter A5) : ∃ i : Fin 5, χ = allCharsA5 i :=
  irrep_eq_one_of_complete_list repsA5 clsA5 clsA5_conj inv_conj_A5 allCharsA5 allCharsA5_injective χ

-- ===== DadePart3B =====


open OMA.S_wp_dade_s_conjecture
open scoped BigOperators Matrix

-- =====================================================================
-- Section 1: Algebraic integer congruence lemmas for Congruent P
-- =====================================================================

private lemma congruent_refl (P : Ideal AlgebraicIntegers) (x : ℂ) : Congruent P x x :=
  ⟨0, P.zero_mem, by simp⟩

private lemma congruent_symm {P : Ideal AlgebraicIntegers} {x y : ℂ} (h : Congruent P x y) :
    Congruent P y x := by
  rcases h with ⟨a, ha, hval⟩
  refine ⟨-a, P.neg_mem ha, ?_⟩
  simp [hval]

private lemma congruent_trans {P : Ideal AlgebraicIntegers} {x y z : ℂ}
    (h1 : Congruent P x y) (h2 : Congruent P y z) : Congruent P x z := by
  rcases h1 with ⟨a, ha, haval⟩
  rcases h2 with ⟨b, hb, hbval⟩
  refine ⟨a + b, P.add_mem ha hb, ?_⟩
  simp [haval, hbval]

private lemma congruent_of_int_mul {p : ℕ} {P : Ideal AlgebraicIntegers}
    (hpP : (p : AlgebraicIntegers) ∈ P) {x y : ℂ} (k : ℤ)
    (h : x - y = (p : ℂ) * (k : ℂ)) : Congruent P x y := by
  refine ⟨(p : AlgebraicIntegers) * (k : AlgebraicIntegers), P.mul_mem_right _ hpP, ?_⟩
  simp [h]

private lemma not_congruent_of_int_coprime {p : ℕ} (hp : p.Prime) {P : Ideal AlgebraicIntegers}
    (hmax : P.IsMaximal) (hpP : (p : AlgebraicIntegers) ∈ P)
    {x y : ℂ} (n : ℤ) (h : x - y = (n : ℂ)) (hndvd : ¬ (p : ℤ) ∣ n) :
    ¬ Congruent P x y := by
  rintro ⟨a, haP, haval⟩
  have ha_eq : a = (n : AlgebraicIntegers) := by
    apply Subtype.ext
    rw [haval, h]
    simp
  rw [ha_eq] at haP
  have hcop : Nat.Coprime p n.natAbs := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    apply hndvd
    exact Int.natCast_dvd.mpr hd
  have hgcd : (Int.gcd (p : ℤ) n : ℤ) = 1 := by
    have : Int.gcd (p : ℤ) n = 1 := by
      simpa [Int.gcd] using hcop
    exact_mod_cast this
  have hbez := Int.gcd_eq_gcd_ab (p : ℤ) n
  rw [hgcd] at hbez
  have h1mem : (1 : AlgebraicIntegers) ∈ P := by
    have h1eq : (1 : AlgebraicIntegers) =
        (p : AlgebraicIntegers) * (Int.gcdA (p : ℤ) n : AlgebraicIntegers) +
        (n : AlgebraicIntegers) * (Int.gcdB (p : ℤ) n : AlgebraicIntegers) := by
      apply Subtype.ext
      change (1 : ℂ) = (p : ℂ) * (Int.gcdA (p : ℤ) n : ℂ) + (n : ℂ) * (Int.gcdB (p : ℤ) n : ℂ)
      exact_mod_cast hbez
    rw [h1eq]
    exact P.add_mem (P.mul_mem_right _ hpP) (P.mul_mem_right _ haP)
  exact hmax.ne_top (Ideal.eq_top_of_isUnit_mem P h1mem isUnit_one)

private lemma phiC_isIntegral : IsIntegral ℤ phiC := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X - 1, ?_, ?_⟩
  · have hm : (Polynomial.X ^ 2 - (Polynomial.X + 1) : Polynomial ℤ).Monic := by
      apply Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 2)
      have h1 : (Polynomial.X + 1 : Polynomial ℤ).degree ≤ 1 := by
        calc (Polynomial.X + 1 : Polynomial ℤ).degree
            ≤ max (Polynomial.X : Polynomial ℤ).degree (1 : Polynomial ℤ).degree :=
              Polynomial.degree_add_le _ _
          _ ≤ 1 := by simp [Polynomial.degree_X]
      calc (Polynomial.X + 1 : Polynomial ℤ).degree ≤ 1 := h1
        _ < (2 : WithBot ℕ) := by decide
        _ = (Polynomial.X ^ 2 : Polynomial ℤ).degree := by simp
    simpa [sub_sub] using hm
  · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
    have hs := s5_sq
    unfold phiC
    linear_combination (1 / 4 : ℂ) * hs

private lemma phiBarC_isIntegral : IsIntegral ℤ phiBarC := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X - 1, ?_, ?_⟩
  · have hm : (Polynomial.X ^ 2 - (Polynomial.X + 1) : Polynomial ℤ).Monic := by
      apply Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 2)
      have h1 : (Polynomial.X + 1 : Polynomial ℤ).degree ≤ 1 := by
        calc (Polynomial.X + 1 : Polynomial ℤ).degree
            ≤ max (Polynomial.X : Polynomial ℤ).degree (1 : Polynomial ℤ).degree :=
              Polynomial.degree_add_le _ _
          _ ≤ 1 := by simp [Polynomial.degree_X]
      calc (Polynomial.X + 1 : Polynomial ℤ).degree ≤ 1 := h1
        _ < (2 : WithBot ℕ) := by decide
        _ = (Polynomial.X ^ 2 : Polynomial ℤ).degree := by simp
    simpa [sub_sub] using hm
  · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
    have hs := s5_sq
    unfold phiBarC
    linear_combination (1 / 4 : ℂ) * hs

private noncomputable def phiAlg : AlgebraicIntegers := ⟨phiC, phiC_isIntegral⟩
private noncomputable def phiBarAlg : AlgebraicIntegers := ⟨phiBarC, phiBarC_isIntegral⟩

private lemma phiAlg_sub_three_mem {P : Ideal AlgebraicIntegers} (hmax : P.IsMaximal)
    (h5P : ((5 : ℕ) : AlgebraicIntegers) ∈ P) : phiAlg - 3 ∈ P := by
  have hsq : (phiAlg - 3) * (phiAlg - 3) ∈ P := by
    have heq : (phiAlg - 3) * (phiAlg - 3) = ((5 : ℕ) : AlgebraicIntegers) * (2 - phiAlg) := by
      apply Subtype.ext
      change (phiC - 3) * (phiC - 3) = (5 : ℂ) * (2 - phiC)
      have hs := s5_sq
      unfold phiC
      linear_combination (1 / 4 : ℂ) * hs
    rw [heq]
    exact P.mul_mem_right _ h5P
  exact (hmax.isPrime.mem_or_mem hsq).elim id id

private lemma phiBarAlg_sub_three_mem {P : Ideal AlgebraicIntegers} (hmax : P.IsMaximal)
    (h5P : ((5 : ℕ) : AlgebraicIntegers) ∈ P) : phiBarAlg - 3 ∈ P := by
  have hsq : (phiBarAlg - 3) * (phiBarAlg - 3) ∈ P := by
    have heq : (phiBarAlg - 3) * (phiBarAlg - 3) =
        ((5 : ℕ) : AlgebraicIntegers) * (2 - phiBarAlg) := by
      apply Subtype.ext
      change (phiBarC - 3) * (phiBarC - 3) = (5 : ℂ) * (2 - phiBarC)
      have hs := s5_sq
      unfold phiBarC
      linear_combination (1 / 4 : ℂ) * hs
    rw [heq]
    exact P.mul_mem_right _ h5P
  exact (hmax.isPrime.mem_or_mem hsq).elim id id

private lemma congruent_of_phi_lin {P : Ideal AlgebraicIntegers} (hmax : P.IsMaximal)
    (h5P : ((5 : ℕ) : AlgebraicIntegers) ∈ P) {x y : ℂ} (c1 c2 k : ℤ)
    (h : x - y = (c1 : ℂ) * (phiC - 3) + (c2 : ℂ) * (phiBarC - 3) + 5 * (k : ℂ)) :
    Congruent P x y := by
  have h1 : (c1 : AlgebraicIntegers) * (phiAlg - 3) ∈ P :=
    P.mul_mem_left _ (phiAlg_sub_three_mem hmax h5P)
  have h2 : (c2 : AlgebraicIntegers) * (phiBarAlg - 3) ∈ P :=
    P.mul_mem_left _ (phiBarAlg_sub_three_mem hmax h5P)
  have h3 : ((5 : ℕ) : AlgebraicIntegers) * (k : AlgebraicIntegers) ∈ P :=
    P.mul_mem_right _ h5P
  refine ⟨(c1 : AlgebraicIntegers) * (phiAlg - 3) + (c2 : AlgebraicIntegers) * (phiBarAlg - 3) +
      ((5 : ℕ) : AlgebraicIntegers) * (k : AlgebraicIntegers),
    P.add_mem (P.add_mem h1 h2) h3, ?_⟩
  change (c1 : ℂ) * (phiC - 3) + (c2 : ℂ) * (phiBarC - 3) + (5 : ℂ) * (k : ℂ) = x - y
  exact h.symm

-- =====================================================================
-- Section 2: Central values and SameBlock classification for A5
-- =====================================================================

private lemma repOfMatrixHom_char_eq {G : Type*} [Group G] {d : ℕ}
    (M : G →* Matrix (Fin d) (Fin d) ℂ) (g : G) :
    (repOfMatrixHom M).character g = (M g).trace := by
  unfold repOfMatrixHom Representation.character
  exact trace_toLin'_eq (M g)

private lemma rep_char_conj_eq {G : Type*} [Group G] {d : ℕ}
    (ρ : Representation ℂ G (Fin d → ℂ)) {g h : G} (hc : IsConj g h) :
    ρ.character h = ρ.character g := by
  rcases hc with ⟨u, hu⟩
  have hEq : h = (u : G) * g * (u : G)⁻¹ := by
    have : (u : G) * g = h * (u : G) := hu
    calc h = h * (u : G) * (u : G)⁻¹ := by group
      _ = (u : G) * g * (u : G)⁻¹ := by rw [this]
  rw [hEq]
  unfold Representation.character
  rw [ρ.map_mul, ρ.map_mul, LinearMap.trace_mul_comm, ← ρ.map_mul, ← ρ.map_mul]
  have hcancel : (u : G)⁻¹ * ((u : G) * g) = g := by group
  rw [hcancel]

private lemma centralValue_conj_eq {G : Type*} [Group G] (χ : IrreducibleCharacter G) {g h : G}
    (hc : IsConj g h) : centralValue χ g = centralValue χ h := by
  unfold centralValue
  rw [irrep_values_conj χ hc]
  have hcard : Nat.card {x : G // IsConj g x} = Nat.card {x : G // IsConj h x} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => ⟨fun hx => hc.symm.trans hx, fun hx => hc.trans hx⟩)
  rw [hcard]

private lemma restrictedCentralValue_conj_eq {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (φ : IrreducibleCharacter H) {g h : G} (hc : IsConj g h) :
    restrictedCentralValue H φ g = restrictedCentralValue H φ h := by
  classical
  unfold restrictedCentralValue
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have hiff : IsConj g (x : G) ↔ IsConj h (x : G) :=
    ⟨fun hx => hc.symm.trans hx, fun hx => hc.trans hx⟩
  simp_rw [hiff]

private lemma sameBlock_A5_iff_reps (P : Ideal AlgebraicIntegers) (θ χ : IrreducibleCharacter A5) :
    SameBlock P θ χ ↔ ∀ j : Fin 5, Congruent P (centralValue θ (repsA5 j)) (centralValue χ (repsA5 j)) := by
  constructor
  · intro h j; exact h (repsA5 j)
  · intro h g
    have hc : IsConj (repsA5 (clsA5 g)) g := clsA5_conj g
    rw [← centralValue_conj_eq θ hc, ← centralValue_conj_eq χ hc]
    exact h (clsA5 g)

private lemma inducesToBlock_A5_iff_reps (P : Ideal AlgebraicIntegers) (H : Subgroup A5)
    (φ : IrreducibleCharacter H) (χ : IrreducibleCharacter A5) :
    InducesToBlock P H φ χ ↔
      ∀ j : Fin 5, Congruent P (restrictedCentralValue H φ (repsA5 j)) (centralValue χ (repsA5 j)) := by
  constructor
  · intro h j; exact h (repsA5 j)
  · intro h g
    have hc : IsConj (repsA5 (clsA5 g)) g := clsA5_conj g
    rw [← restrictedCentralValue_conj_eq H φ hc, ← centralValue_conj_eq χ hc]
    exact h (clsA5 g)

private lemma centralValue_A5_reps (χ : IrreducibleCharacter A5) (j : Fin 5) :
    centralValue χ (repsA5 j) =
      ((![1, 15, 20, 12, 12] : Fin 5 → ℕ) j : ℂ) * χ.values (repsA5 j) / (χ.degree : ℂ) := by
  unfold centralValue
  rw [card_conjClass_A5 j]

private lemma centralValue_chi1A5 :
    centralValue chi1A5 r0 = 1 ∧ centralValue chi1A5 r1 = 15 ∧ centralValue chi1A5 r2 = 20 ∧
    centralValue chi1A5 r3 = 12 ∧ centralValue chi1A5 r4 = 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change centralValue chi1A5 (repsA5 0) = 1
    rw [centralValue_A5_reps]
    simp only [chi1A5, repsA5, Matrix.cons_val_zero, rho1A5_char]; norm_num
  · change centralValue chi1A5 (repsA5 1) = 15
    rw [centralValue_A5_reps]
    simp only [chi1A5, repsA5, Matrix.cons_val_one, Matrix.cons_val_zero, rho1A5_char]; norm_num
  · change centralValue chi1A5 (repsA5 2) = 20
    rw [centralValue_A5_reps]
    simp only [chi1A5, repsA5, Matrix.cons_val, rho1A5_char]; norm_num
  · change centralValue chi1A5 (repsA5 3) = 12
    rw [centralValue_A5_reps]
    simp only [chi1A5, repsA5, Matrix.cons_val, rho1A5_char]; norm_num
  · change centralValue chi1A5 (repsA5 4) = 12
    rw [centralValue_A5_reps]
    simp only [chi1A5, repsA5, Matrix.cons_val, rho1A5_char]; norm_num

private lemma centralValue_chi3aA5 :
    centralValue chi3aA5 r0 = 1 ∧ centralValue chi3aA5 r1 = -5 ∧ centralValue chi3aA5 r2 = 0 ∧
    centralValue chi3aA5 r3 = 4 * phiC ∧ centralValue chi3aA5 r4 = 4 * phiBarC := by
  rcases rho3aA5_char_reps with ⟨c0, c1, c2, c3, c4⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change centralValue chi3aA5 (repsA5 0) = 1
    rw [centralValue_A5_reps]
    simp only [chi3aA5, repsA5, Matrix.cons_val_zero, c0]; norm_num
  · change centralValue chi3aA5 (repsA5 1) = -5
    rw [centralValue_A5_reps]
    simp only [chi3aA5, repsA5, Matrix.cons_val_one, Matrix.cons_val_zero, c1]; norm_num
  · change centralValue chi3aA5 (repsA5 2) = 0
    rw [centralValue_A5_reps]
    simp only [chi3aA5, repsA5, Matrix.cons_val, c2]; norm_num
  · change centralValue chi3aA5 (repsA5 3) = 4 * phiC
    rw [centralValue_A5_reps]
    simp only [chi3aA5, repsA5, Matrix.cons_val, Nat.cast_ofNat, c3]; ring
  · change centralValue chi3aA5 (repsA5 4) = 4 * phiBarC
    rw [centralValue_A5_reps]
    simp only [chi3aA5, repsA5, Matrix.cons_val, Nat.cast_ofNat, c4]; ring

private lemma centralValue_chi3bA5 :
    centralValue chi3bA5 r0 = 1 ∧ centralValue chi3bA5 r1 = -5 ∧ centralValue chi3bA5 r2 = 0 ∧
    centralValue chi3bA5 r3 = 4 * phiBarC ∧ centralValue chi3bA5 r4 = 4 * phiC := by
  rcases rho3bA5_char_reps with ⟨c0, c1, c2, c3, c4⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change centralValue chi3bA5 (repsA5 0) = 1
    rw [centralValue_A5_reps]
    simp only [chi3bA5, repsA5, Matrix.cons_val_zero, c0]; norm_num
  · change centralValue chi3bA5 (repsA5 1) = -5
    rw [centralValue_A5_reps]
    simp only [chi3bA5, repsA5, Matrix.cons_val_one, Matrix.cons_val_zero, c1]; norm_num
  · change centralValue chi3bA5 (repsA5 2) = 0
    rw [centralValue_A5_reps]
    simp only [chi3bA5, repsA5, Matrix.cons_val, c2]; norm_num
  · change centralValue chi3bA5 (repsA5 3) = 4 * phiBarC
    rw [centralValue_A5_reps]
    simp only [chi3bA5, repsA5, Matrix.cons_val, Nat.cast_ofNat, c3]; ring
  · change centralValue chi3bA5 (repsA5 4) = 4 * phiC
    rw [centralValue_A5_reps]
    simp only [chi3bA5, repsA5, Matrix.cons_val, Nat.cast_ofNat, c4]; ring

private lemma centralValue_chi4A5 :
    centralValue chi4A5 r0 = 1 ∧ centralValue chi4A5 r1 = 0 ∧ centralValue chi4A5 r2 = 5 ∧
    centralValue chi4A5 r3 = -3 ∧ centralValue chi4A5 r4 = -3 := by
  rcases rho4A5_char_reps with ⟨c0, c1, c2, c3, c4⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change centralValue chi4A5 (repsA5 0) = 1
    rw [centralValue_A5_reps]
    simp only [chi4A5, repsA5, Matrix.cons_val_zero, c0]; norm_num
  · change centralValue chi4A5 (repsA5 1) = 0
    rw [centralValue_A5_reps]
    simp only [chi4A5, repsA5, Matrix.cons_val_one, Matrix.cons_val_zero, c1]; norm_num
  · change centralValue chi4A5 (repsA5 2) = 5
    rw [centralValue_A5_reps]
    simp only [chi4A5, repsA5, Matrix.cons_val, c2]; norm_num
  · change centralValue chi4A5 (repsA5 3) = -3
    rw [centralValue_A5_reps]
    simp only [chi4A5, repsA5, Matrix.cons_val, c3]; norm_num
  · change centralValue chi4A5 (repsA5 4) = -3
    rw [centralValue_A5_reps]
    simp only [chi4A5, repsA5, Matrix.cons_val, c4]; norm_num

private lemma centralValue_chi5A5 :
    centralValue chi5A5 r0 = 1 ∧ centralValue chi5A5 r1 = 3 ∧ centralValue chi5A5 r2 = -4 ∧
    centralValue chi5A5 r3 = 0 ∧ centralValue chi5A5 r4 = 0 := by
  rcases rho5A5_char_reps with ⟨c0, c1, c2, c3, c4⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change centralValue chi5A5 (repsA5 0) = 1
    rw [centralValue_A5_reps]
    simp only [chi5A5, repsA5, Matrix.cons_val_zero, c0]; norm_num
  · change centralValue chi5A5 (repsA5 1) = 3
    rw [centralValue_A5_reps]
    simp only [chi5A5, repsA5, Matrix.cons_val_one, Matrix.cons_val_zero, c1]; norm_num
  · change centralValue chi5A5 (repsA5 2) = -4
    rw [centralValue_A5_reps]
    simp only [chi5A5, repsA5, Matrix.cons_val, c2]; norm_num
  · change centralValue chi5A5 (repsA5 3) = 0
    rw [centralValue_A5_reps]
    simp only [chi5A5, repsA5, Matrix.cons_val, c3]; norm_num
  · change centralValue chi5A5 (repsA5 4) = 0
    rw [centralValue_A5_reps]
    simp only [chi5A5, repsA5, Matrix.cons_val, c4]; norm_num

private lemma sameBlock_symm {G : Type*} [Group G] {P : Ideal AlgebraicIntegers}
    {χ ψ : IrreducibleCharacter G} (h : SameBlock P χ ψ) : SameBlock P ψ χ :=
  fun g => congruent_symm (h g)

private lemma sameBlock_trans {G : Type*} [Group G] {P : Ideal AlgebraicIntegers}
    {χ ψ θ : IrreducibleCharacter G} (h1 : SameBlock P χ ψ) (h2 : SameBlock P ψ θ) :
    SameBlock P χ θ :=
  fun g => congruent_trans (h1 g) (h2 g)

private lemma sameBlock_p3_chi4_chi1 {P : Ideal AlgebraicIntegers}
    (h3P : ((3 : ℕ) : AlgebraicIntegers) ∈ P) : SameBlock P chi4A5 chi1A5 := by
  rw [sameBlock_A5_iff_reps]
  rcases centralValue_chi1A5 with ⟨a0, a1, a2, a3, a4⟩
  rcases centralValue_chi4A5 with ⟨b0, b1, b2, b3, b4⟩
  intro j
  match j with
  | 0 => change Congruent P (centralValue chi4A5 r0) (centralValue chi1A5 r0); rw [b0, a0]; exact congruent_refl P 1
  | 1 => change Congruent P (centralValue chi4A5 r1) (centralValue chi1A5 r1); rw [b1, a1]; exact congruent_of_int_mul h3P (-5) (by norm_num)
  | 2 => change Congruent P (centralValue chi4A5 r2) (centralValue chi1A5 r2); rw [b2, a2]; exact congruent_of_int_mul h3P (-5) (by norm_num)
  | 3 => change Congruent P (centralValue chi4A5 r3) (centralValue chi1A5 r3); rw [b3, a3]; exact congruent_of_int_mul h3P (-5) (by norm_num)
  | 4 => change Congruent P (centralValue chi4A5 r4) (centralValue chi1A5 r4); rw [b4, a4]; exact congruent_of_int_mul h3P (-5) (by norm_num)

private lemma sameBlock_p3_chi5_chi1 {P : Ideal AlgebraicIntegers}
    (h3P : ((3 : ℕ) : AlgebraicIntegers) ∈ P) : SameBlock P chi5A5 chi1A5 := by
  rw [sameBlock_A5_iff_reps]
  rcases centralValue_chi1A5 with ⟨a0, a1, a2, a3, a4⟩
  rcases centralValue_chi5A5 with ⟨b0, b1, b2, b3, b4⟩
  intro j
  match j with
  | 0 => change Congruent P (centralValue chi5A5 r0) (centralValue chi1A5 r0); rw [b0, a0]; exact congruent_refl P 1
  | 1 => change Congruent P (centralValue chi5A5 r1) (centralValue chi1A5 r1); rw [b1, a1]; exact congruent_of_int_mul h3P (-4) (by norm_num)
  | 2 => change Congruent P (centralValue chi5A5 r2) (centralValue chi1A5 r2); rw [b2, a2]; exact congruent_of_int_mul h3P (-8) (by norm_num)
  | 3 => change Congruent P (centralValue chi5A5 r3) (centralValue chi1A5 r3); rw [b3, a3]; exact congruent_of_int_mul h3P (-4) (by norm_num)
  | 4 => change Congruent P (centralValue chi5A5 r4) (centralValue chi1A5 r4); rw [b4, a4]; exact congruent_of_int_mul h3P (-4) (by norm_num)

private lemma not_sameBlock_p3_chi3a_chi1 {P : Ideal AlgebraicIntegers} (hmax : P.IsMaximal)
    (h3P : ((3 : ℕ) : AlgebraicIntegers) ∈ P) : ¬ SameBlock P chi3aA5 chi1A5 := by
  intro h
  have hr2 := h r2
  rw [centralValue_chi3aA5.2.2.1, centralValue_chi1A5.2.2.1] at hr2
  exact not_congruent_of_int_coprime (by decide) hmax h3P (-20) (by norm_num) (by decide) hr2

private lemma not_sameBlock_p3_chi3b_chi1 {P : Ideal AlgebraicIntegers} (hmax : P.IsMaximal)
    (h3P : ((3 : ℕ) : AlgebraicIntegers) ∈ P) : ¬ SameBlock P chi3bA5 chi1A5 := by
  intro h
  have hr2 := h r2
  rw [centralValue_chi3bA5.2.2.1, centralValue_chi1A5.2.2.1] at hr2
  exact not_congruent_of_int_coprime (by decide) hmax h3P (-20) (by norm_num) (by decide) hr2

private lemma sameBlock_p3_iff {P : Ideal AlgebraicIntegers} (hmax : P.IsMaximal)
    (h3P : ((3 : ℕ) : AlgebraicIntegers) ∈ P) (θ : IrreducibleCharacter A5) :
    SameBlock P θ chi1A5 ↔ θ = chi1A5 ∨ θ = chi4A5 ∨ θ = chi5A5 := by
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := irrep_A5_complete θ
    fin_cases i
    · exact Or.inl rfl
    · exact False.elim (not_sameBlock_p3_chi3a_chi1 hmax h3P h)
    · exact False.elim (not_sameBlock_p3_chi3b_chi1 hmax h3P h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact fun g => congruent_refl P _
    · exact sameBlock_p3_chi4_chi1 h3P
    · exact sameBlock_p3_chi5_chi1 h3P

private lemma card_sameBlock_p3 {P : Ideal AlgebraicIntegers} (hmax : P.IsMaximal)
    (h3P : ((3 : ℕ) : AlgebraicIntegers) ∈ P) :
    Nat.card {θ : IrreducibleCharacter A5 // SameBlock P θ chi1A5} = 3 := by
  have hinj : Function.Injective allCharsA5 := fun i j hij =>
    allCharsA5_injective (congrArg IrreducibleCharacter.values hij)
  let idx3 : Fin 3 → Fin 5 := ![0, 3, 4]
  have hidx3 : Function.Injective idx3 := by decide
  let f : Fin 3 → {θ : IrreducibleCharacter A5 // SameBlock P θ chi1A5} := fun i =>
    ⟨allCharsA5 (idx3 i), by
      match i with
      | 0 => exact (sameBlock_p3_iff hmax h3P _).mpr (Or.inl rfl)
      | 1 => exact (sameBlock_p3_iff hmax h3P _).mpr (Or.inr (Or.inl rfl))
      | 2 => exact (sameBlock_p3_iff hmax h3P _).mpr (Or.inr (Or.inr rfl))⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij => hidx3 (hinj (congrArg Subtype.val hij)), ?_⟩
    rintro ⟨θ, hθ⟩
    rcases (sameBlock_p3_iff hmax h3P θ).mp hθ with rfl | rfl | rfl
    · exact ⟨0, Subtype.ext rfl⟩
    · exact ⟨1, Subtype.ext rfl⟩
    · exact ⟨2, Subtype.ext rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij)]
  simp

private lemma sameBlock_p5_chi3a_chi1 {P : Ideal AlgebraicIntegers} (hmax : P.IsMaximal)
    (h5P : ((5 : ℕ) : AlgebraicIntegers) ∈ P) : SameBlock P chi3aA5 chi1A5 := by
  rw [sameBlock_A5_iff_reps]
  rcases centralValue_chi1A5 with ⟨a0, a1, a2, a3, a4⟩
  rcases centralValue_chi3aA5 with ⟨b0, b1, b2, b3, b4⟩
  intro j
  match j with
  | 0 => change Congruent P (centralValue chi3aA5 r0) (centralValue chi1A5 r0); rw [b0, a0]; exact congruent_refl P 1
  | 1 => change Congruent P (centralValue chi3aA5 r1) (centralValue chi1A5 r1); rw [b1, a1]; exact congruent_of_int_mul h5P (-4) (by norm_num)
  | 2 => change Congruent P (centralValue chi3aA5 r2) (centralValue chi1A5 r2); rw [b2, a2]; exact congruent_of_int_mul h5P (-4) (by norm_num)
  | 3 => change Congruent P (centralValue chi3aA5 r3) (centralValue chi1A5 r3); rw [b3, a3]; exact congruent_of_phi_lin hmax h5P 4 0 0 (by push_cast; ring)
  | 4 => change Congruent P (centralValue chi3aA5 r4) (centralValue chi1A5 r4); rw [b4, a4]; exact congruent_of_phi_lin hmax h5P 0 4 0 (by push_cast; ring)

private lemma sameBlock_p5_chi3b_chi1 {P : Ideal AlgebraicIntegers} (hmax : P.IsMaximal)
    (h5P : ((5 : ℕ) : AlgebraicIntegers) ∈ P) : SameBlock P chi3bA5 chi1A5 := by
  rw [sameBlock_A5_iff_reps]
  rcases centralValue_chi1A5 with ⟨a0, a1, a2, a3, a4⟩
  rcases centralValue_chi3bA5 with ⟨b0, b1, b2, b3, b4⟩
  intro j
  match j with
  | 0 => change Congruent P (centralValue chi3bA5 r0) (centralValue chi1A5 r0); rw [b0, a0]; exact congruent_refl P 1
  | 1 => change Congruent P (centralValue chi3bA5 r1) (centralValue chi1A5 r1); rw [b1, a1]; exact congruent_of_int_mul h5P (-4) (by norm_num)
  | 2 => change Congruent P (centralValue chi3bA5 r2) (centralValue chi1A5 r2); rw [b2, a2]; exact congruent_of_int_mul h5P (-4) (by norm_num)
  | 3 => change Congruent P (centralValue chi3bA5 r3) (centralValue chi1A5 r3); rw [b3, a3]; exact congruent_of_phi_lin hmax h5P 0 4 0 (by push_cast; ring)
  | 4 => change Congruent P (centralValue chi3bA5 r4) (centralValue chi1A5 r4); rw [b4, a4]; exact congruent_of_phi_lin hmax h5P 4 0 0 (by push_cast; ring)

private lemma sameBlock_p5_chi4_chi1 {P : Ideal AlgebraicIntegers}
    (h5P : ((5 : ℕ) : AlgebraicIntegers) ∈ P) : SameBlock P chi4A5 chi1A5 := by
  rw [sameBlock_A5_iff_reps]
  rcases centralValue_chi1A5 with ⟨a0, a1, a2, a3, a4⟩
  rcases centralValue_chi4A5 with ⟨b0, b1, b2, b3, b4⟩
  intro j
  match j with
  | 0 => change Congruent P (centralValue chi4A5 r0) (centralValue chi1A5 r0); rw [b0, a0]; exact congruent_refl P 1
  | 1 => change Congruent P (centralValue chi4A5 r1) (centralValue chi1A5 r1); rw [b1, a1]; exact congruent_of_int_mul h5P (-3) (by norm_num)
  | 2 => change Congruent P (centralValue chi4A5 r2) (centralValue chi1A5 r2); rw [b2, a2]; exact congruent_of_int_mul h5P (-3) (by norm_num)
  | 3 => change Congruent P (centralValue chi4A5 r3) (centralValue chi1A5 r3); rw [b3, a3]; exact congruent_of_int_mul h5P (-3) (by norm_num)
  | 4 => change Congruent P (centralValue chi4A5 r4) (centralValue chi1A5 r4); rw [b4, a4]; exact congruent_of_int_mul h5P (-3) (by norm_num)

private lemma not_sameBlock_p5_chi5_chi1 {P : Ideal AlgebraicIntegers} (hmax : P.IsMaximal)
    (h5P : ((5 : ℕ) : AlgebraicIntegers) ∈ P) : ¬ SameBlock P chi5A5 chi1A5 := by
  intro h
  have hr3 := h r3
  rw [centralValue_chi5A5.2.2.2.1, centralValue_chi1A5.2.2.2.1] at hr3
  exact not_congruent_of_int_coprime (by decide) hmax h5P (-12) (by norm_num) (by decide) hr3

private lemma sameBlock_p5_iff {P : Ideal AlgebraicIntegers} (hmax : P.IsMaximal)
    (h5P : ((5 : ℕ) : AlgebraicIntegers) ∈ P) (θ : IrreducibleCharacter A5) :
    SameBlock P θ chi1A5 ↔ θ = chi1A5 ∨ θ = chi3aA5 ∨ θ = chi3bA5 ∨ θ = chi4A5 := by
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := irrep_A5_complete θ
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact False.elim (not_sameBlock_p5_chi5_chi1 hmax h5P h)
  · rintro (rfl | rfl | rfl | rfl)
    · exact fun g => congruent_refl P _
    · exact sameBlock_p5_chi3a_chi1 hmax h5P
    · exact sameBlock_p5_chi3b_chi1 hmax h5P
    · exact sameBlock_p5_chi4_chi1 h5P

private lemma card_sameBlock_p5 {P : Ideal AlgebraicIntegers} (hmax : P.IsMaximal)
    (h5P : ((5 : ℕ) : AlgebraicIntegers) ∈ P) :
    Nat.card {θ : IrreducibleCharacter A5 // SameBlock P θ chi1A5} = 4 := by
  have hinj : Function.Injective allCharsA5 := fun i j hij =>
    allCharsA5_injective (congrArg IrreducibleCharacter.values hij)
  let idx4 : Fin 4 → Fin 5 := ![0, 1, 2, 3]
  have hidx4 : Function.Injective idx4 := by decide
  let f : Fin 4 → {θ : IrreducibleCharacter A5 // SameBlock P θ chi1A5} := fun i =>
    ⟨allCharsA5 (idx4 i), by
      match i with
      | 0 => exact (sameBlock_p5_iff hmax h5P _).mpr (Or.inl rfl)
      | 1 => exact (sameBlock_p5_iff hmax h5P _).mpr (Or.inr (Or.inl rfl))
      | 2 => exact (sameBlock_p5_iff hmax h5P _).mpr (Or.inr (Or.inr (Or.inl rfl)))
      | 3 => exact (sameBlock_p5_iff hmax h5P _).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij => hidx4 (hinj (congrArg Subtype.val hij)), ?_⟩
    rintro ⟨θ, hθ⟩
    rcases (sameBlock_p5_iff hmax h5P θ).mp hθ with rfl | rfl | rfl | rfl
    · exact ⟨0, Subtype.ext rfl⟩
    · exact ⟨1, Subtype.ext rfl⟩
    · exact ⟨2, Subtype.ext rfl⟩
    · exact ⟨3, Subtype.ext rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij)]
  simp

-- =====================================================================
-- Section 3: Generic 2x2 dihedral companion representation
-- =====================================================================

private def dihR (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, -1], ![1, t]]
private def dihS (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, t], ![0, -1]]

private lemma dihS_sq (t : ℂ) : dihS t * dihS t = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [dihS]

private lemma dihR_mul_dihS_mul_dihR (t : ℂ) : dihR t * dihS t * dihR t = dihS t := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [dihR, dihS]

private lemma dihR_pow_three : dihR (-1) ^ 3 = 1 := by
  rw [pow_succ, pow_succ, pow_one]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [dihR]

private lemma dihR_pow_five {t : ℂ} (ht : t ^ 2 + t - 1 = 0) : dihR t ^ 5 = 1 := by
  let R2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-1, -t], ![t, -t]]
  let R4 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![t, 1], ![-1, 0]]
  have h2 : dihR t * dihR t = R2 := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [dihR, R2]
    linear_combination ht
  have h4 : R2 * R2 = R4 := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [R2, R4]
    · linear_combination -ht
    · linear_combination ht
    · linear_combination -ht
  have h5 : dihR t ^ 5 = (dihR t * dihR t) * (dihR t * dihR t) * dihR t := by
    simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
  rw [h5, h2, h4]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [dihR, R4]

private lemma dihS_mul_dihR_pow {n : ℕ} (hn : 1 ≤ n) {t : ℂ} (hRn : dihR t ^ n = 1) (k : ℕ) :
    dihS t * dihR t ^ k = dihR t ^ ((n - 1) * k) * dihS t := by
  have h1 : dihS t * dihR t = dihR t ^ (n - 1) * dihS t := by
    have hsplit : dihR t ^ (n - 1) * dihR t = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hn, hRn]
    calc dihS t * dihR t = (dihR t ^ (n - 1) * dihR t) * (dihS t * dihR t) := by rw [hsplit, one_mul]
      _ = dihR t ^ (n - 1) * (dihR t * dihS t * dihR t) := by simp [Matrix.mul_assoc]
      _ = dihR t ^ (n - 1) * dihS t := by rw [dihR_mul_dihS_mul_dihR]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ← pow_add,
      Nat.mul_succ]

private lemma dihR_pow_mod {n : ℕ} {t : ℂ} (hRn : dihR t ^ n = 1) (k : ℕ) :
    dihR t ^ k = dihR t ^ (k % n) := by
  conv_lhs => rw [← Nat.div_add_mod k n]
  rw [pow_add, pow_mul, hRn, one_pow, one_mul]

private def dihMat (t : ℂ) (b : Bool) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  dihR t ^ k * if b then dihS t else 1

private lemma dihMat_mul {n : ℕ} (hn : 1 ≤ n) {t : ℂ} (hRn : dihR t ^ n = 1)
    (b1 b2 : Bool) (k1 k2 : ℕ) :
    dihMat t b1 k1 * dihMat t b2 k2 =
      dihMat t (xor b1 b2) ((if b1 then (k1 + (n - 1) * k2) else (k1 + k2)) % n) := by
  cases b1 <;> cases b2 <;> simp only [dihMat, Bool.false_eq_true, ↓reduceIte, mul_one,
    Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true]
  · rw [← pow_add, dihR_pow_mod hRn]
  · rw [← Matrix.mul_assoc, ← pow_add, dihR_pow_mod hRn]
  · rw [Matrix.mul_assoc, dihS_mul_dihR_pow hn hRn k2, ← Matrix.mul_assoc, ← pow_add,
      dihR_pow_mod hRn]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (dihS t), dihS_mul_dihR_pow hn hRn k2,
      Matrix.mul_assoc (dihR t ^ ((n - 1) * k2)), dihS_sq, mul_one, ← pow_add,
      dihR_pow_mod hRn]

private lemma dihMat_traces (t : ℂ) :
    (dihMat t false 0).trace = 2 ∧
    (dihMat t false 1).trace = t ∧
    (dihMat t false 2).trace = t ^ 2 - 2 ∧
    (dihMat t true 0).trace = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [dihMat, Matrix.trace, Matrix.diag]
  · simp only [dihMat, pow_one, Bool.false_eq_true, ↓reduceIte, mul_one,
      Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    simp [dihR]
  · simp only [dihMat, pow_two, Bool.false_eq_true, ↓reduceIte,
      Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]
    simp [dihR]; ring
  · simp only [dihMat, pow_zero, ↓reduceIte, one_mul, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    simp [dihS]

-- =====================================================================
-- Section 4: Sylow 3-subgroup S3, normalizer H3 (~ D6), and 3-block count
-- =====================================================================

private def σ3 : A5 := mkA5 (Equiv.swap 0 1 * Equiv.swap 3 4) (by decide)
private def ts3 : T5 := (1, 0, 2, 4, 3)

private lemma toT5_σ3 : toT5 σ3 = ts3 := by
  simp only [toT5, σ3, mkA5, ts3]; decide

private lemma r2_pow_three : r2 ^ 3 = 1 := by
  apply toT5_injective
  rcases toT5_gens with ⟨h0, _, _, _, h2, _, _⟩
  rw [pow_succ, pow_succ, pow_one, toT5_mul, toT5_mul, h2]
  exact h0.symm ▸ (by decide : mulT5 (mulT5 t2 t2) t2 = t0)

private lemma orderOf_r2 : orderOf r2 = 3 := by
  have hdvd : orderOf r2 ∣ 3 := orderOf_dvd_of_pow_eq_one r2_pow_three
  have hne1 : r2 ≠ 1 := fun h => by
    have := congrArg toT5 h
    rw [toT5_gens.2.2.2.2.1] at this
    exact (by decide : t2 ≠ t0) (this.trans toT5_gens.1)
  have hpos : 0 < orderOf r2 := orderOf_pos r2
  have hgt1 : 1 < orderOf r2 := by
    by_contra hle
    have heq1 : orderOf r2 = 1 := by omega
    exact hne1 (orderOf_eq_one_iff.mp heq1)
  have hp3 : Nat.Prime 3 := by decide
  exact (hp3.eq_one_or_self_of_dvd _ hdvd).resolve_left (by omega)

private lemma mem_zpowers_r2_iff (g : A5) : g ∈ Subgroup.zpowers r2 ↔ toT5 g ∈ c3T5 := by
  constructor
  · rintro ⟨k, rfl⟩
    dsimp only
    have hmod : r2 ^ k = r2 ^ (k % 3).toNat := by
      have hrem : k = 3 * (k / 3) + k % 3 := (Int.mul_ediv_add_emod k 3).symm
      conv_lhs => rw [hrem]
      rw [zpow_add, zpow_mul, show r2 ^ (3 : ℤ) = 1 from by exact_mod_cast r2_pow_three,
        one_zpow, one_mul]
      have hnn : 0 ≤ k % 3 := Int.emod_nonneg k (by decide)
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    rw [hmod]
    have hlt : (k % 3).toNat < 3 := by
      have h1 : k % 3 < 3 := Int.emod_lt_of_pos k (by decide)
      omega
    rcases toT5_gens with ⟨h0, _, _, _, h2, _, _⟩
    have hcases : (k % 3).toNat = 0 ∨ (k % 3).toNat = 1 ∨ (k % 3).toNat = 2 := by omega
    rcases hcases with h | h | h <;> rw [h]
    · simp only [pow_zero, show toT5 (1 : A5) = t0 from h0]; decide
    · simp only [pow_one, h2]; decide
    · simp only [pow_two, toT5_mul, h2]; decide
  · intro ht
    rcases toT5_gens with ⟨h0, _, _, _, h2, _, _⟩
    have hcases : toT5 g = t0 ∨ toT5 g = t2 ∨ toT5 g = mulT5 t2 t2 := by
      simpa [c3T5] using ht
    rcases hcases with h | h | h
    · have : g = 1 := toT5_injective (h.trans h0.symm)
      rw [this]; exact Subgroup.one_mem _
    · have : g = r2 := toT5_injective (h.trans h2.symm)
      rw [this]; exact Subgroup.mem_zpowers r2
    · have : g = r2 * r2 := toT5_injective (by rw [toT5_mul, h2]; exact h)
      rw [this]; exact Subgroup.mul_mem _ (Subgroup.mem_zpowers r2) (Subgroup.mem_zpowers r2)

private def S3Sub : Subgroup A5 := Subgroup.zpowers r2

private lemma card_S3Sub : Nat.card S3Sub = 3 := by
  rw [S3Sub, Nat.card_zpowers, orderOf_r2]

private def S3 : Sylow 3 A5 where
  toSubgroup := S3Sub
  isPGroup' := by
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [IsPGroup.iff_card]
    exact ⟨1, by rw [card_S3Sub, pow_one]⟩
  is_maximal' := fun {H} hH hle => by
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    rcases (IsPGroup.iff_card).mp hH with ⟨k, hk⟩
    have hdvd : Nat.card H ∣ Nat.card A5 := Subgroup.card_subgroup_dvd_card H
    rw [hk, nat_card_A5] at hdvd
    have hk_le : k ≤ 1 := by
      by_contra hgt
      have h9 : 9 ∣ 60 := dvd_trans (show 3 ^ 2 ∣ 3 ^ k from Nat.pow_dvd_pow 3 (by omega)) hdvd
      exact (by decide : ¬ (9 ∣ 60)) h9
    have hcard_le : 3 ≤ Nat.card H := card_S3Sub ▸ Subgroup.card_le_of_le hle
    have hcard_eq : Nat.card H = 3 := by
      rw [hk] at hcard_le ⊢
      have hk1 : k = 1 := by
        cases k with
        | zero => simp at hcard_le
        | succ m => omega
      rw [hk1, pow_one]
    have hsub : (S3Sub : Set A5) ⊆ (H : Set A5) := hle
    have hnc : (H : Set A5).ncard ≤ (S3Sub : Set A5).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      change Nat.card H ≤ Nat.card S3Sub
      rw [hcard_eq, card_S3Sub]
    exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hsub hnc (Set.toFinite _)).symm

private abbrev H3 : Subgroup A5 := Subgroup.normalizer (S3.toSubgroup : Set A5)

noncomputable local instance fintypeH3 : Fintype H3 := Fintype.ofFinite H3

private def h3T5 : List T5 :=
  [t0, t2, mulT5 t2 t2, ts3, mulT5 t2 ts3, mulT5 (mulT5 t2 t2) ts3]

private lemma mem_H3_iff (g : A5) : g ∈ H3 ↔ toT5 g ∈ h3T5 := by
  have hcheck : a5T5.all (fun u =>
      decide (((c3T5.all fun c => decide (mulT5 (mulT5 u c) (invT5 u) ∈ c3T5)) &&
        (c3T5.all fun c => decide (mulT5 (mulT5 (invT5 u) c) u ∈ c3T5))) =
        decide (u ∈ h3T5))) = true := by decide
  have h1 := of_decide_eq_true (List.all_eq_true.mp hcheck (toT5 g) (mem_a5T5 g))
  have hnorm_iff : g ∈ H3 ↔
      (∀ c ∈ c3T5, mulT5 (mulT5 (toT5 g) c) (invT5 (toT5 g)) ∈ c3T5) ∧
      (∀ c ∈ c3T5, mulT5 (mulT5 (invT5 (toT5 g)) c) (toT5 g) ∈ c3T5) := by
    rw [Subgroup.mem_normalizer_iff]
    constructor
    · intro hg
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · obtain ⟨x, rfl⟩ := exists_of_mem_a5T5 (by
          have : c3T5.all (fun t => decide (t ∈ a5T5)) = true := by decide
          exact of_decide_eq_true (List.all_eq_true.mp this c hc))
        have hgx := (hg x).mp ((mem_zpowers_r2_iff x).mpr hc)
        simpa [toT5_mul, toT5_inv] using (mem_zpowers_r2_iff (g * x * g⁻¹)).mp hgx
      · obtain ⟨x, rfl⟩ := exists_of_mem_a5T5 (by
          have : c3T5.all (fun t => decide (t ∈ a5T5)) = true := by decide
          exact of_decide_eq_true (List.all_eq_true.mp this c hc))
        have hxS : g * (g⁻¹ * x * g) * g⁻¹ ∈ S3.toSubgroup := by
          have : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
          rw [this]; exact (mem_zpowers_r2_iff x).mpr hc
        have hgx := (hg (g⁻¹ * x * g)).mpr hxS
        simpa [toT5_mul, toT5_inv] using (mem_zpowers_r2_iff (g⁻¹ * x * g)).mp hgx
    · rintro ⟨hfwd, hbwd⟩ x
      constructor
      · intro hx
        have hres := hfwd (toT5 x) ((mem_zpowers_r2_iff x).mp hx)
        exact (mem_zpowers_r2_iff (g * x * g⁻¹)).mpr (by simpa [toT5_mul, toT5_inv] using hres)
      · intro hgx
        have hres := hbwd (toT5 (g * x * g⁻¹)) ((mem_zpowers_r2_iff _).mp hgx)
        have hback : g⁻¹ * (g * x * g⁻¹) * g = x := by group
        have hmem := (mem_zpowers_r2_iff (g⁻¹ * (g * x * g⁻¹) * g)).mpr
          (by simpa [toT5_mul, toT5_inv] using hres)
        rwa [hback] at hmem
  rw [hnorm_iff]
  have hall :
      ((∀ c ∈ c3T5, mulT5 (mulT5 (toT5 g) c) (invT5 (toT5 g)) ∈ c3T5) ∧
       (∀ c ∈ c3T5, mulT5 (mulT5 (invT5 (toT5 g)) c) (toT5 g) ∈ c3T5)) ↔
      ((c3T5.all fun c => decide (mulT5 (mulT5 (toT5 g) c) (invT5 (toT5 g)) ∈ c3T5)) &&
       (c3T5.all fun c => decide (mulT5 (mulT5 (invT5 (toT5 g)) c) (toT5 g) ∈ c3T5))) = true := by
    simp [Bool.and_eq_true, List.all_eq_true]
  rw [hall, h1, decide_eq_true_iff]

private def h3Elems : List H3 :=
  [⟨1, (mem_H3_iff 1).mpr (by rw [show toT5 (1 : A5) = t0 from toT5_gens.1]; decide)⟩,
   ⟨r2, (mem_H3_iff r2).mpr (by rw [toT5_gens.2.2.2.2.1]; decide)⟩,
   ⟨r2 * r2, (mem_H3_iff _).mpr (by rw [toT5_mul, toT5_gens.2.2.2.2.1]; decide)⟩,
   ⟨σ3, (mem_H3_iff σ3).mpr (by rw [toT5_σ3]; decide)⟩,
   ⟨r2 * σ3, (mem_H3_iff _).mpr (by rw [toT5_mul, toT5_gens.2.2.2.2.1, toT5_σ3]; decide)⟩,
   ⟨r2 * r2 * σ3, (mem_H3_iff _).mpr (by rw [toT5_mul, toT5_mul, toT5_gens.2.2.2.2.1, toT5_σ3]; decide)⟩]

private lemma h3Elems_map_toT5 : h3Elems.map (fun x : H3 => toT5 x.1) = h3T5 := by
  rcases toT5_gens with ⟨h0, _, _, _, h2, _, _⟩
  simp only [h3Elems, h3T5, List.map_cons, List.map_nil, toT5_mul,
    show toT5 (1 : A5) = t0 from h0, h2, toT5_σ3]

private lemma h3Elems_nodup : h3Elems.Nodup := by
  have h : (h3Elems.map (fun x : H3 => toT5 x.1)).Nodup := by
    rw [h3Elems_map_toT5]; decide
  exact h.of_map _

private lemma mem_h3Elems (x : H3) : x ∈ h3Elems := by
  have ht : toT5 x.1 ∈ h3T5 := (mem_H3_iff x.1).mp x.2
  rw [← h3Elems_map_toT5, List.mem_map] at ht
  rcases ht with ⟨y, hy, hyEq⟩
  have hxy : y = x := Subtype.ext (toT5_injective hyEq)
  rwa [← hxy]

private lemma nat_card_H3 : Nat.card H3 = 6 := by
  classical
  rw [Nat.card_eq_fintype_card]
  have huniv : h3Elems.toFinset = (Finset.univ : Finset H3) := by
    ext x; simp [mem_h3Elems x]
  change (Finset.univ : Finset H3).card = 6
  rw [← huniv, List.toFinset_card_of_nodup h3Elems_nodup]
  rfl

private def h3CoordT5 (t : T5) : Bool × Fin 3 :=
  if t = t0 then (false, 0)
  else if t = t2 then (false, 1)
  else if t = mulT5 t2 t2 then (false, 2)
  else if t = ts3 then (true, 0)
  else if t = mulT5 t2 ts3 then (true, 1)
  else (true, 2)

private lemma h3CoordT5_mul :
    h3T5.all (fun a => h3T5.all (fun b =>
      let p1 := h3CoordT5 a
      let p2 := h3CoordT5 b
      decide (h3CoordT5 (mulT5 a b) =
        (xor p1.1 p2.1, ⟨(if p1.1 then p1.2.1 + 2 * p2.2.1 else p1.2.1 + p2.2.1) % 3,
          Nat.mod_lt _ (by decide)⟩)))) = true := by decide

private def negOneMat1 : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(-1 : ℂ)]]

private lemma negOneMat1_sq : negOneMat1 * negOneMat1 = 1 := by
  ext i j; fin_cases i; fin_cases j
  rw [Matrix.mul_apply, Fin.sum_univ_one]
  simp [negOneMat1]

private def h3SgnHom : H3 →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun x := if (h3CoordT5 (toT5 x.1)).1 then negOneMat1 else 1
  map_one' := by
    have h0 : toT5 ((1 : H3) : A5) = t0 := toT5_gens.1
    rw [h0]
    have hc : (h3CoordT5 t0).1 = false := by decide
    simp [hc]
  map_mul' x y := by
    have hx : toT5 x.1 ∈ h3T5 := (mem_H3_iff x.1).mp x.2
    have hy : toT5 y.1 ∈ h3T5 := (mem_H3_iff y.1).mp y.2
    have hm := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h3CoordT5_mul _ hx) _ hy)
    have hmulT5 : toT5 ((x * y : H3) : A5) = mulT5 (toT5 x.1) (toT5 y.1) := toT5_mul x.1 y.1
    rw [hmulT5, hm]
    cases (h3CoordT5 (toT5 x.1)).1 <;> cases (h3CoordT5 (toT5 y.1)).1 <;>
      simp [negOneMat1_sq]

private def h3StdHom : H3 →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := dihMat (-1) (h3CoordT5 (toT5 x.1)).1 (h3CoordT5 (toT5 x.1)).2.1
  map_one' := by
    have h0 : toT5 ((1 : H3) : A5) = t0 := toT5_gens.1
    rw [h0]
    have hc : h3CoordT5 t0 = (false, 0) := by decide
    simp [hc, dihMat]
  map_mul' x y := by
    have hx : toT5 x.1 ∈ h3T5 := (mem_H3_iff x.1).mp x.2
    have hy : toT5 y.1 ∈ h3T5 := (mem_H3_iff y.1).mp y.2
    have hm := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h3CoordT5_mul _ hx) _ hy)
    have hmulT5 : toT5 ((x * y : H3) : A5) = mulT5 (toT5 x.1) (toT5 y.1) := toT5_mul x.1 y.1
    rw [hmulT5, hm]
    simpa using (dihMat_mul (n := 3) (by decide) dihR_pow_three
      (h3CoordT5 (toT5 x.1)).1 (h3CoordT5 (toT5 y.1)).1
      (h3CoordT5 (toT5 x.1)).2.1 (h3CoordT5 (toT5 y.1)).2.1).symm

private def repsH3 : Fin 3 → H3 :=
  ![⟨1, (mem_H3_iff 1).mpr (by rw [show toT5 (1 : A5) = t0 from toT5_gens.1]; decide)⟩,
    ⟨r2, (mem_H3_iff r2).mpr (by rw [toT5_gens.2.2.2.2.1]; decide)⟩,
    ⟨σ3, (mem_H3_iff σ3).mpr (by rw [toT5_σ3]; decide)⟩]

private def repsH3T5 : Fin 3 → T5 := ![t0, t2, ts3]

private lemma toT5_repsH3 (j : Fin 3) : toT5 (repsH3 j).1 = repsH3T5 j := by
  fin_cases j
  · exact toT5_gens.1
  · exact toT5_gens.2.2.2.2.1
  · exact toT5_σ3

private def clsH3T5 (t : T5) : Fin 3 :=
  if (h3CoordT5 t).1 then 2
  else if (h3CoordT5 t).2 = 0 then 0
  else 1

private def clsH3 (x : H3) : Fin 3 := clsH3T5 (toT5 x.1)

private lemma clsH3_conj : ∀ x : H3, IsConj (repsH3 (clsH3 x)) x := by
  have hcheck : h3T5.all (fun t => h3T5.any (fun u =>
      decide (mulT5 (mulT5 u (repsH3T5 (clsH3T5 t))) (invT5 u) = t))) = true := by decide
  intro x
  have hx : toT5 x.1 ∈ h3T5 := (mem_H3_iff x.1).mp x.2
  have h1 := List.all_eq_true.mp hcheck (toT5 x.1) hx
  rw [List.any_eq_true] at h1
  rcases h1 with ⟨u, hu_mem, hu_eq⟩
  rw [← h3Elems_map_toT5, List.mem_map] at hu_mem
  rcases hu_mem with ⟨h, _, rfl⟩
  have hteq : toT5 ((h * repsH3 (clsH3 x) * h⁻¹ : H3) : A5) = toT5 x.1 := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, toT5_mul, toT5_mul, toT5_inv,
      toT5_repsH3]
    exact of_decide_eq_true hu_eq
  have hheq : h * repsH3 (clsH3 x) * h⁻¹ = x := Subtype.ext (toT5_injective hteq)
  refine ⟨Units.mk h h⁻¹ (mul_inv_cancel h) (inv_mul_cancel h), ?_⟩
  change h * repsH3 (clsH3 x) = x * h
  calc h * repsH3 (clsH3 x) = (h * repsH3 (clsH3 x) * h⁻¹) * h := by group
    _ = x * h := by rw [hheq]

private lemma inv_conj_H3 : ∀ x : H3, IsConj x x⁻¹ := by
  have hcheck : h3T5.all (fun t => h3T5.any (fun u =>
      decide (mulT5 (mulT5 u t) (invT5 u) = invT5 t))) = true := by decide
  intro x
  have hx : toT5 x.1 ∈ h3T5 := (mem_H3_iff x.1).mp x.2
  have h1 := List.all_eq_true.mp hcheck (toT5 x.1) hx
  rw [List.any_eq_true] at h1
  rcases h1 with ⟨u, hu_mem, hu_eq⟩
  rw [← h3Elems_map_toT5, List.mem_map] at hu_mem
  rcases hu_mem with ⟨h, _, rfl⟩
  have hteq : toT5 ((h * x * h⁻¹ : H3) : A5) = toT5 ((x⁻¹ : H3) : A5) := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv,
      toT5_mul, toT5_mul, toT5_inv, toT5_inv]
    exact of_decide_eq_true hu_eq
  have hheq : h * x * h⁻¹ = x⁻¹ := Subtype.ext (toT5_injective hteq)
  refine ⟨Units.mk h h⁻¹ (mul_inv_cancel h) (inv_mul_cancel h), ?_⟩
  change h * x = x⁻¹ * h
  calc h * x = (h * x * h⁻¹) * h := by group
    _ = x⁻¹ * h := by rw [hheq]

private lemma sum_H3_eq (f : H3 → ℂ) : ∑ x : H3, f x = (h3Elems.map f).sum := by
  classical
  have huniv : h3Elems.toFinset = (Finset.univ : Finset H3) := by ext x; simp [mem_h3Elems x]
  rw [← huniv, List.sum_toFinset f h3Elems_nodup]

private noncomputable def rho1H3 : Representation ℂ H3 (Fin 1 → ℂ) :=
  repOfMatrixHom
    { toFun := fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)
      map_one' := rfl
      map_mul' := fun _ _ => (mul_one 1).symm }
private noncomputable def rhoSgnH3 : Representation ℂ H3 (Fin 1 → ℂ) := repOfMatrixHom h3SgnHom
private noncomputable def rhoStdH3 : Representation ℂ H3 (Fin 2 → ℂ) := repOfMatrixHom h3StdHom

private lemma rho1H3_char (x : H3) : rho1H3.character x = 1 := by
  rw [rho1H3, repOfMatrixHom_char_eq]; simp [Matrix.trace]

private lemma rhoSgnH3_char (x : H3) :
    rhoSgnH3.character x = if (h3CoordT5 (toT5 x.1)).1 then -1 else 1 := by
  rw [rhoSgnH3, repOfMatrixHom_char_eq]
  dsimp [h3SgnHom]
  by_cases hb : (h3CoordT5 (toT5 x.1)).1 = true <;> simp [hb, negOneMat1, Matrix.trace]

private lemma rhoStdH3_char_reps :
    rhoStdH3.character (repsH3 0) = 2 ∧
    rhoStdH3.character (repsH3 1) = -1 ∧
    rhoStdH3.character (repsH3 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rhoStdH3, repOfMatrixHom_char_eq]; dsimp [h3StdHom]
    rw [toT5_repsH3 0]
    have hc : h3CoordT5 (repsH3T5 0) = (false, 0) := by decide
    rw [hc]; exact (dihMat_traces (-1)).1
  · rw [rhoStdH3, repOfMatrixHom_char_eq]; dsimp [h3StdHom]
    rw [toT5_repsH3 1]
    have hc : h3CoordT5 (repsH3T5 1) = (false, 1) := by decide
    rw [hc]; exact (dihMat_traces (-1)).2.1
  · rw [rhoStdH3, repOfMatrixHom_char_eq]; dsimp [h3StdHom]
    rw [toT5_repsH3 2]
    have hc : h3CoordT5 (repsH3T5 2) = (true, 0) := by decide
    rw [hc]; exact (dihMat_traces (-1)).2.2.2

private lemma rhoStdH3_char_eq (x : H3) :
    rhoStdH3.character x =
      if clsH3 x = 0 then 2 else if clsH3 x = 1 then -1 else 0 := by
  rw [rep_char_conj_eq rhoStdH3 (clsH3_conj x)]
  rcases rhoStdH3_char_reps with ⟨c0, c1, c2⟩
  generalize clsH3 x = j
  fin_cases j
  · simpa using c0
  · simpa using c1
  · simpa using c2

private noncomputable def chi1H3 : IrreducibleCharacter H3 where
  degree := 1
  positive := by decide
  values := rho1H3.character
  realized := ⟨rho1H3, isIrreducible_of_char_norm_one (by decide) rho1H3 (by
    rw [sum_H3_eq, nat_card_H3]
    simp [h3Elems, rho1H3_char]
    norm_num), rfl⟩

private noncomputable def chiSgnH3 : IrreducibleCharacter H3 where
  degree := 1
  positive := by decide
  values := rhoSgnH3.character
  realized := ⟨rhoSgnH3, isIrreducible_of_char_norm_one (by decide) rhoSgnH3 (by
    rw [sum_H3_eq, nat_card_H3]
    have hsq : ∀ x : H3, rhoSgnH3.character x * rhoSgnH3.character x⁻¹ = 1 := fun x => by
      rw [rep_char_conj_eq rhoSgnH3 (inv_conj_H3 x), rhoSgnH3_char]
      split_ifs <;> norm_num
    simp [h3Elems, hsq]
    norm_num), rfl⟩

private noncomputable def chiStdH3 : IrreducibleCharacter H3 where
  degree := 2
  positive := by decide
  values := rhoStdH3.character
  realized := ⟨rhoStdH3, isIrreducible_of_char_norm_one (by decide) rhoStdH3 (by
    rw [sum_H3_eq, nat_card_H3]
    have hinv : ∀ x : H3, rhoStdH3.character x⁻¹ = rhoStdH3.character x := fun x =>
      rep_char_conj_eq rhoStdH3 (inv_conj_H3 x)
    simp_rw [hinv, rhoStdH3_char_eq]
    rcases toT5_gens with ⟨h0, _, _, _, h2, _, _⟩
    simp only [h3Elems, clsH3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      toT5_mul, show toT5 (1 : A5) = t0 from h0, h2, toT5_σ3]
    have hc0 : clsH3T5 t0 = 0 := by decide
    have hc1 : clsH3T5 t2 = 1 := by decide
    have hc2 : clsH3T5 (mulT5 t2 t2) = 1 := by decide
    have hc3 : clsH3T5 ts3 = 2 := by decide
    have hc4 : clsH3T5 (mulT5 t2 ts3) = 2 := by decide
    have hc5 : clsH3T5 (mulT5 (mulT5 t2 t2) ts3) = 2 := by decide
    rw [hc0, hc1, hc2, hc3, hc4, hc5]
    simp only [Fin.reduceEq, ↓reduceIte]
    norm_num), rfl⟩

private noncomputable def allCharsH3 : Fin 3 → IrreducibleCharacter H3
  | 0 => chi1H3
  | 1 => chiSgnH3
  | 2 => chiStdH3

private lemma allCharsH3_injective : Function.Injective (fun i => (allCharsH3 i).values) := by
  have hv0 : ∀ i : Fin 3, (allCharsH3 i).values (repsH3 0) = (![(1 : ℂ), 1, 2] : Fin 3 → ℂ) i := by
    intro i
    match i with
    | 0 => exact rho1H3_char _
    | 1 =>
      change rhoSgnH3.character (repsH3 0) = 1
      rw [rhoSgnH3_char, toT5_repsH3 0]
      have : (h3CoordT5 (repsH3T5 0)).1 = false := by decide
      simp [this]
    | 2 => exact rhoStdH3_char_reps.1
  have hv2 : ∀ i : Fin 3, (allCharsH3 i).values (repsH3 2) = (![(1 : ℂ), -1, 0] : Fin 3 → ℂ) i := by
    intro i
    match i with
    | 0 => exact rho1H3_char _
    | 1 =>
      change rhoSgnH3.character (repsH3 2) = -1
      rw [rhoSgnH3_char, toT5_repsH3 2]
      have : (h3CoordT5 (repsH3T5 2)).1 = true := by decide
      simp [this]
    | 2 => exact rhoStdH3_char_reps.2.2
  intro i j hij
  have h0 : (allCharsH3 i).values (repsH3 0) = (allCharsH3 j).values (repsH3 0) :=
    congrFun hij (repsH3 0)
  have h2 : (allCharsH3 i).values (repsH3 2) = (allCharsH3 j).values (repsH3 2) :=
    congrFun hij (repsH3 2)
  rw [hv0 i, hv0 j] at h0
  rw [hv2 i, hv2 j] at h2
  match i, j with
  | 0, 0 => rfl
  | 1, 1 => rfl
  | 2, 2 => rfl
  | 0, 1 => simp at h2; norm_num at h2
  | 1, 0 => simp at h2; norm_num at h2
  | 0, 2 => simp at h0
  | 2, 0 => simp at h0
  | 1, 2 => simp at h0
  | 2, 1 => simp at h0

private lemma irrep_H3_complete (φ : IrreducibleCharacter H3) : ∃ i : Fin 3, φ = allCharsH3 i :=
  irrep_eq_one_of_complete_list repsH3 clsH3 clsH3_conj inv_conj_H3 allCharsH3 allCharsH3_injective φ

private lemma restrictedCentralValue_H3_eq (φ : IrreducibleCharacter H3) (j : Fin 5) :
    restrictedCentralValue H3 φ (repsA5 j) =
      ((h3Elems.map fun x : H3 => if clsA5 x.1 = j then φ.values x else 0).sum) / (φ.degree : ℂ) := by
  unfold restrictedCentralValue
  congr 1
  have hsum_gen : ∀ (instF : Fintype H3) (f : H3 → ℂ),
      @Finset.sum H3 ℂ _ (@Finset.univ H3 instF) f = (h3Elems.map f).sum := by
    intro instF f
    rw [Subsingleton.elim instF fintypeH3]
    exact sum_H3_eq f
  rw [hsum_gen]
  congr 1
  apply List.map_congr_left
  intro x _
  by_cases h : clsA5 x.1 = j
  · have hc : IsConj (repsA5 j) x.1 := (isConj_repsA5_iff j x.1).mpr h
    rw [if_pos hc, if_pos h]
  · have hc : ¬ IsConj (repsA5 j) x.1 := fun hh => h ((isConj_repsA5_iff j x.1).mp hh)
    rw [if_neg hc, if_neg h]

private lemma inducesToBlock_H3_all {P : Ideal AlgebraicIntegers}
    (h3P : ((3 : ℕ) : AlgebraicIntegers) ∈ P) (φ : IrreducibleCharacter H3) :
    InducesToBlock P H3 φ chi1A5 := by
  obtain ⟨i, rfl⟩ := irrep_H3_complete φ
  rw [inducesToBlock_A5_iff_reps]
  rcases centralValue_chi1A5 with ⟨a0, a1, a2, a3, a4⟩
  rcases toT5_gens with ⟨ht0, _, _, _, ht2, _, _⟩
  have hcls0 : clsT5 t0 = 0 := by decide
  have hcls1 : clsT5 t2 = 2 := by decide
  have hcls2 : clsT5 (mulT5 t2 t2) = 2 := by decide
  have hcls3 : clsT5 ts3 = 1 := by decide
  have hcls4 : clsT5 (mulT5 t2 ts3) = 1 := by decide
  have hcls5 : clsT5 (mulT5 (mulT5 t2 t2) ts3) = 1 := by decide
  have hstep : ∀ (ψ : IrreducibleCharacter H3) (j : Fin 5),
      restrictedCentralValue H3 ψ (repsA5 j) =
        ((if (0 : Fin 5) = j then ψ.values ⟨1, (mem_H3_iff 1).mpr (by rw [show toT5 (1 : A5) = t0 from ht0]; decide)⟩ else 0) +
         (if (2 : Fin 5) = j then ψ.values ⟨r2, (mem_H3_iff r2).mpr (by rw [ht2]; decide)⟩ else 0) +
         (if (2 : Fin 5) = j then ψ.values ⟨r2 * r2, (mem_H3_iff _).mpr (by rw [toT5_mul, ht2]; decide)⟩ else 0) +
         (if (1 : Fin 5) = j then ψ.values ⟨σ3, (mem_H3_iff σ3).mpr (by rw [toT5_σ3]; decide)⟩ else 0) +
         (if (1 : Fin 5) = j then ψ.values ⟨r2 * σ3, (mem_H3_iff _).mpr (by rw [toT5_mul, ht2, toT5_σ3]; decide)⟩ else 0) +
         (if (1 : Fin 5) = j then ψ.values ⟨r2 * r2 * σ3, (mem_H3_iff _).mpr (by rw [toT5_mul, toT5_mul, ht2, toT5_σ3]; decide)⟩ else 0)) /
          (ψ.degree : ℂ) := by
    intro ψ j
    rw [restrictedCentralValue_H3_eq]
    simp only [h3Elems, clsA5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      toT5_mul, show toT5 (1 : A5) = t0 from ht0, ht2, toT5_σ3,
      hcls0, hcls1, hcls2, hcls3, hcls4, hcls5]
    ring
  intro j
  rw [hstep]
  match i with
  | 0 =>
    match j with
    | 0 =>
      change Congruent P _ (centralValue chi1A5 r0); rw [a0]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH3, chi1H3, rho1H3_char]
      exact congruent_of_int_mul h3P 0 (by norm_num)
    | 1 =>
      change Congruent P _ (centralValue chi1A5 r1); rw [a1]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH3, chi1H3, rho1H3_char]
      exact congruent_of_int_mul h3P (-4) (by norm_num)
    | 2 =>
      change Congruent P _ (centralValue chi1A5 r2); rw [a2]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH3, chi1H3, rho1H3_char]
      exact congruent_of_int_mul h3P (-6) (by norm_num)
    | 3 =>
      change Congruent P _ (centralValue chi1A5 r3); rw [a3]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH3, chi1H3]
      exact congruent_of_int_mul h3P (-4) (by norm_num)
    | 4 =>
      change Congruent P _ (centralValue chi1A5 r4); rw [a4]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH3, chi1H3]
      exact congruent_of_int_mul h3P (-4) (by norm_num)
  | 1 =>
    have hcd0 : (h3CoordT5 t0).1 = false := by decide
    have hcd1 : (h3CoordT5 t2).1 = false := by decide
    have hcd2 : (h3CoordT5 (mulT5 t2 t2)).1 = false := by decide
    have hcd3 : (h3CoordT5 ts3).1 = true := by decide
    have hcd4 : (h3CoordT5 (mulT5 t2 ts3)).1 = true := by decide
    have hcd5 : (h3CoordT5 (mulT5 (mulT5 t2 t2) ts3)).1 = true := by decide
    match j with
    | 0 =>
      change Congruent P _ (centralValue chi1A5 r0); rw [a0]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH3, chiSgnH3, rhoSgnH3_char,
        show toT5 (1 : A5) = t0 from ht0, hcd0, Bool.false_eq_true]
      exact congruent_of_int_mul h3P 0 (by norm_num)
    | 1 =>
      change Congruent P _ (centralValue chi1A5 r1); rw [a1]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH3, chiSgnH3, rhoSgnH3_char,
        toT5_mul, ht2, toT5_σ3, hcd3, hcd4, hcd5]
      exact congruent_of_int_mul h3P (-6) (by norm_num)
    | 2 =>
      change Congruent P _ (centralValue chi1A5 r2); rw [a2]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH3, chiSgnH3, rhoSgnH3_char,
        toT5_mul, ht2, hcd1, hcd2, Bool.false_eq_true]
      exact congruent_of_int_mul h3P (-6) (by norm_num)
    | 3 =>
      change Congruent P _ (centralValue chi1A5 r3); rw [a3]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH3, chiSgnH3]
      exact congruent_of_int_mul h3P (-4) (by norm_num)
    | 4 =>
      change Congruent P _ (centralValue chi1A5 r4); rw [a4]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH3, chiSgnH3]
      exact congruent_of_int_mul h3P (-4) (by norm_num)
  | 2 =>
    have hch0 : clsH3T5 t0 = 0 := by decide
    have hch1 : clsH3T5 t2 = 1 := by decide
    have hch2 : clsH3T5 (mulT5 t2 t2) = 1 := by decide
    have hch3 : clsH3T5 ts3 = 2 := by decide
    have hch4 : clsH3T5 (mulT5 t2 ts3) = 2 := by decide
    have hch5 : clsH3T5 (mulT5 (mulT5 t2 t2) ts3) = 2 := by decide
    match j with
    | 0 =>
      change Congruent P _ (centralValue chi1A5 r0); rw [a0]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH3, chiStdH3, rhoStdH3_char_eq, clsH3,
        show toT5 (1 : A5) = t0 from ht0, hch0]
      exact congruent_of_int_mul h3P 0 (by norm_num)
    | 1 =>
      change Congruent P _ (centralValue chi1A5 r1); rw [a1]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH3, chiStdH3, rhoStdH3_char_eq, clsH3,
        toT5_mul, ht2, toT5_σ3, hch3, hch4, hch5]
      exact congruent_of_int_mul h3P (-5) (by norm_num)
    | 2 =>
      change Congruent P _ (centralValue chi1A5 r2); rw [a2]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH3, chiStdH3, rhoStdH3_char_eq, clsH3,
        toT5_mul, ht2, hch1, hch2]
      exact congruent_of_int_mul h3P (-7) (by norm_num)
    | 3 =>
      change Congruent P _ (centralValue chi1A5 r3); rw [a3]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH3, chiStdH3]
      exact congruent_of_int_mul h3P (-4) (by norm_num)
    | 4 =>
      change Congruent P _ (centralValue chi1A5 r4); rw [a4]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH3, chiStdH3]
      exact congruent_of_int_mul h3P (-4) (by norm_num)

private lemma card_inducesToBlock_H3 {P : Ideal AlgebraicIntegers}
    (h3P : ((3 : ℕ) : AlgebraicIntegers) ∈ P) :
    Nat.card {φ : IrreducibleCharacter H3 // InducesToBlock P H3 φ chi1A5} = 3 := by
  have hinj : Function.Injective allCharsH3 := fun i j hij =>
    allCharsH3_injective (congrArg IrreducibleCharacter.values hij)
  let f : Fin 3 → {φ : IrreducibleCharacter H3 // InducesToBlock P H3 φ chi1A5} :=
    fun i => ⟨allCharsH3 i, inducesToBlock_H3_all h3P (allCharsH3 i)⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun _ _ h => hinj (congrArg Subtype.val h),
     fun ⟨φ, _⟩ => let ⟨i, hi⟩ := irrep_H3_complete φ; ⟨i, Subtype.ext hi.symm⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij)]
  simp

-- =====================================================================
-- Section 5: Sylow 5-subgroup S5, normalizer H5 (~ D10), and 5-block count
-- =====================================================================

private def σ5 : A5 := mkA5 (Equiv.swap 1 4 * Equiv.swap 2 3) (by decide)
private def ts5 : T5 := (0, 4, 3, 2, 1)

private lemma toT5_σ5 : toT5 σ5 = ts5 := by
  simp only [toT5, σ5, mkA5, ts5]; decide

private lemma r3_pow_five : r3 ^ 5 = 1 := by
  apply toT5_injective
  rcases toT5_gens with ⟨h0, _, _, _, _, h3, _⟩
  rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one, toT5_mul, toT5_mul, toT5_mul, toT5_mul, h3]
  exact h0.symm ▸ (by decide : mulT5 (mulT5 (mulT5 (mulT5 t3 t3) t3) t3) t3 = t0)

private lemma orderOf_r3 : orderOf r3 = 5 := by
  have hdvd : orderOf r3 ∣ 5 := orderOf_dvd_of_pow_eq_one r3_pow_five
  have hne1 : r3 ≠ 1 := fun h => by
    have := congrArg toT5 h
    rw [toT5_gens.2.2.2.2.2.1] at this
    exact (by decide : t3 ≠ t0) (this.trans toT5_gens.1)
  have hpos : 0 < orderOf r3 := orderOf_pos r3
  have hgt1 : 1 < orderOf r3 := by
    by_contra hle
    have heq1 : orderOf r3 = 1 := by omega
    exact hne1 (orderOf_eq_one_iff.mp heq1)
  have hp5 : Nat.Prime 5 := by decide
  exact (hp5.eq_one_or_self_of_dvd _ hdvd).resolve_left (by omega)

private lemma mem_zpowers_r3_iff (g : A5) : g ∈ Subgroup.zpowers r3 ↔ toT5 g ∈ c5T5 := by
  constructor
  · rintro ⟨k, rfl⟩
    dsimp only
    have hmod : r3 ^ k = r3 ^ (k % 5).toNat := by
      have hrem : k = 5 * (k / 5) + k % 5 := (Int.mul_ediv_add_emod k 5).symm
      conv_lhs => rw [hrem]
      rw [zpow_add, zpow_mul, show r3 ^ (5 : ℤ) = 1 from by exact_mod_cast r3_pow_five,
        one_zpow, one_mul]
      have hnn : 0 ≤ k % 5 := Int.emod_nonneg k (by decide)
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    rw [hmod]
    have hlt : (k % 5).toNat < 5 := by
      have h1 : k % 5 < 5 := Int.emod_lt_of_pos k (by decide)
      omega
    rcases toT5_gens with ⟨h0, _, _, _, _, h3, _⟩
    have hcases : (k % 5).toNat = 0 ∨ (k % 5).toNat = 1 ∨ (k % 5).toNat = 2 ∨
        (k % 5).toNat = 3 ∨ (k % 5).toNat = 4 := by omega
    rcases hcases with h | h | h | h | h <;> rw [h]
    · simp only [pow_zero, show toT5 (1 : A5) = t0 from h0]; decide
    · simp only [pow_one, h3]; decide
    · simp only [pow_two, toT5_mul, h3]; decide
    · simp only [pow_succ, pow_zero, one_mul, toT5_mul, h3]; decide
    · simp only [pow_succ, pow_zero, one_mul, toT5_mul, h3]; decide
  · intro ht
    rcases toT5_gens with ⟨h0, _, _, _, _, h3, _⟩
    have hcases : toT5 g = t0 ∨ toT5 g = t3 ∨ toT5 g = mulT5 t3 t3 ∨
        toT5 g = mulT5 (mulT5 t3 t3) t3 ∨ toT5 g = mulT5 (mulT5 (mulT5 t3 t3) t3) t3 := by
      simpa [c5T5] using ht
    rcases hcases with h | h | h | h | h
    · have : g = 1 := toT5_injective (h.trans h0.symm)
      rw [this]; exact Subgroup.one_mem _
    · have : g = r3 := toT5_injective (h.trans h3.symm)
      rw [this]; exact Subgroup.mem_zpowers r3
    · have : g = r3 * r3 := toT5_injective (by rw [toT5_mul, h3]; exact h)
      rw [this]; exact Subgroup.mul_mem _ (Subgroup.mem_zpowers r3) (Subgroup.mem_zpowers r3)
    · have : g = r3 * r3 * r3 := toT5_injective (by rw [toT5_mul, toT5_mul, h3]; exact h)
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mem_zpowers r3) (Subgroup.mem_zpowers r3))
        (Subgroup.mem_zpowers r3)
    · have : g = r3 * r3 * r3 * r3 :=
        toT5_injective (by rw [toT5_mul, toT5_mul, toT5_mul, h3]; exact h)
      rw [this]
      exact Subgroup.mul_mem _
        (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mem_zpowers r3) (Subgroup.mem_zpowers r3))
          (Subgroup.mem_zpowers r3)) (Subgroup.mem_zpowers r3)

private def S5Sub : Subgroup A5 := Subgroup.zpowers r3

private lemma card_S5Sub : Nat.card S5Sub = 5 := by
  rw [S5Sub, Nat.card_zpowers, orderOf_r3]

private def S5 : Sylow 5 A5 where
  toSubgroup := S5Sub
  isPGroup' := by
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [IsPGroup.iff_card]
    exact ⟨1, by rw [card_S5Sub, pow_one]⟩
  is_maximal' := fun {H} hH hle => by
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    rcases (IsPGroup.iff_card).mp hH with ⟨k, hk⟩
    have hdvd : Nat.card H ∣ Nat.card A5 := Subgroup.card_subgroup_dvd_card H
    rw [hk, nat_card_A5] at hdvd
    have hk_le : k ≤ 1 := by
      by_contra hgt
      have h25 : 25 ∣ 60 := dvd_trans (show 5 ^ 2 ∣ 5 ^ k from Nat.pow_dvd_pow 5 (by omega)) hdvd
      exact (by decide : ¬ (25 ∣ 60)) h25
    have hcard_le : 5 ≤ Nat.card H := by
      have h1 := Subgroup.card_le_of_le hle
      have h2 := card_S5Sub
      omega
    have hcard_eq : Nat.card H = 5 := by
      rw [hk] at hcard_le ⊢
      have hk1 : k = 1 := by
        cases k with
        | zero => simp at hcard_le
        | succ m => omega
      rw [hk1, pow_one]
    have hsub : (S5Sub : Set A5) ⊆ (H : Set A5) := hle
    have hnc : (H : Set A5).ncard ≤ (S5Sub : Set A5).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      change Nat.card H ≤ Nat.card S5Sub
      rw [hcard_eq, card_S5Sub]
    exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hsub hnc (Set.toFinite _)).symm

private abbrev H5 : Subgroup A5 := Subgroup.normalizer (S5.toSubgroup : Set A5)

noncomputable local instance fintypeH5 : Fintype H5 := Fintype.ofFinite H5

private def t3p2 : T5 := mulT5 t3 t3
private def t3p3 : T5 := mulT5 t3p2 t3
private def t3p4 : T5 := mulT5 t3p3 t3

private def h5T5 : List T5 :=
  [t0, t3, t3p2, t3p3, t3p4, ts5, mulT5 t3 ts5, mulT5 t3p2 ts5, mulT5 t3p3 ts5, mulT5 t3p4 ts5]

private lemma mem_H5_iff (g : A5) : g ∈ H5 ↔ toT5 g ∈ h5T5 := by
  have hcheck : a5T5.all (fun u =>
      decide (((c5T5.all fun c => decide (mulT5 (mulT5 u c) (invT5 u) ∈ c5T5)) &&
        (c5T5.all fun c => decide (mulT5 (mulT5 (invT5 u) c) u ∈ c5T5))) =
        decide (u ∈ h5T5))) = true := by decide
  have h1 := of_decide_eq_true (List.all_eq_true.mp hcheck (toT5 g) (mem_a5T5 g))
  have hnorm_iff : g ∈ H5 ↔
      (∀ c ∈ c5T5, mulT5 (mulT5 (toT5 g) c) (invT5 (toT5 g)) ∈ c5T5) ∧
      (∀ c ∈ c5T5, mulT5 (mulT5 (invT5 (toT5 g)) c) (toT5 g) ∈ c5T5) := by
    rw [Subgroup.mem_normalizer_iff]
    constructor
    · intro hg
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · obtain ⟨x, rfl⟩ := exists_of_mem_a5T5 (by
          have : c5T5.all (fun t => decide (t ∈ a5T5)) = true := by decide
          exact of_decide_eq_true (List.all_eq_true.mp this c hc))
        have hgx := (hg x).mp ((mem_zpowers_r3_iff x).mpr hc)
        simpa [toT5_mul, toT5_inv] using (mem_zpowers_r3_iff (g * x * g⁻¹)).mp hgx
      · obtain ⟨x, rfl⟩ := exists_of_mem_a5T5 (by
          have : c5T5.all (fun t => decide (t ∈ a5T5)) = true := by decide
          exact of_decide_eq_true (List.all_eq_true.mp this c hc))
        have hxS : g * (g⁻¹ * x * g) * g⁻¹ ∈ S5.toSubgroup := by
          have : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
          rw [this]; exact (mem_zpowers_r3_iff x).mpr hc
        have hgx := (hg (g⁻¹ * x * g)).mpr hxS
        simpa [toT5_mul, toT5_inv] using (mem_zpowers_r3_iff (g⁻¹ * x * g)).mp hgx
    · rintro ⟨hfwd, hbwd⟩ x
      constructor
      · intro hx
        have hres := hfwd (toT5 x) ((mem_zpowers_r3_iff x).mp hx)
        exact (mem_zpowers_r3_iff (g * x * g⁻¹)).mpr (by simpa [toT5_mul, toT5_inv] using hres)
      · intro hgx
        have hres := hbwd (toT5 (g * x * g⁻¹)) ((mem_zpowers_r3_iff _).mp hgx)
        have hback : g⁻¹ * (g * x * g⁻¹) * g = x := by group
        have hmem := (mem_zpowers_r3_iff (g⁻¹ * (g * x * g⁻¹) * g)).mpr
          (by simpa [toT5_mul, toT5_inv] using hres)
        rwa [hback] at hmem
  rw [hnorm_iff]
  have hall :
      ((∀ c ∈ c5T5, mulT5 (mulT5 (toT5 g) c) (invT5 (toT5 g)) ∈ c5T5) ∧
       (∀ c ∈ c5T5, mulT5 (mulT5 (invT5 (toT5 g)) c) (toT5 g) ∈ c5T5)) ↔
      ((c5T5.all fun c => decide (mulT5 (mulT5 (toT5 g) c) (invT5 (toT5 g)) ∈ c5T5)) &&
       (c5T5.all fun c => decide (mulT5 (mulT5 (invT5 (toT5 g)) c) (toT5 g) ∈ c5T5))) = true := by
    simp [Bool.and_eq_true, List.all_eq_true]
  rw [hall, h1, decide_eq_true_iff]

private def r3p2 : A5 := r3 * r3
private def r3p3 : A5 := r3p2 * r3
private def r3p4 : A5 := r3p3 * r3

private lemma toT5_r3p :
    toT5 r3p2 = t3p2 ∧ toT5 r3p3 = t3p3 ∧ toT5 r3p4 = t3p4 := by
  have h3 := toT5_gens.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · simp [r3p2, t3p2, toT5_mul, h3]
  · simp [r3p3, r3p2, t3p3, t3p2, toT5_mul, h3]
  · simp [r3p4, r3p3, r3p2, t3p4, t3p3, t3p2, toT5_mul, h3]

private def h5Elems : List H5 :=
  [⟨1, (mem_H5_iff 1).mpr (by rw [show toT5 (1 : A5) = t0 from toT5_gens.1]; decide)⟩,
   ⟨r3, (mem_H5_iff r3).mpr (by rw [toT5_gens.2.2.2.2.2.1]; decide)⟩,
   ⟨r3p2, (mem_H5_iff r3p2).mpr (by rw [toT5_r3p.1]; decide)⟩,
   ⟨r3p3, (mem_H5_iff r3p3).mpr (by rw [toT5_r3p.2.1]; decide)⟩,
   ⟨r3p4, (mem_H5_iff r3p4).mpr (by rw [toT5_r3p.2.2]; decide)⟩,
   ⟨σ5, (mem_H5_iff σ5).mpr (by rw [toT5_σ5]; decide)⟩,
   ⟨r3 * σ5, (mem_H5_iff _).mpr (by rw [toT5_mul, toT5_gens.2.2.2.2.2.1, toT5_σ5]; decide)⟩,
   ⟨r3p2 * σ5, (mem_H5_iff _).mpr (by rw [toT5_mul, toT5_r3p.1, toT5_σ5]; decide)⟩,
   ⟨r3p3 * σ5, (mem_H5_iff _).mpr (by rw [toT5_mul, toT5_r3p.2.1, toT5_σ5]; decide)⟩,
   ⟨r3p4 * σ5, (mem_H5_iff _).mpr (by rw [toT5_mul, toT5_r3p.2.2, toT5_σ5]; decide)⟩]

private lemma h5Elems_map_toT5 : h5Elems.map (fun x : H5 => toT5 x.1) = h5T5 := by
  rcases toT5_gens with ⟨h0, _, _, _, _, h3, _⟩
  rcases toT5_r3p with ⟨hp2, hp3, hp4⟩
  simp only [h5Elems, h5T5, List.map_cons, List.map_nil, toT5_mul,
    show toT5 (1 : A5) = t0 from h0, h3, hp2, hp3, hp4, toT5_σ5]

private lemma h5Elems_nodup : h5Elems.Nodup := by
  have h : (h5Elems.map (fun x : H5 => toT5 x.1)).Nodup := by
    rw [h5Elems_map_toT5]; decide
  exact h.of_map _

private lemma mem_h5Elems (x : H5) : x ∈ h5Elems := by
  have ht : toT5 x.1 ∈ h5T5 := (mem_H5_iff x.1).mp x.2
  rw [← h5Elems_map_toT5, List.mem_map] at ht
  rcases ht with ⟨y, hy, hyEq⟩
  have hxy : y = x := Subtype.ext (toT5_injective hyEq)
  rwa [← hxy]

private lemma nat_card_H5 : Nat.card H5 = 10 := by
  classical
  rw [Nat.card_eq_fintype_card]
  have huniv : h5Elems.toFinset = (Finset.univ : Finset H5) := by ext x; simp [mem_h5Elems x]
  change (Finset.univ : Finset H5).card = 10
  rw [← huniv, List.toFinset_card_of_nodup h5Elems_nodup]
  rfl

private def h5CoordT5 (t : T5) : Bool × Fin 5 :=
  if t = t0 then (false, 0)
  else if t = t3 then (false, 1)
  else if t = t3p2 then (false, 2)
  else if t = t3p3 then (false, 3)
  else if t = t3p4 then (false, 4)
  else if t = ts5 then (true, 0)
  else if t = mulT5 t3 ts5 then (true, 1)
  else if t = mulT5 t3p2 ts5 then (true, 2)
  else if t = mulT5 t3p3 ts5 then (true, 3)
  else (true, 4)

private lemma h5CoordT5_mul :
    h5T5.all (fun a => h5T5.all (fun b =>
      let p1 := h5CoordT5 a
      let p2 := h5CoordT5 b
      decide (h5CoordT5 (mulT5 a b) =
        (xor p1.1 p2.1, ⟨(if p1.1 then p1.2.1 + 4 * p2.2.1 else p1.2.1 + p2.2.1) % 5,
          Nat.mod_lt _ (by decide)⟩)))) = true := by decide

private def h5SgnHom : H5 →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun x := if (h5CoordT5 (toT5 x.1)).1 then negOneMat1 else 1
  map_one' := by
    have h0 : toT5 ((1 : H5) : A5) = t0 := toT5_gens.1
    rw [h0]
    have hc : (h5CoordT5 t0).1 = false := by decide
    simp [hc]
  map_mul' x y := by
    have hx : toT5 x.1 ∈ h5T5 := (mem_H5_iff x.1).mp x.2
    have hy : toT5 y.1 ∈ h5T5 := (mem_H5_iff y.1).mp y.2
    have hm := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h5CoordT5_mul _ hx) _ hy)
    have hmulT5 : toT5 ((x * y : H5) : A5) = mulT5 (toT5 x.1) (toT5 y.1) := toT5_mul x.1 y.1
    rw [hmulT5, hm]
    cases (h5CoordT5 (toT5 x.1)).1 <;> cases (h5CoordT5 (toT5 y.1)).1 <;>
      simp [negOneMat1_sq]

private lemma phiSub1_poly : (phiC - 1) ^ 2 + (phiC - 1) - 1 = 0 := by
  have hs := s5_sq; unfold phiC; linear_combination (1 / 4 : ℂ) * hs

private lemma phiBarSub1_poly : (phiBarC - 1) ^ 2 + (phiBarC - 1) - 1 = 0 := by
  have hs := s5_sq; unfold phiBarC; linear_combination (1 / 4 : ℂ) * hs

private noncomputable def h5DihHom (t : ℂ) (ht : t ^ 2 + t - 1 = 0) : H5 →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := dihMat t (h5CoordT5 (toT5 x.1)).1 (h5CoordT5 (toT5 x.1)).2.1
  map_one' := by
    have h0 : toT5 ((1 : H5) : A5) = t0 := toT5_gens.1
    rw [h0]
    have hc : h5CoordT5 t0 = (false, 0) := by decide
    simp [hc, dihMat]
  map_mul' x y := by
    have hx : toT5 x.1 ∈ h5T5 := (mem_H5_iff x.1).mp x.2
    have hy : toT5 y.1 ∈ h5T5 := (mem_H5_iff y.1).mp y.2
    have hm := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h5CoordT5_mul _ hx) _ hy)
    have hmulT5 : toT5 ((x * y : H5) : A5) = mulT5 (toT5 x.1) (toT5 y.1) := toT5_mul x.1 y.1
    rw [hmulT5, hm]
    simpa using (dihMat_mul (n := 5) (by decide) (dihR_pow_five ht)
      (h5CoordT5 (toT5 x.1)).1 (h5CoordT5 (toT5 y.1)).1
      (h5CoordT5 (toT5 x.1)).2.1 (h5CoordT5 (toT5 y.1)).2.1).symm

private def repsH5 : Fin 4 → H5 :=
  ![⟨1, (mem_H5_iff 1).mpr (by rw [show toT5 (1 : A5) = t0 from toT5_gens.1]; decide)⟩,
    ⟨r3, (mem_H5_iff r3).mpr (by rw [toT5_gens.2.2.2.2.2.1]; decide)⟩,
    ⟨r3p2, (mem_H5_iff r3p2).mpr (by rw [toT5_r3p.1]; decide)⟩,
    ⟨σ5, (mem_H5_iff σ5).mpr (by rw [toT5_σ5]; decide)⟩]

private def repsH5T5 : Fin 4 → T5 := ![t0, t3, t3p2, ts5]

private lemma toT5_repsH5 (j : Fin 4) : toT5 (repsH5 j).1 = repsH5T5 j := by
  fin_cases j
  · exact toT5_gens.1
  · exact toT5_gens.2.2.2.2.2.1
  · exact toT5_r3p.1
  · exact toT5_σ5

private def clsH5T5 (t : T5) : Fin 4 :=
  let p := h5CoordT5 t
  if p.1 then 3
  else if p.2 = 0 then 0
  else if p.2 = 1 ∨ p.2 = 4 then 1
  else 2

private def clsH5 (x : H5) : Fin 4 := clsH5T5 (toT5 x.1)

private lemma clsH5_conj : ∀ x : H5, IsConj (repsH5 (clsH5 x)) x := by
  have hcheck : h5T5.all (fun t => h5T5.any (fun u =>
      decide (mulT5 (mulT5 u (repsH5T5 (clsH5T5 t))) (invT5 u) = t))) = true := by decide
  intro x
  have hx : toT5 x.1 ∈ h5T5 := (mem_H5_iff x.1).mp x.2
  have h1 := List.all_eq_true.mp hcheck (toT5 x.1) hx
  rw [List.any_eq_true] at h1
  rcases h1 with ⟨u, hu_mem, hu_eq⟩
  rw [← h5Elems_map_toT5, List.mem_map] at hu_mem
  rcases hu_mem with ⟨h, _, rfl⟩
  have hteq : toT5 ((h * repsH5 (clsH5 x) * h⁻¹ : H5) : A5) = toT5 x.1 := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, toT5_mul, toT5_mul, toT5_inv,
      toT5_repsH5]
    exact of_decide_eq_true hu_eq
  have hheq : h * repsH5 (clsH5 x) * h⁻¹ = x := Subtype.ext (toT5_injective hteq)
  refine ⟨Units.mk h h⁻¹ (mul_inv_cancel h) (inv_mul_cancel h), ?_⟩
  change h * repsH5 (clsH5 x) = x * h
  calc h * repsH5 (clsH5 x) = (h * repsH5 (clsH5 x) * h⁻¹) * h := by group
    _ = x * h := by rw [hheq]

private lemma inv_conj_H5 : ∀ x : H5, IsConj x x⁻¹ := by
  have hcheck : h5T5.all (fun t => h5T5.any (fun u =>
      decide (mulT5 (mulT5 u t) (invT5 u) = invT5 t))) = true := by decide
  intro x
  have hx : toT5 x.1 ∈ h5T5 := (mem_H5_iff x.1).mp x.2
  have h1 := List.all_eq_true.mp hcheck (toT5 x.1) hx
  rw [List.any_eq_true] at h1
  rcases h1 with ⟨u, hu_mem, hu_eq⟩
  rw [← h5Elems_map_toT5, List.mem_map] at hu_mem
  rcases hu_mem with ⟨h, _, rfl⟩
  have hteq : toT5 ((h * x * h⁻¹ : H5) : A5) = toT5 ((x⁻¹ : H5) : A5) := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv,
      toT5_mul, toT5_mul, toT5_inv, toT5_inv]
    exact of_decide_eq_true hu_eq
  have hheq : h * x * h⁻¹ = x⁻¹ := Subtype.ext (toT5_injective hteq)
  refine ⟨Units.mk h h⁻¹ (mul_inv_cancel h) (inv_mul_cancel h), ?_⟩
  change h * x = x⁻¹ * h
  calc h * x = (h * x * h⁻¹) * h := by group
    _ = x⁻¹ * h := by rw [hheq]

private lemma sum_H5_eq (f : H5 → ℂ) : ∑ x : H5, f x = (h5Elems.map f).sum := by
  classical
  have huniv : h5Elems.toFinset = (Finset.univ : Finset H5) := by ext x; simp [mem_h5Elems x]
  rw [← huniv, List.sum_toFinset f h5Elems_nodup]

private noncomputable def rho1H5 : Representation ℂ H5 (Fin 1 → ℂ) :=
  repOfMatrixHom
    { toFun := fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)
      map_one' := rfl
      map_mul' := fun _ _ => (mul_one 1).symm }
private noncomputable def rhoSgnH5 : Representation ℂ H5 (Fin 1 → ℂ) := repOfMatrixHom h5SgnHom
private noncomputable def rhoA5H5 : Representation ℂ H5 (Fin 2 → ℂ) :=
  repOfMatrixHom (h5DihHom (phiC - 1) phiSub1_poly)
private noncomputable def rhoB5H5 : Representation ℂ H5 (Fin 2 → ℂ) :=
  repOfMatrixHom (h5DihHom (phiBarC - 1) phiBarSub1_poly)

private lemma rho1H5_char (x : H5) : rho1H5.character x = 1 := by
  rw [rho1H5, repOfMatrixHom_char_eq]; simp [Matrix.trace]

private lemma rhoSgnH5_char (x : H5) :
    rhoSgnH5.character x = if (h5CoordT5 (toT5 x.1)).1 then -1 else 1 := by
  rw [rhoSgnH5, repOfMatrixHom_char_eq]
  dsimp [h5SgnHom]
  by_cases hb : (h5CoordT5 (toT5 x.1)).1 = true <;> simp [hb, negOneMat1, Matrix.trace]

private lemma rhoDihH5_char_reps (t : ℂ) (ht : t ^ 2 + t - 1 = 0) :
    let ρ := repOfMatrixHom (h5DihHom t ht)
    ρ.character (repsH5 0) = 2 ∧
    ρ.character (repsH5 1) = t ∧
    ρ.character (repsH5 2) = t ^ 2 - 2 ∧
    ρ.character (repsH5 3) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [repOfMatrixHom_char_eq]; dsimp [h5DihHom]; rw [toT5_repsH5 0]
    have hc : h5CoordT5 (repsH5T5 0) = (false, 0) := by decide
    rw [hc]; exact (dihMat_traces t).1
  · rw [repOfMatrixHom_char_eq]; dsimp [h5DihHom]; rw [toT5_repsH5 1]
    have hc : h5CoordT5 (repsH5T5 1) = (false, 1) := by decide
    rw [hc]; exact (dihMat_traces t).2.1
  · rw [repOfMatrixHom_char_eq]; dsimp [h5DihHom]; rw [toT5_repsH5 2]
    have hc : h5CoordT5 (repsH5T5 2) = (false, 2) := by decide
    rw [hc]; exact (dihMat_traces t).2.2.1
  · rw [repOfMatrixHom_char_eq]; dsimp [h5DihHom]; rw [toT5_repsH5 3]
    have hc : h5CoordT5 (repsH5T5 3) = (true, 0) := by decide
    rw [hc]; exact (dihMat_traces t).2.2.2

private lemma rhoA5H5_char_eq (x : H5) :
    rhoA5H5.character x =
      if clsH5 x = 0 then 2
      else if clsH5 x = 1 then phiC - 1
      else if clsH5 x = 2 then phiBarC - 1
      else 0 := by
  rw [rep_char_conj_eq rhoA5H5 (clsH5_conj x)]
  rcases rhoDihH5_char_reps (phiC - 1) phiSub1_poly with ⟨c0, c1, c2, c3⟩
  have hsq : (phiC - 1) ^ 2 - 2 = phiBarC - 1 := by
    have hs := s5_sq; unfold phiC phiBarC; linear_combination (1 / 4 : ℂ) * hs
  generalize clsH5 x = j
  fin_cases j
  · simpa [rhoA5H5] using c0
  · simpa [rhoA5H5] using c1
  · simpa [rhoA5H5, hsq] using c2
  · simpa [rhoA5H5] using c3

private lemma rhoB5H5_char_eq (x : H5) :
    rhoB5H5.character x =
      if clsH5 x = 0 then 2
      else if clsH5 x = 1 then phiBarC - 1
      else if clsH5 x = 2 then phiC - 1
      else 0 := by
  rw [rep_char_conj_eq rhoB5H5 (clsH5_conj x)]
  rcases rhoDihH5_char_reps (phiBarC - 1) phiBarSub1_poly with ⟨c0, c1, c2, c3⟩
  have hsq : (phiBarC - 1) ^ 2 - 2 = phiC - 1 := by
    have hs := s5_sq; unfold phiC phiBarC; linear_combination (1 / 4 : ℂ) * hs
  generalize clsH5 x = j
  fin_cases j
  · simpa [rhoB5H5] using c0
  · simpa [rhoB5H5] using c1
  · simpa [rhoB5H5, hsq] using c2
  · simpa [rhoB5H5] using c3

private noncomputable def chi1H5 : IrreducibleCharacter H5 where
  degree := 1
  positive := by decide
  values := rho1H5.character
  realized := ⟨rho1H5, isIrreducible_of_char_norm_one (by decide) rho1H5 (by
    rw [sum_H5_eq, nat_card_H5]
    simp [h5Elems, rho1H5_char]
    norm_num), rfl⟩

private noncomputable def chiSgnH5 : IrreducibleCharacter H5 where
  degree := 1
  positive := by decide
  values := rhoSgnH5.character
  realized := ⟨rhoSgnH5, isIrreducible_of_char_norm_one (by decide) rhoSgnH5 (by
    rw [sum_H5_eq, nat_card_H5]
    have hsq : ∀ x : H5, rhoSgnH5.character x * rhoSgnH5.character x⁻¹ = 1 := fun x => by
      rw [rep_char_conj_eq rhoSgnH5 (inv_conj_H5 x), rhoSgnH5_char]; split_ifs <;> norm_num
    simp [h5Elems, hsq]
    norm_num), rfl⟩

private noncomputable def chiA5H5 : IrreducibleCharacter H5 where
  degree := 2
  positive := by decide
  values := rhoA5H5.character
  realized := ⟨rhoA5H5, isIrreducible_of_char_norm_one (by decide) rhoA5H5 (by
    rw [sum_H5_eq, nat_card_H5]
    have hinv : ∀ x : H5, rhoA5H5.character x⁻¹ = rhoA5H5.character x := fun x =>
      rep_char_conj_eq rhoA5H5 (inv_conj_H5 x)
    simp_rw [hinv, rhoA5H5_char_eq]
    rcases toT5_gens with ⟨ht0, _, _, _, _, ht3, _⟩
    rcases toT5_r3p with ⟨hp2, hp3, hp4⟩
    simp only [h5Elems, clsH5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      toT5_mul, show toT5 (1 : A5) = t0 from ht0, ht3, hp2, hp3, hp4, toT5_σ5]
    have hc0 : clsH5T5 t0 = 0 := by decide
    have hc1 : clsH5T5 t3 = 1 := by decide
    have hc2 : clsH5T5 t3p2 = 2 := by decide
    have hc3 : clsH5T5 t3p3 = 2 := by decide
    have hc4 : clsH5T5 t3p4 = 1 := by decide
    have hc5 : clsH5T5 ts5 = 3 := by decide
    have hc6 : clsH5T5 (mulT5 t3 ts5) = 3 := by decide
    have hc7 : clsH5T5 (mulT5 t3p2 ts5) = 3 := by decide
    have hc8 : clsH5T5 (mulT5 t3p3 ts5) = 3 := by decide
    have hc9 : clsH5T5 (mulT5 t3p4 ts5) = 3 := by decide
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9]
    simp only [Fin.reduceEq, ↓reduceIte]
    have hs := s5_sq
    unfold phiC phiBarC
    norm_num
    linear_combination hs), rfl⟩

private noncomputable def chiB5H5 : IrreducibleCharacter H5 where
  degree := 2
  positive := by decide
  values := rhoB5H5.character
  realized := ⟨rhoB5H5, isIrreducible_of_char_norm_one (by decide) rhoB5H5 (by
    rw [sum_H5_eq, nat_card_H5]
    have hinv : ∀ x : H5, rhoB5H5.character x⁻¹ = rhoB5H5.character x := fun x =>
      rep_char_conj_eq rhoB5H5 (inv_conj_H5 x)
    simp_rw [hinv, rhoB5H5_char_eq]
    rcases toT5_gens with ⟨ht0, _, _, _, _, ht3, _⟩
    rcases toT5_r3p with ⟨hp2, hp3, hp4⟩
    simp only [h5Elems, clsH5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      toT5_mul, show toT5 (1 : A5) = t0 from ht0, ht3, hp2, hp3, hp4, toT5_σ5]
    have hc0 : clsH5T5 t0 = 0 := by decide
    have hc1 : clsH5T5 t3 = 1 := by decide
    have hc2 : clsH5T5 t3p2 = 2 := by decide
    have hc3 : clsH5T5 t3p3 = 2 := by decide
    have hc4 : clsH5T5 t3p4 = 1 := by decide
    have hc5 : clsH5T5 ts5 = 3 := by decide
    have hc6 : clsH5T5 (mulT5 t3 ts5) = 3 := by decide
    have hc7 : clsH5T5 (mulT5 t3p2 ts5) = 3 := by decide
    have hc8 : clsH5T5 (mulT5 t3p3 ts5) = 3 := by decide
    have hc9 : clsH5T5 (mulT5 t3p4 ts5) = 3 := by decide
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9]
    simp only [Fin.reduceEq, ↓reduceIte]
    have hs := s5_sq
    unfold phiC phiBarC
    norm_num
    linear_combination hs), rfl⟩

private noncomputable def allCharsH5 : Fin 4 → IrreducibleCharacter H5
  | 0 => chi1H5
  | 1 => chiSgnH5
  | 2 => chiA5H5
  | 3 => chiB5H5

private lemma allCharsH5_injective : Function.Injective (fun i => (allCharsH5 i).values) := by
  have hphi_ne : phiC - 1 ≠ phiBarC - 1 := by
    intro h
    have : s5 = 0 := by unfold phiC phiBarC at h; linear_combination h
    exact s5_ne_zero this
  have hv0 : ∀ i : Fin 4, (allCharsH5 i).values (repsH5 0) = (![(1 : ℂ), 1, 2, 2] : Fin 4 → ℂ) i := by
    intro i
    match i with
    | 0 => exact rho1H5_char _
    | 1 =>
      change rhoSgnH5.character (repsH5 0) = 1
      rw [rhoSgnH5_char, toT5_repsH5 0]
      have : (h5CoordT5 (repsH5T5 0)).1 = false := by decide
      simp [this]
    | 2 => exact (rhoDihH5_char_reps (phiC - 1) phiSub1_poly).1
    | 3 => exact (rhoDihH5_char_reps (phiBarC - 1) phiBarSub1_poly).1
  have hv3 : ∀ i : Fin 4, (allCharsH5 i).values (repsH5 3) = (![(1 : ℂ), -1, 0, 0] : Fin 4 → ℂ) i := by
    intro i
    match i with
    | 0 => exact rho1H5_char _
    | 1 =>
      change rhoSgnH5.character (repsH5 3) = -1
      rw [rhoSgnH5_char, toT5_repsH5 3]
      have : (h5CoordT5 (repsH5T5 3)).1 = true := by decide
      simp [this]
    | 2 => exact (rhoDihH5_char_reps (phiC - 1) phiSub1_poly).2.2.2
    | 3 => exact (rhoDihH5_char_reps (phiBarC - 1) phiBarSub1_poly).2.2.2
  have hv1A : chiA5H5.values (repsH5 1) = phiC - 1 :=
    (rhoDihH5_char_reps (phiC - 1) phiSub1_poly).2.1
  have hv1B : chiB5H5.values (repsH5 1) = phiBarC - 1 :=
    (rhoDihH5_char_reps (phiBarC - 1) phiBarSub1_poly).2.1
  intro i j hij
  have h0 : (allCharsH5 i).values (repsH5 0) = (allCharsH5 j).values (repsH5 0) :=
    congrFun hij (repsH5 0)
  have h3 : (allCharsH5 i).values (repsH5 3) = (allCharsH5 j).values (repsH5 3) :=
    congrFun hij (repsH5 3)
  have h1 : (allCharsH5 i).values (repsH5 1) = (allCharsH5 j).values (repsH5 1) :=
    congrFun hij (repsH5 1)
  rw [hv0 i, hv0 j] at h0
  rw [hv3 i, hv3 j] at h3
  match i, j with
  | 0, 0 => rfl
  | 1, 1 => rfl
  | 2, 2 => rfl
  | 3, 3 => rfl
  | 0, 1 => simp at h3; norm_num at h3
  | 1, 0 => simp at h3; norm_num at h3
  | 0, 2 => simp at h0
  | 2, 0 => simp at h0
  | 0, 3 => simp at h0
  | 3, 0 => simp at h0
  | 1, 2 => simp at h0
  | 2, 1 => simp at h0
  | 1, 3 => simp at h0
  | 3, 1 => simp at h0
  | 2, 3 => exact False.elim (hphi_ne (hv1A.symm.trans (h1.trans hv1B)))
  | 3, 2 => exact False.elim (hphi_ne (hv1A.symm.trans (h1.symm.trans hv1B)))

private lemma irrep_H5_complete (φ : IrreducibleCharacter H5) : ∃ i : Fin 4, φ = allCharsH5 i :=
  irrep_eq_one_of_complete_list repsH5 clsH5 clsH5_conj inv_conj_H5 allCharsH5 allCharsH5_injective φ

private lemma restrictedCentralValue_H5_eq (φ : IrreducibleCharacter H5) (j : Fin 5) :
    restrictedCentralValue H5 φ (repsA5 j) =
      ((h5Elems.map fun x : H5 => if clsA5 x.1 = j then φ.values x else 0).sum) / (φ.degree : ℂ) := by
  unfold restrictedCentralValue
  congr 1
  have hsum_gen : ∀ (instF : Fintype H5) (f : H5 → ℂ),
      @Finset.sum H5 ℂ _ (@Finset.univ H5 instF) f = (h5Elems.map f).sum := by
    intro instF f
    rw [Subsingleton.elim instF fintypeH5]
    exact sum_H5_eq f
  rw [hsum_gen]
  congr 1
  apply List.map_congr_left
  intro x _
  by_cases h : clsA5 x.1 = j
  · have hc : IsConj (repsA5 j) x.1 := (isConj_repsA5_iff j x.1).mpr h
    rw [if_pos hc, if_pos h]
  · have hc : ¬ IsConj (repsA5 j) x.1 := fun hh => h ((isConj_repsA5_iff j x.1).mp hh)
    rw [if_neg hc, if_neg h]

private lemma inducesToBlock_H5_all {P : Ideal AlgebraicIntegers} (hmax : P.IsMaximal)
    (h5P : ((5 : ℕ) : AlgebraicIntegers) ∈ P) (φ : IrreducibleCharacter H5) :
    InducesToBlock P H5 φ chi1A5 := by
  obtain ⟨i, rfl⟩ := irrep_H5_complete φ
  rw [inducesToBlock_A5_iff_reps]
  rcases centralValue_chi1A5 with ⟨a0, a1, a2, a3, a4⟩
  rcases toT5_gens with ⟨ht0, _, _, _, _, ht3, _⟩
  rcases toT5_r3p with ⟨hp2, hp3, hp4⟩
  have hcls0 : clsT5 t0 = 0 := by decide
  have hcls1 : clsT5 t3 = 3 := by decide
  have hcls2 : clsT5 t3p2 = 4 := by decide
  have hcls3 : clsT5 t3p3 = 4 := by decide
  have hcls4 : clsT5 t3p4 = 3 := by decide
  have hcls5 : clsT5 ts5 = 1 := by decide
  have hcls6 : clsT5 (mulT5 t3 ts5) = 1 := by decide
  have hcls7 : clsT5 (mulT5 t3p2 ts5) = 1 := by decide
  have hcls8 : clsT5 (mulT5 t3p3 ts5) = 1 := by decide
  have hcls9 : clsT5 (mulT5 t3p4 ts5) = 1 := by decide
  have hstep : ∀ (ψ : IrreducibleCharacter H5) (j : Fin 5),
      restrictedCentralValue H5 ψ (repsA5 j) =
        ((if (0 : Fin 5) = j then ψ.values ⟨1, (mem_H5_iff 1).mpr (by rw [show toT5 (1 : A5) = t0 from ht0]; decide)⟩ else 0) +
         (if (3 : Fin 5) = j then ψ.values ⟨r3, (mem_H5_iff r3).mpr (by rw [ht3]; decide)⟩ else 0) +
         (if (4 : Fin 5) = j then ψ.values ⟨r3p2, (mem_H5_iff r3p2).mpr (by rw [hp2]; decide)⟩ else 0) +
         (if (4 : Fin 5) = j then ψ.values ⟨r3p3, (mem_H5_iff r3p3).mpr (by rw [hp3]; decide)⟩ else 0) +
         (if (3 : Fin 5) = j then ψ.values ⟨r3p4, (mem_H5_iff r3p4).mpr (by rw [hp4]; decide)⟩ else 0) +
         (if (1 : Fin 5) = j then ψ.values ⟨σ5, (mem_H5_iff σ5).mpr (by rw [toT5_σ5]; decide)⟩ else 0) +
         (if (1 : Fin 5) = j then ψ.values ⟨r3 * σ5, (mem_H5_iff _).mpr (by rw [toT5_mul, ht3, toT5_σ5]; decide)⟩ else 0) +
         (if (1 : Fin 5) = j then ψ.values ⟨r3p2 * σ5, (mem_H5_iff _).mpr (by rw [toT5_mul, hp2, toT5_σ5]; decide)⟩ else 0) +
         (if (1 : Fin 5) = j then ψ.values ⟨r3p3 * σ5, (mem_H5_iff _).mpr (by rw [toT5_mul, hp3, toT5_σ5]; decide)⟩ else 0) +
         (if (1 : Fin 5) = j then ψ.values ⟨r3p4 * σ5, (mem_H5_iff _).mpr (by rw [toT5_mul, hp4, toT5_σ5]; decide)⟩ else 0)) /
          (ψ.degree : ℂ) := by
    intro ψ j
    rw [restrictedCentralValue_H5_eq]
    simp only [h5Elems, clsA5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      toT5_mul, show toT5 (1 : A5) = t0 from ht0, ht3, hp2, hp3, hp4, toT5_σ5,
      hcls0, hcls1, hcls2, hcls3, hcls4, hcls5, hcls6, hcls7, hcls8, hcls9]
    ring
  intro j
  rw [hstep]
  match i with
  | 0 =>
    match j with
    | 0 =>
      change Congruent P _ (centralValue chi1A5 r0); rw [a0]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH5, chi1H5, rho1H5_char]
      exact congruent_of_int_mul h5P 0 (by norm_num)
    | 1 =>
      change Congruent P _ (centralValue chi1A5 r1); rw [a1]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH5, chi1H5, rho1H5_char]
      exact congruent_of_int_mul h5P (-2) (by norm_num)
    | 2 =>
      change Congruent P _ (centralValue chi1A5 r2); rw [a2]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH5, chi1H5]
      exact congruent_of_int_mul h5P (-4) (by norm_num)
    | 3 =>
      change Congruent P _ (centralValue chi1A5 r3); rw [a3]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH5, chi1H5, rho1H5_char]
      exact congruent_of_int_mul h5P (-2) (by norm_num)
    | 4 =>
      change Congruent P _ (centralValue chi1A5 r4); rw [a4]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH5, chi1H5, rho1H5_char]
      exact congruent_of_int_mul h5P (-2) (by norm_num)
  | 1 =>
    have hcd0 : (h5CoordT5 t0).1 = false := by decide
    have hcd1 : (h5CoordT5 t3).1 = false := by decide
    have hcd2 : (h5CoordT5 t3p2).1 = false := by decide
    have hcd3 : (h5CoordT5 t3p3).1 = false := by decide
    have hcd4 : (h5CoordT5 t3p4).1 = false := by decide
    have hcd5 : (h5CoordT5 ts5).1 = true := by decide
    have hcd6 : (h5CoordT5 (mulT5 t3 ts5)).1 = true := by decide
    have hcd7 : (h5CoordT5 (mulT5 t3p2 ts5)).1 = true := by decide
    have hcd8 : (h5CoordT5 (mulT5 t3p3 ts5)).1 = true := by decide
    have hcd9 : (h5CoordT5 (mulT5 t3p4 ts5)).1 = true := by decide
    match j with
    | 0 =>
      change Congruent P _ (centralValue chi1A5 r0); rw [a0]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH5, chiSgnH5, rhoSgnH5_char,
        show toT5 (1 : A5) = t0 from ht0, hcd0, Bool.false_eq_true]
      exact congruent_of_int_mul h5P 0 (by norm_num)
    | 1 =>
      change Congruent P _ (centralValue chi1A5 r1); rw [a1]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH5, chiSgnH5, rhoSgnH5_char,
        toT5_mul, ht3, hp2, hp3, hp4, toT5_σ5, hcd5, hcd6, hcd7, hcd8, hcd9]
      exact congruent_of_int_mul h5P (-4) (by norm_num)
    | 2 =>
      change Congruent P _ (centralValue chi1A5 r2); rw [a2]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH5, chiSgnH5]
      exact congruent_of_int_mul h5P (-4) (by norm_num)
    | 3 =>
      change Congruent P _ (centralValue chi1A5 r3); rw [a3]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH5, chiSgnH5, rhoSgnH5_char,
        ht3, hp4, hcd1, hcd4, Bool.false_eq_true]
      exact congruent_of_int_mul h5P (-2) (by norm_num)
    | 4 =>
      change Congruent P _ (centralValue chi1A5 r4); rw [a4]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH5, chiSgnH5, rhoSgnH5_char,
        hp2, hp3, hcd2, hcd3, Bool.false_eq_true]
      exact congruent_of_int_mul h5P (-2) (by norm_num)
  | 2 =>
    have hch0 : clsH5T5 t0 = 0 := by decide
    have hch1 : clsH5T5 t3 = 1 := by decide
    have hch2 : clsH5T5 t3p2 = 2 := by decide
    have hch3 : clsH5T5 t3p3 = 2 := by decide
    have hch4 : clsH5T5 t3p4 = 1 := by decide
    have hch5 : clsH5T5 ts5 = 3 := by decide
    have hch6 : clsH5T5 (mulT5 t3 ts5) = 3 := by decide
    have hch7 : clsH5T5 (mulT5 t3p2 ts5) = 3 := by decide
    have hch8 : clsH5T5 (mulT5 t3p3 ts5) = 3 := by decide
    have hch9 : clsH5T5 (mulT5 t3p4 ts5) = 3 := by decide
    match j with
    | 0 =>
      change Congruent P _ (centralValue chi1A5 r0); rw [a0]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH5, chiA5H5, rhoA5H5_char_eq, clsH5,
        show toT5 (1 : A5) = t0 from ht0, hch0]
      exact congruent_of_int_mul h5P 0 (by norm_num)
    | 1 =>
      change Congruent P _ (centralValue chi1A5 r1); rw [a1]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH5, chiA5H5, rhoA5H5_char_eq, clsH5,
        toT5_mul, ht3, hp2, hp3, hp4, toT5_σ5, hch5, hch6, hch7, hch8, hch9]
      exact congruent_of_int_mul h5P (-3) (by norm_num)
    | 2 =>
      change Congruent P _ (centralValue chi1A5 r2); rw [a2]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH5, chiA5H5]
      exact congruent_of_int_mul h5P (-4) (by norm_num)
    | 3 =>
      change Congruent P _ (centralValue chi1A5 r3); rw [a3]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH5, chiA5H5, rhoA5H5_char_eq, clsH5,
        ht3, hp4, hch1, hch4]
      exact congruent_of_phi_lin hmax h5P 1 0 (-2) (by norm_num; ring)
    | 4 =>
      change Congruent P _ (centralValue chi1A5 r4); rw [a4]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH5, chiA5H5, rhoA5H5_char_eq, clsH5,
        hp2, hp3, hch2, hch3]
      exact congruent_of_phi_lin hmax h5P 0 1 (-2) (by norm_num; ring)
  | 3 =>
    have hch0 : clsH5T5 t0 = 0 := by decide
    have hch1 : clsH5T5 t3 = 1 := by decide
    have hch2 : clsH5T5 t3p2 = 2 := by decide
    have hch3 : clsH5T5 t3p3 = 2 := by decide
    have hch4 : clsH5T5 t3p4 = 1 := by decide
    have hch5 : clsH5T5 ts5 = 3 := by decide
    have hch6 : clsH5T5 (mulT5 t3 ts5) = 3 := by decide
    have hch7 : clsH5T5 (mulT5 t3p2 ts5) = 3 := by decide
    have hch8 : clsH5T5 (mulT5 t3p3 ts5) = 3 := by decide
    have hch9 : clsH5T5 (mulT5 t3p4 ts5) = 3 := by decide
    match j with
    | 0 =>
      change Congruent P _ (centralValue chi1A5 r0); rw [a0]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH5, chiB5H5, rhoB5H5_char_eq, clsH5,
        show toT5 (1 : A5) = t0 from ht0, hch0]
      exact congruent_of_int_mul h5P 0 (by norm_num)
    | 1 =>
      change Congruent P _ (centralValue chi1A5 r1); rw [a1]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH5, chiB5H5, rhoB5H5_char_eq, clsH5,
        toT5_mul, ht3, hp2, hp3, hp4, toT5_σ5, hch5, hch6, hch7, hch8, hch9]
      exact congruent_of_int_mul h5P (-3) (by norm_num)
    | 2 =>
      change Congruent P _ (centralValue chi1A5 r2); rw [a2]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH5, chiB5H5]
      exact congruent_of_int_mul h5P (-4) (by norm_num)
    | 3 =>
      change Congruent P _ (centralValue chi1A5 r3); rw [a3]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH5, chiB5H5, rhoB5H5_char_eq, clsH5,
        ht3, hp4, hch1, hch4]
      exact congruent_of_phi_lin hmax h5P 0 1 (-2) (by norm_num; ring)
    | 4 =>
      change Congruent P _ (centralValue chi1A5 r4); rw [a4]
      simp only [Fin.reduceEq, ↓reduceIte, allCharsH5, chiB5H5, rhoB5H5_char_eq, clsH5,
        hp2, hp3, hch2, hch3]
      exact congruent_of_phi_lin hmax h5P 1 0 (-2) (by norm_num; ring)

private lemma card_inducesToBlock_H5 {P : Ideal AlgebraicIntegers} (hmax : P.IsMaximal)
    (h5P : ((5 : ℕ) : AlgebraicIntegers) ∈ P) :
    Nat.card {φ : IrreducibleCharacter H5 // InducesToBlock P H5 φ chi1A5} = 4 := by
  have hinj : Function.Injective allCharsH5 := fun i j hij =>
    allCharsH5_injective (congrArg IrreducibleCharacter.values hij)
  let f : Fin 4 → {φ : IrreducibleCharacter H5 // InducesToBlock P H5 φ chi1A5} :=
    fun i => ⟨allCharsH5 i, inducesToBlock_H5_all hmax h5P (allCharsH5 i)⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun _ _ h => hinj (congrArg Subtype.val h),
     fun ⟨φ, _⟩ => let ⟨i, hi⟩ := irrep_H5_complete φ; ⟨i, Subtype.ext hi.symm⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij)]
  simp

-- =====================================================================
-- Section 6: Final assembly for A5 and full H1 theorem
-- =====================================================================

private lemma sameBlock_congr_card {G : Type*} [Group G] {P : Ideal AlgebraicIntegers}
    {χ₁ χ₂ : IrreducibleCharacter G} (h12 : SameBlock P χ₁ χ₂) :
    Nat.card {θ : IrreducibleCharacter G // SameBlock P θ χ₁} =
      Nat.card {θ : IrreducibleCharacter G // SameBlock P θ χ₂} := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun θ =>
    ⟨fun h => sameBlock_trans h h12, fun h => sameBlock_trans h (sameBlock_symm h12)⟩

private lemma inducesToBlock_congr_card {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    {P : Ideal AlgebraicIntegers} {χ₁ χ₂ : IrreducibleCharacter G} (h12 : SameBlock P χ₁ χ₂) :
    Nat.card {φ : IrreducibleCharacter H // InducesToBlock P H φ χ₁} =
      Nat.card {φ : IrreducibleCharacter H // InducesToBlock P H φ χ₂} := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun φ =>
    ⟨fun h g => congruent_trans (h g) (h12 g),
     fun h g => congruent_trans (h g) (congruent_symm (h12 g))⟩

private lemma prime_padicVal_60_eq_one {p : ℕ} (hp : p.Prime) (hv : padicValNat p 60 = 1) :
    p = 3 ∨ p = 5 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hdvd : p ∣ 60 := by
    by_contra hndvd
    have h0 : padicValNat p 60 = 0 := padicValNat.eq_zero_of_not_dvd hndvd
    omega
  have hle : p ≤ 60 := Nat.le_of_dvd (by decide) hdvd
  have hne2 : p ≠ 2 := by
    intro h2; subst h2
    have hv2 : padicValNat 2 60 = 2 := by
      have : (60 : ℕ) = 2 ^ 2 * 15 := by decide
      rw [this, padicValNat.mul (by decide) (by decide), padicValNat.prime_pow]
      have h0 : padicValNat 2 15 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      omega
    omega
  have h235 : p = 2 ∨ p = 3 ∨ p = 5 := by
    have hdec : ∀ n : Fin 61, n.1.Prime → n.1 ∣ 60 → n.1 = 2 ∨ n.1 = 3 ∨ n.1 = 5 := by decide
    exact hdec ⟨p, Nat.lt_succ_of_le hle⟩ hp hdvd
  rcases h235 with rfl | rfl | rfl
  · exact False.elim (hne2 rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem dade_le_100_non_solvable :
    OMA.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro G _ _ hcard hnsolv p hp hv _ S P hmax hpP χ hndvd
  obtain ⟨e⟩ := non_solvable_card_le_100_iso_A5 G hcard hnsolv
  have hcard60 : Nat.card G = 60 := by
    rw [Nat.card_congr e.toEquiv, nat_card_A5]
  rw [hcard60] at hv
  rcases prime_padicVal_60_eq_one hp hv with rfl | rfl
  · refine dade_transfer_mulEquiv e S P χ fun S' χ' hdeg => ?_
    rw [dade_sylow_conj_invariant (by decide) S3 S' P χ']
    obtain ⟨i, rfl⟩ := irrep_A5_complete χ'
    have hsb : SameBlock P (allCharsA5 i) chi1A5 := by
      fin_cases i
      · exact fun g => congruent_refl P _
      · exact False.elim (hndvd (by simpa [allCharsA5, chi3aA5] using hdeg.symm ▸ dvd_refl 3))
      · exact False.elim (hndvd (by simpa [allCharsA5, chi3bA5] using hdeg.symm ▸ dvd_refl 3))
      · exact sameBlock_p3_chi4_chi1 hpP
      · exact sameBlock_p3_chi5_chi1 hpP
    rw [sameBlock_congr_card hsb, inducesToBlock_congr_card H3 hsb,
      card_sameBlock_p3 hmax hpP, card_inducesToBlock_H3 hpP]
  · refine dade_transfer_mulEquiv e S P χ fun S' χ' hdeg => ?_
    rw [dade_sylow_conj_invariant (by decide) S5 S' P χ']
    obtain ⟨i, rfl⟩ := irrep_A5_complete χ'
    have hsb : SameBlock P (allCharsA5 i) chi1A5 := by
      fin_cases i
      · exact fun g => congruent_refl P _
      · exact sameBlock_p5_chi3a_chi1 hmax hpP
      · exact sameBlock_p5_chi3b_chi1 hmax hpP
      · exact sameBlock_p5_chi4_chi1 hpP
      · exact False.elim (hndvd (by simpa [allCharsA5, chi5A5] using hdeg.symm ▸ dvd_refl 5))
    rw [sameBlock_congr_card hsb, inducesToBlock_congr_card H5 hsb,
      card_sameBlock_p5 hmax hpP, card_inducesToBlock_H5 hmax hpP]


end DadeA5Proof

theorem OMA.solution : OMA.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 :=
  DadeA5Proof.dade_le_100_non_solvable
