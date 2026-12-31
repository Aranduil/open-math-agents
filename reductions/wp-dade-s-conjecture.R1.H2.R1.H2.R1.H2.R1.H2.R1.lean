-- Author: Xavier Butler (with AI research assistance).
-- Sound Lean 4 reduction for wp-dade-s-conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1:
-- Unconditionally proves from scratch that every finite non-solvable group of order < 168
-- has order 60 or 120 (discharging all 66 non-120 orders in (100, 168) via prime-power
-- nilpotency, Cayley's 2*odd index-2 theorem, Sylow permutation bounds, element counting
-- for orders 56, 105, 132, and Sylow-intersection normalizer analysis for orders 112 and 144),
-- and reduces (100 < |G|) to H1 (|G| = 120, p in {3, 5}) and H2 (168 <= |G|).
import OMAReductions.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Index

namespace OMA.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_wp_dade_s_conjecture

private lemma isSolvable_of_isPGroup {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hP : IsPGroup p G) : Group.IsSolvable G := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Group.IsNilpotent G := hP.isNilpotent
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
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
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
    (hN : Group.IsSolvable N) (hQ : Group.IsSolvable (G ⧸ N)) : Group.IsSolvable G :=
  Group.isSolvable_of_ker_le_range N.subtype (QuotientGroup.mk' N) (by
    rw [QuotientGroup.ker_mk', Subgroup.range_subtype])

private lemma sylow_card_fact {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (P : Sylow p G) : Nat.card P.toSubgroup = p ^ (Nat.card G).factorization p := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact P.card_eq_multiplicity

private lemma simple_dvd_index_factorial {G : Type*} [Group G] [Finite G]
    (hsimple : IsSimpleGroup G) (H : Subgroup G) (hH : H ≠ ⊤) :
    Nat.card G ∣ H.index.factorial := by
  classical
  let act : G →* Equiv.Perm (G ⧸ H) := MulAction.toPermHom G (G ⧸ H)
  have hker_ne_top : act.ker ≠ ⊤ := by
    intro htop
    obtain ⟨g, hg⟩ : ∃ g : G, g ∉ H := by
      by_contra hall
      push Not at hall
      exact hH (eq_top_iff.mpr fun x _ => hall x)
    have hmem : g ∈ act.ker := by rw [htop]; trivial
    rw [MonoidHom.mem_ker] at hmem
    have hfix : g • (QuotientGroup.mk (1 : G) : G ⧸ H) = QuotientGroup.mk (1 : G) := by
      change act g (QuotientGroup.mk (1 : G)) = QuotientGroup.mk (1 : G)
      rw [hmem]; rfl
    have heq : (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk 1 := by
      simpa using hfix
    rw [QuotientGroup.eq] at heq
    exact hg (by simpa using heq)
  have hker_bot : act.ker = ⊥ :=
    (hsimple.eq_bot_or_eq_top_of_normal act.ker act.normal_ker).resolve_right hker_ne_top
  have hinj : Function.Injective act := (MonoidHom.ker_eq_bot_iff act).mp hker_bot
  have hcard_perm : Nat.card (Equiv.Perm (G ⧸ H)) = H.index.factorial := by
    let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
      Subgroup.index_eq_card]
  rw [← hcard_perm]
  have hrange : Nat.card act.range = Nat.card G :=
    Nat.card_congr (Equiv.ofBijective act.rangeRestrict
      ⟨fun _ _ h => hinj (congrArg Subtype.val h), act.rangeRestrict_surjective⟩).symm
  rw [← hrange]
  exact Subgroup.card_subgroup_dvd_card act.range

private lemma not_dvd_factorial_of_simple_sylow {G : Type*} [Group G] [Finite G]
    (hsimple : IsSimpleGroup G) (hnsolv : ¬ Group.IsSolvable G) (p : ℕ) (hp : p.Prime)
    (hpG : p ∣ Nat.card G) :
    let k := Nat.card (Sylow p G)
    1 < k ∧ k ∣ Nat.card G / p ^ (Nat.card G).factorization p ∧
      k ≡ 1 [MOD p] ∧ Nat.card G ∣ k.factorial := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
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
    let _ : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hk1).1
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
        ⟨fun _ _ h => hinj (congrArg Subtype.val h), act.rangeRestrict_surjective⟩).symm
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

private lemma orderOf_dvd_of_mem_subgroup {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} {m : ℕ} (hcard : Nat.card H = m) {x : G} (hx : x ∈ H) :
    orderOf x ∣ m := by
  have hdvd : orderOf (⟨x, hx⟩ : H) ∣ Nat.card H := orderOf_dvd_natCard (⟨x, hx⟩ : H)
  rwa [← Subgroup.orderOf_coe, hcard] at hdvd

private lemma card_elements_of_prime_sylow {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p k : ℕ} (hp : p.Prime) (hP_card : ∀ P : Sylow p G, Nat.card P.toSubgroup = p)
    (hk : Nat.card (Sylow p G) = k) :
    k * (p - 1) ≤ (Finset.univ.filter (fun x : G => orderOf x = p)).card := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (Sylow p G) := Fintype.ofFinite (Sylow p G)
  have hinter : ∀ P Q : Sylow p G, P ≠ Q → ∀ x : G, x ∈ P → x ∈ Q → x = 1 := by
    intro P Q hPQ x hxP hxQ
    by_contra hx1
    have hdvdP : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) ∣ p := by
      have hsub := Subgroup.card_dvd_of_le (inf_le_left : P.toSubgroup ⊓ Q.toSubgroup ≤ P.toSubgroup)
      rwa [hP_card P] at hsub
    have hgt1 : 1 < Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) := by
      have : Nontrivial (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) :=
        ⟨⟨⟨x, hxP, hxQ⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩⟩
      exact Finite.one_lt_card
    have heqp : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = p :=
      (hp.eq_one_or_self_of_dvd _ hdvdP).resolve_left (by omega)
    have hinfP : P.toSubgroup ⊓ Q.toSubgroup = P.toSubgroup :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [heqp, hP_card P])
    have hinfQ : P.toSubgroup ⊓ Q.toSubgroup = Q.toSubgroup :=
      Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [heqp, hP_card Q])
    exact hPQ (Sylow.ext (hinfP.symm.trans hinfQ))
  let Sp : Finset G := Finset.univ.filter (fun x : G => orderOf x = p)
  let f : (Σ P : Sylow p G, {x : P.toSubgroup // x ≠ 1}) → Sp := fun q =>
    ⟨q.2.1.1, by
      simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and]
      have hx1 : (q.2.1 : G) ≠ 1 := fun h => q.2.2 (Subtype.ext h)
      have hdvd : orderOf (q.2.1 : G) ∣ p := orderOf_dvd_of_mem_subgroup (hP_card q.1) q.2.1.2
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
      · exact False.elim (hx1 (orderOf_eq_one_iff.mp h1))
      · exact hp'⟩
  have hf_inj : Function.Injective f := by
    intro ⟨P, ⟨x, hx⟩⟩ ⟨Q, ⟨y, hy⟩⟩ hxy
    have hval : (x : G) = (y : G) := congrArg Subtype.val hxy
    have hx1 : (x : G) ≠ 1 := fun h => hx (Subtype.ext h)
    have hPQ : P = Q := by
      by_contra hne
      exact hx1 (hinter P Q hne x x.2 (hval ▸ y.2))
    subst hPQ
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext hval)))
  have hcard_dom : Fintype.card (Σ P : Sylow p G, {x : P.toSubgroup // x ≠ 1}) = k * (p - 1) := by
    rw [Fintype.card_sigma]
    have hterm : ∀ P : Sylow p G, Fintype.card {x : P.toSubgroup // x ≠ 1} = p - 1 := fun P =>
      card_subtype_ne_one (by
        rw [← Nat.card_eq_fintype_card, hP_card P]
        have := hp.two_le; omega)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have : Fintype.card (Sylow p G) = k := by rw [← Nat.card_eq_fintype_card]; exact hk
    rw [this]
  have hle := Fintype.card_le_of_injective f hf_inj
  rw [hcard_dom, Fintype.card_coe] at hle
  exact hle

private lemma factor_eq_of_mul {n p a : ℕ} (m : ℕ) (hp : p.Prime) (hm : m ≠ 0) (hndvd : ¬ p ∣ m)
    (heq : n = p ^ a * m) : n.factorization p = a := by
  rw [heq, Nat.factorization_mul (pow_ne_zero a hp.ne_zero) hm, Finsupp.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hndvd]
  omega

private lemma simple_card_ne_56 {G : Type*} [Group G] [Finite G]
    (hsimple : IsSimpleGroup G) (hnsolv : ¬ Group.IsSolvable G) : Nat.card G ≠ 56 := by
  intro h56
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hfac7 : (56 : ℕ).factorization 7 = 1 :=
    factor_eq_of_mul 8 (by decide) (by decide) (by decide) (by decide)
  have hfac2 : (56 : ℕ).factorization 2 = 3 :=
    factor_eq_of_mul 7 Nat.prime_two (by decide) (by decide) (by decide)
  have h7 := not_dvd_factorial_of_simple_sylow hsimple hnsolv 7 (by decide) (by omega)
  rw [h56, hfac7] at h7
  have hk7 : Nat.card (Sylow 7 G) = 8 := by
    rcases h7 with ⟨hgt, hdvd, hmod, _⟩
    have hle : Nat.card (Sylow 7 G) ≤ 8 := Nat.le_of_dvd (by decide) hdvd
    change Nat.card (Sylow 7 G) % 7 = 1 % 7 at hmod
    omega
  have hP7 : ∀ P : Sylow 7 G, Nat.card P.toSubgroup = 7 := fun P => by
    have := sylow_card_fact (by decide : Nat.Prime 7) P
    rw [h56, hfac7] at this; simpa using this
  let S7 : Finset G := Finset.univ.filter (fun x : G => orderOf x = 7)
  have hS7_ge : 48 ≤ S7.card := by
    simpa using card_elements_of_prime_sylow (by decide : Nat.Prime 7) hP7 hk7
  have h2_info := not_dvd_factorial_of_simple_sylow hsimple hnsolv 2 Nat.prime_two (by omega)
  have : Nontrivial (Sylow 2 G) := Finite.one_lt_card_iff_nontrivial.mp h2_info.1
  obtain ⟨P2, Q2, hne2⟩ := exists_pair_ne (Sylow 2 G)
  have hP2_card : Nat.card P2.toSubgroup = 8 := by
    have := sylow_card_fact Nat.prime_two P2; rw [h56, hfac2] at this; simpa using this
  have hQ2_card : Nat.card Q2.toSubgroup = 8 := by
    have := sylow_card_fact Nat.prime_two Q2; rw [h56, hfac2] at this; simpa using this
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
      rw [hsub, ← Nat.card_eq_fintype_card]; exact hP2_card
    have hsub : P2s ⊂ U := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => by
        simp only [P2s, U, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact Or.inl hx, ?_⟩
      intro heq
      apply hne2; apply Sylow.ext
      have hQleP : Q2.toSubgroup ≤ P2.toSubgroup := fun y hy => by
        have hyU : y ∈ U := by simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inr hy
        rw [← heq] at hyU
        simp only [P2s, Finset.mem_filter, Finset.mem_univ, true_and] at hyU
        exact hyU
      exact (Subgroup.eq_of_le_of_card_ge hQleP (by rw [hQ2_card, hP2_card])).symm
    have := Finset.card_lt_card hsub; omega
  have htot : U.card + S7.card ≤ Fintype.card G := by
    rw [← Finset.card_union_of_disjoint hU_disj]
    exact Finset.card_le_univ _
  have hG56 : Fintype.card G = 56 := by rw [← Nat.card_eq_fintype_card]; exact h56
  omega

private lemma simple_card_ne_105 {G : Type*} [Group G] [Finite G]
    (hsimple : IsSimpleGroup G) (hnsolv : ¬ Group.IsSolvable G) : Nat.card G ≠ 105 := by
  intro h105
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hfac7 : (105 : ℕ).factorization 7 = 1 :=
    factor_eq_of_mul 15 (by decide) (by decide) (by decide) (by decide)
  have hfac5 : (105 : ℕ).factorization 5 = 1 :=
    factor_eq_of_mul 21 (by decide) (by decide) (by decide) (by decide)
  have h7 := not_dvd_factorial_of_simple_sylow hsimple hnsolv 7 (by decide) (by omega)
  rw [h105, hfac7] at h7
  have hk7 : Nat.card (Sylow 7 G) = 15 := by
    rcases h7 with ⟨hgt, hdvd, hmod, _⟩
    have hle : Nat.card (Sylow 7 G) ≤ 15 := Nat.le_of_dvd (by decide) hdvd
    change Nat.card (Sylow 7 G) % 7 = 1 % 7 at hmod
    have : Nat.card (Sylow 7 G) ∣ 15 := by simpa using hdvd
    interval_cases k : Nat.card (Sylow 7 G) <;> simp_all
  have h5 := not_dvd_factorial_of_simple_sylow hsimple hnsolv 5 (by decide) (by omega)
  rw [h105, hfac5] at h5
  have hk5 : Nat.card (Sylow 5 G) = 21 := by
    rcases h5 with ⟨hgt, hdvd, hmod, _⟩
    have hle : Nat.card (Sylow 5 G) ≤ 21 := Nat.le_of_dvd (by decide) hdvd
    change Nat.card (Sylow 5 G) % 5 = 1 % 5 at hmod
    have : Nat.card (Sylow 5 G) ∣ 21 := by simpa using hdvd
    interval_cases k : Nat.card (Sylow 5 G) <;> simp_all
  have hP7 : ∀ P : Sylow 7 G, Nat.card P.toSubgroup = 7 := fun P => by
    have := sylow_card_fact (by decide : Nat.Prime 7) P; rw [h105, hfac7] at this; simpa using this
  have hP5 : ∀ P : Sylow 5 G, Nat.card P.toSubgroup = 5 := fun P => by
    have := sylow_card_fact (by decide : Nat.Prime 5) P; rw [h105, hfac5] at this; simpa using this
  let S7 : Finset G := Finset.univ.filter (fun x : G => orderOf x = 7)
  let S5 : Finset G := Finset.univ.filter (fun x : G => orderOf x = 5)
  have hS7_ge : 90 ≤ S7.card := by
    simpa using card_elements_of_prime_sylow (by decide : Nat.Prime 7) hP7 hk7
  have hS5_ge : 84 ≤ S5.card := by
    simpa using card_elements_of_prime_sylow (by decide : Nat.Prime 5) hP5 hk5
  have hdisj : Disjoint S7 S5 := by
    rw [Finset.disjoint_left]
    intro x h7x h5x
    simp only [S7, S5, Finset.mem_filter, Finset.mem_univ, true_and] at h7x h5x
    omega
  have htot : S7.card + S5.card ≤ Fintype.card G := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hG105 : Fintype.card G = 105 := by rw [← Nat.card_eq_fintype_card]; exact h105
  omega

private lemma simple_card_ne_132 {G : Type*} [Group G] [Finite G]
    (hsimple : IsSimpleGroup G) (hnsolv : ¬ Group.IsSolvable G) : Nat.card G ≠ 132 := by
  intro h132
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hfac11 : (132 : ℕ).factorization 11 = 1 :=
    factor_eq_of_mul 12 (by decide) (by decide) (by decide) (by decide)
  have hfac3 : (132 : ℕ).factorization 3 = 1 :=
    factor_eq_of_mul 44 (by decide) (by decide) (by decide) (by decide)
  have h11 := not_dvd_factorial_of_simple_sylow hsimple hnsolv 11 (by decide) (by omega)
  rw [h132, hfac11] at h11
  have hk11 : Nat.card (Sylow 11 G) = 12 := by
    rcases h11 with ⟨hgt, hdvd, hmod, _⟩
    have hle : Nat.card (Sylow 11 G) ≤ 12 := Nat.le_of_dvd (by decide) hdvd
    change Nat.card (Sylow 11 G) % 11 = 1 % 11 at hmod
    omega
  have h3 := not_dvd_factorial_of_simple_sylow hsimple hnsolv 3 (by decide) (by omega)
  rw [h132, hfac3] at h3
  have hk3 : Nat.card (Sylow 3 G) = 22 := by
    rcases h3 with ⟨hgt, hdvd, hmod, hfact⟩
    have hle : Nat.card (Sylow 3 G) ≤ 44 := Nat.le_of_dvd (by decide) hdvd
    change Nat.card (Sylow 3 G) % 3 = 1 % 3 at hmod
    have hd : Nat.card (Sylow 3 G) ∣ 44 := by simpa using hdvd
    have hne4 : Nat.card (Sylow 3 G) ≠ 4 := fun h4 => by
      rw [h4] at hfact; exact (by decide : ¬ 132 ∣ (4 : ℕ).factorial) hfact
    interval_cases k : Nat.card (Sylow 3 G) <;> simp_all
  have hP11 : ∀ P : Sylow 11 G, Nat.card P.toSubgroup = 11 := fun P => by
    have := sylow_card_fact (by decide : Nat.Prime 11) P; rw [h132, hfac11] at this; simpa using this
  have hP3 : ∀ P : Sylow 3 G, Nat.card P.toSubgroup = 3 := fun P => by
    have := sylow_card_fact (by decide : Nat.Prime 3) P; rw [h132, hfac3] at this; simpa using this
  let S11 : Finset G := Finset.univ.filter (fun x : G => orderOf x = 11)
  let S3 : Finset G := Finset.univ.filter (fun x : G => orderOf x = 3)
  have hS11_ge : 120 ≤ S11.card := by
    simpa using card_elements_of_prime_sylow (by decide : Nat.Prime 11) hP11 hk11
  have hS3_ge : 44 ≤ S3.card := by
    simpa using card_elements_of_prime_sylow (by decide : Nat.Prime 3) hP3 hk3
  have hdisj : Disjoint S11 S3 := by
    rw [Finset.disjoint_left]
    intro x h11x h3x
    simp only [S11, S3, Finset.mem_filter, Finset.mem_univ, true_and] at h11x h3x
    omega
  have htot : S11.card + S3.card ≤ Fintype.card G := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hG132 : Fintype.card G = 132 := by rw [← Nat.card_eq_fintype_card]; exact h132
  omega

private lemma normalizer_gt_in_pGroup {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {P : Subgroup G} (hP : IsPGroup p P) {D : Subgroup G} (hDlt : D < P) :
    D < Subgroup.normalizer (D : Set G) ⊓ P := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Group.IsNilpotent P := hP.isNilpotent
  have hsub_ne_top : D.subgroupOf P ≠ ⊤ := by
    intro htop
    have hPleD : P ≤ D := fun x hx => by
      have : (⟨x, hx⟩ : P) ∈ D.subgroupOf P := by rw [htop]; trivial
      exact this
    exact (not_le_of_gt hDlt) hPleD
  have hlt := Group.normalizerCondition_of_isNilpotent (D.subgroupOf P) (lt_top_iff_ne_top.mpr hsub_ne_top)
  rw [lt_iff_le_and_ne] at hlt
  obtain ⟨y, hyN, hyD⟩ : ∃ y : P, y ∈ Subgroup.normalizer (D.subgroupOf P : Set P) ∧ y ∉ D.subgroupOf P := by
    by_contra hall
    push Not at hall
    exact hlt.2 (le_antisymm hlt.1 fun z hz => hall z hz)
  have hy_norm : (y : G) ∈ Subgroup.normalizer (D : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · intro hx
      have hxP : x ∈ P := hDlt.le hx
      have hres := (Subgroup.mem_normalizer_iff.mp hyN ⟨x, hxP⟩).mp hx
      simpa [Subgroup.mem_subgroupOf] using hres
    · intro hconj
      have hconjP : (y : G) * x * (y : G)⁻¹ ∈ P := hDlt.le hconj
      have hxP : x ∈ P := by
        have : x = (y : G)⁻¹ * ((y : G) * x * (y : G)⁻¹) * (y : G) := by group
        rw [this]
        exact P.mul_mem (P.mul_mem (P.inv_mem y.2) hconjP) y.2
      exact (Subgroup.mem_normalizer_iff.mp hyN ⟨x, hxP⟩).mpr (by simpa [Subgroup.mem_subgroupOf] using hconj)
  refine lt_of_le_of_ne (le_inf D.le_normalizer hDlt.le) fun heq => ?_
  have hy_in : (y : G) ∈ Subgroup.normalizer (D : Set G) ⊓ P := ⟨hy_norm, y.2⟩
  rw [← heq] at hy_in
  exact hyD hy_in

private lemma subgroup_card_lt_of_lt {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (h : A < B) : Nat.card A < Nat.card B := by
  have hle := Subgroup.card_le_of_le h.le
  have hne : Nat.card A ≠ Nat.card B := fun heq =>
    h.ne (Subgroup.eq_of_le_of_card_ge h.le (by omega))
  omega

private lemma dvd_112_of_8_dvd {m : ℕ} (h8 : 8 ∣ m) (h112 : m ∣ 112) :
    m = 8 ∨ m = 16 ∨ m = 56 ∨ m = 112 := by
  rcases h8 with ⟨q, rfl⟩
  have hq : q ∣ 14 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 8) h112
  have hle : q ≤ 14 := Nat.le_of_dvd (by decide) hq
  interval_cases q <;> simp_all

private lemma dvd_112_of_16_dvd_gt {m : ℕ} (h16 : 16 ∣ m) (h112 : m ∣ 112) (hgt : 16 < m) :
    m = 112 := by
  rcases h16 with ⟨q, rfl⟩
  have hq : q ∣ 7 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 16) h112
  have hle : q ≤ 7 := Nat.le_of_dvd (by decide) hq
  interval_cases q <;> simp_all

private lemma dvd_144_of_9_dvd_ge27 {m : ℕ} (h9 : 9 ∣ m) (h144 : m ∣ 144) (hge : 27 ≤ m) :
    36 ≤ m := by
  rcases h9 with ⟨q, rfl⟩
  have hq : q ∣ 16 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 9) h144
  have hle : q ≤ 16 := Nat.le_of_dvd (by decide) hq
  interval_cases q <;> simp_all

private lemma finset_biUnion_card_lower {α : Type*} [DecidableEq α]
    (s : Fin 7 → Finset α) (hcard : ∀ i, (s i).card = 16)
    (hinter : ∀ i j, i ≠ j → (s i ∩ s j).card ≤ 2) :
    ∀ k : ℕ, k ≤ 7 →
      16 * k ≤ ((Finset.univ.filter (fun i : Fin 7 => i.1 < k)).biUnion s).card + k * (k - 1) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk7 : k < 7 := by omega
    let fk : Fin 7 := ⟨k, hk7⟩
    let prev : Finset (Fin 7) := Finset.univ.filter (fun i : Fin 7 => i.1 < k)
    let curr : Finset (Fin 7) := Finset.univ.filter (fun i : Fin 7 => i.1 < k + 1)
    have hcurr : curr = insert fk prev := by
      ext i
      simp only [curr, prev, fk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      omega
    change 16 * (k + 1) ≤ (curr.biUnion s).card + (k + 1) * (k + 1 - 1)
    rw [hcurr, Finset.biUnion_insert]
    set U := prev.biUnion s
    have hcard_union : (s fk ∪ U).card + (s fk ∩ U).card = (s fk).card + U.card :=
      Finset.card_union_add_card_inter (s fk) U
    have hinter_le : (s fk ∩ U).card ≤ 2 * k := by
      have hdist : s fk ∩ U = prev.biUnion (fun i => s fk ∩ s i) := by
        ext x
        simp only [U, Finset.mem_inter, Finset.mem_biUnion]
        exact ⟨fun ⟨h1, a, ha, h2⟩ => ⟨a, ha, h1, h2⟩, fun ⟨a, ha, h1, h2⟩ => ⟨h1, a, ha, h2⟩⟩
      rw [hdist]
      calc (prev.biUnion (fun i => s fk ∩ s i)).card
          ≤ ∑ i ∈ prev, (s fk ∩ s i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ prev, 2 := Finset.sum_le_sum fun i hi => by
            have hilt : i.1 < k := (Finset.mem_filter.mp hi).2
            exact hinter fk i (fun h => by
              have hval : fk.1 = i.1 := congrArg Fin.val h
              change k = i.1 at hval
              omega)
        _ = prev.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * k := by
            have hpc : prev.card = k := by
              have hbij : prev.card = (Finset.range k).card := by
                apply Finset.card_bij (fun i _ => i.1)
                · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
                · intro a _ b _ hab; exact Fin.ext hab
                · intro m hm
                  have hmlt : m < k := Finset.mem_range.mp hm
                  exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmlt⟩, rfl⟩
              rw [hbij, Finset.card_range]
            rw [hpc]; ring
    have hih := ih (by omega)
    have hsk : (s fk).card = 16 := hcard fk
    have hsq : (k + 1) * (k + 1 - 1) = k * (k - 1) + 2 * k := by
      cases k with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    omega

private lemma dvd_16_eq_16_of_gt_8 {m : ℕ} (hd : m ∣ 16) (hgt : 8 < m) : m = 16 := by
  have hle := Nat.le_of_dvd (by decide) hd
  interval_cases m <;> simp_all

private lemma dvd_16_eq_8_or_16_of_gt_4 {m : ℕ} (hd : m ∣ 16) (hgt : 4 < m) :
    m = 8 ∨ m = 16 := by
  have hle := Nat.le_of_dvd (by decide) hd
  interval_cases m <;> simp_all

private lemma dvd_16_eq_8_of_ge_8_lt_16 {m : ℕ} (hd : m ∣ 16) (hge : 8 ≤ m) (hlt : m < 16) :
    m = 8 := by
  interval_cases m <;> simp_all

private lemma dvd_16_le_2_of_ne {m : ℕ} (hd : m ∣ 16) (h4 : m ≠ 4) (h8 : m ≠ 8) (h16 : m ≠ 16) :
    m ≤ 2 := by
  have hle := Nat.le_of_dvd (by decide) hd
  interval_cases m <;> simp_all

private lemma simple_card_ne_112 {G : Type*} [Group G] [Finite G]
    (hsimple : IsSimpleGroup G) (hnsolv : ¬ Group.IsSolvable G) : Nat.card G ≠ 112 := by
  intro h112
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hfac7 : (112 : ℕ).factorization 7 = 1 :=
    factor_eq_of_mul 16 (by decide) (by decide) (by decide) (by decide)
  have hfac2 : (112 : ℕ).factorization 2 = 4 :=
    factor_eq_of_mul 7 Nat.prime_two (by decide) (by decide) (by decide)
  have h7 := not_dvd_factorial_of_simple_sylow hsimple hnsolv 7 (by decide) (by omega)
  rw [h112, hfac7] at h7
  have hk7 : Nat.card (Sylow 7 G) = 8 := by
    rcases h7 with ⟨hgt, hdvd, hmod, _⟩
    have hle : Nat.card (Sylow 7 G) ≤ 16 := Nat.le_of_dvd (by decide) hdvd
    change Nat.card (Sylow 7 G) % 7 = 1 % 7 at hmod
    have hd : Nat.card (Sylow 7 G) ∣ 16 := by simpa using hdvd
    interval_cases k : Nat.card (Sylow 7 G) <;> simp_all
  have h2 := not_dvd_factorial_of_simple_sylow hsimple hnsolv 2 Nat.prime_two (by omega)
  rw [h112, hfac2] at h2
  have hk2 : Nat.card (Sylow 2 G) = 7 := by
    rcases h2 with ⟨hgt, hdvd, _, _⟩
    have hle : Nat.card (Sylow 2 G) ≤ 7 := Nat.le_of_dvd (by decide) hdvd
    have hd : Nat.card (Sylow 2 G) ∣ 7 := by simpa using hdvd
    interval_cases k : Nat.card (Sylow 2 G) <;> simp_all
  have hP2_card : ∀ P : Sylow 2 G, Nat.card P.toSubgroup = 16 := fun P => by
    have := sylow_card_fact Nat.prime_two P; rw [h112, hfac2] at this; simpa using this
  have hP7_card : ∀ P : Sylow 7 G, Nat.card P.toSubgroup = 7 := fun P => by
    have := sylow_card_fact (by decide : Nat.Prime 7) P; rw [h112, hfac7] at this; simpa using this
  -- No two distinct Sylow 2-subgroups intersect in order 8
  have hne8 : ∀ P Q : Sylow 2 G, P ≠ Q → Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) ≠ 8 := by
    intro P Q hPQ h8
    set D : Subgroup G := P.toSubgroup ⊓ Q.toSubgroup
    have hDltP : D < P.toSubgroup := lt_of_le_of_ne inf_le_left fun heq => by
      have : Nat.card D = 16 := heq ▸ hP2_card P
      omega
    have hDltQ : D < Q.toSubgroup := lt_of_le_of_ne inf_le_right fun heq => by
      have : Nat.card D = 16 := heq ▸ hP2_card Q
      omega
    have hNP : D < Subgroup.normalizer (D : Set G) ⊓ P.toSubgroup :=
      normalizer_gt_in_pGroup Nat.prime_two P.isPGroup' hDltP
    have hNQ : D < Subgroup.normalizer (D : Set G) ⊓ Q.toSubgroup :=
      normalizer_gt_in_pGroup Nat.prime_two Q.isPGroup' hDltQ
    have hP_le : P.toSubgroup ≤ Subgroup.normalizer (D : Set G) := by
      have hdvd : Nat.card (Subgroup.normalizer (D : Set G) ⊓ P.toSubgroup : Subgroup G) ∣ 16 := by
        have := Subgroup.card_dvd_of_le (inf_le_right : Subgroup.normalizer (D : Set G) ⊓ P.toSubgroup ≤ P.toSubgroup)
        rwa [hP2_card P] at this
      have hgt : 8 < Nat.card (Subgroup.normalizer (D : Set G) ⊓ P.toSubgroup : Subgroup G) := by
        have hlt_c := subgroup_card_lt_of_lt hNP
        omega
      have heq16 : Nat.card (Subgroup.normalizer (D : Set G) ⊓ P.toSubgroup : Subgroup G) = 16 :=
        dvd_16_eq_16_of_gt_8 hdvd hgt
      have hinf_eq : Subgroup.normalizer (D : Set G) ⊓ P.toSubgroup = P.toSubgroup :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [heq16, hP2_card P])
      exact inf_eq_right.mp hinf_eq
    have hQ_le : Q.toSubgroup ≤ Subgroup.normalizer (D : Set G) := by
      have hdvd : Nat.card (Subgroup.normalizer (D : Set G) ⊓ Q.toSubgroup : Subgroup G) ∣ 16 := by
        have := Subgroup.card_dvd_of_le (inf_le_right : Subgroup.normalizer (D : Set G) ⊓ Q.toSubgroup ≤ Q.toSubgroup)
        rwa [hP2_card Q] at this
      have hgt : 8 < Nat.card (Subgroup.normalizer (D : Set G) ⊓ Q.toSubgroup : Subgroup G) := by
        have hlt_c := subgroup_card_lt_of_lt hNQ
        omega
      have heq16 : Nat.card (Subgroup.normalizer (D : Set G) ⊓ Q.toSubgroup : Subgroup G) = 16 :=
        dvd_16_eq_16_of_gt_8 hdvd hgt
      have hinf_eq : Subgroup.normalizer (D : Set G) ⊓ Q.toSubgroup = Q.toSubgroup :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [heq16, hP2_card Q])
      exact inf_eq_right.mp hinf_eq
    have hN_gt : 16 < Nat.card (Subgroup.normalizer (D : Set G)) := by
      have hP_lt : P.toSubgroup < Subgroup.normalizer (D : Set G) := lt_of_le_of_ne hP_le fun heq => by
        have hQleP : Q.toSubgroup ≤ P.toSubgroup := heq ▸ hQ_le
        exact hPQ (Sylow.ext (Subgroup.eq_of_le_of_card_ge hQleP (by rw [hP2_card Q, hP2_card P])).symm)
      have := subgroup_card_lt_of_lt hP_lt
      rw [hP2_card P] at this; exact this
    have h16_dvd : 16 ∣ Nat.card (Subgroup.normalizer (D : Set G)) := by
      have := Subgroup.card_dvd_of_le hP_le; rwa [hP2_card P] at this
    have hN_dvd : Nat.card (Subgroup.normalizer (D : Set G)) ∣ 112 := by
      have := Subgroup.card_subgroup_dvd_card (Subgroup.normalizer (D : Set G))
      rwa [h112] at this
    have hN_112 : Nat.card (Subgroup.normalizer (D : Set G)) = 112 :=
      dvd_112_of_16_dvd_gt h16_dvd hN_dvd hN_gt
    have hN_top : Subgroup.normalizer (D : Set G) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (hN_112.trans h112.symm)
    have hD_norm : D.Normal := Subgroup.normalizer_eq_top_iff.mp hN_top
    rcases hsimple.eq_bot_or_eq_top_of_normal D hD_norm with hbot | htop
    · have : Nat.card D = 1 := by rw [hbot]; simp
      omega
    · have : Nat.card D = 112 := by rw [htop]; simpa using h112
      omega
  -- No two distinct Sylow 2-subgroups intersect in order 4
  have hne4 : ∀ P Q : Sylow 2 G, P ≠ Q → Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) ≠ 4 := by
    intro P Q hPQ h4
    set D : Subgroup G := P.toSubgroup ⊓ Q.toSubgroup
    have hDltP : D < P.toSubgroup := lt_of_le_of_ne inf_le_left fun heq => by
      have : Nat.card D = 16 := heq ▸ hP2_card P; omega
    have hDltQ : D < Q.toSubgroup := lt_of_le_of_ne inf_le_right fun heq => by
      have : Nat.card D = 16 := heq ▸ hP2_card Q; omega
    have hNP : D < Subgroup.normalizer (D : Set G) ⊓ P.toSubgroup :=
      normalizer_gt_in_pGroup Nat.prime_two P.isPGroup' hDltP
    have hNQ : D < Subgroup.normalizer (D : Set G) ⊓ Q.toSubgroup :=
      normalizer_gt_in_pGroup Nat.prime_two Q.isPGroup' hDltQ
    have hNP_8or16 : Nat.card (Subgroup.normalizer (D : Set G) ⊓ P.toSubgroup : Subgroup G) = 8 ∨
        Nat.card (Subgroup.normalizer (D : Set G) ⊓ P.toSubgroup : Subgroup G) = 16 := by
      have hdvd : Nat.card (Subgroup.normalizer (D : Set G) ⊓ P.toSubgroup : Subgroup G) ∣ 16 := by
        have := Subgroup.card_dvd_of_le (inf_le_right : Subgroup.normalizer (D : Set G) ⊓ P.toSubgroup ≤ P.toSubgroup)
        rwa [hP2_card P] at this
      have hgt : 4 < Nat.card (Subgroup.normalizer (D : Set G) ⊓ P.toSubgroup : Subgroup G) := by
        have := subgroup_card_lt_of_lt hNP; omega
      exact dvd_16_eq_8_or_16_of_gt_4 hdvd hgt
    have hNP_ge8 : 8 ≤ Nat.card (Subgroup.normalizer (D : Set G) ⊓ P.toSubgroup : Subgroup G) := by
      rcases hNP_8or16 with h | h <;> omega
    have hNQ_ge8 : 8 ≤ Nat.card (Subgroup.normalizer (D : Set G) ⊓ Q.toSubgroup : Subgroup G) := by
      have hdvd : Nat.card (Subgroup.normalizer (D : Set G) ⊓ Q.toSubgroup : Subgroup G) ∣ 16 := by
        have := Subgroup.card_dvd_of_le (inf_le_right : Subgroup.normalizer (D : Set G) ⊓ Q.toSubgroup ≤ Q.toSubgroup)
        rwa [hP2_card Q] at this
      have hgt : 4 < Nat.card (Subgroup.normalizer (D : Set G) ⊓ Q.toSubgroup : Subgroup G) := by
        have := subgroup_card_lt_of_lt hNQ; omega
      rcases dvd_16_eq_8_or_16_of_gt_4 hdvd hgt with h | h <;> omega
    have hN_dvd : Nat.card (Subgroup.normalizer (D : Set G)) ∣ 112 := by
      have := Subgroup.card_subgroup_dvd_card (Subgroup.normalizer (D : Set G))
      rwa [h112] at this
    have h8_dvd : 8 ∣ Nat.card (Subgroup.normalizer (D : Set G)) := by
      have h1 : Nat.card (Subgroup.normalizer (D : Set G) ⊓ P.toSubgroup : Subgroup G) ∣
          Nat.card (Subgroup.normalizer (D : Set G)) := Subgroup.card_dvd_of_le inf_le_left
      rcases hNP_8or16 with h8 | h16
      · rwa [h8] at h1
      · exact dvd_trans (by decide : 8 ∣ 16) (h16 ▸ h1)
    have hN_cases : Nat.card (Subgroup.normalizer (D : Set G)) = 8 ∨
        Nat.card (Subgroup.normalizer (D : Set G)) = 16 ∨
        Nat.card (Subgroup.normalizer (D : Set G)) = 56 ∨
        Nat.card (Subgroup.normalizer (D : Set G)) = 112 :=
      dvd_112_of_8_dvd h8_dvd hN_dvd
    have hnot_le_sylow : ∀ R : Sylow 2 G, Subgroup.normalizer (D : Set G) ≤ R.toSubgroup → False := by
      intro R hleR
      have hRP : 8 ≤ Nat.card (R.toSubgroup ⊓ P.toSubgroup : Subgroup G) :=
        le_trans hNP_ge8 (Subgroup.card_le_of_le (le_inf (le_trans inf_le_left hleR) inf_le_right))
      have hRQ : 8 ≤ Nat.card (R.toSubgroup ⊓ Q.toSubgroup : Subgroup G) :=
        le_trans hNQ_ge8 (Subgroup.card_le_of_le (le_inf (le_trans inf_le_left hleR) inf_le_right))
      by_cases hRP_eq : R = P
      · subst hRP_eq
        have hRQ' : 8 ≤ Nat.card D := hRQ
        omega
      · have hlt16 : Nat.card (R.toSubgroup ⊓ P.toSubgroup : Subgroup G) < 16 := by
          have hlt : R.toSubgroup ⊓ P.toSubgroup < P.toSubgroup := lt_of_le_of_ne inf_le_right fun heq => by
            have hPleR : P.toSubgroup ≤ R.toSubgroup := inf_eq_right.mp heq
            exact hRP_eq (Sylow.ext (Subgroup.eq_of_le_of_card_ge hPleR (by rw [hP2_card P, hP2_card R])).symm)
          have := subgroup_card_lt_of_lt hlt; rwa [hP2_card P] at this
        have hdvd : Nat.card (R.toSubgroup ⊓ P.toSubgroup : Subgroup G) ∣ 16 := by
          have := Subgroup.card_dvd_of_le (inf_le_right : R.toSubgroup ⊓ P.toSubgroup ≤ P.toSubgroup)
          rwa [hP2_card P] at this
        exact hne8 R P hRP_eq (dvd_16_eq_8_of_ge_8_lt_16 hdvd hRP hlt16)
    rcases hN_cases with hN8 | hN16 | hN56 | hN112
    · obtain ⟨R, hleR⟩ := (IsPGroup.of_card (show Nat.card (Subgroup.normalizer (D : Set G)) = 2 ^ 3 by omega)).exists_le_sylow
      exact hnot_le_sylow R hleR
    · obtain ⟨R, hleR⟩ := (IsPGroup.of_card (show Nat.card (Subgroup.normalizer (D : Set G)) = 2 ^ 4 by omega)).exists_le_sylow
      exact hnot_le_sylow R hleR
    · -- N(D) has order 56 -> index 2 -> contradicts simple_dvd_index_factorial
      have hidx2 : (Subgroup.normalizer (D : Set G)).index = 2 := by
        have hmul := Subgroup.card_mul_index (Subgroup.normalizer (D : Set G))
        rw [hN56, h112] at hmul
        omega
      have hne_top : Subgroup.normalizer (D : Set G) ≠ ⊤ := fun h => by
        rw [h, Subgroup.index_top] at hidx2; omega
      have hdvd2 := simple_dvd_index_factorial hsimple (Subgroup.normalizer (D : Set G)) hne_top
      rw [h112, hidx2] at hdvd2
      exact (by decide : ¬ 112 ∣ (2 : ℕ).factorial) hdvd2
    · -- N(D) has order 112 -> D normal
      have hN_top : Subgroup.normalizer (D : Set G) = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (hN112.trans h112.symm)
      have hD_norm : D.Normal := Subgroup.normalizer_eq_top_iff.mp hN_top
      rcases hsimple.eq_bot_or_eq_top_of_normal D hD_norm with hbot | htop
      · have : Nat.card D = 1 := by rw [hbot]; simp
        omega
      · have : Nat.card D = 112 := by rw [htop]; simpa using h112
        omega
  -- Therefore EVERY pair of distinct Sylow 2-subgroups intersects in size <= 2!
  have hinter_le2 : ∀ P Q : Sylow 2 G, P ≠ Q →
      Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) ≤ 2 := by
    intro P Q hPQ
    have hdvd : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) ∣ 16 := by
      have := Subgroup.card_dvd_of_le (inf_le_left : P.toSubgroup ⊓ Q.toSubgroup ≤ P.toSubgroup)
      rwa [hP2_card P] at this
    have hne16 : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) ≠ 16 := fun h16 => by
      have hinfP := Subgroup.eq_of_le_of_card_ge (inf_le_left : P.toSubgroup ⊓ Q.toSubgroup ≤ P.toSubgroup)
        (by rw [h16, hP2_card P])
      have hinfQ := Subgroup.eq_of_le_of_card_ge (inf_le_right : P.toSubgroup ⊓ Q.toSubgroup ≤ Q.toSubgroup)
        (by rw [h16, hP2_card Q])
      exact hPQ (Sylow.ext (hinfP.symm.trans hinfQ))
    exact dvd_16_le_2_of_ne hdvd (hne4 P Q hPQ) (hne8 P Q hPQ) hne16
  -- Count elements in union of all 7 Sylow 2-subgroups: >= 16*7 - 7*6 = 70!
  let _ : Fintype (Sylow 2 G) := Fintype.ofFinite (Sylow 2 G)
  have hcard_fin7 : Fintype.card (Sylow 2 G) = Fintype.card (Fin 7) := by
    rw [← Nat.card_eq_fintype_card, hk2, Fintype.card_fin]
  obtain ⟨e⟩ := Fintype.card_eq.mp hcard_fin7.symm
  let s : Fin 7 → Finset G := fun i => Finset.univ.filter (fun x : G => x ∈ (e i).toSubgroup)
  have hs_card : ∀ i : Fin 7, (s i).card = 16 := fun i => by
    have : (s i).card = Fintype.card (e i).toSubgroup := (Fintype.card_subtype _).symm
    rw [this, ← Nat.card_eq_fintype_card, hP2_card (e i)]
  have hs_inter : ∀ i j : Fin 7, i ≠ j → (s i ∩ s j).card ≤ 2 := fun i j hij => by
    have hsub_eq : s i ∩ s j = Finset.univ.filter (fun x : G => x ∈ ((e i).toSubgroup ⊓ (e j).toSubgroup : Subgroup G)) := by
      ext x; simp [s]
    rw [hsub_eq]
    have hfc : (Finset.univ.filter (fun x : G => x ∈ ((e i).toSubgroup ⊓ (e j).toSubgroup : Subgroup G))).card =
        Nat.card ((e i).toSubgroup ⊓ (e j).toSubgroup : Subgroup G) := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    rw [hfc]
    exact hinter_le2 (e i) (e j) (fun h => hij (e.injective h))
  let U2 : Finset G := (Finset.univ.filter (fun i : Fin 7 => i.1 < 7)).biUnion s
  have hU2_ge : 70 ≤ U2.card := by
    have h := finset_biUnion_card_lower s hs_card hs_inter 7 le_rfl
    change 70 ≤ ((Finset.univ.filter (fun i : Fin 7 => i.1 < 7)).biUnion s).card
    omega
  let S7 : Finset G := Finset.univ.filter (fun x : G => orderOf x = 7)
  have hS7_ge : 48 ≤ S7.card := by
    simpa using card_elements_of_prime_sylow (by decide : Nat.Prime 7) hP7_card hk7
  have hdisj : Disjoint U2 S7 := by
    rw [Finset.disjoint_left]
    intro x hxU hxS
    simp only [U2, S7, s, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hxU hxS
    rcases hxU with ⟨i, _, hxP⟩
    have hdvd : orderOf x ∣ 16 := orderOf_dvd_of_mem_subgroup (hP2_card (e i)) hxP
    rw [hxS] at hdvd; norm_num at hdvd
  have htot : U2.card + S7.card ≤ Fintype.card G := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hG112 : Fintype.card G = 112 := by rw [← Nat.card_eq_fintype_card]; exact h112
  omega

private lemma simple_card_ne_144 {G : Type*} [Group G] [Finite G]
    (hsimple : IsSimpleGroup G) (hnsolv : ¬ Group.IsSolvable G) : Nat.card G ≠ 144 := by
  intro h144
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac3 : (144 : ℕ).factorization 3 = 2 :=
    factor_eq_of_mul 16 (by decide) (by decide) (by decide) (by decide)
  have hfac2 : (144 : ℕ).factorization 2 = 4 :=
    factor_eq_of_mul 9 Nat.prime_two (by decide) (by decide) (by decide)
  have h3 := not_dvd_factorial_of_simple_sylow hsimple hnsolv 3 (by decide) (by omega)
  rw [h144, hfac3] at h3
  have hk3 : Nat.card (Sylow 3 G) = 16 := by
    rcases h3 with ⟨hgt, hdvd, hmod, hfact⟩
    have hle : Nat.card (Sylow 3 G) ≤ 16 := Nat.le_of_dvd (by decide) hdvd
    change Nat.card (Sylow 3 G) % 3 = 1 % 3 at hmod
    have hd : Nat.card (Sylow 3 G) ∣ 16 := by simpa using hdvd
    have hne4 : Nat.card (Sylow 3 G) ≠ 4 := fun h4 => by
      rw [h4] at hfact; exact (by decide : ¬ 144 ∣ (4 : ℕ).factorial) hfact
    interval_cases k : Nat.card (Sylow 3 G) <;> simp_all
  have hP3_card : ∀ P : Sylow 3 G, Nat.card P.toSubgroup = 9 := fun P => by
    have := sylow_card_fact (by decide : Nat.Prime 3) P; rw [h144, hfac3] at this; simpa using this
  -- No two distinct Sylow 3-subgroups intersect in order 3
  have hinter1 : ∀ P Q : Sylow 3 G, P ≠ Q → ∀ x : G, x ∈ P → x ∈ Q → x = 1 := by
    intro P Q hPQ x hxP hxQ
    by_contra hx1
    set D : Subgroup G := P.toSubgroup ⊓ Q.toSubgroup
    have hdvd : Nat.card D ∣ 9 := by
      have := Subgroup.card_dvd_of_le (inf_le_left : D ≤ P.toSubgroup); rwa [hP3_card P] at this
    have hgt1 : 1 < Nat.card D := by
      have : Nontrivial D := ⟨⟨⟨x, hxP, hxQ⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩⟩
      exact Finite.one_lt_card
    have hne9 : Nat.card D ≠ 9 := fun h9 => by
      have hinfP := Subgroup.eq_of_le_of_card_ge (inf_le_left : D ≤ P.toSubgroup) (by rw [h9, hP3_card P])
      have hinfQ := Subgroup.eq_of_le_of_card_ge (inf_le_right : D ≤ Q.toSubgroup) (by rw [h9, hP3_card Q])
      exact hPQ (Sylow.ext (hinfP.symm.trans hinfQ))
    have hD3 : Nat.card D = 3 := by
      have hle := Nat.le_of_dvd (by decide) hdvd
      interval_cases m : Nat.card D <;> simp_all
    have hDltP : D < P.toSubgroup := lt_of_le_of_ne inf_le_left fun heq => by
      have : Nat.card D = 9 := heq ▸ hP3_card P; omega
    have hDltQ : D < Q.toSubgroup := lt_of_le_of_ne inf_le_right fun heq => by
      have : Nat.card D = 9 := heq ▸ hP3_card Q; omega
    have hP_le : P.toSubgroup ≤ Subgroup.normalizer (D : Set G) := by
      have hNP := normalizer_gt_in_pGroup (by decide : Nat.Prime 3) P.isPGroup' hDltP
      have hdvd9 : Nat.card (Subgroup.normalizer (D : Set G) ⊓ P.toSubgroup : Subgroup G) ∣ 9 := by
        have := Subgroup.card_dvd_of_le (inf_le_right : Subgroup.normalizer (D : Set G) ⊓ P.toSubgroup ≤ P.toSubgroup)
        rwa [hP3_card P] at this
      have hgt3 : 3 < Nat.card (Subgroup.normalizer (D : Set G) ⊓ P.toSubgroup : Subgroup G) := by
        have := subgroup_card_lt_of_lt hNP; omega
      have heq9 : Nat.card (Subgroup.normalizer (D : Set G) ⊓ P.toSubgroup : Subgroup G) = 9 := by
        have hle := Nat.le_of_dvd (by decide) hdvd9
        interval_cases m : Nat.card (Subgroup.normalizer (D : Set G) ⊓ P.toSubgroup : Subgroup G) <;> simp_all
      exact inf_eq_right.mp (Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [heq9, hP3_card P]))
    have hQ_le : Q.toSubgroup ≤ Subgroup.normalizer (D : Set G) := by
      have hNQ := normalizer_gt_in_pGroup (by decide : Nat.Prime 3) Q.isPGroup' hDltQ
      have hdvd9 : Nat.card (Subgroup.normalizer (D : Set G) ⊓ Q.toSubgroup : Subgroup G) ∣ 9 := by
        have := Subgroup.card_dvd_of_le (inf_le_right : Subgroup.normalizer (D : Set G) ⊓ Q.toSubgroup ≤ Q.toSubgroup)
        rwa [hP3_card Q] at this
      have hgt3 : 3 < Nat.card (Subgroup.normalizer (D : Set G) ⊓ Q.toSubgroup : Subgroup G) := by
        have := subgroup_card_lt_of_lt hNQ; omega
      have heq9 : Nat.card (Subgroup.normalizer (D : Set G) ⊓ Q.toSubgroup : Subgroup G) = 9 := by
        have hle := Nat.le_of_dvd (by decide) hdvd9
        interval_cases m : Nat.card (Subgroup.normalizer (D : Set G) ⊓ Q.toSubgroup : Subgroup G) <;> simp_all
      exact inf_eq_right.mp (Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [heq9, hP3_card Q]))
    set N := Subgroup.normalizer (D : Set G)
    have h9_dvd : 9 ∣ Nat.card N := by
      have := Subgroup.card_dvd_of_le hP_le; rwa [hP3_card P] at this
    have hN_dvd : Nat.card N ∣ 144 := by
      have := Subgroup.card_subgroup_dvd_card N; rwa [h144] at this
    have hN_ge27 : 27 ≤ Nat.card N := by
      -- Product map P x Q -> N has fibers of size |P ∩ Q| = 3, so 81 <= 3 * |N|
      let _ : Fintype P.toSubgroup := Fintype.ofFinite P.toSubgroup
      let _ : Fintype Q.toSubgroup := Fintype.ofFinite Q.toSubgroup
      let _ : Fintype N := Fintype.ofFinite N
      let mulMap : P.toSubgroup × Q.toSubgroup → N := fun pq =>
        ⟨pq.1.1 * pq.2.1, N.mul_mem (hP_le pq.1.2) (hQ_le pq.2.2)⟩
      have hfib : ∀ z : N, (Finset.univ.filter (fun pq : P.toSubgroup × Q.toSubgroup => mulMap pq = z)).card ≤ 3 := by
        intro z
        by_cases hne : (Finset.univ.filter (fun pq : P.toSubgroup × Q.toSubgroup => mulMap pq = z)).Nonempty
        · obtain ⟨pq0, hpq0⟩ := hne
          have h0 : pq0.1.1 * pq0.2.1 = z.1 := congrArg Subtype.val (Finset.mem_filter.mp hpq0).2
          let gMap : {pq : P.toSubgroup × Q.toSubgroup // mulMap pq = z} → D := fun ⟨pq, hpq⟩ =>
            ⟨pq0.1.1⁻¹ * pq.1.1, by
              have h1 : pq.1.1 * pq.2.1 = z.1 := congrArg Subtype.val hpq
              have heqQ : pq0.1.1⁻¹ * pq.1.1 = pq0.2.1 * pq.2.1⁻¹ := by
                calc pq0.1.1⁻¹ * pq.1.1 = pq0.1.1⁻¹ * (pq.1.1 * pq.2.1) * pq.2.1⁻¹ := by group
                  _ = pq0.1.1⁻¹ * (pq0.1.1 * pq0.2.1) * pq.2.1⁻¹ := by rw [h1, ← h0]
                  _ = pq0.2.1 * pq.2.1⁻¹ := by group
              exact ⟨P.toSubgroup.mul_mem (P.toSubgroup.inv_mem pq0.1.2) pq.1.2,
                heqQ ▸ Q.toSubgroup.mul_mem pq0.2.2 (Q.toSubgroup.inv_mem pq.2.2)⟩⟩
          have hg_inj : Function.Injective gMap := by
            rintro ⟨⟨a1, b1⟩, h1⟩ ⟨⟨a2, b2⟩, h2⟩ heq
            have ha : a1.1 = a2.1 := mul_left_cancel (congrArg Subtype.val heq)
            have hz1 : a1.1 * b1.1 = z.1 := congrArg Subtype.val h1
            have hz2 : a2.1 * b2.1 = z.1 := congrArg Subtype.val h2
            have hb : b1.1 = b2.1 := mul_left_cancel (by rw [hz1, ← hz2, ha])
            exact Subtype.ext (Prod.ext (Subtype.ext ha) (Subtype.ext hb))
          have hle := Fintype.card_le_of_injective gMap hg_inj
          rw [Fintype.card_subtype, ← Nat.card_eq_fintype_card, hD3] at hle
          exact hle
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      have hsum := Finset.card_eq_sum_card_fiberwise (f := mulMap) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      have h81 : 81 ≤ 3 * Nat.card N := by
        calc 81 = Fintype.card (P.toSubgroup × Q.toSubgroup) := by
              rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
                hP3_card P, hP3_card Q]
          _ = (Finset.univ : Finset (P.toSubgroup × Q.toSubgroup)).card := (Finset.card_univ).symm
          _ = ∑ z : N, (Finset.univ.filter (fun pq => mulMap pq = z)).card := hsum
          _ ≤ ∑ _z : N, 3 := Finset.sum_le_sum fun z _ => hfib z
          _ = 3 * Nat.card N := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]; ring
      omega
    have hN_ge36 : 36 ≤ Nat.card N := dvd_144_of_9_dvd_ge27 h9_dvd hN_dvd hN_ge27
    by_cases hN144 : Nat.card N = 144
    · have hN_top : N = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (hN144.trans h144.symm)
      have hD_norm : D.Normal := Subgroup.normalizer_eq_top_iff.mp hN_top
      rcases hsimple.eq_bot_or_eq_top_of_normal D hD_norm with hbot | htop
      · have : Nat.card D = 1 := by rw [hbot]; simp
        omega
      · have : Nat.card D = 144 := by rw [htop]; simpa using h144
        omega
    · have hN_ne_top : N ≠ ⊤ := fun h => hN144 (by rw [h]; simpa using h144)
      have hidx_le4 : N.index ≤ 4 := by
        have hmul := Subgroup.card_mul_index N
        rw [h144] at hmul
        nlinarith
      have hdvd_fact := simple_dvd_index_factorial hsimple N hN_ne_top
      rw [h144] at hdvd_fact
      have hfact_le : N.index.factorial ≤ 24 := Nat.factorial_le hidx_le4
      have h144_le : 144 ≤ N.index.factorial := Nat.le_of_dvd (Nat.factorial_pos _) hdvd_fact
      omega
  -- Now all 16 Sylow 3-subgroups intersect trivially => 16 * 8 = 128 non-identity 3-elements!
  let S3 : Finset G := Finset.univ.filter (fun x : G => x ≠ 1 ∧ orderOf x ∣ 9)
  have hS3_ge : 128 ≤ S3.card := by
    let _ : Fintype (Sylow 3 G) := Fintype.ofFinite (Sylow 3 G)
    let f : (Σ P : Sylow 3 G, {x : P.toSubgroup // x ≠ 1}) → S3 := fun q =>
      ⟨q.2.1.1, by
        simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => q.2.2 (Subtype.ext h), orderOf_dvd_of_mem_subgroup (hP3_card q.1) q.2.1.2⟩⟩
    have hf_inj : Function.Injective f := by
      intro ⟨P, ⟨x, hx⟩⟩ ⟨Q, ⟨y, hy⟩⟩ hxy
      have hval : (x : G) = (y : G) := congrArg Subtype.val hxy
      have hx1 : (x : G) ≠ 1 := fun h => hx (Subtype.ext h)
      have hPQ : P = Q := by
        by_contra hne
        exact hx1 (hinter1 P Q hne x x.2 (hval ▸ y.2))
      subst hPQ
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext hval)))
    have hcard_dom : Fintype.card (Σ P : Sylow 3 G, {x : P.toSubgroup // x ≠ 1}) = 128 := by
      rw [Fintype.card_sigma]
      have hterm : ∀ P : Sylow 3 G, Fintype.card {x : P.toSubgroup // x ≠ 1} = 8 := fun P =>
        card_subtype_ne_one (by rw [← Nat.card_eq_fintype_card]; exact hP3_card P)
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have : Fintype.card (Sylow 3 G) = 16 := by rw [← Nat.card_eq_fintype_card]; exact hk3
      omega
    have hle := Fintype.card_le_of_injective f hf_inj
    rw [hcard_dom, Fintype.card_coe] at hle
    exact hle
  have h2_info := not_dvd_factorial_of_simple_sylow hsimple hnsolv 2 Nat.prime_two (by omega)
  have : Nontrivial (Sylow 2 G) := Finite.one_lt_card_iff_nontrivial.mp h2_info.1
  obtain ⟨P2, Q2, hne2⟩ := exists_pair_ne (Sylow 2 G)
  have hP2_card : Nat.card P2.toSubgroup = 16 := by
    have := sylow_card_fact Nat.prime_two P2; rw [h144, hfac2] at this; simpa using this
  have hQ2_card : Nat.card Q2.toSubgroup = 16 := by
    have := sylow_card_fact Nat.prime_two Q2; rw [h144, hfac2] at this; simpa using this
  let U : Finset G := Finset.univ.filter (fun x : G => x ∈ P2.toSubgroup ∨ x ∈ Q2.toSubgroup)
  have hU_disj : Disjoint U S3 := by
    rw [Finset.disjoint_left]
    intro x hxU hxS
    simp only [U, S3, Finset.mem_filter, Finset.mem_univ, true_and] at hxU hxS
    have h16 : orderOf x ∣ 16 := by
      rcases hxU with hxP | hxQ
      · exact orderOf_dvd_of_mem_subgroup hP2_card hxP
      · exact orderOf_dvd_of_mem_subgroup hQ2_card hxQ
    have hord1 : orderOf x = 1 := Nat.dvd_one.mp (Nat.dvd_gcd h16 hxS.2)
    exact hxS.1 (orderOf_eq_one_iff.mp hord1)
  have hU_gt : 16 < U.card := by
    let P2s : Finset G := Finset.univ.filter (fun x : G => x ∈ P2.toSubgroup)
    have hP2s_card : P2s.card = 16 := by
      have hsub : P2s.card = Fintype.card P2.toSubgroup := (Fintype.card_subtype _).symm
      rw [hsub, ← Nat.card_eq_fintype_card]; exact hP2_card
    have hsub : P2s ⊂ U := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => by
        simp only [P2s, U, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact Or.inl hx, ?_⟩
      intro heq
      apply hne2; apply Sylow.ext
      have hQleP : Q2.toSubgroup ≤ P2.toSubgroup := fun y hy => by
        have hyU : y ∈ U := by simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inr hy
        rw [← heq] at hyU
        simp only [P2s, Finset.mem_filter, Finset.mem_univ, true_and] at hyU
        exact hyU
      exact (Subgroup.eq_of_le_of_card_ge hQleP (by rw [hQ2_card, hP2_card])).symm
    have := Finset.card_lt_card hsub; omega
  have htot : U.card + S3.card ≤ Fintype.card G := by
    rw [← Finset.card_union_of_disjoint hU_disj]
    exact Finset.card_le_univ _
  have hG144 : Fintype.card G = 144 := by rw [← Nat.card_eq_fintype_card]; exact h144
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

private lemma factorization_le_eight {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hle : n < 168) :
    n.factorization p ≤ 8 := by
  have hpow_le : p ^ n.factorization p ≤ n := Nat.le_of_dvd hn (Nat.ordProj_dvd n p)
  have h2pow : 2 ^ n.factorization p ≤ p ^ n.factorization p := Nat.pow_le_pow_left hp.two_le _
  by_contra hgt
  have h8 : 8 ≤ n.factorization p := by omega
  have h256 : 256 ≤ 2 ^ n.factorization p := by
    calc (256 : ℕ) = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ n.factorization p := Nat.pow_le_pow_right (by decide) h8
  omega

private def smallPrimes168 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167]

private def pickPrime168 (n : ℕ) : ℕ :=
  if n == 12 || n == 24 || n == 48 || n == 80 || n == 96 || n == 160 then 2
  else if n == 36 || n == 72 || n == 108 then 3
  else (smallPrimes168.reverse.find? (fun p => n % p == 0)).getD 2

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

private def isPrimePowLt168 (n : ℕ) : Bool :=
  smallPrimes168.any (fun p => [0, 1, 2, 3, 4, 5, 6, 7].any (fun a => n == p ^ a))

private def checkSimpleOrder168 (n : ℕ) : Bool :=
  let is2Odd := (n % 2 == 0) && !(n % 4 == 0)
  if n == 0 || n == 60 || n == 120 || n == 56 || n == 105 || n == 112 || n == 132 || n == 144 ||
      isPrimePowLt168 n || is2Odd then true
  else
    let p := pickPrime168 n
    let q := n / maxPrimePowFuel 8 p n
    p.Prime && (n % p == 0) && checkNoSylowK n p q q

private lemma checkSimpleOrder168_all : ∀ n : ℕ, n < 168 → checkSimpleOrder168 n = true := by
  have h0 : (List.range 42).all (fun k => checkSimpleOrder168 k) = true := by decide
  have h1 : (List.range 42).all (fun k => checkSimpleOrder168 (k + 42)) = true := by decide
  have h2 : (List.range 42).all (fun k => checkSimpleOrder168 (k + 84)) = true := by decide
  have h3 : (List.range 42).all (fun k => checkSimpleOrder168 (k + 126)) = true := by decide
  intro n hn
  by_cases c0 : n < 42
  · exact List.all_eq_true.mp h0 n (List.mem_range.mpr c0)
  · by_cases c1 : n < 84
    · have := List.all_eq_true.mp h1 (n - 42) (List.mem_range.mpr (by omega))
      rwa [Nat.sub_add_cancel (by omega)] at this
    · by_cases c2 : n < 126
      · have := List.all_eq_true.mp h2 (n - 84) (List.mem_range.mpr (by omega))
        rwa [Nat.sub_add_cancel (by omega)] at this
      · have := List.all_eq_true.mp h3 (n - 126) (List.mem_range.mpr (by omega))
        rwa [Nat.sub_add_cancel (by omega)] at this

private lemma prime_of_lt_196 {p : ℕ} (h2 : 2 ≤ p) (hlt : p < 196)
    (hdiv : ([2, 3, 5, 7, 11, 13] : List ℕ).all (fun d => decide (p ≤ d ∨ p % d ≠ 0)) = true) :
    p.Prime := by
  by_contra hnp
  have hp1 : p ≠ 1 := by omega
  have hmin_prime : p.minFac.Prime := Nat.minFac_prime hp1
  have hmin_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hmin_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hmin_le : p.minFac ≤ 13 := by nlinarith
  have hmin_lt : p.minFac < p := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hmin_dvd) fun heq =>
    hnp (heq ▸ hmin_prime)
  have hmin_mem : p.minFac ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) := by
    have hge2 : 2 ≤ p.minFac := hmin_prime.two_le
    interval_cases q : p.minFac
    all_goals first | decide | exact absurd hmin_prime (by decide)
  have hall := List.all_eq_true.mp hdiv p.minFac hmin_mem
  rw [decide_eq_true_eq] at hall
  rcases hall with hle | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hmin_dvd)

private lemma smallPrimes168_prime : ∀ p ∈ smallPrimes168, p.Prime := by
  have hall : smallPrimes168.all (fun p =>
      decide (2 ≤ p) && decide (p < 196) &&
      ([2, 3, 5, 7, 11, 13] : List ℕ).all (fun d => decide (p ≤ d ∨ p % d ≠ 0))) = true := by
    decide
  intro p hp
  have h := List.all_eq_true.mp hall p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact prime_of_lt_196 h.1.1 h.1.2 h.2

private lemma simple_card_eq_60_or_120_of_lt_168 {G : Type*} [Group G] [Finite G]
    (hsimple : IsSimpleGroup G) (hnsolv : ¬ Group.IsSolvable G) (hlt : Nat.card G < 168) :
    Nat.card G = 60 ∨ Nat.card G = 120 := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hnot_pp : ∀ p : ℕ, p.Prime → ∀ a : ℕ, Nat.card G ≠ p ^ a := fun p hp a hpa =>
    hnsolv (isSolvable_of_isPGroup hp (IsPGroup.of_card hpa))
  have hnot_2odd : ¬ (2 ∣ Nat.card G ∧ ¬ 4 ∣ Nat.card G) := by
    intro ⟨h2, h4⟩
    obtain ⟨N, hNnorm, hNidx⟩ := exists_index_two_of_two_mul_odd h2 h4
    rcases hsimple.eq_bot_or_eq_top_of_normal N hNnorm with rfl | rfl
    · rw [Subgroup.index_bot] at hNidx
      exact hnot_pp 2 Nat.prime_two 1 (by simpa using hNidx)
    · rw [Subgroup.index_top] at hNidx; omega
  have hne56 : Nat.card G ≠ 56 := simple_card_ne_56 hsimple hnsolv
  have hne105 : Nat.card G ≠ 105 := simple_card_ne_105 hsimple hnsolv
  have hne112 : Nat.card G ≠ 112 := simple_card_ne_112 hsimple hnsolv
  have hne132 : Nat.card G ≠ 132 := simple_card_ne_132 hsimple hnsolv
  have hne144 : Nat.card G ≠ 144 := simple_card_ne_144 hsimple hnsolv
  by_contra hneither
  have hne60 : Nat.card G ≠ 60 := fun h => hneither (Or.inl h)
  have hne120 : Nat.card G ≠ 120 := fun h => hneither (Or.inr h)
  set n := Nat.card G
  have hchk : checkSimpleOrder168 n = true := checkSimpleOrder168_all n hlt
  have hnot_isPP : isPrimePowLt168 n = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    simp only [isPrimePowLt168, List.any_eq_true] at htrue
    rcases htrue with ⟨p, hp_mem, a, _, ha_eq⟩
    exact hnot_pp p (smallPrimes168_prime p hp_mem) a (beq_iff_eq.mp ha_eq)
  have hnot_2odd_b : ((n % 2 == 0) && !(n % 4 == 0)) = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    rw [Bool.and_eq_true, Bool.not_eq_true'] at htrue
    apply hnot_2odd
    refine ⟨Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp htrue.1), fun h4 => ?_⟩
    have : n % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
    rw [this] at htrue; simp at htrue
  simp only [checkSimpleOrder168] at hchk
  have hcond_false : ((n == 0) || (n == 60) || (n == 120) || (n == 56) || (n == 105) ||
      (n == 112) || (n == 132) || (n == 144) || isPrimePowLt168 n ||
      ((n % 2 == 0) && !(n % 4 == 0))) = false := by
    rw [hnot_isPP, hnot_2odd_b]
    simp [Nat.ne_of_gt hpos, hne60, hne120, hne56, hne105, hne112, hne132, hne144]
  rw [hcond_false] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  set p := pickPrime168 n
  set q := n / maxPrimePowFuel 8 p n
  have hp : p.Prime := of_decide_eq_true hchk.1.1
  have hpG : p ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hchk.1.2)
  have hsylow := not_dvd_factorial_of_simple_sylow hsimple hnsolv p hp hpG
  set k := Nat.card (Sylow p G)
  rcases hsylow with ⟨hk1, hkdvd, hkmod, hkfact⟩
  have hmp : maxPrimePowFuel 8 p n = p ^ n.factorization p :=
    maxPrimePowFuel_eq p hp 8 n hpos (factorization_le_eight hp hpos hlt)
  have hkdvd_q : k ∣ q := by change k ∣ n / maxPrimePowFuel 8 p n; rw [hmp]; exact hkdvd
  have hq_pos : 0 < q := by
    change 0 < n / maxPrimePowFuel 8 p n
    rw [hmp]
    exact Nat.div_pos (Nat.le_of_dvd hpos (Nat.ordProj_dvd n p)) (pow_pos hp.pos _)
  have hk_le_q : k ≤ q := Nat.le_of_dvd hq_pos hkdvd_q
  exact checkNoSylowK_true q hchk.2 k hk_le_q hk1 hkdvd_q hkmod hkfact

private lemma non_solvable_lt_168_card_eq_60_or_120 :
    ∀ (m : ℕ) (G : Type) [Group G] [Finite G],
      Nat.card G ≤ m → m < 168 → ¬ Group.IsSolvable G →
      Nat.card G = 60 ∨ Nat.card G = 120 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ _ hle hm hnsolv
    by_cases hsimple : IsSimpleGroup G
    · exact simple_card_eq_60_or_120_of_lt_168 hsimple hnsolv (by omega)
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
      let _ : N.Normal := hN
      have hmul : Nat.card N * Nat.card (G ⧸ N) = Nat.card G := by
        rw [← Subgroup.index_eq_card]; exact Subgroup.card_mul_index N
      have hNgt : 1 < Nat.card N := by
        have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNbot
        exact Finite.one_lt_card
      have hQgt : 1 < Nat.card (G ⧸ N) := by
        by_contra hle1
        have hQ1 : Nat.card (G ⧸ N) = 1 := by
          have : 0 < Nat.card (G ⧸ N) := Nat.card_pos; omega
        have hNcard : Nat.card N = Nat.card G := by nlinarith
        exact hNtop (Subgroup.eq_top_of_card_eq N (by
          let _ : Fintype G := Fintype.ofFinite G
          let _ : Fintype N := Fintype.ofFinite N
          simpa [Nat.card_eq_fintype_card] using hNcard))
      have hNlt : Nat.card N < Nat.card G := by nlinarith
      have hQlt : Nat.card (G ⧸ N) < Nat.card G := by nlinarith
      by_cases hNsolv : Group.IsSolvable N
      · by_cases hQsolv : Group.IsSolvable (G ⧸ N)
        · exact False.elim (hnsolv (isSolvable_of_normal_subgroup N hNsolv hQsolv))
        · have hQ60 := ih (Nat.card (G ⧸ N)) (by omega) (G ⧸ N) le_rfl (by omega) hQsolv
          rcases hQ60 with h60 | h120
          · rw [h60] at hmul
            have : Nat.card G = 120 := by omega
            exact Or.inr this
          · rw [h120] at hmul; exfalso; omega
      · have hN60 := ih (Nat.card N) (by omega) N le_rfl (by omega) hNsolv
        rcases hN60 with h60 | h120
        · rw [h60] at hmul
          have : Nat.card G = 120 := by omega
          exact Or.inr this
        · rw [h120] at hmul; exfalso; omega

private lemma prime_padicVal_120_eq_one {p : ℕ} (hp : p.Prime) (hv : padicValNat p 120 = 1) :
    p = 3 ∨ p = 5 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hdvd : p ∣ 120 := by
    by_contra hndvd
    have h0 : padicValNat p 120 = 0 := padicValNat.eq_zero_of_not_dvd hndvd
    omega
  have hle : p ≤ 120 := Nat.le_of_dvd (by decide) hdvd
  have hne2 : p ≠ 2 := by
    intro h2; subst h2
    have hv2 : padicValNat 2 120 = 3 := by
      have : (120 : ℕ) = 2 ^ 3 * 15 := by decide
      rw [this, padicValNat.mul (by decide) (by decide), padicValNat.prime_pow]
      have h0 : padicValNat 2 15 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      omega
    omega
  have h235 : p = 2 ∨ p = 3 ∨ p = 5 := by
    have hdec : ∀ n : Fin 121, n.1.Prime → n.1 ∣ 120 → n.1 = 2 ∨ n.1 = 3 ∨ n.1 = 5 := by decide
    exact hdec ⟨p, Nat.lt_succ_of_le hle⟩ hp hdvd
  rcases h235 with rfl | rfl | rfl
  · exact False.elim (hne2 rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Nat.card G = 120 → ¬ Group.IsSolvable G → ∀ (p : ℕ),
    (p = 3 ∨ p = 5) → TrivialPCore (G := G) p →
    ∀ (S : Sylow p G) (P : Ideal AlgebraicIntegers),
      P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
    ∀ χ : IrreducibleCharacter G, ¬ p ∣ χ.degree →
      Nat.card {θ : IrreducibleCharacter G // SameBlock P θ χ} =
        Nat.card {φ : IrreducibleCharacter (Subgroup.normalizer (S.toSubgroup : Set G)) //
          InducesToBlock P (Subgroup.normalizer (S.toSubgroup : Set G)) φ χ}

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], 168 ≤ Nat.card G → ¬ Group.IsSolvable G → ∀ (p : ℕ),
    p.Prime → padicValNat p (Nat.card G) = 1 → TrivialPCore (G := G) p →
    ∀ (S : Sylow p G) (P : Ideal AlgebraicIntegers),
      P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
    ∀ χ : IrreducibleCharacter G, ¬ p ∣ χ.degree →
      Nat.card {θ : IrreducibleCharacter G // SameBlock P θ χ} =
        Nat.card {φ : IrreducibleCharacter (Subgroup.normalizer (S.toSubgroup : Set G)) //
          InducesToBlock P (Subgroup.normalizer (S.toSubgroup : Set G)) φ χ}

theorem main : H1 → H2 → OMA.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 G _ _ hgt hnsolv p hp hv hcore S P hmax hpP χ hndvd
  by_cases hlt : Nat.card G < 168
  · have h60or120 := non_solvable_lt_168_card_eq_60_or_120 (Nat.card G) G le_rfl hlt hnsolv
    have h120 : Nat.card G = 120 := by omega
    rw [h120] at hv
    exact h1 G h120 hnsolv p (prime_padicVal_120_eq_one hp hv) hcore S P hmax hpP χ hndvd
  · exact h2 G (Nat.le_of_not_lt hlt) hnsolv p hp hv hcore S P hmax hpP χ hndvd

end OMA.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
