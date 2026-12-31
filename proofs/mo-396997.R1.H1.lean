import OMAReductions.R_mo_396997_R1

-- Credit: @GusEllerm

namespace OMA.P_mo_396997_R1_H1

open Finset

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have h : z.val = 0 ∨ z.val = 1 := by have := z.val_lt; omega
  rcases h with h | h
  · left; exact (ZMod.val_eq_zero z).mp h
  · right; exact Fin.ext h

private lemma surj_zmod2_of_index_two {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (hidx : H.index = 2) :
    ∃ φ : G →* Multiplicative (ZMod 2), Function.Surjective φ := by
  classical
  have hnorm : H.Normal := Subgroup.normal_of_index_eq_two hidx
  have hcardQ : Nat.card (G ⧸ H) = 2 := by
    simpa [Subgroup.index] using hidx
  have hmul_not_mem : ∀ a b : G, a ∉ H → b ∉ H → a * b ∈ H := by
    intro a b ha hb
    have hq_ne1 : (a : G ⧸ H) ≠ 1 := by
      intro h
      exact ha ((QuotientGroup.eq_one_iff a).mp h)
    have hq_ne2 : (b : G ⧸ H) ≠ 1 := by
      intro h
      exact hb ((QuotientGroup.eq_one_iff b).mp h)
    have hq_eq : (a : G ⧸ H) = (b : G ⧸ H) := by
      have : Fintype (G ⧸ H) := Fintype.ofFinite _
      have hc : Fintype.card (G ⧸ H) = 2 := by rwa [← Nat.card_eq_fintype_card]
      have hcard_univ : (Finset.univ : Finset (G ⧸ H)).card = 2 := hc
      have hsub : ({1, (a : G ⧸ H)} : Finset (G ⧸ H)).card = 2 :=
        Finset.card_pair hq_ne1.symm
      have heq_univ : ({1, (a : G ⧸ H)} : Finset (G ⧸ H)) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by omega)
      have hb_mem : (b : G ⧸ H) ∈ ({1, (a : G ⧸ H)} : Finset (G ⧸ H)) := by
        rw [heq_univ]; exact Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
      exact (hb_mem.resolve_left hq_ne2).symm
    have hinv_b : (b : G ⧸ H)⁻¹ = (b : G ⧸ H) := by
      have hord : orderOf (b : G ⧸ H) ∣ 2 := by
        rw [← hcardQ]
        exact orderOf_dvd_natCard (b : G ⧸ H)
      have hsq : (b : G ⧸ H) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
      exact inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq)
    have hprod : ((a * b : G) : G ⧸ H) = 1 := by
      rw [QuotientGroup.mk_mul, hq_eq]
      nth_rw 1 [← hinv_b]
      exact inv_mul_cancel _
    exact (QuotientGroup.eq_one_iff (a * b)).mp hprod
  let φ : G →* Multiplicative (ZMod 2) :=
    { toFun := fun g => if g ∈ H then Multiplicative.ofAdd (0 : ZMod 2)
        else Multiplicative.ofAdd (1 : ZMod 2)
      map_one' := by simp [H.one_mem]
      map_mul' := fun a b => by
        by_cases ha : a ∈ H <;> by_cases hb : b ∈ H
        · simp [ha, hb, H.mul_mem ha hb]
        · have hab : a * b ∉ H := fun h => hb (by simpa using H.mul_mem (H.inv_mem ha) h)
          simp [ha, hb, hab]
        · have hab : a * b ∉ H := fun h => ha (by simpa using H.mul_mem h (H.inv_mem hb))
          simp [ha, hb, hab]
        · have hab : a * b ∈ H := hmul_not_mem a b ha hb
          have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) =
              Multiplicative.ofAdd (0 : ZMod 2) :=
            Multiplicative.toAdd.injective (by simp; decide)
          simp [ha, hb, hab, h11] }
  refine ⟨φ, ?_⟩
  intro y
  have hcases : y = Multiplicative.ofAdd (0 : ZMod 2) ∨ y = Multiplicative.ofAdd (1 : ZMod 2) := by
    rcases zmod2_cases (Multiplicative.toAdd y) with h | h
    · left; exact (Multiplicative.toAdd.injective (by simpa using h))
    · right; exact (Multiplicative.toAdd.injective (by simpa using h))
  rcases hcases with rfl | rfl
  · exact ⟨1, by simp [φ, H.one_mem]⟩
  · have hnotall : ∃ g : G, g ∉ H := by
      by_contra hall
      push Not at hall
      have htop : H = ⊤ := by ext x; simp [hall x]
      rw [htop, Subgroup.index_top] at hidx
      omega
    obtain ⟨g, hg⟩ := hnotall
    exact ⟨g, by simp [φ, hg]⟩

private lemma exists_surj_zmod2_of_card_8 {Q : Type*} [Group Q] [Fintype Q]
    (hcard : Fintype.card Q = 8) :
    ∃ φ : Q →* Multiplicative (ZMod 2), Function.Surjective φ := by
  classical
  have hord_dvd : ∀ x : Q, orderOf x ∣ 8 := fun x => by
    rw [← hcard]; exact orderOf_dvd_card
  by_cases h4 : ∃ a : Q, orderOf a = 4
  · obtain ⟨a, ha⟩ := h4
    let H := Subgroup.zpowers a
    have hcardH : Fintype.card H = 4 := by
      rw [Fintype.card_zpowers, ha]
    have hmul := Subgroup.index_mul_card H
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard, hcardH] at hmul
    exact surj_zmod2_of_index_two H (by omega)
  · by_cases h8 : ∃ a : Q, orderOf a = 8
    · obtain ⟨a, ha⟩ := h8
      let H := Subgroup.zpowers (a ^ 2)
      have ha2 : orderOf (a ^ 2) = 4 := by
        rw [orderOf_pow, ha]; decide
      have hcardH : Fintype.card H = 4 := by
        rw [Fintype.card_zpowers, ha2]
      have hmul := Subgroup.index_mul_card H
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard, hcardH] at hmul
      exact surj_zmod2_of_index_two H (by omega)
    · have hsq1 : ∀ x : Q, x ^ 2 = 1 := by
        intro x
        have hd : orderOf x ∣ 8 := hord_dvd x
        have hpos : 0 < orderOf x := orderOf_pos x
        have hle : orderOf x ≤ 8 := Nat.le_of_dvd (by omega) hd
        have hne4 : orderOf x ≠ 4 := fun h => h4 ⟨x, h⟩
        have hne8 : orderOf x ≠ 8 := fun h => h8 ⟨x, h⟩
        have h12 : orderOf x = 1 ∨ orderOf x = 2 := by
          interval_cases (orderOf x) <;> simp_all
        rcases h12 with h | h
        · rw [orderOf_eq_one_iff.mp h]; simp
        · rw [← h]; exact pow_orderOf_eq_one x
      have hcomm : ∀ x y : Q, x * y = y * x := by
        intro x y
        have hinv : ∀ z : Q, z⁻¹ = z := fun z =>
          inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq1 z)
        calc
          x * y = (x * y)⁻¹ := (hinv _).symm
          _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
          _ = y * x := by rw [hinv, hinv]
      have hnt : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨a, ha⟩ := exists_ne (1 : Q)
      have hcard_a : ({1, a} : Finset Q).card = 2 := Finset.card_pair ha.symm
      have hne_univ : ({1, a} : Finset Q) ≠ Finset.univ := by
        intro h
        have := congrArg Finset.card h
        rw [hcard_a, Finset.card_univ, hcard] at this
        omega
      obtain ⟨b, hb⟩ : ∃ b : Q, b ∉ ({1, a} : Finset Q) := by
        by_contra hall
        push Not at hall
        exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      rcases hb with ⟨hb1, hba⟩
      have hab1 : a * b ≠ 1 := by
        intro h
        have : b = a⁻¹ := eq_inv_of_mul_eq_one_right h
        have hinv_a : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq1 a)
        exact hba (this.trans hinv_a)
      have haba : a * b ≠ a := fun h => hb1 (mul_left_cancel (h.trans (mul_one a).symm))
      have habb : a * b ≠ b := fun h => ha (mul_right_cancel (h.trans (one_mul b).symm))
      let S4 : Finset Q := {1, a, b, a * b}
      have hS4_card : S4.card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [habb.symm]
        · simp [Ne.symm hba, haba.symm]
        · simp [ha.symm, Ne.symm hb1, hab1.symm]
      let H : Subgroup Q :=
        { carrier := (S4 : Set Q)
          one_mem' := by simp [S4]
          mul_mem' := by
            intro x y hx hy
            simp only [Finset.mem_coe, S4, Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
            have ha2 : a * a = 1 := by simpa [sq] using hsq1 a
            have hb2 : b * b = 1 := by simpa [sq] using hsq1 b
            rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
            · simp
            · simp
            · simp
            · simp
            · simp
            · simp [ha2]
            · simp
            · simp [← mul_assoc, ha2]
            · simp
            · simp [hcomm x y]
            · simp [hb2]
            · rw [hcomm x (a * x), mul_assoc, hb2, mul_one]; simp
            · simp
            · rw [hcomm (y * b) y, ← mul_assoc, ha2, one_mul]; simp
            · rw [mul_assoc, hb2, mul_one]; simp
            · rw [← sq, hsq1]; simp
          inv_mem' := by
            intro x hx
            have hinv_x : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq1 x)
            rwa [hinv_x] }
      have hcardH : Fintype.card H = 4 := by
        have h1 : Fintype.card H = Fintype.card {x : Q // x ∈ S4} :=
          Fintype.card_congr (Equiv.refl _)
        rw [h1, Fintype.card_coe, hS4_card]
      have hmul := Subgroup.index_mul_card H
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard, hcardH] at hmul
      exact surj_zmod2_of_index_two H (by omega)

private lemma exists_surj_zmod7_of_card_7 {Q : Type*} [Group Q] [Fintype Q]
    (hcard : Fintype.card Q = 7) :
    ∃ φ : Q →* Multiplicative (ZMod 7), Function.Surjective φ := by
  classical
  have hnt : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g, hg⟩ := exists_ne (1 : Q)
  have hord_dvd : orderOf g ∣ 7 := by
    rw [← hcard]; exact orderOf_dvd_card
  have hord_ne1 : orderOf g ≠ 1 := fun h => hg (orderOf_eq_one_iff.mp h)
  have hord_eq : orderOf g = 7 :=
    (Nat.prime_seven.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
  have hg7 : g ^ 7 = 1 := by
    rw [← hord_eq]; exact pow_orderOf_eq_one g
  have hpow_mod : ∀ n : ℕ, g ^ (n % 7) = g ^ n := by
    intro n
    have hdiv := Nat.div_add_mod n 7
    calc
      g ^ (n % 7) = (g ^ 7) ^ (n / 7) * g ^ (n % 7) := by rw [hg7, one_pow, one_mul]
      _ = g ^ (7 * (n / 7) + n % 7) := by rw [← pow_mul, ← pow_add]
      _ = g ^ n := by rw [hdiv]
  let f : Multiplicative (ZMod 7) →* Q :=
    { toFun := fun z => g ^ (Multiplicative.toAdd z).val
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, ZMod.val_add, hpow_mod, pow_add] }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro z hz
    have hdvd : 7 ∣ (Multiplicative.toAdd z).val := by
      have hdvd' : orderOf g ∣ (Multiplicative.toAdd z).val := orderOf_dvd_of_pow_eq_one hz
      rwa [hord_eq] at hdvd'
    have hlt : (Multiplicative.toAdd z).val < 7 := (Multiplicative.toAdd z).val_lt
    have hv0 : (Multiplicative.toAdd z).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    have hz0 : Multiplicative.toAdd z = 0 := (ZMod.val_eq_zero _).mp hv0
    exact Multiplicative.toAdd.injective (by simpa using hz0)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by
      rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card, hcard]⟩
  let e : Multiplicative (ZMod 7) ≃* Q := MulEquiv.ofBijective f hbij
  exact ⟨e.symm.toMonoidHom, e.symm.surjective⟩

private lemma exists_surj_zmod_of_card_56 {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = 56) :
    ∃ (p : ℕ), (p = 2 ∨ p = 7) ∧
      ∃ φ : G →* Multiplicative (ZMod p), Function.Surjective φ := by
  classical
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have P7 : Sylow 7 G := Classical.arbitrary (Sylow 7 G)
  have hcardP7 : Fintype.card P7 = 7 := by
    have h1 := P7.card_eq_multiplicity
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard] at h1
    have hfac : (56 : ℕ).factorization 7 = 1 := by
      have : (56 : ℕ) = 2 ^ 3 * 7 ^ 1 := by norm_num
      rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_seven]
      simp
    rw [hfac, pow_one] at h1
    exact h1
  have hidxP7 : P7.toSubgroup.index = 8 := by
    have hmul := Subgroup.index_mul_card P7.toSubgroup
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard, hcardP7] at hmul
    omega
  have hn7_dvd : Fintype.card (Sylow 7 G) ∣ 8 := by
    have h := P7.card_dvd_index
    rw [Nat.card_eq_fintype_card, hidxP7] at h
    exact h
  have hn7_mod : Fintype.card (Sylow 7 G) ≡ 1 [MOD 7] := by
    have h := card_sylow_modEq_one 7 G
    rwa [Nat.card_eq_fintype_card] at h
  have hn7_pos : 0 < Fintype.card (Sylow 7 G) := Fintype.card_pos_iff.mpr ⟨P7⟩
  have hn7_le : Fintype.card (Sylow 7 G) ≤ 8 := Nat.le_of_dvd (by omega) hn7_dvd
  have hn7_cases : Fintype.card (Sylow 7 G) = 1 ∨ Fintype.card (Sylow 7 G) = 8 := by
    change Fintype.card (Sylow 7 G) % 7 = 1 % 7 at hn7_mod
    have : Fintype.card (Sylow 7 G) = 1 ∨ Fintype.card (Sylow 7 G) = 2 ∨
        Fintype.card (Sylow 7 G) = 4 ∨ Fintype.card (Sylow 7 G) = 8 := by
      interval_cases (Fintype.card (Sylow 7 G)) <;> simp_all
    rcases this with h | h | h | h <;> omega
  rcases hn7_cases with hn1 | hn8
  · have : Subsingleton (Sylow 7 G) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have : P7.toSubgroup.Normal := Sylow.normal_of_subsingleton P7
    have hcardQ : Fintype.card (G ⧸ P7.toSubgroup) = 8 := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup P7.toSubgroup
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        hcard, hcardP7] at h
      omega
    obtain ⟨ψ, hψ⟩ := exists_surj_zmod2_of_card_8 hcardQ
    exact ⟨2, Or.inl rfl, ψ.comp (QuotientGroup.mk' P7.toSubgroup),
      hψ.comp (QuotientGroup.mk'_surjective P7.toSubgroup)⟩
  · have hcard_each : ∀ P : Sylow 7 G, Fintype.card P = 7 := fun P => by
      have h1 := P.card_eq_multiplicity
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard] at h1
      have hfac : (56 : ℕ).factorization 7 = 1 := by
        have : (56 : ℕ) = 2 ^ 3 * 7 ^ 1 := by norm_num
        rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_seven]
        simp
      rw [hfac, pow_one] at h1
      exact h1
    let S7 : Sylow 7 G → Finset G := fun P => (Finset.univ.filter fun x : G => x ∈ P.toSubgroup).erase 1
    have hS7_card : ∀ P : Sylow 7 G, (S7 P).card = 6 := fun P => by
      have hf : (Finset.univ.filter fun x : G => x ∈ P.toSubgroup).card = 7 := by
        simpa [Fintype.card_subtype] using hcard_each P
      rw [Finset.card_erase_of_mem (by simp [P.toSubgroup.one_mem]), hf]
    have hS7_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Sylow 7 G)) S7 := by
      intro P _ Q _ hne
      change Disjoint (S7 P) (S7 Q)
      rw [Finset.disjoint_left]
      intro x hxP hxQ
      have hx1 : x ≠ 1 := (Finset.mem_erase.mp hxP).1
      have hxP' : x ∈ P.toSubgroup := (Finset.mem_filter.mp (Finset.mem_erase.mp hxP).2).2
      have hxQ' : x ∈ Q.toSubgroup := (Finset.mem_filter.mp (Finset.mem_erase.mp hxQ).2).2
      have hsub_le : Subgroup.zpowers x ≤ P.toSubgroup := Subgroup.zpowers_le.mpr hxP'
      have hsub_leQ : Subgroup.zpowers x ≤ Q.toSubgroup := Subgroup.zpowers_le.mpr hxQ'
      have hord_dvd : orderOf x ∣ 7 := by
        have h1 : orderOf (⟨x, hxP'⟩ : P.toSubgroup) ∣ Fintype.card P := orderOf_dvd_card
        rw [hcard_each P, Subgroup.orderOf_mk] at h1
        exact h1
      have hord_ne1 : orderOf x ≠ 1 := fun h => hx1 (orderOf_eq_one_iff.mp h)
      have hord_eq : orderOf x = 7 :=
        (Nat.prime_seven.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
      have hcard_z : Fintype.card (Subgroup.zpowers x) = 7 := by
        rw [Fintype.card_zpowers, hord_eq]
      have hEqP : Subgroup.zpowers x = P.toSubgroup :=
        Subgroup.eq_of_le_of_card_ge hsub_le (by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_z, hcard_each P])
      have hEqQ : Subgroup.zpowers x = Q.toSubgroup :=
        Subgroup.eq_of_le_of_card_ge hsub_leQ (by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_z, hcard_each Q])
      exact hne (Sylow.ext (hEqP.symm.trans hEqQ))
    let U : Finset G := Finset.univ.biUnion S7
    have hU_card : U.card = 48 := by
      rw [Finset.card_biUnion hS7_disj]
      simp [hS7_card, hn8]
    have P2 : Sylow 2 G := Classical.arbitrary (Sylow 2 G)
    have hcardP2 : Fintype.card P2 = 8 := by
      have h1 := P2.card_eq_multiplicity
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard] at h1
      have hfac : (56 : ℕ).factorization 2 = 3 := by
        have : (56 : ℕ) = 2 ^ 3 * 7 ^ 1 := by norm_num
        rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_seven]
        simp
      rw [hfac] at h1
      exact h1
    let F2 : Finset G := Finset.univ.filter fun x : G => x ∈ P2.toSubgroup
    have hF2_card : F2.card = 8 := by
      simpa [F2, Fintype.card_subtype] using hcardP2
    have hdisj_U_F2 : Disjoint U F2 := by
      rw [Finset.disjoint_left]
      intro x hxU hxF2
      obtain ⟨P, _, hxP⟩ := Finset.mem_biUnion.mp hxU
      have hx1 : x ≠ 1 := (Finset.mem_erase.mp hxP).1
      have hxP' : x ∈ P.toSubgroup := (Finset.mem_filter.mp (Finset.mem_erase.mp hxP).2).2
      have hx2' : x ∈ P2.toSubgroup := (Finset.mem_filter.mp hxF2).2
      have hd7 : orderOf x ∣ 7 := by
        have h1 : orderOf (⟨x, hxP'⟩ : P.toSubgroup) ∣ Fintype.card P := orderOf_dvd_card
        rw [hcard_each P, Subgroup.orderOf_mk] at h1
        exact h1
      have hd8 : orderOf x ∣ 8 := by
        have h1 : orderOf (⟨x, hx2'⟩ : P2.toSubgroup) ∣ Fintype.card P2 := orderOf_dvd_card
        rw [hcardP2, Subgroup.orderOf_mk] at h1
        exact h1
      have hd1 : orderOf x ∣ Nat.gcd 7 8 := Nat.dvd_gcd hd7 hd8
      have hgcd : Nat.gcd 7 8 = 1 := by decide
      rw [hgcd, Nat.dvd_one] at hd1
      exact hx1 (orderOf_eq_one_iff.mp hd1)
    have hU_compl : ∀ x : G, x ∈ P2.toSubgroup ↔ x ∉ U := by
      have hunion : (U ∪ F2).card = 56 := by
        rw [Finset.card_union_of_disjoint hdisj_U_F2, hU_card, hF2_card]
      have huniv : U ∪ F2 = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ, hcard, hunion])
      intro x
      constructor
      · intro hx hxU
        exact Finset.disjoint_left.mp hdisj_U_F2 hxU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      · intro hxU
        have hxmem : x ∈ U ∪ F2 := by rw [huniv]; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hxmem with h | h
        · exact absurd h hxU
        · exact (Finset.mem_filter.mp h).2
    have : P2.toSubgroup.Normal := by
      constructor
      intro n hn g
      rw [hU_compl] at hn ⊢
      intro hconj
      obtain ⟨P, _, hmem⟩ := Finset.mem_biUnion.mp hconj
      have hne1 : g * n * g⁻¹ ≠ 1 := (Finset.mem_erase.mp hmem).1
      have hgnP : g * n * g⁻¹ ∈ P.toSubgroup := (Finset.mem_filter.mp (Finset.mem_erase.mp hmem).2).2
      have hn_ne1 : n ≠ 1 := by
        intro h
        subst h
        exact hne1 (by simp)
      have hn_mem : n ∈ (g⁻¹ • P).toSubgroup := by
        change n ∈ (MulAut.conj g⁻¹) '' (P.toSubgroup : Set G)
        refine ⟨g * n * g⁻¹, hgnP, ?_⟩
        simp [mul_assoc]
      apply hn
      exact Finset.mem_biUnion.mpr ⟨g⁻¹ • P, Finset.mem_univ _,
        Finset.mem_erase.mpr ⟨hn_ne1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn_mem⟩⟩⟩
    have hcardQ : Fintype.card (G ⧸ P2.toSubgroup) = 7 := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup P2.toSubgroup
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        hcard, hcardP2] at h
      omega
    obtain ⟨ψ, hψ⟩ := exists_surj_zmod7_of_card_7 hcardQ
    exact ⟨7, Or.inr rfl, ψ.comp (QuotientGroup.mk' P2.toSubgroup),
      hψ.comp (QuotientGroup.mk'_surjective P2.toSubgroup)⟩

private lemma sum_zmod_eq_zero {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = 56) {p : ℕ} (hp : p = 2 ∨ p = 7)
    (φ : G →* Multiplicative (ZMod p)) (hsurj : Function.Surjective φ) :
    ∑ g : G, Multiplicative.toAdd (φ g) = 0 := by
  classical
  rcases hp with rfl | rfl
  · obtain ⟨g₀, hg₀⟩ := hsurj (Multiplicative.ofAdd (1 : ZMod 2))
    let A := Finset.univ.filter fun g : G => Multiplicative.toAdd (φ g) = 1
    let B := Finset.univ.filter fun g : G => Multiplicative.toAdd (φ g) = 0
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro g h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      rw [e1] at e2
      exact absurd e2 (by decide)
    have hAB_univ : A ∪ B = Finset.univ := by
      ext g
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
      exact (zmod2_cases (Multiplicative.toAdd (φ g))).symm
    have hcard_eq : A.card = B.card := by
      refine Finset.card_bij (fun g _ => g₀ * g) ?_ ?_ ?_
      · intro g hg
        have he := (Finset.mem_filter.mp hg).2
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, map_mul, toAdd_mul, hg₀,
          toAdd_ofAdd, he]
        decide
      · intro g₁ _ g₂ _ h
        exact mul_left_cancel h
      · intro g hg
        refine ⟨g₀⁻¹ * g, ?_, by simp⟩
        have he := (Finset.mem_filter.mp hg).2
        have hinv : Multiplicative.toAdd (φ g₀⁻¹) = (1 : ZMod 2) := by
          rw [map_inv, toAdd_inv, hg₀, toAdd_ofAdd]; decide
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, map_mul, toAdd_mul, hinv, he,
          add_zero]
    have hsum_card : A.card + B.card = 56 := by
      rw [← Finset.card_union_of_disjoint hAB_disj, hAB_univ, Finset.card_univ, hcard]
    have hA28 : A.card = 28 := by omega
    have hsum_eq : ∑ g : G, Multiplicative.toAdd (φ g) = (A.card : ZMod 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun g : G => Multiplicative.toAdd (φ g) = 1)]
      have h1 : ∑ g ∈ Finset.univ.filter (fun g : G => Multiplicative.toAdd (φ g) = 1),
          Multiplicative.toAdd (φ g) = (A.card : ZMod 2) := by
        calc
          ∑ g ∈ A, Multiplicative.toAdd (φ g) = ∑ _g ∈ A, (1 : ZMod 2) :=
            Finset.sum_congr rfl fun g hg => (Finset.mem_filter.mp hg).2
          _ = (A.card : ZMod 2) := by simp
      have h2 : ∑ g ∈ Finset.univ.filter (fun g : G => ¬ Multiplicative.toAdd (φ g) = 1),
          Multiplicative.toAdd (φ g) = 0 := by
        apply Finset.sum_eq_zero
        intro g hg
        have hne := (Finset.mem_filter.mp hg).2
        generalize hz : Multiplicative.toAdd (φ g) = z at hne ⊢
        fin_cases z
        · rfl
        · exact absurd rfl hne
      rw [h1, h2, add_zero]
    rw [hsum_eq, hA28]
    decide
  · set Ssum : ZMod 7 := ∑ g : G, Multiplicative.toAdd (φ g)
    have hneg : Ssum = -Ssum := by
      calc
        Ssum = ∑ g : G, Multiplicative.toAdd (φ g⁻¹) := by
          refine (Equiv.sum_comp (Equiv.inv G) (fun g : G => Multiplicative.toAdd (φ g))).symm
        _ = ∑ g : G, -(Multiplicative.toAdd (φ g)) := by
          refine Finset.sum_congr rfl fun g _ => by rw [map_inv, toAdd_inv]
        _ = -Ssum := Finset.sum_neg_distrib (f := fun g : G => Multiplicative.toAdd (φ g))
    have h2 : (2 : ZMod 7) * Ssum = 0 := by
      calc
        (2 : ZMod 7) * Ssum = Ssum + Ssum := two_mul Ssum
        _ = Ssum + -Ssum := by nth_rw 2 [hneg]
        _ = 0 := add_neg_cancel Ssum
    have h4 : (4 : ZMod 7) * ((2 : ZMod 7) * Ssum) = Ssum := by
      rw [← mul_assoc]
      have : (4 : ZMod 7) * 2 = 1 := by decide
      rw [this, one_mul]
    rw [← h4, h2, mul_zero]

theorem h1_proof :
    ∀ P : Fin 57 → Fin 57 → Equiv.Perm (Fin 56),
      (∀ i, P i i = 1) → (∀ i, P 0 i = 1) → (∀ i j, P j i = (P i j).symm) →
      (∀ i j, i ≠ j → ∀ x : Fin 56,
        Function.Bijective (fun k : Option {k : Fin 57 // k ≠ i ∧ k ≠ j} => match k with
          | none => P i j x
          | some k => P k.val j (P i k.val x))) →
      ∀ S : Subgroup (Equiv.Perm (Fin 56)),
        (∀ i j, P i j ∈ S) → (∀ g ∈ S, (∃ x : Fin 56, g x = x) → g = 1) → False := by
  classical
  intro P hdiag hzero hsymm hbij S hPS hfree
  let x₀ : Fin 56 := ⟨0, by omega⟩
  let eval : S → Fin 56 := fun g => g.1 x₀
  have heval_inj : Function.Injective eval := by
    intro g h hgh
    have hfix : (h⁻¹ * g).1 x₀ = x₀ := by
      change (h.1⁻¹ * g.1) x₀ = x₀
      change g.1 x₀ = h.1 x₀ at hgh
      rw [Equiv.Perm.mul_apply, hgh]
      exact h.1.symm_apply_apply x₀
    have h1 : (h⁻¹ * g).1 = 1 := hfree _ (h⁻¹ * g).2 ⟨x₀, hfix⟩
    have h1' : h⁻¹ * g = 1 := Subtype.ext h1
    exact (inv_mul_eq_one.mp h1').symm
  have h01 : (0 : Fin 57) ≠ 1 := by decide
  have heval_surj : Function.Surjective eval := by
    intro y
    obtain ⟨k, hk⟩ := (hbij 0 1 h01 x₀).2 y
    cases k with
    | none =>
      exact ⟨⟨P 0 1, hPS 0 1⟩, hk⟩
    | some k =>
      refine ⟨⟨P k.val 1 * P 0 k.val, S.mul_mem (hPS k.val 1) (hPS 0 k.val)⟩, ?_⟩
      simpa [eval, Equiv.Perm.mul_apply] using hk
  have heval_bij : Function.Bijective eval := ⟨heval_inj, heval_surj⟩
  have hcardS : Fintype.card S = 56 := by
    simpa using Fintype.card_of_bijective heval_bij
  obtain ⟨p, hp, φ, hφ⟩ := exists_surj_zmod_of_card_56 hcardS
  let ψ : S → ZMod p := fun g => Multiplicative.toAdd (φ g)
  have hψ_one : ψ 1 = 0 := by simp [ψ]
  have hψ_mul : ∀ a b : S, ψ (a * b) = ψ a + ψ b := fun a b => by simp [ψ]
  have hψ_inv : ∀ a : S, ψ a⁻¹ = -ψ a := fun a => by simp [ψ]
  have hsumS : ∑ g : S, ψ g = 0 := sum_zmod_eq_zero hcardS hp φ hφ
  let f : Fin 57 → Fin 57 → ZMod p := fun i j => ψ ⟨P i j, hPS i j⟩
  have hf_diag : ∀ i, f i i = 0 := fun i => by
    have : (⟨P i i, hPS i i⟩ : S) = 1 := Subtype.ext (hdiag i)
    simp [f, this, hψ_one]
  have hf_zero : ∀ i, f 0 i = 0 := fun i => by
    have : (⟨P 0 i, hPS 0 i⟩ : S) = 1 := Subtype.ext (hzero i)
    simp [f, this, hψ_one]
  have hf_symm : ∀ i j, f j i = -f i j := fun i j => by
    have : (⟨P j i, hPS j i⟩ : S) = (⟨P i j, hPS i j⟩ : S)⁻¹ := Subtype.ext (hsymm i j)
    simp [f, this, hψ_inv]
  let θ (i j : Fin 57) : Option {k : Fin 57 // k ≠ i ∧ k ≠ j} → S := fun o =>
    match o with
    | none => ⟨P i j, hPS i j⟩
    | some k => ⟨P k.val j * P i k.val, S.mul_mem (hPS k.val j) (hPS i k.val)⟩
  have hθ_bij : ∀ i j : Fin 57, i ≠ j → Function.Bijective (θ i j) := by
    intro i j hij
    have hcomp : eval ∘ θ i j =
        (fun k : Option {k : Fin 57 // k ≠ i ∧ k ≠ j} => match k with
          | none => P i j x₀
          | some k => P k.val j (P i k.val x₀)) := by
      funext o
      cases o with
      | none => rfl
      | some k => rfl
    have hcb : Function.Bijective (eval ∘ θ i j) := by
      rw [hcomp]; exact hbij i j hij x₀
    exact ⟨Function.Injective.of_comp hcb.1, fun g => by
      obtain ⟨o, ho⟩ := hcb.2 (eval g)
      exact ⟨o, heval_inj ho⟩⟩
  let s : Fin 57 → ZMod p := fun i => ∑ k : Fin 57, f i k
  have hf_eq : ∀ i j : Fin 57, i ≠ j → f i j = s i - s j := by
    intro i j hij
    have hsum_o : ∑ o : Option {k : Fin 57 // k ≠ i ∧ k ≠ j}, ψ (θ i j o) = 0 := by
      rw [← hsumS]
      exact Equiv.sum_comp (Equiv.ofBijective (θ i j) (hθ_bij i j hij)) ψ
    rw [Fintype.sum_option] at hsum_o
    have hnone : ψ (θ i j none) = f i j := rfl
    have hsome : ∑ k : {k : Fin 57 // k ≠ i ∧ k ≠ j}, ψ (θ i j (some k)) =
        ∑ k ∈ (Finset.univ.erase i).erase j, (f k j + f i k) := by
      have h1 : ∀ k : {k : Fin 57 // k ≠ i ∧ k ≠ j}, ψ (θ i j (some k)) = f k.1 j + f i k.1 := by
        intro k
        have heq : θ i j (some k) = ⟨P k.1 j, hPS k.1 j⟩ * ⟨P i k.1, hPS i k.1⟩ := rfl
        rw [heq, hψ_mul]
      simp_rw [h1]
      exact (Finset.sum_subtype ((Finset.univ.erase i).erase j)
        (fun k => by simp [Finset.mem_erase, and_comm])
        (fun k => f k j + f i k)).symm
    rw [hnone, hsome, Finset.sum_add_distrib] at hsum_o
    have hpart1 : ∑ k ∈ (Finset.univ.erase i).erase j, f i k = s i - f i j := by
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have h1 := Finset.add_sum_erase (Finset.univ.erase i) (fun k => f i k) hj_mem
      have h2 := Finset.add_sum_erase Finset.univ (fun k => f i k) (Finset.mem_univ i)
      rw [hf_diag i, zero_add] at h2
      change f i j + ∑ k ∈ (Finset.univ.erase i).erase j, f i k = ∑ k ∈ Finset.univ.erase i, f i k at h1
      rw [h2] at h1
      exact eq_sub_of_add_eq' h1
    have hpart2 : ∑ k ∈ (Finset.univ.erase i).erase j, f k j = -s j - f i j := by
      have hneg : ∑ k ∈ (Finset.univ.erase i).erase j, f k j =
          -(∑ k ∈ (Finset.univ.erase i).erase j, f j k) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => hf_symm j k
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      have hswap : (Finset.univ.erase i).erase j = (Finset.univ.erase j).erase i :=
        Finset.erase_right_comm
      have h1 := Finset.add_sum_erase (Finset.univ.erase j) (fun k => f j k) hi_mem
      have h2 := Finset.add_sum_erase Finset.univ (fun k => f j k) (Finset.mem_univ j)
      rw [hf_diag j, zero_add] at h2
      rw [h2] at h1
      have h3 : ∑ k ∈ (Finset.univ.erase i).erase j, f j k = s j - f j i := by
        rw [hswap]
        exact eq_sub_of_add_eq' h1
      rw [hneg, h3, hf_symm i j]
      ring
    rw [hpart1, hpart2] at hsum_o
    have hEq0 : s i - s j - f i j = 0 := by
      calc
        s i - s j - f i j = f i j + (-s j - f i j + (s i - f i j)) := by ring
        _ = 0 := hsum_o
    exact (sub_eq_zero.mp hEq0).symm
  have hs_const : ∀ j : Fin 57, s j = s 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj; rfl
    · have h0j := hf_eq 0 j (Ne.symm hj)
      rw [hf_zero j] at h0j
      exact (sub_eq_zero.mp h0j.symm).symm
  have hf_all_zero : ∀ i j : Fin 57, f i j = 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; exact hf_diag i
    · rw [hf_eq i j hij, hs_const i, hs_const j, sub_self]
  have hψ_all_zero : ∀ g : S, ψ g = 0 := by
    intro g
    obtain ⟨o, ho⟩ := (hθ_bij 0 1 h01).2 g
    rw [← ho]
    cases o with
    | none => exact hf_all_zero 0 1
    | some k =>
      have heq : θ 0 1 (some k) = ⟨P k.1 1, hPS k.1 1⟩ * ⟨P 0 k.1, hPS 0 k.1⟩ := rfl
      rw [heq, hψ_mul]
      change f k.1 1 + f 0 k.1 = 0
      rw [hf_all_zero, hf_all_zero, add_zero]
  obtain ⟨g₁, hg₁⟩ := hφ (Multiplicative.ofAdd (1 : ZMod p))
  have h10 : (1 : ZMod p) = 0 := by
    have h1 := hψ_all_zero g₁
    simp only [ψ, hg₁, toAdd_ofAdd] at h1
    exact h1
  rcases hp with rfl | rfl <;> exact absurd h10 (by decide)

end OMA.P_mo_396997_R1_H1

theorem OMA.solution : OMA.R_mo_396997_R1.H1 := OMA.P_mo_396997_R1_H1.h1_proof
