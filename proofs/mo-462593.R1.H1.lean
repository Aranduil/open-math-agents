import OMAReductions.R_mo_462593_R1
import Mathlib

-- Credit: @ordinarybob

-- Step mo-462593.R1.H1: Pure finite-group fusion theorem from A_4/D_6 coverage and fusion
-- Credit: @bigdegenenergy

/-!
Proves `OMA.R_mo_462593_R1.H1`: if a group `G` contains copies `A ≃* A_4` and `D ≃* D_6`
such that every finite subgroup of `G` conjugates into `A` or `D`, with a Klein 4-subgroup
of `A` conjugate to one of `D`, an order-3 subgroup of `A` conjugate to one of `D`, and the
two distinct `S_3` subgroups of `D` conjugate in `G`, then `G` has exact conjugacy classes
of finite subgroups matching `C_1, C_2, C_3, C_2 x C_2, C_6, S_3, A_4, D_6`.
-/

namespace OMA.P_mo_462593_R1_H1

open Subgroup

abbrev A4 := alternatingGroup (Fin 4)
abbrev D6 := DihedralGroup 6

private def a4_a : A4 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

private def a4_b : A4 :=
  ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

private def a4_c : A4 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

private def A4_C2 : Subgroup A4 where
  carrier := {x | x = 1 ∨ x = a4_a}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  inv_mem' := by
    intro x hx
    rcases hx with rfl | rfl <;> decide

private def A4_C3 : Subgroup A4 where
  carrier := {x | x = 1 ∨ x = a4_c ∨ x = a4_c * a4_c}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x y hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro x hx
    rcases hx with rfl | rfl | rfl <;> decide

private def A4_V4 : Subgroup A4 where
  carrier := {x | x = 1 ∨ x = a4_a ∨ x = a4_b ∨ x = a4_a * a4_b}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x y hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide

private def D6_C3 : Subgroup D6 where
  carrier := {x | x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.r 4}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x y hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro x hx
    rcases hx with rfl | rfl | rfl <;> decide

private def D6_V4 : Subgroup D6 where
  carrier := {x | x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 3 ∨
                  x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 3}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x y hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide

private def D6_C6 : Subgroup D6 where
  carrier := {x | ∃ i : ZMod 6, x = DihedralGroup.r i}
  one_mem' := ⟨0, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨i + j, rfl⟩
  inv_mem' := by
    rintro _ ⟨i, rfl⟩
    exact ⟨-i, rfl⟩

private def D6_S3_0 : Subgroup D6 where
  carrier := {x | x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.r 4 ∨
                  x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 2 ∨ x = DihedralGroup.sr 4}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x y hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def D6_S3_1 : Subgroup D6 where
  carrier := {x | x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.r 4 ∨
                  x = DihedralGroup.sr 1 ∨ x = DihedralGroup.sr 3 ∨ x = DihedralGroup.sr 5}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x y hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private instance : DecidablePred (· ∈ A4_C2) := fun x =>
  show Decidable (x = 1 ∨ x = a4_a) from inferInstance

private instance : DecidablePred (· ∈ A4_C3) := fun x =>
  show Decidable (x = 1 ∨ x = a4_c ∨ x = a4_c * a4_c) from inferInstance

private instance : DecidablePred (· ∈ A4_V4) := fun x =>
  show Decidable (x = 1 ∨ x = a4_a ∨ x = a4_b ∨ x = a4_a * a4_b) from inferInstance

private instance : DecidablePred (· ∈ D6_C3) := fun x =>
  show Decidable (x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.r 4) from
    inferInstance

private instance : DecidablePred (· ∈ D6_V4) := fun x =>
  show Decidable (x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 3 ∨
                  x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 3) from inferInstance

private instance : DecidablePred (· ∈ D6_C6) := fun x =>
  show Decidable (∃ i : ZMod 6, x = DihedralGroup.r i) from inferInstance

private instance : DecidablePred (· ∈ D6_S3_0) := fun x =>
  show Decidable (x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.r 4 ∨
                  x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 2 ∨ x = DihedralGroup.sr 4) from
    inferInstance

private instance : DecidablePred (· ∈ D6_S3_1) := fun x =>
  show Decidable (x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.r 4 ∨
                  x = DihedralGroup.sr 1 ∨ x = DihedralGroup.sr 3 ∨ x = DihedralGroup.sr 5) from
    inferInstance

private lemma card_A4 : Nat.card A4 = 12 := by
  rw [Nat.card_eq_fintype_card]; decide

private lemma card_D6 : Nat.card D6 = 12 := by
  rw [Nat.card_eq_fintype_card]; decide

private lemma card_A4_C2 : Nat.card A4_C2 = 2 := by
  rw [Nat.card_eq_fintype_card]; decide

private lemma card_A4_C3 : Nat.card A4_C3 = 3 := by
  rw [Nat.card_eq_fintype_card]; decide

private lemma card_A4_V4 : Nat.card A4_V4 = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

private lemma card_D6_C3 : Nat.card D6_C3 = 3 := by
  rw [Nat.card_eq_fintype_card]; decide

private lemma card_D6_V4 : Nat.card D6_V4 = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

private lemma card_D6_C6 : Nat.card D6_C6 = 6 := by
  rw [Nat.card_eq_fintype_card]; decide

private lemma card_D6_S3_0 : Nat.card D6_S3_0 = 6 := by
  rw [Nat.card_eq_fintype_card]; decide

private lemma card_D6_S3_1 : Nat.card D6_S3_1 = 6 := by
  rw [Nat.card_eq_fintype_card]; decide

private lemma card_bot_eq_one {G : Type*} [Group G] : Nat.card (⊥ : Subgroup G) = 1 :=
  Nat.card_unique

private def equiv_A4_C2 : A4_C2 ≃* Multiplicative (ZMod 2) :=
  { toFun := fun x => if x.1 = 1 then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1
    invFun := fun z => if Multiplicative.toAdd z = 0 then ⟨1, Or.inl rfl⟩ else ⟨a4_a, Or.inr rfl⟩
    left_inv := by
      rintro ⟨x, hx⟩
      rcases hx with rfl | rfl <;> decide
    right_inv := by
      intro z; revert z; decide
    map_mul' := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide }

private def equiv_A4_C3 : A4_C3 ≃* Multiplicative (ZMod 3) :=
  { toFun := fun x =>
      if x.1 = 1 then Multiplicative.ofAdd 0
      else if x.1 = a4_c then Multiplicative.ofAdd 1
      else Multiplicative.ofAdd 2
    invFun := fun z =>
      if Multiplicative.toAdd z = 0 then ⟨1, Or.inl rfl⟩
      else if Multiplicative.toAdd z = 1 then ⟨a4_c, Or.inr (Or.inl rfl)⟩
      else ⟨a4_c * a4_c, Or.inr (Or.inr rfl)⟩
    left_inv := by
      rintro ⟨x, hx⟩
      rcases hx with rfl | rfl | rfl <;> decide
    right_inv := by
      intro z; revert z; decide
    map_mul' := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide }

private def equiv_A4_V4 : A4_V4 ≃* Multiplicative (ZMod 2 × ZMod 2) :=
  { toFun := fun x =>
      if x.1 = 1 then Multiplicative.ofAdd (0, 0)
      else if x.1 = a4_a then Multiplicative.ofAdd (1, 0)
      else if x.1 = a4_b then Multiplicative.ofAdd (0, 1)
      else Multiplicative.ofAdd (1, 1)
    invFun := fun z =>
      match Multiplicative.toAdd z with
      | (0, 0) => ⟨1, Or.inl rfl⟩
      | (1, 0) => ⟨a4_a, Or.inr (Or.inl rfl)⟩
      | (0, 1) => ⟨a4_b, Or.inr (Or.inr (Or.inl rfl))⟩
      | (1, 1) => ⟨a4_a * a4_b, Or.inr (Or.inr (Or.inr rfl))⟩
    left_inv := by
      rintro ⟨x, hx⟩
      rcases hx with rfl | rfl | rfl | rfl <;> decide
    right_inv := by
      intro z; revert z; decide
    map_mul' := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide }

private def equiv_D6_C6 : D6_C6 ≃* Multiplicative (ZMod 6) :=
  { toFun := fun x =>
      match x.1 with
      | DihedralGroup.r i => Multiplicative.ofAdd i
      | DihedralGroup.sr _ => Multiplicative.ofAdd 0
    invFun := fun z => ⟨DihedralGroup.r (Multiplicative.toAdd z), ⟨Multiplicative.toAdd z, rfl⟩⟩
    left_inv := by
      rintro ⟨x, i, rfl⟩; rfl
    right_inv := by
      intro z; rfl
    map_mul' := by
      rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩; rfl }

private def equiv_D6_S3_0 : D6_S3_0 ≃* Equiv.Perm (Fin 3) :=
  { toFun := fun x =>
      if x.1 = DihedralGroup.r 0 then 1
      else if x.1 = DihedralGroup.r 2 then Equiv.swap 0 1 * Equiv.swap 1 2
      else if x.1 = DihedralGroup.r 4 then Equiv.swap 1 2 * Equiv.swap 0 1
      else if x.1 = DihedralGroup.sr 0 then Equiv.swap 1 2
      else if x.1 = DihedralGroup.sr 2 then Equiv.swap 0 2
      else Equiv.swap 0 1
    invFun := fun p =>
      if p = 1 then ⟨DihedralGroup.r 0, Or.inl rfl⟩
      else if p = Equiv.swap 0 1 * Equiv.swap 1 2 then ⟨DihedralGroup.r 2, Or.inr (Or.inl rfl)⟩
      else if p = Equiv.swap 1 2 * Equiv.swap 0 1 then ⟨DihedralGroup.r 4, Or.inr (Or.inr (Or.inl rfl))⟩
      else if p = Equiv.swap 1 2 then ⟨DihedralGroup.sr 0, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      else if p = Equiv.swap 0 2 then ⟨DihedralGroup.sr 2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
      else ⟨DihedralGroup.sr 4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
    left_inv := by
      rintro ⟨x, hx⟩
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    right_inv := by
      intro p; revert p; decide
    map_mul' := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide }

private def equiv_bot_C1 {G : Type*} [Group G] : (⊥ : Subgroup G) ≃* Multiplicative (ZMod 1) :=
  { toFun := fun _ => 1
    invFun := fun _ => 1
    left_inv := fun x => Subtype.ext (Subgroup.mem_bot.mp x.2).symm
    right_inv := fun _ => Subsingleton.elim _ _
    map_mul' := fun _ _ => (mul_one 1).symm }

private lemma eq_of_le_of_card_eq {G : Type*} [Group G] {H K : Subgroup G}
    [Finite K] (hle : H ≤ K) (hcard : Nat.card H = Nat.card K) : H = K :=
  Subgroup.eq_of_le_of_card_ge hle hcard.ge

private lemma pow_natCard_mem {G : Type*} [Group G] (L : Subgroup G) [Finite L]
    {x : G} (hx : x ∈ L) : x ^ Nat.card L = 1 := by
  let _ : Fintype L := Fintype.ofFinite L
  have hpow : (⟨x, hx⟩ : L) ^ Fintype.card L = 1 := pow_card_eq_one
  have hval : ((⟨x, hx⟩ : L) ^ Fintype.card L).1 = (1 : L).1 := congrArg Subtype.val hpow
  rw [Subgroup.coe_pow, Subgroup.coe_one, ← Nat.card_eq_fintype_card] at hval
  exact hval

private lemma exists_ne_one_of_ne_bot {G : Type*} [Group G] {L : Subgroup G} (hne : L ≠ ⊥) :
    ∃ x ∈ L, x ≠ 1 := by
  obtain ⟨⟨x, hxL⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  exact ⟨x, hxL, fun h => hx1 (Subtype.ext h)⟩

private lemma dvd_twelve_cases {n : ℕ} (hdvd : n ∣ 12) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 12 := by
  rcases hdvd with ⟨k, hk⟩
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  have hk12 : k ≤ 12 := by nlinarith
  have hk0 : 0 < k := by nlinarith
  interval_cases k <;> omega

-- Subgroup classification in A4
private lemma A4_order_two_conj : ∀ x : A4, x ≠ 1 → x ^ 2 = 1 →
    ∃ g : A4, g * a4_a * g⁻¹ = x := by decide

private lemma A4_order_three_conj : ∀ x : A4, x ≠ 1 → x ^ 3 = 1 →
    ∃ g : A4, g * a4_c * g⁻¹ = x ∨ g * (a4_c * a4_c) * g⁻¹ = x := by decide

private lemma A4_pow_four_mem_V4 : ∀ x : A4, x ^ 4 = 1 → x ∈ A4_V4 := by decide

private lemma A4_not_V4_conj_c : ∀ x : A4, x ∉ A4_V4 →
    ∃ g : A4, g * x * g⁻¹ = a4_c ∨ g * x⁻¹ * g⁻¹ = a4_c := by decide

private lemma A4_order_three_all_conj (x : A4) (hx : x ∉ A4_V4) (y : A4) (hy : y ∉ A4_V4) :
    ∃ g : A4, g * x * g⁻¹ = y ∨ g * x⁻¹ * g⁻¹ = y := by
  obtain ⟨g1, h1 | h1⟩ := A4_not_V4_conj_c x hx <;>
    obtain ⟨g2, h2 | h2⟩ := A4_not_V4_conj_c y hy
  · refine ⟨g2⁻¹ * g1, Or.inl ?_⟩
    have h3 : g2 * y * g2⁻¹ = g1 * x * g1⁻¹ := h2.trans h1.symm
    have h4 := congrArg (fun z => g2⁻¹ * z * g2) h3
    simpa [mul_assoc] using h4.symm
  · refine ⟨g2⁻¹ * g1, Or.inr ?_⟩
    have h3 : g2 * y⁻¹ * g2⁻¹ = g1 * x * g1⁻¹ := h2.trans h1.symm
    have h4 : (g2 * y⁻¹ * g2⁻¹)⁻¹ = (g1 * x * g1⁻¹)⁻¹ := congrArg Inv.inv h3
    simp only [mul_inv_rev, inv_inv, mul_assoc] at h4
    have h5 := congrArg (fun z => g2⁻¹ * z * g2) h4
    simpa [mul_assoc] using h5.symm
  · refine ⟨g2⁻¹ * g1, Or.inr ?_⟩
    have h3 : g2 * y * g2⁻¹ = g1 * x⁻¹ * g1⁻¹ := h2.trans h1.symm
    have h4 := congrArg (fun z => g2⁻¹ * z * g2) h3
    simpa [mul_assoc] using h4.symm
  · refine ⟨g2⁻¹ * g1, Or.inl ?_⟩
    have h3 : g2 * y⁻¹ * g2⁻¹ = g1 * x⁻¹ * g1⁻¹ := h2.trans h1.symm
    have h4 : (g2 * y⁻¹ * g2⁻¹)⁻¹ = (g1 * x⁻¹ * g1⁻¹)⁻¹ := congrArg Inv.inv h3
    simp only [mul_inv_rev, inv_inv, mul_assoc] at h4
    have h5 := congrArg (fun z => g2⁻¹ * z * g2) h4
    simpa [mul_assoc] using h5.symm

private lemma A4_not_V4_card : (Finset.univ.filter fun y : A4 => y ∉ A4_V4).card = 8 := by decide

private lemma A4_card_four_eq_V4 (L : Subgroup A4) (hcard : Nat.card L = 4) : L = A4_V4 := by
  have hle : L ≤ A4_V4 := by
    intro x hx
    apply A4_pow_four_mem_V4
    simpa [hcard] using pow_natCard_mem L hx
  exact eq_of_le_of_card_eq hle (hcard.trans card_A4_V4.symm)

private lemma A4_card_three_conj (L : Subgroup A4) (hcard : Nat.card L = 3) :
    ∃ g : A4, L = A4_C3.map (MulAut.conj g).toMonoidHom := by
  have hne : L ≠ ⊥ := by
    intro h; rw [h, card_bot_eq_one] at hcard; omega
  obtain ⟨x, hxL, hx1⟩ := exists_ne_one_of_ne_bot hne
  have hx3 : x ^ 3 = 1 := by simpa [hcard] using pow_natCard_mem L hxL
  obtain ⟨g, hg | hg⟩ := A4_order_three_conj x hx1 hx3
  · refine ⟨g, (eq_of_le_of_card_eq ?_ ?_).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      rcases hy with rfl | rfl | rfl
      · simp [one_mem]
      · simpa [MulAut.conj_apply, hg] using hxL
      · have hsq : g * (a4_c * a4_c) * g⁻¹ = x * x := by rw [← hg]; group
        simpa [MulAut.conj_apply, hsq] using mul_mem hxL hxL
    · rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ (MulAut.conj g).injective).symm.toEquiv,
          card_A4_C3, hcard]
  · refine ⟨g, (eq_of_le_of_card_eq ?_ ?_).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      rcases hy with rfl | rfl | rfl
      · simp [one_mem]
      · have hc : a4_c = (a4_c * a4_c) * (a4_c * a4_c) := by decide
        have hsq : g * a4_c * g⁻¹ = x * x := by rw [hc, ← hg]; group
        simpa [MulAut.conj_apply, hsq] using mul_mem hxL hxL
      · simpa [MulAut.conj_apply, hg] using hxL
    · rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ (MulAut.conj g).injective).symm.toEquiv,
          card_A4_C3, hcard]

private lemma A4_card_two_conj (L : Subgroup A4) (hcard : Nat.card L = 2) :
    ∃ g : A4, L = A4_C2.map (MulAut.conj g).toMonoidHom := by
  have hne : L ≠ ⊥ := by
    intro h; rw [h, card_bot_eq_one] at hcard; omega
  obtain ⟨x, hxL, hx1⟩ := exists_ne_one_of_ne_bot hne
  have hx2 : x ^ 2 = 1 := by simpa [hcard] using pow_natCard_mem L hxL
  obtain ⟨g, hg⟩ := A4_order_two_conj x hx1 hx2
  refine ⟨g, (eq_of_le_of_card_eq ?_ ?_).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    rcases hy with rfl | rfl
    · simp [one_mem]
    · simpa [MulAut.conj_apply, hg] using hxL
  · rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ (MulAut.conj g).injective).symm.toEquiv,
        card_A4_C2, hcard]

private lemma A4_no_card_six (L : Subgroup A4) (hcard : Nat.card L = 6) : False := by
  have hidx : L.index = 2 := by
    have hmul := Subgroup.card_mul_index L
    rw [hcard, card_A4] at hmul
    omega
  have hnorm : L.Normal := Subgroup.normal_of_index_eq_two hidx
  have hex : ∃ x ∈ L, x ∉ A4_V4 := by
    by_contra h
    push Not at h
    have hc : Nat.card L ≤ Nat.card A4_V4 := Subgroup.card_le_of_le (fun x hx => h x hx)
    rw [hcard, card_A4_V4] at hc
    omega
  obtain ⟨x, hxL, hxV⟩ := hex
  have hall : ∀ y : A4, y ∉ A4_V4 → y ∈ L := by
    intro y hyV
    obtain ⟨g, hg | hg⟩ := A4_order_three_all_conj x hxV y hyV
    · rw [← hg]; exact hnorm.conj_mem x hxL g
    · rw [← hg]; exact hnorm.conj_mem x⁻¹ (inv_mem hxL) g
  have h8 : 8 ≤ Nat.card L := by
    classical
    letI : Fintype L := Fintype.ofFinite L
    rw [Nat.card_eq_fintype_card]
    have hsub : (Finset.univ.filter fun y : A4 => y ∉ A4_V4) ⊆
                (Finset.univ.filter fun y : A4 => y ∈ L) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hall y hy
    have hle := Finset.card_le_card hsub
    rw [A4_not_V4_card] at hle
    simpa [Fintype.card_subtype] using hle
  omega

private lemma A4_subgroups_classify (L : Subgroup A4) :
    L = ⊥ ∨
    (∃ g : A4, L = A4_C2.map (MulAut.conj g).toMonoidHom) ∨
    (∃ g : A4, L = A4_C3.map (MulAut.conj g).toMonoidHom) ∨
    L = A4_V4 ∨
    L = ⊤ := by
  have hdvd : Nat.card L ∣ 12 := by
    have h := Subgroup.card_subgroup_dvd_card L
    rwa [card_A4] at h
  rcases dvd_twelve_cases hdvd with h1 | h2 | h3 | h4 | h6 | h12
  · left
    exact (eq_of_le_of_card_eq bot_le (by rw [card_bot_eq_one, h1])).symm
  · right; left; exact A4_card_two_conj L h2
  · right; right; left; exact A4_card_three_conj L h3
  · right; right; right; left; exact A4_card_four_eq_V4 L h4
  · exact absurd h6 (A4_no_card_six L)
  · right; right; right; right
    exact eq_of_le_of_card_eq le_top (by rw [h12, Subgroup.card_top, card_A4])

-- Subgroup classification in D6
private lemma D6_order_two_conj : ∀ x : D6, x ≠ 1 → x ^ 2 = 1 →
    ∃ g : D6, g * x * g⁻¹ ∈ D6_V4 := by decide

private lemma D6_order_three_mem : ∀ x : D6, x ≠ 1 → x ^ 3 = 1 →
    x = DihedralGroup.r 2 ∨ x = DihedralGroup.r 4 := by decide

private lemma D6_pow_four_iff : ∀ x : D6, x ^ 4 = 1 →
    x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 3 ∨ ∃ i : ZMod 6, x = DihedralGroup.sr i := by
  decide

private lemma D6_sr_conj_V4 : ∀ i : ZMod 6,
    ∃ g : D6, g * DihedralGroup.sr i * g⁻¹ = DihedralGroup.sr 0 ∨
              g * DihedralGroup.sr i * g⁻¹ = DihedralGroup.sr 3 := by decide

private lemma D6_sr_mul_r3 : ∀ i : ZMod 6,
    DihedralGroup.sr i * DihedralGroup.r 3 = DihedralGroup.sr (i + 3) := by decide

private lemma D6_not_C3_cases : ∀ x : D6, x ∉ D6_C3 →
    x = DihedralGroup.r 1 ∨ x = DihedralGroup.r 3 ∨ x = DihedralGroup.r 5 ∨
    x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 2 ∨ x = DihedralGroup.sr 4 ∨
    x = DihedralGroup.sr 1 ∨ x = DihedralGroup.sr 3 ∨ x = DihedralGroup.sr 5 := by decide

private lemma D6_card_three_eq_C3 (L : Subgroup D6) (hcard : Nat.card L = 3) : L = D6_C3 := by
  have hne : L ≠ ⊥ := by
    intro h; rw [h, card_bot_eq_one] at hcard; omega
  obtain ⟨x, hxL, hx1⟩ := exists_ne_one_of_ne_bot hne
  have hx3 : x ^ 3 = 1 := by simpa [hcard] using pow_natCard_mem L hxL
  have hle : D6_C3 ≤ L := by
    rcases D6_order_three_mem x hx1 hx3 with rfl | rfl
    · intro y hy
      rcases hy with rfl | rfl | rfl
      · exact one_mem L
      · exact hxL
      · exact mul_mem hxL hxL
    · intro y hy
      rcases hy with rfl | rfl | rfl
      · exact one_mem L
      · have hsq : DihedralGroup.r (4 : ZMod 6) * DihedralGroup.r 4 = DihedralGroup.r 2 := by decide
        rw [← hsq]; exact mul_mem hxL hxL
      · exact hxL
  exact (eq_of_le_of_card_eq hle (by rw [card_D6_C3, hcard])).symm

private lemma D6_card_four_conj (L : Subgroup D6) (hcard : Nat.card L = 4) :
    ∃ g : D6, L = D6_V4.map (MulAut.conj g).toMonoidHom := by
  have hall4 : ∀ x ∈ L, x ^ 4 = 1 := fun x hx => by
    simpa [hcard] using pow_natCard_mem L hx
  have hex_sr : ∃ i : ZMod 6, DihedralGroup.sr i ∈ L := by
    by_contra h
    push Not at h
    have hsub : L ≤ Subgroup.zpowers (DihedralGroup.r (3 : ZMod 6)) := by
      intro x hx
      rcases D6_pow_four_iff x (hall4 x hx) with rfl | rfl | ⟨i, rfl⟩
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
      · exact absurd hx (h i)
    have hc : Nat.card L ≤ Nat.card (Subgroup.zpowers (DihedralGroup.r (3 : ZMod 6))) :=
      Subgroup.card_le_of_le hsub
    have hc2 : Nat.card (Subgroup.zpowers (DihedralGroup.r (3 : ZMod 6))) = 2 := by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by decide) (by decide)
    omega
  obtain ⟨i, hiL⟩ := hex_sr
  have hex_other : ∃ y ∈ L, y ≠ DihedralGroup.r 0 ∧ y ≠ DihedralGroup.sr i := by
    by_contra h
    push Not at h
    have hle : Nat.card L ≤ 2 := by
      classical
      letI : Fintype L := Fintype.ofFinite L
      rw [Nat.card_eq_fintype_card]
      have hsub : (Finset.univ.filter fun y : D6 => y ∈ L) ⊆ {DihedralGroup.r 0, DihedralGroup.sr i} := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        by_cases h0 : y = DihedralGroup.r 0
        · simp [h0]
        · simp [h y hy h0]
      have h1 := Finset.card_le_card hsub
      have h2 : ({DihedralGroup.r 0, DihedralGroup.sr i} : Finset D6).card ≤ 2 := Finset.card_le_two
      simpa [Fintype.card_subtype] using h1.trans h2
    omega
  obtain ⟨y, hyL, hy0, hyi⟩ := hex_other
  have hr3 : DihedralGroup.r (3 : ZMod 6) ∈ L := by
    rcases D6_pow_four_iff y (hall4 y hyL) with rfl | rfl | ⟨j, rfl⟩
    · exact absurd rfl hy0
    · exact hyL
    · have hmul : DihedralGroup.sr i * DihedralGroup.sr j ∈ L := mul_mem hiL hyL
      have h4 := hall4 _ hmul
      have hji : j ≠ i := fun heq => hyi (by rw [heq])
      have hdiff : ∀ a b : ZMod 6, b ≠ a →
          (DihedralGroup.sr a * DihedralGroup.sr b) ^ 4 = 1 →
          DihedralGroup.sr a * DihedralGroup.sr b = DihedralGroup.r 3 := by decide
      rw [← hdiff i j hji h4]
      exact hmul
  have hsr3 : DihedralGroup.sr (i + 3) ∈ L := by
    rw [← D6_sr_mul_r3 i]; exact mul_mem hiL hr3
  obtain ⟨g, hg⟩ := D6_sr_conj_V4 i
  refine ⟨g⁻¹, (eq_of_le_of_card_eq ?_ ?_).symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hconj_r3 : ∀ a : D6, a⁻¹ * DihedralGroup.r 3 * a = DihedralGroup.r 3 := by decide
    have hconj_sr0 : ∀ a : D6, ∀ k : ZMod 6,
        (a * DihedralGroup.sr k * a⁻¹ = DihedralGroup.sr 0 ∨
         a * DihedralGroup.sr k * a⁻¹ = DihedralGroup.sr 3) →
        (a⁻¹ * DihedralGroup.sr 0 * a = DihedralGroup.sr k ∨
         a⁻¹ * DihedralGroup.sr 0 * a = DihedralGroup.sr (k + 3)) ∧
        (a⁻¹ * DihedralGroup.sr 3 * a = DihedralGroup.sr k ∨
         a⁻¹ * DihedralGroup.sr 3 * a = DihedralGroup.sr (k + 3)) := by decide
    rcases hz with rfl | rfl | rfl | rfl
    · simp [one_mem]
    · simpa [MulAut.conj_apply, hconj_r3 g] using hr3
    · rcases (hconj_sr0 g i hg).1 with h1 | h1
      · simpa [MulAut.conj_apply, h1] using hiL
      · simpa [MulAut.conj_apply, h1] using hsr3
    · rcases (hconj_sr0 g i hg).2 with h1 | h1
      · simpa [MulAut.conj_apply, h1] using hiL
      · simpa [MulAut.conj_apply, h1] using hsr3
  · rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ (MulAut.conj g⁻¹).injective).symm.toEquiv,
        card_D6_V4, hcard]

private lemma D6_card_six_classify (L : Subgroup D6) (hcard : Nat.card L = 6) :
    L = D6_C6 ∨ L = D6_S3_0 ∨ L = D6_S3_1 := by
  have hidx : L.index = 2 := by
    have hmul := Subgroup.card_mul_index L
    rw [hcard, card_D6] at hmul
    omega
  haveI : L.Normal := Subgroup.normal_of_index_eq_two hidx
  have hsq : ∀ x : D6, x ^ 2 ∈ L := by
    intro x
    have hq : Nat.card (D6 ⧸ L) = 2 := by
      rw [← Subgroup.index_eq_card]; exact hidx
    letI : Fintype (D6 ⧸ L) := Fintype.ofFinite (D6 ⧸ L)
    have hqf : Fintype.card (D6 ⧸ L) = 2 := by
      simpa [Nat.card_eq_fintype_card] using hq
    have hp : (QuotientGroup.mk x : D6 ⧸ L) ^ 2 = 1 := by
      rw [← hqf]; exact pow_card_eq_one
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hp
    exact hp
  have hC3 : D6_C3 ≤ L := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact one_mem L
    · have : DihedralGroup.r (2 : ZMod 6) = (DihedralGroup.r 1) ^ 2 := by decide
      rw [this]; exact hsq _
    · have : DihedralGroup.r (4 : ZMod 6) = (DihedralGroup.r 2) ^ 2 := by decide
      rw [this]; exact hsq _
  have hex : ∃ x ∈ L, x ∉ D6_C3 := by
    by_contra h
    push Not at h
    have hc : Nat.card L ≤ Nat.card D6_C3 := Subgroup.card_le_of_le (fun x hx => h x hx)
    rw [hcard, card_D6_C3] at hc
    omega
  obtain ⟨x, hxL, hxC3⟩ := hex
  have hr2 : DihedralGroup.r (2 : ZMod 6) ∈ L := hC3 (Or.inr (Or.inl rfl))
  have hr4 : DihedralGroup.r (4 : ZMod 6) ∈ L := hC3 (Or.inr (Or.inr rfl))
  have hC6_of : DihedralGroup.r (1 : ZMod 6) ∈ L → DihedralGroup.r (3 : ZMod 6) ∈ L →
      DihedralGroup.r (5 : ZMod 6) ∈ L → L = D6_C6 := by
    intro hr1 hr3 hr5
    refine (eq_of_le_of_card_eq ?_ (by rw [card_D6_C6, hcard])).symm
    rintro _ ⟨i, rfl⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem L
    · exact hr1
    · exact hr2
    · exact hr3
    · exact hr4
    · exact hr5
  have hS30_of : DihedralGroup.sr (0 : ZMod 6) ∈ L → DihedralGroup.sr (2 : ZMod 6) ∈ L →
      DihedralGroup.sr (4 : ZMod 6) ∈ L → L = D6_S3_0 := by
    intro hs0 hs2 hs4
    refine (eq_of_le_of_card_eq ?_ (by rw [card_D6_S3_0, hcard])).symm
    intro y hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem L
    · exact hr2
    · exact hr4
    · exact hs0
    · exact hs2
    · exact hs4
  have hS31_of : DihedralGroup.sr (1 : ZMod 6) ∈ L → DihedralGroup.sr (3 : ZMod 6) ∈ L →
      DihedralGroup.sr (5 : ZMod 6) ∈ L → L = D6_S3_1 := by
    intro hs1 hs3 hs5
    refine (eq_of_le_of_card_eq ?_ (by rw [card_D6_S3_1, hcard])).symm
    intro y hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem L
    · exact hr2
    · exact hr4
    · exact hs1
    · exact hs3
    · exact hs5
  rcases D6_not_C3_cases x hxC3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (hC6_of hxL (mul_mem hxL hr2) (mul_mem hxL hr4))
  · exact Or.inl (hC6_of (by simpa [show DihedralGroup.r (3 : ZMod 6) * DihedralGroup.r 4 = DihedralGroup.r 1 by decide] using mul_mem hxL hr4) hxL (by simpa [show DihedralGroup.r (3 : ZMod 6) * DihedralGroup.r 2 = DihedralGroup.r 5 by decide] using mul_mem hxL hr2))
  · exact Or.inl (hC6_of (by simpa [show DihedralGroup.r (5 : ZMod 6) * DihedralGroup.r 2 = DihedralGroup.r 1 by decide] using mul_mem hxL hr2) (by simpa [show DihedralGroup.r (5 : ZMod 6) * DihedralGroup.r 4 = DihedralGroup.r 3 by decide] using mul_mem hxL hr4) hxL)
  · exact Or.inr (Or.inl (hS30_of hxL (mul_mem hxL hr2) (mul_mem hxL hr4)))
  · exact Or.inr (Or.inl (hS30_of (by simpa [show DihedralGroup.sr (2 : ZMod 6) * DihedralGroup.r 4 = DihedralGroup.sr 0 by decide] using mul_mem hxL hr4) hxL (by simpa [show DihedralGroup.sr (2 : ZMod 6) * DihedralGroup.r 2 = DihedralGroup.sr 4 by decide] using mul_mem hxL hr2)))
  · exact Or.inr (Or.inl (hS30_of (by simpa [show DihedralGroup.sr (4 : ZMod 6) * DihedralGroup.r 2 = DihedralGroup.sr 0 by decide] using mul_mem hxL hr2) (by simpa [show DihedralGroup.sr (4 : ZMod 6) * DihedralGroup.r 4 = DihedralGroup.sr 2 by decide] using mul_mem hxL hr4) hxL))
  · exact Or.inr (Or.inr (hS31_of hxL (mul_mem hxL hr2) (mul_mem hxL hr4)))
  · exact Or.inr (Or.inr (hS31_of (by simpa [show DihedralGroup.sr (3 : ZMod 6) * DihedralGroup.r 4 = DihedralGroup.sr 1 by decide] using mul_mem hxL hr4) hxL (by simpa [show DihedralGroup.sr (3 : ZMod 6) * DihedralGroup.r 2 = DihedralGroup.sr 5 by decide] using mul_mem hxL hr2)))
  · exact Or.inr (Or.inr (hS31_of (by simpa [show DihedralGroup.sr (5 : ZMod 6) * DihedralGroup.r 2 = DihedralGroup.sr 1 by decide] using mul_mem hxL hr2) (by simpa [show DihedralGroup.sr (5 : ZMod 6) * DihedralGroup.r 4 = DihedralGroup.sr 3 by decide] using mul_mem hxL hr4) hxL))

private lemma D6_card_two_conj_le_V4 (L : Subgroup D6) (hcard : Nat.card L = 2) :
    ∃ g : D6, L.map (MulAut.conj g).toMonoidHom ≤ D6_V4 := by
  have hne : L ≠ ⊥ := by
    intro h; rw [h, card_bot_eq_one] at hcard; omega
  obtain ⟨x, hxL, hx1⟩ := exists_ne_one_of_ne_bot hne
  have hx2 : x ^ 2 = 1 := by simpa [hcard] using pow_natCard_mem L hxL
  obtain ⟨g, hg⟩ := D6_order_two_conj x hx1 hx2
  have hord : orderOf x = 2 := orderOf_eq_prime hx2 hx1
  have hL_eq : L = Subgroup.zpowers x := by
    refine (eq_of_le_of_card_eq (Subgroup.zpowers_le.mpr hxL) ?_).symm
    rw [Nat.card_zpowers, hord, hcard]
  refine ⟨g, ?_⟩
  rw [hL_eq]
  rintro _ ⟨y, hy, rfl⟩
  change y ∈ Subgroup.zpowers x at hy
  rw [Subgroup.mem_zpowers_iff] at hy
  rcases hy with ⟨k, rfl⟩
  have hmap : (MulAut.conj g) (x ^ k) = (g * x * g⁻¹) ^ k := by
    rw [map_zpow]; rfl
  change (MulAut.conj g) (x ^ k) ∈ D6_V4
  rw [hmap]
  exact zpow_mem hg k

private lemma D6_subgroups_classify (L : Subgroup D6) :
    L = ⊥ ∨
    (∃ g : D6, L.map (MulAut.conj g).toMonoidHom ≤ D6_V4 ∧ Nat.card L = 2) ∨
    L = D6_C3 ∨
    (∃ g : D6, L = D6_V4.map (MulAut.conj g).toMonoidHom) ∨
    L = D6_C6 ∨
    L = D6_S3_0 ∨
    L = D6_S3_1 ∨
    L = ⊤ := by
  have hdvd : Nat.card L ∣ 12 := by
    have h := Subgroup.card_subgroup_dvd_card L
    rwa [card_D6] at h
  rcases dvd_twelve_cases hdvd with h1 | h2 | h3 | h4 | h6 | h12
  · left
    exact (eq_of_le_of_card_eq bot_le (by rw [card_bot_eq_one, h1])).symm
  · right; left
    obtain ⟨g, hg⟩ := D6_card_two_conj_le_V4 L h2
    exact ⟨g, hg, h2⟩
  · right; right; left; exact D6_card_three_eq_C3 L h3
  · right; right; right; left; exact D6_card_four_conj L h4
  · rcases D6_card_six_classify L h6 with hC6 | hS0 | hS1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hC6))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hS0)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hS1))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (eq_of_le_of_card_eq le_top (by rw [h12, Subgroup.card_top, card_D6]))))))))

-- Transfer, conjugation, fusion, and pairwise non-isomorphism in G
private lemma map_conj_map_conj {G : Type*} [Group G] (K : Subgroup G) (g1 g2 : G) :
    (K.map (MulAut.conj g1).toMonoidHom).map (MulAut.conj g2).toMonoidHom =
    K.map (MulAut.conj (g2 * g1)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply, mul_assoc]

private lemma map_conj_inv_eq {G : Type*} [Group G] {K L : Subgroup G} {g : G}
    (h : L = K.map (MulAut.conj g).toMonoidHom) :
    K = L.map (MulAut.conj g⁻¹).toMonoidHom := by
  rw [h, map_conj_map_conj, inv_mul_cancel]
  ext x
  simp [MulAut.conj_apply]

private lemma map_conj_le_iff {G : Type*} [Group G] {K M : Subgroup G} {g : G} :
    K ≤ M.map (MulAut.conj g).toMonoidHom ↔ K.map (MulAut.conj g⁻¹).toMonoidHom ≤ M := by
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨y, hyM, hyx⟩ := h hx
    have : g⁻¹ * x * g = y := by
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hyx
      rw [← hyx]; group
    simpa [MulAut.conj_apply, this] using hyM
  · intro h x hx
    have hx' : g⁻¹ * x * g ∈ M := h ⟨x, hx, by simp [MulAut.conj_apply]⟩
    refine ⟨g⁻¹ * x * g, hx', ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group

private def liftSub {G Q : Type*} [Group G] [Group Q]
    (M : Subgroup G) (e : M ≃* Q) (L : Subgroup Q) : Subgroup G :=
  (L.map e.symm.toMonoidHom).map M.subtype

private lemma liftSub_le {G Q : Type*} [Group G] [Group Q]
    (M : Subgroup G) (e : M ≃* Q) (L : Subgroup Q) : liftSub M e L ≤ M := by
  rintro _ ⟨x, _, rfl⟩; exact x.2

private noncomputable def liftSub_equiv {G Q : Type*} [Group G] [Group Q]
    (M : Subgroup G) (e : M ≃* Q) (L : Subgroup Q) : liftSub M e L ≃* L :=
  ((Subgroup.equivMapOfInjective _ M.subtype Subtype.val_injective).symm.trans
    (Subgroup.equivMapOfInjective L e.symm.toMonoidHom e.symm.injective).symm)

private lemma liftSub_card {G Q : Type*} [Group G] [Group Q]
    (M : Subgroup G) (e : M ≃* Q) (L : Subgroup Q) :
    Nat.card (liftSub M e L) = Nat.card L :=
  Nat.card_congr (liftSub_equiv M e L).toEquiv

private lemma liftSub_bot {G Q : Type*} [Group G] [Group Q]
    (M : Subgroup G) (e : M ≃* Q) : liftSub M e ⊥ = ⊥ := by
  simp [liftSub]

private lemma liftSub_top {G Q : Type*} [Group G] [Group Q]
    (M : Subgroup G) (e : M ≃* Q) : liftSub M e ⊤ = M := by
  ext x
  simp only [liftSub, Subgroup.mem_map, Subgroup.mem_top, true_and,
    MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype]
  constructor
  · rintro ⟨⟨y, hy⟩, _, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, hx⟩, ⟨e ⟨x, hx⟩, by simp⟩, rfl⟩

private lemma liftSub_conj {G Q : Type*} [Group G] [Group Q]
    (M : Subgroup G) (e : M ≃* Q) (L : Subgroup Q) (q : Q) :
    liftSub M e (L.map (MulAut.conj q).toMonoidHom) =
    (liftSub M e L).map (MulAut.conj (e.symm q : G)).toMonoidHom := by
  ext x
  simp only [liftSub, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype,
    MulAut.conj_apply]
  constructor
  · rintro ⟨y, ⟨z, ⟨w, hwL, rfl⟩, rfl⟩, rfl⟩
    refine ⟨(e.symm w : G), ⟨e.symm w, ⟨w, hwL, rfl⟩, rfl⟩, ?_⟩
    simp [map_mul, map_inv]
  · rintro ⟨_, ⟨y, ⟨w, hwL, rfl⟩, rfl⟩, rfl⟩
    refine ⟨e.symm (q * w * q⁻¹), ⟨q * w * q⁻¹, ⟨w, hwL, rfl⟩, rfl⟩, ?_⟩
    simp [map_mul, map_inv]

private lemma liftSub_mono {G Q : Type*} [Group G] [Group Q]
    (M : Subgroup G) (e : M ≃* Q) {L1 L2 : Subgroup Q} (h : L1 ≤ L2) :
    liftSub M e L1 ≤ liftSub M e L2 :=
  Subgroup.map_mono (Subgroup.map_mono h)

private lemma eq_liftSub_of_le {G Q : Type*} [Group G] [Group Q]
    (M : Subgroup G) (e : M ≃* Q) {K : Subgroup G} (hK : K ≤ M) :
    K = liftSub M e ((K.subgroupOf M).map e.toMonoidHom) := by
  ext x
  simp only [liftSub, Subgroup.mem_map, Subgroup.mem_subgroupOf,
    MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype]
  constructor
  · intro hx
    refine ⟨⟨x, hK hx⟩, ⟨e ⟨x, hK hx⟩, ⟨⟨x, hK hx⟩, hx, rfl⟩, by simp⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨y, hyK, rfl⟩, rfl⟩, rfl⟩
    simpa using hyK

private lemma D6_C6_comm (x y : D6_C6) : x * y = y * x := by
  rcases x with ⟨_, i, rfl⟩
  rcases y with ⟨_, j, rfl⟩
  ext
  change DihedralGroup.r (i + j) = DihedralGroup.r (j + i)
  rw [add_comm]

private lemma S3_not_comm : ¬ ∀ x y : Equiv.Perm (Fin 3), x * y = y * x := by decide

private lemma A4_all_pow2_or_pow3 : ∀ x : A4, x ^ 2 = 1 ∨ x ^ 3 = 1 := by decide

private lemma D6_exists_order6 : ∃ x : D6, x ^ 2 ≠ 1 ∧ x ^ 3 ≠ 1 := by decide

private lemma not_equiv_C6_S3 : IsEmpty (Multiplicative (ZMod 6) ≃* Equiv.Perm (Fin 3)) :=
  ⟨fun e => S3_not_comm fun x y => by
    have h : e.symm x * e.symm y = e.symm y * e.symm x := mul_comm _ _
    have h2 := congrArg e h
    simpa [map_mul] using h2⟩

private lemma not_equiv_A4_D6 : IsEmpty (A4 ≃* D6) :=
  ⟨fun e => by
    obtain ⟨x, hx2, hx3⟩ := D6_exists_order6
    rcases A4_all_pow2_or_pow3 (e.symm x) with h2 | h3
    · have := congrArg e h2
      simp [map_pow] at this
      exact hx2 this
    · have := congrArg e h3
      simp [map_pow] at this
      exact hx3 this⟩

theorem H1_proof : OMA.R_mo_462593_R1.H1 := by
  intro G _ ⟨A, D, ⟨eA⟩, ⟨eD⟩, hcov,
    ⟨VA, VD, hVAA, hVDD, hVA4, hVD4, gV, hVconj⟩,
    ⟨CA, CD, hCAA, hCDD, hCA3, hCD3, gC, hCconj⟩,
    ⟨S1, S2, hS1D, hS2D, hS12ne, ⟨eS1⟩, ⟨eS2⟩, gS, hSconj⟩⟩
  let H : Fin 8 → Subgroup G
    | ⟨0, _⟩ => ⊥
    | ⟨1, _⟩ => liftSub A eA A4_C2
    | ⟨2, _⟩ => liftSub A eA A4_C3
    | ⟨3, _⟩ => liftSub A eA A4_V4
    | ⟨4, _⟩ => liftSub D eD D6_C6
    | ⟨5, _⟩ => liftSub D eD D6_S3_0
    | ⟨6, _⟩ => A
    | ⟨7, _⟩ => D
  have hH0 : Nonempty (H 0 ≃* Multiplicative (ZMod 1)) := ⟨equiv_bot_C1⟩
  have hH1 : Nonempty (H 1 ≃* Multiplicative (ZMod 2)) := ⟨(liftSub_equiv A eA A4_C2).trans equiv_A4_C2⟩
  have hH2 : Nonempty (H 2 ≃* Multiplicative (ZMod 3)) := ⟨(liftSub_equiv A eA A4_C3).trans equiv_A4_C3⟩
  have hH3 : Nonempty (H 3 ≃* Multiplicative (ZMod 2 × ZMod 2)) := ⟨(liftSub_equiv A eA A4_V4).trans equiv_A4_V4⟩
  have hH4 : Nonempty (H 4 ≃* Multiplicative (ZMod 6)) := ⟨(liftSub_equiv D eD D6_C6).trans equiv_D6_C6⟩
  have hH5 : Nonempty (H 5 ≃* Equiv.Perm (Fin 3)) := ⟨(liftSub_equiv D eD D6_S3_0).trans equiv_D6_S3_0⟩
  have hH6 : Nonempty (H 6 ≃* alternatingGroup (Fin 4)) := ⟨eA⟩
  have hH7 : Nonempty (H 7 ≃* DihedralGroup 6) := ⟨eD⟩
  have hV4_fused : ∃ gv : G, liftSub D eD D6_V4 = (H 3).map (MulAut.conj gv).toMonoidHom := by
    have hVA_eq : VA = H 3 := by
      rw [eq_liftSub_of_le A eA hVAA]
      have hc : Nat.card ((VA.subgroupOf A).map eA.toMonoidHom) = 4 := by
        rw [← liftSub_card A eA, ← eq_liftSub_of_le A eA hVAA]; exact hVA4
      rw [A4_card_four_eq_V4 _ hc]
    have hVD_eq : ∃ d : D6, VD = (liftSub D eD D6_V4).map (MulAut.conj (eD.symm d : G)).toMonoidHom := by
      have hc : Nat.card ((VD.subgroupOf D).map eD.toMonoidHom) = 4 := by
        rw [← liftSub_card D eD, ← eq_liftSub_of_le D eD hVDD]; exact hVD4
      obtain ⟨d, hd⟩ := D6_card_four_conj _ hc
      refine ⟨d, ?_⟩
      rw [eq_liftSub_of_le D eD hVDD, hd, liftSub_conj]
    obtain ⟨d, hd⟩ := hVD_eq
    refine ⟨(eD.symm d : G)⁻¹ * gV, ?_⟩
    rw [← map_conj_map_conj, ← hVA_eq, ← hVconj]
    exact map_conj_inv_eq hd
  have hC3_fused : ∃ gc : G, liftSub D eD D6_C3 = (H 2).map (MulAut.conj gc).toMonoidHom := by
    have hCA_eq : ∃ a : A4, CA = (H 2).map (MulAut.conj (eA.symm a : G)).toMonoidHom := by
      have hc : Nat.card ((CA.subgroupOf A).map eA.toMonoidHom) = 3 := by
        rw [← liftSub_card A eA, ← eq_liftSub_of_le A eA hCAA]; exact hCA3
      obtain ⟨a, ha⟩ := A4_card_three_conj _ hc
      refine ⟨a, ?_⟩
      rw [eq_liftSub_of_le A eA hCAA, ha, liftSub_conj]
    have hCD_eq : CD = liftSub D eD D6_C3 := by
      rw [eq_liftSub_of_le D eD hCDD]
      have hc : Nat.card ((CD.subgroupOf D).map eD.toMonoidHom) = 3 := by
        rw [← liftSub_card D eD, ← eq_liftSub_of_le D eD hCDD]; exact hCD3
      rw [D6_card_three_eq_C3 _ hc]
    obtain ⟨a, ha⟩ := hCA_eq
    refine ⟨gC * (eA.symm a : G), ?_⟩
    rw [← hCD_eq, hCconj, ha, map_conj_map_conj]
  have hS3_fused : ∃ gs : G, liftSub D eD D6_S3_1 = (H 5).map (MulAut.conj gs).toMonoidHom := by
    have hS_cls : ∀ S : Subgroup G, S ≤ D → Nonempty (S ≃* Equiv.Perm (Fin 3)) →
        (S.subgroupOf D).map eD.toMonoidHom = D6_S3_0 ∨
        (S.subgroupOf D).map eD.toMonoidHom = D6_S3_1 := by
      intro S hSD ⟨eS⟩
      have hc : Nat.card ((S.subgroupOf D).map eD.toMonoidHom) = 6 := by
        rw [← liftSub_card D eD, ← eq_liftSub_of_le D eD hSD, Nat.card_congr eS.toEquiv]
        rw [Nat.card_eq_fintype_card]; decide
      rcases D6_card_six_classify _ hc with hC6 | h0 | h1
      · exfalso
        have eC6 : D6_C6 ≃* Equiv.Perm (Fin 3) :=
          ((liftSub_equiv D eD D6_C6).symm.trans
            (MulEquiv.subgroupCongr (by rw [← hC6, ← eq_liftSub_of_le D eD hSD]))).trans eS
        exact S3_not_comm fun x y => by
          have h := D6_C6_comm (eC6.symm x) (eC6.symm y)
          have h2 := congrArg eC6 h
          simpa [map_mul] using h2
      · exact Or.inl h0
      · exact Or.inr h1
    rcases hS_cls S1 hS1D ⟨eS1⟩ with h10 | h11 <;> rcases hS_cls S2 hS2D ⟨eS2⟩ with h20 | h21
    · exfalso; apply hS12ne
      rw [eq_liftSub_of_le D eD hS1D, h10, eq_liftSub_of_le D eD hS2D, h20]
    · refine ⟨gS, ?_⟩
      have hs1 : S1 = H 5 := by rw [eq_liftSub_of_le D eD hS1D, h10]
      have hs2 : S2 = liftSub D eD D6_S3_1 := by rw [eq_liftSub_of_le D eD hS2D, h21]
      rw [← hs2, hSconj, hs1]
    · refine ⟨gS⁻¹, ?_⟩
      have hs1 : S1 = liftSub D eD D6_S3_1 := by rw [eq_liftSub_of_le D eD hS1D, h11]
      have hs2 : S2 = H 5 := by rw [eq_liftSub_of_le D eD hS2D, h20]
      rw [← hs1, ← hs2]
      exact map_conj_inv_eq hSconj
    · exfalso; apply hS12ne
      rw [eq_liftSub_of_le D eD hS1D, h11, eq_liftSub_of_le D eD hS2D, h21]
  have hA_any : ∀ K : Subgroup G, K ≤ A → ∃ i : Fin 8, ∃ g : G, K = (H i).map (MulAut.conj g).toMonoidHom := by
    intro K hKA
    let L := (K.subgroupOf A).map eA.toMonoidHom
    have hKeq : K = liftSub A eA L := eq_liftSub_of_le A eA hKA
    rcases A4_subgroups_classify L with hbot | ⟨a, ha⟩ | ⟨a, ha⟩ | hV4 | htop
    · refine ⟨0, 1, ?_⟩
      rw [hKeq, hbot, liftSub_bot]; ext x; simp [H, MulAut.conj_apply]
    · refine ⟨1, (eA.symm a : G), ?_⟩
      rw [hKeq, ha, liftSub_conj]
    · refine ⟨2, (eA.symm a : G), ?_⟩
      rw [hKeq, ha, liftSub_conj]
    · refine ⟨3, 1, ?_⟩
      rw [hKeq, hV4]; ext x; simp [H, MulAut.conj_apply]
    · refine ⟨6, 1, ?_⟩
      rw [hKeq, htop, liftSub_top]; ext x; simp [H, MulAut.conj_apply]
  have hH_card : ∀ i : Fin 8, Nat.card (H i) =
      match i with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => 2
      | ⟨2, _⟩ => 3
      | ⟨3, _⟩ => 4
      | ⟨4, _⟩ => 6
      | ⟨5, _⟩ => 6
      | ⟨6, _⟩ => 12
      | ⟨7, _⟩ => 12 := by
    intro i
    fin_cases i
    · exact card_bot_eq_one
    · simpa [H] using (liftSub_card A eA A4_C2).trans card_A4_C2
    · simpa [H] using (liftSub_card A eA A4_C3).trans card_A4_C3
    · simpa [H] using (liftSub_card A eA A4_V4).trans card_A4_V4
    · simpa [H] using (liftSub_card D eD D6_C6).trans card_D6_C6
    · simpa [H] using (liftSub_card D eD D6_S3_0).trans card_D6_S3_0
    · simpa [H] using (Nat.card_congr eA.toEquiv).trans card_A4
    · simpa [H] using (Nat.card_congr eD.toEquiv).trans card_D6
  have hH_unique : ∀ i j : Fin 8, Nonempty (H i ≃* H j) → i = j := by
    intro i j ⟨eij⟩
    by_contra hne
    have hceq : Nat.card (H i) = Nat.card (H j) := Nat.card_congr eij.toEquiv
    rw [hH_card i, hH_card j] at hceq
    fin_cases i <;> fin_cases j <;> simp at hceq hne
    · obtain ⟨e4⟩ := hH4; obtain ⟨e5⟩ := hH5
      exact not_equiv_C6_S3.false ((e4.symm.trans eij).trans e5)
    · obtain ⟨e4⟩ := hH4; obtain ⟨e5⟩ := hH5
      exact not_equiv_C6_S3.false ((e4.symm.trans eij.symm).trans e5)
    · obtain ⟨e6⟩ := hH6; obtain ⟨e7⟩ := hH7
      exact not_equiv_A4_D6.false ((e6.symm.trans eij).trans e7)
    · obtain ⟨e6⟩ := hH6; obtain ⟨e7⟩ := hH7
      exact not_equiv_A4_D6.false ((e6.symm.trans eij.symm).trans e7)
  refine ⟨H, hH0, hH1, hH2, hH3, hH4, hH5, hH6, hH7, fun K hKfin => ?_⟩
  have hex : ∃ i : Fin 8, ∃ g : G, K = (H i).map (MulAut.conj g).toMonoidHom := by
    obtain ⟨g0, hleA | hleD⟩ := hcov K hKfin
    · have hK' : K.map (MulAut.conj g0⁻¹).toMonoidHom ≤ A := map_conj_le_iff.mp hleA
      obtain ⟨i, g1, hg1⟩ := hA_any _ hK'
      refine ⟨i, g0 * g1, ?_⟩
      have hK_back : K = (K.map (MulAut.conj g0⁻¹).toMonoidHom).map (MulAut.conj g0).toMonoidHom := by
        rw [map_conj_map_conj, mul_inv_cancel]; ext x; simp [MulAut.conj_apply]
      rw [hK_back, hg1, map_conj_map_conj]
    · have hK' : K.map (MulAut.conj g0⁻¹).toMonoidHom ≤ D := map_conj_le_iff.mp hleD
      let K1 := K.map (MulAut.conj g0⁻¹).toMonoidHom
      let L := (K1.subgroupOf D).map eD.toMonoidHom
      have hK1eq : K1 = liftSub D eD L := eq_liftSub_of_le D eD hK'
      have hK1_res : ∃ i : Fin 8, ∃ g1 : G, K1 = (H i).map (MulAut.conj g1).toMonoidHom := by
        rcases D6_subgroups_classify L with
            hbot | ⟨d, hdle, _⟩ | hC3 | ⟨d, hd⟩ | hC6 | hS0 | hS1 | htop
        · refine ⟨0, 1, ?_⟩
          rw [hK1eq, hbot, liftSub_bot]; ext x; simp [H, MulAut.conj_apply]
        · obtain ⟨gv, hgv⟩ := hV4_fused
          have h1 : K1.map (MulAut.conj (eD.symm d : G)).toMonoidHom ≤ liftSub D eD D6_V4 := by
            rw [hK1eq, ← liftSub_conj]
            exact liftSub_mono D eD hdle
          rw [hgv] at h1
          have h2 : (K1.map (MulAut.conj (eD.symm d : G)).toMonoidHom).map
              (MulAut.conj gv⁻¹).toMonoidHom ≤ H 3 := map_conj_le_iff.mp h1
          have h3 : K1.map (MulAut.conj (gv⁻¹ * (eD.symm d : G))).toMonoidHom ≤ A := by
            rw [← map_conj_map_conj]
            exact h2.trans (liftSub_le A eA A4_V4)
          obtain ⟨i, g2, hg2⟩ := hA_any _ h3
          refine ⟨i, (gv⁻¹ * (eD.symm d : G))⁻¹ * g2, ?_⟩
          have hK1_back : K1 = (K1.map (MulAut.conj (gv⁻¹ * (eD.symm d : G))).toMonoidHom).map
              (MulAut.conj (gv⁻¹ * (eD.symm d : G))⁻¹).toMonoidHom := by
            rw [map_conj_map_conj, inv_mul_cancel]; ext x; simp [MulAut.conj_apply]
          rw [hK1_back, hg2, map_conj_map_conj]
        · obtain ⟨gc, hgc⟩ := hC3_fused
          exact ⟨2, gc, by rw [hK1eq, hC3, hgc]⟩
        · obtain ⟨gv, hgv⟩ := hV4_fused
          refine ⟨3, (eD.symm d : G) * gv, ?_⟩
          rw [hK1eq, hd, liftSub_conj, hgv, map_conj_map_conj]
        · refine ⟨4, 1, ?_⟩
          rw [hK1eq, hC6]; ext x; simp [H, MulAut.conj_apply]
        · refine ⟨5, 1, ?_⟩
          rw [hK1eq, hS0]; ext x; simp [H, MulAut.conj_apply]
        · obtain ⟨gs, hgs⟩ := hS3_fused
          exact ⟨5, gs, by rw [hK1eq, hS1, hgs]⟩
        · refine ⟨7, 1, ?_⟩
          rw [hK1eq, htop, liftSub_top]; ext x; simp [H, MulAut.conj_apply]
      obtain ⟨i, g1, hg1⟩ := hK1_res
      refine ⟨i, g0 * g1, ?_⟩
      have hK_back : K = K1.map (MulAut.conj g0).toMonoidHom := by
        change K = (K.map (MulAut.conj g0⁻¹).toMonoidHom).map (MulAut.conj g0).toMonoidHom
        rw [map_conj_map_conj, mul_inv_cancel]; ext x; simp [MulAut.conj_apply]
      rw [hK_back, hg1, map_conj_map_conj]
  obtain ⟨i, g, hg⟩ := hex
  refine ⟨i, ⟨g, hg⟩, fun j ⟨g', hg'⟩ => ?_⟩
  have heq : (H j).map (MulAut.conj g').toMonoidHom = (H i).map (MulAut.conj g).toMonoidHom :=
    hg'.symm.trans hg
  have eji : H j ≃* H i :=
    (Subgroup.equivMapOfInjective (H j) (MulAut.conj g').toMonoidHom (MulAut.conj g').injective).trans
      ((MulEquiv.subgroupCongr heq).trans
        (Subgroup.equivMapOfInjective (H i) (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).symm)
  exact hH_unique j i ⟨eji⟩

end OMA.P_mo_462593_R1_H1

theorem OMA.solution : OMA.R_mo_462593_R1.H1 := OMA.P_mo_462593_R1_H1.H1_proof
