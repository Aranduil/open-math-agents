import OMAReductions.R_arxiv_2103_04040_R2_H1_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.Arxiv210304040H1Step

/-- An element of odd order lies in any normal subgroup of `2`-power index. -/
private lemma odd_mem_of_two_pow_index {H : Type} [Group H] [Finite H] (N : Subgroup H)
    [N.Normal] {k : ℕ} (hk : N.index = 2 ^ k) (x : H) (hx : ¬ 2 ∣ orderOf x) : x ∈ N := by
  have hq : (QuotientGroup.mk' N x) ^ (2 ^ k) = 1 := by
    rw [← hk]
    exact pow_card_eq_one'
  have h1 : orderOf (QuotientGroup.mk' N x) ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hq
  have h2 : orderOf (QuotientGroup.mk' N x) ∣ orderOf x := orderOf_map_dvd _ x
  have hcop : Nat.Coprime (2 ^ k) (orderOf x) :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hx)
  have h3 : orderOf (QuotientGroup.mk' N x) = 1 := Nat.eq_one_of_dvd_coprimes hcop h1 h2
  exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp h3)

/-- Elements of a subgroup of odd order have odd order. -/
private lemma odd_order_of_mem {H : Type} [Group H] [Finite H] (N : Subgroup H)
    (hN : ¬ 2 ∣ Nat.card N) (x : H) (hx : x ∈ N) : ¬ 2 ∣ orderOf x := by
  intro h2
  apply hN
  have hd : orderOf (⟨x, hx⟩ : N) ∣ Nat.card N := orderOf_dvd_natCard _
  rw [Subgroup.orderOf_mk] at hd
  exact dvd_trans h2 hd

/-- The odd-order elements, assuming they are closed under products. -/
private def oddPart (H : Type) [Group H]
    (hmul : ∀ x y : H, ¬ 2 ∣ orderOf x → ¬ 2 ∣ orderOf y → ¬ 2 ∣ orderOf (x * y)) :
    Subgroup H where
  carrier := {x | ¬ 2 ∣ orderOf x}
  one_mem' := by
    change ¬ 2 ∣ orderOf (1 : H)
    rw [orderOf_one]
    decide
  mul_mem' := fun {x y} hx hy => hmul x y hx hy
  inv_mem' := fun {x} hx => by
    change ¬ 2 ∣ orderOf x⁻¹
    rw [orderOf_inv]
    exact hx

end OMA.Arxiv210304040H1Step

open OMA.Arxiv210304040H1Step in
theorem OMA.solution : OMA.R_arxiv_2103_04040_R2_H1_R1.H1 := by
  intro H _ _
  refine ⟨?_, ?_⟩
  · rintro ⟨N, hNn, hNodd, k, hk⟩ x y hx hy
    have : N.Normal := hNn
    exact odd_order_of_mem N hNodd (x * y)
      (N.mul_mem (odd_mem_of_two_pow_index N hk x hx) (odd_mem_of_two_pow_index N hk y hy))
  · intro hmul
    let K := oddPart H hmul
    have hKn : K.Normal := by
      refine ⟨fun x hx g => ?_⟩
      change ¬ 2 ∣ orderOf (g * x * g⁻¹)
      have hdvd : orderOf (g * x * g⁻¹) ∣ orderOf x := by
        apply orderOf_dvd_of_pow_eq_one
        rw [conj_pow, pow_orderOf_eq_one, mul_one, mul_inv_cancel]
      exact fun h2 => hx (dvd_trans h2 hdvd)
    have hKodd : ¬ 2 ∣ Nat.card K := by
      intro h2
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 h2
      have hz' : orderOf (z : H) = 2 := by
        rw [Subgroup.orderOf_coe]
        exact hz
      have hmem : ¬ 2 ∣ orderOf (z : H) := z.property
      rw [hz'] at hmem
      exact hmem (dvd_refl 2)
    have hpg : IsPGroup 2 (H ⧸ K) := by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
      obtain ⟨k, m, hm, hgm⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos g).ne'
      refine ⟨k, ?_⟩
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      change ¬ 2 ∣ orderOf (g ^ (2 ^ k))
      have hpow : (g ^ (2 ^ k)) ^ m = 1 := by
        rw [← pow_mul, ← hgm, pow_orderOf_eq_one]
      intro h2
      exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr
        (dvd_trans h2 (orderOf_dvd_of_pow_eq_one hpow)))
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k, hk⟩ := hpg.exists_card_eq
    exact ⟨K, hKn, hKodd, k, hk⟩
