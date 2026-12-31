import OMAReductions.R_mo_198298_R2

-- Credit: @qwe75983 with OpenAI Codex

/-!
A product equal to one cannot have two distinct uniquely represented
terms. Apply this to the supports of a unit and its inverse, then lift
the single group element through the abelianization map.
-/

namespace OMA.P_mo_198298_R2_H1

open MonoidAlgebra
open scoped Pointwise

private theorem singleton_support {k G : Type} [Field k] [Group G] [TwoUniqueProds G]
    (t : (MonoidAlgebra k G)ˣ) : t.val.coeff.support.card = 1 := by
  classical
  have ht := Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp t.ne_zero)
  have hi := Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp (t⁻¹).ne_zero)
  have hit (a b : G) (ha : a ∈ t.val.coeff.support) (hb : b ∈ t.inv.coeff.support)
      (h : UniqueMul t.val.coeff.support t.inv.coeff.support a b) : a * b = 1 := by
    have hn : a * b ∈ (t.val * t.inv).coeff.support := by
      rw [Finsupp.mem_support_iff, coeff_mul_mul_of_uniqueMul h]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
    rw [t.val_inv, support_coeff_one, Finset.mem_one] at hn
    exact hn
  apply le_antisymm _ (Finset.card_pos.mpr ht)
  by_contra! hcard
  have large : 1 < t.val.coeff.support.card * t.inv.coeff.support.card :=
    hcard.trans_le (Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr hi))
  obtain ⟨⟨a,b⟩, hab, ⟨c,d⟩, hcd, ne, hu, hv⟩ :=
    TwoUniqueProds.uniqueMul_of_one_lt_card large
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  obtain ⟨hc, hd⟩ := Finset.mem_product.mp hcd
  have he := hv ha hb ((hit a b ha hb hu).trans (hit c d hc hd hv).symm)
  exact ne (Prod.ext he.1 he.2)

end OMA.P_mo_198298_R2_H1

open MonoidAlgebra OMA.P_mo_198298_R2_H1

theorem OMA.solution : OMA.R_mo_198298_R2.H1 := by
  intro k α _ _ t ht
  let : TwoUniqueProds (Abelianization (FreeGroup α)) :=
    inferInstanceAs (TwoUniqueProds (Multiplicative (FreeAbelianGroup α)))
  obtain ⟨g, c, hc, hg⟩ := Finsupp.card_support_eq_one'.mp (singleton_support ht.unit)
  have ht' : t = single g c := coeff_injective hg
  obtain ⟨x, rfl⟩ : ∃ x : FreeGroup α, Abelianization.of x = g :=
    QuotientGroup.induction_on g fun x => ⟨x, rfl⟩
  refine ⟨⟨single x c, single x⁻¹ c⁻¹, ?_, ?_⟩, ?_⟩
  · rw [single_mul_single, mul_inv_cancel, mul_inv_cancel₀ hc, one_def]
  · rw [single_mul_single, inv_mul_cancel, inv_mul_cancel₀ hc, one_def]
  · change mapDomain Abelianization.of (single x c) = t
    rw [mapDomain_single, ht']
