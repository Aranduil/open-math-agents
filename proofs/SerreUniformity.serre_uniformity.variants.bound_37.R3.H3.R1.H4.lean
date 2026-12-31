import OMAReductions.R_SerreUniformity_serre_uniformity_variants_bound_37_R3_H3_R1
import Mathlib

/-!
# A p-cycle survives taking signed coordinates
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

A moved vector for an order-p automorphism cannot be sent to its negative.
Otherwise its period divides both p and 2. The generated cyclic subgroup
on a Galois lift then has a signed orbit of cardinal p.
-/
open OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R3.TorsionPlanes

theorem OMA.solution :
    OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R3_H3_R1.H4 := by
  intro p hp gt V _ _ _ ρ d X equiv fiber
  have := finite_linear_aut (p := p) (V := V)
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' p d
  have ord := (Subgroup.orderOf_coe a).trans ha
  have moved : ∃ v : V, a.val v ≠ v := by
    by_contra! h
    have e : a.val = 1 := LinearEquiv.ext h
    rw [e,orderOf_one] at ord
    omega
  obtain ⟨v,hv⟩ := moved
  have nz : v ≠ 0 := by rintro rfl; exact hv (map_zero _)
  have av : a.val v ≠ 0 := (map_ne_zero_iff _ a.val.injective).mpr nz
  have e : a.val^p = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ord)
  have per : Function.IsPeriodicPt (fun x => a.val x) p v := by
    change (a.val : V → V)^[p] v = v
    rw [← LinearEquiv.pow_apply,e]
    rfl
  have nog : a.val v ≠ -v := by
    intro h
    have two : Function.IsPeriodicPt (fun x => a.val x) 2 v := by
      change a.val (a.val v) = v
      rw [h,map_neg,h,neg_neg]
    have div := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp two
    rw [Function.minimalPeriod_eq_prime per hv] at div
    exact (not_le.mpr gt) (Nat.le_of_dvd (by decide) div)
  have move : X (a.val v) ≠ X v := fun eq =>
    (fiber _ _ av nz eq).elim hv nog
  obtain ⟨σ,hσ⟩ := a.property
  have xmove : ¬ Function.IsFixedPt (fun x => σ • x) (X v) := by
    change σ (X v) ≠ X v
    rw [equiv,hσ]
    exact move
  have xper : Function.IsPeriodicPt (fun x => σ • x) p (X v) := by
    rw [MulAction.isPeriodicPt_smul_iff]
    change (σ^p) (X v) = X v
    rw [equiv,map_pow,hσ,e]
    rfl
  refine ⟨v,nz,Subgroup.zpowers σ,?_⟩
  rw [← Nat.card_coe_set_eq,Nat.card_congr (MulAction.orbitZPowersEquiv σ (X v)),
    Nat.card_zmod,Function.minimalPeriod_eq_prime xper xmove]
