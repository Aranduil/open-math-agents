import OMAStatements.S_mo_308706
import Mathlib

namespace OMA.P308706

open OMA.S_mo_308706

abbrev P := Equiv.Perm (Fin 4)

theorem nil_of_cent (x g y : P) (hx : x * y = y * x) (hg : g * y = y * g)
    (hpow : ∀ σ : P, σ * y = y * σ → σ ^ 4 = 1) :
    Group.IsNilpotent (Subgroup.closure ({x, g} : Set P)) := by
  have hle : Subgroup.closure ({x, g} : Set P) ≤ Subgroup.centralizer {y} := by
    rw [Subgroup.closure_le]
    intro z hz
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    rcases hz with rfl | hz
    · exact hx.symm
    · rw [Set.mem_singleton_iff] at hz; subst hz; exact hg.symm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply IsPGroup.isNilpotent (p := 2)
  intro z
  refine ⟨2, ?_⟩
  have hz := hle z.2
  rw [Subgroup.mem_centralizer_iff] at hz
  have h4 := hpow z ((hz y rfl).symm)
  apply Subtype.ext
  simpa using h4

theorem not_nil (x c : P) (hx : x ≠ 1)
    (hc : ∀ z : P, z * x = x * z → z * c = c * z → z = 1) :
    ¬ Group.IsNilpotent (Subgroup.closure ({x, c} : Set P)) := by
  intro hN
  set K := Subgroup.closure ({x, c} : Set P)
  have hxK : x ∈ K := Subgroup.subset_closure (by simp)
  have hcK : c ∈ K := Subgroup.subset_closure (by simp)
  have : Nontrivial K := ⟨⟨⟨x, hxK⟩, 1, fun e => hx (congrArg Subtype.val e)⟩⟩
  have hne := Group.IsNilpotent.center_ne_bot (G := K)
  obtain ⟨a, ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hne
  have hm := Subgroup.mem_center_iff.1 a.2
  have e1 := congrArg Subtype.val (hm ⟨x, hxK⟩)
  have e2 := congrArg Subtype.val (hm ⟨c, hcK⟩)
  simp only [Subgroup.coe_mul] at e1 e2
  have := hc ((a : K) : P) e1.symm e2.symm
  apply ha
  apply Subtype.ext
  apply Subtype.ext
  simpa using this

set_option maxRecDepth 100000 in
theorem pow4 : ∀ σ : P, σ * (Equiv.swap 0 1 * Equiv.swap 2 3) = (Equiv.swap 0 1 * Equiv.swap 2 3) * σ →
    σ ^ 4 = 1 := by decide

set_option maxRecDepth 100000 in
theorem pow4' : ∀ σ : P, σ * (Equiv.swap 0 2 * Equiv.swap 1 3) = (Equiv.swap 0 2 * Equiv.swap 1 3) * σ →
    σ ^ 4 = 1 := by decide

set_option maxRecDepth 100000 in
theorem triv : ∀ z : P, z * (Equiv.swap 0 1 * Equiv.swap 2 3) = (Equiv.swap 0 1 * Equiv.swap 2 3) * z →
    z * (Equiv.swap 0 1 * Equiv.swap 0 2) = (Equiv.swap 0 1 * Equiv.swap 0 2) * z → z = 1 := by decide

end OMA.P308706

open OMA.S_mo_308706 OMA.P308706 in
theorem OMA.solution : type_of% @OMA.S_mo_308706.main := by
  rintro ⟨H, hH⟩
  have hg : Equiv.swap (0 : Fin 4) 1 ∈ H := by
    rw [← SetLike.mem_coe, hH]
    exact nil_of_cent _ _ _ (by decide) (by decide) pow4
  have hh : Equiv.swap (0 : Fin 4) 2 ∈ H := by
    rw [← SetLike.mem_coe, hH]
    exact nil_of_cent _ _ (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide) pow4'
  have hgh := H.mul_mem hg hh
  rw [← SetLike.mem_coe, hH] at hgh
  exact not_nil _ _ (by decide) triv hgh
