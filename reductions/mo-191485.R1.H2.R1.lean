import OMAReductions.R_mo_191485_R1

-- Credit: @qixingyiguan
namespace OMA.R_mo_191485_R1_H2_R1

open OMA.S_mo_191485 Subgroup

/-- Internal centralizers in a finite cover of a compact special group. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (L K : Subgroup G), K ≤ L → K.FiniteIndex →
    ∀ (m : ℕ) (Γ : SimpleGraph (Fin m)) (φ : L →* Artin Γ),
      Function.Injective φ → ConvexCocompact Γ φ →
      ∀ u ∈ K, VirtuallyCompactSpecial ↥(K ⊓ centralizer ({u} : Set G))

/-- Fixed subgroup of a periodic conjugation on D, in its centralizer coordinates.
The ambient group need not be virtually special or a finite extension of D. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (D : Subgroup G), VirtuallyCompactSpecial D →
    ∀ (g : G) (n : ℕ), 0 < n → (∀ x ∈ D, g * x * g⁻¹ ∈ D) →
      (∀ x ∈ D, Commute x (g ^ n)) →
        VirtuallyCompactSpecial ↥(D.subgroupOf (centralizer ({g} : Set G)))

lemma ascend {G : Type} [Group G] (D : Subgroup G) (hD : D.FiniteIndex)
    (h : VirtuallyCompactSpecial D) : VirtuallyCompactSpecial G := by
  obtain ⟨L,hL,m,Γ,φ,hin,C,hC,hconv,hact,F,hF,hsub,horb⟩ := h
  let e := L.equivMapOfInjective D.subtype D.subtype_injective
  refine ⟨L.map D.subtype, ?_, m,Γ,φ.comp e.symm.toMonoidHom,
    hin.comp e.symm.injective,C,hC,hconv,?_,F,hF,hsub,?_⟩
  · rw [finiteIndex_iff, index_map_subtype]
    exact mul_ne_zero hL.index_ne_zero hD.index_ne_zero
  · exact fun a x hx => hact (e.symm a) x hx
  · intro x hx
    obtain ⟨y,hy,l,hl⟩ := horb x hx
    refine ⟨y,hy,e l,?_⟩
    change φ (e.symm (e l)) * y = x
    rw [e.symm_apply_apply]
    exact hl

theorem main : H1 → H2 → OMA.R_mo_191485_R1.H2 := by
  intro internal periodic G _ hG _ g
  obtain ⟨L,hL,m,Γ,φ,hin,hconv⟩ := hG
  let _ : L.FiniteIndex := hL
  let K := L.normalCore
  have hK : K.FiniteIndex := inferInstance
  obtain ⟨n,hn,_,hu⟩ := exists_pow_mem_of_index_ne_zero hK.index_ne_zero g
  let D := K ⊓ centralizer ({g ^ n} : Set G)
  have hd : VirtuallyCompactSpecial D :=
    internal G L K L.normalCore_le hK m Γ φ hin hconv (g ^ n) hu
  have hp (x : G) (hx : x ∈ D) : Commute x (g ^ n) :=
    mem_centralizer_singleton_iff.mp hx.2
  have hs (x : G) (hx : x ∈ D) : g * x * g⁻¹ ∈ D := by
    have hg : Commute g (g ^ n) := (Commute.refl g).pow_right n
    refine ⟨L.normalCore_normal.conj_mem x hx.1 g, mem_centralizer_singleton_iff.mpr ?_⟩
    have hi : g⁻¹ ∈ centralizer ({g ^ n} : Set G) :=
      Subgroup.inv_mem _ (mem_centralizer_singleton_iff.mpr hg)
    exact (hg.mul_left (hp x hx)).mul_left (mem_centralizer_singleton_iff.mp hi)
  let C := centralizer ({g} : Set G)
  have eq : D.subgroupOf C = K.subgroupOf C := by
    ext x
    change (x.val ∈ D) ↔ (x.val ∈ K)
    have hc : Commute x.val g := mem_centralizer_singleton_iff.mp x.property
    exact ⟨fun h => h.1, fun h => ⟨h,mem_centralizer_singleton_iff.mpr (hc.pow_right n)⟩⟩
  have hh : VirtuallyCompactSpecial (D.subgroupOf C) := periodic G D hd g n hn hs hp
  rw [eq] at hh
  exact ascend (K.subgroupOf C) (by infer_instance) hh

end OMA.R_mo_191485_R1_H2_R1
