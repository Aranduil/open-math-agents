import OMAReductions.R_arxiv_2505_21222_R2_H1_R1
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Fixed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

-- Credit: @GusEllerm

namespace Arxiv250521222R2H1R1H1Proof

section LinearSetup

variable {k E : Type*} [Field k] [AddCommGroup E] [Module k E]

/-- A subgroup `Q ≤ GL(E)` acts on `E` via linear equivalences. A vector `x` is good for `w`
if its stabilizer in `Q` is contained in the stabilizer of some `Q`-translate of `w`. -/
def Good (Q : Subgroup (E ≃ₗ[k] E)) (w : E) : Set E :=
  {x : E | ∃ q ∈ Q, ∀ u ∈ Q, u x = x → u (q w) = q w}

def Bad (Q : Subgroup (E ≃ₗ[k] E)) (w : E) : Set E :=
  (Good Q w)ᶜ

def Reg (Q : Subgroup (E ≃ₗ[k] E)) : Set E :=
  {x : E | ∀ u ∈ Q, u x = x → u = 1}

lemma reg_subset_good (Q : Subgroup (E ≃ₗ[k] E)) (w : E) : Reg Q ⊆ Good Q w := by
  intro x hx
  refine ⟨1, Q.one_mem, fun u hu hux => ?_⟩
  rw [hx u hu hux]
  rfl

lemma good_of_eq_bot (w : E) : Good (⊥ : Subgroup (E ≃ₗ[k] E)) w = Set.univ := by
  ext x
  simp only [Good, Subgroup.mem_bot, Set.mem_univ, iff_true]
  exact ⟨1, rfl, fun u hu _ => by rw [hu]; rfl⟩

lemma good_of_zero (Q : Subgroup (E ≃ₗ[k] E)) : Good Q (0 : E) = Set.univ := by
  ext x
  simp only [Good, Set.mem_univ, iff_true]
  exact ⟨1, Q.one_mem, fun u _ _ => by simp⟩

lemma smul_orbit_subset_good (Q : Subgroup (E ≃ₗ[k] E)) (w : E)
    {a : k} (ha : a ≠ 0) {q : E ≃ₗ[k] E} (hq : q ∈ Q) :
    a • q w ∈ Good Q w := by
  refine ⟨q, hq, fun u _ hu => ?_⟩
  rw [map_smul] at hu
  exact smul_right_injective E ha hu

/-- Maschke's theorem for a finite subgroup `Q ≤ GL(E)` whose order is coprime to `char k`. -/
lemma exists_invariant_compl
    (Q : Subgroup (E ≃ₗ[k] E)) [Fintype Q] (hcard : (Fintype.card Q : k) ≠ 0)
    (U : Submodule k E) (hU : ∀ q ∈ Q, ∀ x ∈ U, q x ∈ U) :
    ∃ W : Submodule k E, IsCompl U W ∧ ∀ q ∈ Q, ∀ x ∈ W, q x ∈ W := by
  classical
  obtain ⟨W₀, hW₀⟩ := Submodule.exists_isCompl U
  let π₀ : E →ₗ[k] E := U.subtype.comp (Submodule.projectionOnto U W₀ hW₀)
  have hπ₀_mem : ∀ x, π₀ x ∈ U := fun x => (Submodule.projectionOnto U W₀ hW₀ x).2
  have hπ₀_id : ∀ x ∈ U, π₀ x = x := fun x hx => by
    simp only [π₀, LinearMap.comp_apply, Submodule.coe_subtype]
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hW₀ ⟨x, hx⟩)
  let c : k := (Fintype.card Q : k)⁻¹
  let π : E →ₗ[k] E :=
    { toFun := fun x => c • ∑ q : Q, (q.1 : E ≃ₗ[k] E) (π₀ ((q.1⁻¹ : E ≃ₗ[k] E) x))
      map_add' := fun x y => by
        simp only [map_add, Finset.sum_add_distrib, smul_add]
      map_smul' := fun a x => by
        simp only [map_smul, ← Finset.smul_sum, RingHom.id_apply, smul_comm c a] }
  have hπ_mem : ∀ x, π x ∈ U := fun x =>
    U.smul_mem c (U.sum_mem fun q _ => hU q.1 q.2 _ (hπ₀_mem _))
  have hπ_id : ∀ x ∈ U, π x = x := fun x hx => by
    have hterm : ∀ q : Q, (q.1 : E ≃ₗ[k] E) (π₀ ((q.1⁻¹ : E ≃ₗ[k] E) x)) = x := fun q => by
      rw [hπ₀_id _ (hU q.1⁻¹ (Q.inv_mem q.2) x hx)]
      exact LinearEquiv.apply_symm_apply q.1 x
    show c • ∑ q : Q, (q.1 : E ≃ₗ[k] E) (π₀ ((q.1⁻¹ : E ≃ₗ[k] E) x)) = x
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, ← mul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  have hπ_comm : ∀ g ∈ Q, ∀ x, π (g x) = g (π x) := fun g hg x => by
    show c • ∑ q : Q, (q.1 : E ≃ₗ[k] E) (π₀ ((q.1⁻¹ : E ≃ₗ[k] E) (g x))) =
      g (c • ∑ q : Q, (q.1 : E ≃ₗ[k] E) (π₀ ((q.1⁻¹ : E ≃ₗ[k] E) x)))
    rw [map_smul, map_sum]
    congr 1
    let e : Q ≃ Q := Equiv.mulLeft ⟨g, hg⟩
    rw [← Fintype.sum_equiv e
      (fun q => g ((q.1 : E ≃ₗ[k] E) (π₀ ((q.1⁻¹ : E ≃ₗ[k] E) x))))
      (fun q => (q.1 : E ≃ₗ[k] E) (π₀ ((q.1⁻¹ : E ≃ₗ[k] E) (g x))))]
    intro q
    change g ((q.1 : E ≃ₗ[k] E) (π₀ ((q.1⁻¹ : E ≃ₗ[k] E) x))) =
      ((⟨g, hg⟩ * q : Q).1 : E ≃ₗ[k] E) (π₀ (((⟨g, hg⟩ * q : Q).1⁻¹ : E ≃ₗ[k] E) (g x)))
    have hmul : ((⟨g, hg⟩ * q : Q).1 : E ≃ₗ[k] E) = g * q.1 := rfl
    have hinv : (g⁻¹ : E ≃ₗ[k] E) (g x) = x := LinearEquiv.symm_apply_apply g x
    rw [hmul, mul_inv_rev]
    simp only [LinearEquiv.mul_apply, hinv]
  refine ⟨LinearMap.ker π, ?_, ?_⟩
  · rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x ⟨hxU, hxK⟩
      have h0 : π x = 0 := hxK
      rw [hπ_id x hxU] at h0
      exact h0
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro x
      have h1 : π x ∈ U := hπ_mem x
      have h2 : x - π x ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_sub, hπ_id (π x) h1, sub_self]
      have hsum : π x + (x - π x) = x := add_sub_cancel _ _
      rw [← hsum]
      exact Submodule.add_mem_sup h1 h2
  · intro g hg x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hπ_comm g hg x, hx, map_zero]

/-- On an irreducible `Q`-module `W` with `Q` abelian, every `q ∈ Q` either acts as the identity
on `W` or has no nonzero fixed points in `W`. -/
lemma abelian_irred_fixed_eq_bot_or_top
    (Q : Subgroup (E ≃ₗ[k] E)) (hAb : ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a)
    (W : Submodule k E) (hW_inv : ∀ q ∈ Q, ∀ x ∈ W, q x ∈ W)
    (hW_irred : ∀ U : Submodule k E, U ≤ W → (∀ q ∈ Q, ∀ x ∈ U, q x ∈ U) → U = ⊥ ∨ U = W)
    {q : E ≃ₗ[k] E} (hq : q ∈ Q) {x : E} (hxW : x ∈ W) (hx0 : x ≠ 0) (hfix : q x = x) :
    ∀ y ∈ W, q y = y := by
  let F : Submodule k E :=
    { carrier := {y ∈ W | q y = y}
      add_mem' := fun {a b} ha hb => ⟨W.add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2]⟩
      zero_mem' := ⟨W.zero_mem, map_zero q⟩
      smul_mem' := fun c {a} ha => ⟨W.smul_mem c ha.1, by rw [map_smul, ha.2]⟩ }
  have hF_le : F ≤ W := fun _ hy => hy.1
  have hF_inv : ∀ g ∈ Q, ∀ y ∈ F, g y ∈ F := fun g hg y hy => by
    refine ⟨hW_inv g hg y hy.1, ?_⟩
    have hcomm : q (g y) = g (q y) := by
      have := congrArg (fun f : E ≃ₗ[k] E => f y) (hAb q hq g hg)
      simpa [LinearEquiv.mul_apply] using this
    rw [hcomm, hy.2]
  rcases hW_irred F hF_le hF_inv with hbot | htop
  · exfalso
    have hxF : x ∈ F := ⟨hxW, hfix⟩
    rw [hbot, Submodule.mem_bot] at hxF
    exact hx0 hxF
  · intro y hy
    have : y ∈ F := htop.symm ▸ hy
    exact this.2

/-- Restricting a subgroup `Q ≤ GL(E)` to a `Q`-invariant submodule `W`. -/
def restrictHom (Q : Subgroup (E ≃ₗ[k] E)) (W : Submodule k E)
    (hW : ∀ q ∈ Q, ∀ x ∈ W, q x ∈ W) : Q →* (W ≃ₗ[k] W) where
  toFun q :=
    { toFun := fun x => ⟨q.1 x.1, hW q.1 q.2 x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add q.1 x.1 y.1)
      map_smul' := fun a x => Subtype.ext (map_smul q.1 a x.1)
      invFun := fun x => ⟨q.1⁻¹ x.1, hW q.1⁻¹ (Q.inv_mem q.2) x.1 x.2⟩
      left_inv := fun x => Subtype.ext (LinearEquiv.symm_apply_apply q.1 x.1)
      right_inv := fun x => Subtype.ext (LinearEquiv.apply_symm_apply q.1 x.1) }
  map_one' := by ext x; rfl
  map_mul' a b := by ext x; rfl

/-- If `E = L ⊕ W` is a `Q`-invariant decomposition with `finrank L = 1`, then every `(x₁, x₂)`
with `x₁ ≠ 0` and `x₂ ∈ Good (Q|_W) w₂` lies in `Good Q w`. -/
lemma good_of_compl_dim1 [FiniteDimensional k E]
    (Q : Subgroup (E ≃ₗ[k] E))
    (L W : Submodule k E) (hLW : IsCompl L W)
    (hL_dim : Module.finrank k L = 1)
    (hL_inv : ∀ q ∈ Q, ∀ x ∈ L, q x ∈ L)
    (hW_inv : ∀ q ∈ Q, ∀ x ∈ W, q x ∈ W)
    (w : E) (w₁ w₂ : E) (hw₁ : w₁ ∈ L) (hw₂ : w₂ ∈ W) (hw : w = w₁ + w₂)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ L) (hx₁0 : x₁ ≠ 0) (hx₂ : x₂ ∈ W)
    (hgood₂ : (⟨x₂, hx₂⟩ : W) ∈ Good (restrictHom Q W hW_inv).range ⟨w₂, hw₂⟩) :
    x₁ + x₂ ∈ Good Q w := by
  obtain ⟨qW, hqW_mem, hqW⟩ := hgood₂
  obtain ⟨⟨q, hq⟩, rfl⟩ := hqW_mem
  refine ⟨q, hq, fun u hu hux => ?_⟩
  have h1 : u x₁ - x₁ = -(u x₂ - x₂) := by
    have hadd : u x₁ + u x₂ = x₁ + x₂ := by rw [← map_add, hux]
    rw [eq_neg_iff_add_eq_zero]
    calc (u x₁ - x₁) + (u x₂ - x₂) = (u x₁ + u x₂) - (x₁ + x₂) := by abel
      _ = 0 := by rw [hadd, sub_self]
  have hmemL : u x₁ - x₁ ∈ L := L.sub_mem (hL_inv u hu x₁ hx₁) hx₁
  have hmemW : u x₁ - x₁ ∈ W := by
    rw [h1]
    exact W.neg_mem (W.sub_mem (hW_inv u hu x₂ hx₂) hx₂)
  have hzero : u x₁ - x₁ = 0 := by
    have : u x₁ - x₁ ∈ L ⊓ W := ⟨hmemL, hmemW⟩
    rwa [hLW.disjoint.eq_bot, Submodule.mem_bot] at this
  have hux₁ : u x₁ = x₁ := sub_eq_zero.mp hzero
  have hux₂ : u x₂ = x₂ := by
    have : -(u x₂ - x₂) = 0 := h1.symm.trans hzero
    exact sub_eq_zero.mp (neg_eq_zero.mp this)
  have hu_L : ∀ y ∈ L, u y = y := by
    have hspan : Submodule.span k ({⟨x₁, hx₁⟩} : Set L) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hL_dim, finrank_span_singleton]
      exact fun h => hx₁0 (congrArg Subtype.val h)
    intro y hy
    have hmem : (⟨y, hy⟩ : L) ∈ Submodule.span k ({⟨x₁, hx₁⟩} : Set L) := by
      rw [hspan]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hyc : y = c • x₁ := (congrArg Subtype.val hc).symm
    rw [hyc, map_smul, hux₁]
  have huw₁ : u (q w₁) = q w₁ := hu_L (q w₁) (hL_inv q hq w₁ hw₁)
  have huw₂ : u (q w₂) = q w₂ := by
    have := hqW (restrictHom Q W hW_inv ⟨u, hu⟩) ⟨⟨u, hu⟩, rfl⟩ (Subtype.ext hux₂)
    exact congrArg Subtype.val this
  rw [hw, map_add, map_add, huw₁, huw₂]

end LinearSetup

section PGroupStructure

/-- Every nontrivial normal subgroup `N` of a finite `p`-group `Q` intersects the center
of `Q` nontrivially. -/
lemma exists_ne_one_mem_center_of_normal {p : ℕ} [Fact p.Prime]
    {Q : Type*} [Group Q] [Finite Q] (hQ : IsPGroup p Q)
    (N : Subgroup Q) (hN_norm : N.Normal) (hN_ne : N ≠ ⊥) :
    ∃ z ∈ N, z ∈ Subgroup.center Q ∧ z ≠ 1 := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let : MulAction Q N :=
    { smul := fun q n => ⟨q * n.1 * q⁻¹, hN_norm.conj_mem n.1 n.2 q⟩
      one_smul := fun n => Subtype.ext (by change 1 * n.1 * 1⁻¹ = n.1; group)
      mul_smul := fun q₁ q₂ n => Subtype.ext (by
        change (q₁ * q₂) * n.1 * (q₁ * q₂)⁻¹ = q₁ * (q₂ * n.1 * q₂⁻¹) * q₁⁻¹; group) }
  have hmod : Fintype.card N ≡ Fintype.card (MulAction.fixedPoints Q N) [MOD p] := by
    simpa only [Nat.card_eq_fintype_card] using hQ.card_modEq_card_fixedPoints N
  have hN_p : IsPGroup p N := hQ.to_subgroup N
  obtain ⟨k, hk⟩ := hN_p.exists_card_eq
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    rw [hk', pow_zero] at hk
    have h1 : Fintype.card N = 1 := by rwa [Nat.card_eq_fintype_card] at hk
    apply hN_ne
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have hsub : Subsingleton N := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) (1 : N))
  have hp_dvd_N : p ∣ Fintype.card N := by
    rw [Nat.card_eq_fintype_card] at hk
    rw [hk]
    exact dvd_pow_self p (by omega)
  have hp_dvd_fix : p ∣ Fintype.card (MulAction.fixedPoints Q N) :=
    (Nat.ModEq.dvd_iff hmod dvd_rfl).mp hp_dvd_N
  have h1_mem : (1 : N) ∈ MulAction.fixedPoints Q N := fun q => Subtype.ext (by
    change q * (1 : Q) * q⁻¹ = 1; group)
  have hfix_pos : 0 < Fintype.card (MulAction.fixedPoints Q N) :=
    Fintype.card_pos_iff.mpr ⟨⟨1, h1_mem⟩⟩
  have hfix_ge2 : 2 ≤ Fintype.card (MulAction.fixedPoints Q N) := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hle : p ≤ Fintype.card (MulAction.fixedPoints Q N) := Nat.le_of_dvd hfix_pos hp_dvd_fix
    omega
  have hnt : Nontrivial (MulAction.fixedPoints Q N) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨⟨z, hzN⟩, hzfix⟩, hne⟩ := exists_ne (⟨1, h1_mem⟩ : MulAction.fixedPoints Q N)
  refine ⟨z, hzN, ?_, fun h0 => hne (Subtype.ext (Subtype.ext h0))⟩
  rw [Subgroup.mem_center_iff]
  intro q
  have hq := congrArg Subtype.val (hzfix q)
  change q * z * q⁻¹ = z at hq
  calc q * z = q * z * q⁻¹ * q := by group
    _ = z * q := by rw [hq]

/-- Every finite `p`-group `G` contains a self-centralizing abelian normal subgroup `A ⊴ G`. -/
lemma exists_selfCentralizing_abelian_normal {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) :
    ∃ A : Subgroup G, A.Normal ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      ∀ g : G, (∀ a ∈ A, g * a = a * g) → g ∈ A := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let S : Finset (Subgroup G) :=
    Finset.univ.filter fun A => A.Normal ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a
  have hS_ne : S.Nonempty := ⟨⊥, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, inferInstance, fun a ha b hb => by
      rw [Subgroup.mem_bot.mp ha, Subgroup.mem_bot.mp hb]⟩⟩
  obtain ⟨A, hA_mem, hA_max⟩ := S.exists_max_image (fun H => Fintype.card H) hS_ne
  obtain ⟨hA_norm, hA_ab⟩ := (Finset.mem_filter.mp hA_mem).2
  have : A.Normal := hA_norm
  refine ⟨A, hA_norm, hA_ab, fun g hg => ?_⟩
  by_contra hgA
  let C : Subgroup G := Subgroup.centralizer (A : Set G)
  have hC_norm : C.Normal := by
    constructor
    intro c hc y a ha
    have ha' : y⁻¹ * a * y ∈ A := by
      simpa using hA_norm.conj_mem a ha y⁻¹
    have hc' := hc (y⁻¹ * a * y) ha'
    calc a * (y * c * y⁻¹) = y * (y⁻¹ * a * y * c) * y⁻¹ := by group
      _ = y * (c * (y⁻¹ * a * y)) * y⁻¹ := by rw [hc']
      _ = (y * c * y⁻¹) * a := by group
  have hgC : g ∈ C := fun a ha => (hg a ha).symm
  let Q := G ⧸ A
  have hQ_p : IsPGroup p Q := hG.to_quotient A
  let N : Subgroup Q := C.map (QuotientGroup.mk' A)
  have hN_norm : N.Normal := by
    constructor
    rintro _ ⟨c, hc, rfl⟩ y
    obtain ⟨y₀, rfl⟩ := QuotientGroup.mk'_surjective A y
    refine ⟨y₀ * c * y₀⁻¹, hC_norm.conj_mem c hc y₀, ?_⟩
    simp only [map_mul, map_inv]
  have hN_ne : N ≠ ⊥ := by
    intro hbot
    have hmem : QuotientGroup.mk' A g ∈ N := ⟨g, hgC, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hgA ((QuotientGroup.eq_one_iff g).mp hmem)
  obtain ⟨z, hzN, hzZ, hz1⟩ := exists_ne_one_mem_center_of_normal hQ_p N hN_norm hN_ne
  obtain ⟨x, hxC, rfl⟩ := hzN
  have hxA : x ∉ A := fun h => hz1 ((QuotientGroup.eq_one_iff x).mpr h)
  let B : Subgroup G := A ⊔ Subgroup.zpowers x
  have hB_ab : ∀ u ∈ B, ∀ v ∈ B, u * v = v * u := by
    have hA_sub : ∀ a ∈ A, ∀ b ∈ Subgroup.zpowers x, a * b = b * a := by
      rintro a ha _ ⟨n, rfl⟩
      exact (Commute.zpow_right (hxC a ha) n).eq
    intro u hu v hv
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hu
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hv
    have c1 : a₁ * a₂ = a₂ * a₁ := hA_ab a₁ ha₁ a₂ ha₂
    have c2 : a₁ * b₂ = b₂ * a₁ := hA_sub a₁ ha₁ b₂ hb₂
    have c3 : b₁ * a₂ = a₂ * b₁ := (hA_sub a₂ ha₂ b₁ hb₁).symm
    have c4 : b₁ * b₂ = b₂ * b₁ := by
      obtain ⟨m, rfl⟩ := hb₁
      obtain ⟨n, rfl⟩ := hb₂
      exact (Commute.zpow_zpow_self x m n).eq
    calc a₁ * b₁ * (a₂ * b₂) = a₁ * (b₁ * a₂) * b₂ := by group
      _ = a₁ * (a₂ * b₁) * b₂ := by rw [c3]
      _ = (a₁ * a₂) * (b₁ * b₂) := by group
      _ = (a₂ * a₁) * (b₂ * b₁) := by rw [c1, c4]
      _ = a₂ * (a₁ * b₂) * b₁ := by group
      _ = a₂ * (b₂ * a₁) * b₁ := by rw [c2]
      _ = a₂ * b₂ * (a₁ * b₁) := by group
  have hB_norm : B.Normal := by
    constructor
    intro u hu y
    have hconj_x : y * x * y⁻¹ ∈ B := by
      have hcomm : QuotientGroup.mk' A (y * x * y⁻¹) = QuotientGroup.mk' A x := by
        simp only [map_mul, map_inv]
        have := Subgroup.mem_center_iff.mp hzZ (QuotientGroup.mk' A y)
        calc QuotientGroup.mk' A y * QuotientGroup.mk' A x * (QuotientGroup.mk' A y)⁻¹
            = QuotientGroup.mk' A x * QuotientGroup.mk' A y * (QuotientGroup.mk' A y)⁻¹ := by
              rw [← this]
          _ = QuotientGroup.mk' A x := mul_inv_cancel_right _ _
      have hmemA : y * x * y⁻¹ * x⁻¹ ∈ A := by
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' A (y * x * y⁻¹ * x⁻¹) = 1
        rw [map_mul, map_inv, hcomm, mul_inv_cancel]
      have hmul : y * x * y⁻¹ = (y * x * y⁻¹ * x⁻¹) * x := by group
      rw [hmul]
      exact B.mul_mem (Subgroup.mem_sup_left hmemA)
        (Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
    obtain ⟨a, ha, b, ⟨n, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hu
    have h1 : y * (a * x ^ n) * y⁻¹ = (y * a * y⁻¹) * (y * x * y⁻¹) ^ n := by
      rw [conj_zpow]; group
    rw [h1]
    exact B.mul_mem (Subgroup.mem_sup_left (hA_norm.conj_mem a ha y)) (B.zpow_mem hconj_x n)
  have hB_in : B ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_norm, hB_ab⟩
  have hle : Fintype.card B ≤ Fintype.card A := hA_max B hB_in
  have hlt : Fintype.card A < Fintype.card B := by
    let f : A → B := fun a => ⟨a.1, Subgroup.mem_sup_left a.2⟩
    apply Fintype.card_lt_of_injective_not_surjective f
    · intro a₁ a₂ h
      exact Subtype.ext (congrArg (fun b : B => b.1) h)
    · intro hsurj
      obtain ⟨⟨a, ha⟩, hax⟩ := hsurj ⟨x, Subgroup.mem_sup_right (Subgroup.mem_zpowers x)⟩
      have : a = x := congrArg (fun b : B => b.1) hax
      exact hxA (this ▸ ha)
  omega

end PGroupStructure

section AbelianBounds

variable {r : ℕ} [Fact r.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod r) E] [Finite E]

/-- Cardinality of nonzero elements in a finite type with zero. -/
lemma card_ne_zero_eq {α : Type*} [Fintype α] [Zero α] [DecidableEq α] :
    Fintype.card {x : α // x ≠ 0} = Fintype.card α - 1 := by
  have h1 := Fintype.card_subtype_compl (fun x : α => x = 0)
  have h2 : Fintype.card {x : α // x = 0} = 1 := Fintype.card_unique
  change Fintype.card {x : α // x ≠ 0} = Fintype.card α - Fintype.card {x : α // x = 0} at h1
  omega

/-- Cardinality of a finite vector space over `ZMod r` equals `r ^ finrank`. -/
lemma natCard_eq_pow_finrank_zmod (W : Submodule (ZMod r) E) :
    Nat.card W = r ^ Module.finrank (ZMod r) W := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have h := Module.card_eq_pow_finrank (K := ZMod r) (V := W)
  rw [Nat.card_eq_fintype_card, h, ZMod.card]

/-- On an irreducible `Q`-module `W` with `Q` an abelian `p`-group, if `Q` acts nontrivially on `W`,
then `p ∣ Nat.card W - 1`. -/
lemma abelian_irred_prime_dvd_card_sub_one {p : ℕ} [Fact p.Prime]
    (Q : Subgroup (E ≃ₗ[ZMod r] E)) (hQp : IsPGroup p Q)
    (hAb : ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a)
    (W : Submodule (ZMod r) E) (hW_inv : ∀ q ∈ Q, ∀ x ∈ W, q x ∈ W)
    (hW_irred : ∀ U : Submodule (ZMod r) E, U ≤ W →
      (∀ q ∈ Q, ∀ x ∈ U, q x ∈ U) → U = ⊥ ∨ U = W)
    (hnt : ∃ q ∈ Q, ∃ x ∈ W, q x ≠ x) :
    p ∣ Nat.card W - 1 := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (W ≃ₗ[ZMod r] W) :=
    Finite.of_injective (fun f : W ≃ₗ[ZMod r] W => (f : W → W))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let φ : Q →* (W ≃ₗ[ZMod r] W) := restrictHom Q W hW_inv
  let H : Subgroup (W ≃ₗ[ZMod r] W) := φ.range
  let : Fintype H := Fintype.ofFinite H
  have hHp : IsPGroup p H := hQp.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hH_ne : H ≠ ⊥ := by
    obtain ⟨q, hq, x, hx, hne⟩ := hnt
    intro hbot
    have hmem : φ ⟨q, hq⟩ ∈ H := ⟨⟨q, hq⟩, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hne (congrArg Subtype.val (congrArg (fun f : W ≃ₗ[ZMod r] W => f ⟨x, hx⟩) hmem))
  obtain ⟨k, hk⟩ := hHp.exists_card_eq
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    rw [hk', pow_zero, Nat.card_eq_fintype_card] at hk
    apply hH_ne
    rw [Subgroup.eq_bot_iff_forall]
    intro y hy
    have hsub : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : H) (1 : H))
  have hp_dvd_H : p ∣ Fintype.card H := by
    rw [Nat.card_eq_fintype_card] at hk
    rw [hk]
    exact dvd_pow_self p (by omega)
  let W0 := {x : W // x ≠ 0}
  let : MulAction H W0 :=
    { smul := fun h x => ⟨h.1 x.1, fun h0 => x.2 (h.1.injective (h0.trans (map_zero h.1).symm))⟩
      one_smul := fun x => Subtype.ext rfl
      mul_smul := fun h₁ h₂ x => Subtype.ext rfl }
  have hfree : ∀ x : W0, ∀ h : H, h • x = x → h = 1 := by
    intro x h hx
    obtain ⟨⟨q, hq⟩, hq_eq⟩ := h.2
    have hfix : q x.1.1 = x.1.1 := by
      have h1 : h.1 x.1 = x.1 := congrArg Subtype.val hx
      rw [← hq_eq] at h1
      exact congrArg Subtype.val h1
    have hall : ∀ y ∈ W, q y = y :=
      abelian_irred_fixed_eq_bot_or_top Q hAb W hW_inv hW_irred hq x.1.2
        (fun h0 => x.2 (Subtype.ext h0)) hfix
    apply Subtype.ext
    rw [← hq_eq]
    ext y
    exact hall y.1 y.2
  have hdvd : Fintype.card H ∣ Fintype.card W0 := by
    have hsum : Fintype.card W0 =
        ∑ ω : MulAction.orbitRel.Quotient H W0,
          Fintype.card (H ⧸ MulAction.stabilizer H ω.out) := by
      have he := MulAction.selfEquivSigmaOrbitsQuotientStabilizer H W0
      rw [Fintype.card_congr he, Fintype.card_sigma]
    rw [hsum]
    refine Finset.dvd_sum fun ω _ => ?_
    have hstab : Fintype.card (MulAction.stabilizer H ω.out) = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨1, fun s => Subtype.ext (hfree ω.out s.1 s.2)⟩
    have hmul : Fintype.card (H ⧸ MulAction.stabilizer H ω.out) *
        Fintype.card (MulAction.stabilizer H ω.out) = Fintype.card H := by
      have h1 := Subgroup.index_mul_card (MulAction.stabilizer H ω.out)
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card] at h1
      exact h1
    rw [hstab, mul_one] at hmul
    rw [hmul]
  have hW0_card : Fintype.card W0 = Fintype.card W - 1 := card_ne_zero_eq
  rw [Nat.card_eq_fintype_card, ← hW0_card]
  exact dvd_trans hp_dvd_H hdvd

/-- Existence of a minimal nonzero `Q`-invariant submodule inside any nonzero `Q`-invariant submodule. -/
lemma exists_irred_submodule
    (Q : Subgroup (E ≃ₗ[ZMod r] E))
    (M : Submodule (ZMod r) E) (hM_ne : M ≠ ⊥) (hM_inv : ∀ q ∈ Q, ∀ x ∈ M, q x ∈ M) :
    ∃ W : Submodule (ZMod r) E, W ≤ M ∧ W ≠ ⊥ ∧ (∀ q ∈ Q, ∀ x ∈ W, q x ∈ W) ∧
      (∀ U : Submodule (ZMod r) E, U ≤ W → (∀ q ∈ Q, ∀ x ∈ U, q x ∈ U) → U = ⊥ ∨ U = W) := by
  classical
  have hP : ∃ d : ℕ, ∃ W : Submodule (ZMod r) E,
      W ≤ M ∧ W ≠ ⊥ ∧ (∀ q ∈ Q, ∀ x ∈ W, q x ∈ W) ∧ Module.finrank (ZMod r) W = d :=
    ⟨Module.finrank (ZMod r) M, M, le_rfl, hM_ne, hM_inv, rfl⟩
  let d₀ := Nat.find hP
  obtain ⟨W, hWM, hWne, hWinv, hWdim⟩ := Nat.find_spec hP
  refine ⟨W, hWM, hWne, hWinv, fun U hUW hUinv => ?_⟩
  by_cases hU0 : U = ⊥
  · exact Or.inl hU0
  · right
    have hle : Module.finrank (ZMod r) U ≤ Module.finrank (ZMod r) W :=
      Submodule.finrank_mono hUW
    have hge : d₀ ≤ Module.finrank (ZMod r) U :=
      Nat.find_min' hP ⟨U, hUW.trans hWM, hU0, hUinv, rfl⟩
    exact Submodule.eq_of_le_of_finrank_eq hUW (by omega)

-- If `Q` is a `p`-group (`p ≠ r`), then `(Fintype.card Q : ZMod r) ≠ 0`.
omit [Finite E] in
lemma card_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hpr : p ≠ r)
    (Q : Subgroup (E ≃ₗ[ZMod r] E)) [Fintype Q] (hQp : IsPGroup p Q) :
    (Fintype.card Q : ZMod r) ≠ 0 := by
  obtain ⟨k, hk⟩ := hQp.exists_card_eq
  rw [Nat.card_eq_fintype_card] at hk
  rw [hk, Nat.cast_pow]
  refine pow_ne_zero k ?_
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have hpr' : r = p := ((Fact.out : p.Prime).eq_one_or_self_of_dvd r hdvd).resolve_left
    (Fact.out : r.Prime).ne_one
  exact hpr hpr'.symm

/-- Cardinality of `Bad Q w` for a `p`-group (`p ≠ r`) on `dim E = 1`. -/
lemma dim1_bound {p : ℕ} [Fact p.Prime] (_hpr : p ≠ r)
    (Q : Subgroup (E ≃ₗ[ZMod r] E)) (hQp : IsPGroup p Q) (hQne : Q ≠ ⊥)
    (hdim : Module.finrank (ZMod r) E = 1) (w : E) :
    p ∣ r - 1 ∧ Nat.card (Bad Q w) ≤ 1 := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have hAb : ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a := by
    obtain ⟨v, hv⟩ : ∃ v : E, v ≠ 0 := by
      have hcard : Fintype.card E = r := by
        have := Module.card_eq_pow_finrank (K := ZMod r) (V := E)
        rw [ZMod.card, hdim, pow_one] at this
        exact this
      have hnt : Nontrivial E := Fintype.one_lt_card_iff_nontrivial.mp
        (by rw [hcard]; exact (Fact.out : r.Prime).one_lt)
      exact exists_ne 0
    have hspan : Submodule.span (ZMod r) ({v} : Set E) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv, hdim])
    have hscal : ∀ f : E ≃ₗ[ZMod r] E, ∃ c : ZMod r, ∀ x : E, f x = c • x := by
      intro f
      have hf : f v ∈ Submodule.span (ZMod r) ({v} : Set E) := by rw [hspan]; trivial
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hf
      refine ⟨c, fun x => ?_⟩
      have hx : x ∈ Submodule.span (ZMod r) ({v} : Set E) := by rw [hspan]; trivial
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, ← hc, smul_comm]
    intro a _ b _
    obtain ⟨ca, hca⟩ := hscal a
    obtain ⟨cb, hcb⟩ := hscal b
    ext x
    rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, hca, hcb, hca, hcb, smul_comm]
  have htop_irred : ∀ U : Submodule (ZMod r) E, U ≤ (⊤ : Submodule (ZMod r) E) →
      (∀ q ∈ Q, ∀ x ∈ U, q x ∈ U) → U = ⊥ ∨ U = ⊤ := by
    intro U _ _
    have hle : Module.finrank (ZMod r) U ≤ 1 := by
      rw [← hdim]; exact Submodule.finrank_le U
    by_cases h0 : Module.finrank (ZMod r) U = 0
    · left; exact Submodule.finrank_eq_zero.mp h0
    · right; exact Submodule.eq_top_of_finrank_eq (by omega)
  have hnt : ∃ q ∈ Q, ∃ x ∈ (⊤ : Submodule (ZMod r) E), q x ≠ x := by
    by_contra hall
    push Not at hall
    apply hQne
    rw [Subgroup.eq_bot_iff_forall]
    intro q hq
    ext x
    exact hall q hq x trivial
  have hdvd : p ∣ r - 1 := by
    have h := abelian_irred_prime_dvd_card_sub_one Q hQp hAb ⊤ (fun _ _ _ _ => trivial) htop_irred hnt
    have hcard : Nat.card (⊤ : Submodule (ZMod r) E) = r := by
      rw [natCard_eq_pow_finrank_zmod, finrank_top, hdim, pow_one]
    rwa [hcard] at h
  refine ⟨hdvd, ?_⟩
  have hsub : Bad Q w ⊆ ({0} : Set E) := by
    intro x hx
    by_contra hx0
    apply hx
    apply reg_subset_good
    intro u hu hux
    have hall := abelian_irred_fixed_eq_bot_or_top Q hAb ⊤ (fun _ _ _ _ => trivial) htop_irred hu
      trivial hx0 hux
    ext y
    exact hall y trivial
  have hle : Nat.card (Bad Q w) ≤ Nat.card ({0} : Set E) :=
    Nat.card_mono (Set.toFinite _) hsub
  simpa using hle

/-- If `m ≤ Nat.card (Good Q w)`, then `Nat.card (Bad Q w) ≤ Nat.card E - m`. -/
lemma natCard_bad_le_of_good_ge (Q : Subgroup (E ≃ₗ[ZMod r] E)) (w : E) {m : ℕ}
    (hm : m ≤ Nat.card (Good Q w)) : Nat.card (Bad Q w) ≤ Nat.card E - m := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have hbad : Fintype.card (Bad Q w) = Fintype.card {x : E // ¬ x ∈ Good Q w} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Set.mem_compl_iff _ _)
  have hcompl := Fintype.card_subtype_compl (fun x : E => x ∈ Good Q w)
  have hle : Fintype.card {x : E // x ∈ Good Q w} ≤ Fintype.card E := Fintype.card_subtype_le _
  have hgood_eq : Fintype.card (Good Q w) = Fintype.card {x : E // x ∈ Good Q w} := rfl
  rw [Nat.card_eq_fintype_card] at hm
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

/-- If `m ≤ Nat.card (Reg Q)`, then `Nat.card (Bad Q w) ≤ Nat.card E - m`. -/
lemma natCard_bad_le_of_reg_ge (Q : Subgroup (E ≃ₗ[ZMod r] E)) (w : E) {m : ℕ}
    (hm : m ≤ Nat.card (Reg Q)) : Nat.card (Bad Q w) ≤ Nat.card E - m :=
  natCard_bad_le_of_good_ge Q w (hm.trans (Nat.card_mono (Set.toFinite _) (reg_subset_good Q w)))

-- A `Q`-invariant complement splits fixed points componentwise.
omit [Finite E] in
lemma fixed_of_isCompl (Q : Subgroup (E ≃ₗ[ZMod r] E))
    (U W : Submodule (ZMod r) E) (hUW : IsCompl U W)
    (hU : ∀ q ∈ Q, ∀ x ∈ U, q x ∈ U) (hW : ∀ q ∈ Q, ∀ x ∈ W, q x ∈ W)
    {q : E ≃ₗ[ZMod r] E} (hq : q ∈ Q) {x₁ x₂ : E} (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ W)
    (hfix : q (x₁ + x₂) = x₁ + x₂) : q x₁ = x₁ ∧ q x₂ = x₂ := by
  have h1 : q x₁ - x₁ = -(q x₂ - x₂) := by
    have hadd : q x₁ + q x₂ = x₁ + x₂ := by rw [← map_add, hfix]
    rw [eq_neg_iff_add_eq_zero]
    calc (q x₁ - x₁) + (q x₂ - x₂) = (q x₁ + q x₂) - (x₁ + x₂) := by abel
      _ = 0 := by rw [hadd, sub_self]
  have hmemU : q x₁ - x₁ ∈ U := U.sub_mem (hU q hq x₁ hx₁) hx₁
  have hmemW : q x₁ - x₁ ∈ W := by
    rw [h1]; exact W.neg_mem (W.sub_mem (hW q hq x₂ hx₂) hx₂)
  have hzero : q x₁ - x₁ = 0 := by
    have : q x₁ - x₁ ∈ U ⊓ W := ⟨hmemU, hmemW⟩
    rwa [hUW.disjoint.eq_bot, Submodule.mem_bot] at this
  exact ⟨sub_eq_zero.mp hzero, sub_eq_zero.mp (neg_eq_zero.mp (h1.symm.trans hzero))⟩

/-- A `p`-group (`p ≠ r`) acting on `U` of dimension `1` acts trivially if `¬ (p ∣ r - 1)`. -/
lemma dim1_trivial_of_not_dvd {p : ℕ} [Fact p.Prime] (hpr : p ≠ r)
    (Q : Subgroup (E ≃ₗ[ZMod r] E)) (hQp : IsPGroup p Q)
    (L : Submodule (ZMod r) E) (hL_dim : Module.finrank (ZMod r) L = 1)
    (hL_inv : ∀ q ∈ Q, ∀ x ∈ L, q x ∈ L) (hndvd : ¬ p ∣ r - 1) :
    ∀ q ∈ Q, ∀ x ∈ L, q x = x := by
  classical
  have : Finite (L ≃ₗ[ZMod r] L) :=
    Finite.of_injective (fun f : L ≃ₗ[ZMod r] L => (f : L → L))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let φ := restrictHom Q L hL_inv
  have hHp : IsPGroup p φ.range := hQp.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  by_cases hH : φ.range = ⊥
  · intro q hq x hx
    have hmem : φ ⟨q, hq⟩ ∈ φ.range := ⟨⟨q, hq⟩, rfl⟩
    rw [hH, Subgroup.mem_bot] at hmem
    exact congrArg Subtype.val (congrArg (fun f : L ≃ₗ[ZMod r] L => f ⟨x, hx⟩) hmem)
  · exfalso
    exact hndvd (dim1_bound hpr φ.range hHp hH hL_dim 0).1

/-- Any linear map fixing a nonzero vector in a 1D subspace fixes the entire subspace. -/
lemma fix_all_of_fix_ne_zero_dim1 (L : Submodule (ZMod r) E)
    (hL_dim : Module.finrank (ZMod r) L = 1) (q : E ≃ₗ[ZMod r] E)
    {x : E} (hx : x ∈ L) (hx0 : x ≠ 0) (hfix : q x = x) :
    ∀ y ∈ L, q y = y := by
  have hspan : Submodule.span (ZMod r) ({⟨x, hx⟩} : Set L) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hL_dim, finrank_span_singleton]
    exact fun h => hx0 (congrArg Subtype.val h)
  intro y hy
  have hmem : (⟨y, hy⟩ : L) ∈ Submodule.span (ZMod r) ({⟨x, hx⟩} : Set L) := by
    rw [hspan]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hyc : y = c • x := (congrArg Subtype.val hc).symm
  rw [hyc, map_smul, hfix]

-- If `IsCompl U W` and `q` fixes all of `U` and all of `W`, then `q = 1`.
omit [Finite E] in
lemma eq_one_of_fix_isCompl (U W : Submodule (ZMod r) E) (hUW : IsCompl U W)
    (q : E ≃ₗ[ZMod r] E) (hU : ∀ x ∈ U, q x = x) (hW : ∀ x ∈ W, q x = x) : q = 1 := by
  ext y
  have hy : y ∈ U ⊔ W := by rw [hUW.codisjoint.eq_top]; trivial
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add, hU u hu, hW w hw]; rfl

/-- Cardinality of `E` is `r ^ finrank E`. -/
lemma natCard_eq_pow_finrank_top : Nat.card E = r ^ Module.finrank (ZMod r) E := by
  classical
  let : Fintype E := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod r) (V := E), ZMod.card]

/-- Bounds for an abelian `p`-group (`p ≠ r`) on `dim E = 2`. -/
lemma abelian_dim2_bound {p : ℕ} [Fact p.Prime] (hpr : p ≠ r)
    (Q : Subgroup (E ≃ₗ[ZMod r] E)) (hQp : IsPGroup p Q) (hQne : Q ≠ ⊥)
    (hAb : ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a)
    (hdim : Module.finrank (ZMod r) E = 2) (w : E) :
    (p ∣ r - 1 ∧ Nat.card (Bad Q w) ≤ 2 * r - 1) ∨
    (¬ p ∣ r - 1 ∧ p ∣ r + 1 ∧ Nat.card (Bad Q w) ≤ 1) := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod r] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod r] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  have : Fintype Q := Fintype.ofFinite Q
  have hE_ne : (⊤ : Submodule (ZMod r) E) ≠ ⊥ := by
    intro h; have := congrArg (fun M : Submodule (ZMod r) E => Module.finrank (ZMod r) M) h
    rw [finrank_top, finrank_bot, hdim] at this; omega
  obtain ⟨U, _, hUne, hUinv, hUirred⟩ := exists_irred_submodule Q ⊤ hE_ne (fun _ _ _ _ => trivial)
  have hU_dim_le : Module.finrank (ZMod r) U ≤ 2 := by
    rw [← hdim]; exact Submodule.finrank_le U
  have hU_dim_pos : 0 < Module.finrank (ZMod r) U := by
    by_contra h0
    exact hUne (Submodule.finrank_eq_zero.mp (by omega))
  by_cases hU2 : Module.finrank (ZMod r) U = 2
  · -- E is Q-irreducible
    have hUtop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    have hnt : ∃ q ∈ Q, ∃ x ∈ U, q x ≠ x := by
      by_contra hall; push Not at hall
      apply hQne; rw [Subgroup.eq_bot_iff_forall]
      intro q hq; ext x; exact hall q hq x (hUtop.symm ▸ trivial)
    have hdvd2 : p ∣ r ^ 2 - 1 := by
      have h := abelian_irred_prime_dvd_card_sub_one Q hQp hAb U hUinv hUirred hnt
      rw [natCard_eq_pow_finrank_zmod, hU2] at h; exact h
    have hbad1 : Nat.card (Bad Q w) ≤ 1 := by
      have hsub : Bad Q w ⊆ ({0} : Set E) := by
        intro x hx; by_contra hx0; apply hx; apply reg_subset_good
        intro u hu hux
        have hall := abelian_irred_fixed_eq_bot_or_top Q hAb U hUinv hUirred hu
          (hUtop.symm ▸ trivial) hx0 hux
        ext y; exact hall y (hUtop.symm ▸ trivial)
      simpa using Nat.card_mono (Set.toFinite _) hsub
    by_cases hp1 : p ∣ r - 1
    · left; refine ⟨hp1, hbad1.trans ?_⟩
      have hr2 : 2 ≤ r := (Fact.out : r.Prime).two_le; omega
    · right
      have hr1 : 1 ≤ r := (Fact.out : r.Prime).one_le
      have hfac : r ^ 2 - 1 = (r - 1) * (r + 1) := by
        zify [hr1, (by nlinarith : 1 ≤ r ^ 2)]; ring
      rw [hfac] at hdvd2
      have hp_plus : p ∣ r + 1 := ((Fact.out : p.Prime).dvd_mul.mp hdvd2).resolve_left hp1
      exact ⟨hp1, hp_plus, hbad1⟩
  · -- dim U = 1, E = U ⊕ W with dim W = 1
    have hU1 : Module.finrank (ZMod r) U = 1 := by omega
    obtain ⟨W, hUW, hWinv⟩ := exists_invariant_compl Q (card_ne_zero_zmod hpr Q hQp) U hUinv
    have hW1 : Module.finrank (ZMod r) W = 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq U W
      rw [hUW.codisjoint.eq_top, hUW.disjoint.eq_bot, finrank_top, finrank_bot, hdim, hU1] at h
      omega
    have hp1 : p ∣ r - 1 := by
      by_contra hndvd
      have htrivU := dim1_trivial_of_not_dvd hpr Q hQp U hU1 hUinv hndvd
      have htrivW := dim1_trivial_of_not_dvd hpr Q hQp W hW1 hWinv hndvd
      apply hQne; rw [Subgroup.eq_bot_iff_forall]
      intro q hq; exact eq_one_of_fix_isCompl U W hUW q (htrivU q hq) (htrivW q hq)
    left
    refine ⟨hp1, ?_⟩
    -- Inject {u : U // u ≠ 0} × {v : W // v ≠ 0} into Reg Q
    let f : {u : U // u ≠ 0} × {v : W // v ≠ 0} → Reg Q := fun ⟨u, v⟩ =>
      ⟨u.1.1 + v.1.1, fun q hq hfix => by
        obtain ⟨h1, h2⟩ := fixed_of_isCompl Q U W hUW hUinv hWinv hq u.1.2 v.1.2 hfix
        exact eq_one_of_fix_isCompl U W hUW q
          (fix_all_of_fix_ne_zero_dim1 U hU1 q u.1.2 (fun h => u.2 (Subtype.ext h)) h1)
          (fix_all_of_fix_ne_zero_dim1 W hW1 q v.1.2 (fun h => v.2 (Subtype.ext h)) h2)⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨⟨u₁, hu₁⟩, hu₁0⟩, ⟨⟨v₁, hv₁⟩, hv₁0⟩⟩ ⟨⟨⟨u₂, hu₂⟩, hu₂0⟩, ⟨⟨v₂, hv₂⟩, hv₂0⟩⟩ heq
      have hadd : u₁ + v₁ = u₂ + v₂ := congrArg Subtype.val heq
      have hsub : u₁ - u₂ = v₂ - v₁ := by
        rw [sub_eq_sub_iff_add_eq_add]; rw [add_comm v₂]; exact hadd
      have h0 : u₁ - u₂ = 0 := by
        have : u₁ - u₂ ∈ U ⊓ W := ⟨U.sub_mem hu₁ hu₂, hsub.symm ▸ W.sub_mem hv₂ hv₁⟩
        rwa [hUW.disjoint.eq_bot, Submodule.mem_bot] at this
      have hu : u₁ = u₂ := sub_eq_zero.mp h0
      have hv : v₁ = v₂ := (sub_eq_zero.mp (hsub.symm.trans h0)).symm
      subst hu; subst hv; rfl
    have hreg : (r - 1) ^ 2 ≤ Nat.card (Reg Q) := by
      have hle := Nat.card_le_card_of_injective f hf_inj
      have hU0 : Fintype.card {u : U // u ≠ 0} = r - 1 := by
        rw [card_ne_zero_eq]
        have := natCard_eq_pow_finrank_zmod U
        rw [Nat.card_eq_fintype_card, hU1, pow_one] at this; omega
      have hW0 : Fintype.card {v : W // v ≠ 0} = r - 1 := by
        rw [card_ne_zero_eq]
        have := natCard_eq_pow_finrank_zmod W
        rw [Nat.card_eq_fintype_card, hW1, pow_one] at this; omega
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, hU0, hW0, ← sq] at hle
      exact hle
    have hbad := natCard_bad_le_of_reg_ge Q w hreg
    rw [natCard_eq_pow_finrank_top (r := r) (E := E), hdim] at hbad
    have hr1 : 1 ≤ r := (Fact.out : r.Prime).one_le
    have hle_sq : (r - 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (Nat.sub_le r 1) 2
    have hcalc : r ^ 2 - (r - 1) ^ 2 = 2 * r - 1 := by
      zify [hr1, hle_sq, (by omega : 1 ≤ 2 * r)]; ring
    omega

/-- Bounds for an abelian `p`-group (`p ≠ r`) on `dim E = 3`. -/
lemma abelian_dim3_bound {p : ℕ} [Fact p.Prime] (hpr : p ≠ r)
    (Q : Subgroup (E ≃ₗ[ZMod r] E)) (hQp : IsPGroup p Q) (hQne : Q ≠ ⊥)
    (hAb : ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a)
    (hdim : Module.finrank (ZMod r) E = 3) (w : E) :
    (p ∣ r - 1 ∧ Nat.card (Bad Q w) ≤ 3 * r ^ 2 - 3 * r + 1) ∨
    (¬ p ∣ r - 1 ∧ p ∣ r + 1 ∧ Nat.card (Bad Q w) ≤ r) ∨
    (¬ p ∣ r - 1 ∧ ¬ p ∣ r + 1 ∧ p ∣ r ^ 2 + r + 1 ∧ Nat.card (Bad Q w) ≤ 1) := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod r] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod r] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  have : Fintype Q := Fintype.ofFinite Q
  have hr1 : 1 ≤ r := (Fact.out : r.Prime).one_le
  have hr2 : 2 ≤ r := (Fact.out : r.Prime).two_le
  have hE_ne : (⊤ : Submodule (ZMod r) E) ≠ ⊥ := by
    intro h; have := congrArg (fun M : Submodule (ZMod r) E => Module.finrank (ZMod r) M) h
    rw [finrank_top, finrank_bot, hdim] at this; omega
  obtain ⟨U, _, hUne, hUinv, hUirred⟩ := exists_irred_submodule Q ⊤ hE_ne (fun _ _ _ _ => trivial)
  have hU_dim_le : Module.finrank (ZMod r) U ≤ 3 := by
    rw [← hdim]; exact Submodule.finrank_le U
  have hU_dim_pos : 0 < Module.finrank (ZMod r) U := by
    by_contra h0; exact hUne (Submodule.finrank_eq_zero.mp (by omega))
  by_cases hU3 : Module.finrank (ZMod r) U = 3
  · -- E is Q-irreducible
    have hUtop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    have hnt : ∃ q ∈ Q, ∃ x ∈ U, q x ≠ x := by
      by_contra hall; push Not at hall
      apply hQne; rw [Subgroup.eq_bot_iff_forall]
      intro q hq; ext x; exact hall q hq x (hUtop.symm ▸ trivial)
    have hdvd3 : p ∣ r ^ 3 - 1 := by
      have h := abelian_irred_prime_dvd_card_sub_one Q hQp hAb U hUinv hUirred hnt
      rw [natCard_eq_pow_finrank_zmod, hU3] at h; exact h
    have hbad1 : Nat.card (Bad Q w) ≤ 1 := by
      have hsub : Bad Q w ⊆ ({0} : Set E) := by
        intro x hx; by_contra hx0; apply hx; apply reg_subset_good
        intro u hu hux
        have hall := abelian_irred_fixed_eq_bot_or_top Q hAb U hUinv hUirred hu
          (hUtop.symm ▸ trivial) hx0 hux
        ext y; exact hall y (hUtop.symm ▸ trivial)
      simpa using Nat.card_mono (Set.toFinite _) hsub
    by_cases hp1 : p ∣ r - 1
    · left; refine ⟨hp1, hbad1.trans ?_⟩
      have h1 : 3 * r ≤ 3 * r ^ 2 := by nlinarith
      omega
    · have h1r3 : 1 ≤ r ^ 3 := one_le_pow₀ hr1
      have hfac : r ^ 3 - 1 = (r - 1) * (r ^ 2 + r + 1) := by
        zify [hr1, h1r3]; ring
      rw [hfac] at hdvd3
      have hpq : p ∣ r ^ 2 + r + 1 := ((Fact.out : p.Prime).dvd_mul.mp hdvd3).resolve_left hp1
      by_cases hp_plus : p ∣ r + 1
      · right; left; exact ⟨hp1, hp_plus, hbad1.trans (by omega)⟩
      · right; right; exact ⟨hp1, hp_plus, hpq, hbad1⟩
  · -- E = U ⊕ W is reducible, so there is a 1D invariant L and a 2D invariant M with IsCompl L M
    obtain ⟨W, hUW, hWinv⟩ := exists_invariant_compl Q (card_ne_zero_zmod hpr Q hQp) U hUinv
    have hUW_dim : Module.finrank (ZMod r) U + Module.finrank (ZMod r) W = 3 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq U W
      rw [hUW.codisjoint.eq_top, hUW.disjoint.eq_bot, finrank_top, finrank_bot, hdim] at h
      omega
    have hsplit : ∃ L M : Submodule (ZMod r) E, IsCompl L M ∧
        Module.finrank (ZMod r) L = 1 ∧ Module.finrank (ZMod r) M = 2 ∧
        (∀ q ∈ Q, ∀ x ∈ L, q x ∈ L) ∧ (∀ q ∈ Q, ∀ x ∈ M, q x ∈ M) := by
      by_cases hU1 : Module.finrank (ZMod r) U = 1
      · exact ⟨U, W, hUW, hU1, by omega, hUinv, hWinv⟩
      · exact ⟨W, U, hUW.symm, by omega, by omega, hWinv, hUinv⟩
    obtain ⟨L, M, hLM, hL1, hM2, hLinv, hMinv⟩ := hsplit
    have hM_ne : M ≠ ⊥ := by
      intro h; have := congrArg (fun N : Submodule (ZMod r) E => Module.finrank (ZMod r) N) h
      rw [finrank_bot, hM2] at this; omega
    obtain ⟨M₁, hM₁M, hM₁ne, hM₁inv, hM₁irred⟩ := exists_irred_submodule Q M hM_ne hMinv
    have hM₁_le : Module.finrank (ZMod r) M₁ ≤ 2 := by
      rw [← hM2]; exact Submodule.finrank_mono hM₁M
    have hM₁_pos : 0 < Module.finrank (ZMod r) M₁ := by
      by_contra h0; exact hM₁ne (Submodule.finrank_eq_zero.mp (by omega))
    by_cases hM_irred : Module.finrank (ZMod r) M₁ = 2
    · -- 1 + 2 decomposition: L (dim 1) ⊕ M (dim 2, Q-irreducible)
      have hM₁eq : M₁ = M := Submodule.eq_of_le_of_finrank_eq hM₁M (by omega)
      subst hM₁eq
      by_cases hp1 : p ∣ r - 1
      · left
        refine ⟨hp1, ?_⟩
        let f : {u : L // u ≠ 0} × {v : M₁ // v ≠ 0} → Reg Q := fun ⟨u, v⟩ =>
          ⟨u.1.1 + v.1.1, fun q hq hfix => by
            obtain ⟨h1, h2⟩ := fixed_of_isCompl Q L M₁ hLM hLinv hMinv hq u.1.2 v.1.2 hfix
            exact eq_one_of_fix_isCompl L M₁ hLM q
              (fix_all_of_fix_ne_zero_dim1 L hL1 q u.1.2 (fun h => u.2 (Subtype.ext h)) h1)
              (abelian_irred_fixed_eq_bot_or_top Q hAb M₁ hMinv hM₁irred hq v.1.2
                (fun h => v.2 (Subtype.ext h)) h2)⟩
        have hf_inj : Function.Injective f := by
          rintro ⟨⟨⟨u₁, hu₁⟩, _⟩, ⟨⟨v₁, hv₁⟩, _⟩⟩ ⟨⟨⟨u₂, hu₂⟩, _⟩, ⟨⟨v₂, hv₂⟩, _⟩⟩ heq
          have hadd : u₁ + v₁ = u₂ + v₂ := congrArg Subtype.val heq
          have hsub : u₁ - u₂ = v₂ - v₁ := by
            rw [sub_eq_sub_iff_add_eq_add, add_comm v₂]; exact hadd
          have h0 : u₁ - u₂ = 0 := by
            have : u₁ - u₂ ∈ L ⊓ M₁ := ⟨L.sub_mem hu₁ hu₂, hsub.symm ▸ M₁.sub_mem hv₂ hv₁⟩
            rwa [hLM.disjoint.eq_bot, Submodule.mem_bot] at this
          have hu : u₁ = u₂ := sub_eq_zero.mp h0
          have hv : v₁ = v₂ := (sub_eq_zero.mp (hsub.symm.trans h0)).symm
          subst hu; subst hv; rfl
        have hreg : (r - 1) * (r ^ 2 - 1) ≤ Nat.card (Reg Q) := by
          have hle := Nat.card_le_card_of_injective f hf_inj
          have hL0 : Fintype.card {u : L // u ≠ 0} = r - 1 := by
            rw [card_ne_zero_eq]
            have := natCard_eq_pow_finrank_zmod L
            rw [Nat.card_eq_fintype_card, hL1, pow_one] at this; omega
          have hM0 : Fintype.card {v : M₁ // v ≠ 0} = r ^ 2 - 1 := by
            rw [card_ne_zero_eq]
            have := natCard_eq_pow_finrank_zmod M₁
            rw [Nat.card_eq_fintype_card, hM2] at this; omega
          rw [Nat.card_eq_fintype_card, Fintype.card_prod, hL0, hM0] at hle
          exact hle
        have hbad := natCard_bad_le_of_reg_ge Q w hreg
        rw [natCard_eq_pow_finrank_top (r := r) (E := E), hdim] at hbad
        have h1r2 : 1 ≤ r ^ 2 := one_le_pow₀ hr1
        have hprod_le : (r - 1) * (r ^ 2 - 1) ≤ r ^ 3 := by
          calc (r - 1) * (r ^ 2 - 1) ≤ r * r ^ 2 := Nat.mul_le_mul (Nat.sub_le r 1) (Nat.sub_le _ 1)
            _ = r ^ 3 := by ring
        have h3le : 3 * r ≤ 3 * r ^ 2 := by nlinarith
        have hcalc : r ^ 3 - (r - 1) * (r ^ 2 - 1) ≤ 3 * r ^ 2 - 3 * r + 1 := by
          zify [hr1, h1r2, hprod_le, h3le]; nlinarith
        omega
      · -- ¬ p ∣ r - 1, so Q acts trivially on L and nontrivially on M₁
        have htrivL := dim1_trivial_of_not_dvd hpr Q hQp L hL1 hLinv hp1
        have hntM : ∃ q ∈ Q, ∃ x ∈ M₁, q x ≠ x := by
          by_contra hall; push Not at hall
          apply hQne; rw [Subgroup.eq_bot_iff_forall]
          intro q hq; exact eq_one_of_fix_isCompl L M₁ hLM q (htrivL q hq) (hall q hq)
        have hdvd2 : p ∣ r ^ 2 - 1 := by
          have h := abelian_irred_prime_dvd_card_sub_one Q hQp hAb M₁ hMinv hM₁irred hntM
          rw [natCard_eq_pow_finrank_zmod, hM2] at h; exact h
        have hfac : r ^ 2 - 1 = (r - 1) * (r + 1) := by
          zify [hr1, (by nlinarith : 1 ≤ r ^ 2)]; ring
        rw [hfac] at hdvd2
        have hp_plus : p ∣ r + 1 := ((Fact.out : p.Prime).dvd_mul.mp hdvd2).resolve_left hp1
        right; left
        refine ⟨hp1, hp_plus, ?_⟩
        let f : L × {v : M₁ // v ≠ 0} → Reg Q := fun ⟨u, v⟩ =>
          ⟨u.1 + v.1.1, fun q hq hfix => by
            obtain ⟨_, h2⟩ := fixed_of_isCompl Q L M₁ hLM hLinv hMinv hq u.2 v.1.2 hfix
            exact eq_one_of_fix_isCompl L M₁ hLM q (htrivL q hq)
              (abelian_irred_fixed_eq_bot_or_top Q hAb M₁ hMinv hM₁irred hq v.1.2
                (fun h => v.2 (Subtype.ext h)) h2)⟩
        have hf_inj : Function.Injective f := by
          rintro ⟨⟨u₁, hu₁⟩, ⟨⟨v₁, hv₁⟩, _⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨⟨v₂, hv₂⟩, _⟩⟩ heq
          have hadd : u₁ + v₁ = u₂ + v₂ := congrArg Subtype.val heq
          have hsub : u₁ - u₂ = v₂ - v₁ := by
            rw [sub_eq_sub_iff_add_eq_add, add_comm v₂]; exact hadd
          have h0 : u₁ - u₂ = 0 := by
            have : u₁ - u₂ ∈ L ⊓ M₁ := ⟨L.sub_mem hu₁ hu₂, hsub.symm ▸ M₁.sub_mem hv₂ hv₁⟩
            rwa [hLM.disjoint.eq_bot, Submodule.mem_bot] at this
          have hu : u₁ = u₂ := sub_eq_zero.mp h0
          have hv : v₁ = v₂ := (sub_eq_zero.mp (hsub.symm.trans h0)).symm
          subst hu; subst hv; rfl
        have hreg : r * (r ^ 2 - 1) ≤ Nat.card (Reg Q) := by
          have hle := Nat.card_le_card_of_injective f hf_inj
          have hLc : Fintype.card L = r := by
            have := natCard_eq_pow_finrank_zmod L
            rw [Nat.card_eq_fintype_card, hL1, pow_one] at this; exact this
          have hM0 : Fintype.card {v : M₁ // v ≠ 0} = r ^ 2 - 1 := by
            rw [card_ne_zero_eq]
            have := natCard_eq_pow_finrank_zmod M₁
            rw [Nat.card_eq_fintype_card, hM2] at this; omega
          rw [Nat.card_eq_fintype_card, Fintype.card_prod, hLc, hM0] at hle
          exact hle
        have hbad := natCard_bad_le_of_reg_ge Q w hreg
        rw [natCard_eq_pow_finrank_top (r := r) (E := E), hdim] at hbad
        have h1r2 : 1 ≤ r ^ 2 := one_le_pow₀ hr1
        have hprod_le : r * (r ^ 2 - 1) ≤ r ^ 3 := by
          calc r * (r ^ 2 - 1) ≤ r * r ^ 2 := Nat.mul_le_mul_left r (Nat.sub_le _ 1)
            _ = r ^ 3 := by ring
        have hcalc : r ^ 3 - r * (r ^ 2 - 1) = r := by
          zify [h1r2, hprod_le]; ring
        omega
    · -- 1 + 1 + 1 decomposition: L ⊕ M₁ ⊕ M₂
      have hM₁1 : Module.finrank (ZMod r) M₁ = 1 := by omega
      -- Find a Q-invariant complement of M₁ inside M
      obtain ⟨C, hC, hCinv⟩ := exists_invariant_compl Q (card_ne_zero_zmod hpr Q hQp) M₁ hM₁inv
      let M₂ : Submodule (ZMod r) E := M ⊓ C
      have hM₂inv : ∀ q ∈ Q, ∀ x ∈ M₂, q x ∈ M₂ := fun q hq x hx =>
        ⟨hMinv q hq x hx.1, hCinv q hq x hx.2⟩
      have hM₁M₂_disj : M₁ ⊓ M₂ = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro x ⟨h1, _, h2⟩
        have : x ∈ M₁ ⊓ C := ⟨h1, h2⟩
        rwa [hC.disjoint.eq_bot, Submodule.mem_bot] at this
      have hM₁M₂_sup : M₁ ⊔ M₂ = M := by
        apply le_antisymm (sup_le hM₁M inf_le_left)
        intro x hxM
        have hx : x ∈ M₁ ⊔ C := by rw [hC.codisjoint.eq_top]; trivial
        obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
        have hcM : c ∈ M := by
          have := M.sub_mem hxM (hM₁M hu)
          simpa using this
        exact Submodule.add_mem_sup hu ⟨hcM, hc⟩
      have hM₂1 : Module.finrank (ZMod r) M₂ = 1 := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq M₁ M₂
        rw [hM₁M₂_sup, hM₁M₂_disj, finrank_bot, hM2, hM₁1] at h; omega
      have hp1 : p ∣ r - 1 := by
        by_contra hndvd
        have h1 := dim1_trivial_of_not_dvd hpr Q hQp L hL1 hLinv hndvd
        have h2 := dim1_trivial_of_not_dvd hpr Q hQp M₁ hM₁1 hM₁inv hndvd
        have h3 := dim1_trivial_of_not_dvd hpr Q hQp M₂ hM₂1 hM₂inv hndvd
        apply hQne; rw [Subgroup.eq_bot_iff_forall]
        intro q hq
        refine eq_one_of_fix_isCompl L M hLM q (h1 q hq) (fun y hy => ?_)
        rw [← hM₁M₂_sup] at hy
        obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
        rw [map_add, h2 q hq u hu, h3 q hq v hv]
      left
      refine ⟨hp1, ?_⟩
      let f : {u : L // u ≠ 0} × {v : M₁ // v ≠ 0} × {z : M₂ // z ≠ 0} → Reg Q :=
        fun ⟨u, v, z⟩ =>
        ⟨u.1.1 + (v.1.1 + z.1.1), fun q hq hfix => by
          have hvzM : v.1.1 + z.1.1 ∈ M := by
            rw [← hM₁M₂_sup]; exact Submodule.add_mem_sup v.1.2 z.1.2
          obtain ⟨h1, h23⟩ := fixed_of_isCompl Q L M hLM hLinv hMinv hq u.1.2 hvzM hfix
          have hsub : q v.1.1 - v.1.1 = -(q z.1.1 - z.1.1) := by
            have hadd : q v.1.1 + q z.1.1 = v.1.1 + z.1.1 := by rw [← map_add, h23]
            rw [eq_neg_iff_add_eq_zero]
            calc (q v.1.1 - v.1.1) + (q z.1.1 - z.1.1) = (q v.1.1 + q z.1.1) - (v.1.1 + z.1.1) := by abel
              _ = 0 := by rw [hadd, sub_self]
          have h0 : q v.1.1 - v.1.1 = 0 := by
            have : q v.1.1 - v.1.1 ∈ M₁ ⊓ M₂ :=
              ⟨M₁.sub_mem (hM₁inv q hq v.1.1 v.1.2) v.1.2,
               hsub.symm ▸ M₂.neg_mem (M₂.sub_mem (hM₂inv q hq z.1.1 z.1.2) z.1.2)⟩
            rwa [hM₁M₂_disj, Submodule.mem_bot] at this
          have h2 : q v.1.1 = v.1.1 := sub_eq_zero.mp h0
          have h3 : q z.1.1 = z.1.1 := sub_eq_zero.mp (neg_eq_zero.mp (hsub.symm.trans h0))
          refine eq_one_of_fix_isCompl L M hLM q
            (fix_all_of_fix_ne_zero_dim1 L hL1 q u.1.2 (fun h => u.2 (Subtype.ext h)) h1)
            (fun y hy => ?_)
          rw [← hM₁M₂_sup] at hy
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
          rw [map_add,
            fix_all_of_fix_ne_zero_dim1 M₁ hM₁1 q v.1.2 (fun h => v.2 (Subtype.ext h)) h2 a ha,
            fix_all_of_fix_ne_zero_dim1 M₂ hM₂1 q z.1.2 (fun h => z.2 (Subtype.ext h)) h3 b hb]⟩
      have hf_inj : Function.Injective f := by
        rintro ⟨⟨⟨u₁, hu₁⟩, _⟩, ⟨⟨v₁, hv₁⟩, _⟩, ⟨⟨z₁, hz₁⟩, _⟩⟩
               ⟨⟨⟨u₂, hu₂⟩, _⟩, ⟨⟨v₂, hv₂⟩, _⟩, ⟨⟨z₂, hz₂⟩, _⟩⟩ heq
        have hadd : u₁ + (v₁ + z₁) = u₂ + (v₂ + z₂) := congrArg Subtype.val heq
        have hM1 : v₁ + z₁ ∈ M := by rw [← hM₁M₂_sup]; exact Submodule.add_mem_sup hv₁ hz₁
        have hM2' : v₂ + z₂ ∈ M := by rw [← hM₁M₂_sup]; exact Submodule.add_mem_sup hv₂ hz₂
        have hsub : u₁ - u₂ = (v₂ + z₂) - (v₁ + z₁) := by
          rw [sub_eq_sub_iff_add_eq_add, add_comm (v₂ + z₂)]; exact hadd
        have h0 : u₁ - u₂ = 0 := by
          have : u₁ - u₂ ∈ L ⊓ M := ⟨L.sub_mem hu₁ hu₂, hsub.symm ▸ M.sub_mem hM2' hM1⟩
          rwa [hLM.disjoint.eq_bot, Submodule.mem_bot] at this
        have hu : u₁ = u₂ := sub_eq_zero.mp h0
        have hvz : v₁ + z₁ = v₂ + z₂ := (sub_eq_zero.mp (hsub.symm.trans h0)).symm
        have hsub2 : v₁ - v₂ = z₂ - z₁ := by
          rw [sub_eq_sub_iff_add_eq_add, add_comm z₂]; exact hvz
        have h02 : v₁ - v₂ = 0 := by
          have : v₁ - v₂ ∈ M₁ ⊓ M₂ := ⟨M₁.sub_mem hv₁ hv₂, hsub2.symm ▸ M₂.sub_mem hz₂ hz₁⟩
          rwa [hM₁M₂_disj, Submodule.mem_bot] at this
        have hv : v₁ = v₂ := sub_eq_zero.mp h02
        have hz : z₁ = z₂ := (sub_eq_zero.mp (hsub2.symm.trans h02)).symm
        subst hu; subst hv; subst hz; rfl
      have hreg : (r - 1) ^ 3 ≤ Nat.card (Reg Q) := by
        have hle := Nat.card_le_card_of_injective f hf_inj
        have hL0 : Fintype.card {u : L // u ≠ 0} = r - 1 := by
          rw [card_ne_zero_eq]
          have := natCard_eq_pow_finrank_zmod L
          rw [Nat.card_eq_fintype_card, hL1, pow_one] at this; omega
        have hM10 : Fintype.card {v : M₁ // v ≠ 0} = r - 1 := by
          rw [card_ne_zero_eq]
          have := natCard_eq_pow_finrank_zmod M₁
          rw [Nat.card_eq_fintype_card, hM₁1, pow_one] at this; omega
        have hM20 : Fintype.card {z : M₂ // z ≠ 0} = r - 1 := by
          rw [card_ne_zero_eq]
          have := natCard_eq_pow_finrank_zmod M₂
          rw [Nat.card_eq_fintype_card, hM₂1, pow_one] at this; omega
        rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, hL0, hM10, hM20] at hle
        have hpow : (r - 1) * ((r - 1) * (r - 1)) = (r - 1) ^ 3 := by ring
        rwa [hpow] at hle
      have hbad := natCard_bad_le_of_reg_ge Q w hreg
      rw [natCard_eq_pow_finrank_top (r := r) (E := E), hdim] at hbad
      have hcube_le : (r - 1) ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left (Nat.sub_le r 1) 3
      have h3le : 3 * r ≤ 3 * r ^ 2 := by nlinarith
      have hcalc : r ^ 3 - (r - 1) ^ 3 = 3 * r ^ 2 - 3 * r + 1 := by
        zify [hr1, hcube_le, h3le]; ring
      omega

end AbelianBounds

section IrredDichotomy

variable {r : ℕ} [Fact r.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod r) E] [Finite E]

-- Distinct simultaneous eigenspaces of a family of linear maps are linearly independent:
-- if a sum of vectors from distinct eigenspaces vanishes, every term vanishes.
omit [Finite E] in
lemma sum_eigenspaces_eq_zero {α : Type*} (act : α → (E ≃ₗ[ZMod r] E)) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (χ : ι → α → ZMod r) (v : ι → E)
    (hχ_inj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ a : α, χ i a ≠ χ j a)
    (heig : ∀ i ∈ s, ∀ a : α, act a (v i) = χ i a • v i)
    (hsum : ∑ i ∈ s, v i = 0) : ∀ i ∈ s, v i = 0 := by
  induction s using Finset.induction_on generalizing v with
  | empty => intro i hi; exact absurd hi (Finset.notMem_empty i)
  | insert k s hk ih =>
    intro i hi
    have hkill : ∀ a : α, ∑ j ∈ s, (χ j a - χ k a) • v j = 0 := by
      intro a
      have h1 : act a (∑ j ∈ insert k s, v j) = 0 := by rw [hsum, map_zero]
      rw [map_sum, Finset.sum_insert hk] at h1
      have h2 : χ k a • (∑ j ∈ insert k s, v j) = 0 := by rw [hsum, smul_zero]
      rw [Finset.sum_insert hk, smul_add, Finset.smul_sum] at h2
      have hsub := congrArg₂ (· - ·) h1 h2
      simp only [sub_zero, heig k (Finset.mem_insert_self k s) a, add_sub_add_left_eq_sub,
        ← Finset.sum_sub_distrib] at hsub
      rw [← hsub]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [heig j (Finset.mem_insert_of_mem hj) a, sub_smul]
    have hs_zero : ∀ j ∈ s, v j = 0 := by
      intro j hj
      obtain ⟨a, ha⟩ := hχ_inj j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_self k s)
        (fun h => hk (h ▸ hj))
      have hterm := ih (fun i₁ => (χ i₁ a - χ k a) • v i₁)
        (fun i₁ hi₁ i₂ hi₂ hne => hχ_inj i₁ (Finset.mem_insert_of_mem hi₁)
          i₂ (Finset.mem_insert_of_mem hi₂) hne)
        (fun i₁ hi₁ b => by
          rw [map_smul, heig i₁ (Finset.mem_insert_of_mem hi₁) b, smul_comm])
        (hkill a) j hj
      exact (smul_eq_zero.mp hterm).resolve_left (sub_ne_zero.mpr ha)
    rcases Finset.mem_insert.mp hi with rfl | his
    · rw [Finset.sum_insert hk, Finset.sum_eq_zero hs_zero, add_zero] at hsum
      exact hsum
    · exact hs_zero i his

/-- If `E` is `A`-irreducible with `A` abelian normal and self-centralizing in a `p`-group `Q`,
then `K = (ZMod r)[A] ⊆ End(E)` is a finite field isomorphic to `E` as a `(ZMod r)`-module,
and `|Q : A|` divides `finrank E` (and is a power of `p`). -/
lemma irred_abelian_normal_index_dvd {p : ℕ} [Fact p.Prime]
    (Q : Subgroup (E ≃ₗ[ZMod r] E)) (hQp : IsPGroup p Q)
    (A : Subgroup Q) (hA_norm : A.Normal)
    (hA_ab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hA_self : ∀ q : Q, (∀ a ∈ A, q * a = a * q) → q ∈ A)
    (hA_irred : ∀ U : Submodule (ZMod r) E,
      (∀ a ∈ A, ∀ x ∈ U, a.1 x ∈ U) → U = ⊥ ∨ U = ⊤)
    (hdim_pos : 0 < Module.finrank (ZMod r) E) :
    ∃ d : ℕ, d ∣ Module.finrank (ZMod r) E ∧
      IsPGroup p (Q ⧸ A) ∧ Nat.card (Q ⧸ A) = d := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod r] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod r] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype Q := Fintype.ofFinite Q
  let S : Set (Module.End (ZMod r) E) := (fun a : A => a.1.1.toLinearMap) '' Set.univ
  let K := Algebra.adjoin (ZMod r) S
  have hcomm_A : ∀ f ∈ K, ∀ a ∈ A, f * a.1.toLinearMap = a.1.toLinearMap * f := by
    intro f hf a ha
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨⟨b, hb⟩, _, rfl⟩
      ext x
      have h := congrArg (fun g : Q => g.1 x) (hA_ab b hb a ha)
      simpa [Module.End.mul_apply] using h
    · intro c; ext x; simp [Algebra.algebraMap_eq_smul_one]
    · intro x y _ _ hx hy
      rw [add_mul, mul_add, hx, hy]
    · intro x y _ _ hx hy
      rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  have hK_comm : ∀ f ∈ K, ∀ g ∈ K, f * g = g * f := by
    intro f hf g hg
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨⟨a, ha⟩, _, rfl⟩
      exact hcomm_A f hf a ha
    · intro c; ext x; simp [Algebra.algebraMap_eq_smul_one]
    · intro x y _ _ hx hy
      rw [mul_add, add_mul, hx, hy]
    · intro x y _ _ hx hy
      rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
  have hK_inj : ∀ f : K, f ≠ 0 → Function.Injective f.1 := by
    intro f hf
    rw [← LinearMap.ker_eq_bot]
    have hker_inv : ∀ a ∈ A, ∀ x ∈ LinearMap.ker f.1, a.1 x ∈ LinearMap.ker f.1 := by
      intro a ha x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have h := congrArg (fun g : Module.End (ZMod r) E => g x) (hcomm_A f.1 f.2 a ha)
      simp only [Module.End.mul_apply, LinearEquiv.coe_toLinearMap] at h
      rw [h, hx, map_zero]
    rcases hA_irred (LinearMap.ker f.1) hker_inv with hbot | htop
    · exact hbot
    · exfalso; apply hf; apply Subtype.ext; ext x
      have hx : x ∈ LinearMap.ker f.1 := htop.symm ▸ trivial
      exact hx
  have : Finite K := Finite.of_injective (fun f : K => (f.1 : E → E))
    (fun f g h => Subtype.ext (LinearMap.ext (congrFun h)))
  let : Fintype K := Fintype.ofFinite K
  have hK_nt : Nontrivial K := by
    have hE_nt : Nontrivial E := Module.nontrivial_of_finrank_pos hdim_pos
    refine ⟨⟨1, 0, fun h => ?_⟩⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have h1 := congrArg (fun f : K => f.1 v) h
    exact hv h1
  -- Show K ≃ₗ[ZMod r] E via evaluation at a nonzero vector v₀ ∈ E
  have hE_nt : Nontrivial E := Module.nontrivial_of_finrank_pos hdim_pos
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let ev : K →ₗ[ZMod r] E :=
    { toFun := fun f => f.1 v₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev_inj : Function.Injective ev := by
    intro f g h
    by_contra hne
    have hsub : (f - g).1 v₀ = 0 := by
      change f.1 v₀ - g.1 v₀ = 0; exact sub_eq_zero.mpr h
    exact hv₀ (hK_inj (f - g) (sub_ne_zero.mpr hne) (hsub.trans (map_zero _).symm))
  have hev_surj : Function.Surjective ev := by
    have hrange_inv : ∀ a ∈ A, ∀ x ∈ LinearMap.range ev, a.1 x ∈ LinearMap.range ev := by
      rintro a ha _ ⟨f, rfl⟩
      have haK : a.1.toLinearMap ∈ K := Algebra.subset_adjoin ⟨⟨a, ha⟩, Set.mem_univ _, rfl⟩
      refine ⟨⟨a.1.toLinearMap, haK⟩ * f, rfl⟩
    have hrange_ne : LinearMap.range ev ≠ ⊥ := by
      intro hbot
      have hv₀_mem : v₀ ∈ LinearMap.range ev := ⟨1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hv₀_mem
      exact hv₀ hv₀_mem
    have htop := (hA_irred (LinearMap.range ev) hrange_inv).resolve_left hrange_ne
    intro x
    have hx : x ∈ LinearMap.range ev := htop.symm ▸ trivial
    exact hx
  have hfinK : Module.finrank (ZMod r) K = Module.finrank (ZMod r) E :=
    (LinearEquiv.ofBijective ev ⟨hev_inj, hev_surj⟩).finrank_eq
  -- Conjugation action of Q on K (constructed BEFORE Field K to avoid typeclass elaboration overhead)
  have hconj_mem : ∀ q : Q, ∀ f ∈ K, q.1.toLinearMap * f * q.1⁻¹.toLinearMap ∈ K := by
    intro q f hf
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨⟨a, ha⟩, _, rfl⟩
      have hqa : q * a * q⁻¹ ∈ A := hA_norm.conj_mem a ha q
      have heq : q.1.toLinearMap * a.1.toLinearMap * q.1⁻¹.toLinearMap =
          (q * a * q⁻¹).1.toLinearMap := by
        ext x; rfl
      rw [heq]
      exact Algebra.subset_adjoin ⟨⟨q * a * q⁻¹, hqa⟩, Set.mem_univ _, rfl⟩
    · intro c
      have heq : q.1.toLinearMap * algebraMap (ZMod r) (Module.End (ZMod r) E) c *
          q.1⁻¹.toLinearMap = algebraMap (ZMod r) (Module.End (ZMod r) E) c := by
        ext x
        change q.1 (c • q.1⁻¹ x) = c • x
        rw [map_smul, show q.1 (q.1⁻¹ x) = x from LinearEquiv.apply_symm_apply q.1 x]
      rw [heq]; exact K.algebraMap_mem c
    · intro x y _ _ hx hy
      have heq : q.1.toLinearMap * (x + y) * q.1⁻¹.toLinearMap =
          q.1.toLinearMap * x * q.1⁻¹.toLinearMap + q.1.toLinearMap * y * q.1⁻¹.toLinearMap := by
        rw [mul_add, add_mul]
      rw [heq]; exact K.add_mem hx hy
    · intro x y _ _ hx hy
      have hinv : q.1⁻¹.toLinearMap * q.1.toLinearMap = 1 := by
        ext v; exact LinearEquiv.symm_apply_apply q.1 v
      have heq : q.1.toLinearMap * (x * y) * q.1⁻¹.toLinearMap =
          (q.1.toLinearMap * x * q.1⁻¹.toLinearMap) * (q.1.toLinearMap * y * q.1⁻¹.toLinearMap) := by
        calc q.1.toLinearMap * (x * y) * q.1⁻¹.toLinearMap
            = q.1.toLinearMap * x * (1 * y) * q.1⁻¹.toLinearMap := by simp [mul_assoc]
          _ = q.1.toLinearMap * x * ((q.1⁻¹.toLinearMap * q.1.toLinearMap) * y) * q.1⁻¹.toLinearMap := by
              rw [hinv]
          _ = _ := by simp [mul_assoc]
      rw [heq]; exact K.mul_mem hx hy
  let φ : Q →* (K ≃ₐ[ZMod r] K) :=
    { toFun := fun q =>
        { toFun := fun f => ⟨q.1.toLinearMap * f.1 * q.1⁻¹.toLinearMap, hconj_mem q f.1 f.2⟩
          invFun := fun f => ⟨q.1⁻¹.toLinearMap * f.1 * q.1.toLinearMap, by
            have := hconj_mem q⁻¹ f.1 f.2
            simpa using this⟩
          left_inv := fun f => Subtype.ext <| LinearMap.ext fun x => by
            change q.1⁻¹ (q.1 (f.1 (q.1⁻¹ (q.1 x)))) = f.1 x
            rw [show q.1⁻¹ (q.1 x) = x from LinearEquiv.symm_apply_apply q.1 x,
              show q.1⁻¹ (q.1 (f.1 x)) = f.1 x from LinearEquiv.symm_apply_apply q.1 _]
          right_inv := fun f => Subtype.ext <| LinearMap.ext fun x => by
            change q.1 (q.1⁻¹ (f.1 (q.1 (q.1⁻¹ x)))) = f.1 x
            rw [show q.1 (q.1⁻¹ x) = x from LinearEquiv.apply_symm_apply q.1 x,
              show q.1 (q.1⁻¹ (f.1 x)) = f.1 x from LinearEquiv.apply_symm_apply q.1 _]
          map_mul' := fun f g => Subtype.ext <| LinearMap.ext fun x => by
            change q.1 (f.1 (g.1 (q.1⁻¹ x))) = q.1 (f.1 (q.1⁻¹ (q.1 (g.1 (q.1⁻¹ x)))))
            rw [show q.1⁻¹ (q.1 (g.1 (q.1⁻¹ x))) = g.1 (q.1⁻¹ x) from LinearEquiv.symm_apply_apply q.1 _]
          map_add' := fun f g => Subtype.ext <| LinearMap.ext fun x => by
            change q.1 (f.1 (q.1⁻¹ x) + g.1 (q.1⁻¹ x)) = q.1 (f.1 (q.1⁻¹ x)) + q.1 (g.1 (q.1⁻¹ x))
            exact map_add q.1 _ _
          commutes' := fun c => Subtype.ext <| LinearMap.ext fun x => by
            change q.1 (c • q.1⁻¹ x) = c • x
            rw [map_smul, show q.1 (q.1⁻¹ x) = x from LinearEquiv.apply_symm_apply q.1 x] }
      map_one' := by
        apply AlgEquiv.ext; intro f; apply Subtype.ext; ext x; rfl
      map_mul' := fun q₁ q₂ => by
        apply AlgEquiv.ext; intro f; apply Subtype.ext; ext x; rfl }
  have hker : φ.ker = A := by
    ext q
    rw [MonoidHom.mem_ker]
    constructor
    · intro hq
      apply hA_self q
      intro a ha
      have haK : a.1.toLinearMap ∈ K := Algebra.subset_adjoin ⟨⟨a, ha⟩, Set.mem_univ _, rfl⟩
      have h1 := congrArg (fun σ : K ≃ₐ[ZMod r] K => (σ ⟨a.1.toLinearMap, haK⟩).1) hq
      apply Subtype.ext; ext x
      have h2 := congrArg (fun f : Module.End (ZMod r) E => f (q.1 x)) h1
      change q.1 (a.1 (q.1⁻¹ (q.1 x))) = a.1 (q.1 x) at h2
      rw [show q.1⁻¹ (q.1 x) = x from LinearEquiv.symm_apply_apply q.1 x] at h2
      exact h2
    · intro hq
      apply AlgEquiv.ext; intro f; apply Subtype.ext; ext x
      have h := congrArg (fun g : Module.End (ZMod r) E => g (q.1⁻¹ x)) (hcomm_A f.1 f.2 q hq)
      change f.1 (q.1 (q.1⁻¹ x)) = q.1 (f.1 (q.1⁻¹ x)) at h
      rw [show q.1 (q.1⁻¹ x) = x from LinearEquiv.apply_symm_apply q.1 x] at h
      exact h.symm
  -- Now equip K with Field structure to apply Artin's FixedPoints.finrank_eq_card
  let instCommRingK : CommRing K :=
    { (inferInstance : Ring K) with
      mul_comm := fun f g => Subtype.ext (hK_comm f.1 f.2 g.1 g.2) }
  have hK_inv : ∀ f : K, f ≠ 0 → ∃ g : K, f * g = 1 := by
    intro f hf
    have hinj : Function.Injective (fun g : K => f * g) := by
      intro g₁ g₂ h
      dsimp only at h
      have hsub : f * (g₁ - g₂) = 0 := by rw [mul_sub, h, sub_self]
      have h0 : g₁ - g₂ = 0 := by
        apply Subtype.ext; ext x
        apply hK_inj f hf
        have := congrArg (fun k : K => k.1 x) hsub
        simpa [Module.End.mul_apply] using this
      exact sub_eq_zero.mp h0
    exact (Finite.injective_iff_surjective.mp hinj) 1
  let instFieldK : Field K :=
    { instCommRingK with
      inv := fun f => if h : f = 0 then 0 else Classical.choose (hK_inv f h)
      exists_pair_ne := exists_pair_ne K
      inv_zero := dif_pos rfl
      mul_inv_cancel := fun f hf => by
        change f * (if h : f = 0 then 0 else Classical.choose (hK_inv f h)) = 1
        rw [dif_neg hf]; exact Classical.choose_spec (hK_inv f hf)
      nnqsmul := _
      qsmul := _ }
  let G := φ.range
  have : Finite G := Finite.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  let : Fintype G := Fintype.ofFinite G
  let : MulSemiringAction G K :=
    { smul := fun g f => g.1 f
      one_smul := fun f => rfl
      mul_smul := fun g₁ g₂ f => rfl
      smul_zero := fun g => map_zero g.1
      smul_add := fun g f₁ f₂ => map_add g.1 f₁ f₂
      smul_one := fun g => map_one g.1
      smul_mul := fun g f₁ f₂ => map_mul g.1 f₁ f₂ }
  have : FaithfulSMul G K :=
    ⟨fun h => Subtype.ext (AlgEquiv.ext h)⟩
  let F := FixedPoints.subfield G K
  let : Algebra (ZMod r) F :=
    { algebraMap :=
        { toFun := fun c => ⟨algebraMap (ZMod r) K c, fun g => g.1.commutes c⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ a b)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun a b => Subtype.ext (map_add _ a b) }
      smul := fun c x => ⟨c • x.1, fun g => by
        have hgx : g.1 x.1 = x.1 := x.2 g
        change g.1 (c • x.1) = c • x.1
        rw [map_smul, hgx]⟩
      commutes' := fun c x => mul_comm _ _
      smul_def' := fun c x => Subtype.ext (Algebra.smul_def c x.1) }
  have : IsScalarTower (ZMod r) F K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have htower := Module.finrank_mul_finrank (ZMod r) F K
  have hfix := FixedPoints.finrank_eq_card G K
  rw [hfix, hfinK] at htower
  have hdvd : Fintype.card G ∣ Module.finrank (ZMod r) E := ⟨_, htower.symm.trans (mul_comm _ _)⟩
  have hiso : (Q ⧸ A) ≃* G :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivRange φ)
  have hcard_eq : Nat.card (Q ⧸ A) = Fintype.card G := by
    rw [Nat.card_congr hiso.toEquiv, Nat.card_eq_fintype_card]
  exact ⟨Fintype.card G, hdvd, hQp.to_quotient A, hcard_eq⟩

/-- Every `p`-group (`p ≠ r`) acting on `E` of dimension `d ∈ {2, 3}` with `p > d` is abelian. -/
lemma pgroup_abelian_of_gt_finrank {p : ℕ} [Fact p.Prime] (hpr : p ≠ r)
    (Q : Subgroup (E ≃ₗ[ZMod r] E)) (hQp : IsPGroup p Q)
    (hdim : Module.finrank (ZMod r) E ≤ 3) (hpgt : Module.finrank (ZMod r) E < p) :
    ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod r] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod r] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype Q := Fintype.ofFinite Q
  -- First prove the irreducible case, then use Maschke induction on finrank
  have hirred_ab : ∀ (W : Submodule (ZMod r) E),
      Module.finrank (ZMod r) W ≤ 3 → Module.finrank (ZMod r) W < p →
      W ≠ ⊥ → (∀ q ∈ Q, ∀ x ∈ W, q x ∈ W) →
      (∀ U : Submodule (ZMod r) E, U ≤ W → (∀ q ∈ Q, ∀ x ∈ U, q x ∈ U) → U = ⊥ ∨ U = W) →
      ∀ a ∈ Q, ∀ b ∈ Q, ∀ x ∈ W, a (b x) = b (a x) := by
    intro W hW3 hWp hWne hWinv hWirred
    have : Finite (W ≃ₗ[ZMod r] W) :=
      Finite.of_injective (fun f : W ≃ₗ[ZMod r] W => (f : W → W))
        (fun f g h => LinearEquiv.ext (congrFun h))
    let φ := restrictHom Q W hWinv
    let H := φ.range
    have hHp : IsPGroup p H := hQp.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
    have hH_ab : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a := by
      have hW_pos : 0 < Module.finrank (ZMod r) W := by
        by_contra h0; exact hWne (Submodule.finrank_eq_zero.mp (by omega))
      by_cases hW1 : Module.finrank (ZMod r) W = 1
      · -- 1D is always abelian
        obtain ⟨v, hv⟩ : ∃ v : W, v ≠ 0 := by
          have : Nontrivial W := Module.nontrivial_of_finrank_pos hW_pos
          exact exists_ne 0
        have hspan : Submodule.span (ZMod r) ({v} : Set W) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv, hW1])
        have hscal : ∀ f : W ≃ₗ[ZMod r] W, ∃ c : ZMod r, ∀ x : W, f x = c • x := by
          intro f
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show f v ∈ _ by rw [hspan]; trivial)
          refine ⟨c, fun x => ?_⟩
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (show x ∈ _ by rw [hspan]; trivial)
          rw [map_smul, ← hc, smul_comm]
        intro a _ b _
        obtain ⟨ca, hca⟩ := hscal a; obtain ⟨cb, hcb⟩ := hscal b
        ext x; rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, hca, hcb, hca, hcb, smul_comm]
      · -- dim W ∈ {2, 3}, W is H-irreducible
        have hH_irred : ∀ U : Submodule (ZMod r) W,
            (∀ h ∈ H, ∀ x ∈ U, h x ∈ U) → U = ⊥ ∨ U = ⊤ := by
          intro U hUinv
          let U' : Submodule (ZMod r) E := U.map W.subtype
          have hU'le : U' ≤ W := by rintro _ ⟨x, _, rfl⟩; exact x.2
          have hU'inv : ∀ q ∈ Q, ∀ x ∈ U', q x ∈ U' := by
            rintro q hq _ ⟨x, hx, rfl⟩
            exact ⟨φ ⟨q, hq⟩ x, hUinv (φ ⟨q, hq⟩) ⟨⟨q, hq⟩, rfl⟩ x hx, rfl⟩
          rcases hWirred U' hU'le hU'inv with hbot | htop
          · left; rw [Submodule.eq_bot_iff]; intro x hx
            have : (x : E) ∈ U' := ⟨x, hx, rfl⟩
            rw [hbot, Submodule.mem_bot] at this; exact Subtype.ext this
          · right; rw [Submodule.eq_top_iff']; intro x
            have : (x : E) ∈ U' := htop.symm ▸ x.2
            obtain ⟨y, hy, hyx⟩ := this
            exact Subtype.ext hyx ▸ hy
        obtain ⟨A, hA_norm, hA_ab, hA_self⟩ := exists_selfCentralizing_abelian_normal hHp
        by_cases hAirred : ∀ U : Submodule (ZMod r) W,
            (∀ a ∈ A, ∀ x ∈ U, a.1 x ∈ U) → U = ⊥ ∨ U = ⊤
        · -- Case 1: A-irreducible -> |H : A| = p^k divides dim W < p -> H = A
          obtain ⟨d, hdvd, hQAp, hcard⟩ :=
            irred_abelian_normal_index_dvd H hHp A hA_norm hA_ab hA_self hAirred hW_pos
          obtain ⟨k, hk⟩ := hQAp.exists_card_eq
          have hk0 : k = 0 := by
            by_contra hk_ne
            have hp_dvd_d : p ∣ d := by
              rw [← hcard, hk]; exact dvd_pow_self p hk_ne
            have hle : p ≤ Module.finrank (ZMod r) W :=
              Nat.le_of_dvd hW_pos (dvd_trans hp_dvd_d hdvd)
            omega
          rw [hk0, pow_zero] at hk
          have hsub : Subsingleton (H ⧸ A) :=
            Finite.card_le_one_iff_subsingleton.mp (by rw [hk])
          have hHA : ∀ h : H, h ∈ A := fun h =>
            (QuotientGroup.eq_one_iff h).mp (Subsingleton.elim _ 1)
          intro a ha b hb
          exact congrArg Subtype.val (hA_ab ⟨a, ha⟩ (hHA _) ⟨b, hb⟩ (hHA _))
        · -- Case 2: A-reducible -> minimal 1D A-submodule -> character orbit size p^k ≤ dim W < p -> contradiction
          exfalso
          push Not at hAirred
          obtain ⟨U₀, hU₀inv, hU₀ne, hU₀top⟩ := hAirred
          let Asub : Subgroup (W ≃ₗ[ZMod r] W) := A.map H.subtype
          have hAsub_inv : ∀ a ∈ Asub, ∀ x ∈ U₀, a x ∈ U₀ := by
            rintro _ ⟨a, ha, rfl⟩ x hx; exact hU₀inv a ha x hx
          obtain ⟨U, hUU₀, hUne, hUinvA, hUirredA⟩ :=
            exists_irred_submodule Asub U₀ hU₀ne hAsub_inv
          have hU_lt : Module.finrank (ZMod r) U < Module.finrank (ZMod r) W := by
            have h1 : Module.finrank (ZMod r) U ≤ Module.finrank (ZMod r) U₀ :=
              Submodule.finrank_mono hUU₀
            have h2 : Module.finrank (ZMod r) U₀ < Module.finrank (ZMod r) W := by
              have hle := Submodule.finrank_le U₀
              by_contra hge
              exact hU₀top (Submodule.eq_top_of_finrank_eq (by omega))
            omega
          have hU_pos : 0 < Module.finrank (ZMod r) U := by
            by_contra h0; exact hUne (Submodule.finrank_eq_zero.mp (by omega))
          -- Find a 1D A-invariant submodule L ≤ W
          have hex1D : ∃ L : Submodule (ZMod r) W, Module.finrank (ZMod r) L = 1 ∧
              ∀ a ∈ A, ∀ x ∈ L, a.1 x ∈ L := by
            by_cases hU1 : Module.finrank (ZMod r) U = 1
            · exact ⟨U, hU1, fun a ha x hx => hUinvA a.1 ⟨a, ha, rfl⟩ x hx⟩
            · -- dim U = 2, dim W = 3; U is not H-invariant, so ∃ h ∈ H with h • U ≠ U, then U ⊓ h • U has dim 1
              have hU2 : Module.finrank (ZMod r) U = 2 := by omega
              have hW3' : Module.finrank (ZMod r) W = 3 := by omega
              have hUnotH : ∃ h ∈ H, ∃ x ∈ U, h x ∉ U := by
                by_contra hall; push Not at hall
                rcases hH_irred U hall with hbot | htop
                · exact hUne hbot
                · rw [htop, finrank_top] at hU2; omega
              obtain ⟨h, hh, x₀, hx₀U, hx₀not⟩ := hUnotH
              let hU : Submodule (ZMod r) W := U.map h.toLinearMap
              have hhU_dim : Module.finrank (ZMod r) hU = 2 := by
                rw [LinearEquiv.finrank_map_eq, hU2]
              have hhU_invA : ∀ a ∈ A, ∀ x ∈ hU, a.1 x ∈ hU := by
                rintro a ha _ ⟨y, hy, rfl⟩
                have hconj : ⟨h, hh⟩⁻¹ * a * ⟨h, hh⟩ ∈ A :=
                  by simpa using hA_norm.conj_mem a ha ⟨h, hh⟩⁻¹
                refine ⟨(⟨h, hh⟩⁻¹ * a * ⟨h, hh⟩).1 y,
                  hUinvA _ ⟨_, hconj, rfl⟩ y hy, ?_⟩
                change h (h⁻¹ (a.1 (h y))) = a.1 (h y)
                exact LinearEquiv.apply_symm_apply h _
              let L : Submodule (ZMod r) W := U ⊓ hU
              have hL_lt : L < U := by
                refine lt_of_le_of_ne inf_le_left fun heq => ?_
                have hUhU : U ≤ hU := heq ▸ inf_le_right
                have hEq : U = hU := Submodule.eq_of_le_of_finrank_eq hUhU (by omega)
                exact hx₀not (hEq.symm ▸ ⟨x₀, hx₀U, rfl⟩)
              have hL_dim_lt : Module.finrank (ZMod r) L < 2 := by
                have hle : Module.finrank (ZMod r) L ≤ 2 := hU2 ▸ Submodule.finrank_mono inf_le_left
                by_contra hge
                have hEq : L = U := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
                exact hL_lt.ne hEq
              have hL_dim_ge : 1 ≤ Module.finrank (ZMod r) L := by
                have hsum := Submodule.finrank_sup_add_finrank_inf_eq U hU
                have hsup_le : Module.finrank (ZMod r) ↥(U ⊔ hU) ≤ 3 :=
                  hW3' ▸ Submodule.finrank_le (U ⊔ hU)
                show 1 ≤ Module.finrank (ZMod r) ↥(U ⊓ hU)
                omega
              exact ⟨L, by omega, fun a ha x hx => ⟨hUinvA a.1 ⟨a, ha, rfl⟩ x hx.1, hhU_invA a ha x hx.2⟩⟩
          obtain ⟨L, hL1, hLinvA⟩ := hex1D
          -- Character χ : A → ZMod r on L
          obtain ⟨u₀, hu₀L, hu₀0⟩ : ∃ u₀ : W, u₀ ∈ L ∧ u₀ ≠ 0 := by
            have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := ZMod r) (by omega)
            obtain ⟨⟨u, hu⟩, hne⟩ := exists_ne (0 : L)
            exact ⟨u, hu, fun h => hne (Subtype.ext h)⟩
          have hLspan : Submodule.span (ZMod r) ({⟨u₀, hu₀L⟩} : Set L) = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by
              rw [hL1, finrank_span_singleton]; exact fun h => hu₀0 (congrArg Subtype.val h))
          have hchar_ex : ∀ a : A, ∃ c : ZMod r, a.1.1 u₀ = c • u₀ := fun a => by
            have hmem : (⟨a.1.1 u₀, hLinvA a.1 a.2 u₀ hu₀L⟩ : L) ∈
                Submodule.span (ZMod r) ({⟨u₀, hu₀L⟩} : Set L) := by rw [hLspan]; trivial
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
            exact ⟨c, (congrArg Subtype.val hc).symm⟩
          let χ : A → ZMod r := fun a => Classical.choose (hchar_ex a)
          have hχ : ∀ a : A, a.1.1 u₀ = χ a • u₀ := fun a => Classical.choose_spec (hchar_ex a)
          -- Eigenspace E_χ
          let Eχ : Submodule (ZMod r) W :=
            { carrier := {x : W | ∀ a : A, a.1.1 x = χ a • x}
              add_mem' := fun hx hy a => by rw [map_add, hx a, hy a, smul_add]
              zero_mem' := fun a => by rw [map_zero, smul_zero]
              smul_mem' := fun c _ hx a => by rw [map_smul, hx a, smul_comm] }
          have hu₀E : u₀ ∈ Eχ := hχ
          -- Stabilizer of χ in H
          let Stab : Subgroup H :=
            { carrier := {h : H | ∀ a : A, χ ⟨h⁻¹ * a * h, by simpa using hA_norm.conj_mem a.1 a.2 h⁻¹⟩ = χ a}
              one_mem' := fun a => congrArg χ (Subtype.ext (by group))
              mul_mem' := fun {h₁ h₂} hh₁ hh₂ a => by
                have h1 := hh₂ ⟨h₁⁻¹ * a * h₁, by simpa using hA_norm.conj_mem a.1 a.2 h₁⁻¹⟩
                have h2 := hh₁ a
                rw [← h2, ← h1]; exact congrArg χ (Subtype.ext (by group))
              inv_mem' := fun {h} hh a => by
                have h1 := hh ⟨h * a * h⁻¹, hA_norm.conj_mem a.1 a.2 h⟩
                rw [← h1]; exact congrArg χ (Subtype.ext (by group)) }
          by_cases hStab_top : Stab = ⊤
          · -- All of H fixes χ -> Eχ is H-invariant -> Eχ = ⊤ -> A acts by scalars -> H = A -> contradiction
            have hEχ_inv : ∀ h ∈ H, ∀ x ∈ Eχ, h x ∈ Eχ := by
              intro h hh x hx a
              have hst : (⟨h, hh⟩ : H) ∈ Stab := hStab_top.symm ▸ trivial
              have ha' : (⟨h, hh⟩ : H)⁻¹ * a.1 * ⟨h, hh⟩ ∈ A := by
                simpa using hA_norm.conj_mem a.1 a.2 (⟨h, hh⟩ : H)⁻¹
              have h1 := hx ⟨_, ha'⟩
              have h2 := congrArg h h1
              change h (h⁻¹ (a.1.1 (h x))) = h (χ ⟨_, ha'⟩ • x) at h2
              rw [show h (h⁻¹ (a.1.1 (h x))) = a.1.1 (h x) from LinearEquiv.apply_symm_apply h _,
                map_smul, hst a] at h2
              exact h2
            have hEχ_ne : Eχ ≠ ⊥ := fun h => hu₀0 (by rw [h, Submodule.mem_bot] at hu₀E; exact hu₀E)
            have hEχ_top : Eχ = ⊤ := (hH_irred Eχ hEχ_inv).resolve_left hEχ_ne
            have hA_scal : ∀ (a : H) (ha : a ∈ A), ∀ x : W, a.1 x = χ ⟨a, ha⟩ • x := fun a ha x =>
              (hEχ_top.symm ▸ trivial : x ∈ Eχ) ⟨a, ha⟩
            have hHA : ∀ h : H, h ∈ A := fun h => hA_self h fun a ha => by
              apply Subtype.ext; apply LinearEquiv.ext; intro x
              change h.1 (a.1 x) = a.1 (h.1 x)
              rw [hA_scal a ha x, hA_scal a ha (h.1 x), map_smul]
            -- Then L is H-invariant, contradicting H-irreducibility of W!
            have hL_invH : ∀ h ∈ H, ∀ x ∈ L, h x ∈ L := fun h hh x hx =>
              hLinvA ⟨h, hh⟩ (hHA ⟨h, hh⟩) x hx
            rcases hH_irred L hL_invH with hbot | htop
            · rw [hbot, Submodule.mem_bot] at hu₀L; exact hu₀0 hu₀L
            · rw [htop, finrank_top] at hL1; omega
          · -- Stab < H, so |H : Stab| ≥ p > dim W, contradicting linear independence of translates of u₀!
            have hidx_gt : 1 < Stab.index := by
              by_contra hle
              have h1 : Stab.index = 1 := by
                have hpos : 0 < Stab.index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
                omega
              exact hStab_top (Subgroup.index_eq_one.mp h1)
            have hp_dvd_idx : p ∣ Stab.index := by
              obtain ⟨k, hk⟩ := hHp.exists_card_eq
              have hmul : Stab.index * Nat.card Stab = Nat.card H :=
                Subgroup.index_mul_card Stab
              have hdvd : Stab.index ∣ p ^ k := by rw [← hk]; exact ⟨_, hmul.symm⟩
              obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdvd
              have hj0 : j ≠ 0 := fun h => by rw [h, pow_zero] at hj; omega
              rw [hj]; exact dvd_pow_self p hj0
            have hidx_ge : p ≤ Stab.index :=
              Nat.le_of_dvd (by omega) hp_dvd_idx
            -- Pick one coset rep per coset in H ⧸ Stab
            let reps : H ⧸ Stab → H := Quotient.out
            let χ_cos : (H ⧸ Stab) → A → ZMod r := fun q a =>
              χ ⟨(reps q)⁻¹ * a * (reps q), by simpa using hA_norm.conj_mem a.1 a.2 (reps q)⁻¹⟩
            let v_cos : (H ⧸ Stab) → W := fun q => (reps q).1 u₀
            have hlin : LinearIndependent (ZMod r) v_cos := by
              rw [Fintype.linearIndependent_iff]
              intro g hg q
              have hsum : ∑ i ∈ Finset.univ, g i • v_cos i = 0 := hg
              have hzero := sum_eigenspaces_eq_zero (fun a : A => a.1.1) Finset.univ χ_cos
                (fun i => g i • v_cos i)
                (fun i _ j _ hne => by
                  by_contra hall; push Not at hall
                  apply hne
                  have hmem2 : (reps i)⁻¹ * (reps j) ∈ Stab := by
                    intro a
                    have h1 := hall ⟨(reps i) * a.1 * (reps i)⁻¹, hA_norm.conj_mem a.1 a.2 (reps i)⟩
                    simp only [χ_cos] at h1
                    have h2' : (⟨((reps i)⁻¹ * (reps j))⁻¹ * a.1 * ((reps i)⁻¹ * (reps j)),
                        by simpa using hA_norm.conj_mem a.1 a.2 ((reps i)⁻¹ * (reps j))⁻¹⟩ : A) =
                      ⟨(reps j)⁻¹ * ((reps i) * a.1 * (reps i)⁻¹) * (reps j),
                        by simpa using hA_norm.conj_mem _ (hA_norm.conj_mem a.1 a.2 (reps i)) (reps j)⁻¹⟩ :=
                      Subtype.ext (by group)
                    have h3' : (⟨(reps i)⁻¹ * ((reps i) * a.1 * (reps i)⁻¹) * (reps i),
                        by simpa using hA_norm.conj_mem _ (hA_norm.conj_mem a.1 a.2 (reps i)) (reps i)⁻¹⟩ : A) = a :=
                      Subtype.ext (by group)
                    rw [h2', ← h1, h3']
                  have heq := QuotientGroup.eq.mpr hmem2
                  change ⟦Quotient.out i⟧ = ⟦Quotient.out j⟧ at heq
                  rwa [Quotient.out_eq, Quotient.out_eq] at heq)
                (fun i _ a => by
                  rw [map_smul, smul_comm]
                  congr 1
                  have h1 := hχ ⟨(reps i)⁻¹ * a.1 * (reps i),
                    by simpa using hA_norm.conj_mem a.1 a.2 (reps i)⁻¹⟩
                  have h2 := congrArg (reps i).1 h1
                  change (reps i).1 ((reps i).1⁻¹ (a.1.1 ((reps i).1 u₀))) =
                    (reps i).1 (χ_cos i a • u₀) at h2
                  rw [show (reps i).1 ((reps i).1⁻¹ (a.1.1 ((reps i).1 u₀))) = a.1.1 ((reps i).1 u₀)
                    from LinearEquiv.apply_symm_apply (reps i).1 _, map_smul] at h2
                  exact h2)
                hsum q (Finset.mem_univ q)
              rcases smul_eq_zero.mp hzero with hg0 | hv0
              · exact hg0
              · exfalso
                exact hu₀0 ((reps q).1.injective (hv0.trans (map_zero _).symm))
            have hcard_le : Fintype.card (H ⧸ Stab) ≤ Module.finrank (ZMod r) W :=
              hlin.fintype_card_le_finrank
            have hcard_idx : Fintype.card (H ⧸ Stab) = Stab.index := by
              rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
            omega
    intro a ha b hb x hx
    have h := congrArg (fun f : W ≃ₗ[ZMod r] W => (f ⟨x, hx⟩).1)
      (hH_ab (φ ⟨a, ha⟩) ⟨⟨a, ha⟩, rfl⟩ (φ ⟨b, hb⟩) ⟨⟨b, hb⟩, rfl⟩)
    exact h
  -- Now prove by strong induction on finrank M for any Q-invariant M ≤ ⊤
  have hmain : ∀ d : ℕ, ∀ M : Submodule (ZMod r) E,
      Module.finrank (ZMod r) M = d → Module.finrank (ZMod r) M ≤ 3 →
      Module.finrank (ZMod r) M < p → (∀ q ∈ Q, ∀ x ∈ M, q x ∈ M) →
      ∀ a ∈ Q, ∀ b ∈ Q, ∀ x ∈ M, a (b x) = b (a x) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro M hMd hM3 hMp hMinv
      by_cases hM0 : M = ⊥
      · intro a _ b _ x hx; rw [hM0, Submodule.mem_bot] at hx; subst hx; simp
      · obtain ⟨W, hWM, hWne, hWinv, hWirred⟩ := exists_irred_submodule Q M hM0 hMinv
        have hWdim_pos : 0 < Module.finrank (ZMod r) W := by
          by_contra h0; exact hWne (Submodule.finrank_eq_zero.mp (by omega))
        have hWdim_le : Module.finrank (ZMod r) W ≤ d := hMd ▸ Submodule.finrank_mono hWM
        have hWab := hirred_ab W (by omega) (by omega) hWne hWinv hWirred
        by_cases hWM_eq : W = M
        · subst hWM_eq; exact hWab
        · obtain ⟨C, hWC, hCinv⟩ := exists_invariant_compl Q (card_ne_zero_zmod hpr Q hQp) W hWinv
          let M₂ : Submodule (ZMod r) E := M ⊓ C
          have hM₂inv : ∀ q ∈ Q, ∀ x ∈ M₂, q x ∈ M₂ := fun q hq x hx =>
            ⟨hMinv q hq x hx.1, hCinv q hq x hx.2⟩
          have hWM₂_sup : W ⊔ M₂ = M := by
            apply le_antisymm (sup_le hWM inf_le_left)
            intro x hxM
            obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.mp (show x ∈ W ⊔ C by rw [hWC.codisjoint.eq_top]; trivial)
            exact Submodule.add_mem_sup hu ⟨by simpa using M.sub_mem hxM (hWM hu), hc⟩
          have hWM₂_disj : W ⊓ M₂ = ⊥ := by
            rw [Submodule.eq_bot_iff]; intro x ⟨h1, _, h2⟩
            have : x ∈ W ⊓ C := ⟨h1, h2⟩
            rwa [hWC.disjoint.eq_bot, Submodule.mem_bot] at this
          have hM₂_lt : Module.finrank (ZMod r) M₂ < d := by
            have h := Submodule.finrank_sup_add_finrank_inf_eq W M₂
            rw [hWM₂_sup, hWM₂_disj, finrank_bot, hMd] at h; omega
          have hM₂ab := ih _ hM₂_lt M₂ rfl (by omega) (by omega) hM₂inv
          intro a ha b hb x hx
          rw [← hWM₂_sup] at hx
          obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
          rw [map_add, map_add, map_add, map_add, hWab a ha b hb u hu, hM₂ab a ha b hb v hv]
  intro a ha b hb
  ext x
  exact hmain (Module.finrank (ZMod r) E) ⊤ (finrank_top _ _) (by rw [finrank_top]; exact hdim)
    (by rw [finrank_top]; exact hpgt) (fun _ _ _ _ => trivial) a ha b hb x trivial

/-- Every `2`-group acting on `E` of dimension `3` (`r ≠ 2`) is reducible: `E = L ⊕ W`
with `dim L = 1`, `dim W = 2`, both `Q`-invariant. -/
lemma two_pgroup_reducible_dim3 (h2r : 2 ≠ r)
    (Q : Subgroup (E ≃ₗ[ZMod r] E)) (hQp : IsPGroup 2 Q)
    (hdim : Module.finrank (ZMod r) E = 3) :
    ∃ L W : Submodule (ZMod r) E, IsCompl L W ∧
      Module.finrank (ZMod r) L = 1 ∧ Module.finrank (ZMod r) W = 2 ∧
      (∀ q ∈ Q, ∀ x ∈ L, q x ∈ L) ∧ (∀ q ∈ Q, ∀ x ∈ W, q x ∈ W) := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod r] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod r] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype Q := Fintype.ofFinite Q
  have hE_ne : (⊤ : Submodule (ZMod r) E) ≠ ⊥ := by
    intro h; have := congrArg (fun M : Submodule (ZMod r) E => Module.finrank (ZMod r) M) h
    rw [finrank_top, finrank_bot, hdim] at this; omega
  obtain ⟨U, _, hUne, hUinv, hUirred⟩ := exists_irred_submodule Q ⊤ hE_ne (fun _ _ _ _ => trivial)
  have hU_pos : 0 < Module.finrank (ZMod r) U := by
    by_contra h0; exact hUne (Submodule.finrank_eq_zero.mp (by omega))
  have hU_le : Module.finrank (ZMod r) U ≤ 3 := hdim ▸ Submodule.finrank_le U
  by_cases hU3 : Module.finrank (ZMod r) U = 3
  · -- Contradiction: no irreducible 2-group on dim 3!
    exfalso
    have hUtop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    have hQ_irred : ∀ M : Submodule (ZMod r) E, (∀ q ∈ Q, ∀ x ∈ M, q x ∈ M) → M = ⊥ ∨ M = ⊤ :=
      fun M hM => by simpa [hUtop] using hUirred M (hUtop.symm ▸ le_top) hM
    obtain ⟨A, hA_norm, hA_ab, hA_self⟩ := exists_selfCentralizing_abelian_normal hQp
    by_cases hAirred : ∀ M : Submodule (ZMod r) E, (∀ a ∈ A, ∀ x ∈ M, a.1 x ∈ M) → M = ⊥ ∨ M = ⊤
    · -- Case 1: A-irreducible -> |Q : A| = 2^k divides 3 -> Q = A -> 2 ∣ r^3 - 1 ... wait: 2 DOES divide r^3 - 1!
      -- Wait: Q = A is abelian, and r is odd, so r - 1 is even -> r^3 - 1 = (r-1)(r^2+r+1), r^2+r+1 is ODD!
      -- So EVERY 2-element of Kˣ satisfies a^(2^k) = 1 with 2^k ∣ r - 1, hence a ∈ (ZMod r)ˣ (scalar)!
      obtain ⟨d, hdvd, hQAp, hcard⟩ :=
        irred_abelian_normal_index_dvd Q hQp A hA_norm hA_ab hA_self hAirred (by omega)
      obtain ⟨k, hk⟩ := hQAp.exists_card_eq
      have hk0 : k = 0 := by
        by_contra hk_ne
        have h2d : 2 ∣ 3 := dvd_trans (by rw [← hcard, hk]; exact dvd_pow_self 2 hk_ne) (hdim ▸ hdvd)
        omega
      rw [hk0, pow_zero] at hk
      have hsub : Subsingleton (Q ⧸ A) := Finite.card_le_one_iff_subsingleton.mp (by rw [hk])
      have hQA : ∀ q : Q, q ∈ A := fun q => (QuotientGroup.eq_one_iff q).mp (Subsingleton.elim _ 1)
      -- Now Q = A is abelian and acts irreducibly on E (dim 3).
      -- Every q ∈ Q has order 2^m dividing r^3 - 1 = (r - 1)(r^2 + r + 1).
      -- Since r is odd, r^2 + r + 1 is odd, so 2^m ∣ r - 1, hence q^(r-1) = 1!
      -- Wait: in K = (ZMod r)[A] (field of order r^3), x^(r-1) = 1 iff x ∈ (ZMod r)ˣ!
      -- Even simpler: let q ∈ Q. Since q has order 2^m, and r is odd, we show q acts as a scalar!
      have hr_odd : r % 2 = 1 := by
        rcases (Fact.out : r.Prime).eq_two_or_odd with rfl | hodd
        · exact absurd rfl h2r
        · exact hodd
      -- Build the commutative field K = Algebra.adjoin (ZMod r) A (actually just use Fintype.card A ∣ r^3 - 1)
      -- Actually, EVERY a ∈ A has a^(r - 1) = 1 because orderOf a = 2^j ∣ r^3 - 1 and Nat.Coprime (2^j) (r^2 + r + 1)!
      -- Wait: in K (a field!), a^(r - 1) = 1 implies a is a root of X^(r-1) - 1, which ALREADY has r - 1 roots in (ZMod r)ˣ ⊆ K!
      -- Therefore EVERY a ∈ A lies in (ZMod r)ˣ (scalar!), so EVERY 1D subspace is Q-invariant, contradicting irreducibility!
      let S : Set (Module.End (ZMod r) E) := (fun a : A => a.1.1.toLinearMap) '' Set.univ
      let K := Algebra.adjoin (ZMod r) S
      have hcomm_A : ∀ f ∈ K, ∀ a ∈ A, f * a.1.toLinearMap = a.1.toLinearMap * f := by
        intro f hf a ha
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hf
        · rintro _ ⟨⟨b, hb⟩, _, rfl⟩; ext x
          have h := congrArg (fun g : Q => g.1 x) (hA_ab b hb a ha)
          simpa [Module.End.mul_apply] using h
        · intro c; ext x; simp [Algebra.algebraMap_eq_smul_one]
        · intro x y _ _ hx hy; rw [add_mul, mul_add, hx, hy]
        · intro x y _ _ hx hy; rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
      have hK_comm : ∀ f ∈ K, ∀ g ∈ K, f * g = g * f := by
        intro f hf g hg
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hg
        · rintro _ ⟨⟨a, ha⟩, _, rfl⟩; exact hcomm_A f hf a ha
        · intro c; ext x; simp [Algebra.algebraMap_eq_smul_one]
        · intro x y _ _ hx hy; rw [mul_add, add_mul, hx, hy]
        · intro x y _ _ hx hy; rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
      have hK_inj : ∀ f : K, f ≠ 0 → Function.Injective f.1 := by
        intro f hf; rw [← LinearMap.ker_eq_bot]
        have hker_inv : ∀ a ∈ A, ∀ x ∈ LinearMap.ker f.1, a.1 x ∈ LinearMap.ker f.1 := by
          intro a ha x hx; rw [LinearMap.mem_ker] at hx ⊢
          have h := congrArg (fun g : Module.End (ZMod r) E => g x) (hcomm_A f.1 f.2 a ha)
          simp only [Module.End.mul_apply, LinearEquiv.coe_toLinearMap] at h
          rw [h, hx, map_zero]
        rcases hAirred (LinearMap.ker f.1) hker_inv with hbot | htop
        · exact hbot
        · exfalso; apply hf; apply Subtype.ext; ext x
          exact (htop.symm ▸ trivial : x ∈ LinearMap.ker f.1)
      have : Finite K := Finite.of_injective (fun f : K => (f.1 : E → E))
        (fun f g h => Subtype.ext (LinearMap.ext (congrFun h)))
      let : Fintype K := Fintype.ofFinite K
      have hE_nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ZMod r) (by omega)
      have hK_nt : Nontrivial K := by
        refine ⟨⟨1, 0, fun h => ?_⟩⟩
        obtain ⟨v, hv⟩ := exists_ne (0 : E)
        exact hv (congrArg (fun f : K => f.1 v) h)
      let instCommRingK : CommRing K :=
        { (inferInstance : Ring K) with mul_comm := fun f g => Subtype.ext (hK_comm f.1 f.2 g.1 g.2) }
      have hK_inv : ∀ f : K, f ≠ 0 → ∃ g : K, f * g = 1 := fun f hf => by
        have hinj : Function.Injective (fun g : K => f * g) := fun g₁ g₂ h => by
          dsimp only at h
          have hsub : f * (g₁ - g₂) = 0 := by rw [mul_sub, h, sub_self]
          exact sub_eq_zero.mp (Subtype.ext <| LinearMap.ext fun x => hK_inj f hf <| by
            simpa [Module.End.mul_apply] using congrArg (fun k : K => k.1 x) hsub)
        exact (Finite.injective_iff_surjective.mp hinj) 1
      let instFieldK : Field K :=
        { instCommRingK with
          inv := fun f => if h : f = 0 then 0 else Classical.choose (hK_inv f h)
          exists_pair_ne := exists_pair_ne K
          inv_zero := dif_pos rfl
          mul_inv_cancel := fun f hf => by
            change f * (if h : f = 0 then 0 else Classical.choose (hK_inv f h)) = 1
            rw [dif_neg hf]; exact Classical.choose_spec (hK_inv f hf)
          nnqsmul := _
          qsmul := _ }
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
      let ev : K →ₗ[ZMod r] E := ⟨⟨fun f => f.1 v₀, fun _ _ => rfl⟩, fun _ _ => rfl⟩
      have hev_bij : Function.Bijective ev := by
        refine ⟨fun f g h => by
          by_contra hne
          have hsub : (f - g).1 v₀ = 0 := by
            change f.1 v₀ - g.1 v₀ = 0; exact sub_eq_zero.mpr h
          exact hv₀ (hK_inj (f - g) (sub_ne_zero.mpr hne) (hsub.trans (map_zero _).symm)), ?_⟩
        have hrange_inv : ∀ a ∈ A, ∀ x ∈ LinearMap.range ev, a.1 x ∈ LinearMap.range ev := by
          rintro a ha _ ⟨f, rfl⟩
          exact ⟨⟨a.1.toLinearMap, Algebra.subset_adjoin ⟨⟨a, ha⟩, Set.mem_univ _, rfl⟩⟩ * f, rfl⟩
        have hrange_ne : LinearMap.range ev ≠ ⊥ := fun hbot =>
          hv₀ (by have : v₀ ∈ LinearMap.range ev := ⟨1, rfl⟩; rwa [hbot, Submodule.mem_bot] at this)
        have htop : LinearMap.range ev = ⊤ := (hAirred (LinearMap.range ev) hrange_inv).resolve_left hrange_ne
        intro x
        have hx : x ∈ LinearMap.range ev := htop.symm ▸ trivial
        exact hx
      have hcardK : Fintype.card K = r ^ 3 := by
        rw [Fintype.card_of_bijective hev_bij, ← Nat.card_eq_fintype_card,
          natCard_eq_pow_finrank_top (r := r) (E := E), hdim]
      -- Every a ∈ A has a^(r - 1) = 1 in Kˣ, hence lies in algebraMap (ZMod r) K!
      have hA_scal : ∀ a : A, ∃ c : ZMod r, ∀ x : E, a.1.1 x = c • x := by
        intro a
        let ak : K := ⟨a.1.1.toLinearMap, Algebra.subset_adjoin ⟨a, Set.mem_univ _, rfl⟩⟩
        have hak0 : ak ≠ 0 := fun h => hv₀ (by
          have h1 := congrArg (fun f : K => f.1 v₀) h
          exact a.1.1.injective (h1.trans (map_zero _).symm))
        let u : Kˣ := Units.mk0 ak hak0
        have hu_ord : orderOf u ∣ r ^ 3 - 1 := by
          have h1 : orderOf u ∣ Fintype.card Kˣ := orderOf_dvd_card
          rw [Fintype.card_units, hcardK] at h1; exact h1
        have hpow2 : ∃ m : ℕ, orderOf u = 2 ^ m := by
          obtain ⟨m, hm⟩ := (hQp.to_subgroup A) a
          have hup : u ^ (2 ^ m) = 1 := by
            apply Units.ext; apply Subtype.ext; ext x
            have h1 : ∀ n : ℕ, (ak ^ n).1 x = (a.1.1 ^ n) x := by
              intro n; induction n with
              | zero => rfl
              | succ n ih =>
                rw [pow_succ', pow_succ']
                change ak.1 ((ak ^ n).1 x) = a.1.1 ((a.1.1 ^ n) x)
                rw [ih]; rfl
            change (ak ^ (2 ^ m)).1 x = x
            rw [h1]
            have hm' : a.1.1 ^ (2 ^ m) = 1 := congrArg (fun b : A => b.1.1) hm
            rw [hm']; rfl
          obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_iff_pow_eq_one.mpr hup)
          exact ⟨i, hi⟩
        obtain ⟨m, hm⟩ := hpow2
        have hr1 : 1 ≤ r := (Fact.out : r.Prime).one_le
        have hr2 : 2 ≤ r := (Fact.out : r.Prime).two_le
        have h1r3 : 1 ≤ r ^ 3 := one_le_pow₀ hr1
        have hfac : r ^ 3 - 1 = (r - 1) * (r ^ 2 + r + 1) := by
          zify [hr1, h1r3]; ring
        rw [hm, hfac] at hu_ord
        have hcop : Nat.Coprime (2 ^ m) (r ^ 2 + r + 1) := by
          refine Nat.Coprime.pow_left m (Nat.prime_two.coprime_iff_not_dvd.mpr ?_)
          have hr2mod : r ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hr_odd]
          omega
        have hdvd_r1 : orderOf u ∣ r - 1 := by
          rw [hm]; exact hcop.dvd_of_dvd_mul_right hu_ord
        have hak_pow : ak ^ (r - 1) = 1 := by
          have := pow_orderOf_eq_one u
          obtain ⟨t, ht⟩ := hdvd_r1
          have h1 : u ^ (r - 1) = 1 := by rw [ht, pow_mul, this, one_pow]
          exact congrArg Units.val h1
        -- Roots of X^(r-1) - 1 in K: all nonzero scalars algebraMap c (c ≠ 0) are roots (r - 1 of them!)
        let P : Polynomial K := Polynomial.X ^ (r - 1) - 1
        have hP_ne : P ≠ 0 := by
          intro h
          have hcoeff := congrArg (fun p : Polynomial K => p.coeff (r - 1)) h
          have hr1_ne : r - 1 ≠ 0 := by omega
          simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_one, hr1_ne] at hcoeff
        let scalars : Finset K := (Finset.univ.filter (fun c : ZMod r => c ≠ 0)).image (algebraMap (ZMod r) K)
        have hsc_card : scalars.card = r - 1 := by
          rw [Finset.card_image_of_injective _ (algebraMap (ZMod r) K).injective]
          have h1 : (Finset.univ.filter (fun c : ZMod r => c ≠ 0)).card = Fintype.card (ZMod r) - 1 := by
            rw [← Fintype.card_subtype, card_ne_zero_eq]
          rw [h1, ZMod.card]
        have hsc_sub : scalars ⊆ P.roots.toFinset := by
          intro x hx
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
          have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
          simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
          rw [← map_pow, ZMod.pow_card_sub_one_eq_one hc0, map_one, sub_self]
        have hroots_le : P.roots.toFinset.card ≤ r - 1 := by
          calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
            _ ≤ P.natDegree := Polynomial.card_roots' P
            _ ≤ r - 1 := by
              refine (Polynomial.natDegree_sub_le _ _).trans ?_
              simp
        have hEq : scalars = P.roots.toFinset :=
          Finset.eq_of_subset_of_card_le hsc_sub (by omega)
        have hak_in : ak ∈ scalars := by
          rw [hEq, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
          simp [P, hak_pow]
        obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hak_in
        refine ⟨c, fun x => ?_⟩
        have h1 := congrArg (fun f : K => f.1 x) hc
        exact h1.symm
      -- Every q ∈ Q acts as a scalar, so span {v₀} is Q-invariant of dim 1, contradiction!
      let L : Submodule (ZMod r) E := Submodule.span (ZMod r) ({v₀} : Set E)
      have hL_inv : ∀ q ∈ Q, ∀ x ∈ L, q x ∈ L := by
        intro q hq x hx
        obtain ⟨c, hc⟩ := hA_scal ⟨⟨q, hq⟩, hQA ⟨q, hq⟩⟩
        rw [hc x]; exact L.smul_mem c hx
      rcases hQ_irred L hL_inv with hbot | htop
      · have hv₀L : v₀ ∈ L := Submodule.subset_span rfl
        rw [hbot, Submodule.mem_bot] at hv₀L; exact hv₀ hv₀L
      · have hLdim : Module.finrank (ZMod r) L = 1 := finrank_span_singleton hv₀
        rw [htop, finrank_top, hdim] at hLdim; omega
    · -- Case 2: A-reducible -> minimal 1D A-submodule -> character orbit size 2^k ≤ 3 with k ≥ 1 -> 2^k = 2!
      -- Wait: if character orbit has size 2, then E = E_χ ⊕ E_{χ^q} has finrank = 2 * finrank E_χ, EVEN, contradicting dim E = 3!
      push Not at hAirred
      obtain ⟨U₀, hU₀inv, hU₀ne, hU₀top⟩ := hAirred
      let Asub : Subgroup (E ≃ₗ[ZMod r] E) := A.map Q.subtype
      have hAsub_inv : ∀ a ∈ Asub, ∀ x ∈ U₀, a x ∈ U₀ := by
        rintro _ ⟨a, ha, rfl⟩ x hx; exact hU₀inv a ha x hx
      obtain ⟨U₁, hU₁U₀, hU₁ne, hU₁invA, _⟩ := exists_irred_submodule Asub U₀ hU₀ne hAsub_inv
      have hU₁_lt : Module.finrank (ZMod r) U₁ < 3 := by
        have h1 := Submodule.finrank_mono hU₁U₀
        have h2 : Module.finrank (ZMod r) U₀ < 3 := by
          have := hdim ▸ Submodule.finrank_le U₀
          by_contra hge; exact hU₀top (Submodule.eq_top_of_finrank_eq (by omega))
        omega
      have hU₁_pos : 0 < Module.finrank (ZMod r) U₁ := by
        by_contra h0; exact hU₁ne (Submodule.finrank_eq_zero.mp (by omega))
      have hex1D : ∃ L : Submodule (ZMod r) E, Module.finrank (ZMod r) L = 1 ∧
          ∀ a ∈ A, ∀ x ∈ L, a.1 x ∈ L := by
        by_cases h1 : Module.finrank (ZMod r) U₁ = 1
        · exact ⟨U₁, h1, fun a ha x hx => hU₁invA a.1 ⟨a, ha, rfl⟩ x hx⟩
        · have hU₁2 : Module.finrank (ZMod r) U₁ = 2 := by omega
          have hnotQ : ∃ q ∈ Q, ∃ x ∈ U₁, q x ∉ U₁ := by
            by_contra hall; push Not at hall
            rcases hQ_irred U₁ hall with hbot | htop
            · exact hU₁ne hbot
            · rw [htop, finrank_top, hdim] at hU₁2; omega
          obtain ⟨q, hq, x₀, hx₀U, hx₀not⟩ := hnotQ
          let qU : Submodule (ZMod r) E := U₁.map q.toLinearMap
          have hqU_dim : Module.finrank (ZMod r) qU = 2 := by
            rw [LinearEquiv.finrank_map_eq, hU₁2]
          have hqU_inv : ∀ a ∈ A, ∀ x ∈ qU, a.1 x ∈ qU := by
            rintro a ha _ ⟨y, hy, rfl⟩
            have hconj : ⟨q, hq⟩⁻¹ * a * ⟨q, hq⟩ ∈ A := by
              simpa using hA_norm.conj_mem a ha ⟨q, hq⟩⁻¹
            refine ⟨(⟨q, hq⟩⁻¹ * a * ⟨q, hq⟩).1 y, hU₁invA _ ⟨_, hconj, rfl⟩ y hy, ?_⟩
            change q (q⁻¹ (a.1 (q y))) = a.1 (q y)
            exact LinearEquiv.apply_symm_apply q _
          let L := U₁ ⊓ qU
          have hL_lt : Module.finrank (ZMod r) L < 2 := by
            have hle : Module.finrank (ZMod r) L ≤ 2 := hU₁2 ▸ Submodule.finrank_mono inf_le_left
            by_contra hge
            have hEq : L = U₁ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
            have hEq2 : U₁ = qU := Submodule.eq_of_le_of_finrank_eq (hEq ▸ inf_le_right) (by omega)
            exact hx₀not (hEq2.symm ▸ ⟨x₀, hx₀U, rfl⟩)
          have hL_ge : 1 ≤ Module.finrank (ZMod r) L := by
            have hsum := Submodule.finrank_sup_add_finrank_inf_eq U₁ qU
            have hsup_le : Module.finrank (ZMod r) ↥(U₁ ⊔ qU) ≤ 3 :=
              hdim ▸ Submodule.finrank_le (U₁ ⊔ qU)
            show 1 ≤ Module.finrank (ZMod r) ↥(U₁ ⊓ qU)
            omega
          exact ⟨L, by omega, fun a ha x hx => ⟨hU₁invA a.1 ⟨a, ha, rfl⟩ x hx.1, hqU_inv a ha x hx.2⟩⟩
      obtain ⟨L, hL1, hLinvA⟩ := hex1D
      obtain ⟨u₀, hu₀L, hu₀0⟩ : ∃ u₀ : E, u₀ ∈ L ∧ u₀ ≠ 0 := by
        have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := ZMod r) (by omega)
        obtain ⟨⟨u, hu⟩, hne⟩ := exists_ne (0 : L)
        exact ⟨u, hu, fun h => hne (Subtype.ext h)⟩
      have hLspan : Submodule.span (ZMod r) ({⟨u₀, hu₀L⟩} : Set L) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [hL1, finrank_span_singleton]; exact fun h => hu₀0 (congrArg Subtype.val h))
      have hchar_ex : ∀ a : A, ∃ c : ZMod r, a.1.1 u₀ = c • u₀ := fun a => by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
          (show (⟨a.1.1 u₀, hLinvA a.1 a.2 u₀ hu₀L⟩ : L) ∈ _ by rw [hLspan]; trivial)
        exact ⟨c, (congrArg Subtype.val hc).symm⟩
      let χ : A → ZMod r := fun a => Classical.choose (hchar_ex a)
      have hχ : ∀ a : A, a.1.1 u₀ = χ a • u₀ := fun a => Classical.choose_spec (hchar_ex a)
      let Eχ : Submodule (ZMod r) E :=
        { carrier := {x : E | ∀ a : A, a.1.1 x = χ a • x}
          add_mem' := fun hx hy a => by rw [map_add, hx a, hy a, smul_add]
          zero_mem' := fun a => by rw [map_zero, smul_zero]
          smul_mem' := fun c _ hx a => by rw [map_smul, hx a, smul_comm] }
      have hu₀E : u₀ ∈ Eχ := hχ
      let Stab : Subgroup Q :=
        { carrier := {q : Q | ∀ a : A, χ ⟨q⁻¹ * a * q, by simpa using hA_norm.conj_mem a.1 a.2 q⁻¹⟩ = χ a}
          one_mem' := fun a => congrArg χ (Subtype.ext (by group))
          mul_mem' := fun {q₁ q₂} hq₁ hq₂ a => by
            have h1 := hq₂ ⟨q₁⁻¹ * a * q₁, by simpa using hA_norm.conj_mem a.1 a.2 q₁⁻¹⟩
            rw [← hq₁ a, ← h1]; exact congrArg χ (Subtype.ext (by group))
          inv_mem' := fun {q} hq a => by
            have h1 := hq ⟨q * a * q⁻¹, hA_norm.conj_mem a.1 a.2 q⟩
            rw [← h1]; exact congrArg χ (Subtype.ext (by group)) }
      by_cases hStab_top : Stab = ⊤
      · have hEχ_inv : ∀ q ∈ Q, ∀ x ∈ Eχ, q x ∈ Eχ := by
          intro q hq x hx a
          have hst : (⟨q, hq⟩ : Q) ∈ Stab := hStab_top.symm ▸ trivial
          have ha' : (⟨q, hq⟩ : Q)⁻¹ * a.1 * ⟨q, hq⟩ ∈ A := by
            simpa using hA_norm.conj_mem a.1 a.2 (⟨q, hq⟩ : Q)⁻¹
          have h2 := congrArg q (hx ⟨_, ha'⟩)
          change q (q⁻¹ (a.1.1 (q x))) = q (χ ⟨_, ha'⟩ • x) at h2
          rw [show q (q⁻¹ (a.1.1 (q x))) = a.1.1 (q x) from LinearEquiv.apply_symm_apply q _,
            map_smul, hst a] at h2; exact h2
        have hEχ_top : Eχ = ⊤ := (hQ_irred Eχ hEχ_inv).resolve_left fun h =>
          hu₀0 (by rw [h, Submodule.mem_bot] at hu₀E; exact hu₀E)
        have hQA : ∀ q : Q, q ∈ A := fun q => hA_self q fun a ha => by
          apply Subtype.ext; ext x
          have hx1 := (hEχ_top.symm ▸ trivial : x ∈ Eχ) ⟨a, ha⟩
          have hx2 := (hEχ_top.symm ▸ trivial : q.1 x ∈ Eχ) ⟨a, ha⟩
          change q.1 (a.1 x) = a.1 (q.1 x)
          rw [hx1, hx2, map_smul]
        rcases hQ_irred L (fun q hq x hx => hLinvA ⟨q, hq⟩ (hQA ⟨q, hq⟩) x hx) with hbot | htop
        · rw [hbot, Submodule.mem_bot] at hu₀L; exact hu₀0 hu₀L
        · rw [htop, finrank_top, hdim] at hL1; omega
      · -- Stab < Q -> index = 2^k ≥ 2; since dim E = 3, index MUST be 2!
        -- Then E_sum := Eχ ⊔ q•Eχ is nonzero Q-invariant, so E = Eχ ⊕ q•Eχ has even dimension, contradicting dim E = 3!
        have hidx_gt : 1 < Stab.index := by
          by_contra hle
          have hpos : 0 < Stab.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
          exact hStab_top (Subgroup.index_eq_one.mp (by omega))
        obtain ⟨k, hk⟩ := hQp.exists_card_eq
        have hmul : Stab.index * Nat.card Stab = Nat.card Q := Subgroup.index_mul_card Stab
        have hdvd : Stab.index ∣ 2 ^ k := by rw [← hk]; exact ⟨_, hmul.symm⟩
        obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
        have hj1 : 1 ≤ j := by
          by_contra h0; have : j = 0 := by omega
          rw [this, pow_zero] at hj; omega
        -- Same linear independence shows Stab.index ≤ 3, so Stab.index = 2!
        let reps : Q ⧸ Stab → Q := Quotient.out
        let χ_cos : (Q ⧸ Stab) → A → ZMod r := fun q a =>
          χ ⟨(reps q)⁻¹ * a * (reps q), by simpa using hA_norm.conj_mem a.1 a.2 (reps q)⁻¹⟩
        let v_cos : (Q ⧸ Stab) → E := fun q => (reps q).1 u₀
        have hχ_dist : ∀ i j : Q ⧸ Stab, i ≠ j → ∃ a : A, χ_cos i a ≠ χ_cos j a := by
          intro i j hne; by_contra hall; push Not at hall; apply hne
          have hmem2 : (reps i)⁻¹ * (reps j) ∈ Stab := by
            intro a
            have h1 := hall ⟨(reps i) * a.1 * (reps i)⁻¹, hA_norm.conj_mem a.1 a.2 (reps i)⟩
            simp only [χ_cos] at h1
            have h2' : (⟨((reps i)⁻¹ * (reps j))⁻¹ * a.1 * ((reps i)⁻¹ * (reps j)),
                by simpa using hA_norm.conj_mem a.1 a.2 ((reps i)⁻¹ * (reps j))⁻¹⟩ : A) =
              ⟨(reps j)⁻¹ * ((reps i) * a.1 * (reps i)⁻¹) * (reps j),
                by simpa using hA_norm.conj_mem _ (hA_norm.conj_mem a.1 a.2 (reps i)) (reps j)⁻¹⟩ :=
              Subtype.ext (by group)
            have h3' : (⟨(reps i)⁻¹ * ((reps i) * a.1 * (reps i)⁻¹) * (reps i),
                by simpa using hA_norm.conj_mem _ (hA_norm.conj_mem a.1 a.2 (reps i)) (reps i)⁻¹⟩ : A) = a :=
              Subtype.ext (by group)
            rw [h2', ← h1, h3']
          have heq := QuotientGroup.eq.mpr hmem2
          change ⟦Quotient.out i⟧ = ⟦Quotient.out j⟧ at heq
          rwa [Quotient.out_eq, Quotient.out_eq] at heq
        have hlin : LinearIndependent (ZMod r) v_cos := by
          rw [Fintype.linearIndependent_iff]; intro g hg q
          have hzero := sum_eigenspaces_eq_zero (fun a : A => a.1.1) Finset.univ χ_cos
            (fun i => g i • v_cos i)
            (fun i _ j _ hne => hχ_dist i j hne)
            (fun i _ a => by
              rw [map_smul, smul_comm]; congr 1
              have h2 := congrArg (reps i).1 (hχ ⟨(reps i)⁻¹ * a.1 * (reps i),
                by simpa using hA_norm.conj_mem a.1 a.2 (reps i)⁻¹⟩)
              change (reps i).1 ((reps i).1⁻¹ (a.1.1 ((reps i).1 u₀))) =
                (reps i).1 (χ_cos i a • u₀) at h2
              rw [show (reps i).1 ((reps i).1⁻¹ (a.1.1 ((reps i).1 u₀))) = a.1.1 ((reps i).1 u₀)
                from LinearEquiv.apply_symm_apply (reps i).1 _, map_smul] at h2; exact h2)
            hg q (Finset.mem_univ q)
          exact (smul_eq_zero.mp hzero).resolve_right fun h =>
            hu₀0 ((reps q).1.injective (h.trans (map_zero _).symm))
        have hcard_idx : Fintype.card (Q ⧸ Stab) = Stab.index := by
          rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
        have hidx_le : Stab.index ≤ 3 := hdim ▸ hcard_idx ▸ hlin.fintype_card_le_finrank
        have hidx2 : Stab.index = 2 := by
          have hj_lt : j < 2 := by
            by_contra hge
            have h4 : 4 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 2 ≤ j)
            omega
          have : j = 1 := by omega
          rw [hj, this, pow_one]
        -- Pick q₀ ∈ Q \ Stab, then Eχ ⊔ (Eχ.map q₀) is Q-invariant and disjoint, so dim = 2 * dim Eχ ≠ 3!
        have hexq₀ : ∃ q₀ : Q, q₀ ∉ Stab := by
          by_contra hall; push Not at hall
          exact hStab_top (eq_top_iff.mpr fun q _ => hall q)
        obtain ⟨q₀, hq₀⟩ := hexq₀
        have hcos : ∀ q : Q, q ∈ Stab ∨ q₀⁻¹ * q ∈ Stab := by
          intro q
          have hne : ((1 : Q) : Q ⧸ Stab) ≠ (q₀ : Q ⧸ Stab) := fun h =>
            hq₀ (by simpa using QuotientGroup.eq.mp h)
          have hall : ∀ c : Q ⧸ Stab, c = ((1 : Q) : Q ⧸ Stab) ∨ c = (q₀ : Q ⧸ Stab) := by
            intro c
            by_contra hboth; push Not at hboth
            have h3 : ({((1 : Q) : Q ⧸ Stab), (q₀ : Q ⧸ Stab), c} : Finset (Q ⧸ Stab)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hboth.2.symm]
              · simp [hne, hboth.1.symm]
            have hle := Finset.card_le_univ ({((1 : Q) : Q ⧸ Stab), (q₀ : Q ⧸ Stab), c} : Finset (Q ⧸ Stab))
            rw [h3, Fintype.card_eq_nat_card, ← Subgroup.index_eq_card, hidx2] at hle; omega
          rcases hall (q : Q ⧸ Stab) with h1 | h2'
          · left; simpa using QuotientGroup.eq.mp h1.symm
          · right; exact QuotientGroup.eq.mp h2'.symm
        let E₂ : Submodule (ZMod r) E := Eχ.map q₀.1.toLinearMap
        have hEχ_stab : ∀ s ∈ Stab, ∀ x ∈ Eχ, s.1 x ∈ Eχ := by
          intro s hs x hx a
          have ha' : s⁻¹ * a.1 * s ∈ A := by simpa using hA_norm.conj_mem a.1 a.2 s⁻¹
          have h2 := congrArg s.1 (hx ⟨_, ha'⟩)
          change s.1 (s.1⁻¹ (a.1.1 (s.1 x))) = s.1 (χ ⟨_, ha'⟩ • x) at h2
          rw [show s.1 (s.1⁻¹ (a.1.1 (s.1 x))) = a.1.1 (s.1 x)
            from LinearEquiv.apply_symm_apply s.1 _, map_smul, hs a] at h2; exact h2
        have hq₀sq : q₀ * q₀ ∈ Stab := by
          rcases hcos (q₀ * q₀) with h1 | h2
          · exact h1
          · exfalso; apply hq₀; simpa using h2
        have hconj_stab : ∀ s ∈ Stab, q₀⁻¹ * s * q₀ ∈ Stab := by
          intro s hs
          rcases hcos (q₀⁻¹ * s * q₀) with h1 | h2
          · exact h1
          · exfalso
            have h3 : (q₀ * q₀) * (q₀⁻¹ * (q₀⁻¹ * s * q₀)) ∈ Stab := Stab.mul_mem hq₀sq h2
            have h4 : (q₀ * q₀) * (q₀⁻¹ * (q₀⁻¹ * s * q₀)) = s * q₀ := by group
            rw [h4] at h3
            have h5 : s⁻¹ * (s * q₀) ∈ Stab := Stab.mul_mem (Stab.inv_mem hs) h3
            exact hq₀ (by simpa using h5)
        have hsup_inv : ∀ q ∈ Q, ∀ x ∈ Eχ ⊔ E₂, q x ∈ Eχ ⊔ E₂ := by
          intro q hq x hx
          obtain ⟨x₁, hx₁, _, ⟨x₂, hx₂, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
          rw [map_add]
          rcases hcos ⟨q, hq⟩ with hst | hst
          · refine Submodule.add_mem_sup (hEχ_stab ⟨q, hq⟩ hst x₁ hx₁) ?_
            have hmem : q₀⁻¹ * ⟨q, hq⟩ * q₀ ∈ Stab := hconj_stab ⟨q, hq⟩ hst
            refine ⟨(q₀⁻¹ * ⟨q, hq⟩ * q₀).1 x₂, hEχ_stab _ hmem x₂ hx₂, ?_⟩
            change q₀.1 (q₀.1⁻¹ (q (q₀.1 x₂))) = q (q₀.1 x₂)
            exact LinearEquiv.apply_symm_apply q₀.1 _
          · have h1 : q x₁ ∈ E₂ :=
              ⟨(q₀⁻¹ * ⟨q, hq⟩).1 x₁, hEχ_stab _ hst x₁ hx₁, by
                change q₀.1 (q₀.1⁻¹ (q x₁)) = q x₁; exact LinearEquiv.apply_symm_apply q₀.1 _⟩
            have h2 : q (q₀.1 x₂) ∈ Eχ := by
              have hmem : ⟨q, hq⟩ * q₀ ∈ Stab := by
                have hmul' : ⟨q, hq⟩ * q₀ = (q₀ * q₀) * (q₀⁻¹ * (q₀⁻¹ * ⟨q, hq⟩) * q₀) := by group
                rw [hmul']; exact Stab.mul_mem hq₀sq (hconj_stab _ hst)
              exact hEχ_stab _ hmem x₂ hx₂
            rw [add_comm]; exact Submodule.add_mem_sup h2 h1
        have hsup_top : Eχ ⊔ E₂ = ⊤ := (hQ_irred (Eχ ⊔ E₂) hsup_inv).resolve_left fun h => by
          have : u₀ ∈ Eχ ⊔ E₂ := Submodule.mem_sup_left hu₀E
          rw [h, Submodule.mem_bot] at this; exact hu₀0 this
        have hdisj : Eχ ⊓ E₂ = ⊥ := by
          rw [Submodule.eq_bot_iff]; rintro x ⟨hx₁, ⟨y, hy, rfl⟩⟩
          have hne_χ : ∃ a : A, χ ⟨q₀⁻¹ * a * q₀, by simpa using hA_norm.conj_mem a.1 a.2 q₀⁻¹⟩ ≠ χ a := by
            by_contra hall; push Not at hall; exact hq₀ hall
          obtain ⟨a, ha⟩ := hne_χ
          have h1 : a.1.1 (q₀.1 y) = χ a • q₀.1 y := hx₁ a
          have h2 : a.1.1 (q₀.1 y) = χ ⟨q₀⁻¹ * a * q₀, by simpa using hA_norm.conj_mem a.1 a.2 q₀⁻¹⟩ • q₀.1 y := by
            have := congrArg q₀.1 (hy ⟨q₀⁻¹ * a * q₀, by simpa using hA_norm.conj_mem a.1 a.2 q₀⁻¹⟩)
            change q₀.1 (q₀.1⁻¹ (a.1.1 (q₀.1 y))) = q₀.1 (_ • y) at this
            rw [show q₀.1 (q₀.1⁻¹ (a.1.1 (q₀.1 y))) = a.1.1 (q₀.1 y)
              from LinearEquiv.apply_symm_apply q₀.1 _, map_smul] at this; exact this
          have hsub : (χ ⟨q₀⁻¹ * a * q₀, by simpa using hA_norm.conj_mem a.1 a.2 q₀⁻¹⟩ - χ a) • q₀.1 y = 0 := by
            rw [sub_smul, ← h2, ← h1, sub_self]
          exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ha)
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq Eχ E₂
        rw [hsup_top, hdisj, finrank_top, finrank_bot, hdim, LinearEquiv.finrank_map_eq] at hsum
        omega
  · -- U has dim 1 or 2, so Maschke gives E = L ⊕ W with dim L = 1, dim W = 2
    obtain ⟨W, hUW, hWinv⟩ := exists_invariant_compl Q (card_ne_zero_zmod h2r Q hQp) U hUinv
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hUW.codisjoint.eq_top, hUW.disjoint.eq_bot, finrank_top, finrank_bot, hdim] at hsum
    by_cases hU1 : Module.finrank (ZMod r) U = 1
    · exact ⟨U, W, hUW, hU1, by omega, hUinv, hWinv⟩
    · exact ⟨W, U, hUW.symm, by omega, by omega, hWinv, hUinv⟩

/-- For `r % 3 = 2`, every `3`-group `Q` on `E` of dimension `3` is abelian and `Nat.card (Bad Q w) ≤ r`. -/
lemma three_pgroup_mod_two_bound (hr3 : r % 3 = 2)
    (Q : Subgroup (E ≃ₗ[ZMod r] E)) (hQp : IsPGroup 3 Q)
    (hdim : Module.finrank (ZMod r) E = 3) (w : E) :
    Nat.card (Bad Q w) ≤ r := by
  classical
  have h3r : 3 ≠ r := fun h => by omega
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod r] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod r] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype Q := Fintype.ofFinite Q
  by_cases hQbot : Q = ⊥
  · rw [hQbot, Bad, good_of_eq_bot, Set.compl_univ]; simp
  -- First show Q is abelian: if reducible (L ⊕ W, dim 1 + 2), then Q|_W is abelian (since 3 > 2), so Q is abelian!
  -- If irreducible: A-irreducible gives 3 ∣ r^3 - 1 (false since r % 3 = 2 -> r^3 - 1 ≡ 1 mod 3!),
  -- A-reducible gives 1D A-subspace with character A → (ZMod r)ˣ (order 3^k ∣ r - 1 ≡ 1 mod 3 -> χ = 1 -> Stab = Q -> contradiction!).
  have hQ_ab : ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a := by
    have hE_ne : (⊤ : Submodule (ZMod r) E) ≠ ⊥ := by
      intro h; have := congrArg (fun M : Submodule (ZMod r) E => Module.finrank (ZMod r) M) h
      rw [finrank_top, finrank_bot, hdim] at this; omega
    obtain ⟨U, _, hUne, hUinv, hUirred⟩ := exists_irred_submodule Q ⊤ hE_ne (fun _ _ _ _ => trivial)
    have hU_pos : 0 < Module.finrank (ZMod r) U := by
      by_contra h0; exact hUne (Submodule.finrank_eq_zero.mp (by omega))
    have hU_le : Module.finrank (ZMod r) U ≤ 3 := hdim ▸ Submodule.finrank_le U
    by_cases hU3 : Module.finrank (ZMod r) U = 3
    · exfalso
      have hUtop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
      have hQ_irred : ∀ M : Submodule (ZMod r) E, (∀ q ∈ Q, ∀ x ∈ M, q x ∈ M) → M = ⊥ ∨ M = ⊤ :=
        fun M hM => by simpa [hUtop] using hUirred M (hUtop.symm ▸ le_top) hM
      obtain ⟨A, hA_norm, hA_ab, hA_self⟩ := exists_selfCentralizing_abelian_normal hQp
      have h3ndvd1 : ¬ 3 ∣ r - 1 := by omega
      have h3ndvd3 : ¬ 3 ∣ r ^ 3 - 1 := by
        have hr1 : 1 ≤ r := (Fact.out : r.Prime).one_le
        have h1 : (r ^ 3 - 1) % 3 = 1 := by
          have : r ^ 3 % 3 = 2 := by
            have := Nat.pow_mod r 3 3; rw [hr3] at this; exact this
          omega
        omega
      by_cases hAirred : ∀ M : Submodule (ZMod r) E, (∀ a ∈ A, ∀ x ∈ M, a.1 x ∈ M) → M = ⊥ ∨ M = ⊤
      · -- A-irreducible -> if A ≠ ⊥ then 3 ∣ r^3 - 1, contradiction! If A = ⊥ then Q = A = ⊥, contradiction!
        by_cases hA_bot : A = ⊥
        · apply hQbot; rw [Subgroup.eq_bot_iff_forall]
          intro q hq
          have : (⟨q, hq⟩ : Q) ∈ A := hA_self ⟨q, hq⟩ fun a ha => by
            rw [hA_bot, Subgroup.mem_bot] at ha; subst ha; simp
          rw [hA_bot, Subgroup.mem_bot] at this
          exact congrArg Subtype.val this
        · let ψ : A →* (E ≃ₗ[ZMod r] E) := Q.subtype.comp A.subtype
          let Asub : Subgroup (E ≃ₗ[ZMod r] E) := ψ.range
          have hAsub_p : IsPGroup 3 Asub :=
            (hQp.to_subgroup A).of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
          have hAsub_ab : ∀ a ∈ Asub, ∀ b ∈ Asub, a * b = b * a := by
            rintro _ ⟨⟨a, ha⟩, rfl⟩ _ ⟨⟨b, hb⟩, rfl⟩
            exact congrArg Subtype.val (hA_ab a ha b hb)
          have hAsub_nt : ∃ a ∈ Asub, ∃ x ∈ (⊤ : Submodule (ZMod r) E), a x ≠ x := by
            by_contra hall; push Not at hall
            apply hA_bot; rw [Subgroup.eq_bot_iff_forall]
            intro a ha; apply Subtype.ext; ext x
            exact hall a.1 ⟨⟨a, ha⟩, rfl⟩ x trivial
          have hdvd := abelian_irred_prime_dvd_card_sub_one Asub hAsub_p hAsub_ab ⊤
            (fun _ _ _ _ => trivial) (fun U _ hU => hAirred U fun a ha x hx => hU a.1 ⟨⟨a, ha⟩, rfl⟩ x hx)
            hAsub_nt
          rw [natCard_eq_pow_finrank_zmod, finrank_top, hdim] at hdvd
          exact h3ndvd3 hdvd
      · -- A-reducible -> 1D A-submodule L -> 3 ∤ r - 1 -> A acts trivially on L -> χ = 1 -> Stab = Q -> A = ⊥ -> Q = ⊥!
        push Not at hAirred
        obtain ⟨U₀, hU₀inv, hU₀ne, hU₀top⟩ := hAirred
        let ψ : A →* (E ≃ₗ[ZMod r] E) := Q.subtype.comp A.subtype
        let Asub : Subgroup (E ≃ₗ[ZMod r] E) := ψ.range
        have hAsub_p : IsPGroup 3 Asub :=
          (hQp.to_subgroup A).of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
        obtain ⟨U₁, hU₁U₀, hU₁ne, hU₁invA, _⟩ := exists_irred_submodule Asub U₀ hU₀ne
          (by rintro _ ⟨⟨a, ha⟩, rfl⟩ x hx; exact hU₀inv a ha x hx)
        have hU₁_lt : Module.finrank (ZMod r) U₁ < 3 := by
          have h1 := Submodule.finrank_mono hU₁U₀
          have h2 : Module.finrank (ZMod r) U₀ < 3 := by
            have := hdim ▸ Submodule.finrank_le U₀
            by_contra hge; exact hU₀top (Submodule.eq_top_of_finrank_eq (by omega))
          omega
        have hU₁_pos : 0 < Module.finrank (ZMod r) U₁ := by
          by_contra h0; exact hU₁ne (Submodule.finrank_eq_zero.mp (by omega))
        have hex1D : ∃ L : Submodule (ZMod r) E, Module.finrank (ZMod r) L = 1 ∧
            ∀ a ∈ Asub, ∀ x ∈ L, a x ∈ L := by
          by_cases h1 : Module.finrank (ZMod r) U₁ = 1
          · exact ⟨U₁, h1, hU₁invA⟩
          · have hU₁2 : Module.finrank (ZMod r) U₁ = 2 := by omega
            have hnotQ : ∃ q ∈ Q, ∃ x ∈ U₁, q x ∉ U₁ := by
              by_contra hall; push Not at hall
              rcases hQ_irred U₁ hall with hbot | htop
              · exact hU₁ne hbot
              · rw [htop, finrank_top, hdim] at hU₁2; omega
            obtain ⟨q, hq, x₀, hx₀U, hx₀not⟩ := hnotQ
            let qU : Submodule (ZMod r) E := U₁.map q.toLinearMap
            have hqU_dim : Module.finrank (ZMod r) qU = 2 := by
              rw [LinearEquiv.finrank_map_eq, hU₁2]
            have hqU_inv : ∀ a ∈ Asub, ∀ x ∈ qU, a x ∈ qU := by
              rintro _ ⟨⟨a, ha⟩, rfl⟩ _ ⟨y, hy, rfl⟩
              have hconj : ⟨q, hq⟩⁻¹ * a * ⟨q, hq⟩ ∈ A := by
                simpa using hA_norm.conj_mem a ha ⟨q, hq⟩⁻¹
              refine ⟨(⟨q, hq⟩⁻¹ * a * ⟨q, hq⟩).1 y, hU₁invA _ ⟨⟨_, hconj⟩, rfl⟩ y hy, ?_⟩
              change q (q⁻¹ (a.1 (q y))) = a.1 (q y)
              exact LinearEquiv.apply_symm_apply q _
            let L := U₁ ⊓ qU
            have hL_lt : Module.finrank (ZMod r) L < 2 := by
              have hle : Module.finrank (ZMod r) L ≤ 2 := hU₁2 ▸ Submodule.finrank_mono inf_le_left
              by_contra hge
              have hEq : L = U₁ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
              have hEq2 : U₁ = qU := Submodule.eq_of_le_of_finrank_eq (hEq ▸ inf_le_right) (by omega)
              exact hx₀not (hEq2.symm ▸ ⟨x₀, hx₀U, rfl⟩)
            have hL_ge : 1 ≤ Module.finrank (ZMod r) L := by
              have hsum := Submodule.finrank_sup_add_finrank_inf_eq U₁ qU
              have hsup_le : Module.finrank (ZMod r) ↥(U₁ ⊔ qU) ≤ 3 :=
                hdim ▸ Submodule.finrank_le (U₁ ⊔ qU)
              show 1 ≤ Module.finrank (ZMod r) ↥(U₁ ⊓ qU)
              omega
            exact ⟨L, by omega, fun a ha x hx => ⟨hU₁invA a ha x hx.1, hqU_inv a ha x hx.2⟩⟩
        obtain ⟨L, hL1, hLinvA⟩ := hex1D
        have htrivL := dim1_trivial_of_not_dvd h3r Asub hAsub_p L hL1 hLinvA h3ndvd1
        -- Fixed space of A is Q-invariant and contains L ≠ ⊥, so Fix(A) = ⊤ -> A = ⊥ -> Q = ⊥!
        let FixA : Submodule (ZMod r) E :=
          { carrier := {x : E | ∀ a ∈ Asub, a x = x}
            add_mem' := fun hx hy a ha => by rw [map_add, hx a ha, hy a ha]
            zero_mem' := fun a _ => map_zero a
            smul_mem' := fun c _ hx a ha => by rw [map_smul, hx a ha] }
        have hFix_inv : ∀ q ∈ Q, ∀ x ∈ FixA, q x ∈ FixA := by
          rintro q hq x hx _ ⟨⟨a, ha⟩, rfl⟩
          have hconj : ⟨q, hq⟩⁻¹ * a * ⟨q, hq⟩ ∈ A := by
            simpa using hA_norm.conj_mem a ha ⟨q, hq⟩⁻¹
          have h1 := hx _ ⟨⟨_, hconj⟩, rfl⟩
          have h2 := congrArg q h1
          change q (q⁻¹ (a.1 (q x))) = q x at h2
          rwa [show q (q⁻¹ (a.1 (q x))) = a.1 (q x) from LinearEquiv.apply_symm_apply q _] at h2
        have hFix_ne : FixA ≠ ⊥ := by
          intro hbot
          have hL_le : L ≤ FixA := fun x hx a ha => htrivL a ha x hx
          have : L = ⊥ := le_bot_iff.mp (hbot ▸ hL_le)
          rw [this, finrank_bot] at hL1; omega
        have hFix_top : FixA = ⊤ := (hQ_irred FixA hFix_inv).resolve_left hFix_ne
        have hA_bot : A = ⊥ := by
          rw [Subgroup.eq_bot_iff_forall]; intro a ha; apply Subtype.ext; ext x
          exact (hFix_top.symm ▸ trivial : x ∈ FixA) a.1 ⟨⟨a, ha⟩, rfl⟩
        apply hQbot; rw [Subgroup.eq_bot_iff_forall]; intro q hq
        have : (⟨q, hq⟩ : Q) ∈ A := hA_self ⟨q, hq⟩ fun a ha => by
          rw [hA_bot, Subgroup.mem_bot] at ha; subst ha; simp
        rw [hA_bot, Subgroup.mem_bot] at this; exact congrArg Subtype.val this
    · -- Reducible: E = L ⊕ W with dim L = 1, dim W = 2; Q|_L and Q|_W are both abelian!
      obtain ⟨W, hUW, hWinv⟩ := exists_invariant_compl Q (card_ne_zero_zmod h3r Q hQp) U hUinv
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
      rw [hUW.codisjoint.eq_top, hUW.disjoint.eq_bot, finrank_top, finrank_bot, hdim] at hsum
      have hUab : ∀ a ∈ Q, ∀ b ∈ Q, ∀ x ∈ U, a (b x) = b (a x) := by
        have : Finite (U ≃ₗ[ZMod r] U) :=
          Finite.of_injective (fun f : U ≃ₗ[ZMod r] U => (f : U → U))
            (fun f g h => LinearEquiv.ext (congrFun h))
        let φ := restrictHom Q U hUinv
        have hHp := hQp.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
        have hab := pgroup_abelian_of_gt_finrank h3r φ.range hHp (by omega) (by omega)
        intro a ha b hb x hx
        exact congrArg (fun f : U ≃ₗ[ZMod r] U => (f ⟨x, hx⟩).1)
          (hab (φ ⟨a, ha⟩) ⟨⟨a, ha⟩, rfl⟩ (φ ⟨b, hb⟩) ⟨⟨b, hb⟩, rfl⟩)
      have hWab : ∀ a ∈ Q, ∀ b ∈ Q, ∀ x ∈ W, a (b x) = b (a x) := by
        have : Finite (W ≃ₗ[ZMod r] W) :=
          Finite.of_injective (fun f : W ≃ₗ[ZMod r] W => (f : W → W))
            (fun f g h => LinearEquiv.ext (congrFun h))
        let φ := restrictHom Q W hWinv
        have hHp := hQp.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
        have hab := pgroup_abelian_of_gt_finrank h3r φ.range hHp (by omega) (by omega)
        intro a ha b hb x hx
        exact congrArg (fun f : W ≃ₗ[ZMod r] W => (f ⟨x, hx⟩).1)
          (hab (φ ⟨a, ha⟩) ⟨⟨a, ha⟩, rfl⟩ (φ ⟨b, hb⟩) ⟨⟨b, hb⟩, rfl⟩)
      intro a ha b hb; ext x
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (show x ∈ U ⊔ W by rw [hUW.codisjoint.eq_top]; trivial)
      simp only [LinearEquiv.mul_apply, map_add, hUab a ha b hb u hu, hWab a ha b hb v hv]
  -- Now apply abelian_dim3_bound!
  rcases abelian_dim3_bound h3r Q hQp hQbot hQ_ab hdim w with ⟨h1, _⟩ | ⟨_, _, h2⟩ | ⟨_, _, _, h3⟩
  · omega
  · exact h2
  · exact h3.trans (Fact.out : r.Prime).one_le

end IrredDichotomy

section NonAbelianBounds

variable {r : ℕ} [Fact r.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod r) E] [Finite E]

/-- Abstract counting lemma for a subgroup `Q ≤ GL(E)` with an index-2 subgroup `A ≤ Q`
acting freely on a `Q`-invariant subset `S ⊆ E`. -/
lemma index2_good_and_reg_bound
    (Q : Subgroup (E ≃ₗ[ZMod r] E)) (A : Subgroup Q)
    (hidx2 : ∀ q₁ q₂ : Q, q₁ ∉ A → q₂ ∉ A → q₁⁻¹ * q₂ ∈ A)
    (S : Set E) (hS_inv : ∀ q : Q, ∀ x ∈ S, q.1 x ∈ S)
    (m M : ℕ) (hM_even : 2 ∣ M) (hS_card : Nat.card S = M * m)
    (hA_free : ∀ a ∈ A, ∀ x ∈ S, a.1 x = x → a = 1)
    (hfix_card : ∀ q : Q, q ∉ A → (∃ x ∈ S, q.1 x = x) →
      Nat.card {x : E | x ∈ S ∧ q.1 x = x} = m)
    (hI_dvd : let I : Set Q := {q : Q | q ∉ A ∧ ∃ x ∈ S, q.1 x = x}
      Nat.card I = 0 ∨ Nat.card I ∣ M)
    (hI_conj : let I : Set Q := {q : Q | q ∉ A ∧ ∃ x ∈ S, q.1 x = x}
      ∀ q₀ ∈ I, Nat.card I ≤ 2 * Nat.card {q : Q | ∃ a ∈ A, a * q₀ * a⁻¹ = q}) :
    let I : Set Q := {q : Q | q ∉ A ∧ ∃ x ∈ S, q.1 x = x}
    (M - Nat.card I) * m ≤ Nat.card (Reg Q) ∧
    (∀ w ∈ S, (M / 2) * m ≤ Nat.card (Good Q w)) := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod r] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod r] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype Q := Fintype.ofFinite Q
  let I : Set Q := {q : Q | q ∉ A ∧ ∃ x ∈ S, q.1 x = x}
  let Ifin : Finset Q := Finset.univ.filter (fun q => q ∈ I)
  let Sfin : Finset E := Finset.univ.filter (fun x => x ∈ S)
  let FixFin : Q → Finset E := fun q => Sfin.filter (fun x => q.1 x = x)
  have hSfin_card : Sfin.card = M * m := by
    rw [← hS_card, Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype _).symm
  have hIfin_card : Ifin.card = Nat.card I := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype _).symm
  have hFix_card : ∀ q ∈ Ifin, (FixFin q).card = m := by
    intro q hq
    have hqI : q ∈ I := (Finset.mem_filter.mp hq).2
    have h1 := hfix_card q hqI.1 hqI.2
    rw [Nat.card_eq_fintype_card] at h1
    rw [← h1]
    have heq : FixFin q = Finset.univ.filter (fun x : E => x ∈ S ∧ q.1 x = x) := by
      ext x; simp [FixFin, Sfin]
    rw [heq, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
  have hFix_disj : Set.PairwiseDisjoint (Ifin : Set Q) FixFin := by
    intro q₁ hq₁ q₂ hq₂ hne
    change Disjoint (FixFin q₁) (FixFin q₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hq₁I : q₁ ∈ I := (Finset.mem_filter.mp hq₁).2
    have hq₂I : q₂ ∈ I := (Finset.mem_filter.mp hq₂).2
    have hxS : x ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2
    have h1 : q₁.1 x = x := (Finset.mem_filter.mp hx₁).2
    have h2 : q₂.1 x = x := (Finset.mem_filter.mp hx₂).2
    have hfix12 : (q₁⁻¹ * q₂).1 x = x := by
      change q₁.1⁻¹ (q₂.1 x) = x
      rw [h2]
      have := congrArg (fun y => (q₁.1⁻¹ : E ≃ₗ[ZMod r] E) y) h1
      simpa [LinearEquiv.symm_apply_apply] using this.symm
    have h12_eq : q₁⁻¹ * q₂ = 1 := hA_free _ (hidx2 q₁ q₂ hq₁I.1 hq₂I.1) x hxS hfix12
    exact hne (inv_mul_eq_one.mp h12_eq)
  have hbiUnion_card : ∀ J : Finset Q, J ⊆ Ifin → (J.biUnion FixFin).card = J.card * m := by
    intro J hJ
    rw [Finset.card_biUnion (hFix_disj.subset hJ)]
    calc ∑ q ∈ J, (FixFin q).card = ∑ _q ∈ J, m :=
          Finset.sum_congr rfl fun q hq => hFix_card q (hJ hq)
      _ = J.card * m := by rw [Finset.sum_const, smul_eq_mul]
  -- Regular elements in S
  have hreg_sub : ∀ x ∈ Sfin \ Ifin.biUnion FixFin, x ∈ Reg Q := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hxS : x ∈ S := (Finset.mem_filter.mp hx.1).2
    intro u hu hux
    by_cases huA : (⟨u, hu⟩ : Q) ∈ A
    · exact congrArg Subtype.val (hA_free ⟨u, hu⟩ huA x hxS hux)
    · exfalso
      apply hx.2
      rw [Finset.mem_biUnion]
      exact ⟨⟨u, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA, x, hxS, hux⟩,
        Finset.mem_filter.mpr ⟨hx.1, hux⟩⟩
  have hreg_bound : (M - Nat.card I) * m ≤ Nat.card (Reg Q) := by
    have hsub_card : (Sfin \ Ifin.biUnion FixFin).card ≤ Nat.card (Reg Q) := by
      have h1 : (Sfin \ Ifin.biUnion FixFin) ⊆ Finset.univ.filter (fun x => x ∈ Reg Q) :=
        fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreg_sub x hx⟩
      calc (Sfin \ Ifin.biUnion FixFin).card
          ≤ (Finset.univ.filter (fun x => x ∈ Reg Q)).card := Finset.card_le_card h1
        _ = Nat.card (Reg Q) := by rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    have hbi_sub : Ifin.biUnion FixFin ⊆ Sfin := by
      intro x hx
      obtain ⟨_, _, hx'⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hx').1
    have hsdiff : (Sfin \ Ifin.biUnion FixFin).card = Sfin.card - (Ifin.biUnion FixFin).card :=
      Finset.card_sdiff_of_subset hbi_sub
    rw [hsdiff, hSfin_card, hbiUnion_card Ifin Finset.Subset.rfl, hIfin_card, ← Nat.sub_mul] at hsub_card
    exact hsub_card
  refine ⟨hreg_bound, fun w hwS => ?_⟩
  by_cases hm0 : m = 0
  · rw [hm0, mul_zero]; exact Nat.zero_le _
  have hI_le_M : Nat.card I ≤ M := by
    have hbi_sub : Ifin.biUnion FixFin ⊆ Sfin := by
      intro x hx; obtain ⟨_, _, hx'⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hx').1
    have hle := Finset.card_le_card hbi_sub
    rw [hbiUnion_card Ifin Finset.Subset.rfl, hSfin_card, hIfin_card] at hle
    exact Nat.le_of_mul_le_mul_right hle (Nat.pos_of_ne_zero hm0)
  by_cases hw_fix : ∃ q₀ ∈ Ifin, q₀.1 w = w
  · -- w is fixed by q₀ ∈ I
    obtain ⟨q₀, hq₀_in, hq₀_fix⟩ := hw_fix
    have hq₀I : q₀ ∈ I := (Finset.mem_filter.mp hq₀_in).2
    let ConjSet : Set Q := {q : Q | ∃ g : Q, g * q₀ * g⁻¹ = q}
    let AOrb : Set Q := {q : Q | ∃ a ∈ A, a * q₀ * a⁻¹ = q}
    have hAOrb_sub : AOrb ⊆ ConjSet := fun _ ⟨a, _, ha⟩ => ⟨a, ha⟩
    have hConj_sub_I : ∀ q ∈ ConjSet, q ∈ I := by
      rintro q ⟨g, rfl⟩
      refine ⟨fun hmem => hq₀I.1 ?_, g.1 w, hS_inv g w hwS, ?_⟩
      · -- index-2 subgroup is normal!
        by_contra hgq
        have hq₀_notA : q₀ ∉ A := hq₀I.1
        -- Wait: g * q₀ * g⁻¹ ∈ A -> if g ∈ A then q₀ ∈ A; if g ∉ A then g⁻¹ ∈ Q \ A so g⁻¹ * (g * q₀) ∈ A -> q₀ ∈ A!
        by_cases hgA : g ∈ A
        · have : g⁻¹ * (g * q₀ * g⁻¹) * g ∈ A := A.mul_mem (A.mul_mem (A.inv_mem hgA) hmem) hgA
          have heq : g⁻¹ * (g * q₀ * g⁻¹) * g = q₀ := by group
          exact hq₀_notA (heq ▸ this)
        · have hg_inv_notA : g⁻¹ ∉ A := fun h => hgA (by simpa using A.inv_mem h)
          have h1 : g * q₀ ∈ A := by
            have := hidx2 g⁻¹ q₀ hg_inv_notA hq₀_notA
            simpa using this
          have h2 : (g * q₀ * g⁻¹)⁻¹ * (g * q₀) ∈ A := A.mul_mem (A.inv_mem hmem) h1
          have heq : (g * q₀ * g⁻¹)⁻¹ * (g * q₀) = g := by group
          exact hgA (heq ▸ h2)
      · change g.1 (q₀.1 (g.1⁻¹ (g.1 w))) = g.1 w
        rw [show g.1⁻¹ (g.1 w) = w from LinearEquiv.symm_apply_apply g.1 w, hq₀_fix]
    let J : Finset Q := Ifin.filter (fun q => q ∉ ConjSet)
    have hJ_sub : J ⊆ Ifin := Finset.filter_subset _ _
    have hConj_card_ge : Nat.card I ≤ 2 * (Ifin.filter (fun q => q ∈ ConjSet)).card := by
      have h1 : Nat.card I ≤ 2 * Nat.card AOrb := hI_conj q₀ hq₀I
      have h2 : Nat.card AOrb ≤ Nat.card ConjSet := Nat.card_mono (Set.toFinite _) hAOrb_sub
      have h3 : (Ifin.filter (fun q => q ∈ ConjSet)).card = Nat.card ConjSet := by
        have heq : Ifin.filter (fun q => q ∈ ConjSet) = Finset.univ.filter (fun q => q ∈ ConjSet) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ifin]
          exact ⟨fun h => h.2, fun h => ⟨hConj_sub_I q h, h⟩⟩
        rw [heq, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
      omega
    have hJ_card_le : J.card ≤ M / 2 := by
      have hpart : J.card + (Ifin.filter (fun q => q ∈ ConjSet)).card = Ifin.card := by
        have hdisj : Disjoint J (Ifin.filter (fun q => q ∈ ConjSet)) := by
          rw [Finset.disjoint_left]; intro q hq1 hq2
          exact (Finset.mem_filter.mp hq1).2 (Finset.mem_filter.mp hq2).2
        have hunion : J ∪ Ifin.filter (fun q => q ∈ ConjSet) = Ifin := by
          ext q; simp only [J, Finset.mem_union, Finset.mem_filter]
          tauto
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      rw [hIfin_card] at hpart
      omega
    have hgood_sub : ∀ x ∈ Sfin \ J.biUnion FixFin, x ∈ Good Q w := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      have hxS : x ∈ S := (Finset.mem_filter.mp hx.1).2
      by_cases hreg : x ∈ Reg Q
      · exact reg_subset_good Q w hreg
      · -- Some u ∈ Q \ {1} fixes x; since A is free on S, u ∉ A, so u ∈ I; since x ∉ J.biUnion FixFin, u ∈ ConjSet!
        have hex : ∃ u : Q, u ≠ 1 ∧ u.1 x = x := by
          by_contra hall; push Not at hall
          exact hreg fun u hu hux => by
            by_contra hu1
            exact hall ⟨u, hu⟩ (fun h => hu1 (congrArg Subtype.val h)) hux
        obtain ⟨u, hu1, hux⟩ := hex
        have hu_notA : u ∉ A := fun h => hu1 (hA_free u h x hxS hux)
        have huI : u ∈ Ifin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_notA, x, hxS, hux⟩
        have hu_conj : u ∈ ConjSet := by
          by_contra hnot
          apply hx.2
          rw [Finset.mem_biUnion]
          exact ⟨u, Finset.mem_filter.mpr ⟨huI, hnot⟩, Finset.mem_filter.mpr ⟨hx.1, hux⟩⟩
        obtain ⟨g, hg⟩ := hu_conj
        refine ⟨g.1, g.2, fun v hv hvx => ?_⟩
        by_cases hvA : (⟨v, hv⟩ : Q) ∈ A
        · have hv1 : v = 1 := congrArg Subtype.val (hA_free ⟨v, hv⟩ hvA x hxS hvx)
          rw [hv1]; rfl
        · have hv_eq_u : (⟨v, hv⟩ : Q) = u := by
            have hfix : (u⁻¹ * ⟨v, hv⟩).1 x = x := by
              change u.1⁻¹ (v x) = x; rw [hvx]
              have := congrArg (fun y => (u.1⁻¹ : E ≃ₗ[ZMod r] E) y) hux
              simpa [LinearEquiv.symm_apply_apply] using this.symm
            have h1 := hA_free _ (hidx2 u ⟨v, hv⟩ hu_notA hvA) x hxS hfix
            exact (inv_mul_eq_one.mp h1).symm
          have hv_eq : v = g.1 * q₀.1 * g.1⁻¹ := by
            have := congrArg Subtype.val (hv_eq_u.trans hg.symm)
            exact this
          rw [hv_eq]
          change g.1 (q₀.1 (g.1⁻¹ (g.1 w))) = g.1 w
          rw [show g.1⁻¹ (g.1 w) = w from LinearEquiv.symm_apply_apply g.1 w, hq₀_fix]
    have hbi_sub : J.biUnion FixFin ⊆ Sfin := by
      intro x hx; obtain ⟨_, _, hx'⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hx').1
    have hgood_card : (Sfin \ J.biUnion FixFin).card ≤ Nat.card (Good Q w) := by
      have h1 : (Sfin \ J.biUnion FixFin) ⊆ Finset.univ.filter (fun x => x ∈ Good Q w) :=
        fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood_sub x hx⟩
      calc (Sfin \ J.biUnion FixFin).card
          ≤ (Finset.univ.filter (fun x => x ∈ Good Q w)).card := Finset.card_le_card h1
        _ = Nat.card (Good Q w) := by rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    rw [Finset.card_sdiff_of_subset hbi_sub, hSfin_card, hbiUnion_card J hJ_sub, ← Nat.sub_mul] at hgood_card
    have hhalf : M / 2 ≤ M - J.card := by omega
    exact (Nat.mul_le_mul_right m hhalf).trans hgood_card
  · -- w is not fixed by any q₀ ∈ I, so w ∈ S \ ⋃ FixFin -> |I| * m < M * m -> |I| < M -> |I| ≤ M / 2!
    have hbi_sub : Ifin.biUnion FixFin ⊆ Sfin := fun x hx => by
      obtain ⟨_, _, hx'⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_filter.mp hx').1
    have hbi_ssub : Ifin.biUnion FixFin ⊂ Sfin := by
      refine (Finset.ssubset_iff_of_subset hbi_sub).mpr ?_
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS⟩, fun hw_in => ?_⟩
      obtain ⟨q₀, hq₀, hfix⟩ := Finset.mem_biUnion.mp hw_in
      exact hw_fix ⟨q₀, hq₀, (Finset.mem_filter.mp hfix).2⟩
    have hlt := Finset.card_lt_card hbi_ssub
    rw [hbiUnion_card Ifin Finset.Subset.rfl, hSfin_card, hIfin_card] at hlt
    have hI_lt : Nat.card I < M := Nat.lt_of_mul_lt_mul_right hlt
    have hI_le_half : Nat.card I ≤ M / 2 := by
      obtain ⟨m', rfl⟩ := hM_even
      have hI_dvd' : Nat.card I = 0 ∨ Nat.card I ∣ 2 * m' := hI_dvd
      rcases hI_dvd' with h0 | ⟨k, hk⟩
      · omega
      · change 2 * m' = Nat.card I * k at hk
        have hk2 : 2 ≤ k := by
          by_contra hk_lt
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl
          · rw [mul_zero] at hk; omega
          · rw [mul_one] at hk; omega
        have h2le : 2 * Nat.card I ≤ 2 * m' := by
          calc 2 * Nat.card I = Nat.card I * 2 := mul_comm _ _
            _ ≤ Nat.card I * k := Nat.mul_le_mul_left _ hk2
            _ = 2 * m' := hk.symm
        omega
    have hhalf : M / 2 ≤ M - Nat.card I := by omega
    exact ((Nat.mul_le_mul_right m hhalf).trans hreg_bound).trans
      (Nat.card_mono (Set.toFinite _) (reg_subset_good Q w))

/-- In any finite field `F`, the number of `n`-th roots of unity in `Fˣ` is at most `n` (`n ≠ 0`). -/
lemma card_pow_eq_one_le {F : Type*} [Field F] [Fintype F] (n : ℕ) (hn : n ≠ 0) :
    Nat.card {u : Fˣ // u ^ n = 1} ≤ n := by
  classical
  let P : Polynomial F := Polynomial.X ^ n - 1
  have hP_ne : P ≠ 0 := by
    intro h
    have hc := congrArg (fun p : Polynomial F => p.coeff n) h
    simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_one, hn] at hc
  have hinj : Function.Injective (fun u : {u : Fˣ // u ^ n = 1} => (u.1 : F)) :=
    fun a b h => Subtype.ext (Units.ext h)
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card {u : Fˣ // u ^ n = 1}
      = (Finset.univ.image (fun u : {u : Fˣ // u ^ n = 1} => (u.1 : F))).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ P.roots.toFinset.card := Finset.card_le_card fun _ hx => by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        rw [show (u.1 : F) ^ n = 1 from congrArg Units.val u.2, sub_self]
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ n := (Polynomial.natDegree_sub_le _ _).trans (by simp)

/-- Hilbert 90 for a finite field `F` of cardinality `r ^ 2`: every `u ∈ Fˣ` with `u ^ (r + 1) = 1`
is of the form `g * (g ^ r)⁻¹`, and the subgroup `{u : Fˣ | u ^ (r + 1) = 1}` has card `r + 1`. -/
lemma norm_one_subgroup_dim2 {F : Type*} [Field F] [Fintype F] (r : ℕ) [Fact r.Prime]
    (hcard : Fintype.card F = r ^ 2) :
    let U : Subgroup Fˣ :=
      { carrier := {u : Fˣ | u ^ (r + 1) = 1}
        one_mem' := one_pow _
        mul_mem' := fun {a b} ha hb => by
          change (a * b) ^ (r + 1) = 1; rw [mul_pow, ha, hb, mul_one]
        inv_mem' := fun {a} ha => by
          change a⁻¹ ^ (r + 1) = 1; rw [inv_pow, ha, inv_one] }
    Nat.card U = r + 1 ∧ ∀ u ∈ U, ∃ g : Fˣ, g * (g ^ r)⁻¹ = u := by
  classical
  have hr2 : 2 ≤ r := (Fact.out : r.Prime).two_le
  have hr1 : 1 ≤ r := (Fact.out : r.Prime).one_le
  have h1r2 : 1 ≤ r ^ 2 := one_le_pow₀ hr1
  let U : Subgroup Fˣ :=
    { carrier := {u : Fˣ | u ^ (r + 1) = 1}
      one_mem' := one_pow _
      mul_mem' := fun {a b} ha hb => by
        change (a * b) ^ (r + 1) = 1; rw [mul_pow, ha, hb, mul_one]
      inv_mem' := fun {a} ha => by
        change a⁻¹ ^ (r + 1) = 1; rw [inv_pow, ha, inv_one] }
  let ψ : Fˣ →* Fˣ :=
    { toFun := fun g => g * (g ^ r)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by rw [mul_pow, mul_inv]; exact mul_mul_mul_comm a b (a ^ r)⁻¹ (b ^ r)⁻¹ }
  have hψ_le : ψ.range ≤ U := by
    rintro _ ⟨g, rfl⟩
    show (g * (g ^ r)⁻¹) ^ (r + 1) = 1
    have hcard_u : Fintype.card Fˣ = r ^ 2 - 1 := by rw [Fintype.card_units, hcard]
    have hg_pow : g ^ (r ^ 2 - 1) = 1 := by
      have := pow_card_eq_one (x := g); rwa [hcard_u] at this
    have hmul_eq : g ^ (r + 1) = (g ^ r) ^ (r + 1) := by
      have hexp : r * (r + 1) = (r + 1) + (r ^ 2 - 1) := by zify [h1r2]; ring
      symm
      calc (g ^ r) ^ (r + 1) = g ^ (r * (r + 1)) := (pow_mul g r (r + 1)).symm
        _ = g ^ ((r + 1) + (r ^ 2 - 1)) := by rw [hexp]
        _ = g ^ (r + 1) * g ^ (r ^ 2 - 1) := pow_add g _ _
        _ = g ^ (r + 1) := by rw [hg_pow, mul_one]
    rw [mul_pow, inv_pow, ← hmul_eq, mul_inv_cancel]
  have hker_le : Fintype.card ψ.ker ≤ r - 1 := by
    let fker : ψ.ker → {u : Fˣ // u ^ (r - 1) = 1} := fun g =>
      ⟨g.1, by
        have hg : g.1 * (g.1 ^ r)⁻¹ = 1 := g.2
        have hg2 : g.1 ^ r = g.1 := (mul_inv_eq_one.mp hg).symm
        have h1 : g.1 ^ (r - 1) * g.1 = g.1 := by
          rw [← pow_succ, Nat.sub_add_cancel hr1, hg2]
        exact mul_right_cancel (h1.trans (one_mul g.1).symm)⟩
    have hinj : Function.Injective fker := fun a b h =>
      Subtype.ext (congrArg (fun x : {u : Fˣ // u ^ (r - 1) = 1} => x.1) h)
    have hle := Fintype.card_le_of_injective fker hinj
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hle
    rw [← Nat.card_eq_fintype_card]
    exact hle.trans (card_pow_eq_one_le (r - 1) (by omega))
  have hU_le : Fintype.card U ≤ r + 1 := by
    have he : Nat.card U = Nat.card {u : Fˣ // u ^ (r + 1) = 1} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
    rw [← Nat.card_eq_fintype_card, he]
    exact card_pow_eq_one_le (r + 1) (by omega)
  have hψ_card : Fintype.card ψ.range * Fintype.card ψ.ker = r ^ 2 - 1 := by
    have h1 := Subgroup.index_mul_card ψ.ker
    have hiso := QuotientGroup.quotientKerEquivRange ψ
    rw [Subgroup.index_eq_card, Nat.card_congr hiso.toEquiv, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units, hcard] at h1
    exact h1
  have hfac : r ^ 2 - 1 = (r + 1) * (r - 1) := by zify [hr1, h1r2]; ring
  have hψ_ge : r + 1 ≤ Fintype.card ψ.range := by
    have h1 : (r + 1) * (r - 1) = Fintype.card ψ.range * Fintype.card ψ.ker :=
      hfac.symm.trans hψ_card.symm
    have h2 : Fintype.card ψ.range * Fintype.card ψ.ker ≤ Fintype.card ψ.range * (r - 1) :=
      Nat.mul_le_mul_left _ hker_le
    exact Nat.le_of_mul_le_mul_right (h1.le.trans h2) (by omega)
  let emb : ψ.range → U := fun x => ⟨x.1, hψ_le x.2⟩
  have hemb_inj : Function.Injective emb := fun a b h =>
    Subtype.ext (congrArg (fun x : U => x.1) h)
  have hle_U : Fintype.card ψ.range ≤ Fintype.card U := Fintype.card_le_of_injective emb hemb_inj
  have hcard_eq : Fintype.card ψ.range = Fintype.card U := by omega
  have hU_eq : Nat.card U = r + 1 := by rw [Nat.card_eq_fintype_card]; omega
  refine ⟨hU_eq, fun u hu => ?_⟩
  have hbij : Function.Bijective emb :=
    (Fintype.bijective_iff_injective_and_card emb).mpr ⟨hemb_inj, hcard_eq⟩
  obtain ⟨⟨y, g, rfl⟩, hyu⟩ := hbij.2 ⟨u, hu⟩
  exact ⟨g, congrArg Subtype.val hyu⟩

/-- Semilinear case for a `2`-group `Q` on `dim E = 2` (`r` odd):
`A ⊴ Q` self-centralizing abelian normal of index `2` with `E` `A`-irreducible. -/
lemma two_pgroup_dim2_semilinear (h2r : 2 ≠ r)
    (Q : Subgroup (E ≃ₗ[ZMod r] E)) (hdim : Module.finrank (ZMod r) E = 2)
    (A : Subgroup Q) (hA_norm : A.Normal)
    (hA_ab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hA_self : ∀ q : Q, (∀ a ∈ A, q * a = a * q) → q ∈ A)
    (hA_irred : ∀ M : Submodule (ZMod r) E, (∀ a ∈ A, ∀ x ∈ M, a.1 x ∈ M) → M = ⊥ ∨ M = ⊤)
    (hcard_QA : Nat.card (Q ⧸ A) = 2)
    (w : E) (hw0 : w ≠ 0) :
    ((r + 1) / 2) * (r - 1) ≤ Nat.card (Good Q w) := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod r] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod r] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype Q := Fintype.ofFinite Q
  have hr_odd : r % 2 = 1 := by
    rcases (Fact.out : r.Prime).eq_two_or_odd with rfl | hodd
    · exact absurd rfl h2r
    · exact hodd
  have hr3 : 3 ≤ r := by have := (Fact.out : r.Prime).two_le; omega
  have hidx2 : ∀ q₁ q₂ : Q, q₁ ∉ A → q₂ ∉ A → q₁⁻¹ * q₂ ∈ A := by
    intro q₁ q₂ hq₁ hq₂
    have hcard2 : Fintype.card (Q ⧸ A) = 2 := by rw [← Nat.card_eq_fintype_card, hcard_QA]
    have hne : (1 : Q ⧸ A) ≠ (q₁ : Q ⧸ A) := fun h => hq₁ ((QuotientGroup.eq_one_iff q₁).mp h.symm)
    have hne2 : (1 : Q ⧸ A) ≠ (q₂ : Q ⧸ A) := fun h => hq₂ ((QuotientGroup.eq_one_iff q₂).mp h.symm)
    have heq : (q₁ : Q ⧸ A) = (q₂ : Q ⧸ A) := by
      by_contra h12
      have h3 : ({(1 : Q ⧸ A), (q₁ : Q ⧸ A), (q₂ : Q ⧸ A)} : Finset (Q ⧸ A)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h12]
        · simp [hne, hne2]
      have hle := Finset.card_le_univ ({(1 : Q ⧸ A), (q₁ : Q ⧸ A), (q₂ : Q ⧸ A)} : Finset (Q ⧸ A))
      rw [h3, hcard2] at hle; omega
    exact QuotientGroup.eq.mp heq
  let Gen : Set (Module.End (ZMod r) E) := (fun a : A => a.1.1.toLinearMap) '' Set.univ
  let K := Algebra.adjoin (ZMod r) Gen
  have hcomm_A : ∀ f ∈ K, ∀ a ∈ A, f * a.1.toLinearMap = a.1.toLinearMap * f := by
    intro f hf a ha
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨⟨b, hb⟩, _, rfl⟩; ext x
      simpa [Module.End.mul_apply] using congrArg (fun g : Q => g.1 x) (hA_ab b hb a ha)
    · intro c; ext x; simp [Algebra.algebraMap_eq_smul_one]
    · intro x y _ _ hx hy; rw [add_mul, mul_add, hx, hy]
    · intro x y _ _ hx hy; rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  have hK_comm : ∀ f ∈ K, ∀ g ∈ K, f * g = g * f := by
    intro f hf g hg
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨⟨a, ha⟩, _, rfl⟩; exact hcomm_A f hf a ha
    · intro c; ext x; simp [Algebra.algebraMap_eq_smul_one]
    · intro x y _ _ hx hy; rw [mul_add, add_mul, hx, hy]
    · intro x y _ _ hx hy; rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
  have hK_inj : ∀ f : K, f ≠ 0 → Function.Injective f.1 := by
    intro f hf; rw [← LinearMap.ker_eq_bot]
    have hker_inv : ∀ a ∈ A, ∀ x ∈ LinearMap.ker f.1, a.1 x ∈ LinearMap.ker f.1 := by
      intro a ha x hx; rw [LinearMap.mem_ker] at hx ⊢
      have h := congrArg (fun g : Module.End (ZMod r) E => g x) (hcomm_A f.1 f.2 a ha)
      simp only [Module.End.mul_apply, LinearEquiv.coe_toLinearMap] at h
      rw [h, hx, map_zero]
    rcases hA_irred (LinearMap.ker f.1) hker_inv with hbot | htop
    · exact hbot
    · exfalso; apply hf; apply Subtype.ext; ext x
      exact (htop.symm ▸ trivial : x ∈ LinearMap.ker f.1)
  have : Finite K := Finite.of_injective (fun f : K => (f.1 : E → E))
    (fun f g h => Subtype.ext (LinearMap.ext (congrFun h)))
  let : Fintype K := Fintype.ofFinite K
  have hE_nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ZMod r) (by omega)
  have hK_nt : Nontrivial K := by
    refine ⟨⟨1, 0, fun h => ?_⟩⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact hv (congrArg (fun f : K => f.1 v) h)
  let ev : K →ₗ[ZMod r] E := ⟨⟨fun f => f.1 w, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hev_bij : Function.Bijective ev := by
    refine ⟨fun f g h => by
      by_contra hne
      have hsub : (f - g).1 w = 0 := by change f.1 w - g.1 w = 0; exact sub_eq_zero.mpr h
      exact hw0 (hK_inj (f - g) (sub_ne_zero.mpr hne) (hsub.trans (map_zero _).symm)), ?_⟩
    have hrange_inv : ∀ a ∈ A, ∀ x ∈ LinearMap.range ev, a.1 x ∈ LinearMap.range ev := by
      rintro a ha _ ⟨f, rfl⟩
      exact ⟨⟨a.1.toLinearMap, Algebra.subset_adjoin ⟨⟨a, ha⟩, Set.mem_univ _, rfl⟩⟩ * f, rfl⟩
    have hrange_ne : LinearMap.range ev ≠ ⊥ := fun hbot =>
      hw0 (by have : w ∈ LinearMap.range ev := ⟨1, rfl⟩; rwa [hbot, Submodule.mem_bot] at this)
    have htop : LinearMap.range ev = ⊤ :=
      (hA_irred (LinearMap.range ev) hrange_inv).resolve_left hrange_ne
    intro x; exact (htop.symm ▸ trivial : x ∈ LinearMap.range ev)
  have hcardK : Fintype.card K = r ^ 2 := by
    rw [Fintype.card_of_bijective hev_bij, ← Nat.card_eq_fintype_card,
      natCard_eq_pow_finrank_top (r := r) (E := E), hdim]
  have hconj_mem : ∀ q : Q, ∀ f ∈ K, q.1.toLinearMap * f * q.1⁻¹.toLinearMap ∈ K := by
    intro q f hf
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨⟨a, ha⟩, _, rfl⟩
      have heq : q.1.toLinearMap * a.1.toLinearMap * q.1⁻¹.toLinearMap =
          (q * a * q⁻¹).1.toLinearMap := by ext x; rfl
      rw [heq]; exact Algebra.subset_adjoin ⟨⟨q * a * q⁻¹, hA_norm.conj_mem a ha q⟩, Set.mem_univ _, rfl⟩
    · intro c
      have heq : q.1.toLinearMap * algebraMap (ZMod r) (Module.End (ZMod r) E) c *
          q.1⁻¹.toLinearMap = algebraMap (ZMod r) (Module.End (ZMod r) E) c := by
        ext x; change q.1 (c • q.1⁻¹ x) = c • x
        rw [map_smul, show q.1 (q.1⁻¹ x) = x from LinearEquiv.apply_symm_apply q.1 x]
      rw [heq]; exact K.algebraMap_mem c
    · intro x y _ _ hx hy
      rw [show q.1.toLinearMap * (x + y) * q.1⁻¹.toLinearMap =
        q.1.toLinearMap * x * q.1⁻¹.toLinearMap + q.1.toLinearMap * y * q.1⁻¹.toLinearMap
        by rw [mul_add, add_mul]]
      exact K.add_mem hx hy
    · intro x y _ _ hx hy
      have hinv : q.1⁻¹.toLinearMap * q.1.toLinearMap = 1 := by
        ext v; exact LinearEquiv.symm_apply_apply q.1 v
      have heq : q.1.toLinearMap * (x * y) * q.1⁻¹.toLinearMap =
          (q.1.toLinearMap * x * q.1⁻¹.toLinearMap) * (q.1.toLinearMap * y * q.1⁻¹.toLinearMap) := by
        calc q.1.toLinearMap * (x * y) * q.1⁻¹.toLinearMap
            = q.1.toLinearMap * x * (1 * y) * q.1⁻¹.toLinearMap := by simp [mul_assoc]
          _ = q.1.toLinearMap * x * ((q.1⁻¹.toLinearMap * q.1.toLinearMap) * y) * q.1⁻¹.toLinearMap := by
              rw [hinv]
          _ = _ := by simp [mul_assoc]
      rw [heq]; exact K.mul_mem hx hy
  let φ : Q →* (K ≃ₐ[ZMod r] K) :=
    { toFun := fun q =>
        { toFun := fun f => ⟨q.1.toLinearMap * f.1 * q.1⁻¹.toLinearMap, hconj_mem q f.1 f.2⟩
          invFun := fun f => ⟨q.1⁻¹.toLinearMap * f.1 * q.1.toLinearMap, by
            simpa using hconj_mem q⁻¹ f.1 f.2⟩
          left_inv := fun f => Subtype.ext <| LinearMap.ext fun x => by
            change q.1⁻¹ (q.1 (f.1 (q.1⁻¹ (q.1 x)))) = f.1 x
            rw [show q.1⁻¹ (q.1 x) = x from LinearEquiv.symm_apply_apply q.1 x,
              show q.1⁻¹ (q.1 (f.1 x)) = f.1 x from LinearEquiv.symm_apply_apply q.1 _]
          right_inv := fun f => Subtype.ext <| LinearMap.ext fun x => by
            change q.1 (q.1⁻¹ (f.1 (q.1 (q.1⁻¹ x)))) = f.1 x
            rw [show q.1 (q.1⁻¹ x) = x from LinearEquiv.apply_symm_apply q.1 x,
              show q.1 (q.1⁻¹ (f.1 x)) = f.1 x from LinearEquiv.apply_symm_apply q.1 _]
          map_mul' := fun f g => Subtype.ext <| LinearMap.ext fun x => by
            change q.1 (f.1 (g.1 (q.1⁻¹ x))) = q.1 (f.1 (q.1⁻¹ (q.1 (g.1 (q.1⁻¹ x)))))
            rw [show q.1⁻¹ (q.1 (g.1 (q.1⁻¹ x))) = g.1 (q.1⁻¹ x) from LinearEquiv.symm_apply_apply q.1 _]
          map_add' := fun f g => Subtype.ext <| LinearMap.ext fun x => by
            change q.1 (f.1 (q.1⁻¹ x) + g.1 (q.1⁻¹ x)) = q.1 (f.1 (q.1⁻¹ x)) + q.1 (g.1 (q.1⁻¹ x))
            exact map_add q.1 _ _
          commutes' := fun c => Subtype.ext <| LinearMap.ext fun x => by
            change q.1 (c • q.1⁻¹ x) = c • x
            rw [map_smul, show q.1 (q.1⁻¹ x) = x from LinearEquiv.apply_symm_apply q.1 x] }
      map_one' := by apply AlgEquiv.ext; intro f; apply Subtype.ext; ext x; rfl
      map_mul' := fun _ _ => by apply AlgEquiv.ext; intro f; apply Subtype.ext; ext x; rfl }
  have hker : φ.ker = A := by
    ext q; rw [MonoidHom.mem_ker]
    constructor
    · intro hq; apply hA_self q; intro a ha
      have haK : a.1.toLinearMap ∈ K := Algebra.subset_adjoin ⟨⟨a, ha⟩, Set.mem_univ _, rfl⟩
      have h1 := congrArg (fun σ : K ≃ₐ[ZMod r] K => (σ ⟨a.1.toLinearMap, haK⟩).1) hq
      apply Subtype.ext; ext x
      have h2 := congrArg (fun f : Module.End (ZMod r) E => f (q.1 x)) h1
      change q.1 (a.1 (q.1⁻¹ (q.1 x))) = a.1 (q.1 x) at h2
      rwa [show q.1⁻¹ (q.1 x) = x from LinearEquiv.symm_apply_apply q.1 x] at h2
    · intro hq; apply AlgEquiv.ext; intro f; apply Subtype.ext; ext x
      have h := congrArg (fun g : Module.End (ZMod r) E => g (q.1⁻¹ x)) (hcomm_A f.1 f.2 q hq)
      change f.1 (q.1 (q.1⁻¹ x)) = q.1 (f.1 (q.1⁻¹ x)) at h
      rw [show q.1 (q.1⁻¹ x) = x from LinearEquiv.apply_symm_apply q.1 x] at h
      exact h.symm
  let instCommRingK : CommRing K :=
    { (inferInstance : Ring K) with mul_comm := fun f g => Subtype.ext (hK_comm f.1 f.2 g.1 g.2) }
  have hK_inv : ∀ f : K, f ≠ 0 → ∃ g : K, f * g = 1 := fun f hf => by
    have hinj : Function.Injective (fun g : K => f * g) := fun g₁ g₂ h => by
      dsimp only at h
      have hsub : f * (g₁ - g₂) = 0 := by rw [mul_sub, h, sub_self]
      exact sub_eq_zero.mp (Subtype.ext <| LinearMap.ext fun x => hK_inj f hf <| by
        simpa [Module.End.mul_apply] using congrArg (fun k : K => k.1 x) hsub)
    exact (Finite.injective_iff_surjective.mp hinj) 1
  let instFieldK : Field K :=
    { instCommRingK with
      inv := fun f => if h : f = 0 then 0 else Classical.choose (hK_inv f h)
      exists_pair_ne := exists_pair_ne K
      inv_zero := dif_pos rfl
      mul_inv_cancel := fun f hf => by
        change f * (if h : f = 0 then 0 else Classical.choose (hK_inv f h)) = 1
        rw [dif_neg hf]; exact Classical.choose_spec (hK_inv f hf)
      nnqsmul := _
      qsmul := _ }
  have hfix_field : ∀ q : Q, q ∉ A → ∀ f : K, φ q f = f ↔ ∃ c : ZMod r, f = algebraMap (ZMod r) K c := by
    intro q hq f
    constructor
    · intro hfix
      let G := φ.range
      have : Finite G := Finite.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
      let : Fintype G := Fintype.ofFinite G
      let : MulSemiringAction G K :=
        { smul := fun g x => g.1 x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl,
          smul_zero := fun g => map_zero g.1, smul_add := fun g => map_add g.1,
          smul_one := fun g => map_one g.1, smul_mul := fun g => map_mul g.1 }
      have : FaithfulSMul G K := ⟨fun h => Subtype.ext (AlgEquiv.ext h)⟩
      let F := FixedPoints.subfield G K
      let : Algebra (ZMod r) F :=
        { algebraMap :=
            { toFun := fun c => ⟨algebraMap (ZMod r) K c, fun g => g.1.commutes c⟩
              map_one' := Subtype.ext (map_one _), map_mul' := fun a b => Subtype.ext (map_mul _ a b),
              map_zero' := Subtype.ext (map_zero _), map_add' := fun a b => Subtype.ext (map_add _ a b) }
          smul := fun c x => ⟨c • x.1, fun g => by
            have hgx : g.1 x.1 = x.1 := x.2 g
            change g.1 (c • x.1) = c • x.1; rw [map_smul, hgx]⟩
          commutes' := fun _ _ => mul_comm _ _, smul_def' := fun c x => Subtype.ext (Algebra.smul_def c x.1) }
      have : IsScalarTower (ZMod r) F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have hG2 : Fintype.card G = 2 := by
        have hiso := (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivRange φ)
        rw [← Nat.card_eq_fintype_card, ← Nat.card_congr hiso.toEquiv, hcard_QA]
      have hfinK : Module.finrank (ZMod r) K = 2 :=
        (LinearEquiv.ofBijective ev hev_bij).finrank_eq.trans hdim
      have hF1 : Module.finrank (ZMod r) F = 1 := by
        have ht := Module.finrank_mul_finrank (ZMod r) F K
        rw [FixedPoints.finrank_eq_card G K, hG2, hfinK] at ht; omega
      have hfF : f ∈ F := by
        rintro ⟨_, ⟨q', rfl⟩⟩
        by_cases hq'A : q' ∈ A
        · have h1 : φ q' = 1 := by rwa [← MonoidHom.mem_ker, hker]
          change (φ q') f = f; rw [h1]; rfl
        · have hdiff : q⁻¹ * q' ∈ A := hidx2 q q' hq hq'A
          have h1 : φ (q⁻¹ * q') = 1 := by rwa [← MonoidHom.mem_ker, hker]
          have heq : φ q' = φ q := by
            rw [map_mul, map_inv] at h1; exact (inv_mul_eq_one.mp h1).symm
          change (φ q') f = f; rw [heq, hfix]
      have hspan : Submodule.span (ZMod r) ({(1 : F)} : Set F) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hF1, finrank_span_singleton]; exact one_ne_zero)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show (⟨f, hfF⟩ : F) ∈ _ by rw [hspan]; trivial)
      refine ⟨c, ?_⟩
      have hval := congrArg (fun x : F => x.1) hc
      change c • (1 : K) = f at hval
      rw [Algebra.smul_def, mul_one] at hval; exact hval.symm
    · rintro ⟨c, rfl⟩; exact (φ q).commutes c
  have hfrob : ∀ q : Q, q ∉ A → ∀ f : K, φ q f = f ^ r := by
    intro q hq f
    have hsq : φ q * φ q = 1 := by
      rw [← map_mul, ← MonoidHom.mem_ker, hker]
      have hqinv : q⁻¹ ∉ A := fun h => hq (by simpa using A.inv_mem h)
      simpa using hidx2 q⁻¹ q hqinv hq
    have hinv : ∀ x : K, φ q (φ q x) = x := fun x => congrArg (fun σ : K ≃ₐ[ZMod r] K => σ x) hsq
    obtain ⟨c₁, hc₁⟩ := (hfix_field q hq (f + φ q f)).mp (by rw [map_add, hinv f, add_comm])
    obtain ⟨c₀, hc₀⟩ := (hfix_field q hq (f * φ q f)).mp (by rw [map_mul, hinv f, mul_comm])
    have hroot_f : f ^ 2 - algebraMap (ZMod r) K c₁ * f + algebraMap (ZMod r) K c₀ = 0 := by
      rw [← hc₁, ← hc₀]; ring
    have hcharK : CharP ↥K r := charP_of_injective_algebraMap (algebraMap (ZMod r) K).injective r
    have hroot_fr : (f ^ r) ^ 2 - algebraMap (ZMod r) K c₁ * (f ^ r) + algebraMap (ZMod r) K c₀ = 0 := by
      have hpow := congrArg (fun x : K => x ^ r) hroot_f
      rw [zero_pow (Fact.out : r.Prime).ne_zero] at hpow
      have hadd : ∀ x y : K, (x + y) ^ r = x ^ r + y ^ r := fun x y => add_pow_char x y r
      have hsub : ∀ x y : K, (x - y) ^ r = x ^ r - y ^ r := fun x y => sub_pow_char x y
      rw [hadd, hsub, mul_pow, ← pow_mul, mul_comm 2 r, pow_mul,
        ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card] at hpow
      exact hpow
    have hfac : (f ^ r - f) * (f ^ r - φ q f) = 0 := by
      have heq : (f ^ r - f) * (f ^ r - φ q f) =
          (f ^ r) ^ 2 - (f + φ q f) * (f ^ r) + (f * φ q f) := by ring
      rw [heq, hc₁, hc₀]; exact hroot_fr
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hfr : f ^ r = f := sub_eq_zero.mp h1
      by_cases hf0 : f = 0
      · rw [hf0, map_zero, zero_pow (Fact.out : r.Prime).ne_zero]
      · have hfr1 : (Units.mk0 f hf0) ^ (r - 1) = 1 := by
          apply Units.ext
          have h1 : f ^ (r - 1) * f = f := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r), hfr]
          exact mul_right_cancel₀ hf0 (h1.trans (one_mul f).symm)
        let scK : Finset K := (Finset.univ.filter (fun c : ZMod r => c ≠ 0)).image (algebraMap (ZMod r) K)
        let rootsK : Finset K := (Finset.univ : Finset {u : Kˣ // u ^ (r - 1) = 1}).image (fun u => (u.1 : K))
        have hsc_card : scK.card = r - 1 := by
          rw [Finset.card_image_of_injective _ (algebraMap (ZMod r) K).injective]
          have h1 : (Finset.univ.filter (fun c : ZMod r => c ≠ 0)).card = Fintype.card (ZMod r) - 1 := by
            rw [← Fintype.card_subtype, card_ne_zero_eq]
          rw [h1, ZMod.card]
        have hsc_sub : scK ⊆ rootsK := by
          intro x hx; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
          have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
          have hmc0 : algebraMap (ZMod r) K c ≠ 0 := fun h0 =>
            hc0 ((algebraMap (ZMod r) K).injective (h0.trans (map_zero _).symm))
          refine Finset.mem_image.mpr ⟨⟨Units.mk0 _ hmc0, ?_⟩, Finset.mem_univ _, rfl⟩
          apply Units.ext; change (algebraMap (ZMod r) K c) ^ (r - 1) = 1
          rw [← map_pow, ZMod.pow_card_sub_one_eq_one hc0, map_one]
        have hroots_le : rootsK.card ≤ r - 1 :=
          (Finset.card_image_le).trans (by
            rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
            exact card_pow_eq_one_le (r - 1) (by omega))
        have hEq := Finset.eq_of_subset_of_card_le hsc_sub (by omega)
        have hf_in : f ∈ scK := by
          rw [hEq]; exact Finset.mem_image.mpr ⟨⟨Units.mk0 f hf0, hfr1⟩, Finset.mem_univ _, rfl⟩
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hf_in
        rw [(φ q).commutes c, hfr]
    · exact (sub_eq_zero.mp h2).symm
  let S : Set E := {x : E | x ≠ 0}
  have hS_inv : ∀ q : Q, ∀ x ∈ S, q.1 x ∈ S := fun q x hx h0 =>
    hx (q.1.injective (h0.trans (map_zero q.1).symm))
  have hS_card : Nat.card S = (r + 1) * (r - 1) := by
    rw [Nat.card_eq_fintype_card,
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl : S ≃ {x : E // x ≠ 0}),
      card_ne_zero_eq, ← Nat.card_eq_fintype_card, natCard_eq_pow_finrank_top (r := r) (E := E), hdim]
    zify [(by omega : 1 ≤ r), (one_le_pow₀ (by omega : 1 ≤ r) : 1 ≤ r ^ 2)]; ring
  have hA_free : ∀ a ∈ A, ∀ x ∈ S, a.1 x = x → a = 1 := by
    intro a ha x hx hfix
    let Asub : Subgroup (E ≃ₗ[ZMod r] E) := A.map Q.subtype
    have hAsub_ab : ∀ u ∈ Asub, ∀ v ∈ Asub, u * v = v * u := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; exact congrArg Subtype.val (hA_ab u hu v hv)
    have hall := abelian_irred_fixed_eq_bot_or_top Asub hAsub_ab ⊤ (fun _ _ _ _ => trivial)
      (fun U _ hU => hA_irred U fun b hb y hy => hU b.1 ⟨b, hb, rfl⟩ y hy)
      ⟨a, ha, rfl⟩ trivial hx hfix
    apply Subtype.ext; ext y; exact hall y trivial
  have hfix_card : ∀ q : Q, q ∉ A → (∃ x ∈ S, q.1 x = x) →
      Nat.card {x : E | x ∈ S ∧ q.1 x = x} = r - 1 := by
    intro q hq ⟨x₀, hx₀, hqx₀⟩
    obtain ⟨f₀, hf₀⟩ := hev_bij.2 x₀
    have hf₀0 : f₀ ≠ 0 := fun h => hx₀ (by rw [← hf₀, h]; rfl)
    have hchar : ∀ g : K, q.1 (ev (g * f₀)) = ev ((φ q g) * f₀) := by
      intro g
      change q.1 (g.1 (f₀.1 w)) = q.1 (g.1 (q.1⁻¹ (f₀.1 w)))
      rw [show f₀.1 w = x₀ from hf₀, show q.1⁻¹ x₀ = x₀ from by
        have := congrArg (fun y => (q.1⁻¹ : E ≃ₗ[ZMod r] E) y) hqx₀
        simpa [LinearEquiv.symm_apply_apply] using this.symm]
    let e : {c : ZMod r // c ≠ 0} ≃ {x : E | x ∈ S ∧ q.1 x = x} :=
      { toFun := fun c => ⟨c.1 • x₀, fun h0 => (smul_eq_zero.mp h0).elim c.2 hx₀, by rw [map_smul, hqx₀]⟩
        invFun := fun x =>
          let g : K := (LinearEquiv.ofBijective ev hev_bij).symm x.1 * f₀⁻¹
          have hgf : ev (g * f₀) = x.1 := by
            rw [mul_assoc, inv_mul_cancel₀ hf₀0, mul_one]; exact (LinearEquiv.ofBijective ev hev_bij).apply_symm_apply x.1
          have hqfix : φ q g = g := by
            have h1 : ev (φ q g * f₀) = ev (g * f₀) := by rw [← hchar g, hgf, x.2.2]
            exact mul_right_cancel₀ hf₀0 (hev_bij.1 h1)
          ⟨Classical.choose ((hfix_field q hq g).mp hqfix), fun hc0 => x.2.1 <| by
            have hgc := Classical.choose_spec ((hfix_field q hq g).mp hqfix)
            rw [hc0, map_zero] at hgc
            rw [← hgf, hgc, zero_mul, map_zero]⟩
        left_inv := fun c => Subtype.ext <| by
          dsimp only
          set g : K := (LinearEquiv.ofBijective ev hev_bij).symm (c.1 • x₀) * f₀⁻¹
          have hgf : ev (g * f₀) = c.1 • x₀ := by
            rw [mul_assoc, inv_mul_cancel₀ hf₀0, mul_one]; exact (LinearEquiv.ofBijective ev hev_bij).apply_symm_apply _
          have hg_eq : g = algebraMap (ZMod r) K c.1 := by
            apply mul_right_cancel₀ hf₀0
            apply hev_bij.1
            rw [hgf, ← hf₀]
            change c.1 • f₀.1 w = (algebraMap (ZMod r) K c.1 * f₀).1 w
            rw [← Algebra.smul_def]; rfl
          have hqfix : φ q g = g := by rw [hg_eq]; exact (φ q).commutes c.1
          have hspec := Classical.choose_spec ((hfix_field q hq g).mp hqfix)
          exact (algebraMap (ZMod r) K).injective (hspec.symm.trans hg_eq)
        right_inv := fun x => Subtype.ext <| by
          dsimp only
          set g : K := (LinearEquiv.ofBijective ev hev_bij).symm x.1 * f₀⁻¹
          have hgf : ev (g * f₀) = x.1 := by
            rw [mul_assoc, inv_mul_cancel₀ hf₀0, mul_one]; exact (LinearEquiv.ofBijective ev hev_bij).apply_symm_apply _
          have hqfix : φ q g = g := by
            have h1 : ev (φ q g * f₀) = ev (g * f₀) := by rw [← hchar g, hgf, x.2.2]
            exact mul_right_cancel₀ hf₀0 (hev_bij.1 h1)
          have hspec := Classical.choose_spec ((hfix_field q hq g).mp hqfix)
          calc Classical.choose ((hfix_field q hq g).mp hqfix) • x₀
              = Classical.choose ((hfix_field q hq g).mp hqfix) • ev f₀ := by rw [hf₀]
            _ = ev (algebraMap (ZMod r) K (Classical.choose ((hfix_field q hq g).mp hqfix)) * f₀) := by
                rw [← Algebra.smul_def, map_smul]
            _ = ev (g * f₀) := by rw [← hspec]
            _ = x.1 := hgf }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, card_ne_zero_eq, ZMod.card]
  let I : Set Q := {q : Q | q ∉ A ∧ ∃ x ∈ S, q.1 x = x}
  have hI_sq : ∀ q ∈ I, q * q = 1 := by
    rintro q ⟨hqA, x, hxS, hqx⟩
    have hqinv : q⁻¹ ∉ A := fun h => hqA (by simpa using A.inv_mem h)
    have hq2A : q * q ∈ A := by simpa using hidx2 q⁻¹ q hqinv hqA
    exact hA_free (q * q) hq2A x hxS (by change q.1 (q.1 x) = x; rw [hqx, hqx])
  have hI_dvd : Nat.card I = 0 ∨ Nat.card I ∣ r + 1 := by
    by_cases hIe : I.Nonempty
    · right
      obtain ⟨q₀, hq₀I⟩ := hIe
      have hq₀2 : q₀ * q₀ = 1 := hI_sq q₀ hq₀I
      let N : Subgroup A :=
        { carrier := {a : A | q₀ * a.1 * q₀⁻¹ = a.1⁻¹}
          one_mem' := by simp
          mul_mem' := fun {a b} ha hb => by
            have hab : a.1 * b.1 = b.1 * a.1 := hA_ab a.1 a.2 b.1 b.2
            calc q₀ * (a.1 * b.1) * q₀⁻¹ = (q₀ * a.1 * q₀⁻¹) * (q₀ * b.1 * q₀⁻¹) := by group
              _ = a.1⁻¹ * b.1⁻¹ := by rw [ha, hb]
              _ = (b.1 * a.1)⁻¹ := (mul_inv_rev b.1 a.1).symm
              _ = (a.1 * b.1)⁻¹ := by rw [hab]
          inv_mem' := fun {a} ha => by
            calc q₀ * a.1⁻¹ * q₀⁻¹ = (q₀ * a.1 * q₀⁻¹)⁻¹ := by group
              _ = (a.1⁻¹)⁻¹ := by rw [ha] }
      let U : Subgroup Kˣ :=
        { carrier := {u : Kˣ | u ^ (r + 1) = 1}
          one_mem' := one_pow _
          mul_mem' := fun {a b} ha hb => by change (a * b) ^ (r + 1) = 1; rw [mul_pow, ha, hb, mul_one]
          inv_mem' := fun {a} ha => by change a⁻¹ ^ (r + 1) = 1; rw [inv_pow, ha, inv_one] }
      obtain ⟨hU_card, hU_hilb⟩ := norm_one_subgroup_dim2 (F := ↥K) r hcardK
      have hN_to_K : ∀ a : A, (⟨a.1.1.toLinearMap, Algebra.subset_adjoin ⟨a, Set.mem_univ _, rfl⟩⟩ : K) ≠ 0 := by
        intro a h0
        exact hw0 (a.1.1.injective ((congrArg (fun f : K => f.1 w) h0).trans (map_zero _).symm))
      let embN : N →* U :=
        { toFun := fun a =>
            ⟨Units.mk0 ⟨a.1.1.1.toLinearMap, Algebra.subset_adjoin ⟨a.1, Set.mem_univ _, rfl⟩⟩ (hN_to_K a.1), by
              show Units.mk0 _ _ ^ (r + 1) = 1
              apply Units.ext
              change (⟨a.1.1.1.toLinearMap, _⟩ : K) ^ (r + 1) = 1
              rw [pow_succ', ← hfrob q₀ hq₀I.1]
              have hconj : φ q₀ ⟨a.1.1.1.toLinearMap, Algebra.subset_adjoin ⟨a.1, Set.mem_univ _, rfl⟩⟩ =
                  ⟨a.1.1⁻¹.1.toLinearMap, Algebra.subset_adjoin ⟨⟨a.1.1⁻¹, A.inv_mem a.1.2⟩, Set.mem_univ _, rfl⟩⟩ := by
                apply Subtype.ext; ext x; exact congrArg (fun g : Q => g.1 x) a.2
              rw [hconj]; apply Subtype.ext; ext x
              change a.1.1.1 (a.1.1.1⁻¹ x) = x
              exact LinearEquiv.apply_symm_apply a.1.1.1 x⟩
          map_one' := Subtype.ext (Units.ext (Subtype.ext (LinearMap.ext fun _ => rfl)))
          map_mul' := fun _ _ => Subtype.ext (Units.ext (Subtype.ext (LinearMap.ext fun _ => rfl))) }
      have hembN_inj : Function.Injective embN := fun a b h => by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext x
        exact congrArg (fun u : U => (u.1 : K).1 x) h
      have hN_dvd : Nat.card N ∣ r + 1 := by
        have hiso := MulEquiv.ofBijective embN.rangeRestrict
          ⟨fun a b h => hembN_inj (congrArg Subtype.val h), embN.rangeRestrict_surjective⟩
        rw [Nat.card_congr hiso.toEquiv, ← hU_card]
        exact Subgroup.card_subgroup_dvd_card embN.range
      obtain ⟨x₀, hx₀S, hq₀x₀⟩ := hq₀I.2
      obtain ⟨f₀, hf₀⟩ := hev_bij.2 x₀
      let eIN : I ≃ N :=
        { toFun := fun q =>
            have haA : q.1 * q₀⁻¹ ∈ A := by
              have hq₀inv : q₀⁻¹ ∉ A := fun h => hq₀I.1 (by simpa using A.inv_mem h)
              have hqinv : q.1⁻¹ ∉ A := fun h => q.2.1 (by simpa using A.inv_mem h)
              simpa using hidx2 q.1⁻¹ q₀⁻¹ hqinv hq₀inv
            ⟨⟨q.1 * q₀⁻¹, haA⟩, by
              have hq_inv : q.1 = q.1⁻¹ := mul_eq_one_iff_eq_inv.mp (hI_sq q.1 q.2)
              calc q₀ * (q.1 * q₀⁻¹) * q₀⁻¹ = (q₀ * q.1) * (q₀ * q₀)⁻¹ := by group
                _ = q₀ * q.1 := by rw [hq₀2, inv_one, mul_one]
                _ = q₀ * q.1⁻¹ := by rw [← hq_inv]
                _ = (q.1 * q₀⁻¹)⁻¹ := by group⟩
          invFun := fun a =>
            ⟨a.1.1 * q₀, fun hmem => hq₀I.1 (by
              have := A.mul_mem (A.inv_mem a.1.2) hmem; simpa using this), by
              obtain ⟨g, hg⟩ := hU_hilb (embN a).1 (embN a).2
              refine ⟨ev (g.1 * f₀), fun h0 => ?_, ?_⟩
              · have hgf0 : g.1 * f₀ = 0 := hev_bij.1 (h0.trans (map_zero ev).symm)
                have hf₀0 : f₀ ≠ 0 := fun h => hx₀S (by rw [← hf₀, h]; rfl)
                exact (mul_eq_zero.mp hgf0).elim g.ne_zero hf₀0
              · change a.1.1.1 (q₀.1 (g.1.1 (f₀.1 w))) = g.1.1 (f₀.1 w)
                have hq0_g : q₀.1 (g.1.1 (f₀.1 w)) = (φ q₀ g.1).1 (f₀.1 w) := by
                  change q₀.1 (g.1.1 (f₀.1 w)) = q₀.1 (g.1.1 (q₀.1⁻¹ (f₀.1 w)))
                  rw [show f₀.1 w = x₀ from hf₀, show q₀.1⁻¹ x₀ = x₀ from by
                    have := congrArg (fun y => (q₀.1⁻¹ : E ≃ₗ[ZMod r] E) y) hq₀x₀
                    simpa [LinearEquiv.symm_apply_apply] using this.symm]
                rw [hq0_g]
                have hmul : (⟨a.1.1.1.toLinearMap, Algebra.subset_adjoin ⟨a.1, Set.mem_univ _, rfl⟩⟩ : K) * φ q₀ g.1 = g.1 := by
                  rw [hfrob q₀ hq₀I.1]
                  have hval : (g.1 : K) * ((g.1 : K) ^ r)⁻¹ = (⟨a.1.1.1.toLinearMap, Algebra.subset_adjoin ⟨a.1, Set.mem_univ _, rfl⟩⟩ : K) := by
                    have h1 := congrArg Units.val hg
                    simpa [embN, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] using h1
                  rw [← hval, mul_assoc, inv_mul_cancel₀ (pow_ne_zero r g.ne_zero), mul_one]
                exact congrArg (fun f : K => f.1 (f₀.1 w)) hmul⟩
          left_inv := fun q => Subtype.ext (by group)
          right_inv := fun a => Subtype.ext (Subtype.ext (by group)) }
      rw [Nat.card_congr eIN]; exact hN_dvd
    · left; rw [Set.not_nonempty_iff_eq_empty] at hIe; rw [hIe]; simp
  have hI_conj : ∀ q₀ ∈ I, Nat.card I ≤ 2 * Nat.card {q : Q | ∃ a ∈ A, a * q₀ * a⁻¹ = q} := by
    intro q₀ hq₀I
    have hq₀2 : q₀ * q₀ = 1 := hI_sq q₀ hq₀I
    let Orb : Set Q := {q : Q | ∃ a ∈ A, a * q₀ * a⁻¹ = q}
    have hqA : ∀ q ∈ I, q * q₀⁻¹ ∈ A := fun q hq => by
      have hq₀inv : q₀⁻¹ ∉ A := fun h => hq₀I.1 (by simpa using A.inv_mem h)
      have hqinv : q⁻¹ ∉ A := fun h => hq.1 (by simpa using A.inv_mem h)
      simpa using hidx2 q⁻¹ q₀⁻¹ hqinv hq₀inv
    let f : I → Orb := fun q => ⟨(q.1 * q₀⁻¹) * q₀ * (q.1 * q₀⁻¹)⁻¹, ⟨q.1 * q₀⁻¹, hqA q.1 q.2, rfl⟩⟩
    have hfiber_le2 : ∀ y : Orb, (Finset.univ.filter (fun q : I => f q = y)).card ≤ 2 := by
      intro y
      by_cases hne : (Finset.univ.filter (fun q : I => f q = y)).Nonempty
      · obtain ⟨q₁, hq₁⟩ := hne
        have hq₁_eq : f q₁ = y := (Finset.mem_filter.mp hq₁).2
        let emb : I → K := fun q₂ => ⟨(q₂.1 * q₁.1⁻¹).1.toLinearMap, Algebra.subset_adjoin
          ⟨⟨q₂.1 * q₁.1⁻¹, by
            have := A.mul_mem (hqA q₂.1 q₂.2) (A.inv_mem (hqA q₁.1 q₁.2))
            simpa [mul_assoc] using this⟩, Set.mem_univ _, rfl⟩⟩
        have hemb_inj : Function.Injective emb := fun a b h => by
          have h1 : a.1 * q₁.1⁻¹ = b.1 * q₁.1⁻¹ := by
            apply Subtype.ext; ext x; exact congrArg (fun k : K => k.1 x) h
          exact Subtype.ext (mul_right_cancel h1)
        have hsub : ∀ q₂ ∈ Finset.univ.filter (fun q : I => f q = y),
            emb q₂ ∈ ({(1 : K), (-1 : K)} : Finset K) := by
          intro q₂ hq₂
          have hf_eq : (q₂.1 * q₀⁻¹) * q₀ * (q₂.1 * q₀⁻¹)⁻¹ = (q₁.1 * q₀⁻¹) * q₀ * (q₁.1 * q₀⁻¹)⁻¹ :=
            congrArg Subtype.val ((Finset.mem_filter.mp hq₂).2.trans hq₁_eq.symm)
          have hconj_eq : ∀ q : I, (q.1 * q₀⁻¹) * q₀ * (q.1 * q₀⁻¹)⁻¹ = (q.1 * q₀⁻¹) * (q.1 * q₀⁻¹) * q₀ := by
            intro q
            have hq_inv : q.1⁻¹ = q.1 := (mul_eq_one_iff_eq_inv.mp (hI_sq q.1 q.2)).symm
            have hq0_inv : q₀ = q₀⁻¹ := mul_eq_one_iff_eq_inv.mp hq₀2
            calc (q.1 * q₀⁻¹) * q₀ * (q.1 * q₀⁻¹)⁻¹ = q.1 * q₀ * q.1⁻¹ := by group
              _ = q.1 * q₀ * q.1 := by rw [hq_inv]
              _ = q.1 * q₀ * q.1 * (q₀⁻¹ * q₀) := by group
              _ = (q.1 * q₀⁻¹) * (q.1 * q₀⁻¹) * q₀ := by rw [← hq0_inv]; group
          rw [hconj_eq q₂, hconj_eq q₁] at hf_eq
          have hsq_eq := mul_right_cancel hf_eq
          have hcomm := hA_ab _ (hqA q₂.1 q₂.2) _ (A.inv_mem (hqA q₁.1 q₁.2))
          have hdiff_sq : (q₂.1 * q₁.1⁻¹) * (q₂.1 * q₁.1⁻¹) = 1 := by
            have h1 : q₂.1 * q₁.1⁻¹ = (q₂.1 * q₀⁻¹) * (q₁.1 * q₀⁻¹)⁻¹ := by group
            rw [h1]
            calc ((q₂.1 * q₀⁻¹) * (q₁.1 * q₀⁻¹)⁻¹) * ((q₂.1 * q₀⁻¹) * (q₁.1 * q₀⁻¹)⁻¹)
                = (q₂.1 * q₀⁻¹) * ((q₁.1 * q₀⁻¹)⁻¹ * (q₂.1 * q₀⁻¹)) * (q₁.1 * q₀⁻¹)⁻¹ := by group
              _ = (q₂.1 * q₀⁻¹) * ((q₂.1 * q₀⁻¹) * (q₁.1 * q₀⁻¹)⁻¹) * (q₁.1 * q₀⁻¹)⁻¹ := by rw [← hcomm]
              _ = ((q₂.1 * q₀⁻¹) * (q₂.1 * q₀⁻¹)) * ((q₁.1 * q₀⁻¹) * (q₁.1 * q₀⁻¹))⁻¹ := by group
              _ = 1 := by rw [hsq_eq, mul_inv_cancel]
          have hz2 : emb q₂ * emb q₂ = 1 := by
            apply Subtype.ext; ext x; exact congrArg (fun g : Q => g.1 x) hdiff_sq
          have hfac : (emb q₂ - 1) * (emb q₂ + 1) = 0 := by
            calc (emb q₂ - 1) * (emb q₂ + 1) = emb q₂ * emb q₂ - 1 := by ring
              _ = 0 := by rw [hz2, sub_self]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases mul_eq_zero.mp hfac with h1 | h2
          · left; exact sub_eq_zero.mp h1
          · right; exact eq_neg_of_add_eq_zero_left h2
        calc (Finset.univ.filter (fun q : I => f q = y)).card
            = ((Finset.univ.filter (fun q : I => f q = y)).image emb).card :=
              (Finset.card_image_of_injective _ hemb_inj).symm
          _ ≤ ({(1 : K), (-1 : K)} : Finset K).card := Finset.card_le_card fun _ hx => by
              obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hx; exact hsub q₂ hq₂
          _ ≤ 2 := Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
    have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset I))
      (t := (Finset.univ : Finset Orb)) (fun _ _ => Finset.mem_univ _)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.card_univ]
    calc (Finset.univ : Finset I).card
        = ∑ y ∈ (Finset.univ : Finset Orb), (Finset.univ.filter (fun q : I => f q = y)).card := hsum
      _ ≤ ∑ _y ∈ (Finset.univ : Finset Orb), 2 := Finset.sum_le_sum fun y _ => hfiber_le2 y
      _ = 2 * (Finset.univ : Finset Orb).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact (index2_good_and_reg_bound Q A hidx2 S hS_inv (r - 1) (r + 1)
    (by omega) hS_card hA_free hfix_card hI_dvd hI_conj).2 w hw0

/-- Structural split for a monomial `2`-group `Q` on `dim E = 2` (`r` odd). -/
lemma monomial_split_dim2 (h2r : 2 ≠ r)
    (Q : Subgroup (E ≃ₗ[ZMod r] E)) (hQp : IsPGroup 2 Q) (hdim : Module.finrank (ZMod r) E = 2)
    (hQ_irred : ∀ M : Submodule (ZMod r) E, (∀ q ∈ Q, ∀ x ∈ M, q x ∈ M) → M = ⊥ ∨ M = ⊤)
    (A : Subgroup Q) (hA_norm : A.Normal)
    (hA_self : ∀ q : Q, (∀ a ∈ A, q * a = a * q) → q ∈ A)
    (U₀ : Submodule (ZMod r) E) (hU₀inv : ∀ a ∈ A, ∀ x ∈ U₀, a.1 x ∈ U₀)
    (hU₀ne : U₀ ≠ ⊥) (hU₀top : U₀ ≠ ⊤) :
    ∃ (L₁ L₂ : Submodule (ZMod r) E) (Stab : Subgroup Q) (σ : Q) (e₁ e₂ : E),
      IsCompl L₁ L₂ ∧ Module.finrank (ZMod r) L₁ = 1 ∧ Module.finrank (ZMod r) L₂ = 1 ∧
      e₁ ∈ L₁ ∧ e₁ ≠ 0 ∧ e₂ ∈ L₂ ∧ e₂ ≠ 0 ∧ σ.1 e₁ = e₂ ∧ σ ∉ Stab ∧
      (∀ q₁ q₂ : Q, q₁ ∉ Stab → q₂ ∉ Stab → q₁⁻¹ * q₂ ∈ Stab) ∧
      (∀ s ∈ Stab, ∀ x ∈ L₁, s.1 x ∈ L₁) ∧ (∀ s ∈ Stab, ∀ x ∈ L₂, s.1 x ∈ L₂) ∧
      (∀ q : Q, q ∉ Stab → (∀ x ∈ L₁, q.1 x ∈ L₂) ∧ (∀ x ∈ L₂, q.1 x ∈ L₁)) := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod r] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod r] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype Q := Fintype.ofFinite Q
  have _hr_odd : r % 2 = 1 := by
    rcases (Fact.out : r.Prime).eq_two_or_odd with rfl | hodd
    · exact absurd rfl h2r
    · exact hodd
  have hr3 : 3 ≤ r := by have := (Fact.out : r.Prime).two_le; omega
  have hL1_dim : Module.finrank (ZMod r) U₀ = 1 := by
    have hle : Module.finrank (ZMod r) U₀ ≤ 2 := hdim ▸ Submodule.finrank_le U₀
    have hpos : 0 < Module.finrank (ZMod r) U₀ := by
      by_contra h0; exact hU₀ne (Submodule.finrank_eq_zero.mp (by omega))
    have hne2 : Module.finrank (ZMod r) U₀ ≠ 2 := fun h =>
      hU₀top (Submodule.eq_top_of_finrank_eq (by omega))
    omega
  -- Pick u₀ ∈ U₀ \ {0}, character χ : A → ZMod r, eigenspace Eχ
  obtain ⟨u₀, hu₀L, hu₀0⟩ : ∃ u₀ : E, u₀ ∈ U₀ ∧ u₀ ≠ 0 := by
    have : Nontrivial U₀ := Module.nontrivial_of_finrank_pos (R := ZMod r) (by omega)
    obtain ⟨⟨u, hu⟩, hne⟩ := exists_ne (0 : U₀)
    exact ⟨u, hu, fun h => hne (Subtype.ext h)⟩
  have hLspan : Submodule.span (ZMod r) ({⟨u₀, hu₀L⟩} : Set U₀) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [hL1_dim, finrank_span_singleton]; exact fun h => hu₀0 (congrArg Subtype.val h))
  have hchar_ex : ∀ a : A, ∃ c : ZMod r, a.1.1 u₀ = c • u₀ := fun a => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (show (⟨a.1.1 u₀, hU₀inv a.1 a.2 u₀ hu₀L⟩ : U₀) ∈ _ by rw [hLspan]; trivial)
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  let χ : A → ZMod r := fun a => Classical.choose (hchar_ex a)
  have hχ : ∀ a : A, a.1.1 u₀ = χ a • u₀ := fun a => Classical.choose_spec (hchar_ex a)
  let Eχ : Submodule (ZMod r) E :=
    { carrier := {x : E | ∀ a : A, a.1.1 x = χ a • x}
      add_mem' := fun hx hy a => by rw [map_add, hx a, hy a, smul_add]
      zero_mem' := fun a => by rw [map_zero, smul_zero]
      smul_mem' := fun c _ hx a => by rw [map_smul, hx a, smul_comm] }
  have hu₀E : u₀ ∈ Eχ := hχ
  let Stab : Subgroup Q :=
    { carrier := {q : Q | ∀ a : A, χ ⟨q⁻¹ * a * q, by simpa using hA_norm.conj_mem a.1 a.2 q⁻¹⟩ = χ a}
      one_mem' := fun a => congrArg χ (Subtype.ext (by group))
      mul_mem' := fun {q₁ q₂} hq₁ hq₂ a => by
        have h1 := hq₂ ⟨q₁⁻¹ * a * q₁, by simpa using hA_norm.conj_mem a.1 a.2 q₁⁻¹⟩
        rw [← hq₁ a, ← h1]; exact congrArg χ (Subtype.ext (by group))
      inv_mem' := fun {q} hq a => by
        have h1 := hq ⟨q * a * q⁻¹, hA_norm.conj_mem a.1 a.2 q⟩
        rw [← h1]; exact congrArg χ (Subtype.ext (by group)) }
  -- Stab ≠ ⊤ (else Eχ = ⊤ -> A scalars -> Q = A -> U₀ is Q-invariant, contradiction!)
  have hStab_ne : Stab ≠ ⊤ := by
    intro hStab_top
    have hEχ_inv : ∀ q ∈ Q, ∀ x ∈ Eχ, q x ∈ Eχ := by
      intro q hq x hx a
      have hst : (⟨q, hq⟩ : Q) ∈ Stab := hStab_top.symm ▸ trivial
      have ha' : (⟨q, hq⟩ : Q)⁻¹ * a.1 * ⟨q, hq⟩ ∈ A := by
        simpa using hA_norm.conj_mem a.1 a.2 (⟨q, hq⟩ : Q)⁻¹
      have h2 := congrArg q (hx ⟨_, ha'⟩)
      change q (q⁻¹ (a.1.1 (q x))) = q (χ ⟨_, ha'⟩ • x) at h2
      rw [show q (q⁻¹ (a.1.1 (q x))) = a.1.1 (q x) from LinearEquiv.apply_symm_apply q _,
        map_smul, hst a] at h2; exact h2
    have hEχ_top : Eχ = ⊤ := (hQ_irred Eχ hEχ_inv).resolve_left fun h =>
      hu₀0 (by rw [h, Submodule.mem_bot] at hu₀E; exact hu₀E)
    have hQA : ∀ q : Q, q ∈ A := fun q => hA_self q fun a ha => by
      apply Subtype.ext; ext x
      have hx1 := (hEχ_top.symm ▸ trivial : x ∈ Eχ) ⟨a, ha⟩
      have hx2 := (hEχ_top.symm ▸ trivial : q.1 x ∈ Eχ) ⟨a, ha⟩
      change q.1 (a.1 x) = a.1 (q.1 x); rw [hx1, hx2, map_smul]
    rcases hQ_irred U₀ (fun q hq x hx => hU₀inv ⟨q, hq⟩ (hQA ⟨q, hq⟩) x hx) with hbot | htop
    · exact hU₀ne hbot
    · exact hU₀top htop
  -- Stab.index = 2, and Stab = A!
  have hidx_gt : 1 < Stab.index := by
    by_contra hle
    have hpos : 0 < Stab.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    exact hStab_ne (Subgroup.index_eq_one.mp (by omega))
  obtain ⟨k, hk⟩ := hQp.exists_card_eq
  have hmul : Stab.index * Nat.card Stab = Nat.card Q := Subgroup.index_mul_card Stab
  have hdvd : Stab.index ∣ 2 ^ k := by rw [← hk]; exact ⟨_, hmul.symm⟩
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hj1 : 1 ≤ j := by
    by_contra h0; have : j = 0 := by omega
    rw [this, pow_zero] at hj; omega
  let reps : Q ⧸ Stab → Q := Quotient.out
  let χ_cos : (Q ⧸ Stab) → A → ZMod r := fun q a =>
    χ ⟨(reps q)⁻¹ * a * (reps q), by simpa using hA_norm.conj_mem a.1 a.2 (reps q)⁻¹⟩
  let v_cos : (Q ⧸ Stab) → E := fun q => (reps q).1 u₀
  have hχ_dist : ∀ i j : Q ⧸ Stab, i ≠ j → ∃ a : A, χ_cos i a ≠ χ_cos j a := by
    intro i j hne; by_contra hall; push Not at hall; apply hne
    have hmem2 : (reps i)⁻¹ * (reps j) ∈ Stab := by
      intro a
      have h1 := hall ⟨(reps i) * a.1 * (reps i)⁻¹, hA_norm.conj_mem a.1 a.2 (reps i)⟩
      simp only [χ_cos] at h1
      have h2' : (⟨((reps i)⁻¹ * (reps j))⁻¹ * a.1 * ((reps i)⁻¹ * (reps j)),
          by simpa using hA_norm.conj_mem a.1 a.2 ((reps i)⁻¹ * (reps j))⁻¹⟩ : A) =
        ⟨(reps j)⁻¹ * ((reps i) * a.1 * (reps i)⁻¹) * (reps j),
          by simpa using hA_norm.conj_mem _ (hA_norm.conj_mem a.1 a.2 (reps i)) (reps j)⁻¹⟩ :=
        Subtype.ext (by group)
      have h3' : (⟨(reps i)⁻¹ * ((reps i) * a.1 * (reps i)⁻¹) * (reps i),
          by simpa using hA_norm.conj_mem _ (hA_norm.conj_mem a.1 a.2 (reps i)) (reps i)⁻¹⟩ : A) = a :=
        Subtype.ext (by group)
      rw [h2', ← h1, h3']
    have heq := QuotientGroup.eq.mpr hmem2
    change ⟦Quotient.out i⟧ = ⟦Quotient.out j⟧ at heq
    rwa [Quotient.out_eq, Quotient.out_eq] at heq
  have hlin : LinearIndependent (ZMod r) v_cos := by
    rw [Fintype.linearIndependent_iff]; intro g hg q
    have hzero := sum_eigenspaces_eq_zero (fun a : A => a.1.1) Finset.univ χ_cos
      (fun i => g i • v_cos i) (fun i _ j _ hne => hχ_dist i j hne)
      (fun i _ a => by
        rw [map_smul, smul_comm]; congr 1
        have h2 := congrArg (reps i).1 (hχ ⟨(reps i)⁻¹ * a.1 * (reps i),
          by simpa using hA_norm.conj_mem a.1 a.2 (reps i)⁻¹⟩)
        change (reps i).1 ((reps i).1⁻¹ (a.1.1 ((reps i).1 u₀))) = (reps i).1 (χ_cos i a • u₀) at h2
        rw [show (reps i).1 ((reps i).1⁻¹ (a.1.1 ((reps i).1 u₀))) = a.1.1 ((reps i).1 u₀)
          from LinearEquiv.apply_symm_apply (reps i).1 _, map_smul] at h2; exact h2)
      hg q (Finset.mem_univ q)
    exact (smul_eq_zero.mp hzero).resolve_right fun h =>
      hu₀0 ((reps q).1.injective (h.trans (map_zero _).symm))
  have hcard_idx : Fintype.card (Q ⧸ Stab) = Stab.index := by
    rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
  have hidx_le : Stab.index ≤ 2 := hdim ▸ hcard_idx ▸ hlin.fintype_card_le_finrank
  have hidx2_stab : Stab.index = 2 := by
    have h2le : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
    omega
  -- Pick σ ∈ Q \ Stab, let L₁ = Eχ, L₂ = σ • Eχ (disjoint 1D subspaces spanning E!)
  obtain ⟨σ, hσ⟩ : ∃ σ : Q, σ ∉ Stab := by
    by_contra hall; push Not at hall
    exact hStab_ne (eq_top_iff.mpr fun q _ => hall q)
  have hcos : ∀ q : Q, q ∈ Stab ∨ σ⁻¹ * q ∈ Stab := by
    intro q
    have hne : ((1 : Q) : Q ⧸ Stab) ≠ (σ : Q ⧸ Stab) := fun h =>
      hσ (by simpa using QuotientGroup.eq.mp h)
    have hall : ∀ c : Q ⧸ Stab, c = ((1 : Q) : Q ⧸ Stab) ∨ c = (σ : Q ⧸ Stab) := by
      intro c; by_contra hboth; push Not at hboth
      have h3 : ({((1 : Q) : Q ⧸ Stab), (σ : Q ⧸ Stab), c} : Finset (Q ⧸ Stab)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hboth.2.symm]
        · simp [hne, hboth.1.symm]
      have hle := Finset.card_le_univ ({((1 : Q) : Q ⧸ Stab), (σ : Q ⧸ Stab), c} : Finset (Q ⧸ Stab))
      rw [h3, Fintype.card_eq_nat_card, ← Subgroup.index_eq_card, hidx2_stab] at hle; omega
    rcases hall (q : Q ⧸ Stab) with h1 | h2'
    · left; simpa using QuotientGroup.eq.mp h1.symm
    · right; exact QuotientGroup.eq.mp h2'.symm
  have hσsq : σ * σ ∈ Stab := by
    rcases hcos (σ * σ) with h1 | h2
    · exact h1
    · exfalso; apply hσ; simpa using h2
  have hconj_stab : ∀ s ∈ Stab, σ⁻¹ * s * σ ∈ Stab := by
    intro s hs
    rcases hcos (σ⁻¹ * s * σ) with h1 | h2
    · exact h1
    · exfalso
      have h3 : (σ * σ) * (σ⁻¹ * (σ⁻¹ * s * σ)) ∈ Stab := Stab.mul_mem hσsq h2
      have h4 : (σ * σ) * (σ⁻¹ * (σ⁻¹ * s * σ)) = s * σ := by group
      rw [h4] at h3
      have h5 : s⁻¹ * (s * σ) ∈ Stab := Stab.mul_mem (Stab.inv_mem hs) h3
      exact hσ (by simpa using h5)
  let L₁ : Submodule (ZMod r) E := Eχ
  let L₂ : Submodule (ZMod r) E := Eχ.map σ.1.toLinearMap
  have hL₁L₂_disj : L₁ ⊓ L₂ = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro x ⟨hx₁, ⟨y, hy, rfl⟩⟩
    have hne_χ : ∃ a : A, χ ⟨σ⁻¹ * a * σ, by simpa using hA_norm.conj_mem a.1 a.2 σ⁻¹⟩ ≠ χ a := by
      by_contra hall; push Not at hall; exact hσ hall
    obtain ⟨a, ha⟩ := hne_χ
    have h1 : a.1.1 (σ.1 y) = χ a • σ.1 y := hx₁ a
    have h2 : a.1.1 (σ.1 y) = χ ⟨σ⁻¹ * a * σ, by simpa using hA_norm.conj_mem a.1 a.2 σ⁻¹⟩ • σ.1 y := by
      have := congrArg σ.1 (hy ⟨σ⁻¹ * a * σ, by simpa using hA_norm.conj_mem a.1 a.2 σ⁻¹⟩)
      change σ.1 (σ.1⁻¹ (a.1.1 (σ.1 y))) = σ.1 (_ • y) at this
      rw [show σ.1 (σ.1⁻¹ (a.1.1 (σ.1 y))) = a.1.1 (σ.1 y)
        from LinearEquiv.apply_symm_apply σ.1 _, map_smul] at this; exact this
    have hsub : (χ ⟨σ⁻¹ * a * σ, by simpa using hA_norm.conj_mem a.1 a.2 σ⁻¹⟩ - χ a) • σ.1 y = 0 := by
      rw [sub_smul, ← h2, ← h1, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ha)
  have hL₁_pos : 0 < Module.finrank (ZMod r) L₁ := by
    by_contra h0
    have hfin0 : Module.finrank (ZMod r) Eχ = 0 := by
      change ¬ 0 < Module.finrank (ZMod r) Eχ at h0; omega
    have : Eχ = ⊥ := Submodule.finrank_eq_zero.mp hfin0
    rw [this, Submodule.mem_bot] at hu₀E; exact hu₀0 hu₀E
  have hL₁_dim : Module.finrank (ZMod r) L₁ = 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
    have hle : Module.finrank (ZMod r) ↥(L₁ ⊔ L₂) ≤ 2 := hdim ▸ Submodule.finrank_le _
    have hL₂_eq : Module.finrank (ZMod r) L₂ = Module.finrank (ZMod r) L₁ :=
      LinearEquiv.finrank_map_eq σ.1 Eχ
    rw [hL₁L₂_disj, finrank_bot, hL₂_eq] at hsum; omega
  have hL₂_dim : Module.finrank (ZMod r) L₂ = 1 :=
    (LinearEquiv.finrank_map_eq σ.1 Eχ).trans hL₁_dim
  have hL₁L₂_compl : IsCompl L₁ L₂ := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨hL₁L₂_disj, Submodule.eq_top_of_finrank_eq ?_⟩
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
    rw [hL₁L₂_disj, finrank_bot, hL₁_dim, hL₂_dim] at hsum; omega
  -- Stab preserves L₁ and L₂, and Q \ Stab swaps L₁ ↔ L₂!
  have hStab_L₁ : ∀ s ∈ Stab, ∀ x ∈ L₁, s.1 x ∈ L₁ := by
    intro s hs x hx a
    have ha' : s⁻¹ * a.1 * s ∈ A := by simpa using hA_norm.conj_mem a.1 a.2 s⁻¹
    have h2 := congrArg s.1 (hx ⟨_, ha'⟩)
    change s.1 (s.1⁻¹ (a.1.1 (s.1 x))) = s.1 (χ ⟨_, ha'⟩ • x) at h2
    rw [show s.1 (s.1⁻¹ (a.1.1 (s.1 x))) = a.1.1 (s.1 x) from LinearEquiv.apply_symm_apply s.1 _,
      map_smul, hs a] at h2; exact h2
  have hStab_L₂ : ∀ s ∈ Stab, ∀ x ∈ L₂, s.1 x ∈ L₂ := by
    rintro s hs _ ⟨y, hy, rfl⟩
    refine ⟨(σ⁻¹ * s * σ).1 y, hStab_L₁ _ (hconj_stab s hs) y hy, ?_⟩
    change σ.1 (σ.1⁻¹ (s.1 (σ.1 y))) = s.1 (σ.1 y)
    exact LinearEquiv.apply_symm_apply σ.1 _
  have hNotStab_swap : ∀ q : Q, q ∉ Stab →
      (∀ x ∈ L₁, q.1 x ∈ L₂) ∧ (∀ x ∈ L₂, q.1 x ∈ L₁) := by
    intro q hq
    have hst : σ⁻¹ * q ∈ Stab := (hcos q).resolve_left hq
    refine ⟨fun x hx => ⟨(σ⁻¹ * q).1 x, hStab_L₁ _ hst x hx, by
      change σ.1 (σ.1⁻¹ (q.1 x)) = q.1 x; exact LinearEquiv.apply_symm_apply σ.1 _⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hmem : q * σ ∈ Stab := by
      have hmul' : q * σ = (σ * σ) * (σ⁻¹ * (σ⁻¹ * q) * σ) := by group
      rw [hmul']; exact Stab.mul_mem hσsq (hconj_stab _ hst)
    exact hStab_L₁ _ hmem y hy
  refine ⟨L₁, L₂, Stab, σ, u₀, σ.1 u₀, hL₁L₂_compl, hL₁_dim, hL₂_dim, hu₀E, hu₀0, ⟨u₀, hu₀E, rfl⟩,
    fun h => hu₀0 (σ.1.injective (h.trans (map_zero _).symm)), rfl, hσ, ?_, hStab_L₁, hStab_L₂, hNotStab_swap⟩
  intro q₁ q₂ h1 h2
  have h1' : σ⁻¹ * q₁ ∈ Stab := (hcos q₁).resolve_left h1
  have h2' : σ⁻¹ * q₂ ∈ Stab := (hcos q₂).resolve_left h2
  have h3 := Stab.mul_mem (Stab.inv_mem h1') h2'
  simpa [mul_assoc] using h3

/-- Monomial case for a `2`-group `Q` on `dim E = 2` (`r` odd):
`E` is `Q`-irreducible and `A`-reducible for self-centralizing abelian normal `A ⊴ Q`. -/
lemma two_pgroup_dim2_monomial (h2r : 2 ≠ r)
    (Q : Subgroup (E ≃ₗ[ZMod r] E)) (hQp : IsPGroup 2 Q) (hdim : Module.finrank (ZMod r) E = 2)
    (hQ_irred : ∀ M : Submodule (ZMod r) E, (∀ q ∈ Q, ∀ x ∈ M, q x ∈ M) → M = ⊥ ∨ M = ⊤)
    (A : Subgroup Q) (hA_norm : A.Normal)
    (hA_self : ∀ q : Q, (∀ a ∈ A, q * a = a * q) → q ∈ A)
    (U₀ : Submodule (ZMod r) E) (hU₀inv : ∀ a ∈ A, ∀ x ∈ U₀, a.1 x ∈ U₀)
    (hU₀ne : U₀ ≠ ⊥) (hU₀top : U₀ ≠ ⊤) (w : E) (hw0 : w ≠ 0) :
    ((∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ r - 1) →
      (r - 1 - (r - 1) / 3) * (r - 1) ≤ Nat.card (Good Q w)) ∧
    ((∀ p : ℕ, p.Prime → 3 ≤ p → ¬ p ∣ r - 1) →
      min (2 * (r - 1)) (((r - 1) / 2) * (r - 1)) ≤ Nat.card (Good Q w)) := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod r] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod r] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype Q := Fintype.ofFinite Q
  have hr_odd : r % 2 = 1 := by
    rcases (Fact.out : r.Prime).eq_two_or_odd with rfl | hodd
    · exact absurd rfl h2r
    · exact hodd
  have hr3 : 3 ≤ r := by have := (Fact.out : r.Prime).two_le; omega
  obtain ⟨L₁, L₂, Stab, σ, e₁, e₂, hL₁L₂_compl, hL₁_dim, hL₂_dim, he₁, he₁0, he₂, he₂0, hσe₁, hσ,
    hidx2_S, hStab_L₁, hStab_L₂, hNotStab_swap⟩ :=
    monomial_split_dim2 h2r Q hQp hdim hQ_irred A hA_norm hA_self U₀ hU₀inv hU₀ne hU₀top
  have hL₁L₂_disj : L₁ ⊓ L₂ = ⊥ := hL₁L₂_compl.disjoint.eq_bot
  have hL₁_span : ∀ x ∈ L₁, ∃ c : ZMod r, x = c • e₁ := fun x hx => by
    have hsp : Submodule.span (ZMod r) ({⟨e₁, he₁⟩} : Set L₁) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hL₁_dim, finrank_span_singleton]; exact fun h => he₁0 (congrArg Subtype.val h))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show (⟨x, hx⟩ : L₁) ∈ _ by rw [hsp]; trivial)
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  have hL₂_span : ∀ x ∈ L₂, ∃ c : ZMod r, x = c • e₂ := fun x hx => by
    have hsp : Submodule.span (ZMod r) ({⟨e₂, he₂⟩} : Set L₂) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hL₂_dim, finrank_span_singleton]; exact fun h => he₂0 (congrArg Subtype.val h))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show (⟨x, hx⟩ : L₂) ∈ _ by rw [hsp]; trivial)
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  have hcoord_uniq : ∀ a₁ a₂ b₁ b₂ : ZMod r, a₁ • e₁ + a₂ • e₂ = b₁ • e₁ + b₂ • e₂ → a₁ = b₁ ∧ a₂ = b₂ := by
    intro a₁ a₂ b₁ b₂ heq
    have hsub : (a₁ - b₁) • e₁ = (b₂ - a₂) • e₂ := by
      rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add, add_comm (b₂ • e₂)]; exact heq
    have h0 : (a₁ - b₁) • e₁ = 0 := by
      have : (a₁ - b₁) • e₁ ∈ L₁ ⊓ L₂ := ⟨L₁.smul_mem _ he₁, hsub ▸ L₂.smul_mem _ he₂⟩
      rwa [hL₁L₂_disj, Submodule.mem_bot] at this
    have h1 : a₁ = b₁ := sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right he₁0)
    have h2 : a₂ = b₂ := (sub_eq_zero.mp ((smul_eq_zero.mp (hsub.symm.trans h0)).resolve_right he₂0)).symm
    exact ⟨h1, h2⟩
  have hStab_diag : ∀ s : Stab, ∃ d₁ d₂ : (ZMod r)ˣ, s.1.1 e₁ = (d₁ : ZMod r) • e₁ ∧ s.1.1 e₂ = (d₂ : ZMod r) • e₂ := by
    intro s
    obtain ⟨c₁, hc₁⟩ := hL₁_span _ (hStab_L₁ s.1 s.2 e₁ he₁)
    obtain ⟨c₂, hc₂⟩ := hL₂_span _ (hStab_L₂ s.1 s.2 e₂ he₂)
    have hc₁0 : c₁ ≠ 0 := fun h => he₁0 (s.1.1.injective (by rw [hc₁, h, zero_smul, map_zero]))
    have hc₂0 : c₂ ≠ 0 := fun h => he₂0 (s.1.1.injective (by rw [hc₂, h, zero_smul, map_zero]))
    exact ⟨Units.mk0 c₁ hc₁0, Units.mk0 c₂ hc₂0, hc₁, hc₂⟩
  let S : Set E := {x : E | ∃ a b : ZMod r, a ≠ 0 ∧ b ≠ 0 ∧ x = a • e₁ + b • e₂}
  have hS_inv : ∀ q : Q, ∀ x ∈ S, q.1 x ∈ S := by
    rintro q _ ⟨a, b, ha, hb, rfl⟩
    by_cases hq : q ∈ Stab
    · obtain ⟨d₁, d₂, hd₁, hd₂⟩ := hStab_diag ⟨q, hq⟩
      refine ⟨a * d₁, b * d₂, mul_ne_zero ha d₁.ne_zero, mul_ne_zero hb d₂.ne_zero, ?_⟩
      rw [map_add, map_smul, map_smul, hd₁, hd₂, mul_smul, mul_smul]
    · obtain ⟨h12, h21⟩ := hNotStab_swap q hq
      obtain ⟨c₁, hc₁⟩ := hL₂_span _ (h12 e₁ he₁)
      obtain ⟨c₂, hc₂⟩ := hL₁_span _ (h21 e₂ he₂)
      have hc₁0 : c₁ ≠ 0 := fun h => he₁0 (q.1.injective (by rw [hc₁, h, zero_smul, map_zero]))
      have hc₂0 : c₂ ≠ 0 := fun h => he₂0 (q.1.injective (by rw [hc₂, h, zero_smul, map_zero]))
      refine ⟨b * c₂, a * c₁, mul_ne_zero hb hc₂0, mul_ne_zero ha hc₁0, ?_⟩
      rw [map_add, map_smul, map_smul, hc₁, hc₂, mul_smul, mul_smul, add_comm]
  have hS_card : Nat.card S = (r - 1) * (r - 1) := by
    let eS : {a : ZMod r // a ≠ 0} × {b : ZMod r // b ≠ 0} ≃ S :=
      { toFun := fun ⟨a, b⟩ => ⟨a.1 • e₁ + b.1 • e₂, ⟨a.1, b.1, a.2, b.2, rfl⟩⟩
        invFun := fun x =>
          ⟨⟨Classical.choose x.2, (Classical.choose_spec (Classical.choose_spec x.2)).1⟩,
           ⟨Classical.choose (Classical.choose_spec x.2), (Classical.choose_spec (Classical.choose_spec x.2)).2.1⟩⟩
        left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by
          have hspec := Classical.choose_spec (Classical.choose_spec (⟨a, b, ha, hb, rfl⟩ : a • e₁ + b • e₂ ∈ S))
          obtain ⟨h1, h2⟩ := hcoord_uniq _ _ _ _ hspec.2.2.symm
          exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
        right_inv := fun ⟨x, hx⟩ => Subtype.ext (Classical.choose_spec (Classical.choose_spec hx)).2.2.symm }
    rw [← Nat.card_congr eS, Nat.card_eq_fintype_card, Fintype.card_prod, card_ne_zero_eq, ZMod.card]
  have hStab_free : ∀ s ∈ Stab, ∀ x ∈ S, s.1 x = x → s = 1 := by
    rintro s hs _ ⟨a, b, ha, hb, rfl⟩ hfix
    obtain ⟨d₁, d₂, hd₁, hd₂⟩ := hStab_diag ⟨s, hs⟩
    rw [map_add, map_smul, map_smul, hd₁, hd₂, smul_smul, smul_smul] at hfix
    obtain ⟨h1, h2⟩ := hcoord_uniq _ _ _ _ hfix
    have hd1 : (d₁ : ZMod r) = 1 := mul_left_cancel₀ ha (h1.trans (mul_one a).symm)
    have hd2 : (d₂ : ZMod r) = 1 := mul_left_cancel₀ hb (h2.trans (mul_one b).symm)
    apply Subtype.ext
    refine eq_one_of_fix_isCompl L₁ L₂ hL₁L₂_compl s.1 (fun y hy => ?_) (fun y hy => ?_)
    · obtain ⟨c, rfl⟩ := hL₁_span y hy; rw [map_smul, hd₁, hd1, one_smul]
    · obtain ⟨c, rfl⟩ := hL₂_span y hy; rw [map_smul, hd₂, hd2, one_smul]
  -- Swap form of any q ∉ Stab
  have hSwap_form : ∀ q : Q, q ∉ Stab →
      ∃ c₁ c₂ : (ZMod r)ˣ, q.1 e₁ = (c₁ : ZMod r) • e₂ ∧ q.1 e₂ = (c₂ : ZMod r) • e₁ := by
    intro q hq
    obtain ⟨h12, h21⟩ := hNotStab_swap q hq
    obtain ⟨c₁, hc₁⟩ := hL₂_span _ (h12 e₁ he₁)
    obtain ⟨c₂, hc₂⟩ := hL₁_span _ (h21 e₂ he₂)
    have hc₁0 : c₁ ≠ 0 := fun h => he₁0 (q.1.injective (by rw [hc₁, h, zero_smul, map_zero]))
    have hc₂0 : c₂ ≠ 0 := fun h => he₂0 (q.1.injective (by rw [hc₂, h, zero_smul, map_zero]))
    exact ⟨Units.mk0 c₁ hc₁0, Units.mk0 c₂ hc₂0, hc₁, hc₂⟩
  have hfix_card : ∀ q : Q, q ∉ Stab → (∃ x ∈ S, q.1 x = x) →
      Nat.card {x : E | x ∈ S ∧ q.1 x = x} = r - 1 := by
    rintro q hq ⟨_, ⟨a₀, b₀, ha₀, hb₀, rfl⟩, hqx₀⟩
    obtain ⟨c₁, c₂, hc₁, hc₂⟩ := hSwap_form q hq
    rw [map_add, map_smul, map_smul, hc₁, hc₂, smul_smul, smul_smul, add_comm] at hqx₀
    obtain ⟨h1, h2⟩ := hcoord_uniq _ _ _ _ hqx₀
    have hc12 : (c₁ : ZMod r) * (c₂ : ZMod r) = 1 := by
      have h3 : (a₀ * c₁) * c₂ = a₀ := by rw [h2, h1]
      rw [mul_assoc] at h3
      exact mul_left_cancel₀ ha₀ (h3.trans (mul_one a₀).symm)
    let eF : {a : ZMod r // a ≠ 0} ≃ {x : E | x ∈ S ∧ q.1 x = x} :=
      { toFun := fun a =>
          ⟨a.1 • e₁ + (a.1 * c₁) • e₂,
            ⟨a.1, a.1 * c₁, a.2, mul_ne_zero a.2 c₁.ne_zero, rfl⟩, by
            rw [map_add, map_smul, map_smul, hc₁, hc₂, smul_smul, smul_smul, add_comm,
              mul_assoc, hc12, mul_one]⟩
        invFun := fun x =>
          ⟨Classical.choose x.2.1, (Classical.choose_spec (Classical.choose_spec x.2.1)).1⟩
        left_inv := fun ⟨a, ha⟩ => Subtype.ext <| by
          have hspec := Classical.choose_spec (Classical.choose_spec
            (⟨a, a * c₁, ha, mul_ne_zero ha c₁.ne_zero, rfl⟩ : a • e₁ + (a * c₁) • e₂ ∈ S))
          exact (hcoord_uniq _ _ _ _ hspec.2.2.symm).1
        right_inv := fun ⟨x, hxS, hqx⟩ => Subtype.ext <| by
          dsimp only
          set a := Classical.choose hxS
          set b := Classical.choose (Classical.choose_spec hxS)
          have hspec := Classical.choose_spec (Classical.choose_spec hxS)
          have hxe : x = a • e₁ + b • e₂ := hspec.2.2
          have hqx' : q.1 (a • e₁ + b • e₂) = a • e₁ + b • e₂ := hxe ▸ hqx
          rw [map_add, map_smul, map_smul, hc₁, hc₂, smul_smul, smul_smul, add_comm] at hqx'
          obtain ⟨_, hb_eq⟩ := hcoord_uniq _ _ _ _ hqx'
          rw [hb_eq, ← hxe] }
    rw [← Nat.card_congr eF, Nat.card_eq_fintype_card, card_ne_zero_eq, ZMod.card]
  -- Define clean diagonal characters χ₁, χ₂ : Stab →* (ZMod r)ˣ
  let χ₁ : Stab →* (ZMod r)ˣ :=
    { toFun := fun s => Classical.choose (hStab_diag s)
      map_one' := by
        obtain ⟨_, hd₁, _⟩ := Classical.choose_spec (hStab_diag (1 : Stab))
        apply Units.ext; rw [Units.val_one]
        exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, ← hd₁]; exact sub_self _)).resolve_right he₁0)
      map_mul' := fun a b => by
        obtain ⟨_, hda₁, _⟩ := Classical.choose_spec (hStab_diag a)
        obtain ⟨_, hdb₁, _⟩ := Classical.choose_spec (hStab_diag b)
        obtain ⟨_, hdab₁, _⟩ := Classical.choose_spec (hStab_diag (a * b))
        let ca : (ZMod r)ˣ := Classical.choose (hStab_diag a)
        let cb : (ZMod r)ˣ := Classical.choose (hStab_diag b)
        let cab : (ZMod r)ˣ := Classical.choose (hStab_diag (a * b))
        have hmul : (a * b).1.1 e₁ = ((ca : ZMod r) * (cb : ZMod r)) • e₁ := by
          change a.1.1 (b.1.1 e₁) = _
          rw [hdb₁, map_smul, hda₁, smul_smul, mul_comm]
        apply Units.ext; rw [Units.val_mul]
        exact sub_eq_zero.mp ((smul_eq_zero.mp (by
          show ((cab : ZMod r) - (ca : ZMod r) * (cb : ZMod r)) • e₁ = 0
          rw [sub_smul, ← hdab₁, ← hmul, sub_self])).resolve_right he₁0) }
  let χ₂ : Stab →* (ZMod r)ˣ :=
    { toFun := fun s => Classical.choose (Classical.choose_spec (hStab_diag s))
      map_one' := by
        have hd₂ := (Classical.choose_spec (Classical.choose_spec (hStab_diag (1 : Stab)))).2
        apply Units.ext; rw [Units.val_one]
        exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, ← hd₂]; exact sub_self _)).resolve_right he₂0)
      map_mul' := fun a b => by
        have hda₂ := (Classical.choose_spec (Classical.choose_spec (hStab_diag a))).2
        have hdb₂ := (Classical.choose_spec (Classical.choose_spec (hStab_diag b))).2
        have hdab₂ := (Classical.choose_spec (Classical.choose_spec (hStab_diag (a * b)))).2
        let ca : (ZMod r)ˣ := Classical.choose (Classical.choose_spec (hStab_diag a))
        let cb : (ZMod r)ˣ := Classical.choose (Classical.choose_spec (hStab_diag b))
        let cab : (ZMod r)ˣ := Classical.choose (Classical.choose_spec (hStab_diag (a * b)))
        have hmul : (a * b).1.1 e₂ = ((ca : ZMod r) * (cb : ZMod r)) • e₂ := by
          change a.1.1 (b.1.1 e₂) = _
          rw [hdb₂, map_smul, hda₂, smul_smul, mul_comm]
        apply Units.ext; rw [Units.val_mul]
        exact sub_eq_zero.mp ((smul_eq_zero.mp (by
          show ((cab : ZMod r) - (ca : ZMod r) * (cb : ZMod r)) • e₂ = 0
          rw [sub_smul, ← hdab₂, ← hmul, sub_self])).resolve_right he₂0) }
  have hχ₁_apply : ∀ s : Stab, s.1.1 e₁ = (χ₁ s : ZMod r) • e₁ := fun s =>
    (Classical.choose_spec (Classical.choose_spec (hStab_diag s))).1
  have hχ₂_apply : ∀ s : Stab, s.1.1 e₂ = (χ₂ s : ZMod r) • e₂ := fun s =>
    (Classical.choose_spec (Classical.choose_spec (hStab_diag s))).2
  have hStab_ext : ∀ a b : Stab, χ₁ a = χ₁ b → χ₂ a = χ₂ b → a = b := by
    intro a b h1 h2
    apply Subtype.ext; apply Subtype.ext; ext x
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ L₁ ⊔ L₂ by rw [hL₁L₂_compl.codisjoint.eq_top]; trivial)
    obtain ⟨α, rfl⟩ := hL₁_span x₁ hx₁; obtain ⟨β, rfl⟩ := hL₂_span x₂ hx₂
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      hχ₁_apply a, hχ₁_apply b, hχ₂_apply a, hχ₂_apply b, h1, h2]
  have hStab_ab : ∀ a b : Stab, a * b = b * a := fun a b =>
    hStab_ext _ _ (by rw [map_mul, map_mul, mul_comm]) (by rw [map_mul, map_mul, mul_comm])
  have hSwap_conj_diag : ∀ q : Q, q ∉ Stab → ∀ s : Stab,
      q * s.1 * q⁻¹ = s.1⁻¹ → χ₂ s = (χ₁ s)⁻¹ := by
    intro q hq s hconj
    obtain ⟨c₁, c₂, hc₁, hc₂⟩ := hSwap_form q hq
    have hq_s_e₂ : q.1 (s.1.1 e₂) = (χ₂ s : ZMod r) • (c₂ : ZMod r) • e₁ := by
      rw [hχ₂_apply s, map_smul, hc₂]
    have hsinv_q_e₂ : s.1.1⁻¹ (q.1 e₂) = ((χ₁ s)⁻¹ : (ZMod r)ˣ) • (c₂ : ZMod r) • e₁ := by
      have h1 : s.1.1⁻¹ e₁ = ((χ₁ s)⁻¹ : (ZMod r)ˣ) • e₁ := by
        apply s.1.1.injective
        rw [show s.1.1 (s.1.1⁻¹ e₁) = e₁ from LinearEquiv.apply_symm_apply s.1.1 e₁,
          Units.smul_def, map_smul, hχ₁_apply s, smul_smul, Units.val_inv_eq_inv_val,
          inv_mul_cancel₀ (χ₁ s).ne_zero, one_smul]
      rw [hc₂, map_smul, h1, Units.smul_def, Units.smul_def, smul_smul, smul_smul, mul_comm]
    have heq := congrArg (fun g : Q => g.1 (q.1 e₂)) hconj
    change q.1 (s.1.1 (q.1⁻¹ (q.1 e₂))) = s.1.1⁻¹ (q.1 e₂) at heq
    rw [show q.1⁻¹ (q.1 e₂) = e₂ from LinearEquiv.symm_apply_apply q.1 e₂,
      hq_s_e₂, hsinv_q_e₂, Units.smul_def, smul_smul, smul_smul] at heq
    have hcoeff : (χ₂ s : ZMod r) * c₂ = ((χ₁ s)⁻¹ : (ZMod r)ˣ) * c₂ :=
      sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, heq, sub_self])).resolve_right he₁0)
    exact Units.ext (mul_right_cancel₀ c₂.ne_zero hcoeff)
  let I : Set Q := {q : Q | q ∉ Stab ∧ ∃ x ∈ S, q.1 x = x}
  have hI_sq : ∀ q ∈ I, q * q = 1 := by
    rintro q ⟨hqS, x, hxS, hqx⟩
    have hqinv : q⁻¹ ∉ Stab := fun h => hqS (by simpa using Stab.inv_mem h)
    exact hStab_free (q * q) (by simpa using hidx2_S q⁻¹ q hqinv hqS) x hxS
      (by change q.1 (q.1 x) = x; rw [hqx, hqx])
  have hI_pow2_dvd : Nat.card I = 0 ∨ (∃ j : ℕ, Nat.card I = 2 ^ j) ∧ Nat.card I ∣ r - 1 := by
    by_cases hIe : I.Nonempty
    · right
      obtain ⟨q₀, hq₀I⟩ := hIe
      have hq₀2 : q₀ * q₀ = 1 := hI_sq q₀ hq₀I
      obtain ⟨c₁₀, c₂₀, hc₁₀, hc₂₀⟩ := hSwap_form q₀ hq₀I.1
      have hc12₀ : (c₁₀ : ZMod r) * (c₂₀ : ZMod r) = 1 := by
        obtain ⟨_, ⟨a₀, b₀, ha₀, hb₀, rfl⟩, hqx₀⟩ := hq₀I.2
        rw [map_add, map_smul, map_smul, hc₁₀, hc₂₀, smul_smul, smul_smul, add_comm] at hqx₀
        obtain ⟨h1, h2⟩ := hcoord_uniq _ _ _ _ hqx₀
        have h3 : (a₀ * c₁₀) * c₂₀ = a₀ := by rw [h2, h1]
        rw [mul_assoc] at h3
        exact mul_left_cancel₀ ha₀ (h3.trans (mul_one a₀).symm)
      let N : Subgroup Stab :=
        { carrier := {s : Stab | q₀ * s.1 * q₀⁻¹ = s.1⁻¹}
          one_mem' := by simp
          mul_mem' := fun {a b} ha hb => by
            have hab : a.1 * b.1 = b.1 * a.1 := congrArg Subtype.val (hStab_ab a b)
            calc q₀ * (a.1 * b.1) * q₀⁻¹ = (q₀ * a.1 * q₀⁻¹) * (q₀ * b.1 * q₀⁻¹) := by group
              _ = a.1⁻¹ * b.1⁻¹ := by rw [ha, hb]
              _ = (b.1 * a.1)⁻¹ := (mul_inv_rev b.1 a.1).symm
              _ = (a.1 * b.1)⁻¹ := by rw [hab]
          inv_mem' := fun {a} ha => by
            calc q₀ * a.1⁻¹ * q₀⁻¹ = (q₀ * a.1 * q₀⁻¹)⁻¹ := by group
              _ = (a.1⁻¹)⁻¹ := by rw [ha] }
      let embN : N →* (ZMod r)ˣ := χ₁.comp N.subtype
      have hembN_inj : Function.Injective embN := fun a b h => by
        have h2 : χ₂ a.1 = χ₂ b.1 := by
          rw [hSwap_conj_diag q₀ hq₀I.1 a.1 a.2, hSwap_conj_diag q₀ hq₀I.1 b.1 b.2]
          exact congrArg Inv.inv h
        exact Subtype.ext (hStab_ext a.1 b.1 h h2)
      let eIN : I ≃ N :=
        { toFun := fun q =>
            have hs : q.1 * q₀⁻¹ ∈ Stab := by
              have hq₀inv : q₀⁻¹ ∉ Stab := fun h => hq₀I.1 (by simpa using Stab.inv_mem h)
              have hqinv : q.1⁻¹ ∉ Stab := fun h => q.2.1 (by simpa using Stab.inv_mem h)
              simpa using hidx2_S q.1⁻¹ q₀⁻¹ hqinv hq₀inv
            ⟨⟨q.1 * q₀⁻¹, hs⟩, by
              have hq_inv : q.1 = q.1⁻¹ := mul_eq_one_iff_eq_inv.mp (hI_sq q.1 q.2)
              calc q₀ * (q.1 * q₀⁻¹) * q₀⁻¹ = (q₀ * q.1) * (q₀ * q₀)⁻¹ := by group
                _ = q₀ * q.1 := by rw [hq₀2, inv_one, mul_one]
                _ = q₀ * q.1⁻¹ := by rw [← hq_inv]
                _ = (q.1 * q₀⁻¹)⁻¹ := by group⟩
          invFun := fun s =>
            ⟨s.1.1 * q₀, fun hmem => hq₀I.1 (by
              have := Stab.mul_mem (Stab.inv_mem s.1.2) hmem; simpa using this), by
              have hd2_eq : χ₂ s.1 = (χ₁ s.1)⁻¹ := hSwap_conj_diag q₀ hq₀I.1 s.1 s.2
              refine ⟨e₁ + ((χ₂ s.1 : ZMod r) * c₁₀) • e₂,
                ⟨1, (χ₂ s.1 : ZMod r) * c₁₀, one_ne_zero, mul_ne_zero (χ₂ s.1).ne_zero c₁₀.ne_zero, by rw [one_smul]⟩, ?_⟩
              change s.1.1.1 (q₀.1 (e₁ + ((χ₂ s.1 : ZMod r) * c₁₀) • e₂)) = e₁ + ((χ₂ s.1 : ZMod r) * c₁₀) • e₂
              rw [map_add, map_smul, hc₁₀, hc₂₀, map_add, map_smul, map_smul, map_smul,
                hχ₁_apply s.1, hχ₂_apply s.1, smul_smul, smul_smul, smul_smul]
              have h1 : (χ₂ s.1 : ZMod r) * c₁₀ * c₂₀ * (χ₁ s.1 : ZMod r) = 1 := by
                calc (χ₂ s.1 : ZMod r) * c₁₀ * c₂₀ * (χ₁ s.1 : ZMod r)
                    = ((χ₂ s.1 : ZMod r) * (χ₁ s.1 : ZMod r)) * ((c₁₀ : ZMod r) * c₂₀) := by ring
                  _ = 1 * 1 := by
                      rw [hc12₀, hd2_eq, Units.val_inv_eq_inv_val, inv_mul_cancel₀ (χ₁ s.1).ne_zero]
                  _ = 1 := mul_one 1
              rw [h1, one_smul, mul_comm (c₁₀ : ZMod r), add_comm]⟩
          left_inv := fun q => Subtype.ext (by group)
          right_inv := fun s => Subtype.ext (Subtype.ext (by group)) }
      have hNp : IsPGroup 2 N := (hQp.to_subgroup Stab).to_subgroup N
      obtain ⟨t, ht⟩ := hNp.exists_card_eq
      have hN_dvd : Nat.card N ∣ r - 1 := by
        have hiso := MulEquiv.ofBijective embN.rangeRestrict
          ⟨fun a b h => hembN_inj (congrArg Subtype.val h), embN.rangeRestrict_surjective⟩
        have hcard_u : Nat.card (ZMod r)ˣ = r - 1 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
        rw [Nat.card_congr hiso.toEquiv, ← hcard_u]
        exact Subgroup.card_subgroup_dvd_card embN.range
      rw [Nat.card_congr eIN]
      exact ⟨⟨t, ht⟩, hN_dvd⟩
    · left; rw [Set.not_nonempty_iff_eq_empty] at hIe; rw [hIe]; simp
  have hI_dvd : Nat.card I = 0 ∨ Nat.card I ∣ r - 1 :=
    hI_pow2_dvd.imp id (fun h => h.2)
  have hI_conj : ∀ q₀ ∈ I, Nat.card I ≤ 2 * Nat.card {q : Q | ∃ s ∈ Stab, s * q₀ * s⁻¹ = q} := by
    intro q₀ hq₀I
    have hq₀2 : q₀ * q₀ = 1 := hI_sq q₀ hq₀I
    let Orb : Set Q := {q : Q | ∃ s ∈ Stab, s * q₀ * s⁻¹ = q}
    have hqS : ∀ q ∈ I, q * q₀⁻¹ ∈ Stab := fun q hq => by
      have hq₀inv : q₀⁻¹ ∉ Stab := fun h => hq₀I.1 (by simpa using Stab.inv_mem h)
      have hqinv : q⁻¹ ∉ Stab := fun h => hq.1 (by simpa using Stab.inv_mem h)
      simpa using hidx2_S q⁻¹ q₀⁻¹ hqinv hq₀inv
    let f : I → Orb := fun q => ⟨(q.1 * q₀⁻¹) * q₀ * (q.1 * q₀⁻¹)⁻¹, ⟨q.1 * q₀⁻¹, hqS q.1 q.2, rfl⟩⟩
    have hfiber_le2 : ∀ y : Orb, (Finset.univ.filter (fun q : I => f q = y)).card ≤ 2 := by
      intro y
      by_cases hne : (Finset.univ.filter (fun q : I => f q = y)).Nonempty
      · obtain ⟨q₁, hq₁⟩ := hne
        have hq₁_eq : f q₁ = y := (Finset.mem_filter.mp hq₁).2
        let diffStab : I → Stab := fun q₂ =>
          ⟨q₂.1 * q₁.1⁻¹, by
            have := Stab.mul_mem (hqS q₂.1 q₂.2) (Stab.inv_mem (hqS q₁.1 q₁.2))
            simpa [mul_assoc] using this⟩
        let d1_of : I → ZMod r := fun q₂ => (χ₁ (diffStab q₂) : ZMod r)
        have hconj_q0 : ∀ q₂ : I, q₀ * (diffStab q₂).1 * q₀⁻¹ = (diffStab q₂).1⁻¹ := by
          intro q₂
          have h1 : ∀ q : I, q₀ * (q.1 * q₀⁻¹) * q₀⁻¹ = (q.1 * q₀⁻¹)⁻¹ := fun q => by
            have hq_inv : q.1 = q.1⁻¹ := mul_eq_one_iff_eq_inv.mp (hI_sq q.1 q.2)
            calc q₀ * (q.1 * q₀⁻¹) * q₀⁻¹ = (q₀ * q.1) * (q₀ * q₀)⁻¹ := by group
              _ = q₀ * q.1 := by rw [hq₀2, inv_one, mul_one]
              _ = q₀ * q.1⁻¹ := by rw [← hq_inv]
              _ = (q.1 * q₀⁻¹)⁻¹ := by group
          have heq : (diffStab q₂).1 = (q₂.1 * q₀⁻¹) * (q₁.1 * q₀⁻¹)⁻¹ := by
            change q₂.1 * q₁.1⁻¹ = _; group
          have hcomm : (q₂.1 * q₀⁻¹) * (q₁.1 * q₀⁻¹)⁻¹ = (q₁.1 * q₀⁻¹)⁻¹ * (q₂.1 * q₀⁻¹) :=
            congrArg Subtype.val (hStab_ab ⟨q₂.1 * q₀⁻¹, hqS q₂.1 q₂.2⟩ ⟨(q₁.1 * q₀⁻¹)⁻¹, Stab.inv_mem (hqS q₁.1 q₁.2)⟩)
          rw [heq]
          calc q₀ * ((q₂.1 * q₀⁻¹) * (q₁.1 * q₀⁻¹)⁻¹) * q₀⁻¹
              = (q₀ * (q₂.1 * q₀⁻¹) * q₀⁻¹) * (q₀ * (q₁.1 * q₀⁻¹) * q₀⁻¹)⁻¹ := by group
            _ = (q₂.1 * q₀⁻¹)⁻¹ * ((q₁.1 * q₀⁻¹)⁻¹)⁻¹ := by rw [h1 q₂, h1 q₁]
            _ = ((q₁.1 * q₀⁻¹)⁻¹ * (q₂.1 * q₀⁻¹))⁻¹ := by group
            _ = ((q₂.1 * q₀⁻¹) * (q₁.1 * q₀⁻¹)⁻¹)⁻¹ := by rw [← hcomm]
        have hd1_inj : Function.Injective d1_of := fun a b h => by
          have hu : χ₁ (diffStab a) = χ₁ (diffStab b) := Units.ext h
          have hu2 : χ₂ (diffStab a) = χ₂ (diffStab b) := by
            rw [hSwap_conj_diag q₀ hq₀I.1 _ (hconj_q0 a), hSwap_conj_diag q₀ hq₀I.1 _ (hconj_q0 b), hu]
          have hst := congrArg Subtype.val (hStab_ext _ _ hu hu2)
          exact Subtype.ext (mul_right_cancel hst)
        have hsub : ∀ q₂ ∈ Finset.univ.filter (fun q : I => f q = y),
            d1_of q₂ ∈ ({(1 : ZMod r), (-1 : ZMod r)} : Finset (ZMod r)) := by
          intro q₂ hq₂
          have hf_eq : (q₂.1 * q₀⁻¹) * q₀ * (q₂.1 * q₀⁻¹)⁻¹ = (q₁.1 * q₀⁻¹) * q₀ * (q₁.1 * q₀⁻¹)⁻¹ :=
            congrArg Subtype.val ((Finset.mem_filter.mp hq₂).2.trans hq₁_eq.symm)
          have hconj_eq : ∀ q : I, (q.1 * q₀⁻¹) * q₀ * (q.1 * q₀⁻¹)⁻¹ = (q.1 * q₀⁻¹) * (q.1 * q₀⁻¹) * q₀ := by
            intro q
            have hq_inv : q.1⁻¹ = q.1 := (mul_eq_one_iff_eq_inv.mp (hI_sq q.1 q.2)).symm
            have hq0_inv : q₀ = q₀⁻¹ := mul_eq_one_iff_eq_inv.mp hq₀2
            calc (q.1 * q₀⁻¹) * q₀ * (q.1 * q₀⁻¹)⁻¹ = q.1 * q₀ * q.1⁻¹ := by group
              _ = q.1 * q₀ * q.1 := by rw [hq_inv]
              _ = q.1 * q₀ * q.1 * (q₀⁻¹ * q₀) := by group
              _ = (q.1 * q₀⁻¹) * (q.1 * q₀⁻¹) * q₀ := by rw [← hq0_inv]; group
          rw [hconj_eq q₂, hconj_eq q₁] at hf_eq
          have hsq_eq := mul_right_cancel hf_eq
          have hcomm : (q₂.1 * q₀⁻¹) * (q₁.1 * q₀⁻¹)⁻¹ = (q₁.1 * q₀⁻¹)⁻¹ * (q₂.1 * q₀⁻¹) :=
            congrArg Subtype.val (hStab_ab ⟨q₂.1 * q₀⁻¹, hqS q₂.1 q₂.2⟩ ⟨(q₁.1 * q₀⁻¹)⁻¹, Stab.inv_mem (hqS q₁.1 q₁.2)⟩)
          have hdiff_sq : diffStab q₂ * diffStab q₂ = 1 := by
            apply Subtype.ext
            change (q₂.1 * q₁.1⁻¹) * (q₂.1 * q₁.1⁻¹) = 1
            have h1 : q₂.1 * q₁.1⁻¹ = (q₂.1 * q₀⁻¹) * (q₁.1 * q₀⁻¹)⁻¹ := by group
            rw [h1]
            calc ((q₂.1 * q₀⁻¹) * (q₁.1 * q₀⁻¹)⁻¹) * ((q₂.1 * q₀⁻¹) * (q₁.1 * q₀⁻¹)⁻¹)
                = (q₂.1 * q₀⁻¹) * ((q₁.1 * q₀⁻¹)⁻¹ * (q₂.1 * q₀⁻¹)) * (q₁.1 * q₀⁻¹)⁻¹ := by group
              _ = (q₂.1 * q₀⁻¹) * ((q₂.1 * q₀⁻¹) * (q₁.1 * q₀⁻¹)⁻¹) * (q₁.1 * q₀⁻¹)⁻¹ := by rw [← hcomm]
              _ = ((q₂.1 * q₀⁻¹) * (q₂.1 * q₀⁻¹)) * ((q₁.1 * q₀⁻¹) * (q₁.1 * q₀⁻¹))⁻¹ := by group
              _ = 1 := by rw [hsq_eq, mul_inv_cancel]
          have hz2 : d1_of q₂ * d1_of q₂ = 1 := by
            have h1 := congrArg (fun s : Stab => (χ₁ s : ZMod r)) hdiff_sq
            simpa [d1_of, map_mul] using h1
          have hfac : (d1_of q₂ - 1) * (d1_of q₂ + 1) = 0 := by
            calc (d1_of q₂ - 1) * (d1_of q₂ + 1) = d1_of q₂ * d1_of q₂ - 1 := by ring
              _ = 0 := by rw [hz2, sub_self]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases mul_eq_zero.mp hfac with h1 | h2
          · left; exact sub_eq_zero.mp h1
          · right; exact eq_neg_of_add_eq_zero_left h2
        calc (Finset.univ.filter (fun q : I => f q = y)).card
            = ((Finset.univ.filter (fun q : I => f q = y)).image d1_of).card :=
              (Finset.card_image_of_injective _ hd1_inj).symm
          _ ≤ ({(1 : ZMod r), (-1 : ZMod r)} : Finset (ZMod r)).card := Finset.card_le_card fun _ hx => by
              obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hx; exact hsub q₂ hq₂
          _ ≤ 2 := Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
    have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset I))
      (t := (Finset.univ : Finset Orb)) (fun _ _ => Finset.mem_univ _)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.card_univ]
    calc (Finset.univ : Finset I).card
        = ∑ y ∈ (Finset.univ : Finset Orb), (Finset.univ.filter (fun q : I => f q = y)).card := hsum
      _ ≤ ∑ _y ∈ (Finset.univ : Finset Orb), 2 := Finset.sum_le_sum fun y _ => hfiber_le2 y
      _ = 2 * (Finset.univ : Finset Orb).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hres := index2_good_and_reg_bound Q Stab hidx2_S S hS_inv (r - 1) (r - 1)
    (by omega) hS_card hStab_free hfix_card hI_dvd hI_conj
  -- Now split on whether r - 1 has an odd prime factor!
  constructor
  · rintro ⟨p, hp_prime, hp3, hp_dvd⟩
    -- Since |I| = 0 or |I| = 2^j dividing r - 1, and p ≥ 3 divides r - 1, |I| ≤ (r - 1) / 3!
    have hI_le : Nat.card I ≤ (r - 1) / 3 := by
      rcases hI_pow2_dvd with h0 | ⟨⟨t, ht⟩, hdvd⟩
      · omega
      · have hcop : Nat.Coprime (2 ^ t) p :=
          Nat.Coprime.pow_left t (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
            have := (hp_prime.eq_one_or_self_of_dvd 2 h).resolve_left (by omega); omega)
        have hmul_dvd : 2 ^ t * p ∣ r - 1 := hcop.mul_dvd_of_dvd_of_dvd (ht ▸ hdvd) hp_dvd
        have hle : 2 ^ t * 3 ≤ r - 1 :=
          (Nat.mul_le_mul_left _ hp3).trans (Nat.le_of_dvd (by omega) hmul_dvd)
        rw [ht]; omega
    have hreg := hres.1
    exact ((Nat.mul_le_mul_right (r - 1) (Nat.sub_le_sub_left hI_le (r - 1))).trans hreg).trans
      (Nat.card_mono (Set.toFinite _) (reg_subset_good Q w))
  · intro _
    by_cases hwS : w ∈ S
    · exact (min_le_right _ _).trans (hres.2 w hwS)
    · -- w ≠ 0 and w ∉ S, so w ∈ (L₁ \ {0}) ∪ (L₂ \ {0})!
      -- Then (L₁ \ {0}) ∪ (L₂ \ {0}) ⊆ Good Q w, which has size 2 * (r - 1)!
      obtain ⟨w₁, hw₁, w₂, hw₂, hweq⟩ := Submodule.mem_sup.mp
        (show w ∈ L₁ ⊔ L₂ by rw [hL₁L₂_compl.codisjoint.eq_top]; trivial)
      obtain ⟨a, rfl⟩ := hL₁_span w₁ hw₁
      obtain ⟨b, rfl⟩ := hL₂_span w₂ hw₂
      have hor : a = 0 ∨ b = 0 := by
        by_contra hboth; push Not at hboth
        exact hwS ⟨a, b, hboth.1, hboth.2, hweq.symm⟩
      let A1 : Finset E := (Finset.univ.filter (fun c : ZMod r => c ≠ 0)).image (· • e₁)
      let A2 : Finset E := (Finset.univ.filter (fun c : ZMod r => c ≠ 0)).image (· • e₂)
      have hA1_card : A1.card = r - 1 := by
        rw [Finset.card_image_of_injective _ (smul_left_injective (ZMod r) he₁0),
          ← Fintype.card_subtype, card_ne_zero_eq, ZMod.card]
      have hA2_card : A2.card = r - 1 := by
        rw [Finset.card_image_of_injective _ (smul_left_injective (ZMod r) he₂0),
          ← Fintype.card_subtype, card_ne_zero_eq, ZMod.card]
      have hA_disj : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨c1, hc1, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨c2, _, hce⟩ := Finset.mem_image.mp hx2
        have h0 : c1 • e₁ + (0 : ZMod r) • e₂ = (0 : ZMod r) • e₁ + c2 • e₂ := by
          rw [zero_smul, zero_smul, add_zero, zero_add]; exact hce.symm
        exact (Finset.mem_filter.mp hc1).2 (hcoord_uniq _ _ _ _ h0).1
      have hA_sub : A1 ∪ A2 ⊆ Finset.univ.filter (fun x : E => x ∈ Good Q w) := by
        intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hor with rfl | rfl
        · have hb0 : b ≠ 0 := fun h => hw0 (by rw [← hweq, h, zero_smul, zero_smul, add_zero])
          have hwb : w = b • e₂ := by rw [← hweq, zero_smul, zero_add]
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx1
            have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
            obtain ⟨c₂, hc₂⟩ := hL₁_span _ ((hNotStab_swap σ hσ).2 e₂ he₂)
            have hc₂0 : c₂ ≠ 0 := fun h => he₂0 (σ.1.injective (by rw [hc₂, h, zero_smul, map_zero]))
            have hx_eq : c • e₁ = (c * (b * c₂)⁻¹) • σ.1 w := by
              rw [hwb, map_smul, hc₂, smul_smul, smul_smul]
              congr 1
              have h1 : (c * (b * c₂)⁻¹) * b * c₂ = c * ((b * c₂)⁻¹ * (b * c₂)) := by ring
              rw [h1, inv_mul_cancel₀ (mul_ne_zero hb0 hc₂0), mul_one]
            rw [hx_eq]
            exact smul_orbit_subset_good Q w (mul_ne_zero hc0 (inv_ne_zero (mul_ne_zero hb0 hc₂0))) σ.2
          · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx2
            have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
            have hx_eq : c • e₂ = (c * b⁻¹) • (1 : E ≃ₗ[ZMod r] E) w := by
              change c • e₂ = (c * b⁻¹) • w
              rw [hwb, smul_smul, mul_assoc, inv_mul_cancel₀ hb0, mul_one]
            rw [hx_eq]
            exact smul_orbit_subset_good Q w (mul_ne_zero hc0 (inv_ne_zero hb0)) Q.one_mem
        · have ha0 : a ≠ 0 := fun h => hw0 (by rw [← hweq, h, zero_smul, zero_smul, add_zero])
          have hwa : w = a • e₁ := by rw [← hweq, zero_smul, add_zero]
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx1
            have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
            have hx_eq : c • e₁ = (c * a⁻¹) • (1 : E ≃ₗ[ZMod r] E) w := by
              change c • e₁ = (c * a⁻¹) • w
              rw [hwa, smul_smul, mul_assoc, inv_mul_cancel₀ ha0, mul_one]
            rw [hx_eq]
            exact smul_orbit_subset_good Q w (mul_ne_zero hc0 (inv_ne_zero ha0)) Q.one_mem
          · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx2
            have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
            have hx_eq : c • e₂ = (c * a⁻¹) • σ.1 w := by
              rw [hwa, map_smul, hσe₁, smul_smul, mul_assoc, inv_mul_cancel₀ ha0, mul_one]
            rw [hx_eq]
            exact smul_orbit_subset_good Q w (mul_ne_zero hc0 (inv_ne_zero ha0)) σ.2
      have hcard_ge : 2 * (r - 1) ≤ Nat.card (Good Q w) := by
        have hle := Finset.card_le_card hA_sub
        rw [Finset.card_union_of_disjoint hA_disj, hA1_card, hA2_card,
          ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at hle
        change (r - 1) + (r - 1) ≤ Nat.card (Good Q w) at hle
        omega
      exact (min_le_left _ _).trans hcard_ge

/-- Lower bound on `Nat.card (Good Q w)` for any `2`-group `Q` on `dim E = 2` (`r` odd). -/
lemma two_pgroup_dim2_good_bound (h2r : 2 ≠ r)
    (Q : Subgroup (E ≃ₗ[ZMod r] E)) (hQp : IsPGroup 2 Q)
    (hdim : Module.finrank (ZMod r) E = 2) (w : E) :
    ((∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ r - 1) →
      min ((r - 1 - (r - 1) / 3) * (r - 1)) (((r + 1) / 2) * (r - 1)) ≤ Nat.card (Good Q w)) ∧
    ((∀ p : ℕ, p.Prime → 3 ≤ p → ¬ p ∣ r - 1) →
      min (2 * (r - 1)) (((r - 1) / 2) * (r - 1)) ≤ Nat.card (Good Q w)) := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod r] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod r] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype Q := Fintype.ofFinite Q
  have hr_odd : r % 2 = 1 := by
    rcases (Fact.out : r.Prime).eq_two_or_odd with rfl | hodd
    · exact absurd rfl h2r
    · exact hodd
  have hr3 : 3 ≤ r := by have := (Fact.out : r.Prime).two_le; omega
  have hgood_of_ge : ∀ N : ℕ, (r - 1) ^ 2 ≤ N → N ≤ Nat.card (Good Q w) →
      ((∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ r - 1) →
        min ((r - 1 - (r - 1) / 3) * (r - 1)) (((r + 1) / 2) * (r - 1)) ≤ Nat.card (Good Q w)) ∧
      ((∀ p : ℕ, p.Prime → 3 ≤ p → ¬ p ∣ r - 1) →
        min (2 * (r - 1)) (((r - 1) / 2) * (r - 1)) ≤ Nat.card (Good Q w)) := by
    intro N hN hGN
    have h1 : (r - 1 - (r - 1) / 3) * (r - 1) ≤ (r - 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h2 : ((r - 1) / 2) * (r - 1) ≤ (r - 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    exact ⟨fun _ => (min_le_left _ _).trans (h1.trans (hN.trans hGN)),
      fun _ => (min_le_right _ _).trans (h2.trans (hN.trans hGN))⟩
  by_cases hw0 : w = 0
  · subst hw0
    refine hgood_of_ge (r ^ 2) (Nat.pow_le_pow_left (Nat.sub_le r 1) 2) ?_
    rw [good_of_zero, Nat.card_coe_set_eq, Set.ncard_univ, natCard_eq_pow_finrank_top (r := r) (E := E), hdim]
  by_cases hQbot : Q = ⊥
  · refine hgood_of_ge (r ^ 2) (Nat.pow_le_pow_left (Nat.sub_le r 1) 2) ?_
    rw [hQbot, good_of_eq_bot, Nat.card_coe_set_eq, Set.ncard_univ, natCard_eq_pow_finrank_top (r := r) (E := E), hdim]
  have hAb_case : (∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a) →
      ((∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ r - 1) →
        min ((r - 1 - (r - 1) / 3) * (r - 1)) (((r + 1) / 2) * (r - 1)) ≤ Nat.card (Good Q w)) ∧
      ((∀ p : ℕ, p.Prime → 3 ≤ p → ¬ p ∣ r - 1) →
        min (2 * (r - 1)) (((r - 1) / 2) * (r - 1)) ≤ Nat.card (Good Q w)) := by
    intro hAb
    have hbad : Nat.card (Bad Q w) ≤ 2 * r - 1 := by
      rcases abelian_dim2_bound h2r Q hQp hQbot hAb hdim w with ⟨_, h1⟩ | ⟨_, _, h2⟩
      · exact h1
      · omega
    have hadd : Nat.card (Bad Q w) + Nat.card (Good Q w) = r ^ 2 := by
      have h1 := Fintype.card_subtype_compl (fun x : E => x ∈ Good Q w)
      have h2 : Fintype.card (Bad Q w) = Fintype.card {x : E // ¬ x ∈ Good Q w} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Set.mem_compl_iff _ _)
      have h3 : Fintype.card E = r ^ 2 := by
        rw [← Nat.card_eq_fintype_card, natCard_eq_pow_finrank_top (r := r) (E := E), hdim]
      have hle : Fintype.card {x : E // x ∈ Good Q w} ≤ Fintype.card E := Fintype.card_subtype_le _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      change Fintype.card (Bad Q w) + Fintype.card {x : E // x ∈ Good Q w} = r ^ 2
      omega
    have hge : (r - 1) ^ 2 ≤ Nat.card (Good Q w) := by
      have hsq : (r - 1) ^ 2 + (2 * r - 1) = r ^ 2 := by
        zify [(by omega : 1 ≤ r), (by omega : 1 ≤ 2 * r)]; ring
      omega
    exact hgood_of_ge ((r - 1) ^ 2) le_rfl hge
  by_cases hQ_irred : ∀ M : Submodule (ZMod r) E, (∀ q ∈ Q, ∀ x ∈ M, q x ∈ M) → M = ⊥ ∨ M = ⊤
  · obtain ⟨A, hA_norm, hA_ab, hA_self⟩ := exists_selfCentralizing_abelian_normal hQp
    by_cases hA_irred : ∀ M : Submodule (ZMod r) E, (∀ a ∈ A, ∀ x ∈ M, a.1 x ∈ M) → M = ⊥ ∨ M = ⊤
    · obtain ⟨d, hdvd, hQAp, hcard⟩ :=
        irred_abelian_normal_index_dvd Q hQp A hA_norm hA_ab hA_self hA_irred (by omega)
      obtain ⟨k, hk⟩ := hQAp.exists_card_eq
      have hd_pos : 0 < d := by rw [← hcard, hk]; exact pow_pos (by norm_num) k
      have hd_le2 : d ≤ 2 := Nat.le_of_dvd (by omega) (hdim ▸ hdvd)
      by_cases hk0 : k = 0
      · rw [hk0, pow_zero] at hk
        have hsub : Subsingleton (Q ⧸ A) := Finite.card_le_one_iff_subsingleton.mp (by rw [hk])
        have hQA : ∀ q : Q, q ∈ A := fun q => (QuotientGroup.eq_one_iff q).mp (Subsingleton.elim _ 1)
        exact hAb_case fun a ha b hb => congrArg Subtype.val (hA_ab ⟨a, ha⟩ (hQA _) ⟨b, hb⟩ (hQA _))
      · have hd2 : d = 2 := by
          have h2le : 2 ≤ d := by
            rw [← hcard, hk]; exact Nat.le_of_dvd (pow_pos (by norm_num) k) (dvd_pow_self 2 hk0)
          omega
        have hres := two_pgroup_dim2_semilinear h2r Q hdim A hA_norm hA_ab hA_self hA_irred (hd2 ▸ hcard) w hw0
        have hle1 : ((r - 1) / 2) * (r - 1) ≤ ((r + 1) / 2) * (r - 1) := Nat.mul_le_mul_right _ (by omega)
        exact ⟨fun _ => (min_le_right _ _).trans hres,
          fun _ => (min_le_right _ _).trans (hle1.trans hres)⟩
    · push Not at hA_irred
      obtain ⟨U₀, hU₀inv, hU₀ne, hU₀top⟩ := hA_irred
      obtain ⟨hm1, hm2⟩ := two_pgroup_dim2_monomial h2r Q hQp hdim hQ_irred A hA_norm hA_self U₀ hU₀inv hU₀ne hU₀top w hw0
      exact ⟨fun h => (min_le_left _ _).trans (hm1 h), hm2⟩
  · -- Q is reducible -> E = U ⊕ W (dim 1 + 1) -> Q is abelian!
    push Not at hQ_irred
    obtain ⟨U, hUinv, hUne, hUtop⟩ := hQ_irred
    have hU1 : Module.finrank (ZMod r) U = 1 := by
      have hle : Module.finrank (ZMod r) U ≤ 2 := hdim ▸ Submodule.finrank_le U
      have hpos : 0 < Module.finrank (ZMod r) U := by
        by_contra h0; exact hUne (Submodule.finrank_eq_zero.mp (by omega))
      have hne2 : Module.finrank (ZMod r) U ≠ 2 := fun h => hUtop (Submodule.eq_top_of_finrank_eq (by omega))
      omega
    obtain ⟨W, hUW, hWinv⟩ := exists_invariant_compl Q (card_ne_zero_zmod h2r Q hQp) U hUinv
    have hW1 : Module.finrank (ZMod r) W = 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq U W
      rw [hUW.codisjoint.eq_top, hUW.disjoint.eq_bot, finrank_top, finrank_bot, hdim, hU1] at h; omega
    have hAb : ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a := by
      have hdim1_ab : ∀ (M : Submodule (ZMod r) E), Module.finrank (ZMod r) M = 1 →
          (∀ q ∈ Q, ∀ x ∈ M, q x ∈ M) → ∀ a ∈ Q, ∀ b ∈ Q, ∀ x ∈ M, a (b x) = b (a x) := by
        intro M hM1 hMinv a ha b hb x hx
        have : Nontrivial M := Module.nontrivial_of_finrank_pos (R := ZMod r) (by omega)
        obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : M)
        have hsp : Submodule.span (ZMod r) ({⟨v, hv⟩} : Set M) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [hM1, finrank_span_singleton hv0])
        obtain ⟨ca, hca⟩ := Submodule.mem_span_singleton.mp (show (⟨a v, hMinv a ha v hv⟩ : M) ∈ _ by rw [hsp]; trivial)
        obtain ⟨cb, hcb⟩ := Submodule.mem_span_singleton.mp (show (⟨b v, hMinv b hb v hv⟩ : M) ∈ _ by rw [hsp]; trivial)
        obtain ⟨cx, hcx⟩ := Submodule.mem_span_singleton.mp (show (⟨x, hx⟩ : M) ∈ _ by rw [hsp]; trivial)
        have ha_v : a v = ca • v := (congrArg Subtype.val hca).symm
        have hb_v : b v = cb • v := (congrArg Subtype.val hcb).symm
        have hx_v : x = cx • v := (congrArg Subtype.val hcx).symm
        rw [hx_v, map_smul, map_smul, hb_v, map_smul, ha_v, map_smul, ha_v, map_smul, map_smul, hb_v,
          smul_smul, smul_smul, smul_smul, smul_smul]; ring_nf
      intro a ha b hb; ext x
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (show x ∈ U ⊔ W by rw [hUW.codisjoint.eq_top]; trivial)
      simp only [LinearEquiv.mul_apply, map_add, hdim1_ab U hU1 hUinv a ha b hb u hu,
        hdim1_ab W hW1 hWinv a ha b hb v hv]
    exact hAb_case hAb

/-- Lower bound on `Nat.card (Good Q w)` for any `2`-group `Q` on `dim E = 3` (`r` odd). -/
lemma two_pgroup_dim3_good_bound (h2r : 2 ≠ r)
    (Q : Subgroup (E ≃ₗ[ZMod r] E)) (hQp : IsPGroup 2 Q)
    (hdim : Module.finrank (ZMod r) E = 3) (w : E) :
    ((∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ r - 1) →
      (r - 1) * min ((r - 1 - (r - 1) / 3) * (r - 1)) (((r + 1) / 2) * (r - 1)) ≤ Nat.card (Good Q w)) ∧
    ((∀ p : ℕ, p.Prime → 3 ≤ p → ¬ p ∣ r - 1) →
      (r - 1) * min (2 * (r - 1)) (((r - 1) / 2) * (r - 1)) ≤ Nat.card (Good Q w)) := by
  classical
  let : Fintype E := Fintype.ofFinite E
  obtain ⟨L, W, hLW, hL1, hW2, hLinv, hWinv⟩ := two_pgroup_reducible_dim3 h2r Q hQp hdim
  obtain ⟨w₁, hw₁, w₂, hw₂, hweq⟩ := Submodule.mem_sup.mp
    (show w ∈ L ⊔ W by rw [hLW.codisjoint.eq_top]; trivial)
  have : Finite (W ≃ₗ[ZMod r] W) :=
    Finite.of_injective (fun f : W ≃ₗ[ZMod r] W => (f : W → W))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let φ := restrictHom Q W hWinv
  let H := φ.range
  have hHp : IsPGroup 2 H := hQp.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hprod : (r - 1) * Nat.card (Good H ⟨w₂, hw₂⟩) ≤ Nat.card (Good Q w) := by
    let f : {u : L // u ≠ 0} × Good H ⟨w₂, hw₂⟩ → Good Q w := fun ⟨u, v⟩ =>
      ⟨u.1.1 + v.1.1, good_of_compl_dim1 Q L W hLW hL1 hLinv hWinv w w₁ w₂ hw₁ hw₂ hweq.symm
        u.1.2 (fun h => u.2 (Subtype.ext h)) v.1.2 v.2⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨⟨u₁, hu₁⟩, _⟩, ⟨⟨v₁, hv₁⟩, _⟩⟩ ⟨⟨⟨u₂, hu₂⟩, _⟩, ⟨⟨v₂, hv₂⟩, _⟩⟩ heq
      have hadd : u₁ + v₁ = u₂ + v₂ := congrArg Subtype.val heq
      have hsub : u₁ - u₂ = v₂ - v₁ := by rw [sub_eq_sub_iff_add_eq_add, add_comm v₂]; exact hadd
      have h0 : u₁ - u₂ = 0 := by
        have : u₁ - u₂ ∈ L ⊓ W := ⟨L.sub_mem hu₁ hu₂, hsub.symm ▸ W.sub_mem hv₂ hv₁⟩
        rwa [hLW.disjoint.eq_bot, Submodule.mem_bot] at this
      have hu : u₁ = u₂ := sub_eq_zero.mp h0
      have hv : v₁ = v₂ := (sub_eq_zero.mp (hsub.symm.trans h0)).symm
      subst hu; subst hv; rfl
    have hle := Nat.card_le_card_of_injective f hf_inj
    have hL0 : Fintype.card {u : L // u ≠ 0} = r - 1 := by
      rw [card_ne_zero_eq]
      have := natCard_eq_pow_finrank_zmod L
      rw [Nat.card_eq_fintype_card, hL1, pow_one] at this; omega
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, hL0, ← Nat.card_eq_fintype_card] at hle
    exact hle
  obtain ⟨h1, h2⟩ := two_pgroup_dim2_good_bound h2r H hHp hW2 ⟨w₂, hw₂⟩
  exact ⟨fun h => (Nat.mul_le_mul_left (r - 1) (h1 h)).trans hprod,
    fun h => (Nat.mul_le_mul_left (r - 1) (h2 h)).trans hprod⟩

/-- Semilinear case for a `3`-group `Q` on `dim E = 3` (`r % 3 = 1`):
`A ⊴ Q` self-centralizing abelian normal of index `3` with `E` `A`-irreducible. -/
lemma three_pgroup_dim3_semilinear (hr3 : r % 3 = 1)
    (Q : Subgroup (E ≃ₗ[ZMod r] E)) (hQp : IsPGroup 3 Q) (hdim : Module.finrank (ZMod r) E = 3)
    (A : Subgroup Q) (hA_norm : A.Normal)
    (hA_ab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hA_self : ∀ q : Q, (∀ a ∈ A, q * a = a * q) → q ∈ A)
    (hA_irred : ∀ M : Submodule (ZMod r) E, (∀ a ∈ A, ∀ x ∈ M, a.1 x ∈ M) → M = ⊥ ∨ M = ⊤)
    (hcard_QA : Nat.card (Q ⧸ A) = 3) (w : E) :
    Nat.card (Bad Q w) ≤ 3 * r ^ 2 - 3 * r + 1 := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod r] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod r] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype Q := Fintype.ofFinite Q
  have hr4 : 4 ≤ r := by have := (Fact.out : r.Prime).two_le; omega
  have hE_nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ZMod r) (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  -- Pick σ ∈ Q \ A; every q ∈ Q \ A lies in A * σ or A * σ⁻¹ (since |Q / A| = 3).
  have hcard_QA_fin : Fintype.card (Q ⧸ A) = 3 := by rw [← Nat.card_eq_fintype_card, hcard_QA]
  have hnt_QA : Nontrivial (Q ⧸ A) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c₀, hc₀1⟩ := exists_ne (1 : Q ⧸ A)
  obtain ⟨σ, hσ_eq⟩ := QuotientGroup.mk_surjective c₀
  have hσ_notA : σ ∉ A := fun h => hc₀1 (hσ_eq ▸ (QuotientGroup.eq_one_iff σ).mpr h)
  have hσ3A : σ ^ 3 ∈ A := by
    have h1 : (σ : Q ⧸ A) ^ 3 = 1 := by
      have := pow_card_eq_one (x := (σ : Q ⧸ A)); rwa [hcard_QA_fin] at this
    exact (QuotientGroup.eq_one_iff (σ ^ 3)).mp (by simpa using h1)
  have hσ_ne_inv : (σ : Q ⧸ A) ≠ (σ⁻¹ : Q ⧸ A) := by
    intro h
    have hsq : (σ : Q ⧸ A) ^ 2 = 1 := by
      have h1 : (σ : Q ⧸ A) * (σ : Q ⧸ A) = (σ : Q ⧸ A) * (σ : Q ⧸ A)⁻¹ := by
        rw [← QuotientGroup.mk_inv]; exact congrArg ((σ : Q ⧸ A) * ·) h
      simpa [sq] using h1
    have h3 : (σ : Q ⧸ A) ^ 3 = 1 := by
      have := pow_card_eq_one (x := (σ : Q ⧸ A)); rwa [hcard_QA_fin] at this
    have h1 : (σ : Q ⧸ A) = 1 := by
      calc (σ : Q ⧸ A) = (σ : Q ⧸ A) ^ 2 * (σ : Q ⧸ A) := by rw [hsq, one_mul]
        _ = (σ : Q ⧸ A) ^ 3 := (pow_succ (σ : Q ⧸ A) 2).symm
        _ = 1 := h3
    exact hσ_notA ((QuotientGroup.eq_one_iff σ).mp h1)
  have hcos3 : ∀ q : Q, q ∈ A ∨ q * σ⁻¹ ∈ A ∨ q⁻¹ * σ⁻¹ ∈ A := by
    intro q
    have hall : ∀ c : Q ⧸ A, c = 1 ∨ c = (σ : Q ⧸ A) ∨ c = (σ⁻¹ : Q ⧸ A) := by
      intro c; by_contra hnone; push Not at hnone
      have hne1 : (1 : Q ⧸ A) ≠ (σ : Q ⧸ A) := fun h => hσ_notA ((QuotientGroup.eq_one_iff σ).mp h.symm)
      have hne2 : (1 : Q ⧸ A) ≠ (σ⁻¹ : Q ⧸ A) := fun h =>
        hσ_notA (by simpa using A.inv_mem ((QuotientGroup.eq_one_iff σ⁻¹).mp h.symm))
      have h4 : ({(1 : Q ⧸ A), (σ : Q ⧸ A), (σ⁻¹ : Q ⧸ A), c} : Finset (Q ⧸ A)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hnone.2.2.symm]
        · simp [hσ_ne_inv, hnone.2.1.symm]
        · simp [hne1, hne2, hnone.1.symm]
      have hle := Finset.card_le_univ ({(1 : Q ⧸ A), (σ : Q ⧸ A), (σ⁻¹ : Q ⧸ A), c} : Finset (Q ⧸ A))
      rw [h4, hcard_QA_fin] at hle; omega
    rcases hall (q : Q ⧸ A) with h1 | h2 | h3
    · left; exact (QuotientGroup.eq_one_iff q).mp h1
    · right; left
      have h1 : (q * σ⁻¹ : Q) ∈ A := (QuotientGroup.eq_one_iff _).mp (by
        change (q : Q ⧸ A) * (σ : Q ⧸ A)⁻¹ = 1; rw [h2, mul_inv_cancel])
      exact h1
    · right; right
      have h1 : (q⁻¹ * σ⁻¹ : Q) ∈ A := (QuotientGroup.eq_one_iff _).mp (by
        change (q : Q ⧸ A)⁻¹ * (σ : Q ⧸ A)⁻¹ = 1
        rw [h3, inv_inv, mul_inv_cancel])
      exact h1
  -- Build field K = (ZMod r)[A], ev : K ≃ₗ E at v₀, and conjugation φ : Q →* Gal(K / ZMod r)
  let Gen : Set (Module.End (ZMod r) E) := (fun a : A => a.1.1.toLinearMap) '' Set.univ
  let K := Algebra.adjoin (ZMod r) Gen
  have hcomm_A : ∀ f ∈ K, ∀ a ∈ A, f * a.1.toLinearMap = a.1.toLinearMap * f := by
    intro f hf a ha
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨⟨b, hb⟩, _, rfl⟩; ext x
      simpa [Module.End.mul_apply] using congrArg (fun g : Q => g.1 x) (hA_ab b hb a ha)
    · intro c; ext x; simp [Algebra.algebraMap_eq_smul_one]
    · intro x y _ _ hx hy; rw [add_mul, mul_add, hx, hy]
    · intro x y _ _ hx hy; rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  have hK_comm : ∀ f ∈ K, ∀ g ∈ K, f * g = g * f := by
    intro f hf g hg
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨⟨a, ha⟩, _, rfl⟩; exact hcomm_A f hf a ha
    · intro c; ext x; simp [Algebra.algebraMap_eq_smul_one]
    · intro x y _ _ hx hy; rw [mul_add, add_mul, hx, hy]
    · intro x y _ _ hx hy; rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
  have hK_inj : ∀ f : K, f ≠ 0 → Function.Injective f.1 := by
    intro f hf; rw [← LinearMap.ker_eq_bot]
    have hker_inv : ∀ a ∈ A, ∀ x ∈ LinearMap.ker f.1, a.1 x ∈ LinearMap.ker f.1 := by
      intro a ha x hx; rw [LinearMap.mem_ker] at hx ⊢
      have h := congrArg (fun g : Module.End (ZMod r) E => g x) (hcomm_A f.1 f.2 a ha)
      simp only [Module.End.mul_apply, LinearEquiv.coe_toLinearMap] at h
      rw [h, hx, map_zero]
    rcases hA_irred (LinearMap.ker f.1) hker_inv with hbot | htop
    · exact hbot
    · exfalso; apply hf; apply Subtype.ext; ext x
      exact (htop.symm ▸ trivial : x ∈ LinearMap.ker f.1)
  have : Finite K := Finite.of_injective (fun f : K => (f.1 : E → E))
    (fun f g h => Subtype.ext (LinearMap.ext (congrFun h)))
  let : Fintype K := Fintype.ofFinite K
  have hK_nt : Nontrivial K := ⟨⟨1, 0, fun h => hv₀ (congrArg (fun f : K => f.1 v₀) h)⟩⟩
  let ev : K →ₗ[ZMod r] E := ⟨⟨fun f => f.1 v₀, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hev_bij : Function.Bijective ev := by
    refine ⟨fun f g h => by
      by_contra hne
      have hsub : (f - g).1 v₀ = 0 := by change f.1 v₀ - g.1 v₀ = 0; exact sub_eq_zero.mpr h
      exact hv₀ (hK_inj (f - g) (sub_ne_zero.mpr hne) (hsub.trans (map_zero _).symm)), ?_⟩
    have hrange_inv : ∀ a ∈ A, ∀ x ∈ LinearMap.range ev, a.1 x ∈ LinearMap.range ev := by
      rintro a ha _ ⟨f, rfl⟩
      exact ⟨⟨a.1.toLinearMap, Algebra.subset_adjoin ⟨⟨a, ha⟩, Set.mem_univ _, rfl⟩⟩ * f, rfl⟩
    have hrange_ne : LinearMap.range ev ≠ ⊥ := fun hbot =>
      hv₀ (by have : v₀ ∈ LinearMap.range ev := ⟨1, rfl⟩; rwa [hbot, Submodule.mem_bot] at this)
    have htop : LinearMap.range ev = ⊤ :=
      (hA_irred (LinearMap.range ev) hrange_inv).resolve_left hrange_ne
    intro x; exact (htop.symm ▸ trivial : x ∈ LinearMap.range ev)
  have hconj_mem : ∀ q : Q, ∀ f ∈ K, q.1.toLinearMap * f * q.1⁻¹.toLinearMap ∈ K := by
    intro q f hf
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨⟨a, ha⟩, _, rfl⟩
      have heq : q.1.toLinearMap * a.1.toLinearMap * q.1⁻¹.toLinearMap =
          (q * a * q⁻¹).1.toLinearMap := by ext x; rfl
      rw [heq]; exact Algebra.subset_adjoin ⟨⟨q * a * q⁻¹, hA_norm.conj_mem a ha q⟩, Set.mem_univ _, rfl⟩
    · intro c
      have heq : q.1.toLinearMap * algebraMap (ZMod r) (Module.End (ZMod r) E) c *
          q.1⁻¹.toLinearMap = algebraMap (ZMod r) (Module.End (ZMod r) E) c := by
        ext x; change q.1 (c • q.1⁻¹ x) = c • x
        rw [map_smul, show q.1 (q.1⁻¹ x) = x from LinearEquiv.apply_symm_apply q.1 x]
      rw [heq]; exact K.algebraMap_mem c
    · intro x y _ _ hx hy
      rw [show q.1.toLinearMap * (x + y) * q.1⁻¹.toLinearMap =
        q.1.toLinearMap * x * q.1⁻¹.toLinearMap + q.1.toLinearMap * y * q.1⁻¹.toLinearMap
        by rw [mul_add, add_mul]]
      exact K.add_mem hx hy
    · intro x y _ _ hx hy
      have hinv : q.1⁻¹.toLinearMap * q.1.toLinearMap = 1 := by
        ext v; exact LinearEquiv.symm_apply_apply q.1 v
      have heq : q.1.toLinearMap * (x * y) * q.1⁻¹.toLinearMap =
          (q.1.toLinearMap * x * q.1⁻¹.toLinearMap) * (q.1.toLinearMap * y * q.1⁻¹.toLinearMap) := by
        calc q.1.toLinearMap * (x * y) * q.1⁻¹.toLinearMap
            = q.1.toLinearMap * x * (1 * y) * q.1⁻¹.toLinearMap := by simp [mul_assoc]
          _ = q.1.toLinearMap * x * ((q.1⁻¹.toLinearMap * q.1.toLinearMap) * y) * q.1⁻¹.toLinearMap := by
              rw [hinv]
          _ = _ := by simp [mul_assoc]
      rw [heq]; exact K.mul_mem hx hy
  let φ : Q →* (K ≃ₐ[ZMod r] K) :=
    { toFun := fun q =>
        { toFun := fun f => ⟨q.1.toLinearMap * f.1 * q.1⁻¹.toLinearMap, hconj_mem q f.1 f.2⟩
          invFun := fun f => ⟨q.1⁻¹.toLinearMap * f.1 * q.1.toLinearMap, by
            simpa using hconj_mem q⁻¹ f.1 f.2⟩
          left_inv := fun f => Subtype.ext <| LinearMap.ext fun x => by
            change q.1⁻¹ (q.1 (f.1 (q.1⁻¹ (q.1 x)))) = f.1 x
            rw [show q.1⁻¹ (q.1 x) = x from LinearEquiv.symm_apply_apply q.1 x,
              show q.1⁻¹ (q.1 (f.1 x)) = f.1 x from LinearEquiv.symm_apply_apply q.1 _]
          right_inv := fun f => Subtype.ext <| LinearMap.ext fun x => by
            change q.1 (q.1⁻¹ (f.1 (q.1 (q.1⁻¹ x)))) = f.1 x
            rw [show q.1 (q.1⁻¹ x) = x from LinearEquiv.apply_symm_apply q.1 x,
              show q.1 (q.1⁻¹ (f.1 x)) = f.1 x from LinearEquiv.apply_symm_apply q.1 _]
          map_mul' := fun f g => Subtype.ext <| LinearMap.ext fun x => by
            change q.1 (f.1 (g.1 (q.1⁻¹ x))) = q.1 (f.1 (q.1⁻¹ (q.1 (g.1 (q.1⁻¹ x)))))
            rw [show q.1⁻¹ (q.1 (g.1 (q.1⁻¹ x))) = g.1 (q.1⁻¹ x) from LinearEquiv.symm_apply_apply q.1 _]
          map_add' := fun f g => Subtype.ext <| LinearMap.ext fun x => by
            change q.1 (f.1 (q.1⁻¹ x) + g.1 (q.1⁻¹ x)) = q.1 (f.1 (q.1⁻¹ x)) + q.1 (g.1 (q.1⁻¹ x))
            exact map_add q.1 _ _
          commutes' := fun c => Subtype.ext <| LinearMap.ext fun x => by
            change q.1 (c • q.1⁻¹ x) = c • x
            rw [map_smul, show q.1 (q.1⁻¹ x) = x from LinearEquiv.apply_symm_apply q.1 x] }
      map_one' := by apply AlgEquiv.ext; intro f; apply Subtype.ext; ext x; rfl
      map_mul' := fun _ _ => by apply AlgEquiv.ext; intro f; apply Subtype.ext; ext x; rfl }
  have hker : φ.ker = A := by
    ext q; rw [MonoidHom.mem_ker]
    constructor
    · intro hq; apply hA_self q; intro a ha
      have haK : a.1.toLinearMap ∈ K := Algebra.subset_adjoin ⟨⟨a, ha⟩, Set.mem_univ _, rfl⟩
      have h1 := congrArg (fun σ : K ≃ₐ[ZMod r] K => (σ ⟨a.1.toLinearMap, haK⟩).1) hq
      apply Subtype.ext; ext x
      have h2 := congrArg (fun f : Module.End (ZMod r) E => f (q.1 x)) h1
      change q.1 (a.1 (q.1⁻¹ (q.1 x))) = a.1 (q.1 x) at h2
      rwa [show q.1⁻¹ (q.1 x) = x from LinearEquiv.symm_apply_apply q.1 x] at h2
    · intro hq; apply AlgEquiv.ext; intro f; apply Subtype.ext; ext x
      have h := congrArg (fun g : Module.End (ZMod r) E => g (q.1⁻¹ x)) (hcomm_A f.1 f.2 q hq)
      change f.1 (q.1 (q.1⁻¹ x)) = q.1 (f.1 (q.1⁻¹ x)) at h
      rw [show q.1 (q.1⁻¹ x) = x from LinearEquiv.apply_symm_apply q.1 x] at h
      exact h.symm
  let instCommRingK : CommRing K :=
    { (inferInstance : Ring K) with mul_comm := fun f g => Subtype.ext (hK_comm f.1 f.2 g.1 g.2) }
  have hK_inv : ∀ f : K, f ≠ 0 → ∃ g : K, f * g = 1 := fun f hf => by
    have hinj : Function.Injective (fun g : K => f * g) := fun g₁ g₂ h => by
      dsimp only at h
      have hsub : f * (g₁ - g₂) = 0 := by rw [mul_sub, h, sub_self]
      exact sub_eq_zero.mp (Subtype.ext <| LinearMap.ext fun x => hK_inj f hf <| by
        simpa [Module.End.mul_apply] using congrArg (fun k : K => k.1 x) hsub)
    exact (Finite.injective_iff_surjective.mp hinj) 1
  let instFieldK : Field K :=
    { instCommRingK with
      inv := fun f => if h : f = 0 then 0 else Classical.choose (hK_inv f h)
      exists_pair_ne := exists_pair_ne K
      inv_zero := dif_pos rfl
      mul_inv_cancel := fun f hf => by
        change f * (if h : f = 0 then 0 else Classical.choose (hK_inv f h)) = 1
        rw [dif_neg hf]; exact Classical.choose_spec (hK_inv f hf)
      nnqsmul := _
      qsmul := _ }
  -- Fixed field of φ σ is range (algebraMap (ZMod r) K), and f * (φ σ f) * (φ σ (φ σ f)) = f ^ (r^2 + r + 1)!
  let τ : K ≃ₐ[ZMod r] K := φ σ
  have hτ3 : ∀ f : K, τ (τ (τ f)) = f := fun f => by
    have h1 : φ (σ ^ 3) = 1 := (MonoidHom.mem_ker.mp (hker.symm ▸ hσ3A))
    have h2 := congrArg (fun g : K ≃ₐ[ZMod r] K => g f) h1
    simpa [τ, map_pow, pow_succ, AlgEquiv.mul_apply] using h2
  have hfix_field : ∀ f : K, τ f = f ↔ ∃ c : ZMod r, f = algebraMap (ZMod r) K c := by
    intro f; constructor
    · intro hfix
      let G := φ.range
      have : Finite G := Finite.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
      let : Fintype G := Fintype.ofFinite G
      let : MulSemiringAction G K :=
        { smul := fun g x => g.1 x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl,
          smul_zero := fun g => map_zero g.1, smul_add := fun g => map_add g.1,
          smul_one := fun g => map_one g.1, smul_mul := fun g => map_mul g.1 }
      have : FaithfulSMul G K := ⟨fun h => Subtype.ext (AlgEquiv.ext h)⟩
      let F := FixedPoints.subfield G K
      let : Algebra (ZMod r) F :=
        { algebraMap :=
            { toFun := fun c => ⟨algebraMap (ZMod r) K c, fun g => g.1.commutes c⟩
              map_one' := Subtype.ext (map_one _), map_mul' := fun a b => Subtype.ext (map_mul _ a b),
              map_zero' := Subtype.ext (map_zero _), map_add' := fun a b => Subtype.ext (map_add _ a b) }
          smul := fun c x => ⟨c • x.1, fun g => by
            have hgx : g.1 x.1 = x.1 := x.2 g
            change g.1 (c • x.1) = c • x.1; rw [map_smul, hgx]⟩
          commutes' := fun _ _ => mul_comm _ _, smul_def' := fun c x => Subtype.ext (Algebra.smul_def c x.1) }
      have : IsScalarTower (ZMod r) F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have hG3 : Fintype.card G = 3 := by
        have hiso := (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivRange φ)
        rw [← Nat.card_eq_fintype_card, ← Nat.card_congr hiso.toEquiv, hcard_QA]
      have hfinK : Module.finrank (ZMod r) K = 3 :=
        (LinearEquiv.ofBijective ev hev_bij).finrank_eq.trans hdim
      have hF1 : Module.finrank (ZMod r) F = 1 := by
        have ht := Module.finrank_mul_finrank (ZMod r) F K
        rw [FixedPoints.finrank_eq_card G K, hG3, hfinK] at ht; omega
      have hfF : f ∈ F := by
        rintro ⟨_, ⟨q', rfl⟩⟩
        rcases hcos3 q' with hA | hS | hSi
        · have h1 : φ q' = 1 := by rwa [← MonoidHom.mem_ker, hker]
          change (φ q') f = f; rw [h1]; rfl
        · have h1 : φ (q' * σ⁻¹) = 1 := by rwa [← MonoidHom.mem_ker, hker]
          have heq : φ q' = τ := by rw [map_mul, map_inv] at h1; exact mul_inv_eq_one.mp h1
          change (φ q') f = f; rw [heq, hfix]
        · have h1 : φ (q'⁻¹ * σ⁻¹) = 1 := by rwa [← MonoidHom.mem_ker, hker]
          have heq : (φ q')⁻¹ = τ := by rw [map_mul, map_inv, map_inv] at h1; exact mul_inv_eq_one.mp h1
          have hq' : φ q' = τ⁻¹ := inv_eq_iff_eq_inv.mp heq
          change (φ q') f = f; rw [hq']
          exact (congrArg (fun x => (τ⁻¹) x) hfix).symm.trans (show (τ⁻¹ * τ) f = f by rw [inv_mul_cancel]; rfl)
      have hspan : Submodule.span (ZMod r) ({(1 : F)} : Set F) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hF1, finrank_span_singleton]; exact one_ne_zero)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show (⟨f, hfF⟩ : F) ∈ _ by rw [hspan]; trivial)
      refine ⟨c, ?_⟩
      have hval := congrArg (fun x : F => x.1) hc
      change c • (1 : K) = f at hval
      rw [Algebra.smul_def, mul_one] at hval; exact hval.symm
    · rintro ⟨c, rfl⟩; exact τ.commutes c
  have hnorm_eq : ∀ f : K, f * τ f * τ (τ f) = f ^ (r ^ 2 + r + 1) := by
    intro f
    obtain ⟨c₂, hc₂⟩ := (hfix_field (f + τ f + τ (τ f))).mp (by
      rw [map_add, map_add, hτ3 f]; ring)
    obtain ⟨c₁, hc₁⟩ := (hfix_field (f * τ f + τ f * τ (τ f) + τ (τ f) * f)).mp (by
      rw [map_add, map_add, map_mul, map_mul, map_mul, hτ3 f]; ring)
    obtain ⟨c₀, hc₀⟩ := (hfix_field (f * τ f * τ (τ f))).mp (by
      rw [map_mul, map_mul, hτ3 f]; ring)
    have hroot : f ^ 3 - algebraMap (ZMod r) K c₂ * f ^ 2 + algebraMap (ZMod r) K c₁ * f - algebraMap (ZMod r) K c₀ = 0 := by
      rw [← hc₂, ← hc₁, ← hc₀]; ring
    have hcharK : CharP ↥K r := charP_of_injective_algebraMap (algebraMap (ZMod r) K).injective r
    have hroot_r : (f ^ r) ^ 3 - algebraMap (ZMod r) K c₂ * (f ^ r) ^ 2 +
        algebraMap (ZMod r) K c₁ * (f ^ r) - algebraMap (ZMod r) K c₀ = 0 := by
      have hpow := congrArg (fun x : K => x ^ r) hroot
      rw [zero_pow (Fact.out : r.Prime).ne_zero] at hpow
      have hadd : ∀ x y : K, (x + y) ^ r = x ^ r + y ^ r := fun x y => add_pow_char x y r
      have hsub : ∀ x y : K, (x - y) ^ r = x ^ r - y ^ r := fun x y => sub_pow_char x y
      rw [hsub, hadd, hsub, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 3 r, mul_comm 2 r,
        pow_mul, pow_mul, ← map_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card, ZMod.pow_card] at hpow
      exact hpow
    have hfac : (f ^ r - f) * ((f ^ r - τ f) * (f ^ r - τ (τ f))) = 0 := by
      have heq : (f ^ r - f) * ((f ^ r - τ f) * (f ^ r - τ (τ f))) =
          (f ^ r) ^ 3 - (f + τ f + τ (τ f)) * (f ^ r) ^ 2 +
          (f * τ f + τ f * τ (τ f) + τ (τ f) * f) * (f ^ r) - (f * τ f * τ (τ f)) := by ring
      rw [heq, hc₂, hc₁, hc₀]; exact hroot_r
    have hexp_split : ∀ x : K, x ^ (r ^ 2 + r + 1) = x * x ^ r * (x ^ r) ^ r := fun x => by
      rw [← pow_mul, show r * r = r ^ 2 from (sq r).symm, pow_add, pow_add, pow_one]; ring
    rw [hexp_split]
    rcases mul_eq_zero.mp hfac with h1 | h23
    · have hfr : f ^ r = f := sub_eq_zero.mp h1
      by_cases hf0 : f = 0
      · simp [hf0, map_zero]
      · have hfr1 : (Units.mk0 f hf0) ^ (r - 1) = 1 := by
          apply Units.ext
          have h1 : f ^ (r - 1) * f = f := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r), hfr]
          exact mul_right_cancel₀ hf0 (h1.trans (one_mul f).symm)
        let scK : Finset K := (Finset.univ.filter (fun c : ZMod r => c ≠ 0)).image (algebraMap (ZMod r) K)
        let rootsK : Finset K := (Finset.univ : Finset {u : Kˣ // u ^ (r - 1) = 1}).image (fun u => (u.1 : K))
        have hsc_card : scK.card = r - 1 := by
          rw [Finset.card_image_of_injective _ (algebraMap (ZMod r) K).injective,
            ← Fintype.card_subtype, card_ne_zero_eq, ZMod.card]
        have hsc_sub : scK ⊆ rootsK := by
          intro x hx; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
          have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
          have hmc0 : algebraMap (ZMod r) K c ≠ 0 := fun h0 =>
            hc0 ((algebraMap (ZMod r) K).injective (h0.trans (map_zero _).symm))
          refine Finset.mem_image.mpr ⟨⟨Units.mk0 _ hmc0, ?_⟩, Finset.mem_univ _, rfl⟩
          apply Units.ext; change (algebraMap (ZMod r) K c) ^ (r - 1) = 1
          rw [← map_pow, ZMod.pow_card_sub_one_eq_one hc0, map_one]
        have hroots_le : rootsK.card ≤ r - 1 :=
          (Finset.card_image_le).trans (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact card_pow_eq_one_le (r - 1) (by omega))
        have hf_in : f ∈ scK := by
          rw [Finset.eq_of_subset_of_card_le hsc_sub (by omega)]
          exact Finset.mem_image.mpr ⟨⟨Units.mk0 f hf0, hfr1⟩, Finset.mem_univ _, rfl⟩
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hf_in
        rw [τ.commutes c, τ.commutes c, hfr, hfr]
    · rcases mul_eq_zero.mp h23 with h2 | h3
      · have hfr : f ^ r = τ f := sub_eq_zero.mp h2
        have hfr2 : (f ^ r) ^ r = τ (τ f) := by rw [hfr, ← map_pow, hfr]
        rw [hfr2, hfr]
      · have hfr : f ^ r = τ (τ f) := sub_eq_zero.mp h3
        have hfr2 : (f ^ r) ^ r = τ f := by rw [hfr, ← map_pow, ← map_pow, hfr, hτ3 (τ f)]
        rw [hfr2, hfr]; ring
  -- A acts freely on E \ {0}
  have hA_free : ∀ a ∈ A, ∀ x : E, x ≠ 0 → a.1 x = x → a = 1 := by
    intro a ha x hx hfix
    let Asub : Subgroup (E ≃ₗ[ZMod r] E) := A.map Q.subtype
    have hAsub_ab : ∀ u ∈ Asub, ∀ v ∈ Asub, u * v = v * u := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; exact congrArg Subtype.val (hA_ab u hu v hv)
    have hall := abelian_irred_fixed_eq_bot_or_top Asub hAsub_ab ⊤ (fun _ _ _ _ => trivial)
      (fun U _ hU => hA_irred U fun b hb y hy => hU b.1 ⟨b, hb, rfl⟩ y hy)
      ⟨a, ha, rfl⟩ trivial hx hfix
    apply Subtype.ext; ext y; exact hall y trivial
  -- Any q ∈ Q with q * σ⁻¹ ∈ A and fixing x₀ ≠ 0 has |Fix(q) \ {0}| = r - 1 and q ^ 3 = 1
  let I : Finset Q := Finset.univ.filter (fun q : Q => q * σ⁻¹ ∈ A ∧ ∃ x : E, x ≠ 0 ∧ q.1 x = x)
  have hI_card_le : I.card ≤ 3 := by
    by_cases hIne : I.Nonempty
    · obtain ⟨q₀, hq₀I⟩ := hIne
      obtain ⟨hq₀_cos, x₀, hx₀, hq₀x₀⟩ := (Finset.mem_filter.mp hq₀I).2
      have hq₀3 : q₀ ^ 3 = 1 := by
        have hq₀3A : q₀ ^ 3 ∈ A := by
          have h1 : (q₀ : Q ⧸ A) ^ 3 = 1 := by
            have := pow_card_eq_one (x := (q₀ : Q ⧸ A)); rwa [hcard_QA_fin] at this
          exact (QuotientGroup.eq_one_iff (q₀ ^ 3)).mp (by simpa using h1)
        exact hA_free (q₀ ^ 3) hq₀3A x₀ hx₀ (by
          change (q₀.1 ^ 3) x₀ = x₀
          rw [pow_succ, pow_succ, pow_one, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hq₀x₀, hq₀x₀, hq₀x₀])
      -- Map q ∈ I to a = q * q₀⁻¹ ∈ A; then a_K ^ (r^2 + r + 1) = 1 and a has 3-power order, so a_K ^ 3 = 1!
      have hqA : ∀ q ∈ I, q * q₀⁻¹ ∈ A := fun q hq => by
        have h1 : q * σ⁻¹ ∈ A := (Finset.mem_filter.mp hq).2.1
        have h2 := A.mul_mem h1 (A.inv_mem hq₀_cos)
        simpa [mul_assoc] using h2
      have hφq₀ : φ q₀ = τ := by
        have h1 : φ (q₀ * σ⁻¹) = 1 := by rwa [← MonoidHom.mem_ker, hker]
        rw [map_mul, map_inv] at h1; exact mul_inv_eq_one.mp h1
      let toUnit : ∀ q ∈ I, {u : Kˣ // u ^ 3 = 1} := fun q hq =>
        let a : A := ⟨q * q₀⁻¹, hqA q hq⟩
        let ak : K := ⟨a.1.1.toLinearMap, Algebra.subset_adjoin ⟨a, Set.mem_univ _, rfl⟩⟩
        have hak0 : ak ≠ 0 := fun h0 => hv₀ (a.1.1.injective ((congrArg (fun f : K => f.1 v₀) h0).trans (map_zero _).symm))
        let u : Kˣ := Units.mk0 ak hak0
        ⟨u, by
          -- First show q ^ 3 = 1, hence a * (q₀ a q₀⁻¹) * (q₀^2 a q₀^-2) = 1, i.e., ak ^ (r^2+r+1) = 1!
          obtain ⟨_, xq, hxq0, hqxq⟩ := (Finset.mem_filter.mp hq).2
          have hq3 : q ^ 3 = 1 := by
            have hq3A : q ^ 3 ∈ A := by
              have h1 : (q : Q ⧸ A) ^ 3 = 1 := by
                have := pow_card_eq_one (x := (q : Q ⧸ A)); rwa [hcard_QA_fin] at this
              exact (QuotientGroup.eq_one_iff (q ^ 3)).mp (by simpa using h1)
            exact hA_free (q ^ 3) hq3A xq hxq0 (by
              change (q.1 ^ 3) xq = xq
              rw [pow_succ, pow_succ, pow_one, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hqxq, hqxq, hqxq])
          have hprod1 : a.1 * (q₀ * a.1 * q₀⁻¹) * (q₀ * (q₀ * a.1 * q₀⁻¹) * q₀⁻¹) = 1 := by
            have heq : a.1 * (q₀ * a.1 * q₀⁻¹) * (q₀ * (q₀ * a.1 * q₀⁻¹) * q₀⁻¹) = (a.1 * q₀) ^ 3 * (q₀ ^ 3)⁻¹ := by
              rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]; group
            have haq₀ : a.1 * q₀ = q := by change q * q₀⁻¹ * q₀ = q; group
            rw [heq, haq₀, hq3, hq₀3, inv_one, mul_one]
          have hnorm1 : ak * τ ak * τ (τ ak) = 1 := by
            have hτ1 : τ ak = ⟨(q₀ * a.1 * q₀⁻¹).1.toLinearMap, Algebra.subset_adjoin ⟨⟨_, hA_norm.conj_mem a.1 a.2 q₀⟩, Set.mem_univ _, rfl⟩⟩ := by
              rw [← hφq₀]; apply Subtype.ext; ext x; rfl
            have hτ2 : τ (τ ak) = ⟨(q₀ * (q₀ * a.1 * q₀⁻¹) * q₀⁻¹).1.toLinearMap,
                Algebra.subset_adjoin ⟨⟨_, hA_norm.conj_mem _ (hA_norm.conj_mem a.1 a.2 q₀) q₀⟩, Set.mem_univ _, rfl⟩⟩ := by
              rw [hτ1, ← hφq₀]; apply Subtype.ext; ext x; rfl
            rw [hτ2, hτ1]; apply Subtype.ext; ext x
            exact congrArg (fun g : Q => g.1 x) hprod1
          rw [hnorm_eq ak] at hnorm1
          have hu_norm : u ^ (r ^ 2 + r + 1) = 1 := Units.ext hnorm1
          -- u has order 3 ^ m dividing r^2 + r + 1; since r % 3 = 1, ¬ 9 ∣ r^2 + r + 1, so orderOf u ∣ 3!
          obtain ⟨m, hm⟩ := (hQp.to_subgroup A) a
          have hu_3m : u ^ (3 ^ m) = 1 := by
            apply Units.ext; apply Subtype.ext; ext x
            have hpow : ∀ n : ℕ, (ak ^ n).1 x = (a ^ n).1.1 x := fun n => by
              induction n with
              | zero => rfl
              | succ n ih => rw [pow_succ', pow_succ']; change ak.1 ((ak ^ n).1 x) = a.1.1 ((a ^ n).1.1 x); rw [ih]; rfl
            change (ak ^ (3 ^ m)).1 x = x; rw [hpow, hm]; rfl
          obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (orderOf_dvd_iff_pow_eq_one.mpr hu_3m)
          have hdvd_norm : 3 ^ j ∣ r ^ 2 + r + 1 := hj ▸ orderOf_dvd_iff_pow_eq_one.mpr hu_norm
          have hnot9 : ¬ 9 ∣ r ^ 2 + r + 1 := by
            have : (r ^ 2 + r + 1) % 9 = 3 ∨ (r ^ 2 + r + 1) % 9 = 3 := by
              have hmod : r % 9 = 1 ∨ r % 9 = 4 ∨ r % 9 = 7 := by omega
              rcases hmod with h | h | h
              · left; have : r ^ 2 % 9 = 1 := by rw [Nat.pow_mod, h]
                omega
              · left; have : r ^ 2 % 9 = 7 := by rw [Nat.pow_mod, h]
                omega
              · left; have : r ^ 2 % 9 = 4 := by rw [Nat.pow_mod, h]
                omega
            omega
          have hj_le1 : j ≤ 1 := by
            by_contra hge
            have h9 : 9 ∣ 3 ^ j := by
              have h1 : 3 ^ 2 ∣ 3 ^ j := Nat.pow_dvd_pow 3 (by omega)
              simpa using h1
            exact hnot9 (dvd_trans h9 hdvd_norm)
          have hdvd3 : orderOf u ∣ 3 := by
            rw [hj]; exact Nat.pow_dvd_pow 3 hj_le1
          exact orderOf_dvd_iff_pow_eq_one.mp hdvd3⟩
      let S_u : Finset {u : Kˣ // u ^ 3 = 1} := I.attach.image (fun q => toUnit q.1 q.2)
      have hinj : Function.Injective (fun q : I => toUnit q.1 q.2) := by
        intro q₁ q₂ h
        have h1 : (q₁.1 * q₀⁻¹) = (q₂.1 * q₀⁻¹) := by
          apply Subtype.ext; ext x
          exact congrArg (fun u : {u : Kˣ // u ^ 3 = 1} => (u.1 : K).1 x) h
        exact Subtype.ext (mul_right_cancel h1)
      calc I.card = I.attach.card := (Finset.card_attach).symm
        _ = S_u.card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ Fintype.card {u : Kˣ // u ^ 3 = 1} := Finset.card_le_univ _
        _ = Nat.card {u : Kˣ // u ^ 3 = 1} := (Nat.card_eq_fintype_card).symm
        _ ≤ 3 := card_pow_eq_one_le 3 (by norm_num)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hIne, Finset.card_empty]; omega
  -- For each q ∈ I, Fix(q) has card ≤ r (1D line)
  have hFix_le : ∀ q ∈ I, (Finset.univ.filter (fun x : E => q.1 x = x)).card ≤ r := by
    intro q hq
    obtain ⟨hq_cos, x₀, hx₀, hqx₀⟩ := (Finset.mem_filter.mp hq).2
    obtain ⟨f₀, hf₀⟩ := hev_bij.2 x₀
    have hf₀0 : f₀ ≠ 0 := fun h => hx₀ (by rw [← hf₀, h]; rfl)
    have hφq : φ q = τ := by
      have h1 : φ (q * σ⁻¹) = 1 := by rwa [← MonoidHom.mem_ker, hker]
      rw [map_mul, map_inv] at h1; exact mul_inv_eq_one.mp h1
    have hchar : ∀ g : K, q.1 (ev (g * f₀)) = ev ((τ g) * f₀) := by
      intro g; rw [← hφq]
      change q.1 (g.1 (f₀.1 v₀)) = q.1 (g.1 (q.1⁻¹ (f₀.1 v₀)))
      rw [show f₀.1 v₀ = x₀ from hf₀, show q.1⁻¹ x₀ = x₀ from by
        have := congrArg (fun y => (q.1⁻¹ : E ≃ₗ[ZMod r] E) y) hqx₀
        simpa [LinearEquiv.symm_apply_apply] using this.symm]
    have hsub : Finset.univ.filter (fun x : E => q.1 x = x) ⊆ Finset.univ.image (fun c : ZMod r => c • x₀) := by
      intro x hx
      have hqx : q.1 x = x := (Finset.mem_filter.mp hx).2
      let g : K := (LinearEquiv.ofBijective ev hev_bij).symm x * f₀⁻¹
      have hgf : ev (g * f₀) = x := by
        rw [mul_assoc, inv_mul_cancel₀ hf₀0, mul_one]; exact (LinearEquiv.ofBijective ev hev_bij).apply_symm_apply x
      have hτg : τ g = g := mul_right_cancel₀ hf₀0 (hev_bij.1 (by rw [← hchar g, hgf, hqx]))
      obtain ⟨c, hc⟩ := (hfix_field g).mp hτg
      refine Finset.mem_image.mpr ⟨c, Finset.mem_univ _, ?_⟩
      rw [← hgf, hc, ← Algebra.smul_def, map_smul, hf₀]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_univ, ZMod.card]))
  -- Every x ∈ Bad Q w is either 0 or fixed by some q ∈ I!
  have hBad_sub : Finset.univ.filter (fun x : E => x ∈ Bad Q w) ⊆
      ({(0 : E)} : Finset E) ∪ I.biUnion (fun q => Finset.univ.filter (fun x : E => q.1 x = x)) := by
    intro x hx
    have hxB : x ∈ Bad Q w := (Finset.mem_filter.mp hx).2
    by_cases hx0 : x = 0
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr hx0)
    · apply Finset.mem_union_right
      have hnotreg : ¬ x ∈ Reg Q := fun h => hxB (reg_subset_good Q w h)
      have hex : ∃ u : Q, u ≠ 1 ∧ u.1 x = x := by
        by_contra hall; push Not at hall
        exact hnotreg fun u hu hux => by
          by_contra hu1; exact hall ⟨u, hu⟩ (fun h => hu1 (congrArg Subtype.val h)) hux
      obtain ⟨u, hu1, hux⟩ := hex
      rcases hcos3 u with hA | hS | hSi
      · exact absurd (hA_free u hA x hx0 hux) hu1
      · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, x, hx0, hux⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩⟩
      · have hu_inv_fix : u⁻¹.1 x = x := by
          have := congrArg (fun y => (u.1⁻¹ : E ≃ₗ[ZMod r] E) y) hux
          simpa [LinearEquiv.symm_apply_apply] using this.symm
        exact Finset.mem_biUnion.mpr ⟨u⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSi, x, hx0, hu_inv_fix⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_inv_fix⟩⟩
  have hcard_le : Nat.card (Bad Q w) ≤ 1 + 3 * r := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    calc (Finset.univ.filter (fun x : E => x ∈ Bad Q w)).card
        ≤ (({(0 : E)} : Finset E) ∪ I.biUnion (fun q => Finset.univ.filter (fun x : E => q.1 x = x))).card :=
          Finset.card_le_card hBad_sub
      _ ≤ ({(0 : E)} : Finset E).card + (I.biUnion (fun q => Finset.univ.filter (fun x : E => q.1 x = x))).card :=
          Finset.card_union_le _ _
      _ ≤ 1 + ∑ q ∈ I, (Finset.univ.filter (fun x : E => q.1 x = x)).card := by
          rw [Finset.card_singleton]; exact Nat.add_le_add_left Finset.card_biUnion_le 1
      _ ≤ 1 + ∑ _q ∈ I, r := Nat.add_le_add_left (Finset.sum_le_sum fun q hq => hFix_le q hq) 1
      _ = 1 + I.card * r := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 1 + 3 * r := Nat.add_le_add_left (Nat.mul_le_mul_right r hI_card_le) 1
  have hbound : 1 + 3 * r ≤ 3 * r ^ 2 - 3 * r + 1 := by
    have : 6 * r ≤ 3 * r ^ 2 := by nlinarith
    omega
  exact hcard_le.trans hbound

/-- Step 1 of monomial split for a `3`-group `Q` on `dim E = 3`: find eigenvector `u₀`,
character `χ`, normal index-3 stabilizer `Stab`, and coset generator `σ`. -/
lemma monomial_stab_dim3 (hr3 : r % 3 = 1)
    (Q : Subgroup (E ≃ₗ[ZMod r] E)) (hQp : IsPGroup 3 Q) (hdim : Module.finrank (ZMod r) E = 3)
    (hQ_irred : ∀ M : Submodule (ZMod r) E, (∀ q ∈ Q, ∀ x ∈ M, q x ∈ M) → M = ⊥ ∨ M = ⊤)
    (A : Subgroup Q) (hA_norm : A.Normal)
    (hA_self : ∀ q : Q, (∀ a ∈ A, q * a = a * q) → q ∈ A)
    (U₀ : Submodule (ZMod r) E) (hU₀inv : ∀ a ∈ A, ∀ x ∈ U₀, a.1 x ∈ U₀)
    (hU₀ne : U₀ ≠ ⊥) (hU₀top : U₀ ≠ ⊤) :
    ∃ (u₀ : E) (χ : A → ZMod r) (Stab : Subgroup Q) (σ : Q),
      u₀ ≠ 0 ∧ (∀ a : A, a.1.1 u₀ = χ a • u₀) ∧
      (∀ q : Q, q ∈ Stab ↔ ∀ a : A, χ ⟨q⁻¹ * a * q, by simpa using hA_norm.conj_mem a.1 a.2 q⁻¹⟩ = χ a) ∧
      Stab.Normal ∧ σ ∉ Stab ∧ σ * σ ∉ Stab ∧ σ ^ 3 ∈ Stab ∧
      (∀ q : Q, q ∈ Stab ∨ q * σ⁻¹ ∈ Stab ∨ q⁻¹ * σ⁻¹ ∈ Stab) := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod r] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod r] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype Q := Fintype.ofFinite Q
  have _hr4 : 4 ≤ r := by have := (Fact.out : r.Prime).two_le; omega
  -- Find a 1D A-invariant submodule L ≤ E
  let Asub : Subgroup (E ≃ₗ[ZMod r] E) := A.map Q.subtype
  obtain ⟨U₁, hU₁U₀, hU₁ne, hU₁invA, _⟩ := exists_irred_submodule Asub U₀ hU₀ne
    (by rintro _ ⟨a, ha, rfl⟩ x hx; exact hU₀inv a ha x hx)
  have hU₁_lt : Module.finrank (ZMod r) U₁ < 3 := by
    have h1 := Submodule.finrank_mono hU₁U₀
    have h2 : Module.finrank (ZMod r) U₀ < 3 := by
      have := hdim ▸ Submodule.finrank_le U₀
      by_contra hge; exact hU₀top (Submodule.eq_top_of_finrank_eq (by omega))
    omega
  have hU₁_pos : 0 < Module.finrank (ZMod r) U₁ := by
    by_contra h0; exact hU₁ne (Submodule.finrank_eq_zero.mp (by omega))
  have hex1D : ∃ L : Submodule (ZMod r) E, Module.finrank (ZMod r) L = 1 ∧
      ∀ a ∈ A, ∀ x ∈ L, a.1 x ∈ L := by
    by_cases h1 : Module.finrank (ZMod r) U₁ = 1
    · exact ⟨U₁, h1, fun a ha x hx => hU₁invA a.1 ⟨a, ha, rfl⟩ x hx⟩
    · have hU₁2 : Module.finrank (ZMod r) U₁ = 2 := by omega
      have hnotQ : ∃ q ∈ Q, ∃ x ∈ U₁, q x ∉ U₁ := by
        by_contra hall; push Not at hall
        rcases hQ_irred U₁ hall with hbot | htop
        · exact hU₁ne hbot
        · rw [htop, finrank_top, hdim] at hU₁2; omega
      obtain ⟨q, hq, x₀, hx₀U, hx₀not⟩ := hnotQ
      let qU : Submodule (ZMod r) E := U₁.map q.toLinearMap
      have hqU_dim : Module.finrank (ZMod r) qU = 2 := by rw [LinearEquiv.finrank_map_eq, hU₁2]
      have hqU_inv : ∀ a ∈ A, ∀ x ∈ qU, a.1 x ∈ qU := by
        rintro a ha _ ⟨y, hy, rfl⟩
        have hconj : ⟨q, hq⟩⁻¹ * a * ⟨q, hq⟩ ∈ A := by simpa using hA_norm.conj_mem a ha ⟨q, hq⟩⁻¹
        refine ⟨(⟨q, hq⟩⁻¹ * a * ⟨q, hq⟩).1 y, hU₁invA _ ⟨_, hconj, rfl⟩ y hy, ?_⟩
        change q (q⁻¹ (a.1 (q y))) = a.1 (q y); exact LinearEquiv.apply_symm_apply q _
      let L := U₁ ⊓ qU
      have hL_lt : Module.finrank (ZMod r) L < 2 := by
        have hle : Module.finrank (ZMod r) L ≤ 2 := hU₁2 ▸ Submodule.finrank_mono inf_le_left
        by_contra hge
        have hEq : L = U₁ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
        have hEq2 : U₁ = qU := Submodule.eq_of_le_of_finrank_eq (hEq ▸ inf_le_right) (by omega)
        exact hx₀not (hEq2.symm ▸ ⟨x₀, hx₀U, rfl⟩)
      have hL_ge : 1 ≤ Module.finrank (ZMod r) L := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq U₁ qU
        have hsup_le : Module.finrank (ZMod r) ↥(U₁ ⊔ qU) ≤ 3 := hdim ▸ Submodule.finrank_le (U₁ ⊔ qU)
        show 1 ≤ Module.finrank (ZMod r) ↥(U₁ ⊓ qU); omega
      exact ⟨L, by omega, fun a ha x hx => ⟨hU₁invA a.1 ⟨a, ha, rfl⟩ x hx.1, hqU_inv a ha x hx.2⟩⟩
  obtain ⟨L, hL1, hLinvA⟩ := hex1D
  obtain ⟨u₀, hu₀L, hu₀0⟩ : ∃ u₀ : E, u₀ ∈ L ∧ u₀ ≠ 0 := by
    have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := ZMod r) (by omega)
    obtain ⟨⟨u, hu⟩, hne⟩ := exists_ne (0 : L)
    exact ⟨u, hu, fun h => hne (Subtype.ext h)⟩
  have hLspan : Submodule.span (ZMod r) ({⟨u₀, hu₀L⟩} : Set L) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [hL1, finrank_span_singleton]; exact fun h => hu₀0 (congrArg Subtype.val h))
  have hchar_ex : ∀ a : A, ∃ c : ZMod r, a.1.1 u₀ = c • u₀ := fun a => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (show (⟨a.1.1 u₀, hLinvA a.1 a.2 u₀ hu₀L⟩ : L) ∈ _ by rw [hLspan]; trivial)
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  let χ : A → ZMod r := fun a => Classical.choose (hchar_ex a)
  have hχ : ∀ a : A, a.1.1 u₀ = χ a • u₀ := fun a => Classical.choose_spec (hchar_ex a)
  let Eχ : Submodule (ZMod r) E :=
    { carrier := {x : E | ∀ a : A, a.1.1 x = χ a • x}
      add_mem' := fun hx hy a => by rw [map_add, hx a, hy a, smul_add]
      zero_mem' := fun a => by rw [map_zero, smul_zero]
      smul_mem' := fun c _ hx a => by rw [map_smul, hx a, smul_comm] }
  have hu₀E : u₀ ∈ Eχ := hχ
  let Stab : Subgroup Q :=
    { carrier := {q : Q | ∀ a : A, χ ⟨q⁻¹ * a * q, by simpa using hA_norm.conj_mem a.1 a.2 q⁻¹⟩ = χ a}
      one_mem' := fun a => congrArg χ (Subtype.ext (by group))
      mul_mem' := fun {q₁ q₂} hq₁ hq₂ a => by
        have h1 := hq₂ ⟨q₁⁻¹ * a * q₁, by simpa using hA_norm.conj_mem a.1 a.2 q₁⁻¹⟩
        rw [← hq₁ a, ← h1]; exact congrArg χ (Subtype.ext (by group))
      inv_mem' := fun {q} hq a => by
        have h1 := hq ⟨q * a * q⁻¹, hA_norm.conj_mem a.1 a.2 q⟩
        rw [← h1]; exact congrArg χ (Subtype.ext (by group)) }
  have hStab_ne : Stab ≠ ⊤ := by
    intro hStab_top
    have hEχ_inv : ∀ q ∈ Q, ∀ x ∈ Eχ, q x ∈ Eχ := by
      intro q hq x hx a
      have hst : (⟨q, hq⟩ : Q) ∈ Stab := hStab_top.symm ▸ trivial
      have ha' : (⟨q, hq⟩ : Q)⁻¹ * a.1 * ⟨q, hq⟩ ∈ A := by
        simpa using hA_norm.conj_mem a.1 a.2 (⟨q, hq⟩ : Q)⁻¹
      have h2 := congrArg q (hx ⟨_, ha'⟩)
      change q (q⁻¹ (a.1.1 (q x))) = q (χ ⟨_, ha'⟩ • x) at h2
      rw [show q (q⁻¹ (a.1.1 (q x))) = a.1.1 (q x) from LinearEquiv.apply_symm_apply q _,
        map_smul, hst a] at h2; exact h2
    have hEχ_top : Eχ = ⊤ := (hQ_irred Eχ hEχ_inv).resolve_left fun h =>
      hu₀0 (by rw [h, Submodule.mem_bot] at hu₀E; exact hu₀E)
    have hQA : ∀ q : Q, q ∈ A := fun q => hA_self q fun a ha => by
      apply Subtype.ext; ext x
      have hx1 := (hEχ_top.symm ▸ trivial : x ∈ Eχ) ⟨a, ha⟩
      have hx2 := (hEχ_top.symm ▸ trivial : q.1 x ∈ Eχ) ⟨a, ha⟩
      change q.1 (a.1 x) = a.1 (q.1 x); rw [hx1, hx2, map_smul]
    rcases hQ_irred L (fun q hq x hx => hLinvA ⟨q, hq⟩ (hQA ⟨q, hq⟩) x hx) with hbot | htop
    · rw [hbot, Submodule.mem_bot] at hu₀L; exact hu₀0 hu₀L
    · rw [htop, finrank_top, hdim] at hL1; omega
  -- Stab.index = 3!
  have hidx_gt : 1 < Stab.index := by
    by_contra hle
    have hpos : 0 < Stab.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    exact hStab_ne (Subgroup.index_eq_one.mp (by omega))
  obtain ⟨k, hk⟩ := hQp.exists_card_eq
  have hmul : Stab.index * Nat.card Stab = Nat.card Q := Subgroup.index_mul_card Stab
  have hdvd : Stab.index ∣ 3 ^ k := by rw [← hk]; exact ⟨_, hmul.symm⟩
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd
  have hj1 : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, pow_zero] at hj
    omega
  let reps : Q ⧸ Stab → Q := Quotient.out
  let χ_cos : (Q ⧸ Stab) → A → ZMod r := fun q a =>
    χ ⟨(reps q)⁻¹ * a * (reps q), by simpa using hA_norm.conj_mem a.1 a.2 (reps q)⁻¹⟩
  let v_cos : (Q ⧸ Stab) → E := fun q => (reps q).1 u₀
  have hχ_dist : ∀ i j : Q ⧸ Stab, i ≠ j → ∃ a : A, χ_cos i a ≠ χ_cos j a := by
    intro i j hne; by_contra hall; push Not at hall; apply hne
    have hmem2 : (reps i)⁻¹ * (reps j) ∈ Stab := by
      intro a
      have h1 := hall ⟨(reps i) * a.1 * (reps i)⁻¹, hA_norm.conj_mem a.1 a.2 (reps i)⟩
      simp only [χ_cos] at h1
      have h2' : (⟨((reps i)⁻¹ * (reps j))⁻¹ * a.1 * ((reps i)⁻¹ * (reps j)),
          by simpa using hA_norm.conj_mem a.1 a.2 ((reps i)⁻¹ * (reps j))⁻¹⟩ : A) =
        ⟨(reps j)⁻¹ * ((reps i) * a.1 * (reps i)⁻¹) * (reps j),
          by simpa using hA_norm.conj_mem _ (hA_norm.conj_mem a.1 a.2 (reps i)) (reps j)⁻¹⟩ :=
        Subtype.ext (by group)
      have h3' : (⟨(reps i)⁻¹ * ((reps i) * a.1 * (reps i)⁻¹) * (reps i),
          by simpa using hA_norm.conj_mem _ (hA_norm.conj_mem a.1 a.2 (reps i)) (reps i)⁻¹⟩ : A) = a :=
        Subtype.ext (by group)
      rw [h2', ← h1, h3']
    have heq := QuotientGroup.eq.mpr hmem2
    change ⟦Quotient.out i⟧ = ⟦Quotient.out j⟧ at heq
    rwa [Quotient.out_eq, Quotient.out_eq] at heq
  have hlin : LinearIndependent (ZMod r) v_cos := by
    rw [Fintype.linearIndependent_iff]; intro g hg q
    have hzero := sum_eigenspaces_eq_zero (fun a : A => a.1.1) Finset.univ χ_cos
      (fun i => g i • v_cos i) (fun i _ j _ hne => hχ_dist i j hne)
      (fun i _ a => by
        rw [map_smul, smul_comm]; congr 1
        have h2 := congrArg (reps i).1 (hχ ⟨(reps i)⁻¹ * a.1 * (reps i),
          by simpa using hA_norm.conj_mem a.1 a.2 (reps i)⁻¹⟩)
        change (reps i).1 ((reps i).1⁻¹ (a.1.1 ((reps i).1 u₀))) = (reps i).1 (χ_cos i a • u₀) at h2
        rw [show (reps i).1 ((reps i).1⁻¹ (a.1.1 ((reps i).1 u₀))) = a.1.1 ((reps i).1 u₀)
          from LinearEquiv.apply_symm_apply (reps i).1 _, map_smul] at h2; exact h2)
      hg q (Finset.mem_univ q)
    exact (smul_eq_zero.mp hzero).resolve_right fun h =>
      hu₀0 ((reps q).1.injective (h.trans (map_zero _).symm))
  have hcard_idx : Fintype.card (Q ⧸ Stab) = Stab.index := by
    rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
  have hidx_le : Stab.index ≤ 3 := hdim ▸ hcard_idx ▸ hlin.fintype_card_le_finrank
  have hidx3 : Stab.index = 3 := by
    have h3le : 3 ≤ 3 ^ j := by
      calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
    omega
  -- Index 3 in a 3-group is NORMAL! (Smallest prime dividing |Q| -> minimal index -> normal!)
  -- Even simpler: Q acts by left multiplication on Q ⧸ Stab (size 3), giving φ : Q →* Equiv.Perm (Q ⧸ Stab).
  -- Since |Q| is a power of 3 and |S_3| = 6, |φ.range| ∣ 3, and Stab is the stabilizer of 1, so Stab = ker φ (NORMAL!)!
  let act : Q →* Equiv.Perm (Q ⧸ Stab) := MulAction.toPermHom Q (Q ⧸ Stab)
  have hStab_norm : Stab.Normal := by
    have hker_le : act.ker ≤ Stab := by
      intro q hq
      have h1 : (q : Q) • ((1 : Q) : Q ⧸ Stab) = ((1 : Q) : Q ⧸ Stab) :=
        congrArg (fun π : Equiv.Perm (Q ⧸ Stab) => π ((1 : Q) : Q ⧸ Stab)) hq
      have h2 : (q : Q ⧸ Stab) = ((1 : Q) : Q ⧸ Stab) := by simpa using h1
      simpa using QuotientGroup.eq.mp h2.symm
    have hIm_p : IsPGroup 3 act.range := hQp.of_surjective act.rangeRestrict act.rangeRestrict_surjective
    obtain ⟨m, hm⟩ := hIm_p.exists_card_eq
    have hcard_perm : Nat.card (Equiv.Perm (Q ⧸ Stab)) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, hcard_idx, hidx3]; decide
    have hdvd6 : 3 ^ m ∣ 6 := by
      rw [← hm, ← hcard_perm]; exact Subgroup.card_subgroup_dvd_card act.range
    have hm_le1 : m ≤ 1 := by
      by_contra hge
      have h9 : 9 ∣ 6 := dvd_trans (by simpa using Nat.pow_dvd_pow 3 (by omega : 2 ≤ m)) hdvd6
      omega
    have hker_idx_le : act.ker.index ≤ 3 := by
      have hiso := QuotientGroup.quotientKerEquivRange act
      rw [Subgroup.index_eq_card, Nat.card_congr hiso.toEquiv, hm]
      have : 3 ^ m ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) hm_le1
      omega
    have hStab_eq : act.ker = Stab := by
      apply le_antisymm hker_le
      have hle_card : Nat.card act.ker ≤ Nat.card Stab :=
        Nat.card_le_card_of_injective (fun x : act.ker => (⟨x.1, hker_le x.2⟩ : Stab))
          (fun a b h => Subtype.ext (congrArg (fun z : Stab => z.1) h))
      have hmul1 : act.ker.index * Nat.card act.ker = Nat.card Q := Subgroup.index_mul_card act.ker
      have hmul2 : Stab.index * Nat.card Stab = Nat.card Q := Subgroup.index_mul_card Stab
      have hpos : 0 < Nat.card Stab := Nat.card_pos
      have hcard_eq : Fintype.card act.ker = Fintype.card Stab := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; nlinarith
      intro s hs
      have hbij := (Fintype.bijective_iff_injective_and_card (fun x : act.ker => (⟨x.1, hker_le x.2⟩ : Stab))).mpr
        ⟨fun a b h => Subtype.ext (congrArg (fun z : Stab => z.1) h), hcard_eq⟩
      obtain ⟨⟨x, hx⟩, hxs⟩ := hbij.2 ⟨s, hs⟩
      have hxs' : x = s := congrArg Subtype.val hxs
      exact hxs' ▸ hx
    rw [← hStab_eq]; exact MonoidHom.normal_ker act
  -- Pick σ ∈ Q \ Stab; Q / Stab ≅ C_3 so σ^3 ∈ Stab and Q = Stab ∪ Stab*σ ∪ Stab*σ⁻¹!
  have : Stab.Normal := hStab_norm
  have hcard_QS : Fintype.card (Q ⧸ Stab) = 3 := by rw [hcard_idx, hidx3]
  obtain ⟨σ, hσ⟩ : ∃ σ : Q, σ ∉ Stab := by
    by_contra hall; push Not at hall; exact hStab_ne (eq_top_iff.mpr fun q _ => hall q)
  have hσ3 : σ ^ 3 ∈ Stab := by
    have h1 : (σ : Q ⧸ Stab) ^ 3 = 1 := by
      have := pow_card_eq_one (x := (σ : Q ⧸ Stab)); rwa [hcard_QS] at this
    exact (QuotientGroup.eq_one_iff (σ ^ 3)).mp (by simpa using h1)
  have hσ_ne_inv : (σ : Q ⧸ Stab) ≠ (σ⁻¹ : Q ⧸ Stab) := by
    intro h
    have hsq : (σ : Q ⧸ Stab) ^ 2 = 1 := by
      have h1 : (σ : Q ⧸ Stab) * (σ : Q ⧸ Stab) = (σ : Q ⧸ Stab) * (σ : Q ⧸ Stab)⁻¹ := by
        rw [← QuotientGroup.mk_inv]; exact congrArg ((σ : Q ⧸ Stab) * ·) h
      simpa [sq] using h1
    have h3 : (σ : Q ⧸ Stab) ^ 3 = 1 := by
      have := pow_card_eq_one (x := (σ : Q ⧸ Stab)); rwa [hcard_QS] at this
    have h1 : (σ : Q ⧸ Stab) = 1 := by
      calc (σ : Q ⧸ Stab) = (σ : Q ⧸ Stab) ^ 2 * (σ : Q ⧸ Stab) := by rw [hsq, one_mul]
        _ = (σ : Q ⧸ Stab) ^ 3 := (pow_succ (σ : Q ⧸ Stab) 2).symm
        _ = 1 := h3
    exact hσ ((QuotientGroup.eq_one_iff σ).mp h1)
  have hcos3 : ∀ q : Q, q ∈ Stab ∨ q * σ⁻¹ ∈ Stab ∨ q⁻¹ * σ⁻¹ ∈ Stab := by
    intro q
    have hall : ∀ c : Q ⧸ Stab, c = 1 ∨ c = (σ : Q ⧸ Stab) ∨ c = (σ⁻¹ : Q ⧸ Stab) := by
      intro c; by_contra hnone; push Not at hnone
      have hne1 : (1 : Q ⧸ Stab) ≠ (σ : Q ⧸ Stab) := fun h => hσ ((QuotientGroup.eq_one_iff σ).mp h.symm)
      have hne2 : (1 : Q ⧸ Stab) ≠ (σ⁻¹ : Q ⧸ Stab) := fun h =>
        hσ (by simpa using Stab.inv_mem ((QuotientGroup.eq_one_iff σ⁻¹).mp h.symm))
      have h4 : ({(1 : Q ⧸ Stab), (σ : Q ⧸ Stab), (σ⁻¹ : Q ⧸ Stab), c} : Finset (Q ⧸ Stab)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hnone.2.2.symm]
        · simp [hσ_ne_inv, hnone.2.1.symm]
        · simp [hne1, hne2, hnone.1.symm]
      have hle := Finset.card_le_univ ({(1 : Q ⧸ Stab), (σ : Q ⧸ Stab), (σ⁻¹ : Q ⧸ Stab), c} : Finset (Q ⧸ Stab))
      rw [h4, hcard_QS] at hle; omega
    rcases hall (q : Q ⧸ Stab) with h1 | h2 | h3
    · left; exact (QuotientGroup.eq_one_iff q).mp h1
    · right; left
      exact (QuotientGroup.eq_one_iff _).mp (by change (q : Q ⧸ Stab) * (σ : Q ⧸ Stab)⁻¹ = 1; rw [h2, mul_inv_cancel])
    · right; right
      exact (QuotientGroup.eq_one_iff _).mp (by
        change (q : Q ⧸ Stab)⁻¹ * (σ : Q ⧸ Stab)⁻¹ = 1
        rw [h3, inv_inv, mul_inv_cancel])
  have hσ2_not : σ * σ ∉ Stab := fun h => by
    have : (σ : Q ⧸ Stab) = (σ⁻¹ : Q ⧸ Stab) := by
      have h1 : (σ * σ : Q ⧸ Stab) = 1 := (QuotientGroup.eq_one_iff _).mpr h
      change (σ : Q ⧸ Stab) * (σ : Q ⧸ Stab) = 1 at h1
      rw [← QuotientGroup.mk_inv]; exact mul_eq_one_iff_eq_inv.mp h1
    exact hσ_ne_inv this
  exact ⟨u₀, χ, Stab, σ, hu₀0, hχ, fun _ => Iff.rfl, hStab_norm, hσ, hσ2_not, hσ3, hcos3⟩

/-- Structural split for a monomial `3`-group `Q` on `dim E = 3` (`r % 3 = 1`). -/
lemma monomial_split_dim3 (hr3 : r % 3 = 1)
    (Q : Subgroup (E ≃ₗ[ZMod r] E)) (hQp : IsPGroup 3 Q) (hdim : Module.finrank (ZMod r) E = 3)
    (hQ_irred : ∀ M : Submodule (ZMod r) E, (∀ q ∈ Q, ∀ x ∈ M, q x ∈ M) → M = ⊥ ∨ M = ⊤)
    (A : Subgroup Q) (hA_norm : A.Normal)
    (hA_self : ∀ q : Q, (∀ a ∈ A, q * a = a * q) → q ∈ A)
    (U₀ : Submodule (ZMod r) E) (hU₀inv : ∀ a ∈ A, ∀ x ∈ U₀, a.1 x ∈ U₀)
    (hU₀ne : U₀ ≠ ⊥) (hU₀top : U₀ ≠ ⊤) :
    ∃ (Stab : Subgroup Q) (σ : Q) (e₁ e₂ e₃ : E),
      σ ∉ Stab ∧ σ ^ 3 ∈ Stab ∧
      (∀ q : Q, q ∈ Stab ∨ q * σ⁻¹ ∈ Stab ∨ q⁻¹ * σ⁻¹ ∈ Stab) ∧
      (∀ a₁ a₂ a₃ b₁ b₂ b₃ : ZMod r,
        a₁ • e₁ + a₂ • e₂ + a₃ • e₃ = b₁ • e₁ + b₂ • e₂ + b₃ • e₃ → a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃) ∧
      (∀ x : E, ∃ a₁ a₂ a₃ : ZMod r, x = a₁ • e₁ + a₂ • e₂ + a₃ • e₃) ∧
      (∀ s : Stab, ∃ d₁ d₂ d₃ : (ZMod r)ˣ,
        s.1.1 e₁ = (d₁ : ZMod r) • e₁ ∧ s.1.1 e₂ = (d₂ : ZMod r) • e₂ ∧ s.1.1 e₃ = (d₃ : ZMod r) • e₃) ∧
      (∃ c₁ c₂ c₃ : (ZMod r)ˣ,
        σ.1 e₁ = (c₁ : ZMod r) • e₂ ∧ σ.1 e₂ = (c₂ : ZMod r) • e₃ ∧ σ.1 e₃ = (c₃ : ZMod r) • e₁) := by
  classical
  obtain ⟨u₀, χ, Stab, σ, hu₀0, hχ, hStab_iff, hStab_norm, hσ, hσ2_not, hσ3, hcos3⟩ :=
    monomial_stab_dim3 hr3 Q hQp hdim hQ_irred A hA_norm hA_self U₀ hU₀inv hU₀ne hU₀top
  -- Basis e₁ = u₀, e₂ = σ u₀, e₃ = σ² u₀ (distinct A-eigenspaces -> basis of E!)
  let e₁ : E := u₀
  let e₂ : E := σ.1 u₀
  let e₃ : E := σ.1 (σ.1 u₀)
  let χ_shift : Fin 3 → A → ZMod r := fun i a =>
    match i with
    | ⟨0, _⟩ => χ a
    | ⟨1, _⟩ => χ ⟨σ⁻¹ * a * σ, by simpa using hA_norm.conj_mem a.1 a.2 σ⁻¹⟩
    | ⟨2, _⟩ => χ ⟨(σ * σ)⁻¹ * a * (σ * σ), by simpa using hA_norm.conj_mem a.1 a.2 (σ * σ)⁻¹⟩
  let e_vec : Fin 3 → E := ![e₁, e₂, e₃]
  have hχ_s_dist : ∀ i j : Fin 3, i ≠ j → ∃ a : A, χ_shift i a ≠ χ_shift j a := by
    have hneq_stab : ∀ q : Q, q ∉ Stab → ∃ a : A, χ ⟨q⁻¹ * a * q, by simpa using hA_norm.conj_mem a.1 a.2 q⁻¹⟩ ≠ χ a := by
      intro q hq; by_contra hall; push Not at hall; exact hq ((hStab_iff q).mpr hall)
    have h01 : ∃ a : A, χ_shift 0 a ≠ χ_shift 1 a := by
      obtain ⟨a, ha⟩ := hneq_stab σ hσ; exact ⟨a, ha.symm⟩
    have h02 : ∃ a : A, χ_shift 0 a ≠ χ_shift 2 a := by
      obtain ⟨a, ha⟩ := hneq_stab (σ * σ) hσ2_not; exact ⟨a, ha.symm⟩
    have h12 : ∃ a : A, χ_shift 1 a ≠ χ_shift 2 a := by
      obtain ⟨a, ha⟩ := hneq_stab σ hσ
      refine ⟨⟨σ * a.1 * σ⁻¹, hA_norm.conj_mem a.1 a.2 σ⟩, ?_⟩
      simp only [χ_shift]
      have h1 : (⟨σ⁻¹ * (σ * a.1 * σ⁻¹) * σ, by simpa using hA_norm.conj_mem _ (hA_norm.conj_mem a.1 a.2 σ) σ⁻¹⟩ : A) = a :=
        Subtype.ext (by group)
      have h2 : (⟨(σ * σ)⁻¹ * (σ * a.1 * σ⁻¹) * (σ * σ), by simpa using hA_norm.conj_mem _ (hA_norm.conj_mem a.1 a.2 σ) (σ * σ)⁻¹⟩ : A) =
          ⟨σ⁻¹ * a.1 * σ, by simpa using hA_norm.conj_mem a.1 a.2 σ⁻¹⟩ :=
        Subtype.ext (by group)
      rw [h1, h2]; exact ha.symm
    intro i j hne
    fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    · exact h01
    · exact h02
    · obtain ⟨a, ha⟩ := h01; exact ⟨a, ha.symm⟩
    · exact absurd rfl hne
    · exact h12
    · obtain ⟨a, ha⟩ := h02; exact ⟨a, ha.symm⟩
    · obtain ⟨a, ha⟩ := h12; exact ⟨a, ha.symm⟩
    · exact absurd rfl hne
  have he_eig : ∀ i : Fin 3, ∀ a : A, a.1.1 (e_vec i) = χ_shift i a • e_vec i := by
    intro i a; fin_cases i
    · exact hχ a
    · have h2 := congrArg σ.1 (hχ ⟨σ⁻¹ * a * σ, by simpa using hA_norm.conj_mem a.1 a.2 σ⁻¹⟩)
      change σ.1 (σ.1⁻¹ (a.1.1 (σ.1 u₀))) = σ.1 (χ_shift 1 a • u₀) at h2
      rw [show σ.1 (σ.1⁻¹ (a.1.1 (σ.1 u₀))) = a.1.1 (σ.1 u₀) from LinearEquiv.apply_symm_apply σ.1 _, map_smul] at h2
      exact h2
    · have h2 := congrArg (σ * σ).1 (hχ ⟨(σ * σ)⁻¹ * a * (σ * σ), by simpa using hA_norm.conj_mem a.1 a.2 (σ * σ)⁻¹⟩)
      change (σ * σ).1 ((σ * σ).1⁻¹ (a.1.1 ((σ * σ).1 u₀))) = (σ * σ).1 (χ_shift 2 a • u₀) at h2
      rw [show (σ * σ).1 ((σ * σ).1⁻¹ (a.1.1 ((σ * σ).1 u₀))) = a.1.1 ((σ * σ).1 u₀)
        from LinearEquiv.apply_symm_apply (σ * σ).1 _, map_smul] at h2
      exact h2
  have he_lin : LinearIndependent (ZMod r) e_vec := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hzero := sum_eigenspaces_eq_zero (fun a : A => a.1.1) Finset.univ χ_shift
      (fun k => g k • e_vec k) (fun i₁ _ i₂ _ hne => hχ_s_dist i₁ i₂ hne)
      (fun k _ a => by rw [map_smul, he_eig k a, smul_comm]) hg i (Finset.mem_univ i)
    have hne0 : e_vec i ≠ 0 := by
      fin_cases i
      · exact hu₀0
      · exact fun h => hu₀0 (σ.1.injective (h.trans (map_zero _).symm))
      · exact fun h => hu₀0 (σ.1.injective (σ.1.injective (by
          change σ.1 (σ.1 u₀) = 0 at h; rw [h, map_zero, map_zero])))
    exact (smul_eq_zero.mp hzero).resolve_right hne0
  have he_span : Submodule.span (ZMod r) (Set.range e_vec) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card he_lin, Fintype.card_fin, hdim])
  have huniq : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : ZMod r,
      a₁ • e₁ + a₂ • e₂ + a₃ • e₃ = b₁ • e₁ + b₂ • e₂ + b₃ • e₃ → a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
    intro a₁ a₂ a₃ b₁ b₂ b₃ heq
    have hsum : ∑ i : Fin 3, (![a₁ - b₁, a₂ - b₂, a₃ - b₃] i) • e_vec i = 0 := by
      rw [Fin.sum_univ_three]
      change (a₁ - b₁) • e₁ + (a₂ - b₂) • e₂ + (a₃ - b₃) • e₃ = 0
      simp only [sub_smul]
      have : (a₁ • e₁ - b₁ • e₁) + (a₂ • e₂ - b₂ • e₂) + (a₃ • e₃ - b₃ • e₃) =
          (a₁ • e₁ + a₂ • e₂ + a₃ • e₃) - (b₁ • e₁ + b₂ • e₂ + b₃ • e₃) := by abel
      rw [this, heq, sub_self]
    have h0 := (Fintype.linearIndependent_iff.mp he_lin) _ hsum
    exact ⟨sub_eq_zero.mp (h0 0), sub_eq_zero.mp (h0 1), sub_eq_zero.mp (h0 2)⟩
  have hspan_all : ∀ x : E, ∃ a₁ a₂ a₃ : ZMod r, x = a₁ • e₁ + a₂ • e₂ + a₃ • e₃ := by
    let b := Module.Basis.mk he_lin (le_of_eq he_span.symm)
    intro x
    refine ⟨b.repr x 0, b.repr x 1, b.repr x 2, ?_⟩
    have hx := (b.sum_repr x).symm
    rw [Fin.sum_univ_three] at hx
    rw [Module.Basis.mk_apply, Module.Basis.mk_apply, Module.Basis.mk_apply] at hx
    exact hx
  -- Each eigenspace of χ_shift i is 1D = (ZMod r) • e_vec i!
  have heig_1D : ∀ i : Fin 3, ∀ y : E, (∀ a : A, a.1.1 y = χ_shift i a • y) → ∃ c : ZMod r, y = c • e_vec i := by
    intro i y hy
    obtain ⟨a₁, a₂, a₃, rfl⟩ := hspan_all y
    have hkill : ∀ j : Fin 3, j ≠ i → (![a₁, a₂, a₃] j) = 0 := by
      intro j hji
      obtain ⟨a, ha⟩ := hχ_s_dist j i hji
      have h1 := hy a
      have h2 : a.1.1 (a₁ • e₁ + a₂ • e₂ + a₃ • e₃) =
          (a₁ * χ_shift 0 a) • e₁ + (a₂ * χ_shift 1 a) • e₂ + (a₃ * χ_shift 2 a) • e₃ := by
        rw [map_add, map_add, map_smul, map_smul, map_smul,
          show a.1.1 e₁ = χ_shift 0 a • e₁ from he_eig 0 a,
          show a.1.1 e₂ = χ_shift 1 a • e₂ from he_eig 1 a,
          show a.1.1 e₃ = χ_shift 2 a • e₃ from he_eig 2 a,
          smul_smul, smul_smul, smul_smul]
      rw [h2, smul_add, smul_add, smul_smul, smul_smul, smul_smul] at h1
      obtain ⟨c0, c1, c2⟩ := huniq _ _ _ _ _ _ h1
      fin_cases j
      · have hmul : a₁ * (χ_shift 0 a - χ_shift i a) = 0 := by
          calc a₁ * (χ_shift 0 a - χ_shift i a) = a₁ * χ_shift 0 a - χ_shift i a * a₁ := by ring
            _ = 0 := sub_eq_zero.mpr c0
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr ha)
      · have hmul : a₂ * (χ_shift 1 a - χ_shift i a) = 0 := by
          calc a₂ * (χ_shift 1 a - χ_shift i a) = a₂ * χ_shift 1 a - χ_shift i a * a₂ := by ring
            _ = 0 := sub_eq_zero.mpr c1
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr ha)
      · have hmul : a₃ * (χ_shift 2 a - χ_shift i a) = 0 := by
          calc a₃ * (χ_shift 2 a - χ_shift i a) = a₃ * χ_shift 2 a - χ_shift i a * a₃ := by ring
            _ = 0 := sub_eq_zero.mpr c2
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr ha)
    fin_cases i
    · refine ⟨a₁, ?_⟩
      have h2 : a₂ = 0 := hkill 1 (by decide)
      have h3 : a₃ = 0 := hkill 2 (by decide)
      rw [h2, h3, zero_smul, zero_smul, add_zero, add_zero]; rfl
    · refine ⟨a₂, ?_⟩
      have h1 : a₁ = 0 := hkill 0 (by decide)
      have h3 : a₃ = 0 := hkill 2 (by decide)
      rw [h1, h3, zero_smul, zero_smul, zero_add, add_zero]; rfl
    · refine ⟨a₃, ?_⟩
      have h1 : a₁ = 0 := hkill 0 (by decide)
      have h2 : a₂ = 0 := hkill 1 (by decide)
      rw [h1, h2, zero_smul, zero_smul, zero_add, zero_add]; rfl
  -- Every s ∈ Stab fixes χ_shift 0, 1, 2 (since Stab is normal!), so s acts diagonally on e₁, e₂, e₃!
  have hStab_diag : ∀ s : Stab, ∃ d₁ d₂ d₃ : (ZMod r)ˣ,
      s.1.1 e₁ = (d₁ : ZMod r) • e₁ ∧ s.1.1 e₂ = (d₂ : ZMod r) • e₂ ∧ s.1.1 e₃ = (d₃ : ZMod r) • e₃ := by
    intro s
    have h1 : ∀ a : A, a.1.1 (s.1.1 e₁) = χ_shift 0 a • s.1.1 e₁ := fun a => by
      have ha' : s.1⁻¹ * a.1 * s.1 ∈ A := by simpa using hA_norm.conj_mem a.1 a.2 s.1⁻¹
      have h := congrArg s.1.1 (he_eig 0 ⟨_, ha'⟩)
      change s.1.1 (s.1.1⁻¹ (a.1.1 (s.1.1 e₁))) = s.1.1 (χ ⟨_, ha'⟩ • e₁) at h
      rw [show s.1.1 (s.1.1⁻¹ (a.1.1 (s.1.1 e₁))) = a.1.1 (s.1.1 e₁) from LinearEquiv.apply_symm_apply s.1.1 _,
        map_smul, (hStab_iff s.1).mp s.2 a] at h; exact h
    have h2 : ∀ a : A, a.1.1 (s.1.1 e₂) = χ_shift 1 a • s.1.1 e₂ := fun a => by
      have hs' : σ⁻¹ * s.1 * σ ∈ Stab := by simpa using hStab_norm.conj_mem s.1 s.2 σ⁻¹
      have ha' : s.1⁻¹ * a.1 * s.1 ∈ A := by simpa using hA_norm.conj_mem a.1 a.2 s.1⁻¹
      have h := congrArg s.1.1 (he_eig 1 ⟨_, ha'⟩)
      change s.1.1 (s.1.1⁻¹ (a.1.1 (s.1.1 e₂))) = s.1.1 (χ_shift 1 ⟨_, ha'⟩ • e₂) at h
      rw [show s.1.1 (s.1.1⁻¹ (a.1.1 (s.1.1 e₂))) = a.1.1 (s.1.1 e₂) from LinearEquiv.apply_symm_apply s.1.1 _,
        map_smul] at h
      have hχeq : χ_shift 1 ⟨_, ha'⟩ = χ_shift 1 a := by
        have hst := (hStab_iff _).mp hs' ⟨σ⁻¹ * a.1 * σ, by simpa using hA_norm.conj_mem a.1 a.2 σ⁻¹⟩
        dsimp only [χ_shift]; rw [← hst]; exact congrArg χ (Subtype.ext (by group))
      rw [hχeq] at h; exact h
    have h3 : ∀ a : A, a.1.1 (s.1.1 e₃) = χ_shift 2 a • s.1.1 e₃ := fun a => by
      have hs' : (σ * σ)⁻¹ * s.1 * (σ * σ) ∈ Stab := by simpa using hStab_norm.conj_mem s.1 s.2 (σ * σ)⁻¹
      have ha' : s.1⁻¹ * a.1 * s.1 ∈ A := by simpa using hA_norm.conj_mem a.1 a.2 s.1⁻¹
      have h := congrArg s.1.1 (he_eig 2 ⟨_, ha'⟩)
      change s.1.1 (s.1.1⁻¹ (a.1.1 (s.1.1 e₃))) = s.1.1 (χ_shift 2 ⟨_, ha'⟩ • e₃) at h
      rw [show s.1.1 (s.1.1⁻¹ (a.1.1 (s.1.1 e₃))) = a.1.1 (s.1.1 e₃) from LinearEquiv.apply_symm_apply s.1.1 _,
        map_smul] at h
      have hχeq : χ_shift 2 ⟨_, ha'⟩ = χ_shift 2 a := by
        have hst := (hStab_iff _).mp hs' ⟨(σ * σ)⁻¹ * a.1 * (σ * σ), by simpa using hA_norm.conj_mem a.1 a.2 (σ * σ)⁻¹⟩
        dsimp only [χ_shift]; rw [← hst]; exact congrArg χ (Subtype.ext (by group))
      rw [hχeq] at h; exact h
    obtain ⟨c₁, hc₁⟩ := heig_1D 0 (s.1.1 e₁) h1
    obtain ⟨c₂, hc₂⟩ := heig_1D 1 (s.1.1 e₂) h2
    obtain ⟨c₃, hc₃⟩ := heig_1D 2 (s.1.1 e₃) h3
    have hc₁0 : c₁ ≠ 0 := fun h => hu₀0 (s.1.1.injective (by rw [hc₁, h, zero_smul, map_zero]))
    have hc₂0 : c₂ ≠ 0 := fun h => hu₀0 (σ.1.injective (s.1.1.injective (by rw [hc₂, h, zero_smul, map_zero, map_zero])))
    have hc₃0 : c₃ ≠ 0 := fun h => hu₀0 (σ.1.injective (σ.1.injective (s.1.1.injective (by rw [hc₃, h, zero_smul, map_zero, map_zero, map_zero]))))
    exact ⟨Units.mk0 c₁ hc₁0, Units.mk0 c₂ hc₂0, Units.mk0 c₃ hc₃0, hc₁, hc₂, hc₃⟩
  -- σ maps e₁ ↦ e₂, e₂ ↦ e₃, e₃ = σ² e₁ ↦ σ³ e₁ = d₁(σ³) • e₁!
  obtain ⟨d₃, _, _, hd₃, _, _⟩ := hStab_diag ⟨σ ^ 3, hσ3⟩
  have hσe₃ : σ.1 e₃ = (d₃ : ZMod r) • e₁ := by
    change σ.1 (σ.1 (σ.1 e₁)) = _
    have : (σ ^ 3).1 e₁ = σ.1 (σ.1 (σ.1 e₁)) := by
      rw [pow_succ, pow_succ, pow_one]; rfl
    rw [← this]; exact hd₃
  exact ⟨Stab, σ, e₁, e₂, e₃, hσ, hσ3, hcos3, huniq, hspan_all, hStab_diag,
    ⟨1, 1, d₃, by simp [e₁, e₂], by simp [e₂, e₃], hσe₃⟩⟩

/-- Monomial case for a `3`-group `Q` on `dim E = 3` (`r % 3 = 1`). -/
lemma three_pgroup_dim3_monomial (hr3 : r % 3 = 1)
    (Q : Subgroup (E ≃ₗ[ZMod r] E)) (hQp : IsPGroup 3 Q) (hdim : Module.finrank (ZMod r) E = 3)
    (hQ_irred : ∀ M : Submodule (ZMod r) E, (∀ q ∈ Q, ∀ x ∈ M, q x ∈ M) → M = ⊥ ∨ M = ⊤)
    (A : Subgroup Q) (hA_norm : A.Normal)
    (hA_self : ∀ q : Q, (∀ a ∈ A, q * a = a * q) → q ∈ A)
    (U₀ : Submodule (ZMod r) E) (hU₀inv : ∀ a ∈ A, ∀ x ∈ U₀, a.1 x ∈ U₀)
    (hU₀ne : U₀ ≠ ⊥) (hU₀top : U₀ ≠ ⊤) (w : E) :
    Nat.card (Bad Q w) ≤ (3 * r ^ 2 - 3 * r + 1) + (r - 1) * (3 ^ (r - 1).factorization 3) ^ 2 := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod r] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod r] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype Q := Fintype.ofFinite Q
  have hr1 : 1 ≤ r := (Fact.out : r.Prime).one_le
  have hr4 : 4 ≤ r := by have := (Fact.out : r.Prime).two_le; omega
  obtain ⟨Stab, σ, e₁, e₂, e₃, hσ, hσ3, hcos3, huniq, hspan_all, hStab_diag, c₁, c₂, c₃, hσ1, hσ2, hσ3e⟩ :=
    monomial_split_dim3 hr3 Q hQp hdim hQ_irred A hA_norm hA_self U₀ hU₀inv hU₀ne hU₀top
  -- Clean diagonal homomorphisms χ₁, χ₂, χ₃ : Stab →* (ZMod r)ˣ
  have he₁0 : e₁ ≠ 0 := fun h => by
    have := huniq 1 0 0 0 0 0 (by simp [h]); exact one_ne_zero this.1
  have he₂0 : e₂ ≠ 0 := fun h => by
    have := huniq 0 1 0 0 0 0 (by simp [h]); exact one_ne_zero this.2.1
  have he₃0 : e₃ ≠ 0 := fun h => by
    have := huniq 0 0 1 0 0 0 (by simp [h]); exact one_ne_zero this.2.2
  let χ₁ : Stab →* (ZMod r)ˣ :=
    { toFun := fun s => Classical.choose (hStab_diag s)
      map_one' := by
        obtain ⟨_, _, hd₁, _, _⟩ := Classical.choose_spec (hStab_diag (1 : Stab))
        apply Units.ext; rw [Units.val_one]
        exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, ← hd₁]; exact sub_self _)).resolve_right he₁0)
      map_mul' := fun a b => by
        obtain ⟨_, _, hda₁, _, _⟩ := Classical.choose_spec (hStab_diag a)
        obtain ⟨_, _, hdb₁, _, _⟩ := Classical.choose_spec (hStab_diag b)
        obtain ⟨_, _, hdab₁, _, _⟩ := Classical.choose_spec (hStab_diag (a * b))
        let ca : (ZMod r)ˣ := Classical.choose (hStab_diag a)
        let cb : (ZMod r)ˣ := Classical.choose (hStab_diag b)
        let cab : (ZMod r)ˣ := Classical.choose (hStab_diag (a * b))
        have hmul : (a * b).1.1 e₁ = ((ca : ZMod r) * (cb : ZMod r)) • e₁ := by
          change a.1.1 (b.1.1 e₁) = _; rw [hdb₁, map_smul, hda₁, smul_smul, mul_comm]
        apply Units.ext; rw [Units.val_mul]
        exact sub_eq_zero.mp ((smul_eq_zero.mp (by
          show ((cab : ZMod r) - (ca : ZMod r) * (cb : ZMod r)) • e₁ = 0
          rw [sub_smul, ← hdab₁, ← hmul, sub_self])).resolve_right he₁0) }
  let χ₂ : Stab →* (ZMod r)ˣ :=
    { toFun := fun s => Classical.choose (Classical.choose_spec (hStab_diag s))
      map_one' := by
        obtain ⟨_, _, hd₂, _⟩ := Classical.choose_spec (Classical.choose_spec (hStab_diag (1 : Stab)))
        apply Units.ext; rw [Units.val_one]
        exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, ← hd₂]; exact sub_self _)).resolve_right he₂0)
      map_mul' := fun a b => by
        obtain ⟨_, _, hda₂, _⟩ := Classical.choose_spec (Classical.choose_spec (hStab_diag a))
        obtain ⟨_, _, hdb₂, _⟩ := Classical.choose_spec (Classical.choose_spec (hStab_diag b))
        obtain ⟨_, _, hdab₂, _⟩ := Classical.choose_spec (Classical.choose_spec (hStab_diag (a * b)))
        let ca : (ZMod r)ˣ := Classical.choose (Classical.choose_spec (hStab_diag a))
        let cb : (ZMod r)ˣ := Classical.choose (Classical.choose_spec (hStab_diag b))
        let cab : (ZMod r)ˣ := Classical.choose (Classical.choose_spec (hStab_diag (a * b)))
        have hmul : (a * b).1.1 e₂ = ((ca : ZMod r) * (cb : ZMod r)) • e₂ := by
          change a.1.1 (b.1.1 e₂) = _; rw [hdb₂, map_smul, hda₂, smul_smul, mul_comm]
        apply Units.ext; rw [Units.val_mul]
        exact sub_eq_zero.mp ((smul_eq_zero.mp (by
          show ((cab : ZMod r) - (ca : ZMod r) * (cb : ZMod r)) • e₂ = 0
          rw [sub_smul, ← hdab₂, ← hmul, sub_self])).resolve_right he₂0) }
  let χ₃ : Stab →* (ZMod r)ˣ :=
    { toFun := fun s => Classical.choose (Classical.choose_spec (Classical.choose_spec (hStab_diag s)))
      map_one' := by
        have hd₃ := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hStab_diag (1 : Stab))))).2.2
        apply Units.ext; rw [Units.val_one]
        exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, ← hd₃]; exact sub_self _)).resolve_right he₃0)
      map_mul' := fun a b => by
        have hda₃ := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hStab_diag a)))).2.2
        have hdb₃ := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hStab_diag b)))).2.2
        have hdab₃ := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hStab_diag (a * b))))).2.2
        let ca : (ZMod r)ˣ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hStab_diag a)))
        let cb : (ZMod r)ˣ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hStab_diag b)))
        let cab : (ZMod r)ˣ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hStab_diag (a * b))))
        have hmul : (a * b).1.1 e₃ = ((ca : ZMod r) * (cb : ZMod r)) • e₃ := by
          change a.1.1 (b.1.1 e₃) = _; rw [hdb₃, map_smul, hda₃, smul_smul, mul_comm]
        apply Units.ext; rw [Units.val_mul]
        exact sub_eq_zero.mp ((smul_eq_zero.mp (by
          show ((cab : ZMod r) - (ca : ZMod r) * (cb : ZMod r)) • e₃ = 0
          rw [sub_smul, ← hdab₃, ← hmul, sub_self])).resolve_right he₃0) }
  have hχ₁_ap : ∀ s : Stab, s.1.1 e₁ = (χ₁ s : ZMod r) • e₁ := fun s =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hStab_diag s)))).1
  have hχ₂_ap : ∀ s : Stab, s.1.1 e₂ = (χ₂ s : ZMod r) • e₂ := fun s =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hStab_diag s)))).2.1
  have hχ₃_ap : ∀ s : Stab, s.1.1 e₃ = (χ₃ s : ZMod r) • e₃ := fun s =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hStab_diag s)))).2.2
  have hStab_ext : ∀ a b : Stab, χ₁ a = χ₁ b → χ₂ a = χ₂ b → χ₃ a = χ₃ b → a = b := by
    intro a b h1 h2 h3; apply Subtype.ext; apply Subtype.ext; ext x
    obtain ⟨α, β, γ, rfl⟩ := hspan_all x
    simp only [map_add, map_smul, hχ₁_ap, hχ₂_ap, hχ₃_ap, h1, h2, h3]
  -- Define S = {a•e₁ + b•e₂ + c•e₃ | a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0}
  let Sfin : Finset E := Finset.univ.filter (fun x : E => ∃ a b c : ZMod r, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ x = a • e₁ + b • e₂ + c • e₃)
  have hSfin_card : Sfin.card = (r - 1) ^ 3 := by
    let f : {a : ZMod r // a ≠ 0} × {b : ZMod r // b ≠ 0} × {c : ZMod r // c ≠ 0} → E :=
      fun ⟨a, b, c⟩ => a.1 • e₁ + b.1 • e₂ + c.1 • e₃
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨a₁, _⟩, ⟨b₁, _⟩, ⟨c₁, _⟩⟩ ⟨⟨a₂, _⟩, ⟨b₂, _⟩, ⟨c₂, _⟩⟩ h
      obtain ⟨h1, h2, h3⟩ := huniq _ _ _ _ _ _ h
      subst h1; subst h2; subst h3; rfl
    have heq : Sfin = Finset.univ.image f := by
      ext x; simp only [Sfin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨a, b, c, ha, hb, hc, rfl⟩; exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩, rfl⟩
      · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩, rfl⟩; exact ⟨a, b, c, ha, hb, hc, rfl⟩
    rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_prod, card_ne_zero_eq, ZMod.card]; ring
  have hStab_free : ∀ s ∈ Stab, ∀ x ∈ Sfin, s.1 x = x → s = 1 := by
    intro s hs x hx hfix
    obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := (Finset.mem_filter.mp hx).2
    rw [map_add, map_add, map_smul, map_smul, map_smul,
      hχ₁_ap ⟨s, hs⟩, hχ₂_ap ⟨s, hs⟩, hχ₃_ap ⟨s, hs⟩, smul_smul, smul_smul, smul_smul] at hfix
    obtain ⟨h1, h2, h3⟩ := huniq _ _ _ _ _ _ hfix
    have hd1 : χ₁ ⟨s, hs⟩ = 1 := Units.ext (mul_left_cancel₀ ha (h1.trans (mul_one a).symm))
    have hd2 : χ₂ ⟨s, hs⟩ = 1 := Units.ext (mul_left_cancel₀ hb (h2.trans (mul_one b).symm))
    have hd3 : χ₃ ⟨s, hs⟩ = 1 := Units.ext (mul_left_cancel₀ hc (h3.trans (mul_one c).symm))
    exact congrArg Subtype.val (hStab_ext ⟨s, hs⟩ 1 (hd1.trans (map_one χ₁).symm)
      (hd2.trans (map_one χ₂).symm) (hd3.trans (map_one χ₃).symm))
  -- Elements I of the coset Stab * σ that fix a point in Sfin
  let I : Finset Q := Finset.univ.filter (fun q : Q => q * σ⁻¹ ∈ Stab ∧ ∃ x ∈ Sfin, q.1 x = x)
  -- For any q ∈ I, q(e₁) = d₁•e₂, q(e₂) = d₂•e₃, q(e₃) = d₃•e₁ with d₁*d₂*d₃ = 1, and |Fix_S(q)| ≤ r - 1!
  have hI_fix_le : ∀ q ∈ I, (Sfin.filter (fun x : E => q.1 x = x)).card ≤ r - 1 := by
    intro q hq
    obtain ⟨hq_cos, _⟩ := (Finset.mem_filter.mp hq).2
    let s : Stab := ⟨q * σ⁻¹, hq_cos⟩
    have hq_eq : q = s.1 * σ := by change q = q * σ⁻¹ * σ; group
    have hqe₁ : q.1 e₁ = ((c₁ : ZMod r) * χ₂ s) • e₂ := by
      rw [hq_eq]; change s.1.1 (σ.1 e₁) = _; rw [hσ1, map_smul, hχ₂_ap s, smul_smul]
    have hqe₂ : q.1 e₂ = ((c₂ : ZMod r) * χ₃ s) • e₃ := by
      rw [hq_eq]; change s.1.1 (σ.1 e₂) = _; rw [hσ2, map_smul, hχ₃_ap s, smul_smul]
    have hqe₃ : q.1 e₃ = ((c₃ : ZMod r) * χ₁ s) • e₁ := by
      rw [hq_eq]; change s.1.1 (σ.1 e₃) = _; rw [hσ3e, map_smul, hχ₁_ap s, smul_smul]
    let g : {a : ZMod r // a ≠ 0} → E := fun a =>
      a.1 • e₁ + (a.1 * ((c₁ : ZMod r) * χ₂ s)) • e₂ + (a.1 * ((c₁ : ZMod r) * χ₂ s) * ((c₂ : ZMod r) * χ₃ s)) • e₃
    have hsub : Sfin.filter (fun x : E => q.1 x = x) ⊆ Finset.univ.image g := by
      intro x hx
      obtain ⟨hxS, hqx⟩ := Finset.mem_filter.mp hx
      obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := (Finset.mem_filter.mp hxS).2
      rw [map_add, map_add, map_smul, map_smul, map_smul, hqe₁, hqe₂, hqe₃,
        smul_smul, smul_smul, smul_smul] at hqx
      have hre : (a * ((c₁ : ZMod r) * χ₂ s)) • e₂ + (b * ((c₂ : ZMod r) * χ₃ s)) • e₃ +
          (c * ((c₃ : ZMod r) * χ₁ s)) • e₁ =
          (c * ((c₃ : ZMod r) * χ₁ s)) • e₁ + (a * ((c₁ : ZMod r) * χ₂ s)) • e₂ +
          (b * ((c₂ : ZMod r) * χ₃ s)) • e₃ := by abel
      rw [hre] at hqx
      obtain ⟨_, hb_eq, hc_eq⟩ := huniq _ _ _ _ _ _ hqx
      refine Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, ?_⟩
      simp only [g, hb_eq, hc_eq]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by
      rw [Finset.card_univ, card_ne_zero_eq, ZMod.card]))
  -- Bound I.card ≤ (3 ^ (r - 1).factorization 3) ^ 2!
  have hI_card_le : I.card ≤ (3 ^ (r - 1).factorization 3) ^ 2 := by
    let P3 : Subgroup (ZMod r)ˣ :=
      { carrier := {u : (ZMod r)ˣ | ∃ k : ℕ, u ^ (3 ^ k) = 1}
        one_mem' := ⟨0, one_pow _⟩
        mul_mem' := fun {a b} ⟨ka, ha⟩ ⟨kb, hb⟩ => ⟨max ka kb, by
          rw [mul_pow]
          have h1 : a ^ (3 ^ max ka kb) = 1 := by
            obtain ⟨t, ht⟩ := Nat.pow_dvd_pow 3 (le_max_left ka kb)
            rw [ht, pow_mul, ha, one_pow]
          have h2 : b ^ (3 ^ max ka kb) = 1 := by
            obtain ⟨t, ht⟩ := Nat.pow_dvd_pow 3 (le_max_right ka kb)
            rw [ht, pow_mul, hb, one_pow]
          rw [h1, h2, mul_one]⟩
        inv_mem' := fun {a} ⟨k, ha⟩ => ⟨k, by rw [inv_pow, ha, inv_one]⟩ }
    have hP3_p : IsPGroup 3 P3 := fun u => by
      obtain ⟨k, hk⟩ := u.2; exact ⟨k, Subtype.ext hk⟩
    have hP3_le : Fintype.card P3 ≤ 3 ^ (r - 1).factorization 3 := by
      obtain ⟨t, ht⟩ := hP3_p.exists_card_eq
      have hdvd : 3 ^ t ∣ r - 1 := by
        have h1 : Nat.card P3 ∣ Nat.card (ZMod r)ˣ := Subgroup.card_subgroup_dvd_card P3
        rw [ht, Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card] at h1; exact h1
      have hle : t ≤ (r - 1).factorization 3 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mp hdvd
      rw [← Nat.card_eq_fintype_card, ht]
      exact Nat.pow_le_pow_right (by norm_num) hle
    have hχ_in_P3 : ∀ (f : Stab →* (ZMod r)ˣ) (s : Stab), f s ∈ P3 := fun f s => by
      obtain ⟨k, hk⟩ := (hQp.to_subgroup Stab) s
      exact ⟨k, by rw [← map_pow, hk, map_one]⟩
    -- Actually prove directly for q ∈ I: (c₁*c₂*c₃) * (χ₁ s * χ₂ s * χ₃ s) = 1!
    have hdet : ∀ q : Q, ∀ hq : q ∈ I,
        let s : Stab := ⟨q * σ⁻¹, (Finset.mem_filter.mp hq).2.1⟩
        c₁ * c₂ * c₃ * (χ₁ s * χ₂ s * χ₃ s) = 1 := by
      intro q hq s
      obtain ⟨_, x, hxS, hqx⟩ := (Finset.mem_filter.mp hq).2
      obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := (Finset.mem_filter.mp hxS).2
      have hq_eq : q = s.1 * σ := by change q = q * σ⁻¹ * σ; group
      have hqe₁ : q.1 e₁ = ((c₁ : ZMod r) * χ₂ s) • e₂ := by
        rw [hq_eq]; change s.1.1 (σ.1 e₁) = _; rw [hσ1, map_smul, hχ₂_ap s, smul_smul]
      have hqe₂ : q.1 e₂ = ((c₂ : ZMod r) * χ₃ s) • e₃ := by
        rw [hq_eq]; change s.1.1 (σ.1 e₂) = _; rw [hσ2, map_smul, hχ₃_ap s, smul_smul]
      have hqe₃ : q.1 e₃ = ((c₃ : ZMod r) * χ₁ s) • e₁ := by
        rw [hq_eq]; change s.1.1 (σ.1 e₃) = _; rw [hσ3e, map_smul, hχ₁_ap s, smul_smul]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hqe₁, hqe₂, hqe₃,
        smul_smul, smul_smul, smul_smul] at hqx
      have hre : (a * ((c₁ : ZMod r) * χ₂ s)) • e₂ + (b * ((c₂ : ZMod r) * χ₃ s)) • e₃ +
          (c * ((c₃ : ZMod r) * χ₁ s)) • e₁ =
          (c * ((c₃ : ZMod r) * χ₁ s)) • e₁ + (a * ((c₁ : ZMod r) * χ₂ s)) • e₂ +
          (b * ((c₂ : ZMod r) * χ₃ s)) • e₃ := by abel
      rw [hre] at hqx
      obtain ⟨h1, h2, h3⟩ := huniq _ _ _ _ _ _ hqx
      have hprod : a * ((c₁ : ZMod r) * c₂ * c₃ * (χ₁ s * χ₂ s * χ₃ s)) = a := by
        calc a * ((c₁ : ZMod r) * c₂ * c₃ * (χ₁ s * χ₂ s * χ₃ s))
            = (a * ((c₁ : ZMod r) * χ₂ s)) * ((c₂ : ZMod r) * χ₃ s) * ((c₃ : ZMod r) * χ₁ s) := by ring
          _ = b * ((c₂ : ZMod r) * χ₃ s) * ((c₃ : ZMod r) * χ₁ s) := by rw [h2]
          _ = c * ((c₃ : ZMod r) * χ₁ s) := by rw [h3]
          _ = a := h1
      apply Units.ext
      simpa only [Units.val_mul, Units.val_one] using mul_left_cancel₀ ha (hprod.trans (mul_one a).symm)
    let emb : I → P3 × P3 := fun q =>
      let s : Stab := ⟨q.1 * σ⁻¹, (Finset.mem_filter.mp q.2).2.1⟩
      (⟨χ₁ s, hχ_in_P3 χ₁ s⟩, ⟨χ₂ s, hχ_in_P3 χ₂ s⟩)
    have hemb_inj : Function.Injective emb := by
      intro q₁ q₂ h
      let s₁ : Stab := ⟨q₁.1 * σ⁻¹, (Finset.mem_filter.mp q₁.2).2.1⟩
      let s₂ : Stab := ⟨q₂.1 * σ⁻¹, (Finset.mem_filter.mp q₂.2).2.1⟩
      have h1 : χ₁ s₁ = χ₁ s₂ := congrArg (fun p : P3 × P3 => p.1.1) h
      have h2 : χ₂ s₁ = χ₂ s₂ := congrArg (fun p : P3 × P3 => p.2.1) h
      have hdet1 := hdet q₁.1 q₁.2
      have hdet2 := hdet q₂.1 q₂.2
      have h3 : χ₃ s₁ = χ₃ s₂ := by
        have hmul_eq : (c₁ * c₂ * c₃ * (χ₁ s₁ * χ₂ s₁)) * χ₃ s₁ =
            (c₁ * c₂ * c₃ * (χ₁ s₁ * χ₂ s₁)) * χ₃ s₂ := by
          rw [mul_assoc, hdet1, h1, h2, mul_assoc, hdet2]
        exact mul_left_cancel hmul_eq
      have hs_eq : s₁ = s₂ := hStab_ext s₁ s₂ h1 h2 h3
      have hq_eq : q₁.1 * σ⁻¹ = q₂.1 * σ⁻¹ := congrArg Subtype.val hs_eq
      exact Subtype.ext (mul_right_cancel hq_eq)
    calc I.card = I.attach.card := (Finset.card_attach).symm
      _ = (I.attach.image (fun q => emb q)).card := (Finset.card_image_of_injective _ hemb_inj).symm
      _ ≤ Fintype.card (P3 × P3) := Finset.card_le_univ _
      _ = Fintype.card P3 * Fintype.card P3 := Fintype.card_prod _ _
      _ ≤ (3 ^ (r - 1).factorization 3) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hP3_le hP3_le
  -- Every x ∈ Bad Q w is either ∉ Sfin or in ⋃_{q ∈ I} Fix_S(q)!
  have hBad_sub : Finset.univ.filter (fun x : E => x ∈ Bad Q w) ⊆
      (Finset.univ \ Sfin) ∪ I.biUnion (fun q => Sfin.filter (fun x : E => q.1 x = x)) := by
    intro x hx
    have hxB : x ∈ Bad Q w := (Finset.mem_filter.mp hx).2
    by_cases hxS : x ∈ Sfin
    · apply Finset.mem_union_right
      have hnotreg : ¬ x ∈ Reg Q := fun h => hxB (reg_subset_good Q w h)
      have hex : ∃ u : Q, u ≠ 1 ∧ u.1 x = x := by
        by_contra hall; push Not at hall
        exact hnotreg fun u hu hux => by
          by_contra hu1; exact hall ⟨u, hu⟩ (fun h => hu1 (congrArg Subtype.val h)) hux
      obtain ⟨u, hu1, hux⟩ := hex
      rcases hcos3 u with hSt | hS | hSi
      · exact absurd (hStab_free u hSt x hxS hux) hu1
      · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, x, hxS, hux⟩,
          Finset.mem_filter.mpr ⟨hxS, hux⟩⟩
      · have hu_inv_fix : u⁻¹.1 x = x := by
          have := congrArg (fun y => (u.1⁻¹ : E ≃ₗ[ZMod r] E) y) hux
          simpa [LinearEquiv.symm_apply_apply] using this.symm
        exact Finset.mem_biUnion.mpr ⟨u⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSi, x, hxS, hu_inv_fix⟩,
          Finset.mem_filter.mpr ⟨hxS, hu_inv_fix⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxS⟩)
  have hcompl_card : (Finset.univ \ Sfin).card = 3 * r ^ 2 - 3 * r + 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, natCard_eq_pow_finrank_top (r := r) (E := E), hdim, hSfin_card]
    have hcube : (r - 1) ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left (Nat.sub_le r 1) 3
    have h3le : 3 * r ≤ 3 * r ^ 2 := by nlinarith
    zify [hr1, hcube, h3le]; ring
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc (Finset.univ.filter (fun x : E => x ∈ Bad Q w)).card
      ≤ ((Finset.univ \ Sfin) ∪ I.biUnion (fun q => Sfin.filter (fun x : E => q.1 x = x))).card :=
        Finset.card_le_card hBad_sub
    _ ≤ (Finset.univ \ Sfin).card + (I.biUnion (fun q => Sfin.filter (fun x : E => q.1 x = x))).card :=
        Finset.card_union_le _ _
    _ ≤ (3 * r ^ 2 - 3 * r + 1) + ∑ q ∈ I, (Sfin.filter (fun x : E => q.1 x = x)).card := by
        rw [hcompl_card]; exact Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ (3 * r ^ 2 - 3 * r + 1) + ∑ _q ∈ I, (r - 1) :=
        Nat.add_le_add_left (Finset.sum_le_sum fun q hq => hI_fix_le q hq) _
    _ = (3 * r ^ 2 - 3 * r + 1) + I.card * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (3 * r ^ 2 - 3 * r + 1) + (r - 1) * (3 ^ (r - 1).factorization 3) ^ 2 := by
        rw [mul_comm (r - 1)]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hI_card_le) _

/-- Complete bound on `Nat.card (Bad Q w)` for any `3`-group `Q` on `dim E = 3` (`r % 3 = 1`). -/
lemma three_pgroup_mod_one_bound (hr3 : r % 3 = 1)
    (Q : Subgroup (E ≃ₗ[ZMod r] E)) (hQp : IsPGroup 3 Q)
    (hdim : Module.finrank (ZMod r) E = 3) (w : E) :
    Nat.card (Bad Q w) ≤ (3 * r ^ 2 - 3 * r + 1) + (r - 1) * (3 ^ (r - 1).factorization 3) ^ 2 := by
  classical
  have h3r : 3 ≠ r := fun h => by omega
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod r] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod r] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype Q := Fintype.ofFinite Q
  by_cases hQbot : Q = ⊥
  · rw [hQbot, Bad, good_of_eq_bot, Set.compl_univ]; simp
  have hAb_case : (∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a) →
      Nat.card (Bad Q w) ≤ (3 * r ^ 2 - 3 * r + 1) + (r - 1) * (3 ^ (r - 1).factorization 3) ^ 2 := by
    intro hAb
    have hle1 : Nat.card (Bad Q w) ≤ 3 * r ^ 2 - 3 * r + 1 := by
      rcases abelian_dim3_bound h3r Q hQp hQbot hAb hdim w with ⟨_, h1⟩ | ⟨hndvd, _, _⟩ | ⟨hndvd, _, _, _⟩
      · exact h1
      · exfalso; exact hndvd (by omega)
      · exfalso; exact hndvd (by omega)
    omega
  by_cases hQ_irred : ∀ M : Submodule (ZMod r) E, (∀ q ∈ Q, ∀ x ∈ M, q x ∈ M) → M = ⊥ ∨ M = ⊤
  · obtain ⟨A, hA_norm, hA_ab, hA_self⟩ := exists_selfCentralizing_abelian_normal hQp
    by_cases hA_irred : ∀ M : Submodule (ZMod r) E, (∀ a ∈ A, ∀ x ∈ M, a.1 x ∈ M) → M = ⊥ ∨ M = ⊤
    · obtain ⟨d, hdvd, hQAp, hcard⟩ :=
        irred_abelian_normal_index_dvd Q hQp A hA_norm hA_ab hA_self hA_irred (by omega)
      obtain ⟨k, hk⟩ := hQAp.exists_card_eq
      have hd_le3 : d ≤ 3 := Nat.le_of_dvd (by omega) (hdim ▸ hdvd)
      by_cases hk0 : k = 0
      · rw [hk0, pow_zero] at hk
        have hsub : Subsingleton (Q ⧸ A) := Finite.card_le_one_iff_subsingleton.mp (by rw [hk])
        have hQA : ∀ q : Q, q ∈ A := fun q => (QuotientGroup.eq_one_iff q).mp (Subsingleton.elim _ 1)
        exact hAb_case fun a ha b hb => congrArg Subtype.val (hA_ab ⟨a, ha⟩ (hQA _) ⟨b, hb⟩ (hQA _))
      · have hd3 : d = 3 := by
          have h3le : 3 ≤ d := by
            rw [← hcard, hk]; exact Nat.le_of_dvd (pow_pos (by norm_num) k) (dvd_pow_self 3 hk0)
          omega
        exact (three_pgroup_dim3_semilinear hr3 Q hQp hdim A hA_norm hA_ab hA_self hA_irred
          (hd3 ▸ hcard) w).trans (Nat.le_add_right _ _)
    · push Not at hA_irred
      obtain ⟨U₀, hU₀inv, hU₀ne, hU₀top⟩ := hA_irred
      exact three_pgroup_dim3_monomial hr3 Q hQp hdim hQ_irred A hA_norm hA_self U₀ hU₀inv hU₀ne hU₀top w
  · -- Q is reducible: E = U ⊕ W with dim U, dim W ≤ 2 < 3 -> Q is abelian!
    push Not at hQ_irred
    obtain ⟨U, hUinv, hUne, hUtop⟩ := hQ_irred
    have hU_pos : 0 < Module.finrank (ZMod r) U := by
      by_contra h0; exact hUne (Submodule.finrank_eq_zero.mp (by omega))
    have hU_lt3 : Module.finrank (ZMod r) U < 3 := by
      have := hdim ▸ Submodule.finrank_le U
      by_contra hge; exact hUtop (Submodule.eq_top_of_finrank_eq (by omega))
    obtain ⟨W, hUW, hWinv⟩ := exists_invariant_compl Q (card_ne_zero_zmod h3r Q hQp) U hUinv
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hUW.codisjoint.eq_top, hUW.disjoint.eq_bot, finrank_top, finrank_bot, hdim] at hsum
    have hUab : ∀ a ∈ Q, ∀ b ∈ Q, ∀ x ∈ U, a (b x) = b (a x) := by
      have : Finite (U ≃ₗ[ZMod r] U) :=
        Finite.of_injective (fun f : U ≃ₗ[ZMod r] U => (f : U → U))
          (fun f g h => LinearEquiv.ext (congrFun h))
      let φ := restrictHom Q U hUinv
      have hab := pgroup_abelian_of_gt_finrank h3r φ.range
        (hQp.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective) (by omega) (by omega)
      intro a ha b hb x hx
      exact congrArg (fun f : U ≃ₗ[ZMod r] U => (f ⟨x, hx⟩).1)
        (hab (φ ⟨a, ha⟩) ⟨⟨a, ha⟩, rfl⟩ (φ ⟨b, hb⟩) ⟨⟨b, hb⟩, rfl⟩)
    have hWab : ∀ a ∈ Q, ∀ b ∈ Q, ∀ x ∈ W, a (b x) = b (a x) := by
      have : Finite (W ≃ₗ[ZMod r] W) :=
        Finite.of_injective (fun f : W ≃ₗ[ZMod r] W => (f : W → W))
          (fun f g h => LinearEquiv.ext (congrFun h))
      let φ := restrictHom Q W hWinv
      have hab := pgroup_abelian_of_gt_finrank h3r φ.range
        (hQp.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective) (by omega) (by omega)
      intro a ha b hb x hx
      exact congrArg (fun f : W ≃ₗ[ZMod r] W => (f ⟨x, hx⟩).1)
        (hab (φ ⟨a, ha⟩) ⟨⟨a, ha⟩, rfl⟩ (φ ⟨b, hb⟩) ⟨⟨b, hb⟩, rfl⟩)
    apply hAb_case
    intro a ha b hb; ext x
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (show x ∈ U ⊔ W by rw [hUW.codisjoint.eq_top]; trivial)
    simp only [LinearEquiv.mul_apply, map_add, hUab a ha b hb u hu, hWab a ha b hb v hv]

end NonAbelianBounds

section SolvableDim3R7

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {E : Type*} [AddCommGroup E] [Module (ZMod 7) E] [Finite E]

/-- Case 1 for `(dim E = 3, r = 7)`: `A ⊴ H` is abelian and acts irreducibly on `E`.
Then `|H| ∣ 2 * 27 * 19` and every `p`-subgroup `Q ≤ H` with `p ≠ 3, 7` acts freely on `E \ {0}`. -/
lemma r7_case_irred_abelian (hdim : Module.finrank (ZMod 7) E = 3)
    (H : Subgroup (E ≃ₗ[ZMod 7] E)) (A : Subgroup H) (hA_norm : A.Normal)
    (hA_ab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hA_irred : ∀ M : Submodule (ZMod 7) E, (∀ a ∈ A, ∀ x ∈ M, a.1.1 x ∈ M) → M = ⊥ ∨ M = ⊤) :
    Nat.card H ∣ 2 * 27 * 19 ∧
    ∀ {p : ℕ} [Fact p.Prime], p ≠ 7 → p ≠ 3 →
      ∀ Q : Subgroup (E ≃ₗ[ZMod 7] E), Q ≤ H → IsPGroup p Q → ∀ w : E, Nat.card (Bad Q w) ≤ 1 := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod 7] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod 7] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype H := Fintype.ofFinite H
  have hE_nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ZMod 7) (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  -- Build field K = (ZMod 7)[A] ⊆ End_{ZMod 7}(E)
  let Gen : Set (Module.End (ZMod 7) E) := (fun a : A => a.1.1.toLinearMap) '' Set.univ
  let K := Algebra.adjoin (ZMod 7) Gen
  have hcomm_A : ∀ f ∈ K, ∀ a ∈ A, f * a.1.toLinearMap = a.1.toLinearMap * f := by
    intro f hf a ha
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨b, _, rfl⟩; ext x
      exact congrArg (fun g : H => g.1 x) (hA_ab b.1 b.2 a ha)
    · intro c; ext x; simp [Algebra.algebraMap_eq_smul_one]
    · intro x y _ _ hx hy; rw [add_mul, mul_add, hx, hy]
    · intro x y _ _ hx hy; rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  have hK_comm : ∀ f ∈ K, ∀ g ∈ K, f * g = g * f := by
    intro f hf g hg
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨a, _, rfl⟩; exact hcomm_A f hf a.1 a.2
    · intro c; ext x; simp [Algebra.algebraMap_eq_smul_one]
    · intro x y _ _ hx hy; rw [mul_add, add_mul, hx, hy]
    · intro x y _ _ hx hy; rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
  have hK_inj : ∀ f : K, f ≠ 0 → Function.Injective f.1 := by
    intro f hf
    have hker_inv : ∀ a ∈ A, ∀ x ∈ LinearMap.ker f.1, a.1.1 x ∈ LinearMap.ker f.1 := by
      intro a ha x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have h1 := congrArg (fun φ : Module.End (ZMod 7) E => φ x) (hcomm_A f.1 f.2 a ha)
      change f.1 (a.1.1 x) = a.1.1 (f.1 x) at h1
      rw [h1, hx, map_zero]
    rcases hA_irred (LinearMap.ker f.1) hker_inv with hbot | htop
    · exact LinearMap.ker_eq_bot.mp hbot
    · exfalso; apply hf; apply Subtype.ext; ext x
      exact LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : x ∈ LinearMap.ker f.1)
  have : Finite K := Finite.of_injective (fun f : K => (f.1 : E → E))
    (fun a b h => Subtype.ext (LinearMap.ext (congrFun h)))
  let : Fintype K := Fintype.ofFinite K
  have hK_nt : Nontrivial K := ⟨⟨0, 1, fun h => hv₀ (by
    have h1 := congrArg (fun f : K => f.1 v₀) h; simpa using h1.symm)⟩⟩
  let ev : K →ₗ[ZMod 7] E :=
    { toFun := fun f => f.1 v₀
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hev_bij : Function.Bijective ev := by
    have hinj : Function.Injective ev := by
      rw [injective_iff_map_eq_zero]; intro f hf; by_contra hf0
      exact hv₀ (hK_inj f hf0 (hf.trans (map_zero f.1).symm))
    have hsurj : Function.Surjective ev := by
      have hinv : ∀ a ∈ A, ∀ x ∈ LinearMap.range ev, a.1.1 x ∈ LinearMap.range ev := by
        rintro a ha _ ⟨f, rfl⟩
        refine ⟨⟨a.1.toLinearMap * f.1, K.mul_mem (Algebra.subset_adjoin ⟨⟨a, ha⟩, Set.mem_univ _, rfl⟩) f.2⟩, rfl⟩
      rcases hA_irred (LinearMap.range ev) hinv with hbot | htop
      · exfalso; have : v₀ ∈ LinearMap.range ev := ⟨1, rfl⟩
        rw [hbot, Submodule.mem_bot] at this; exact hv₀ this
      · intro x; exact LinearMap.mem_range.mp (htop ▸ Submodule.mem_top)
    exact ⟨hinj, hsurj⟩
  have hconj_mem : ∀ h : H, ∀ f ∈ K, h.1.toLinearMap * f * h.1.symm.toLinearMap ∈ K := by
    intro h f hf
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨a, _, rfl⟩
      have hmem : h * a.1 * h⁻¹ ∈ A := hA_norm.conj_mem a.1 a.2 h
      have heq : h.1.toLinearMap * a.1.1.toLinearMap * h.1.symm.toLinearMap =
          (⟨h * a.1 * h⁻¹, hmem⟩ : A).1.1.toLinearMap := by ext x; rfl
      rw [heq]; exact Algebra.subset_adjoin ⟨⟨_, hmem⟩, Set.mem_univ _, rfl⟩
    · intro c
      have heq : h.1.toLinearMap * algebraMap (ZMod 7) (Module.End (ZMod 7) E) c * h.1.symm.toLinearMap =
          algebraMap (ZMod 7) (Module.End (ZMod 7) E) c := by
        ext x; simp [Algebra.algebraMap_eq_smul_one]
      rw [heq]; exact K.algebraMap_mem c
    · intro x y _ _ hx hy
      have heq : h.1.toLinearMap * (x + y) * h.1.symm.toLinearMap =
          h.1.toLinearMap * x * h.1.symm.toLinearMap + h.1.toLinearMap * y * h.1.symm.toLinearMap := by
        rw [mul_add, add_mul]
      rw [heq]; exact K.add_mem hx hy
    · intro x y _ _ hx hy
      have heq : h.1.toLinearMap * (x * y) * h.1.symm.toLinearMap =
          (h.1.toLinearMap * x * h.1.symm.toLinearMap) * (h.1.toLinearMap * y * h.1.symm.toLinearMap) := by
        ext z; simp
      rw [heq]; exact K.mul_mem hx hy
  let φ : H →* (K ≃ₐ[ZMod 7] K) :=
    { toFun := fun h =>
        { toFun := fun f => ⟨h.1.toLinearMap * f.1 * h.1.symm.toLinearMap, hconj_mem h f.1 f.2⟩
          invFun := fun f => ⟨h.1.symm.toLinearMap * f.1 * h.1.toLinearMap, by
            have heq : h.1.symm.toLinearMap * f.1 * h.1.toLinearMap =
                (h⁻¹).1.toLinearMap * f.1 * (h⁻¹).1.symm.toLinearMap := rfl
            rw [heq]; exact hconj_mem h⁻¹ f.1 f.2⟩
          left_inv := fun f => by apply Subtype.ext; ext x; simp
          right_inv := fun f => by apply Subtype.ext; ext x; simp
          map_mul' := fun f g => by apply Subtype.ext; ext x; simp
          map_add' := fun f g => by apply Subtype.ext; ext x; simp
          commutes' := fun c => by apply Subtype.ext; ext x; simp [Algebra.algebraMap_eq_smul_one] }
      map_one' := AlgEquiv.ext fun f => Subtype.ext (LinearMap.ext fun x => rfl)
      map_mul' := fun h₁ h₂ => AlgEquiv.ext fun f => Subtype.ext (LinearMap.ext fun x => rfl) }
  -- Turn K into a Field of size 7^3 = 343
  let instCommRingK : CommRing K :=
    { (inferInstance : Ring K) with mul_comm := fun f g => Subtype.ext (hK_comm f.1 f.2 g.1 g.2) }
  let : CommRing K := instCommRingK
  have hK_inv : ∀ f : K, f ≠ 0 → ∃ g : K, f * g = 1 := fun f hf => by
    have hbij : Function.Bijective (fun g : K => f * g) :=
      Finite.injective_iff_bijective.mp fun g₁ g₂ heq => by
        have h1 : f * (g₁ - g₂) = 0 := by rw [mul_sub, heq, sub_self]
        by_contra hne
        have h0 : (g₁ - g₂).1 v₀ = 0 := hK_inj f hf (by
          change (f * (g₁ - g₂)).1 v₀ = f.1 0
          rw [h1, map_zero]; rfl)
        exact hv₀ (hK_inj (g₁ - g₂) (sub_ne_zero.mpr hne) (h0.trans (map_zero _).symm))
    exact hbij.2 1
  let instFieldK : Field K :=
    { instCommRingK with
      inv := fun f => if h : f = 0 then 0 else Classical.choose (hK_inv f h)
      mul_inv_cancel := fun f hf => by simp only [dif_neg hf]; exact Classical.choose_spec (hK_inv f hf)
      inv_zero := by simp
      exists_pair_ne := ⟨0, 1, zero_ne_one⟩
      nnqsmul := _
      qsmul := _ }
  let : Field K := instFieldK
  have hcard_K : Fintype.card K = 343 := by
    have h1 := Fintype.card_of_bijective hev_bij
    rw [h1, ← Nat.card_eq_fintype_card, natCard_eq_pow_finrank_top (r := 7) (E := E), hdim]; norm_num
  -- ker φ embeds into Kˣ, and every h ∈ ker φ \ {1} acts freely on E \ {0}
  have hker_in_K : ∀ h ∈ φ.ker, h.1.toLinearMap ∈ K := by
    intro h hh
    obtain ⟨g, hg⟩ := hev_bij.2 (h.1 v₀)
    have heq : h.1.toLinearMap = g.1 := by
      ext x
      obtain ⟨f, rfl⟩ := hev_bij.2 x
      have hcomm : h.1.toLinearMap * f.1 = f.1 * h.1.toLinearMap := by
        have h1 : φ h f = f := by
          have : φ h = 1 := hh
          rw [this]; rfl
        have h2 := congrArg (fun k : K => k.1) h1
        change h.1.toLinearMap * f.1 * h.1.symm.toLinearMap = f.1 at h2
        ext y
        have h3 := congrArg (fun ψ : Module.End (ZMod 7) E => ψ (h.1 y)) h2
        simpa using h3
      have h4 := congrArg (fun ψ : Module.End (ZMod 7) E => ψ v₀) hcomm
      change h.1 (f.1 v₀) = f.1 (h.1 v₀) at h4
      change h.1 (f.1 v₀) = g.1 (f.1 v₀)
      rw [h4, ← hg]
      change (f * g).1 v₀ = (g * f).1 v₀
      rw [mul_comm]
    rw [heq]; exact g.2
  let ι : φ.ker →* Kˣ :=
    { toFun := fun h => Units.mk0 ⟨h.1.1.toLinearMap, hker_in_K h.1 h.2⟩ (by
        intro h0
        have := congrArg (fun f : K => f.1 v₀) h0
        exact hv₀ (h.1.1.injective (this.trans (map_zero _).symm)))
      map_one' := by apply Units.ext; apply Subtype.ext; ext x; rfl
      map_mul' := fun a b => by apply Units.ext; apply Subtype.ext; ext x; rfl }
  have hι_inj : Function.Injective ι := by
    intro a b hab
    apply Subtype.ext; apply Subtype.ext; ext x
    exact congrArg (fun u : Kˣ => u.1.1 x) hab
  have hker_dvd : Nat.card φ.ker ∣ 342 := by
    have h1 : Nat.card φ.ker = Nat.card ι.range :=
      Nat.card_congr (Equiv.ofBijective ι.rangeRestrict ⟨fun a b h => hι_inj (congrArg Subtype.val h),
        ι.rangeRestrict_surjective⟩)
    rw [h1]
    have h2 : Nat.card ι.range ∣ Nat.card Kˣ := Subgroup.card_subgroup_dvd_card ι.range
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units, hcard_K] at h2
    rwa [Nat.card_eq_fintype_card]
  have hker_free : ∀ h ∈ φ.ker, ∀ x : E, x ≠ 0 → h.1 x = x → h = 1 := by
    intro h hh x hx0 hfix
    obtain ⟨f, rfl⟩ := hev_bij.2 x
    have hf0 : f ≠ 0 := fun h0 => hx0 (by rw [h0]; rfl)
    let hk : K := ⟨h.1.toLinearMap, hker_in_K h hh⟩
    have hmul : (hk - 1) * f = 0 := by
      apply hev_bij.1
      change h.1 (f.1 v₀) - f.1 v₀ = 0
      exact sub_eq_zero.mpr hfix
    have hk1 : hk = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hf0)
    apply Subtype.ext; ext y
    exact congrArg (fun k : K => k.1 y) hk1
  -- Show |Gal(K / ZMod 7)| = 3
  have hcharK : CharP K 7 := charP_of_injective_algebraMap (algebraMap (ZMod 7) K).injective 7
  have hfix7 : ∀ x : K, x ^ 7 = x → ∃ c : ZMod 7, x = algebraMap (ZMod 7) K c := by
    let P : Polynomial K := Polynomial.X ^ 7 - Polynomial.X
    have hP0 : P ≠ 0 := by
      intro h; have hc := congrArg (fun p => p.coeff 7) h; simp [P, Polynomial.coeff_X] at hc
    have hdeg : P.natDegree ≤ 7 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (Polynomial.natDegree_X_pow_le 7)
          ((Polynomial.natDegree_X_le (R := K)).trans (by norm_num)))
    let R : Finset K := Finset.univ.filter (fun x : K => x ^ 7 = x)
    have hsub : ∀ x ∈ R, x ∈ P.roots := fun x hx => by
      rw [Polynomial.mem_roots hP0, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, (Finset.mem_filter.mp hx).2, sub_self]
    have hR_le : R.card ≤ 7 :=
      (Multiset.card_le_card ((Multiset.le_iff_subset R.nodup).mpr hsub)).trans
        ((Polynomial.card_roots' P).trans hdeg)
    let Img : Finset K := Finset.univ.image (algebraMap (ZMod 7) K)
    have hImg_sub : Img ⊆ R := by
      intro x hx; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← map_pow, ZMod.pow_card]⟩
    have hImg_card : Img.card = 7 := by
      rw [Finset.card_image_of_injective _ (algebraMap (ZMod 7) K).injective, Finset.card_univ, ZMod.card]
    have hEq : Img = R := Finset.eq_of_subset_of_card_le hImg_sub (by omega)
    intro x hx
    have hxR : x ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    rw [← hEq] at hxR
    obtain ⟨c, _, hcx⟩ := Finset.mem_image.mp hxR
    exact ⟨c, hcx.symm⟩
  have hGal_card : Nat.card (K ≃ₐ[ZMod 7] K) = 3 := by
    obtain ⟨ζ, hζ_gen⟩ := IsCyclic.exists_generator (α := Kˣ)
    have hcard_u : Fintype.card Kˣ = 342 := by rw [Fintype.card_units, hcard_K]
    have hζ343 : (ζ : K) ^ 343 = (ζ : K) := by
      have h1 : ζ ^ 342 = 1 := by rw [← hcard_u]; exact pow_card_eq_one
      calc (ζ : K) ^ 343 = (ζ : K) ^ 342 * (ζ : K) := pow_succ _ 342
        _ = (1 : K) * (ζ : K) := by rw [show (ζ : K) ^ 342 = ((ζ ^ 342 : Kˣ) : K) from rfl, h1]; rfl
        _ = (ζ : K) := one_mul _
    have hpow7_add : ∀ x y : K, (x + y) ^ 7 = x ^ 7 + y ^ 7 := fun x y => add_pow_char x y 7
    let z : K := ζ
    have hz7 : (z ^ 49) ^ 7 = z := by rw [← pow_mul]; exact hζ343
    have hc2_fix : (z + z ^ 7 + z ^ 49) ^ 7 = z + z ^ 7 + z ^ 49 := by
      rw [hpow7_add, hpow7_add, ← pow_mul, hz7]; ring
    have hc1_fix : (z * z ^ 7 + z ^ 7 * z ^ 49 + z ^ 49 * z) ^ 7 =
        z * z ^ 7 + z ^ 7 * z ^ 49 + z ^ 49 * z := by
      rw [hpow7_add, hpow7_add, mul_pow, mul_pow, mul_pow, ← pow_mul, hz7]; ring
    have hc0_fix : (z * z ^ 7 * z ^ 49) ^ 7 = z * z ^ 7 * z ^ 49 := by
      rw [mul_pow, mul_pow, ← pow_mul, hz7]; ring
    obtain ⟨c₂, hc₂⟩ := hfix7 _ hc2_fix
    obtain ⟨c₁, hc₁⟩ := hfix7 _ hc1_fix
    obtain ⟨c₀, hc₀⟩ := hfix7 _ hc0_fix
    have hroot : z ^ 3 - algebraMap (ZMod 7) K c₂ * z ^ 2 +
        algebraMap (ZMod 7) K c₁ * z - algebraMap (ZMod 7) K c₀ = 0 := by
      rw [← hc₂, ← hc₁, ← hc₀]; ring
    have hτ_roots : ∀ τ : K ≃ₐ[ZMod 7] K, τ z = z ∨ τ z = z ^ 7 ∨ τ z = z ^ 49 := by
      intro τ
      have h1 := congrArg τ hroot
      simp only [map_sub, map_add, map_mul, map_pow, map_zero, τ.commutes] at h1
      rw [← hc₂, ← hc₁, ← hc₀] at h1
      have hfac : (τ z - z) * ((τ z - z ^ 7) * (τ z - z ^ 49)) = 0 := by
        calc (τ z - z) * ((τ z - z ^ 7) * (τ z - z ^ 49))
            = τ z ^ 3 - (z + z ^ 7 + z ^ 49) * τ z ^ 2 +
              (z * z ^ 7 + z ^ 7 * z ^ 49 + z ^ 49 * z) * τ z - z * z ^ 7 * z ^ 49 := by ring
          _ = 0 := h1
      rcases mul_eq_zero.mp hfac with h | h
      · left; exact sub_eq_zero.mp h
      · rcases mul_eq_zero.mp h with h | h
        · right; left; exact sub_eq_zero.mp h
        · right; right; exact sub_eq_zero.mp h
    have hτ_inj : Function.Injective (fun τ : K ≃ₐ[ZMod 7] K => τ z) := by
      intro τ₁ τ₂ hEq
      dsimp only at hEq
      apply AlgEquiv.ext; intro x
      by_cases hx0 : x = 0
      · rw [hx0, map_zero, map_zero]
      · obtain ⟨k, hk⟩ := hζ_gen (Units.mk0 x hx0)
        have hxk : x = z ^ k := by
          have := congrArg Units.val hk; simpa [z] using this.symm
        rw [hxk, map_zpow₀, map_zpow₀, hEq]
    have hGal_fin : Finite (K ≃ₐ[ZMod 7] K) := Finite.of_injective _ hτ_inj
    let : Fintype (K ≃ₐ[ZMod 7] K) := Fintype.ofFinite _
    have hle3 : Nat.card (K ≃ₐ[ZMod 7] K) ≤ 3 := by
      rw [Nat.card_eq_fintype_card]
      have hsub : Finset.univ.image (fun τ : K ≃ₐ[ZMod 7] K => τ z) ⊆ {z, z ^ 7, z ^ 49} := by
        intro x hx; obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hx
        rcases hτ_roots τ with h | h | h <;> simp [h]
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hτ_inj, Finset.card_univ] at h1
      exact h1.trans (by
        calc ({z, z ^ 7, z ^ 49} : Finset K).card ≤ ({z ^ 7, z ^ 49} : Finset K).card + 1 := Finset.card_insert_le _ _
          _ ≤ (({z ^ 49} : Finset K).card + 1) + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 3 := by simp)
    -- Frobenius x ↦ x^7 has order 3 in Gal(K / ZMod 7)
    have hfrob_bij : Function.Bijective (fun x : K => x ^ 7) :=
      Finite.injective_iff_bijective.mp fun x y hxy => by
        have h0 : (x - y) ^ 7 = 0 := by
          rw [sub_pow_char, hxy, sub_self]
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)
    let frob : K ≃ₐ[ZMod 7] K :=
      { Equiv.ofBijective (fun x : K => x ^ 7) hfrob_bij with
        map_mul' := fun x y => mul_pow x y 7
        map_add' := fun x y => hpow7_add x y
        commutes' := fun c => by change (algebraMap (ZMod 7) K c) ^ 7 = _; rw [← map_pow, ZMod.pow_card] }
    have hfrob3 : frob ^ 3 = 1 := by
      apply AlgEquiv.ext; intro x
      have hx343 : x ^ 343 = x := by
        by_cases hx0 : x = 0
        · rw [hx0, zero_pow (by norm_num)]
        · have h1 : (Units.mk0 x hx0) ^ 342 = 1 := by rw [← hcard_u]; exact pow_card_eq_one
          calc x ^ 343 = x ^ 342 * x := pow_succ _ 342
            _ = 1 * x := by rw [show x ^ 342 = ((Units.mk0 x hx0 ^ 342 : Kˣ) : K) from rfl, h1]; rfl
            _ = x := one_mul _
      change ((x ^ 7) ^ 7) ^ 7 = x
      rw [← pow_mul, ← pow_mul]; exact hx343
    have hfrob_ne1 : frob ≠ 1 := by
      intro h
      have hz7eq : z ^ 7 = z := congrArg (fun τ : K ≃ₐ[ZMod 7] K => τ z) h
      obtain ⟨c, hc⟩ := hfix7 z hz7eq
      have hz6 : ζ ^ 6 = 1 := by
        apply Units.ext
        have hc0 : c ≠ 0 := fun h0 => ζ.ne_zero (by change z = 0; rw [hc, h0, map_zero])
        change z ^ 6 = 1
        rw [hc, ← map_pow]
        have : c ^ 6 = 1 := ZMod.pow_card_sub_one_eq_one hc0
        rw [this, map_one]
      have hord : orderOf ζ = 342 := by
        rw [← hcard_u, ← Nat.card_eq_fintype_card]; exact orderOf_eq_card_of_forall_mem_zpowers hζ_gen
      have hdvd : 342 ∣ 6 := hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hz6
      omega
    have hord3 : orderOf frob = 3 := by
      have hdvd : orderOf frob ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hfrob3
      rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
      · exfalso; exact hfrob_ne1 (orderOf_eq_one_iff.mp h1)
      · exact h3
    have h3dvd : 3 ∣ Nat.card (K ≃ₐ[ZMod 7] K) := by
      rw [← hord3, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
    have hpos : 0 < Nat.card (K ≃ₐ[ZMod 7] K) := Nat.card_pos
    have h3le : 3 ≤ Nat.card (K ≃ₐ[ZMod 7] K) := Nat.le_of_dvd hpos h3dvd
    omega
  have hrange_dvd : Nat.card φ.range ∣ 3 := by
    rw [← hGal_card]; exact Subgroup.card_subgroup_dvd_card φ.range
  have hH_card : Nat.card H = Nat.card φ.range * Nat.card φ.ker := by
    have h1 := Subgroup.index_mul_card φ.ker
    rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv] at h1
    exact h1.symm
  refine ⟨?_, ?_⟩
  · rw [hH_card]
    have hmul := mul_dvd_mul hrange_dvd hker_dvd
    simpa only [show 3 * 342 = 2 * 27 * 19 by norm_num] using hmul
  · intro p hp hp7 hp3 Q hQH hQp w
    -- Since p ≠ 3 and |φ.range| ∣ 3, Q maps trivially under φ, so Q ≤ φ.ker!
    let Qsub : Subgroup H := Q.subgroupOf H
    have hQsub_p : IsPGroup p Qsub := by
      have heq : Qsub ≃* Q := Subgroup.subgroupOfEquivOfLe hQH
      exact hQp.of_equiv heq.symm
    have hφQ : ∀ q ∈ Qsub, φ q = 1 := by
      intro q hq
      obtain ⟨m, hm⟩ := hQsub_p ⟨q, hq⟩
      have h1 : (φ q) ^ (p ^ m) = 1 := by rw [← map_pow, show q ^ p ^ m = 1 from congrArg Subtype.val hm, map_one]
      have h2 : (φ q) ^ 3 = 1 := by
        have h3 : (⟨φ q, ⟨q, rfl⟩⟩ : φ.range) ^ Nat.card φ.range = 1 := by
          rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
        obtain ⟨d, hd⟩ := hrange_dvd
        have h4 : (φ q) ^ Nat.card φ.range = 1 := congrArg Subtype.val h3
        rw [hd, pow_mul, h4, one_pow]
      have hcop : Nat.Coprime (p ^ m) 3 :=
        ((Nat.coprime_primes hp.out Nat.prime_three).mpr hp3).pow_left m
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop
        (orderOf_dvd_iff_pow_eq_one.mpr h1) (orderOf_dvd_iff_pow_eq_one.mpr h2))
    have hBad_sub : Bad Q w ⊆ {(0 : E)} := by
      intro x hx
      by_contra hx0
      apply hx
      apply reg_subset_good Q w
      intro u hu hfix
      have huH : ⟨u, hQH hu⟩ ∈ φ.ker := hφQ ⟨u, hQH hu⟩ hu
      exact congrArg Subtype.val (hker_free ⟨u, hQH hu⟩ huH x hx0 hfix)
    have hle := Nat.card_le_card_of_injective (fun x : Bad Q w => (⟨x.1, hBad_sub x.2⟩ : ({(0 : E)} : Set E)))
      (fun a b h => Subtype.ext (congrArg (fun z : ({(0 : E)} : Set E) => z.1) h))
    simpa using hle

/-- Step 1 of Case 2 for `(dim E = 3, r = 7)`: build 3 basis vectors `v : Fin 3 → E` whose lines
are permuted by `H` via `π : H →* Equiv.Perm (Fin 3)`, and deduce `Nat.card H ∣ 1296`. -/
lemma r7_imprimitive_basis (hdim : Module.finrank (ZMod 7) E = 3)
    (H : Subgroup (E ≃ₗ[ZMod 7] E))
    (hH_irred : ∀ M : Submodule (ZMod 7) E, (∀ h ∈ H, ∀ x ∈ M, h x ∈ M) → M = ⊥ ∨ M = ⊤)
    (A : Subgroup H) (hA_norm : A.Normal)
    (hA_not_scalar : ∃ a ∈ A, ∀ c : ZMod 7, ∃ x : E, a.1.1 x ≠ c • x)
    (U₀ : Submodule (ZMod 7) E) (hU₀inv : ∀ a ∈ A, ∀ x ∈ U₀, a.1.1 x ∈ U₀)
    (hU₀ne : U₀ ≠ ⊥) (hU₀top : U₀ ≠ ⊤) :
    ∃ (v : Fin 3 → E) (π : H →* Equiv.Perm (Fin 3)),
      LinearIndependent (ZMod 7) v ∧
      (∀ h : H, ∀ i : Fin 3, ∃ c : (ZMod 7)ˣ, h.1 (v i) = (c : ZMod 7) • v (π h i)) ∧
      Nat.card H ∣ 1296 := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod 7] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod 7] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype H := Fintype.ofFinite H
  let Asub : Subgroup (E ≃ₗ[ZMod 7] E) := A.map H.subtype
  obtain ⟨U₁, hU₁U₀, hU₁ne, hU₁invA, _⟩ := exists_irred_submodule Asub U₀ hU₀ne
    (by rintro _ ⟨a, ha, rfl⟩ x hx; exact hU₀inv a ha x hx)
  have hU₁_lt : Module.finrank (ZMod 7) U₁ < 3 := by
    have h1 := Submodule.finrank_mono hU₁U₀
    have h2 : Module.finrank (ZMod 7) U₀ < 3 := by
      have := hdim ▸ Submodule.finrank_le U₀
      by_contra hge; exact hU₀top (Submodule.eq_top_of_finrank_eq (by omega))
    omega
  have hU₁_pos : 0 < Module.finrank (ZMod 7) U₁ := by
    by_contra h0; exact hU₁ne (Submodule.finrank_eq_zero.mp (by omega))
  have hex1D : ∃ L : Submodule (ZMod 7) E, Module.finrank (ZMod 7) L = 1 ∧
      ∀ a ∈ A, ∀ x ∈ L, a.1.1 x ∈ L := by
    by_cases h1 : Module.finrank (ZMod 7) U₁ = 1
    · exact ⟨U₁, h1, fun a ha x hx => hU₁invA a.1 ⟨a, ha, rfl⟩ x hx⟩
    · have hU₁2 : Module.finrank (ZMod 7) U₁ = 2 := by omega
      have hnotH : ∃ h ∈ H, ∃ x ∈ U₁, h x ∉ U₁ := by
        by_contra hall; push Not at hall
        rcases hH_irred U₁ hall with hbot | htop
        · exact hU₁ne hbot
        · rw [htop, finrank_top] at hU₁2; omega
      obtain ⟨h, hh, x₀, hx₀, hnx₀⟩ := hnotH
      let U₂ : Submodule (ZMod 7) E := U₁.map h.toLinearMap
      have hU₂2 : Module.finrank (ZMod 7) U₂ = 2 := by
        have : Module.finrank (ZMod 7) U₂ = Module.finrank (ZMod 7) U₁ :=
          LinearEquiv.finrank_eq (h.submoduleMap U₁).symm
        omega
      have hU₂ne : U₁ ≠ U₂ := fun heq => hnx₀ (heq ▸ ⟨x₀, hx₀, rfl⟩)
      have hsup : U₁ ⊔ U₂ = ⊤ := by
        have hgt : 2 < Module.finrank (ZMod 7) (U₁ ⊔ U₂ : Submodule (ZMod 7) E) := by
          have hle := Submodule.finrank_mono (le_sup_left : U₁ ≤ U₁ ⊔ U₂)
          by_contra hng
          have heq1 : U₁ = U₁ ⊔ U₂ := Submodule.eq_of_le_of_finrank_eq le_sup_left (by omega)
          have hU₂le : U₂ ≤ U₁ := heq1.symm ▸ le_sup_right
          exact hU₂ne (Submodule.eq_of_le_of_finrank_eq hU₂le (by omega)).symm
        have hle3 : Module.finrank (ZMod 7) (U₁ ⊔ U₂ : Submodule (ZMod 7) E) ≤ 3 :=
          hdim ▸ Submodule.finrank_le _
        exact Submodule.eq_top_of_finrank_eq (by omega)
      have hdim_inf : Module.finrank (ZMod 7) (U₁ ⊓ U₂ : Submodule (ZMod 7) E) = 1 := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
        rw [hsup, finrank_top, hdim, hU₁2, hU₂2] at hsum; omega
      refine ⟨U₁ ⊓ U₂, hdim_inf, fun a ha x hx => ⟨hU₁invA a.1 ⟨a, ha, rfl⟩ x hx.1, ?_⟩⟩
      obtain ⟨y, hy, rfl⟩ := hx.2
      have ha' : (⟨h, hh⟩ : H)⁻¹ * a * ⟨h, hh⟩ ∈ A := by simpa using hA_norm.conj_mem a ha ⟨h, hh⟩⁻¹
      refine ⟨((⟨h, hh⟩ : H)⁻¹ * a * ⟨h, hh⟩).1 y, hU₁invA _ ⟨_, ha', rfl⟩ y hy, ?_⟩
      change h (h⁻¹ (a.1 (h y))) = a.1 (h y); exact h.apply_symm_apply _
  obtain ⟨L, hL1, hLinvA⟩ := hex1D
  have hL_nt : Nontrivial L := Module.nontrivial_of_finrank_pos (R := ZMod 7) (by omega)
  obtain ⟨⟨u₀, hu₀L⟩, hu₀0'⟩ := exists_ne (0 : L)
  have hu₀0 : u₀ ≠ 0 := fun h => hu₀0' (Subtype.ext h)
  have hLspan : Submodule.span (ZMod 7) ({(⟨u₀, hu₀L⟩ : L)} : Set L) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hL1, finrank_span_singleton hu₀0'])
  have hchar_ex : ∀ a : A, ∃ c : ZMod 7, a.1.1 u₀ = c • u₀ := fun a => by
    have hmem : (⟨a.1.1 u₀, hLinvA a.1 a.2 u₀ hu₀L⟩ : L) ∈ Submodule.span (ZMod 7) ({(⟨u₀, hu₀L⟩ : L)} : Set L) := by
      rw [hLspan]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  let χ : A → ZMod 7 := fun a => Classical.choose (hchar_ex a)
  have hχ : ∀ a : A, a.1.1 u₀ = χ a • u₀ := fun a => Classical.choose_spec (hchar_ex a)
  let Stab : Subgroup H :=
    { carrier := {h : H | ∀ a : A, χ ⟨h⁻¹ * a * h, by simpa using hA_norm.conj_mem a.1 a.2 h⁻¹⟩ = χ a}
      mul_mem' := fun {x y} hx hy a => by
        have hx' := hx a
        have hy' := hy ⟨x⁻¹ * a * x, by simpa using hA_norm.conj_mem a.1 a.2 x⁻¹⟩
        have heq : (⟨y⁻¹ * (x⁻¹ * a.1 * x) * y, by simpa using hA_norm.conj_mem _ (hA_norm.conj_mem a.1 a.2 x⁻¹) y⁻¹⟩ : A) =
            ⟨(x * y)⁻¹ * a.1 * (x * y), by simpa using hA_norm.conj_mem a.1 a.2 (x * y)⁻¹⟩ :=
          Subtype.ext (by group)
        rw [← heq, hy', hx']
      one_mem' := fun a => congrArg χ (Subtype.ext (by group))
      inv_mem' := fun {x} hx a => by
        have hx' := hx ⟨x * a * x⁻¹, hA_norm.conj_mem a.1 a.2 x⟩
        have heq : (⟨x⁻¹ * (x * a.1 * x⁻¹) * x, by simpa using hA_norm.conj_mem _ (hA_norm.conj_mem a.1 a.2 x) x⁻¹⟩ : A) = a :=
          Subtype.ext (by group)
        rw [heq] at hx'
        have heq2 : (⟨x⁻¹⁻¹ * a.1 * x⁻¹, by simpa using hA_norm.conj_mem a.1 a.2 x⁻¹⁻¹⟩ : A) =
            ⟨x * a.1 * x⁻¹, hA_norm.conj_mem a.1 a.2 x⟩ := Subtype.ext (by group)
        rw [heq2, ← hx'] }
  have hStab_ne : Stab ≠ ⊤ := by
    intro htop
    let Eχ : Submodule (ZMod 7) E :=
      { carrier := {x : E | ∀ a : A, a.1.1 x = χ a • x}
        add_mem' := fun {x y} hx hy a => by rw [map_add, hx a, hy a, smul_add]
        zero_mem' := fun a => by rw [map_zero, smul_zero]
        smul_mem' := fun c x hx a => by rw [map_smul, hx a, smul_comm] }
    have hEχ_inv : ∀ h ∈ H, ∀ x ∈ Eχ, h x ∈ Eχ := fun h hh x hx a => by
      have ha' : (⟨h, hh⟩ : H)⁻¹ * a * ⟨h, hh⟩ ∈ A := by simpa using hA_norm.conj_mem a.1 a.2 ⟨h, hh⟩⁻¹
      have h1 := congrArg h (hx ⟨_, ha'⟩)
      change h (h⁻¹ (a.1.1 (h x))) = h (χ ⟨_, ha'⟩ • x) at h1
      rw [show h (h⁻¹ (a.1.1 (h x))) = a.1.1 (h x) from h.apply_symm_apply _, map_smul] at h1
      have hst : (⟨h, hh⟩ : H) ∈ Stab := htop ▸ Subgroup.mem_top _
      rw [hst a] at h1; exact h1
    rcases hH_irred Eχ hEχ_inv with hbot | htopE
    · have : u₀ ∈ Eχ := fun a => hχ a
      rw [hbot, Submodule.mem_bot] at this; exact hu₀0 this
    · obtain ⟨a, ha, hns⟩ := hA_not_scalar
      obtain ⟨x, hx⟩ := hns (χ ⟨a, ha⟩)
      have hmem : x ∈ Eχ := htopE ▸ Submodule.mem_top
      exact hx (hmem ⟨a, ha⟩)
  let reps : H ⧸ Stab → H := Quotient.out
  let χ_cos : (H ⧸ Stab) → A → ZMod 7 := fun q a =>
    χ ⟨(reps q)⁻¹ * a * (reps q), by simpa using hA_norm.conj_mem a.1 a.2 (reps q)⁻¹⟩
  let v_cos : (H ⧸ Stab) → E := fun q => (reps q).1 u₀
  have hχ_dist : ∀ i j : H ⧸ Stab, i ≠ j → ∃ a : A, χ_cos i a ≠ χ_cos j a := by
    intro i j hne; by_contra hall; push Not at hall; apply hne
    have hmem : (reps j)⁻¹ * (reps i) ∈ Stab := fun a => by
      have h1 := hall ⟨(reps j) * a.1 * (reps j)⁻¹, hA_norm.conj_mem a.1 a.2 (reps j)⟩
      have heq1 : (⟨(reps i)⁻¹ * ((reps j) * a.1 * (reps j)⁻¹) * (reps i),
          by simpa using hA_norm.conj_mem _ (hA_norm.conj_mem a.1 a.2 (reps j)) (reps i)⁻¹⟩ : A) =
          ⟨((reps j)⁻¹ * (reps i))⁻¹ * a.1 * ((reps j)⁻¹ * (reps i)),
          by simpa using hA_norm.conj_mem a.1 a.2 ((reps j)⁻¹ * (reps i))⁻¹⟩ := Subtype.ext (by group)
      have heq2 : (⟨(reps j)⁻¹ * ((reps j) * a.1 * (reps j)⁻¹) * (reps j),
          by simpa using hA_norm.conj_mem _ (hA_norm.conj_mem a.1 a.2 (reps j)) (reps j)⁻¹⟩ : A) = a :=
        Subtype.ext (by group)
      change χ _ = χ _ at h1
      rw [← heq1, h1, heq2]
    have hqeq : (reps j : H ⧸ Stab) = (reps i : H ⧸ Stab) := (QuotientGroup.eq).mpr hmem
    simpa [reps] using hqeq.symm
  have hv_eig : ∀ q : H ⧸ Stab, ∀ a : A, a.1.1 (v_cos q) = χ_cos q a • v_cos q := fun q a => by
    have h1 := congrArg (reps q).1 (hχ ⟨(reps q)⁻¹ * a * (reps q),
      by simpa using hA_norm.conj_mem a.1 a.2 (reps q)⁻¹⟩)
    change (reps q).1 ((reps q).1⁻¹ (a.1.1 ((reps q).1 u₀))) = (reps q).1 (χ_cos q a • u₀) at h1
    rw [show (reps q).1 ((reps q).1⁻¹ (a.1.1 ((reps q).1 u₀))) = a.1.1 ((reps q).1 u₀)
      from LinearEquiv.apply_symm_apply (reps q).1 _, map_smul] at h1; exact h1
  have hlin : LinearIndependent (ZMod 7) v_cos := by
    rw [Fintype.linearIndependent_iff]; intro g hg q
    have hzero := sum_eigenspaces_eq_zero (fun a : A => a.1.1) Finset.univ χ_cos
      (fun k => g k • v_cos k) (fun i _ j _ hne => hχ_dist i j hne)
      (fun k _ a => by rw [map_smul, hv_eig k a, smul_comm]) hg q (Finset.mem_univ q)
    exact (smul_eq_zero.mp hzero).resolve_right fun h =>
      hu₀0 ((reps q).1.injective (h.trans (map_zero _).symm))
  have hcard_le3 : Fintype.card (H ⧸ Stab) ≤ 3 := hdim ▸ hlin.fintype_card_le_finrank
  have hcard_gt1 : 1 < Fintype.card (H ⧸ Stab) := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
    by_contra hle
    have hpos : 0 < Stab.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    exact hStab_ne (Subgroup.index_eq_one.mp (by omega))
  let E_cos : (H ⧸ Stab) → Submodule (ZMod 7) E := fun q =>
    { carrier := {x : E | ∀ a : A, a.1.1 x = χ_cos q a • x}
      add_mem' := fun {x y} hx hy a => by rw [map_add, hx a, hy a, smul_add]
      zero_mem' := fun a => by rw [map_zero, smul_zero]
      smul_mem' := fun c x hx a => by rw [map_smul, hx a, smul_comm] }
  let q₀ : H ⧸ Stab := ((1 : H) : H ⧸ Stab)
  have hE_cos_eq_dim : ∀ q : H ⧸ Stab, Module.finrank (ZMod 7) (E_cos q) = Module.finrank (ZMod 7) (E_cos q₀) := by
    intro q
    let g : H := reps q * (reps q₀)⁻¹
    have hmap : ∀ x ∈ E_cos q₀, g.1 x ∈ E_cos q := fun x hx a => by
      have ha' : g⁻¹ * a * g ∈ A := by simpa using hA_norm.conj_mem a.1 a.2 g⁻¹
      have h1 := congrArg g.1 (hx ⟨_, ha'⟩)
      change g.1 (g.1⁻¹ (a.1.1 (g.1 x))) = g.1 (χ_cos q₀ ⟨_, ha'⟩ • x) at h1
      rw [show g.1 (g.1⁻¹ (a.1.1 (g.1 x))) = a.1.1 (g.1 x)
        from LinearEquiv.apply_symm_apply g.1 _, map_smul] at h1
      have hχeq : χ_cos q₀ ⟨_, ha'⟩ = χ_cos q a := congrArg χ (Subtype.ext (by dsimp only [g]; group))
      rw [hχeq] at h1; exact h1
    have hmap_inv : ∀ x ∈ E_cos q, g.1.symm x ∈ E_cos q₀ := fun x hx a => by
      have ha' : g * a * g⁻¹ ∈ A := hA_norm.conj_mem a.1 a.2 g
      have h1 := congrArg g.1.symm (hx ⟨_, ha'⟩)
      change g.1.symm (g.1 (a.1.1 (g.1.symm x))) = g.1.symm (χ_cos q ⟨_, ha'⟩ • x) at h1
      rw [LinearEquiv.symm_apply_apply g.1, map_smul] at h1
      have hχeq : χ_cos q ⟨_, ha'⟩ = χ_cos q₀ a := congrArg χ (Subtype.ext (by dsimp only [g]; group))
      rw [hχeq] at h1; exact h1
    let e : E_cos q₀ ≃ₗ[ZMod 7] E_cos q :=
      { toFun := fun x => ⟨g.1 x.1, hmap x.1 x.2⟩
        invFun := fun x => ⟨g.1.symm x.1, hmap_inv x.1 x.2⟩
        left_inv := fun x => Subtype.ext (g.1.symm_apply_apply x.1)
        right_inv := fun x => Subtype.ext (g.1.apply_symm_apply x.1)
        map_add' := fun x y => Subtype.ext (map_add g.1 x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul g.1 c x.1) }
    exact (LinearEquiv.finrank_eq e).symm
  have hsup_top : (⨆ q : H ⧸ Stab, E_cos q) = ⊤ := by
    have hinv : ∀ h ∈ H, ∀ x ∈ (⨆ q : H ⧸ Stab, E_cos q), h x ∈ (⨆ q : H ⧸ Stab, E_cos q) := by
      intro h hh
      have hle : (⨆ q : H ⧸ Stab, E_cos q).map h.toLinearMap ≤ (⨆ q : H ⧸ Stab, E_cos q) := by
        rw [Submodule.map_iSup]
        refine iSup_le fun q => ?_
        rintro _ ⟨y, hy, rfl⟩
        let hH : H := ⟨h, hh⟩
        let q' : H ⧸ Stab := ((hH * reps q : H) : H ⧸ Stab)
        have hmem : h y ∈ E_cos q' := fun a => by
          have ha' : hH⁻¹ * a * hH ∈ A := by simpa using hA_norm.conj_mem a.1 a.2 hH⁻¹
          have h1 := congrArg h (hy ⟨_, ha'⟩)
          change h (h⁻¹ (a.1.1 (h y))) = h (χ_cos q ⟨_, ha'⟩ • y) at h1
          rw [show h (h⁻¹ (a.1.1 (h y))) = a.1.1 (h y) from h.apply_symm_apply _, map_smul] at h1
          have hst : (reps q')⁻¹ * (hH * reps q) ∈ Stab :=
            QuotientGroup.eq.mp (by change (reps q' : H ⧸ Stab) = q'; exact Quotient.out_eq q')
          have hχeq : χ_cos q ⟨_, ha'⟩ = χ_cos q' a := by
            have h2 := hst ⟨(reps q')⁻¹ * a.1 * reps q', by simpa using hA_norm.conj_mem a.1 a.2 (reps q')⁻¹⟩
            dsimp only [χ_cos]
            change χ _ = χ _ at h2
            rw [← h2]; exact congrArg χ (Subtype.ext (by group))
          rw [hχeq] at h1; exact h1
        exact Submodule.mem_iSup_of_mem q' hmem
      exact fun x hx => hle ⟨x, hx, rfl⟩
    rcases hH_irred _ hinv with hbot | htop
    · exfalso; have h1 : v_cos q₀ ∈ (⨆ q : H ⧸ Stab, E_cos q) := Submodule.mem_iSup_of_mem q₀ (hv_eig q₀)
      rw [hbot, Submodule.mem_bot] at h1
      exact hu₀0 ((reps q₀).1.injective (h1.trans (map_zero _).symm))
    · exact htop
  have hcard3 : Fintype.card (H ⧸ Stab) = 3 := by
    by_contra hne3
    have hcard2 : Fintype.card (H ⧸ Stab) = 2 := by omega
    have hex1 : ∃ q₁ : H ⧸ Stab, q₁ ≠ q₀ := by
      by_contra hall; push Not at hall
      have hle : Fintype.card (H ⧸ Stab) ≤ 1 :=
        (Finset.card_le_card (show (Finset.univ : Finset (H ⧸ Stab)) ⊆ {q₀} from fun x _ => by simp [hall x])).trans (by simp)
      omega
    obtain ⟨q₁, hq10⟩ := hex1
    have hall2 : ∀ q : H ⧸ Stab, q = q₀ ∨ q = q₁ := by
      intro q; by_contra hnone; push Not at hnone
      have h3 : ({q₀, q₁, q} : Finset (H ⧸ Stab)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hnone.2.symm]
        · simp [hq10.symm, hnone.1.symm]
      have hle := Finset.card_le_univ ({q₀, q₁, q} : Finset (H ⧸ Stab))
      rw [h3, hcard2] at hle; omega
    have hsup2 : E_cos q₀ ⊔ E_cos q₁ = ⊤ := by
      rw [← hsup_top]
      refine le_antisymm (sup_le (le_iSup E_cos q₀) (le_iSup E_cos q₁)) (iSup_le fun q => ?_)
      rcases hall2 q with rfl | rfl; exact le_sup_left; exact le_sup_right
    have hinf2 : E_cos q₀ ⊓ E_cos q₁ = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro x ⟨hx0, hx1⟩
      obtain ⟨a, ha⟩ := hχ_dist q₀ q₁ hq10.symm
      have h1 : (χ_cos q₀ a - χ_cos q₁ a) • x = 0 := by
        rw [sub_smul, ← hx0 a, ← hx1 a, sub_self]
      exact (smul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr ha)
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (E_cos q₀) (E_cos q₁)
    rw [hsup2, hinf2, finrank_top, finrank_bot, hdim, hE_cos_eq_dim q₁] at hsum
    omega
  have hspan_v : Submodule.span (ZMod 7) (Set.range v_cos) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hlin, hcard3, hdim])
  have hE_cos_dim1 : ∀ q : H ⧸ Stab, Module.finrank (ZMod 7) (E_cos q) = 1 := by
    intro q
    have h1 : ∀ y ∈ E_cos q, ∃ c : ZMod 7, y = c • v_cos q := by
      intro y hy
      let b := Module.Basis.mk hlin (le_of_eq hspan_v.symm)
      have hzero_other : ∀ k : H ⧸ Stab, k ≠ q → b.repr y k = 0 := by
        intro k hkq
        have hy_sum : ∑ j : H ⧸ Stab, b.repr y j • v_cos j = y := by
          have := b.sum_repr y; simpa only [b, Module.Basis.mk_apply] using this
        have hsum0 : ∑ j : H ⧸ Stab, (if j = q then (b.repr y j • v_cos j - y) else b.repr y j • v_cos j) = 0 := by
          rw [Finset.sum_ite, Finset.filter_eq', if_pos (Finset.mem_univ q), Finset.sum_singleton,
            Finset.filter_ne']
          have hadd := Finset.add_sum_erase Finset.univ (fun j => b.repr y j • v_cos j) (Finset.mem_univ q)
          have hrew : b.repr y q • v_cos q - y + ∑ j ∈ Finset.univ.erase q, b.repr y j • v_cos j =
              (b.repr y q • v_cos q + ∑ j ∈ Finset.univ.erase q, b.repr y j • v_cos j) - y := by abel
          rw [hrew, hadd, hy_sum, sub_self]
        have hz := sum_eigenspaces_eq_zero (fun a : A => a.1.1) Finset.univ χ_cos
          (fun j => if j = q then (b.repr y j • v_cos j - y) else b.repr y j • v_cos j)
          (fun i _ j _ hne => hχ_dist i j hne)
          (fun j _ a => by
            split_ifs with hj
            · rw [hj, map_sub, map_smul, hv_eig q a, hy a, smul_sub, smul_comm]
            · rw [map_smul, hv_eig j a, smul_comm])
          hsum0 k (Finset.mem_univ k)
        simp only [if_neg hkq] at hz
        exact (smul_eq_zero.mp hz).resolve_right fun h0 =>
          hu₀0 ((reps k).1.injective (h0.trans (map_zero _).symm))
      refine ⟨b.repr y q, ?_⟩
      have hy_sum := (b.sum_repr y).symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)] at hy_sum
      have hrest : ∑ k ∈ Finset.univ.erase q, b.repr y k • b k = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hzero_other k (Finset.ne_of_mem_erase hk), zero_smul]
      rw [hrest, add_zero] at hy_sum
      simpa only [b, Module.Basis.mk_apply] using hy_sum
    have hv_ne0 : (⟨v_cos q, hv_eig q⟩ : E_cos q) ≠ 0 := fun h0 =>
      hu₀0 ((reps q).1.injective ((congrArg Subtype.val h0).trans (map_zero _).symm))
    have hsp : Submodule.span (ZMod 7) ({(⟨v_cos q, hv_eig q⟩ : E_cos q)} : Set (E_cos q)) = ⊤ := by
      rw [eq_top_iff]; rintro ⟨y, hy⟩ _
      obtain ⟨c, rfl⟩ := h1 y hy
      exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
    rw [← finrank_top, ← hsp, finrank_span_singleton hv_ne0]
  let e_idx : Fin 3 ≃ H ⧸ Stab := (Fintype.equivFinOfCardEq hcard3).symm
  let π₀ : H →* Equiv.Perm (H ⧸ Stab) := MulAction.toPermHom H (H ⧸ Stab)
  let π : H →* Equiv.Perm (Fin 3) :=
    { toFun := fun h => e_idx.trans ((π₀ h).trans e_idx.symm)
      map_one' := by ext i; simp [π₀]
      map_mul' := fun h₁ h₂ => by ext i; simp [π₀, Equiv.Perm.mul_apply, map_mul] }
  let v : Fin 3 → E := fun i => v_cos (e_idx i)
  have hv_lin : LinearIndependent (ZMod 7) v := hlin.comp e_idx e_idx.injective
  have hH_maps : ∀ h : H, ∀ i : Fin 3, ∃ c : (ZMod 7)ˣ, h.1 (v i) = (c : ZMod 7) • v (π h i) := by
    intro h i
    have hmem : h.1 (v i) ∈ E_cos (π₀ h (e_idx i)) := fun a => by
      have ha' : h⁻¹ * a * h ∈ A := by simpa using hA_norm.conj_mem a.1 a.2 h⁻¹
      have h1 := congrArg h.1 (hv_eig (e_idx i) ⟨_, ha'⟩)
      change h.1 (h.1⁻¹ (a.1.1 (h.1 (v i)))) = h.1 (χ_cos (e_idx i) ⟨_, ha'⟩ • v i) at h1
      rw [show h.1 (h.1⁻¹ (a.1.1 (h.1 (v i)))) = a.1.1 (h.1 (v i))
        from LinearEquiv.apply_symm_apply h.1 _, map_smul] at h1
      have hq' : π₀ h (e_idx i) = ((h * reps (e_idx i) : H) : H ⧸ Stab) := by
        change h • (e_idx i) = _
        conv_lhs => rw [← Quotient.out_eq (e_idx i)]
        rfl
      have hst : (reps (π₀ h (e_idx i)))⁻¹ * (h * reps (e_idx i)) ∈ Stab :=
        QuotientGroup.eq.mp (by
          rw [show (reps (π₀ h (e_idx i)) : H ⧸ Stab) = π₀ h (e_idx i) from Quotient.out_eq _, hq'])
      have hχeq : χ_cos (e_idx i) ⟨_, ha'⟩ = χ_cos (π₀ h (e_idx i)) a := by
        have h2 := hst ⟨(reps (π₀ h (e_idx i)))⁻¹ * a.1 * reps (π₀ h (e_idx i)),
          by simpa using hA_norm.conj_mem a.1 a.2 (reps (π₀ h (e_idx i)))⁻¹⟩
        dsimp only [χ_cos]
        change χ _ = χ _ at h2
        rw [← h2]; exact congrArg χ (Subtype.ext (by group))
      rw [hχeq] at h1; exact h1
    have hE1 := hE_cos_dim1 (π₀ h (e_idx i))
    have hv_ne0 : v_cos (π₀ h (e_idx i)) ≠ 0 := fun h0 =>
      hu₀0 ((reps _).1.injective (h0.trans (map_zero _).symm))
    have hsp : Submodule.span (ZMod 7) ({(⟨v_cos (π₀ h (e_idx i)), hv_eig _⟩ : E_cos (π₀ h (e_idx i)))} :
        Set (E_cos (π₀ h (e_idx i)))) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hE1, finrank_span_singleton (fun h0 => hv_ne0 (congrArg Subtype.val h0))])
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (show (⟨h.1 (v i), hmem⟩ : E_cos (π₀ h (e_idx i))) ∈ _ by rw [hsp]; trivial)
    have hceq : h.1 (v i) = c • v (π h i) := by
      have h1 : h.1 (v i) = c • v_cos (π₀ h (e_idx i)) := (congrArg Subtype.val hc).symm
      rw [h1]; congr 1
      exact congrArg v_cos (e_idx.apply_symm_apply _).symm
    have hc0 : c ≠ 0 := fun h0 => by
      have hv0 : v i ≠ 0 := fun hh => hu₀0 ((reps (e_idx i)).1.injective (hh.trans (map_zero _).symm))
      exact hv0 (h.1.injective (by rw [hceq, h0, zero_smul, map_zero]))
    exact ⟨Units.mk0 c hc0, hceq⟩
  have hH_dvd : Nat.card H ∣ 1296 := by
    let coeff : H → Fin 3 → (ZMod 7)ˣ := fun h i => Classical.choose (hH_maps h i)
    have hcoeff : ∀ h i, h.1 (v i) = (coeff h i : ZMod 7) • v (π h i) :=
      fun h i => Classical.choose_spec (hH_maps h i)
    let diag : π.ker →* (Fin 3 → (ZMod 7)ˣ) :=
      { toFun := fun h i => coeff h.1 i
        map_one' := by
          ext i
          have h1 := hcoeff 1 i
          have hπ1 : π 1 i = i := by rw [map_one]; rfl
          rw [hπ1] at h1
          have hv0 : v i ≠ 0 := fun hh => hu₀0 ((reps (e_idx i)).1.injective (hh.trans (map_zero _).symm))
          have h2 : ((coeff 1 i : ZMod 7) - 1) • v i = 0 := by
            rw [sub_smul, one_smul, ← h1]; exact sub_self _
          exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv0)
        map_mul' := fun a b => by
          ext i
          have ha := hcoeff a.1 i; have hb := hcoeff b.1 i; have hab := hcoeff (a.1 * b.1) i
          have hπa : π a.1 i = i := by rw [a.2]; rfl
          have hπb : π b.1 i = i := by rw [b.2]; rfl
          have hπab : π (a.1 * b.1) i = i := by rw [map_mul, a.2, b.2, mul_one]; rfl
          rw [hπa] at ha; rw [hπb] at hb; rw [hπab] at hab
          have h1 : (a.1 * b.1).1 (v i) = ((coeff a.1 i : ZMod 7) * (coeff b.1 i : ZMod 7)) • v i := by
            change a.1.1 (b.1.1 (v i)) = _
            rw [hb, map_smul, ha, smul_smul, mul_comm]
          have hv0 : v i ≠ 0 := fun hh => hu₀0 ((reps (e_idx i)).1.injective (hh.trans (map_zero _).symm))
          have h2 : ((coeff (a.1 * b.1) i : ZMod 7) - (coeff a.1 i : ZMod 7) * (coeff b.1 i : ZMod 7)) • v i = 0 := by
            rw [sub_smul, ← hab, ← h1, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv0) }
    have hdiag_inj : Function.Injective diag := by
      intro a b hab
      have hsp_v : Submodule.span (ZMod 7) (Set.range v) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hv_lin, Fintype.card_fin, hdim])
      apply Subtype.ext; apply Subtype.ext
      apply LinearEquiv.toLinearMap_injective
      apply LinearMap.ext_on_range hsp_v
      intro i
      have ha := hcoeff a.1 i; have hb := hcoeff b.1 i
      have hπa : π a.1 i = i := by rw [a.2]; rfl
      have hπb : π b.1 i = i := by rw [b.2]; rfl
      rw [hπa] at ha; rw [hπb] at hb
      have hieq : coeff a.1 i = coeff b.1 i := congrFun hab i
      exact ha.trans (hieq ▸ hb.symm)
    have hker_dvd : Nat.card π.ker ∣ 216 := by
      have h1 : Nat.card π.ker = Nat.card diag.range :=
        Nat.card_congr (Equiv.ofBijective diag.rangeRestrict
          ⟨fun a b h => hdiag_inj (congrArg Subtype.val h), diag.rangeRestrict_surjective⟩)
      rw [h1]
      have h2 := Subgroup.card_subgroup_dvd_card diag.range
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun,
        Fintype.card_units, ZMod.card, Fintype.card_fin] at h2
      rwa [Nat.card_eq_fintype_card]
    have hrange_dvd : Nat.card π.range ∣ 6 := by
      have h2 := Subgroup.card_subgroup_dvd_card π.range
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h2
      rwa [Nat.card_eq_fintype_card]
    have hH_eq : Nat.card H = Nat.card π.range * Nat.card π.ker := by
      have h1 := Subgroup.index_mul_card π.ker
      rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv] at h1
      exact h1.symm
    rw [hH_eq]; exact mul_dvd_mul hrange_dvd hker_dvd
  exact ⟨v, π, hv_lin, hH_maps, hH_dvd⟩

/-- Case 2 for `(dim E = 3, r = 7)`: `A ⊴ H` is abelian, `E` is `A`-reducible, and `A` is not scalar.
Uses `r7_imprimitive_basis` and picks coordinates `(y₁, y₂, y₃)` sequentially to hit `Reg Q₂` and `Reg Q₃`. -/
lemma r7_case_imprimitive (hdim : Module.finrank (ZMod 7) E = 3)
    (H : Subgroup (E ≃ₗ[ZMod 7] E))
    (hH_irred : ∀ M : Submodule (ZMod 7) E, (∀ h ∈ H, ∀ x ∈ M, h x ∈ M) → M = ⊥ ∨ M = ⊤)
    (A : Subgroup H) (hA_norm : A.Normal)
    (hA_not_scalar : ∃ a ∈ A, ∀ c : ZMod 7, ∃ x : E, a.1.1 x ≠ c • x)
    (U₀ : Submodule (ZMod 7) E) (hU₀inv : ∀ a ∈ A, ∀ x ∈ U₀, a.1.1 x ∈ U₀)
    (hU₀ne : U₀ ≠ ⊥) (hU₀top : U₀ ≠ ⊤) :
    ∀ (n : ℕ) (p : Fin n → ℕ), Function.Injective p → (∀ i, (p i).Prime) →
      ∀ Q : Fin n → Subgroup (E ≃ₗ[ZMod 7] E), (∀ i, Q i ≤ H) → (∀ i, IsPGroup (p i) (Q i)) →
      ∀ t w : Fin n → E, ∃ v : E, ∀ i, p i ≠ 7 → t i + v ∈ Good (Q i) (w i) := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod 7] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod 7] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype H := Fintype.ofFinite H
  obtain ⟨v_bas, π, hv_lin, hH_maps, hH_dvd⟩ :=
    r7_imprimitive_basis hdim H hH_irred A hA_norm hA_not_scalar U₀ hU₀inv hU₀ne hU₀top
  have hv_ne0 : ∀ i : Fin 3, v_bas i ≠ 0 := fun i => hv_lin.ne_zero i
  intro n p hp_inj hp_prime Q hQH hQp t w
  let Q₂ : Subgroup (E ≃ₗ[ZMod 7] E) := if h : ∃ i, p i = 2 then Q (Classical.choose h) else ⊥
  let t₂ : E := if h : ∃ i, p i = 2 then t (Classical.choose h) else 0
  let Q₃ : Subgroup (E ≃ₗ[ZMod 7] E) := if h : ∃ i, p i = 3 then Q (Classical.choose h) else ⊥
  let t₃ : E := if h : ∃ i, p i = 3 then t (Classical.choose h) else 0
  have hQ₂_le : Q₂ ≤ H := by dsimp only [Q₂]; split_ifs with h; exact hQH _; exact bot_le
  have hQ₃_le : Q₃ ≤ H := by dsimp only [Q₃]; split_ifs with h; exact hQH _; exact bot_le
  have hQ₂_p : IsPGroup 2 Q₂ := by
    by_cases h : ∃ i, p i = 2
    · let i₀ := Classical.choose h
      have hp2 : p i₀ = 2 := Classical.choose_spec h
      have hQ : Q₂ = Q i₀ := dif_pos h
      rw [hQ, ← hp2]; exact hQp i₀
    · have hQ : Q₂ = ⊥ := dif_neg h
      rw [hQ]; exact IsPGroup.of_bot
  have hQ₃_p : IsPGroup 3 Q₃ := by
    by_cases h : ∃ i, p i = 3
    · let i₀ := Classical.choose h
      have hp3 : p i₀ = 3 := Classical.choose_spec h
      have hQ : Q₃ = Q i₀ := dif_pos h
      rw [hQ, ← hp3]; exact hQp i₀
    · have hQ : Q₃ = ⊥ := dif_neg h
      rw [hQ]; exact IsPGroup.of_bot
  have hQ₂_fix_idx : ∃ k₃ : Fin 3, ∀ q (hq : q ∈ Q₂), π ⟨q, hQ₂_le hq⟩ k₃ = k₃ := by
    let Q₂H : Subgroup H := Q₂.subgroupOf H
    have hQ₂H_p : IsPGroup 2 Q₂H := hQ₂_p.of_equiv (Subgroup.subgroupOfEquivOfLe hQ₂_le).symm
    have hIm_p : IsPGroup 2 (Q₂H.map π) := hQ₂H_p.map π
    obtain ⟨m, hm⟩ := hIm_p.exists_card_eq
    have hdvd6 : 2 ^ m ∣ 6 := by
      have h1 := Subgroup.card_subgroup_dvd_card (Q₂H.map π)
      rw [hm, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h1; exact h1
    have hm_le1 : m ≤ 1 := by
      by_contra hge
      have h4 : 4 ∣ 6 := dvd_trans (by simpa using Nat.pow_dvd_pow 2 (by omega : 2 ≤ m)) hdvd6
      omega
    by_cases hm0 : m = 0
    · refine ⟨0, fun q hq => ?_⟩
      have hsub : Subsingleton (Q₂H.map π) := Finite.card_le_one_iff_subsingleton.mp (by rw [hm, hm0, pow_zero])
      have h1 : (⟨π ⟨q, hQ₂_le hq⟩, ⟨⟨q, hQ₂_le hq⟩, hq, rfl⟩⟩ : Q₂H.map π) = 1 := Subsingleton.elim _ 1
      have h1' : π ⟨q, hQ₂_le hq⟩ = 1 := congrArg Subtype.val h1
      rw [h1']; rfl
    · have hm1 : m = 1 := by omega
      have hcard2 : Nat.card (Q₂H.map π) = 2 := by rw [hm, hm1, pow_one]
      have hnt : Nontrivial (Q₂H.map π) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨⟨σ, hσm⟩, hσ1⟩ := exists_ne (1 : Q₂H.map π)
      have hσ2 : σ * σ = 1 := by
        have h1 : (⟨σ, hσm⟩ : Q₂H.map π) ^ 2 = 1 := by
          rw [← hcard2, Nat.card_eq_fintype_card]; exact pow_card_eq_one
        simpa [sq] using congrArg Subtype.val h1
      have hfix : ∃ k₃ : Fin 3, σ k₃ = k₃ := by
        have hdec : ∀ τ : Equiv.Perm (Fin 3), τ * τ = 1 → ∃ k : Fin 3, τ k = k := by decide
        exact hdec σ hσ2
      obtain ⟨k₃, hk₃⟩ := hfix
      refine ⟨k₃, fun q hq => ?_⟩
      have hmem : (⟨π ⟨q, hQ₂_le hq⟩, ⟨⟨q, hQ₂_le hq⟩, hq, rfl⟩⟩ : Q₂H.map π) = 1 ∨
          (⟨π ⟨q, hQ₂_le hq⟩, ⟨⟨q, hQ₂_le hq⟩, hq, rfl⟩⟩ : Q₂H.map π) = ⟨σ, hσm⟩ := by
        by_contra hneither; push Not at hneither
        have h3 : ({(1 : Q₂H.map π), ⟨σ, hσm⟩, ⟨π ⟨q, hQ₂_le hq⟩, ⟨⟨q, hQ₂_le hq⟩, hq, rfl⟩⟩} : Finset (Q₂H.map π)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hneither.2.symm]
          · simp [hσ1.symm, hneither.1.symm]
        have hle := Finset.card_le_univ ({(1 : Q₂H.map π), ⟨σ, hσm⟩, ⟨π ⟨q, hQ₂_le hq⟩, ⟨⟨q, hQ₂_le hq⟩, hq, rfl⟩⟩} : Finset (Q₂H.map π))
        rw [h3, ← Nat.card_eq_fintype_card, hcard2] at hle; omega
      rcases hmem with h1 | h2
      · have h1' : π ⟨q, hQ₂_le hq⟩ = 1 := congrArg Subtype.val h1; rw [h1']; rfl
      · have h2' : π ⟨q, hQ₂_le hq⟩ = σ := congrArg Subtype.val h2; rw [h2']; exact hk₃
  obtain ⟨k₃, hk₃_fix⟩ := hQ₂_fix_idx
  have hex12 : ∃ k₁ k₂ : Fin 3, k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₂ ≠ k₃ := by
    fin_cases k₃
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  obtain ⟨k₁, k₂, hk12, hk13, hk23⟩ := hex12
  have hall_k : ∀ k : Fin 3, k = k₁ ∨ k = k₂ ∨ k = k₃ := fun k =>
    (by decide : ∀ a b c x : Fin 3, a ≠ b → a ≠ c → b ≠ c → x = a ∨ x = b ∨ x = c) k₁ k₂ k₃ k hk12 hk13 hk23
  let e₁ : E := v_bas k₁
  let e₂ : E := v_bas k₂
  let e₃ : E := v_bas k₃
  have huniq : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : ZMod 7,
      a₁ • e₁ + a₂ • e₂ + a₃ • e₃ = b₁ • e₁ + b₂ • e₂ + b₃ • e₃ → a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
    intro a₁ a₂ a₃ b₁ b₂ b₃ heq
    let f : Fin 3 → ZMod 7 := fun k =>
      if k = k₁ then a₁ - b₁ else if k = k₂ then a₂ - b₂ else a₃ - b₃
    have hsum : ∑ k : Fin 3, f k • v_bas k = 0 := by
      have huniv : (Finset.univ : Finset (Fin 3)) = {k₁, k₂, k₃} := by
        ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact hall_k k
      rw [huniv, Finset.sum_insert (by simp [hk12, hk13]), Finset.sum_insert (by simp [hk23]), Finset.sum_singleton]
      simp only [f, ↓reduceIte, hk12.symm, hk13.symm, hk23.symm, sub_smul]
      change (a₁ • e₁ - b₁ • e₁) + ((a₂ • e₂ - b₂ • e₂) + (a₃ • e₃ - b₃ • e₃)) = 0
      have h1 : (a₁ • e₁ - b₁ • e₁) + ((a₂ • e₂ - b₂ • e₂) + (a₃ • e₃ - b₃ • e₃)) =
          (a₁ • e₁ + a₂ • e₂ + a₃ • e₃) - (b₁ • e₁ + b₂ • e₂ + b₃ • e₃) := by abel
      rw [h1, heq, sub_self]
    have h0 := (Fintype.linearIndependent_iff.mp hv_lin) f hsum
    have h01 := h0 k₁; have h02 := h0 k₂; have h03 := h0 k₃
    simp only [f, ↓reduceIte, hk12.symm, hk13.symm, hk23.symm] at h01 h02 h03
    exact ⟨sub_eq_zero.mp h01, sub_eq_zero.mp h02, sub_eq_zero.mp h03⟩
  have hspan_all : ∀ x : E, ∃ a₁ a₂ a₃ : ZMod 7, x = a₁ • e₁ + a₂ • e₂ + a₃ • e₃ := by
    have hsp : Submodule.span (ZMod 7) (Set.range v_bas) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hv_lin, Fintype.card_fin, hdim])
    let b := Module.Basis.mk hv_lin (le_of_eq hsp.symm)
    intro x
    refine ⟨b.repr x k₁, b.repr x k₂, b.repr x k₃, ?_⟩
    have hx := (b.sum_repr x).symm
    have huniv : (Finset.univ : Finset (Fin 3)) = {k₁, k₂, k₃} := by
      ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact hall_k k
    rw [huniv, Finset.sum_insert (by simp [hk12, hk13]), Finset.sum_insert (by simp [hk23]), Finset.sum_singleton,
      Module.Basis.mk_apply, Module.Basis.mk_apply, Module.Basis.mk_apply] at hx
    change x = b.repr x k₁ • e₁ + (b.repr x k₂ • e₂ + b.repr x k₃ • e₃) at hx
    exact hx.trans (add_assoc _ _ _).symm
  obtain ⟨a, b, c, hd_eq⟩ := hspan_all (t₃ - t₂)
  let S₂ : Finset (ZMod 7) := Finset.univ.filter (fun r : ZMod 7 =>
    ∃ h : Q₂, π ⟨h.1, hQ₂_le h.2⟩ k₁ = k₂ ∧ h.1 e₁ = r • e₂)
  have hS₂_card : S₂.card ≤ 2 := by
    by_cases hne : S₂.Nonempty
    · obtain ⟨r₀, hr₀⟩ := hne
      obtain ⟨h₀, hπ₀, hh₀⟩ := (Finset.mem_filter.mp hr₀).2
      have hsub : S₂ ⊆ {r₀, -r₀} := by
        intro r hr
        obtain ⟨h, hπh, hhh⟩ := (Finset.mem_filter.mp hr).2
        let s : Q₂ := h * h₀⁻¹
        have hπs2 : π ⟨s.1, hQ₂_le s.2⟩ k₂ = k₂ := by
          have hs_eq : (⟨s.1, hQ₂_le s.2⟩ : H) = ⟨h.1, hQ₂_le h.2⟩ * (⟨h₀.1, hQ₂_le h₀.2⟩)⁻¹ := rfl
          rw [hs_eq, map_mul, map_inv, Equiv.Perm.mul_apply]
          have : (π ⟨h₀.1, hQ₂_le h₀.2⟩)⁻¹ k₂ = k₁ := (Equiv.symm_apply_eq _).mpr hπ₀.symm
          rw [this, hπh]
        obtain ⟨d, hd⟩ := hH_maps ⟨s.1, hQ₂_le s.2⟩ k₂
        rw [hπs2] at hd
        obtain ⟨k, hk⟩ := hQ₂_p s
        have hpow : ∀ m : ℕ, (s ^ m).1 e₂ = ((d : ZMod 7) ^ m) • e₂ := fun m => by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ', pow_succ']; change s.1 ((s ^ m).1 e₂) = _
            rw [ih, map_smul, hd, smul_smul, mul_comm]
        have hd_pow : (d : ZMod 7) ^ (2 ^ k) = 1 := by
          have h1 := hpow (2 ^ k); rw [hk] at h1
          have h2 : ((d : ZMod 7) ^ (2 ^ k) - 1) • e₂ = 0 := by rw [sub_smul, one_smul, ← h1]; exact sub_self _
          exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (hv_ne0 k₂))
        have hd_pm : (d : ZMod 7) = 1 ∨ (d : ZMod 7) = -1 := by
          have hord : orderOf d ∣ 2 ^ k := orderOf_dvd_iff_pow_eq_one.mpr (Units.ext hd_pow)
          have hord6 : orderOf d ∣ 6 := by
            have := orderOf_dvd_card (x := d); rwa [Fintype.card_units, ZMod.card] at this
          have hdvd2 : orderOf d ∣ 2 := by
            obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord
            rw [hj] at hord6 ⊢
            have hj1 : j ≤ 1 := by
              by_contra hge
              have h4 : 4 ∣ 6 := dvd_trans (by simpa using Nat.pow_dvd_pow 2 (by omega : 2 ≤ j)) hord6
              omega
            exact Nat.pow_dvd_pow 2 hj1
          have hd2 : (d : ZMod 7) ^ 2 = 1 := congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp hdvd2)
          have hdec : ∀ x : ZMod 7, x ^ 2 = 1 → x = 1 ∨ x = -1 := by decide
          exact hdec d hd2
        have hr_eq : r = (d : ZMod 7) * r₀ := by
          have h1 : h.1 e₁ = s.1 (h₀.1 e₁) := by
            change h.1 e₁ = h.1 (h₀.1.symm (h₀.1 e₁)); rw [h₀.1.symm_apply_apply]
          rw [hhh, hh₀, map_smul, hd, smul_smul, mul_comm] at h1
          have h2 : (r - (d : ZMod 7) * r₀) • e₂ = 0 := by rw [sub_smul, h1, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (hv_ne0 k₂))
        rcases hd_pm with h1 | h2
        · simp [hr_eq, h1]
        · simp [hr_eq, h2]
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  let S₃ : Finset (ZMod 7) := Finset.univ.filter (fun r : ZMod 7 =>
    ∃ h : Q₃, π ⟨h.1, hQ₃_le h.2⟩ k₂ = k₃ ∧ h.1 e₂ = r • e₃)
  have hS₃_card : S₃.card ≤ 3 := by
    by_cases hne : S₃.Nonempty
    · obtain ⟨r₀, hr₀⟩ := hne
      obtain ⟨h₀, hπ₀, hh₀⟩ := (Finset.mem_filter.mp hr₀).2
      have hsub : S₃ ⊆ {1 * r₀, 2 * r₀, 4 * r₀} := by
        intro r hr
        obtain ⟨h, hπh, hhh⟩ := (Finset.mem_filter.mp hr).2
        let s : Q₃ := h * h₀⁻¹
        have hπs3 : π ⟨s.1, hQ₃_le s.2⟩ k₃ = k₃ := by
          have hs_eq : (⟨s.1, hQ₃_le s.2⟩ : H) = ⟨h.1, hQ₃_le h.2⟩ * (⟨h₀.1, hQ₃_le h₀.2⟩)⁻¹ := rfl
          rw [hs_eq, map_mul, map_inv, Equiv.Perm.mul_apply]
          have : (π ⟨h₀.1, hQ₃_le h₀.2⟩)⁻¹ k₃ = k₂ := (Equiv.symm_apply_eq _).mpr hπ₀.symm
          rw [this, hπh]
        obtain ⟨d, hd⟩ := hH_maps ⟨s.1, hQ₃_le s.2⟩ k₃
        rw [hπs3] at hd
        obtain ⟨k, hk⟩ := hQ₃_p s
        have hpow : ∀ m : ℕ, (s ^ m).1 e₃ = ((d : ZMod 7) ^ m) • e₃ := fun m => by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ', pow_succ']; change s.1 ((s ^ m).1 e₃) = _
            rw [ih, map_smul, hd, smul_smul, mul_comm]
        have hd_pow : (d : ZMod 7) ^ (3 ^ k) = 1 := by
          have h1 := hpow (3 ^ k); rw [hk] at h1
          have h2 : ((d : ZMod 7) ^ (3 ^ k) - 1) • e₃ = 0 := by rw [sub_smul, one_smul, ← h1]; exact sub_self _
          exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (hv_ne0 k₃))
        have hd_cube : (d : ZMod 7) = 1 ∨ (d : ZMod 7) = 2 ∨ (d : ZMod 7) = 4 := by
          have hord : orderOf d ∣ 3 ^ k := orderOf_dvd_iff_pow_eq_one.mpr (Units.ext hd_pow)
          have hord6 : orderOf d ∣ 6 := by
            have := orderOf_dvd_card (x := d); rwa [Fintype.card_units, ZMod.card] at this
          have hdvd3 : orderOf d ∣ 3 := by
            obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hord
            rw [hj] at hord6 ⊢
            have hj1 : j ≤ 1 := by
              by_contra hge
              have h9 : 9 ∣ 6 := dvd_trans (by simpa using Nat.pow_dvd_pow 3 (by omega : 2 ≤ j)) hord6
              omega
            exact Nat.pow_dvd_pow 3 hj1
          have hd3 : (d : ZMod 7) ^ 3 = 1 := congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp hdvd3)
          have hdec : ∀ x : ZMod 7, x ^ 3 = 1 → x = 1 ∨ x = 2 ∨ x = 4 := by decide
          exact hdec d hd3
        have hr_eq : r = (d : ZMod 7) * r₀ := by
          have h1 : h.1 e₂ = s.1 (h₀.1 e₂) := by
            change h.1 e₂ = h.1 (h₀.1.symm (h₀.1 e₂)); rw [h₀.1.symm_apply_apply]
          rw [hhh, hh₀, map_smul, hd, smul_smul, mul_comm] at h1
          have h2 : (r - (d : ZMod 7) * r₀) • e₃ = 0 := by rw [sub_smul, h1, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (hv_ne0 k₃))
        rcases hd_cube with h1 | h2 | h4
        · simp [hr_eq, h1]
        · simp [hr_eq, h2]
        · simp [hr_eq, h4]
      exact (Finset.card_le_card hsub).trans (by
        calc ({1 * r₀, 2 * r₀, 4 * r₀} : Finset (ZMod 7)).card
            ≤ ({2 * r₀, 4 * r₀} : Finset (ZMod 7)).card + 1 := Finset.card_insert_le _ _
          _ ≤ (({4 * r₀} : Finset (ZMod 7)).card + 1) + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 3 := by simp)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  obtain ⟨y₁, hy₁0, hy₁a⟩ : ∃ y₁ : ZMod 7, y₁ ≠ 0 ∧ y₁ + a ≠ 0 := by
    let F₁ : Finset (ZMod 7) := {0, -a}
    have hlt : F₁.card < (Finset.univ : Finset (ZMod 7)).card := by
      have h1 : F₁.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      rw [Finset.card_univ, ZMod.card]; omega
    obtain ⟨y₁, _, hy₁⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨y₁, fun h => hy₁ (by simp [F₁, h]), fun h => hy₁ (by simp [F₁, eq_neg_of_add_eq_zero_left h])⟩
  obtain ⟨y₂, hy₂0, hy₂b, hy₂S₂⟩ : ∃ y₂ : ZMod 7, y₂ ≠ 0 ∧ y₂ + b ≠ 0 ∧ ∀ r ∈ S₂, y₂ ≠ r * y₁ := by
    let F₂ : Finset (ZMod 7) := {0, -b} ∪ S₂.image (fun r => r * y₁)
    have hlt : F₂.card < (Finset.univ : Finset (ZMod 7)).card := by
      have h1 : F₂.card ≤ ({0, -b} : Finset (ZMod 7)).card + (S₂.image (fun r => r * y₁)).card :=
        Finset.card_union_le _ _
      have h2 : ({0, -b} : Finset (ZMod 7)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      have h3 : (S₂.image (fun r => r * y₁)).card ≤ S₂.card := Finset.card_image_le
      rw [Finset.card_univ, ZMod.card]; omega
    obtain ⟨y₂, _, hy₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨y₂, fun h => hy₂ (Finset.mem_union_left _ (by simp [h])),
      fun h => hy₂ (Finset.mem_union_left _ (by simp [eq_neg_of_add_eq_zero_left h])),
      fun r hr heq => hy₂ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hr, heq.symm⟩))⟩
  obtain ⟨y₃, hy₃0, hy₃c, hy₃S₃⟩ : ∃ y₃ : ZMod 7, y₃ ≠ 0 ∧ y₃ + c ≠ 0 ∧ ∀ r ∈ S₃, y₃ + c ≠ r * (y₂ + b) := by
    let F₃ : Finset (ZMod 7) := {0, -c} ∪ S₃.image (fun r => r * (y₂ + b) - c)
    have hlt : F₃.card < (Finset.univ : Finset (ZMod 7)).card := by
      have h1 : F₃.card ≤ ({0, -c} : Finset (ZMod 7)).card + (S₃.image (fun r => r * (y₂ + b) - c)).card :=
        Finset.card_union_le _ _
      have h2 : ({0, -c} : Finset (ZMod 7)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      have h3 : (S₃.image (fun r => r * (y₂ + b) - c)).card ≤ S₃.card := Finset.card_image_le
      rw [Finset.card_univ, ZMod.card]; omega
    obtain ⟨y₃, _, hy₃⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨y₃, fun h => hy₃ (Finset.mem_union_left _ (by simp [h])),
      fun h => hy₃ (Finset.mem_union_left _ (by simp [eq_neg_of_add_eq_zero_left h])),
      fun r hr heq => hy₃ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hr, by linear_combination -heq⟩))⟩
  let y : E := y₁ • e₁ + y₂ • e₂ + y₃ • e₃
  have hdiag_free : ∀ (h : H) (z₁ z₂ z₃ : ZMod 7), z₁ ≠ 0 → z₂ ≠ 0 → z₃ ≠ 0 →
      π h = 1 → h.1 (z₁ • e₁ + z₂ • e₂ + z₃ • e₃) = z₁ • e₁ + z₂ • e₂ + z₃ • e₃ → h.1 = 1 := by
    intro h z₁ z₂ z₃ hz₁ hz₂ hz₃ hπ1 hfix
    obtain ⟨d₁, hd₁⟩ := hH_maps h k₁
    obtain ⟨d₂, hd₂⟩ := hH_maps h k₂
    obtain ⟨d₃, hd₃⟩ := hH_maps h k₃
    rw [hπ1] at hd₁ hd₂ hd₃
    have hact : h.1 (z₁ • e₁ + z₂ • e₂ + z₃ • e₃) =
        (z₁ * (d₁ : ZMod 7)) • e₁ + (z₂ * (d₂ : ZMod 7)) • e₂ + (z₃ * (d₃ : ZMod 7)) • e₃ := by
      simp only [map_add, map_smul, e₁, e₂, e₃, hd₁, hd₂, hd₃, Equiv.Perm.one_apply, smul_smul]
    rw [hact] at hfix
    obtain ⟨hc1, hc2, hc3⟩ := huniq _ _ _ _ _ _ hfix
    have hd1_1 : (d₁ : ZMod 7) = 1 := mul_left_cancel₀ hz₁ (hc1.trans (mul_one z₁).symm)
    have hd2_1 : (d₂ : ZMod 7) = 1 := mul_left_cancel₀ hz₂ (hc2.trans (mul_one z₂).symm)
    have hd3_1 : (d₃ : ZMod 7) = 1 := mul_left_cancel₀ hz₃ (hc3.trans (mul_one z₃).symm)
    ext x
    obtain ⟨x₁, x₂, x₃, rfl⟩ := hspan_all x
    change h.1 (x₁ • e₁ + x₂ • e₂ + x₃ • e₃) = x₁ • e₁ + x₂ • e₂ + x₃ • e₃
    simp only [map_add, map_smul, e₁, e₂, e₃, hd₁, hd₂, hd₃, Equiv.Perm.one_apply,
      hd1_1, hd2_1, hd3_1, one_smul]
  have hy_reg2 : y ∈ Reg Q₂ := by
    intro u hu hfix
    let uH : H := ⟨u, hQ₂_le hu⟩
    have hπ3 : π uH k₃ = k₃ := hk₃_fix u hu
    rcases hall_k (π uH k₁) with h1 | h2 | h3
    · have hπ2 : π uH k₂ = k₂ := by
        rcases hall_k (π uH k₂) with ha | hb | hc
        · exfalso; exact hk12 ((π uH).injective (h1.trans ha.symm))
        · exact hb
        · exfalso; exact hk23 ((π uH).injective (hc.trans hπ3.symm))
      have hπ1 : π uH = 1 := by
        apply Equiv.ext; intro k; rcases hall_k k with rfl | rfl | rfl
        · exact h1
        · exact hπ2
        · exact hπ3
      exact hdiag_free uH y₁ y₂ y₃ hy₁0 hy₂0 hy₃0 hπ1 hfix
    · exfalso
      have hπ2 : π uH k₂ = k₁ := by
        rcases hall_k (π uH k₂) with ha | hb | hc
        · exact ha
        · exfalso; exact hk12 ((π uH).injective (h2.trans hb.symm))
        · exfalso; exact hk23 ((π uH).injective (hc.trans hπ3.symm))
      obtain ⟨c₁, hc₁⟩ := hH_maps uH k₁
      obtain ⟨c₂, hc₂⟩ := hH_maps uH k₂
      obtain ⟨c₃, hc₃⟩ := hH_maps uH k₃
      rw [h2] at hc₁; rw [hπ2] at hc₂; rw [hπ3] at hc₃
      have hact : u y = (y₂ * (c₂ : ZMod 7)) • e₁ + (y₁ * (c₁ : ZMod 7)) • e₂ + (y₃ * (c₃ : ZMod 7)) • e₃ := by
        change uH.1 (y₁ • e₁ + y₂ • e₂ + y₃ • e₃) = _
        simp only [map_add, map_smul, e₁, e₂, e₃, hc₁, hc₂, hc₃, smul_smul]; abel
      rw [hact] at hfix
      obtain ⟨_, heq2, _⟩ := huniq _ _ _ _ _ _ hfix
      have hmem : (c₁ : ZMod 7) ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, hu⟩, h2, hc₁⟩
      exact hy₂S₂ c₁ hmem (by rw [← heq2, mul_comm])
    · exfalso; exact hk13 ((π uH).injective (h3.trans hπ3.symm))
  have hy_reg3 : y + (t₃ - t₂) ∈ Reg Q₃ := by
    have hyd : y + (t₃ - t₂) = (y₁ + a) • e₁ + (y₂ + b) • e₂ + (y₃ + c) • e₃ := by
      simp only [y, hd_eq, add_smul]; abel
    rw [hyd]
    intro u hu hfix
    let uH : H := ⟨u, hQ₃_le hu⟩
    have hπ_not_swap : ∀ x : Fin 3, π uH x = x → π uH = 1 := by
      intro x hx
      obtain ⟨k, hk⟩ := hQ₃_p ⟨u, hu⟩
      have hpow : (π uH) ^ (3 ^ k) = 1 := by
        rw [← map_pow]
        have : uH ^ (3 ^ k) = 1 := Subtype.ext (congrArg (fun z : Q₃ => z.1) hk)
        rw [this, map_one]
      have hord : orderOf (π uH) ∣ 3 ^ k := orderOf_dvd_iff_pow_eq_one.mpr hpow
      have hdec : ∀ (τ : Equiv.Perm (Fin 3)) (j : Fin 3), τ j = j → τ ^ 2 = 1 := by decide
      have hord2 : orderOf (π uH) ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (hdec (π uH) x hx)
      have hcop : Nat.Coprime (3 ^ k) 2 := (by decide : Nat.Coprime 3 2).pow_left k
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop hord hord2)
    rcases hall_k (π uH k₂) with h1 | h2 | h3
    · exfalso
      have hπ1 : π uH k₁ = k₃ := by
        rcases hall_k (π uH k₁) with ha | hb | hc
        · exfalso; have := hπ_not_swap k₁ ha; rw [this] at h1; exact hk12 h1.symm
        · exfalso; have hfix3 : π uH k₃ = k₃ := by
            rcases hall_k (π uH k₃) with h3a | h3b | h3c
            · exfalso; exact hk23 ((π uH).injective (h1.trans h3a.symm))
            · exfalso; exact hk13 ((π uH).injective (hb.trans h3b.symm))
            · exact h3c
          have := hπ_not_swap k₃ hfix3; rw [this] at h1; exact hk12 h1.symm
        · exact hc
      have hπ3 : π uH k₃ = k₂ := by
        rcases hall_k (π uH k₃) with ha | hb | hc
        · exfalso; exact hk23 ((π uH).injective (h1.trans ha.symm))
        · exact hb
        · exfalso; have := hπ_not_swap k₃ hc; rw [this] at h1; exact hk12 h1.symm
      have huinv : u⁻¹ ∈ Q₃ := Q₃.inv_mem hu
      have hfix_inv : u⁻¹ ((y₁ + a) • e₁ + (y₂ + b) • e₂ + (y₃ + c) • e₃) =
          (y₁ + a) • e₁ + (y₂ + b) • e₂ + (y₃ + c) • e₃ := by
        have := congrArg (fun z : E => u⁻¹ z) hfix
        exact this.symm.trans (u.symm_apply_apply _)
      let uinvH : H := ⟨u⁻¹, hQ₃_le huinv⟩
      have huinv_eq : uinvH = uH⁻¹ := rfl
      have hπinv2 : π uinvH k₂ = k₃ := by
        rw [huinv_eq, map_inv]; exact (Equiv.symm_apply_eq _).mpr hπ3.symm
      have hπinv3 : π uinvH k₃ = k₁ := by
        rw [huinv_eq, map_inv]; exact (Equiv.symm_apply_eq _).mpr hπ1.symm
      have hπinv1 : π uinvH k₁ = k₂ := by
        rw [huinv_eq, map_inv]; exact (Equiv.symm_apply_eq _).mpr h1.symm
      obtain ⟨c₁, hc₁⟩ := hH_maps uinvH k₁
      obtain ⟨c₂, hc₂⟩ := hH_maps uinvH k₂
      obtain ⟨c₃, hc₃⟩ := hH_maps uinvH k₃
      rw [hπinv1] at hc₁; rw [hπinv2] at hc₂; rw [hπinv3] at hc₃
      have hact : u⁻¹ ((y₁ + a) • e₁ + (y₂ + b) • e₂ + (y₃ + c) • e₃) =
          ((y₃ + c) * (c₃ : ZMod 7)) • e₁ + ((y₁ + a) * (c₁ : ZMod 7)) • e₂ + ((y₂ + b) * (c₂ : ZMod 7)) • e₃ := by
        change uinvH.1 ((y₁ + a) • e₁ + (y₂ + b) • e₂ + (y₃ + c) • e₃) = _
        simp only [map_add, map_smul, e₁, e₂, e₃, hc₁, hc₂, hc₃, smul_smul]; abel
      rw [hact] at hfix_inv
      obtain ⟨_, _, heq3⟩ := huniq _ _ _ _ _ _ hfix_inv
      have hmem : (c₂ : ZMod 7) ∈ S₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u⁻¹, huinv⟩, hπinv2, hc₂⟩
      exact hy₃S₃ c₂ hmem (by rw [← heq3, mul_comm])
    · exact hdiag_free uH (y₁ + a) (y₂ + b) (y₃ + c) hy₁a hy₂b hy₃c (hπ_not_swap k₂ h2) hfix
    · exfalso
      have hπ3 : π uH k₃ = k₁ := by
        rcases hall_k (π uH k₃) with ha | hb | hc
        · exact ha
        · exfalso; have hfix1 : π uH k₁ = k₁ := by
            rcases hall_k (π uH k₁) with h1a | h1b | h1c
            · exact h1a
            · exfalso; exact hk13 ((π uH).injective (h1b.trans hb.symm))
            · exfalso; exact hk12 ((π uH).injective (h1c.trans h3.symm))
          have := hπ_not_swap k₁ hfix1; rw [this] at h3; exact hk23 h3
        · exfalso; exact hk23 ((π uH).injective (h3.trans hc.symm))
      have hπ1 : π uH k₁ = k₂ := by
        rcases hall_k (π uH k₁) with ha | hb | hc
        · exfalso; have := hπ_not_swap k₁ ha; rw [this] at h3; exact hk23 h3
        · exact hb
        · exfalso; exact hk12 ((π uH).injective (hc.trans h3.symm))
      obtain ⟨c₁, hc₁⟩ := hH_maps uH k₁
      obtain ⟨c₂, hc₂⟩ := hH_maps uH k₂
      obtain ⟨c₃, hc₃⟩ := hH_maps uH k₃
      rw [hπ1] at hc₁; rw [h3] at hc₂; rw [hπ3] at hc₃
      have hact : u ((y₁ + a) • e₁ + (y₂ + b) • e₂ + (y₃ + c) • e₃) =
          ((y₃ + c) * (c₃ : ZMod 7)) • e₁ + ((y₁ + a) * (c₁ : ZMod 7)) • e₂ + ((y₂ + b) * (c₂ : ZMod 7)) • e₃ := by
        change uH.1 ((y₁ + a) • e₁ + (y₂ + b) • e₂ + (y₃ + c) • e₃) = _
        simp only [map_add, map_smul, e₁, e₂, e₃, hc₁, hc₂, hc₃, smul_smul]; abel
      rw [hact] at hfix
      obtain ⟨_, _, heq3⟩ := huniq _ _ _ _ _ _ hfix
      have hmem : (c₂ : ZMod 7) ∈ S₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, hu⟩, h3, hc₂⟩
      exact hy₃S₃ c₂ hmem (by rw [← heq3, mul_comm])
  refine ⟨y - t₂, fun i hpi7 => ?_⟩
  by_cases h2 : p i = 2
  · have hex : ∃ j, p j = 2 := ⟨i, h2⟩
    have hi_eq : Classical.choose hex = i := hp_inj ((Classical.choose_spec hex).trans h2.symm)
    have hQeq : Q₂ = Q i := by simp only [Q₂, dif_pos hex, hi_eq]
    have hteq : t₂ = t i := by simp only [t₂, dif_pos hex, hi_eq]
    rw [← hQeq, ← hteq, add_sub_cancel]
    exact reg_subset_good Q₂ (w i) hy_reg2
  · by_cases h3 : p i = 3
    · have hex : ∃ j, p j = 3 := ⟨i, h3⟩
      have hi_eq : Classical.choose hex = i := hp_inj ((Classical.choose_spec hex).trans h3.symm)
      have hQeq : Q₃ = Q i := by simp only [Q₃, dif_pos hex, hi_eq]
      have hteq : t₃ = t i := by simp only [t₃, dif_pos hex, hi_eq]
      rw [← hQeq, ← hteq]
      have heq : t₃ + (y - t₂) = y + (t₃ - t₂) := by abel
      rw [heq]
      exact reg_subset_good Q₃ (w i) hy_reg3
    · have hQbot : Q i = ⊥ := by
        have : Fact (p i).Prime := ⟨hp_prime i⟩
        obtain ⟨m, hm⟩ := (hQp i).exists_card_eq
        have hdvd : (p i) ^ m ∣ 1296 := by
          rw [← hm]
          have h1 : Nat.card (Q i) ∣ Nat.card H :=
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hQH i)).symm.toEquiv ▸
              Subgroup.card_subgroup_dvd_card ((Q i).subgroupOf H)
          exact h1.trans hH_dvd
        have hm0 : m = 0 := by
          by_contra hmne
          have hpdvd : p i ∣ 1296 := dvd_trans (dvd_pow_self (p i) hmne) hdvd
          have hcop : Nat.Coprime (p i) 1296 := by
            have h1296 : (1296 : ℕ) = 2 ^ 4 * 3 ^ 4 := by norm_num
            rw [h1296]
            exact (((Nat.coprime_primes (hp_prime i) Nat.prime_two).mpr h2).pow_right 4).mul_right
              (((Nat.coprime_primes (hp_prime i) Nat.prime_three).mpr h3).pow_right 4)
          exact (hp_prime i).ne_one (Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hpdvd)
        rw [hm0, pow_zero] at hm
        exact Subgroup.card_eq_one.mp hm
      rw [hQbot, good_of_eq_bot]; trivial

/-- Step 1 of Case 3 for `(dim E = 3, r = 7)`: if a maximal abelian normal subgroup `A ⊴ H`
acts by scalars and `A ≠ ⊤`, then a minimal normal subgroup of `H ⧸ A` lifts to `E_grp ⊴ H`
with `E_grp / A` elementary abelian of exponent `3`, `Z(E_grp) = A`, and `3 ∣ |A|`. -/
lemma r7_scalar_minimal_normal (hdim : Module.finrank (ZMod 7) E = 3)
    (H : Subgroup (E ≃ₗ[ZMod 7] E)) [Group.IsSolvable H]
    (A : Subgroup H) (hA_norm : A.Normal)
    (hA_max : ∀ B : Subgroup H, B.Normal → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → A ≤ B → B = A)
    (hA_scalar : ∀ a ∈ A, ∃ c : ZMod 7, ∀ x : E, a.1 x = c • x)
    (hA_ne_top : A ≠ ⊤) :
    ∃ E_grp : Subgroup H,
      E_grp.Normal ∧ A ≤ E_grp ∧ E_grp ≠ A ∧
      (∀ x ∈ E_grp, x ^ 3 ∈ A) ∧
      (∀ x ∈ E_grp, ∀ y ∈ E_grp, x * y * x⁻¹ * y⁻¹ ∈ A ∧ (x * y * x⁻¹ * y⁻¹) ^ 3 = 1) ∧
      (∃ x ∈ E_grp, ∃ y ∈ E_grp, x * y * x⁻¹ * y⁻¹ ≠ 1) ∧
      (∀ x ∈ E_grp, (∀ y ∈ E_grp, x * y = y * x) → x ∈ A) ∧
      3 ∣ Nat.card A := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod 7] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod 7] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype H := Fintype.ofFinite H
  have : A.Normal := hA_norm
  have hE_nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ZMod 7) (by omega)
  have hA_cent : ∀ a ∈ A, ∀ h : H, a * h = h * a := by
    intro a ha h
    obtain ⟨c, hc⟩ := hA_scalar a ha
    apply Subtype.ext; ext x
    change a.1 (h.1 x) = h.1 (a.1 x)
    rw [hc (h.1 x), hc x, map_smul]
  have hQA_nt : Nontrivial (H ⧸ A) := by
    obtain ⟨h, hh⟩ : ∃ h : H, h ∉ A := by
      by_contra hall; push Not at hall; exact hA_ne_top (eq_top_iff.mpr fun x _ => hall x)
    exact ⟨⟨1, (h : H ⧸ A), fun heq => hh ((QuotientGroup.eq_one_iff h).mp heq.symm)⟩⟩
  let S : Set (Subgroup (H ⧸ A)) := {M | M.Normal ∧ M ≠ ⊥}
  obtain ⟨M, ⟨hM_norm, hM_ne⟩, hM_min⟩ :=
    Set.Finite.exists_minimalFor id S (Set.toFinite S) ⟨⊤, inferInstance, top_ne_bot⟩
  have hM_ab : ∀ x ∈ M, ∀ y ∈ M, x * y = y * x := by
    have hcomm_bot : ⁅M, M⁆ = ⊥ := by
      by_contra hne
      have hlt := Group.IsSolvable.commutator_lt_of_ne_bot hM_ne
      exact hlt.not_ge (hM_min ⟨inferInstance, hne⟩ hlt.le)
    intro x hx y hy
    have hmem : x * y * x⁻¹ * y⁻¹ ∈ ⁅M, M⁆ := Subgroup.commutator_mem_commutator hx hy
    rw [hcomm_bot, Subgroup.mem_bot] at hmem
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = 1 * (y * x) := by rw [hmem]
      _ = y * x := one_mul _
  -- M is elementary abelian of some prime exponent q
  have hM_card_ne1 : Nat.card M ≠ 1 := (M.one_lt_card_iff_ne_bot.mpr hM_ne).ne'
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hM_card_ne1
  have : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨zM, hzM⟩ := exists_prime_orderOf_dvd_card (G := M) q (by rwa [← Nat.card_eq_fintype_card])
  let W : Subgroup (H ⧸ A) :=
    { carrier := {m | m ∈ M ∧ m ^ q = 1}
      one_mem' := ⟨M.one_mem, one_pow q⟩
      mul_mem' := fun {a b} ha hb => ⟨M.mul_mem ha.1 hb.1, by
        rw [Commute.mul_pow (hM_ab a ha.1 b hb.1) q, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨M.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hW_norm : W.Normal := ⟨fun m hm g => ⟨hM_norm.conj_mem m hm.1 g, by
    change (MulAut.conj g m) ^ q = 1; rw [← map_pow, hm.2, map_one]⟩⟩
  have hW_ne : W ≠ ⊥ := by
    intro hbot
    have hzW : (zM : H ⧸ A) ∈ W := ⟨zM.2, by
      have h1 : zM ^ q = 1 := hzM ▸ pow_orderOf_eq_one zM
      exact congrArg Subtype.val h1⟩
    rw [hbot, Subgroup.mem_bot] at hzW
    have hz1 : zM = 1 := Subtype.ext hzW
    rw [hz1, orderOf_one] at hzM
    exact hq_prime.ne_one hzM.symm
  have hM_exp_q : ∀ m ∈ M, m ^ q = 1 := fun m hm =>
    (hM_min ⟨hW_norm, hW_ne⟩ (fun _ h => h.1) hm).2
  -- Lift M to E_grp ⊴ H
  let E_grp : Subgroup H := M.comap (QuotientGroup.mk' A)
  have hE_norm : E_grp.Normal := ⟨fun x hx h => by
    change QuotientGroup.mk' A (h * x * h⁻¹) ∈ M
    rw [map_mul, map_mul, map_inv]
    exact hM_norm.conj_mem _ hx (QuotientGroup.mk' A h)⟩
  have hAE : A ≤ E_grp := fun a ha => by
    change (a : H ⧸ A) ∈ M
    rw [(QuotientGroup.eq_one_iff a).mpr ha]; exact M.one_mem
  have hE_neA : E_grp ≠ A := by
    intro heq
    obtain ⟨m, hmM, hm1⟩ : ∃ m ∈ M, m ≠ 1 := by
      by_contra hall; push Not at hall; exact hM_ne (eq_bot_iff.mpr fun x hx => hall x hx)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective A m
    have hxE : x ∈ E_grp := hmM
    rw [heq] at hxE
    exact hm1 ((QuotientGroup.eq_one_iff x).mpr hxE)
  have hE_powq : ∀ x ∈ E_grp, x ^ q ∈ A := fun x hx =>
    (QuotientGroup.eq_one_iff (x ^ q)).mp (by
      have h1 := hM_exp_q (QuotientGroup.mk' A x) hx
      change (x : H ⧸ A) ^ q = 1 at h1
      simpa only [QuotientGroup.mk_pow] using h1)
  have hE_commA : ∀ x ∈ E_grp, ∀ y ∈ E_grp, x * y * x⁻¹ * y⁻¹ ∈ A := fun x hx y hy =>
    (QuotientGroup.eq_one_iff _).mp (by
      have h1 : (x : H ⧸ A) * (y : H ⧸ A) = (y : H ⧸ A) * (x : H ⧸ A) := hM_ab _ hx _ hy
      change (x : H ⧸ A) * (y : H ⧸ A) * (x : H ⧸ A)⁻¹ * (y : H ⧸ A)⁻¹ = 1
      rw [h1]; group)
  -- Determinant check: every commutator [x, y] ∈ A has [x, y] ^ 3 = 1!
  let bas : Module.Basis (Fin 3) (ZMod 7) E := (Module.finBasis (ZMod 7) E).reindex (finCongr hdim)
  have hE_comm3 : ∀ x ∈ E_grp, ∀ y ∈ E_grp, (x * y * x⁻¹ * y⁻¹) ^ 3 = 1 := by
    intro x hx y hy
    let z : H := x * y * x⁻¹ * y⁻¹
    obtain ⟨c, hc⟩ := hA_scalar z (hE_commA x hx y hy)
    have hMz_smul : LinearMap.toMatrix bas bas z.1.toLinearMap = c • (1 : Matrix (Fin 3) (Fin 3) (ZMod 7)) := by
      have h1 : z.1.toLinearMap = c • (1 : Module.End (ZMod 7) E) := by ext v; exact hc v
      rw [h1, map_smul, LinearMap.toMatrix_one]
    have hdet1 : (LinearMap.toMatrix bas bas z.1.toLinearMap).det = c ^ 3 := by
      rw [hMz_smul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    have hdet2 : (LinearMap.toMatrix bas bas z.1.toLinearMap).det = 1 := by
      let Mx := LinearMap.toMatrix bas bas x.1.toLinearMap
      let My := LinearMap.toMatrix bas bas y.1.toLinearMap
      let Mxi := LinearMap.toMatrix bas bas x⁻¹.1.toLinearMap
      let Myi := LinearMap.toMatrix bas bas y⁻¹.1.toLinearMap
      have hxx : Mx * Mxi = 1 := by
        rw [← LinearMap.toMatrix_mul]
        have : x.1.toLinearMap * x⁻¹.1.toLinearMap = 1 := by ext v; exact x.1.apply_symm_apply v
        rw [this, LinearMap.toMatrix_one]
      have hyy : My * Myi = 1 := by
        rw [← LinearMap.toMatrix_mul]
        have : y.1.toLinearMap * y⁻¹.1.toLinearMap = 1 := by ext v; exact y.1.apply_symm_apply v
        rw [this, LinearMap.toMatrix_one]
      have hMz_mul : LinearMap.toMatrix bas bas z.1.toLinearMap = Mx * My * Mxi * Myi := by
        have h1 : z.1.toLinearMap =
            x.1.toLinearMap * y.1.toLinearMap * x⁻¹.1.toLinearMap * y⁻¹.1.toLinearMap := by
          ext v; rfl
        rw [h1, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul]
      rw [hMz_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
      have hdx : Mx.det * Mxi.det = 1 := by rw [← Matrix.det_mul, hxx, Matrix.det_one]
      have hdy : My.det * Myi.det = 1 := by rw [← Matrix.det_mul, hyy, Matrix.det_one]
      calc Mx.det * My.det * Mxi.det * Myi.det
          = (Mx.det * Mxi.det) * (My.det * Myi.det) := by ring
        _ = 1 * 1 := by rw [hdx, hdy]
        _ = 1 := one_mul 1
    have hc3 : c ^ 3 = 1 := hdet1.symm.trans hdet2
    apply Subtype.ext; ext v
    have hpow : ∀ n : ℕ, (z ^ n).1 v = (c ^ n) • v := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', pow_succ']; change z.1 ((z ^ n).1 v) = _; rw [ih, map_smul, hc, smul_smul, mul_comm]
    rw [hpow 3, hc3, one_smul]; rfl
  -- By maximality of A, E_grp is non-abelian!
  have hE_nonab : ∃ x ∈ E_grp, ∃ y ∈ E_grp, x * y * x⁻¹ * y⁻¹ ≠ 1 := by
    by_contra hall; push Not at hall
    have hE_ab : ∀ x ∈ E_grp, ∀ y ∈ E_grp, x * y = y * x := fun x hx y hy => by
      have h1 := hall x hx y hy
      calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
        _ = 1 * (y * x) := by rw [h1]
        _ = y * x := one_mul _
    exact hE_neA (hA_max E_grp hE_norm hE_ab hAE)
  -- Bilinearity of commutators -> [x ^ q, y] = [x, y] ^ q -> q = 3!
  have hcomm_pow : ∀ x ∈ E_grp, ∀ y ∈ E_grp, ∀ k : ℕ,
      (x ^ k) * y * (x ^ k)⁻¹ * y⁻¹ = (x * y * x⁻¹ * y⁻¹) ^ k := by
    intro x hx y hy k
    induction k with
    | zero => group
    | succ k ih =>
      have hzk : x ^ k * y * (x ^ k)⁻¹ * y⁻¹ ∈ A := hE_commA _ (E_grp.pow_mem hx k) y hy
      have hcomm_xk : (x ^ k * y * (x ^ k)⁻¹ * y⁻¹) * x = x * (x ^ k * y * (x ^ k)⁻¹ * y⁻¹) :=
        hA_cent _ hzk x
      calc x ^ (k + 1) * y * (x ^ (k + 1))⁻¹ * y⁻¹
          = x * (x ^ k * y * (x ^ k)⁻¹ * y⁻¹) * y * x⁻¹ * y⁻¹ := by rw [pow_succ', mul_inv_rev]; group
        _ = (x ^ k * y * (x ^ k)⁻¹ * y⁻¹) * (x * y * x⁻¹ * y⁻¹) := by rw [← hcomm_xk]; group
        _ = (x * y * x⁻¹ * y⁻¹) ^ k * (x * y * x⁻¹ * y⁻¹) := by rw [ih]
        _ = (x * y * x⁻¹ * y⁻¹) ^ (k + 1) := (pow_succ _ k).symm
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hE_nonab
  have hord3 : orderOf (x₀ * y₀ * x₀⁻¹ * y₀⁻¹) = 3 := by
    have hdvd : orderOf (x₀ * y₀ * x₀⁻¹ * y₀⁻¹) ∣ 3 :=
      orderOf_dvd_iff_pow_eq_one.mpr (hE_comm3 x₀ hx₀ y₀ hy₀)
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
    · exfalso; exact hxy₀ (orderOf_eq_one_iff.mp h1)
    · exact h3
  have hq3 : q = 3 := by
    have hpowq : (x₀ * y₀ * x₀⁻¹ * y₀⁻¹) ^ q = 1 := by
      rw [← hcomm_pow x₀ hx₀ y₀ hy₀ q]
      have hc := hA_cent (x₀ ^ q) (hE_powq x₀ hx₀) y₀
      calc x₀ ^ q * y₀ * (x₀ ^ q)⁻¹ * y₀⁻¹ = y₀ * x₀ ^ q * (x₀ ^ q)⁻¹ * y₀⁻¹ := by rw [hc]
        _ = 1 := by group
    have h3dvdq : 3 ∣ q := hord3 ▸ orderOf_dvd_iff_pow_eq_one.mpr hpowq
    rcases (Nat.dvd_prime hq_prime).mp h3dvdq with h1 | h3
    · omega
    · exact h3.symm
  rw [hq3] at hE_powq
  -- Z(E_grp) = A by minimality of M!
  have hE_center : ∀ x ∈ E_grp, (∀ y ∈ E_grp, x * y = y * x) → x ∈ A := by
    let Z : Subgroup H :=
      { carrier := {x | x ∈ E_grp ∧ ∀ y ∈ E_grp, x * y = y * x}
        one_mem' := ⟨E_grp.one_mem, fun y _ => by rw [one_mul, mul_one]⟩
        mul_mem' := fun {a b} ha hb => ⟨E_grp.mul_mem ha.1 hb.1, fun y hy => by
          rw [mul_assoc, hb.2 y hy, ← mul_assoc, ha.2 y hy, mul_assoc]⟩
        inv_mem' := fun {a} ha => ⟨E_grp.inv_mem ha.1, fun y hy => by
          have h1 := ha.2 y hy
          calc a⁻¹ * y = a⁻¹ * (y * a) * a⁻¹ := by group
            _ = a⁻¹ * (a * y) * a⁻¹ := by rw [h1]
            _ = y * a⁻¹ := by group⟩ }
    have hZ_norm : Z.Normal := ⟨fun x hx h => ⟨hE_norm.conj_mem x hx.1 h, fun y hy => by
      have hy' : h⁻¹ * y * h ∈ E_grp := by simpa using hE_norm.conj_mem y hy h⁻¹
      have h1 := hx.2 _ hy'
      calc h * x * h⁻¹ * y = h * (x * (h⁻¹ * y * h)) * h⁻¹ := by group
        _ = h * ((h⁻¹ * y * h) * x) * h⁻¹ := by rw [h1]
        _ = y * (h * x * h⁻¹) := by group⟩⟩
    let ZM : Subgroup (H ⧸ A) := Z.map (QuotientGroup.mk' A)
    have hZM_norm : ZM.Normal := ⟨by
      rintro _ ⟨x, hx, rfl⟩ g
      obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective A g
      refine ⟨h * x * h⁻¹, hZ_norm.conj_mem x hx h, ?_⟩
      simp [map_mul, map_inv]⟩
    have hZM_le : ZM ≤ M := by rintro _ ⟨x, hx, rfl⟩; exact hx.1
    have hZM_bot : ZM = ⊥ := by
      by_contra hne
      have hMle : M ≤ ZM := hM_min ⟨hZM_norm, hne⟩ hZM_le
      have hx₀M : QuotientGroup.mk' A x₀ ∈ ZM := hMle hx₀
      obtain ⟨z, hzZ, hzx⟩ := hx₀M
      have ha : x₀ * z⁻¹ ∈ A := (QuotientGroup.eq_one_iff _).mp (by
        change (x₀ : H ⧸ A) * (z : H ⧸ A)⁻¹ = 1
        have hzx' : (z : H ⧸ A) = (x₀ : H ⧸ A) := hzx
        rw [hzx', mul_inv_cancel])
      have hcomm_x₀y₀ : x₀ * y₀ = y₀ * x₀ := by
        have h1 := hA_cent (x₀ * z⁻¹) ha y₀
        have h2 := hzZ.2 y₀ hy₀
        calc x₀ * y₀ = (x₀ * z⁻¹) * (z * y₀) := by group
          _ = (x₀ * z⁻¹) * (y₀ * z) := by rw [h2]
          _ = ((x₀ * z⁻¹) * y₀) * z := by group
          _ = (y₀ * (x₀ * z⁻¹)) * z := by rw [h1]
          _ = y₀ * x₀ := by group
      exact hxy₀ (by rw [hcomm_x₀y₀]; group)
    intro x hx hcent
    have hmem : QuotientGroup.mk' A x ∈ ZM := ⟨x, ⟨hx, hcent⟩, rfl⟩
    rw [hZM_bot, Subgroup.mem_bot] at hmem
    exact (QuotientGroup.eq_one_iff x).mp hmem
  -- 3 ∣ Nat.card A since [x₀, y₀] ∈ A has order 3!
  have h3A : 3 ∣ Nat.card A := by
    let zA : A := ⟨x₀ * y₀ * x₀⁻¹ * y₀⁻¹, hE_commA x₀ hx₀ y₀ hy₀⟩
    have hordA : orderOf zA = 3 := (Subgroup.orderOf_coe zA).symm.trans hord3
    rw [← hordA, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
  exact ⟨E_grp, hE_norm, hAE, hE_neA, hE_powq, fun x hx y hy => ⟨hE_commA x hx y hy, hE_comm3 x hx y hy⟩,
    ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩, hE_center, h3A⟩

/-- Helper for Case 3: any abelian `3`-subgroup `P ≤ GL(E)` on `dim E = 3` (`r = 7`)
either has `Nat.card P ≤ 9`, or has `Nat.card P = 27` and splits `E = L₁ ⊕ L₂ ⊕ L₃`
with 3 distinct characters distinguishing the 3 lines. -/
lemma r7_abelian_three_group_bound (hdim : Module.finrank (ZMod 7) E = 3)
    (P : Subgroup (E ≃ₗ[ZMod 7] E)) (hPp : IsPGroup 3 P)
    (hPab : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a) :
    Nat.card P ≤ 9 ∨
    (Nat.card P = 27 ∧ ∃ (e : Fin 3 → E), LinearIndependent (ZMod 7) e ∧
      (∀ g ∈ P, ∀ i : Fin 3, ∃ c : ZMod 7, g (e i) = c • e i) ∧
      (∀ i j : Fin 3, i ≠ j → ∃ g ∈ P, ∀ c : ZMod 7, ¬ (g (e i) = c • e i ∧ g (e j) = c • e j))) := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod 7] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod 7] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype P := Fintype.ofFinite P
  have h37 : (3 : ℕ) ≠ 7 := by decide
  -- Helper: any abelian 3-group Q acting irreducibly on a d-dim ZMod 7 space has |Q| ∣ 7^d - 1!
  have hirred_dvd : ∀ {V : Type _} [AddCommGroup V] [Module (ZMod 7) V] [Finite V]
      (Q : Subgroup (V ≃ₗ[ZMod 7] V)), IsPGroup 3 Q → (∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a) →
      (∀ M : Submodule (ZMod 7) V, (∀ q ∈ Q, ∀ x ∈ M, q x ∈ M) → M = ⊥ ∨ M = ⊤) →
      0 < Module.finrank (ZMod 7) V → Nat.card Q ∣ 7 ^ Module.finrank (ZMod 7) V - 1 := by
    intro V _ _ _ Q hQp hQab hQirred hdpos
    have : Finite (V ≃ₗ[ZMod 7] V) :=
      Finite.of_injective (fun f : V ≃ₗ[ZMod 7] V => (f : V → V))
        (fun f g h => LinearEquiv.ext (congrFun h))
    let : Fintype V := Fintype.ofFinite V
    let : Fintype Q := Fintype.ofFinite Q
    have hVnt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 7) hdpos
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    have hfree : ∀ q : Q, ∀ x : V, x ≠ 0 → q.1 x = x → q = 1 := by
      intro q x hx0 hfix
      let F : Submodule (ZMod 7) V :=
        { carrier := {y | q.1 y = y}
          add_mem' := fun {a b} ha hb => by change q.1 (a + b) = a + b; rw [map_add, ha, hb]
          zero_mem' := map_zero _
          smul_mem' := fun c a ha => by change q.1 (c • a) = c • a; rw [map_smul, ha] }
      have hFinv : ∀ g ∈ Q, ∀ y ∈ F, g y ∈ F := fun g hg y hy => by
        change q.1 (g y) = g y
        have hc := congrArg (fun f : V ≃ₗ[ZMod 7] V => f y) (hQab q.1 q.2 g hg)
        change q.1 (g y) = g (q.1 y) at hc
        rw [hc, hy]
      rcases hQirred F hFinv with hbot | htop
      · exfalso
        have hmem : x ∈ F := hfix
        rw [hbot, Submodule.mem_bot] at hmem; exact hx0 hmem
      · apply Subtype.ext; ext y
        have hmem : y ∈ F := htop ▸ Submodule.mem_top
        exact hmem
    -- Q acts freely on V \ {0}, so |Q| ∣ |V \ {0}| = 7^d - 1!
    let Vnz := {x : V // x ≠ 0}
    let : MulAction Q Vnz :=
      { smul := fun q x => ⟨q.1 x.1, fun h => x.2 (q.1.injective (h.trans (map_zero _).symm))⟩
        one_smul := fun x => Subtype.ext rfl
        mul_smul := fun a b x => Subtype.ext rfl }
    have hstab1 : ∀ x : Vnz, Nat.card (MulAction.stabilizer Q x) = 1 := fun x => by
      apply Subgroup.card_eq_one.mpr
      rw [eq_bot_iff]; intro q hq
      exact hfree q x.1 x.2 (congrArg Subtype.val hq)
    have hdvd_nz : Nat.card Q ∣ Nat.card Vnz := by
      let e := MulAction.selfEquivSigmaOrbitsQuotientStabilizer Q Vnz
      have hcard : Nat.card Vnz = ∑ ω : MulAction.orbitRel.Quotient Q Vnz,
          Nat.card (Q ⧸ MulAction.stabilizer Q ω.out) := by
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
        exact Finset.sum_congr rfl fun ω _ => (Nat.card_eq_fintype_card).symm
      have heach : ∀ ω : MulAction.orbitRel.Quotient Q Vnz,
          Nat.card (Q ⧸ MulAction.stabilizer Q ω.out) = Nat.card Q := fun ω => by
        have h1 := Subgroup.index_mul_card (MulAction.stabilizer Q ω.out)
        rw [Subgroup.index_eq_card, hstab1 ω.out, mul_one] at h1; exact h1
      rw [hcard]
      simp only [heach, Finset.sum_const, smul_eq_mul]
      exact dvd_mul_left _ _
    have hVnz_card : Nat.card Vnz = 7 ^ Module.finrank (ZMod 7) V - 1 := by
      rw [Nat.card_eq_fintype_card, card_ne_zero_eq, ← Nat.card_eq_fintype_card,
        natCard_eq_pow_finrank_top (r := 7) (E := V)]
    rwa [hVnz_card] at hdvd_nz
  by_cases hPirred : ∀ M : Submodule (ZMod 7) E, (∀ g ∈ P, ∀ x ∈ M, g x ∈ M) → M = ⊥ ∨ M = ⊤
  · left
    have hdvd : Nat.card P ∣ 342 := by
      have h1 := hirred_dvd (V := E) P hPp hPab hPirred (hdim ▸ by norm_num)
      rw [hdim] at h1; exact h1
    obtain ⟨k, hk⟩ := hPp.exists_card_eq
    rw [hk] at hdvd ⊢
    have hk2 : k ≤ 2 := by
      by_contra hge
      have h27 : 27 ∣ 342 := dvd_trans (by simpa using Nat.pow_dvd_pow 3 (by omega : 3 ≤ k)) hdvd
      norm_num at h27
    exact (Nat.pow_le_pow_right (by norm_num) hk2).trans (by norm_num)
  · push Not at hPirred
    obtain ⟨U₀, hU₀inv, hU₀ne, hU₀top⟩ := hPirred
    obtain ⟨W₀, hUW, hW₀inv⟩ := exists_invariant_compl P (card_ne_zero_zmod h37 P hPp) U₀ hU₀inv
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U₀ W₀
    rw [hUW.codisjoint.eq_top, hUW.disjoint.eq_bot, finrank_top, finrank_bot, hdim] at hsum
    have hU₀pos : 0 < Module.finrank (ZMod 7) U₀ := by
      by_contra h0; exact hU₀ne (Submodule.finrank_eq_zero.mp (by omega : Module.finrank (ZMod 7) U₀ = 0))
    have hW₀pos : 0 < Module.finrank (ZMod 7) W₀ := by
      by_contra h0
      have hWbot := Submodule.finrank_eq_zero.mp (by omega : Module.finrank (ZMod 7) W₀ = 0)
      have hUtop : U₀ = ⊤ := by rw [← hUW.codisjoint.eq_top, hWbot, sup_bot_eq]
      exact hU₀top hUtop
    -- WLOG U has dim 1 and W has dim 2!
    have hex12 : ∃ (U W : Submodule (ZMod 7) E), IsCompl U W ∧
        Module.finrank (ZMod 7) U = 1 ∧ Module.finrank (ZMod 7) W = 2 ∧
        (∀ g ∈ P, ∀ x ∈ U, g x ∈ U) ∧ (∀ g ∈ P, ∀ x ∈ W, g x ∈ W) := by
      by_cases h1 : Module.finrank (ZMod 7) U₀ = 1
      · exact ⟨U₀, W₀, hUW, h1, by omega, hU₀inv, hW₀inv⟩
      · exact ⟨W₀, U₀, hUW.symm, by omega, by omega, hW₀inv, hU₀inv⟩
    obtain ⟨U, W, hUW12, hU1, hW2, hUinv, hWinv⟩ := hex12
    have : Finite (U ≃ₗ[ZMod 7] U) := Finite.of_injective (fun f : U ≃ₗ[ZMod 7] U => (f : U → U))
      (fun a b h => LinearEquiv.ext (congrFun h))
    have : Finite (W ≃ₗ[ZMod 7] W) := Finite.of_injective (fun f : W ≃ₗ[ZMod 7] W => (f : W → W))
      (fun a b h => LinearEquiv.ext (congrFun h))
    let φU := restrictHom P U hUinv
    let φW := restrictHom P W hWinv
    have hφU_card : Nat.card φU.range ∣ 3 := by
      have hU_irred : ∀ M : Submodule (ZMod 7) U, (∀ q ∈ φU.range, ∀ x ∈ M, q x ∈ M) → M = ⊥ ∨ M = ⊤ := by
        intro M _
        have hle := hU1 ▸ Submodule.finrank_le M
        by_cases h0 : Module.finrank (ZMod 7) M = 0
        · left; exact Submodule.finrank_eq_zero.mp h0
        · right; exact Submodule.eq_top_of_finrank_eq (by omega)
      have hUp : IsPGroup 3 φU.range := hPp.of_surjective φU.rangeRestrict φU.rangeRestrict_surjective
      have hUab : ∀ a ∈ φU.range, ∀ b ∈ φU.range, a * b = b * a := by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; rw [← map_mul, ← map_mul]
        exact congrArg φU (Subtype.ext (hPab a.1 a.2 b.1 b.2))
      have hdvd6 : Nat.card φU.range ∣ 6 := by
        have h1 := hirred_dvd (V := U) φU.range hUp hUab hU_irred (hU1 ▸ by norm_num)
        rw [hU1] at h1; exact h1
      obtain ⟨k, hk⟩ := hUp.exists_card_eq
      rw [hk] at hdvd6 ⊢
      have hk1 : k ≤ 1 := by
        by_contra hge
        have h9 : 9 ∣ 6 := dvd_trans (by simpa using Nat.pow_dvd_pow 3 (by omega : 2 ≤ k)) hdvd6
        norm_num at h9
      exact Nat.pow_dvd_pow 3 hk1
    have hprod_inj : Function.Injective (fun g : P => (φU.rangeRestrict g, φW.rangeRestrict g)) := by
      intro a b hab
      apply Subtype.ext; ext x
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp (show x ∈ U ⊔ W by rw [hUW12.codisjoint.eq_top]; trivial)
      have h1 := congrArg (fun p : φU.range × φW.range => (p.1.1 ⟨u, hu⟩).1) hab
      have h2 := congrArg (fun p : φU.range × φW.range => (p.2.1 ⟨w, hw⟩).1) hab
      simp only [map_add]; exact congrArg₂ (· + ·) h1 h2
    have hP_le_prod : Nat.card P ≤ Nat.card φU.range * Nat.card φW.range := by
      have h1 := Nat.card_le_card_of_injective _ hprod_inj
      rwa [Nat.card_prod] at h1
    by_cases hWirred : ∀ M : Submodule (ZMod 7) W, (∀ q ∈ φW.range, ∀ x ∈ M, q x ∈ M) → M = ⊥ ∨ M = ⊤
    · left
      have hWp : IsPGroup 3 φW.range := hPp.of_surjective φW.rangeRestrict φW.rangeRestrict_surjective
      have hWab : ∀ a ∈ φW.range, ∀ b ∈ φW.range, a * b = b * a := by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; rw [← map_mul, ← map_mul]
        exact congrArg φW (Subtype.ext (hPab a.1 a.2 b.1 b.2))
      have hdvd48 : Nat.card φW.range ∣ 48 := by
        have h1 := hirred_dvd (V := W) φW.range hWp hWab hWirred (hW2 ▸ by norm_num)
        rw [hW2] at h1; exact h1
      obtain ⟨k, hk⟩ := hWp.exists_card_eq
      rw [hk] at hdvd48
      have hk1 : k ≤ 1 := by
        by_contra hge
        have h9 : 9 ∣ 48 := dvd_trans (by simpa using Nat.pow_dvd_pow 3 (by omega : 2 ≤ k)) hdvd48
        norm_num at h9
      have hW_le3 : Nat.card φW.range ≤ 3 := by rw [hk]; exact (Nat.pow_le_pow_right (by norm_num) hk1).trans (by norm_num)
      have hU_le3 : Nat.card φU.range ≤ 3 := Nat.le_of_dvd (by norm_num) hφU_card
      nlinarith
    · -- W splits into two 1D P-invariant submodules L₂, L₃!
      push Not at hWirred
      obtain ⟨M₂, hM₂inv, hM₂ne, hM₂top⟩ := hWirred
      have hWp : IsPGroup 3 φW.range := hPp.of_surjective φW.rangeRestrict φW.rangeRestrict_surjective
      obtain ⟨M₃, hM₂₃, hM₃inv⟩ := exists_invariant_compl φW.range (card_ne_zero_zmod h37 φW.range hWp) M₂ hM₂inv
      have hMsum := Submodule.finrank_sup_add_finrank_inf_eq M₂ M₃
      rw [hM₂₃.codisjoint.eq_top, hM₂₃.disjoint.eq_bot, finrank_top, finrank_bot, hW2] at hMsum
      have hM₂pos : 0 < Module.finrank (ZMod 7) M₂ := by
        by_contra h0; exact hM₂ne (Submodule.finrank_eq_zero.mp (by omega : Module.finrank (ZMod 7) M₂ = 0))
      have hM₃pos : 0 < Module.finrank (ZMod 7) M₃ := by
        by_contra h0
        have hbot := Submodule.finrank_eq_zero.mp (by omega : Module.finrank (ZMod 7) M₃ = 0)
        exact hM₂top (by rw [← hM₂₃.codisjoint.eq_top, hbot, sup_bot_eq])
      have hM₂1 : Module.finrank (ZMod 7) M₂ = 1 := by omega
      have hM₃1 : Module.finrank (ZMod 7) M₃ = 1 := by omega
      -- Pick nonzero basis vectors e₁ ∈ U, e₂ ∈ M₂ (in E), e₃ ∈ M₃ (in E)!
      have hUnt : Nontrivial U := Module.nontrivial_of_finrank_pos (R := ZMod 7) (by omega)
      have hM₂nt : Nontrivial M₂ := Module.nontrivial_of_finrank_pos (R := ZMod 7) (by omega)
      have hM₃nt : Nontrivial M₃ := Module.nontrivial_of_finrank_pos (R := ZMod 7) (by omega)
      obtain ⟨⟨e₁, he₁U⟩, he₁0'⟩ := exists_ne (0 : U)
      obtain ⟨⟨⟨e₂, he₂W⟩, he₂M⟩, he₂0'⟩ := exists_ne (0 : M₂)
      obtain ⟨⟨⟨e₃, he₃W⟩, he₃M⟩, he₃0'⟩ := exists_ne (0 : M₃)
      have he₁0 : e₁ ≠ 0 := fun h => he₁0' (Subtype.ext h)
      have he₂0 : e₂ ≠ 0 := fun h => he₂0' (Subtype.ext (Subtype.ext h))
      have he₃0 : e₃ ≠ 0 := fun h => he₃0' (Subtype.ext (Subtype.ext h))
      let e : Fin 3 → E := ![e₁, e₂, e₃]
      have he_lin : LinearIndependent (ZMod 7) e := by
        rw [Fintype.linearIndependent_iff]; intro f hf
        rw [Fin.sum_univ_three] at hf
        change f 0 • e₁ + f 1 • e₂ + f 2 • e₃ = 0 at hf
        have h1W : f 1 • e₂ + f 2 • e₃ ∈ W := W.add_mem (W.smul_mem _ he₂W) (W.smul_mem _ he₃W)
        have h0U : f 0 • e₁ ∈ U := U.smul_mem _ he₁U
        have h0W : f 0 • e₁ ∈ W := by
          have : f 0 • e₁ = -(f 1 • e₂ + f 2 • e₃) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hf)
          rw [this]; exact W.neg_mem h1W
        have h0bot : f 0 • e₁ = 0 := by
          have hmem : f 0 • e₁ ∈ U ⊓ W := ⟨h0U, h0W⟩
          rwa [hUW12.disjoint.eq_bot, Submodule.mem_bot] at hmem
        have hf0 : f 0 = 0 := (smul_eq_zero.mp h0bot).resolve_right he₁0
        rw [hf0, zero_smul, zero_add] at hf
        have h1M₂ : (⟨f 1 • e₂, W.smul_mem _ he₂W⟩ : W) ∈ M₂ := M₂.smul_mem _ he₂M
        have h2M₃ : (⟨f 2 • e₃, W.smul_mem _ he₃W⟩ : W) ∈ M₃ := M₃.smul_mem _ he₃M
        have h1M₃ : (⟨f 1 • e₂, W.smul_mem _ he₂W⟩ : W) ∈ M₃ := by
          have heq : (⟨f 1 • e₂, W.smul_mem _ he₂W⟩ : W) = -(⟨f 2 • e₃, W.smul_mem _ he₃W⟩ : W) :=
            Subtype.ext (eq_neg_of_add_eq_zero_left hf)
          rw [heq]; exact M₃.neg_mem h2M₃
        have h1bot : (⟨f 1 • e₂, W.smul_mem _ he₂W⟩ : W) = 0 := by
          have hmem : (⟨f 1 • e₂, W.smul_mem _ he₂W⟩ : W) ∈ M₂ ⊓ M₃ := ⟨h1M₂, h1M₃⟩
          rwa [hM₂₃.disjoint.eq_bot, Submodule.mem_bot] at hmem
        have hf1 : f 1 = 0 := (smul_eq_zero.mp (congrArg Subtype.val h1bot)).resolve_right he₂0
        rw [hf1, zero_smul, zero_add] at hf
        have hf2 : f 2 = 0 := (smul_eq_zero.mp hf).resolve_right he₃0
        intro i; fin_cases i; exact hf0; exact hf1; exact hf2
      -- P acts diagonally on e₁, e₂, e₃ with eigenvalues in C₃ = {u : (ZMod 7)ˣ | u ^ 3 = 1}!
      have hdiag : ∀ g ∈ P, ∀ i : Fin 3, ∃ c : ZMod 7, g (e i) = c • e i := by
        intro g hg i; fin_cases i
        · have hsp : Submodule.span (ZMod 7) ({(⟨e₁, he₁U⟩ : U)} : Set U) = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by rw [hU1, finrank_span_singleton he₁0'])
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
            (show (⟨g e₁, hUinv g hg e₁ he₁U⟩ : U) ∈ _ by rw [hsp]; trivial)
          exact ⟨c, (congrArg Subtype.val hc).symm⟩
        · have hsp : Submodule.span (ZMod 7) ({(⟨⟨e₂, he₂W⟩, he₂M⟩ : M₂)} : Set M₂) = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by rw [hM₂1, finrank_span_singleton he₂0'])
          have hmem : φW ⟨g, hg⟩ ⟨e₂, he₂W⟩ ∈ M₂ := hM₂inv _ ⟨⟨g, hg⟩, rfl⟩ _ he₂M
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show (⟨_, hmem⟩ : M₂) ∈ _ by rw [hsp]; trivial)
          exact ⟨c, (congrArg (fun z : M₂ => z.1.1) hc).symm⟩
        · have hsp : Submodule.span (ZMod 7) ({(⟨⟨e₃, he₃W⟩, he₃M⟩ : M₃)} : Set M₃) = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by rw [hM₃1, finrank_span_singleton he₃0'])
          have hmem : φW ⟨g, hg⟩ ⟨e₃, he₃W⟩ ∈ M₃ := hM₃inv _ ⟨⟨g, hg⟩, rfl⟩ _ he₃M
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show (⟨_, hmem⟩ : M₃) ∈ _ by rw [hsp]; trivial)
          exact ⟨c, (congrArg (fun z : M₃ => z.1.1) hc).symm⟩
      -- Map P injectively into (Fin 3 → C₃) where C₃ = {c : ZMod 7 | c ^ 3 = 1} has size 3!
      let C3 : Type := {c : ZMod 7 // c ^ 3 = 1}
      have hC3_card : Fintype.card C3 = 3 := by decide
      have heig_cube : ∀ (g : P) (i : Fin 3), (Classical.choose (hdiag g.1 g.2 i)) ^ 3 = 1 := by
        intro g i
        let c := Classical.choose (hdiag g.1 g.2 i)
        have hc : g.1 (e i) = c • e i := Classical.choose_spec (hdiag g.1 g.2 i)
        obtain ⟨k, hk⟩ := hPp g
        have hpow : ∀ m : ℕ, (g ^ m).1 (e i) = (c ^ m) • e i := fun m => by
          induction m with
          | zero => simp
          | succ m ih => rw [pow_succ', pow_succ']; change g.1 ((g ^ m).1 (e i)) = _; rw [ih, map_smul, hc, smul_smul, mul_comm]
        have hcpow : c ^ (3 ^ k) = 1 := by
          have h1 := hpow (3 ^ k); rw [hk] at h1
          have h2 : (c ^ (3 ^ k) - 1) • e i = 0 := by rw [sub_smul, one_smul, ← h1]; exact sub_self _
          exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (he_lin.ne_zero i))
        have hc0 : c ≠ 0 := fun h0 => by
          have h1 : (0 : ZMod 7) ^ (3 ^ k) = 1 := h0 ▸ hcpow
          rw [zero_pow (by positivity)] at h1; exact zero_ne_one h1
        let u : (ZMod 7)ˣ := Units.mk0 c hc0
        have hord : orderOf u ∣ 3 ^ k := orderOf_dvd_iff_pow_eq_one.mpr (Units.ext hcpow)
        have hord6 : orderOf u ∣ 6 := by
          have := orderOf_dvd_card (x := u); rwa [Fintype.card_units, ZMod.card] at this
        have hdvd3 : orderOf u ∣ 3 := by
          obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hord
          rw [hj] at hord6 ⊢
          have hj1 : j ≤ 1 := by
            by_contra hge
            have h9 : 9 ∣ 6 := dvd_trans (by simpa using Nat.pow_dvd_pow 3 (by omega : 2 ≤ j)) hord6
            omega
          exact Nat.pow_dvd_pow 3 hj1
        exact congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp hdvd3)
      let diag : P → (Fin 3 → C3) := fun g i => ⟨Classical.choose (hdiag g.1 g.2 i), heig_cube g i⟩
      have hdiag_inj : Function.Injective diag := by
        intro a b hab
        have hsp : Submodule.span (ZMod 7) (Set.range e) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card he_lin, Fintype.card_fin, hdim])
        apply Subtype.ext; apply LinearEquiv.toLinearMap_injective
        apply LinearMap.ext_on_range hsp; intro i
        have ha : a.1 (e i) = (diag a i).1 • e i := Classical.choose_spec (hdiag a.1 a.2 i)
        have hb : b.1 (e i) = (diag b i).1 • e i := Classical.choose_spec (hdiag b.1 b.2 i)
        have heq : diag a i = diag b i := congrFun hab i
        exact ha.trans (by rw [heq]; exact hb.symm)
      have hP_le27 : Nat.card P ≤ 27 := by
        have h1 := Nat.card_le_card_of_injective diag hdiag_inj
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun, hC3_card, Fintype.card_fin] at h1
        rwa [Nat.card_eq_fintype_card]
      obtain ⟨k, hk⟩ := hPp.exists_card_eq
      by_cases hk2 : k ≤ 2
      · left; rw [hk]; exact (Nat.pow_le_pow_right (by norm_num) hk2).trans (by norm_num)
      · right
        have hk3 : k = 3 := by
          have hlt4 : k < 4 := by
            by_contra hge
            have h81 : 81 ≤ 3 ^ k := by
              calc 81 = 3 ^ 4 := by norm_num
                _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          omega
        have hP27 : Nat.card P = 27 := by rw [hk, hk3]; norm_num
        -- Since diag : P → (Fin 3 → C3) is injective between 27-element sets, it is SURJECTIVE!
        have hdiag_bij : Function.Bijective diag :=
          (Fintype.bijective_iff_injective_and_card diag).mpr ⟨hdiag_inj, by
            rw [← Nat.card_eq_fintype_card, hP27, Fintype.card_fun, hC3_card, Fintype.card_fin]; norm_num⟩
        refine ⟨hP27, e, he_lin, hdiag, fun i j hij => ?_⟩
        let target : Fin 3 → C3 := fun t => if t = i then ⟨2, by decide⟩ else ⟨1, by decide⟩
        obtain ⟨g, hg⟩ := hdiag_bij.2 target
        refine ⟨g.1, g.2, fun c ⟨hci, hcj⟩ => ?_⟩
        have hgi : g.1 (e i) = (2 : ZMod 7) • e i := by
          have h1 : g.1 (e i) = (diag g i).1 • e i := Classical.choose_spec (hdiag g.1 g.2 i)
          rw [h1, hg]; simp [target]
        have hgj : g.1 (e j) = (1 : ZMod 7) • e j := by
          have h1 : g.1 (e j) = (diag g j).1 • e j := Classical.choose_spec (hdiag g.1 g.2 j)
          rw [h1, hg]; simp [target, hij.symm]
        have hc2 : c = 2 := sub_eq_zero.mp ((smul_eq_zero.mp (by
          rw [sub_smul, ← hci, ← hgi, sub_self])).resolve_right (he_lin.ne_zero i))
        have hc1 : c = 1 := sub_eq_zero.mp ((smul_eq_zero.mp (by
          rw [sub_smul, ← hcj, ← hgj, sub_self])).resolve_right (he_lin.ne_zero j))
        have h21 : (2 : ZMod 7) = 1 := hc2.symm.trans hc1
        exact absurd h21 (by decide)

/-- Helper for Case 3: if `B ≤ E_grp` is maximal abelian containing `AE`, then `|E_grp / B| ≤ |B / AE|`. -/
lemma r7_scalar_EB_le_BA (hdim : Module.finrank (ZMod 7) E = 3)
    (H : Subgroup (E ≃ₗ[ZMod 7] E)) (A : Subgroup H)
    (hA_scalar : ∀ a ∈ A, ∃ c : ZMod 7, ∀ x : E, a.1 x = c • x)
    (E_grp : Subgroup H) (_hAE : A ≤ E_grp)
    (hE_pow3 : ∀ x ∈ E_grp, x ^ 3 ∈ A)
    (hE_comm : ∀ x ∈ E_grp, ∀ y ∈ E_grp, x * y * x⁻¹ * y⁻¹ ∈ A ∧ (x * y * x⁻¹ * y⁻¹) ^ 3 = 1)
    (hE_nonab : ∃ x ∈ E_grp, ∃ y ∈ E_grp, x * y * x⁻¹ * y⁻¹ ≠ 1)
    (B : Subgroup E_grp) (_hAEB : A.subgroupOf E_grp ≤ B)
    (hBab : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a)
    (hCB : ∀ x : E_grp, (∀ b ∈ B, x * b = b * x) → x ∈ B) :
    Nat.card (E_grp ⧸ B) ≤ Nat.card (B ⧸ (A.subgroupOf E_grp).subgroupOf B) := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod 7] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod 7] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype H := Fintype.ofFinite H
  have hE_nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ZMod 7) (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hA_cent : ∀ a ∈ A, ∀ h : H, a * h = h * a := by
    intro a ha h; obtain ⟨c, hc⟩ := hA_scalar a ha
    apply Subtype.ext; ext x; change a.1 (h.1 x) = h.1 (a.1 x); rw [hc (h.1 x), hc x, map_smul]
  let A3 : Subgroup H :=
    { carrier := {a | a ∈ A ∧ a ^ 3 = 1}
      one_mem' := ⟨A.one_mem, one_pow 3⟩
      mul_mem' := fun {a b} ha hb => ⟨A.mul_mem ha.1 hb.1, by
        rw [Commute.mul_pow (hA_cent a ha.1 b) 3, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨A.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hE_nonab
  let ω₀ : A3 := ⟨x₀ * y₀ * x₀⁻¹ * y₀⁻¹, (hE_comm x₀ hx₀ y₀ hy₀).1, (hE_comm x₀ hx₀ y₀ hy₀).2⟩
  have hω1 : ω₀ ≠ 1 := fun h => hxy₀ (congrArg Subtype.val h)
  have hω3 : ω₀ ^ 3 = 1 := Subtype.ext (hE_comm x₀ hx₀ y₀ hy₀).2
  have hordω : orderOf ω₀ = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_iff_pow_eq_one.mpr hω3) with h1 | h3
    · exfalso; exact hω1 (orderOf_eq_one_iff.mp h1)
    · exact h3
  have hA3_card : Nat.card A3 = 3 := by
    have h3dvd : 3 ∣ Nat.card A3 := by rw [← hordω, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
    let f : A3 → {c : ZMod 7 // c ^ 3 = 1} := fun a => ⟨Classical.choose (hA_scalar a.1 a.2.1), by
      let c := Classical.choose (hA_scalar a.1 a.2.1)
      have hc := Classical.choose_spec (hA_scalar a.1 a.2.1)
      have hpow : ∀ m : ℕ, (a.1 ^ m).1 v₀ = (c ^ m) • v₀ := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ', pow_succ']; change a.1.1 ((a.1 ^ m).1 v₀) = _; rw [ih, map_smul, hc v₀, smul_smul, mul_comm]
      have h1 := hpow 3; rw [a.2.2] at h1
      have h2 : (c ^ 3 - 1) • v₀ = 0 := by rw [sub_smul, one_smul, ← h1]; exact sub_self _
      exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv₀)⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hceq : Classical.choose (hA_scalar a.1 a.2.1) = Classical.choose (hA_scalar b.1 b.2.1) :=
        congrArg Subtype.val hab
      apply Subtype.ext; apply Subtype.ext; ext x
      rw [Classical.choose_spec (hA_scalar a.1 a.2.1) x, Classical.choose_spec (hA_scalar b.1 b.2.1) x, hceq]
    have hle3 : Nat.card A3 ≤ 3 := by
      have h1 := Nat.card_le_card_of_injective f hf_inj
      have h2 : Nat.card {c : ZMod 7 // c ^ 3 = 1} = 3 := by rw [Nat.card_eq_fintype_card]; decide
      omega
    have hge3 : 3 ≤ Nat.card A3 := Nat.le_of_dvd Nat.card_pos h3dvd
    omega
  let expω : ZMod 3 → A3 := fun c => ω₀ ^ c.val
  have hexpω_bij : Function.Bijective expω := by
    refine (Fintype.bijective_iff_injective_and_card expω).mpr ⟨?_, by rw [ZMod.card, ← Nat.card_eq_fintype_card, hA3_card]⟩
    intro c₁ c₂ heq
    have hmod : c₁.val ≡ c₂.val [MOD orderOf ω₀] := pow_eq_pow_iff_modEq.mp (show ω₀ ^ c₁.val = ω₀ ^ c₂.val from heq)
    rw [hordω] at hmod
    have hlt1 := c₁.val_lt; have hlt2 := c₂.val_lt
    exact ZMod.val_injective 3 (by change c₁.val % 3 = c₂.val % 3 at hmod; omega)
  let logω : A3 → ZMod 3 := (Equiv.ofBijective expω hexpω_bij).symm
  have hlog_mul : ∀ a b : A3, logω (a * b) = logω a + logω b := by
    intro a b
    apply hexpω_bij.1
    have h1 : expω (logω (a * b)) = a * b := (Equiv.ofBijective expω hexpω_bij).apply_symm_apply _
    have ha : expω (logω a) = a := (Equiv.ofBijective expω hexpω_bij).apply_symm_apply _
    have hb : expω (logω b) = b := (Equiv.ofBijective expω hexpω_bij).apply_symm_apply _
    rw [h1]
    change a * b = ω₀ ^ (logω a + logω b).val
    conv_lhs => rw [← ha, ← hb]
    change ω₀ ^ (logω a).val * ω₀ ^ (logω b).val = ω₀ ^ (logω a + logω b).val
    rw [← pow_add, ZMod.val_add]
    have hmod : ∀ n : ℕ, ω₀ ^ n = ω₀ ^ (n % 3) := fun n => by
      have h2 : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
      conv_lhs => rw [h2, pow_add, pow_mul, hω3, one_pow, one_mul]
    exact hmod _
  have hlog1 : logω 1 = 0 := hexpω_bij.1 (by
    have h1 : expω (logω 1) = 1 := (Equiv.ofBijective expω hexpω_bij).apply_symm_apply 1
    exact h1.trans (by simp [expω]))
  let AE : Subgroup E_grp := A.subgroupOf E_grp
  have hAE_norm : AE.Normal := ⟨fun a ha x => by
    change x.1 * a.1 * x.1⁻¹ ∈ A
    rw [← hA_cent a.1 ha x.1]; simpa only [mul_inv_cancel_right] using (show a.1 ∈ A from ha)⟩
  have : (AE.subgroupOf B).Normal := ⟨fun a ha b => by
    change (b.1 * a.1 * b.1⁻¹) ∈ AE; exact hAE_norm.conj_mem a.1 ha b.1⟩
  let M := B ⧸ AE.subgroupOf B
  let : CommGroup M :=
    { (inferInstance : Group M) with
      mul_comm := fun u v => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective u
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective v
        have h1 : a * b = b * a := Subtype.ext (hBab a.1 a.2 b.1 b.2)
        exact congrArg (QuotientGroup.mk : B → M) h1 }
  have hM3 : ∀ m : M, m ^ 3 = 1 := fun m => by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective m
    exact (QuotientGroup.eq_one_iff (b ^ 3)).mpr (hE_pow3 b.1.1 b.1.2)
  let V := Additive M
  have h3V : ∀ y : V, 3 • y = 0 := fun y => hM3 (Additive.toMul y)
  have hmodV : ∀ (n : ℕ) (x : V), (n % 3) • x = n • x := fun n x => by
    have h1 : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
    conv_rhs => rw [h1, add_nsmul, mul_comm 3, mul_nsmul, h3V, zero_add]
  let : Module (ZMod 3) V :=
    { smul := fun c x => c.val • x
      one_smul := fun x => one_smul ℕ x
      mul_smul := fun c d x => by
        change (c * d).val • x = c.val • (d.val • x)
        rw [← mul_smul, ZMod.val_mul]; exact hmodV (c.val * d.val) x
      smul_zero := fun c => nsmul_zero c.val
      smul_add := fun c x y => nsmul_add x y c.val
      add_smul := fun c d x => by
        change (c + d).val • x = c.val • x + d.val • x
        rw [← add_nsmul, ZMod.val_add]; exact hmodV (c.val + d.val) x
      zero_smul := fun x => zero_nsmul x }
  have hcomm_mul_r : ∀ (x : E_grp) (b₁ b₂ : B),
      x.1 * (b₁.1.1 * b₂.1.1) * x.1⁻¹ * (b₁.1.1 * b₂.1.1)⁻¹ =
      (x.1 * b₁.1.1 * x.1⁻¹ * b₁.1.1⁻¹) * (x.1 * b₂.1.1 * x.1⁻¹ * b₂.1.1⁻¹) := fun x b₁ b₂ => by
    have hc2 : x.1 * b₂.1.1 * x.1⁻¹ * b₂.1.1⁻¹ ∈ A := (hE_comm x.1 x.2 b₂.1.1 b₂.1.2).1
    have hcent := hA_cent _ hc2 b₁.1.1
    calc x.1 * (b₁.1.1 * b₂.1.1) * x.1⁻¹ * (b₁.1.1 * b₂.1.1)⁻¹
        = (x.1 * b₁.1.1 * x.1⁻¹ * b₁.1.1⁻¹) * (b₁.1.1 * (x.1 * b₂.1.1 * x.1⁻¹ * b₂.1.1⁻¹) * b₁.1.1⁻¹) := by group
      _ = (x.1 * b₁.1.1 * x.1⁻¹ * b₁.1.1⁻¹) * ((x.1 * b₂.1.1 * x.1⁻¹ * b₂.1.1⁻¹) * b₁.1.1 * b₁.1.1⁻¹) := by rw [← hcent]
      _ = (x.1 * b₁.1.1 * x.1⁻¹ * b₁.1.1⁻¹) * (x.1 * b₂.1.1 * x.1⁻¹ * b₂.1.1⁻¹) := by group
  let commA3 : E_grp → B → A3 := fun x b =>
    ⟨x.1 * b.1.1 * x.1⁻¹ * b.1.1⁻¹, (hE_comm x.1 x.2 b.1.1 b.1.2).1, (hE_comm x.1 x.2 b.1.1 b.1.2).2⟩
  let f_hom : E_grp → B →* Multiplicative (ZMod 3) := fun x =>
    { toFun := fun b => Multiplicative.ofAdd (logω (commA3 x b))
      map_one' := by
        have h1 : commA3 x 1 = 1 := Subtype.ext (by change x.1 * 1 * x.1⁻¹ * 1⁻¹ = 1; group)
        change Multiplicative.ofAdd (logω (commA3 x 1)) = 1
        rw [h1, hlog1]; rfl
      map_mul' := fun b₁ b₂ => by
        change Multiplicative.ofAdd (logω (commA3 x (b₁ * b₂))) =
          Multiplicative.ofAdd (logω (commA3 x b₁)) * Multiplicative.ofAdd (logω (commA3 x b₂))
        rw [← ofAdd_add, ← hlog_mul]
        exact congrArg (fun z : A3 => Multiplicative.ofAdd (logω z)) (Subtype.ext (hcomm_mul_r x b₁ b₂)) }
  let g_hom : E_grp → M →* Multiplicative (ZMod 3) := fun x =>
    QuotientGroup.lift (AE.subgroupOf B) (f_hom x) (fun b hb => by
      have h1 : commA3 x b = 1 := Subtype.ext (by
        change x.1 * b.1.1 * x.1⁻¹ * b.1.1⁻¹ = 1
        rw [← hA_cent b.1.1 hb x.1]; group)
      change Multiplicative.ofAdd (logω (commA3 x b)) = 1
      rw [h1, hlog1]; rfl)
  let mkLin : E_grp → (V →ₗ[ZMod 3] ZMod 3) := fun x =>
    { toFun := fun v => Multiplicative.toAdd (g_hom x (Additive.toMul v))
      map_add' := fun u v => by
        change Multiplicative.toAdd (g_hom x (Additive.toMul u * Additive.toMul v)) = _
        rw [map_mul, toAdd_mul]
      map_smul' := fun c v => by
        change Multiplicative.toAdd (g_hom x ((Additive.toMul v) ^ c.val)) =
          c * Multiplicative.toAdd (g_hom x (Additive.toMul v))
        rw [map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val] }
  have hmkLin_eq : ∀ x y : E_grp, (x : E_grp ⧸ B) = (y : E_grp ⧸ B) → mkLin x = mkLin y := by
    intro x y hxy
    have hmemB : x⁻¹ * y ∈ B := QuotientGroup.eq.mp hxy
    ext v
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (Additive.toMul v)
    change Multiplicative.toAdd (g_hom x (Additive.toMul v)) = Multiplicative.toAdd (g_hom y (Additive.toMul v))
    rw [← hb]
    change logω (commA3 x b) = logω (commA3 y b)
    congr 1; apply Subtype.ext
    have hcommH : x.1⁻¹ * y.1 * b.1.1 = b.1.1 * (x.1⁻¹ * y.1) :=
      congrArg Subtype.val (hBab _ hmemB b.1 b.2)
    have hxy1 : y.1 * b.1.1 * y.1⁻¹ = x.1 * b.1.1 * x.1⁻¹ := by
      calc y.1 * b.1.1 * y.1⁻¹ = x.1 * (x.1⁻¹ * y.1 * b.1.1) * y.1⁻¹ := by group
        _ = x.1 * (b.1.1 * (x.1⁻¹ * y.1)) * y.1⁻¹ := by rw [hcommH]
        _ = x.1 * b.1.1 * x.1⁻¹ := by group
    change x.1 * b.1.1 * x.1⁻¹ * b.1.1⁻¹ = y.1 * b.1.1 * y.1⁻¹ * b.1.1⁻¹
    rw [hxy1]
  let Φ : E_grp ⧸ B → (V →ₗ[ZMod 3] ZMod 3) := Quotient.lift mkLin (fun x y h => hmkLin_eq x y (Quotient.sound h))
  have hΦ_inj : Function.Injective Φ := by
    intro q₁ q₂ hEq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q₂
    apply QuotientGroup.eq.mpr
    apply hCB (x⁻¹ * y)
    intro b hb
    have hval := congrArg (fun f : V →ₗ[ZMod 3] ZMod 3 => f (Additive.ofMul ((⟨b, hb⟩ : B) : M))) hEq
    change logω (commA3 x ⟨b, hb⟩) = logω (commA3 y ⟨b, hb⟩) at hval
    have h1 : commA3 x ⟨b, hb⟩ = commA3 y ⟨b, hb⟩ :=
      (Equiv.ofBijective expω hexpω_bij).symm.injective hval
    have h2 : x.1 * b.1 * x.1⁻¹ * b.1⁻¹ = y.1 * b.1 * y.1⁻¹ * b.1⁻¹ := congrArg Subtype.val h1
    have h3 : x.1 * b.1 * x.1⁻¹ = y.1 * b.1 * y.1⁻¹ := mul_right_cancel h2
    apply Subtype.ext
    change x.1⁻¹ * y.1 * b.1 = b.1 * (x.1⁻¹ * y.1)
    calc x.1⁻¹ * y.1 * b.1 = x.1⁻¹ * (y.1 * b.1 * y.1⁻¹) * y.1 := by group
      _ = x.1⁻¹ * (x.1 * b.1 * x.1⁻¹) * y.1 := by rw [← h3]
      _ = b.1 * (x.1⁻¹ * y.1) := by group
  have : Finite (V →ₗ[ZMod 3] ZMod 3) :=
    Finite.of_injective (fun f : V →ₗ[ZMod 3] ZMod 3 => (f : V → ZMod 3))
      (fun a b h => LinearMap.ext (congrFun h))
  have hcard_dual : Nat.card (V →ₗ[ZMod 3] ZMod 3) = Nat.card M := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hfin_V : Module.finrank (ZMod 3) V = Module.finrank (ZMod 3) (V →ₗ[ZMod 3] ZMod 3) := by
      rw [Module.finrank_linearMap (R := ZMod 3) (S := ZMod 3) (M := V) (N := ZMod 3),
        Module.finrank_self, mul_one]
    rw [natCard_eq_pow_finrank_top (r := 3) (E := V →ₗ[ZMod 3] ZMod 3), ← hfin_V,
      ← natCard_eq_pow_finrank_top (r := 3) (E := V)]
    rfl
  exact hcard_dual ▸ Nat.card_le_card_of_injective Φ hΦ_inj

/-- Helper for Case 3: when `B₃` splits `E` into 3 distinct 1D eigenspaces, `E_grp / B` injects
into `S_3` and hence `Nat.card (E_grp ⧸ B) ∣ 3`. -/
lemma r7_scalar_EB_dvd3 (hdim : Module.finrank (ZMod 7) E = 3)
    (H : Subgroup (E ≃ₗ[ZMod 7] E)) (A : Subgroup H)
    (hA_scalar : ∀ a ∈ A, ∃ c : ZMod 7, ∀ x : E, a.1 x = c • x)
    (E_grp : Subgroup H) (hE_pow3 : ∀ x ∈ E_grp, x ^ 3 ∈ A)
    (B : Subgroup E_grp) (hAEB : A.subgroupOf E_grp ≤ B)
    (hB_norm : B.Normal)
    (hCB : ∀ x : E_grp, (∀ b ∈ B, x * b = b * x) → x ∈ B)
    (B3sub : Subgroup B)
    (hB3_mem : ∀ b : B, b ∈ B3sub ↔ b ^ 9 = 1)
    (hB_pow18 : ∀ b : B, b ^ 18 = 1)
    (hB_split : ∀ b : B, b ^ 9 ∈ (A.subgroupOf E_grp).subgroupOf B ∧ b ^ 10 ∈ B3sub)
    (e : Fin 3 → E) (he_lin : LinearIndependent (ZMod 7) e)
    (P : Subgroup (E ≃ₗ[ZMod 7] E))
    (hP_def : P = B3sub.map (H.subtype.comp (E_grp.subtype.comp B.subtype)))
    (hPdiag : ∀ g ∈ P, ∀ i : Fin 3, ∃ c : ZMod 7, g (e i) = c • e i)
    (hPdist : ∀ i j : Fin 3, i ≠ j → ∃ g ∈ P, ∀ c : ZMod 7, ¬ (g (e i) = c • e i ∧ g (e j) = c • e j)) :
    Nat.card (E_grp ⧸ B) ∣ 3 := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod 7] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod 7] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype H := Fintype.ofFinite H
  have hA_cent : ∀ a ∈ A, ∀ h : H, a * h = h * a := by
    intro a ha h; obtain ⟨c, hc⟩ := hA_scalar a ha
    apply Subtype.ext; ext x; change a.1 (h.1 x) = h.1 (a.1 x); rw [hc (h.1 x), hc x, map_smul]
  have hP_norm_E : ∀ x : E_grp, ∀ g ∈ P, x.1.1 * g * x.1.1⁻¹ ∈ P := by
    intro x g hg
    rw [hP_def] at hg ⊢
    rcases hg with ⟨b, hb, rfl⟩
    let b' : B := ⟨x * b.1 * x⁻¹, hB_norm.conj_mem b.1 b.2 x⟩
    have hb' : b' ∈ B3sub := (hB3_mem b').mpr (by
      apply Subtype.ext
      have hpow : (b' ^ 9).1 = x * (b.1 ^ 9) * x⁻¹ := by
        change (x * b.1 * x⁻¹) ^ 9 = x * b.1 ^ 9 * x⁻¹; exact conj_pow
      have hb9 : b.1 ^ 9 = 1 := congrArg Subtype.val ((hB3_mem b).mp hb)
      rw [hpow, hb9]; change x * 1 * x⁻¹ = 1; group)
    exact ⟨b', hb', rfl⟩
  have hsp_e : Submodule.span (ZMod 7) (Set.range e) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card he_lin, Fintype.card_fin, hdim])
  let bas_e := Module.Basis.mk he_lin (le_of_eq hsp_e.symm)
  have hP_eig1D : ∀ (i : Fin 3) (y : E), (∀ g : P, g.1 y = Classical.choose (hPdiag g.1 g.2 i) • y) →
      ∃ c : ZMod 7, y = c • e i := by
    intro i y hy
    let χP : Fin 3 → P → ZMod 7 := fun k g => Classical.choose (hPdiag g.1 g.2 k)
    have hχP_dist : ∀ i₁ i₂ : Fin 3, i₁ ≠ i₂ → ∃ g : P, χP i₁ g ≠ χP i₂ g := by
      intro i₁ i₂ hne; obtain ⟨g, hg, hnd⟩ := hPdist i₁ i₂ hne
      refine ⟨⟨g, hg⟩, fun heq => hnd (χP i₁ ⟨g, hg⟩) ⟨Classical.choose_spec (hPdiag g hg i₁),
        heq ▸ Classical.choose_spec (hPdiag g hg i₂)⟩⟩
    have hzero_other : ∀ k : Fin 3, k ≠ i → bas_e.repr y k = 0 := by
      intro k hki
      have hy_sum : ∑ j : Fin 3, bas_e.repr y j • e j = y := by
        have := bas_e.sum_repr y; simpa only [bas_e, Module.Basis.mk_apply] using this
      have hsum0 : ∑ j : Fin 3, (if j = i then (bas_e.repr y j • e j - y) else bas_e.repr y j • e j) = 0 := by
        rw [Finset.sum_ite, Finset.filter_eq', if_pos (Finset.mem_univ i), Finset.sum_singleton, Finset.filter_ne']
        have hadd := Finset.add_sum_erase Finset.univ (fun j => bas_e.repr y j • e j) (Finset.mem_univ i)
        have hrew : bas_e.repr y i • e i - y + ∑ j ∈ Finset.univ.erase i, bas_e.repr y j • e j =
            (bas_e.repr y i • e i + ∑ j ∈ Finset.univ.erase i, bas_e.repr y j • e j) - y := by abel
        rw [hrew, hadd, hy_sum, sub_self]
      have hz := sum_eigenspaces_eq_zero (fun g : P => g.1) Finset.univ χP
        (fun j => if j = i then (bas_e.repr y j • e j - y) else bas_e.repr y j • e j)
        (fun a _ b _ hne => hχP_dist a b hne)
        (fun j _ g => by
          split_ifs with hj
          · rw [hj, map_sub, map_smul, Classical.choose_spec (hPdiag g.1 g.2 i), hy g, smul_sub, smul_comm]
          · rw [map_smul, Classical.choose_spec (hPdiag g.1 g.2 j), smul_comm])
        hsum0 k (Finset.mem_univ k)
      simp only [if_neg hki] at hz
      exact (smul_eq_zero.mp hz).resolve_right (he_lin.ne_zero k)
    refine ⟨bas_e.repr y i, ?_⟩
    have hy_sum := (bas_e.sum_repr y).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hy_sum
    have hrest : ∑ k ∈ Finset.univ.erase i, bas_e.repr y k • bas_e k = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hzero_other k (Finset.ne_of_mem_erase hk), zero_smul]
    rw [hrest, add_zero] at hy_sum
    simpa only [bas_e, Module.Basis.mk_apply] using hy_sum
  have hE_perm : ∀ (x : E_grp) (i : Fin 3), ∃ j : Fin 3, ∃ c : ZMod 7, x.1.1 (e i) = c • e j := by
    intro x i
    have heig_x : ∀ g : P, ∃ lam : ZMod 7, g.1 (x.1.1 (e i)) = lam • x.1.1 (e i) := fun g => by
      have hg' : x.1.1⁻¹ * g.1 * x.1.1 ∈ P := by simpa using hP_norm_E x⁻¹ g.1 g.2
      obtain ⟨c, hc⟩ := hPdiag _ hg' i
      refine ⟨c, ?_⟩
      have h1 := congrArg x.1.1 hc
      change x.1.1 (x.1.1⁻¹ (g.1 (x.1.1 (e i)))) = x.1.1 (c • e i) at h1
      rw [show x.1.1 (x.1.1⁻¹ (g.1 (x.1.1 (e i)))) = g.1 (x.1.1 (e i)) from x.1.1.apply_symm_apply _, map_smul] at h1
      exact h1
    have hne0 : x.1.1 (e i) ≠ 0 := fun h => he_lin.ne_zero i (x.1.1.injective (h.trans (map_zero _).symm))
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, bas_e.repr (x.1.1 (e i)) j ≠ 0 := by
      by_contra hall; push Not at hall
      apply hne0
      rw [← bas_e.sum_repr (x.1.1 (e i))]
      exact Finset.sum_eq_zero fun j _ => by rw [hall j, zero_smul]
    refine ⟨j, hP_eig1D j (x.1.1 (e i)) (fun g => ?_)⟩
    obtain ⟨lam, hlam⟩ := heig_x g
    have hcoeff : bas_e.repr (g.1 (x.1.1 (e i))) j = Classical.choose (hPdiag g.1 g.2 j) * bas_e.repr (x.1.1 (e i)) j := by
      have hsum := bas_e.sum_repr (x.1.1 (e i))
      conv_lhs => rw [← hsum, map_sum]
      rw [map_sum]
      have heach : ∀ k : Fin 3, bas_e.repr (g.1 (bas_e.repr (x.1.1 (e i)) k • bas_e k)) j =
          if k = j then Classical.choose (hPdiag g.1 g.2 j) * bas_e.repr (x.1.1 (e i)) j else 0 := fun k => by
        have hk : g.1 (bas_e k) = Classical.choose (hPdiag g.1 g.2 k) • bas_e k := by
          simpa only [bas_e, Module.Basis.mk_apply] using Classical.choose_spec (hPdiag g.1 g.2 k)
        rw [map_smul, hk, smul_smul, map_smul, bas_e.repr_self, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs with hkj
        · rw [hkj, Finsupp.single_eq_same, mul_one, mul_comm]
        · rw [Finsupp.single_eq_of_ne (Ne.symm hkj), mul_zero]
      rw [Finsupp.finsetSum_apply, Finset.sum_congr rfl fun k _ => heach k]
      simp
    have hcoeff2 : bas_e.repr (g.1 (x.1.1 (e i))) j = lam * bas_e.repr (x.1.1 (e i)) j := by
      rw [hlam, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hlameq : lam = Classical.choose (hPdiag g.1 g.2 j) := mul_right_cancel₀ hj (hcoeff2.symm.trans hcoeff)
    rw [← hlameq]; exact hlam
  have hperm_uniq : ∀ (x : E_grp) (i j₁ j₂ : Fin 3) (c₁ c₂ : ZMod 7),
      x.1.1 (e i) = c₁ • e j₁ → x.1.1 (e i) = c₂ • e j₂ → j₁ = j₂ := by
    intro x i j₁ j₂ c₁ c₂ h1 h2
    by_contra hne
    have hc₁ : c₁ ≠ 0 := fun h0 => he_lin.ne_zero i (x.1.1.injective (by rw [h1, h0, zero_smul, map_zero]))
    have hsum : ∑ k : Fin 3, (if k = j₁ then c₁ else if k = j₂ then -c₂ else 0) • e k = 0 := by
      simp_rw [ite_smul, zero_smul]
      rw [Finset.sum_ite, Finset.filter_eq', if_pos (Finset.mem_univ j₁), Finset.sum_singleton,
        Finset.filter_ne']
      have h2' : ∑ k ∈ Finset.univ.erase j₁, (if k = j₂ then (-c₂) • e k else 0) = (-c₂) • e j₂ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j₂⟩)]
        simp only [↓reduceIte]
        have h0 : ∑ k ∈ (Finset.univ.erase j₁).erase j₂, (if k = j₂ then (-c₂) • e k else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk)]
        rw [h0, add_zero]
      rw [h2', neg_smul, ← h1, ← h2, add_neg_cancel]
    have h0 := (Fintype.linearIndependent_iff.mp he_lin) _ hsum j₁
    simp only [↓reduceIte] at h0; exact hc₁ h0
  let permFun : E_grp → Fin 3 → Fin 3 := fun x i => Classical.choose (hE_perm x i)
  have hperm_spec : ∀ x i, ∃ c : ZMod 7, x.1.1 (e i) = c • e (permFun x i) :=
    fun x i => Classical.choose_spec (hE_perm x i)
  have hperm_mul : ∀ x y i, permFun (x * y) i = permFun x (permFun y i) := by
    intro x y i
    obtain ⟨cy, hcy⟩ := hperm_spec y i
    obtain ⟨cx, hcx⟩ := hperm_spec x (permFun y i)
    obtain ⟨cxy, hcxy⟩ := hperm_spec (x * y) i
    have h1 : (x * y).1.1 (e i) = (cy * cx) • e (permFun x (permFun y i)) := by
      change x.1.1 (y.1.1 (e i)) = _; rw [hcy, map_smul, hcx, smul_smul]
    exact hperm_uniq (x * y) i _ _ _ _ hcxy h1
  have hperm_one : ∀ i, permFun 1 i = i := fun i => by
    obtain ⟨c, hc⟩ := hperm_spec 1 i
    exact hperm_uniq 1 i _ _ _ _ hc (one_smul (ZMod 7) (e i)).symm
  let σ : E_grp →* Equiv.Perm (Fin 3) :=
    { toFun := fun x =>
        { toFun := permFun x
          invFun := permFun x⁻¹
          left_inv := fun i => by rw [← hperm_mul, inv_mul_cancel, hperm_one]
          right_inv := fun i => by rw [← hperm_mul, mul_inv_cancel, hperm_one] }
      map_one' := by ext i; exact congrArg Fin.val (hperm_one i)
      map_mul' := fun x y => by ext i; exact congrArg Fin.val (hperm_mul x y i) }
  have hker_le_B : σ.ker ≤ B := by
    intro x hx
    apply hCB x; intro b hb
    let bB : B := ⟨b, hb⟩
    have h1 : bB = (bB ^ 9) * (bB ^ 10) := by
      rw [← pow_add, show (9 : ℕ) + 10 = 18 + 1 by norm_num, pow_add, hB_pow18 bB, one_mul, pow_one]
    have hcomm1 : x * (bB ^ 9).1 = (bB ^ 9).1 * x := Subtype.ext (hA_cent _ (hB_split bB).1 x.1).symm
    have hcomm2 : x * (bB ^ 10).1 = (bB ^ 10).1 * x := by
      apply Subtype.ext; apply Subtype.ext
      apply LinearEquiv.toLinearMap_injective; apply LinearMap.ext_on_range hsp_e; intro i
      obtain ⟨cx, hcx⟩ := hperm_spec x i
      have hσ1 : permFun x i = i := by
        have : σ x = 1 := hx; exact congrArg (fun f : Equiv.Perm (Fin 3) => f i) this
      rw [hσ1] at hcx
      have hgP : (bB ^ 10).1.1.1 ∈ P := by rw [hP_def]; exact ⟨bB ^ 10, (hB_split bB).2, rfl⟩
      obtain ⟨cb, hcb⟩ := hPdiag _ hgP i
      have hcomp : ∀ (g₁ g₂ : E_grp), (g₁ * g₂).1.1 (e i) = g₁.1.1 (g₂.1.1 (e i)) := fun _ _ => rfl
      show (x * (bB ^ 10).1).1.1 (e i) = ((bB ^ 10).1 * x).1.1 (e i)
      rw [hcomp, hcomp, hcb, map_smul, hcx, map_smul, hcb, smul_smul, smul_smul, mul_comm]
    have hb_eq : b = (bB ^ 9).1 * (bB ^ 10).1 := congrArg Subtype.val h1
    rw [hb_eq, ← mul_assoc, hcomm1, mul_assoc, hcomm2, ← mul_assoc]
  have hEB_pow3 : ∃ m : ℕ, Nat.card (E_grp ⧸ B) = 3 ^ m := by
    have hp3 : IsPGroup 3 (E_grp ⧸ B) := fun q => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨1, by rw [pow_one]; exact (QuotientGroup.eq_one_iff (x ^ 3)).mpr (hAEB (hE_pow3 x.1 x.2))⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact hp3.exists_card_eq
  obtain ⟨m, hm⟩ := hEB_pow3
  have hdvd_ker : Nat.card (E_grp ⧸ B) ∣ Nat.card (E_grp ⧸ σ.ker) := by
    have hmul1 : Nat.card (E_grp ⧸ B) * Nat.card B = Nat.card E_grp := by
      rw [← Subgroup.index_eq_card]; exact Subgroup.index_mul_card B
    have hmul2 : Nat.card (E_grp ⧸ σ.ker) * Nat.card σ.ker = Nat.card E_grp := by
      rw [← Subgroup.index_eq_card]; exact Subgroup.index_mul_card σ.ker
    obtain ⟨d, hd⟩ := Subgroup.card_dvd_of_le hker_le_B
    refine ⟨d, ?_⟩
    have hpos : 0 < Nat.card σ.ker := Nat.card_pos
    have h3 : Nat.card (E_grp ⧸ σ.ker) * Nat.card σ.ker = (Nat.card (E_grp ⧸ B) * d) * Nat.card σ.ker := by
      rw [hmul2, ← hmul1, hd]; ring
    exact Nat.eq_of_mul_eq_mul_right hpos h3
  have hdvd6 : Nat.card (E_grp ⧸ σ.ker) ∣ 6 := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange σ).toEquiv]
    have h2 := Subgroup.card_subgroup_dvd_card σ.range
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h2
    rwa [Nat.card_eq_fintype_card]
  have hdvd : 3 ^ m ∣ 6 := hm ▸ hdvd_ker.trans hdvd6
  have hm1 : m ≤ 1 := by
    by_contra hge
    have h9 : 9 ∣ 6 := dvd_trans (by simpa using Nat.pow_dvd_pow 3 (by omega : 2 ≤ m)) hdvd
    norm_num at h9
  rw [hm]; exact Nat.pow_dvd_pow 3 hm1

/-- Helper for Case 3: pigeonhole contradiction when `|B / AE| ≥ 9` and `|E_grp / B| ∣ 3`. -/
lemma r7_scalar_not_card9 (hdim : Module.finrank (ZMod 7) E = 3)
    (H : Subgroup (E ≃ₗ[ZMod 7] E)) (A : Subgroup H)
    (hA_scalar : ∀ a ∈ A, ∃ c : ZMod 7, ∀ x : E, a.1 x = c • x)
    (E_grp : Subgroup H)
    (hE_comm : ∀ x ∈ E_grp, ∀ y ∈ E_grp, x * y * x⁻¹ * y⁻¹ ∈ A ∧ (x * y * x⁻¹ * y⁻¹) ^ 3 = 1)
    (hE_nonab : ∃ x ∈ E_grp, ∃ y ∈ E_grp, x * y * x⁻¹ * y⁻¹ ≠ 1)
    (hE_center : ∀ x ∈ E_grp, (∀ y ∈ E_grp, x * y = y * x) → x ∈ A)
    (B : Subgroup E_grp) (hBab : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a)
    (hB_norm : B.Normal)
    (hEB_dvd3 : Nat.card (E_grp ⧸ B) ∣ 3)
    (hBA_ge9 : 9 ≤ Nat.card (B ⧸ (A.subgroupOf E_grp).subgroupOf B)) : False := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod 7] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod 7] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype H := Fintype.ofFinite H
  have hE_nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ZMod 7) (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hA_cent : ∀ a ∈ A, ∀ h : H, a * h = h * a := by
    intro a ha h; obtain ⟨c, hc⟩ := hA_scalar a ha
    apply Subtype.ext; ext x; change a.1 (h.1 x) = h.1 (a.1 x); rw [hc (h.1 x), hc x, map_smul]
  let AE : Subgroup E_grp := A.subgroupOf E_grp
  let A3 : Subgroup H :=
    { carrier := {a | a ∈ A ∧ a ^ 3 = 1}
      one_mem' := ⟨A.one_mem, one_pow 3⟩
      mul_mem' := fun {a b} ha hb => ⟨A.mul_mem ha.1 hb.1, by
        rw [Commute.mul_pow (hA_cent a ha.1 b) 3, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨A.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hA3_le3 : Nat.card A3 ≤ 3 := by
    let f : A3 → {c : ZMod 7 // c ^ 3 = 1} := fun a => ⟨Classical.choose (hA_scalar a.1 a.2.1), by
      let c := Classical.choose (hA_scalar a.1 a.2.1)
      have hc := Classical.choose_spec (hA_scalar a.1 a.2.1)
      have hpow : ∀ m : ℕ, (a.1 ^ m).1 v₀ = (c ^ m) • v₀ := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ', pow_succ']; change a.1.1 ((a.1 ^ m).1 v₀) = _; rw [ih, map_smul, hc v₀, smul_smul, mul_comm]
      have h1 := hpow 3; rw [a.2.2] at h1
      have h2 : (c ^ 3 - 1) • v₀ = 0 := by rw [sub_smul, one_smul, ← h1]; exact sub_self _
      exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv₀)⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hceq : Classical.choose (hA_scalar a.1 a.2.1) = Classical.choose (hA_scalar b.1 b.2.1) :=
        congrArg Subtype.val hab
      apply Subtype.ext; apply Subtype.ext; ext x
      rw [Classical.choose_spec (hA_scalar a.1 a.2.1) x, Classical.choose_spec (hA_scalar b.1 b.2.1) x, hceq]
    have h1 := Nat.card_le_card_of_injective f hf_inj
    have h2 : Nat.card {c : ZMod 7 // c ^ 3 = 1} = 3 := by rw [Nat.card_eq_fintype_card]; decide
    omega
  have hB_lt : B ≠ ⊤ := by
    intro htop
    obtain ⟨x, hx, y, hy, hxy⟩ := hE_nonab
    have hc : x * y = y * x := congrArg Subtype.val (hBab ⟨x, hx⟩ (htop ▸ Subgroup.mem_top _) ⟨y, hy⟩ (htop ▸ Subgroup.mem_top _))
    exact hxy (by rw [hc]; group)
  have hEB_eq3 : Nat.card (E_grp ⧸ B) = 3 := by
    have hgt1 : 1 < Nat.card (E_grp ⧸ B) := by
      rw [← Subgroup.index_eq_card]
      by_contra hle
      have hpos : 0 < B.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      exact hB_lt (Subgroup.index_eq_one.mp (by omega))
    rcases (Nat.dvd_prime Nat.prime_three).mp hEB_dvd3 with h1 | h3
    · omega
    · exact h3
  obtain ⟨x, hxB⟩ : ∃ x : E_grp, x ∉ B := by
    by_contra hall; push Not at hall; exact hB_lt (eq_top_iff.mpr fun z _ => hall z)
  let f_comm : B ⧸ AE.subgroupOf B → A3 := Quotient.lift
    (fun b : B => ⟨x.1 * b.1.1 * x.1⁻¹ * b.1.1⁻¹, (hE_comm x.1 x.2 b.1.1 b.1.2).1, (hE_comm x.1 x.2 b.1.1 b.1.2).2⟩)
    (fun b₁ b₂ h => by
      have ha : (b₁⁻¹ * b₂).1.1 ∈ A := (QuotientGroup.leftRel_apply (s := AE.subgroupOf B)).mp h
      apply Subtype.ext
      change x.1 * b₁.1.1 * x.1⁻¹ * b₁.1.1⁻¹ = x.1 * b₂.1.1 * x.1⁻¹ * b₂.1.1⁻¹
      have h1 : b₂.1.1 = b₁.1.1 * (b₁⁻¹ * b₂).1.1 := by
        change b₂.1.1 = b₁.1.1 * (b₁.1.1⁻¹ * b₂.1.1); group
      rw [h1]
      have hc' : (b₁⁻¹ * b₂).1.1 * x.1⁻¹ = x.1⁻¹ * (b₁⁻¹ * b₂).1.1 := hA_cent _ ha x.1⁻¹
      calc x.1 * b₁.1.1 * x.1⁻¹ * b₁.1.1⁻¹
          = x.1 * b₁.1.1 * (x.1⁻¹ * (b₁⁻¹ * b₂).1.1) * (b₁⁻¹ * b₂).1.1⁻¹ * b₁.1.1⁻¹ := by group
        _ = x.1 * b₁.1.1 * ((b₁⁻¹ * b₂).1.1 * x.1⁻¹) * (b₁⁻¹ * b₂).1.1⁻¹ * b₁.1.1⁻¹ := by rw [← hc']
        _ = x.1 * (b₁.1.1 * (b₁⁻¹ * b₂).1.1) * x.1⁻¹ * (b₁.1.1 * (b₁⁻¹ * b₂).1.1)⁻¹ := by group)
  have hnot_inj : ¬ Function.Injective f_comm := fun hinj => by
    have hle : Nat.card (B ⧸ (A.subgroupOf E_grp).subgroupOf B) ≤ Nat.card A3 :=
      Nat.card_le_card_of_injective f_comm hinj
    omega
  rw [Function.Injective] at hnot_inj; push Not at hnot_inj
  obtain ⟨q₁, q₂, hfeq, hqne⟩ := hnot_inj
  obtain ⟨b₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨b₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  let b : B := b₁⁻¹ * b₂
  have hb_notA : b.1.1 ∉ A := fun ha => hqne (QuotientGroup.eq.mpr ha)
  have hbx_comm : x * b.1 = b.1 * x := by
    have h1 : x.1 * b₁.1.1 * x.1⁻¹ * b₁.1.1⁻¹ = x.1 * b₂.1.1 * x.1⁻¹ * b₂.1.1⁻¹ := congrArg Subtype.val hfeq
    have hb2 : b₂.1.1 = b₁.1.1 * b.1.1 := by change b₂.1.1 = b₁.1.1 * (b₁.1.1⁻¹ * b₂.1.1); group
    have hcb : x.1 * b.1.1 * x.1⁻¹ * b.1.1⁻¹ ∈ A := (hE_comm x.1 x.2 b.1.1 b.1.2).1
    have hcent := hA_cent _ hcb b₁.1.1
    have h2 : x.1 * b₁.1.1 * x.1⁻¹ * b₁.1.1⁻¹ = (x.1 * b₁.1.1 * x.1⁻¹ * b₁.1.1⁻¹) * (x.1 * b.1.1 * x.1⁻¹ * b.1.1⁻¹) := by
      calc x.1 * b₁.1.1 * x.1⁻¹ * b₁.1.1⁻¹
          = x.1 * b₂.1.1 * x.1⁻¹ * b₂.1.1⁻¹ := h1
        _ = x.1 * (b₁.1.1 * b.1.1) * x.1⁻¹ * (b₁.1.1 * b.1.1)⁻¹ := by rw [hb2]
        _ = (x.1 * b₁.1.1 * x.1⁻¹ * b₁.1.1⁻¹) * (b₁.1.1 * (x.1 * b.1.1 * x.1⁻¹ * b.1.1⁻¹) * b₁.1.1⁻¹) := by group
        _ = (x.1 * b₁.1.1 * x.1⁻¹ * b₁.1.1⁻¹) * ((x.1 * b.1.1 * x.1⁻¹ * b.1.1⁻¹) * b₁.1.1 * b₁.1.1⁻¹) := by rw [← hcent]
        _ = (x.1 * b₁.1.1 * x.1⁻¹ * b₁.1.1⁻¹) * (x.1 * b.1.1 * x.1⁻¹ * b.1.1⁻¹) := by group
    have h3 : x.1 * b.1.1 * x.1⁻¹ * b.1.1⁻¹ = 1 := mul_left_cancel (h2.symm.trans (mul_one _).symm)
    apply Subtype.ext
    calc x.1 * b.1.1 = (x.1 * b.1.1 * x.1⁻¹ * b.1.1⁻¹) * (b.1.1 * x.1) := by group
      _ = 1 * (b.1.1 * x.1) := by rw [h3]
      _ = b.1.1 * x.1 := one_mul _
  have hb_cent : ∀ y ∈ E_grp, b.1.1 * y = y * b.1.1 := by
    intro y hy
    let yE : E_grp := ⟨y, hy⟩
    have hcos3 : (yE : E_grp ⧸ B) = 1 ∨ (yE : E_grp ⧸ B) = (x : E_grp ⧸ B) ∨ (yE : E_grp ⧸ B) = (x * x : E_grp ⧸ B) := by
      have hx1 : (x : E_grp ⧸ B) ≠ 1 := fun h => hxB ((QuotientGroup.eq_one_iff x).mp h)
      have hx3 : (x : E_grp ⧸ B) ^ 3 = 1 := by
        rw [← hEB_eq3, Nat.card_eq_fintype_card]; exact pow_card_eq_one
      have hx2_ne1 : (x * x : E_grp ⧸ B) ≠ 1 := fun h => by
        have hsq : (x : E_grp ⧸ B) ^ 2 = 1 := by simpa [sq] using h
        have h1 : (x : E_grp ⧸ B) = 1 := by
          calc (x : E_grp ⧸ B) = (x : E_grp ⧸ B) ^ 2 * (x : E_grp ⧸ B) := by rw [hsq, one_mul]
            _ = (x : E_grp ⧸ B) ^ 3 := (pow_succ _ 2).symm
            _ = 1 := hx3
        exact hx1 h1
      have hx_ne2 : (x : E_grp ⧸ B) ≠ (x * x : E_grp ⧸ B) := fun h => by
        have h1 : (x : E_grp ⧸ B) * 1 = (x : E_grp ⧸ B) * (x : E_grp ⧸ B) := by simpa using h
        exact hx1 (mul_left_cancel h1).symm
      by_contra hnone; push Not at hnone
      let s4 : Finset (E_grp ⧸ B) := {(1 : E_grp ⧸ B), (x : E_grp ⧸ B), (x * x : E_grp ⧸ B), (yE : E_grp ⧸ B)}
      have h4 : s4.card = 4 := by
        dsimp only [s4]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hnone.2.2.symm]
        · simp [hx_ne2, hnone.2.1.symm]
        · simp [hx1.symm, hx2_ne1.symm, hnone.1.symm]
      have hle := Finset.card_le_univ s4
      rw [h4, ← Nat.card_eq_fintype_card, hEB_eq3] at hle; omega
    rcases hcos3 with h1 | h2 | h3
    · exact congrArg Subtype.val (hBab b.1 b.2 yE ((QuotientGroup.eq_one_iff yE).mp h1))
    · have hmem : x⁻¹ * yE ∈ B := QuotientGroup.eq.mp h2.symm
      have hc1 : b.1 * (x⁻¹ * yE) = (x⁻¹ * yE) * b.1 := hBab b.1 b.2 _ hmem
      have h1 : b.1 * yE = yE * b.1 := by
        calc b.1 * yE = (b.1 * x) * (x⁻¹ * yE) := by group
          _ = (x * b.1) * (x⁻¹ * yE) := by rw [← hbx_comm]
          _ = x * (b.1 * (x⁻¹ * yE)) := by group
          _ = x * ((x⁻¹ * yE) * b.1) := by rw [hc1]
          _ = yE * b.1 := by group
      exact congrArg Subtype.val h1
    · have hmem : (x * x)⁻¹ * yE ∈ B := QuotientGroup.eq.mp h3.symm
      have hc1 : b.1 * ((x * x)⁻¹ * yE) = ((x * x)⁻¹ * yE) * b.1 := hBab b.1 b.2 _ hmem
      have hbx2 : x * x * b.1 = b.1 * (x * x) := by
        calc x * x * b.1 = x * (x * b.1) := by group
          _ = x * (b.1 * x) := by rw [hbx_comm]
          _ = (x * b.1) * x := by group
          _ = (b.1 * x) * x := by rw [hbx_comm]
          _ = b.1 * (x * x) := by group
      have h1 : b.1 * yE = yE * b.1 := by
        calc b.1 * yE = (b.1 * (x * x)) * ((x * x)⁻¹ * yE) := by group
          _ = (x * x * b.1) * ((x * x)⁻¹ * yE) := by rw [← hbx2]
          _ = x * x * (b.1 * ((x * x)⁻¹ * yE)) := by group
          _ = x * x * (((x * x)⁻¹ * yE) * b.1) := by rw [hc1]
          _ = yE * b.1 := by group
      exact congrArg Subtype.val h1
  exact hb_notA (hE_center b.1.1 b.1.2 hb_cent)

/-- Helper for Case 3: a scalar subgroup `A ≤ H ≤ GL(E)` over `ZMod 7` has `Nat.card A ∣ 6`. -/
lemma r7_scalar_A_dvd6 (hdim : Module.finrank (ZMod 7) E = 3)
    (H : Subgroup (E ≃ₗ[ZMod 7] E)) (A : Subgroup H)
    (hA_scalar : ∀ a ∈ A, ∃ c : ZMod 7, ∀ x : E, a.1 x = c • x) :
    Nat.card A ∣ 6 := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod 7] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod 7] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype H := Fintype.ofFinite H
  have hE_nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ZMod 7) (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let scal : A →* (ZMod 7)ˣ :=
    { toFun := fun a => Units.mk0 (Classical.choose (hA_scalar a.1 a.2)) (fun h0 => hv₀ (a.1.1.injective (by
        have h1 := Classical.choose_spec (hA_scalar a.1 a.2) v₀; rw [h1, h0, zero_smul, map_zero])))
      map_one' := by
        apply Units.ext; have h1 := Classical.choose_spec (hA_scalar 1 A.one_mem) v₀
        have h2 : (Classical.choose (hA_scalar 1 A.one_mem) - 1) • v₀ = 0 := by
          rw [sub_smul, one_smul, ← h1]; exact sub_self _
        exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv₀)
      map_mul' := fun a b => by
        apply Units.ext
        have ha := Classical.choose_spec (hA_scalar a.1 a.2)
        have hb := Classical.choose_spec (hA_scalar b.1 b.2)
        have hab := Classical.choose_spec (hA_scalar (a.1 * b.1) (A.mul_mem a.2 b.2)) v₀
        have h1 : (a.1 * b.1).1 v₀ = (Classical.choose (hA_scalar a.1 a.2) * Classical.choose (hA_scalar b.1 b.2)) • v₀ := by
          change a.1.1 (b.1.1 v₀) = _; rw [hb v₀, map_smul, ha v₀, smul_smul, mul_comm]
        have h2 : (Classical.choose (hA_scalar (a.1 * b.1) (A.mul_mem a.2 b.2)) -
            Classical.choose (hA_scalar a.1 a.2) * Classical.choose (hA_scalar b.1 b.2)) • v₀ = 0 := by
          rw [sub_smul, ← hab, ← h1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv₀) }
  have hscal_inj : Function.Injective scal := by
    intro a b hab
    have hceq : Classical.choose (hA_scalar a.1 a.2) = Classical.choose (hA_scalar b.1 b.2) :=
      congrArg Units.val hab
    apply Subtype.ext; apply Subtype.ext; ext x
    rw [Classical.choose_spec (hA_scalar a.1 a.2) x, Classical.choose_spec (hA_scalar b.1 b.2) x, hceq]
  have h1 : Nat.card A = Nat.card scal.range :=
    Nat.card_congr (Equiv.ofBijective scal.rangeRestrict
      ⟨fun a b h => hscal_inj (congrArg Subtype.val h), scal.rangeRestrict_surjective⟩)
  rw [h1]
  have h2 := Subgroup.card_subgroup_dvd_card scal.range
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card] at h2
  rwa [Nat.card_eq_fintype_card]

/-- Helper for `r7_scalar_card_nine`: `|B| ≤ 2 * |B3sub|` where `B3sub = {b ∈ B | b^9 = 1}`. -/
lemma r7_scalar_B_le_2B3 (hdim : Module.finrank (ZMod 7) E = 3)
    (H : Subgroup (E ≃ₗ[ZMod 7] E))
    (A : Subgroup H) (hA_scalar : ∀ a ∈ A, ∃ c : ZMod 7, ∀ x : E, a.1 x = c • x)
    (E_grp : Subgroup H) (hE_pow3 : ∀ x ∈ E_grp, x ^ 3 ∈ A)
    (B : Subgroup E_grp) (B3sub : Subgroup B)
    (hB3_mem : ∀ b : B, b ∈ B3sub ↔ b ^ 9 = 1)
    (hB_pow18 : ∀ b : B, b ^ 18 = 1) :
    Nat.card B ≤ 2 * Nat.card B3sub := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod 7] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod 7] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype H := Fintype.ofFinite H
  have hE_nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ZMod 7) (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hA_cent : ∀ a ∈ A, ∀ h : H, a * h = h * a := by
    intro a ha h; obtain ⟨c, hc⟩ := hA_scalar a ha
    apply Subtype.ext; ext x; change a.1 (h.1 x) = h.1 (a.1 x); rw [hc (h.1 x), hc x, map_smul]
  have hB_pow18H : ∀ b : B, b.1.1 ^ 18 = 1 := fun b => by
    have h1 := congrArg (fun z : B => z.1.1) (hB_pow18 b)
    rwa [Subgroup.coe_pow, Subgroup.coe_pow] at h1
  have hB_pow9A : ∀ b : B, b.1.1 ^ 9 ∈ A := fun b => by
    have h1 : b.1.1 ^ 3 ∈ A := hE_pow3 b.1.1 b.1.2
    have h2 : (b.1.1 ^ 3) ^ 3 ∈ A := A.pow_mem h1 3
    rwa [← pow_mul] at h2
  let B2 : Subgroup H :=
    { carrier := {a | a ∈ A ∧ a ^ 2 = 1}
      one_mem' := ⟨A.one_mem, one_pow 2⟩
      mul_mem' := fun {a b} ha hb => ⟨A.mul_mem ha.1 hb.1, by
        rw [Commute.mul_pow (hA_cent a ha.1 b) 2, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨A.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hB2_le2 : Nat.card B2 ≤ 2 := by
    let f : B2 → {c : ZMod 7 // c ^ 2 = 1} := fun a => ⟨Classical.choose (hA_scalar a.1 a.2.1), by
      set c := Classical.choose (hA_scalar a.1 a.2.1)
      have hc : ∀ x : E, a.1.1 x = c • x := Classical.choose_spec (hA_scalar a.1 a.2.1)
      have hsq : (a.1 ^ 2).1 v₀ = (c ^ 2) • v₀ := by
        rw [sq]; change a.1.1 (a.1.1 v₀) = _; rw [hc v₀, map_smul, hc v₀, smul_smul, sq]
      rw [a.2.2] at hsq
      have h2 : (c ^ 2 - 1) • v₀ = 0 := by rw [sub_smul, one_smul, ← hsq]; exact sub_self _
      exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv₀)⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hceq : Classical.choose (hA_scalar a.1 a.2.1) = Classical.choose (hA_scalar b.1 b.2.1) :=
        congrArg Subtype.val hab
      apply Subtype.ext; apply Subtype.ext; ext x
      rw [Classical.choose_spec (hA_scalar a.1 a.2.1) x, Classical.choose_spec (hA_scalar b.1 b.2.1) x, hceq]
    have h1 := Nat.card_le_card_of_injective f hf_inj
    have h2 : Nat.card {c : ZMod 7 // c ^ 2 = 1} = 2 := by rw [Nat.card_eq_fintype_card]; decide
    omega
  have hpow10_mem : ∀ b : B, b ^ 10 ∈ B3sub := fun b =>
    (hB3_mem _).mpr (by rw [← pow_mul, show (10 : ℕ) * 9 = 18 * 5 from rfl, pow_mul, hB_pow18 b, one_pow])
  let g : B → B2 × B3sub := fun b =>
    (⟨b.1.1 ^ 9, hB_pow9A b, by rw [← pow_mul]; exact hB_pow18H b⟩,
     ⟨b ^ 10, hpow10_mem b⟩)
  have hg_inj : Function.Injective g := by
    intro b₁ b₂ hEq
    have h1 : b₁.1.1 ^ 9 = b₂.1.1 ^ 9 := congrArg (fun p : B2 × B3sub => p.1.1) hEq
    have h2B : b₁ ^ 10 = b₂ ^ 10 := congrArg (fun p : B2 × B3sub => p.2.1) hEq
    have h2 : b₁.1.1 ^ 10 = b₂.1.1 ^ 10 := by
      have h2' := congrArg (fun z : B => z.1.1) h2B
      rwa [Subgroup.coe_pow, Subgroup.coe_pow, Subgroup.coe_pow, Subgroup.coe_pow] at h2'
    have hb : ∀ x : H, x ^ 18 = 1 → x = x ^ 9 * x ^ 10 := fun x hx => by
      rw [← pow_add, show (9 : ℕ) + 10 = 18 + 1 from rfl, pow_succ, hx, one_mul]
    apply Subtype.ext; apply Subtype.ext
    rw [hb b₁.1.1 (hB_pow18H b₁), hb b₂.1.1 (hB_pow18H b₂), h1, h2]
  have h1 := Nat.card_le_card_of_injective g hg_inj
  rw [Nat.card_prod] at h1
  exact h1.trans (Nat.mul_le_mul_right _ hB2_le2)

/-- Pure group-theoretic helper: in a finite group `G` with abelian normal subgroup `A` such that
`[G, G] ≤ A`, there exists a self-centralizing abelian normal subgroup `B` containing `A`. -/
lemma r7_scalar_exists_max_ab {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) (hA_cent : ∀ a ∈ A, ∀ g : G, a * g = g * a)
    (hG_comm : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ A) :
    ∃ B : Subgroup G, A ≤ B ∧ (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) ∧ B.Normal ∧
      ∀ x : G, (∀ b ∈ B, x * b = b * x) → x ∈ B := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let S_ab : Set (Subgroup G) := {B | A ≤ B ∧ ∀ a ∈ B, ∀ b ∈ B, a * b = b * a}
  obtain ⟨B, ⟨hAB, hBab⟩, hBmax⟩ :=
    Set.Finite.exists_maximalFor (fun B : Subgroup G => Nat.card B) S_ab (Set.toFinite S_ab)
      ⟨A, le_rfl, fun a ha b _ => hA_cent a ha b⟩
  have hB_norm : B.Normal := ⟨fun b hb x => by
    have hc : x * b * x⁻¹ * b⁻¹ ∈ A := hG_comm x b
    have h1 : x * b * x⁻¹ = (x * b * x⁻¹ * b⁻¹) * b := by group
    rw [h1]; exact B.mul_mem (hAB hc) hb⟩
  refine ⟨B, hAB, hBab, hB_norm, fun x hx => ?_⟩
  let B' : Subgroup G :=
    { carrier := {g | ∃ b ∈ B, ∃ k : ℤ, g = b * x ^ k}
      one_mem' := ⟨1, B.one_mem, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨b₁, hb₁, k₁, rfl⟩ ⟨b₂, hb₂, k₂, rfl⟩
        have cx1 : x ^ k₁ * b₂ = b₂ * x ^ k₁ := (Commute.zpow_left (hx b₂ hb₂) k₁).eq
        refine ⟨b₁ * b₂, B.mul_mem hb₁ hb₂, k₁ + k₂, ?_⟩
        rw [zpow_add]
        calc b₁ * x ^ k₁ * (b₂ * x ^ k₂) = b₁ * (x ^ k₁ * b₂) * x ^ k₂ := by group
          _ = b₁ * (b₂ * x ^ k₁) * x ^ k₂ := by rw [cx1]
          _ = b₁ * b₂ * (x ^ k₁ * x ^ k₂) := by group
      inv_mem' := by
        rintro _ ⟨b, hb, k, rfl⟩
        have cxb : x ^ (-k) * b⁻¹ = b⁻¹ * x ^ (-k) := ((Commute.inv_right (hx b hb)).zpow_left (-k)).eq
        refine ⟨b⁻¹, B.inv_mem hb, -k, ?_⟩
        rw [mul_inv_rev, ← zpow_neg, cxb] }
  have hBB' : B ≤ B' := fun b hb => ⟨b, hb, 0, by simp⟩
  have hB'ab : ∀ u ∈ B', ∀ v ∈ B', u * v = v * u := by
    rintro _ ⟨b₁, hb₁, k₁, rfl⟩ _ ⟨b₂, hb₂, k₂, rfl⟩
    have c12 : b₁ * b₂ = b₂ * b₁ := hBab b₁ hb₁ b₂ hb₂
    have cx1 : x ^ k₁ * b₂ = b₂ * x ^ k₁ := (Commute.zpow_left (hx b₂ hb₂) k₁).eq
    have cx2 : x ^ k₂ * b₁ = b₁ * x ^ k₂ := (Commute.zpow_left (hx b₁ hb₁) k₂).eq
    have cxx : x ^ k₁ * x ^ k₂ = x ^ k₂ * x ^ k₁ := (Commute.zpow_zpow_self x k₁ k₂).eq
    calc b₁ * x ^ k₁ * (b₂ * x ^ k₂) = b₁ * (x ^ k₁ * b₂) * x ^ k₂ := by group
      _ = b₁ * (b₂ * x ^ k₁) * x ^ k₂ := by rw [cx1]
      _ = (b₁ * b₂) * (x ^ k₁ * x ^ k₂) := by group
      _ = (b₂ * b₁) * (x ^ k₂ * x ^ k₁) := by rw [c12, cxx]
      _ = b₂ * (b₁ * x ^ k₂) * x ^ k₁ := by group
      _ = b₂ * (x ^ k₂ * b₁) * x ^ k₁ := by rw [cx2]
      _ = b₂ * x ^ k₂ * (b₁ * x ^ k₁) := by group
  have hcard_le : Nat.card B ≤ Nat.card B' :=
    Nat.card_le_card_of_injective (fun u : B => (⟨u.1, hBB' u.2⟩ : B'))
      (fun a b h => Subtype.ext (congrArg (fun z : B' => z.1) h))
  have hle_card : Nat.card B' ≤ Nat.card B := hBmax ⟨hAB.trans hBB', hB'ab⟩ hcard_le
  have hcard_eq : Fintype.card B = Fintype.card B' := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; omega
  have hbij := (Fintype.bijective_iff_injective_and_card (fun u : B => (⟨u.1, hBB' u.2⟩ : B'))).mpr
    ⟨fun a b h => Subtype.ext (congrArg (fun z : B' => z.1) h), hcard_eq⟩
  obtain ⟨⟨u, hu⟩, hux⟩ := hbij.2 ⟨x, ⟨1, B.one_mem, 1, by simp⟩⟩
  have hux' : u = x := congrArg (fun z : B' => z.1) hux
  exact hux' ▸ hu

/-- Pure group-theoretic helper: `|B| = |B ⧸ (A.subgroupOf B)| * |A|` when `A ≤ B`. -/
lemma card_mul_of_le {G : Type*} [Group G] (A B : Subgroup G) (hAB : A ≤ B) :
    Nat.card B = Nat.card (B ⧸ A.subgroupOf B) * Nat.card A := by
  have h1 := Subgroup.index_mul_card (A.subgroupOf B)
  rw [Subgroup.index_eq_card, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAB).toEquiv] at h1
  exact h1.symm

/-- Pure group-theoretic helper: if `g ^ 3 ∈ N` for all `g ∈ G`, then `|G ⧸ N| = 3 ^ k`. -/
lemma card_quotient_pow_three {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (h3 : ∀ g : G, g ^ 3 ∈ N) : ∃ k : ℕ, Nat.card (G ⧸ N) = 3 ^ k := by
  have hp3 : IsPGroup 3 (G ⧸ N) := fun q => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨1, by rw [pow_one]; exact (QuotientGroup.eq_one_iff (g ^ 3)).mpr (h3 g)⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact hp3.exists_card_eq

/-- Helper for `r7_scalar_card_nine`: `|B ⧸ A| ≤ 3` for a self-centralizing abelian normal `B ≤ E_grp`. -/
lemma r7_scalar_BA_le3 (hdim : Module.finrank (ZMod 7) E = 3)
    (H : Subgroup (E ≃ₗ[ZMod 7] E)) (A : Subgroup H)
    (hA_scalar : ∀ a ∈ A, ∃ c : ZMod 7, ∀ x : E, a.1 x = c • x)
    (E_grp : Subgroup H) (_hAE : A ≤ E_grp)
    (hE_pow3 : ∀ x ∈ E_grp, x ^ 3 ∈ A)
    (hE_comm : ∀ x ∈ E_grp, ∀ y ∈ E_grp, x * y * x⁻¹ * y⁻¹ ∈ A ∧ (x * y * x⁻¹ * y⁻¹) ^ 3 = 1)
    (hE_nonab : ∃ x ∈ E_grp, ∃ y ∈ E_grp, x * y * x⁻¹ * y⁻¹ ≠ 1)
    (hE_center : ∀ x ∈ E_grp, (∀ y ∈ E_grp, x * y = y * x) → x ∈ A)
    (h3A : 3 ∣ Nat.card A)
    (B : Subgroup E_grp) (hAEB : A.subgroupOf E_grp ≤ B)
    (hBab : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hB_norm : B.Normal)
    (hCB : ∀ x : E_grp, (∀ b ∈ B, x * b = b * x) → x ∈ B)
    (hBA_pow3 : ∃ k : ℕ, Nat.card (B ⧸ (A.subgroupOf E_grp).subgroupOf B) = 3 ^ k)
    (hB_eq_mul : Nat.card B = Nat.card (B ⧸ (A.subgroupOf E_grp).subgroupOf B) * Nat.card A) :
    Nat.card (B ⧸ (A.subgroupOf E_grp).subgroupOf B) ≤ 3 := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod 7] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod 7] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype H := Fintype.ofFinite H
  let AE : Subgroup E_grp := A.subgroupOf E_grp
  have hA_dvd6 : Nat.card A ∣ 6 := r7_scalar_A_dvd6 hdim H A hA_scalar
  have hA_pow6 : ∀ a ∈ A, a ^ 6 = 1 := fun a ha => by
    have h1 : (⟨a, ha⟩ : A) ^ Nat.card A = 1 := by rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    obtain ⟨d, hd⟩ := hA_dvd6
    have h2 : a ^ Nat.card A = 1 := congrArg Subtype.val h1
    rw [hd, pow_mul, h2, one_pow]
  let B3sub : Subgroup B :=
    { carrier := {b : B | b ^ 9 = 1}
      one_mem' := one_pow 9
      mul_mem' := fun {a b} ha hb => by
        change (a * b) ^ 9 = 1
        have hc : a * b = b * a := Subtype.ext (hBab a.1 a.2 b.1 b.2)
        rw [Commute.mul_pow hc 9, show a ^ 9 = 1 from ha, show b ^ 9 = 1 from hb, one_mul]
      inv_mem' := fun {a} ha => by
        change a⁻¹ ^ 9 = 1; rw [inv_pow, show a ^ 9 = 1 from ha, inv_one] }
  have hB_pow18H : ∀ b : B, b.1.1 ^ 18 = 1 := fun b => by
    have h1 : b.1.1 ^ 3 ∈ A := hE_pow3 b.1.1 b.1.2
    have h2 := hA_pow6 (b.1.1 ^ 3) h1
    rwa [← pow_mul] at h2
  have hB_pow18 : ∀ b : B, b ^ 18 = 1 := fun b => by
    apply Subtype.ext; apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_pow]; exact hB_pow18H b
  have hB_pow9A : ∀ b : B, b.1.1 ^ 9 ∈ A := fun b => by
    have h1 : b.1.1 ^ 3 ∈ A := hE_pow3 b.1.1 b.1.2
    have h2 : (b.1.1 ^ 3) ^ 3 ∈ A := A.pow_mem h1 3
    rwa [← pow_mul] at h2
  have hB_split : ∀ b : B, b ^ 9 ∈ AE.subgroupOf B ∧ b ^ 10 ∈ B3sub := fun b =>
    ⟨by show (b ^ 9).1.1 ∈ A; rw [Subgroup.coe_pow, Subgroup.coe_pow]; exact hB_pow9A b,
     by show (b ^ 10) ^ 9 = 1; rw [← pow_mul, show (10 : ℕ) * 9 = 18 * 5 from rfl, pow_mul, hB_pow18 b, one_pow]⟩
  have hB_le_2B3 : Nat.card B ≤ 2 * Nat.card B3sub :=
    r7_scalar_B_le_2B3 hdim H A hA_scalar E_grp hE_pow3 B B3sub (fun _ => Iff.rfl) hB_pow18
  let incl : B →* (E ≃ₗ[ZMod 7] E) := H.subtype.comp (E_grp.subtype.comp B.subtype)
  have hincl_inj : Function.Injective incl := fun a b h => Subtype.ext (Subtype.ext (Subtype.ext h))
  let P : Subgroup (E ≃ₗ[ZMod 7] E) := B3sub.map incl
  have hP_card : Nat.card P = Nat.card B3sub :=
    (Nat.card_congr (Subgroup.equivMapOfInjective B3sub incl hincl_inj).toEquiv).symm
  have hPp : IsPGroup 3 P := by
    intro p
    obtain ⟨b, hb, hbp⟩ := p.2
    refine ⟨2, Subtype.ext ?_⟩
    rw [Subgroup.coe_pow, Subgroup.coe_one, ← hbp, show (3 : ℕ) ^ 2 = 9 from rfl, ← map_pow, show b ^ 9 = 1 from hb, map_one]
  have hPab : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a := by
    rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩
    rw [← map_mul, ← map_mul]
    exact congrArg incl (Subtype.ext (hBab a.1 a.2 b.1 b.2))
  have hA_ge3 : 3 ≤ Nat.card A := Nat.le_of_dvd Nat.card_pos h3A
  rcases r7_abelian_three_group_bound hdim P hPp hPab with hle9 | ⟨_, e, he_lin, hPdiag, hPdist⟩
  · obtain ⟨k, hk⟩ := hBA_pow3
    rw [hk] at hB_eq_mul ⊢
    have h18 : 3 ^ k * 3 ≤ 18 := by
      calc 3 ^ k * 3 ≤ 3 ^ k * Nat.card A := Nat.mul_le_mul_left _ hA_ge3
        _ = Nat.card B := hB_eq_mul.symm
        _ ≤ 2 * Nat.card B3sub := hB_le_2B3
        _ = 2 * Nat.card P := by rw [hP_card]
        _ ≤ 2 * 9 := Nat.mul_le_mul_left 2 hle9
        _ = 18 := by norm_num
    have hk1 : k ≤ 1 := by
      by_contra hge
      have h9 : 9 ≤ 3 ^ k := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact (Nat.pow_le_pow_right (by norm_num) hk1).trans (by norm_num)
  · obtain ⟨k, hk⟩ := hBA_pow3
    by_contra hgt3
    have hBA_ge9 : 9 ≤ Nat.card (B ⧸ AE.subgroupOf B) := by
      rw [hk] at hgt3 ⊢
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have : 3 ^ k ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact (by norm_num : 9 = 3 ^ 2) ▸ Nat.pow_le_pow_right (by norm_num) hk2
    have hEB_dvd3 := r7_scalar_EB_dvd3 hdim H A hA_scalar E_grp hE_pow3 B hAEB hB_norm hCB
      B3sub (fun _ => Iff.rfl) hB_pow18 hB_split e he_lin P rfl hPdiag hPdist
    exact r7_scalar_not_card9 hdim H A hA_scalar E_grp hE_comm hE_nonab hE_center
      B hBab hB_norm hEB_dvd3 hBA_ge9

/-- Step 2 of Case 3 for `(dim E = 3, r = 7)`: the extra-special quotient `E_grp ⧸ A` has order `9`. -/
lemma r7_scalar_card_nine (hdim : Module.finrank (ZMod 7) E = 3)
    (H : Subgroup (E ≃ₗ[ZMod 7] E)) (A : Subgroup H)
    (hA_scalar : ∀ a ∈ A, ∃ c : ZMod 7, ∀ x : E, a.1 x = c • x)
    (E_grp : Subgroup H) (hAE : A ≤ E_grp) (_hE_neA : E_grp ≠ A)
    (hE_pow3 : ∀ x ∈ E_grp, x ^ 3 ∈ A)
    (hE_comm : ∀ x ∈ E_grp, ∀ y ∈ E_grp, x * y * x⁻¹ * y⁻¹ ∈ A ∧ (x * y * x⁻¹ * y⁻¹) ^ 3 = 1)
    (hE_nonab : ∃ x ∈ E_grp, ∃ y ∈ E_grp, x * y * x⁻¹ * y⁻¹ ≠ 1)
    (hE_center : ∀ x ∈ E_grp, (∀ y ∈ E_grp, x * y = y * x) → x ∈ A)
    (h3A : 3 ∣ Nat.card A) :
    Nat.card (E_grp ⧸ A.subgroupOf E_grp) = 9 := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod 7] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod 7] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype H := Fintype.ofFinite H
  have hA_cent : ∀ a ∈ A, ∀ h : H, a * h = h * a := by
    intro a ha h; obtain ⟨c, hc⟩ := hA_scalar a ha
    apply Subtype.ext; ext x; change a.1 (h.1 x) = h.1 (a.1 x); rw [hc (h.1 x), hc x, map_smul]
  let AE : Subgroup E_grp := A.subgroupOf E_grp
  have hAE_norm : AE.Normal := ⟨fun a ha x => by
    change x.1 * a.1 * x.1⁻¹ ∈ A
    rw [← hA_cent a.1 ha x.1]; simpa only [mul_inv_cancel_right] using (show a.1 ∈ A from ha)⟩
  obtain ⟨B, hAEB, hBab, hB_norm, hCB⟩ :=
    r7_scalar_exists_max_ab AE (fun a ha g => Subtype.ext (hA_cent a.1 ha g.1))
      (fun x y => (hE_comm x.1 x.2 y.1 y.2).1)
  have hEB_le_BA : Nat.card (E_grp ⧸ B) ≤ Nat.card (B ⧸ AE.subgroupOf B) :=
    r7_scalar_EB_le_BA hdim H A hA_scalar E_grp hAE hE_pow3 hE_comm hE_nonab B hAEB hBab hCB
  have hBA_pow3 : ∃ k : ℕ, Nat.card (B ⧸ AE.subgroupOf B) = 3 ^ k := by
    have : (AE.subgroupOf B).Normal := ⟨fun a ha b => by
      change (b.1 * a.1 * b.1⁻¹) ∈ AE; exact hAE_norm.conj_mem a.1 ha b.1⟩
    exact card_quotient_pow_three (AE.subgroupOf B) fun b => by
      show (b ^ 3).1.1 ∈ A; rw [Subgroup.coe_pow, Subgroup.coe_pow]; exact hE_pow3 b.1.1 b.1.2
  have hEB_pow3 : ∃ m : ℕ, Nat.card (E_grp ⧸ B) = 3 ^ m :=
    card_quotient_pow_three B fun x => hAEB (show (x ^ 3).1 ∈ A by rw [Subgroup.coe_pow]; exact hE_pow3 x.1 x.2)
  have hAE_eq : Nat.card AE = Nat.card A := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAE).toEquiv
  have hB_eq_mul : Nat.card B = Nat.card (B ⧸ AE.subgroupOf B) * Nat.card A := by
    rw [card_mul_of_le AE B hAEB, hAE_eq]
  have hBA_le3 : Nat.card (B ⧸ AE.subgroupOf B) ≤ 3 :=
    r7_scalar_BA_le3 hdim H A hA_scalar E_grp hAE hE_pow3 hE_comm hE_nonab hE_center h3A
      B hAEB hBab hB_norm hCB hBA_pow3 hB_eq_mul
  have hB_lt : B ≠ ⊤ := by
    intro htop
    obtain ⟨x, hx, y, hy, hxy⟩ := hE_nonab
    have hc : x * y = y * x := congrArg Subtype.val (hBab ⟨x, hx⟩ (htop ▸ Subgroup.mem_top _) ⟨y, hy⟩ (htop ▸ Subgroup.mem_top _))
    exact hxy (by rw [hc]; group)
  have hEB_gt1 : 1 < Nat.card (E_grp ⧸ B) := by
    rw [← Subgroup.index_eq_card]
    by_contra hle
    have hpos : 0 < B.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    exact hB_lt (Subgroup.index_eq_one.mp (by omega))
  obtain ⟨k, hk⟩ := hBA_pow3
  obtain ⟨m, hm⟩ := hEB_pow3
  have hm1 : m = 1 := by
    have h1 : 1 < 3 ^ m := hm ▸ hEB_gt1
    have h2 : 3 ^ m ≤ 3 := hm ▸ hEB_le_BA.trans hBA_le3
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : m = 0 := by omega
      rw [this] at h1; omega
    · have h9 : 9 ≤ 3 ^ m := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hk1 : k = 1 := by
    have h1 : 3 ≤ 3 ^ k := by
      rw [← hk]
      have h3eq : Nat.card (E_grp ⧸ B) = 3 := by rw [hm, hm1, pow_one]
      omega
    have h2 : 3 ^ k ≤ 3 := hk ▸ hBA_le3
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : k = 0 := by omega
      rw [this] at h1; omega
    · have h9 : 9 ≤ 3 ^ k := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hmul1 : Nat.card (E_grp ⧸ AE) * Nat.card AE = Nat.card E_grp := by
    rw [← Subgroup.index_eq_card]; exact Subgroup.index_mul_card AE
  have hmul2 : Nat.card (E_grp ⧸ B) * Nat.card B = Nat.card E_grp := by
    rw [← Subgroup.index_eq_card]; exact Subgroup.index_mul_card B
  have hposA : 0 < Nat.card A := Nat.card_pos
  have hprod : Nat.card (E_grp ⧸ AE) * Nat.card A = 9 * Nat.card A := by
    rw [← hAE_eq, hmul1, ← hmul2, hm, hm1, pow_one, hB_eq_mul, hk, hk1, pow_one, hAE_eq]; ring
  exact Nat.eq_of_mul_eq_mul_right hposA hprod

/-- Helper for Case 3: `E` is `E_grp`-irreducible and `C_H(E_grp) = A`. -/
lemma r7_scalar_centralizer_eq_A (hdim : Module.finrank (ZMod 7) E = 3)
    (H : Subgroup (E ≃ₗ[ZMod 7] E))
    (A : Subgroup H) (hA_max : ∀ B : Subgroup H, B.Normal → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → A ≤ B → B = A)
    (hA_scalar : ∀ a ∈ A, ∃ c : ZMod 7, ∀ x : E, a.1 x = c • x)
    (E_grp : Subgroup H) (hE_norm : E_grp.Normal) (hAE : A ≤ E_grp)
    (hE_comm : ∀ x ∈ E_grp, ∀ y ∈ E_grp, x * y * x⁻¹ * y⁻¹ ∈ A ∧ (x * y * x⁻¹ * y⁻¹) ^ 3 = 1)
    (hE_nonab : ∃ x ∈ E_grp, ∃ y ∈ E_grp, x * y * x⁻¹ * y⁻¹ ≠ 1)
    (hE_card9 : Nat.card (E_grp ⧸ A.subgroupOf E_grp) = 9) :
    ∀ h : H, (∀ x ∈ E_grp, h * x = x * h) → h ∈ A := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod 7] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod 7] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype H := Fintype.ofFinite H
  have hE_nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ZMod 7) (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  -- Step 1: |E_grp| ∣ 54, so (Nat.card E_grp : ZMod 7) ≠ 0 (Maschke applies!)
  have hA_dvd6 : Nat.card A ∣ 6 := r7_scalar_A_dvd6 hdim H A hA_scalar
  let Esub : Subgroup (E ≃ₗ[ZMod 7] E) := E_grp.map H.subtype
  have hEsub_card : Nat.card Esub = Nat.card E_grp :=
    (Nat.card_congr (Subgroup.equivMapOfInjective E_grp H.subtype H.subtype_injective).toEquiv).symm
  have hE_dvd54 : Nat.card Esub ∣ 54 := by
    rw [hEsub_card]
    have hmul := Subgroup.index_mul_card (A.subgroupOf E_grp)
    rw [Subgroup.index_eq_card, hE_card9,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAE).toEquiv] at hmul
    rw [← hmul]
    exact mul_dvd_mul_left 9 hA_dvd6
  have hE_nz : (Nat.card Esub : ZMod 7) ≠ 0 := by
    intro h0
    have h7dvd : 7 ∣ Nat.card Esub := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have h754 : 7 ∣ 54 := h7dvd.trans hE_dvd54
    norm_num at h754
  -- Step 2: E is E_grp-irreducible (any 1D invariant subspace kills nontrivial scalar commutator [x₀, y₀]!)
  have hE_irred : ∀ M : Submodule (ZMod 7) E, (∀ x ∈ E_grp, ∀ v ∈ M, x.1 v ∈ M) → M = ⊥ ∨ M = ⊤ := by
    intro M hMinv
    by_contra hneither; push Not at hneither
    obtain ⟨hMne, hMtop⟩ := hneither
    have hMpos : 0 < Module.finrank (ZMod 7) M := by
      by_contra h0; exact hMne (Submodule.finrank_eq_zero.mp (by omega : Module.finrank (ZMod 7) M = 0))
    have hMlt : Module.finrank (ZMod 7) M < 3 := by
      have := hdim ▸ Submodule.finrank_le M
      by_contra hge; exact hMtop (Submodule.eq_top_of_finrank_eq (by omega))
    have hex1D : ∃ L : Submodule (ZMod 7) E, Module.finrank (ZMod 7) L = 1 ∧
        ∀ x ∈ E_grp, ∀ v ∈ L, x.1 v ∈ L := by
      by_cases h1 : Module.finrank (ZMod 7) M = 1
      · exact ⟨M, h1, hMinv⟩
      · let : Fintype Esub := Fintype.ofFinite Esub
        have hE_nz' : (Fintype.card Esub : ZMod 7) ≠ 0 := by rwa [← Nat.card_eq_fintype_card]
        obtain ⟨W, hMW, hWinv⟩ := exists_invariant_compl Esub hE_nz' M
          (by rintro _ ⟨x, hx, rfl⟩ v hv; exact hMinv x hx v hv)
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq M W
        rw [hMW.codisjoint.eq_top, hMW.disjoint.eq_bot, finrank_top, finrank_bot, hdim] at hsum
        exact ⟨W, by omega, fun x hx v hv => hWinv x.1 ⟨x, hx, rfl⟩ v hv⟩
    obtain ⟨L, hL1, hLinv⟩ := hex1D
    have hLnt : Nontrivial L := Module.nontrivial_of_finrank_pos (R := ZMod 7) (by omega)
    obtain ⟨⟨u, huL⟩, hu0'⟩ := exists_ne (0 : L)
    have hu0 : u ≠ 0 := fun h => hu0' (Subtype.ext h)
    have hLsp : Submodule.span (ZMod 7) ({(⟨u, huL⟩ : L)} : Set L) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hL1, finrank_span_singleton hu0'])
    have hactL : ∀ x ∈ E_grp, ∃ c : ZMod 7, x.1 u = c • u := fun x hx => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (show (⟨x.1 u, hLinv x hx u huL⟩ : L) ∈ _ by rw [hLsp]; trivial)
      exact ⟨c, (congrArg Subtype.val hc).symm⟩
    obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hE_nonab
    obtain ⟨cx, hcx⟩ := hactL x₀ hx₀
    obtain ⟨cy, hcy⟩ := hactL y₀ hy₀
    have hcomm_u : (x₀ * y₀).1 u = (y₀ * x₀).1 u := by
      change x₀.1 (y₀.1 u) = y₀.1 (x₀.1 u)
      rw [hcy, hcx, map_smul, map_smul, hcx, hcy, smul_smul, smul_smul, mul_comm]
    have hfix_u : (x₀ * y₀ * x₀⁻¹ * y₀⁻¹).1 u = u := by
      have h1 : (x₀ * y₀ * x₀⁻¹ * y₀⁻¹).1 ((y₀ * x₀).1 u) = (x₀ * y₀).1 u := by
        change x₀.1 (y₀.1 (x₀.1.symm (y₀.1.symm (y₀.1 (x₀.1 u))))) = x₀.1 (y₀.1 u)
        rw [y₀.1.symm_apply_apply, x₀.1.symm_apply_apply]
      rw [← hcomm_u] at h1
      -- Since [x₀, y₀] ∈ A is scalar c • id, c • ((x₀ * y₀) u) = (x₀ * y₀) u -> c = 1!
      obtain ⟨c, hc⟩ := hA_scalar _ (hE_comm x₀ hx₀ y₀ hy₀).1
      rw [hc ((x₀ * y₀).1 u)] at h1
      have hne0 : (x₀ * y₀).1 u ≠ 0 := fun h => hu0 ((x₀ * y₀).1.injective (h.trans (map_zero _).symm))
      have hc1 : c = 1 := sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, h1, sub_self])).resolve_right hne0)
      rw [hc u, hc1, one_smul]
    obtain ⟨c, hc⟩ := hA_scalar _ (hE_comm x₀ hx₀ y₀ hy₀).1
    have hc1 : c = 1 := sub_eq_zero.mp ((smul_eq_zero.mp (by
      rw [sub_smul, one_smul, ← hc u, hfix_u, sub_self])).resolve_right hu0)
    exact hxy₀ (Subtype.ext (LinearEquiv.ext fun v => by rw [hc v, hc1, one_smul]; rfl))
  -- Step 3: Every h ∈ C_H(E_grp) is scalar (since F = (ZMod 7)[h] is a field of dim 1)!
  have hcent_scalar : ∀ h : H, (∀ x ∈ E_grp, h * x = x * h) → ∃ c : ZMod 7, ∀ v : E, h.1 v = c • v := by
    intro h hcomm
    let F := Algebra.adjoin (ZMod 7) ({h.1.toLinearMap} : Set (Module.End (ZMod 7) E))
    have hF_commE : ∀ f ∈ F, ∀ x ∈ E_grp, f * x.1.toLinearMap = x.1.toLinearMap * f := by
      intro f hf x hx
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hf
      · rintro _ rfl; ext v; exact congrArg (fun g : H => g.1 v) (hcomm x hx)
      · intro c; ext v; simp [Algebra.algebraMap_eq_smul_one]
      · intro a b _ _ ha hb; rw [add_mul, mul_add, ha, hb]
      · intro a b _ _ ha hb; rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
    have hF_comm : ∀ f ∈ F, ∀ g ∈ F, f * g = g * f := by
      intro f hf g hg
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hg
      · rintro _ rfl
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hf
        · rintro _ rfl; rfl
        · intro c; ext v; simp [Algebra.algebraMap_eq_smul_one]
        · intro a b _ _ ha hb; rw [add_mul, mul_add, ha, hb]
        · intro a b _ _ ha hb; rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
      · intro c; ext v; simp [Algebra.algebraMap_eq_smul_one]
      · intro a b _ _ ha hb; rw [mul_add, add_mul, ha, hb]
      · intro a b _ _ ha hb; rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
    have hF_inj : ∀ f : F, f ≠ 0 → Function.Injective f.1 := by
      intro f hf
      have hker_inv : ∀ x ∈ E_grp, ∀ v ∈ LinearMap.ker f.1, x.1 v ∈ LinearMap.ker f.1 := by
        intro x hx v hv; rw [LinearMap.mem_ker] at hv ⊢
        have h1 := congrArg (fun ψ : Module.End (ZMod 7) E => ψ v) (hF_commE f.1 f.2 x hx)
        change f.1 (x.1 v) = x.1 (f.1 v) at h1; rw [h1, hv, map_zero]
      rcases hE_irred (LinearMap.ker f.1) hker_inv with hbot | htop
      · exact LinearMap.ker_eq_bot.mp hbot
      · exfalso; apply hf; apply Subtype.ext; ext v
        exact LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : v ∈ LinearMap.ker f.1)
    have : Finite F := Finite.of_injective (fun f : F => (f.1 : E → E))
      (fun a b heq => Subtype.ext (LinearMap.ext (congrFun heq)))
    have hF_inv : ∀ f : F, f ≠ 0 → ∃ g : F, f * g = 1 := fun f hf => by
      have hbij : Function.Bijective (fun g : F => f * g) :=
        Finite.injective_iff_bijective.mp fun g₁ g₂ heq => by
          have h1 : f * (g₁ - g₂) = 0 := by rw [mul_sub, heq, sub_self]
          by_contra hne
          have h0 : (g₁ - g₂).1 v₀ = 0 := hF_inj f hf (by
            change (f * (g₁ - g₂)).1 v₀ = f.1 0; rw [h1, map_zero]; rfl)
          exact hv₀ (hF_inj (g₁ - g₂) (sub_ne_zero.mpr hne) (h0.trans (map_zero _).symm))
      exact hbij.2 1
    let ev : E → (F →ₗ[ZMod 7] E) := fun u =>
      { toFun := fun f => f.1 u, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hev_inj : ∀ u : E, u ≠ 0 → Function.Injective (ev u) := fun u hu0 => by
      rw [injective_iff_map_eq_zero]; intro f hf; by_contra hf0
      exact hu0 (hF_inj f hf0 (hf.trans (map_zero f.1).symm))
    have hdim_F_le3 : Module.finrank (ZMod 7) F ≤ 3 :=
      hdim ▸ LinearMap.finrank_le_finrank_of_injective (hev_inj v₀ hv₀)
    have hdim_F_pos : 0 < Module.finrank (ZMod 7) F := by
      have hnt : Nontrivial F := ⟨⟨0, 1, fun heq => hv₀ (by
        have := congrArg (fun f : F => f.1 v₀) heq; simpa using this.symm)⟩⟩
      exact Module.finrank_pos
    have hdim_F_ne3 : Module.finrank (ZMod 7) F ≠ 3 := by
      intro hF3
      have hbij : Function.Bijective (ev v₀) := by
        refine ⟨hev_inj v₀ hv₀, ?_⟩
        have htop : LinearMap.range (ev v₀) = ⊤ := Submodule.eq_top_of_finrank_eq (by
          rw [LinearMap.finrank_range_of_inj (hev_inj v₀ hv₀), hF3, hdim])
        intro u; exact LinearMap.mem_range.mp (htop ▸ Submodule.mem_top)
      -- Every x ∈ E_grp lies in F (which is commutative!), contradicting hE_nonab!
      have hE_in_F : ∀ x ∈ E_grp, x.1.toLinearMap ∈ F := fun x hx => by
        obtain ⟨g, hg⟩ := hbij.2 (x.1 v₀)
        have heq : x.1.toLinearMap = g.1 := by
          ext u; obtain ⟨f, rfl⟩ := hbij.2 u
          have h1 := congrArg (fun ψ : Module.End (ZMod 7) E => ψ v₀) (hF_commE f.1 f.2 x hx)
          change f.1 (x.1 v₀) = x.1 (f.1 v₀) at h1
          change x.1 (f.1 v₀) = g.1 (f.1 v₀)
          rw [← h1, ← hg]
          change (f * g).1 v₀ = (g * f).1 v₀
          rw [show f * g = g * f from Subtype.ext (hF_comm f.1 f.2 g.1 g.2)]
        rw [heq]; exact g.2
      obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hE_nonab
      have hc : x₀ * y₀ = y₀ * x₀ := Subtype.ext (LinearEquiv.toLinearMap_injective
        (hF_comm _ (hE_in_F x₀ hx₀) _ (hE_in_F y₀ hy₀)))
      exact hxy₀ (by rw [hc]; group)
    have hdim_F_ne2 : Module.finrank (ZMod 7) F ≠ 2 := by
      intro hF2
      let W := LinearMap.range (ev v₀)
      have hW2 : Module.finrank (ZMod 7) W = 2 := by
        rw [LinearMap.finrank_range_of_inj (hev_inj v₀ hv₀), hF2]
      have hWne : W ≠ ⊤ := fun htop => by rw [htop, finrank_top, hdim] at hW2; omega
      obtain ⟨w, hwW⟩ : ∃ w : E, w ∉ W := by
        by_contra hall; push Not at hall; exact hWne (eq_top_iff.mpr fun u _ => hall u)
      have hw0 : w ≠ 0 := fun h0 => hwW (h0 ▸ W.zero_mem)
      let W' := LinearMap.range (ev w)
      have hW'2 : Module.finrank (ZMod 7) W' = 2 := by
        rw [LinearMap.finrank_range_of_inj (hev_inj w hw0), hF2]
      have hinf_pos : 0 < Module.finrank (ZMod 7) (W ⊓ W' : Submodule (ZMod 7) E) := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq W W'
        have hle3 : Module.finrank (ZMod 7) (W ⊔ W' : Submodule (ZMod 7) E) ≤ 3 := hdim ▸ Submodule.finrank_le _
        omega
      have hinf_nt : Nontrivial (W ⊓ W' : Submodule (ZMod 7) E) := Module.nontrivial_of_finrank_pos (R := ZMod 7) hinf_pos
      obtain ⟨⟨u, hu1, hu2⟩, hu0'⟩ := exists_ne (0 : (W ⊓ W' : Submodule (ZMod 7) E))
      have hu0 : u ≠ 0 := fun h0 => hu0' (Subtype.ext h0)
      obtain ⟨f₁, hf₁⟩ := hu1
      obtain ⟨f₂, hf₂⟩ := hu2
      have hf₂0 : f₂ ≠ 0 := fun h0 => hu0 (by rw [← hf₂, h0]; rfl)
      obtain ⟨g₂, hg₂⟩ := hF_inv f₂ hf₂0
      have hw_mem : w ∈ W := ⟨g₂ * f₁, by
        change g₂.1 (ev v₀ f₁) = w
        rw [hf₁, ← hf₂]
        change (g₂ * f₂).1 w = w
        rw [show g₂ * f₂ = f₂ * g₂ from Subtype.ext (hF_comm g₂.1 g₂.2 f₂.1 f₂.2), hg₂]; rfl⟩
      exact hwW hw_mem
    have hdim_F1 : Module.finrank (ZMod 7) F = 1 := by omega
    have h1ne : (1 : F) ≠ 0 := fun heq => hv₀ (by
      have := congrArg (fun f : F => f.1 v₀) heq; simpa using this)
    have hFsp : Submodule.span (ZMod 7) ({(1 : F)} : Set F) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hdim_F1, finrank_span_singleton h1ne])
    let hF : F := ⟨h.1.toLinearMap, Algebra.subset_adjoin rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show hF ∈ _ by rw [hFsp]; trivial)
    exact ⟨c, fun v => (congrArg (fun f : F => f.1 v) hc).symm⟩
  -- Step 4: C_H(E_grp) ⊴ H is scalar (abelian) and contains A, so C_H(E_grp) = A by hA_max!
  let C : Subgroup H :=
    { carrier := {h | ∀ x ∈ E_grp, h * x = x * h}
      one_mem' := fun x _ => by rw [one_mul, mul_one]
      mul_mem' := fun {a b} ha hb x hx => by rw [mul_assoc, hb x hx, ← mul_assoc, ha x hx, mul_assoc]
      inv_mem' := fun {a} ha x hx => by
        calc a⁻¹ * x = a⁻¹ * (x * a) * a⁻¹ := by group
          _ = a⁻¹ * (a * x) * a⁻¹ := by rw [← ha x hx]
          _ = x * a⁻¹ := by group }
  have hC_norm : C.Normal := ⟨fun h hh g x hx => by
    have hx' : g⁻¹ * x * g ∈ E_grp := by simpa using hE_norm.conj_mem x hx g⁻¹
    have h1 := hh _ hx'
    calc g * h * g⁻¹ * x = g * (h * (g⁻¹ * x * g)) * g⁻¹ := by group
      _ = g * ((g⁻¹ * x * g) * h) * g⁻¹ := by rw [h1]
      _ = x * (g * h * g⁻¹) := by group⟩
  have hC_ab : ∀ a ∈ C, ∀ b ∈ C, a * b = b * a := fun a ha b _ => by
    obtain ⟨c, hc⟩ := hcent_scalar a ha
    apply Subtype.ext; ext v; change a.1 (b.1 v) = b.1 (a.1 v); rw [hc (b.1 v), hc v, map_smul]
  have hAC : A ≤ C := fun a ha x _ => by
    obtain ⟨c, hc⟩ := hA_scalar a ha
    apply Subtype.ext; ext v; change a.1 (x.1 v) = x.1 (a.1 v); rw [hc (x.1 v), hc v, map_smul]
  have hCA : C = A := hA_max C hC_norm hC_ab hAC
  intro h hh; rw [← hCA]; exact hh

/-- Pure group-theoretic commutator bilinearity for a central extension `E_grp` with `[E_grp, E_grp] ≤ A ≤ Z(G)`. -/
lemma r7_scalar_comm_expand {G : Type*} [Group G]
    (A E_grp : Subgroup G) (hA_cent : ∀ a ∈ A, ∀ h : G, a * h = h * a)
    (hE_comm : ∀ x ∈ E_grp, ∀ y ∈ E_grp, x * y * x⁻¹ * y⁻¹ ∈ A)
    {x₀ y₀ : G} (hx₀ : x₀ ∈ E_grp) (hy₀ : y₀ ∈ E_grp)
    {u₁ u₂ : G} {a₁ b₁ a₂ b₂ : ℕ}
    (h1A : (x₀ ^ a₁ * y₀ ^ b₁)⁻¹ * u₁ ∈ A) (h2A : (x₀ ^ a₂ * y₀ ^ b₂)⁻¹ * u₂ ∈ A) :
    u₁ * u₂ * u₁⁻¹ * u₂⁻¹ =
      (x₀ * y₀ * x₀⁻¹ * y₀⁻¹) ^ (a₁ * b₂) * ((x₀ * y₀ * x₀⁻¹ * y₀⁻¹)⁻¹) ^ (b₁ * a₂) := by
  have hmul_l : ∀ x ∈ E_grp, ∀ y ∈ E_grp, ∀ z ∈ E_grp,
      (x * y) * z * (x * y)⁻¹ * z⁻¹ = (x * z * x⁻¹ * z⁻¹) * (y * z * y⁻¹ * z⁻¹) := fun x hx y hy z hz => by
    have hc := hA_cent _ (hE_comm y hy z hz) x
    calc (x * y) * z * (x * y)⁻¹ * z⁻¹
        = (x * (y * z * y⁻¹ * z⁻¹) * x⁻¹) * (x * z * x⁻¹ * z⁻¹) := by group
      _ = ((y * z * y⁻¹ * z⁻¹) * x * x⁻¹) * (x * z * x⁻¹ * z⁻¹) := by rw [← hc]
      _ = (y * z * y⁻¹ * z⁻¹) * (x * z * x⁻¹ * z⁻¹) := by group
      _ = (x * z * x⁻¹ * z⁻¹) * (y * z * y⁻¹ * z⁻¹) := (hA_cent _ (hE_comm x hx z hz) _).symm
  have hmul_r : ∀ x ∈ E_grp, ∀ y ∈ E_grp, ∀ z ∈ E_grp,
      x * (y * z) * x⁻¹ * (y * z)⁻¹ = (x * y * x⁻¹ * y⁻¹) * (x * z * x⁻¹ * z⁻¹) := fun x hx y hy z hz => by
    have hc := hA_cent _ (hE_comm x hx z hz) y
    calc x * (y * z) * x⁻¹ * (y * z)⁻¹
        = (x * y * x⁻¹ * y⁻¹) * (y * (x * z * x⁻¹ * z⁻¹) * y⁻¹) := by group
      _ = (x * y * x⁻¹ * y⁻¹) * ((x * z * x⁻¹ * z⁻¹) * y * y⁻¹) := by rw [← hc]
      _ = (x * y * x⁻¹ * y⁻¹) * (x * z * x⁻¹ * z⁻¹) := by group
  have hpow_l : ∀ x ∈ E_grp, ∀ y ∈ E_grp, ∀ k : ℕ,
      (x ^ k) * y * (x ^ k)⁻¹ * y⁻¹ = (x * y * x⁻¹ * y⁻¹) ^ k := fun x hx y hy k => by
    induction k with
    | zero => group
    | succ k ih => rw [pow_succ, pow_succ, hmul_l _ (E_grp.pow_mem hx k) x hx y hy, ih]
  have hpow_r : ∀ x ∈ E_grp, ∀ y ∈ E_grp, ∀ k : ℕ,
      x * (y ^ k) * x⁻¹ * (y ^ k)⁻¹ = (x * y * x⁻¹ * y⁻¹) ^ k := fun x hx y hy k => by
    induction k with
    | zero => group
    | succ k ih => rw [pow_succ, pow_succ, hmul_r x hx _ (E_grp.pow_mem hy k) y hy, ih]
  let p₁ : G := x₀ ^ a₁ * y₀ ^ b₁
  let p₂ : G := x₀ ^ a₂ * y₀ ^ b₂
  have hp₂E : p₂ ∈ E_grp := E_grp.mul_mem (E_grp.pow_mem hx₀ _) (E_grp.pow_mem hy₀ _)
  have hu1_eq : u₁ = p₁ * (p₁⁻¹ * u₁) := by group
  have hu2_eq : u₂ = p₂ * (p₂⁻¹ * u₂) := by group
  have hcomm_eq : u₁ * u₂ * u₁⁻¹ * u₂⁻¹ = p₁ * p₂ * p₁⁻¹ * p₂⁻¹ := by
    rw [hu1_eq, hu2_eq]
    have c1 := hA_cent _ h1A; have c2 := hA_cent _ h2A
    calc (p₁ * (p₁⁻¹ * u₁)) * (p₂ * (p₂⁻¹ * u₂)) * (p₁ * (p₁⁻¹ * u₁))⁻¹ * (p₂ * (p₂⁻¹ * u₂))⁻¹
        = p₁ * ((p₁⁻¹ * u₁) * p₂) * (p₂⁻¹ * u₂) * (p₁⁻¹ * u₁)⁻¹ * p₁⁻¹ * (p₂⁻¹ * u₂)⁻¹ * p₂⁻¹ := by group
      _ = p₁ * (p₂ * (p₁⁻¹ * u₁)) * (p₂⁻¹ * u₂) * (p₁⁻¹ * u₁)⁻¹ * p₁⁻¹ * (p₂⁻¹ * u₂)⁻¹ * p₂⁻¹ := by rw [c1 p₂]
      _ = p₁ * p₂ * ((p₁⁻¹ * u₁) * (p₂⁻¹ * u₂)) * (p₁⁻¹ * u₁)⁻¹ * p₁⁻¹ * (p₂⁻¹ * u₂)⁻¹ * p₂⁻¹ := by group
      _ = p₁ * p₂ * ((p₂⁻¹ * u₂) * (p₁⁻¹ * u₁)) * (p₁⁻¹ * u₁)⁻¹ * p₁⁻¹ * (p₂⁻¹ * u₂)⁻¹ * p₂⁻¹ := by rw [c1 _]
      _ = p₁ * p₂ * ((p₂⁻¹ * u₂) * p₁⁻¹) * (p₂⁻¹ * u₂)⁻¹ * p₂⁻¹ := by group
      _ = p₁ * p₂ * (p₁⁻¹ * (p₂⁻¹ * u₂)) * (p₂⁻¹ * u₂)⁻¹ * p₂⁻¹ := by rw [c2 p₁⁻¹]
      _ = p₁ * p₂ * p₁⁻¹ * p₂⁻¹ := by group
  rw [hcomm_eq]
  have hxy_inv : y₀ * x₀ * y₀⁻¹ * x₀⁻¹ = (x₀ * y₀ * x₀⁻¹ * y₀⁻¹)⁻¹ := by group
  dsimp only [p₁, p₂]
  rw [hmul_l _ (E_grp.pow_mem hx₀ _) _ (E_grp.pow_mem hy₀ _) _ hp₂E,
    hmul_r _ (E_grp.pow_mem hx₀ _) _ (E_grp.pow_mem hx₀ _) _ (E_grp.pow_mem hy₀ _),
    hmul_r _ (E_grp.pow_mem hy₀ _) _ (E_grp.pow_mem hx₀ _) _ (E_grp.pow_mem hy₀ _)]
  have hxx : x₀ ^ a₁ * x₀ ^ a₂ * (x₀ ^ a₁)⁻¹ * (x₀ ^ a₂)⁻¹ = 1 := by
    rw [← pow_add, add_comm a₁ a₂, pow_add]; group
  have hyy : y₀ ^ b₁ * y₀ ^ b₂ * (y₀ ^ b₁)⁻¹ * (y₀ ^ b₂)⁻¹ = 1 := by
    rw [← pow_add, add_comm b₁ b₂, pow_add]; group
  rw [hxx, hyy, one_mul, mul_one, hpow_l x₀ hx₀ _ (E_grp.pow_mem hy₀ _), hpow_r x₀ hx₀ y₀ hy₀, ← pow_mul,
    hpow_l y₀ hy₀ _ (E_grp.pow_mem hx₀ _), hpow_r y₀ hy₀ x₀ hx₀, ← pow_mul, hxy_inv, mul_comm b₂ a₁, mul_comm a₂ b₁]

/-- Helper for Case 3: conjugation by `H` on `E_grp ⧸ A` yields a homomorphism
`ψM : H →* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)` with `ψM.ker = E_grp`. -/
lemma r7_scalar_sl2_rep (hdim : Module.finrank (ZMod 7) E = 3)
    (H : Subgroup (E ≃ₗ[ZMod 7] E))
    (A : Subgroup H) (hA_scalar : ∀ a ∈ A, ∃ c : ZMod 7, ∀ x : E, a.1 x = c • x)
    (E_grp : Subgroup H) (hE_norm : E_grp.Normal) (hAE : A ≤ E_grp)
    (hE_pow3 : ∀ x ∈ E_grp, x ^ 3 ∈ A)
    (hE_comm : ∀ x ∈ E_grp, ∀ y ∈ E_grp, x * y * x⁻¹ * y⁻¹ ∈ A ∧ (x * y * x⁻¹ * y⁻¹) ^ 3 = 1)
    (hE_nonab : ∃ x ∈ E_grp, ∃ y ∈ E_grp, x * y * x⁻¹ * y⁻¹ ≠ 1)
    (hE_center : ∀ x ∈ E_grp, (∀ y ∈ E_grp, x * y = y * x) → x ∈ A)
    (hE_card9 : Nat.card (E_grp ⧸ A.subgroupOf E_grp) = 9)
    (hC_eq_A : ∀ h : H, (∀ x ∈ E_grp, h * x = x * h) → h ∈ A) :
    ∃ ψM : H →* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3), ψM.ker = E_grp := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod 7] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod 7] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype H := Fintype.ofFinite H
  have hE_nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ZMod 7) (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hA_cent : ∀ a ∈ A, ∀ h : H, a * h = h * a := by
    intro a ha h; obtain ⟨c, hc⟩ := hA_scalar a ha
    apply Subtype.ext; ext x; change a.1 (h.1 x) = h.1 (a.1 x); rw [hc (h.1 x), hc x, map_smul]
  let AE : Subgroup E_grp := A.subgroupOf E_grp
  have hAE_norm : AE.Normal := ⟨fun a ha x => by
    change x.1 * a.1 * x.1⁻¹ ∈ A
    rw [← hA_cent a.1 ha x.1]; simpa only [mul_inv_cancel_right] using (show a.1 ∈ A from ha)⟩
  let Q_grp := E_grp ⧸ AE
  let : CommGroup Q_grp :=
    { (inferInstance : Group Q_grp) with
      mul_comm := fun u v => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective v
        have hc : x * y * x⁻¹ * y⁻¹ ∈ AE := (hE_comm x.1 x.2 y.1 y.2).1
        have h1 : (x : Q_grp) * (y : Q_grp) * (x : Q_grp)⁻¹ * (y : Q_grp)⁻¹ = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hc
        calc (x : Q_grp) * (y : Q_grp)
            = ((x : Q_grp) * (y : Q_grp) * (x : Q_grp)⁻¹ * (y : Q_grp)⁻¹) * ((y : Q_grp) * (x : Q_grp)) := by group
          _ = 1 * ((y : Q_grp) * (x : Q_grp)) := by rw [h1]
          _ = (y : Q_grp) * (x : Q_grp) := one_mul _ }
  have hQ3 : ∀ q : Q_grp, q ^ 3 = 1 := fun q => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact (QuotientGroup.eq_one_iff (x ^ 3)).mpr (hE_pow3 x.1 x.2)
  let M := Additive Q_grp
  have h3M : ∀ y : M, 3 • y = 0 := fun y => hQ3 (Additive.toMul y)
  have hmodM : ∀ (n : ℕ) (x : M), (n % 3) • x = n • x := fun n x => by
    have h1 : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
    conv_rhs => rw [h1, add_nsmul, mul_comm 3, mul_nsmul, h3M, zero_add]
  let : Module (ZMod 3) M :=
    { smul := fun c x => c.val • x
      one_smul := fun x => one_smul ℕ x
      mul_smul := fun c d x => by
        change (c * d).val • x = c.val • (d.val • x)
        rw [← mul_smul, ZMod.val_mul]; exact hmodM (c.val * d.val) x
      smul_zero := fun c => nsmul_zero c.val
      smul_add := fun c x y => nsmul_add x y c.val
      add_smul := fun c d x => by
        change (c + d).val • x = c.val • x + d.val • x
        rw [← add_nsmul, ZMod.val_add]; exact hmodM (c.val + d.val) x
      zero_smul := fun x => zero_nsmul x }
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hM_dim : Module.finrank (ZMod 3) M = 2 := by
    have h1 : Nat.card M = 3 ^ Module.finrank (ZMod 3) M := natCard_eq_pow_finrank_top (r := 3) (E := M)
    have h2 : Nat.card M = 9 := hE_card9
    rw [h2] at h1
    have h3 : 3 ^ 2 = 3 ^ Module.finrank (ZMod 3) M := by norm_num; exact h1
    exact (Nat.pow_right_injective (by norm_num) h3).symm
  let conjE : H → E_grp →* E_grp := fun h =>
    { toFun := fun x => ⟨h * x.1 * h⁻¹, hE_norm.conj_mem x.1 x.2 h⟩
      map_one' := Subtype.ext (by change h * 1 * h⁻¹ = 1; group)
      map_mul' := fun x y => Subtype.ext (by change h * (x.1 * y.1) * h⁻¹ = (h * x.1 * h⁻¹) * (h * y.1 * h⁻¹); group) }
  let conjQ : H → Q_grp →* Q_grp := fun h =>
    QuotientGroup.lift AE ((QuotientGroup.mk' AE).comp (conjE h)) (fun a ha => by
      apply (QuotientGroup.eq_one_iff _).mpr
      change h * a.1 * h⁻¹ ∈ A
      rw [← hA_cent a.1 ha h]; simpa only [mul_inv_cancel_right] using (show a.1 ∈ A from ha))
  have hconjQ_mul : ∀ h₁ h₂ q, conjQ (h₁ * h₂) q = conjQ h₁ (conjQ h₂ q) := by
    intro h₁ h₂ q; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    change ((conjE (h₁ * h₂) x : E_grp) : Q_grp) = ((conjE h₁ (conjE h₂ x) : E_grp) : Q_grp)
    exact congrArg (QuotientGroup.mk : E_grp → Q_grp) (Subtype.ext (by change (h₁ * h₂) * x.1 * (h₁ * h₂)⁻¹ = h₁ * (h₂ * x.1 * h₂⁻¹) * h₁⁻¹; group))
  have hconjQ_one : ∀ q, conjQ 1 q = q := by
    intro q; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    change ((conjE 1 x : E_grp) : Q_grp) = (x : Q_grp)
    exact congrArg (QuotientGroup.mk : E_grp → Q_grp) (Subtype.ext (by change 1 * x.1 * 1⁻¹ = x.1; group))
  let ψ : H →* (M ≃ₗ[ZMod 3] M) :=
    { toFun := fun h =>
        { toFun := fun m => Additive.ofMul (conjQ h (Additive.toMul m))
          invFun := fun m => Additive.ofMul (conjQ h⁻¹ (Additive.toMul m))
          left_inv := fun m => by change Additive.ofMul (conjQ h⁻¹ (conjQ h _)) = m; rw [← hconjQ_mul, inv_mul_cancel, hconjQ_one]; rfl
          right_inv := fun m => by change Additive.ofMul (conjQ h (conjQ h⁻¹ _)) = m; rw [← hconjQ_mul, mul_inv_cancel, hconjQ_one]; rfl
          map_add' := fun u v => by change Additive.ofMul (conjQ h (_ * _)) = _; rw [map_mul]; rfl
          map_smul' := fun c m => by
            change Additive.ofMul (conjQ h ((Additive.toMul m) ^ c.val)) = c.val • Additive.ofMul (conjQ h (Additive.toMul m))
            rw [map_pow]; rfl }
      map_one' := by ext m; exact congrArg Additive.ofMul (hconjQ_one (Additive.toMul m))
      map_mul' := fun h₁ h₂ => by ext m; exact congrArg Additive.ofMul (hconjQ_mul h₁ h₂ (Additive.toMul m)) }
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hE_nonab
  let A3 : Subgroup H :=
    { carrier := {a | a ∈ A ∧ a ^ 3 = 1}
      one_mem' := ⟨A.one_mem, one_pow 3⟩
      mul_mem' := fun {a b} ha hb => ⟨A.mul_mem ha.1 hb.1, by
        rw [Commute.mul_pow (hA_cent a ha.1 b) 3, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨A.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  let ω₀ : A3 := ⟨x₀ * y₀ * x₀⁻¹ * y₀⁻¹, (hE_comm x₀ hx₀ y₀ hy₀).1, (hE_comm x₀ hx₀ y₀ hy₀).2⟩
  have hω1 : ω₀ ≠ 1 := fun h => hxy₀ (congrArg Subtype.val h)
  have hω3 : ω₀ ^ 3 = 1 := Subtype.ext (hE_comm x₀ hx₀ y₀ hy₀).2
  have hordω : orderOf ω₀ = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_iff_pow_eq_one.mpr hω3) with h1 | h3
    · exfalso; exact hω1 (orderOf_eq_one_iff.mp h1)
    · exact h3
  have hA3_card : Nat.card A3 = 3 := by
    have h3dvd : 3 ∣ Nat.card A3 := by rw [← hordω, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
    let f : A3 → {c : ZMod 7 // c ^ 3 = 1} := fun a => ⟨Classical.choose (hA_scalar a.1 a.2.1), by
      let c := Classical.choose (hA_scalar a.1 a.2.1)
      have hc := Classical.choose_spec (hA_scalar a.1 a.2.1)
      have hpow : ∀ m : ℕ, (a.1 ^ m).1 v₀ = (c ^ m) • v₀ := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ', pow_succ']; change a.1.1 ((a.1 ^ m).1 v₀) = _; rw [ih, map_smul, hc v₀, smul_smul, mul_comm]
      have h1 := hpow 3; rw [a.2.2] at h1
      have h2 : (c ^ 3 - 1) • v₀ = 0 := by rw [sub_smul, one_smul, ← h1]; exact sub_self _
      exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv₀)⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hceq : Classical.choose (hA_scalar a.1 a.2.1) = Classical.choose (hA_scalar b.1 b.2.1) :=
        congrArg Subtype.val hab
      apply Subtype.ext; apply Subtype.ext; ext x
      rw [Classical.choose_spec (hA_scalar a.1 a.2.1) x, Classical.choose_spec (hA_scalar b.1 b.2.1) x, hceq]
    have hle3 : Nat.card A3 ≤ 3 := by
      have h1 := Nat.card_le_card_of_injective f hf_inj
      have h2 : Nat.card {c : ZMod 7 // c ^ 3 = 1} = 3 := by rw [Nat.card_eq_fintype_card]; decide
      omega
    have hge3 : 3 ≤ Nat.card A3 := Nat.le_of_dvd Nat.card_pos h3dvd
    omega
  let expω : ZMod 3 → A3 := fun c => ω₀ ^ c.val
  have hexpω_bij : Function.Bijective expω := by
    refine (Fintype.bijective_iff_injective_and_card expω).mpr ⟨?_, by rw [ZMod.card, ← Nat.card_eq_fintype_card, hA3_card]⟩
    intro c₁ c₂ heq
    have hmod : c₁.val ≡ c₂.val [MOD orderOf ω₀] := pow_eq_pow_iff_modEq.mp (show ω₀ ^ c₁.val = ω₀ ^ c₂.val from heq)
    rw [hordω] at hmod
    have hlt1 := c₁.val_lt; have hlt2 := c₂.val_lt
    exact ZMod.val_injective 3 (by change c₁.val % 3 = c₂.val % 3 at hmod; omega)
  let logω : A3 → ZMod 3 := (Equiv.ofBijective expω hexpω_bij).symm
  have hlog_mul : ∀ a b : A3, logω (a * b) = logω a + logω b := by
    intro a b; apply hexpω_bij.1
    have h1 : expω (logω (a * b)) = a * b := (Equiv.ofBijective expω hexpω_bij).apply_symm_apply _
    have ha : expω (logω a) = a := (Equiv.ofBijective expω hexpω_bij).apply_symm_apply _
    have hb : expω (logω b) = b := (Equiv.ofBijective expω hexpω_bij).apply_symm_apply _
    rw [h1]; change a * b = ω₀ ^ (logω a + logω b).val
    conv_lhs => rw [← ha, ← hb]
    change ω₀ ^ (logω a).val * ω₀ ^ (logω b).val = ω₀ ^ (logω a + logω b).val
    rw [← pow_add, ZMod.val_add]
    have hmod : ∀ n : ℕ, ω₀ ^ n = ω₀ ^ (n % 3) := fun n => by
      have h2 : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
      conv_lhs => rw [h2, pow_add, pow_mul, hω3, one_pow, one_mul]
    exact hmod _
  have hlog1 : logω 1 = 0 := hexpω_bij.1 (by
    have h1 : expω (logω 1) = 1 := (Equiv.ofBijective expω hexpω_bij).apply_symm_apply 1
    exact h1.trans (by simp [expω]))
  have hlog_ω : logω ω₀ = 1 := hexpω_bij.1 (by
    have h1 : expω (logω ω₀) = ω₀ := (Equiv.ofBijective expω hexpω_bij).apply_symm_apply ω₀
    exact h1.trans (show ω₀ = ω₀ ^ (1 : ZMod 3).val by rw [ZMod.val_one, pow_one]))
  -- Show ψ.ker = E_grp!
  have hker_eq : ψ.ker = E_grp := by
    apply le_antisymm
    · intro h hh
      have hcomm_inA : ∀ x ∈ E_grp, h * x * h⁻¹ * x⁻¹ ∈ A := fun x hx => by
        have h1 : conjQ h (⟨x, hx⟩ : E_grp) = (⟨x, hx⟩ : E_grp) :=
          congrArg (fun f : M ≃ₗ[ZMod 3] M => Additive.toMul (f (Additive.ofMul ((⟨x, hx⟩ : E_grp) : Q_grp)))) hh
        have h2 : (⟨x, hx⟩ : E_grp)⁻¹ * conjE h ⟨x, hx⟩ ∈ AE := QuotientGroup.eq.mp h1.symm
        have h3 : x⁻¹ * (h * x * h⁻¹) ∈ A := h2
        have h4 := hA_cent _ h3 x
        have h5 : h * x * h⁻¹ * x⁻¹ = x⁻¹ * (h * x * h⁻¹) := by
          calc h * x * h⁻¹ * x⁻¹ = x * (x⁻¹ * (h * x * h⁻¹)) * x⁻¹ := by group
            _ = (x⁻¹ * (h * x * h⁻¹)) * x * x⁻¹ := by rw [← h4]
            _ = x⁻¹ * (h * x * h⁻¹) := by group
        rw [h5]; exact h3
      have hcomm_mul_x : ∀ (g : H), (∀ x ∈ E_grp, g * x * g⁻¹ * x⁻¹ ∈ A) →
          ∀ x ∈ E_grp, ∀ y ∈ E_grp, g * (x * y) * g⁻¹ * (x * y)⁻¹ =
          (g * x * g⁻¹ * x⁻¹) * (g * y * g⁻¹ * y⁻¹) := fun g hg x hx y hy => by
        have hcent := hA_cent _ (hg y hy) x
        calc g * (x * y) * g⁻¹ * (x * y)⁻¹
            = (g * x * g⁻¹ * x⁻¹) * (x * (g * y * g⁻¹ * y⁻¹) * x⁻¹) := by group
          _ = (g * x * g⁻¹ * x⁻¹) * ((g * y * g⁻¹ * y⁻¹) * x * x⁻¹) := by rw [← hcent]
          _ = (g * x * g⁻¹ * x⁻¹) * (g * y * g⁻¹ * y⁻¹) := by group
      have hcomm_pow3 : ∀ (g : H), (∀ x ∈ E_grp, g * x * g⁻¹ * x⁻¹ ∈ A) →
          ∀ x ∈ E_grp, (g * x * g⁻¹ * x⁻¹) ^ 3 = 1 := fun g hg x hx => by
        have hpow : ∀ k : ℕ, g * (x ^ k) * g⁻¹ * (x ^ k)⁻¹ = (g * x * g⁻¹ * x⁻¹) ^ k := fun k => by
          induction k with
          | zero => group
          | succ k ih => rw [pow_succ, pow_succ, hcomm_mul_x g hg _ (E_grp.pow_mem hx k) x hx, ih]
        rw [← hpow 3]
        have hc := hA_cent _ (hE_pow3 x hx) g
        calc g * x ^ 3 * g⁻¹ * (x ^ 3)⁻¹ = x ^ 3 * g * g⁻¹ * (x ^ 3)⁻¹ := by rw [← hc]
          _ = 1 := by group
      let mkDual : ∀ g : H, (∀ x ∈ E_grp, g * x * g⁻¹ * x⁻¹ ∈ A) → (M →ₗ[ZMod 3] ZMod 3) := fun g hg =>
        let cA3 : E_grp → A3 := fun x => ⟨g * x.1 * g⁻¹ * x.1⁻¹, hg x.1 x.2, hcomm_pow3 g hg x.1 x.2⟩
        let fh : E_grp →* Multiplicative (ZMod 3) :=
          { toFun := fun x => Multiplicative.ofAdd (logω (cA3 x))
            map_one' := by
              have h1 : cA3 1 = 1 := Subtype.ext (by change g * 1 * g⁻¹ * 1⁻¹ = 1; group)
              change Multiplicative.ofAdd (logω (cA3 1)) = 1; rw [h1, hlog1]; rfl
            map_mul' := fun x y => by
              change Multiplicative.ofAdd (logω (cA3 (x * y))) =
                Multiplicative.ofAdd (logω (cA3 x)) * Multiplicative.ofAdd (logω (cA3 y))
              rw [← ofAdd_add, ← hlog_mul]
              exact congrArg (fun z : A3 => Multiplicative.ofAdd (logω z)) (Subtype.ext (hcomm_mul_x g hg x.1 x.2 y.1 y.2)) }
        let gh : Q_grp →* Multiplicative (ZMod 3) := QuotientGroup.lift AE fh (fun a ha => by
          have h1 : cA3 a = 1 := Subtype.ext (by
            change g * a.1 * g⁻¹ * a.1⁻¹ = 1; rw [← hA_cent a.1 ha g]; group)
          change Multiplicative.ofAdd (logω (cA3 a)) = 1; rw [h1, hlog1]; rfl)
        { toFun := fun m => Multiplicative.toAdd (gh (Additive.toMul m))
          map_add' := fun u v => by change Multiplicative.toAdd (gh (_ * _)) = _; rw [map_mul, toAdd_mul]
          map_smul' := fun c m => by
            change Multiplicative.toAdd (gh ((Additive.toMul m) ^ c.val)) = c * Multiplicative.toAdd (gh (Additive.toMul m))
            rw [map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val] }
      have hmkDual_eval : ∀ g hg (x : E_grp),
          mkDual g hg (Additive.ofMul (x : Q_grp)) = logω ⟨g * x.1 * g⁻¹ * x.1⁻¹, hg x.1 x.2, hcomm_pow3 g hg x.1 x.2⟩ :=
        fun _ _ _ => rfl
      let mapM : Q_grp → (M →ₗ[ZMod 3] ZMod 3) := Quotient.lift
        (fun y : E_grp => mkDual y.1 (fun x hx => (hE_comm y.1 y.2 x hx).1))
        (fun y₁ y₂ heq => by
          have ha : (y₁⁻¹ * y₂).1 ∈ A := (QuotientGroup.leftRel_apply (s := AE)).mp heq
          ext m; obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul m)
          have hm_eq : m = Additive.ofMul (x : Q_grp) := by rw [hx]; rfl
          rw [hm_eq, hmkDual_eval y₁.1 (fun x hx => (hE_comm y₁.1 y₁.2 x hx).1) x,
            hmkDual_eval y₂.1 (fun x hx => (hE_comm y₂.1 y₂.2 x hx).1) x]
          congr 1; apply Subtype.ext
          have hy2 : y₂.1 = y₁.1 * (y₁⁻¹ * y₂).1 := by change y₂.1 = y₁.1 * (y₁.1⁻¹ * y₂.1); group
          have hc := hA_cent _ ha x.1
          change y₁.1 * x.1 * y₁.1⁻¹ * x.1⁻¹ = y₂.1 * x.1 * y₂.1⁻¹ * x.1⁻¹
          rw [hy2]
          calc y₁.1 * x.1 * y₁.1⁻¹ * x.1⁻¹
              = y₁.1 * (x.1 * (y₁⁻¹ * y₂).1) * (y₁⁻¹ * y₂).1⁻¹ * y₁.1⁻¹ * x.1⁻¹ := by group
            _ = y₁.1 * ((y₁⁻¹ * y₂).1 * x.1) * (y₁⁻¹ * y₂).1⁻¹ * y₁.1⁻¹ * x.1⁻¹ := by rw [← hc]
            _ = y₁.1 * (y₁⁻¹ * y₂).1 * x.1 * (y₁.1 * (y₁⁻¹ * y₂).1)⁻¹ * x.1⁻¹ := by group)
      have hmapM_inj : Function.Injective mapM := by
        intro q₁ q₂ hEq
        obtain ⟨y₁, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨y₂, rfl⟩ := QuotientGroup.mk_surjective q₂
        apply QuotientGroup.eq.mpr
        change (y₁⁻¹ * y₂).1 ∈ A
        apply hE_center _ (E_grp.mul_mem (E_grp.inv_mem y₁.2) y₂.2)
        intro x hx
        have hval := congrArg (fun f : M →ₗ[ZMod 3] ZMod 3 => f (Additive.ofMul ((⟨x, hx⟩ : E_grp) : Q_grp))) hEq
        change logω ⟨y₁.1 * x * y₁.1⁻¹ * x⁻¹, (hE_comm y₁.1 y₁.2 x hx).1, (hE_comm y₁.1 y₁.2 x hx).2⟩ =
          logω ⟨y₂.1 * x * y₂.1⁻¹ * x⁻¹, (hE_comm y₂.1 y₂.2 x hx).1, (hE_comm y₂.1 y₂.2 x hx).2⟩ at hval
        have h1 : (⟨y₁.1 * x * y₁.1⁻¹ * x⁻¹, (hE_comm y₁.1 y₁.2 x hx).1, (hE_comm y₁.1 y₁.2 x hx).2⟩ : A3) =
            ⟨y₂.1 * x * y₂.1⁻¹ * x⁻¹, (hE_comm y₂.1 y₂.2 x hx).1, (hE_comm y₂.1 y₂.2 x hx).2⟩ :=
          (Equiv.ofBijective expω hexpω_bij).symm.injective hval
        have h2 : y₁.1 * x * y₁.1⁻¹ = y₂.1 * x * y₂.1⁻¹ := mul_right_cancel (congrArg Subtype.val h1)
        change y₁.1⁻¹ * y₂.1 * x = x * (y₁.1⁻¹ * y₂.1)
        calc y₁.1⁻¹ * y₂.1 * x = y₁.1⁻¹ * (y₂.1 * x * y₂.1⁻¹) * y₂.1 := by group
          _ = y₁.1⁻¹ * (y₁.1 * x * y₁.1⁻¹) * y₂.1 := by rw [← h2]
          _ = x * (y₁.1⁻¹ * y₂.1) := by group
      have : Finite (M →ₗ[ZMod 3] ZMod 3) :=
        Finite.of_injective (fun f : M →ₗ[ZMod 3] ZMod 3 => (f : M → ZMod 3))
          (fun a b heq => LinearMap.ext (congrFun heq))
      let : Fintype (M →ₗ[ZMod 3] ZMod 3) := Fintype.ofFinite _
      have hcard_eq : Fintype.card Q_grp = Fintype.card (M →ₗ[ZMod 3] ZMod 3) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hE_card9,
          natCard_eq_pow_finrank_top (r := 3) (E := M →ₗ[ZMod 3] ZMod 3),
          Module.finrank_linearMap (R := ZMod 3) (S := ZMod 3) (M := M) (N := ZMod 3),
          Module.finrank_self, mul_one, hM_dim]; norm_num
      have hmapM_surj := ((Fintype.bijective_iff_injective_and_card mapM).mpr ⟨hmapM_inj, hcard_eq⟩).2
      obtain ⟨qy, hqy⟩ := hmapM_surj (mkDual h hcomm_inA)
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective qy
      have hyh_cent : y.1⁻¹ * h ∈ A := by
        apply hC_eq_A (y.1⁻¹ * h); intro x hx
        have hval := congrArg (fun f : M →ₗ[ZMod 3] ZMod 3 => f (Additive.ofMul ((⟨x, hx⟩ : E_grp) : Q_grp))) hqy
        change logω ⟨y.1 * x * y.1⁻¹ * x⁻¹, (hE_comm y.1 y.2 x hx).1, (hE_comm y.1 y.2 x hx).2⟩ =
          logω ⟨h * x * h⁻¹ * x⁻¹, hcomm_inA x hx, hcomm_pow3 h hcomm_inA x hx⟩ at hval
        have h1 : (⟨y.1 * x * y.1⁻¹ * x⁻¹, (hE_comm y.1 y.2 x hx).1, (hE_comm y.1 y.2 x hx).2⟩ : A3) =
            ⟨h * x * h⁻¹ * x⁻¹, hcomm_inA x hx, hcomm_pow3 h hcomm_inA x hx⟩ :=
          (Equiv.ofBijective expω hexpω_bij).symm.injective hval
        have h2 : y.1 * x * y.1⁻¹ = h * x * h⁻¹ := mul_right_cancel (congrArg Subtype.val h1)
        calc y.1⁻¹ * h * x = y.1⁻¹ * (h * x * h⁻¹) * h := by group
          _ = y.1⁻¹ * (y.1 * x * y.1⁻¹) * h := by rw [← h2]
          _ = x * (y.1⁻¹ * h) := by group
      have hh_eq : h = y.1 * (y.1⁻¹ * h) := by group
      rw [hh_eq]; exact E_grp.mul_mem y.2 (hAE hyh_cent)
    · intro x hx
      apply LinearEquiv.ext; intro m
      obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul m)
      have hm_eq : m = Additive.ofMul (y : Q_grp) := by rw [hy]; rfl
      rw [hm_eq]
      change Additive.ofMul ((conjE x y : E_grp) : Q_grp) = Additive.ofMul (y : Q_grp)
      congr 1; apply QuotientGroup.eq.mpr
      have h1 : (x * y.1 * x⁻¹)⁻¹ * y.1 = (x * y.1 * x⁻¹ * y.1⁻¹)⁻¹ := by
        have hc := hA_cent _ (A.inv_mem (hE_comm x hx y.1 y.2).1) y.1
        calc (x * y.1 * x⁻¹)⁻¹ * y.1 = y.1⁻¹ * ((x * y.1 * x⁻¹ * y.1⁻¹)⁻¹ * y.1) := by group
          _ = y.1⁻¹ * (y.1 * (x * y.1 * x⁻¹ * y.1⁻¹)⁻¹) := by rw [hc]
          _ = (x * y.1 * x⁻¹ * y.1⁻¹)⁻¹ := by group
      change (x * y.1 * x⁻¹)⁻¹ * y.1 ∈ A; rw [h1]; exact A.inv_mem (hE_comm x hx y.1 y.2).1
  -- Build basis bM = ![m₀, m₁] of M from x₀, y₀ and prove det(toMatrix bM bM (ψ h)) = 1!
  let m₀ : M := Additive.ofMul ((⟨x₀, hx₀⟩ : E_grp) : Q_grp)
  let m₁ : M := Additive.ofMul ((⟨y₀, hy₀⟩ : E_grp) : Q_grp)
  have hcomm_bilin : ∀ (u₁ u₂ : E_grp) (a₁ b₁ a₂ b₂ : ZMod 3),
      (u₁ : Q_grp) = (⟨x₀, hx₀⟩ : E_grp) ^ a₁.val * (⟨y₀, hy₀⟩ : E_grp) ^ b₁.val →
      (u₂ : Q_grp) = (⟨x₀, hx₀⟩ : E_grp) ^ a₂.val * (⟨y₀, hy₀⟩ : E_grp) ^ b₂.val →
      logω ⟨u₁.1 * u₂.1 * u₁.1⁻¹ * u₂.1⁻¹, (hE_comm u₁.1 u₁.2 u₂.1 u₂.2).1, (hE_comm u₁.1 u₁.2 u₂.1 u₂.2).2⟩ =
        a₁ * b₂ - b₁ * a₂ := by
    intro u₁ u₂ a₁ b₁ a₂ b₂ hu₁ hu₂
    have hc₁ : ((⟨x₀, hx₀⟩ : E_grp) ^ a₁.val * (⟨y₀, hy₀⟩ : E_grp) ^ b₁.val)⁻¹ * u₁ ∈ AE :=
      QuotientGroup.eq.mp (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_pow, ← hu₁])
    have hc₂ : ((⟨x₀, hx₀⟩ : E_grp) ^ a₂.val * (⟨y₀, hy₀⟩ : E_grp) ^ b₂.val)⁻¹ * u₂ ∈ AE :=
      QuotientGroup.eq.mp (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_pow, ← hu₂])
    have h1A : (x₀ ^ a₁.val * y₀ ^ b₁.val)⁻¹ * u₁.1 ∈ A := by
      have h : (((⟨x₀, hx₀⟩ : E_grp) ^ a₁.val * (⟨y₀, hy₀⟩ : E_grp) ^ b₁.val)⁻¹ * u₁).1 ∈ A := hc₁
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow] using h
    have h2A : (x₀ ^ a₂.val * y₀ ^ b₂.val)⁻¹ * u₂.1 ∈ A := by
      have h : (((⟨x₀, hx₀⟩ : E_grp) ^ a₂.val * (⟨y₀, hy₀⟩ : E_grp) ^ b₂.val)⁻¹ * u₂).1 ∈ A := hc₂
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow] using h
    have hexpand : u₁.1 * u₂.1 * u₁.1⁻¹ * u₂.1⁻¹ =
        ω₀.1 ^ (a₁.val * b₂.val) * (ω₀.1⁻¹) ^ (b₁.val * a₂.val) :=
      r7_scalar_comm_expand A E_grp hA_cent (fun x hx y hy => (hE_comm x hx y hy).1) hx₀ hy₀ h1A h2A
    have hlog_pow : ∀ (z : A3) (n : ℕ), logω (z ^ n) = (n : ZMod 3) * logω z := fun z n => by
      induction n with
      | zero => simp [hlog1]
      | succ n ih => rw [pow_succ, hlog_mul, ih, Nat.cast_add, Nat.cast_one]; ring
    have hlog_ωi : logω ω₀⁻¹ = -1 := by
      have h1 : logω (ω₀ * ω₀⁻¹) = 0 := by rw [mul_inv_cancel, hlog1]
      rw [hlog_mul, hlog_ω] at h1; linear_combination h1
    have hA3eq : (⟨u₁.1 * u₂.1 * u₁.1⁻¹ * u₂.1⁻¹, (hE_comm u₁.1 u₁.2 u₂.1 u₂.2).1, (hE_comm u₁.1 u₁.2 u₂.1 u₂.2).2⟩ : A3) =
        ω₀ ^ (a₁.val * b₂.val) * (ω₀⁻¹) ^ (b₁.val * a₂.val) := by
      apply Subtype.ext
      change u₁.1 * u₂.1 * u₁.1⁻¹ * u₂.1⁻¹ = (ω₀ ^ (a₁.val * b₂.val) * ω₀⁻¹ ^ (b₁.val * a₂.val)).1
      rw [hexpand]; simp only [Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_inv]
    rw [hA3eq, hlog_mul, hlog_pow, hlog_pow, hlog_ω, hlog_ωi, Nat.cast_mul, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  have hm_lin : LinearIndependent (ZMod 3) ![m₀, m₁] := by
    rw [Fintype.linearIndependent_iff]; intro f hf
    rw [Fin.sum_univ_two] at hf
    have hmul : (⟨x₀, hx₀⟩ : E_grp) ^ (f 0).val * (⟨y₀, hy₀⟩ : E_grp) ^ (f 1).val = (1 : Q_grp) := hf
    have h1 := hcomm_bilin 1 ⟨y₀, hy₀⟩ (f 0) (f 1) 0 1 hmul.symm (by simp [ZMod.val_one])
    have h2 := hcomm_bilin ⟨x₀, hx₀⟩ 1 1 0 (f 0) (f 1) (by simp [ZMod.val_one]) hmul.symm
    have h0_1 : logω ⟨(1 : E_grp).1 * y₀ * (1 : E_grp).1⁻¹ * y₀⁻¹, (hE_comm _ E_grp.one_mem y₀ hy₀).1,
        (hE_comm _ E_grp.one_mem y₀ hy₀).2⟩ = 0 := by
      have : (⟨(1 : E_grp).1 * y₀ * (1 : E_grp).1⁻¹ * y₀⁻¹, (hE_comm _ E_grp.one_mem y₀ hy₀).1,
          (hE_comm _ E_grp.one_mem y₀ hy₀).2⟩ : A3) = 1 := Subtype.ext (by change 1 * y₀ * 1⁻¹ * y₀⁻¹ = 1; group)
      rw [this, hlog1]
    have h0_2 : logω ⟨x₀ * (1 : E_grp).1 * x₀⁻¹ * (1 : E_grp).1⁻¹, (hE_comm x₀ hx₀ _ E_grp.one_mem).1,
        (hE_comm x₀ hx₀ _ E_grp.one_mem).2⟩ = 0 := by
      have : (⟨x₀ * (1 : E_grp).1 * x₀⁻¹ * (1 : E_grp).1⁻¹, (hE_comm x₀ hx₀ _ E_grp.one_mem).1,
          (hE_comm x₀ hx₀ _ E_grp.one_mem).2⟩ : A3) = 1 := Subtype.ext (by change x₀ * 1 * x₀⁻¹ * 1⁻¹ = 1; group)
      rw [this, hlog1]
    rw [h0_1] at h1; rw [h0_2] at h2
    have hf0 : f 0 = 0 := by linear_combination -h1
    have hf1 : f 1 = 0 := by linear_combination -h2
    intro i; fin_cases i; exact hf0; exact hf1
  have hm_sp : Submodule.span (ZMod 3) (Set.range ![m₀, m₁]) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hm_lin, Fintype.card_fin, hM_dim])
  let bM : Module.Basis (Fin 2) (ZMod 3) M := Module.Basis.mk hm_lin (le_of_eq hm_sp.symm)
  have hdet1 : ∀ h : H, (LinearMap.toMatrix bM bM (ψ h).toLinearMap).det = 1 := by
    intro h
    let Mat := LinearMap.toMatrix bM bM (ψ h).toLinearMap
    have hcol0 : ψ h m₀ = Mat 0 0 • m₀ + Mat 1 0 • m₁ := by
      have h1 := (bM.sum_repr (ψ h (bM 0))).symm
      rw [Fin.sum_univ_two] at h1
      simpa only [bM, Module.Basis.mk_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Mat, LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap] using h1
    have hcol1 : ψ h m₁ = Mat 0 1 • m₀ + Mat 1 1 • m₁ := by
      have h1 := (bM.sum_repr (ψ h (bM 1))).symm
      rw [Fin.sum_univ_two] at h1
      simpa only [bM, Module.Basis.mk_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Mat, LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap] using h1
    let u₁ : E_grp := conjE h ⟨x₀, hx₀⟩
    let u₂ : E_grp := conjE h ⟨y₀, hy₀⟩
    have hbil := hcomm_bilin u₁ u₂ (Mat 0 0) (Mat 1 0) (Mat 0 1) (Mat 1 1) hcol0 hcol1
    have hconj_comm : u₁.1 * u₂.1 * u₁.1⁻¹ * u₂.1⁻¹ = x₀ * y₀ * x₀⁻¹ * y₀⁻¹ := by
      have hc := hA_cent _ (hE_comm x₀ hx₀ y₀ hy₀).1 h
      change (h * x₀ * h⁻¹) * (h * y₀ * h⁻¹) * (h * x₀ * h⁻¹)⁻¹ * (h * y₀ * h⁻¹)⁻¹ = _
      calc (h * x₀ * h⁻¹) * (h * y₀ * h⁻¹) * (h * x₀ * h⁻¹)⁻¹ * (h * y₀ * h⁻¹)⁻¹
          = h * (x₀ * y₀ * x₀⁻¹ * y₀⁻¹) * h⁻¹ := by group
        _ = (x₀ * y₀ * x₀⁻¹ * y₀⁻¹) * h * h⁻¹ := by rw [← hc]
        _ = x₀ * y₀ * x₀⁻¹ * y₀⁻¹ := by group
    have h1 : logω ⟨u₁.1 * u₂.1 * u₁.1⁻¹ * u₂.1⁻¹, (hE_comm u₁.1 u₁.2 u₂.1 u₂.2).1, (hE_comm u₁.1 u₁.2 u₂.1 u₂.2).2⟩ = 1 := by
      rw [← hlog_ω]; exact congrArg logω (Subtype.ext hconj_comm)
    rw [h1] at hbil
    rw [Matrix.det_fin_two]; linear_combination -hbil
  let ψM : H →* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
    { toFun := fun h => ⟨LinearMap.toMatrix bM bM (ψ h).toLinearMap, hdet1 h⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun h₁ h₂ => by
        apply Subtype.ext
        change LinearMap.toMatrix bM bM (ψ (h₁ * h₂)).toLinearMap =
          LinearMap.toMatrix bM bM (ψ h₁).toLinearMap * LinearMap.toMatrix bM bM (ψ h₂).toLinearMap
        rw [map_mul]; exact LinearMap.toMatrix_comp bM bM bM (ψ h₁).toLinearMap (ψ h₂).toLinearMap }
  refine ⟨ψM, ?_⟩
  rw [← hker_eq]; ext h; simp only [MonoidHom.mem_ker]
  constructor
  · intro h1
    have h2 : LinearMap.toMatrix bM bM (ψ h).toLinearMap = 1 := congrArg Subtype.val h1
    apply LinearEquiv.toLinearMap_injective
    exact (LinearMap.toMatrix bM bM).injective (h2.trans (LinearMap.toMatrix_one (v₁ := bM)).symm)
  · intro h1
    apply Subtype.ext
    change LinearMap.toMatrix bM bM (ψ h).toLinearMap = 1
    rw [h1]; simp

/-- Case 3 for `(dim E = 3, r = 7)`: a maximal abelian normal subgroup `A ⊴ H` acts by scalars.
Then `|H| ∣ 1296` (zero primes `p ≥ 5` divide `|H|`), and for any `2`-subgroup `Q ≤ H`,
`Nat.card (Bad Q w) ≤ 97` (since `ψM(Q) ≤ SL_2(𝔽_3)` has unique involution `-I` and `ker ψM ∩ Q ≤ {±1}`). -/
lemma r7_case_scalar (hdim : Module.finrank (ZMod 7) E = 3)
    (H : Subgroup (E ≃ₗ[ZMod 7] E)) [Group.IsSolvable H]
    (A : Subgroup H) (hA_norm : A.Normal)
    (hA_max : ∀ B : Subgroup H, B.Normal → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → A ≤ B → B = A)
    (hA_scalar : ∀ a ∈ A, ∃ c : ZMod 7, ∀ x : E, a.1 x = c • x) :
    Nat.card H ∣ 1296 ∧
    ∀ Q : Subgroup (E ≃ₗ[ZMod 7] E), Q ≤ H → IsPGroup 2 Q → ∀ w : E, Nat.card (Bad Q w) ≤ 97 := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod 7] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod 7] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype H := Fintype.ofFinite H
  have hE_nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ZMod 7) (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hA_dvd6 : Nat.card A ∣ 6 := r7_scalar_A_dvd6 hdim H A hA_scalar
  by_cases hAtop : A = ⊤
  · have hH_dvd6 : Nat.card H ∣ 6 := by
      have h1 : Nat.card A = Nat.card H := by rw [hAtop]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
      rwa [← h1]
    refine ⟨hH_dvd6.trans (by norm_num), fun Q hQH _ w => ?_⟩
    have hBad_sub : Bad Q w ⊆ {(0 : E)} := by
      intro x hx; by_contra hx0; apply hx; apply reg_subset_good Q w
      intro u hu hfix
      obtain ⟨c, hc⟩ := hA_scalar ⟨u, hQH hu⟩ (hAtop ▸ Subgroup.mem_top _)
      have hc1 : c = 1 := sub_eq_zero.mp ((smul_eq_zero.mp (by
        rw [sub_smul, one_smul, ← hc x, hfix, sub_self])).resolve_right hx0)
      ext v; rw [hc v, hc1, one_smul]; rfl
    have hle := Nat.card_le_card_of_injective (fun x : Bad Q w => (⟨x.1, hBad_sub x.2⟩ : ({(0 : E)} : Set E)))
      (fun a b h => Subtype.ext (congrArg (fun z : ({(0 : E)} : Set E) => z.1) h))
    have h1 : Nat.card (Bad Q w) ≤ 1 := by simpa using hle
    omega
  obtain ⟨E_grp, hE_norm, hAE, hE_neA, hE_pow3, hE_comm, hE_nonab, hE_center, h3A⟩ :=
    r7_scalar_minimal_normal hdim H A hA_norm hA_max hA_scalar hAtop
  have hE_card9 : Nat.card (E_grp ⧸ A.subgroupOf E_grp) = 9 :=
    r7_scalar_card_nine hdim H A hA_scalar E_grp hAE hE_neA hE_pow3 hE_comm hE_nonab hE_center h3A
  have hC_eq_A : ∀ h : H, (∀ x ∈ E_grp, h * x = x * h) → h ∈ A :=
    r7_scalar_centralizer_eq_A hdim H A hA_max hA_scalar E_grp hE_norm hAE hE_comm hE_nonab hE_card9
  obtain ⟨ψM, hkerM⟩ :=
    r7_scalar_sl2_rep hdim H A hA_scalar E_grp hE_norm hAE hE_pow3 hE_comm hE_nonab hE_center hE_card9 hC_eq_A
  have hSL_card : Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hrange_dvd : Nat.card ψM.range ∣ 24 := by
    rw [← hSL_card]; exact Subgroup.card_subgroup_dvd_card ψM.range
  have hE_dvd54 : Nat.card E_grp ∣ 54 := by
    have hmul := Subgroup.index_mul_card (A.subgroupOf E_grp)
    rw [Subgroup.index_eq_card, hE_card9,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAE).toEquiv] at hmul
    rw [← hmul]; exact mul_dvd_mul_left 9 hA_dvd6
  have hH_dvd1296 : Nat.card H ∣ 1296 := by
    have hH_eq : Nat.card H = Nat.card ψM.range * Nat.card E_grp := by
      have h1 := Subgroup.index_mul_card ψM.ker
      rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange ψM).toEquiv, hkerM] at h1
      exact h1.symm
    rw [hH_eq]
    have hmul := mul_dvd_mul hrange_dvd hE_dvd54
    simpa only [show 24 * 54 = 1296 by norm_num] using hmul
  refine ⟨hH_dvd1296, fun Q hQH hQp w => ?_⟩
  have hE_elem_in_A : ∀ (x : H), x ∈ E_grp → ∀ k : ℕ, x ^ (2 ^ k) = 1 → x ∈ A := by
    intro x hxE k hpow
    have hA_cent : ∀ a ∈ A, ∀ h : H, a * h = h * a := by
      intro a ha h; obtain ⟨c, hc⟩ := hA_scalar a ha
      apply Subtype.ext; ext v; change a.1 (h.1 v) = h.1 (a.1 v); rw [hc (h.1 v), hc v, map_smul]
    let AE : Subgroup E_grp := A.subgroupOf E_grp
    have : AE.Normal := ⟨fun a ha y => by
      change y.1 * a.1 * y.1⁻¹ ∈ A
      rw [← hA_cent a.1 ha y.1]; simpa only [mul_inv_cancel_right] using (show a.1 ∈ A from ha)⟩
    have hq1 : ((⟨x, hxE⟩ : E_grp) : E_grp ⧸ AE) ^ (2 ^ k) = 1 := by
      rw [← QuotientGroup.mk_pow]
      have : (⟨x, hxE⟩ : E_grp) ^ (2 ^ k) = 1 := Subtype.ext (by rw [Subgroup.coe_pow]; exact hpow)
      rw [this]; rfl
    have hq3 : ((⟨x, hxE⟩ : E_grp) : E_grp ⧸ AE) ^ 3 = 1 :=
      (QuotientGroup.eq_one_iff ((⟨x, hxE⟩ : E_grp) ^ 3)).mpr (by
        change ((⟨x, hxE⟩ : E_grp) ^ 3).1 ∈ A; rw [Subgroup.coe_pow]; exact hE_pow3 x hxE)
    have hcop : Nat.Coprime (2 ^ k) 3 := (by decide : Nat.Coprime 2 3).pow_left k
    have hq_eq1 : ((⟨x, hxE⟩ : E_grp) : E_grp ⧸ AE) = 1 := orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_iff_pow_eq_one.mpr hq1) (orderOf_dvd_iff_pow_eq_one.mpr hq3))
    exact (QuotientGroup.eq_one_iff (⟨x, hxE⟩ : E_grp)).mp hq_eq1
  have hQ_ker_le2 : Nat.card (Q ⊓ E_grp.map H.subtype : Subgroup (E ≃ₗ[ZMod 7] E)) ≤ 2 := by
    let QE := (Q ⊓ E_grp.map H.subtype : Subgroup (E ≃ₗ[ZMod 7] E))
    have hQE_p : IsPGroup 2 QE := hQp.to_le inf_le_left
    have hQE_in_A : ∀ g : QE, ⟨g.1, hQH g.2.1⟩ ∈ A := fun g => by
      obtain ⟨x, hxE, hgx⟩ := g.2.2
      have hxeq : (⟨g.1, hQH g.2.1⟩ : H) = x := Subtype.ext hgx.symm
      rw [hxeq]
      obtain ⟨k, hk⟩ := hQE_p g
      apply hE_elem_in_A x hxE k
      apply Subtype.ext
      have hx1 : x.1 = g.1 := hgx
      rw [Subgroup.coe_pow, hx1]
      have h1 := congrArg Subtype.val hk; rwa [Subgroup.coe_pow] at h1
    let f : QE → {c : ZMod 7 // c ^ 2 = 1} := fun g =>
      let c := Classical.choose (hA_scalar ⟨g.1, hQH g.2.1⟩ (hQE_in_A g))
      ⟨c, by
        have hc := Classical.choose_spec (hA_scalar ⟨g.1, hQH g.2.1⟩ (hQE_in_A g))
        obtain ⟨k, hk⟩ := hQE_p g
        have hpow : ∀ m : ℕ, (g ^ m).1 v₀ = (c ^ m) • v₀ := fun m => by
          induction m with
          | zero => simp
          | succ m ih => rw [pow_succ', pow_succ']; change g.1 ((g ^ m).1 v₀) = _; rw [ih, map_smul, hc v₀, smul_smul, mul_comm]
        have h1 := hpow (2 ^ k); rw [hk] at h1
        have hcpow : c ^ (2 ^ k) = 1 := sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, ← h1]; exact sub_self _)).resolve_right hv₀)
        have hc0 : c ≠ 0 := fun h0 => by have : (0 : ZMod 7) ^ (2 ^ k) = 1 := h0 ▸ hcpow; rw [zero_pow (by positivity)] at this; exact zero_ne_one this
        let u : (ZMod 7)ˣ := Units.mk0 c hc0
        have hord : orderOf u ∣ 2 ^ k := orderOf_dvd_iff_pow_eq_one.mpr (Units.ext hcpow)
        have hord6 : orderOf u ∣ 6 := by have := orderOf_dvd_card (x := u); rwa [Fintype.card_units, ZMod.card] at this
        obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord
        rw [hj] at hord6
        have hj1 : j ≤ 1 := by
          by_contra hge
          have h4 : 4 ∣ 6 := dvd_trans (by simpa using Nat.pow_dvd_pow 2 (by omega : 2 ≤ j)) hord6
          norm_num at h4
        have hdvd2 : orderOf u ∣ 2 := hj ▸ Nat.pow_dvd_pow 2 hj1
        exact congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp hdvd2)⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hceq : Classical.choose (hA_scalar ⟨a.1, hQH a.2.1⟩ (hQE_in_A a)) =
          Classical.choose (hA_scalar ⟨b.1, hQH b.2.1⟩ (hQE_in_A b)) := congrArg Subtype.val hab
      apply Subtype.ext; ext x
      rw [Classical.choose_spec (hA_scalar ⟨a.1, hQH a.2.1⟩ (hQE_in_A a)) x,
        Classical.choose_spec (hA_scalar ⟨b.1, hQH b.2.1⟩ (hQE_in_A b)) x, hceq]
    have h1 := Nat.card_le_card_of_injective f hf_inj
    have h2 : Nat.card {c : ZMod 7 // c ^ 2 = 1} = 2 := by rw [Nat.card_eq_fintype_card]; decide
    exact h1.trans (le_of_eq h2)
  let : Fintype Q := Fintype.ofFinite Q
  let neg1SL : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) := ⟨-1, by decide⟩
  let J : Finset Q := Finset.univ.filter (fun u : Q => ψM ⟨u.1, hQH u.2⟩ = neg1SL)
  have hJ_card : J.card ≤ 2 := by
    by_cases hne : J.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hne
      have hu₀M : ψM ⟨u₀.1, hQH u₀.2⟩ = neg1SL := (Finset.mem_filter.mp hu₀).2
      let mapJ : J → (Q ⊓ E_grp.map H.subtype : Subgroup (E ≃ₗ[ZMod 7] E)) := fun u =>
        ⟨(u.1 * u₀⁻¹).1, (u.1 * u₀⁻¹).2, by
          have hmem : (⟨(u.1 * u₀⁻¹).1, hQH (u.1 * u₀⁻¹).2⟩ : H) ∈ E_grp := by
            rw [← hkerM, MonoidHom.mem_ker]
            have huM : ψM ⟨u.1.1, hQH u.1.2⟩ = neg1SL := (Finset.mem_filter.mp u.2).2
            have heqH : (⟨(u.1 * u₀⁻¹).1, hQH (u.1 * u₀⁻¹).2⟩ : H) = ⟨u.1.1, hQH u.1.2⟩ * (⟨u₀.1, hQH u₀.2⟩)⁻¹ := rfl
            rw [heqH, map_mul, map_inv, huM, hu₀M, mul_inv_cancel]
          exact ⟨⟨(u.1 * u₀⁻¹).1, hQH (u.1 * u₀⁻¹).2⟩, hmem, rfl⟩⟩
      have hmapJ_inj : Function.Injective mapJ := fun a b h => by
        have h1 : a.1 * u₀⁻¹ = b.1 * u₀⁻¹ := Subtype.ext
          (congrArg (fun z : (Q ⊓ E_grp.map H.subtype : Subgroup (E ≃ₗ[ZMod 7] E)) => z.1) h)
        exact Subtype.ext (mul_right_cancel h1)
      have hle := Nat.card_le_card_of_injective mapJ hmapJ_inj
      rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
      exact hle.trans hQ_ker_le2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hBad_sub : Finset.univ.filter (fun x : E => x ∈ Bad Q w) ⊆
      ({(0 : E)} : Finset E) ∪ J.biUnion (fun u => Finset.univ.filter (fun x : E => x ≠ 0 ∧ u.1 x = x)) := by
    intro x hx
    have hxB : x ∈ Bad Q w := (Finset.mem_filter.mp hx).2
    by_cases hx0 : x = 0
    · exact Finset.mem_union_left _ (by simp [hx0])
    · refine Finset.mem_union_right _ ?_
      have hnot_reg : x ∉ Reg Q := fun hr => hxB (reg_subset_good Q w hr)
      simp only [Reg, Set.mem_ofPred_eq, not_forall] at hnot_reg
      obtain ⟨q, hqQ, hqfix, hqne1⟩ := hnot_reg
      let qQ : Q := ⟨q, hqQ⟩
      obtain ⟨m, hm⟩ := hQp qQ
      have hord_eq : ∃ t : ℕ, 1 ≤ t ∧ orderOf qQ = 2 ^ t := by
        obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_iff_pow_eq_one.mpr hm)
        refine ⟨t, ?_, ht⟩
        by_contra h0; have ht0 : t = 0 := by omega
        rw [ht0, pow_zero] at ht
        exact hqne1 (congrArg Subtype.val (orderOf_eq_one_iff.mp ht))
      obtain ⟨t, ht1, ht_ord⟩ := hord_eq
      let u : Q := qQ ^ (2 ^ (t - 1))
      have hu_ne1 : u ≠ 1 := by
        intro h1
        have hdvd : orderOf qQ ∣ 2 ^ (t - 1) := orderOf_dvd_iff_pow_eq_one.mpr h1
        have hle : 2 ^ t ≤ 2 ^ (t - 1) := ht_ord ▸ Nat.le_of_dvd (pow_pos (by norm_num) _) hdvd
        have hlt : 2 ^ (t - 1) < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      have hu_sq : u * u = 1 := by
        have h1 : u * u = qQ ^ (2 ^ t) := by
          dsimp only [u]; rw [← pow_add, ← two_mul, ← pow_succ', show t - 1 + 1 = t by omega]
        rw [h1, ← ht_ord]; exact pow_orderOf_eq_one qQ
      have hu_fix : u.1 x = x := by
        have hpow : ∀ n : ℕ, (qQ ^ n).1 x = x := fun n => by
          induction n with
          | zero => rfl
          | succ n ih => rw [pow_succ']; change q ((qQ ^ n).1 x) = x; rw [ih, hqfix]
        exact hpow (2 ^ (t - 1))
      have hu_not_ker : (⟨u.1, hQH u.2⟩ : H) ∉ ψM.ker := by
        intro hker
        rw [hkerM] at hker
        have hu_in_A : (⟨u.1, hQH u.2⟩ : H) ∈ A :=
          hE_elem_in_A ⟨u.1, hQH u.2⟩ hker 1 (by
            rw [pow_one, pow_two]; exact Subtype.ext (show u.1 * u.1 = 1 from congrArg Subtype.val hu_sq))
        obtain ⟨c, hc⟩ := hA_scalar ⟨u.1, hQH u.2⟩ hu_in_A
        have hc1 : c = 1 := sub_eq_zero.mp ((smul_eq_zero.mp (by
          rw [sub_smul, one_smul, ← hc x, hu_fix, sub_self])).resolve_right hx0)
        exact hu_ne1 (Subtype.ext (LinearEquiv.ext fun v => by rw [hc v, hc1, one_smul]; rfl))
      have hMat_sq : (ψM ⟨u.1, hQH u.2⟩).1 * (ψM ⟨u.1, hQH u.2⟩).1 = 1 := by
        have h2 : ψM ⟨u.1, hQH u.2⟩ * ψM ⟨u.1, hQH u.2⟩ = 1 := by
          rw [← map_mul]; have : (⟨u.1, hQH u.2⟩ : H) * ⟨u.1, hQH u.2⟩ = 1 :=
            Subtype.ext (show u.1 * u.1 = 1 from congrArg Subtype.val hu_sq)
          rw [this, map_one]
        exact congrArg Subtype.val h2
      have hMat_ne1 : (ψM ⟨u.1, hQH u.2⟩).1 ≠ 1 := fun h1 => hu_not_ker (Subtype.ext h1)
      have hSL2_inv : ∀ X : Matrix (Fin 2) (Fin 2) (ZMod 3), X.det = 1 → X * X = 1 → X = 1 ∨ X = -1 := by decide
      have hMat_neg1 : ψM ⟨u.1, hQH u.2⟩ = neg1SL :=
        Subtype.ext ((hSL2_inv _ (ψM ⟨u.1, hQH u.2⟩).2 hMat_sq).resolve_left hMat_ne1)
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMat_neg1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, hu_fix⟩⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc (Finset.univ.filter (fun x : E => x ∈ Bad Q w)).card
      ≤ (({(0 : E)} : Finset E) ∪ J.biUnion (fun u => Finset.univ.filter (fun x : E => x ≠ 0 ∧ u.1 x = x))).card :=
        Finset.card_le_card hBad_sub
    _ ≤ ({(0 : E)} : Finset E).card + (J.biUnion (fun u => Finset.univ.filter (fun x : E => x ≠ 0 ∧ u.1 x = x))).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + ∑ u ∈ J, (Finset.univ.filter (fun x : E => x ≠ 0 ∧ u.1 x = x)).card := by
        simp only [Finset.card_singleton]; gcongr; exact Finset.card_biUnion_le
    _ ≤ 1 + ∑ _u ∈ J, 48 := by
        gcongr with u hu
        have hu_ne1 : u.1 ≠ 1 := by
          intro h1
          have hM1 : ψM ⟨u.1, hQH u.2⟩ = 1 := by
            have : (⟨u.1, hQH u.2⟩ : H) = 1 := Subtype.ext h1; rw [this, map_one]
          have hMn1 : ψM ⟨u.1, hQH u.2⟩ = neg1SL := (Finset.mem_filter.mp hu).2
          have h1n1 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) = -1 :=
            congrArg Subtype.val (hM1.symm.trans hMn1)
          exact absurd h1n1 (by decide)
        let FixU : Submodule (ZMod 7) E :=
          { carrier := {x | u.1 x = x}
            add_mem' := fun {a b} ha hb => by change u.1 (a + b) = a + b; rw [map_add, ha, hb]
            zero_mem' := map_zero _
            smul_mem' := fun c a ha => by change u.1 (c • a) = c • a; rw [map_smul, ha] }
        have hFix_ne : FixU ≠ ⊤ := fun htop => hu_ne1 (LinearEquiv.ext fun x => (show x ∈ FixU from htop ▸ Submodule.mem_top))
        have hFix_le2 : Module.finrank (ZMod 7) FixU ≤ 2 := by
          have hle := hdim ▸ Submodule.finrank_le FixU
          by_contra hgt; exact hFix_ne (Submodule.eq_top_of_finrank_eq (by omega))
        have hcard_Fix : Nat.card FixU ≤ 49 := by
          rw [natCard_eq_pow_finrank_zmod (r := 7) FixU]
          exact (Nat.pow_le_pow_right (by norm_num) hFix_le2).trans (by norm_num)
        have hsub_fix : (Finset.univ.filter (fun x : E => x ≠ 0 ∧ u.1 x = x)).card ≤ Nat.card FixU - 1 := by
          have hsub1 : Finset.univ.filter (fun x : E => x ≠ 0 ∧ u.1 x = x) =
              (Finset.univ.filter (fun x : E => x ∈ FixU)).erase 0 := by
            ext x; simp [FixU]
          rw [hsub1, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, FixU.zero_mem⟩)]
          have hfc : (Finset.univ.filter (fun x : E => x ∈ FixU)).card = Nat.card FixU := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          rw [hfc]
        omega
    _ = 1 + J.card * 48 := by simp
    _ ≤ 1 + 2 * 48 := by gcongr
    _ = 97 := by norm_num

/-- Master theorem for the single exceptional case `(dim E = 3, r = 7)` with solvable `H` acting irreducibly. -/
lemma solvable_dim3_r7 (hdim : Module.finrank (ZMod 7) E = 3)
    (H : Subgroup (E ≃ₗ[ZMod 7] E)) [Group.IsSolvable H]
    (hH_irred : ∀ M : Submodule (ZMod 7) E, (∀ h ∈ H, ∀ x ∈ M, h x ∈ M) → M = ⊥ ∨ M = ⊤)
    (n : ℕ) (p : Fin n → ℕ) (hp_inj : Function.Injective p) (hp_prime : ∀ i, (p i).Prime)
    (Q : Fin n → Subgroup (E ≃ₗ[ZMod 7] E)) (hQH : ∀ i, Q i ≤ H) (hQp : ∀ i, IsPGroup (p i) (Q i))
    (t w : Fin n → E) :
    ∃ v : E, ∀ i, p i ≠ 7 → t i + v ∈ Good (Q i) (w i) := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : Finite (E ≃ₗ[ZMod 7] E) :=
    Finite.of_injective (fun f : E ≃ₗ[ZMod 7] E => (f : E → E))
      (fun f g h => LinearEquiv.ext (congrFun h))
  let : Fintype H := Fintype.ofFinite H
  have hE_card : Fintype.card E = 343 := by
    rw [← Nat.card_eq_fintype_card, natCard_eq_pow_finrank_top (r := 7) (E := E), hdim]; norm_num
  -- Helper: pigeonhole when ∑_{i, p i ≠ 7} |Bad (Q i) (w i)| < 343!
  have hpigeon : (∑ i ∈ Finset.univ.filter (fun i : Fin n => p i ≠ 7), Nat.card (Bad (Q i) (w i))) < 343 →
      ∃ v : E, ∀ i, p i ≠ 7 → t i + v ∈ Good (Q i) (w i) := by
    intro hsum_lt
    let S := Finset.univ.filter (fun i : Fin n => p i ≠ 7)
    let U : Finset E := S.biUnion (fun i => Finset.univ.filter (fun v : E => t i + v ∈ Bad (Q i) (w i)))
    have hU_lt : U.card < (Finset.univ : Finset E).card := by
      rw [Finset.card_univ, hE_card]
      calc U.card ≤ ∑ i ∈ S, (Finset.univ.filter (fun v : E => t i + v ∈ Bad (Q i) (w i))).card :=
            Finset.card_biUnion_le
        _ = ∑ i ∈ S, Nat.card (Bad (Q i) (w i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hbij : (Finset.univ.filter (fun v : E => t i + v ∈ Bad (Q i) (w i))).card =
                (Finset.univ.filter (fun x : E => x ∈ Bad (Q i) (w i))).card :=
              Finset.card_bij (fun v _ => t i + v)
                (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
                (fun v₁ _ v₂ _ heq => add_left_cancel heq)
                (fun x hx => ⟨x - t i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  rw [add_sub_cancel]; exact (Finset.mem_filter.mp hx).2⟩, add_sub_cancel _ _⟩)
            rw [hbij, Nat.card_eq_fintype_card, Fintype.card_subtype]
        _ < 343 := hsum_lt
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hU_lt
    refine ⟨v, fun i hi7 => ?_⟩
    by_contra hnot
    exact hv (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi7⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩)
  -- Pick a maximal abelian normal subgroup A ⊴ H
  let S_an : Set (Subgroup H) := {B | B.Normal ∧ ∀ a ∈ B, ∀ b ∈ B, a * b = b * a}
  obtain ⟨A, ⟨hA_norm, hA_ab⟩, hA_max_card⟩ :=
    Set.Finite.exists_maximalFor (fun B : Subgroup H => Nat.card B) S_an (Set.toFinite S_an)
      ⟨⊥, inferInstance, fun a ha _ _ => by rw [ha, one_mul, mul_one]⟩
  have hA_max : ∀ B : Subgroup H, B.Normal → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → A ≤ B → B = A := by
    intro B hBn hBab hAB
    have hcard_le : Nat.card A ≤ Nat.card B :=
      Nat.card_le_card_of_injective (fun a : A => (⟨a.1, hAB a.2⟩ : B))
        (fun x y h => Subtype.ext (congrArg (fun z : B => z.1) h))
    have hcard_ge : Nat.card B ≤ Nat.card A := hA_max_card ⟨hBn, hBab⟩ hcard_le
    have hcard_eq : Fintype.card A = Fintype.card B := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; omega
    have hbij := (Fintype.bijective_iff_injective_and_card (fun a : A => (⟨a.1, hAB a.2⟩ : B))).mpr
      ⟨fun x y h => Subtype.ext (congrArg (fun z : B => z.1) h), hcard_eq⟩
    exact le_antisymm (fun b hb => by
      obtain ⟨⟨a, ha⟩, hab⟩ := hbij.2 ⟨b, hb⟩
      have hab' : a = b := congrArg (fun z : B => z.1) hab; exact hab' ▸ ha) hAB
  -- Helper: if ¬ (p i ∣ m) and Nat.card H ∣ m, then Q i = ⊥ and Bad = ∅!
  have hBad_zero_of_not_dvd : ∀ (m : ℕ), Nat.card H ∣ m → ∀ i : Fin n, ¬ p i ∣ m → Nat.card (Bad (Q i) (w i)) = 0 := by
    intro m hm i hndvd
    have : Fact (p i).Prime := ⟨hp_prime i⟩
    obtain ⟨k, hk⟩ := (hQp i).exists_card_eq
    have hdvd : (p i) ^ k ∣ m := by
      rw [← hk]
      have h1 : Nat.card (Q i) ∣ Nat.card H :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hQH i)).symm.toEquiv ▸
          Subgroup.card_subgroup_dvd_card ((Q i).subgroupOf H)
      exact h1.trans hm
    have hk0 : k = 0 := by
      by_contra hne; exact hndvd (dvd_trans (dvd_pow_self (p i) hne) hdvd)
    rw [hk0, pow_zero] at hk
    have hbot : Q i = ⊥ := Subgroup.card_eq_one.mp hk
    rw [hbot, Bad, good_of_eq_bot, Set.compl_univ]; simp
  -- Dispatch into the 3 cases!
  by_cases hA_irred : ∀ M : Submodule (ZMod 7) E, (∀ a ∈ A, ∀ x ∈ M, a.1.1 x ∈ M) → M = ⊥ ∨ M = ⊤
  · -- Case 1: E is A-irreducible -> |H| ∣ 2 * 27 * 19, Bad(p=3) ≤ 181, Bad(p=2,19) ≤ 1 -> total ≤ 183 < 343!
    obtain ⟨hH_dvd, hfree_le1⟩ := r7_case_irred_abelian hdim H A hA_norm hA_ab hA_irred
    apply hpigeon
    let S := Finset.univ.filter (fun i : Fin n => p i ≠ 7)
    have hle_each : ∀ i ∈ S, Nat.card (Bad (Q i) (w i)) ≤
        (if p i = 3 then 181 else 0) + (if p i = 2 then 1 else 0) + (if p i = 19 then 1 else 0) := by
      intro i hi
      have hi7 : p i ≠ 7 := (Finset.mem_filter.mp hi).2
      have : Fact (p i).Prime := ⟨hp_prime i⟩
      by_cases h3 : p i = 3
      · simp only [h3, ↓reduceIte, show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 19 by decide, add_zero]
        have h1 := three_pgroup_mod_one_bound (r := 7) (by decide) (Q i) (h3 ▸ hQp i) hdim (w i)
        have hval : (3 * 7 ^ 2 - 3 * 7 + 1) + (7 - 1) * (3 ^ (7 - 1).factorization 3) ^ 2 = 181 := by
          have hf : (6 : ℕ).factorization 3 = 1 := by
            have : (6 : ℕ) = 2 * 3 := by norm_num
            rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
              Nat.Prime.factorization_self Nat.prime_three,
              Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
          simpa only [show 7 - 1 = 6 by norm_num, hf] using (by norm_num : (3 * 7 ^ 2 - 3 * 7 + 1) + 6 * (3 ^ 1) ^ 2 = 181)
        omega
      · by_cases h2 : p i = 2
        · simp only [h2, ↓reduceIte, show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 19 by decide, zero_add, add_zero]
          exact hfree_le1 hi7 h3 (Q i) (hQH i) (hQp i) (w i)
        · by_cases h19 : p i = 19
          · simp only [h19, ↓reduceIte, show (19 : ℕ) ≠ 3 by decide, show (19 : ℕ) ≠ 2 by decide, zero_add]
            exact hfree_le1 hi7 h3 (Q i) (hQH i) (hQp i) (w i)
          · have hndvd : ¬ p i ∣ 2 * 27 * 19 := by
              intro hdvd
              have hcop : Nat.Coprime (p i) (2 * 27 * 19) := by
                have h27 : (27 : ℕ) = 3 ^ 3 := by norm_num
                rw [h27]
                exact (((Nat.coprime_primes (hp_prime i) Nat.prime_two).mpr h2).mul_right
                  (((Nat.coprime_primes (hp_prime i) Nat.prime_three).mpr h3).pow_right 3)).mul_right
                  ((Nat.coprime_primes (hp_prime i) (by decide : Nat.Prime 19)).mpr h19)
              exact (hp_prime i).ne_one (Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd)
            rw [hBad_zero_of_not_dvd _ hH_dvd i hndvd]; omega
    have hsum_le : ∑ i ∈ S, Nat.card (Bad (Q i) (w i)) ≤
        (∑ i ∈ S, if p i = 3 then 181 else 0) + (∑ i ∈ S, if p i = 2 then 1 else 0) + (∑ i ∈ S, if p i = 19 then 1 else 0) := by
      calc ∑ i ∈ S, Nat.card (Bad (Q i) (w i))
          ≤ ∑ i ∈ S, ((if p i = 3 then 181 else 0) + (if p i = 2 then 1 else 0) + (if p i = 19 then 1 else 0)) :=
            Finset.sum_le_sum hle_each
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsum_one : ∀ (q c : ℕ), (∑ i ∈ S, if p i = q then c else 0) ≤ c := fun q c => by
      rw [← Finset.sum_filter]
      have hcard_le1 : (S.filter (fun i => p i = q)).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
        hp_inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      rw [Finset.sum_const, smul_eq_mul]; nlinarith
    have h1 := hsum_one 3 181; have h2 := hsum_one 2 1; have h3 := hsum_one 19 1
    change (∑ i ∈ S, Nat.card (Bad (Q i) (w i))) < 343; omega
  · by_cases hA_scalar : ∀ a ∈ A, ∃ c : ZMod 7, ∀ x : E, a.1.1 x = c • x
    · -- Case 3: A is scalar -> |H| ∣ 1296, Bad(p=2) ≤ 97, Bad(p=3) ≤ 181 -> total ≤ 278 < 343!
      obtain ⟨hH_dvd, h2_le97⟩ := r7_case_scalar hdim H A hA_norm hA_max hA_scalar
      apply hpigeon
      let S := Finset.univ.filter (fun i : Fin n => p i ≠ 7)
      have hle_each : ∀ i ∈ S, Nat.card (Bad (Q i) (w i)) ≤
          (if p i = 3 then 181 else 0) + (if p i = 2 then 97 else 0) := by
        intro i _
        by_cases h3 : p i = 3
        · simp only [h3, ↓reduceIte, show (3 : ℕ) ≠ 2 by decide, add_zero]
          have h1 := three_pgroup_mod_one_bound (r := 7) (by decide) (Q i) (h3 ▸ hQp i) hdim (w i)
          have hval : (3 * 7 ^ 2 - 3 * 7 + 1) + (7 - 1) * (3 ^ (7 - 1).factorization 3) ^ 2 = 181 := by
            have hf : (6 : ℕ).factorization 3 = 1 := by
              have : (6 : ℕ) = 2 * 3 := by norm_num
              rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
                Nat.Prime.factorization_self Nat.prime_three,
                Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
            simpa only [show 7 - 1 = 6 by norm_num, hf] using (by norm_num : (3 * 7 ^ 2 - 3 * 7 + 1) + 6 * (3 ^ 1) ^ 2 = 181)
          omega
        · by_cases h2 : p i = 2
          · simp only [h2, ↓reduceIte, show (2 : ℕ) ≠ 3 by decide, zero_add]
            exact h2_le97 (Q i) (hQH i) (h2 ▸ hQp i) (w i)
          · have hndvd : ¬ p i ∣ 1296 := by
              intro hdvd
              have hcop : Nat.Coprime (p i) 1296 := by
                have h1296 : (1296 : ℕ) = 2 ^ 4 * 3 ^ 4 := by norm_num
                rw [h1296]
                exact (((Nat.coprime_primes (hp_prime i) Nat.prime_two).mpr h2).pow_right 4).mul_right
                  (((Nat.coprime_primes (hp_prime i) Nat.prime_three).mpr h3).pow_right 4)
              exact (hp_prime i).ne_one (Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd)
            rw [hBad_zero_of_not_dvd _ hH_dvd i hndvd]; omega
      have hsum_le : ∑ i ∈ S, Nat.card (Bad (Q i) (w i)) ≤
          (∑ i ∈ S, if p i = 3 then 181 else 0) + (∑ i ∈ S, if p i = 2 then 97 else 0) := by
        calc ∑ i ∈ S, Nat.card (Bad (Q i) (w i))
            ≤ ∑ i ∈ S, ((if p i = 3 then 181 else 0) + (if p i = 2 then 97 else 0)) :=
              Finset.sum_le_sum hle_each
          _ = _ := Finset.sum_add_distrib
      have hsum_one : ∀ (q c : ℕ), (∑ i ∈ S, if p i = q then c else 0) ≤ c := fun q c => by
        rw [← Finset.sum_filter]
        have hcard_le1 : (S.filter (fun i => p i = q)).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
          hp_inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        rw [Finset.sum_const, smul_eq_mul]; nlinarith
      have h1 := hsum_one 3 181; have h2 := hsum_one 2 97
      change (∑ i ∈ S, Nat.card (Bad (Q i) (w i))) < 343; omega
    · -- Case 2: E is A-reducible and A is not scalar!
      push Not at hA_irred hA_scalar
      obtain ⟨U₀, hU₀inv, hU₀ne, hU₀top⟩ := hA_irred
      exact r7_case_imprimitive hdim H hH_irred A hA_norm hA_scalar U₀ hU₀inv hU₀ne hU₀top
        n p hp_inj hp_prime Q hQH hQp t w

end SolvableDim3R7

section PrimeCounting

lemma pow_card_filter_primeFactors_le (m k : ℕ) (hm : 0 < m) :
    k ^ (m.primeFactors.filter (fun p => k ≤ p)).card ≤ m := by
  have h1 : k ^ (m.primeFactors.filter (fun p => k ≤ p)).card ≤
      ∏ p ∈ m.primeFactors.filter (fun p => k ≤ p), p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp hp).2
  have h2 : (∏ p ∈ m.primeFactors.filter (fun p => k ≤ p), p) ∣ m :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd m)
  exact h1.trans (Nat.le_of_dvd hm h2)

lemma mul_pow_card_filter_primeFactors_le (m d k : ℕ) (hm : 0 < m) (hd : d ∣ m)
    (hcop : ∀ p ∈ m.primeFactors.filter (fun p => k ≤ p), Nat.Coprime d p) :
    d * k ^ (m.primeFactors.filter (fun p => k ≤ p)).card ≤ m := by
  have h1 : k ^ (m.primeFactors.filter (fun p => k ≤ p)).card ≤
      ∏ p ∈ m.primeFactors.filter (fun p => k ≤ p), p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp hp).2
  have h2 : (∏ p ∈ m.primeFactors.filter (fun p => k ≤ p), p) ∣ m :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd m)
  have hcop_prod : Nat.Coprime d (∏ p ∈ m.primeFactors.filter (fun p => k ≤ p), p) :=
    Nat.Coprime.prod_right hcop
  have h3 : d * (∏ p ∈ m.primeFactors.filter (fun p => k ≤ p), p) ∣ m :=
    hcop_prod.mul_dvd_of_dvd_of_dvd hd h2
  exact (Nat.mul_le_mul_left d h1).trans (Nat.le_of_dvd hm h3)

lemma eight_mul_le_three_pow_add_seven : ∀ n : ℕ, 8 * n ≤ 3 ^ n + 7
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | n + 3 => by
      have ih := eight_mul_le_three_pow_add_seven (n + 2)
      have hpow : 9 ≤ 3 ^ (n + 2) := calc
        (9 : ℕ) = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ]; omega

lemma four_mul_le_five_pow_add_three : ∀ n : ℕ, 4 * n ≤ 5 ^ n + 3
  | 0 => by norm_num
  | 1 => by norm_num
  | n + 2 => by
      have ih := four_mul_le_five_pow_add_three (n + 1)
      have hpow : 5 ≤ 5 ^ (n + 1) := calc
        (5 : ℕ) = 5 ^ 1 := by norm_num
        _ ≤ 5 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ]; omega

lemma twentyfour_mul_le_five_pow_add_twentythree : ∀ n : ℕ, 24 * n ≤ 5 ^ n + 23
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | n + 3 => by
      have ih := twentyfour_mul_le_five_pow_add_twentythree (n + 2)
      have hpow : 25 ≤ 5 ^ (n + 2) := calc
        (25 : ℕ) = 5 ^ 2 := by norm_num
        _ ≤ 5 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ]; omega

lemma sq_le_five_pow : ∀ n : ℕ, n ^ 2 ≤ 5 ^ n
  | 0 => by norm_num
  | 1 => by norm_num
  | n + 2 => by
      have ih := sq_le_five_pow (n + 1)
      have h1 : (n + 2) ^ 2 ≤ 5 * (n + 1) ^ 2 := by
        have h : (n + 2) ^ 2 + (4 * n ^ 2 + 6 * n + 1) = 5 * (n + 1) ^ 2 := by ring
        omega
      calc (n + 2) ^ 2 ≤ 5 * (n + 1) ^ 2 := h1
        _ ≤ 5 * 5 ^ (n + 1) := Nat.mul_le_mul_left 5 ih
        _ = 5 ^ (n + 2) := (pow_succ' 5 (n + 1)).symm

lemma dim1_arith (r : ℕ) (hr : r.Prime) :
    (r - 1).primeFactors.card < r := by
  have h1 : (r - 1).primeFactors.card < 2 ^ (r - 1).primeFactors.card := Nat.lt_two_pow_self
  have h2 : 2 ^ (r - 1).primeFactors.card ≤ r - 1 := by
    have hfilt : (r - 1).primeFactors.filter (fun p => 2 ≤ p) = (r - 1).primeFactors :=
      Finset.filter_true_of_mem fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    rw [← hfilt]
    exact pow_card_filter_primeFactors_le (r - 1) 2 (by have := hr.two_le; omega)
  omega

lemma dim2_arith_nonfermat (r : ℕ) (hodd : r % 2 = 1) (h7 : 7 ≤ r) :
    ((r - 1).primeFactors.filter (fun p => 3 ≤ p)).card * (2 * r - 1) +
      ((r + 1).primeFactors.filter (fun p => 3 ≤ p)).card <
      min ((r - 1 - (r - 1) / 3) * (r - 1)) (((r + 1) / 2) * (r - 1)) := by
  set a := ((r - 1).primeFactors.filter (fun p => 3 ≤ p)).card
  set b := ((r + 1).primeFactors.filter (fun p => 3 ≤ p)).card
  have ha_pow : 2 * 3 ^ a ≤ r - 1 :=
    mul_pow_card_filter_primeFactors_le (r - 1) 2 3 (by omega) (by omega) fun p hp => by
      have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp3 := (Finset.mem_filter.mp hp).2
      exact (Nat.coprime_primes Nat.prime_two hp').mpr (by omega)
  have hb_pow : 2 * 3 ^ b ≤ r + 1 :=
    mul_pow_card_filter_primeFactors_le (r + 1) 2 3 (by omega) (by omega) fun p hp => by
      have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp3 := (Finset.mem_filter.mp hp).2
      exact (Nat.coprime_primes Nat.prime_two hp').mpr (by omega)
  have ha8 : 16 * a ≤ r + 13 := by have := eight_mul_le_three_pow_add_seven a; omega
  have hb8 : 16 * b ≤ r + 15 := by have := eight_mul_le_three_pow_add_seven b; omega
  set m := r - 1
  have hm : r = m + 1 := by omega
  have h2r : 2 * r - 1 = 2 * m + 1 := by omega
  rw [h2r]
  have h8lhs : 16 * (a * (2 * m + 1) + b) ≤ (m + 14) * (2 * m + 1) + (m + 16) := by
    have h1 : 16 * a ≤ m + 14 := by omega
    have h2 : 16 * b ≤ m + 16 := by omega
    nlinarith
  rw [lt_min_iff]; constructor
  · set u := m - m / 3
    have hu : 3 * u ≥ 2 * m := by omega
    have h3rhs : 3 * (u * m) ≥ 2 * m ^ 2 := by nlinarith
    nlinarith
  · set v := (r + 1) / 2
    have hv : 2 * v = m + 2 := by omega
    have h2rhs : 2 * (v * m) = (m + 2) * m := by nlinarith
    nlinarith

lemma dim2_arith_fermat (r : ℕ) (hr : r.Prime) (hodd : r % 2 = 1) :
    ((r + 1).primeFactors.filter (fun p => 3 ≤ p)).card <
      min (2 * (r - 1)) (((r - 1) / 2) * (r - 1)) := by
  set b := ((r + 1).primeFactors.filter (fun p => 3 ≤ p)).card
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  by_cases h3 : r = 3
  · subst h3
    have hb0 : b = 0 := by
      change ((4 : ℕ).primeFactors.filter (fun p => 3 ≤ p)).card = 0
      have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [h4, Nat.primeFactors_pow 2 (by norm_num), Nat.Prime.primeFactors Nat.prime_two]
      decide
    rw [hb0]; norm_num
  · have hr5 : 5 ≤ r := by omega
    have hb_pow : 2 * 3 ^ b ≤ r + 1 :=
      mul_pow_card_filter_primeFactors_le (r + 1) 2 3 (by omega) (by omega) fun p hp => by
        have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hp3 := (Finset.mem_filter.mp hp).2
        exact (Nat.coprime_primes Nat.prime_two hp').mpr (by omega)
    have hb_lt : b < 3 ^ b := (Nat.lt_two_pow_self (n := b)).trans_le (Nat.pow_le_pow_left (by norm_num) b)
    set m := r - 1
    have hm : r = m + 1 := by omega
    set q := m / 2
    have hq : 2 * q = m := by omega
    have hb2 : 2 * b < m + 2 := by omega
    rw [lt_min_iff]; constructor <;> nlinarith

lemma dim3_arith_mod2_fermat (r : ℕ) (hr : r.Prime) (hodd : r % 2 = 1) (hr3 : r % 3 = 2) :
    r + ((r + 1).primeFactors.filter (fun p => 5 ≤ p)).card * r +
      ((r ^ 2 + r + 1).primeFactors.filter (fun p => 5 ≤ p)).card <
      (r - 1) * min (2 * (r - 1)) (((r - 1) / 2) * (r - 1)) := by
  set b := ((r + 1).primeFactors.filter (fun p => 5 ≤ p)).card
  set c := ((r ^ 2 + r + 1).primeFactors.filter (fun p => 5 ≤ p)).card
  have hr5 : 5 ≤ r := by have := hr.two_le; omega
  have hb_pow : 6 * 5 ^ b ≤ r + 1 :=
    mul_pow_card_filter_primeFactors_le (r + 1) 6 5 (by omega) (by omega) fun p hp => by
      have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp5 := (Finset.mem_filter.mp hp).2
      have h6 : (6 : ℕ) = 2 * 3 := by norm_num
      rw [h6]
      exact ((Nat.coprime_primes Nat.prime_two hp').mpr (by omega)).mul_left
        ((Nat.coprime_primes Nat.prime_three hp').mpr (by omega))
  have hc_pow : 5 ^ c ≤ r ^ 2 + r + 1 :=
    pow_card_filter_primeFactors_le (r ^ 2 + r + 1) 5 (by positivity)
  have hc_le : c ≤ r := by have := sq_le_five_pow c; nlinarith
  have hb24 : 24 * b ≤ r + 19 := by have := four_mul_le_five_pow_add_three b; omega
  set m := r - 1
  have hm : r = m + 1 := by omega
  set q := m / 2
  have hq : 2 * q = m := by omega
  have hlhs : 24 * (r + b * r + c) ≤ 24 * (m + 1) + (m + 20) * (m + 1) + 24 * (m + 1) := by nlinarith
  rcases le_total (2 * m) (q * m) with hmin | hmin
  · rw [min_eq_left hmin]; nlinarith
  · rw [min_eq_right hmin]
    have hq2 : 2 ≤ q := by omega
    have hqm : 2 * m ≤ q * m := Nat.mul_le_mul_right m hq2
    nlinarith

lemma dim3_arith_mod2_nonfermat (r : ℕ) (hodd : r % 2 = 1) (hr3 : r % 3 = 2) (hr11 : 11 ≤ r) :
    ((r - 1).primeFactors.filter (fun p => 5 ≤ p)).card * (3 * r ^ 2 - 3 * r + 1) +
      ((r + 1).primeFactors.filter (fun p => 5 ≤ p)).card * r +
      ((r ^ 2 + r + 1).primeFactors.filter (fun p => 5 ≤ p)).card + r <
      (r - 1) * min ((r - 1 - (r - 1) / 3) * (r - 1)) (((r + 1) / 2) * (r - 1)) := by
  set a := ((r - 1).primeFactors.filter (fun p => 5 ≤ p)).card
  set b := ((r + 1).primeFactors.filter (fun p => 5 ≤ p)).card
  set c := ((r ^ 2 + r + 1).primeFactors.filter (fun p => 5 ≤ p)).card
  have ha_pow : 2 * 5 ^ a ≤ r - 1 :=
    mul_pow_card_filter_primeFactors_le (r - 1) 2 5 (by omega) (by omega) fun p hp => by
      have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp5 := (Finset.mem_filter.mp hp).2
      exact (Nat.coprime_primes Nat.prime_two hp').mpr (by omega)
  have hb_pow : 6 * 5 ^ b ≤ r + 1 :=
    mul_pow_card_filter_primeFactors_le (r + 1) 6 5 (by omega) (by omega) fun p hp => by
      have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp5 := (Finset.mem_filter.mp hp).2
      have h6 : (6 : ℕ) = 2 * 3 := by norm_num
      rw [h6]
      exact ((Nat.coprime_primes Nat.prime_two hp').mpr (by omega)).mul_left
        ((Nat.coprime_primes Nat.prime_three hp').mpr (by omega))
  have hc_pow : 5 ^ c ≤ r ^ 2 + r + 1 :=
    pow_card_filter_primeFactors_le (r ^ 2 + r + 1) 5 (by positivity)
  have hc_le : c ≤ r := by have := sq_le_five_pow c; nlinarith
  have ha48 : 48 * a ≤ r + 45 := by have := twentyfour_mul_le_five_pow_add_twentythree a; omega
  have hb24 : 24 * b ≤ r + 19 := by have := four_mul_le_five_pow_add_three b; omega
  set m := r - 1
  have hm : r = m + 1 := by omega
  have hm10 : 10 ≤ m := by omega
  have hpoly : 3 * r ^ 2 - 3 * r + 1 = 3 * m ^ 2 + 3 * m + 1 := by
    have h1 : 3 * r ≤ 3 * r ^ 2 := by nlinarith
    zify [h1]; rw [hm]; push_cast; ring
  rw [hpoly]
  set P := 3 * m ^ 2 + 3 * m + 1
  have h48a : 48 * (a * P) ≤ (m + 46) * P := by
    have : 48 * a ≤ m + 46 := by omega
    exact (Nat.mul_assoc 48 a P).symm ▸ Nat.mul_le_mul_right P this
  have h48b : 48 * (b * r) ≤ 2 * (m + 20) * (m + 1) := by
    have : 48 * b ≤ 2 * (m + 20) := by omega
    rw [hm]; exact (Nat.mul_assoc 48 b (m + 1)).symm ▸ Nat.mul_le_mul_right (m + 1) this
  have h48lhs : 48 * (a * P + b * r + c + r) ≤
      (m + 46) * P + 2 * (m + 20) * (m + 1) + 96 * (m + 1) := by linarith
  set u := m - m / 3
  have hu : 3 * u ≥ 2 * m := by omega
  set v := (r + 1) / 2
  have hv : 2 * v = m + 2 := by omega
  have h3u : 3 * (m * (u * m)) ≥ 2 * m ^ 3 := by
    have h1 : 3 * (u * m) ≥ 2 * m ^ 2 := by nlinarith
    calc 3 * (m * (u * m)) = m * (3 * (u * m)) := by ring
      _ ≥ m * (2 * m ^ 2) := Nat.mul_le_mul_left m h1
      _ = 2 * m ^ 3 := by ring
  have h2v : 2 * (m * (v * m)) = m ^ 2 * (m + 2) := by
    calc 2 * (m * (v * m)) = m ^ 2 * (2 * v) := by ring
      _ = m ^ 2 * (m + 2) := by rw [hv]
  have hcubic1 : (m + 46) * (3 * m ^ 2 + 3 * m + 1) + 2 * (m + 20) * (m + 1) + 96 * (m + 1) <
      24 * (m ^ 2 * (m + 2)) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hm10; rw [hd]; ring_nf; omega
  have hcubic2 : 3 * ((m + 46) * (3 * m ^ 2 + 3 * m + 1) + 2 * (m + 20) * (m + 1) + 96 * (m + 1)) <
      48 * (2 * m ^ 3) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hm10; rw [hd]; ring_nf; omega
  rcases le_total (u * m) (v * m) with hmin | hmin
  · rw [min_eq_left hmin]; dsimp only [P] at *; omega
  · rw [min_eq_right hmin]; dsimp only [P] at *; omega

lemma dim3_arith_mod1 (r : ℕ) (hodd : r % 2 = 1) (hr3 : r % 3 = 1) (hr13 : 13 ≤ r) :
    ((3 * r ^ 2 - 3 * r + 1) + (r - 1) * (3 ^ (r - 1).factorization 3) ^ 2) +
      ((r - 1).primeFactors.filter (fun p => 5 ≤ p)).card * (3 * r ^ 2 - 3 * r + 1) +
      ((r + 1).primeFactors.filter (fun p => 5 ≤ p)).card * r +
      ((r ^ 2 + r + 1).primeFactors.filter (fun p => 5 ≤ p)).card <
      (r - 1) * min ((r - 1 - (r - 1) / 3) * (r - 1)) (((r + 1) / 2) * (r - 1)) := by
  set a := ((r - 1).primeFactors.filter (fun p => 5 ≤ p)).card
  set b := ((r + 1).primeFactors.filter (fun p => 5 ≤ p)).card
  set c := ((r ^ 2 + r + 1).primeFactors.filter (fun p => 5 ≤ p)).card
  set v3 := 3 ^ (r - 1).factorization 3
  have hv3_dvd : v3 ∣ r - 1 := Nat.ordProj_dvd (r - 1) 3
  have h2v3_dvd : 2 * v3 ∣ r - 1 := by
    have hcop : Nat.Coprime 2 v3 := ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by decide)).pow_right _
    exact hcop.mul_dvd_of_dvd_of_dvd (by omega) hv3_dvd
  have h2v3_pow : 2 * v3 * 5 ^ a ≤ r - 1 :=
    mul_pow_card_filter_primeFactors_le (r - 1) (2 * v3) 5 (by omega) h2v3_dvd fun p hp => by
      have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp5 := (Finset.mem_filter.mp hp).2
      exact ((Nat.coprime_primes Nat.prime_two hp').mpr (by omega)).mul_left
        (((Nat.coprime_primes Nat.prime_three hp').mpr (by omega)).pow_left _)
  have hv3_ge3 : 3 ≤ v3 := by
    have hpos : 1 ≤ (r - 1).factorization 3 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega) (by omega)
    calc (3 : ℕ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (r - 1).factorization 3 := Nat.pow_le_pow_right (by norm_num) hpos
  have hb_pow : 2 * 5 ^ b ≤ r + 1 :=
    mul_pow_card_filter_primeFactors_le (r + 1) 2 5 (by omega) (by omega) fun p hp => by
      have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp5 := (Finset.mem_filter.mp hp).2
      exact (Nat.coprime_primes Nat.prime_two hp').mpr (by omega)
  have hc_pow : 5 ^ c ≤ r ^ 2 + r + 1 :=
    pow_card_filter_primeFactors_le (r ^ 2 + r + 1) 5 (by positivity)
  have hc_le : c ≤ r := by have := sq_le_five_pow c; nlinarith
  have hb8 : 8 * b ≤ r + 7 := by have := four_mul_le_five_pow_add_three b; omega
  set m := r - 1
  have hm : r = m + 1 := by omega
  have hm12 : 12 ≤ m := by omega
  have hpoly : 3 * r ^ 2 - 3 * r + 1 = 3 * m ^ 2 + 3 * m + 1 := by
    have h1 : 3 * r ≤ 3 * r ^ 2 := by nlinarith
    zify [h1]; rw [hm]; push_cast; ring
  rw [hpoly]
  set P := 3 * m ^ 2 + 3 * m + 1
  set u := m - m / 3
  have hu : 3 * u ≥ 2 * m := by omega
  set v := (r + 1) / 2
  have hv : 2 * v = m + 2 := by omega
  have h3u : 3 * (m * (u * m)) ≥ 2 * m ^ 3 := by
    have h1 : 3 * (u * m) ≥ 2 * m ^ 2 := by nlinarith
    calc 3 * (m * (u * m)) = m * (3 * (u * m)) := by ring
      _ ≥ m * (2 * m ^ 2) := Nat.mul_le_mul_left m h1
      _ = 2 * m ^ 3 := by ring
  have h2v : 2 * (m * (v * m)) = m ^ 2 * (m + 2) := by
    calc 2 * (m * (v * m)) = m ^ 2 * (2 * v) := by ring
      _ = m ^ 2 * (m + 2) := by rw [hv]
  have h8b : 8 * (b * r) ≤ (m + 8) * (m + 1) := by
    have : 8 * b ≤ m + 8 := by omega
    rw [hm]; exact (Nat.mul_assoc 8 b (m + 1)).symm ▸ Nat.mul_le_mul_right (m + 1) this
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul, add_zero]
    have hv3_le : 2 * v3 ≤ m := by rw [ha0, pow_zero, mul_one] at h2v3_pow; exact h2v3_pow
    have h4v3 : 4 * (m * v3 ^ 2) ≤ m ^ 3 := by
      have hsq : 4 * v3 ^ 2 ≤ m ^ 2 := by nlinarith
      calc 4 * (m * v3 ^ 2) = m * (4 * v3 ^ 2) := by ring
        _ ≤ m * m ^ 2 := Nat.mul_le_mul_left m hsq
        _ = m ^ 3 := by ring
    have h8lhs : 8 * (P + m * v3 ^ 2 + b * r + c) ≤
        8 * P + 2 * m ^ 3 + (m + 8) * (m + 1) + 8 * (m + 1) := by linarith
    have h1 : 8 * (3 * m ^ 2 + 3 * m + 1) + 2 * m ^ 3 + (m + 8) * (m + 1) + 8 * (m + 1) <
        4 * (m ^ 2 * (m + 2)) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hm12; rw [hd]; ring_nf; omega
    have h2 : 3 * (8 * (3 * m ^ 2 + 3 * m + 1) + 2 * m ^ 3 + (m + 8) * (m + 1) + 8 * (m + 1)) <
        8 * (2 * m ^ 3) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hm12; rw [hd]; ring_nf; omega
    rcases le_total (u * m) (v * m) with hmin | hmin
    · rw [min_eq_left hmin]; dsimp only [P] at *; omega
    · rw [min_eq_right hmin]; dsimp only [P] at *; omega
  · have ha1 : 1 ≤ a := by omega
    have h5a : 5 ≤ 5 ^ a := calc (5 : ℕ) = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ a := Nat.pow_le_pow_right (by norm_num) ha1
    have hv3_le : 10 * v3 ≤ m := by nlinarith
    have h6_5a : 6 * 5 ^ a ≤ m := by nlinarith
    have hm30 : 30 ≤ m := by nlinarith
    have ha144 : 144 * a ≤ m + 138 := by have := twentyfour_mul_le_five_pow_add_twentythree a; omega
    have h100v3 : 100 * (m * v3 ^ 2) ≤ m ^ 3 := by
      have hsq : 100 * v3 ^ 2 ≤ m ^ 2 := by nlinarith
      calc 100 * (m * v3 ^ 2) = m * (100 * v3 ^ 2) := by ring
        _ ≤ m * m ^ 2 := Nat.mul_le_mul_left m hsq
        _ = m ^ 3 := by ring
    have h144a : 144 * (a * P) ≤ (m + 138) * P :=
      (Nat.mul_assoc 144 a P).symm ▸ Nat.mul_le_mul_right P ha144
    have h144b : 144 * (b * r) ≤ 18 * ((m + 8) * (m + 1)) := by omega
    have h144v3 : 144 * (m * v3 ^ 2) ≤ 2 * m ^ 3 := by omega
    have h144lhs : 144 * (P + m * v3 ^ 2 + a * P + b * r + c) ≤
        144 * P + 2 * m ^ 3 + (m + 138) * P +
        18 * ((m + 8) * (m + 1)) + 144 * (m + 1) := by omega
    have h1 : 144 * (3 * m ^ 2 + 3 * m + 1) + 2 * m ^ 3 + (m + 138) * (3 * m ^ 2 + 3 * m + 1) +
        18 * ((m + 8) * (m + 1)) + 144 * (m + 1) < 72 * (m ^ 2 * (m + 2)) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hm30; rw [hd]; ring_nf; omega
    have h2 : 3 * (144 * (3 * m ^ 2 + 3 * m + 1) + 2 * m ^ 3 + (m + 138) * (3 * m ^ 2 + 3 * m + 1) +
        18 * ((m + 8) * (m + 1)) + 144 * (m + 1)) < 144 * (2 * m ^ 3) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hm30; rw [hd]; ring_nf; omega
    rcases le_total (u * m) (v * m) with hmin | hmin
    · rw [min_eq_left hmin]; dsimp only [P] at *; omega
    · rw [min_eq_right hmin]; dsimp only [P] at *; omega

end PrimeCounting

section MainBridge

lemma pigeonhole_bad {E : Type*} [AddCommGroup E] [Finite E]
    {r : ℕ} [Fact r.Prime] [Module (ZMod r) E]
    (n : ℕ) (p : Fin n → ℕ) (Q : Fin n → Subgroup (E ≃ₗ[ZMod r] E))
    (t w : Fin n → E)
    (hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin n => p i ≠ r), Nat.card (Bad (Q i) (w i)) < Nat.card E) :
    ∃ v : E, ∀ i, p i ≠ r → t i + v ∈ Good (Q i) (w i) := by
  classical
  let : Fintype E := Fintype.ofFinite E
  let S := Finset.univ.filter (fun i : Fin n => p i ≠ r)
  let U : Finset E := S.biUnion (fun i => Finset.univ.filter (fun v : E => t i + v ∈ Bad (Q i) (w i)))
  have hU_lt : U.card < (Finset.univ : Finset E).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    calc U.card ≤ ∑ i ∈ S, (Finset.univ.filter (fun v : E => t i + v ∈ Bad (Q i) (w i))).card :=
          Finset.card_biUnion_le
      _ = ∑ i ∈ S, Nat.card (Bad (Q i) (w i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hbij : (Finset.univ.filter (fun v : E => t i + v ∈ Bad (Q i) (w i))).card =
              (Finset.univ.filter (fun x : E => x ∈ Bad (Q i) (w i))).card :=
            Finset.card_bij (fun v _ => t i + v)
              (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
              (fun _ _ _ _ h => add_left_cancel h)
              (fun x hx => ⟨x - t i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa only [add_sub_cancel] using (Finset.mem_filter.mp hx).2⟩, add_sub_cancel _ _⟩)
          rw [hbij, Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ < Nat.card E := hsum
  obtain ⟨v, _, hvU⟩ := Finset.exists_mem_notMem_of_card_lt_card hU_lt
  refine ⟨v, fun i hi => ?_⟩
  by_contra hnot
  exact hvU (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩)

lemma pigeonhole_odd_vs_two {E : Type*} [AddCommGroup E] [Finite E]
    {r : ℕ} [Fact r.Prime] [Module (ZMod r) E]
    (n : ℕ) (p : Fin n → ℕ) (hp_inj : Function.Injective p)
    (Q : Fin n → Subgroup (E ≃ₗ[ZMod r] E)) (t w : Fin n → E) (M : ℕ)
    (hM_le : ∀ i, p i = 2 → M ≤ Nat.card (Good (Q i) (w i)))
    (hM_leE : M ≤ Nat.card E)
    (hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin n => p i ≠ r ∧ p i ≠ 2),
      Nat.card (Bad (Q i) (w i)) < M) :
    ∃ v : E, ∀ i, p i ≠ r → t i + v ∈ Good (Q i) (w i) := by
  classical
  let : Fintype E := Fintype.ofFinite E
  let S_odd := Finset.univ.filter (fun i : Fin n => p i ≠ r ∧ p i ≠ 2)
  let B_odd : Finset E := S_odd.biUnion (fun i => Finset.univ.filter (fun v : E => t i + v ∈ Bad (Q i) (w i)))
  have hB_lt : B_odd.card < M := by
    calc B_odd.card ≤ ∑ i ∈ S_odd, (Finset.univ.filter (fun v : E => t i + v ∈ Bad (Q i) (w i))).card :=
          Finset.card_biUnion_le
      _ = ∑ i ∈ S_odd, Nat.card (Bad (Q i) (w i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hbij : (Finset.univ.filter (fun v : E => t i + v ∈ Bad (Q i) (w i))).card =
              (Finset.univ.filter (fun x : E => x ∈ Bad (Q i) (w i))).card :=
            Finset.card_bij (fun v _ => t i + v)
              (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
              (fun _ _ _ _ h => add_left_cancel h)
              (fun x hx => ⟨x - t i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa only [add_sub_cancel] using (Finset.mem_filter.mp hx).2⟩, add_sub_cancel _ _⟩)
          rw [hbij, Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ < M := hsum
  by_cases h2 : ∃ i₂ : Fin n, p i₂ = 2
  · obtain ⟨i₂, hi₂⟩ := h2
    let G₂ : Finset E := Finset.univ.filter (fun v : E => t i₂ + v ∈ Good (Q i₂) (w i₂))
    have hG₂_card : G₂.card = Nat.card (Good (Q i₂) (w i₂)) := by
      have hbij : G₂.card = (Finset.univ.filter (fun x : E => x ∈ Good (Q i₂) (w i₂))).card :=
        Finset.card_bij (fun v _ => t i₂ + v)
          (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
          (fun _ _ _ _ h => add_left_cancel h)
          (fun x hx => ⟨x - t i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa only [add_sub_cancel] using (Finset.mem_filter.mp hx).2⟩, add_sub_cancel _ _⟩)
      rw [hbij, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hlt : (B_odd ∩ G₂).card < G₂.card :=
      (Finset.card_le_card Finset.inter_subset_left).trans_lt (hB_lt.trans_le (hG₂_card ▸ hM_le i₂ hi₂))
    obtain ⟨v, hvG, hvnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hvB : v ∉ B_odd := fun hb => hvnot (Finset.mem_inter.mpr ⟨hb, hvG⟩)
    refine ⟨v, fun i hir => ?_⟩
    by_cases hp2 : p i = 2
    · have : i = i₂ := hp_inj (hp2.trans hi₂.symm)
      subst this; exact (Finset.mem_filter.mp hvG).2
    · by_contra hbad
      exact hvB (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir, hp2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩)
  · push Not at h2
    have hSeq : Finset.univ.filter (fun i : Fin n => p i ≠ r) = S_odd := by
      ext i; simp only [S_odd, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h, h2 i⟩, fun h => h.1⟩
    exact pigeonhole_bad n p Q t w (hSeq ▸ hsum.trans_le hM_leE)

lemma sum_if_mem_le {n : ℕ} (p : Fin n → ℕ) (hp_inj : Function.Injective p)
    (S : Finset (Fin n)) (T : Finset ℕ) (C : ℕ) :
    (∑ i ∈ S, if p i ∈ T then C else 0) ≤ T.card * C := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right C (Finset.card_le_card_of_injOn p
    (fun i hi => (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h => hp_inj h))

lemma solve_dim1 {E : Type*} [AddCommGroup E] [Finite E]
    {r : ℕ} [Fact r.Prime] [Module (ZMod r) E]
    (hdim : Module.finrank (ZMod r) E = 1)
    (n : ℕ) (p : Fin n → ℕ) (hp_inj : Function.Injective p) (hp_prime : ∀ i, (p i).Prime)
    (Q : Fin n → Subgroup (E ≃ₗ[ZMod r] E)) (hQp : ∀ i, IsPGroup (p i) (Q i))
    (t w : Fin n → E) :
    ∃ v : E, ∀ i, p i ≠ r → t i + v ∈ Good (Q i) (w i) := by
  classical
  have hr : r.Prime := Fact.out
  apply pigeonhole_bad n p Q t w
  let S := Finset.univ.filter (fun i : Fin n => p i ≠ r)
  have hle : ∀ i ∈ S, Nat.card (Bad (Q i) (w i)) ≤ if p i ∈ (r - 1).primeFactors then 1 else 0 := by
    intro i hi
    have hir : p i ≠ r := (Finset.mem_filter.mp hi).2
    by_cases hbot : Q i = ⊥
    · rw [hbot, Bad, good_of_eq_bot, Set.compl_univ]; simp
    · have : Fact (p i).Prime := ⟨hp_prime i⟩
      obtain ⟨hdvd, hbad⟩ := dim1_bound hir (Q i) (hQp i) hbot hdim (w i)
      have hmem : p i ∈ (r - 1).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_prime i, hdvd, by have := hr.two_le; omega⟩
      simp only [hmem, ↓reduceIte]; exact hbad
  calc ∑ i ∈ S, Nat.card (Bad (Q i) (w i))
      ≤ ∑ i ∈ S, (if p i ∈ (r - 1).primeFactors then 1 else 0) := Finset.sum_le_sum hle
    _ ≤ (r - 1).primeFactors.card * 1 := sum_if_mem_le p hp_inj S (r - 1).primeFactors 1
    _ = (r - 1).primeFactors.card := mul_one _
    _ < r := dim1_arith r hr
    _ = Nat.card E := by rw [natCard_eq_pow_finrank_top (r := r) (E := E), hdim, pow_one]

lemma solve_dim2 {E : Type*} [AddCommGroup E] [Finite E]
    {r : ℕ} [Fact r.Prime] [Module (ZMod r) E]
    (hdim : Module.finrank (ZMod r) E = 2)
    (n : ℕ) (p : Fin n → ℕ) (hp_inj : Function.Injective p) (hp_prime : ∀ i, (p i).Prime)
    (Q : Fin n → Subgroup (E ≃ₗ[ZMod r] E)) (hQp : ∀ i, IsPGroup (p i) (Q i))
    (t w : Fin n → E) :
    ∃ v : E, ∀ i, p i ≠ r → t i + v ∈ Good (Q i) (w i) := by
  classical
  have hr : r.Prime := Fact.out
  have hcardE : Nat.card E = r ^ 2 := by rw [natCard_eq_pow_finrank_top (r := r) (E := E), hdim]
  rcases hr.eq_two_or_odd with rfl | hodd
  · apply pigeonhole_bad n p Q t w
    let S := Finset.univ.filter (fun i : Fin n => p i ≠ 2)
    have hle : ∀ i ∈ S, Nat.card (Bad (Q i) (w i)) ≤ if p i ∈ ({3} : Finset ℕ) then 1 else 0 := by
      intro i hi
      have hi2 : p i ≠ 2 := (Finset.mem_filter.mp hi).2
      have hge3 : 3 ≤ p i := by have := (hp_prime i).two_le; omega
      by_cases hbot : Q i = ⊥
      · rw [hbot, Bad, good_of_eq_bot, Set.compl_univ]; simp
      · have : Fact (p i).Prime := ⟨hp_prime i⟩
        have hAb := pgroup_abelian_of_gt_finrank hi2 (Q i) (hQp i) (by omega) (by omega)
        rcases abelian_dim2_bound hi2 (Q i) (hQp i) hbot hAb hdim (w i) with ⟨hd1, _⟩ | ⟨_, hd3, hbad⟩
        · exfalso; exact (hp_prime i).ne_one (Nat.eq_one_of_dvd_one hd1)
        · have hp3 : p i = 3 := ((Nat.dvd_prime Nat.prime_three).mp hd3).resolve_left (hp_prime i).ne_one
          simp only [Finset.mem_singleton, hp3, ↓reduceIte]; exact hbad
    calc ∑ i ∈ S, Nat.card (Bad (Q i) (w i))
        ≤ ∑ i ∈ S, (if p i ∈ ({3} : Finset ℕ) then 1 else 0) := Finset.sum_le_sum hle
      _ ≤ ({3} : Finset ℕ).card * 1 := sum_if_mem_le p hp_inj S {3} 1
      _ = 1 := by norm_num
      _ < Nat.card E := by rw [hcardE]; norm_num
  · have h2r : 2 ≠ r := by omega
    let S_odd := Finset.univ.filter (fun i : Fin n => p i ≠ r ∧ p i ≠ 2)
    let T1 := (r - 1).primeFactors.filter (fun q => 3 ≤ q)
    let T2 := (r + 1).primeFactors.filter (fun q => 3 ≤ q)
    have hle_odd : ∀ i ∈ S_odd, Nat.card (Bad (Q i) (w i)) ≤
        (if p i ∈ T1 then 2 * r - 1 else 0) + (if p i ∈ T2 then 1 else 0) := by
      intro i hi
      obtain ⟨hir, hi2⟩ := (Finset.mem_filter.mp hi).2
      have hge3 : 3 ≤ p i := by have := (hp_prime i).two_le; omega
      by_cases hbot : Q i = ⊥
      · rw [hbot, Bad, good_of_eq_bot, Set.compl_univ]; simp
      · have : Fact (p i).Prime := ⟨hp_prime i⟩
        have hAb := pgroup_abelian_of_gt_finrank hir (Q i) (hQp i) (by omega) (by omega)
        rcases abelian_dim2_bound hir (Q i) (hQp i) hbot hAb hdim (w i) with ⟨hd1, hbad⟩ | ⟨_, hd2, hbad⟩
        · have hm : p i ∈ T1 := Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hp_prime i, hd1, by have := hr.two_le; omega⟩, hge3⟩
          simp only [hm, ↓reduceIte]; omega
        · have hm : p i ∈ T2 := Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hp_prime i, hd2, by omega⟩, hge3⟩
          simp only [hm, ↓reduceIte]; omega
    have hsum_odd : ∑ i ∈ S_odd, Nat.card (Bad (Q i) (w i)) ≤ T1.card * (2 * r - 1) + T2.card := by
      calc ∑ i ∈ S_odd, Nat.card (Bad (Q i) (w i))
          ≤ ∑ i ∈ S_odd, ((if p i ∈ T1 then 2 * r - 1 else 0) + (if p i ∈ T2 then 1 else 0)) :=
            Finset.sum_le_sum hle_odd
        _ = (∑ i ∈ S_odd, if p i ∈ T1 then 2 * r - 1 else 0) + (∑ i ∈ S_odd, if p i ∈ T2 then 1 else 0) :=
            Finset.sum_add_distrib
        _ ≤ T1.card * (2 * r - 1) + T2.card * 1 :=
            Nat.add_le_add (sum_if_mem_le p hp_inj S_odd T1 _) (sum_if_mem_le p hp_inj S_odd T2 1)
        _ = T1.card * (2 * r - 1) + T2.card := by rw [mul_one]
    by_cases hnf : ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ r - 1
    · obtain ⟨q, hqp, hq3, hqd⟩ := hnf
      have hr7 : 7 ≤ r := by
        have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hqp).mpr (by omega)
        have h2q : 2 * q ∣ r - 1 := hcop.mul_dvd_of_dvd_of_dvd (by omega) hqd
        have hle := Nat.le_of_dvd (by have := hr.two_le; omega) h2q
        omega
      let M := min ((r - 1 - (r - 1) / 3) * (r - 1)) (((r + 1) / 2) * (r - 1))
      apply pigeonhole_odd_vs_two n p hp_inj Q t w M
      · intro i hi2
        exact (two_pgroup_dim2_good_bound h2r (Q i) (hi2 ▸ hQp i) hdim (w i)).1 ⟨q, hqp, hq3, hqd⟩
      · rw [hcardE, sq]
        exact (min_le_left _ _).trans (Nat.mul_le_mul (by omega) (by omega))
      · exact hsum_odd.trans_lt (dim2_arith_nonfermat r hodd hr7)
    · push Not at hnf
      have hT1 : T1.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun q hq => by
        obtain ⟨hpf, hq3⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hpf
        exact hnf q hqp hq3 hqd)
      rw [hT1, zero_mul, zero_add] at hsum_odd
      let M := min (2 * (r - 1)) (((r - 1) / 2) * (r - 1))
      apply pigeonhole_odd_vs_two n p hp_inj Q t w M
      · intro i hi2
        exact (two_pgroup_dim2_good_bound h2r (Q i) (hi2 ▸ hQp i) hdim (w i)).2 hnf
      · rw [hcardE, sq]
        exact (min_le_right _ _).trans (Nat.mul_le_mul (by omega) (by omega))
      · exact hsum_odd.trans_lt (dim2_arith_fermat r hr hodd)

lemma solve_dim3 {E : Type*} [AddCommGroup E] [Finite E]
    {r : ℕ} [Fact r.Prime] [Module (ZMod r) E]
    (hdim : Module.finrank (ZMod r) E = 3)
    (H : Subgroup (E ≃ₗ[ZMod r] E)) [Group.IsSolvable H]
    (hH_irred : ∀ M : Submodule (ZMod r) E, (∀ h ∈ H, ∀ x ∈ M, h x ∈ M) → M = ⊥ ∨ M = ⊤)
    (n : ℕ) (p : Fin n → ℕ) (hp_inj : Function.Injective p) (hp_prime : ∀ i, (p i).Prime)
    (Q : Fin n → Subgroup (E ≃ₗ[ZMod r] E)) (hQH : ∀ i, Q i ≤ H) (hQp : ∀ i, IsPGroup (p i) (Q i))
    (t w : Fin n → E) :
    ∃ v : E, ∀ i, p i ≠ r → t i + v ∈ Good (Q i) (w i) := by
  classical
  have hr : r.Prime := Fact.out
  have hcardE : Nat.card E = r ^ 3 := by rw [natCard_eq_pow_finrank_top (r := r) (E := E), hdim]
  by_cases hr2 : r = 2
  · subst hr2
    apply pigeonhole_bad n p Q t w
    let S := Finset.univ.filter (fun i : Fin n => p i ≠ 2)
    have hle : ∀ i ∈ S, Nat.card (Bad (Q i) (w i)) ≤
        (if p i ∈ ({3} : Finset ℕ) then 2 else 0) + (if p i ∈ ({7} : Finset ℕ) then 1 else 0) := by
      intro i hi
      have hi2 : p i ≠ 2 := (Finset.mem_filter.mp hi).2
      by_cases hi3 : p i = 3
      · simp only [Finset.mem_singleton, hi3, ↓reduceIte, show (3 : ℕ) ≠ 7 by decide, add_zero]
        exact three_pgroup_mod_two_bound (r := 2) (by decide) (Q i) (hi3 ▸ hQp i) hdim (w i)
      · have hge5 : 5 ≤ p i := by
          have := (hp_prime i).two_le
          have hne4 : p i ≠ 4 := fun h => absurd (h ▸ hp_prime i) (by decide)
          omega
        by_cases hbot : Q i = ⊥
        · rw [hbot, Bad, good_of_eq_bot, Set.compl_univ]; simp
        · have : Fact (p i).Prime := ⟨hp_prime i⟩
          have hAb := pgroup_abelian_of_gt_finrank hi2 (Q i) (hQp i) (by omega) (by omega)
          rcases abelian_dim3_bound hi2 (Q i) (hQp i) hbot hAb hdim (w i) with ⟨hd1, _⟩ | ⟨_, hd3, _⟩ | ⟨_, _, hd7, hbad⟩
          · exfalso; exact (hp_prime i).ne_one (Nat.eq_one_of_dvd_one hd1)
          · exfalso; have := Nat.le_of_dvd (by norm_num) hd3; omega
          · have hp7 : p i = 7 := ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd7).resolve_left (hp_prime i).ne_one
            simp only [Finset.mem_singleton, hp7, ↓reduceIte, show (7 : ℕ) ≠ 3 by decide, zero_add]; exact hbad
    calc ∑ i ∈ S, Nat.card (Bad (Q i) (w i))
        ≤ ∑ i ∈ S, ((if p i ∈ ({3} : Finset ℕ) then 2 else 0) + (if p i ∈ ({7} : Finset ℕ) then 1 else 0)) :=
          Finset.sum_le_sum hle
      _ = (∑ i ∈ S, if p i ∈ ({3} : Finset ℕ) then 2 else 0) + (∑ i ∈ S, if p i ∈ ({7} : Finset ℕ) then 1 else 0) :=
          Finset.sum_add_distrib
      _ ≤ ({3} : Finset ℕ).card * 2 + ({7} : Finset ℕ).card * 1 :=
          Nat.add_le_add (sum_if_mem_le p hp_inj S {3} 2) (sum_if_mem_le p hp_inj S {7} 1)
      _ = 3 := by norm_num
      _ < Nat.card E := by rw [hcardE]; norm_num
  · by_cases hr3 : r = 3
    · subst hr3
      let S_odd := Finset.univ.filter (fun i : Fin n => p i ≠ 3 ∧ p i ≠ 2)
      have hle : ∀ i ∈ S_odd, Nat.card (Bad (Q i) (w i)) ≤ if p i ∈ ({13} : Finset ℕ) then 1 else 0 := by
        intro i hi
        obtain ⟨hi3, hi2⟩ := (Finset.mem_filter.mp hi).2
        have hge5 : 5 ≤ p i := by
          have := (hp_prime i).two_le
          have hne4 : p i ≠ 4 := fun h => absurd (h ▸ hp_prime i) (by decide)
          omega
        by_cases hbot : Q i = ⊥
        · rw [hbot, Bad, good_of_eq_bot, Set.compl_univ]; simp
        · have : Fact (p i).Prime := ⟨hp_prime i⟩
          have hAb := pgroup_abelian_of_gt_finrank hi3 (Q i) (hQp i) (by omega) (by omega)
          rcases abelian_dim3_bound hi3 (Q i) (hQp i) hbot hAb hdim (w i) with ⟨hd2, _⟩ | ⟨_, hd4, _⟩ | ⟨_, _, hd13, hbad⟩
          · exfalso; have := Nat.le_of_dvd (by norm_num) hd2; omega
          · exfalso; have := Nat.le_of_dvd (by norm_num) hd4; omega
          · have hp13 : p i = 13 := ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp hd13).resolve_left (hp_prime i).ne_one
            simp only [Finset.mem_singleton, hp13, ↓reduceIte]; exact hbad
      have hsum : ∑ i ∈ S_odd, Nat.card (Bad (Q i) (w i)) ≤ 1 := by
        calc ∑ i ∈ S_odd, Nat.card (Bad (Q i) (w i))
            ≤ ∑ i ∈ S_odd, (if p i ∈ ({13} : Finset ℕ) then 1 else 0) := Finset.sum_le_sum hle
          _ ≤ ({13} : Finset ℕ).card * 1 := sum_if_mem_le p hp_inj S_odd {13} 1
          _ = 1 := by norm_num
      have hferm : ∀ q : ℕ, q.Prime → 3 ≤ q → ¬ q ∣ 3 - 1 := fun q _ hq3 hd => by
        have := Nat.le_of_dvd (by norm_num) hd; omega
      apply pigeonhole_odd_vs_two n p hp_inj Q t w 4
      · intro i hi2
        have h := (two_pgroup_dim3_good_bound (r := 3) (by decide) (Q i) (hi2 ▸ hQp i) hdim (w i)).2 hferm
        norm_num at h; exact h
      · rw [hcardE]; norm_num
      · exact hsum.trans_lt (by norm_num)
    · by_cases hr7 : r = 7
      · subst hr7
        exact solvable_dim3_r7 hdim H hH_irred n p hp_inj hp_prime Q hQH hQp t w
      · have hodd : r % 2 = 1 := (hr.eq_two_or_odd).resolve_left hr2
        have h2r : 2 ≠ r := Ne.symm hr2
        have hr_mod3 : r % 3 = 1 ∨ r % 3 = 2 := by
          have hndvd : ¬ 3 ∣ r := fun hd => hr3 (((Nat.dvd_prime hr).mp hd).resolve_left (by decide)).symm
          omega
        let S_odd := Finset.univ.filter (fun i : Fin n => p i ≠ r ∧ p i ≠ 2)
        let T1 := (r - 1).primeFactors.filter (fun q => 5 ≤ q)
        let T2 := (r + 1).primeFactors.filter (fun q => 5 ≤ q)
        let T3 := (r ^ 2 + r + 1).primeFactors.filter (fun q => 5 ≤ q)
        have hle_ge5 : ∀ i ∈ S_odd, p i ≠ 3 → Nat.card (Bad (Q i) (w i)) ≤
            (if p i ∈ T1 then 3 * r ^ 2 - 3 * r + 1 else 0) +
            (if p i ∈ T2 then r else 0) + (if p i ∈ T3 then 1 else 0) := by
          intro i hi hi3
          obtain ⟨hir, hi2⟩ := (Finset.mem_filter.mp hi).2
          have hge5 : 5 ≤ p i := by
            have := (hp_prime i).two_le
            have hne4 : p i ≠ 4 := fun h => absurd (h ▸ hp_prime i) (by decide)
            omega
          by_cases hbot : Q i = ⊥
          · rw [hbot, Bad, good_of_eq_bot, Set.compl_univ]; simp
          · have : Fact (p i).Prime := ⟨hp_prime i⟩
            have hAb := pgroup_abelian_of_gt_finrank hir (Q i) (hQp i) (by omega) (by omega)
            rcases abelian_dim3_bound hir (Q i) (hQp i) hbot hAb hdim (w i) with
              ⟨hd1, hbad⟩ | ⟨_, hd2, hbad⟩ | ⟨_, _, hd3, hbad⟩
            · have hm : p i ∈ T1 := Finset.mem_filter.mpr
                ⟨Nat.mem_primeFactors.mpr ⟨hp_prime i, hd1, by have := hr.two_le; omega⟩, hge5⟩
              simp only [hm, ↓reduceIte]; omega
            · have hm : p i ∈ T2 := Finset.mem_filter.mpr
                ⟨Nat.mem_primeFactors.mpr ⟨hp_prime i, hd2, by omega⟩, hge5⟩
              simp only [hm, ↓reduceIte]; omega
            · have hm : p i ∈ T3 := Finset.mem_filter.mpr
                ⟨Nat.mem_primeFactors.mpr ⟨hp_prime i, hd3, by positivity⟩, hge5⟩
              simp only [hm, ↓reduceIte]; omega
        rcases hr_mod3 with hmod1 | hmod2
        · -- Case r % 3 = 1, r ≥ 13
          have hr13 : 13 ≤ r := by have := hr.two_le; omega
          let C3 := (3 * r ^ 2 - 3 * r + 1) + (r - 1) * (3 ^ (r - 1).factorization 3) ^ 2
          have hle_all : ∀ i ∈ S_odd, Nat.card (Bad (Q i) (w i)) ≤
              (if p i ∈ ({3} : Finset ℕ) then C3 else 0) +
              (if p i ∈ T1 then 3 * r ^ 2 - 3 * r + 1 else 0) +
              (if p i ∈ T2 then r else 0) + (if p i ∈ T3 then 1 else 0) := by
            intro i hi
            by_cases hi3 : p i = 3
            · simp only [Finset.mem_singleton, hi3, ↓reduceIte]
              have h3 := three_pgroup_mod_one_bound hmod1 (Q i) (hi3 ▸ hQp i) hdim (w i)
              omega
            · have h5 := hle_ge5 i hi hi3; omega
          have hsum_odd : ∑ i ∈ S_odd, Nat.card (Bad (Q i) (w i)) ≤
              C3 + T1.card * (3 * r ^ 2 - 3 * r + 1) + T2.card * r + T3.card := by
            calc ∑ i ∈ S_odd, Nat.card (Bad (Q i) (w i))
                ≤ ∑ i ∈ S_odd, ((if p i ∈ ({3} : Finset ℕ) then C3 else 0) +
                    (if p i ∈ T1 then 3 * r ^ 2 - 3 * r + 1 else 0) +
                    (if p i ∈ T2 then r else 0) + (if p i ∈ T3 then 1 else 0)) := Finset.sum_le_sum hle_all
              _ = (∑ i ∈ S_odd, if p i ∈ ({3} : Finset ℕ) then C3 else 0) +
                  (∑ i ∈ S_odd, if p i ∈ T1 then 3 * r ^ 2 - 3 * r + 1 else 0) +
                  (∑ i ∈ S_odd, if p i ∈ T2 then r else 0) +
                  (∑ i ∈ S_odd, if p i ∈ T3 then 1 else 0) := by
                  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
              _ ≤ ({3} : Finset ℕ).card * C3 + T1.card * (3 * r ^ 2 - 3 * r + 1) + T2.card * r + T3.card * 1 := by
                  have s0 := sum_if_mem_le p hp_inj S_odd {3} C3
                  have s1 := sum_if_mem_le p hp_inj S_odd T1 (3 * r ^ 2 - 3 * r + 1)
                  have s2 := sum_if_mem_le p hp_inj S_odd T2 r
                  have s3 := sum_if_mem_le p hp_inj S_odd T3 1
                  omega
              _ = C3 + T1.card * (3 * r ^ 2 - 3 * r + 1) + T2.card * r + T3.card := by simp
          let M := (r - 1) * min ((r - 1 - (r - 1) / 3) * (r - 1)) (((r + 1) / 2) * (r - 1))
          apply pigeonhole_odd_vs_two n p hp_inj Q t w M
          · intro i hi2
            exact (two_pgroup_dim3_good_bound h2r (Q i) (hi2 ▸ hQp i) hdim (w i)).1
              ⟨3, Nat.prime_three, le_rfl, by omega⟩
          · rw [hcardE, pow_succ', sq]
            have h1 : min ((r - 1 - (r - 1) / 3) * (r - 1)) (((r + 1) / 2) * (r - 1)) ≤ r * r :=
              (min_le_left _ _).trans (Nat.mul_le_mul (by omega) (by omega))
            exact Nat.mul_le_mul (by omega) h1
          · exact hsum_odd.trans_lt (dim3_arith_mod1 r hodd hmod1 hr13)
        · -- Case r % 3 = 2, r ≥ 5
          have hr5 : 5 ≤ r := by have := hr.two_le; omega
          have hle_all : ∀ i ∈ S_odd, Nat.card (Bad (Q i) (w i)) ≤
              (if p i ∈ T1 then 3 * r ^ 2 - 3 * r + 1 else 0) +
              (if p i ∈ T2 then r else 0) + (if p i ∈ T3 then 1 else 0) +
              (if p i ∈ ({3} : Finset ℕ) then r else 0) := by
            intro i hi
            by_cases hi3 : p i = 3
            · simp only [Finset.mem_singleton, hi3, ↓reduceIte]
              have h3 := three_pgroup_mod_two_bound hmod2 (Q i) (hi3 ▸ hQp i) hdim (w i)
              omega
            · have h5 := hle_ge5 i hi hi3; omega
          have hsum_odd : ∑ i ∈ S_odd, Nat.card (Bad (Q i) (w i)) ≤
              T1.card * (3 * r ^ 2 - 3 * r + 1) + T2.card * r + T3.card + r := by
            calc ∑ i ∈ S_odd, Nat.card (Bad (Q i) (w i))
                ≤ ∑ i ∈ S_odd, ((if p i ∈ T1 then 3 * r ^ 2 - 3 * r + 1 else 0) +
                    (if p i ∈ T2 then r else 0) + (if p i ∈ T3 then 1 else 0) +
                    (if p i ∈ ({3} : Finset ℕ) then r else 0)) := Finset.sum_le_sum hle_all
              _ = (∑ i ∈ S_odd, if p i ∈ T1 then 3 * r ^ 2 - 3 * r + 1 else 0) +
                  (∑ i ∈ S_odd, if p i ∈ T2 then r else 0) +
                  (∑ i ∈ S_odd, if p i ∈ T3 then 1 else 0) +
                  (∑ i ∈ S_odd, if p i ∈ ({3} : Finset ℕ) then r else 0) := by
                  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
              _ ≤ T1.card * (3 * r ^ 2 - 3 * r + 1) + T2.card * r + T3.card * 1 + ({3} : Finset ℕ).card * r := by
                  have s1 := sum_if_mem_le p hp_inj S_odd T1 (3 * r ^ 2 - 3 * r + 1)
                  have s2 := sum_if_mem_le p hp_inj S_odd T2 r
                  have s3 := sum_if_mem_le p hp_inj S_odd T3 1
                  have s0 := sum_if_mem_le p hp_inj S_odd {3} r
                  omega
              _ = T1.card * (3 * r ^ 2 - 3 * r + 1) + T2.card * r + T3.card + r := by simp
          by_cases hnf : ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ∣ r - 1
          · obtain ⟨q, hqp, hq3, hqd⟩ := hnf
            have hq5 : 5 ≤ q := by
              have hne3 : q ≠ 3 := fun h => by subst h; omega
              have hne4 : q ≠ 4 := fun h => absurd (h ▸ hqp) (by decide)
              omega
            have hr11 : 11 ≤ r := by
              have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hqp).mpr (by omega)
              have h2q : 2 * q ∣ r - 1 := hcop.mul_dvd_of_dvd_of_dvd (by omega) hqd
              have hle := Nat.le_of_dvd (by omega) h2q
              omega
            let M := (r - 1) * min ((r - 1 - (r - 1) / 3) * (r - 1)) (((r + 1) / 2) * (r - 1))
            apply pigeonhole_odd_vs_two n p hp_inj Q t w M
            · intro i hi2
              exact (two_pgroup_dim3_good_bound h2r (Q i) (hi2 ▸ hQp i) hdim (w i)).1 ⟨q, hqp, hq3, hqd⟩
            · rw [hcardE, pow_succ', sq]
              have h1 : min ((r - 1 - (r - 1) / 3) * (r - 1)) (((r + 1) / 2) * (r - 1)) ≤ r * r :=
                (min_le_left _ _).trans (Nat.mul_le_mul (by omega) (by omega))
              exact Nat.mul_le_mul (by omega) h1
            · exact hsum_odd.trans_lt (dim3_arith_mod2_nonfermat r hodd hmod2 hr11)
          · push Not at hnf
            have hT1 : T1.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun q hq => by
              obtain ⟨hpf, hq5⟩ := Finset.mem_filter.mp hq
              obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hpf
              exact hnf q hqp (by omega) hqd)
            rw [hT1, zero_mul, zero_add] at hsum_odd
            let M := (r - 1) * min (2 * (r - 1)) (((r - 1) / 2) * (r - 1))
            apply pigeonhole_odd_vs_two n p hp_inj Q t w M
            · intro i hi2
              exact (two_pgroup_dim3_good_bound h2r (Q i) (hi2 ▸ hQp i) hdim (w i)).2 hnf
            · rw [hcardE, pow_succ', sq]
              have h1 : min (2 * (r - 1)) (((r - 1) / 2) * (r - 1)) ≤ r * r :=
                (min_le_right _ _).trans (Nat.mul_le_mul (by omega) (by omega))
              exact Nat.mul_le_mul (by omega) h1
            · change ∑ i ∈ S_odd, Nat.card (Bad (Q i) (w i)) < M
              have hlt := dim3_arith_mod2_fermat r hr hodd hmod2
              have hcomm : T2.card * r + T3.card + r = r + T2.card * r + T3.card := by omega
              rw [hcomm] at hsum_odd
              exact hsum_odd.trans_lt hlt

lemma solve_main_bridge (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (r : ℕ) (hr : r.Prime) (V : Subgroup G) (hV_norm : V.Normal) (hV_ne : V ≠ ⊥)
    (hV_min : ∀ W : Subgroup G, W.Normal → W ≠ ⊥ → W ≤ V → V ≤ W)
    (hV_ab : ∀ u ∈ V, ∀ v ∈ V, Commute u v) (hV_exp : ∀ u ∈ V, u ^ r = 1)
    (hV_card : Nat.card V ≤ r ^ 3)
    (n : ℕ) (p : Fin n → ℕ) (hp_inj : Function.Injective p) (hp_prime : ∀ i, (p i).Prime)
    (R : Fin n → Subgroup G) (hRp : ∀ i, IsPGroup (p i) (R i))
    (t w : Fin n → V) :
    ∃ v : V, ∀ i, p i ≠ r → ∃ c ∈ R i, ∀ u ∈ R i,
      Commute u ((t i : G) * v) → Commute (c * u * c⁻¹) (w i : G) := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let : CommGroup V :=
    { (inferInstance : Group V) with
      mul_comm := fun a b => Subtype.ext (hV_ab a.1 a.2 b.1 b.2) }
  let E := Additive V
  have hrE : ∀ y : E, r • y = 0 := fun y => Subtype.ext (by
    change ((Additive.toMul y) ^ r).1 = 1
    rw [Subgroup.coe_pow]; exact hV_exp (Additive.toMul y).1 (Additive.toMul y).2)
  have hmodE : ∀ (m : ℕ) (x : E), (m % r) • x = m • x := fun m x => by
    have h1 : m = r * (m / r) + m % r := (Nat.div_add_mod m r).symm
    conv_rhs => rw [h1, add_nsmul, mul_comm r, mul_nsmul, hrE, zero_add]
  let : Module (ZMod r) E :=
    { smul := fun c x => c.val • x
      one_smul := fun x => by change (1 : ZMod r).val • x = x; rw [ZMod.val_one]; exact one_smul ℕ x
      mul_smul := fun c d x => by
        change (c * d).val • x = c.val • (d.val • x)
        rw [← mul_smul, ZMod.val_mul]; exact hmodE (c.val * d.val) x
      smul_zero := fun c => nsmul_zero c.val
      smul_add := fun c x y => nsmul_add x y c.val
      add_smul := fun c d x => by
        change (c + d).val • x = c.val • x + d.val • x
        rw [← add_nsmul, ZMod.val_add]; exact hmodE (c.val + d.val) x
      zero_smul := fun x => by change (0 : ZMod r).val • x = 0; rw [ZMod.val_zero]; exact zero_nsmul x }
  have hcardE : Nat.card E = r ^ Module.finrank (ZMod r) E :=
    natCard_eq_pow_finrank_top (r := r) (E := E)
  have hdim_le3 : Module.finrank (ZMod r) E ≤ 3 := by
    have h1 : r ^ Module.finrank (ZMod r) E ≤ r ^ 3 := by
      rw [← hcardE]; exact hV_card
    exact (Nat.pow_le_pow_iff_right hr.one_lt).mp h1
  have hdim_pos : 0 < Module.finrank (ZMod r) E := by
    have hntV : Nontrivial V := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      apply hV_ne; rw [Subgroup.eq_bot_iff_forall]
      intro x hx; exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : V) 1)
    have hntE : Nontrivial E := hntV
    exact Module.finrank_pos
  let conjV : G → V →* V := fun g =>
    { toFun := fun x => ⟨g * x.1 * g⁻¹, hV_norm.conj_mem x.1 x.2 g⟩
      map_one' := Subtype.ext (by change g * 1 * g⁻¹ = 1; group)
      map_mul' := fun x y => Subtype.ext (by change g * (x.1 * y.1) * g⁻¹ = (g * x.1 * g⁻¹) * (g * y.1 * g⁻¹); group) }
  have hconjV_mul : ∀ g₁ g₂ x, conjV (g₁ * g₂) x = conjV g₁ (conjV g₂ x) := fun g₁ g₂ x =>
    Subtype.ext (by change (g₁ * g₂) * x.1 * (g₁ * g₂)⁻¹ = g₁ * (g₂ * x.1 * g₂⁻¹) * g₁⁻¹; group)
  have hconjV_one : ∀ x, conjV 1 x = x := fun x =>
    Subtype.ext (by change 1 * x.1 * 1⁻¹ = x.1; group)
  let act : G →* (E ≃ₗ[ZMod r] E) :=
    { toFun := fun g =>
        { toFun := fun x => Additive.ofMul (conjV g (Additive.toMul x))
          invFun := fun x => Additive.ofMul (conjV g⁻¹ (Additive.toMul x))
          left_inv := fun x => by
            change Additive.ofMul (conjV g⁻¹ (conjV g (Additive.toMul x))) = x
            rw [← hconjV_mul, inv_mul_cancel, hconjV_one]; rfl
          right_inv := fun x => by
            change Additive.ofMul (conjV g (conjV g⁻¹ (Additive.toMul x))) = x
            rw [← hconjV_mul, mul_inv_cancel, hconjV_one]; rfl
          map_add' := fun u v => by
            change Additive.ofMul (conjV g (Additive.toMul u * Additive.toMul v)) = _
            rw [map_mul]; rfl
          map_smul' := fun c x => by
            change Additive.ofMul (conjV g ((Additive.toMul x) ^ c.val)) = c.val • Additive.ofMul (conjV g (Additive.toMul x))
            rw [map_pow]; rfl }
      map_one' := by apply LinearEquiv.ext; intro x; exact congrArg Additive.ofMul (hconjV_one (Additive.toMul x))
      map_mul' := fun g₁ g₂ => by apply LinearEquiv.ext; intro x; exact congrArg Additive.ofMul (hconjV_mul g₁ g₂ (Additive.toMul x)) }
  let H : Subgroup (E ≃ₗ[ZMod r] E) := act.range
  have : Group.IsSolvable H := Group.isSolvable_of_surjective act.rangeRestrict_surjective
  have hH_irred : ∀ M : Submodule (ZMod r) E, (∀ h ∈ H, ∀ x ∈ M, h x ∈ M) → M = ⊥ ∨ M = ⊤ := by
    intro M hMinv
    let W : Subgroup G :=
      { carrier := {g | ∃ hg : g ∈ V, Additive.ofMul (⟨g, hg⟩ : V) ∈ M}
        one_mem' := ⟨V.one_mem, M.zero_mem⟩
        mul_mem' := by
          rintro a b ⟨ha, haM⟩ ⟨hb, hbM⟩
          exact ⟨V.mul_mem ha hb, M.add_mem haM hbM⟩
        inv_mem' := by
          rintro a ⟨ha, haM⟩
          exact ⟨V.inv_mem ha, M.neg_mem haM⟩ }
    have hWV : W ≤ V := fun _ hg => hg.1
    have hW_norm : W.Normal := ⟨fun a ⟨ha, haM⟩ g =>
      ⟨hV_norm.conj_mem a ha g, hMinv (act g) ⟨g, rfl⟩ _ haM⟩⟩
    by_cases hWbot : W = ⊥
    · left; rw [Submodule.eq_bot_iff]; intro x hxM
      have hmem : (Additive.toMul x).1 ∈ W := ⟨(Additive.toMul x).2, hxM⟩
      rw [hWbot, Subgroup.mem_bot] at hmem
      exact congrArg Additive.ofMul (Subtype.ext hmem)
    · right; rw [Submodule.eq_top_iff']; intro x
      have hVW : V ≤ W := hV_min W hW_norm hWbot hWV
      obtain ⟨_, hxM⟩ := hVW (Additive.toMul x).2
      exact hxM
  let Q : Fin n → Subgroup (E ≃ₗ[ZMod r] E) := fun i => (R i).map act
  have hQH : ∀ i, Q i ≤ H := fun i => by rintro _ ⟨g, _, rfl⟩; exact ⟨g, rfl⟩
  have hQp : ∀ i, IsPGroup (p i) (Q i) := fun i => (hRp i).map act
  let tE : Fin n → E := fun i => Additive.ofMul (t i)
  let wE : Fin n → E := fun i => Additive.ofMul (w i)
  have hex : ∃ vE : E, ∀ i, p i ≠ r → tE i + vE ∈ Good (Q i) (wE i) := by
    have hdim_cases : Module.finrank (ZMod r) E = 1 ∨ Module.finrank (ZMod r) E = 2 ∨ Module.finrank (ZMod r) E = 3 := by omega
    rcases hdim_cases with h1 | h2 | h3
    · exact solve_dim1 h1 n p hp_inj hp_prime Q hQp tE wE
    · exact solve_dim2 h2 n p hp_inj hp_prime Q hQp tE wE
    · exact solve_dim3 h3 H hH_irred n p hp_inj hp_prime Q hQH hQp tE wE
  obtain ⟨vE, hvE⟩ := hex
  refine ⟨Additive.toMul vE, fun i hir => ?_⟩
  obtain ⟨q, ⟨c', hc'R, rfl⟩, hgood⟩ := hvE i hir
  refine ⟨c'⁻¹, (R i).inv_mem hc'R, fun u huR hcomm => ?_⟩
  have hfix : act u (tE i + vE) = tE i + vE := by
    apply congrArg Additive.ofMul; apply Subtype.ext
    change u * ((t i : G) * (Additive.toMul vE : V).1) * u⁻¹ = (t i : G) * (Additive.toMul vE : V).1
    rw [hcomm.eq, mul_inv_cancel_right]
  have hfixw : act u (act c' (wE i)) = act c' (wE i) := hgood (act u) ⟨u, huR, rfl⟩ hfix
  have hfix_conj : act (c'⁻¹ * u * c') (wE i) = wE i := by
    rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hfixw,
      ← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  have hval : (c'⁻¹ * u * c') * (w i : G) * (c'⁻¹ * u * c')⁻¹ = (w i : G) :=
    congrArg Subtype.val (congrArg Additive.toMul hfix_conj)
  change (c'⁻¹ * u * c'⁻¹⁻¹) * (w i : G) = (w i : G) * (c'⁻¹ * u * c'⁻¹⁻¹)
  rw [inv_inv]
  calc (c'⁻¹ * u * c') * (w i : G)
      = ((c'⁻¹ * u * c') * (w i : G) * (c'⁻¹ * u * c')⁻¹) * (c'⁻¹ * u * c') := by group
    _ = (w i : G) * (c'⁻¹ * u * c') := by rw [hval]

end MainBridge

end Arxiv250521222R2H1R1H1Proof

theorem OMA.solution : OMA.R_arxiv_2505_21222_R2_H1_R1.H1 := by
  intro G _ _ _ r hr V hV_norm hV_ne hV_min hV_ab hV_exp hV_card n p hp_inj hp_prime R hRp t w
  exact Arxiv250521222R2H1R1H1Proof.solve_main_bridge G r hr V hV_norm hV_ne hV_min hV_ab hV_exp
    hV_card n p hp_inj hp_prime R hRp t w
