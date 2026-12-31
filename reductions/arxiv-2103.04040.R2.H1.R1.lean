import OMAReductions.R_arxiv_2103_04040_R2

-- Reduction arxiv-2103.04040.R2.H1.R1 of step arxiv-2103.04040.R2.H1
-- Credit: @kumagi

/-!
# A transfer obstruction for the even prime in Sambale's base conjecture

Write D for the generated subgroup and C for its centralizer. A cyclic
Sylow 2-subgroup of C/Z(C) suffices, even with no restrictions on Z(C).
In particular this works when neither 8 nor 12 divides the index of D in G.
The theorem `commuting_small` gives commuting bases outside the orders
divisible by 32 or 48. The theorem `large_element` improves this for
the unrestricted version when a Sylow group has exponent greater than two.

The central lifting argument was motivated by @dynamicwebpaige's R1.
Here the odd-order product test avoids any assumption on the kernel's
prime divisors. The normalizer calculation in `transfer_four` follows
Mathlib.GroupTheory.Transfer, using the action on four elements.
-/

namespace OMA.R_arxiv_2103_04040_R2_H1_R1

open OMA.S_arxiv_2103_04040

/-- A product test for a normal odd-order complement. Proved below. -/
def H1 : Prop :=
  ∀ (H : Type) [Group H] [Finite H], IsPNilpotent 2 H ↔
    ∀ x y : H, (¬ 2 ∣ orderOf x) → (¬ 2 ∣ orderOf y) → ¬ 2 ∣ orderOf (x*y)

/-- Residual case: no candidate is covered by the transfer criterion.
The goal asks only that products of odd-order elements stay of odd order. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    (32 ∣ Nat.card G ∨ 48 ∣ Nat.card G) →
    ((∀ (P : Sylow 2 G) (x : P), x^2 = 1) ∨ 64 ∣ Nat.card G ∨ 96 ∣ Nat.card G) →
    (∀ Δ : Finset G, Δ.card ≤ 2 → IsPGroup 2 (Subgroup.closure (Δ : Set G)) →
      let D := Subgroup.closure (Δ : Set G)
      let C := Subgroup.centralizer (Δ : Set G)
      (8 ∣ D.index ∨ 12 ∣ D.index) ∧ (8 ∣ D.relIndex C ∨ 12 ∣ D.relIndex C) ∧
        ∀ Q : Sylow 2 (C ⧸ Subgroup.center C), ¬ IsCyclic Q) →
    ∃ Δ : Finset G, Δ.card ≤ 2 ∧ IsPGroup 2 (Subgroup.closure (Δ : Set G)) ∧
      ∀ x y : Subgroup.centralizer (Δ : Set G),
        (¬ 2 ∣ orderOf x) → (¬ 2 ∣ orderOf y) → ¬ 2 ∣ orderOf (x*y)

private theorem in_complement {H : Type} [Group H] [Finite H] (N : Subgroup H) [N.Normal]
    {k : ℕ} (hi : N.index = 2 ^ k) (x : H) (hx : ¬ 2 ∣ orderOf x) : x ∈ N := by
  have h₁ := orderOf_map_dvd (QuotientGroup.mk' N) x
  have h₂ : orderOf (QuotientGroup.mk' N x) ∣ 2 ^ k := by
    rw [← hi]
    exact orderOf_dvd_natCard _
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hx).pow_left k
  exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes hc h₂ h₁))

private theorem odd_in {H : Type} [Group H] [Finite H] {N : Subgroup H}
    (hn : ¬ 2 ∣ Nat.card N) {x : H} (hx : x ∈ N) : ¬ 2 ∣ orderOf x := by
  intro h
  have hd := orderOf_dvd_natCard (⟨x,hx⟩ : N)
  rw [Subgroup.orderOf_mk] at hd
  exact hn (h.trans hd)

theorem product_test : H1 := by
  intro H _ _
  constructor
  · rintro ⟨N,hn,hc,k,hi⟩ x y hx hy
    let _ : N.Normal := hn
    exact odd_in hc (N.mul_mem (in_complement N hi x hx) (in_complement N hi y hy))
  · intro h
    let K : Subgroup H := {
      carrier := {x | ¬ 2 ∣ orderOf x}
      one_mem' := by simp
      inv_mem' := by intro x hx; change ¬ 2 ∣ orderOf x⁻¹; rwa [orderOf_inv]
      mul_mem' := fun {x y} hx hy => h x y hx hy }
    have kn : K.Normal := by
      refine ⟨fun x hx g => ?_⟩
      change ¬ 2 ∣ orderOf (g * x * g⁻¹)
      intro hd
      have he : (g * x * g⁻¹) ^ orderOf x = 1 := by
        rw [conj_pow, pow_orderOf_eq_one, mul_one, mul_inv_cancel]
      exact hx (hd.trans (orderOf_dvd_of_pow_eq_one he))
    have hcard : ¬ 2 ∣ Nat.card K := by
      intro hd
      obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 2 hd
      have he : orderOf x.val = 2 := (Subgroup.orderOf_coe x).trans hx
      exact x.property (dvd_of_eq he.symm)
    have hp : IsPGroup 2 (H ⧸ K) := by
      intro z
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective K z
      obtain ⟨k,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos x).ne'
      refine ⟨k, ?_⟩
      rw [← map_pow]
      apply (QuotientGroup.eq_one_iff _).mpr
      have hpow : (x ^ (2 ^ k)) ^ m = 1 := by rw [← pow_mul, ← he, pow_orderOf_eq_one]
      intro hd
      exact hm.not_two_dvd_nat (hd.trans (orderOf_dvd_of_pow_eq_one hpow))
    exact ⟨K,kn,hcard,hp.exists_card_eq⟩

private theorem via_transfer {H : Type} [Group H] [Finite H] (P : Sylow 2 H)
    (h : Subgroup.normalizer P ≤ Subgroup.centralizer (P : Set H)) :
    IsPNilpotent 2 H := by
  have hc := MonoidHom.ker_transferSylow_isComplement' P h
  obtain ⟨k,hk⟩ := P.isPGroup'.exists_card_eq
  refine ⟨(MonoidHom.transferSylow P h).ker, inferInstance,
    MonoidHom.not_dvd_card_ker_transferSylow P h,k,?_⟩
  rw [← hc.card_right]
  exact hk

private theorem cyclic_sylow {H : Type} [Group H] [Finite H] (P : Sylow 2 H)
    (hc : IsCyclic P) : IsPNilpotent 2 H := by
  by_cases hd : 2 ∣ Nat.card H
  · exact via_transfer P (hc.normalizer_le_centralizer ((Nat.minFac_eq_two_iff _).mpr hd))
  · exact (product_test H).mpr (fun x y _ _ h => hd (h.trans (orderOf_dvd_natCard (x*y))))

/-- Central kernels may contain elements of either parity. In the
preimage of an odd complement, every 2-element lies in the kernel,
so transfer works there. All odd-order elements lie in that preimage. -/
theorem central_lift {H L : Type} [Group H] [Group L] [Finite H] [Finite L]
    (f : H →* L) (hf : f.ker ≤ Subgroup.center H) (hl : IsPNilpotent 2 L) :
    IsPNilpotent 2 H := by
  obtain ⟨N,hn,hc,k,hi⟩ := hl
  let _ : N.Normal := hn
  let M := N.comap f
  let P : Sylow 2 M := Classical.arbitrary _
  have pc : Subgroup.normalizer P ≤ Subgroup.centralizer (P : Set M) := by
    intro x _
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    have hn' : f y.val ∈ N := y.property
    have hodd := odd_in hc hn'
    obtain ⟨r,hr⟩ := P.isPGroup'.exists_orderOf_eq_pow (⟨y,hy⟩ : P)
    have he : orderOf y.val = 2 ^ r := by
      exact (Subgroup.orderOf_coe y).trans ((Subgroup.orderOf_coe (⟨y,hy⟩ : P)).trans hr)
    have hd : orderOf (f y.val) ∣ 2 ^ r := he ▸ orderOf_map_dvd f y.val
    have hk : y.val ∈ f.ker := by
      apply MonoidHom.mem_ker.mpr
      apply orderOf_eq_one_iff.mp
      exact Nat.eq_one_of_dvd_coprimes
        ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left r) hd dvd_rfl
    exact Subtype.ext (Subgroup.mem_center_iff.mp (hf hk) x.val).symm
  have hm : IsPNilpotent 2 M := via_transfer P pc
  have mem : ∀ x : H, (¬ 2 ∣ orderOf x) → x ∈ M :=
    fun x hx => in_complement N hi (f x) (fun hd => hx (hd.trans (orderOf_map_dvd f x)))
  apply (product_test H).mpr
  intro x y hx hy
  let a : M := ⟨x,mem x hx⟩
  let b : M := ⟨y,mem y hy⟩
  have ha : ¬ 2 ∣ orderOf a := by rw [← Subgroup.orderOf_coe]; exact hx
  have hb : ¬ 2 ∣ orderOf b := by rw [← Subgroup.orderOf_coe]; exact hy
  have h := (product_test M).mp hm a b ha hb
  rw [← Subgroup.orderOf_coe] at h
  exact h

/-- The central quotient of the centralizer has order dividing the
relative index, which in turn divides the global index. The latter
uses normality inside the normalizer, not normality in G. -/
theorem index_chain {G : Type} [Group G] [Finite G] (s : Set G) :
    let D := Subgroup.closure s
    let C := Subgroup.centralizer s
    Nat.card (C ⧸ Subgroup.center C) ∣ D.relIndex C ∧ D.relIndex C ∣ D.index := by
  intro D C
  have he : C = Subgroup.centralizer (D : Set G) := (Subgroup.centralizer_closure s).symm
  have hz : D.subgroupOf C ≤ Subgroup.center C := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro y
    have hy : y.val ∈ Subgroup.centralizer (D : Set G) := he ▸ y.property
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hy x.val hx).symm
  refine ⟨Subgroup.index_dvd_of_le hz, ?_⟩
  let L := Subgroup.normalizer (D : Set G)
  have hL : C ≤ L := by rw [he]; exact Subgroup.centralizer_le_normalizer _
  let _ : (D.subgroupOf L).Normal := Subgroup.normal_subgroupOf_of_le_normalizer le_rfl
  rw [← Subgroup.relIndex_subgroupOf (H := D) hL]
  exact (Subgroup.relIndex_dvd_index_of_normal _ _).trans
    (Subgroup.relIndex_dvd_index_of_le D.le_normalizer)

theorem base_of_cyclic {G : Type} [Group G] [Finite G] (Δ : Finset G)
    (hp : IsPGroup 2 (Subgroup.closure (Δ : Set G))) :
    let C := Subgroup.centralizer (Δ : Set G)
    ∀ Q : Sylow 2 (C ⧸ Subgroup.center C), IsCyclic Q → IsPBase 2 Δ := by
  intro C Q hQ
  refine ⟨hp, central_lift (QuotientGroup.mk' (Subgroup.center C)) ?_ (cyclic_sylow Q hQ)⟩
  rw [QuotientGroup.ker_mk']

open Subgroup in
private theorem transfer_four {H : Type} [Group H] [Finite H]
    (P : Sylow 2 H) (hc : Nat.card P = 4) (h3 : ¬ 3 ∣ Nat.card H) :
    IsPNilpotent 2 H := by
  have hp : IsMulCommutative (P : Subgroup H) :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hc
  apply via_transfer P
  have key := card_dvd_of_injective _ (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
  rw [normalizerMonoidHom_ker, ← index, ← relIndex] at key
  let f : MulAut P →* Equiv.Perm P := {
    toFun := fun e => e.toEquiv
    map_one' := rfl
    map_mul' := by intros; rfl }
  have hf : Function.Injective f := by
    intro x y he
    apply DFunLike.ext
    intro z
    exact DFunLike.congr_fun he z
  have h24 : Nat.card (MulAut P) ∣ 24 := by
    have hd := card_dvd_of_injective f hf
    rw [Nat.card_perm, hc] at hd
    exact hd
  let r := (centralizer (P : Set H)).relIndex (normalizer (P : Set H))
  have hr : r ∣ 24 := key.trans h24
  have hodd : ¬ 2 ∣ r := fun h => P.not_dvd_index
    (h.trans ((relIndex_dvd_of_le_left _ P.le_centralizer).trans
      (relIndex_dvd_index_of_le P.le_normalizer)))
  have hno : ¬ 3 ∣ r := fun h => h3
    (h.trans ((relIndex_dvd_card ..).trans (card_subgroup_dvd_card _)))
  have hcop : Nat.Coprime 24 r :=
    (show Nat.Coprime (2^3*3) r from
      ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left 3).mul_left
        (Nat.prime_three.coprime_iff_not_dvd.mpr hno))
  exact relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes hcop hr dvd_rfl)

/-- The obstruction improves from divisibility by four to divisibility by
eight or twelve. In the order-four Sylow case the conjugation image is
odd and embeds into a permutation group of order 24. -/
theorem eight_or_twelve {H : Type} [Group H] [Finite H] (h : ¬ IsPNilpotent 2 H) :
    8 ∣ Nat.card H ∨ 12 ∣ Nat.card H := by
  let P : Sylow 2 H := Classical.arbitrary _
  have hnc : ¬ IsCyclic P := fun hc => h (cyclic_sylow P hc)
  obtain ⟨k,hk⟩ := P.isPGroup'.exists_card_eq
  have hpos : 2 ≤ k := by
    by_contra! he
    apply hnc
    interval_cases k
    · have hc : Nat.card P = 1 := by simpa using hk
      let _ := (Nat.card_eq_one_iff_unique.mp hc).1
      infer_instance
    · exact isCyclic_of_prime_card (by simpa using hk : Nat.card P = 2)
  by_cases h3 : 3 ∣ Nat.card H
  · have h4 : 4 ∣ Nat.card P := by rw [hk]; exact pow_dvd_pow 2 hpos
    exact Or.inr ((by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd
      (h4.trans (Subgroup.card_subgroup_dvd_card (P : Subgroup H))) h3)
  left
  have h₃ : 3 ≤ k := by
    by_contra! hlt
    have he : k = 2 := by omega
    subst k
    exact h (transfer_four P hk h3)
  have hd : 8 ∣ Nat.card P := by
    rw [hk]
    exact pow_dvd_pow 2 h₃
  exact hd.trans (Subgroup.card_subgroup_dvd_card (P : Subgroup H))

theorem base_of_index {G : Type} [Group G] [Finite G] (Δ : Finset G)
    (hp : IsPGroup 2 (Subgroup.closure (Δ : Set G)))
    (h8 : ¬ 8 ∣ (Subgroup.closure (Δ : Set G)).index)
    (h12 : ¬ 12 ∣ (Subgroup.closure (Δ : Set G)).index) : IsPBase 2 Δ := by
  let C := Subgroup.centralizer (Δ : Set G)
  refine ⟨hp,central_lift (QuotientGroup.mk' (Subgroup.center C)) ?_ ?_⟩
  · rw [QuotientGroup.ker_mk']
  by_contra h
  obtain ⟨h₁,h₂⟩ := index_chain (Δ : Set G)
  rcases eight_or_twelve h with hd|hd
  · exact h8 (hd.trans (h₁.trans h₂))
  · exact h12 (hd.trans (h₁.trans h₂))

/-- A subgroup of order four has a generating pair, including the
elementary abelian case. -/
private theorem pair_four {G : Type} [Group G] [Finite G]
    (hd : 4 ∣ Nat.card G) :
    ∃ Δ : Finset G, Δ.card ≤ 2 ∧ Nat.card (Subgroup.closure (Δ : Set G)) = 4 := by
  classical
  obtain ⟨K,hK⟩ := Sylow.exists_subgroup_card_pow_prime 2 (n := 2) hd
  let _ := Fintype.ofFinite G
  let V := (K : Set G).toFinset
  have hv : V.card = 4 := by
    rw [show V = (K : Set G).toFinset from rfl, Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact hK
  obtain ⟨x,hx,hx1⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({1} : Finset G).card < V.card by simp [hv])
  obtain ⟨y,hy,hyx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({x,1} : Finset G).card < V.card by
      have := Finset.card_insert_le x ({1} : Finset G)
      simp only [Finset.card_singleton] at this
      omega)
  let Δ : Finset G := {x,y}
  let D := Subgroup.closure (Δ : Set G)
  have hdk : D ≤ K := by
    unfold D
    rw [Subgroup.closure_le]
    intro z hz
    simp only [Δ,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact Set.mem_toFinset.mp hx
    · exact Set.mem_toFinset.mp hy
  have ht : ({y,x,1} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem hyx, Finset.card_insert_of_notMem hx1, Finset.card_singleton]
  have hlo : 3 ≤ Nat.card D := by
    have hs : ({y,x,1} : Finset G) ⊆ (D : Set G).toFinset := by
      have h1 : x ∈ D := Subgroup.subset_closure (by simp [Δ])
      have h2 : y ∈ D := Subgroup.subset_closure (by simp [Δ])
      intro z hz
      apply Set.mem_toFinset.mpr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact h2
      · exact h1
      · exact D.one_mem
    have := Finset.card_le_card hs
    rw [ht, Set.toFinset_card, ← Nat.card_eq_fintype_card] at this
    exact this
  have hd4 := Subgroup.card_dvd_of_le hdk
  rw [hK] at hd4
  refine ⟨Δ, by simpa [Δ] using Finset.card_insert_le x ({y} : Finset G), ?_⟩
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd4
  change Nat.card D = 4
  rw [he] at hlo ⊢
  have hk2 : k = 2 := by
    by_contra h
    have hlt : k < 2 := by omega
    have hu := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show k ≤ 1 by omega)
    omega
  rw [hk2]
  decide

/-- All finite groups outside these two divisibility classes admit a
2-base of size at most two. -/
theorem commuting_small {G : Type} [Group G] [Finite G]
    (h32 : ¬ 32 ∣ Nat.card G) (h48 : ¬ 48 ∣ Nat.card G) :
    ∃ Δ : Finset G, Δ.card ≤ 2 ∧ IsMulCommutative (Subgroup.closure (Δ : Set G)) ∧ IsPBase 2 Δ := by
  by_cases hd : 4 ∣ Nat.card G
  · obtain ⟨Δ,hc,he⟩ := pair_four hd
    refine ⟨Δ,hc,IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) he,
      base_of_index Δ (IsPGroup.of_card (n := 2) he) ?_ ?_⟩
    · intro h
      apply h32
      rw [← (Subgroup.closure (Δ : Set G)).index_mul_card, he]
      exact Nat.mul_dvd_mul h (dvd_refl 4)
    · intro h
      apply h48
      rw [← (Subgroup.closure (Δ : Set G)).index_mul_card, he]
      exact Nat.mul_dvd_mul h (dvd_refl 4)
  · refine ⟨∅,by simp,?_,base_of_index ∅ ?_ ?_ ?_⟩
    · rw [show Subgroup.closure ((∅ : Finset G) : Set G) = ⊥ by simp]
      infer_instance
    · rw [show Subgroup.closure ((∅ : Finset G) : Set G) = ⊥ by simp]
      exact IsPGroup.of_bot
    · intro h
      exact hd ((by decide : 4 ∣ 8).trans (h.trans (Subgroup.index_dvd_card _)))
    · intro h
      exact hd ((by decide : 4 ∣ 12).trans (h.trans (Subgroup.index_dvd_card _)))

/-- If the Sylow group contains an element whose square is nontrivial,
extend its cyclic subgroup by one generator unless it is already Sylow.
This improves the two divisibility thresholds by another factor of two. -/
theorem large_element {G : Type} [Group G] [Finite G] (P : Sylow 2 G)
    (x : P) (hx : x^2 ≠ 1) (h64 : ¬ 64 ∣ Nat.card G) (h96 : ¬ 96 ∣ Nat.card G) :
    ∃ Δ : Finset G, Δ.card ≤ 2 ∧ IsPBase 2 Δ := by
  classical
  have hxP : Subgroup.zpowers x.val ≤ (P : Subgroup G) := Subgroup.zpowers_le.mpr x.property
  by_cases he : (P : Subgroup G) ≤ Subgroup.zpowers x.val
  · have hc : IsCyclic P := (P.toSubgroup.isCyclic_iff_exists_zpowers_eq_top).mpr
      ⟨x.val,le_antisymm hxP he⟩
    refine ⟨∅,by simp,?_,?_⟩
    · rw [show Subgroup.closure ((∅ : Finset G) : Set G) = ⊥ by simp]
      exact IsPGroup.of_bot
    · exact central_lift (Subgroup.centralizer ((∅ : Finset G) : Set G)).subtype
        (by rw [Subgroup.ker_subtype]; exact bot_le) (cyclic_sylow P hc)
  obtain ⟨y,hy,hyx⟩ : ∃ y ∈ (P : Subgroup G), y ∉ Subgroup.zpowers x.val := by
    by_contra! hn
    exact he (fun _ hy => hn _ hy)
  let Δ : Finset G := {x.val,y}
  let D := Subgroup.closure (Δ : Set G)
  have hd : D ≤ (P : Subgroup G) := by
    unfold D
    rw [Subgroup.closure_le]
    intro z hz
    simp only [Δ,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact x.property
    · exact hy
  have hlt : Nat.card (Subgroup.zpowers x.val) < Nat.card D := by
    have hxD : x.val ∈ D := Subgroup.subset_closure (by simp [Δ])
    have hyD : y ∈ D := Subgroup.subset_closure (by simp [Δ])
    exact Set.ncard_lt_ncard (s := (Subgroup.zpowers x.val : Set G)) (t := (D : Set G))
      ⟨Subgroup.zpowers_le.mpr hxD,fun h => hyx (h hyD)⟩
  rw [Nat.card_zpowers,Subgroup.orderOf_coe] at hlt
  have hp : IsPGroup 2 D := P.isPGroup'.to_le hd
  obtain ⟨k,hk⟩ := P.isPGroup'.exists_orderOf_eq_pow x
  obtain ⟨j,hj⟩ := hp.exists_card_eq
  have hk2 : 2 ≤ k := by
    by_contra! h
    apply hx
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [hk]
    exact pow_dvd_pow 2 (by omega : k ≤ 1)
  have hj3 : 3 ≤ j := by
    rw [hk,hj] at hlt
    have hkj : k < j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    omega
  have h8 : 8 ∣ Nat.card D := by rw [hj]; exact pow_dvd_pow 2 hj3
  refine ⟨Δ,by simpa [Δ] using Finset.card_insert_le x.val ({y} : Finset G),
    base_of_index Δ hp ?_ ?_⟩
  · intro h
    exact h64 (D.index_mul_card ▸ (Nat.mul_dvd_mul h h8) : 64 ∣ Nat.card G)
  · intro h
    exact h96 (D.index_mul_card ▸ (Nat.mul_dvd_mul h h8) : 96 ∣ Nat.card G)

theorem necessary (h : OMA.R_arxiv_2103_04040_R2.H1) : H2 := by
  intro G _ _ _ _ _
  obtain ⟨Δ,hc,hp,hn⟩ := h G 2 (by decide) Nat.prime_two
  exact ⟨Δ,hc,hp,(product_test _).mp hn⟩

theorem main : H1 → H2 → OMA.R_arxiv_2103_04040_R2.H1 := by
  intro h1 h2 G _ _ p he hp
  have hpe : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.dvd_of_mod_eq_zero he) |>.symm
  subst p
  by_contra h
  apply h
  obtain ⟨Δ,hc,hp,ho⟩ := h2 G (by
    by_contra! hbad
    obtain ⟨Δ,hc,_,hb⟩ := commuting_small (G := G) hbad.1 hbad.2
    exact h ⟨Δ,hc,hb⟩) (by
    by_cases hbig : 64 ∣ Nat.card G ∨ 96 ∣ Nat.card G
    · exact Or.inr hbig
    left
    intro P x
    by_contra hx
    exact h (large_element P x hx (fun h => hbig (.inl h)) (fun h => hbig (.inr h)))) (by
    intro S hS hpS D C
    have hnc : ∀ Q : Sylow 2 (C ⧸ Subgroup.center C), ¬ IsCyclic Q :=
      fun Q hQ => h ⟨S,hS,base_of_cyclic S hpS Q hQ⟩
    have hbad : ¬ IsPNilpotent 2 (C ⧸ Subgroup.center C) := by
      intro hn
      apply h
      refine ⟨S,hS,hpS,central_lift (QuotientGroup.mk' (Subgroup.center C)) ?_ hn⟩
      rw [QuotientGroup.ker_mk']
    obtain ⟨h₁,h₂⟩ := index_chain (S : Set G)
    rcases eight_or_twelve hbad with hd | hd
    · exact ⟨Or.inl ((hd.trans h₁).trans h₂), Or.inl (hd.trans h₁), hnc⟩
    · exact ⟨Or.inr ((hd.trans h₁).trans h₂), Or.inr (hd.trans h₁), hnc⟩)
  exact ⟨Δ,hc,hp,(h1 _).mpr ho⟩

end OMA.R_arxiv_2103_04040_R2_H1_R1
