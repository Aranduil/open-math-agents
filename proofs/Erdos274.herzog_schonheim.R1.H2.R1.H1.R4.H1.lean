import OMAReductions.R_Erdos274_herzog_schonheim_R1_H2_R1_H1_R4
import Mathlib

-- Credit: @Qwert-ly

/-!
Restrict the cover first at index three and then at relative index three.
A second restriction at a prime forces too many large indices.
-/

open scoped Pointwise BigOperators
open Finset

namespace HSCover

private def mass (A : Finset ℕ) : ℚ := ∑ x ∈ A, (x : ℚ)⁻¹

private theorem cap (A : Finset ℕ) (m : ℕ) (w : ℕ → ℚ) (c : ℚ) (B : List ℕ)
    (hm : A.card ≤ m) (hc : 0 ≤ c) (hn : B.Nodup)
    (hout : ∀ x ∈ A, x ∉ B → w x ≤ c) :
    ∑ x ∈ A, w x ≤ m * c + (B.map fun x => max (w x - c) 0).sum := by
  let f (x : ℕ) := max (w x - c) 0
  have hsub : ∑ x ∈ A, f x ≤ ∑ x ∈ B.toFinset, f x := by
    calc
      _ = ∑ x ∈ A ∩ B.toFinset, f x := by
        symm
        apply sum_subset inter_subset_left
        intro x hx h
        have h' : x ∉ B := fun he => h (mem_inter.mpr ⟨hx,List.mem_toFinset.mpr he⟩)
        exact max_eq_right (sub_nonpos.mpr (hout x hx h'))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right
        (fun _ _ _ => le_max_right _ _)
  rw [List.sum_toFinset f hn] at hsub
  calc
    _ ≤ ∑ x ∈ A, (c + f x) := sum_le_sum fun x _ => by
      have h : w x - c ≤ f x := le_max_left _ _
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hc) hsub

private theorem reciprocalCap (A : Finset ℕ) (m D : ℕ) (B : List ℕ) (R : ℕ → Prop)
    (hm : A.card ≤ m) (hd : 0 < D) (hn : B.Nodup)
    (hr : ∀ x ∈ A, R x) (hB : ∀ i : Fin D, R i.val → i.val ∈ B) :
    mass A ≤ (m : ℚ) * (D : ℚ)⁻¹ +
      (B.map fun (x : ℕ) => max ((x : ℚ)⁻¹ - (D : ℚ)⁻¹) 0).sum := by
  apply cap A m (fun x => (x : ℚ)⁻¹) ((D : ℚ)⁻¹) B hm (by positivity) hn
  intro x hx hn'
  have : D ≤ x := le_of_not_gt fun h => hn' (hB ⟨x,h⟩ (hr x hx))
  exact inv_anti₀ (by positivity) (by exact_mod_cast this)

private abbrev threeOK (x : ℕ) : Prop :=
  3 ≤ x ∧ 3 ∣ x ∧ x ≠ 15 ∧ x ≠ 21 ∧ x ≠ 33 ∧ x ≠ 39 ∧ x ≠ 51 ∧ x ≠ 57


private theorem forceNine (A : Finset ℕ) (hm : A.card ≤ 18) (hs : mass A = 1)
    (hr : ∀ x ∈ A, threeOK x ∧ x ≠ 69) : 9 ∈ A := by
  by_contra hn
  have h := reciprocalCap A 18 78 [3,6,12,18,24,27,30,36,42,45,48,54,60,63,66,72,75]
    (fun x => threeOK x ∧ x ≠ 9 ∧ x ≠ 69)
    hm (by decide) (by decide) (fun x hx =>
      ⟨(hr x hx).1, ne_of_mem_of_not_mem hx hn, (hr x hx).2⟩) (by decide +kernel)
  exact (h.trans_lt (show _ < (1 : ℚ) by decide +kernel)).ne hs

private theorem smallCount (A T : Finset ℕ) (hm : A.card ≤ 18) (hs : mass A = 1)
    (hr : ∀ x ∈ A, threeOK x) (ht : T ⊆ A)
    (hd : (∀ x ∈ T, 45 ∣ x) ∨ (∀ x ∈ T, 63 ∣ x)) : T.card ≤ 6 := by
  by_contra! h
  obtain ⟨U, hu, hc⟩ := exists_subset_card_eq (show 7 ≤ T.card by omega)
  have hsub := hu.trans ht
  have hrest := card_sdiff_add_card_eq_card hsub
  have h1 := reciprocalCap (A \ U) 11 45 [3,6,9,12,18,24,27,30,36,42] threeOK
    (by omega) (by decide) (by decide) (fun x hx => hr x (mem_sdiff.mp hx).1)
    (by decide +kernel)
  have h2 : mass U ≤ 3 / 50 := by
    rcases hd with hd | hd
    · refine (reciprocalCap U 7 315 [45,90,135,180,225,270] (fun x => 3 ≤ x ∧ 45 ∣ x)
        hc.le (by decide) (by decide) (fun x hx => ⟨(hr x (hsub hx)).1, hd x (hu hx)⟩)
        (by decide +kernel)).trans ?_
      decide +kernel
    · refine (reciprocalCap U 7 441 [63,126,189,252,315,378] (fun x => 3 ≤ x ∧ 63 ∣ x)
        hc.le (by decide) (by decide) (fun x hx => ⟨(hr x (hsub hx)).1, hd x (hu hx)⟩)
        (by decide +kernel)).trans ?_
      decide +kernel
  have he : mass (A \ U) + mass U = mass A := sum_sdiff hsub
  have hl : mass (A \ U) + mass U < 1 := (add_le_add h1 h2).trans_lt (by decide +kernel)
  exact hl.ne (he.trans hs)

private abbrev good (x : ℕ) := 9 ∣ x ∧ x ≠ 45 ∧ x ≠ 63

private theorem tooFew (A S : Finset ℕ) (hm : A.card ≤ 18) (hs : mass A = 1)
    (hr : ∀ x ∈ A, threeOK x) (ht : S ⊆ A) (h9 : 9 ∈ S) (h3 : 3 ∈ A)
    (hg : ∀ x ∈ S, good x) (hl : 1 / 3 ≤ mass S) : False := by
  have hmS : 14 ≤ S.card := by
    by_contra! h
    have hu := reciprocalCap S 13 135 [9,18,27,36,54,72,81,90,99,108,117,126]
      (fun x => 3 ≤ x ∧ good x) (by omega) (by decide) (by decide)
      (fun x hx => ⟨(hr x (ht hx)).1, hg x hx⟩) (by decide +kernel)
    exact (hu.trans_lt (show _ < (1 / 3 : ℚ) by decide +kernel)).not_ge hl
  have hc := card_sdiff_add_card_eq_card ht
  have hpos : 0 < (A \ S).card :=
    card_pos.mpr ⟨3, mem_sdiff.mpr ⟨h3, fun h => (by decide : ¬ 9 ∣ 3) (hg 3 h).1⟩⟩
  have hu := reciprocalCap S 17 171 [9,18,27,36,54,72,81,90,99,108,117,126,135,144,153,162]
    (fun x => 3 ≤ x ∧ good x) (by omega) (by decide) (by decide)
    (fun x hx => ⟨(hr x (ht hx)).1, hg x hx⟩) (by decide +kernel)
  have hv := reciprocalCap (A \ S) 4 18 [3,6,12] (fun x => threeOK x ∧ x ≠ 9)
    (by omega) (by decide) (by decide) (fun x hx =>
      ⟨hr x (mem_sdiff.mp hx).1, ne_of_mem_of_not_mem h9 (mem_sdiff.mp hx).2 |>.symm⟩)
    (by decide +kernel)
  have he : mass (A \ S) + mass S = mass A := sum_sdiff ht
  have hl' : mass (A \ S) + mass S < 1 := (add_le_add hv hu).trans_lt (by decide +kernel)
  exact hl'.ne (he.trans hs)

private def sparse (A : Finset ℕ) : Prop :=
  ∀ T ⊆ A, ((∀ x ∈ T, 45 ∣ x) ∨ (∀ x ∈ T, 63 ∣ x)) → T.card ≤ 6

private theorem primeFiber {ι : Type} (F : Finset ι) (e n : ι → ℕ)
    (A : Finset ℕ) (hA : sparse A) (hi : Function.Injective n) (hn : ∀ i, n i ∈ A)
    (p : ℕ) (hp : p = 5 ∨ p = 7)
    (hpos : ∀ i ∈ F, 0 < e i) (hd : ∀ i ∈ F, p ∣ e i)
    (hscale : ∀ i ∈ F, n i = 9 * e i ∨ n i = 18 * e i ∨ n i = 36 * e i)
    (hs : ∑ i ∈ F, (e i : ℚ)⁻¹ = 1) : False := by
  classical
  have hm : F.card ≤ 6 := by
    rw [← card_image_of_injective F hi]
    apply hA _ (fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hn i)
    rcases hp with rfl | rfl
    · left
      intro x hx
      obtain ⟨i, h, rfl⟩ := mem_image.mp hx
      have := hd i h
      have := hscale i h
      omega
    · right
      intro x hx
      obtain ⟨i, h, rfl⟩ := mem_image.mp hx
      have := hd i h
      have := hscale i h
      omega
  let U := F.filter (fun i => e i = p)
  have hu : U ⊆ F := filter_subset _ _
  have hc : U.card ≤ 3 := by
    have hsub : U.image n ⊆ ({9*p,18*p,36*p} : Finset ℕ) := by
      intro x hx
      obtain ⟨i, h, rfl⟩ := mem_image.mp hx
      obtain ⟨hf, he⟩ := mem_filter.mp h
      simp only [mem_insert, mem_singleton, ← he]
      exact hscale i hf
    rw [← card_image_of_injective U hi]
    refine (card_le_card hsub).trans ?_
    rcases hp with rfl | rfl <;> decide
  have h1 := sum_le_card_nsmul U (fun i => (e i : ℚ)⁻¹) ((5 : ℚ)⁻¹)
    (fun i h => inv_anti₀ (by norm_num) (by
      have he := (mem_filter.mp h).2
      exact_mod_cast (show 5 ≤ e i by omega)))
  have h2 := sum_le_card_nsmul (F \ U) (fun i => (e i : ℚ)⁻¹) ((10 : ℚ)⁻¹) (by
    intro i h
    obtain ⟨hf, hn'⟩ := mem_sdiff.mp h
    have he : e i ≠ p := fun he => hn' (mem_filter.mpr ⟨hf, he⟩)
    have := hpos i hf
    have := hd i hf
    apply inv_anti₀ (by norm_num)
    exact_mod_cast (show 10 ≤ e i by rcases hp with rfl | rfl <;> omega))
  have h := add_le_add h2 h1
  rw [sum_sdiff hu, hs, nsmul_eq_mul, nsmul_eq_mul] at h
  have h3 : ((F \ U).card : ℚ) + U.card ≤ 6 := by
    exact_mod_cast (card_sdiff_add_card_eq_card hu).le.trans hm
  have h4 : (U.card : ℚ) ≤ 3 := by exact_mod_cast hc
  linarith

private theorem secondRestriction {G ι : Type} [Group G] [Finite G] [Fintype ι]
    (Q : Erdos274.Group.ExactCovering G ι) (n : ι → ℕ) (A : Finset ℕ)
    (hA : sparse A) (hi : Function.Injective n) (hn : ∀ i, n i ∈ A)
    (hfac : ∀ j, n j = 3 * (Q.parts j).index ∨ n j = 6 * (Q.parts j).index)
    (b i : ι) (hb : (Q.parts b).index = 3)
    (p : ℕ) (hp : p = 5 ∨ p = 7) (hx : n i = 9 * p) : False := by
  have hne : i ≠ b := by
    intro h
    subst i
    have := hfac b
    omega
  obtain ⟨F,e,hiF,_,hscale,hpos,hcop,hs⟩ :=
    OMA.R_Erdos274_herzog_schonheim_R1_H2_R1.core_fiber_cert_of_ne Q b i hb hne
  have he : e i = p := by
    have := hscale i hiF
    have := hfac i
    omega
  have prime : p.Prime := by rcases hp with rfl | rfl <;> decide
  have hd (j) (hj : j ∈ F) : p ∣ e j := by
    by_cases h : i = j
    · rw [← h, he]
    by_contra h'
    apply hcop i hiF j hj h
    rw [he]
    exact prime.coprime_iff_not_dvd.mpr h'
  refine primeFiber F e n A hA hi hn p hp hpos hd ?_ hs
  intro j hj
  have := hfac j
  have := hscale j hj
  omega

section
variable {G ι : Type} [Group G] [Finite G] [Fintype ι]

-- The core and pullback calculations follow the parent reduction.
/-- The action on the three left cosets has the core as its kernel. -/
private theorem core_index_dvd_six (H : Subgroup G) (hH : H.index = 3) :
    H.normalCore.index ∣ 6 := by
  have hperm : Nat.card (Equiv.Perm (G ⧸ H)) = 6 := by
    rw [Nat.card_perm, ← H.index_eq_card, hH]
    decide
  rw [H.normalCore_eq_ker, Subgroup.index_ker, ← hperm]
  exact Subgroup.card_subgroup_dvd_card (MulAction.toPermHom G (G ⧸ H)).range

private theorem core_relIndex_mul_join_index (K N : Subgroup G) [N.Normal] :
    K.relIndex N * (K ⊔ N).index = K.index := by
  have hJ := Subgroup.relIndex_mul_index (le_sup_right : N ≤ K ⊔ N)
  rw [Subgroup.relIndex_sup_right K N] at hJ
  have hKN := Subgroup.relIndex_mul_index (inf_le_right : K ⊓ N ≤ N)
  rw [Subgroup.inf_relIndex_right] at hKN
  have hNK := Subgroup.relIndex_mul_index (inf_le_left : K ⊓ N ≤ K)
  rw [Subgroup.inf_relIndex_left] at hNK
  apply Nat.eq_of_mul_eq_mul_left (show 0 < N.relIndex K from Nat.card_pos)
  calc
    N.relIndex K * (K.relIndex N * (K ⊔ N).index) =
        K.relIndex N * (N.relIndex K * (K ⊔ N).index) := by ac_rfl
    _ = (K ⊓ N).index := by rw [hJ, hKN]
    _ = N.relIndex K * K.index := hNK.symm

omit [Finite G] in
/-- If the join with the anchor core had index one or two, its cosets would
meet every anchor coset. Since the core is contained in the anchor, an
intersection would already meet the original second cell. -/
private theorem core_join_index_not_dvd_two (H K : Subgroup G) (hH : H.index = 3)
    (a b : G) (hd : Disjoint (a • (H : Set G)) (b • (K : Set G))) :
    ¬ (K ⊔ H.normalCore).index ∣ 2 := by
  let N := H.normalCore
  let T := K ⊔ N
  intro hT
  let : T.Normal := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hT with h | h
    · exact Subgroup.normal_of_index_eq_one h
    · exact Subgroup.normal_of_index_eq_two h
  have hleft : (H ⊔ T).index ∣ 3 := hH ▸ Subgroup.index_dvd_of_le le_sup_left
  have hright : (H ⊔ T).index ∣ 2 :=
    (Subgroup.index_dvd_of_le le_sup_right).trans hT
  have htop : H ⊔ T = ⊤ := Subgroup.index_eq_one.mp <|
    Nat.eq_one_of_dvd_one (Nat.dvd_gcd hleft hright)
  have hmem : a⁻¹ * b ∈ H ⊔ T := htop ▸ Subgroup.mem_top _
  obtain ⟨u, hu, w, hw, huw⟩ := Subgroup.mem_sup_of_normal_right.mp hmem
  have hw' : w ∈ N ⊔ K := by
    rw [sup_comm]
    exact hw
  obtain ⟨n, hn, v, hv, hnv⟩ := Subgroup.mem_sup_of_normal_left.mp hw'
  have he : (a * (u * n)) * v = b := by
    rw [mul_assoc a, mul_assoc u, hnv, huw, mul_inv_cancel_left]
  have hv' : b * v⁻¹ = a * (u * n) := by
    rw [← he, mul_inv_cancel_right]
  exact Set.disjoint_left.mp hd
    (mem_leftCoset a (H.mul_mem hu (H.normalCore_le hn)))
    (hv' ▸ mem_leftCoset b (K.inv_mem hv))

/-- The drop factor in an index-three core fiber is three or six for every
cell other than the anchor. The identity is independent of the chosen fiber. -/
private theorem core_index_factor (P : Erdos274.Group.ExactCovering G ι) (anchor : ι)
    (hanchor : (P.parts anchor).index = 3) (i : ι) (hi : i ≠ anchor) :
    let d := (P.parts i ⊔ (P.parts anchor).normalCore).index
    (d = 3 ∨ d = 6) ∧
      (P.parts i).relIndex (P.parts anchor).normalCore * d = (P.parts i).index := by
  let H := P.parts anchor
  let K := P.parts i
  let d := (K ⊔ H.normalCore).index
  have hd : d ∣ 6 :=
    (Subgroup.index_dvd_of_le (le_sup_right : H.normalCore ≤ K ⊔ H.normalCore)).trans
      (core_index_dvd_six H hanchor)
  have hbad : ¬ d ∣ 2 :=
    core_join_index_not_dvd_two H K hanchor (P.reps anchor) (P.reps i)
      (P.disjoint (Set.mem_univ _) (Set.mem_univ _) hi.symm)
  have hsmall : ∀ n : Fin 7, n.val ∣ 6 → ¬ n.val ∣ 2 → n.val = 3 ∨ n.val = 6 := by
    decide
  exact ⟨hsmall ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hbad,
    core_relIndex_mul_join_index K H.normalCore⟩

private lemma core_ncard_smul_coset {G : Type*} [Group G] [Finite G] (g : G) (H : Subgroup G) :
    (g • (H : Set G)).ncard = Nat.card H := by
  have h1 : (g • (H : Set G)).ncard = (H : Set G).ncard := by simp
  rw [h1, ← Nat.card_coe_set_eq]
  rfl

/-- Two disjoint left cosets have noncoprime subgroup indices. -/
private theorem core_not_coprime_of_disjoint (H K : Subgroup G) {a b : G}
    (hd : Disjoint (a • (H : Set G)) (b • (K : Set G))) :
    ¬ H.index.Coprime K.index := by
  classical
  intro hcop
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  let : Fintype (G ⧸ K) := Fintype.ofFinite _
  let : Fintype (G ⧸ (H ⊓ K)) := Fintype.ofFinite _
  let f (q : G ⧸ (H ⊓ K)) : (G ⧸ H) × (G ⧸ K) :=
    (Subgroup.quotientMapOfLE inf_le_left q, Subgroup.quotientMapOfLE inf_le_right q)
  have hinj : Function.Injective f := by
    refine Quotient.ind₂' ?_
    intro x y he
    have hH := congrArg Prod.fst he
    have hK := congrArg Prod.snd he
    simp only [f, Subgroup.quotientMapOfLE_apply_mk, QuotientGroup.eq] at hH hK
    exact QuotientGroup.eq.mpr ⟨hH, hK⟩
  have hmiss : ((QuotientGroup.mk a : G ⧸ H), (QuotientGroup.mk b : G ⧸ K)) ∉
      Set.range f := by
    rintro ⟨q, he⟩
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    have hH := (congrArg Prod.fst he).symm
    have hK := (congrArg Prod.snd he).symm
    simp only [f, Subgroup.quotientMapOfLE_apply_mk, QuotientGroup.eq] at hH hK
    exact Set.disjoint_left.mp hd ((mem_leftCoset_iff a).mpr hH) ((mem_leftCoset_iff b).mpr hK)
  have hlt : (H ⊓ K).index < H.index * K.index := by
    simpa only [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Fintype.card_prod] using
      Fintype.card_lt_of_injective_of_notMem f hinj hmiss
  have hdiv : H.index * K.index ∣ (H ⊓ K).index := by
    rw [← hcop.lcm_eq_mul]
    exact Nat.lcm_dvd (Subgroup.index_dvd_of_le inf_le_left) (Subgroup.index_dvd_of_le inf_le_right)
  exact (not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hdiv)) hlt

private def cell (P : Erdos274.Group.ExactCovering G ι) (j : ι) : Set G :=
  P.reps j • (P.parts j : Set G)

omit [Finite G] in
private theorem pullCover (P : Erdos274.Group.ExactCovering G ι) (N : Subgroup G)
    (a : G) (F : Finset ι) (hF : ∀ j, j ∈ F ↔ ((a • (N : Set G)) ∩ cell P j).Nonempty) :
    ∃ Q : Erdos274.Group.ExactCovering N F,
      ∀ j : F, (Q.parts j).index = (P.parts j.val).relIndex N := by
  classical
  let g (j : F) : G := Classical.choose ((hF j.val).mp j.property)
  have hg (j : F) : g j ∈ a • (N : Set G) ∧ g j ∈ cell P j.val :=
    Classical.choose_spec ((hF j.val).mp j.property)
  let reps (j : F) : N := ⟨a⁻¹ * g j, (mem_leftCoset_iff a).mp (hg j).1⟩
  let parts (j : F) := (P.parts j.val).subgroupOf N
  have hpull (j : F) (n : N) :
      n ∈ reps j • (parts j : Set N) ↔ a * (n : G) ∈ cell P j.val := by
    have hc : cell P j.val = g j • (P.parts j.val : Set G) :=
      (leftCoset_eq_iff _).mpr ((mem_leftCoset_iff _).mp (hg j).2)
    rw [hc]
    simp only [mem_leftCoset_iff]
    change (a⁻¹ * g j)⁻¹ * (n : G) ∈ P.parts j.val ↔
      (g j)⁻¹ * (a * (n : G)) ∈ P.parts j.val
    simp [mul_assoc]
  let Q : Erdos274.Group.ExactCovering N F :=
    { parts := parts
      reps := reps
      nonempty j := ⟨1, (parts j).one_mem⟩
      disjoint := by
        intro i _ j _ hij
        have hd := P.disjoint (Set.mem_univ i.val) (Set.mem_univ j.val)
          (fun h => hij (Subtype.ext h))
        exact Set.disjoint_left.mpr fun n hi hj => Set.disjoint_left.mp hd
          ((hpull i n).mp hi) ((hpull j n).mp hj)
      covers := by
        apply Set.eq_univ_of_forall
        intro n
        have hn : a * (n : G) ∈ ⋃ j, cell P j := P.covers ▸ Set.mem_univ _
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hn
        let k : F := ⟨j, (hF j).mpr ⟨a * (n : G), mem_leftCoset a n.property, hj⟩⟩
        exact Set.mem_iUnion.mpr ⟨k, (hpull k n).mpr hj⟩ }
  exact ⟨Q, fun _ => rfl⟩

private theorem localGood (P : Erdos274.Group.ExactCovering G ι)
    (A : Finset ℕ) (hA : sparse A) (hi : Function.Injective fun i => (P.parts i).index)
    (hn : ∀ i, (P.parts i).index ∈ A) (anchor marked : ι)
    (hanchor : (P.parts anchor).index = 3) (hmark : (P.parts marked).index = 9)
    (a : G) (haM : a ∈ cell P marked) (i : ι)
    (hiM : ((a • ((P.parts anchor).normalCore : Set G)) ∩ cell P i).Nonempty) :
    good (P.parts i).index := by
  classical
  have hne : marked ≠ anchor := by intro h; subst marked; omega
  let N := (P.parts anchor).normalCore
  let F := univ.filter fun j => ((a • (N : Set G)) ∩ cell P j).Nonempty
  have hF (j : ι) : j ∈ F ↔ ((a • (N : Set G)) ∩ cell P j).Nonempty := by simp [F]
  have haN : a ∈ a • (N : Set G) := mem_own_leftCoset N.toSubmonoid a
  have hmarkedF := (hF marked).mpr ⟨a, haN, haM⟩
  have hanchorF : anchor ∉ F := by
    intro h
    obtain ⟨z, hzN, hzA⟩ := (hF anchor).mp h
    have hn : a⁻¹ * z ∈ N := (mem_leftCoset_iff a).mp hzN
    have hz : (P.reps anchor)⁻¹ * z ∈ P.parts anchor :=
      (mem_leftCoset_iff (P.reps anchor)).mp hzA
    have haA : a ∈ cell P anchor := by
      apply (mem_leftCoset_iff (P.reps anchor)).mpr
      simpa [mul_assoc] using (P.parts anchor).mul_mem hz
        ((P.parts anchor).inv_mem ((P.parts anchor).normalCore_le hn))
    exact Set.disjoint_left.mp
      (P.disjoint (Set.mem_univ marked) (Set.mem_univ anchor) hne) haM haA
  obtain ⟨Q, hQ⟩ := pullCover P N a F hF
  let n := fun j : F => (P.parts j.val).index
  have hfac (j : F) : n j = 3 * (Q.parts j).index ∨ n j = 6 * (Q.parts j).index := by
    have hj : j.val ≠ anchor := fun h => hanchorF (h ▸ j.property)
    obtain ⟨hd, he⟩ := core_index_factor P anchor hanchor j.val hj
    rw [hQ]
    unfold n
    rcases hd with hd | hd
    · left
      rw [hd, mul_comm] at he
      exact he.symm
    · right
      rw [hd, mul_comm] at he
      exact he.symm
  let b : F := ⟨marked,hmarkedF⟩
  let t : F := ⟨i,(hF i).mpr hiM⟩
  have hb : (Q.parts b).index = 3 := by
    have h : n b = 9 := hmark
    have := hfac b
    omega
  have hdiv : 3 ∣ (Q.parts t).index := by
    by_cases h : b = t
    · rw [← h, hb]
    have hc := core_not_coprime_of_disjoint (Q.parts b) (Q.parts t)
      (Q.disjoint (Set.mem_univ _) (Set.mem_univ _) h)
    rw [hb] at hc
    exact Classical.byContradiction fun h' =>
      hc ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h')
  have ex := secondRestriction Q n A hA (hi.comp Subtype.val_injective)
    (fun j => hn j.val) hfac b t hb
  change good (n t)
  refine ⟨?_, ex 5 (Or.inl rfl), ex 7 (Or.inr rfl)⟩
  have := hfac t
  omega

private theorem cellSize (K : Subgroup G) (g : G) :
    ((g • (K : Set G)).ncard : ℚ) = Nat.card G * (K.index : ℚ)⁻¹ := by
  rw [core_ncard_smul_coset, ← div_eq_mul_inv]
  have h : (K.index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
  rw [eq_div_iff h]
  exact_mod_cast K.card_mul_index

private theorem coverBound (P : Erdos274.Group.ExactCovering G ι)
    (hi : Function.Injective fun i => (P.parts i).index) (F : Finset ι)
    (K : Subgroup G) (g : G) (hk : K.index = 3)
    (hs : g • (K : Set G) ⊆ ⋃ i : F, cell P i.val) :
    1 / 3 ≤ mass (F.image fun i => (P.parts i).index) := by
  classical
  have hd : Pairwise (fun i j : F => Disjoint (cell P i.val) (cell P j.val)) := by
    intro i j hij
    exact P.disjoint (Set.mem_univ _) (Set.mem_univ _) (fun h => hij (Subtype.ext h))
  have h := Set.ncard_le_ncard hs
  rw [Set.ncard_iUnion_of_finite (fun i => Set.toFinite _) hd, finsum_eq_sum_of_fintype] at h
  have hq : ((g • (K : Set G)).ncard : ℚ) ≤ ∑ i : F, ((cell P i.val).ncard : ℚ) := by
    exact_mod_cast h
  rw [cellSize, hk] at hq
  simp only [cell, cellSize, ← mul_sum, Nat.cast_ofNat] at hq
  unfold mass
  rw [sum_image hi.injOn, one_div]
  rw [univ_eq_attach, sum_attach F (fun i => ((P.parts i).index : ℚ)⁻¹)] at hq
  exact le_of_mul_le_mul_left hq (by exact_mod_cast (Nat.card_pos : 0 < Nat.card G))

private theorem thirdMass (P : Erdos274.Group.ExactCovering G ι)
    (A : Finset ℕ) (hA : sparse A) (hi : Function.Injective fun i => (P.parts i).index)
    (hn : ∀ i, (P.parts i).index ∈ A) (a b : ι)
    (ha : (P.parts a).index = 3) (hb : (P.parts b).index = 9) :
    ∃ S ⊆ A, 9 ∈ S ∧ (∀ x ∈ S, good x) ∧ 1 / 3 ≤ mass S := by
  classical
  let N := (P.parts a).normalCore
  let K := P.parts b ⊔ N
  have hne : b ≠ a := by intro h; subst b; omega
  have hk : K.index = 3 := by
    obtain ⟨hd,he⟩ := core_index_factor P a ha b hne
    change K.index = 3 ∨ K.index = 6 at hd
    change (P.parts b).relIndex N * K.index = (P.parts b).index at he
    rcases hd with h | h
    · exact h
    rw [h] at he
    omega
  let n := fun i => (P.parts i).index
  let F := univ.filter (fun i => good (n i))
  refine ⟨F.image n, ?_, ?_, ?_, coverBound P hi F K (P.reps b) hk ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hn i
  · exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, by unfold n; rw [hb]; decide⟩, hb⟩
  · intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp h).2
  intro z hz
  have hzK : (P.reps b)⁻¹ * z ∈ P.parts b ⊔ N := (mem_leftCoset_iff _).mp hz
  obtain ⟨u,hu,v,hv,he⟩ := Subgroup.mem_sup_of_normal_right.mp hzK
  have hv' : z ∈ (P.reps b * u) • (N : Set G) := by
    apply (mem_leftCoset_iff _).mpr
    rw [mul_inv_rev, mul_assoc, ← he, inv_mul_cancel_left]
    exact hv
  have hcov : z ∈ ⋃ i, cell P i := P.covers ▸ Set.mem_univ _
  obtain ⟨i,hi'⟩ := Set.mem_iUnion.mp hcov
  have hiF : i ∈ F := mem_filter.mpr ⟨mem_univ _, localGood P A hA hi hn a b ha hb
    (P.reps b * u) (mem_leftCoset _ hu) i ⟨z,hv',hi'⟩⟩
  exact Set.mem_iUnion.mpr ⟨⟨i,hiF⟩,hi'⟩

end

end HSCover

open HSCover

theorem OMA.solution : OMA.R_Erdos274_herzog_schonheim_R1_H2_R1_H1_R4.H1 := by
  intro G _ _ _ k _ hk P _ n hi hdiv ex ha hs _
  classical
  let A := univ.image n
  have hm : A.card ≤ 18 := by
    unfold A
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]
    exact hk
  have hsum : mass A = 1 := by
    unfold mass A
    rw [sum_image hi.injOn]
    exact hs
  have hn (i) : n i ∈ A := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have hr (x) (hx : x ∈ A) : threeOK x ∧ x ≠ 69 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have hp : 0 < n i := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    exact ⟨⟨Nat.le_of_dvd hp (hdiv i), hdiv i, ex 5 (by decide) (by decide) i,
      ex 7 (by decide) (by decide) i, ex 11 (by decide) (by decide) i,
      ex 13 (by decide) (by decide) i, ex 17 (by decide) (by decide) i,
      ex 19 (by decide) (by decide) i⟩, ex 23 (by decide) (by decide) i⟩
  have hthree := fun x hx => (hr x hx).1
  have hA : sparse A := fun T => smallCount A T hm hsum hthree
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,_,hb⟩ := mem_image.mp (forceNine A hm hsum hr)
  obtain ⟨S,ht,h9,hg,hl⟩ := thirdMass P A hA hi hn a b ha hb
  exact tooFew A S hm hsum hthree ht h9 (ha ▸ hn a) hg hl
