import OMAReductions.R_Erdos274_herzog_schonheim_R1_H2_R1

/-!
# A bounded multipartite graph obstruction for coset partitions

Put one vertex in part i for each left coset of the ith subgroup. Two
vertices are adjacent when their cosets meet. There are two transversals,
a clique through the identity and an independent set given by the partition.
For each pair of parts, any edge can be taken to any other edge by a single
automorphism preserving every part. This simultaneous symmetry is essential.

Every clique transversal meets every independent transversal exactly once.
The two remaining questions quantify only over numbers and finite relations.
An explicit bound follows by adjoining one denominator at a time and using
integrality of the residual mass after clearing the selected denominators.
-/

namespace OMA.R_Erdos274_herzog_schonheim_R1_H2_R1_H1_R3

open Finset
open scoped Pointwise

private def cap (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => k * (cap k m) ^ 2

variable {k : ℕ}

/-- All the pair relations must have the same part-preserving symmetries
available for moving an edge. Diagonal relations encode equality. -/
private def Frame (n : Fin k → ℕ) : Prop :=
  ∃ (E : ∀ i j, Fin (n i) → Fin (n j) → Prop) (c t : ∀ i, Fin (n i)),
    (∀ i x y, E i i x y ↔ x = y) ∧
    (∀ i j x y, E i j x y ↔ E j i y x) ∧
    (∀ i j, E i j (c i) (c j)) ∧
    (∀ i j, i ≠ j → ¬ E i j (t i) (t j)) ∧
    (∀ u v : (∀ i, Fin (n i)), (∀ i j, E i j (u i) (u j)) →
      (∀ i j, i ≠ j → ¬ E i j (v i) (v j)) → ∃! i, u i = v i) ∧
    ∀ i j x y, E i j x y →
      ∃ σ : ∀ a, Equiv.Perm (Fin (n a)),
        σ i (c i) = x ∧ σ j (c j) = y ∧
        ∀ a b u v, E a b (σ a u) (σ b v) ↔ E a b u v

private def Profile (n : Fin k → ℕ) : Prop :=
  Function.Injective n ∧
  (∀ i, 3 ≤ n i ∧ n i ≤ cap k k) ∧
  (∑ i, (n i : ℚ)⁻¹) = 1 ∧
  (∀ i j, i ≠ j → ¬ (n i).Coprime (n j)) ∧
  (∀ a b, n a = 3 → n b = 63 → (∀ i, 7 ∣ n i → n i = 63 ∨ n i = 84) →
    (∃ i, n i = 84) ∧ (37/42 : ℚ) ≤
      ∑ i, (if 36 ∣ n i then (6 : ℚ)/n i else if 18 ∣ n i then (3 : ℚ)/n i else 0))

private theorem cleared (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (s : Finset (Fin k)) :
    ∃ a : ℕ, ((∏ i ∈ s, n i : ℕ) : ℚ) * (∑ i ∈ s, (n i : ℚ)⁻¹) = a := by
  refine ⟨∑ i ∈ s, ∏ j ∈ s.erase i, n j, ?_⟩
  rw [mul_sum, Nat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_prod_erase s n hi, Nat.cast_mul]
  have hi0 : (n i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hn i).ne'
  field_simp

private theorem next_denominator (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (hsum : (∑ i, (n i : ℚ)⁻¹) = 1) (s : Finset (Fin k)) (hs : s.card < k) :
    ∃ i ∉ s, n i ≤ k * ∏ j ∈ s, n j := by
  let D := ∏ j ∈ s, n j
  have hD : 0 < D := prod_pos fun i _ => hn i
  have hk : 0 < k := by omega
  have hsc : sᶜ.Nonempty := by
    rw [← card_pos, card_compl, Fintype.card_fin]
    omega
  obtain ⟨a, ha⟩ := cleared n hn s
  have he : (D : ℚ) * (∑ i ∈ sᶜ, (n i : ℚ)⁻¹) + a = D := by
    rw [← ha, add_comm, ← mul_add, sum_add_sum_compl, hsum, mul_one]
  have hpos : 0 < ∑ i ∈ sᶜ, (n i : ℚ)⁻¹ :=
    sum_pos (fun i _ => inv_pos.mpr (by exact_mod_cast hn i)) hsc
  have had : (a : ℚ) < D := by
    have := mul_pos (show (0 : ℚ) < D by exact_mod_cast hD) hpos
    linarith
  have hgap : (a : ℚ) + 1 ≤ D := by
    exact_mod_cast Nat.succ_le_of_lt (show a < D by exact_mod_cast had)
  by_contra! h
  have hsmall : (D : ℚ) * (∑ i ∈ sᶜ, (n i : ℚ)⁻¹) < 1 := by
    rw [mul_sum]
    calc
      _ < ∑ _i ∈ sᶜ, (k : ℚ)⁻¹ := by
        refine sum_lt_sum_of_nonempty hsc fun i hi => ?_
        have hlt : (k : ℚ) * D < n i := by exact_mod_cast h i (mem_compl.mp hi)
        have hi0 : (0 : ℚ) < n i := by exact_mod_cast hn i
        have hk0 : (0 : ℚ) < k := by exact_mod_cast hk
        field_simp
        nlinarith
      _ ≤ 1 := by
        rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
        exact (div_le_one (by exact_mod_cast hk : (0 : ℚ) < k)).mpr
          (by exact_mod_cast (show sᶜ.card ≤ k by simp [card_compl]))
  linarith

private theorem denominator_bound (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (hsum : (∑ i, (n i : ℚ)⁻¹) = 1) (i : Fin k) : n i ≤ cap k k := by
  have step (m : ℕ) (hm : m ≤ k) :
      ∃ s : Finset (Fin k), s.card = m ∧ (∏ j ∈ s, n j) ≤ cap k m := by
    induction m with
    | zero => exact ⟨∅, by simp, by simp [cap]⟩
    | succ m ih =>
      obtain ⟨s, hs, hb⟩ := ih (by omega)
      obtain ⟨j, hj, hjb⟩ := next_denominator n hn hsum s (by omega)
      refine ⟨insert j s, by rw [card_insert_of_notMem hj, hs], ?_⟩
      rw [prod_insert hj, cap, sq, ← mul_assoc]
      exact Nat.mul_le_mul (hjb.trans (Nat.mul_le_mul_left k hb)) hb
  obtain ⟨s, hs, hb⟩ := step k le_rfl
  have hi : i ∈ s := by rw [eq_univ_of_card s (by simpa using hs)]; exact mem_univ _
  apply le_trans _ hb
  rw [← mul_prod_erase s n hi]
  exact Nat.le_mul_of_pos_right _ (prod_pos fun j _ => hn j)

variable {G : Type} [Group G] [Fintype G]

/-- A clique and an independent transversal agree in exactly one part.
For each part, count the group elements that move the first vertex to
the second. The resulting sets are disjoint and have the same sizes as
the original covering cells, so even the identity must occur. -/
private theorem transversal_intersection
    (P : Erdos274.Group.ExactCovering G (Fin k))
    (e : ∀ i, (G ⧸ P.parts i) ≃ Fin (P.parts i).index)
    (q : ∀ i, G → Fin (P.parts i).index)
    (hq : ∀ i g, q i g = e i (QuotientGroup.mk g))
    (u v : ∀ i, Fin (P.parts i).index)
    (hu : ∀ i j, ∃ g, q i g = u i ∧ q j g = u j)
    (hv : ∀ i j, i ≠ j → ¬ ∃ g, q i g = v i ∧ q j g = v j) :
    ∃! i, u i = v i := by
  have onto (i : Fin k) (x : Fin (P.parts i).index) : ∃ g, q i g = x := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective ((e i).symm x)
    exact ⟨g, by rw [hq, hg, Equiv.apply_symm_apply]⟩
  choose a ha using fun i => onto i (u i)
  choose b hb using fun i => onto i (v i)
  let S (i : Fin k) := {g : G | q i (g * a i) = v i}
  have transport (i : Fin k) (g z : G) (hz : q i z = u i) (hg : g ∈ S i) :
      q i (g * z) = v i := by
    have he := hz.trans (ha i).symm
    rw [hq, hq] at he
    have he' := congrArg (fun x : G ⧸ P.parts i => g • x) ((e i).injective he)
    change q i (g * a i) = v i at hg
    rw [← hg, hq, hq]
    exact congrArg (e i) he'
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    obtain ⟨z, hi, hj⟩ := hu i j
    exact Set.disjoint_left.mpr fun g hgi hgj =>
      hv i j hij ⟨g * z, transport i g z hi hgi, transport j g z hj hgj⟩
  have size (i : Fin k) :
      (S i).ncard = (P.reps i • (P.parts i : Set G)).ncard := by
    let f (x : G) := b i * x * (a i)⁻¹
    have hmem (g : G) : g ∈ S i ↔ (b i)⁻¹ * (g * a i) ∈ P.parts i := by
      change q i (g * a i) = v i ↔ _
      rw [← hb, hq, hq, (e i).injective.eq_iff, eq_comm, QuotientGroup.eq]
    have hset : S i = f '' (P.parts i : Set G) := by
      ext g
      rw [hmem]
      constructor
      · intro hg
        exact ⟨_, hg, by simp [f]⟩
      · rintro ⟨x, hx, rfl⟩
        simpa [f] using hx
    have hf : Function.Injective f := fun _ _ h => mul_left_cancel (mul_right_cancel h)
    rw [hset, Set.ncard_image_of_injective _ hf]
    simp
  have hcover : (⋃ i, S i) = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    apply le_of_eq
    calc
      _ = (⋃ i, P.reps i • (P.parts i : Set G)).ncard := by rw [P.covers]
      _ = (⋃ i, S i).ncard := by
        rw [Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) (Set.pairwise_univ.mp P.disjoint),
          Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) hd]
        simp_rw [size]
  have hone (i : Fin k) : (1 : G) ∈ S i ↔ u i = v i := by simp [S, ha]
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show (1 : G) ∈ ⋃ j, S j by rw [hcover]; trivial)
  refine ⟨i, (hone i).mp hi, fun j hj => ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (hd hne) ((hone j).mpr hj) hi

private theorem frame_of_cover (P : Erdos274.Group.ExactCovering G (Fin k)) :
    Frame (fun i => (P.parts i).index) := by
  classical
  let : ∀ i, Fintype (G ⧸ P.parts i) := fun _ => Fintype.ofFinite _
  let e (i : Fin k) : (G ⧸ P.parts i) ≃ Fin (P.parts i).index :=
    Fintype.equivFinOfCardEq (by rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card])
  let q (i : Fin k) (g : G) := e i (QuotientGroup.mk g)
  let E (i j : Fin k) (x : Fin (P.parts i).index) (y : Fin (P.parts j).index) :=
    ∃ g : G, q i g = x ∧ q j g = y
  refine ⟨E, fun i => q i 1, fun i => q i (P.reps i), ?_, ?_, ?_, ?_,
    transversal_intersection P e q (fun _ _ => rfl), ?_⟩
  · intro i x y
    constructor
    · rintro ⟨g, rfl, rfl⟩
      rfl
    · rintro rfl
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective ((e i).symm x)
      have he : q i g = x := by simp [q, hg]
      exact ⟨g, he, he⟩
  · intro i j x y
    exact ⟨fun ⟨g, hx, hy⟩ => ⟨g, hy, hx⟩, fun ⟨g, hy, hx⟩ => ⟨g, hx, hy⟩⟩
  · exact fun _ _ => ⟨1, rfl, rfl⟩
  · rintro i j hij ⟨g, hi, hj⟩
    have mem (a : Fin k) (h : q a g = q a (P.reps a)) :
        g ∈ P.reps a • (P.parts a : Set G) :=
      (mem_leftCoset_iff _).mpr (QuotientGroup.eq.mp ((e a).injective h.symm))
    exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij)
      (mem i hi) (mem j hj)
  · rintro i j x y ⟨g, rfl, rfl⟩
    let σ (a : Fin k) := (e a).permCongr (MulAction.toPerm g)
    have move (a : Fin k) (u : G) : σ a (q a u) = q a (g * u) := by
      unfold σ q
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rfl
    refine ⟨σ, by simp [move], by simp [move], ?_⟩
    intro a b u v
    constructor
    · rintro ⟨z, ha, hb⟩
      refine ⟨g⁻¹ * z, (σ a).injective ?_, (σ b).injective ?_⟩
      · rwa [move, mul_inv_cancel_left]
      · rwa [move, mul_inv_cancel_left]
    · rintro ⟨z, rfl, rfl⟩
      exact ⟨g * z, (move a z).symm, (move b z).symm⟩

private theorem incompatible_indices (P : Erdos274.Group.ExactCovering G (Fin k))
    (i j : Fin k) (hij : i ≠ j) :
    ¬ (P.parts i).index.Coprime (P.parts j).index := by
  classical
  intro hc
  let A := P.parts i
  let B := P.parts j
  let f (x : G ⧸ (A ⊓ B)) : (G ⧸ A) × (G ⧸ B) :=
    (Subgroup.quotientMapOfLE inf_le_left x, Subgroup.quotientMapOfLE inf_le_right x)
  have hinj : Function.Injective f := by
    refine Quotient.ind₂' ?_
    intro a b h
    exact QuotientGroup.eq.mpr ⟨QuotientGroup.eq.mp (congrArg Prod.fst h),
      QuotientGroup.eq.mp (congrArg Prod.snd h)⟩
  have hd : A.index * B.index ∣ (A ⊓ B).index := by
    rw [← hc.lcm_eq_mul]
    exact Nat.lcm_dvd (Subgroup.index_dvd_of_le inf_le_left)
      (Subgroup.index_dvd_of_le inf_le_right)
  have big := Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hd
  have hs : Function.Surjective f := by
    let : Fintype (G ⧸ (A ⊓ B)) := Fintype.ofFinite _
    let : Fintype ((G ⧸ A) × (G ⧸ B)) := Fintype.ofFinite _
    apply Function.Bijective.surjective
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, ?_⟩
    apply le_antisymm (Fintype.card_le_of_injective f hinj)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod]
    exact big
  obtain ⟨x, hx⟩ := hs (QuotientGroup.mk (P.reps i), QuotientGroup.mk (P.reps j))
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij)
    ((mem_leftCoset_iff _).mpr (QuotientGroup.eq.mp (congrArg Prod.fst hx.symm)))
    ((mem_leftCoset_iff _).mpr (QuotientGroup.eq.mp (congrArg Prod.snd hx.symm)))

/-- A three-vertex part forces a common factor of three. -/
def H1 : Prop :=
  ∀ {k : ℕ}, 5 ≤ k → k ≤ 18 → ∀ n : Fin k → ℕ, Profile n →
    (∃ i, n i = 3) → (∀ i, 3 ∣ n i) → ¬ Frame n

/-- No part of size three. -/
def H2 : Prop :=
  ∀ {k : ℕ}, 5 ≤ k → k ≤ 18 → ∀ n : Fin k → ℕ, Profile n →
    (∀ i, 4 ≤ n i) → ¬ Frame n

theorem main : H1 → H2 → OMA.R_Erdos274_herzog_schonheim_R1_H2_R1.H1 := by
  intro h₃ h₄ G _ _ _ k hk hmax P _ hmin hsum n hseven
  by_contra! h
  have hinj : Function.Injective n := by
    intro i j he
    by_contra hne
    exact h i j hne he
  have hn (i : Fin k) : 0 < n i := lt_of_lt_of_le (by decide : 0 < 3) (hmin i)
  have hp : Profile n :=
    ⟨hinj, fun i => ⟨hmin i, denominator_bound n hn hsum i⟩, hsum,
      incompatible_indices P, hseven⟩
  have hf : Frame n := frame_of_cover P
  by_cases ha : ∃ i, n i = 3
  · apply h₃ hk hmax n hp ha _ hf
    obtain ⟨i, hi⟩ := ha
    intro j
    by_cases he : i = j
    · rw [← he, hi]
    have hnc := hp.2.2.2.1 i j he
    rw [hi] at hnc
    exact (Nat.Prime.dvd_iff_not_coprime (by decide : Nat.Prime 3)).mpr hnc
  · apply h₄ hk hmax n hp _ hf
    intro i
    have hne : n i ≠ 3 := fun hni => ha ⟨i, hni⟩
    have := (hp.2.1 i).1
    omega

end OMA.R_Erdos274_herzog_schonheim_R1_H2_R1_H1_R3
