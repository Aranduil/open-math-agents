import OMAReductions.R_Erdos274_herzog_schonheim_R1_H2_R1

/-!
# Simultaneous incidence constraints for coset partitions

For each anchor subgroup, take all of its left cosets as columns. Each cell
meets a set of columns, and every nonempty intersection has the same size
along a given row. Counting rows and columns gives a matrix of relative indices with
a weighted symmetry and a unit fraction equation in each column. The anchor
occupies one column alone. The two remaining profile problems distinguish
index three, where there are only two other columns, from larger indices.
-/

namespace OMA.R_Erdos274_herzog_schonheim_R1_H2_R1_H1_R1

open scoped Pointwise

variable {G ι : Type} [Group G] [Fintype G] [Fintype ι]

omit [Group G] in
private theorem partition_count (X : Set G) (Y : ι → Set G)
    (cover : (⋃ i, Y i) = Set.univ)
    (disj : Pairwise fun i j => Disjoint (Y i) (Y j)) :
    ∑ i, (X ∩ Y i).ncard = X.ncard := by
  have hd : Pairwise (fun i j => Disjoint (X ∩ Y i) (X ∩ Y j)) :=
    fun _ _ h => (disj h).mono Set.inter_subset_right Set.inter_subset_right
  have h := Set.ncard_iUnion_of_finite (s := fun i => X ∩ Y i) (fun _ => Set.toFinite _) hd
  rw [← Set.inter_iUnion, cover, Set.inter_univ, finsum_eq_sum_of_fintype] at h
  exact h.symm

omit [Fintype G] in
private theorem coset_card (H : Subgroup G) (x : G) :
    (x • (H : Set G)).ncard = Nat.card H := by
  rw [show (x • (H : Set G)).ncard = (H : Set G).ncard by simp,
    ← Nat.card_coe_set_eq]
  rfl

omit [Fintype G] in
private theorem meet_card (H K : Subgroup G) (x y : G)
    (h : ((x • (H : Set G)) ∩ (y • (K : Set G))).Nonempty) :
    ((x • (H : Set G)) ∩ (y • (K : Set G))).ncard = Nat.card (H ⊓ K : Subgroup G) := by
  obtain ⟨z, hz, hz'⟩ := h
  have he : x • (H : Set G) ∩ y • (K : Set G) = z • ((H ⊓ K : Subgroup G) : Set G) := by
    rw [show x • (H : Set G) = z • (H : Set G) from
          (leftCoset_eq_iff _).mpr ((mem_leftCoset_iff x).mp hz),
        show y • (K : Set G) = z • (K : Set G) from
          (leftCoset_eq_iff _).mpr ((mem_leftCoset_iff y).mp hz')]
    ext w
    simp only [Set.mem_inter_iff, mem_leftCoset_iff]
    rfl
  rw [he, coset_card]

private theorem relative_card (H K : Subgroup G) :
    Nat.card (H ⊓ K : Subgroup G) * K.relIndex H = Nat.card H := by
  have e := Subgroup.relIndex_mul_index (inf_le_left : H ⊓ K ≤ H)
  rw [Subgroup.inf_relIndex_left] at e
  apply Nat.eq_of_mul_eq_mul_right (show 0 < H.index from Nat.card_pos)
  rw [mul_assoc, e, Subgroup.card_mul_index, Subgroup.card_mul_index]

-- The quotient-product argument is adapted from the private disjointness lemma in the parent.
private theorem disjoint_indices (H K : Subgroup G) {a b : G}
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

/-- Two rows meeting one column restrict to disjoint cosets inside its subgroup. -/
private theorem local_obstruction (P : Erdos274.Group.ExactCovering G ι)
    (H : Subgroup G) (r : G) {i j : ι} (hne : i ≠ j)
    (hi : (r • (H : Set G) ∩ P.reps i • (P.parts i : Set G)).Nonempty)
    (hj : (r • (H : Set G) ∩ P.reps j • (P.parts j : Set G)).Nonempty) :
    ¬ ((P.parts i).relIndex H).Coprime ((P.parts j).relIndex H) := by
  obtain ⟨x, hx, hxi⟩ := hi
  obtain ⟨y, hy, hyj⟩ := hj
  let u : H := ⟨r⁻¹ * x, (mem_leftCoset_iff r).mp hx⟩
  let v : H := ⟨r⁻¹ * y, (mem_leftCoset_iff r).mp hy⟩
  have lift_mem (k : ι) (z : G) (hz : z ∈ P.reps k • (P.parts k : Set G))
      (w t : H) (hw : (w : G) = r⁻¹ * z)
      (ht : t ∈ w • ((P.parts k).subgroupOf H : Set H)) :
      r * (t : G) ∈ P.reps k • (P.parts k : Set G) := by
    rw [show P.reps k • (P.parts k : Set G) = z • (P.parts k : Set G) from
      (leftCoset_eq_iff _).mpr ((mem_leftCoset_iff _).mp hz)]
    apply (mem_leftCoset_iff _).mpr
    have hm := (mem_leftCoset_iff w).mp ht
    change (w : G)⁻¹ * (t : G) ∈ P.parts k at hm
    rw [hw, mul_inv_rev, inv_inv, mul_assoc] at hm
    exact hm
  let _ : Fintype H := Fintype.ofFinite _
  apply disjoint_indices ((P.parts i).subgroupOf H) ((P.parts j).subgroupOf H) (a := u) (b := v)
  apply Set.disjoint_left.mpr
  intro t ht ht'
  exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hne)
    (lift_mem i x hxi u t rfl ht) (lift_mem j y hyj v t rfl ht')

/-- Count each cell horizontally and each anchor coset vertically. -/
theorem incidence (P : Erdos274.Group.ExactCovering G ι) (a : ι) :
    let H := P.parts a
    ∃ A : ι → Finset (Fin H.index),
      (∀ i, (A i).card = H.relIndex (P.parts i)) ∧
      (∀ c, (∑ i, if c ∈ A i then (((P.parts i).relIndex H : ℚ))⁻¹ else 0) = 1) ∧
      (∀ c i j, c ∈ A i → c ∈ A j → i ≠ j →
        ¬ ((P.parts i).relIndex H).Coprime ((P.parts j).relIndex H)) ∧
      (∀ c ∈ A a, ∀ i, i ≠ a → c ∉ A i) := by
  classical
  let H := P.parts a
  let K := P.parts
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  let b : (G ⧸ H) ≃ Fin H.index :=
    Fintype.equivFinOfCardEq (by rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card])
  let f (x : G) := b (QuotientGroup.mk x)
  have onto : Function.Surjective f := b.surjective.comp QuotientGroup.mk_surjective
  choose r hr using onto
  let X (c : Fin H.index) := r c • (H : Set G)
  let Y (i : ι) := P.reps i • (K i : Set G)
  have mem (x : G) (c : Fin H.index) : x ∈ X c ↔ f x = c := by
    change x ∈ r c • (H : Set G) ↔ _
    rw [mem_leftCoset_iff]
    change (r c)⁻¹ * x ∈ H ↔ _
    rw [← QuotientGroup.eq]
    exact ⟨fun h => (congrArg b h.symm).trans (hr c),
      fun h => b.injective ((hr c).trans h.symm)⟩
  have cover : (⋃ c, X c) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨f x, (mem _ _).mpr rfl⟩
  have disj : Pairwise fun c d => Disjoint (X c) (X d) := by
    intro c d h
    exact Set.disjoint_left.mpr fun x hx hy => h (((mem x c).mp hx).symm.trans ((mem x d).mp hy))
  let A (i : ι) := Finset.univ.filter fun c => (X c ∩ Y i).Nonempty
  have active (i : ι) (c) : c ∈ A i ↔ (X c ∩ Y i).Nonempty := by simp [A]
  have mass (i : ι) (c) : (X c ∩ Y i).ncard =
      if c ∈ A i then Nat.card (H ⊓ K i : Subgroup G) else 0 := by
    split
    next h => exact meet_card _ _ _ _ ((active i c).mp h)
    next h => rw [Set.not_nonempty_iff_eq_empty.mp (mt (active i c).mpr h), Set.ncard_empty]
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro i
    have row := partition_count (Y i) X cover disj
    simp_rw [Set.inter_comm (Y i), mass, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, smul_eq_mul] at row
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥(K i ⊓ H : Subgroup G)))
    rw [relative_card, inf_comm, mul_comm, row]
    exact coset_card _ _
  · intro c
    have col := partition_count (X c) Y P.covers (Set.pairwise_univ.mp P.disjoint)
    have col' : ∑ i, ((X c ∩ Y i).ncard : ℚ) = (Nat.card H : ℚ) := by
      exact_mod_cast col.trans (coset_card H (r c))
    apply mul_left_cancel₀ (show (Nat.card H : ℚ) ≠ 0 by exact_mod_cast Nat.card_pos.ne')
    rw [mul_one, Finset.mul_sum]
    refine Eq.trans ?_ col'
    apply Finset.sum_congr rfl
    intro i _
    rw [mass]
    split
    · have e : (Nat.card (H ⊓ K i : Subgroup G) : ℚ) * ((K i).relIndex H : ℚ) =
          (Nat.card H : ℚ) := by exact_mod_cast relative_card H (K i)
      have hn : ((K i).relIndex H : ℚ) ≠ 0 := by
        exact_mod_cast (show 0 < (K i).relIndex H from Nat.card_pos).ne'
      change _ * ((K i).relIndex H : ℚ)⁻¹ = _
      rw [← e, mul_inv_cancel_right₀ hn]
    · simp
  · intro c i j hi hj hne
    exact local_obstruction P H (r c) hne ((active i c).mp hi) ((active j c).mp hj)
  · intro c hc i hi hci
    obtain ⟨x, hx, hx'⟩ := (active a c).mp hc
    obtain ⟨y, hy, hy'⟩ := (active i c).mp hci
    have he : X c = Y a := by
      have e₁ : X c = x • (H : Set G) :=
        (leftCoset_eq_iff _).mpr ((mem_leftCoset_iff _).mp hx)
      have e₂ : Y a = x • (H : Set G) :=
        (leftCoset_eq_iff _).mpr ((mem_leftCoset_iff _).mp hx')
      exact e₁.trans e₂.symm
    rw [he] at hy
    exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ a) hi) hy' hy

omit [Fintype G] in
private theorem balance (H K : Subgroup G) :
    K.relIndex H * H.index = H.relIndex K * K.index := by
  have h := Subgroup.relIndex_mul_index (inf_le_left : H ⊓ K ≤ H)
  have k := Subgroup.relIndex_mul_index (inf_le_right : H ⊓ K ≤ K)
  rw [Subgroup.inf_relIndex_left] at h
  rw [Subgroup.inf_relIndex_right] at k
  exact h.trans k.symm

/-- At index three, every other row occupies one or two columns. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], ¬ Group.IsSolvable G →
    ∀ {k : ℕ}, 5 ≤ k → k ≤ 18 →
      ∀ (P : Erdos274.Group.ExactCovering G (Fin k)),
        (⨅ i : Fin k, (P.parts i).normalCore) = ⊥ →
        let n := fun i => (P.parts i).index
        let e := fun a i => (P.parts i).relIndex (P.parts a)
        (∑ i, (n i : ℚ)⁻¹ = 1) →
        (∀ a i, e a i * n a = e i a * n i) →
        (∀ a, ∃ A : Fin k → Finset (Fin (n a)),
          (∀ i, (A i).card = e i a) ∧
          (∀ c, (∑ i, if c ∈ A i then (e a i : ℚ)⁻¹ else 0) = 1) ∧
          (∀ c i j, c ∈ A i → c ∈ A j → i ≠ j → ¬ (e a i).Coprime (e a j)) ∧
          (∀ c ∈ A a, ∀ i, i ≠ a → c ∉ A i)) →
        (∀ i, 3 ≤ n i) →
        (∀ a b, n a = 3 → n b = 63 → (∀ i, 7 ∣ n i → n i = 63 ∨ n i = 84) →
          (∃ i, n i = 84) ∧ (37/42 : ℚ) ≤
            ∑ i, (if 36 ∣ n i then (6 : ℚ)/n i else if 18 ∣ n i then (3 : ℚ)/n i else 0)) →
        ∀ a, n a = 3 → (∀ i, 3 ∣ n i) → (∀ i, i ≠ a → e i a = 1 ∨ e i a = 2) →
        ∃ i j, i ≠ j ∧ n i = n j

/-- For larger minimum indices, retain the full system of incidence equations. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], ¬ Group.IsSolvable G →
    ∀ {k : ℕ}, 5 ≤ k → k ≤ 18 →
      ∀ (P : Erdos274.Group.ExactCovering G (Fin k)),
        (⨅ i : Fin k, (P.parts i).normalCore) = ⊥ →
        let n := fun i => (P.parts i).index
        let e := fun a i => (P.parts i).relIndex (P.parts a)
        (∑ i, (n i : ℚ)⁻¹ = 1) →
        (∀ a i, e a i * n a = e i a * n i) →
        (∀ a, ∃ A : Fin k → Finset (Fin (n a)),
          (∀ i, (A i).card = e i a) ∧
          (∀ c, (∑ i, if c ∈ A i then (e a i : ℚ)⁻¹ else 0) = 1) ∧
          (∀ c i j, c ∈ A i → c ∈ A j → i ≠ j → ¬ (e a i).Coprime (e a j)) ∧
          (∀ c ∈ A a, ∀ i, i ≠ a → c ∉ A i)) →
        (∀ i, 4 ≤ n i) → (∀ i j, i ≠ j → ¬ (n i).Coprime (n j)) →
        ∃ i j, i ≠ j ∧ n i = n j

theorem main : H1 → H2 → OMA.R_Erdos274_herzog_schonheim_R1_H2_R1.H1 := by
  classical
  intro small large G _ _ hG k hk hk' P hcore hmin hsum n hmass
  have hc (i j : Fin k) (hne : i ≠ j) : ¬ (n i).Coprime (n j) :=
    disjoint_indices (P.parts i) (P.parts j)
      (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hne)
  have hb := fun a i => balance (P.parts a) (P.parts i)
  by_cases h : ∃ a, n a = 3
  · obtain ⟨a, ha⟩ := h
    refine small G hG hk hk' P hcore hsum hb (incidence P) hmin hmass a ha ?_ ?_
    · intro i
      by_cases hi : a = i
      · subst i; exact dvd_of_eq ha.symm
      have hn := hc a i hi
      rw [ha] at hn
      obtain ⟨p, hp, h3, hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3 with h1 | rfl
      · exact (hp.ne_one h1).elim
      · exact hd
    · intro i hi
      change (P.parts a).relIndex (P.parts i) = 1 ∨ (P.parts a).relIndex (P.parts i) = 2
      obtain ⟨A, rows, _, _, alone⟩ := incidence P a
      have pos (j : Fin k) : 0 < (A j).card := by rw [rows]; exact Nat.card_pos
      obtain ⟨c, hca⟩ := Finset.card_pos.mp (pos a)
      have hlt : A i ⊂ Finset.univ :=
        ⟨Finset.subset_univ _, fun hh => alone c hca i hi (hh (Finset.mem_univ c))⟩
      have hsize := Finset.card_lt_card hlt
      change (P.parts a).index = 3 at ha
      rw [Finset.card_univ, Fintype.card_fin] at hsize
      have hp := pos i
      rw [← rows]
      omega
  · refine large G hG hk hk' P hcore hsum hb (incidence P) ?_ hc
    intro i
    exact lt_of_le_of_ne (hmin i) (fun e => h ⟨i, e.symm⟩)

end OMA.R_Erdos274_herzog_schonheim_R1_H2_R1_H1_R1
