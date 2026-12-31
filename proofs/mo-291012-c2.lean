import OMAStatements.S_mo_291012_c2

open OMA.S_mo_291012_c2
open scoped BigOperators
open Equiv Equiv.Perm Function

private abbrev Grid (n m : ℕ) := Fin n × Fin m
private abbrev GridSym (n m : ℕ) := Equiv.Perm (Fin n) × Equiv.Perm (Fin m)

private def gridPerm {n m : ℕ} (g : GridSym n m) : Equiv.Perm (Grid n m) :=
  g.1.prodCongr g.2

private instance {n m k : ℕ} : MulAction (GridSym n m) (Grid n m → Fin k) where
  smul g f x := f (gridPerm g⁻¹ x)
  one_smul _ := rfl
  mul_smul g h f := by
    funext x
    rfl

private def gridOrbits (n m k : ℕ) :
    Quotient (gridSetoid n m k) ≃
      MulAction.orbitRel.Quotient (GridSym n m) (Grid n m → Fin k) :=
  Quotient.congr (ra := gridSetoid n m k) (rb := MulAction.orbitRel _ _) (Equiv.curry (Fin n) (Fin m) (Fin k)).symm (by
    intro f h
    change (∃ (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)),
      ∀ i j, h (σ i) (τ j) = f i j) ↔ _
    change _ ↔ ∃ g : GridSym n m, g • (fun x : Grid n m => h x.1 x.2) =
      (fun x : Grid n m => f x.1 x.2)
    constructor
    · rintro ⟨σ, τ, hfh⟩
      refine ⟨(σ⁻¹, τ⁻¹), funext fun x => ?_⟩
      change h ((σ⁻¹)⁻¹ x.1) ((τ⁻¹)⁻¹ x.2) = f x.1 x.2
      simpa using hfh x.1 x.2
    · rintro ⟨⟨σ, τ⟩, hfh⟩
      refine ⟨σ⁻¹, τ⁻¹, fun i j => ?_⟩
      have hh := congrFun hfh (i, j)
      change h (σ⁻¹ i) (τ⁻¹ j) = f i j at hh
      exact hh)

private lemma gridPeriodic {α : Type*} [Finite α] (p : Perm α) (x : α) :
    x ∈ periodicPts p := by
  rw [(injective_iff_periodicPts_eq_univ).mp p.injective]
  exact Set.mem_univ _

private abbrev GridCycles {α : Type*} (p : Perm α) := Quotient (SameCycle.setoid p)

private noncomputable def gridCycleFiber {α : Type*} [Finite α] (p : Perm α) (x : α) :
    Fin (minimalPeriod p x) ≃ {y : α // p.SameCycle x y} :=
  Equiv.ofBijective (fun i => ⟨p^[i.val] x, ⟨i.val, by simp [p.iterate_eq_pow]⟩⟩) (by
    constructor
    · intro i j hij
      exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp
        (congrArg Subtype.val hij))
    · intro ⟨y, hy⟩
      obtain ⟨i, hi⟩ := hy.exists_nat_pow_eq
      rw [← p.iterate_eq_pow] at hi
      exact ⟨⟨i % _, Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts (gridPeriodic p x))⟩,
        Subtype.ext (iterate_mod_minimalPeriod_eq.trans hi)⟩)

private lemma gridSumCycles {α : Type*} [Fintype α] (p : Perm α)
    [Fintype (GridCycles p)] :
    (Fintype.card (GridCycles p) : ℚ) = ∑ x : α, 1 / (minimalPeriod p x : ℚ) := by
  classical
  let f : α → GridCycles p := Quotient.mk _
  rw [← Fintype.sum_fiberwise f (fun x : α => (1 : ℚ) / minimalPeriod p x)]
  simp only [Fintype.card, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  apply Finset.sum_congr rfl
  intro c _
  induction c using Quotient.inductionOn with
  | _ x =>
    let e : Fin (minimalPeriod p x) ≃ {y : α // f y = Quotient.mk _ x} :=
      (gridCycleFiber p x).trans (Equiv.subtypeEquivRight
        (fun y => ⟨fun h => Quotient.sound (s := SameCycle.setoid p) h.symm,
          fun h => (Quotient.exact (s := SameCycle.setoid p) h.symm : p.SameCycle x y)⟩))
    rw [← e.sum_comp]
    have hpos : 0 < minimalPeriod p x := minimalPeriod_pos_of_mem_periodicPts (gridPeriodic p x)
    have he (i : Fin (minimalPeriod p x)) : minimalPeriod p (e i).val = minimalPeriod p x :=
      minimalPeriod_apply_iterate (gridPeriodic p x) _
    simp_rw [he]
    simp [Nat.ne_of_gt hpos]

private def gridParts {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) :
    Multiset ℕ := p.cycleType + Multiset.replicate (Fintype.card α - p.cycleType.sum) 1

private noncomputable def gridMoved {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) :
    (Σ c : p.cycleFactorsFinset, ↥(c.val.support)) ≃ {x : α // ¬ p x = x} := by
  classical
  refine Equiv.ofBijective (fun ⟨c, x⟩ => ⟨x, mem_support.mp
    (mem_cycleFactorsFinset_support_le c.property x.property)⟩) ⟨?_, ?_⟩
  · rintro ⟨c, x⟩ ⟨d, y⟩ h
    have hxy : x.val = y.val := congrArg Subtype.val h
    have hcd : c = d := Subtype.ext (((p.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ c.2 _).mpr x.2).trans
      (hxy ▸ ((p.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ d.2 _).mpr y.2)).symm)
    subst d
    have hsub : x = y := Subtype.ext hxy
    rw [hsub]
  · intro ⟨x, hx⟩
    exact ⟨⟨⟨p.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hx)⟩,
      ⟨x, mem_support.mpr (by simpa only [cycleOf_apply_self] using hx)⟩⟩, rfl⟩

private lemma gridPeriodSum {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (F : ℕ → ℚ) :
    ∑ x : α, F (minimalPeriod p x) =
      ∑ r ∈ (gridParts p).toFinset, (gridParts p).count r * r * F r := by
  classical
  let e := (Equiv.sumCongr (Equiv.refl {x : α // p x = x}) (gridMoved p)).trans
    (Equiv.sumCompl fun x : α => p x = x)
  have hs := Finset.sum_multiset_map_count (gridParts p) (fun r => (r : ℚ) * F r)
  simp only [nsmul_eq_mul, mul_assoc] at hs
  simp only [mul_assoc]
  rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sigma, ← hs]
  simp only [gridParts, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
    Multiset.sum_replicate, nsmul_eq_mul, cycleType_def, Multiset.map_map, Nat.cast_one, one_mul]
  symm
  rw [add_comm]
  symm
  apply congrArg₂ (· + ·)
  · change (∑ x : Function.fixedPoints p, F (minimalPeriod p x.val)) = _
    have h (x : Function.fixedPoints p) : minimalPeriod p x.val = 1 :=
      minimalPeriod_eq_one_iff_isFixedPt.mpr x.property
    simp_rw [h]
    rw [Finset.sum_const, Finset.card_univ, card_fixedPoints]
    simp [cycleType_def]
  · change _ = ∑ c ∈ p.cycleFactorsFinset, (c.support.card : ℚ) * F c.support.card
    rw [← Finset.sum_coe_sort p.cycleFactorsFinset (fun c => (c.support.card : ℚ) * F c.support.card)]
    apply Finset.sum_congr rfl
    intro c _
    have h (x : c.val.support) : minimalPeriod p x.val = c.val.support.card := by
      apply Nat.dvd_antisymm
      · rw [← isPeriodicPt_iff_minimalPeriod_dvd, IsPeriodicPt, IsFixedPt, p.iterate_eq_pow]
        exact (isCycleOn_support_of_mem_cycleFactorsFinset c.property).pow_card_apply x.property
      · exact ((isCycleOn_support_of_mem_cycleFactorsFinset c.property).pow_apply_eq x.property).mp
          (by simpa only [← p.iterate_eq_pow] using iterate_minimalPeriod (f := (p : α → α)) (x := x.val))
    change (∑ x : c.val.support, F (minimalPeriod p x.val)) = _
    simp [h]

set_option maxHeartbeats 1000000 in
private lemma gridProdCycles {n m : ℕ} (g : GridSym n m)
    [Fintype (GridCycles (gridPerm g))] :
    (Fintype.card (GridCycles (gridPerm g)) : ℚ) =
      ∑ r ∈ (gridParts g.1).toFinset, ∑ s ∈ (gridParts g.2).toFinset,
        ((r.gcd s * (gridParts g.1).count r * (gridParts g.2).count s : ℕ) : ℚ) := by
  classical
  rw [gridSumCycles, Fintype.sum_prod_type]
  change (∑ x : Fin n, ∑ y : Fin m,
    (1 : ℚ) / minimalPeriod (Prod.map g.1 g.2) (x,y)) = _
  simp_rw [minimalPeriod_prodMap]
  rw [gridPeriodSum g.1 (fun r => ∑ y : Fin m, (1 : ℚ) / (r.lcm (minimalPeriod g.2 y) : ℚ))]
  apply Finset.sum_congr rfl
  intro r hr
  rw [gridPeriodSum g.2 (fun s => (1 : ℚ) / (r.lcm s : ℚ)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hr' : 0 < r := by
    rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hr) with h | h
    · exact lt_of_lt_of_le (by decide : 0 < 2) (two_le_of_mem_cycleType h)
    · simpa [Multiset.eq_of_mem_replicate h]
  have hs' : 0 < s := by
    rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hs) with h | h
    · exact lt_of_lt_of_le (by decide : 0 < 2) (two_le_of_mem_cycleType h)
    · simpa [Multiset.eq_of_mem_replicate h]
  have hl : ((r.lcm s : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hr' hs').ne'
  have hg := congrArg (fun x : ℕ => (x : ℚ)) (Nat.gcd_mul_lcm r s)
  push_cast at hg ⊢
  field_simp
  linear_combination ((gridParts g.1).count r : ℚ) * ((gridParts g.2).count s : ℚ) * -hg

private noncomputable def gridFixedEquiv {n m k : ℕ} (g : GridSym n m) :
    MulAction.fixedBy (Grid n m → Fin k) g ≃ (GridCycles (gridPerm g) → Fin k) where
  toFun f := Quotient.lift f.val (by
    intro x y h
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    have hf (x : Grid n m) : f.val (gridPerm g x) = f.val x := by
      have hh := congrFun (MulAction.mem_fixedBy.mp f.property) (gridPerm g x)
      change f.val ((gridPerm g).symm (gridPerm g x)) = f.val (gridPerm g x) at hh
      simpa using hh.symm
    clear h
    symm
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', mul_apply, hf, ih])
  invFun f := ⟨fun x => f (Quotient.mk _ x), MulAction.mem_fixedBy.mpr (funext fun x =>
    congrArg f (Quotient.sound (s := SameCycle.setoid (gridPerm g))
      (SameCycle.symm ⟨-1, by
        change (gridPerm g ^ (-1 : ℤ)) x = gridPerm g⁻¹ x
        rw [zpow_neg_one]
        rfl⟩)))⟩
  left_inv f := Subtype.ext rfl
  right_inv f := funext fun x => Quotient.inductionOn x fun _ => rfl

private def gridPart {n : ℕ} (p : Perm (Fin n)) : Nat.Partition n where
  parts := gridParts p
  parts_pos := by
    intro r hr
    rcases Multiset.mem_add.mp hr with h | h
    · exact lt_of_lt_of_le (by decide : 0 < 2) (two_le_of_mem_cycleType h)
    · simpa [Multiset.eq_of_mem_replicate h]
  parts_sum := by
    have h : p.cycleType.sum ≤ n := by simpa using p.sum_cycleType_le
    simp [gridParts]
    omega

private lemma gridPartFilter {n : ℕ} (p : Perm (Fin n)) :
    (gridPart p).parts.filter (2 ≤ ·) = p.cycleType := by
  change (gridParts p).filter (2 ≤ ·) = _
  rw [gridParts, Multiset.filter_add,
    Multiset.filter_eq_self.mpr (fun _ h => two_le_of_mem_cycleType h),
    Multiset.filter_eq_nil.mpr (fun r h => by
      rw [Multiset.eq_of_mem_replicate h]
      decide), add_zero]

private lemma gridPartFiber {n : ℕ} (p : Perm (Fin n)) (q : Nat.Partition n) :
    gridPart p = q ↔ p.cycleType = q.parts.filter (2 ≤ ·) := by
  constructor
  · intro h
    rw [← h, gridPartFilter]
  · intro h
    have hs : q.parts.filter (fun r => ¬2 ≤ r) = Multiset.replicate
        (q.parts.filter (fun r => ¬2 ≤ r)).card 1 := by
      apply Multiset.eq_replicate.mpr
      exact ⟨rfl, fun r hr => by
        obtain ⟨hm, hb⟩ := Multiset.mem_filter.mp hr
        have := q.parts_pos hm
        omega⟩
    have he := Multiset.filter_add_not (2 ≤ ·) q.parts
    rw [hs, ← h] at he
    have hn := congrArg Multiset.sum he
    simp [q.parts_sum] at hn
    apply Nat.Partition.ext
    change gridParts p = q.parts
    rw [← he]
    unfold gridParts
    simp only [Fintype.card_fin]
    have hn' : n - p.cycleType.sum = (q.parts.filter (fun r => ¬2 ≤ r)).card := by
      simp
      omega
    rw [hn']

private lemma gridCentralizer {n : ℕ} (p : Perm (Fin n)) :
    partitionCentralizer (gridPart p) =
      (n - p.cycleType.sum).factorial * p.cycleType.prod *
        ∏ r ∈ p.cycleType.toFinset, (p.cycleType.count r).factorial := by
  have h1 : 1 ∉ p.cycleType.toFinset := fun h =>
    (lt_irrefl 1) (one_lt_of_mem_cycleType (Multiset.mem_toFinset.mp h))
  unfold partitionCentralizer
  change (gridParts p).prod * (∏ r ∈ (gridParts p).toFinset, ((gridParts p).count r).factorial) = _
  unfold gridParts
  rw [Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one, Fintype.card_fin]
  let t := p.cycleType
  let d := n - t.sum
  change t.prod * (∏ r ∈ (t + Multiset.replicate d 1).toFinset, ((t + Multiset.replicate d 1).count r).factorial) =
    d.factorial * t.prod * ∏ r ∈ t.toFinset, (t.count r).factorial
  have hprod :
      (∏ r ∈ (t + Multiset.replicate d 1).toFinset, ((t + Multiset.replicate d 1).count r).factorial) =
        ∏ r ∈ insert 1 t.toFinset, ((t + Multiset.replicate d 1).count r).factorial := by
    apply Finset.prod_subset
    · intro r hr
      simp only [Multiset.mem_toFinset, Multiset.mem_add] at hr
      rcases hr with h | h
      · exact Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr h)
      · exact Finset.mem_insert.mpr (Or.inl (Multiset.eq_of_mem_replicate h))
    · intro r _ hr
      simp [Multiset.count_eq_zero_of_notMem (Multiset.mem_toFinset.not.mp hr)]
  rw [hprod]
  rw [Finset.prod_insert h1]
  have hz : t.count 1 = 0 := Multiset.count_eq_zero_of_notMem (Multiset.mem_toFinset.not.mp h1)
  simp only [Multiset.count_add, Multiset.count_replicate_self,
    hz, zero_add]
  rw [← mul_assoc, mul_comm t.prod d.factorial]
  congr 1
  apply Finset.prod_congr rfl
  intro r hr
  have : 1 ≠ r := by rintro rfl; exact h1 hr
  simp [Multiset.count_replicate, this]

private lemma gridPartitionSum (n : ℕ) (F : Nat.Partition n → ℚ) :
    (∑ p : Perm (Fin n), F (gridPart p)) =
      ∑ q : Nat.Partition n, (n.factorial : ℚ) * F q / partitionCentralizer q := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ gridPart (fun p : Perm (Fin n) => F (gridPart p))]
  apply Finset.sum_congr rfl
  intro q hq
  let t := q.parts.filter (2 ≤ ·)
  have ht : t.sum ≤ n := by
    have hh := congrArg Multiset.sum (Multiset.filter_add_not (2 ≤ ·) q.parts)
    simp only [Multiset.sum_add, q.parts_sum] at hh
    change t.sum + _ = n at hh
    omega
  have hp : ∀ r ∈ t, 2 ≤ r := fun _ h => (Multiset.mem_filter.mp h).2
  obtain ⟨p, hpt⟩ := (exists_with_cycleType_iff (Fin n)).mpr ⟨by simpa using ht, hp⟩
  have hpq := (gridPartFiber p q).mpr hpt
  have hz := gridCentralizer p
  rw [hpq, hpt] at hz
  have hh := card_of_cycleType_mul_eq (Fin n) t
  rw [Fintype.card_fin, if_pos (And.intro ht hp), ← hz] at hh
  have hf : ∀ a ∈ Finset.univ.filter (fun a : Perm (Fin n) => gridPart a = q),
      F (gridPart a) = F q := fun a ha => congrArg F (Finset.mem_filter.mp ha).2
  rw [Finset.sum_congr rfl hf, Finset.sum_const, nsmul_eq_mul]
  simp_rw [gridPartFiber _ q]
  change ((Finset.univ.filter fun x : Perm (Fin n) => x.cycleType = t).card : ℚ) * F q = _
  have hpos : 0 < partitionCentralizer q := by
    unfold partitionCentralizer
    exact Nat.mul_pos (Multiset.prod_pos (fun _ => q.parts_pos))
      (Finset.prod_pos fun _ _ => Nat.factorial_pos _)
  apply (eq_div_iff (by exact_mod_cast hpos.ne')).mpr
  rw [mul_right_comm, ← Nat.cast_mul, hh]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_291012_c2.main := by
  classical
  intro n m k
  let X := Grid n m → Fin k
  letI : Fintype (MulAction.orbitRel.Quotient (GridSym n m) X) := Fintype.ofFinite _
  letI (g : GridSym n m) : Fintype (GridCycles (gridPerm g)) := Fintype.ofFinite _
  have h (g : GridSym n m) : Fintype.card (GridCycles (gridPerm g)) =
      productCycleCount (gridPart g.1) (gridPart g.2) := by
    have hh := gridProdCycles g
    push_cast at hh ⊢
    exact_mod_cast hh
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (GridSym n m) X
  have hf (g : GridSym n m) : Fintype.card (MulAction.fixedBy X g) =
      k ^ productCycleCount (gridPart g.1) (gridPart g.2) := by
    rw [Fintype.card_congr (gridFixedEquiv (k := k) g), Fintype.card_fun, Fintype.card_fin, h]
  simp_rw [hf] at hb
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin] at hb
  rw [Nat.card_congr (gridOrbits n m k), Nat.card_eq_fintype_card]
  have hq := (congrArg (fun a : ℕ => (a : ℚ)) hb).symm
  push_cast at hq
  rw [← eq_div_iff (show ((n.factorial : ℚ) * m.factorial) ≠ 0 by positivity)] at hq
  rw [hq, Fintype.sum_prod_type]
  have hs (p : Perm (Fin n)) := gridPartitionSum m
    (fun q => (k : ℚ) ^ productCycleCount (gridPart p) q)
  simp_rw [hs]
  rw [gridPartitionSum n (fun p => ∑ q : Nat.Partition m,
    (m.factorial : ℚ) * (k : ℚ) ^ productCycleCount p q / partitionCentralizer q)]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q hq
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  have hm : (m.factorial : ℚ) ≠ 0 := by positivity
  field_simp [hn, hm] <;> ring
