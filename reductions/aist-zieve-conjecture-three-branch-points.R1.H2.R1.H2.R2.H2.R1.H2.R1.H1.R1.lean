import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1

-- Higher-genus h = 1 Zieve conjecture (min(r2) = 3, d >= 12) -- p = q = 4 Resolution & 4-Way Regime Reduction
-- Credit: @pokemonlover1234
--
-- Unconditionally resolves the infinite family 2 in a, p = q = 4 across all d >= 12
-- via a K_{3,3} bipartite-darts lifting engine (HasBipartiteDarts + lift_opA_sameCycle_iff)
-- seeded by four concrete Fin 10 base maps (p4q4_base_B1..B4).
-- Normalizes the triple by cyclic/swap symmetry so the first multiset a has r2(a) = 3, and
-- splits the remaining non-OrthoBowTie residual losslessly into four disjoint subcases:
-- - H1: 2 in a and (3 in a, or 5 <= p with sB + sC >= 2, non-const+1, non-both-spread-1)
-- - H2: 2 in a, 3 notin a, a.count 4 < 2, and (sB + sC <= 1 or const+1 or both-spread-1)
-- - H3: 2 notin a and 3 in a (r2(a) = 3)
-- - H4: 2 notin a and 3 notin a (all non-unit cycles of a have length >= 4)

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private noncomputable def orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    Finset α := by
  classical
  exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) : ℕ :=
  (orbSet p a).card

private lemma mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] {p : Perm α} {a x : α} :
    x ∈ orbSet p a ↔ p.SameCycle a x := by
  classical
  simp [orbSet]

private lemma orbSet_eq_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : orbSet p a = orbSet p b := by
  ext x
  simp only [mem_orbSet]
  exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

private lemma orbSet_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : ¬ p.SameCycle a b) : Disjoint (orbSet p a) (orbSet p b) := by
  rw [Finset.disjoint_left]
  intro x ha hb
  exact h ((mem_orbSet.mp ha).trans (mem_orbSet.mp hb).symm)

private lemma orbSet_eq_singleton {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a = a) : orbSet p a = {a} := by
  ext x
  simp only [mem_orbSet, Finset.mem_singleton]
  exact ⟨fun hx => (hx.eq_of_left h).symm, fun hx => hx ▸ SameCycle.refl p a⟩

private lemma orbSet_eq_support_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : orbSet p a = (p.cycleOf a).support := by
  classical
  ext x
  rw [mem_orbSet, mem_support_cycleOf_iff]
  exact ⟨fun hx => ⟨hx, mem_support.mpr h⟩, fun ⟨hx, _⟩ => hx⟩

private lemma oL_eq_one_iff {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p a = 1 ↔ p a = a := by
  classical
  constructor
  · intro h1
    by_contra hne
    have hcyc : (p.cycleOf a).IsCycle := isCycle_cycleOf p hne
    have h2 : 2 ≤ (p.cycleOf a).support.card := hcyc.two_le_card_support
    rw [← orbSet_eq_support_cycleOf hne] at h2
    change 2 ≤ oL p a at h2
    omega
  · intro h
    simp [oL, orbSet_eq_singleton h]

private lemma oL_eq_card_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : oL p a = (p.cycleOf a).support.card := by
  simp [oL, orbSet_eq_support_cycleOf h]

private lemma oL_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : oL p a = oL p b := by
  simp [oL, orbSet_eq_of_sameCycle h]

private lemma cycleType_sum_le {d : ℕ} (p : Perm (Fin d)) : p.cycleType.sum ≤ d := by
  rw [sum_cycleType]
  simpa using Finset.card_le_univ p.support

private lemma perm_apply_inv {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x) = x :=
  p.apply_symm_apply x

private lemma perm_inv_apply {α : Type*} (p : Perm α) (x : α) : p⁻¹ (p x) = x :=
  p.symm_apply_apply x

private lemma sameCycle_of_nat_pow {α : Type*} {p : Perm α} {a b : α} {k : ℕ}
    (hk : (p ^ k) a = b) : p.SameCycle a b :=
  ⟨(k : ℤ), by simpa [zpow_natCast] using hk⟩

private lemma sameCycle_swap_mul {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (swap a b * p).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  classical
  let q : Perm α := swap a b * p
  have hstep : ∀ u : α, ∀ n : ℕ, (∀ k < n, (p ^ k) u ≠ p⁻¹ a ∧ (p ^ k) u ≠ p⁻¹ b) →
      (q ^ n) u = (p ^ n) u := by
    intro u n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hr
      have ihn : (q ^ n) u = (p ^ n) u := ih (fun k hk => hr k (Nat.lt_succ_of_lt hk))
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihn]
      have hna : p ((p ^ n) u) ≠ a := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).1 this
      have hnb : p ((p ^ n) u) ≠ b := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).2 this
      change swap a b (p ((p ^ n) u)) = p ((p ^ n) u)
      exact swap_apply_of_ne_of_ne hna hnb
  have hqa : ∀ y, p.SameCycle a y → q.SameCycle a y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) a = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) a = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) a ≠ p⁻¹ a ∧ (p ^ k) a ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        have h1 : (p ^ (k + 1)) a = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) a = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) a) = (p ^ n) a := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) a = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact sameCycle_of_nat_pow h1
    exact sameCycle_of_nat_pow (by rw [hstep a n hr, hn])
  have hqab : q.SameCycle a b := by
    have hp : p.SameCycle a (p⁻¹ a) := ⟨-1, by simp⟩
    have h1 : q.SameCycle a (p⁻¹ a) := hqa (p⁻¹ a) hp
    have h2 : q (p⁻¹ a) = b := by
      change swap a b (p (p⁻¹ a)) = b
      rw [perm_apply_inv p, swap_apply_left]
    exact h1.trans ⟨1, by simpa using h2⟩
  have hqb : ∀ y, p.SameCycle b y → q.SameCycle b y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) b = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) b = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) b ≠ p⁻¹ a ∧ (p ^ k) b ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) b = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact (sameCycle_of_nat_pow h1).symm
      · intro h
        have h1 : (p ^ (k + 1)) b = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) b = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) b) = (p ^ n) b := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
    exact sameCycle_of_nat_pow (by rw [hstep b n hr, hn])
  have hclosed : ∀ u, (p.SameCycle a u ∨ p.SameCycle b u) →
      (p.SameCycle a (q u) ∨ p.SameCycle b (q u)) := by
    intro u hu
    change p.SameCycle a (swap a b (p u)) ∨ p.SameCycle b (swap a b (p u))
    by_cases h1 : p u = a
    · rw [h1, swap_apply_left]; exact Or.inr (SameCycle.refl p b)
    · by_cases h2 : p u = b
      · rw [h2, swap_apply_right]; exact Or.inl (SameCycle.refl p a)
      · rw [swap_apply_of_ne_of_ne h1 h2]
        rcases hu with ha | hb
        · exact Or.inl (sameCycle_apply_right.mpr ha)
        · exact Or.inr (sameCycle_apply_right.mpr hb)
  have hpow : ∀ n : ℕ, p.SameCycle a ((q ^ n) a) ∨ p.SameCycle b ((q ^ n) a) := by
    intro n
    induction n with
    | zero => exact Or.inl (SameCycle.refl p a)
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hclosed _ ih
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := hx.exists_nat_pow_eq
    rw [← hn]
    exact hpow n
  · intro hx
    rcases hx with ha | hb
    · exact hqa x ha
    · exact hqab.trans (hqb x hb)

private lemma sameCycle_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (swap a b * p).SameCycle x y ↔ p.SameCycle x y := by
  have hfix : ∀ z, p.SameCycle x z → (swap a b * p) z = p z := by
    intro z hz
    change swap a b (p z) = p z
    apply swap_apply_of_ne_of_ne
    · intro h; exact ha (h ▸ sameCycle_apply_right.mpr hz).symm
    · intro h; exact hb (h ▸ sameCycle_apply_right.mpr hz).symm
  have hpow : ∀ k : ℕ, ((swap a b * p) ^ k) x = (p ^ k) x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      exact hfix _ (sameCycle_of_nat_pow rfl)
  constructor
  · intro hq
    obtain ⟨n, hn⟩ := hq.exists_nat_pow_eq
    rw [hpow n] at hn
    exact sameCycle_of_nat_pow hn
  · intro hp
    obtain ⟨n, hn⟩ := hp.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [hpow n, hn])

private lemma sameCycle_mul_swap {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (p * swap a b).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  intro x
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle a x ↔
      (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ a)) = x
      rw [hk, perm_apply_inv p]
  rw [h1]
  have hpa : (swap a b * p).SameCycle a (p⁻¹ a) :=
    (sameCycle_swap_mul p hab (p⁻¹ a)).mpr (Or.inl ⟨-1, by simp⟩)
  have h2 : (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) ↔ (swap a b * p).SameCycle a (p⁻¹ x) :=
    ⟨fun h => hpa.trans h, fun h => hpa.symm.trans h⟩
  rw [h2, sameCycle_swap_mul p hab (p⁻¹ x)]
  simp [sameCycle_symm_apply_right]

private lemma sameCycle_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (p * swap a b).SameCycle x y ↔ p.SameCycle x y := by
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle x y ↔
      (swap a b * p).SameCycle (p⁻¹ x) (p⁻¹ y) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ x)) = y
      rw [hk, perm_apply_inv p]
  rw [h1]
  have ha' : ¬ p.SameCycle a (p⁻¹ x) := fun h => ha (sameCycle_symm_apply_right.mp h)
  have hb' : ¬ p.SameCycle b (p⁻¹ x) := fun h => hb (sameCycle_symm_apply_right.mp h)
  rw [sameCycle_swap_mul_other p ha' hb']
  exact ⟨fun h => by
      have := sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
      simpa using this,
    fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma oL_swap_mul_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (swap a b * p) a = oL p a + oL p b := by
  have horb : orbSet (swap a b * p) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_mul_swap_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (p * swap a b) a = oL p a + oL p b := by
  have horb : orbSet (p * swap a b) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_mul_swap p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (swap a b * p) x = oL p x := by
  have horb : orbSet (swap a b * p) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_swap_mul_other p ha hb
  simp [oL, horb]

private lemma oL_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (p * swap a b) x = oL p x := by
  have horb : orbSet (p * swap a b) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_mul_swap_other p ha hb
  simp [oL, horb]

private def ext0 {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (p i).succ)
  invFun := Fin.cases 0 (fun i => (p⁻¹ i).succ)
  left_inv := Fin.cases rfl (fun i => by simp)
  right_inv := Fin.cases rfl (fun i => by simp)

private lemma ext0_zero {m : ℕ} (p : Perm (Fin m)) : ext0 p 0 = 0 := rfl

private lemma ext0_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ext0 p i.succ = (p i).succ := rfl

private lemma ext0_one {m : ℕ} : ext0 (1 : Perm (Fin m)) = 1 := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_mul {m : ℕ} (p q : Perm (Fin m)) : ext0 (p * q) = ext0 p * ext0 q := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_pow {m : ℕ} (p : Perm (Fin m)) (k : ℕ) :
    ext0 (p ^ k) = (ext0 p) ^ k := by
  induction k with
  | zero => exact ext0_one
  | succ k ih => rw [pow_succ, pow_succ, ext0_mul, ih]

private lemma ext0_sameCycle_succ {m : ℕ} (p : Perm (Fin m)) (i j : Fin m) :
    (ext0 p).SameCycle i.succ j.succ ↔ p.SameCycle i j := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← ext0_pow, ext0_succ] at hk
    exact sameCycle_of_nat_pow (Fin.succ_injective _ hk)
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [← ext0_pow, ext0_succ, hk])

private lemma ext0_not_sameCycle_zero {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ¬ (ext0 p).SameCycle i.succ 0 := by
  intro h
  have := h.symm.eq_of_left (ext0_zero p)
  exact Fin.succ_ne_zero i this.symm

private lemma ext0_oL_zero {m : ℕ} (p : Perm (Fin m)) : oL (ext0 p) 0 = 1 :=
  (oL_eq_one_iff (ext0 p) 0).mpr (ext0_zero p)

private lemma ext0_oL_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    oL (ext0 p) i.succ = oL p i := by
  have hbij : orbSet (ext0 p) i.succ = (orbSet p i).image Fin.succ := by
    ext x
    refine Fin.cases ?_ (fun j => ?_) x
    · simp [mem_orbSet, ext0_not_sameCycle_zero]
    · simp only [mem_orbSet, Finset.mem_image, ext0_sameCycle_succ, Fin.succ_inj]
      exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨k, hk, hkj⟩ => hkj ▸ hk⟩
  simp only [oL, hbij, Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma ext0_cycleType {m : ℕ} (p : Perm (Fin m)) :
    (ext0 p).cycleType = p.cycleType := by
  let f : Fin m ≃ {x : Fin (m + 1) // x ≠ 0} :=
    { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x => x.1.pred x.2
      left_inv := fun i => Fin.pred_succ i
      right_inv := fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
  have h : ext0 p = p.extendDomain f := by
    apply Equiv.ext
    intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · rw [ext0_zero]
      symm
      exact Equiv.Perm.extendDomain_apply_not_subtype p f (b := (0 : Fin (m + 1))) (by simp)
    · rw [ext0_succ]
      symm
      exact Equiv.Perm.extendDomain_apply_image p f i
  rw [h, Equiv.Perm.cycleType_extendDomain f]

private lemma fullCycleType_conj {d : ℕ} (p q : Perm (Fin d)) :
    fullCycleType (q * p * q⁻¹) = fullCycleType p := by
  simp [fullCycleType]

private lemma fullCycleType_inv {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p⁻¹ = fullCycleType p := by
  simp [fullCycleType]

private lemma transitive_iff_yz {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔ ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({y, z} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · have hx : u = (y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
        rw [hx]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.closure_mono (by intro u hu; rcases hu with rfl | rfl <;> simp)
  change (∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))), g i = j) ↔ _
  rw [heq]

private lemma realizable_swap_bc {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = c ∧ fullCycleType z = b ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, by rw [fullCycleType_inv, hx], by rw [fullCycleType_inv, hz],
    by rw [fullCycleType_inv, hy], ?_, ?_⟩
  · have h1 : y * z = x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
    have h2 : z⁻¹ * y⁻¹ = x := by
      have := congrArg Inv.inv h1
      simpa [mul_inv_rev] using this
    rw [mul_assoc, h2, inv_mul_cancel]
  · intro i j
    rcases htr i j with ⟨g, hg, hgj⟩
    refine ⟨g, ?_, hgj⟩
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({u⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, z⁻¹, u⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, u⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    exact hsub hg

private lemma fullCycleType_swap_mul {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (swap a b * p) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  classical
  let q := swap a b * p
  have hne : a ≠ b := fun h => hab (h ▸ SameCycle.refl p a)
  let ca := p.cycleOf a
  let cb := p.cycleOf b
  let qa := q.cycleOf a
  let r := p * ca⁻¹ * cb⁻¹
  have hca_inv : ∀ x, p.SameCycle a x → ca⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle a (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hca_inv_not : ∀ x, ¬ p.SameCycle a x → ca⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hcb_inv : ∀ x, p.SameCycle b x → cb⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle b (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hcb_inv_not : ∀ x, ¬ p.SameCycle b x → cb⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hdisj_ab : ca.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle a x
    · right; exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
    · left; exact cycleOf_apply_of_not_sameCycle hx
  have hr_a : ∀ x, p.SameCycle a x → r x = x := by
    intro x hx
    have hnb : ¬ p.SameCycle b x := fun h => hab (hx.trans h.symm)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv_not x hnb, hca_inv x hx, perm_apply_inv p]
  have hr_b : ∀ x, p.SameCycle b x → r x = x := by
    intro x hx
    have hna : ¬ p.SameCycle a x := fun h => hab (h.trans hx.symm)
    have hna' : ¬ p.SameCycle a (p⁻¹ x) := fun h => hna (sameCycle_symm_apply_right.mp h)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv x hx, hca_inv_not (p⁻¹ x) hna', perm_apply_inv p]
  have hdisj_ra : r.Disjoint ca := by
    intro x
    by_cases hx : p.SameCycle a x
    · exact Or.inl (hr_a x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hdisj_rb : r.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle b x
    · exact Or.inl (hr_b x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hp_eq : p = ca * cb * r := by
    have h1 : ca * cb = cb * ca := hdisj_ab.commute
    have h2 : r * ca = ca * r := hdisj_ra.commute
    have h3 : r * cb = cb * r := hdisj_rb.commute
    have h4 : ca * cb⁻¹ = cb⁻¹ * ca := hdisj_ab.inv_right.commute
    calc p = p * (ca⁻¹ * ca) * (cb⁻¹ * cb) := by simp
      _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by
        calc p * (ca⁻¹ * ca) * (cb⁻¹ * cb)
          = p * ca⁻¹ * (ca * cb⁻¹) * cb := by simp [mul_assoc]
          _ = p * ca⁻¹ * (cb⁻¹ * ca) * cb := by rw [h4]
          _ = (p * ca⁻¹ * cb⁻¹) * (ca * cb) := by simp [mul_assoc]
          _ = (p * ca⁻¹ * cb⁻¹) * (cb * ca) := by rw [h1]
          _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by simp [mul_assoc]
      _ = r * cb * ca := rfl
      _ = cb * r * ca := by rw [h3]
      _ = cb * (r * ca) := by rw [mul_assoc]
      _ = cb * (ca * r) := by rw [h2]
      _ = (cb * ca) * r := by rw [← mul_assoc]
      _ = (ca * cb) * r := by rw [h1]
  have horb_q : orbSet q a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  have hqa_ne : q a ≠ a := by
    intro h
    have hqab : q.SameCycle a b := (sameCycle_swap_mul p hab b).mpr (Or.inr (SameCycle.refl p b))
    exact hne (hqab.eq_of_left h)
  have hqa_cyc : qa.IsCycle := isCycle_cycleOf q hqa_ne
  have hqa_card : qa.support.card = oL p a + oL p b := by
    rw [← orbSet_eq_support_cycleOf hqa_ne, horb_q,
      Finset.card_union_of_disjoint (orbSet_disjoint hab)]
    rfl
  have hdisj_qar : qa.Disjoint r := by
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · rcases hx with ha | hb
      · exact Or.inr (hr_a x ha)
      · exact Or.inr (hr_b x hb)
    · left
      exact cycleOf_apply_of_not_sameCycle (fun h => hx ((sameCycle_swap_mul p hab x).mp h))
  have hq_eq : q = qa * r := by
    apply Equiv.ext
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · have hrx : r x = x := by rcases hx with ha | hb; exact hr_a x ha; exact hr_b x hb
      have hqx : q.SameCycle a x := (sameCycle_swap_mul p hab x).mpr hx
      change q x = qa (r x)
      rw [hrx, hqx.cycleOf_apply]
    · push Not at hx
      have hrx : r x = p x := by
        change p (ca⁻¹ (cb⁻¹ x)) = p x
        rw [hcb_inv_not x hx.2, hca_inv_not x hx.1]
      have hnq : ¬ q.SameCycle a (p x) := fun h => by
        rcases (sameCycle_swap_mul p hab (p x)).mp h with h1 | h2
        · exact hx.1 (sameCycle_apply_right.mp h1)
        · exact hx.2 (sameCycle_apply_right.mp h2)
      have hqapx : qa (p x) = p x := cycleOf_apply_of_not_sameCycle hnq
      have hqx : q x = p x := by
        change swap a b (p x) = p x
        apply swap_apply_of_ne_of_ne
        · intro h; exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
        · intro h; exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
      change q x = qa (r x)
      rw [hrx, hqapx, hqx]
  have hq_ct : q.cycleType = {oL p a + oL p b} + r.cycleType := by
    rw [hq_eq, hdisj_qar.cycleType_mul, hqa_cyc.cycleType, hqa_card]
  have hp_ct : p.cycleType = ca.cycleType + cb.cycleType + r.cycleType := by
    have hdisj_abr : (ca * cb).Disjoint r := hdisj_ra.symm.mul_left hdisj_rb.symm
    rw [hp_eq, hdisj_abr.cycleType_mul, hdisj_ab.cycleType_mul]
  have hunit : ∀ u : Fin d,
      (p.cycleOf u).cycleType + (if p u = u then {1} else 0) = {oL p u} ∧
      (p.cycleOf u).cycleType.sum + (if p u = u then 1 else 0) = oL p u := by
    intro u
    by_cases hu : p u = u
    · have h1 : p.cycleOf u = 1 := (cycleOf_eq_one_iff p).mpr hu
      have h2 : oL p u = 1 := (oL_eq_one_iff p u).mpr hu
      simp [hu, h1, h2]
    · have h1 : (p.cycleOf u).IsCycle := isCycle_cycleOf p hu
      have h2 : oL p u = (p.cycleOf u).support.card := oL_eq_card_cycleOf hu
      simp [hu, h1.cycleType, h2]
  have hua := hunit a
  have hub := hunit b
  have hqle := cycleType_sum_le q
  have hple := cycleType_sum_le p
  have hfix_cnt : (if p a = a then 1 else 0) + (if p b = b then 1 else 0) +
      (d - q.cycleType.sum) = d - p.cycleType.sum := by
    have h1 : q.cycleType.sum = oL p a + oL p b + r.cycleType.sum := by rw [hq_ct]; simp
    have h2 : p.cycleType.sum = ca.cycleType.sum + cb.cycleType.sum + r.cycleType.sum := by
      rw [hp_ct]; simp [add_assoc]
    have h3 : ca.cycleType.sum + (if p a = a then 1 else 0) = oL p a := hua.2
    have h4 : cb.cycleType.sum + (if p b = b then 1 else 0) = oL p b := hub.2
    omega
  have hrep : Multiset.replicate (d - p.cycleType.sum) 1 =
      (if p a = a then {1} else 0) + (if p b = b then {1} else 0) +
      Multiset.replicate (d - q.cycleType.sum) 1 := by
    rw [← hfix_cnt, Multiset.replicate_add, Multiset.replicate_add]
    congr 1; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  change q.cycleType + Multiset.replicate (d - q.cycleType.sum) 1 + {oL p a, oL p b} =
    p.cycleType + Multiset.replicate (d - p.cycleType.sum) 1 + {oL p a + oL p b}
  rw [hrep, hq_ct, hp_ct]
  have hpair : ({oL p a, oL p b} : Multiset ℕ) = {oL p a} + {oL p b} := rfl
  rw [hpair, ← hua.1, ← hub.1]
  simp only [ca, cb]
  abel

private lemma fullCycleType_mul_swap {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (p * swap a b) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  have h : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [h, fullCycleType_conj]
  exact fullCycleType_swap_mul p hab

private lemma ext0_fullCycleType {m : ℕ} (p : Perm (Fin m)) :
    fullCycleType (ext0 p) = fullCycleType p + {1} := by
  have hle := cycleType_sum_le p
  simp only [fullCycleType, ext0_cycleType]
  have hsub : m + 1 - p.cycleType.sum = (m - p.cycleType.sum) + 1 := by omega
  rw [hsub, Multiset.replicate_add, Multiset.replicate_one, add_assoc]

/-- Cyclic rotation of realizability `(a, b, c) -> (b, c, a)`. -/
private lemma realizable_rot_abc {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = b ∧ fullCycleType y = c ∧ fullCycleType z = a ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hxyz' : y * z * x = 1 := by
    calc y * z * x = x⁻¹ * (x * y * z) * x := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive y z x := by
    have hset : ({x, y, z} : Set (Perm (Fin d))) = {y, z, x} := by
      ext g; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    intro i j
    rcases htr i j with ⟨g, hg, hgi⟩
    exact ⟨g, hset ▸ hg, hgi⟩
  exact ⟨y, z, x, hfy, hfz, hfx, hxyz', htr'⟩

private lemma lift_opA {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' = fullCycleType x + {1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) := by
  intro t x' y' z'
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = t * ext0 x * (t * t) * ext0 y * ext0 z * t := by
          simp only [x', y', z', mul_assoc]
      _ = t * (ext0 x * ext0 y * ext0 z) * t := by simp [t, mul_assoc]
      _ = t * ext0 (x * y * z) * t := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one, mul_one]; simp [t]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : y' 0 = u.succ := by simp [y', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ?_⟩
      · by_cases hay : y a = u
        · exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_succ, ext0_zero, hay]⟩
        · have hne : (y a).succ ≠ u.succ := fun h => hay (Fin.succ_injective _ h)
          exact ⟨y', hy', by simp [y', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
      · by_cases hau : a = u
        · subst hau
          exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_zero, ext0_succ]⟩
        · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
          exact ⟨z', hz', by simp [z', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' = fullCycleType x + {1} := by
    have htinv : t = t⁻¹ := by simp [t]
    rw [show x' = t * ext0 x * t⁻¹ by rw [← htinv], fullCycleType_conj, ext0_fullCycleType]
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_swap_mul (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_mul_swap (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  refine ⟨hmul, htr', hfx, hfy, hfz, ?_, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]

private def formPermProd {d : ℕ} : List (List (Fin d)) → Perm (Fin d)
  | [] => 1
  | l :: ls => l.formPerm * formPermProd ls

private lemma formPermProd_apply_ne {d : ℕ} (L : List (List (Fin d))) (x : Fin d)
    (hne : formPermProd L x ≠ x) : ∃ l ∈ L, x ∈ l := by
  induction L with
  | nil => simp [formPermProd] at hne
  | cons l ls ih =>
    by_cases hls : formPermProd ls x = x
    · refine ⟨l, by simp, ?_⟩
      by_contra hnot
      have hl : l.formPerm x ≠ x := by
        simpa [formPermProd, Perm.mul_apply, hls] using hne
      exact hl (List.formPerm_apply_of_notMem hnot)
    · rcases ih hls with ⟨l', hl', hxl'⟩
      exact ⟨l', List.mem_cons_of_mem _ hl', hxl'⟩

private lemma cycleType_formPermProd {d : ℕ} (L : List (List (Fin d)))
    (hnodup : ∀ l ∈ L, l.Nodup) (hlen : ∀ l ∈ L, 2 ≤ l.length)
    (hdisj : L.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2)) :
    (formPermProd L).cycleType = (L.map List.length : Multiset ℕ) := by
  induction L with
  | nil => simp [formPermProd]
  | cons l ls ih =>
    rw [List.pairwise_cons] at hdisj
    have hl_nd : l.Nodup := hnodup l (by simp)
    have hl_len : 2 ≤ l.length := hlen l (by simp)
    have hdisj_perm : Equiv.Perm.Disjoint l.formPerm (formPermProd ls) := by
      intro x
      by_cases hx : x ∈ l
      · right; by_contra hne
        rcases formPermProd_apply_ne ls x hne with ⟨l', hl', hxl'⟩
        exact hdisj.1 l' hl' x hx hxl'
      · left; exact List.formPerm_apply_of_notMem hx
    have hcyc : l.formPerm.cycleType = {l.length} := by
      have hc := (List.isCycle_formPerm hl_nd hl_len).cycleType
      have hcard : l.formPerm.support.card = l.length := by
        rw [List.support_formPerm_of_nodup l hl_nd
          (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
        exact List.toFinset_card_of_nodup hl_nd
      rw [hc, hcard]
    have hih := ih (fun l' hl' => hnodup l' (List.mem_cons_of_mem _ hl'))
      (fun l' hl' => hlen l' (List.mem_cons_of_mem _ hl')) hdisj.2
    simp only [formPermProd, hdisj_perm.cycleType_mul, hcyc, hih, List.map_cons,
      Multiset.singleton_add]
    rfl

private def applyPath {d : ℕ} (y z : Perm (Fin d)) : List Bool → Perm (Fin d)
  | [] => 1
  | false :: ps => y * applyPath y z ps
  | true :: ps => z * applyPath y z ps

private def evalPath {d : ℕ} (y z : Perm (Fin d)) : List Bool → Fin d → Fin d
  | [], v => v
  | false :: ps, v => y (evalPath y z ps v)
  | true :: ps, v => z (evalPath y z ps v)

private lemma applyPath_eq_evalPath {d : ℕ} (y z : Perm (Fin d)) (ps : List Bool) (v : Fin d) :
    applyPath y z ps v = evalPath y z ps v := by
  induction ps with
  | nil => rfl
  | cons b ps ih => cases b <;> simp [applyPath, evalPath, ih]

private lemma applyPath_mem {d : ℕ} (y z : Perm (Fin d)) (ps : List Bool) :
    applyPath y z ps ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))) := by
  induction ps with
  | nil => exact Subgroup.one_mem _
  | cons b ps ih =>
    cases b
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) ih
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) ih

private def evalPathFun {d : ℕ} (fy fz : Fin d → Fin d) : List Bool → Fin d → Fin d
  | [], v => v
  | false :: ps, v => fy (evalPathFun fy fz ps v)
  | true :: ps, v => fz (evalPathFun fy fz ps v)

private lemma evalPath_eq_evalPathFun {d : ℕ} (y z : Perm (Fin d)) (fy fz : Fin d → Fin d)
    (hy : ∀ v, y v = fy v) (hz : ∀ v, z v = fz v) (ps : List Bool) (v : Fin d) :
    evalPath y z ps v = evalPathFun fy fz ps v := by
  induction ps with
  | nil => rfl
  | cons b ps ih => cases b <;> simp [evalPath, evalPathFun, hy, hz, ih]

private lemma fullCycleType_of_formPermProd {d : ℕ} (p : Perm (Fin d))
    (L : List (List (Fin d))) (hp : p = formPermProd L)
    (hnodup : ∀ l ∈ L, l.Nodup) (hlen : ∀ l ∈ L, 2 ≤ l.length)
    (hdisj : L.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2)) :
    fullCycleType p = (L.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (L.map List.length).sum) 1 := by
  subst hp
  simp only [fullCycleType, cycleType_formPermProd L hnodup hlen hdisj, Multiset.sum_coe]

private lemma mkBaseOrbit {d : ℕ} (x : Perm (Fin d)) (fx : Fin d → Fin d)
    (hfx_val : ∀ v : Fin d, x v = fx v)
    (u : Fin d) (r : ℕ) (hr : 0 < r)
    (hcyc : (fx^[r]) u = u)
    (hmin : ∀ k : Fin r, 0 < k.val → (fx^[k.val]) u ≠ u) :
    oL x u = r ∧ orbSet x u = Finset.univ.image (fun k : Fin r => (x^[k.val]) u) := by
  have hfx_iter : ∀ n v, (x^[n]) v = (fx^[n]) v := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; exact hfx_val _
  have hcyc' : (x^[r]) u = u := by rw [hfx_iter]; exact hcyc
  have hmin' : ∀ k : Fin r, 0 < k.val → (x^[k.val]) u ≠ u := fun k hk => by rw [hfx_iter]; exact hmin k hk
  have hinj : Function.Injective (fun k : Fin r => (x^[k.val]) u) := by
    intro a b hab
    by_contra hne
    rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h1 : (x^[b.val - a.val]) ((x^[a.val]) u) = (x^[a.val]) u := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]; exact hab.symm
      have h2 : (x^[a.val]) ((x^[b.val - a.val]) u) = (x^[a.val]) u := by
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]; exact h1
      exact hmin' ⟨b.val - a.val, by omega⟩ (show 0 < b.val - a.val by omega)
        ((x.bijective.iterate a.val).1 h2)
    · have h1 : (x^[a.val - b.val]) ((x^[b.val]) u) = (x^[b.val]) u := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]; exact hab
      have h2 : (x^[b.val]) ((x^[a.val - b.val]) u) = (x^[b.val]) u := by
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]; exact h1
      exact hmin' ⟨a.val - b.val, by omega⟩ (show 0 < a.val - b.val by omega)
        ((x.bijective.iterate b.val).1 h2)
  have horb : orbSet x u = Finset.univ.image (fun k : Fin r => (x^[k.val]) u) := by
    ext v; simp only [mem_orbSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hv
      obtain ⟨n, rfl⟩ := hv.exists_nat_pow_eq; refine ⟨⟨n % r, Nat.mod_lt n hr⟩, ?_⟩
      have hper : ∀ m : ℕ, (x ^ (r * m)) u = u := by
        have hrpow : (x ^ r) u = u := by rw [Equiv.Perm.coe_pow]; exact hcyc'
        intro m; induction m with
        | zero => simp
        | succ k ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hrpow, ih]
      have hdiv : n = n % r + r * (n / r) := (Nat.mod_add_div n r).symm
      conv_rhs => rw [hdiv, pow_add, Perm.mul_apply, hper]
      rw [Equiv.Perm.coe_pow]
    · rintro ⟨k, rfl⟩
      exact ⟨(k.val : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
  exact ⟨by rw [oL, horb, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin], horb⟩

private lemma mkBaseTrans {d : ℕ} (hd : 0 < d) (x y z : Perm (Fin d))
    (fy fz fx : Fin d → Fin d) (paths : Fin d → List Bool)
    (hfy_val : ∀ v : Fin d, y v = fy v)
    (hfz_val : ∀ v : Fin d, z v = fz v)
    (hfx_val : ∀ v : Fin d, x v = fx v)
    (hx_eq : ∀ v : Fin d, fy (fz (fx v)) = v)
    (hpaths : ∀ v : Fin d, evalPathFun fy fz (paths v) ⟨0, hd⟩ = v) :
    x * y * z = 1 ∧ Transitive x y z := by
  have hmul_yzx : (y * z) * x = 1 := Equiv.ext fun v => by
    change y (z (x v)) = v
    rw [hfx_val, hfz_val, hfy_val]; exact hx_eq v
  have hxyz : x * y * z = 1 := by
    have hx_inv : x = (y * z)⁻¹ := eq_inv_of_mul_eq_one_right hmul_yzx; rw [hx_inv, mul_assoc, inv_mul_cancel]
  refine ⟨hxyz, ?_⟩; rw [transitive_iff_yz hxyz]
  let u₀ : Fin d := ⟨0, hd⟩
  intro i j
  have hgi : applyPath y z (paths i) u₀ = i := by
    rw [applyPath_eq_evalPath, evalPath_eq_evalPathFun y z fy fz hfy_val hfz_val]; exact hpaths i
  have hgj : applyPath y z (paths j) u₀ = j := by
    rw [applyPath_eq_evalPath, evalPath_eq_evalPathFun y z fy fz hfy_val hfz_val]; exact hpaths j
  refine ⟨applyPath y z (paths j) * (applyPath y z (paths i))⁻¹,
    Subgroup.mul_mem _ (applyPath_mem y z (paths j))
      (Subgroup.inv_mem _ (applyPath_mem y z (paths i))), ?_⟩
  change applyPath y z (paths j) ((applyPath y z (paths i))⁻¹ i) = j
  have hinv : (applyPath y z (paths i))⁻¹ i = u₀ :=
    ((applyPath y z (paths i)).symm_apply_eq).mpr hgi.symm
  rw [hinv, hgj]

-- Write your proof section here (keep 'end <namespace>' at the bottom).

private lemma ortho_card_eq_count_one_add_ge2 {m : Multiset ℕ} (hpos : ∀ x ∈ m, 1 ≤ x) :
    m.card = m.count 1 + (m.filter (2 ≤ ·)).card := by
  have h1 : m.count 1 = (m.filter (fun x => ¬ (2 ≤ x))).card := by
    rw [Multiset.count_eq_card_filter_eq]
    congr 1; apply Multiset.filter_congr
    intro x hx; have := hpos x hx; omega
  rw [h1, add_comm, ← Multiset.card_add, Multiset.filter_add_not]

private lemma exists_sorted_list (M : Multiset ℕ) :
    ∃ L : List ℕ, (L : Multiset ℕ) = M ∧ L.Pairwise (· ≤ ·) := by
  refine ⟨M.sort (· ≤ ·), Multiset.sort_eq M (· ≤ ·), Multiset.pairwise_sort M (· ≤ ·)⟩

/-- Extract the top two elements `W₁ ≥ W₂ ≥ 3` from any `Branch d B` with `r₃(B) ≥ 2`,
    splitting the remainder into `1`s and a sorted `≥ 2` list `Lb` bounded above by `W₂`. -/
private lemma extract_top2_ge3 {d : ℕ} {B : Multiset ℕ}
    (hB : Branch d B) (hr3 : 2 ≤ (B.filter (3 ≤ ·)).card) :
    ∃ (W₁ W₂ sB : ℕ) (Lb : List ℕ),
      3 ≤ W₂ ∧ W₂ ≤ W₁ ∧
      B = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate sB 1) ∧
      Lb.Pairwise (· ≤ ·) ∧
      (∀ x ∈ Lb, 2 ≤ x ∧ x ≤ W₂) ∧
      B.count 1 = sB := by
  -- Split B into ≥ 2 part and 1s
  have hBpos : ∀ x ∈ B, 1 ≤ x := fun x hx => hB.1 x hx
  set B2 := B.filter (2 ≤ ·)
  set sB := B.count 1
  have hB_split : B = B2 + Multiset.replicate sB 1 := by
    ext x
    by_cases hx1 : x = 1
    · subst hx1
      simp only [Multiset.count_add, Multiset.count_filter, B2, sB,
        show ¬ (2 ≤ (1 : ℕ)) by omega, if_false, zero_add, Multiset.count_replicate_self]
    · by_cases hx0 : x = 0
      · subst hx0
        have h0 : B.count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by have := hBpos 0 h; omega)
        simp only [Multiset.count_add, Multiset.count_filter, B2, sB,
          show ¬ (2 ≤ (0 : ℕ)) by omega, if_false, zero_add,
          Multiset.count_replicate, if_neg (by omega : (1 : ℕ) ≠ 0), h0]
      · have hx2 : 2 ≤ x := by omega
        simp only [Multiset.count_add, Multiset.count_filter, B2, sB, if_pos hx2,
          Multiset.count_replicate, if_neg (Ne.symm hx1), add_zero]
  rcases exists_sorted_list B2 with ⟨L, hL_eq, hL_sort⟩
  have hL_ge2 : ∀ x ∈ L, 2 ≤ x := by
    intro x hx
    have hx' : x ∈ B2 := by rw [← hL_eq]; exact Multiset.mem_coe.mpr hx
    exact (Multiset.mem_filter.mp hx').2
  have hL_len : 2 ≤ L.length := by
    have hsub : B.filter (3 ≤ ·) ≤ B2 := by
      rw [Multiset.le_iff_count]; intro x
      simp only [Multiset.count_filter, B2]
      split_ifs <;> omega
    have hc := Multiset.card_le_card hsub
    have hcl : L.length = B2.card := by rw [← Multiset.coe_card, hL_eq]
    omega
  -- Split L = Lb ++ [W₂, W₁]
  set n := L.length
  set W₁ := L[n - 1]'(by omega)
  set W₂ := L[n - 2]'(by omega)
  set Lb := L.take (n - 2)
  have hL_decomp : L = Lb ++ [W₂, W₁] := by
    have h1 := List.take_append_drop (n - 2) L
    have hdrop : L.drop (n - 2) = [W₂, W₁] := by
      apply List.ext_getElem
      · simp [n]; omega
      · intro i hi1 hi2
        have hi : i = 0 ∨ i = 1 := by simp at hi2; omega
        rcases hi with rfl | rfl
        · simp [W₂]
        · simp [W₁, show n - 2 + 1 = n - 1 by omega]
    rw [← hdrop]; exact h1.symm
  have hW₂_le_W₁ : W₂ ≤ W₁ :=
    List.pairwise_iff_getElem.mp hL_sort (n - 2) (n - 1) (by omega) (by omega) (by omega)
  have hLb_sort : Lb.Pairwise (· ≤ ·) := hL_sort.take
  have hLb_props : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ W₂ := by
    intro x hx
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    have hi_len : i < n - 2 := by simp [Lb, n] at hi; omega
    have hget : Lb[i]'hi = L[i]'(by omega) := List.getElem_take
    rw [hget]
    exact ⟨hL_ge2 _ (List.getElem_mem (by omega)),
      List.pairwise_iff_getElem.mp hL_sort i (n - 2) (by omega) (by omega) (by omega)⟩
  have hW₂_ge3 : 3 ≤ W₂ := by
    by_contra hlt
    have hW₂_le2 : W₂ ≤ 2 := by omega
    -- Then at most 1 element of L (namely W₁) is ≥ 3, contradicting hr3!
    have hfilt : (B.filter (3 ≤ ·)).card ≤ 1 := by
      have heq : B.filter (3 ≤ ·) = B2.filter (3 ≤ ·) := by
        ext x; simp only [Multiset.count_filter, B2]; split_ifs <;> omega
      rw [heq, ← hL_eq, hL_decomp]
      have hLb0 : ((Lb : Multiset ℕ).filter (3 ≤ ·)) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro x hx
        have := (hLb_props x (Multiset.mem_coe.mp hx)).2; omega
      have hW₂_not : ¬ (3 ≤ W₂) := by omega
      rw [← Multiset.coe_add, Multiset.filter_add, hLb0, zero_add]
      change (({W₂, W₁} : Multiset ℕ).filter (3 ≤ ·)).card ≤ 1
      simp only [Multiset.insert_eq_cons, Multiset.filter_cons, if_neg hW₂_not, Multiset.filter_singleton]
      split_ifs <;> simp
    omega
  refine ⟨W₁, W₂, sB, Lb, hW₂_ge3, hW₂_le_W₁, ?_, hLb_sort, hLb_props, rfl⟩
  rw [hB_split, ← hL_eq, hL_decomp, ← Multiset.coe_add]
  change ((Lb : Multiset ℕ) + (W₂ ::ₘ W₁ ::ₘ 0)) + Multiset.replicate sB 1 = _
  simp only [← Multiset.singleton_add, add_zero]; abel

/-- Decompose `A` with `Branch d A`, `r₂(A) = 3`, `r₃(A) ≥ 2`, `2 ∈ A` into
    `A = p ::ₘ q ::ₘ 2 ::ₘ replicate sA 1` with `3 ≤ q ≤ p` and `p + q + 2 + sA = d`. -/
private lemma decomp_r2_eq3_2in {d : ℕ} {A : Multiset ℕ}
    (hA : Branch d A) (hr2 : (A.filter (2 ≤ ·)).card = 3)
    (hr3 : 2 ≤ (A.filter (3 ≤ ·)).card) (h2in : 2 ∈ A) :
    ∃ (p q sA : ℕ), 3 ≤ q ∧ q ≤ p ∧
      A = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      p + q + 2 + sA = d ∧ A.count 1 = sA := by
  rcases extract_top2_ge3 hA hr3 with ⟨p, q, sA, La, hq3, hqp, hA_eq, _, hLa_p, hcnt⟩
  have h2_in_A2 : 2 ∈ (p ::ₘ q ::ₘ (La : Multiset ℕ)) := by
    have : 2 ∈ p ::ₘ q ::ₘ ((La : Multiset ℕ) + Multiset.replicate sA 1) := by rwa [← hA_eq]
    simp only [Multiset.mem_cons, Multiset.mem_add] at this ⊢
    rcases this with rfl | rfl | hLa | hrep
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hLa)
    · exfalso; have := Multiset.eq_of_mem_replicate hrep; omega
  have hLa_len : La.length = 1 := by
    have hf : A.filter (2 ≤ ·) = p ::ₘ q ::ₘ (La : Multiset ℕ) := by
      rw [hA_eq, Multiset.filter_cons_of_pos _ (by omega), Multiset.filter_cons_of_pos _ (by omega),
        Multiset.filter_add]
      have hLa_f : (La : Multiset ℕ).filter (2 ≤ ·) = (La : Multiset ℕ) :=
        Multiset.filter_eq_self.mpr (fun x hx => (hLa_p x (Multiset.mem_coe.mp hx)).1)
      have hrep_f : (Multiset.replicate sA 1).filter (2 ≤ ·) = 0 :=
        Multiset.filter_eq_nil.mpr (fun x hx => by have := Multiset.eq_of_mem_replicate hx; omega)
      rw [hLa_f, hrep_f, add_zero]
    rw [hf, Multiset.card_cons, Multiset.card_cons, Multiset.coe_card] at hr2
    omega
  rcases List.length_eq_one_iff.mp hLa_len with ⟨r, rfl⟩
  have hr2_eq : r = 2 := by
    simp only [Multiset.mem_cons, Multiset.mem_coe, List.mem_singleton] at h2_in_A2
    omega
  subst hr2_eq
  refine ⟨p, q, sA, hq3, hqp, ?_, ?_, hcnt⟩
  · rw [hA_eq]; simp only [Multiset.coe_singleton, Multiset.singleton_add]
  · have hs := hA.2.1
    rw [hA_eq] at hs
    simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.coe_singleton, Multiset.sum_singleton,
      Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
    omega

private def HasBipartiteDarts (d : ℕ) (A B' C' : Multiset ℕ)
    (w v : Fin 3 → ℕ) (E : Fin 3 → Fin 3 → Prop) : Prop :=
  ∃ (x y z : Perm (Fin d)) (ry rz : Fin 3 → Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = A ∧
    fullCycleType y = w 0 ::ₘ w 1 ::ₘ w 2 ::ₘ B' ∧
    fullCycleType z = v 0 ::ₘ v 1 ::ₘ v 2 ::ₘ C' ∧
    (∀ i, oL y (ry i) = w i) ∧ (∀ j, oL z (rz j) = v j) ∧
    (∀ i₁ i₂, i₁ ≠ i₂ → ¬ y.SameCycle (ry i₁) (ry i₂)) ∧
    (∀ j₁ j₂, j₁ ≠ j₂ → ¬ z.SameCycle (rz j₁) (rz j₂)) ∧
    (∀ i j, E i j → ∃ e : Fin d, y.SameCycle (ry i) e ∧ z.SameCycle (rz j) e)

/-- Helper: `lift_opA` preserves ALL pairwise `y.SameCycle` and `z.SameCycle` relations on `Fin.succ`. -/
private lemma lift_opA_sameCycle_iff {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let y' := t * ext0 y
    let z' := ext0 z * t
    (∀ a b : Fin m, y'.SameCycle a.succ b.succ ↔ y.SameCycle a b) ∧
    (∀ a b : Fin m, z'.SameCycle a.succ b.succ ↔ z.SameCycle a b) := by
  intro t y' z'
  have hL := lift_opA hxyz htr u
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · by_cases hua : y.SameCycle u a
    · have h1 := (hL.2.2.2.2.2.2.1 a hua).2
      constructor
      · intro hab
        have hub' : y'.SameCycle u.succ b.succ := h1.trans hab
        by_contra hnu
        have hnub : ¬ y.SameCycle u b := fun h => hnu (hua.symm.trans h)
        exact (hL.2.2.2.2.2.1 b hnub).2 hub'
      · intro hab
        exact h1.symm.trans (hL.2.2.2.2.2.2.1 b (hua.trans hab)).2
    · have h1 : ¬ (ext0 y).SameCycle u.succ a.succ := fun h => hua ((ext0_sameCycle_succ y u a).mp h)
      have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) a.succ := fun h => ext0_not_sameCycle_zero y a h.symm
      rw [show y' = swap u.succ 0 * ext0 y from rfl,
        sameCycle_swap_mul_other (ext0 y) h1 h2, ext0_sameCycle_succ]
  · by_cases hua : z.SameCycle u a
    · have h1 := (hL.2.2.2.2.2.2.2.2 a hua).2
      constructor
      · intro hab
        have hub' : z'.SameCycle u.succ b.succ := h1.trans hab
        by_contra hnu
        have hnub : ¬ z.SameCycle u b := fun h => hnu (hua.symm.trans h)
        exact (hL.2.2.2.2.2.2.2.1 b hnub).2 hub'
      · intro hab
        exact h1.symm.trans (hL.2.2.2.2.2.2.2.2 b (hua.trans hab)).2
    · have h1 : ¬ (ext0 z).SameCycle u.succ a.succ := fun h => hua ((ext0_sameCycle_succ z u a).mp h)
      have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) a.succ := fun h => ext0_not_sameCycle_zero z a h.symm
      rw [show z' = ext0 z * swap u.succ 0 from rfl,
        sameCycle_mul_swap_other (ext0 z) h1 h2, ext0_sameCycle_succ]

/-- One `lift_opA` step on `HasBipartiteDarts`: increments `(w i₀, v j₀)` by `+1` and adds `1` to `A`. -/
private lemma hasBipartiteDarts_step {d : ℕ} {A B' C' : Multiset ℕ} {w v : Fin 3 → ℕ}
    {E : Fin 3 → Fin 3 → Prop} {i₀ j₀ : Fin 3} (hE : E i₀ j₀)
    (h : HasBipartiteDarts d A B' C' w v E) :
    HasBipartiteDarts (d + 1) (A + {1}) B' C'
      (Function.update w i₀ (w i₀ + 1)) (Function.update v j₀ (v j₀ + 1)) E := by
  rcases h with ⟨x, y, z, ry, rz, hxyz, htr, hfx, hfy, hfz, hoy, hoz, hdy, hdz, hedges⟩
  rcases hedges i₀ j₀ hE with ⟨u, huy, huz⟩
  have hoy_u : oL y u = w i₀ := by rw [← oL_of_sameCycle huy, hoy i₀]
  have hoz_u : oL z u = v j₀ := by rw [← oL_of_sameCycle huz, hoz j₀]
  rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', hy_ne, hy_eq, hz_ne, hz_eq⟩
  have hsc := lift_opA_sameCycle_iff hxyz htr u
  let t := swap u.succ (0 : Fin (d + 1))
  let x' := t * ext0 x * t
  let y' := t * ext0 y
  let z' := ext0 z * t
  have hfy_upd : fullCycleType y' =
      Function.update w i₀ (w i₀ + 1) 0 ::ₘ
      Function.update w i₀ (w i₀ + 1) 1 ::ₘ
      Function.update w i₀ (w i₀ + 1) 2 ::ₘ B' := by
    rw [hoy_u, hfy] at hfy'
    fin_cases i₀
    · have hc : fullCycleType y' + {w 0} = ((w 0 + 1) ::ₘ w 1 ::ₘ w 2 ::ₘ B') + {w 0} := by
        have hfy0 : fullCycleType y' + {w 0} = (w 0 ::ₘ w 1 ::ₘ w 2 ::ₘ B') + {w 0 + 1} := hfy'
        rw [hfy0]; simp only [← Multiset.singleton_add]; abel
      simpa using add_right_cancel hc
    · have hc : fullCycleType y' + {w 1} = (w 0 ::ₘ (w 1 + 1) ::ₘ w 2 ::ₘ B') + {w 1} := by
        have hfy1 : fullCycleType y' + {w 1} = (w 0 ::ₘ w 1 ::ₘ w 2 ::ₘ B') + {w 1 + 1} := hfy'
        rw [hfy1]; simp only [← Multiset.singleton_add]; abel
      simpa using add_right_cancel hc
    · have hc : fullCycleType y' + {w 2} = (w 0 ::ₘ w 1 ::ₘ (w 2 + 1) ::ₘ B') + {w 2} := by
        have hfy2 : fullCycleType y' + {w 2} = (w 0 ::ₘ w 1 ::ₘ w 2 ::ₘ B') + {w 2 + 1} := hfy'
        rw [hfy2]; simp only [← Multiset.singleton_add]; abel
      simpa using add_right_cancel hc
  have hfz_upd : fullCycleType z' =
      Function.update v j₀ (v j₀ + 1) 0 ::ₘ
      Function.update v j₀ (v j₀ + 1) 1 ::ₘ
      Function.update v j₀ (v j₀ + 1) 2 ::ₘ C' := by
    rw [hoz_u, hfz] at hfz'
    fin_cases j₀
    · have hc : fullCycleType z' + {v 0} = ((v 0 + 1) ::ₘ v 1 ::ₘ v 2 ::ₘ C') + {v 0} := by
        have hfz0 : fullCycleType z' + {v 0} = (v 0 ::ₘ v 1 ::ₘ v 2 ::ₘ C') + {v 0 + 1} := hfz'
        rw [hfz0]; simp only [← Multiset.singleton_add]; abel
      simpa using add_right_cancel hc
    · have hc : fullCycleType z' + {v 1} = (v 0 ::ₘ (v 1 + 1) ::ₘ v 2 ::ₘ C') + {v 1} := by
        have hfz1 : fullCycleType z' + {v 1} = (v 0 ::ₘ v 1 ::ₘ v 2 ::ₘ C') + {v 1 + 1} := hfz'
        rw [hfz1]; simp only [← Multiset.singleton_add]; abel
      simpa using add_right_cancel hc
    · have hc : fullCycleType z' + {v 2} = (v 0 ::ₘ v 1 ::ₘ (v 2 + 1) ::ₘ C') + {v 2} := by
        have hfz2 : fullCycleType z' + {v 2} = (v 0 ::ₘ v 1 ::ₘ v 2 ::ₘ C') + {v 2 + 1} := hfz'
        rw [hfz2]; simp only [← Multiset.singleton_add]; abel
      simpa using add_right_cancel hc
  refine ⟨x', y', z', fun i => (ry i).succ, fun j => (rz j).succ, hxyz', htr',
    by rw [hfx', hfx], hfy_upd, hfz_upd, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = i₀
    · subst hi; simp only [Function.update_self]
      rw [(hy_eq (ry i) huy.symm).1, hoy i]
    · simp only [Function.update_of_ne hi]
      have hnu : ¬ y.SameCycle u (ry i) := fun h => hdy i₀ i (Ne.symm hi) (huy.trans h)
      rw [(hy_ne (ry i) hnu).1, hoy i]
  · intro j
    by_cases hj : j = j₀
    · subst hj; simp only [Function.update_self]
      rw [(hz_eq (rz j) huz.symm).1, hoz j]
    · simp only [Function.update_of_ne hj]
      have hnu : ¬ z.SameCycle u (rz j) := fun h => hdz j₀ j (Ne.symm hj) (huz.trans h)
      rw [(hz_ne (rz j) hnu).1, hoz j]
  · intro i₁ i₂ hne; rw [hsc.1]; exact hdy i₁ i₂ hne
  · intro j₁ j₂ hne; rw [hsc.2]; exact hdz j₁ j₂ hne
  · intro i j hij
    rcases hedges i j hij with ⟨e, hey, hez⟩
    exact ⟨e.succ, (hsc.1 _ _).mpr hey, (hsc.2 _ _).mpr hez⟩

/-- Iterated `lift_opA` (`m` steps) along a marked edge `(i₀, j₀)` of `HasBipartiteDarts`. -/
private lemma hasBipartiteDarts_iter :
    ∀ (m : ℕ) {d : ℕ} {A B' C' : Multiset ℕ} {w v : Fin 3 → ℕ}
    {E : Fin 3 → Fin 3 → Prop} {i₀ j₀ : Fin 3}, E i₀ j₀ →
    HasBipartiteDarts d A B' C' w v E →
    HasBipartiteDarts (d + m) (A + Multiset.replicate m 1) B' C'
      (Function.update w i₀ (w i₀ + m)) (Function.update v j₀ (v j₀ + m)) E := by
  intro m
  induction m with
  | zero =>
    intro d A B' C' w v E i₀ j₀ _ h
    simpa [Function.update_eq_self] using h
  | succ m ih =>
    intro d A B' C' w v E i₀ j₀ hE h
    have h1 := hasBipartiteDarts_step hE (ih hE h)
    have hA : A + Multiset.replicate m 1 + {1} = A + Multiset.replicate (m + 1) 1 := by
      rw [Multiset.replicate_add, Multiset.replicate_one, add_assoc]
    have hw : Function.update (Function.update w i₀ (w i₀ + m)) i₀
        (Function.update w i₀ (w i₀ + m) i₀ + 1) = Function.update w i₀ (w i₀ + (m + 1)) := by
      simp [Function.update_idem, add_assoc]
    have hv : Function.update (Function.update v j₀ (v j₀ + m)) j₀
        (Function.update v j₀ (v j₀ + m) j₀ + 1) = Function.update v j₀ (v j₀ + (m + 1)) := by
      simp [Function.update_idem, add_assoc]
    rw [hA, hw, hv] at h1
    exact h1

/-- Extract a realizable triple from `HasBipartiteDarts` after casting `d`. -/
private lemma hasBipartiteDarts_to_realizable {d d' : ℕ} {A B' C' : Multiset ℕ}
    {w v : Fin 3 → ℕ} {E : Fin 3 → Fin 3 → Prop} (hd : d = d')
    (h : HasBipartiteDarts d A B' C' w v E) :
    ∃ x y z : Perm (Fin d'),
      fullCycleType x = A ∧
      fullCycleType y = w 0 ::ₘ w 1 ::ₘ w 2 ::ₘ B' ∧
      fullCycleType z = v 0 ::ₘ v 1 ::ₘ v 2 ::ₘ C' ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst hd
  rcases h with ⟨x, y, z, _, _, hxyz, htr, hfx, hfy, hfz, _⟩
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

/-- Helper: build `HasBipartiteDarts 10` from concrete `formPermProd` cycle lists and lookup arrays. -/
private lemma mkBipartiteDarts_10
    (Ly Lz Lx : List (List (Fin 10)))
    (fy fz fx : Fin 10 → Fin 10) (paths : Fin 10 → List Bool)
    (w v : Fin 3 → ℕ) (ry rz : Fin 3 → Fin 10)
    (E : Fin 3 → Fin 3 → Prop) (ew : Fin 3 → Fin 3 → Fin 10)
    (ky kz : Fin 3 → Fin 3 → ℕ)
    (hLy : (∀ l ∈ Ly, l.Nodup) ∧ (∀ l ∈ Ly, 2 ≤ l.length) ∧
      Ly.Pairwise (fun l1 l2 => ∀ a ∈ l1, a ∉ l2))
    (hLz : (∀ l ∈ Lz, l.Nodup) ∧ (∀ l ∈ Lz, 2 ≤ l.length) ∧
      Lz.Pairwise (fun l1 l2 => ∀ a ∈ l1, a ∉ l2))
    (hLx : (∀ l ∈ Lx, l.Nodup) ∧ (∀ l ∈ Lx, 2 ≤ l.length) ∧
      Lx.Pairwise (fun l1 l2 => ∀ a ∈ l1, a ∉ l2))
    (hfy_val : ∀ u : Fin 10, formPermProd Ly u = fy u)
    (hfz_val : ∀ u : Fin 10, formPermProd Lz u = fz u)
    (hfx_val : ∀ u : Fin 10, formPermProd Lx u = fx u)
    (hx_eq : ∀ u : Fin 10, fy (fz (fx u)) = u)
    (hpaths : ∀ u : Fin 10, evalPathFun fy fz (paths u) ⟨0, by decide⟩ = u)
    (hLx_len : Lx.map List.length = [4, 4, 2] ∨ Lx.map List.length = [4, 2, 4])
    (hLy_len : Ly.map List.length = [w 0, w 1, w 2])
    (hLz_len : Lz.map List.length = [v 0, v 1, v 2])
    (hLy_sum : w 0 + w 1 + w 2 = 10)
    (hLz_sum : v 0 + v 1 + v 2 = 9)
    (hoy_pos : ∀ i : Fin 3, 0 < w i) (hoz_pos : ∀ j : Fin 3, 0 < v j)
    (hoy_cyc : ∀ i : Fin 3, (fy^[w i]) (ry i) = ry i)
    (hoy_min : ∀ i : Fin 3, ∀ k : Fin (w i), 0 < k.val → (fy^[k.val]) (ry i) ≠ ry i)
    (hoz_cyc : ∀ j : Fin 3, (fz^[v j]) (rz j) = rz j)
    (hoz_min : ∀ j : Fin 3, ∀ k : Fin (v j), 0 < k.val → (fz^[k.val]) (rz j) ≠ rz j)
    (hdy : ∀ i₁ i₂ : Fin 3, i₁ ≠ i₂ → ∀ k : Fin (w i₁), (fy^[k.val]) (ry i₁) ≠ ry i₂)
    (hdz : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → ∀ k : Fin (v j₁), (fz^[k.val]) (rz j₁) ≠ rz j₂)
    (hedges : ∀ i j : Fin 3, E i j →
      (fy^[ky i j]) (ry i) = ew i j ∧ (fz^[kz i j]) (rz j) = ew i j) :
    HasBipartiteDarts 10 (4 ::ₘ 4 ::ₘ 2 ::ₘ 0) 0 {1} w v E := by
  let x := formPermProd Lx
  let y := formPermProd Ly
  let z := formPermProd Lz
  have htr := mkBaseTrans (by decide : 0 < 10) x y z fy fz fx paths hfy_val hfz_val hfx_val hx_eq hpaths
  have hfx' : fullCycleType x = 4 ::ₘ 4 ::ₘ 2 ::ₘ 0 := by
    have h := fullCycleType_of_formPermProd x Lx rfl hLx.1 hLx.2.1 hLx.2.2
    rcases hLx_len with hl | hl <;> rw [hl] at h
    · rw [h]; simp only [List.sum_cons, List.sum_nil, add_zero, Nat.sub_self, Multiset.replicate_zero]; rfl
    · rw [h]; simp only [List.sum_cons, List.sum_nil, add_zero, Nat.sub_self, Multiset.replicate_zero]
      change 4 ::ₘ 2 ::ₘ 4 ::ₘ 0 = 4 ::ₘ 4 ::ₘ 2 ::ₘ 0
      simp only [← Multiset.singleton_add]; abel
  have hfy' : fullCycleType y = w 0 ::ₘ w 1 ::ₘ w 2 ::ₘ 0 := by
    have h := fullCycleType_of_formPermProd y Ly rfl hLy.1 hLy.2.1 hLy.2.2
    rw [hLy_len] at h
    have hs : ([w 0, w 1, w 2] : List ℕ).sum = 10 := by simp; omega
    rw [hs, Nat.sub_self, Multiset.replicate_zero, add_zero] at h
    exact h
  have hfz' : fullCycleType z = v 0 ::ₘ v 1 ::ₘ v 2 ::ₘ {1} := by
    have h := fullCycleType_of_formPermProd z Lz rfl hLz.1 hLz.2.1 hLz.2.2
    rw [hLz_len] at h
    have hs : ([v 0, v 1, v 2] : List ℕ).sum = 9 := by simp; omega
    rw [hs, show 10 - 9 = 1 from rfl, Multiset.replicate_one] at h
    rw [h]
    change v 0 ::ₘ v 1 ::ₘ v 2 ::ₘ 0 + {1} = v 0 ::ₘ v 1 ::ₘ v 2 ::ₘ {1}
    simp only [Multiset.cons_add, zero_add]
  have hpow_y : ∀ (n : ℕ) (u : Fin 10), (y ^ n) u = (fy^[n]) u := by
    intro n; induction n with
    | zero => intro u; rfl
    | succ n ih => intro u; rw [pow_succ', Perm.mul_apply, ih, hfy_val, Function.iterate_succ_apply']
  have hpow_z : ∀ (n : ℕ) (u : Fin 10), (z ^ n) u = (fz^[n]) u := by
    intro n; induction n with
    | zero => intro u; rfl
    | succ n ih => intro u; rw [pow_succ', Perm.mul_apply, ih, hfz_val, Function.iterate_succ_apply']
  have hiter_y : ∀ (n : ℕ) (u : Fin 10), (y^[n]) u = (fy^[n]) u := by
    intro n; induction n with
    | zero => intro u; rfl
    | succ n ih => intro u; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hfy_val]
  have hiter_z : ∀ (n : ℕ) (u : Fin 10), (z^[n]) u = (fz^[n]) u := by
    intro n; induction n with
    | zero => intro u; rfl
    | succ n ih => intro u; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hfz_val]
  have horb_y : ∀ i : Fin 3, oL y (ry i) = w i ∧
      orbSet y (ry i) = Finset.univ.image (fun k : Fin (w i) => (y^[k.val]) (ry i)) := fun i =>
    mkBaseOrbit y fy hfy_val (ry i) (w i) (hoy_pos i) (hoy_cyc i) (hoy_min i)
  have horb_z : ∀ j : Fin 3, oL z (rz j) = v j ∧
      orbSet z (rz j) = Finset.univ.image (fun k : Fin (v j) => (z^[k.val]) (rz j)) := fun j =>
    mkBaseOrbit z fz hfz_val (rz j) (v j) (hoz_pos j) (hoz_cyc j) (hoz_min j)
  refine ⟨x, y, z, ry, rz, htr.1, htr.2, hfx', hfy', hfz',
    fun i => (horb_y i).1, fun j => (horb_z j).1, ?_, ?_, ?_⟩
  · intro i₁ i₂ hne hsc
    have hm : ry i₂ ∈ orbSet y (ry i₁) := mem_orbSet.mpr hsc
    rw [(horb_y i₁).2] at hm
    rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩
    exact hdy i₁ i₂ hne k ((hiter_y k.val (ry i₁)).symm.trans hk)
  · intro j₁ j₂ hne hsc
    have hm : rz j₂ ∈ orbSet z (rz j₁) := mem_orbSet.mpr hsc
    rw [(horb_z j₁).2] at hm
    rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩
    exact hdz j₁ j₂ hne k ((hiter_z k.val (rz j₁)).symm.trans hk)
  · intro i j hij
    rcases hedges i j hij with ⟨hy_e, hz_e⟩
    exact ⟨ew i j, sameCycle_of_nat_pow (by rw [hpow_y, hy_e]), sameCycle_of_nat_pow (by rw [hpow_z, hz_e])⟩

/-- Concrete `Fin 10` base map `B1`: `A = (4,4,2), B = (4,3,3), C = (3,3,3,1)`, triangular 6 edges. -/
private lemma p4q4_base_B1 :
    HasBipartiteDarts 10 (4 ::ₘ 4 ::ₘ 2 ::ₘ 0) 0 {1} ![4, 3, 3] ![3, 3, 3]
      (fun i j => i.val + j.val ≤ 2) :=
  mkBipartiteDarts_10
    [[0, 2, 7, 1], [3, 8, 4], [6, 9, 5]]
    [[3, 0, 5], [7, 1, 4], [9, 2, 8]]
    [[0, 7, 9, 6], [1, 4, 2, 3], [5, 8]]
    ![2, 0, 7, 8, 3, 6, 9, 1, 4, 5]
    ![5, 4, 8, 0, 7, 3, 6, 1, 9, 2]
    ![7, 4, 3, 1, 2, 8, 0, 9, 5, 6]
    ![[], [false, false, false], [false], [true, true], [false, true, false], [true],
      [false, true], [false, false], [true, false], [true, true, false]]
    ![4, 3, 3] ![3, 3, 3] ![0, 3, 6] ![0, 1, 2]
    (fun i j => i.val + j.val ≤ 2)
    ![![0, 1, 2], ![3, 4, 0], ![5, 0, 0]]
    ![![0, 3, 1], ![0, 2, 0], ![2, 0, 0]]
    ![![0, 0, 0], ![2, 1, 0], ![1, 0, 0]]
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (by decide) (by decide) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Concrete `Fin 10` base map `B2`: `A = (4,4,2), B = (5,3,2), C = (3,3,3,1)`, 5 edges `i ≤ 1, i+j ≤ 2`. -/
private lemma p4q4_base_B2 :
    HasBipartiteDarts 10 (4 ::ₘ 4 ::ₘ 2 ::ₘ 0) 0 {1} ![5, 3, 2] ![3, 3, 3]
      (fun i j => i.val ≤ 1 ∧ i.val + j.val ≤ 2) :=
  mkBipartiteDarts_10
    [[2, 6, 0, 1, 5], [3, 7, 4], [8, 9]]
    [[3, 0, 8], [1, 4, 9], [2, 7, 5]]
    [[0, 6, 5, 9], [1, 3], [2, 7, 8, 4]]
    ![1, 5, 6, 7, 3, 2, 0, 4, 9, 8]
    ![8, 4, 7, 0, 9, 2, 6, 5, 3, 1]
    ![6, 3, 7, 1, 2, 9, 5, 8, 4, 0]
    ![[], [false], [false, false, false], [true, true], [true, false], [false, false],
      [false, false, false, false], [false, true, true], [true], [false, true]]
    ![5, 3, 2] ![3, 3, 3] ![0, 3, 8] ![0, 1, 2]
    (fun i j => i.val ≤ 1 ∧ i.val + j.val ≤ 2)
    ![![0, 1, 2], ![3, 4, 0], ![0, 0, 0]]
    ![![0, 1, 3], ![0, 2, 0], ![0, 0, 0]]
    ![![0, 0, 0], ![2, 1, 0], ![0, 0, 0]]
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (by decide)) (by decide) (by decide) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Concrete `Fin 10` base map `B3`: `A = (4,4,2), B = (4,3,3), C = (4,3,2,1)`, 5 edges `j ≤ 1, i+j ≤ 2`. -/
private lemma p4q4_base_B3 :
    HasBipartiteDarts 10 (4 ::ₘ 4 ::ₘ 2 ::ₘ 0) 0 {1} ![4, 3, 3] ![4, 3, 2]
      (fun i j => j.val ≤ 1 ∧ i.val + j.val ≤ 2) :=
  mkBipartiteDarts_10
    [[1, 6, 0, 5], [2, 7, 3], [9, 4, 8]]
    [[4, 2, 8, 0], [3, 5, 1], [9, 7]]
    [[0, 6, 5, 8], [1, 3, 9, 2], [4, 7]]
    ![5, 6, 7, 2, 8, 1, 0, 3, 9, 4]
    ![4, 3, 8, 5, 2, 1, 6, 9, 0, 7]
    ![6, 3, 1, 9, 7, 8, 5, 4, 0, 2]
    ![[], [false, false], [true, true], [true, false, false], [true], [false],
      [false, false, false], [false, true, true], [false, true], [false, false, true]]
    ![4, 3, 3] ![4, 3, 2] ![0, 2, 4] ![0, 1, 7]
    (fun i j => j.val ≤ 1 ∧ i.val + j.val ≤ 2)
    ![![0, 1, 0], ![2, 3, 0], ![4, 0, 0]]
    ![![0, 2, 0], ![0, 2, 0], ![0, 0, 0]]
    ![![0, 0, 0], ![2, 1, 0], ![1, 0, 0]]
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (by decide) (by decide) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Concrete `Fin 10` base map `B4`: `A = (4,4,2), B = (5,3,2), C = (4,3,2,1)`, 4 edges `i ≤ 1, j ≤ 1`. -/
private lemma p4q4_base_B4 :
    HasBipartiteDarts 10 (4 ::ₘ 4 ::ₘ 2 ::ₘ 0) 0 {1} ![5, 3, 2] ![4, 3, 2]
      (fun i j => i.val ≤ 1 ∧ j.val ≤ 1) :=
  mkBipartiteDarts_10
    [[5, 1, 6, 0, 4], [2, 7, 3], [8, 9]]
    [[2, 8, 0, 4], [3, 1, 9], [7, 5]]
    [[0, 6, 3, 5], [1, 7, 4, 8], [2, 9]]
    ![4, 6, 7, 2, 5, 1, 0, 3, 9, 8]
    ![4, 9, 8, 1, 2, 7, 6, 5, 0, 3]
    ![6, 7, 9, 5, 8, 0, 3, 4, 1, 2]
    ![[], [false, false, false], [true, false], [false, true, false, false], [false],
      [false, false], [false, false, false, false], [true, false, false], [true, true, false],
      [true, false, false, false]]
    ![5, 3, 2] ![4, 3, 2] ![0, 2, 8] ![0, 1, 5]
    (fun i j => i.val ≤ 1 ∧ j.val ≤ 1)
    ![![0, 1, 0], ![2, 3, 0], ![0, 0, 0]]
    ![![0, 3, 0], ![0, 2, 0], ![0, 0, 0]]
    ![![0, 0, 0], ![2, 2, 0], ![0, 0, 0]]
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (by decide) (by decide) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Lift a `2 × 2` surplus `(a₀, a₁)` and `(b₀, b₁)` along the 4 edges `{0,1} × {0,1}`. -/
private lemma hasBipartiteDarts_lift_2x2 {d a₀ a₁ b₀ b₁ : ℕ} {A B' C' : Multiset ℕ}
    {w v : Fin 3 → ℕ} {E : Fin 3 → Fin 3 → Prop}
    (hE00 : E 0 0) (hE01 : E 0 1) (hE10 : E 1 0) (hE11 : E 1 1)
    (hsum : a₀ + a₁ = b₀ + b₁)
    (h : HasBipartiteDarts d A B' C' w v E) :
    HasBipartiteDarts (d + (a₀ + a₁)) (A + Multiset.replicate (a₀ + a₁) 1) B' C'
      ![w 0 + a₀, w 1 + a₁, w 2] ![v 0 + b₀, v 1 + b₁, v 2] E := by
  set m11 := min a₁ b₁
  set m10 := a₁ - m11
  set m01 := b₁ - m11
  set m00 := a₀ - m01
  have hm00_eq : m00 + m01 = a₀ := by clear * - hsum; omega
  have hm00_eq' : m00 + m10 = b₀ := by clear * - hsum; omega
  have h1 := hasBipartiteDarts_iter m11 (i₀ := 1) (j₀ := 1) hE11 h
  have h2 := hasBipartiteDarts_iter m10 (i₀ := 1) (j₀ := 0) hE10 h1
  have h3 := hasBipartiteDarts_iter m01 (i₀ := 0) (j₀ := 1) hE01 h2
  have h4 := hasBipartiteDarts_iter m00 (i₀ := 0) (j₀ := 0) hE00 h3
  have hd_eq : d + m11 + m10 + m01 + m00 = d + (a₀ + a₁) := by clear * - hm00_eq; omega
  have hA_eq : A + Multiset.replicate m11 1 + Multiset.replicate m10 1 +
      Multiset.replicate m01 1 + Multiset.replicate m00 1 =
      A + Multiset.replicate (a₀ + a₁) 1 := by
    simp only [add_assoc, ← Multiset.replicate_add]
    rw [show m11 + (m10 + (m01 + m00)) = a₀ + a₁ by clear * - hm00_eq; omega]
  have hw_eq : Function.update (Function.update (Function.update (Function.update w 1 (w 1 + m11))
      1 (Function.update w 1 (w 1 + m11) 1 + m10))
      0 (Function.update (Function.update w 1 (w 1 + m11)) 1 (Function.update w 1 (w 1 + m11) 1 + m10) 0 + m01))
      0 (Function.update (Function.update (Function.update w 1 (w 1 + m11)) 1 (Function.update w 1 (w 1 + m11) 1 + m10))
        0 (Function.update (Function.update w 1 (w 1 + m11)) 1 (Function.update w 1 (w 1 + m11) 1 + m10) 0 + m01) 0 + m00) =
      ![w 0 + a₀, w 1 + a₁, w 2] := by
    funext i; fin_cases i <;> simp [Function.update] <;> omega
  have hv_eq : Function.update (Function.update (Function.update (Function.update v 1 (v 1 + m11))
      0 (Function.update v 1 (v 1 + m11) 0 + m10))
      1 (Function.update (Function.update v 1 (v 1 + m11)) 0 (Function.update v 1 (v 1 + m11) 0 + m10) 1 + m01))
      0 (Function.update (Function.update (Function.update v 1 (v 1 + m11)) 0 (Function.update v 1 (v 1 + m11) 0 + m10))
        1 (Function.update (Function.update v 1 (v 1 + m11)) 0 (Function.update v 1 (v 1 + m11) 0 + m10) 1 + m01) 0 + m00) =
      ![v 0 + b₀, v 1 + b₁, v 2] := by
    funext j; fin_cases j <;> simp [Function.update] <;> omega
  rw [hd_eq, hA_eq, hw_eq, hv_eq] at h4
  exact h4

/-- Helper for matching 3-element multiset prefixes. -/
private lemma multiset_cons3_eq {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ} {M : Multiset ℕ}
    (h1 : a₁ = b₁) (h2 : a₂ = b₂) (h3 : a₃ = b₃) :
    a₁ ::ₘ a₂ ::ₘ a₃ ::ₘ M = b₁ ::ₘ b₂ ::ₘ b₃ ::ₘ M := by
  rw [h1, h2, h3]

/-- Case B1 of `h1_2inA_p4q4`: `3 ≤ W₃` and `3 ≤ V₃`. -/
private lemma p4q4_case_B1 {d sA W₁ W₂ W₃ V₁ V₂ V₃ : ℕ} {A : Multiset ℕ}
    (hd12 : 12 ≤ d) (hd_eq : 10 + sA = d)
    (hA_rep : (4 ::ₘ 4 ::ₘ 2 ::ₘ 0) + Multiset.replicate sA 1 = A)
    (hW2 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (hW3_3 : 3 ≤ W₃) (hW32 : W₃ ≤ W₂)
    (hV2 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁) (hV3_3 : 3 ≤ V₃) (hV32 : V₃ ≤ V₂)
    (hB_sum : W₁ + W₂ + W₃ = d) (hC_sum : V₁ + V₂ + V₃ + 1 = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = A ∧ fullCycleType y = W₁ ::ₘ W₂ ::ₘ W₃ ::ₘ 0 ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ V₃ ::ₘ {1} ∧ x * y * z = 1 ∧ Transitive x y z := by
  have hW1_4 : 4 ≤ W₁ := by clear * - hd12 hW21 hW32 hB_sum; omega
  have hW3_le_V1 : W₃ - 3 ≤ V₁ - 3 := by clear * - hW21 hW32 hV21 hV32 hB_sum hC_sum; omega
  have hV3_le_W1 : V₃ - 3 ≤ W₁ - 4 := by clear * - hW21 hW32 hV21 hV32 hB_sum hC_sum; omega
  have hs1 := hasBipartiteDarts_iter (W₃ - 3) (i₀ := 2) (j₀ := 0) (by decide) p4q4_base_B1
  have hs2 := hasBipartiteDarts_iter (V₃ - 3) (i₀ := 0) (j₀ := 2) (by decide) hs1
  have hs3 := hasBipartiteDarts_lift_2x2 (a₀ := (W₁ - 4) - (V₃ - 3)) (a₁ := W₂ - 3)
    (b₀ := (V₁ - 3) - (W₃ - 3)) (b₁ := V₂ - 3) (by decide) (by decide) (by decide) (by decide)
    (by clear * - hW1_4 hW2 hW3_3 hV2 hV21 hV3_3 hW3_le_V1 hV3_le_W1 hB_sum hC_sum; omega) hs2
  rcases hasBipartiteDarts_to_realizable (d' := d)
      (by clear * - hW1_4 hW2 hW3_3 hV3_3 hV3_le_W1 hB_sum; omega) hs3 with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, ← hA_rep]; simp only [add_assoc, ← Multiset.replicate_add]
    rw [show W₃ - 3 + (V₃ - 3 + (W₁ - 4 - (V₃ - 3) + (W₂ - 3))) = sA by
      clear * - hd_eq hW1_4 hW2 hW3_3 hV3_3 hV3_le_W1 hB_sum; omega]
  · rw [hfy]; exact multiset_cons3_eq
      (by simp [Function.update]; clear * - hW1_4 hV3_le_W1; omega)
      (by simp [Function.update]; clear * - hW2; omega)
      (by simp [Function.update]; clear * - hW3_3; omega)
  · rw [hfz]; exact multiset_cons3_eq
      (by simp [Function.update]; clear * - hV2 hV21 hW3_le_V1; omega)
      (by simp [Function.update]; clear * - hV2; omega)
      (by simp [Function.update]; clear * - hV3_3; omega)

/-- Case B3 of `h1_2inA_p4q4`: `3 ≤ W₃` and `V₃ = 2`. -/
private lemma p4q4_case_B3 {d sA W₁ W₂ W₃ V₁ V₂ : ℕ} {A : Multiset ℕ}
    (hd12 : 12 ≤ d) (hd_eq : 10 + sA = d)
    (hA_rep : (4 ::ₘ 4 ::ₘ 2 ::ₘ 0) + Multiset.replicate sA 1 = A)
    (hW2 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (hW3_3 : 3 ≤ W₃) (hW32 : W₃ ≤ W₂)
    (hV2 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hB_sum : W₁ + W₂ + W₃ = d) (hC_sum : V₁ + V₂ + 2 + 1 = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = A ∧ fullCycleType y = W₁ ::ₘ W₂ ::ₘ W₃ ::ₘ 0 ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ 2 ::ₘ {1} ∧ x * y * z = 1 ∧ Transitive x y z := by
  have hW1_4 : 4 ≤ W₁ := by clear * - hd12 hW21 hW32 hB_sum; omega
  have hV1_4 : 4 ≤ V₁ := by clear * - hd12 hV21 hC_sum; omega
  have hW3_le_V1 : W₃ - 3 ≤ V₁ - 4 := by clear * - hd12 hW21 hW32 hV21 hB_sum hC_sum; omega
  have hs1 := hasBipartiteDarts_iter (W₃ - 3) (i₀ := 2) (j₀ := 0) (by decide) p4q4_base_B3
  have hs2 := hasBipartiteDarts_lift_2x2 (a₀ := W₁ - 4) (a₁ := W₂ - 3)
    (b₀ := (V₁ - 4) - (W₃ - 3)) (b₁ := V₂ - 3) (by decide) (by decide) (by decide) (by decide)
    (by clear * - hW1_4 hW2 hW3_3 hV1_4 hV2 hW3_le_V1 hB_sum hC_sum; omega) hs1
  rcases hasBipartiteDarts_to_realizable (d' := d)
      (by clear * - hW1_4 hW2 hW3_3 hB_sum; omega) hs2 with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, ← hA_rep]; simp only [add_assoc, ← Multiset.replicate_add]
    rw [show W₃ - 3 + (W₁ - 4 + (W₂ - 3)) = sA by clear * - hd_eq hW1_4 hW2 hW3_3 hB_sum; omega]
  · rw [hfy]; exact multiset_cons3_eq
      (by simp [Function.update]; clear * - hW1_4; omega)
      (by simp [Function.update]; clear * - hW2; omega)
      (by simp [Function.update]; clear * - hW3_3; omega)
  · rw [hfz]; exact multiset_cons3_eq
      (by simp [Function.update]; clear * - hV1_4 hW3_le_V1; omega)
      (by simp [Function.update]; clear * - hV2; omega)
      (by simp [Function.update])

/-- Case B2 of `h1_2inA_p4q4`: `W₃ = 2` and `3 ≤ V₃`. -/
private lemma p4q4_case_B2 {d sA W₁ W₂ V₁ V₂ V₃ : ℕ} {A : Multiset ℕ}
    (hd12 : 12 ≤ d) (hd_eq : 10 + sA = d)
    (hA_rep : (4 ::ₘ 4 ::ₘ 2 ::ₘ 0) + Multiset.replicate sA 1 = A)
    (hW2 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁)
    (hV2 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁) (hV3_3 : 3 ≤ V₃) (hV32 : V₃ ≤ V₂)
    (hB_sum : W₁ + W₂ + 2 = d) (hC_sum : V₁ + V₂ + V₃ + 1 = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = A ∧ fullCycleType y = W₁ ::ₘ W₂ ::ₘ 2 ::ₘ 0 ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ V₃ ::ₘ {1} ∧ x * y * z = 1 ∧ Transitive x y z := by
  have hW1_5 : 5 ≤ W₁ := by clear * - hd12 hW21 hB_sum; omega
  have hV3_le_W1 : V₃ - 3 ≤ W₁ - 5 := by clear * - hd12 hW21 hV21 hV32 hB_sum hC_sum; omega
  have hs1 := hasBipartiteDarts_iter (V₃ - 3) (i₀ := 0) (j₀ := 2) (by decide) p4q4_base_B2
  have hs2 := hasBipartiteDarts_lift_2x2 (a₀ := (W₁ - 5) - (V₃ - 3)) (a₁ := W₂ - 3)
    (b₀ := V₁ - 3) (b₁ := V₂ - 3) (by decide) (by decide) (by decide) (by decide)
    (by clear * - hW1_5 hW2 hV2 hV21 hV3_3 hV3_le_W1 hB_sum hC_sum; omega) hs1
  rcases hasBipartiteDarts_to_realizable (d' := d)
      (by clear * - hW1_5 hW2 hV3_3 hV3_le_W1 hB_sum; omega) hs2 with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, ← hA_rep]; simp only [add_assoc, ← Multiset.replicate_add]
    rw [show V₃ - 3 + (W₁ - 5 - (V₃ - 3) + (W₂ - 3)) = sA by
      clear * - hd_eq hW1_5 hW2 hV3_3 hV3_le_W1 hB_sum; omega]
  · rw [hfy]; exact multiset_cons3_eq
      (by simp [Function.update]; clear * - hW1_5 hV3_le_W1; omega)
      (by simp [Function.update]; clear * - hW2; omega)
      (by simp [Function.update])
  · rw [hfz]; exact multiset_cons3_eq
      (by simp [Function.update]; clear * - hV2 hV21; omega)
      (by simp [Function.update]; clear * - hV2; omega)
      (by simp [Function.update]; clear * - hV3_3; omega)

/-- Case B4 of `h1_2inA_p4q4`: `W₃ = 2` and `V₃ = 2`. -/
private lemma p4q4_case_B4 {d sA W₁ W₂ V₁ V₂ : ℕ} {A : Multiset ℕ}
    (hd12 : 12 ≤ d) (hd_eq : 10 + sA = d)
    (hA_rep : (4 ::ₘ 4 ::ₘ 2 ::ₘ 0) + Multiset.replicate sA 1 = A)
    (hW2 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (hV2 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hB_sum : W₁ + W₂ + 2 = d) (hC_sum : V₁ + V₂ + 2 + 1 = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = A ∧ fullCycleType y = W₁ ::ₘ W₂ ::ₘ 2 ::ₘ 0 ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ 2 ::ₘ {1} ∧ x * y * z = 1 ∧ Transitive x y z := by
  have hW1_5 : 5 ≤ W₁ := by clear * - hd12 hW21 hB_sum; omega
  have hV1_4 : 4 ≤ V₁ := by clear * - hd12 hV21 hC_sum; omega
  have hs1 := hasBipartiteDarts_lift_2x2 (a₀ := W₁ - 5) (a₁ := W₂ - 3)
    (b₀ := V₁ - 4) (b₁ := V₂ - 3) (by decide) (by decide) (by decide) (by decide)
    (by clear * - hW1_5 hW2 hV1_4 hV2 hB_sum hC_sum; omega) p4q4_base_B4
  rcases hasBipartiteDarts_to_realizable (d' := d)
      (by clear * - hW1_5 hW2 hB_sum; omega) hs1 with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, ← hA_rep]; rw [show W₁ - 5 + (W₂ - 3) = sA by clear * - hd_eq hW1_5 hW2 hB_sum; omega]
  · rw [hfy]; exact multiset_cons3_eq
      (by simp; clear * - hW1_5; omega) (by simp; clear * - hW2; omega) (by simp)
  · rw [hfz]; exact multiset_cons3_eq
      (by simp; clear * - hV1_4; omega) (by simp; clear * - hV2; omega) (by simp)

/-- Complete unconditional proof of `H1 (2 ∈ A, p = 4, q = 4)` for ALL `d ≥ 12`! -/
private lemma h1_2inA_p4q4 {d sA : ℕ} {A B C : Multiset ℕ}
    (hd12 : 12 ≤ d) (hd_eq : 10 + sA = d)
    (hA_eq : A = 4 ::ₘ 4 ::ₘ 2 ::ₘ Multiset.replicate sA 1)
    (hB : Branch d B) (hC : Branch d C)
    (hr2B : 3 ≤ (B.filter (2 ≤ ·)).card) (hr3B : 2 ≤ (B.filter (3 ≤ ·)).card)
    (hr2C : 3 ≤ (C.filter (2 ≤ ·)).card) (hr3C : 2 ≤ (C.filter (3 ≤ ·)).card)
    (hcards : B.card + C.card = 7)
    (hboth1 : (1 ∈ A ∧ 1 ∈ B) ∨ (1 ∈ A ∧ 1 ∈ C) ∨ (1 ∈ B ∧ 1 ∈ C)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = A ∧ fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h1BC : 1 ∈ B ∨ 1 ∈ C := by
    rcases hboth1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
  suffices hmain : ∀ (B₀ C₀ : Multiset ℕ),
      Branch d B₀ → Branch d C₀ →
      3 ≤ (B₀.filter (2 ≤ ·)).card → 2 ≤ (B₀.filter (3 ≤ ·)).card →
      3 ≤ (C₀.filter (2 ≤ ·)).card → 2 ≤ (C₀.filter (3 ≤ ·)).card →
      B₀.card + C₀.card = 7 → 1 ∈ C₀ →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = A ∧ fullCycleType y = B₀ ∧ fullCycleType z = C₀ ∧
        x * y * z = 1 ∧ Transitive x y z by
    rcases h1BC with h1B | h1C
    · exact realizable_swap_bc (hmain C B hC hB hr2C hr3C hr2B hr3B (by clear * - hcards; omega) h1B)
    · exact hmain B C hB hC hr2B hr3B hr2C hr3C hcards h1C
  intro B₀ C₀ hB₀ hC₀ hr2B₀ hr3B₀ hr2C₀ hr3C₀ hcards₀ h1C₀
  rcases extract_top2_ge3 hB₀ hr3B₀ with ⟨W₁, W₂, sB, Lb, hW2, hW21, hB₀_eq, _, hLb_p, hcntB⟩
  rcases extract_top2_ge3 hC₀ hr3C₀ with ⟨V₁, V₂, sC, Lc, hV2, hV21, hC₀_eq, _, hLc_p, hcntC⟩
  have hB_c3 : 3 ≤ B₀.card := le_trans hr2B₀ (Multiset.card_le_card (Multiset.filter_le _ _))
  have hsC1 : 1 ≤ sC := by rw [← hcntC]; exact Multiset.count_pos.mpr h1C₀
  have hC_c4 : 4 ≤ C₀.card := by
    have := ortho_card_eq_count_one_add_ge2 hC₀.1; clear * - this hcntC hsC1 hr2C₀; omega
  have hB_eq3 : B₀.card = 3 := by clear * - hB_c3 hC_c4 hcards₀; omega
  have hC_eq4 : C₀.card = 4 := by clear * - hB_c3 hC_c4 hcards₀; omega
  have hsB0 : sB = 0 := by
    have := ortho_card_eq_count_one_add_ge2 hB₀.1; clear * - this hcntB hr2B₀ hB_eq3; omega
  have hsC1e : sC = 1 := by
    have := ortho_card_eq_count_one_add_ge2 hC₀.1; clear * - this hcntC hsC1 hr2C₀ hC_eq4; omega
  have hLb_len : Lb.length = 1 := by
    have := congrArg Multiset.card hB₀_eq; simp [hsB0] at this; clear * - this hB_eq3; omega
  have hLc_len : Lc.length = 1 := by
    have := congrArg Multiset.card hC₀_eq; simp [hsC1e] at this; clear * - this hC_eq4; omega
  rcases List.length_eq_one_iff.mp hLb_len with ⟨W₃, rfl⟩
  rcases List.length_eq_one_iff.mp hLc_len with ⟨V₃, rfl⟩
  have hW3p := hLb_p W₃ List.mem_cons_self
  have hV3p := hLc_p V₃ List.mem_cons_self
  have hB_form : B₀ = W₁ ::ₘ W₂ ::ₘ W₃ ::ₘ 0 := by
    rw [hB₀_eq, hsB0, Multiset.replicate_zero, add_zero]; simp
  have hC_form : C₀ = V₁ ::ₘ V₂ ::ₘ V₃ ::ₘ {1} := by
    rw [hC₀_eq, hsC1e, Multiset.replicate_one]; simp [Multiset.singleton_add]
  have hB_sum : W₁ + W₂ + W₃ = d := by
    have := congrArg Multiset.sum hB_form; rw [hB₀.2.1] at this; simp at this; clear * - this; omega
  have hC_sum : V₁ + V₂ + V₃ + 1 = d := by
    have := congrArg Multiset.sum hC_form; rw [hC₀.2.1] at this; simp at this; clear * - this; omega
  have hA_rep : (4 ::ₘ 4 ::ₘ 2 ::ₘ 0) + Multiset.replicate sA 1 = A := by
    rw [hA_eq]; simp only [Multiset.cons_add, zero_add]
  rw [hB_form, hC_form]
  by_cases hW3_3 : 3 ≤ W₃
  · by_cases hV3_3 : 3 ≤ V₃
    · exact p4q4_case_B1 hd12 hd_eq hA_rep hW2 hW21 hW3_3 hW3p.2 hV2 hV21 hV3_3 hV3p.2 hB_sum hC_sum
    · have hV3_2 : V₃ = 2 := by clear * - hV3p hV3_3; omega
      rw [hV3_2] at hC_sum ⊢
      exact p4q4_case_B3 hd12 hd_eq hA_rep hW2 hW21 hW3_3 hW3p.2 hV2 hV21 hB_sum hC_sum
  · have hW3_2 : W₃ = 2 := by clear * - hW3p hW3_3; omega
    rw [hW3_2] at hB_sum ⊢
    by_cases hV3_3 : 3 ≤ V₃
    · exact p4q4_case_B2 hd12 hd_eq hA_rep hW2 hW21 hV2 hV21 hV3_3 hV3p.2 hB_sum hC_sum
    · have hV3_2 : V₃ = 2 := by clear * - hV3p hV3_3; omega
      rw [hV3_2] at hC_sum ⊢
      exact p4q4_case_B4 hd12 hd_eq hA_rep hW2 hW21 hV2 hV21 hB_sum hC_sum

def H1 : Prop :=
  ∀ (d : ℕ), 12 ≤ d → ∀ a b c : Multiset ℕ,
  let T : Multiset (Multiset ℕ) := {a, b, c};
  (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
  (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
  ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) → (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
  ¬ (∃ A B C B1 : Multiset ℕ, {A, B, C} = T ∧ B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
    ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
    f1 + 1 + e1 + s = B1.sum ∧ g2 + 1 + e2 + t = d - B1.sum ∧ B1.card + C.card = f1 + 1 + e2 + t ∧
    ∃ b1 b2 k1 k2 : ℕ, 1 + e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1 + e1 ≤ k1 ∧ 2 ≤ k2 ∧
    let sub (X : Multiset ℕ) (f x y e r : ℕ) : Prop := (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X;
    let ok (M : Multiset ℕ) (f x y e r : ℕ) : Prop := M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
      if e = 0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w + y
      else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
    sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1 - t) ∧ ok (B - B1) g2 b1 b2 e2 (A.count 1 - s)) →
  2 ∈ a →
  (3 ∈ a ∨ (a.count 4 < 2 ∧ 2 ≤ b.count 1 + c.count 1 ∧
    ¬ (∃ W : ℕ, ∀ x ∈ b, x = 1 ∨ x = W) ∧ ¬ (∃ V : ℕ, ∀ y ∈ c, y = 1 ∨ y = V) ∧
    ∀ W V : ℕ, (∀ x ∈ b, x ≤ W) → W ∈ b → (∀ y ∈ c, y ≤ V) → V ∈ c →
      7 ≤ W + V ∧ ((∃ x ∈ b, 2 ≤ x ∧ x + 2 ≤ W) ∨ (∃ y ∈ c, 2 ≤ y ∧ y + 2 ≤ V)))) →
  ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H2 : Prop :=
  ∀ (d : ℕ), 12 ≤ d → ∀ a b c : Multiset ℕ,
  let T : Multiset (Multiset ℕ) := {a, b, c};
  (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
  (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
  ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) → (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
  ¬ (∃ A B C B1 : Multiset ℕ, {A, B, C} = T ∧ B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
    ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
    f1 + 1 + e1 + s = B1.sum ∧ g2 + 1 + e2 + t = d - B1.sum ∧ B1.card + C.card = f1 + 1 + e2 + t ∧
    ∃ b1 b2 k1 k2 : ℕ, 1 + e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1 + e1 ≤ k1 ∧ 2 ≤ k2 ∧
    let sub (X : Multiset ℕ) (f x y e r : ℕ) : Prop := (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X;
    let ok (M : Multiset ℕ) (f x y e r : ℕ) : Prop := M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
      if e = 0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w + y
      else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
    sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1 - t) ∧ ok (B - B1) g2 b1 b2 e2 (A.count 1 - s)) →
  2 ∈ a → 3 ∉ a → a.count 4 < 2 →
  (b.count 1 + c.count 1 ≤ 1 ∨ (∃ W : ℕ, ∀ x ∈ b, x = 1 ∨ x = W) ∨ (∃ V : ℕ, ∀ y ∈ c, y = 1 ∨ y = V) ∨
    ∃ W V : ℕ, (∀ x ∈ b, x ≤ W) ∧ W ∈ b ∧ (∀ y ∈ c, y ≤ V) ∧ V ∈ c ∧
      (W + V ≤ 6 ∨ ((∀ x ∈ b, x = 1 ∨ W ≤ x + 1) ∧ (∀ y ∈ c, y = 1 ∨ V ≤ y + 1)))) →
  ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H3 : Prop :=
  ∀ (d : ℕ), 12 ≤ d → ∀ a b c : Multiset ℕ,
  let T : Multiset (Multiset ℕ) := {a, b, c};
  (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
  (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
  ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) → (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
  ¬ (∃ X Y Z : Multiset ℕ, {X, Y, Z} = T ∧
    ∃ p ∈ X, 2 ≤ p ∧ ∃ W ∈ Y, 2 ≤ W ∧ ∃ s ≤ Y.count 1, ∃ h1 ≤ 1, ∃ c2 ≤ Z, 1 ≤ c2.card ∧ c2.card < Z.card ∧
    let f2 := Y.card - 1 - s + c2.card + 2 * (1 - h1); let sb := d - W - s;
    f2 < p ∧ sb + 1 ≤ c2.sum ∧ c2.sum + 1 ≤ sb + W ∧ f2 ≤ c2.sum ∧ c2.sum ≤ f2 + X.count 1 ∧
    (h1 = 0 ∨ s < Y.count 1 ∨ c2.sum = sb + 1 ∨ 1 ∈ c2) ∧ (h1 = 1 ∨ p = f2 + 1 ∨ c2.sum < f2 + X.count 1 ∨ 1 ∈ Z - c2)) →
  ¬ (∃ A B C B1 : Multiset ℕ, {A, B, C} = T ∧ B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
    ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
    f1 + 1 + e1 + s = B1.sum ∧ g2 + 1 + e2 + t = d - B1.sum ∧ B1.card + C.card = f1 + 1 + e2 + t ∧
    ∃ b1 b2 k1 k2 : ℕ, 1 + e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1 + e1 ≤ k1 ∧ 2 ≤ k2 ∧
    let sub (X : Multiset ℕ) (f x y e r : ℕ) : Prop := (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X;
    let ok (M : Multiset ℕ) (f x y e r : ℕ) : Prop := M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
      if e = 0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w + y
      else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
    sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1 - t) ∧ ok (B - B1) g2 b1 b2 e2 (A.count 1 - s)) →
  2 ∉ a → 3 ∈ a →
  ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H4 : Prop :=
  ∀ (d : ℕ), 12 ≤ d → ∀ a b c : Multiset ℕ,
  let T : Multiset (Multiset ℕ) := {a, b, c};
  (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
  (a.filter (2 ≤ ·)).card = 3 → a.card + b.card + c.card = d →
  ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) → (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
  ¬ (∃ X Y Z : Multiset ℕ, {X, Y, Z} = T ∧
    ∃ p ∈ X, 2 ≤ p ∧ ∃ W ∈ Y, 2 ≤ W ∧ ∃ s ≤ Y.count 1, ∃ h1 ≤ 1, ∃ c2 ≤ Z, 1 ≤ c2.card ∧ c2.card < Z.card ∧
    let f2 := Y.card - 1 - s + c2.card + 2 * (1 - h1); let sb := d - W - s;
    f2 < p ∧ sb + 1 ≤ c2.sum ∧ c2.sum + 1 ≤ sb + W ∧ f2 ≤ c2.sum ∧ c2.sum ≤ f2 + X.count 1 ∧
    (h1 = 0 ∨ s < Y.count 1 ∨ c2.sum = sb + 1 ∨ 1 ∈ c2) ∧ (h1 = 1 ∨ p = f2 + 1 ∨ c2.sum < f2 + X.count 1 ∨ 1 ∈ Z - c2)) →
  ¬ (∃ A B C B1 : Multiset ℕ, {A, B, C} = T ∧ B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
    ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
    f1 + 1 + e1 + s = B1.sum ∧ g2 + 1 + e2 + t = d - B1.sum ∧ B1.card + C.card = f1 + 1 + e2 + t ∧
    ∃ b1 b2 k1 k2 : ℕ, 1 + e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1 + e1 ≤ k1 ∧ 2 ≤ k2 ∧
    let sub (X : Multiset ℕ) (f x y e r : ℕ) : Prop := (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X;
    let ok (M : Multiset ℕ) (f x y e r : ℕ) : Prop := M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
      if e = 0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w + y
      else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
    sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1 - t) ∧ ok (B - B1) g2 b1 b2 e2 (A.count 1 - s)) →
  2 ∉ a → 3 ∉ a →
  ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro hH1 hH2 hH3 hH4 d hd12 a b c
  dsimp only
  intro hall _ _ hcards hboth1 hmulti1 hno_o2 hno_bt hex3
  have h1_oriented : ∀ {a b c : Multiset ℕ},
      (∀ m ∈ ({a, b, c} : Multiset (Multiset ℕ)),
        Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
      (a.filter (2 ≤ ·)).card = 3 →
      a.card + b.card + c.card = d →
      ((1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c)) →
      (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
      ¬ (∃ X Y Z : Multiset ℕ, ({X, Y, Z} : Multiset (Multiset ℕ)) = {a, b, c} ∧
        ∃ p ∈ X, 2 ≤ p ∧ ∃ W ∈ Y, 2 ≤ W ∧ ∃ s ≤ Y.count 1, ∃ h1 ≤ 1, ∃ c2 ≤ Z, 1 ≤ c2.card ∧ c2.card < Z.card ∧
        let f2 := Y.card - 1 - s + c2.card + 2 * (1 - h1); let sb := d - W - s;
        f2 < p ∧ sb + 1 ≤ c2.sum ∧ c2.sum + 1 ≤ sb + W ∧ f2 ≤ c2.sum ∧ c2.sum ≤ f2 + X.count 1 ∧
        (h1 = 0 ∨ s < Y.count 1 ∨ c2.sum = sb + 1 ∨ 1 ∈ c2) ∧ (h1 = 1 ∨ p = f2 + 1 ∨ c2.sum < f2 + X.count 1 ∨ 1 ∈ Z - c2)) →
      ¬ (∃ A B C B1 : Multiset ℕ, ({A, B, C} : Multiset (Multiset ℕ)) = {a, b, c} ∧ B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
        ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
        f1 + 1 + e1 + s = B1.sum ∧ g2 + 1 + e2 + t = d - B1.sum ∧ B1.card + C.card = f1 + 1 + e2 + t ∧
        ∃ b1 b2 k1 k2 : ℕ, 1 + e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1 + e1 ≤ k1 ∧ 2 ≤ k2 ∧
        let sub (X : Multiset ℕ) (f x y e r : ℕ) : Prop := (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X;
        let ok (M : Multiset ℕ) (f x y e r : ℕ) : Prop := M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
          if e = 0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w + y
          else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
        sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1 - t) ∧ ok (B - B1) g2 b1 b2 e2 (A.count 1 - s)) →
      ∃ x y z : Equiv.Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro a b c hall hra3 hcards hboth1 hmulti1 hno_o2 hno_bt
    have ha_i := hall a (by simp)
    have hb_i := hall b (by simp)
    have hc_i := hall c (by simp)
    by_cases h2in : 2 ∈ a
    · by_cases h3in : 3 ∈ a
      · exact hH1 d hd12 a b c hall hra3 hcards hboth1 hmulti1 hno_bt h2in (Or.inl h3in)
      · rcases decomp_r2_eq3_2in ha_i.1 hra3 ha_i.2.2 h2in with ⟨p, q, sA, hq3, hqp, ha_eq, hd_eq, ha_c1⟩
        have hq4 : 4 ≤ q := by
          by_contra hlt; have hq3' : q = 3 := by omega
          exact h3in (by rw [ha_eq, hq3']; simp)
        by_cases hc4 : 2 ≤ a.count 4
        · have hp4 : p = 4 ∧ q = 4 := by
            have hcnt : a.count 4 = (if 4 = p then 1 else 0) + (if 4 = q then 1 else 0) := by
              rw [ha_eq, Multiset.count_cons, Multiset.count_cons, Multiset.count_cons_of_ne (by decide),
                Multiset.count_replicate]
              simp only [show (1 : ℕ) ≠ 4 by decide, ↓reduceIte]; omega
            split_ifs at hcnt <;> omega
          have ha_card : a.card = 3 + sA := by rw [ha_eq]; simp; omega
          exact h1_2inA_p4q4 (sA := sA) hd12 (by clear * - hd_eq hp4; omega) (by rw [ha_eq, hp4.1, hp4.2])
            hb_i.1 hc_i.1 hb_i.2.1 hb_i.2.2 hc_i.2.1 hc_i.2.2 (by clear * - hcards ha_card hd_eq hp4; omega) hboth1
        · have hc4_lt : a.count 4 < 2 := by omega
          by_cases hgen : 2 ≤ b.count 1 + c.count 1 ∧
              ¬ (∃ W : ℕ, ∀ x ∈ b, x = 1 ∨ x = W) ∧ ¬ (∃ V : ℕ, ∀ y ∈ c, y = 1 ∨ y = V) ∧
              ∀ W V : ℕ, (∀ x ∈ b, x ≤ W) → W ∈ b → (∀ y ∈ c, y ≤ V) → V ∈ c →
                7 ≤ W + V ∧ ((∃ x ∈ b, 2 ≤ x ∧ x + 2 ≤ W) ∨ (∃ y ∈ c, 2 ≤ y ∧ y + 2 ≤ V))
          · exact hH1 d hd12 a b c hall hra3 hcards hboth1 hmulti1 hno_bt h2in (Or.inr ⟨hc4_lt, hgen⟩)
          · apply hH2 d hd12 a b c hall hra3 hcards hboth1 hmulti1 hno_bt h2in h3in hc4_lt
            by_cases hs1 : b.count 1 + c.count 1 ≤ 1
            · exact Or.inl hs1
            · by_cases hc1b : ∃ W : ℕ, ∀ x ∈ b, x = 1 ∨ x = W
              · exact Or.inr (Or.inl hc1b)
              · by_cases hc1c : ∃ V : ℕ, ∀ y ∈ c, y = 1 ∨ y = V
                · exact Or.inr (Or.inr (Or.inl hc1c))
                · right; right; right
                  have hnot_all : ¬ (∀ W V : ℕ, (∀ x ∈ b, x ≤ W) → W ∈ b → (∀ y ∈ c, y ≤ V) → V ∈ c →
                      7 ≤ W + V ∧ ((∃ x ∈ b, 2 ≤ x ∧ x + 2 ≤ W) ∨ (∃ y ∈ c, 2 ≤ y ∧ y + 2 ≤ V))) :=
                    fun h => hgen ⟨by omega, hc1b, hc1c, h⟩
                  push Not at hnot_all
                  rcases hnot_all with ⟨W, V, hWb, hWm, hVc, hVm, hbad⟩
                  refine ⟨W, V, hWb, hWm, hVc, hVm, ?_⟩
                  by_cases h6 : W + V ≤ 6
                  · exact Or.inl h6
                  · right
                    have ⟨hnb, hnc⟩ := hbad (by omega)
                    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
                    · have hx1 := hb_i.1.1 x hx
                      by_cases hx2 : 2 ≤ x
                      · exact Or.inr (by have := hnb x hx hx2; omega)
                      · exact Or.inl (by omega)
                    · have hy1 := hc_i.1.1 y hy
                      by_cases hy2 : 2 ≤ y
                      · exact Or.inr (by have := hnc y hy hy2; omega)
                      · exact Or.inl (by omega)
    · by_cases h3in : 3 ∈ a
      · exact hH3 d hd12 a b c hall hra3 hcards hboth1 hmulti1 hno_o2 hno_bt h2in h3in
      · exact hH4 d hd12 a b c hall hra3 hcards hboth1 hmulti1 hno_o2 hno_bt h2in h3in
  rcases hex3 with ⟨m, hm, hm3⟩
  have hT_eq1 : ({b, c, a} : Multiset (Multiset ℕ)) = {a, b, c} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  have hT_eq2 : ({c, a, b} : Multiset (Multiset ℕ)) = {a, b, c} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact h1_oriented hall hm3 hcards hboth1 hmulti1 hno_o2 hno_bt
  · have hres := h1_oriented (by rw [hT_eq1]; exact hall) hm3
      (by omega) (by rcases hboth1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                     · exact Or.inr (Or.inl ⟨h2, h1⟩)
                     · exact Or.inr (Or.inr ⟨h2, h1⟩)
                     · exact Or.inl ⟨h1, h2⟩)
      (by rcases hmulti1 with h | h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h))
      (by rw [hT_eq1]; exact hno_o2) (by rw [hT_eq1]; exact hno_bt)
    exact realizable_rot_abc (realizable_rot_abc hres)
  · have hres := h1_oriented (by rw [hT_eq2]; exact hall) hm3
      (by omega) (by rcases hboth1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                     · exact Or.inr (Or.inr ⟨h1, h2⟩)
                     · exact Or.inl ⟨h2, h1⟩
                     · exact Or.inr (Or.inl ⟨h2, h1⟩))
      (by rcases hmulti1 with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl h)
      (by rw [hT_eq2]; exact hno_o2) (by rw [hT_eq2]; exact hno_bt)
    exact realizable_rot_abc hres

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1
