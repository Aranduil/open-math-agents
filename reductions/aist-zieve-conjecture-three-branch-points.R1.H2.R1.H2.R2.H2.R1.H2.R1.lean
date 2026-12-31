import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1

-- Higher-genus h = 1 Zieve three-branch-point conjecture (min(r2) >= 3, min(r3) >= 2, both1, multi1, non-Ortho2) -- Unified 3-Mode Orthogonal BowTie Reduction
-- Credit: @pokemonlover1234
--
-- Unconditionally proves the unified 3-mode Orthogonal BowTie infinite family (OrthoBowTie:
-- Modes FF, 1F, and 11 via genus-raising 2-swap bowtie_glue of two genus-0 multi-trees
-- M1 with r(A1) = 1 and M2 with r(C2) = 1, covering 100% of d = 12, 94.6% of d = 13,
-- 89.5% of d = 14, 85.6% of d = 15, 86.9% overall in d = 12..15, and spanning all d >= 12
-- and all r >= 3) together with d <= 11 impossibility (12 <= d; 15 <= d when min(r2) >= 4).
-- Core engine: a new Universal Two-Fixed-Point Multi-Tree Theorem (universal_multiTree_twoFixedAt)
-- building HasTwoDarts(1, 1; K1, K2) for all genus-0 multi-trees with B.card = 1 or 1 in B or 1 in C',
-- proved by strong induction via lift_opW/lift_opB, iterated lift_opA onto multiTree_to_edge_1v,
-- and 1-vertex gluing (glue_two_oneFixed) of single-fixed-point multi-trees.
-- Splits the non-OrthoBowTie residual losslessly along strictly finite, terminal 2-valued invariants:
-- - H1: min(r2) = 3 (fixed r = 3 stratum, d >= 12)
-- - H2: min(r2) >= 4 and triple1 (1 in a, b, c, d >= 15)
-- - H3: min(r2) >= 4, exact2, and has2 (2 in a or b or c, d >= 15)
-- - H4: min(r2) >= 4, exact2, and no2_all (2 not in a, b, c, d >= 15)

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1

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

private lemma self_mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    a ∈ orbSet p a :=
  mem_orbSet.mpr (SameCycle.refl p a)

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

private lemma oL_pos {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    0 < oL p a :=
  Finset.card_pos.mpr ⟨a, self_mem_orbSet p a⟩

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

private lemma oL_inv {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p⁻¹ a = oL p a := by
  have horb : orbSet p⁻¹ a = orbSet p a := by
    ext x
    simp only [mem_orbSet]
    exact ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
      fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩
  simp [oL, horb]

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

private lemma sameCycle_inv_iff {α : Type*} (p : Perm α) (a b : α) :
    p⁻¹.SameCycle a b ↔ p.SameCycle a b :=
  ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
   fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩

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

private lemma ext0_sameCycle_iff {m : ℕ} (p : Perm (Fin m)) (a b : Fin m) :
    (ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv : (ext0 p)⁻¹ = ext0 p⁻¹ := by
    apply Equiv.ext; intro v
    refine Fin.cases ?_ (fun i => ?_) v
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_zero]
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_succ]
  have hpow : ∀ n : ℤ, (ext0 p ^ n) a.succ = ((p ^ n) a).succ := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        ext0_succ, zpow_add, zpow_one, Perm.mul_apply]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        hinv, ext0_succ, zpow_add, zpow_neg_one, Perm.mul_apply]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow] at hk; exact Fin.succ_injective _ hk
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow, hk]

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

private lemma sameCycle_mul_swap_zero_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (ext0 p * swap u.succ (0 : Fin (m + 1))).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  let t : Perm (Fin (m + 1)) := swap u.succ 0
  let q : Perm (Fin (m + 1)) := ext0 p * t
  have hq0 : q 0 = (p u).succ := by simp [q, t, ext0_succ]
  have hqu : q u.succ = 0 := by simp [q, t, ext0_zero]
  have hqne : ∀ i : Fin m, i ≠ u → q i.succ = (p i).succ := by
    intro i hi
    have hne : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
    simp [q, t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i), ext0_succ]
  have hstep : ∀ i : Fin m, q.SameCycle i.succ (p i).succ := by
    intro i
    by_cases hi : i = u
    · rw [hi]
      refine ⟨(2 : ℕ), ?_⟩
      rw [zpow_natCast, sq, Perm.mul_apply, hqu, hq0]
    · exact ⟨1, by simp [hqne i hi]⟩
  constructor
  · intro h
    by_contra hne
    have hinv : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q v = j.succ → p.SameCycle a j) := by
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        have hau : p.SameCycle a u := h0 rfl
        rw [hq0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact hau.trans ⟨1, rfl⟩⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = u
        · rw [hi, hqu]
          exact ⟨fun _ => hi ▸ hai, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · rw [hqne i hi]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨1, rfl⟩⟩
    have hinv_back : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q⁻¹ v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q⁻¹ v = j.succ → p.SameCycle a j) := by
      have hqinv0 : q⁻¹ 0 = u.succ := by rw [Perm.inv_eq_iff_eq]; exact hqu.symm
      have hqinvpu : q⁻¹ (p u).succ = 0 := by rw [Perm.inv_eq_iff_eq]; exact hq0.symm
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        rw [hqinv0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact h0 rfl⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = p u
        · subst hi; rw [hqinvpu]
          exact ⟨fun _ => hai.trans ⟨-1, by simp⟩, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · have hne' : p⁻¹ i ≠ u := fun heq => hi (by rw [← heq]; simp)
          have hqinv : q⁻¹ i.succ = (p⁻¹ i).succ := by
            rw [Perm.inv_eq_iff_eq]; rw [hqne (p⁻¹ i) hne']; simp
          rw [hqinv]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨-1, rfl⟩⟩
    rcases h with ⟨k, hk⟩
    have hpred : ∀ n : ℤ,
        ((q ^ n) a.succ = 0 → p.SameCycle a u) ∧
        (∀ j : Fin m, (q ^ n) a.succ = j.succ → p.SameCycle a j) := by
      intro n
      induction n using Int.induction_on with
      | zero =>
        simp only [zpow_zero, Perm.coe_one, id_eq]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [Fin.succ_injective _ hj]⟩
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact hinv _ ih.1 ih.2
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        exact hinv_back _ ih.1 ih.2
    exact hne ((hpred k).2 b hk)
  · rintro ⟨k, hk⟩
    have hpow : ∀ n : ℤ, q.SameCycle a.succ ((p ^ n) a).succ := by
      intro n
      induction n using Int.induction_on with
      | zero => simpa using SameCycle.refl q a.succ
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact ih.trans (hstep ((p ^ (n : ℤ)) a))
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        have hs := hstep (p⁻¹ ((p ^ (-(n : ℤ))) a))
        rw [perm_apply_inv] at hs
        exact ih.trans hs.symm
    have := hpow k
    rwa [hk] at this

private lemma sameCycle_swap_zero_mul_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (swap u.succ (0 : Fin (m + 1)) * ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv_eq : (swap u.succ (0 : Fin (m + 1)) * ext0 p)⁻¹ = ext0 p⁻¹ * swap u.succ 0 := by
    rw [mul_inv_rev, swap_inv]
    congr 1
  rw [← sameCycle_inv_iff, hinv_eq, sameCycle_mul_swap_zero_iff, sameCycle_inv_iff]

private def permSum {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) : Perm (Fin (d₁ + d₂)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma permSum_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i : Fin d₁) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (p₁ i)) := by
  simp [permSum]

private lemma permSum_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j : Fin d₂) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr (p₂ j)) := by
  simp [permSum]

private lemma permSum_one {d₁ d₂ : ℕ} :
    permSum (1 : Perm (Fin d₁)) (1 : Perm (Fin d₂)) = 1 := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]

private lemma permSum_mul {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
    permSum (p₁ * q₁) (p₂ * q₂) = permSum p₁ p₂ * permSum q₁ q₂ := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]

private lemma permSum_inv {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    (permSum p₁ p₂)⁻¹ = permSum p₁⁻¹ p₂⁻¹ :=
  (eq_inv_of_mul_eq_one_right (by rw [← permSum_mul, mul_inv_cancel, mul_inv_cancel, permSum_one])).symm

private lemma permSum_zpow_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (i : Fin d₁) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl ((p₁ ^ k) i)) := by
  induction k using Int.induction_on generalizing i with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inl, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inl, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_zpow_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (j : Fin d₂) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr ((p₂ ^ k) j)) := by
  induction k using Int.induction_on generalizing j with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inr, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inr, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_sameCycle_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₁) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
      p₁.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inl] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inl.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inl p₁ p₂ k a⟩

private lemma permSum_sameCycle_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₂) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
      p₂.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inr] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inr.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inr p₁ p₂ k a⟩

private lemma permSum_not_sameCycle_lr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a : Fin d₁) (b : Fin d₂) :
    ¬ (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)) := by
  rintro ⟨k, hk⟩
  rw [permSum_zpow_inl] at hk
  have := finSumFinEquiv.injective hk
  exact Sum.inl_ne_inr this

private lemma permSum_oL_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a : Fin d₁) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) = oL p₁ a := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
      (orbSet p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inl]
      constructor
      · intro hi; exact ⟨i, hi, rfl⟩
      · rintro ⟨j, hj, hjeq⟩
        have := Sum.inl.inj (finSumFinEquiv.injective hjeq)
        exact this ▸ hj
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc (permSum_not_sameCycle_lr p₁ p₂ a j)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma permSum_oL_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b : Fin d₂) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) = oL p₂ b := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
      (orbSet p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc.symm (permSum_not_sameCycle_lr p₁ p₂ i b)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inr]
      constructor
      · intro hj; exact ⟨j, hj, rfl⟩
      · rintro ⟨k, hk, hkeq⟩
        have := Sum.inr.inj (finSumFinEquiv.injective hkeq)
        exact this ▸ hk
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma multiset_count_map_eq_card_filter {α β : Type*} [DecidableEq β]
    (s : Multiset α) (f : α → β) (k : β) :
    (s.map f).count k = (s.filter (fun a => f a = k)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    by_cases h : f a = k
    · simp [h, ih]
    · simp [h, Ne.symm h, ih]

private lemma multiset_div_gcd {s : Multiset ℕ} {g : ℕ} (_hg : 0 < g) (hdvd : ∀ x ∈ s, g ∣ x) :
    (s.map (· / g)).map (g * ·) = s ∧ (s.map (· / g)).sum * g = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : g ∣ a := hdvd a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => hdvd x (Multiset.mem_cons_of_mem hx))
    refine ⟨?_, ?_⟩
    · simp only [Multiset.map_cons, ht.1, Nat.mul_div_cancel' ha]
    · simp only [Multiset.map_cons, Multiset.sum_cons, Nat.add_mul, ht.2, Nat.div_mul_cancel ha]

private lemma multiset_min_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, x ≤ y := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmin⟩
      by_cases ham : a ≤ m
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans ham (hmin y hyt)
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmin y hyt

private lemma multiset_max_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, y ≤ x := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmax⟩
      by_cases hma : m ≤ a
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans (hmax y hyt) hma
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmax y hyt

private lemma multiset_sum_ge_mul_card {s : Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s, m ≤ x) :
    s.card * m ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons, Nat.add_mul, one_mul]; omega

private lemma multiset_gcd_pos {s : Multiset ℕ} (hs : s ≠ 0) (hpos : ∀ x ∈ s, 0 < x) :
    0 < s.gcd := by
  rcases Multiset.exists_mem_of_ne_zero hs with ⟨x, hx⟩
  by_contra h0
  have hg0 : s.gcd = 0 := by omega
  have hx0 : x = 0 := by
    have := Multiset.gcd_dvd hx
    rw [hg0] at this; exact zero_dvd_iff.mp this
  exact (hpos x hx).ne' hx0

private lemma multiset_min_le_gap {d : ℕ} {b c : Multiset ℕ} {x : ℕ}
    (hb2 : 2 ≤ b.card) (hc2 : 2 ≤ c.card)
    (hbsum : b.sum = d) (hcsum : c.sum = d) (hle : b.card + c.card - 1 ≤ d)
    (hxb : ∀ y ∈ b, x ≤ y) (hxc : ∀ y ∈ c, x ≤ y) :
    x ≤ d + 2 - (b.card + c.card) := by
  have h1 : b.card * x ≤ d := hbsum ▸ multiset_sum_ge_mul_card hxb
  have h2 : c.card * x ≤ d := hcsum ▸ multiset_sum_ge_mul_card hxc
  have h3 : (b.card + c.card) * x ≤ 2 * d := by rw [Nat.add_mul]; omega
  set u := b.card + c.card
  set f := d + 2 - u
  have hu4 : 4 ≤ u := by omega
  have hf1 : 1 ≤ f := by omega
  have hd_eq : d = u + f - 2 := by omega
  by_contra hgt
  have hxf : f + 1 ≤ x := by omega
  have hmul : u * (f + 1) ≤ u * x := Nat.mul_le_mul_left u hxf
  have hbound2 : u * (f + 1) + 4 ≤ 2 * u + 2 * f := by omega
  zify at hu4 hf1 hbound2
  nlinarith

private lemma multiset_gcd_eq_one_of_mem_one {s : Multiset ℕ} (h1 : 1 ∈ s) : s.gcd = 1 :=
  Nat.eq_one_of_dvd_one (Multiset.gcd_dvd h1)

private lemma multiset_ne_zero_of_mem {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : s ≠ 0 := by
  rintro rfl; simp at h

private lemma multiset_add_singleton (s : Multiset ℕ) (a : ℕ) : s + {a} = a ::ₘ s := by
  rw [add_comm]; rfl

private lemma multiset_cons_add_singleton (a b : ℕ) (s : Multiset ℕ) :
    (a ::ₘ s) + {b} = (b ::ₘ s) + {a} := by
  rw [multiset_add_singleton, multiset_add_singleton, Multiset.cons_swap]

private lemma erase_mem_swap {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
    a ∈ s.erase b := by
  by_cases hab : a = b
  · subst hab; exact hb
  · exact (Multiset.mem_erase_of_ne hab).mpr ha

private lemma multiset_coe_cons_eq {α : Type*} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = a ::ₘ (l : Multiset α) := rfl

private lemma list_length_mul_le_sum {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, a ≤ x) :
    L.length * a ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [Nat.succ_mul]; omega

private lemma list_sum_le_length_mul {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, x ≤ a) :
    L.sum ≤ L.length * a := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [Nat.succ_mul]; omega

private lemma fullCycleType_conj {d : ℕ} (p q : Perm (Fin d)) :
    fullCycleType (q * p * q⁻¹) = fullCycleType p := by
  simp [fullCycleType]

private lemma fullCycleType_inv {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p⁻¹ = fullCycleType p := by
  simp [fullCycleType]

private lemma realizable_cast {d d' : ℕ} (h : d = d') {a b c : Multiset ℕ}
    (hr : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d'),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst h
  exact hr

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

private lemma transitive_iff_xy {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔
      ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({x, y} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; exact Subgroup.subset_closure (by simp)
      · rw [hg]; exact Subgroup.subset_closure (by simp)
      · rw [hg]
        have hz : z = (x * y)⁻¹ := eq_inv_of_mul_eq_one_right hxyz
        rw [hz]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
    · exact Subgroup.closure_mono (by
        intro g hg; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢; tauto)
  simp only [OMA.S_aist_zieve_conjecture_three_branch_points.Transitive, heq]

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

private lemma oL_eq_of_fullCycleType_singleton {m : ℕ} {p : Perm (Fin m)}
    (hp : fullCycleType p = {m}) (u : Fin m) : oL p u = m := by
  have hpos : 0 < m := Fin.pos u
  by_cases hm1 : m = 1
  · subst hm1
    have hpu : p u = u := Subsingleton.elim _ _
    exact (oL_eq_one_iff p u).mpr hpu
  · have h2 : 2 ≤ m := by omega
    have hct : p.cycleType = {m} := by
      have h1 : ∀ k ∈ p.cycleType, 2 ≤ k := fun k hk => two_le_of_mem_cycleType hk
      have hsub : p.cycleType ≤ fullCycleType p := by simp [fullCycleType]
      rw [hp] at hsub
      rcases Multiset.le_singleton.mp hsub with h0 | hfull
      · exfalso
        have hsum : (fullCycleType p).sum = m := by rw [hp]; simp
        have hcard : (fullCycleType p).card = 1 := by rw [hp]; simp
        simp only [fullCycleType, h0, zero_add, Multiset.sum_zero, Nat.sub_zero,
          Multiset.card_replicate] at hcard
        omega
      · exact hfull
    have hsupp : p.support.card = m := by
      rw [← sum_cycleType, hct]; simp
    have hsu : p.support = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hsupp)
    have hne : p u ≠ u := mem_support.mp (hsu ▸ Finset.mem_univ u)
    have hcyc : p.IsCycle := by
      rw [← Equiv.Perm.card_cycleType_eq_one, hct]; simp
    have horb : orbSet p u = Finset.univ := by
      ext x
      simp only [mem_orbSet, Finset.mem_univ, iff_true]
      exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ Finset.mem_univ x))
    simp [oL, horb]

private lemma exists_other_elem_of_fullCycleType {m : ℕ} (p : Perm (Fin m)) (u : Fin m)
    {k : ℕ} {rest : Multiset ℕ} (h : fullCycleType p = oL p u ::ₘ k ::ₘ rest) :
    ∃ v : Fin m, ¬ p.SameCycle u v ∧ oL p v = k := by
  classical
  by_cases hk1 : k = 1
  · subst hk1
    have hcnt : (fullCycleType p).count 1 = (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
      have hno1 : p.cycleType.count 1 = 0 :=
        Multiset.count_eq_zero.mpr (fun h1 => by have := two_le_of_mem_cycleType h1; omega)
      have hfix_card : (Finset.univ.filter (fun x : Fin m => p x = x)).card = m - p.cycleType.sum := by
        rw [sum_cycleType]
        have hcompl : (Finset.univ.filter (fun x : Fin m => p x = x)) = p.supportᶜ := by
          ext x; simp [mem_support]
        rw [hcompl, Finset.card_compl, Fintype.card_fin]
      simp [fullCycleType, Multiset.count_add, hno1, hfix_card]
    by_cases hpu : p u = u
    · have hou : oL p u = 1 := (oL_eq_one_iff p u).mpr hpu
      have hge2 : 1 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h, hou]
        simp
      obtain ⟨v, hv_mem, hvu⟩ := Finset.exists_mem_ne hge2 u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hvu (hsc.eq_of_left hpu).symm, (oL_eq_one_iff p v).mpr hv_mem⟩
    · have hge1 : 0 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hge1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hpu (hsc.symm.eq_of_left hv_mem ▸ hv_mem), (oL_eq_one_iff p v).mpr hv_mem⟩
  · have hk_pos : 0 < k := by
      have hmem : k ∈ fullCycleType p := by rw [h]; simp
      simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
      rcases hmem with hct | ⟨_, rfl⟩
      · have := two_le_of_mem_cycleType hct; omega
      · omega
    have hk2 : 2 ≤ k := by omega
    have hct_count : ∀ x, 2 ≤ x → (fullCycleType p).count x = p.cycleType.count x := by
      intro x hx
      have hrep : (Multiset.replicate (m - p.cycleType.sum) 1).count x = 0 :=
        Multiset.count_eq_zero.mpr (fun hm => by
          have := (Multiset.mem_replicate.mp hm).2; omega)
      simp [fullCycleType, Multiset.count_add, hrep]
    have hct_def : p.cycleType = p.cycleFactorsFinset.val.map (fun c => c.support.card) :=
      Equiv.Perm.cycleType_def p
    by_cases hkeq : oL p u = k
    · have hpu : p u ≠ u := fun h1 => by have := (oL_eq_one_iff p u).mpr h1; omega
      have hge2 : 2 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h, hkeq]; simp
      rw [hct_def, Multiset.count_map] at hge2
      have hcard_f : 1 < (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
        have hfeq : (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card =
            (Multiset.filter (fun a : Perm (Fin m) => k = a.support.card) p.cycleFactorsFinset.val).card := by
          change (Multiset.filter (fun c : Perm (Fin m) => c.support.card = k) p.cycleFactorsFinset.val).card = _
          congr 1; apply Multiset.filter_congr; intro c _; exact eq_comm
        omega
      obtain ⟨c, hc_mem, hne_c⟩ := Finset.exists_mem_ne hcard_f (p.cycleOf u)
      simp only [Finset.mem_filter] at hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_mem.1 v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_mem.1).2 v hv_supp] at h1
      refine ⟨v, ?_, ?_⟩
      · intro hsc
        exact hne_c (by rw [← hcv, hsc.cycleOf_eq])
      · rw [oL_eq_card_cycleOf hpv, hcv, hc_mem.2]
    · have hge1 : 1 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      have hk_mem : k ∈ p.cycleType := Multiset.count_pos.mp (by omega)
      rw [hct_def, Multiset.mem_map] at hk_mem
      rcases hk_mem with ⟨c, hc_mem, hc_card⟩
      have hc_cf : c ∈ p.cycleFactorsFinset := hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_cf v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_cf).2 v hv_supp] at h1
      have hov : oL p v = k := by rw [oL_eq_card_cycleOf hpv, hcv, hc_card]
      exact ⟨v, fun hsc => hkeq (by rw [oL_of_sameCycle hsc, hov]), hov⟩

private lemma ext0_fullCycleType {m : ℕ} (p : Perm (Fin m)) :
    fullCycleType (ext0 p) = fullCycleType p + {1} := by
  have hle := cycleType_sum_le p
  simp only [fullCycleType, ext0_cycleType]
  have hsub : m + 1 - p.cycleType.sum = (m - p.cycleType.sum) + 1 := by omega
  rw [hsub, Multiset.replicate_add, Multiset.replicate_one, add_assoc]

private lemma mul_count_fullCycleType {d : ℕ} (p : Perm (Fin d)) (m : ℕ) :
    m * (fullCycleType p).count m = (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
  classical
  rcases m with _ | _ | m'
  · rw [zero_mul, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; exact (oL_pos p u).ne'
  · change 1 * (fullCycleType p).count 1 = (Finset.univ.filter (fun u : Fin d => oL p u = 1)).card
    have hct : (fullCycleType p).count 1 = d - p.cycleType.sum := by
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate_self]
      have h0 : p.cycleType.count 1 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        have := p.two_le_of_mem_cycleType h; omega)
      omega
    rw [one_mul, hct, Perm.sum_cycleType]
    have hfilt : Finset.univ.filter (fun u : Fin d => oL p u = 1) = Finset.univ \ p.support := by
      ext u; simp [oL_eq_one_iff, Perm.mem_support]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  · set k := m' + 2
    have hct : (fullCycleType p).count k = (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
      have hne1 : 1 ≠ k := by omega
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate, hne1, ↓reduceIte, add_zero]
      rw [Perm.cycleType_def, multiset_count_map_eq_card_filter]
      rfl
    rw [hct]
    let S := p.cycleFactorsFinset.filter (fun c => c.support.card = k)
    have hbi : Finset.univ.filter (fun u : Fin d => oL p u = k) = S.biUnion (fun c => c.support) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
      constructor
      · intro ho
        have hu_ne : p u ≠ u := fun hfix => by rw [(oL_eq_one_iff p u).mpr hfix] at ho; omega
        have hcy : p.cycleOf u ∈ p.cycleFactorsFinset :=
          p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
        refine ⟨p.cycleOf u, ⟨hcy, ?_⟩, ?_⟩
        · rw [← oL_eq_card_cycleOf hu_ne]; exact ho
        · rw [Perm.mem_support, Perm.cycleOf_apply_self]; exact hu_ne
      · rintro ⟨c, ⟨hc_mem, hc_card⟩, hu_in⟩
        have hcu : c u = p u := (p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
        have hu_ne : p u ≠ u := by rw [← hcu]; exact Perm.mem_support.mp hu_in
        have hc_eq : p.cycleOf u = c := by
          have h1 : p.cycleOf u ∈ p.cycleFactorsFinset :=
            p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
          by_contra hne
          have hd := p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u
          rcases hd with h0 | h0
          · rw [Perm.cycleOf_apply_self] at h0; exact hu_ne h0
          · exact Perm.mem_support.mp hu_in h0
        rw [oL_eq_card_cycleOf hu_ne, hc_eq, hc_card]
    rw [hbi, Finset.card_biUnion]
    · calc k * S.card = ∑ _c ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ c ∈ S, c.support.card := Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.symm)
    · intro c1 hc1 c2 hc2 hne
      have hd := p.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1 hne
      exact hd.disjoint_support

private lemma exists_mem_oL_of_mem_fullCycleType {d m : ℕ} {p : Perm (Fin d)}
    (hm : m ∈ fullCycleType p) : ∃ u : Fin d, oL p u = m := by
  classical
  have hpos : 0 < (fullCycleType p).count m := Multiset.count_pos.mpr hm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hm
    rcases hm with h | ⟨_, h⟩
    · have := p.two_le_of_mem_cycleType h; omega
    · omega
  have hcard : 0 < (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
    rw [← mul_count_fullCycleType]; exact Nat.mul_pos hm_pos hpos
  rcases Finset.card_pos.mp hcard with ⟨u, hu⟩
  exact ⟨u, (Finset.mem_filter.mp hu).2⟩

private lemma oL_mem_fullCycleType {d : ℕ} (p : Perm (Fin d)) (u : Fin d) :
    oL p u ∈ fullCycleType p := by
  classical
  rw [← Multiset.count_pos]
  have h1 := mul_count_fullCycleType p (oL p u)
  have hmem : u ∈ Finset.univ.filter (fun v : Fin d => oL p v = oL p u) := by simp
  have hpos : 0 < (Finset.univ.filter (fun v : Fin d => oL p v = oL p u)).card :=
    Finset.card_pos.mpr ⟨u, hmem⟩
  rw [← h1] at hpos
  exact Nat.pos_of_mul_pos_left hpos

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

private lemma permSum_fullCycleType {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    fullCycleType (permSum p₁ p₂) = fullCycleType p₁ + fullCycleType p₂ := by
  classical
  ext m
  by_cases hm : m = 0
  · subst hm
    have h0 : ∀ {d : ℕ} (p : Perm (Fin d)), (fullCycleType p).count 0 = 0 := fun p =>
      Multiset.count_eq_zero.mpr (fun hmem => by
        simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
        rcases hmem with hct | ⟨_, h1⟩
        · have := two_le_of_mem_cycleType hct; omega
        · omega)
    rw [Multiset.count_add, h0, h0, h0]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [Multiset.count_add, mul_add, mul_count_fullCycleType, mul_count_fullCycleType, mul_count_fullCycleType]
    have hpart : (Finset.univ.filter (fun x : Fin (d₁ + d₂) => oL (permSum p₁ p₂) x = m)) =
        (Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
        (Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j)) := by
      ext x
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
      cases s with
      | inl i =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inl]
        constructor
        · intro hi; left; exact ⟨i, hi, rfl⟩
        · rintro (⟨k, hk, hkeq⟩ | ⟨k, _, hkeq⟩)
          · have := Sum.inl.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
      | inr j =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inr]
        constructor
        · intro hj; right; exact ⟨j, hj, rfl⟩
        · rintro (⟨k, _, hkeq⟩ | ⟨k, hk, hkeq⟩)
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
          · have := Sum.inr.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
    have hdisj : Disjoint
        ((Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)))
        ((Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, _, heq⟩
      exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
    rw [hpart, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
      Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]

private lemma permSum_glue_alg {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁))
    let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
    (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂ = 1 := by
  intro i₁ i₂ j₁ j₂
  have hcomm : swap j₁ j₂ * permSum y₁ y₂ = permSum y₁ y₂ * swap i₁ i₂ := by
    apply Equiv.ext; intro x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl a =>
      simp only [Perm.mul_apply, permSum_inl]
      by_cases ha : a = u₁
      · subst ha
        have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inl a)) = i₂ := swap_apply_left i₁ i₂
        have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a))) = j₂ := swap_apply_left j₁ j₂
        rw [h1, h2]; exact (permSum_inr y₁ y₂ u₂).symm
      · have hne1 : finSumFinEquiv (Sum.inl a) ≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h))
        have hne2 : finSumFinEquiv (Sum.inl a) ≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
        have hne3 : finSumFinEquiv (Sum.inl (y₁ a)) ≠ j₁ := fun h =>
          ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
        have hne4 : finSumFinEquiv (Sum.inl (y₁ a)) ≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
        rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, permSum_inl]
    | inr b =>
      simp only [Perm.mul_apply, permSum_inr]
      by_cases hb : b = u₂
      · subst hb
        have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inr b)) = i₁ := swap_apply_right i₁ i₂
        have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b))) = j₁ := swap_apply_right j₁ j₂
        rw [h1, h2]; exact (permSum_inl y₁ y₂ u₁).symm
      · have hne1 : finSumFinEquiv (Sum.inr b) ≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        have hne2 : finSumFinEquiv (Sum.inr b) ≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h))
        have hne3 : finSumFinEquiv (Sum.inr (y₂ b)) ≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        have hne4 : finSumFinEquiv (Sum.inr (y₂ b)) ≠ j₂ := fun h =>
          hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
        rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, permSum_inr]
  calc (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂
      = permSum x₁ x₂ * (swap j₁ j₂ * permSum y₁ y₂) * swap i₁ i₂ * permSum z₁ z₂ := by group
    _ = permSum x₁ x₂ * (permSum y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * permSum z₁ z₂ := by rw [hcomm]
    _ = permSum x₁ x₂ * permSum y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * permSum z₁ z₂ := by group
    _ = permSum x₁ x₂ * permSum y₁ y₂ * permSum z₁ z₂ := by rw [swap_mul_self, mul_one]
    _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by rw [permSum_mul, permSum_mul]
    _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]

private lemma permSum_glue_transitive {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁))
    let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
    Transitive (permSum x₁ x₂ * swap j₁ j₂) (permSum y₁ y₂ * swap i₁ i₂) (permSum z₁ z₂) := by
  intro i₁ i₂ j₁ j₂
  have hxyz' := permSum_glue_alg hxyz₁ hxyz₂ u₁ u₂
  rw [transitive_iff_yz hxyz']
  set y' := permSum y₁ y₂ * swap i₁ i₂
  set z' := permSum z₁ z₂
  set G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d₁ + d₂))))
  have hy'_mem : y' ∈ G := Subgroup.subset_closure (by simp)
  have hz'_mem : z' ∈ G := Subgroup.subset_closure (by simp)
  have hnot : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hstep_y : ∀ a b : Fin (d₁ + d₂), (permSum y₁ y₂).SameCycle a b → ∃ g ∈ G, g a = b := by
    intro a b hab
    have hsc : y'.SameCycle a b := by
      by_cases ha1 : (permSum y₁ y₂).SameCycle i₁ a
      · have hb1 : (permSum y₁ y₂).SameCycle i₁ b := ha1.trans hab
        have h1 := (sameCycle_mul_swap (permSum y₁ y₂) hnot a).mpr (Or.inl ha1)
        have h2 := (sameCycle_mul_swap (permSum y₁ y₂) hnot b).mpr (Or.inl hb1)
        exact h1.symm.trans h2
      · by_cases ha2 : (permSum y₁ y₂).SameCycle i₂ a
        · have hb2 : (permSum y₁ y₂).SameCycle i₂ b := ha2.trans hab
          have h1 := (sameCycle_mul_swap (permSum y₁ y₂) hnot a).mpr (Or.inr ha2)
          have h2 := (sameCycle_mul_swap (permSum y₁ y₂) hnot b).mpr (Or.inr hb2)
          exact h1.symm.trans h2
        · exact (sameCycle_mul_swap_other (permSum y₁ y₂) ha1 ha2).mpr hab
    rcases hsc with ⟨k, hk⟩
    exact ⟨y' ^ k, Subgroup.zpow_mem G hy'_mem k, hk⟩
  have hreach_inl : ∀ a b : Fin d₁,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl b) := by
    intro a b
    have h1 := (transitive_iff_yz hxyz₁).mp htr₁ a b
    rcases h1 with ⟨g₁, hg₁, rfl⟩
    induction hg₁ using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxy | hxz
      · rw [hxy]; exact hstep_y _ _ ((permSum_sameCycle_inl y₁ y₂ a (y₁ a)).mpr ⟨1, by simp⟩)
      · rw [hxz]; exact ⟨z', hz'_mem, permSum_inl z₁ z₂ a⟩
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih2 a with ⟨g2, hg2, heq2⟩
      rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv x _ ih =>
      rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hreach_inr : ∀ a b : Fin d₂,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inr a)) = finSumFinEquiv (Sum.inr b) := by
    intro a b
    have h2 := (transitive_iff_yz hxyz₂).mp htr₂ a b
    rcases h2 with ⟨g₂, hg₂, rfl⟩
    induction hg₂ using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxy | hxz
      · rw [hxy]; exact hstep_y _ _ ((permSum_sameCycle_inr y₁ y₂ a (y₂ a)).mpr ⟨1, by simp⟩)
      · rw [hxz]; exact ⟨z', hz'_mem, permSum_inr z₁ z₂ a⟩
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih2 a with ⟨g2, hg2, heq2⟩
      rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv x _ ih =>
      rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hbridge : ∃ g ∈ G, g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)) := by
    refine ⟨y', hy'_mem, ?_⟩
    change permSum y₁ y₂ (swap i₁ i₂ i₁) = finSumFinEquiv (Sum.inr (y₂ u₂))
    rw [swap_apply_left, permSum_inr]
  intro p q
  obtain ⟨sp, rfl⟩ := finSumFinEquiv.surjective p
  obtain ⟨sq, rfl⟩ := finSumFinEquiv.surjective q
  cases sp with
  | inl a =>
    cases sq with
    | inl b => exact hreach_inl a b
    | inr b =>
      rcases hreach_inl a u₁ with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inr (y₂ u₂) b with ⟨g2, hg2, heq2⟩
      exact ⟨g2 * gb * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 hgb) hg1, by
        rw [Perm.mul_apply, Perm.mul_apply, heq1, show finSumFinEquiv (Sum.inl u₁) = i₁ from rfl,
          heqb, heq2]⟩
  | inr a =>
    cases sq with
    | inr b => exact hreach_inr a b
    | inl b =>
      rcases hreach_inr a (y₂ u₂) with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inl u₁ b with ⟨g2, hg2, heq2⟩
      have hbinv : gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂))) = i₁ :=
        (Perm.inv_eq_iff_eq).mpr heqb.symm
      exact ⟨g2 * gb⁻¹ * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hgb)) hg1, by
        rw [Perm.mul_apply, Perm.mul_apply, heq1, hbinv,
          show i₁ = finSumFinEquiv (Sum.inl u₁) from rfl, heq2]⟩

private lemma lift_opW {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y * t
    let z' := ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' = fullCycleType z + {1} ∧
    oL y' 0 = oL y u + 1 ∧ oL z' 0 = 1 ∧ y'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL z' e.succ = oL z e ∧ (∀ f : Fin m, z'.SameCycle e.succ f.succ ↔ z.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ext0 y * t = ty * ext0 y := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * ty * (ext0 y * t) * ext0 z := rfl
      _ = ext0 x * ty * (ty * ext0 y) * ext0 z := by rw [hty_conj]
      _ = ext0 x * (ty * ty) * ext0 y * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [ty]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0y : y' 0 = (y u).succ := by simp [y', t, ext0_succ]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ⟨z', hz', rfl⟩⟩
      by_cases hau : a = u
      · subst hau
        exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_zero, ext0_succ]⟩
      · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
        exact ⟨y', hy', by simp [y', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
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
      rcases htr_yz (y u) i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 (y u) with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0y, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_mul_swap (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' = fullCycleType z + {1} := ext0_fullCycleType z
  have hy_sc0 : y'.SameCycle u.succ 0 :=
    (sameCycle_mul_swap (ext0 y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = oL y u + 1 := by
    rw [← oL_of_sameCycle hy_sc0, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero]
  have hoL_z0 : oL z' 0 = 1 := ext0_oL_zero z
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hy_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ z e, fun f => ext0_sameCycle_succ z e f⟩

private lemma lift_opB {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y
    let z' := t * ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' = fullCycleType y + {1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    oL y' 0 = 1 ∧ oL z' 0 = oL z u + 1 ∧ z'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL y' e.succ = oL y e ∧ (∀ f : Fin m, y'.SameCycle e.succ f.succ ↔ y.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ty * ext0 y = ext0 y * t := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * (ty * ext0 y) * (t * ext0 z) := by simp [x', y', z', mul_assoc]
      _ = ext0 x * (ext0 y * t) * (t * ext0 z) := by rw [hty_conj]
      _ = ext0 x * ext0 y * (t * t) * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [t]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : z' 0 = u.succ := by simp [z', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨⟨y', hy', rfl⟩, ?_⟩
      by_cases haz : z a = u
      · exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_succ, ext0_zero, haz]⟩
      · have hne : (z a).succ ≠ u.succ := fun h => haz (Fin.succ_injective _ h)
        exact ⟨z', hz', by simp [z', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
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
      exact ⟨g * z', G.mul_mem hg hz', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' = fullCycleType y + {1} := ext0_fullCycleType y
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_swap_mul (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  have hz_sc0 : z'.SameCycle u.succ 0 :=
    (sameCycle_swap_mul (ext0 z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = 1 := ext0_oL_zero y
  have hoL_z0 : oL z' 0 = oL z u + 1 := by
    rw [← oL_of_sameCycle hz_sc0, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero]
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hz_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ y e, fun f => ext0_sameCycle_succ y e f⟩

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

private def HasMultiTree (d : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    oL x g = b.card + c.card - 1 ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    (∀ u : Fin d, ∃ w : Fin d, y.SameCycle u w ∧ x.SameCycle g (y w)) ∧
    (∀ u : Fin d, ∃ w : Fin d, z.SameCycle u w ∧ x.SameCycle g (y w))

private lemma multiTree_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d' b c := by
  subst h; exact ht

private lemma multiTree_symm {d : ℕ} {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d c b := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with hs | hs | hs <;> rw [hs]
      · exact inv_inv x ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv y ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv z ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j
    rcases htr i j with ⟨p, hp, hij⟩
    exact ⟨p, hsub hp, hij⟩
  have hzi : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hface_iff : ∀ w : Fin d, x⁻¹.SameCycle g (z⁻¹ w) ↔ x.SameCycle g (y w) := by
    intro w
    rw [sameCycle_inv_iff, hzi, Perm.mul_apply]
    exact ⟨fun h => h.trans ⟨-1, by simp⟩, fun h => h.trans ⟨1, rfl⟩⟩
  have hgoL_inv : oL x⁻¹ g = oL x g := by
    simp only [oL]; congr 1; ext v; simp only [mem_orbSet]; exact sameCycle_inv_iff x g v
  refine ⟨x⁻¹, z⁻¹, y⁻¹, g, hxyz', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgoL_inv, hgoL, add_comm]
  · rw [fullCycleType_inv, hfx, add_comm]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · intro u; rcases hzf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff z u w).mpr hw1, (hface_iff w).mpr hw2⟩
  · intro u; rcases hyf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff y u w).mpr hw1, (hface_iff w).mpr hw2⟩

private lemma multiTree_base_one : HasMultiTree 1 {1} {1} := by
  refine ⟨1, 1, 1, 0, by simp, fun i j => ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩,
    ?_, ?_, ?_, ?_,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩⟩
  · simp [oL, orbSet_eq_singleton (rfl : (1 : Perm (Fin 1)) 0 = 0)]
  · simp [fullCycleType]
  · simp [fullCycleType]
  · simp [fullCycleType]

private lemma multiTree_opA_iter (r : ℕ) :
    ∀ {d k s1 s2 : ℕ} {b c : Multiset ℕ},
    k ≤ d →
    (∃ (x y z : Perm (Fin d)) (g u : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d - k) 1 ∧
      fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2 ∧
      (∀ v : Fin d, ∃ w : Fin d, y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin d, ∃ w : Fin d, z.SameCycle v w ∧ x.SameCycle g (y w))) →
    ∃ (x y z : Perm (Fin (d + r))) (g u : Fin (d + r)),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d + r - k) 1 ∧
      fullCycleType y = (s1 + r) ::ₘ b ∧ fullCycleType z = (s2 + r) ::ₘ c ∧
      oL y u = s1 + r ∧ oL z u = s2 + r ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), z.SameCycle v w ∧ x.SameCycle g (y w)) := by
  induction r with
  | zero => intro d k s1 s2 b c _ h; simpa using h
  | succ r ih =>
    intro d k s1 s2 b c hk h0
    rcases ih hk h0 with ⟨x, y, z, g, u, hxyz, htr, hgoL, hfx, hfy, hfz, hyu, hzu, hyf, hzf⟩
    rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_sc, _, hz_sc⟩
    let t := swap u.succ (0 : Fin (d + r + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    let g' := t g.succ
    have hsc_x' : ∀ a b : Fin (d + r + 1), x'.SameCycle a b ↔ (ext0 x).SameCycle (t a) (t b) := by
      intro a b
      have hconj : x' = t * ext0 x * t⁻¹ := by simp [x', t]
      rw [hconj]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply] at hn
        have h2 := congrArg t hn
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti] at h2
        simpa [t] using h2
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply]
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti, hn]; simp [t]
    have hgoL' : oL x' g' = k := by
      have hcard : (orbSet x' g').card = (orbSet (ext0 x) g.succ).card := by
        refine Finset.card_bij (fun a _ => t a) ?_ ?_ ?_
        · intro a ha; rw [mem_orbSet] at ha ⊢; rw [hsc_x'] at ha; simpa [g', t] using ha
        · intro a1 _ a2 _ h; exact t.injective h
        · intro b hb; rw [mem_orbSet] at hb
          refine ⟨t b, ?_, by simp [t]⟩
          rw [mem_orbSet, hsc_x']; simpa [g', t] using hb
      rw [oL, hcard, ← oL, ext0_oL_succ, hgoL]
    have hfx'' : fullCycleType x' = k ::ₘ Multiset.replicate (d + (r + 1) - k) 1 := by
      change fullCycleType (t * ext0 x * t) = _
      rw [hfx', hfx]
      have hrep : Multiset.replicate (d + r - k) 1 + {1} = Multiset.replicate (d + (r + 1) - k) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [Multiset.cons_add, hrep]
    have hfy'' : fullCycleType y' = (s1 + (r + 1)) ::ₘ b := by
      rw [hfy, hyu] at hfy'
      have h1 : fullCycleType y' + {s1 + r} = (s1 + (r + 1)) ::ₘ b + {s1 + r} := by
        rw [hfy', show s1 + r + 1 = s1 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hfz'' : fullCycleType z' = (s2 + (r + 1)) ::ₘ c := by
      rw [hfz, hzu] at hfz'
      have h1 : fullCycleType z' + {s2 + r} = (s2 + (r + 1)) ::ₘ c + {s2 + r} := by
        rw [hfz', show s2 + r + 1 = s2 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hy_face_lift : ∀ e : Fin (d + r), x.SameCycle g (y e) → x'.SameCycle g' (y' e.succ) := by
      intro e he
      rw [hsc_x']
      have h1 : t g' = g.succ := by simp [g', t]
      have h2 : t (y' e.succ) = (y e).succ := by simp [y', t, ext0_succ]
      rw [h1, h2, ext0_sameCycle_iff]; exact he
    have h0_y : y'.SameCycle 0 u.succ := ⟨1, by simp [y', t, ext0_zero]⟩
    have h0_z : z'.SameCycle u.succ 0 := ⟨1, by simp [z', t, ext0_zero]⟩
    refine ⟨x', y', z', g', u.succ, hxyz', htr', hgoL', hfx'', hfy'', hfz'',
      by rw [(hy_sc u (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_sc u (SameCycle.refl _ _)).1, hzu]; omega, ?_, ?_⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hyf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_y.trans ((sameCycle_swap_zero_mul_iff y u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hyf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_swap_zero_mul_iff y u e w).mpr hw1, hy_face_lift w hw2⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hzf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_z.symm.trans ((sameCycle_mul_swap_zero_iff z u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hzf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_mul_swap_zero_iff z u e w).mpr hw1, hy_face_lift w hw2⟩

private lemma multiTree_attach_white {d m y0 : ℕ} {b c : Multiset ℕ}
    (hm : 1 ≤ m) (hmy : m < y0) (hk_le : b.card + c.card ≤ d)
    (ht : HasMultiTree d b ((y0 - m) ::ₘ c)) :
    HasMultiTree (d + m) (m ::ₘ b) (y0 ::ₘ c) := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hmem : y0 - m ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hmem with ⟨u0, hu0⟩
  rcases hzf u0 with ⟨u, hu_sc, hu_face⟩
  have hu_oL : oL z u = y0 - m := by rw [← oL_of_sameCycle hu_sc, hu0]
  have hxu_oL : oL x (y u) = b.card + ((y0 - m) ::ₘ c).card - 1 := by
    rw [← oL_of_sameCycle hu_face, hgoL]
  rcases lift_opB hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, hz_sc0, _, _, hy_sc1⟩
  let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y1 := ext0 y
  let z1 := swap u.succ (0 : Fin (d + 1)) * ext0 z
  let g1 : Fin (d + 1) := g.succ
  have hk_eq : b.card + ((y0 - m) ::ₘ c).card - 1 = b.card + c.card := by simp
  have hgoL1 : oL x1 g1 = b.card + c.card + 1 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    rw [oL_of_sameCycle hsc_gu]
    have hns : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
    have ho := oL_mul_swap_left (ext0 x) hns
    rw [ext0_oL_succ, ext0_oL_zero, hxu_oL, hk_eq] at ho; exact ho
  have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 := by
    rw [hfx, hxu_oL, hk_eq] at hfx1
    have h1 : fullCycleType x1 + {b.card + c.card} =
        ((b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
      rw [hfx1]
      have hrep : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
      rw [hrep]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hfy1' : fullCycleType y1 = 1 ::ₘ b := by
    rw [hfy1, hfy, add_comm, Multiset.singleton_add]
  have hfz1' : fullCycleType z1 = (y0 - m + 1) ::ₘ c := by
    rw [hfz, hu_oL] at hfz1
    have h1 : fullCycleType z1 + {y0 - m} = (y0 - m + 1) ::ₘ c + {y0 - m} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hx1_g0 : x1.SameCycle g1 0 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    exact hsc_gu.trans ⟨1, by simp [x1, ext0_zero]⟩
  have hyf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hyf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (ext0_sameCycle_iff y e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hzf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hzf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (sameCycle_swap_zero_mul_iff z u e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hbase1 : ∃ (x1 y1 z1 : Perm (Fin (d + 1))) (g1 u1 : Fin (d + 1)),
      x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
      oL x1 g1 = b.card + c.card + 1 ∧
      fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 ∧
      fullCycleType y1 = 1 ::ₘ b ∧ fullCycleType z1 = (y0 - m + 1) ::ₘ c ∧
      oL y1 u1 = 1 ∧ oL z1 u1 = y0 - m + 1 ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) :=
    ⟨x1, y1, z1, g1, 0, hxyz1, htr1, hgoL1, hfx1', hfy1', hfz1', hy0, by rw [hz0, hu_oL], hyf1, hzf1⟩
  rcases multiTree_opA_iter (m - 1) (by omega) hbase1 with
    ⟨xf, yf, zf, gf, _, hxyzf, htrf, hgoLf, hfxf, hfyf, hfzf, _, _, hyff, hzff⟩
  have hdim : d + 1 + (m - 1) = d + m := by omega
  have h1m : 1 + (m - 1) = m := by omega
  have hy0m : y0 - m + 1 + (m - 1) = y0 := by omega
  have hcard_eq : (m ::ₘ b).card + (y0 ::ₘ c).card - 1 = b.card + c.card + 1 := by simp; omega
  rw [h1m] at hfyf; rw [hy0m] at hfzf
  exact multiTree_cast hdim ⟨xf, yf, zf, gf, hxyzf, htrf, by rw [hcard_eq]; exact hgoLf,
    by rw [hcard_eq]; exact hfxf, hfyf, hfzf, hyff, hzff⟩

private lemma multiTree_inflate {d g : ℕ} {b c : Multiset ℕ} (_hd : 1 ≤ d) (hg : 1 ≤ g)
    (ht : HasMultiTree d b c) :
    HasMultiTree (d * g) (b.map (g * ·)) (c.map (g * ·)) := by
  by_cases hg1 : g = 1
  · subst hg1; simp only [mul_one, one_mul, Multiset.map_id']; exact ht
  have hg2 : 2 ≤ g := by omega
  rcases ht with ⟨x, y, z, gf, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  let z0 : Fin g := ⟨0, by omega⟩
  let glast : Fin g := ⟨g - 1, by omega⟩
  have hnot0 : ¬ (0 < z0.val) := by change ¬ (0 < 0); omega
  have hnot_glast : ¬ (glast.val + 1 < g) := by change ¬ (g - 1 + 1 < g); omega
  let Xp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if p.2 = z0 then (x p.1, z0) else p
      invFun := fun p => if p.2 = z0 then (x⁻¹ p.1, z0) else p
      left_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk]
      right_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk] }
  let Yp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (y p.1, z0)
      invFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (y⁻¹ p.1, glast)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_inv_apply, hkl]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_apply_inv, hkz] }
  let Zp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (z p.1, glast)
      invFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (z⁻¹ p.1, z0)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_inv_apply, hkz]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_apply_inv, hkl] }
  have hXYZ : Xp * Yp * Zp = 1 := by
    apply Equiv.ext; rintro ⟨e, k⟩
    change Xp (Yp (Zp (e, k))) = (e, k)
    by_cases hk : 0 < k.val
    · have hZp_v : Zp (e, k) = (e, ⟨k.val - 1, by omega⟩) := by simp [Zp, hk]
      have hlt : k.val - 1 + 1 < g := by omega
      have hkeq : (⟨k.val - 1 + 1, hlt⟩ : Fin g) = k := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
      have hYp_v : Yp (e, ⟨k.val - 1, by omega⟩) = (e, k) := by
        change (if h : k.val - 1 + 1 < g then (e, ⟨k.val - 1 + 1, h⟩) else (y e, z0)) = (e, k)
        rw [dif_pos hlt, hkeq]
      have hne0 : k ≠ z0 := fun h => by have := congrArg Fin.val h; change k.val = 0 at this; omega
      have hXp_v : Xp (e, k) = (e, k) := by simp [Xp, hne0]
      rw [hZp_v, hYp_v, hXp_v]
    · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
      have hZp_v : Zp (e, k) = (z e, glast) := by simp [Zp, hk]
      have hYp_v : Yp (z e, glast) = (y (z e), z0) := by
        change (if h : glast.val + 1 < g then (z e, ⟨glast.val + 1, h⟩) else (y (z e), z0)) = _
        rw [dif_neg hnot_glast]
      have hXp_v : Xp (y (z e), z0) = (x (y (z e)), z0) := by simp [Xp]
      have hxyz_e : x (y (z e)) = e := by
        have := congrArg (fun p : Perm (Fin d) => p e) hxyz
        simpa [Perm.mul_apply] using this
      rw [hZp_v, hYp_v, hXp_v, hxyz_e, hkz]
  have hYp_pow : ∀ (e : Fin d) (j : ℕ) (hj : j < g), (Yp ^ j) (e, z0) = (e, ⟨j, hj⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [z0]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      simp only [Yp, Equiv.coe_fn_mk, hj, ↓reduceDIte]
  have hYp_g : ∀ e : Fin d, (Yp ^ g) (e, z0) = (y e, z0) := by
    intro e
    have hpow : Yp ^ g = Yp * Yp ^ (g - 1) := by rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply, hYp_pow e (g - 1) (by omega)]
    have hnot : ¬ (g - 1 + 1 < g) := by omega
    simp only [Yp, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
  have hYp_mg : ∀ (e : Fin d) (n : ℤ), (Yp ^ (n * (g : ℤ))) (e, z0) = ((y ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hYp_g ((y ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hYp_g, perm_apply_inv]
  have hZp_pow_down : ∀ (e : Fin d) (j : ℕ), j < g → (Zp ^ j) (e, glast) = (e, ⟨g - 1 - j, by omega⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [glast]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      have hpos : 0 < g - 1 - j := by omega
      simp only [Zp, Equiv.coe_fn_mk, hpos, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1 = g - 1 - (j + 1); omega))
  have hZp_g : ∀ e : Fin d, (Zp ^ g) (e, z0) = (z e, z0) := by
    intro e
    have hpow : Zp ^ g = Zp ^ (g - 1) * Zp := by rw [← pow_succ, Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply]
    have hz_step : Zp (e, z0) = (z e, glast) := by
      simp only [Zp, Equiv.coe_fn_mk, hnot0, ↓reduceDIte]
    rw [hz_step, hZp_pow_down (z e) (g - 1) (by omega)]
    exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1) = 0; omega))
  have hZp_mg : ∀ (e : Fin d) (n : ℤ), (Zp ^ (n * (g : ℤ))) (e, z0) = ((z ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hZp_g ((z ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hZp_g, perm_apply_inv]
  have hYp_sc_k : ∀ (e : Fin d) (k : Fin g), Yp.SameCycle (e, z0) (e, k) := fun e k =>
    ⟨k.val, by simpa using hYp_pow e k.val k.isLt⟩
  have hZp_sc_k : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, glast) (e, k) := fun e k =>
    ⟨((g - 1 - k.val : ℕ) : ℤ), by
      rw [zpow_natCast]
      have h := hZp_pow_down e (g - 1 - k.val) (by omega)
      have heq : (⟨g - 1 - (g - 1 - k.val), by omega⟩ : Fin g) = k := Fin.ext (by change g - 1 - (g - 1 - k.val) = k.val; omega)
      simpa [heq] using h⟩
  have hYp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Yp.SameCycle (e1, k1) (e2, k2) ↔ y.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hred : Yp.SameCycle (e1, k1) (e2, k2) ↔ Yp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
       fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hYp_mg] at hm
      have hrn : r = (r.toNat : ℤ) := (Int.toNat_of_nonneg hr0).symm
      rw [hrn, zpow_natCast, hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
      have h1 : (y ^ q) e1 = e2 := congrArg Prod.fst hm
      exact ⟨q, h1⟩
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hYp_mg, hn]⟩
  have hZp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Zp.SameCycle (e1, k1) (e2, k2) ↔ z.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hsc0 : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, z0) (e, k) := fun e k =>
      (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
    have hred : Zp.SameCycle (e1, k1) (e2, k2) ↔ Zp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
       fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hZp_mg] at hm
      by_cases hr_zero : r = 0
      · rw [hr_zero, zpow_zero, Perm.coe_one, id_eq] at hm
        exact ⟨q, congrArg Prod.fst hm⟩
      · have hr1 : r = (r.toNat - 1 : ℕ) + 1 := by omega
        have hr_lt : r.toNat - 1 < g := by omega
        rw [hr1, zpow_add_one, Perm.mul_apply] at hm
        have hz_s : Zp ((z ^ q) e1, z0) = (z ((z ^ q) e1), glast) := by simp [Zp, z0]
        rw [hz_s, zpow_natCast, hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm
        have h2 := congrArg (fun p : Fin d × Fin g => p.2.val) hm
        simp [z0] at h2; omega
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hZp_mg, hn]⟩
  have hXp_pow : ∀ (e : Fin d) (n : ℤ), (Xp ^ n) (e, z0) = ((x ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        zpow_add, zpow_one, Perm.mul_apply]
      simp [Xp]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        zpow_add, zpow_neg_one, Perm.mul_apply]
      rw [Perm.inv_eq_iff_eq]; simp [Xp]
  have hXp_sc0 : ∀ (e1 e2 : Fin d) (k : Fin g), Xp.SameCycle (e1, z0) (e2, k) ↔ k = z0 ∧ x.SameCycle e1 e2 := by
    intro e1 e2 k
    constructor
    · rintro ⟨n, hn⟩; rw [hXp_pow] at hn
      exact ⟨(congrArg Prod.snd hn).symm, ⟨n, congrArg Prod.fst hn⟩⟩
    · rintro ⟨rfl, ⟨n, hn⟩⟩; exact ⟨n, by rw [hXp_pow, hn]⟩
  have hXp_fix : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → Xp (e, k) = (e, k) := fun e k hk => by simp [Xp, hk]
  let φ : Fin d × Fin g ≃ Fin (d * g) := finProdFinEquiv
  let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
    MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext; intro u; simp [Equiv.permCongr_apply])
  have hΦ_apply : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g), Φ P (φ u) = φ (P u) := fun P u => by
    simp [Φ, Equiv.permCongr_apply]
  let X := Φ Xp
  let Y := Φ Yp
  let Z := Φ Zp
  have hXYZ' : X * Y * Z = 1 := by
    change Φ Xp * Φ Yp * Φ Zp = 1
    rw [← map_mul, ← map_mul, hXYZ, map_one]
  have htr' : Transitive X Y Z := by
    rw [transitive_iff_yz hXYZ']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({Y, Z} : Set (Perm (Fin (d * g))))
    have hY_mem : Y ∈ G := Subgroup.subset_closure (by simp)
    have hZ_mem : Z ∈ G := Subgroup.subset_closure (by simp)
    have hlift_k : ∀ (e : Fin d) (k : Fin g), ∃ p ∈ G, p (φ (e, z0)) = φ (e, k) := fun e k =>
      ⟨Y ^ k.val, G.pow_mem hY_mem _, by
        change (Φ Yp ^ k.val) (φ (e, z0)) = φ (e, k)
        rw [← map_pow, hΦ_apply, hYp_pow e k.val k.isLt]⟩
    have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ e : Fin d, ∃ p ∈ G, p (φ (e, z0)) = φ (p0 e, z0) := by
      intro p0 hp0
      induction hp0 using Subgroup.closure_induction with
      | mem s hs =>
        intro e; rcases hs with rfl | rfl
        · exact ⟨Y ^ g, G.pow_mem hY_mem _, by
            change (Φ Yp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hYp_g]⟩
        · exact ⟨Z ^ g, G.pow_mem hZ_mem _, by
            change (Φ Zp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hZp_g]⟩
      | one => intro e; exact ⟨1, G.one_mem, rfl⟩
      | mul a b _ _ iha ihb =>
        intro e; rcases ihb e with ⟨pb, hpb, hb⟩; rcases iha (b e) with ⟨pa, hpa, ha⟩
        exact ⟨pa * pb, G.mul_mem hpa hpb, by rw [Perm.mul_apply, hb, ha]; rfl⟩
      | inv a _ iha =>
        intro e; rcases iha (a⁻¹ e) with ⟨pa, hpa, ha⟩
        refine ⟨pa⁻¹, G.inv_mem hpa, ?_⟩
        rw [Perm.inv_eq_iff_eq]; simpa using ha.symm
    intro i j
    rcases φ.surjective i with ⟨⟨ei, ki⟩, rfl⟩
    rcases φ.surjective j with ⟨⟨ej, kj⟩, rfl⟩
    rcases hlift_k ei ki with ⟨p1, hp1, h1⟩
    rcases htr_yz ei ej with ⟨p0, hp0, h0⟩
    rcases hlift_yz p0 hp0 ei with ⟨p2, hp2, h2⟩
    rcases hlift_k ej kj with ⟨p3, hp3, h3⟩
    refine ⟨p3 * p2 * p1⁻¹, G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1), ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq.mpr h1.symm, h2, h0, h3]
  have hsc_congr : ∀ (P : Perm (Fin d × Fin g)) (u v : Fin d × Fin g),
      (Φ P).SameCycle (φ u) (φ v) ↔ P.SameCycle u v := by
    intro P u v
    constructor
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply] at hn; exact φ.injective hn
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply, hn]
  have hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),
      oL (Φ P) (φ u) = oL P u := by
    intro P u
    simp only [oL]
    refine Finset.card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
    · intro a ha; rw [mem_orbSet] at ha ⊢
      have := (hsc_congr P u (φ.symm a)).mp (by simpa using ha); exact this
    · intro a1 _ a2 _ h; exact φ.symm.injective h
    · intro v hv; refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
      rw [mem_orbSet, hsc_congr]; exact mem_orbSet.mp hv
  have hoL_Y : ∀ (e : Fin d) (k : Fin g), oL Yp (e, k) = g * oL y e := by
    intro e k
    have horb : orbSet Yp (e, k) = orbSet y e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hYp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_Z : ∀ (e : Fin d) (k : Fin g), oL Zp (e, k) = g * oL z e := by
    intro e k
    have horb : orbSet Zp (e, k) = orbSet z e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hZp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_X0 : ∀ e : Fin d, oL Xp (e, z0) = oL x e := by
    intro e
    simp only [oL]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨e', k'⟩ h; rw [mem_orbSet, hXp_sc0] at h; exact mem_orbSet.mpr h.2
    · intro ⟨e1, k1⟩ h1 ⟨e2, k2⟩ h2 heq
      rw [mem_orbSet, hXp_sc0] at h1 h2
      exact Prod.ext heq (h1.1.trans h2.1.symm)
    · intro e' he'; exact ⟨(e', z0), mem_orbSet.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl, mem_orbSet.mp he'⟩), rfl⟩
  have hoL_Xk : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → oL Xp (e, k) = 1 := fun e k hk =>
    (oL_eq_one_iff Xp (e, k)).mpr (hXp_fix e k hk)
  have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
      (∀ e k, oL P (e, k) = g * oL p e) →
      fullCycleType (Φ P) = (fullCycleType p).map (g * ·) := by
    intro P p hoL_P
    classical
    ext m
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : (fullCycleType (Φ P)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
      have h2 : ((fullCycleType p).map (g * ·)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, hq, h0⟩
        rcases exists_mem_oL_of_mem_fullCycleType hq with ⟨u, hu⟩
        have hq_pos : 0 < q := hu ▸ oL_pos p u
        exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
      rw [h1, h2]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [mul_count_fullCycleType]
    have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL (Φ P) u = m)).card =
        (Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m)).card := by
      refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := hoL_P (φ.symm u).1 (φ.symm u).2
        rw [Prod.mk.eta] at h1
        rw [← h1, ← hoL_congr, Equiv.apply_symm_apply]
        exact hu.2
      · intro u1 _ u2 _ h; exact φ.symm.injective h
      · intro v hv; rw [Finset.mem_filter] at hv
        refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [hoL_congr, hoL_P]; exact hv.2
    rw [hcard_eq]
    by_cases hdvd : g ∣ m
    · rcases hdvd with ⟨q, rfl⟩
      have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = g * q) =
          (Finset.univ.filter (fun e : Fin d => oL p e = q)) ×ˢ Finset.univ := by
        ext ⟨e, k⟩; simp [Nat.mul_right_inj (by omega : g ≠ 0)]
      rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin, ← mul_count_fullCycleType]
      have hcnt : ((fullCycleType p).map (g * ·)).count (g * q) = (fullCycleType p).count q := by
        rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
          (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
      rw [hcnt]; ring
    · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro ⟨e, k⟩ _ h; exact hdvd ⟨oL p e, h.symm⟩
      have hcnt0 : ((fullCycleType p).map (g * ·)).count m = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, _, hq⟩; exact hdvd ⟨q, hq.symm⟩)
      rw [hemp, Finset.card_empty, hcnt0, mul_zero]
  have hfx' : fullCycleType X = (b.card + c.card - 1) ::ₘ Multiset.replicate (d * g - (b.card + c.card - 1)) 1 := by
    classical
    have hX_add : fullCycleType X = fullCycleType x + Multiset.replicate (d * (g - 1)) 1 := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0
        have h1 : (fullCycleType X).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
          rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        have h2 : (fullCycleType x + Multiset.replicate (d * (g - 1)) 1).count 0 = 0 := by
          simp only [Multiset.count_add, Multiset.count_replicate, one_ne_zero, ↓reduceIte, add_zero]
          exact Multiset.count_eq_zero.mpr (fun h => by
            rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        rw [h1, h2]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      apply Nat.eq_of_mul_eq_mul_left hm_pos
      rw [mul_count_fullCycleType, Multiset.count_add, mul_add, mul_count_fullCycleType]
      have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL X u = m)).card =
          (Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m)).card := by
        refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ _, by rw [← hoL_congr]; simpa using hu.2⟩
        · intro u1 _ u2 _ h; exact φ.symm.injective h
        · intro v hv; rw [Finset.mem_filter] at hv
          exact ⟨φ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hoL_congr]; exact hv.2⟩, φ.symm_apply_apply v⟩
      rw [hcard_eq]
      by_cases hm1 : m = 1
      · subst hm1
        have hpart : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = 1) =
            ((Finset.univ.filter (fun e : Fin d => oL x e = 1)) ×ˢ ({z0} : Finset (Fin g))) ∪
            (Finset.univ ×ˢ (Finset.univ.erase z0)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product,
            Finset.mem_singleton, Finset.mem_erase]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk]
        rw [hpart, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
          Finset.card_singleton, mul_one, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Multiset.count_replicate_self, one_mul]
        rw [Finset.disjoint_left]; intro ⟨e, k⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h1 h2
        exact h2.2.1 h1.2
      · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m) =
            (Finset.univ.filter (fun e : Fin d => oL x e = m)) ×ˢ ({z0} : Finset (Fin g)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk, Ne.symm hm1]
        rw [hfilt, Finset.card_product, Finset.card_singleton, mul_one, Multiset.count_replicate,
          if_neg (Ne.symm hm1), mul_zero, add_zero]
    rw [hX_add, hfx, Multiset.cons_add, ← Multiset.replicate_add]
    congr 1
    have hkd : b.card + c.card - 1 ≤ d := by
      have h1 := congrArg Multiset.sum hfx
      have hsumx : (fullCycleType x).sum = d := by
        simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        have := cycleType_sum_le x; omega
      rw [hsumx] at h1; simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at h1; omega
    have : d - (b.card + c.card - 1) + d * (g - 1) = d * g - (b.card + c.card - 1) := by
      have hdg : d + d * (g - 1) = d * g := by
        calc d + d * (g - 1) = d * 1 + d * (g - 1) := by ring
          _ = d * (1 + (g - 1)) := by rw [← Nat.mul_add]
          _ = d * g := by congr 1; omega
      omega
    rw [this]
  have hcard_map : (b.map (g * ·)).card + (c.map (g * ·)).card - 1 = b.card + c.card - 1 := by simp
  refine ⟨X, Y, Z, φ (gf, z0), hXYZ', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard_map, hoL_congr, hoL_X0, hgoL]
  · rw [hcard_map]; exact hfx'
  · rw [← hfy]; exact hmap_fct Yp y hoL_Y
  · rw [← hfz]; exact hmap_fct Zp z hoL_Z
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hyf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hzf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩

private lemma universal_multiTree_step_ge3 {d xb yc : ℕ} {b c : Multiset ℕ}
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ x ∈ c, 0 < x)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hg1 : (b + c).gcd = 1) (hle : b.card + c.card - 1 ≤ d)
    (hxb_in : xb ∈ b) (hxb_b : ∀ y ∈ b, xb ≤ y) (hxb_c : ∀ y ∈ c, xb ≤ y)
    (hyc_in : yc ∈ c) (hxb_lt : xb < yc) :
    ∃ y ∈ c, xb < y ∧
      ((b.erase xb) + ((y - xb) ::ₘ (c.erase y))).gcd * (b.card + c.card - 2) ≤ d - xb := by
  set b_rest := b.erase xb
  have hbr_sum : b_rest.sum = d - xb := by
    have := congrArg Multiset.sum (Multiset.cons_erase hxb_in)
    rw [hbsum, Multiset.sum_cons] at this
    dsimp only [b_rest]; omega
  have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
  set c1 := (yc - xb) ::ₘ (c.erase yc)
  set g1 := (b_rest + c1).gcd
  by_cases h1 : g1 * (b.card + c.card - 2) ≤ d - xb
  · exact ⟨yc, hyc_in, hxb_lt, h1⟩
  · have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
      multiset_min_le_gap (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
    have hg1_ge2 : 2 ≤ g1 := by
      have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp [c1]) (fun z hz => by
        rcases Multiset.mem_add.mp hz with h | h
        · exact hbpos z (Multiset.mem_of_mem_erase h)
        · rcases Multiset.mem_cons.mp h with rfl | h'
          · omega
          · exact hcpos z (Multiset.mem_of_mem_erase h'))
      by_contra hlt; have hg1_1 : g1 = 1 := by omega
      rw [hg1_1, one_mul] at h1; omega
    have hce_ne : c.erase yc ≠ 0 := by
      intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hyc_in] at this; simp at this; omega
    rcases Multiset.exists_mem_of_ne_zero hce_ne with ⟨y2, hy2_er⟩
    have hy2_in : y2 ∈ c := Multiset.mem_of_mem_erase hy2_er
    have hg1_dvd_br : ∀ z ∈ b_rest, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
    have hg1_dvd_c1 : ∀ z ∈ c.erase yc, g1 ∣ z := fun z hz =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
    have hg1_dvd_sub1 : g1 ∣ yc - xb := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
    have hg1_ndvd_xb : ¬ g1 ∣ xb := by
      intro hdvd
      have hdvd_yc : g1 ∣ yc := by
        have : yc = (yc - xb) + xb := by omega
        rw [this]; exact Nat.dvd_add hg1_dvd_sub1 hdvd
      have hall : ∀ z ∈ b + c, g1 ∣ z := by
        intro z hz
        rcases Multiset.mem_add.mp hz with h | h
        · by_cases hzx : z = xb; rwa [hzx]; exact hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h)
        · by_cases hzy : z = yc; rwa [hzy]; exact hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h)
      have h1' : g1 ∣ (b + c).gcd := Multiset.dvd_gcd.mpr hall
      rw [hg1] at h1'; have := Nat.le_of_dvd (by decide) h1'; omega
    have hxb_lt2 : xb < y2 := by
      have hle2 : xb ≤ y2 := hxb_c y2 hy2_in
      have hne2 : y2 ≠ xb := fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er)
      omega
    set c2 := (y2 - xb) ::ₘ (c.erase y2)
    set g2 := (b_rest + c2).gcd
    by_cases h2 : g2 * (b.card + c.card - 2) ≤ d - xb
    · exact ⟨y2, hy2_in, hxb_lt2, h2⟩
    · exfalso
      have hg2_ge2 : 2 ≤ g2 := by
        have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp [c2]) (fun z hz => by
          rcases Multiset.mem_add.mp hz with h | h
          · exact hbpos z (Multiset.mem_of_mem_erase h)
          · rcases Multiset.mem_cons.mp h with rfl | h'
            · omega
            · exact hcpos z (Multiset.mem_of_mem_erase h'))
        by_contra hlt; have hg2_1 : g2 = 1 := by omega
        rw [hg2_1, one_mul] at h2; omega
      have hg2_dvd_br : ∀ z ∈ b_rest, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
      have hg2_dvd_c2 : ∀ z ∈ c.erase y2, g2 ∣ z := fun z hz =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
      have hcop : Nat.Coprime g1 g2 := by
        rw [Nat.Coprime]
        apply Nat.eq_one_of_dvd_one
        set p := Nat.gcd g1 g2
        have hp1 : p ∣ g1 := Nat.gcd_dvd_left g1 g2
        have hp2 : p ∣ g2 := Nat.gcd_dvd_right g1 g2
        have hp_yc : p ∣ yc := dvd_trans hp2 (hg2_dvd_c2 yc (erase_mem_swap hyc_in hy2_er))
        have hp_xb : p ∣ xb := by
          have hsub : p ∣ yc - xb := dvd_trans hp1 hg1_dvd_sub1
          have : xb = yc - (yc - xb) := by omega
          rw [this]; exact Nat.dvd_sub hp_yc hsub
        have hall : ∀ z ∈ b + c, p ∣ z := by
          intro z hz
          rcases Multiset.mem_add.mp hz with h | h
          · by_cases hzx : z = xb; rwa [hzx]; exact dvd_trans hp1 (hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h))
          · by_cases hzy : z = yc; rwa [hzy]; exact dvd_trans hp1 (hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h))
        rw [← hg1]; exact Multiset.dvd_gcd.mpr hall
      have hbr_ge : b_rest.card * (g1 * g2) ≤ b_rest.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        exact Nat.le_of_dvd (hbpos z (Multiset.mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
      set c_rem := (c.erase yc).erase y2
      have hcr_card : c_rem.card = c.card - 2 := by
        dsimp only [c_rem]
        rw [Multiset.card_erase_of_mem hy2_er, Multiset.card_erase_of_mem hyc_in]
        simp only [Nat.pred_eq_sub_one]; omega
      have hcr_ge : c_rem.card * (g1 * g2) ≤ c_rem.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        have hz1 : z ∈ c.erase yc := Multiset.mem_of_mem_erase hz
        have hzc : z ∈ c := Multiset.mem_of_mem_erase hz1
        have hz2 : z ∈ c.erase y2 := by
          have h1' := Multiset.cons_erase hy2_er
          have h2' := Multiset.cons_erase hyc_in
          have h3' : c = y2 ::ₘ yc ::ₘ c_rem := by
            rw [← h2', ← h1', Multiset.cons_swap]
          have h4' : c.erase y2 = yc ::ₘ c_rem := by rw [h3', Multiset.erase_cons_head]
          rw [h4']; exact Multiset.mem_cons_of_mem hz
        exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
      have hcr_sum_le : c_rem.sum + 2 ≤ d - xb := by
        have h1' := congrArg Multiset.sum (Multiset.cons_erase hy2_er)
        have h2' := congrArg Multiset.sum (Multiset.cons_erase hyc_in)
        rw [hcsum, Multiset.sum_cons] at h2'
        rw [Multiset.sum_cons] at h1'
        have hyc_pos := hcpos yc hyc_in
        dsimp only [c_rem]; omega
      have hsum_ineq : (b.card + c.card - 3) * (g1 * g2) + 2 ≤ 2 * (d - xb) := by
        have hA : (b.card - 1) * (g1 * g2) ≤ d - xb := by rwa [hbr_card, hbr_sum] at hbr_ge
        have hB : (c.card - 2) * (g1 * g2) + 2 ≤ d - xb := by
          rw [hcr_card] at hcr_ge; omega
        have hC : (b.card + c.card - 3) * (g1 * g2) = (b.card - 1) * (g1 * g2) + (c.card - 2) * (g1 * g2) := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      have hne_g : g1 ≠ g2 := by
        intro heq
        have : g1 ∣ Nat.gcd g1 g1 := by rw [Nat.gcd_self]
        rw [Nat.Coprime, ← heq] at hcop
        rw [hcop] at this
        have := Nat.le_of_dvd (by decide) this; omega
      set mn := min g1 g2
      have hmn_pos : 0 < mn := by omega
      have h3mn : 3 * mn ≤ g1 * g2 := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          have hg2_3 : 3 ≤ g2 := by omega
          rw [hmn_eq, mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          have hg1_3 : 3 ≤ g1 := by omega
          rw [hmn_eq]; exact Nat.mul_le_mul_right g2 hg1_3
      have hmn_lt : d - xb < mn * (b.card + c.card - 2) := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          rw [hmn_eq]; omega
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          rw [hmn_eq]; omega
      have hcontra : 3 * mn * (b.card + c.card - 3) < 2 * mn * (b.card + c.card - 2) := by
        have hL : (b.card + c.card - 3) * (3 * mn) ≤ (b.card + c.card - 3) * (g1 * g2) :=
          Nat.mul_le_mul_left _ h3mn
        have hL' : 3 * mn * (b.card + c.card - 3) = (b.card + c.card - 3) * (3 * mn) := by ring
        have hR' : 2 * mn * (b.card + c.card - 2) = 2 * (mn * (b.card + c.card - 2)) := by ring
        omega
      have hcontra2 : mn * (3 * (b.card + c.card - 3)) < mn * (2 * (b.card + c.card - 2)) := by
        calc mn * (3 * (b.card + c.card - 3)) = 3 * mn * (b.card + c.card - 3) := by ring
          _ < 2 * mn * (b.card + c.card - 2) := hcontra
          _ = mn * (2 * (b.card + c.card - 2)) := by ring
      have hcontra3 : 3 * (b.card + c.card - 3) < 2 * (b.card + c.card - 2) :=
        Nat.lt_of_mul_lt_mul_left hcontra2
      omega

private lemma universal_multiTree (n : ℕ) :
    ∀ {d : ℕ} {b c : Multiset ℕ},
    b.card + c.card = n →
    b ≠ 0 → c ≠ 0 →
    (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
    b.sum = d → c.sum = d →
    (b + c).gcd * (b.card + c.card - 1) ≤ d →
    HasMultiTree d b c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h_gcd1 : ∀ {d : ℕ} {b c : Multiset ℕ},
        b.card + c.card = n →
        b ≠ 0 → c ≠ 0 →
        (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
        b.sum = d → c.sum = d →
        (b + c).gcd = 1 → b.card + c.card - 1 ≤ d →
        HasMultiTree d b c := by
      intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle
      have hb_pos_c : 1 ≤ b.card := Multiset.card_pos.mpr hb0
      have hc_pos_c : 1 ≤ c.card := Multiset.card_pos.mpr hc0
      by_cases hb1 : b.card = 1
      · rcases Multiset.card_eq_one.mp hb1 with ⟨bv, rfl⟩
        have hbv : bv = d := by simpa using hbsum
        subst bv
        have hn1 : 1 + c.card = n := by simpa using hn
        by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hd1 : d = 1 := by
            have hdvd : d ∣ ({d} + {d} : Multiset ℕ).gcd := Multiset.dvd_gcd.mpr (fun x hx => by
              simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact dvd_refl _)
            rw [hgcd] at hdvd
            have hd_pos : 0 < d := hbpos d (by simp)
            have := Nat.le_of_dvd (by decide) hdvd
            omega
          subst hd1; exact multiTree_base_one
        · rcases Multiset.exists_mem_of_ne_zero hc0 with ⟨c0, hc0_in⟩
          set c_rest := c.erase c0
          have hcr_ne : c_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hc0_in] at this; simp at this; omega
          have hcr_pos : ∀ x ∈ c_rest, 0 < x := fun x hx => hcpos x (Multiset.mem_of_mem_erase hx)
          have hcr_sum : c_rest.sum = d - c0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hc0_in)
            rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_rest]; omega
          have hc0_lt : c0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hcr_pos z hz; omega
          have hcr_card : c_rest.card = c.card - 1 := Multiset.card_erase_of_mem hc0_in
          have hgd' : ({d - c0} + c_rest).gcd * (({d - c0} : Multiset ℕ).card + c_rest.card - 1) ≤ d - c0 := by
            have h1 : c_rest.card * ({d - c0} + c_rest).gcd ≤ c_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
            simp only [Multiset.card_singleton]; rw [hcr_sum] at h1
            have : 1 + c_rest.card - 1 = c_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - c0) (b := {d - c0}) (c := c_rest)
            (by simp [hcr_card]; omega) (by simp) hcr_ne (by intro x hx; simp at hx; omega) hcr_pos
            (by simp) hcr_sum hgd'
          have hsub_s := multiTree_symm hsub
          have hcr_le : c_rest.card + (0 : Multiset ℕ).card ≤ d - c0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := c_rest) (fun z hz => hcr_pos z hz)
            simp [hcr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - c0) (m := c0) (y0 := d) (b := c_rest) (c := 0)
            (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
          have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
          rwa [Multiset.cons_erase hc0_in] at hres
      · by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hn1 : b.card + 1 = n := by simpa using hn
          rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨b0, hb0_in⟩
          set b_rest := b.erase b0
          have hbr_ne : b_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hb0_in] at this; simp at this; omega
          have hbr_pos : ∀ x ∈ b_rest, 0 < x := fun x hx => hbpos x (Multiset.mem_of_mem_erase hx)
          have hbr_sum : b_rest.sum = d - b0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hb0_in)
            rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_rest]; omega
          have hb0_lt : b0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hbr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hbr_pos z hz; omega
          have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hb0_in
          have hgd' : (b_rest + {d - b0}).gcd * (b_rest.card + ({d - b0} : Multiset ℕ).card - 1) ≤ d - b0 := by
            have h1 : b_rest.card * (b_rest + {d - b0}).gcd ≤ b_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))))
            simp only [Multiset.card_singleton]; rw [hbr_sum] at h1
            have : b_rest.card + 1 - 1 = b_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - b0) (b := b_rest) (c := {d - b0})
            (by simp [hbr_card]; omega) hbr_ne (by simp) hbr_pos (by intro x hx; simp at hx; omega)
            hbr_sum (by simp) hgd'
          have hbr_le : b_rest.card + (0 : Multiset ℕ).card ≤ d - b0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := b_rest) (fun z hz => hbr_pos z hz)
            simp [hbr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - b0) (m := b0) (y0 := d) (b := b_rest) (c := 0)
            (hbpos b0 hb0_in) hb0_lt hbr_le hsub
          have hres := multiTree_cast (d' := d) (by omega) hatt
          rwa [Multiset.cons_erase hb0_in] at hres
        · -- Both b.card >= 2 and c.card >= 2!
          have hb2 : 2 ≤ b.card := by omega
          have hc2 : 2 ≤ c.card := by omega
          have hcase_card2 : ∀ {b' c' : Multiset ℕ},
              b'.card = 2 → 2 ≤ c'.card → b'.card + c'.card = n →
              (∀ x ∈ b', 0 < x) → (∀ x ∈ c', 0 < x) →
              b'.sum = d → c'.sum = d → (b' + c').gcd = 1 → b'.card + c'.card - 1 ≤ d →
              HasMultiTree d b' c' := by
            intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle'
            rcases Multiset.card_eq_two.mp hb'2 with ⟨u1, u2, rfl⟩
            have hord : ∃ b1 b2 : ℕ, ({u1, u2} : Multiset ℕ) = {b1, b2} ∧ b1 ≤ b2 := by
              by_cases h12 : u1 ≤ u2
              · exact ⟨u1, u2, rfl, h12⟩
              · exact ⟨u2, u1, Multiset.pair_comm u1 u2, by omega⟩
            rcases hord with ⟨b1, b2, hpair, hb12⟩
            rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
            have hn'' : 2 + c'.card = n := by simpa using hn'
            have hle'' : 2 + c'.card - 1 ≤ d := by simpa using hle'
            have hc'_ne : c' ≠ 0 := Multiset.card_pos.mp (by omega)
            rcases multiset_max_exists hc'_ne with ⟨cmax, hcmax_in, hcmax_ge⟩
            have hb1_pos : 0 < b1 := hb'pos b1 (by simp)
            have hb2_pos : 0 < b2 := hb'pos b2 (by simp)
            have hb12_sum : b1 + b2 = d := by simpa using hb'sum
            by_cases hlt_max : b1 < cmax
            · set c_er := c'.erase cmax
              set c2 := (cmax - b1) ::ₘ c_er
              have hc2_sum : c2.sum = d - b1 := by
                have := congrArg Multiset.sum (Multiset.cons_erase hcmax_in)
                rw [hc'sum, Multiset.sum_cons] at this; simp only [c2, c_er, Multiset.sum_cons]; omega
              have hc2_pos : ∀ z ∈ c2, 0 < z := fun z hz => by
                rcases Multiset.mem_cons.mp hz with rfl | h'
                · omega
                · exact hc'pos z (Multiset.mem_of_mem_erase h')
              have hc2_card : c2.card = c'.card := by
                simp only [c2, Multiset.card_cons, c_er, Multiset.card_erase_of_mem hcmax_in, Nat.pred_eq_sub_one]; omega
              have hgd2 : ({b2} + c2).gcd * (({b2} : Multiset ℕ).card + c2.card - 1) ≤ d - b1 := by
                have h1 : c2.card * ({b2} + c2).gcd ≤ c2.sum :=
                  multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                    (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
                simp only [Multiset.card_singleton]; rw [hc2_sum] at h1
                have : 1 + c2.card - 1 = c2.card := by omega
                rw [this, mul_comm]; exact h1
              have hsub := ih (n - 1) (by omega) (d := d - b1) (b := {b2}) (c := c2)
                (by simp [hc2_card]; omega) (by simp) (by simp [c2])
                (fun z hz => by simp at hz; omega) hc2_pos (by simp; omega) hc2_sum hgd2
              have hle_att : ({b2} : Multiset ℕ).card + c_er.card ≤ d - b1 := by
                have h1 := multiset_sum_ge_mul_card (m := 1) (s := c2) (fun z hz => hc2_pos z hz)
                simp only [mul_one, hc2_sum, c2, Multiset.card_cons] at h1
                simp only [Multiset.card_singleton]; omega
              have hatt := multiTree_attach_white (d := d - b1) (m := b1) (y0 := cmax) (b := {b2}) (c := c_er)
                hb1_pos hlt_max hle_att hsub
              have hres := multiTree_cast (d' := d) (by omega) hatt
              have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
              rw [hbe, Multiset.cons_erase hcmax_in] at hres; exact hres
            · -- cmax <= b1 <= b2!
              rcases multiset_min_exists hc'_ne with ⟨x, hx_in, hx_le⟩
              set c_er := c'.erase x
              have hcer_ne : c_er ≠ 0 := by
                intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hx_in] at this; simp at this; omega
              have hcer_pos : ∀ z ∈ c_er, 0 < z := fun z hz => hc'pos z (Multiset.mem_of_mem_erase hz)
              have hcer_sum : c_er.sum = d - x := by
                have := congrArg Multiset.sum (Multiset.cons_erase hx_in)
                rw [hc'sum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
              have hcer_card : c_er.card = c'.card - 1 := Multiset.card_erase_of_mem hx_in
              have hx_lt_b2 : x < b2 := by
                by_contra hge
                have hxe : x = b2 := by have := hx_le cmax hcmax_in; omega
                have hb1e : b1 = b2 := by have := hx_le cmax hcmax_in; omega
                have hcall : ∀ z ∈ c', z = b2 := fun z hz => by
                  have := hx_le z hz; have := hcmax_ge z hz; omega
                have hcs : c'.sum = c'.card * b2 := by
                  have h1 : c' = Multiset.replicate c'.card b2 := Multiset.eq_replicate.mpr ⟨rfl, hcall⟩
                  conv_lhs => rw [h1]; simp [smul_eq_mul]
                have hgcd_all : b2 ∣ ({b1, b2} + c').gcd := Multiset.dvd_gcd.mpr (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl
                    · rw [hb1e]
                    · exact dvd_refl _
                  · rw [hcall z h])
                rw [hgcd'] at hgcd_all
                have hb2_1 : b2 = 1 := by have := Nat.le_of_dvd (by decide) hgcd_all; omega
                rw [hb2_1] at hb1e hcs hb12_sum hle'; simp at hle' hcs hb12_sum; omega
              have hx_le_gap : x ≤ d + 2 - (2 + c'.card) :=
                multiset_min_le_gap (b := {b1, b2}) (c := c') (by simp) hc'2 (by simp; omega) hc'sum
                  (by simp at hle' ⊢; omega) (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> have := hx_le cmax hcmax_in <;> omega) hx_le
              have htry_b2 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x → HasMultiTree d {b1, b2} c' := by
                intro hgd1
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b1, b2 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum (by simpa using hgd1)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b1, b2 - x} : Multiset ℕ) = (b2 - x) ::ₘ {b1} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b2) (b := c_er) (c := {b1})
                  (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b2 ::ₘ ({b1} : Multiset ℕ)) = {b1, b2} := Multiset.pair_comm _ _
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
              by_cases hgd1 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x
              · exact htry_b2 hgd1
              · -- Must have 3 <= c'.card and every z in c_er equals g1, hence x < g1 <= b1 and peeling from b1 works!
                set g1 := (({b1, b2 - x} : Multiset ℕ) + c_er).gcd
                have hgd1_gt : d - x < g1 * (2 + c_er.card - 1) := Nat.lt_of_not_le hgd1
                have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp) (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl <;> omega
                  · exact hcer_pos z h)
                have hg1_dvd_cer : ∀ z ∈ c_er, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                have hg1_ge : c_er.card * g1 ≤ d - x := by
                  rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
                have hg1_dvd_sum : g1 ∣ d - x := by
                  have h1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have h2 : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : d - x = b1 + (b2 - x) := by omega
                  rw [this]; exact Nat.dvd_add h1 h2
                have hcer_eq_g1 : d - x = c_er.card * g1 := by
                  rcases hg1_dvd_sum with ⟨q, hq⟩
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg1_ge) hg1_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g1 * q < g1 * (2 + c_er.card - 1) := by rw [← hq]; exact hgd1_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hqe : q = c_er.card := by omega
                  rw [hq, hqe, mul_comm]
                have hall_g1 : ∀ z ∈ c_er, z = g1 := by
                  intro z hz
                  have hz_ge : g1 ≤ z := Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
                  by_contra hne
                  have hz_gt : g1 + 1 ≤ z := by omega
                  have hrest := multiset_sum_ge_mul_card (s := c_er.erase z) (m := g1)
                    (fun w hw => Nat.le_of_dvd (hcer_pos w (Multiset.mem_of_mem_erase hw))
                      (hg1_dvd_cer w (Multiset.mem_of_mem_erase hw)))
                  have hs := congrArg Multiset.sum (Multiset.cons_erase hz)
                  have hc' := Multiset.card_erase_of_mem hz
                  rw [hc', Nat.pred_eq_sub_one] at hrest
                  rw [hcer_sum, hcer_eq_g1, Multiset.sum_cons] at hs
                  have : c_er.card * g1 = (c_er.card - 1) * g1 + g1 := by
                    have h1 : 1 ≤ c_er.card := Multiset.card_pos.mpr hcer_ne
                    conv_lhs => rw [(by omega : c_er.card = (c_er.card - 1) + 1)]
                    rw [Nat.add_mul, one_mul]
                  omega
                have hg1_ndvd_x : ¬ g1 ∣ x := by
                  intro hdx
                  have hdb1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2 : g1 ∣ b2 := by
                    have : b2 = (b2 - x) + x := by omega
                    rw [this]; exact Nat.dvd_add hdb2x hdx
                  have hall : ∀ z ∈ ({b1, b2} : Multiset ℕ) + c', g1 ∣ z := by
                    intro z hz
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl
                      · exact hdb1
                      · exact hdb2
                    · by_cases hzx : z = x
                      · rwa [hzx]
                      · exact hg1_dvd_cer z ((Multiset.mem_erase_of_ne hzx).mpr h)
                  have h1 := Multiset.dvd_gcd.mpr hall; rw [hgcd'] at h1
                  have hg1_1 : g1 = 1 := by have := Nat.le_of_dvd (by decide) h1; omega
                  rw [hg1_1, one_mul] at hgd1_gt; omega
                have hx_lt_b1 : x < b1 := by
                  rcases Multiset.exists_mem_of_ne_zero hcer_ne with ⟨z0, hz0⟩
                  have hz0_eq : z0 = g1 := hall_g1 z0 hz0
                  have hz0_in : z0 ∈ c' := Multiset.mem_of_mem_erase hz0
                  have hle1 : x ≤ g1 := hz0_eq ▸ hx_le z0 hz0_in
                  have hne1 : x ≠ g1 := fun h => hg1_ndvd_x (h ▸ dvd_refl g1)
                  have hle2 : g1 ≤ b1 := le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max)
                  omega
                set g2 := (({b2, b1 - x} : Multiset ℕ) + c_er).gcd
                have hgd2 : g2 * (2 + c_er.card - 1) ≤ d - x := by
                  by_contra h2
                  have h2_gt : d - x < g2 * (2 + c_er.card - 1) := Nat.lt_of_not_le h2
                  have hg2_dvd_cer : ∀ z ∈ c_er, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                  have hg2_ge : c_er.card * g2 ≤ d - x := by
                    rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                  have hg2_dvd_sum : g2 ∣ d - x := by
                    have h1 : g2 ∣ b2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have h2' : g2 ∣ b1 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have : d - x = b2 + (b1 - x) := by omega
                    rw [this]; exact Nat.dvd_add h1 h2'
                  rcases hg2_dvd_sum with ⟨q, hq⟩
                  have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp) (fun z hz => by
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl <;> omega
                    · exact hcer_pos z h)
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg2_ge) hg2_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g2 * q < g2 * (2 + c_er.card - 1) := by rw [← hq]; exact h2_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hcer_eq_g2 : d - x = c_er.card * g2 := by rw [hq, (by omega : q = c_er.card), mul_comm]
                  have hg12 : g1 = g2 := Nat.eq_of_mul_eq_mul_left (Multiset.card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
                  have hdb2 : g1 ∣ b2 := hg12 ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : x = b2 - (b2 - x) := by omega
                  exact hg1_ndvd_x (this ▸ Nat.dvd_sub hdb2 hdb2x)
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b2, b1 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum
                  (by change g2 * (({b2, b1 - x} : Multiset ℕ).card + c_er.card - 1) ≤ d - x; simpa using hgd2)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b2, b1 - x} : Multiset ℕ) = (b1 - x) ::ₘ {b2} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b1) (b := c_er) (c := {b2})
                  (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
          by_cases hb2' : b.card = 2
          · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
          · by_cases hc2' : c.card = 2
            · exact multiTree_symm (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
                (by rwa [add_comm]) (by omega))
            · have hb3 : 3 ≤ b.card := by omega
              have hc3 : 3 ≤ c.card := by omega
              rcases multiset_min_exists hb0 with ⟨xb, hxb_in, hxb_le⟩
              rcases multiset_min_exists hc0 with ⟨xc, hxc_in, hxc_le⟩
              rcases multiset_max_exists hc0 with ⟨yc, hyc_in, hyc_ge⟩
              rcases multiset_max_exists hb0 with ⟨yb, hyb_in, hyb_ge⟩
              have hnot_all_eq : ¬ (yc ≤ xb ∧ yb ≤ xc) := by
                rintro ⟨h1, h2⟩
                have hall : ∀ z ∈ b + c, z = xb := by
                  intro z hz
                  rcases Multiset.mem_add.mp hz with h | h
                  · have := hxb_le z h; have := hyb_ge z h; have := hxc_le yc hyc_in; omega
                  · have := hxc_le z h; have := hyc_ge z h; have := hxb_le yb hyb_in; omega
                have hgd_xb : xb ∣ (b + c).gcd := Multiset.dvd_gcd.mpr (fun z hz => by rw [hall z hz])
                rw [hgcd] at hgd_xb
                have hxb1 : xb = 1 := by
                  have := hbpos xb hxb_in; have := Nat.le_of_dvd (by decide) hgd_xb; omega
                have hbs : b.sum = b.card := by
                  have h1' : b = Multiset.replicate b.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inl hz))⟩
                  conv_lhs => rw [h1']; simp
                have hcs : c.sum = c.card := by
                  have h1' : c = Multiset.replicate c.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inr hz))⟩
                  conv_lhs => rw [h1']; simp
                omega
              by_cases hside : xb ≤ xc ∧ xb < yc
              · rcases universal_multiTree_step_ge3 hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                    hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                  ⟨y, hy_in, hxb_lty, hgd_next⟩
                set b_er := b.erase xb
                set c_er := c.erase y
                have hber_sum : b_er.sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxb_in); rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_er]; omega
                have hcer_sum : ((y - xb) ::ₘ c_er).sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hcsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, c_er]; omega
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
                  multiset_min_le_gap hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xb) (b := b_er) (c := (y - xb) ::ₘ c_er)
                  (by simp [hber_card, hcer_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hbpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hcpos z (Multiset.mem_of_mem_erase h'))
                  hber_sum hcer_sum (by simpa [hber_card, hcer_card, (by omega : b.card - 1 + (c.card - 1 + 1) - 1 = b.card + c.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xb) (m := xb) (y0 := y) (b := b_er) (c := c_er)
                  (hbpos xb hxb_in) hxb_lty (by omega) hsub
                have hxb_le_d : xb ≤ d := hbsum ▸ Multiset.le_sum_of_mem hxb_in
                have hres := multiTree_cast (d' := d) (by omega) hatt
                rw [Multiset.cons_erase hxb_in, Multiset.cons_erase hy_in] at hres; exact hres
              · have hside2 : xc ≤ xb ∧ xc < yb := by
                  have h1 : xb ≤ yb := hxb_le yb hyb_in
                  have h2 : xc ≤ yc := hxc_le yc hyc_in
                  by_cases hle' : xb ≤ xc
                  · have : yc ≤ xb := by omega
                    omega
                  · omega
                rcases universal_multiTree_step_ge3 hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                    hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                  ⟨y, hy_in, hxc_lty, hgd_next⟩
                set c_er := c.erase xc
                set b_er := b.erase y
                have hcer_sum : c_er.sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxc_in); rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
                have hber_sum : ((y - xc) ::ₘ b_er).sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hbsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, b_er]; omega
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hxc_in
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxc_gap : xc ≤ d + 2 - (c.card + b.card) :=
                  multiset_min_le_gap hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xc) (b := c_er) (c := (y - xc) ::ₘ b_er)
                  (by simp [hcer_card, hber_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hcpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hbpos z (Multiset.mem_of_mem_erase h'))
                  hcer_sum hber_sum (by simpa [hcer_card, hber_card, (by omega : c.card - 1 + (b.card - 1 + 1) - 1 = c.card + b.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xc) (m := xc) (y0 := y) (b := c_er) (c := b_er)
                  (hcpos xc hxc_in) hxc_lty (by omega) hsub
                have hxc_le_d : xc ≤ d := hcsum ▸ Multiset.le_sum_of_mem hxc_in
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                rw [Multiset.cons_erase hxc_in, Multiset.cons_erase hy_in] at hres; exact hres
    intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
    have hbc_ne : b + c ≠ 0 := by
      intro h; have := congrArg Multiset.card h; simp at this
      exact hb0 this.1
    have hbc_pos : ∀ x ∈ b + c, 0 < x := fun x hx => by
      rcases Multiset.mem_add.mp hx with h | h; exact hbpos x h; exact hcpos x h
    have hg_pos : 0 < (b + c).gcd := multiset_gcd_pos hbc_ne hbc_pos
    have hd_pos : 1 ≤ d := by
      rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨x, hx⟩
      have h1 : x ≤ b.sum := Multiset.le_sum_of_mem hx; have := hbpos x hx; omega
    set g := (b + c).gcd
    have hgb : ∀ x ∈ b, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx))
    have hgc : ∀ x ∈ c, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx))
    have hdb := multiset_div_gcd hg_pos hgb
    have hdc := multiset_div_gcd hg_pos hgc
    have hdg : g ∣ d := by rw [← hbsum]; exact ⟨(b.map (· / g)).sum, by rw [← hdb.2, mul_comm]⟩
    set b' := b.map (· / g)
    set c' := c.map (· / g)
    set d' := d / g
    have hb'sum : b'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdb.2, hbsum, Nat.div_mul_cancel hdg]
    have hc'sum : c'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdc.2, hcsum, Nat.div_mul_cancel hdg]
    have hb'pos : ∀ y ∈ b', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
    have hc'pos : ∀ y ∈ c', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
    have hg'_eq1 : (b' + c').gcd = 1 := by
      apply Nat.eq_one_of_dvd_one
      have hdvd_all : ∀ x ∈ b + c, g * (b' + c').gcd ∣ x := by
        intro x hx
        have hgx : g ∣ x := Multiset.gcd_dvd hx
        have hx_in : x / g ∈ b' + c' := by
          rcases Multiset.mem_add.mp hx with h | h
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
        have h3 := Nat.mul_dvd_mul_left g (Multiset.gcd_dvd hx_in)
        rwa [Nat.mul_div_cancel' hgx] at h3
      have h5 : g * (b' + c').gcd ≤ g := Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hdvd_all)
      have hpos' : 0 < (b' + c').gcd := multiset_gcd_pos (by simp [b', c', hb0]) (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h; exact hb'pos y h; exact hc'pos y h)
      have hle1 : (b' + c').gcd ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b' + c').gcd ≤ g * 1) hg_pos
      have heq1 : (b' + c').gcd = 1 := by omega
      rw [heq1]
    have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
    have hle' : b'.card + c'.card - 1 ≤ d' := by
      rw [Multiset.card_map, Multiset.card_map]
      have : g * (b.card + c.card - 1) ≤ g * d' := by rwa [Nat.mul_div_cancel' hdg]
      exact Nat.le_of_mul_le_mul_left this hg_pos
    have ht' := h_gcd1 (d := d') (b := b') (c := c') (by simp [b', c', hn]) (by simp [b', hb0]) (by simp [c', hc0])
      hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
    have hinf := multiTree_inflate hd'_pos hg_pos ht'
    rw [hdb.1, hdc.1] at hinf
    exact multiTree_cast (Nat.div_mul_cancel hdg) hinf

/-- A genus-0 multi-tree realization `(x, y, z)` on `Fin d` possessing a dart `u`
    incident to a white cycle of length `w` and a black cycle of length `v`. -/
private def HasMultiTreeEdgeAt (d : ℕ) (b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL z u = v

private lemma edgeAt_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasMultiTreeEdgeAt d' b c w v := by
  subst h; exact ht

private lemma edgeAt_symm {d : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasMultiTreeEdgeAt d c b v w := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : x⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : y⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : z⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    intro i j
    rcases htr i j with ⟨g, hg, hgi⟩
    exact ⟨g, hsub hg, hgi⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, u, hxyz', htr', ?_, ?_, ?_, ?_, ?_⟩
  · rw [fullCycleType_inv, hfx, add_comm c.card b.card]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · rw [oL_inv, hzu]
  · rw [oL_inv, hyu]

/-- Case 1 of `universal_multiTree_edgeAt`: `w = 1` and `2 ≤ v`. -/
private lemma edgeAt_of_w_eq_one {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hf3 : 3 ≤ b_rem.card + c_rem.card + 1)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 1 + b_rem.sum = d) (hcsum : v + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hbr_ne : b_rem ≠ 0 := by
    intro h0; subst h0; simp at hbsum; omega
  have hd_pos : 1 ≤ d := by omega
  have hgcd : (b_rem + ((v - 1) ::ₘ c_rem)).gcd = 1 := by
    apply multiset_gcd_eq_one_of_mem_one
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl h1b)
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_sub : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem) := by
    apply universal_multiTree (b_rem.card + ((v - 1) ::ₘ c_rem).card) rfl hbr_ne
      (by simp) hbr_pos
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
      · exact hcr_pos y hyc
    · omega
    · simp only [Multiset.sum_cons]; omega
    · rw [hgcd, one_mul, hcard_sub]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, _, hzf₀⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀, hu₀⟩
  rcases hzf₀ u₀ with ⟨u₁, hzu₁, hxu₁⟩
  have hoL_z : oL z₀ u₁ = v - 1 := by rw [← oL_of_sameCycle hzu₁, hu₀]
  have hoL_x : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard_sub]
  have hlift := lift_opB hxyz₀ htr₀ u₁
  rcases hlift with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy0, hz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    rw [hoL_x, hfx₀, hcard_sub] at hfx₁
    have hrep : d - 1 - (b_rem.card + c_rem.card) = d - (b_rem.card + c_rem.card + 1) := by omega
    rw [hrep] at hfx₁
    have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₁
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} :=
          multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy_eq : fullCycleType (ext0 y₀) = 1 ::ₘ b_rem := by
    rw [hfy₁, hfy₀, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap u₁.succ 0 * ext0 z₀) = v ::ₘ c_rem := by
    rw [hoL_z, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
    have hcancel : fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
      calc fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1}
          = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
        _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hdim : d - 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨ext0 x₀ * swap (y₀ u₁).succ 0, ext0 y₀, swap u₁.succ 0 * ext0 z₀, 0,
    hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, hy0, by rw [hz0, hoL_z]; omega⟩
  have hcard_eq : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx_eq

/-- Case 3a of `universal_multiTree_edgeAt`: `2 ≤ w`, `2 ≤ v`, and every element of `b_rem` is `1`. -/
private lemma edgeAt_of_all_ones_left {d w v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw2 : 2 ≤ w) (hv2 : 2 ≤ v)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : w + b_rem.sum = d) (hcsum : v + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem)
    (hall1 : ∀ x ∈ b_rem, x = 1) :
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  have hgcd : ((w ::ₘ b_rem) + (v ::ₘ c_rem)).gcd = 1 := by
    apply multiset_gcd_eq_one_of_mem_one
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1b))
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_eq : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree d (w ::ₘ b_rem) (v ::ₘ c_rem) := by
    apply universal_multiTree ((w ::ₘ b_rem).card + (v ::ₘ c_rem).card) rfl
      (by simp) (by simp)
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hxb
      · omega
      · exact hbr_pos x hxb
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
      · exact hcr_pos y hyc
    · simp only [Multiset.sum_cons]; exact hbsum
    · simp only [Multiset.sum_cons]; exact hcsum
    · rw [hgcd, one_mul, hcard_eq]; exact hle
  rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v c_rem) with ⟨u₀, hu₀⟩
  have hex : ∃ u : Fin d, z.SameCycle u₀ u ∧ oL y u = w := by
    by_contra hnone
    push Not at hnone
    have hy_fix : ∀ u : Fin d, z.SameCycle u₀ u → y u = u := by
      intro u hsc
      have hmem : oL y u ∈ w ::ₘ b_rem := hfy ▸ oL_mem_fullCycleType y u
      rcases Multiset.mem_cons.mp hmem with heq | hbr
      · exact absurd heq (hnone u hsc)
      · exact (oL_eq_one_iff y u).mp (hall1 _ hbr)
    -- The z-orbit of u₀ is closed under y and z, hence equals Fin d by transitivity
    let K : Subgroup (Perm (Fin d)) := {
      carrier := { g | ∀ u, z.SameCycle u₀ u ↔ z.SameCycle u₀ (g u) }
      mul_mem' := fun ha hb u => (hb u).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha u => by have := (ha (a⁻¹ u)).symm; simpa using this
    }
    have hleK : Subgroup.closure ({y, z} : Set (Perm (Fin d))) ≤ K := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg
      · rw [hg]; intro u
        constructor
        · intro hsc; rw [hy_fix u hsc]; exact hsc
        · intro hsc
          have hyu_fix := hy_fix (y u) hsc
          have : y u = u := y.injective hyu_fix
          rwa [this] at hsc
      · rw [hg]; intro u
        constructor
        · intro hsc; exact hsc.trans ⟨1, by simp⟩
        · intro hsc; exact hsc.trans ⟨-1, by simp⟩
    rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self w b_rem) with ⟨ew, hew⟩
    rcases ((transitive_iff_yz hxyz).mp htr) u₀ ew with ⟨g, hg, hge⟩
    have hsc_ew : z.SameCycle u₀ ew := hge ▸ (hleK hg u₀).mp (SameCycle.refl z u₀)
    have h1_ew : oL y ew = 1 := (oL_eq_one_iff y ew).mpr (hy_fix ew hsc_ew)
    omega
  rcases hex with ⟨u, hsc, hyu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, by rw [← oL_of_sameCycle hsc, hu₀]⟩

/-- Case 3c of `universal_multiTree_edgeAt`: `w = 2`, `v = 2`, `1 ∈ b_rem`, `c_rem ≠ 0`, `f ≥ 4`. -/
private lemma edgeAt_of_two_two {d : ℕ} {b_rem c_rem : Multiset ℕ}
    (hf4 : 4 ≤ b_rem.card + c_rem.card + 1)
    (hcr_ne : c_rem ≠ 0) (h1b : 1 ∈ b_rem)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 2 + b_rem.sum = d) (hcsum : 2 + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) :
    HasMultiTreeEdgeAt d (2 ::ₘ b_rem) (2 ::ₘ c_rem) 2 2 := by
  let b_sub := b_rem.erase 1
  have hb_eq : 1 ::ₘ b_sub = b_rem := Multiset.cons_erase h1b
  have hb_card : b_sub.card + 1 = b_rem.card := by
    have := congrArg Multiset.card hb_eq; simp only [Multiset.card_cons] at this; omega
  have hb_sum : 1 + b_sub.sum = b_rem.sum := by
    have := congrArg Multiset.sum hb_eq; simp only [Multiset.sum_cons] at this; omega
  have hgcd : ((1 ::ₘ b_sub) + c_rem).gcd = 1 :=
    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 b_sub)))
  have hcard0 : (1 ::ₘ b_sub).card + c_rem.card - 1 = b_rem.card + c_rem.card - 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - 2) (1 ::ₘ b_sub) c_rem := by
    apply universal_multiTree ((1 ::ₘ b_sub).card + c_rem.card) rfl
      (by simp) hcr_ne
    · intro x hx; exact hbr_pos x (hb_eq ▸ hx)
    · exact hcr_pos
    · rw [hb_eq]; omega
    · omega
    · rw [hgcd, one_mul, hcard0]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, hyf₀, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfy₀ ▸ Multiset.mem_cons_self 1 b_sub) with ⟨u₀, hu₀⟩
  rcases hyf₀ u₀ with ⟨u₁, hyu₁, hxu₁⟩
  have hoL_y1 : oL y₀ u₁ = 1 := by rw [← oL_of_sameCycle hyu₁, hu₀]
  have hy1_fix : y₀ u₁ = u₁ := (oL_eq_one_iff y₀ u₁).mp hoL_y1
  have hoL_x1 : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card - 1 := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard0]
  -- Step 1: lift_opW at u₁ increases y-cycle 1 -> 2, adds black leaf 1 at dart 0
  have hW := lift_opW hxyz₀ htr₀ u₁
  rcases hW with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, _, _, _, _⟩
  let x₁ := ext0 x₀ * swap (y₀ u₁).succ 0
  let y₁ := ext0 y₀ * swap u₁.succ 0
  let z₁ := ext0 z₀
  have hfx₁_eq : fullCycleType x₁ =
      (b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₁ + {oL x₀ (y₀ u₁)} = fullCycleType x₀ + {oL x₀ (y₀ u₁) + 1} at hfx₁
    rw [hoL_x1, hfx₀, hcard0] at hfx₁
    have hrep : d - 2 - (b_rem.card + c_rem.card - 1) = d - (b_rem.card + c_rem.card + 1) := by omega
    have hinc : b_rem.card + c_rem.card - 1 + 1 = b_rem.card + c_rem.card := by omega
    rw [hrep, hinc] at hfx₁
    have hcancel : fullCycleType x₁ + {b_rem.card + c_rem.card - 1} =
        ((b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card - 1} := by
      calc fullCycleType x₁ + {b_rem.card + c_rem.card - 1}
          = ((b_rem.card + c_rem.card - 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := hfx₁
        _ = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy₁_eq : fullCycleType y₁ = 2 ::ₘ b_sub := by
    change fullCycleType y₁ + {oL y₀ u₁} = fullCycleType y₀ + {oL y₀ u₁ + 1} at hfy₁
    rw [hoL_y1, hfy₀] at hfy₁
    have hcancel : fullCycleType y₁ + {1} = (2 ::ₘ b_sub) + {1} := by
      calc fullCycleType y₁ + {1} = (1 ::ₘ b_sub) + {2} := hfy₁
        _ = (2 ::ₘ b_sub) + {1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ c_rem := by
    change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁
    rw [hfz₁, hfz₀, multiset_add_singleton]
  have hy1_apply0 : y₁ 0 = u₁.succ := by
    simp only [y₁, Perm.mul_apply, swap_apply_right, ext0_succ, hy1_fix]
  have hoL_x1_y10 : oL x₁ (y₁ 0) = b_rem.card + c_rem.card := by
    rw [hy1_apply0]
    have hx1_eq : x₁ = ext0 x₀ * swap u₁.succ 0 := by simp only [x₁, hy1_fix]
    rw [hx1_eq, oL_mul_swap_left (ext0 x₀) (ext0_not_sameCycle_zero x₀ u₁),
      ext0_oL_succ, ext0_oL_zero]
    rw [hy1_fix] at hoL_x1
    omega
  -- Step 2: lift_opB at dart 0 increases z-cycle 1 -> 2, adds white leaf 1, preserves y-cycle 2 at 0.succ
  have hB := lift_opB hxyz₁ htr₁ 0
  rcases hB with ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, _, _, _, _, hz2_same, hy2_pres⟩
  let x₂ := ext0 x₁ * swap (y₁ 0).succ 0
  let y₂ := ext0 y₁
  let z₂ := swap (0 : Fin (d - 2 + 1)).succ 0 * ext0 z₁
  have hfx₂_eq : fullCycleType x₂ =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₂ + {oL x₁ (y₁ 0)} = fullCycleType x₁ + {oL x₁ (y₁ 0) + 1} at hfx₂
    rw [hoL_x1_y10, hfx₁_eq] at hfx₂
    have hcancel : fullCycleType x₂ + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType x₂ + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₂
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy₂_eq : fullCycleType y₂ = 2 ::ₘ b_rem := by
    change fullCycleType y₂ = fullCycleType y₁ + {1} at hfy₂
    rw [hfy₂, hfy₁_eq, ← hb_eq, multiset_add_singleton, Multiset.cons_swap]
  have hfz₂_eq : fullCycleType z₂ = 2 ::ₘ c_rem := by
    change fullCycleType z₂ + {oL z₁ 0} = fullCycleType z₁ + {oL z₁ 0 + 1} at hfz₂
    rw [hz1_0, hfz₁_eq] at hfz₂
    have hcancel : fullCycleType z₂ + {1} = (2 ::ₘ c_rem) + {1} := by
      calc fullCycleType z₂ + {1} = (1 ::ₘ c_rem) + {2} := hfz₂
        _ = (2 ::ₘ c_rem) + {1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hoL_y2 : oL y₂ (0 : Fin (d - 2 + 1)).succ = 2 := by
    have := (hy2_pres 0).1
    rw [this, hy1_0, hoL_y1]
  have hoL_z2 : oL z₂ (0 : Fin (d - 2 + 1)).succ = 2 := by
    have := (hz2_same 0 (SameCycle.refl z₁ 0)).1
    rw [this, hz1_0]
  have hdim : d - 2 + 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨x₂, y₂, z₂, (0 : Fin (d - 2 + 1)).succ, hxyz₂, htr₂, ?_, hfy₂_eq, hfz₂_eq, hoL_y2, hoL_z2⟩
  have hcard_eq : (2 ::ₘ b_rem).card + (2 ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 2 + 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx₂_eq

/-- Universal Multi-Tree Marked-Edge Theorem: every genus-0 multi-tree profile `(w :: b_rem, v :: c_rem)`
    with `f = |b_rem| + |c_rem| + 1 ≥ 3`, `w + v ≥ 3`, and a reserved leaf `1 ∈ b_rem ∨ 1 ∈ c_rem`
    admits a transitive realization containing a dart of white degree `w` and black degree `v`. -/
private lemma universal_multiTree_edgeAt :
    ∀ (d : ℕ) {w v : ℕ} {b_rem c_rem : Multiset ℕ},
    3 ≤ b_rem.card + c_rem.card + 1 →
    1 ≤ w → 1 ≤ v → 3 ≤ w + v →
    (∀ x ∈ b_rem, 0 < x) → (∀ y ∈ c_rem, 0 < y) →
    w + b_rem.sum = d → v + c_rem.sum = d →
    b_rem.card + c_rem.card + 1 ≤ d →
    (1 ∈ b_rem ∨ 1 ∈ c_rem) →
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w v b_rem c_rem hf3 hw1 hv1 hwv3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hw_one : w = 1
    · subst hw_one
      exact edgeAt_of_w_eq_one (by omega) hf3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hv_one : v = 1
    · subst hv_one
      exact edgeAt_symm (edgeAt_of_w_eq_one (by omega) (by omega) hcr_pos hbr_pos hcsum hbsum
        (by omega) h1.symm)
    have hw2 : 2 ≤ w := by omega
    have hv2 : 2 ≤ v := by omega
    by_cases hall_b : ∀ x ∈ b_rem, x = 1
    · exact edgeAt_of_all_ones_left hw2 hv2 hbr_pos hcr_pos hbsum hcsum hle h1 hall_b
    by_cases hall_c : ∀ y ∈ c_rem, y = 1
    · exact edgeAt_symm (edgeAt_of_all_ones_left hv2 hw2 hcr_pos hbr_pos hcsum hbsum
        (by omega) h1.symm hall_c)
    push Not at hall_b hall_c
    rcases hall_b with ⟨x_big, hx_big_mem, hx_big_ne1⟩
    rcases hall_c with ⟨y_big, hy_big_mem, hy_big_ne1⟩
    have hx_big2 : 2 ≤ x_big := by have := hbr_pos x_big hx_big_mem; omega
    have hy_big2 : 2 ≤ y_big := by have := hcr_pos y_big hy_big_mem; omega
    have hbr_ne : b_rem ≠ 0 := multiset_ne_zero_of_mem hx_big_mem
    have hcr_ne : c_rem ≠ 0 := multiset_ne_zero_of_mem hy_big_mem
    -- Since both b_rem and c_rem contain an element ≥ 2, and one contains 1, f ≥ 4
    have hf4 : 4 ≤ b_rem.card + c_rem.card + 1 := by
      rcases h1 with h1b | h1c
      · have hne : x_big ≠ 1 := by omega
        have hmem2 : x_big ∈ b_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hx_big_mem
        have hcb : 2 ≤ b_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1b)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
          omega
        have hcc : 1 ≤ c_rem.card := Multiset.card_pos.mpr hcr_ne
        omega
      · have hne : y_big ≠ 1 := by omega
        have hmem2 : y_big ∈ c_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hy_big_mem
        have hcc : 2 ≤ c_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1c)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
          omega
        have hcb : 1 ≤ b_rem.card := Multiset.card_pos.mpr hbr_ne
        omega
    by_cases hs_pos : b_rem.card + c_rem.card + 1 < d
    · -- Case 3b / 3c: s ≥ 1
      by_cases hwv5 : 5 ≤ w + v
      · -- Case 3b: peel a parallel digon on the marked edge via lift_opA
        have hprev : HasMultiTreeEdgeAt (d - 1) ((w - 1) ::ₘ b_rem) ((v - 1) ::ₘ c_rem) (w - 1) (v - 1) :=
          ih (d - 1) (by omega) hf3 (by omega) (by omega) (by omega) hbr_pos hcr_pos
            (by omega) (by omega) (by omega) h1
        rcases hprev with ⟨x₀, y₀, z₀, u₀, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu₀, hzu₀⟩
        have hA := lift_opA hxyz₀ htr₀ u₀
        rcases hA with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, hy1_same, _, hz1_same⟩
        have hcard0 : ((w - 1) ::ₘ b_rem).card + ((v - 1) ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; omega
        have hcard1 : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; omega
        have hfx_eq : fullCycleType (swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0) =
            (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
          rw [hfx₁, hfx₀, hcard0]
          have hrep : d - (b_rem.card + c_rem.card + 1) = (d - 1 - (b_rem.card + c_rem.card + 1)) + 1 := by omega
          rw [hrep, Multiset.replicate_add, Multiset.replicate_one, Multiset.cons_add]
        have hfy_eq : fullCycleType (swap u₀.succ 0 * ext0 y₀) = w ::ₘ b_rem := by
          rw [hyu₀, hfy₀, show w - 1 + 1 = w by omega] at hfy₁
          have hcancel : fullCycleType (swap u₀.succ 0 * ext0 y₀) + {w - 1} = (w ::ₘ b_rem) + {w - 1} := by
            calc fullCycleType (swap u₀.succ 0 * ext0 y₀) + {w - 1}
                = ((w - 1) ::ₘ b_rem) + {w} := hfy₁
              _ = (w ::ₘ b_rem) + {w - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hfz_eq : fullCycleType (ext0 z₀ * swap u₀.succ 0) = v ::ₘ c_rem := by
          rw [hzu₀, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
          have hcancel : fullCycleType (ext0 z₀ * swap u₀.succ 0) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
            calc fullCycleType (ext0 z₀ * swap u₀.succ 0) + {v - 1}
                = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
              _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by omega
        apply edgeAt_cast hdim
        refine ⟨swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0, swap u₀.succ 0 * ext0 y₀,
          ext0 z₀ * swap u₀.succ 0, u₀.succ, hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · rw [hcard1, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
          exact hfx_eq
        · have := (hy1_same u₀ (SameCycle.refl y₀ u₀)).1; rw [this, hyu₀]; omega
        · have := (hz1_same u₀ (SameCycle.refl z₀ u₀)).1; rw [this, hzu₀]; omega
      · -- Case 3c: w = 2 and v = 2
        have hw_eq2 : w = 2 := by omega
        have hv_eq2 : v = 2 := by omega
        subst hw_eq2; subst hv_eq2
        rcases h1 with h1b | h1c
        · exact edgeAt_of_two_two hf4 hcr_ne h1b hbr_pos hcr_pos hbsum hcsum hle
        · exact edgeAt_symm (edgeAt_of_two_two (by omega) hbr_ne h1c hcr_pos hbr_pos
            hcsum hbsum (by omega))
    · -- Case 3d: pure tree (s = 0, d = f ≥ 4), peel a leaf off an unmarked vertex ≥ 2
      have hdf : d = b_rem.card + c_rem.card + 1 := by omega
      -- Helper for peeling 1 ∈ b_rem off y_big ∈ c_rem (≥ 2) via lift_opB
      have hpeel_left : ∀ {w' v' : ℕ} {br cr : Multiset ℕ},
          2 ≤ w' → 2 ≤ v' → 4 ≤ br.card + cr.card + 1 →
          d = br.card + cr.card + 1 →
          (∀ x ∈ br, 0 < x) → (∀ y ∈ cr, 0 < y) →
          w' + br.sum = d → v' + cr.sum = d →
          1 ∈ br → (∃ y ∈ cr, 2 ≤ y) →
          HasMultiTreeEdgeAt d (w' ::ₘ br) (v' ::ₘ cr) w' v' := by
        intro w' v' br cr hw'2 hv'2 hf'4 hdf' hbr' hcr' hbs' hcs' h1br ⟨yb, hyb_mem, hyb2⟩
        let br_sub := br.erase 1
        let cr_sub := (yb - 1) ::ₘ (cr.erase yb)
        have hbr_eq : 1 ::ₘ br_sub = br := Multiset.cons_erase h1br
        have hcr_eq : yb ::ₘ (cr.erase yb) = cr := Multiset.cons_erase hyb_mem
        have hbr_card : br_sub.card + 1 = br.card := by
          have := congrArg Multiset.card hbr_eq; simp only [Multiset.card_cons] at this; omega
        have hcr_card : cr_sub.card = cr.card := by
          have := congrArg Multiset.card hcr_eq
          simp only [cr_sub, Multiset.card_cons] at this ⊢; omega
        have hbr_sum : 1 + br_sub.sum = br.sum := by
          have := congrArg Multiset.sum hbr_eq; simp only [Multiset.sum_cons] at this; omega
        have hcr_sum : cr_sub.sum + 1 = cr.sum := by
          have := congrArg Multiset.sum hcr_eq
          simp only [cr_sub, Multiset.sum_cons] at this ⊢; omega
        -- Every pure tree with w' ≥ 2, v' ≥ 2 contains a leaf in br_sub ∨ cr_sub
        have h1_sub : 1 ∈ br_sub ∨ 1 ∈ cr_sub := by
          by_contra hno1
          push Not at hno1
          have hge2_sum : ∀ {s : Multiset ℕ}, (∀ x ∈ s, 2 ≤ x) → 2 * s.card ≤ s.sum := by
            intro s hs
            induction s using Multiset.induction_on with
            | empty => simp
            | cons a t iht =>
              simp only [Multiset.card_cons, Multiset.sum_cons]
              have ha := hs a (Multiset.mem_cons_self _ _)
              have ht := iht (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
              omega
          have hsb2 : 2 * br_sub.card ≤ br_sub.sum := hge2_sum (fun x hx => by
            have hxp := hbr' x (Multiset.mem_of_mem_erase hx)
            have hx1 : x ≠ 1 := fun h => hno1.1 (h ▸ hx)
            omega)
          have hsc2 : 2 * cr_sub.card ≤ cr_sub.sum := hge2_sum (fun y hy => by
            have hyp : 0 < y := by
              rcases Multiset.mem_cons.mp hy with rfl | hy2
              · omega
              · exact hcr' y (Multiset.mem_of_mem_erase hy2)
            have hy1 : y ≠ 1 := fun h => hno1.2 (h ▸ hy)
            omega)
          omega
        have hprev : HasMultiTreeEdgeAt (d - 1) (w' ::ₘ br_sub) (v' ::ₘ cr_sub) w' v' := by
          apply ih (d - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          · intro x hx; exact hbr' x (Multiset.mem_of_mem_erase hx)
          · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy2
            · omega
            · exact hcr' y (Multiset.mem_of_mem_erase hy2)
          · omega
          · omega
          · omega
          · exact h1_sub
        rcases hprev with ⟨x₀, y₀, z₀, u_edge, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu, hzu⟩
        have hcard0 : (w' ::ₘ br_sub).card + (v' ::ₘ cr_sub).card - 1 = d - 1 := by
          simp only [Multiset.card_cons]; omega
        have hfx0_sing : fullCycleType x₀ = {d - 1} := by
          rw [hfx₀, hcard0, Nat.sub_self, Multiset.replicate_zero]; rfl
        have hfz0_form : fullCycleType z₀ = oL z₀ u_edge ::ₘ (yb - 1) ::ₘ (cr.erase yb) := by
          rw [hzu, hfz₀]
        rcases exists_other_elem_of_fullCycleType z₀ u_edge hfz0_form with ⟨u₀, hnot_sc, hu₀⟩
        have hoL_x0 : oL x₀ (y₀ u₀) = d - 1 := oL_eq_of_fullCycleType_singleton hfx0_sing (y₀ u₀)
        have hB := lift_opB hxyz₀ htr₀ u₀
        rcases hB with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, _, _, hz1_other, _, hy1_pres⟩
        have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) = {d} := by
          rw [hoL_x0, hfx0_sing] at hfx₁
          have hinc : d - 1 + 1 = d := by omega
          have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) + {d - 1} = {d} + {d - 1} := by
            calc fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) + {d - 1}
                = {d - 1} + {d - 1 + 1} := hfx₁
              _ = {d} + {d - 1} := by rw [hinc, add_comm]
          exact add_right_cancel hcancel
        have hfy_eq : fullCycleType (ext0 y₀) = w' ::ₘ br := by
          rw [hfy₁, hfy₀, ← hbr_eq, multiset_add_singleton, Multiset.cons_swap]
        have hfz_eq : fullCycleType (swap u₀.succ 0 * ext0 z₀) = v' ::ₘ cr := by
          rw [hu₀, hfz₀, show yb - 1 + 1 = yb by omega] at hfz₁
          have hcancel : fullCycleType (swap u₀.succ 0 * ext0 z₀) + {yb - 1} =
              (v' ::ₘ cr) + {yb - 1} := by
            calc fullCycleType (swap u₀.succ 0 * ext0 z₀) + {yb - 1}
                = (v' ::ₘ (yb - 1) ::ₘ cr.erase yb) + {yb} := hfz₁
              _ = v' ::ₘ (((yb - 1) ::ₘ cr.erase yb) + {yb}) := by rw [Multiset.cons_add]
              _ = v' ::ₘ ((yb ::ₘ cr.erase yb) + {yb - 1}) := by rw [multiset_cons_add_singleton]
              _ = (v' ::ₘ cr) + {yb - 1} := by rw [hcr_eq, Multiset.cons_add]
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by omega
        apply edgeAt_cast hdim
        refine ⟨ext0 x₀ * swap (y₀ u₀).succ 0, ext0 y₀, swap u₀.succ 0 * ext0 z₀, u_edge.succ,
          hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · have hcard1 : (w' ::ₘ br).card + (v' ::ₘ cr).card - 1 = d := by
            simp only [Multiset.card_cons]; omega
          rw [hcard1, show d - 1 + 1 - d = 0 by omega, Multiset.replicate_zero]; exact hfx_eq
        · rw [(hy1_pres u_edge).1, hyu]
        · rw [(hz1_other u_edge (fun h => hnot_sc h.symm)).1, hzu]
      rcases h1 with h1b | h1c
      · exact hpeel_left hw2 hv2 hf4 hdf hbr_pos hcr_pos hbsum hcsum h1b ⟨y_big, hy_big_mem, hy_big2⟩
      · exact edgeAt_symm (hpeel_left hv2 hw2 (by omega) (by omega) hcr_pos hbr_pos
          hcsum hbsum h1c ⟨x_big, hx_big_mem, hx_big2⟩)

/-- Lift a multi-tree on `d - 1` darts to a marked `(1, v)` edge on `d` darts via `lift_opB`. -/
private lemma multiTree_to_edge_1v {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hd1 : 1 ≤ d) (hle : b_rem.card + c_rem.card + 1 ≤ d)
    (hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem)) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hcard_sub : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    simp only [Multiset.card_cons]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, _, hzf₀⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀, hu₀⟩
  rcases hzf₀ u₀ with ⟨u₁, hzu₁, hxu₁⟩
  have hoL_z : oL z₀ u₁ = v - 1 := by rw [← oL_of_sameCycle hzu₁, hu₀]
  have hoL_x : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard_sub]
  rcases lift_opB hxyz₀ htr₀ u₁ with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy0, hz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    rw [hoL_x, hfx₀, hcard_sub] at hfx₁
    have hrep : d - 1 - (b_rem.card + c_rem.card) = d - (b_rem.card + c_rem.card + 1) := by omega
    rw [hrep] at hfx₁
    have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₁
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy_eq : fullCycleType (ext0 y₀) = 1 ::ₘ b_rem := by
    rw [hfy₁, hfy₀, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap u₁.succ 0 * ext0 z₀) = v ::ₘ c_rem := by
    rw [hoL_z, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
    have hcancel : fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
      calc fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1}
          = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
        _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hdim : d - 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨ext0 x₀ * swap (y₀ u₁).succ 0, ext0 y₀, swap u₁.succ 0 * ext0 z₀, 0,
    hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, hy0, by rw [hz0, hoL_z]; omega⟩
  have hcard_eq : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx_eq

/-- A genus-0 map on `Fin d` with arbitrary face profile `a` and a marked edge `(w, v)`. -/
private def HasEdgeAt (d : ℕ) (a b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL z u = v

/-- Embed a genus-0 multi-tree with marked edge `(w, v)` directly into `HasEdgeAt`. -/
private lemma hasEdgeAt_of_multiTreeEdgeAt {d : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) :
    HasEdgeAt d ((b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1) b c w v := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩

/-- In a single-non-digon permutation `fullCycleType x = f ::ₘ replicate (d - f) 1` (`2 ≤ f`),
every element outside the unique `f`-cycle is a fixed point of `x`. -/
private lemma x_fix_of_not_sameCycle_r1 {d f : ℕ} {x : Perm (Fin d)} {g : Fin d}
    (hf2 : 2 ≤ f)
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    (hg : oL x g = f) (w : Fin d) (hn : ¬ x.SameCycle g w) : x w = w := by
  have hct_eq : x.cycleType = {f} := by
    have h1 := congrArg (Multiset.filter (2 ≤ ·)) hfx
    have hlhs : (fullCycleType x).filter (2 ≤ ·) = x.cycleType := by
      simp only [fullCycleType, Multiset.filter_add]
      have hf1 : x.cycleType.filter (2 ≤ ·) = x.cycleType :=
        Multiset.filter_eq_self.mpr (fun m hm => two_le_of_mem_cycleType hm)
      have hf2' : (Multiset.replicate (d - x.cycleType.sum) 1).filter (2 ≤ ·) = 0 := by
        ext m; simp only [Multiset.count_filter, Multiset.count_replicate, Multiset.count_zero]
        split_ifs <;> omega
      rw [hf1, hf2', add_zero]
    have hrhs : (f ::ₘ Multiset.replicate (d - f) 1).filter (2 ≤ ·) = {f} := by
      rw [Multiset.filter_cons_of_pos _ hf2]
      have hf2' : (Multiset.replicate (d - f) 1).filter (2 ≤ ·) = 0 := by
        ext m; simp only [Multiset.count_filter, Multiset.count_replicate, Multiset.count_zero]
        split_ifs <;> omega
      rw [hf2']; rfl
    rw [hlhs, hrhs] at h1
    exact h1
  have hsupp_card : x.support.card = f := by
    rw [← Perm.sum_cycleType, hct_eq]; simp
  have hsub : orbSet x g ⊆ x.support := by
    intro v hv
    rw [Perm.mem_support]
    intro hvfix
    have hsc : x.SameCycle g v := mem_orbSet.mp hv
    have hov : oL x v = 1 := (oL_eq_one_iff x v).mpr hvfix
    have := oL_of_sameCycle hsc
    omega
  have horb_eq : orbSet x g = x.support :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hsupp_card]; exact le_of_eq hg.symm)
  by_contra hne
  have hw_supp : w ∈ x.support := Perm.mem_support.mpr hne
  rw [← horb_eq, mem_orbSet] at hw_supp
  exact hn hw_supp

private lemma fullCycleType_sum_eq {d : ℕ} (p : Perm (Fin d)) : (fullCycleType p).sum = d := by
  have hle := cycleType_sum_le p
  simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
  omega

private lemma fullCycleType_pos {d : ℕ} (p : Perm (Fin d)) : ∀ m ∈ fullCycleType p, 0 < m := by
  intro m hm
  simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hm
  rcases hm with h | ⟨_, rfl⟩
  · have := two_le_of_mem_cycleType h; omega
  · omega

/-- If `x` has a single non-digon cycle `f >= 2` and `|fullCycleType y| >= 2`, then every
`y`-cycle touches the unique `f`-cycle of `x`. -/
private lemma exists_face_dart_y {d f : ℕ} {x y z : Perm (Fin d)} {g : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (hf2 : 2 ≤ f)
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    (hg : oL x g = f) (hy2 : 2 ≤ (fullCycleType y).card) (u : Fin d) :
    ∃ e : Fin d, y.SameCycle u e ∧ x.SameCycle g (y e) := by
  by_contra hnone
  push Not at hnone
  have hzinv : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hzy : ∀ e : Fin d, y.SameCycle u e → z⁻¹ e = y e := by
    intro e he
    have hfix : x (y e) = y e := x_fix_of_not_sameCycle_r1 hf2 hfx hg (y e) (hnone e he)
    rw [hzinv, Perm.mul_apply, hfix]
  have hy_inv : ∀ a : Fin d, a ∈ orbSet y u ↔ y a ∈ orbSet y u := by
    intro a
    simp only [mem_orbSet]
    exact ⟨fun h => h.trans ⟨1, rfl⟩, fun h => h.trans ⟨-1, by simp⟩⟩
  have hzin_sub : (orbSet y u).image (⇑z⁻¹) ⊆ orbSet y u := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    rw [hzy a (mem_orbSet.mp ha)]
    exact (hy_inv a).mp ha
  have hzin_eq : (orbSet y u).image (⇑z⁻¹) = orbSet y u :=
    Finset.eq_of_subset_of_card_le hzin_sub (by rw [Finset.card_image_of_injective _ z⁻¹.injective])
  have hz_inv : ∀ a : Fin d, a ∈ orbSet y u ↔ z a ∈ orbSet y u := by
    intro a
    constructor
    · intro ha
      have ha' : a ∈ (orbSet y u).image (⇑z⁻¹) := hzin_eq.symm ▸ ha
      rcases Finset.mem_image.mp ha' with ⟨b, hb, hba⟩
      have hzb : z a = b := by rw [← hba, perm_apply_inv z]
      rw [hzb]; exact hb
    · intro hza
      have h1 : z⁻¹ (z a) ∈ (orbSet y u).image (⇑z⁻¹) := Finset.mem_image_of_mem (⇑z⁻¹) hza
      rw [perm_inv_apply z, hzin_eq] at h1
      exact h1
  have hall : ∀ v : Fin d, v ∈ orbSet y u := by
    intro v
    rcases (transitive_iff_yz hxyz).mp htr u v with ⟨p, hp, rfl⟩
    have hpres : ∀ a : Fin d, a ∈ orbSet y u → p a ∈ orbSet y u := by
      induction hp using Subgroup.closure_induction with
      | mem s hs =>
        intro a ha
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with rfl | rfl
        · exact (hy_inv a).mp ha
        · exact (hz_inv a).mp ha
      | one => intro a ha; exact ha
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a ha
        rw [Perm.mul_apply]
        exact ih1 (f2 a) (ih2 a ha)
      | inv f _ ih =>
        intro a ha
        have himg : (orbSet y u).image (⇑f) = orbSet y u :=
          Finset.eq_of_subset_of_card_le
            (fun b hb => by rcases Finset.mem_image.mp hb with ⟨c, hc, rfl⟩; exact ih c hc)
            (by rw [Finset.card_image_of_injective _ f.injective])
        have ha' : a ∈ (orbSet y u).image (⇑f) := himg.symm ▸ ha
        rcases Finset.mem_image.mp ha' with ⟨c, hc, hca⟩
        have hfc : f⁻¹ a = c := by rw [← hca, perm_inv_apply f]
        rw [hfc]; exact hc
    exact hpres u (self_mem_orbSet y u)
  have hoL_d : oL y u = d := by
    have huniv : orbSet y u = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    simp [oL, huniv]
  have hd_mem : d ∈ fullCycleType y := by
    have hmem := oL_mem_fullCycleType y u
    rw [hoL_d] at hmem
    exact hmem
  obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hd_mem
  have hsum : (d ::ₘ rest).sum = d := hrest ▸ fullCycleType_sum_eq y
  rw [Multiset.sum_cons] at hsum
  have hrest0 : rest = 0 := by
    by_contra hne
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨m, hm⟩
    have hm_pos : 0 < m := fullCycleType_pos y m (by rw [hrest]; exact Multiset.mem_cons_of_mem hm)
    have hm_le : m ≤ rest.sum := Multiset.le_sum_of_mem hm
    omega
  have hcard1 : (fullCycleType y).card = 1 := by rw [hrest, hrest0]; simp
  omega

/-- Generalized face-dart existence for `y`, allowing `f = 1` or `|y| = 1`. -/
private lemma exists_face_dart_y_gen {d f : ℕ} {x y z : Perm (Fin d)} {g : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (hf1 : 1 ≤ f)
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    (hg : oL x g = f) (u : Fin d) :
    ∃ e : Fin d, y.SameCycle u e ∧ x.SameCycle g (y e) := by
  by_cases hy2 : 2 ≤ (fullCycleType y).card
  · have hf2 : 2 ≤ f := by
      by_contra hlt
      have hf_eq1 : f = 1 := by omega
      have hx1 : x = 1 := Equiv.ext fun v => by
        have hv_mem := oL_mem_fullCycleType x v
        rw [hfx, hf_eq1] at hv_mem
        have hv1 : oL x v = 1 := by
          rcases Multiset.mem_cons.mp hv_mem with h | h
          · exact h
          · exact (Multiset.mem_replicate.mp h).2
        exact (oL_eq_one_iff x v).mp hv1
      have hzy : z = y⁻¹ := by
        rw [hx1, one_mul] at hxyz
        exact eq_inv_of_mul_eq_one_right hxyz
      have htr_y : ∀ a b : Fin d, y.SameCycle a b := by
        intro a b
        rcases (transitive_iff_yz hxyz).mp htr a b with ⟨p, hp, rfl⟩
        induction hp using Subgroup.closure_induction generalizing a with
        | mem s hs =>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
          rcases hs with rfl | rfl
          · exact ⟨1, by simp⟩
          · rw [hzy]; exact ⟨-1, by simp⟩
        | one => exact SameCycle.refl _ _
        | mul f1 f2 _ _ ih1 ih2 => exact (ih2 a).trans (ih1 (f2 a))
        | inv f _ ih =>
          have h := (ih (f⁻¹ a)).symm
          rw [perm_apply_inv] at h
          exact h
      have hoLd : oL y u = d := by
        have hu : orbSet y u = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun v => mem_orbSet.mpr (htr_y u v))
        simp [oL, hu]
      have hd_mem : d ∈ fullCycleType y := by
        have h := oL_mem_fullCycleType y u
        rw [hoLd] at h
        exact h
      obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hd_mem
      have hsum : (d ::ₘ rest).sum = d := hrest ▸ fullCycleType_sum_eq y
      rw [Multiset.sum_cons] at hsum
      have hrest0 : rest = 0 := by
        by_contra hne
        rcases Multiset.exists_mem_of_ne_zero hne with ⟨m, hm⟩
        have hm_pos := fullCycleType_pos y m (hrest ▸ Multiset.mem_cons_of_mem hm)
        have hm_le := Multiset.le_sum_of_mem hm
        omega
      have hcard1 : (fullCycleType y).card = 1 := by rw [hrest, hrest0]; simp
      omega
    exact exists_face_dart_y hxyz htr hf2 hfx hg hy2 u
  · have hy_pos : 1 ≤ (fullCycleType y).card :=
      Multiset.card_pos.mpr (multiset_ne_zero_of_mem (oL_mem_fullCycleType y u))
    have hy1 : (fullCycleType y).card = 1 := by omega
    rcases Multiset.card_eq_one.mp hy1 with ⟨m, hm⟩
    have hsum : m = d := by
      have := fullCycleType_sum_eq y; rw [hm, Multiset.sum_singleton] at this; exact this
    have hoLd : oL y u = d := by
      rw [hsum] at hm
      exact oL_eq_of_fullCycleType_singleton hm u
    have horb_univ : orbSet y u = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hoLd)
    refine ⟨y⁻¹ g, mem_orbSet.mp (horb_univ ▸ Finset.mem_univ _), ?_⟩
    rw [perm_apply_inv]

private lemma ortho_cons_inj {α : Type*} {x : α} {s t : Multiset α}
    (h : x ::ₘ s = x ::ₘ t) : s = t := by
  have h' : {x} + s = {x} + t := by simpa only [Multiset.singleton_add] using h
  exact add_left_cancel h'

private lemma ortho_realizable_of_triple_eq {d : ℕ} {X Y Z a b c : Multiset ℕ}
    (htr : ({X, Y, Z} : Multiset (Multiset ℕ)) = {a, b, c})
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = X ∧ fullCycleType y = Y ∧ fullCycleType z = Z ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcons : X ::ₘ Y ::ₘ {Z} = a ::ₘ b ::ₘ {c} := htr
  have hXmem : X ∈ (a ::ₘ b ::ₘ {c} : Multiset (Multiset ℕ)) := by
    rw [← hcons]; exact Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at hXmem
  rcases hXmem with hXa | hXb | hXc
  · rw [hXa] at hcons h
    have h2 : Y ::ₘ {Z} = b ::ₘ {c} := ortho_cons_inj hcons
    have hYmem : Y ∈ (b ::ₘ {c} : Multiset (Multiset ℕ)) := by
      rw [← h2]; exact Multiset.mem_cons_self _ _
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hYmem
    rcases hYmem with hYb | hYc
    · rw [hYb] at h2 h
      have hZc : Z = c := Multiset.singleton_inj.mp (ortho_cons_inj h2)
      rw [hZc] at h; exact h
    · rw [hYc] at h2 h
      have h2' : c ::ₘ {Z} = c ::ₘ {b} := by
        calc c ::ₘ {Z} = b ::ₘ {c} := h2
          _ = c ::ₘ {b} := by simp only [← Multiset.singleton_add]; abel
      have hZb : Z = b := Multiset.singleton_inj.mp (ortho_cons_inj h2')
      rw [hZb] at h; exact realizable_swap_bc h
  · rw [hXb] at hcons h
    have hcons' : b ::ₘ Y ::ₘ {Z} = b ::ₘ a ::ₘ {c} := by
      calc b ::ₘ Y ::ₘ {Z} = a ::ₘ b ::ₘ {c} := hcons
        _ = b ::ₘ a ::ₘ {c} := by simp only [← Multiset.singleton_add]; abel
    have h2 : Y ::ₘ {Z} = a ::ₘ {c} := ortho_cons_inj hcons'
    have hYmem : Y ∈ (a ::ₘ {c} : Multiset (Multiset ℕ)) := by
      rw [← h2]; exact Multiset.mem_cons_self _ _
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hYmem
    rcases hYmem with hYa | hYc
    · rw [hYa] at h2 h
      have hZc : Z = c := Multiset.singleton_inj.mp (ortho_cons_inj h2)
      rw [hZc] at h
      exact realizable_swap_bc (realizable_rot_abc h)
    · rw [hYc] at h2 h
      have h2' : c ::ₘ {Z} = c ::ₘ {a} := by
        calc c ::ₘ {Z} = a ::ₘ {c} := h2
          _ = c ::ₘ {a} := by simp only [← Multiset.singleton_add]; abel
      have hZa : Z = a := Multiset.singleton_inj.mp (ortho_cons_inj h2')
      rw [hZa] at h
      exact realizable_rot_abc (realizable_rot_abc h)
  · rw [hXc] at hcons h
    have hcons' : c ::ₘ Y ::ₘ {Z} = c ::ₘ a ::ₘ {b} := by
      calc c ::ₘ Y ::ₘ {Z} = a ::ₘ b ::ₘ {c} := hcons
        _ = c ::ₘ a ::ₘ {b} := by simp only [← Multiset.singleton_add]; abel
    have h2 : Y ::ₘ {Z} = a ::ₘ {b} := ortho_cons_inj hcons'
    have hYmem : Y ∈ (a ::ₘ {b} : Multiset (Multiset ℕ)) := by
      rw [← h2]; exact Multiset.mem_cons_self _ _
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hYmem
    rcases hYmem with hYa | hYb
    · rw [hYa] at h2 h
      have hZb : Z = b := Multiset.singleton_inj.mp (ortho_cons_inj h2)
      rw [hZb] at h
      exact realizable_rot_abc h
    · rw [hYb] at h2 h
      have h2' : b ::ₘ {Z} = b ::ₘ {a} := by
        calc b ::ₘ {Z} = a ::ₘ {b} := h2
          _ = b ::ₘ {a} := by simp only [← Multiset.singleton_add]; abel
      have hZa : Z = a := Multiset.singleton_inj.mp (ortho_cons_inj h2')
      rw [hZa] at h
      exact realizable_swap_bc (realizable_rot_abc (realizable_rot_abc h))

private lemma ortho_triple_mem {X Y Z a b c : Multiset ℕ}
    (htr : ({X, Y, Z} : Multiset (Multiset ℕ)) = {a, b, c})
    {P : Multiset ℕ → Prop} (ha : P a) (hb : P b) (hc : P c) :
    P X ∧ P Y ∧ P Z := by
  have hcons : X ::ₘ Y ::ₘ {Z} = a ::ₘ b ::ₘ {c} := htr
  have hall : ∀ m ∈ (X ::ₘ Y ::ₘ {Z} : Multiset (Multiset ℕ)), P m := by
    intro m hm
    have hm' : m ∈ (a ::ₘ b ::ₘ {c} : Multiset (Multiset ℕ)) := hcons ▸ hm
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hm'
    rcases hm' with rfl | rfl | rfl <;> assumption
  exact ⟨hall X (Multiset.mem_cons_self _ _),
    hall Y (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)),
    hall Z (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)))⟩

private lemma ortho_triple_card_sum {X Y Z a b c : Multiset ℕ}
    (htr : ({X, Y, Z} : Multiset (Multiset ℕ)) = {a, b, c}) :
    X.card + Y.card + Z.card = a.card + b.card + c.card := by
  have h := congrArg (fun s : Multiset (Multiset ℕ) => (s.map Multiset.card).sum) htr
  have hL : (({X, Y, Z} : Multiset (Multiset ℕ)).map Multiset.card).sum =
      X.card + Y.card + Z.card := by
    change ((X ::ₘ Y ::ₘ {Z}).map Multiset.card).sum = X.card + Y.card + Z.card
    simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton]
    omega
  have hR : (({a, b, c} : Multiset (Multiset ℕ)).map Multiset.card).sum =
      a.card + b.card + c.card := by
    change ((a ::ₘ b ::ₘ {c}).map Multiset.card).sum = a.card + b.card + c.card
    simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton]
    omega
  omega

/-- Two-dart tracked constellation for genus-raising BowTie gluing: `u` and `v` lie on distinct
    `x`-cycles (`a₁`, `a₂`) and distinct `z`-cycles (`k₁`, `k₂`). -/

private def HasTwoDarts (d : ℕ) (a b c : Multiset ℕ) (a₁ a₂ k₁ k₂ : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u v : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
    oL x u = a₁ ∧ oL x v = a₂ ∧ ¬ x.SameCycle u v ∧
    oL z u = k₁ ∧ oL z v = k₂ ∧ ¬ z.SameCycle u v

private lemma hasTwoDarts_cast {d d' : ℕ} (h : d = d') {a b c : Multiset ℕ} {a₁ a₂ k₁ k₂ : ℕ}
    (ht : HasTwoDarts d a b c a₁ a₂ k₁ k₂) : HasTwoDarts d' a b c a₁ a₂ k₁ k₂ := by
  subst h; exact ht

/-- Genus-raising 2-swap BowTie gluing (`h = h₁ + h₂ + 1`): preserves `B = B₁ + B₂` verbatim,
    merges `(a₁, b₁)` and `(a₂, b₂)` in `A` and `(k₁, l₁)` and `(k₂, l₂)` in `C`, and is
    unconditionally transitive. -/

private lemma bowtie_glue {d₁ d₂ a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ : ℕ}
    {a₁' a₂' B₁ B₂ c₁' c₂' : Multiset ℕ}
    (ht₁ : HasTwoDarts d₁ (a₁ ::ₘ a₂ ::ₘ a₁') B₁ (k₁ ::ₘ k₂ ::ₘ c₁') a₁ a₂ k₁ k₂)
    (ht₂ : HasTwoDarts d₂ (b₁ ::ₘ b₂ ::ₘ a₂') B₂ (l₁ ::ₘ l₂ ::ₘ c₂') b₁ b₂ l₁ l₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x = (a₁ + b₁) ::ₘ (a₂ + b₂) ::ₘ (a₁' + a₂') ∧
      fullCycleType y = B₁ + B₂ ∧
      fullCycleType z = (k₁ + l₁) ::ₘ (k₂ + l₂) ::ₘ (c₁' + c₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, v₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁,
    hxu₁, hxv₁, hnx₁, hzu₁, hzv₁, hnz₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, v₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂,
    hxu₂, hxv₂, hnx₂, hzu₂, hzv₂, hnz₂⟩
  let eu₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  let ev₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl v₁)
  let eu₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂)
  let ev₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr v₂)
  let τ₁ := swap eu₁ eu₂
  let τ₂ := swap ev₁ ev₂
  let x0 := permSum x₁ x₂
  let xM := τ₁ * x0
  let x' := τ₂ * xM
  let y' := permSum y₁ y₂
  let z0 := permSum z₁ z₂
  let zM := z0 * τ₁
  let z' := zM * τ₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = τ₂ * (τ₁ * (permSum x₁ x₂ * permSum y₁ y₂ * permSum z₁ z₂) * τ₁) * τ₂ := by
          simp only [x', xM, x0, y', z', zM, z0, mul_assoc]
      _ = τ₂ * (τ₁ * permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) * τ₁) * τ₂ := by
          simp only [← permSum_mul]
      _ = 1 := by
          rw [hxyz₁, hxyz₂, permSum_one, mul_one]
          simp only [τ₁, τ₂, swap_mul_self, mul_one]
  -- Cycle type of y'
  have hfy' : fullCycleType y' = B₁ + B₂ := by
    rw [show y' = permSum y₁ y₂ from rfl, permSum_fullCycleType, hfy₁, hfy₂]
  -- Cycle type of x' (2-step left swap merge)
  have hx0_nu : ¬ x0.SameCycle eu₁ eu₂ := permSum_not_sameCycle_lr x₁ x₂ u₁ u₂
  have hx0_nv1_u1 : ¬ x0.SameCycle eu₁ ev₁ := fun h => hnx₁ ((permSum_sameCycle_inl x₁ x₂ u₁ v₁).mp h)
  have hx0_nv1_u2 : ¬ x0.SameCycle eu₂ ev₁ := fun h => permSum_not_sameCycle_lr x₁ x₂ v₁ u₂ h.symm
  have hx0_nv2_u1 : ¬ x0.SameCycle eu₁ ev₂ := permSum_not_sameCycle_lr x₁ x₂ u₁ v₂
  have hx0_nv2_u2 : ¬ x0.SameCycle eu₂ ev₂ := fun h => hnx₂ ((permSum_sameCycle_inr x₁ x₂ u₂ v₂).mp h)
  have hxM_nv : ¬ xM.SameCycle ev₁ ev₂ := by
    rw [sameCycle_swap_mul_other x0 hx0_nv1_u1 hx0_nv1_u2]
    exact permSum_not_sameCycle_lr x₁ x₂ v₁ v₂
  have hxM_ov1 : oL xM ev₁ = a₂ := by
    rw [oL_swap_mul_other x0 hx0_nv1_u1 hx0_nv1_u2, permSum_oL_inl, hxv₁]
  have hxM_ov2 : oL xM ev₂ = b₂ := by
    rw [oL_swap_mul_other x0 hx0_nv2_u1 hx0_nv2_u2, permSum_oL_inr, hxv₂]
  have hfx' : fullCycleType x' = (a₁ + b₁) ::ₘ (a₂ + b₂) ::ₘ (a₁' + a₂') := by
    have hm1 := fullCycleType_swap_mul x0 hx0_nu
    rw [show x0 = permSum x₁ x₂ from rfl, permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr,
      hfx₁, hfx₂, hxu₁, hxu₂] at hm1
    have hfxM : fullCycleType xM = (a₁ + b₁) ::ₘ a₂ ::ₘ b₂ ::ₘ (a₁' + a₂') := by
      have hc : fullCycleType xM + ({a₁} + {b₁}) =
          ((a₁ + b₁) ::ₘ a₂ ::ₘ b₂ ::ₘ (a₁' + a₂')) + ({a₁} + {b₁}) := by
        calc fullCycleType xM + ({a₁} + {b₁})
            = fullCycleType xM + {a₁, b₁} := rfl
          _ = (a₁ ::ₘ a₂ ::ₘ a₁') + (b₁ ::ₘ b₂ ::ₘ a₂') + {a₁ + b₁} := hm1
          _ = ((a₁ + b₁) ::ₘ a₂ ::ₘ b₂ ::ₘ (a₁' + a₂')) + ({a₁} + {b₁}) := by
            simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel hc
    have hm2 := fullCycleType_swap_mul xM hxM_nv
    rw [hfxM, hxM_ov1, hxM_ov2] at hm2
    have hc2 : fullCycleType x' + ({a₂} + {b₂}) =
        ((a₁ + b₁) ::ₘ (a₂ + b₂) ::ₘ (a₁' + a₂')) + ({a₂} + {b₂}) := by
      calc fullCycleType x' + ({a₂} + {b₂})
          = fullCycleType x' + {a₂, b₂} := rfl
        _ = ((a₁ + b₁) ::ₘ a₂ ::ₘ b₂ ::ₘ (a₁' + a₂')) + {a₂ + b₂} := hm2
        _ = ((a₁ + b₁) ::ₘ (a₂ + b₂) ::ₘ (a₁' + a₂')) + ({a₂} + {b₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc2
  -- Cycle type of z' (2-step right swap merge)
  have hz0_nu : ¬ z0.SameCycle eu₁ eu₂ := permSum_not_sameCycle_lr z₁ z₂ u₁ u₂
  have hz0_nv1_u1 : ¬ z0.SameCycle eu₁ ev₁ := fun h => hnz₁ ((permSum_sameCycle_inl z₁ z₂ u₁ v₁).mp h)
  have hz0_nv1_u2 : ¬ z0.SameCycle eu₂ ev₁ := fun h => permSum_not_sameCycle_lr z₁ z₂ v₁ u₂ h.symm
  have hz0_nv2_u1 : ¬ z0.SameCycle eu₁ ev₂ := permSum_not_sameCycle_lr z₁ z₂ u₁ v₂
  have hz0_nv2_u2 : ¬ z0.SameCycle eu₂ ev₂ := fun h => hnz₂ ((permSum_sameCycle_inr z₁ z₂ u₂ v₂).mp h)
  have hzM_nv : ¬ zM.SameCycle ev₁ ev₂ := by
    rw [sameCycle_mul_swap_other z0 hz0_nv1_u1 hz0_nv1_u2]
    exact permSum_not_sameCycle_lr z₁ z₂ v₁ v₂
  have hzM_ov1 : oL zM ev₁ = k₂ := by
    rw [oL_mul_swap_other z0 hz0_nv1_u1 hz0_nv1_u2, permSum_oL_inl, hzv₁]
  have hzM_ov2 : oL zM ev₂ = l₂ := by
    rw [oL_mul_swap_other z0 hz0_nv2_u1 hz0_nv2_u2, permSum_oL_inr, hzv₂]
  have hfz' : fullCycleType z' = (k₁ + l₁) ::ₘ (k₂ + l₂) ::ₘ (c₁' + c₂') := by
    have hm1 := fullCycleType_mul_swap z0 hz0_nu
    rw [show z0 = permSum z₁ z₂ from rfl, permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr,
      hfz₁, hfz₂, hzu₁, hzu₂] at hm1
    have hfzM : fullCycleType zM = (k₁ + l₁) ::ₘ k₂ ::ₘ l₂ ::ₘ (c₁' + c₂') := by
      have hc : fullCycleType zM + ({k₁} + {l₁}) =
          ((k₁ + l₁) ::ₘ k₂ ::ₘ l₂ ::ₘ (c₁' + c₂')) + ({k₁} + {l₁}) := by
        calc fullCycleType zM + ({k₁} + {l₁})
            = fullCycleType zM + {k₁, l₁} := rfl
          _ = (k₁ ::ₘ k₂ ::ₘ c₁') + (l₁ ::ₘ l₂ ::ₘ c₂') + {k₁ + l₁} := hm1
          _ = ((k₁ + l₁) ::ₘ k₂ ::ₘ l₂ ::ₘ (c₁' + c₂')) + ({k₁} + {l₁}) := by
            simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel hc
    have hm2 := fullCycleType_mul_swap zM hzM_nv
    rw [hfzM, hzM_ov1, hzM_ov2] at hm2
    have hc2 : fullCycleType z' + ({k₂} + {l₂}) =
        ((k₁ + l₁) ::ₘ (k₂ + l₂) ::ₘ (c₁' + c₂')) + ({k₂} + {l₂}) := by
      calc fullCycleType z' + ({k₂} + {l₂})
          = fullCycleType z' + {k₂, l₂} := rfl
        _ = ((k₁ + l₁) ::ₘ k₂ ::ₘ l₂ ::ₘ (c₁' + c₂')) + {k₂ + l₂} := hm2
        _ = ((k₁ + l₁) ::ₘ (k₂ + l₂) ::ₘ (c₁' + c₂')) + ({k₂} + {l₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc2
  -- Unconditional transitivity of ⟨x', y'⟩:
  -- Every x0-cycle is contained in a single x'-cycle, and eu₁, eu₂ lie in the same x'-cycle!
  have htr' : Transitive x' y' z' := by
    let G := Subgroup.closure ({x', y', z'} : Set (Perm (Fin (d₁ + d₂))))
    have hx'_mem : x' ∈ G := Subgroup.subset_closure (by simp)
    have hy'_mem : y' ∈ G := Subgroup.subset_closure (by simp)
    have hreach_x' : ∀ a b, x'.SameCycle a b → ∃ g ∈ G, g a = b := by
      rintro a b ⟨n, rfl⟩
      exact ⟨x' ^ n, Subgroup.zpow_mem G hx'_mem n, rfl⟩
    have hx0_to_x' : ∀ a b, x0.SameCycle a b → x'.SameCycle a b := by
      intro a b hab
      have hx0_to_xM : ∀ p q, x0.SameCycle p q → xM.SameCycle p q := by
        intro p q hpq
        by_cases h1 : x0.SameCycle eu₁ p
        · exact ((sameCycle_swap_mul x0 hx0_nu p).mpr (Or.inl h1)).symm.trans
            ((sameCycle_swap_mul x0 hx0_nu q).mpr (Or.inl (h1.trans hpq)))
        · by_cases h2 : x0.SameCycle eu₂ p
          · exact ((sameCycle_swap_mul x0 hx0_nu p).mpr (Or.inr h2)).symm.trans
              ((sameCycle_swap_mul x0 hx0_nu q).mpr (Or.inr (h2.trans hpq)))
          · exact (sameCycle_swap_mul_other x0 h1 h2).mpr hpq
      have hM : xM.SameCycle a b := hx0_to_xM a b hab
      by_cases h1 : xM.SameCycle ev₁ a
      · exact ((sameCycle_swap_mul xM hxM_nv a).mpr (Or.inl h1)).symm.trans
          ((sameCycle_swap_mul xM hxM_nv b).mpr (Or.inl (h1.trans hM)))
      · by_cases h2 : xM.SameCycle ev₂ a
        · exact ((sameCycle_swap_mul xM hxM_nv a).mpr (Or.inr h2)).symm.trans
            ((sameCycle_swap_mul xM hxM_nv b).mpr (Or.inr (h2.trans hM)))
        · exact (sameCycle_swap_mul_other xM h1 h2).mpr hM
    have hbridge : x'.SameCycle eu₁ eu₂ := by
      have hM : xM.SameCycle eu₁ eu₂ := (sameCycle_swap_mul x0 hx0_nu eu₂).mpr (Or.inr (SameCycle.refl _ _))
      have hne1 : ¬ xM.SameCycle ev₁ eu₁ := by
        intro h; have h1 := (sameCycle_swap_mul_other x0 hx0_nv1_u1 hx0_nv1_u2).mp h
        exact hx0_nv1_u1 h1.symm
      have hne2 : ¬ xM.SameCycle ev₂ eu₁ := by
        intro h; have h1 := (sameCycle_swap_mul_other x0 hx0_nv2_u1 hx0_nv2_u2).mp h
        exact hx0_nv2_u1 h1.symm
      exact (sameCycle_swap_mul_other xM hne1 hne2).mpr hM
    -- Every inl a is G-connected to eu₁, and every inr b is G-connected to eu₂
    have hleft : ∀ a : Fin d₁, ∃ g ∈ G, g eu₁ = finSumFinEquiv (Sum.inl a) := by
      have hsub1 : ∀ g₁ ∈ Subgroup.closure ({x₁, y₁} : Set (Perm (Fin d₁))),
          ∀ a : Fin d₁, ∃ g ∈ G, g (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl (g₁ a)) := by
        intro g₁ hg₁
        refine Subgroup.closure_induction (p := fun g₁ _ =>
            ∀ a : Fin d₁, ∃ g ∈ G, g (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl (g₁ a)))
          ?_ ?_ ?_ ?_ hg₁
        · intro s hs a
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
          rcases hs with h | h
          · rw [h]
            exact hreach_x' _ _ (hx0_to_x' _ _ ((permSum_sameCycle_inl x₁ x₂ a (x₁ a)).mpr ⟨1, by simp⟩))
          · rw [h]
            exact ⟨y', hy'_mem, permSum_inl y₁ y₂ a⟩
        · intro a; exact ⟨1, Subgroup.one_mem G, rfl⟩
        · intro f₁ f₂ _ _ ih1 ih2 a
          rcases ih2 a with ⟨g2, hg2, h2⟩
          rcases ih1 (f₂ a) with ⟨g1, hg1, h1⟩
          exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, h2, h1, Perm.mul_apply]⟩
        · intro f₁ _ ih a
          rcases ih (f₁⁻¹ a) with ⟨g, hg, h1⟩
          refine ⟨g⁻¹, Subgroup.inv_mem G hg, ?_⟩
          rw [perm_apply_inv] at h1
          exact (g.symm_apply_eq).mpr h1.symm
      intro a
      rw [transitive_iff_xy hxyz₁] at htr₁
      rcases htr₁ u₁ a with ⟨g₁, hg₁, ha⟩
      rcases hsub1 g₁ hg₁ u₁ with ⟨g, hg, hga⟩
      exact ⟨g, hg, by rw [← ha]; exact hga⟩
    have hright : ∀ b : Fin d₂, ∃ g ∈ G, g eu₂ = finSumFinEquiv (Sum.inr b) := by
      have hsub2 : ∀ g₂ ∈ Subgroup.closure ({x₂, y₂} : Set (Perm (Fin d₂))),
          ∀ b : Fin d₂, ∃ g ∈ G, g (finSumFinEquiv (Sum.inr b)) = finSumFinEquiv (Sum.inr (g₂ b)) := by
        intro g₂ hg₂
        refine Subgroup.closure_induction (p := fun g₂ _ =>
            ∀ b : Fin d₂, ∃ g ∈ G, g (finSumFinEquiv (Sum.inr b)) = finSumFinEquiv (Sum.inr (g₂ b)))
          ?_ ?_ ?_ ?_ hg₂
        · intro s hs b
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
          rcases hs with h | h
          · rw [h]
            exact hreach_x' _ _ (hx0_to_x' _ _ ((permSum_sameCycle_inr x₁ x₂ b (x₂ b)).mpr ⟨1, by simp⟩))
          · rw [h]
            exact ⟨y', hy'_mem, permSum_inr y₁ y₂ b⟩
        · intro b; exact ⟨1, Subgroup.one_mem G, rfl⟩
        · intro f₁ f₂ _ _ ih1 ih2 b
          rcases ih2 b with ⟨g2, hg2, h2⟩
          rcases ih1 (f₂ b) with ⟨g1, hg1, h1⟩
          exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, h2, h1, Perm.mul_apply]⟩
        · intro f₁ _ ih b
          rcases ih (f₁⁻¹ b) with ⟨g, hg, h1⟩
          refine ⟨g⁻¹, Subgroup.inv_mem G hg, ?_⟩
          rw [perm_apply_inv] at h1
          exact (g.symm_apply_eq).mpr h1.symm
      intro b
      rw [transitive_iff_xy hxyz₂] at htr₂
      rcases htr₂ u₂ b with ⟨g₂, hg₂, hb⟩
      rcases hsub2 g₂ hg₂ u₂ with ⟨g, hg, hgb⟩
      exact ⟨g, hg, by rw [← hb]; exact hgb⟩
    have hall : ∀ w : Fin (d₁ + d₂), ∃ g ∈ G, g eu₁ = w := by
      intro w
      rcases finSumFinEquiv.surjective w with ⟨s, rfl⟩
      rcases s with a | b
      · exact hleft a
      · rcases hreach_x' eu₁ eu₂ hbridge with ⟨gb, hgb, hbeq⟩
        rcases hright b with ⟨gr, hgr, hreq⟩
        exact ⟨gr * gb, Subgroup.mul_mem G hgr hgb, by simp [hbeq, hreq]⟩
    intro i j
    rcases hall i with ⟨gi, hgi, hi⟩
    rcases hall j with ⟨gj, hgj, hj⟩
    refine ⟨gj * gi⁻¹, Subgroup.mul_mem G hgj (Subgroup.inv_mem G hgi), ?_⟩
    have hgi_inv : gi⁻¹ i = eu₁ := (gi.symm_apply_eq).mpr hi.symm
    rw [Perm.mul_apply, hgi_inv, hj]
  exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

/-! ### Section 2: `HasTwoDarts` Builders and Unified `HasC2Leaves` (`C2_OK`) Engine -/

/-- In any transitive `(x, y, z)` where `x` has unique non-trivial cycle `p₁ ≥ 2`,
    every `z`-cycle contains a dart on the `p₁`-cycle of `x`. -/

private lemma exists_dart_oL_p1_on_z {d p₁ : ℕ} {x y z : Perm (Fin d)}
    (hp₁ : 2 ≤ p₁) (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = p₁ ::ₘ Multiset.replicate (d - p₁) 1) (v₀ : Fin d) :
    ∃ e : Fin d, z.SameCycle v₀ e ∧ oL x e = p₁ := by
  by_contra hnone
  push Not at hnone
  have hfix : ∀ e : Fin d, z.SameCycle v₀ e → x e = e := by
    intro e he
    have hm : oL x e ∈ fullCycleType x := oL_mem_fullCycleType x e
    rw [hfx] at hm
    rcases Multiset.mem_cons.mp hm with heq | hrep
    · exact absurd heq (hnone e he)
    · exact (oL_eq_one_iff x e).mp (Multiset.eq_of_mem_replicate hrep)
  have hclosed : ∀ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))),
      ∀ e : Fin d, z.SameCycle v₀ e → z.SameCycle v₀ (g e) := by
    intro g hg
    refine Subgroup.closure_induction (p := fun g _ => ∀ e, z.SameCycle v₀ e → z.SameCycle v₀ (g e))
      ?_ ?_ ?_ ?_ hg
    · intro s hs e he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with h | h | h
      · rw [h, hfix e he]; exact he
      · rw [h]
        have hyz : y e = z⁻¹ e := by
          have h1 : x (y e) = z⁻¹ e := by
            have := congrArg (fun f : Perm (Fin d) => f e) (eq_inv_of_mul_eq_one_left hxyz)
            simpa [Perm.mul_apply] using this
          have hze : z.SameCycle v₀ (z⁻¹ e) := he.trans ⟨-1, rfl⟩
          have hfixz : x (z⁻¹ e) = z⁻¹ e := hfix _ hze
          exact x.injective (h1.trans hfixz.symm)
        rw [hyz]; exact he.trans ⟨-1, rfl⟩
      · rw [h]; exact he.trans ⟨1, by simp⟩
    · intro e he; exact he
    · intro g₁ g₂ _ _ ih1 ih2 e he; exact ih1 _ (ih2 e he)
    · intro g₁ _ ih e he
      -- finite set orbSet z v₀ is mapped into itself by g₁, hence bijectively
      have hinj : Function.Injective (fun a : orbSet z v₀ =>
          (⟨g₁ a.1, mem_orbSet.mpr (ih a.1 (mem_orbSet.mp a.2))⟩ : orbSet z v₀)) := by
        intro a b hab; exact Subtype.ext (g₁.injective (congrArg Subtype.val hab))
      have hsurj := Finite.injective_iff_surjective.mp hinj
      rcases hsurj ⟨e, mem_orbSet.mpr he⟩ with ⟨⟨a, ha⟩, hga⟩
      have hae : g₁ a = e := congrArg Subtype.val hga
      rw [show g₁⁻¹ e = a from (g₁.symm_apply_eq).mpr hae.symm]
      exact mem_orbSet.mp ha
  have hall : ∀ e : Fin d, x e = e := by
    intro e
    rcases htr v₀ e with ⟨g, hg, rfl⟩
    exact hfix _ (hclosed g hg v₀ (SameCycle.refl z v₀))
  have hp_mem : p₁ ∈ fullCycleType x := by rw [hfx]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hp_mem with ⟨u, hu⟩
  have h1 : oL x u = 1 := (oL_eq_one_iff x u).mpr (hall u)
  omega

/-- Build `HasTwoDarts` `(p₁, 1)` on `(K₁, K₂)` from `HasEdgeAt` on `Fin (d - 1)` via 1 `lift_opA`. -/
private lemma hasTwoDarts_r1_f_1 {d p₁ w K₁ K₂ : ℕ} {br cr : Multiset ℕ}
    (hp₁ : 2 ≤ p₁) (hpd : p₁ + 1 ≤ d) (hw : 2 ≤ w) (hK₂ : 2 ≤ K₂)
    (he : HasEdgeAt (d - 1) (p₁ ::ₘ Multiset.replicate (d - 1 - p₁) 1)
      ((w - 1) ::ₘ br) ((K₂ - 1) ::ₘ K₁ ::ₘ cr) (w - 1) (K₂ - 1)) :
    HasTwoDarts d (p₁ ::ₘ 1 ::ₘ Multiset.replicate (d - 1 - p₁) 1)
      (w ::ₘ br) (K₁ ::ₘ K₂ ::ₘ cr) p₁ 1 K₁ K₂ := by
  rcases he with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  rcases exists_other_elem_of_fullCycleType z u (by rw [hzu]; exact hfz) with ⟨v₀, hnuv₀, hv₀⟩
  rcases exists_dart_oL_p1_on_z hp₁ hxyz htr hfx v₀ with ⟨e, hze, hxe⟩
  have hnue : ¬ z.SameCycle u e := fun h => hnuv₀ (h.trans hze.symm)
  have hoLze : oL z e = K₁ := by rw [← oL_of_sameCycle hze, hv₀]
  have heu : e ≠ u := fun h => hnue (h ▸ SameCycle.refl z u)
  rcases lift_opA hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, _, hz_other, hz_same⟩
  let t := swap u.succ (0 : Fin (d - 1 + 1))
  let x1 := t * ext0 x * t
  let y1 := t * ext0 y
  let z1 := ext0 z * t
  have hd_eq : d - 1 + 1 = d := by omega
  have hfx1' : fullCycleType x1 = p₁ ::ₘ 1 ::ₘ Multiset.replicate (d - 1 - p₁) 1 := by
    rw [hfx1, hfx]; simp only [← Multiset.singleton_add]; abel
  have hfy1' : fullCycleType y1 = w ::ₘ br := by
    rw [hyu, hfy] at hfy1
    have h2 : fullCycleType y1 + {w - 1} = (w ::ₘ br) + {w - 1} := by
      rw [hfy1, show w - 1 + 1 = w by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz1' : fullCycleType z1 = K₁ ::ₘ K₂ ::ₘ cr := by
    rw [hzu, hfz] at hfz1
    have h2 : fullCycleType z1 + {K₂ - 1} = (K₁ ::ₘ K₂ ::ₘ cr) + {K₂ - 1} := by
      rw [hfz1, show K₂ - 1 + 1 = K₂ by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hx1_u : oL x1 u.succ = 1 := (oL_eq_one_iff x1 u.succ).mpr (by
    simp only [x1, t, Perm.mul_apply, swap_apply_left, ext0_zero, swap_apply_right])
  have hx1_e : oL x1 e.succ = p₁ := by
    have hte : t e.succ = e.succ := swap_apply_of_ne_of_ne (fun h => heu (Fin.succ_injective _ h)) (Fin.succ_ne_zero _)
    have ht_inv : t⁻¹ = t := swap_inv _ _
    have ht_invol : ∀ y, t (t y) = y := fun y => by rw [← Perm.mul_apply]; simp [t]
    have hconj : x1 = t * ext0 x * t⁻¹ := by rw [ht_inv]
    have hsc_eq : ∀ a : Fin (d - 1 + 1), x1.SameCycle e.succ a ↔ (ext0 x).SameCycle e.succ (t a) := by
      intro a
      rw [hconj]
      constructor
      · rintro ⟨n, rfl⟩
        refine ⟨n, ?_⟩
        rw [conj_zpow, Perm.mul_apply, Perm.mul_apply, ht_inv, hte, ht_invol]
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        rw [conj_zpow, Perm.mul_apply, Perm.mul_apply, ht_inv, hte, hn, ht_invol]
    have hcard : oL x1 e.succ = oL (ext0 x) e.succ := by
      unfold oL
      rw [← Finset.card_image_of_injective (orbSet x1 e.succ) t.injective]
      congr 1; ext a
      simp only [Finset.mem_image, mem_orbSet]
      constructor
      · rintro ⟨b, hb, rfl⟩; exact (hsc_eq b).mp hb
      · intro ha; exact ⟨t a, (hsc_eq (t a)).mpr (by rw [ht_invol]; exact ha), ht_invol a⟩
    rw [hcard, ext0_oL_succ, hxe]
  have hnx1 : ¬ x1.SameCycle e.succ u.succ := fun h => by
    have := oL_of_sameCycle h; omega
  have hzu1 : oL z1 u.succ = K₂ := by
    have h1 : oL z1 u.succ = oL z u + 1 := (hz_same u (SameCycle.refl z u)).1
    rw [h1, hzu]; omega
  have hze1 : oL z1 e.succ = K₁ := by
    rw [(hz_other e hnue).1, hoLze]
  have hnz1 : ¬ z1.SameCycle e.succ u.succ := fun h => (hz_other e hnue).2 h.symm
  exact hasTwoDarts_cast hd_eq ⟨x1, y1, z1, e.succ, u.succ, hxyz1, htr1, hfx1', hfy1', hfz1',
    hx1_e, hx1_u, hnx1, hze1, hzu1, hnz1⟩

/-- Build `HasTwoDarts` `(1, 1)` on `(K₁, K₂)` with `B = W₁ ::ₘ 1^u₁` from `HasR1` / `HasMultiTree`
    on `Fin (d - 2)` via two `lift_opA` applications. -/

private lemma hasTwoDarts_r1_1_1 {d W₁ K₁ K₂ : ℕ} {a_rem cr : Multiset ℕ}
    (hW₁ : 4 ≤ W₁) (hWd : W₁ ≤ d) (hK₁ : 2 ≤ K₁) (hK₂ : 2 ≤ K₂)
    (hm : ∃ x y z : Perm (Fin (d - 2)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = a_rem ∧
      fullCycleType y = (W₁ - 2) ::ₘ Multiset.replicate (d - W₁) 1 ∧
      fullCycleType z = (K₁ - 1) ::ₘ (K₂ - 1) ::ₘ cr) :
    HasTwoDarts d (1 ::ₘ 1 ::ₘ a_rem) (W₁ ::ₘ Multiset.replicate (d - W₁) 1) (K₁ ::ₘ K₂ ::ₘ cr) 1 1 K₁ K₂ := by
  rcases hm with ⟨x0, y0, z0, hxyz0, htr0, hfx0, hfy0, hfz0⟩
  have hK1_mem : K₁ - 1 ∈ fullCycleType z0 := by rw [hfz0]; simp
  rcases exists_mem_oL_of_mem_fullCycleType hK1_mem with ⟨v₁0, hv₁0⟩
  have hinv0_xyz : y0⁻¹ * x0⁻¹ * z0⁻¹ = 1 := by
    calc y0⁻¹ * x0⁻¹ * z0⁻¹ = (z0 * (x0 * y0))⁻¹ := by group
      _ = (z0 * (x0 * y0 * z0) * z0⁻¹)⁻¹ := by group
      _ = 1 := by rw [hxyz0]; group
  have hinv0_tr : Transitive y0⁻¹ x0⁻¹ z0⁻¹ := by
    have hsub : Subgroup.closure ({x0, y0, z0} : Set (Perm (Fin (d - 2)))) ≤
        Subgroup.closure ({y0⁻¹, x0⁻¹, z0⁻¹} : Set (Perm (Fin (d - 2)))) := by
      rw [Subgroup.closure_le]; intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({y0⁻¹, g⁻¹, z0⁻¹} : Set (Perm (Fin (d - 2))))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({g⁻¹, x0⁻¹, z0⁻¹} : Set (Perm (Fin (d - 2))))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({y0⁻¹, x0⁻¹, g⁻¹} : Set (Perm (Fin (d - 2))))))
    intro i j; rcases htr0 i j with ⟨g, hg, hij⟩; exact ⟨g, hsub hg, hij⟩
  have hfy0_inv : fullCycleType y0⁻¹ = (W₁ - 2) ::ₘ Multiset.replicate (d - 2 - (W₁ - 2)) 1 := by
    rw [fullCycleType_inv, hfy0, show d - 2 - (W₁ - 2) = d - W₁ by omega]
  rcases exists_dart_oL_p1_on_z (by omega : 2 ≤ W₁ - 2) hinv0_xyz hinv0_tr hfy0_inv v₁0 with
    ⟨u₁, hzu₁_inv, hyu₁_inv⟩
  have hzu₁_sc : z0.SameCycle v₁0 u₁ := (sameCycle_inv_iff z0 v₁0 u₁).mp hzu₁_inv
  have hyu₁ : oL y0 u₁ = W₁ - 2 := by rwa [oL_inv] at hyu₁_inv
  have hzu₁ : oL z0 u₁ = K₁ - 1 := by rw [← oL_of_sameCycle hzu₁_sc, hv₁0]
  rcases lift_opA hxyz0 htr0 u₁ with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, _, _, hz1_same⟩
  let t₁ := swap u₁.succ (0 : Fin (d - 2 + 1))
  let x1 := t₁ * ext0 x0 * t₁
  let y1 := t₁ * ext0 y0
  let z1 := ext0 z0 * t₁
  have hfx1' : fullCycleType x1 = 1 ::ₘ a_rem := by
    rw [hfx1, hfx0]; simp only [← Multiset.singleton_add]; abel
  have hfy1' : fullCycleType y1 = (W₁ - 1) ::ₘ Multiset.replicate (d - W₁) 1 := by
    rw [hyu₁, hfy0] at hfy1
    have h2 : fullCycleType y1 + {W₁ - 2} = ((W₁ - 1) ::ₘ Multiset.replicate (d - W₁) 1) + {W₁ - 2} := by
      rw [hfy1, show W₁ - 2 + 1 = W₁ - 1 by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz1' : fullCycleType z1 = K₁ ::ₘ (K₂ - 1) ::ₘ cr := by
    rw [hzu₁, hfz0] at hfz1
    have h2 : fullCycleType z1 + {K₁ - 1} = (K₁ ::ₘ (K₂ - 1) ::ₘ cr) + {K₁ - 1} := by
      rw [hfz1, show K₁ - 1 + 1 = K₁ by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hx1_u1 : x1 u₁.succ = u₁.succ := by
    simp only [x1, t₁, Perm.mul_apply, swap_apply_left, ext0_zero, swap_apply_right]
  have hzu1_len : oL z1 u₁.succ = K₁ := by
    have h1 : oL z1 u₁.succ = oL z0 u₁ + 1 := (hz1_same u₁ (SameCycle.refl z0 u₁)).1
    rw [h1, hzu₁]; omega
  rcases exists_other_elem_of_fullCycleType z1 u₁.succ (by rw [hzu1_len]; exact hfz1') with
    ⟨v₂0, hnu1v20, hv₂0⟩
  have hinv1_xyz : y1⁻¹ * x1⁻¹ * z1⁻¹ = 1 := by
    calc y1⁻¹ * x1⁻¹ * z1⁻¹ = (z1 * (x1 * y1))⁻¹ := by group
      _ = (z1 * (x1 * y1 * z1) * z1⁻¹)⁻¹ := by group
      _ = 1 := by rw [hxyz1]; group
  have hinv1_tr : Transitive y1⁻¹ x1⁻¹ z1⁻¹ := by
    have hsub : Subgroup.closure ({x1, y1, z1} : Set (Perm (Fin (d - 2 + 1)))) ≤
        Subgroup.closure ({y1⁻¹, x1⁻¹, z1⁻¹} : Set (Perm (Fin (d - 2 + 1)))) := by
      rw [Subgroup.closure_le]; intro g hg
      have hgi : g⁻¹ ∈ ({y1⁻¹, x1⁻¹, z1⁻¹} : Set (Perm (Fin (d - 2 + 1)))) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢
        rcases hg with h | h | h <;> simp [h]
      simpa using Subgroup.inv_mem _ (Subgroup.subset_closure hgi)
    intro i j; rcases htr1 i j with ⟨g, hg, hij⟩; exact ⟨g, hsub hg, hij⟩
  have hfy1_inv : fullCycleType y1⁻¹ = (W₁ - 1) ::ₘ Multiset.replicate (d - 2 + 1 - (W₁ - 1)) 1 := by
    rw [fullCycleType_inv, hfy1', show d - 2 + 1 - (W₁ - 1) = d - W₁ by omega]
  rcases exists_dart_oL_p1_on_z (by omega : 2 ≤ W₁ - 1) hinv1_xyz hinv1_tr hfy1_inv v₂0 with
    ⟨u₂, hzu₂_inv, hyu₂_inv⟩
  have hzu₂_sc : z1.SameCycle v₂0 u₂ := (sameCycle_inv_iff z1 v₂0 u₂).mp hzu₂_inv
  have hyu₂ : oL y1 u₂ = W₁ - 1 := by rwa [oL_inv] at hyu₂_inv
  have hzu₂ : oL z1 u₂ = K₂ - 1 := by rw [← oL_of_sameCycle hzu₂_sc, hv₂0]
  have hnu12 : ¬ z1.SameCycle u₂ u₁.succ := fun h => hnu1v20 (h.symm.trans hzu₂_sc.symm)
  have hu12_ne : u₁.succ ≠ u₂ := fun h => hnu12 (h ▸ SameCycle.refl z1 u₂)
  -- Apply second lift_opA at u₂ -> u₁.succ.succ (oL x2 = 1, oL z2 = K₁) and u₂.succ (oL x2 = 1, oL z2 = K₂)
  rcases lift_opA hxyz1 htr1 u₂ with ⟨hxyz2, htr2, hfx2, hfy2, hfz2, _, _, hz2_other, hz2_same⟩
  let t₂ := swap u₂.succ (0 : Fin (d - 2 + 1 + 1))
  let x2 := t₂ * ext0 x1 * t₂
  let y2 := t₂ * ext0 y1
  let z2 := ext0 z1 * t₂
  have hd_eq : d - 2 + 1 + 1 = d := by omega
  have hfx2' : fullCycleType x2 = 1 ::ₘ 1 ::ₘ a_rem := by
    rw [hfx2, hfx1']; simp only [← Multiset.singleton_add]; abel
  have hfy2' : fullCycleType y2 = W₁ ::ₘ Multiset.replicate (d - W₁) 1 := by
    rw [hyu₂, hfy1'] at hfy2
    have h2 : fullCycleType y2 + {W₁ - 1} = (W₁ ::ₘ Multiset.replicate (d - W₁) 1) + {W₁ - 1} := by
      rw [hfy2, show W₁ - 1 + 1 = W₁ by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz2' : fullCycleType z2 = K₁ ::ₘ K₂ ::ₘ cr := by
    rw [hzu₂, hfz1'] at hfz2
    have h2 : fullCycleType z2 + {K₂ - 1} = (K₁ ::ₘ K₂ ::ₘ cr) + {K₂ - 1} := by
      rw [hfz2, show K₂ - 1 + 1 = K₂ by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hx2_u2 : x2 u₂.succ = u₂.succ := by
    simp only [x2, t₂, Perm.mul_apply, swap_apply_left, ext0_zero, swap_apply_right]
  have hx2_u1 : x2 u₁.succ.succ = u₁.succ.succ := by
    have hne : u₁.succ.succ ≠ u₂.succ := fun h => hu12_ne (Fin.succ_injective _ h)
    have ht1 : t₂ u₁.succ.succ = u₁.succ.succ := swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero _)
    simp only [x2, Perm.mul_apply, ht1, ext0_succ, hx1_u1]
  have hnx2 : ¬ x2.SameCycle u₁.succ.succ u₂.succ := fun h => by
    have h1 := h.eq_of_left hx2_u1
    exact hu12_ne (Fin.succ_injective _ h1)
  have hzu1_2 : oL z2 u₁.succ.succ = K₁ := by rw [(hz2_other u₁.succ hnu12).1, hzu1_len]
  have hzu2_2 : oL z2 u₂.succ = K₂ := by
    have h1 : oL z2 u₂.succ = oL z1 u₂ + 1 := (hz2_same u₂ (SameCycle.refl z1 u₂)).1
    rw [h1, hzu₂]; omega
  have hnz2 : ¬ z2.SameCycle u₁.succ.succ u₂.succ := fun h => (hz2_other u₁.succ hnu12).2 h.symm
  exact hasTwoDarts_cast hd_eq ⟨x2, y2, z2, u₁.succ.succ, u₂.succ, hxyz2, htr2, hfx2', hfy2', hfz2',
    (oL_eq_one_iff x2 _).mpr hx2_u1, (oL_eq_one_iff x2 _).mpr hx2_u2, hnx2, hzu1_2, hzu2_2, hnz2⟩

/-! ### Section 0: Small Multiset Helpers -/

private lemma multiset_card_erase_eq {α : Type*} [DecidableEq α] {s : Multiset α} {a : α}
    (h : a ∈ s) : (s.erase a).card = s.card - 1 := by
  rw [Multiset.card_erase_of_mem h, Nat.pred_eq_sub_one]

private lemma multiset_count_erase {α : Type*} [DecidableEq α] (a b : α) (s : Multiset α) :
    (s.erase a).count b = if b = a then s.count a - 1 else s.count b := by
  split_ifs with h
  · subst h; exact Multiset.count_erase_self _ _
  · exact Multiset.count_erase_of_ne h s

private lemma multiset_add_sub_cancel_of_le {α : Type*} [DecidableEq α] {s t : Multiset α}
    (h : s ≤ t) : s + (t - s) = t := by
  rw [add_comm]; exact tsub_add_cancel_of_le h

private lemma multiset_sum_le_card_of_le_one {M : Multiset ℕ} (h : ∀ x ∈ M, x ≤ 1) :
    M.sum ≤ M.card := by
  have h1 := list_sum_le_length_mul (L := M.toList) (a := 1) (fun x hx => h x (Multiset.mem_toList.mp hx))
  rw [← Multiset.sum_coe, Multiset.coe_toList, Multiset.length_toList, mul_one] at h1
  exact h1

/-! ### Section 1: Single-Fixed-Point Multi-Tree Builders (`HasOneFixedOn`) -/

/-- A genus-0 multi-tree `(x, y, z)` on `Fin d` with `x = {f, 1^{d-f}}` possessing a dart `u`
    fixed by `x` (`oL x u = 1`) and lying on a `K`-cycle of `z` (`oL z u = K`). -/
private def HasOneFixedOn (d f : ℕ) (B C : Multiset ℕ) (K : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1 ∧
    fullCycleType y = B ∧ fullCycleType z = C ∧
    oL x u = 1 ∧ oL z u = K

private lemma hasOneFixedOn_cast {d d' f f' : ℕ} (hd : d = d') (hf : f = f')
    {B C : Multiset ℕ} {K : ℕ} (h : HasOneFixedOn d f B C K) :
    HasOneFixedOn d' f' B C K := by
  subst hd; subst hf; exact h

/-- Lift a `HasMultiTreeEdgeAt` on `Fin (d - 1)` via one `lift_opA` to get `HasOneFixedOn`. -/
private lemma hasOneFixedOn_of_edgeAt {d f w K : ℕ} {B' C' : Multiset ℕ}
    (hw : 2 ≤ w) (hK : 2 ≤ K) (hf_eq : B'.card + C'.card + 1 = f) (hfd : f + 1 ≤ d)
    (he : HasMultiTreeEdgeAt (d - 1) ((w - 1) ::ₘ B') ((K - 1) ::ₘ C') (w - 1) (K - 1)) :
    HasOneFixedOn d f (w ::ₘ B') (K ::ₘ C') K := by
  rcases he with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have hc : ((w - 1) ::ₘ B').card + ((K - 1) ::ₘ C').card - 1 = f := by
    simp only [Multiset.card_cons]; omega
  rw [hc] at hfx
  rcases lift_opA hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, _, _, hz_same⟩
  let t := swap u.succ (0 : Fin (d - 1 + 1))
  let x1 := t * ext0 x * t
  let y1 := t * ext0 y
  let z1 := ext0 z * t
  have hfx1' : fullCycleType x1 = f ::ₘ Multiset.replicate (d - 1 + 1 - f) 1 := by
    rw [hfx1, hfx]
    have hrep : d - 1 + 1 - f = (d - 1 - f) + 1 := by omega
    rw [hrep, Multiset.replicate_add, Multiset.replicate_one]
    simp only [← Multiset.singleton_add]; abel
  have hfy1' : fullCycleType y1 = w ::ₘ B' := by
    rw [hyu, hfy] at hfy1
    have h2 : fullCycleType y1 + {w - 1} = (w ::ₘ B') + {w - 1} := by
      rw [hfy1, show w - 1 + 1 = w by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz1' : fullCycleType z1 = K ::ₘ C' := by
    rw [hzu, hfz] at hfz1
    have h2 : fullCycleType z1 + {K - 1} = (K ::ₘ C') + {K - 1} := by
      rw [hfz1, show K - 1 + 1 = K by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hxu1 : oL x1 u.succ = 1 := (oL_eq_one_iff x1 u.succ).mpr (by
    simp only [x1, t, Perm.mul_apply, swap_apply_left, ext0_zero, swap_apply_right])
  have hzu1 : oL z1 u.succ = K := by
    have h1 := (hz_same u (SameCycle.refl z u)).1
    rw [hzu] at h1; dsimp only [z1, t]; omega
  have hd_eq : d - 1 + 1 = d := by omega
  exact hasOneFixedOn_cast hd_eq rfl ⟨x1, y1, z1, u.succ, hxyz1, htr1, hfx1', hfy1', hfz1', hxu1, hzu1⟩

/-- Helper: for any non-empty positive multiset `M`, `M.gcd * M.card ≤ M.sum`. -/
private lemma multiset_gcd_mul_card_le_sum (M : Multiset ℕ) (hpos : ∀ x ∈ M, 0 < x) :
    M.gcd * M.card ≤ M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha_pos : 0 < a := hpos a (Multiset.mem_cons_self _ _)
    have hs_pos : ∀ x ∈ s, 0 < x := fun x hx => hpos x (Multiset.mem_cons_of_mem hx)
    have hga : (a ::ₘ s).gcd ≤ a := Nat.le_of_dvd ha_pos (Multiset.gcd_dvd (Multiset.mem_cons_self _ _))
    have h1 : (a ::ₘ s).gcd * s.card ≤ s.gcd * s.card := by
      by_cases hs0 : s = 0
      · subst hs0; simp
      · rcases Multiset.exists_mem_of_ne_zero hs0 with ⟨b, hb⟩
        have hg_pos : 0 < s.gcd := by
          by_contra h0
          have hg0 : s.gcd = 0 := by omega
          have := Multiset.gcd_dvd hb
          rw [hg0, zero_dvd_iff] at this
          have := hs_pos b hb; omega
        have hgs : (a ::ₘ s).gcd ≤ s.gcd := Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr fun x hx =>
          Multiset.gcd_dvd (Multiset.mem_cons_of_mem hx))
        exact Nat.mul_le_mul_right _ hgs
    have h2 := ih hs_pos
    rw [Multiset.card_cons, Multiset.sum_cons, Nat.mul_succ]
    omega

/-- Explicit `Fin d` star map (`x = 1`, `y = finRotate d`, `z = (finRotate d)⁻¹`). -/
private lemma hasOneFixedOn_star_singleton {d : ℕ} (hd : 2 ≤ d) :
    HasOneFixedOn d 1 {d} {d} d := by
  have : NeZero d := ⟨by omega⟩
  let e0 : Fin d := ⟨0, by omega⟩
  let y : Perm (Fin d) := finRotate d
  let z : Perm (Fin d) := y⁻¹
  have hy_pow : ∀ k : ℕ, (y ^ k) e0 = ⟨k % d, Nat.mod_lt k (by omega)⟩ := by
    intro k
    induction k with
    | zero => exact Fin.ext (by simp [e0])
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih]
      change finRotate d ⟨k % d, Nat.mod_lt k (by omega)⟩ = ⟨(k + 1) % d, Nat.mod_lt _ (by omega)⟩
      have h1val : (1 : Fin d).val = 1 := by
        rw [Fin.val_one' d, Nat.mod_eq_of_lt (by omega : 1 < d)]
      apply Fin.ext
      rw [finRotate_apply, Fin.val_add, h1val, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hy_sc : ∀ i : Fin d, y.SameCycle e0 i := fun i =>
    ⟨(i.val : ℤ), by rw [zpow_natCast, hy_pow]; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
  have htr : Transitive (1 : Perm (Fin d)) y z := by
    intro i j
    have hy_mem : y ∈ Subgroup.closure ({(1 : Perm (Fin d)), y, z} : Set (Perm (Fin d))) :=
      Subgroup.subset_closure (by simp)
    have hgi : (y ^ i.val) e0 = i := by rw [hy_pow]; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have hgj : (y ^ j.val) e0 = j := by rw [hy_pow]; exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
    refine ⟨y ^ j.val * (y ^ i.val)⁻¹,
      Subgroup.mul_mem _ (Subgroup.pow_mem _ hy_mem _) (Subgroup.inv_mem _ (Subgroup.pow_mem _ hy_mem _)), ?_⟩
    have hinv : (y ^ i.val)⁻¹ i = e0 := by
      calc (y ^ i.val)⁻¹ i = (y ^ i.val)⁻¹ ((y ^ i.val) e0) := congrArg _ hgi.symm
        _ = e0 := perm_inv_apply _ e0
    rw [Perm.mul_apply, hinv, hgj]
  have hy_oL : oL y e0 = d := by
    have horb : orbSet y e0 = Finset.univ := by ext i; simp [mem_orbSet, hy_sc i]
    rw [oL, horb, Finset.card_univ, Fintype.card_fin]
  have hfy : fullCycleType y = {d} := by
    have hne : y e0 ≠ e0 := by
      have h1 := hy_pow 1; rw [pow_one] at h1; rw [h1]
      intro h; have := congrArg Fin.val h; dsimp [e0] at this
      rw [Nat.mod_eq_of_lt (by omega : 1 < d)] at this; omega
    have hcyc : y.IsCycle := ⟨e0, hne, fun i _ => hy_sc i⟩
    have hct : y.cycleType = {d} := by
      rw [hcyc.cycleType]
      have hsup : y.support = orbSet y e0 := by
        rw [orbSet_eq_support_cycleOf hne, hcyc.cycleOf_eq hne]
      rw [hsup]; exact congrArg (fun n => ({n} : Multiset ℕ)) hy_oL
    rw [fullCycleType, hct, Multiset.sum_singleton, Nat.sub_self, Multiset.replicate_zero, add_zero]
  have hfx : fullCycleType (1 : Perm (Fin d)) = 1 ::ₘ Multiset.replicate (d - 1) 1 := by
    rw [fullCycleType, cycleType_one, Multiset.sum_zero, Nat.sub_zero, zero_add]
    have : d = (d - 1) + 1 := by omega
    conv_lhs => rw [this, Multiset.replicate_add, Multiset.replicate_one, add_comm, Multiset.singleton_add]
  refine ⟨1, y, z, e0, by simp [z], htr, hfx, hfy, by rw [show z = y⁻¹ from rfl, fullCycleType_inv, hfy],
    (oL_eq_one_iff 1 e0).mpr rfl, by rw [show z = y⁻¹ from rfl, oL_inv, hy_oL]⟩

/-- Unconditional single-fixed-point star on `C = {d}` (`sum(B) = d`, `B.card + 1 ≤ d`, `2 ≤ d`). -/
private lemma hasOneFixedOn_of_star_C {d : ℕ} {B : Multiset ℕ}
    (hd : 2 ≤ d) (hBpos : ∀ x ∈ B, 0 < x) (hBsum : B.sum = d) (hBcard : B.card + 1 ≤ d) :
    HasOneFixedOn d B.card B {d} d := by
  by_cases h1 : B.card = 1
  · rcases Multiset.card_eq_one.mp h1 with ⟨w, rfl⟩
    rw [Multiset.sum_singleton] at hBsum; subst hBsum
    simpa using hasOneFixedOn_star_singleton hd
  · have hcard2 : 2 ≤ B.card := by
      have hne : B ≠ 0 := by intro h0; rw [h0, Multiset.sum_zero] at hBsum; omega
      have := Multiset.card_pos.mpr hne; omega
    have hex2 : ∃ w ∈ B, 2 ≤ w := by
      by_contra hall
      push Not at hall
      have hle : B.sum ≤ B.card :=
        multiset_sum_le_card_of_le_one (fun x hx => by have := hall x hx; omega)
      omega
    rcases hex2 with ⟨w, hwB, hw2⟩
    let B' := B.erase w
    have hBeq : w ::ₘ B' = B := Multiset.cons_erase hwB
    have hB'card : B'.card = B.card - 1 := multiset_card_erase_eq hwB
    have hB'sum : (w - 1) + B'.sum = d - 1 := by
      have := congrArg Multiset.sum hBeq; rw [Multiset.sum_cons, hBsum] at this; omega
    have hpos0 : ∀ x ∈ ((w - 1) ::ₘ B'), 0 < x := by
      intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hxb
      · omega
      · exact hBpos x (Multiset.mem_of_mem_erase hxb)
    have hgcd_le : (((w - 1) ::ₘ B') + {d - 1}).gcd * (((w - 1) ::ₘ B').card + ({d - 1} : Multiset ℕ).card - 1) ≤ d - 1 := by
      have hc : ((w - 1) ::ₘ B').card + ({d - 1} : Multiset ℕ).card - 1 = ((w - 1) ::ₘ B').card := by simp
      rw [hc]
      have hg : (((w - 1) ::ₘ B') + {d - 1}).gcd ≤ ((w - 1) ::ₘ B').gcd := by
        have hgpos : 0 < ((w - 1) ::ₘ B').gcd := by
          by_contra h0
          have hg0 : ((w - 1) ::ₘ B').gcd = 0 := by omega
          have := Multiset.gcd_dvd (Multiset.mem_cons_self (w - 1) B')
          rw [hg0, zero_dvd_iff] at this; omega
        exact Nat.le_of_dvd hgpos (Multiset.dvd_gcd.mpr fun x hx =>
          Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx)))
      calc (((w - 1) ::ₘ B') + {d - 1}).gcd * ((w - 1) ::ₘ B').card
          ≤ ((w - 1) ::ₘ B').gcd * ((w - 1) ::ₘ B').card := Nat.mul_le_mul_right _ hg
        _ ≤ ((w - 1) ::ₘ B').sum := multiset_gcd_mul_card_le_sum _ hpos0
        _ = d - 1 := by rw [Multiset.sum_cons]; exact hB'sum
    have hmt : HasMultiTree (d - 1) ((w - 1) ::ₘ B') {d - 1} :=
      universal_multiTree (((w - 1) ::ₘ B').card + 1)
        (by simp) Multiset.cons_ne_zero (Multiset.singleton_ne_zero _)
        hpos0 (fun x hx => by rw [Multiset.mem_singleton.mp hx]; omega)
        (by rw [Multiset.sum_cons]; exact hB'sum) (Multiset.sum_singleton _) hgcd_le
    rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
    rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self (w - 1) B') with ⟨u, hyu⟩
    have hzu : oL z u = d - 1 := oL_eq_of_fullCycleType_singleton hfz u
    have he : HasMultiTreeEdgeAt (d - 1) ((w - 1) ::ₘ B') ((d - 1) ::ₘ 0) (w - 1) (d - 1) :=
      ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
    have hres := hasOneFixedOn_of_edgeAt (d := d) (f := B.card) (w := w) (K := d) (B' := B') (C' := 0)
      hw2 hd (by simp [hB'card]; omega) hBcard he
    rw [hBeq] at hres
    simpa using hres

/-- Unconditional single-fixed-point star on `B = {d}` (`K + C'.sum = d`, `C'.card + 2 ≤ d`, `2 ≤ K`). -/
private lemma hasOneFixedOn_of_star_B {d K : ℕ} {C' : Multiset ℕ}
    (hK : 2 ≤ K) (hCpos : ∀ x ∈ C', 0 < x) (hCsum : K + C'.sum = d) (hCcard : C'.card + 2 ≤ d) :
    HasOneFixedOn d (C'.card + 1) {d} (K ::ₘ C') K := by
  have hd : 2 ≤ d := by omega
  have hpos0 : ∀ x ∈ ((K - 1) ::ₘ C'), 0 < x := by
    intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hxc
    · omega
    · exact hCpos x hxc
  have hgcd_le : ({d - 1} + ((K - 1) ::ₘ C')).gcd * (({d - 1} : Multiset ℕ).card + ((K - 1) ::ₘ C').card - 1) ≤ d - 1 := by
    have hc : ({d - 1} : Multiset ℕ).card + ((K - 1) ::ₘ C').card - 1 = ((K - 1) ::ₘ C').card := by simp
    rw [hc]
    have hg : ({d - 1} + ((K - 1) ::ₘ C')).gcd ≤ ((K - 1) ::ₘ C').gcd := by
      have hgpos : 0 < ((K - 1) ::ₘ C').gcd := by
        by_contra h0
        have hg0 : ((K - 1) ::ₘ C').gcd = 0 := by omega
        have := Multiset.gcd_dvd (Multiset.mem_cons_self (K - 1) C')
        rw [hg0, zero_dvd_iff] at this; omega
      exact Nat.le_of_dvd hgpos (Multiset.dvd_gcd.mpr fun x hx =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx)))
    calc ({d - 1} + ((K - 1) ::ₘ C')).gcd * ((K - 1) ::ₘ C').card
        ≤ ((K - 1) ::ₘ C').gcd * ((K - 1) ::ₘ C').card := Nat.mul_le_mul_right _ hg
      _ ≤ ((K - 1) ::ₘ C').sum := multiset_gcd_mul_card_le_sum _ hpos0
      _ = d - 1 := by rw [Multiset.sum_cons]; omega
  have hmt : HasMultiTree (d - 1) {d - 1} ((K - 1) ::ₘ C') :=
    universal_multiTree (1 + ((K - 1) ::ₘ C').card)
      (by simp) (Multiset.singleton_ne_zero _) Multiset.cons_ne_zero
      (fun x hx => by rw [Multiset.mem_singleton.mp hx]; omega) hpos0
      (Multiset.sum_singleton _) (by rw [Multiset.sum_cons]; omega) hgcd_le
  rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self (K - 1) C') with ⟨u, hzu⟩
  have hyu : oL y u = d - 1 := oL_eq_of_fullCycleType_singleton hfy u
  have he : HasMultiTreeEdgeAt (d - 1) ((d - 1) ::ₘ 0) ((K - 1) ::ₘ C') (d - 1) (K - 1) :=
    ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have := hasOneFixedOn_of_edgeAt (d := d) (f := C'.card + 1) (w := d) (K := K) (B' := 0) (C' := C')
    hd hK (by simp) hCcard he
  simpa using this

/-- Leaf-guarded single-fixed-point multi-tree builder (`3 ≤ f`, `1 ∈ B' ∨ 1 ∈ C'`). -/
private lemma hasOneFixedOn_of_leaf {d f w K : ℕ} {B' C' : Multiset ℕ}
    (hf3 : 3 ≤ f) (hfd : f + 1 ≤ d) (hw : 2 ≤ w) (hK : 2 ≤ K) (hwK : 5 ≤ w + K)
    (hBpos : ∀ x ∈ B', 0 < x) (hCpos : ∀ y ∈ C', 0 < y)
    (hcard : B'.card + C'.card + 1 = f) (hBsum : w + B'.sum = d) (hCsum : K + C'.sum = d)
    (hleaf : 1 ∈ B' ∨ 1 ∈ C') :
    HasOneFixedOn d f (w ::ₘ B') (K ::ₘ C') K := by
  have he : HasMultiTreeEdgeAt (d - 1) ((w - 1) ::ₘ B') ((K - 1) ::ₘ C') (w - 1) (K - 1) :=
    universal_multiTree_edgeAt (d - 1) (by omega) (by omega) (by omega) (by omega)
      hBpos hCpos (by omega) (by omega) (by omega) hleaf
  exact hasOneFixedOn_of_edgeAt hw hK hcard hfd he

/-- Iterated `lift_opA` on a marked `HasMultiTreeEdgeAt` dart: `t` steps increment `(w₀, v₀)` by `t`. -/
private lemma hasMultiTreeEdgeAt_iter_opA :
    ∀ (t : ℕ) {d₀ w₀ v₀ : ℕ} {B' C' : Multiset ℕ},
    1 ≤ w₀ → 1 ≤ v₀ → B'.card + C'.card + 1 ≤ d₀ →
    HasMultiTreeEdgeAt d₀ (w₀ ::ₘ B') (v₀ ::ₘ C') w₀ v₀ →
    HasMultiTreeEdgeAt (d₀ + t) ((w₀ + t) ::ₘ B') ((v₀ + t) ::ₘ C') (w₀ + t) (v₀ + t) := by
  intro t
  induction t with
  | zero => intro _ _ _ _ _ _ _ _ h; simpa using h
  | succ t ih =>
    intro d₀ w₀ v₀ B' C' hw₀ hv₀ hle h
    have hpre := ih hw₀ hv₀ hle h
    rcases hpre with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
    rcases lift_opA hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, hy_same, _, hz_same⟩
    let sw := swap u.succ (0 : Fin (d₀ + t + 1))
    let x1 := sw * ext0 x * sw
    let y1 := sw * ext0 y
    let z1 := ext0 z * sw
    have hcard_pre : ((w₀ + t) ::ₘ B').card + ((v₀ + t) ::ₘ C').card - 1 = B'.card + C'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    have hcard_new : ((w₀ + (t + 1)) ::ₘ B').card + ((v₀ + (t + 1)) ::ₘ C').card - 1 = B'.card + C'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    rw [hcard_pre] at hfx
    have hfx1' : fullCycleType x1 = (B'.card + C'.card + 1) ::ₘ
        Multiset.replicate (d₀ + (t + 1) - (B'.card + C'.card + 1)) 1 := by
      rw [hfx1, hfx]
      have hrep : d₀ + (t + 1) - (B'.card + C'.card + 1) = (d₀ + t - (B'.card + C'.card + 1)) + 1 := by omega
      rw [hrep, Multiset.replicate_add, Multiset.replicate_one]
      simp only [← Multiset.singleton_add]; abel
    have hfy1' : fullCycleType y1 = (w₀ + (t + 1)) ::ₘ B' := by
      rw [hyu, hfy] at hfy1
      have h2 : fullCycleType y1 + {w₀ + t} = ((w₀ + (t + 1)) ::ₘ B') + {w₀ + t} := by
        rw [hfy1, show w₀ + t + 1 = w₀ + (t + 1) by omega]; simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h2
    have hfz1' : fullCycleType z1 = (v₀ + (t + 1)) ::ₘ C' := by
      rw [hzu, hfz] at hfz1
      have h2 : fullCycleType z1 + {v₀ + t} = ((v₀ + (t + 1)) ::ₘ C') + {v₀ + t} := by
        rw [hfz1, show v₀ + t + 1 = v₀ + (t + 1) by omega]; simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h2
    have hyu1 : oL y1 u.succ = w₀ + (t + 1) := by
      have := (hy_same u (SameCycle.refl y u)).1; rw [hyu] at this; omega
    have hzu1 : oL z1 u.succ = v₀ + (t + 1) := by
      have := (hz_same u (SameCycle.refl z u)).1; rw [hzu] at this; omega
    exact edgeAt_cast (by omega) ⟨x1, y1, z1, u.succ, hxyz1, htr1,
      by rw [hcard_new, show d₀ + t + 1 - (B'.card + C'.card + 1) = d₀ + (t + 1) - (B'.card + C'.card + 1) by omega]; exact hfx1',
      hfy1', hfz1', hyu1, hzu1⟩

/-- Leaf-free `HasOneFixedOn` via `multiTree_to_edge_1v` + `(w - 2)` steps of `lift_opA` + final `lift_opA`
    when `2 ≤ w < K`, `w - 1 ≤ d - f`, and `gcd = 1` on `(B', (K - w) ::ₘ C')`. -/
private lemma hasOneFixedOn_of_iter_opA_1v {d f w K : ℕ} {B' C' : Multiset ℕ}
    (hw2 : 2 ≤ w) (hwK : w < K) (hwK5 : 5 ≤ w + K) (hcard : B'.card + C'.card + 1 = f)
    (hs : w ≤ d - f + 1) (hB'ne : B' ≠ 0)
    (hBpos : ∀ x ∈ B', 0 < x) (hCpos : ∀ y ∈ C', 0 < y)
    (hBsum : w + B'.sum = d) (hCsum : K + C'.sum = d)
    (hgcd : (B' + ((K - w) ::ₘ C')).gcd * (f - 1) ≤ d - w) :
    HasOneFixedOn d f (w ::ₘ B') (K ::ₘ C') K := by
  have hf_sub : B'.card + ((K - w) ::ₘ C').card - 1 = f - 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - w) B' ((K - w) ::ₘ C') :=
    universal_multiTree (B'.card + ((K - w) ::ₘ C').card) rfl hB'ne Multiset.cons_ne_zero
      hBpos (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hxc; omega; exact hCpos x hxc)
      (by omega) (by rw [Multiset.sum_cons]; omega) (by rw [hf_sub]; exact hgcd)
  have he0 : HasMultiTreeEdgeAt (d - w + 1) (1 ::ₘ B') ((K - w + 1) ::ₘ C') 1 (K - w + 1) :=
    multiTree_to_edge_1v (by omega) (by omega) (by omega) (by
      have h1 : d - w + 1 - 1 = d - w := by omega
      have h2 : K - w + 1 - 1 = K - w := by omega
      rw [h1, h2]; exact hmt)
  have he1 := hasMultiTreeEdgeAt_iter_opA (w - 2) (by omega) (by omega) (by omega) he0
  have he2 : HasMultiTreeEdgeAt (d - 1) ((w - 1) ::ₘ B') ((K - 1) ::ₘ C') (w - 1) (K - 1) := by
    have hd1 : d - w + 1 + (w - 2) = d - 1 := by omega
    have hw1 : 1 + (w - 2) = w - 1 := by omega
    have hv1 : K - w + 1 + (w - 2) = K - 1 := by omega
    rw [hw1, hv1] at he1
    exact edgeAt_cast hd1 he1
  exact hasOneFixedOn_of_edgeAt hw2 (by omega) hcard (by omega) he2

/-! ### Section 2: Gluing Two `HasOneFixedOn` Trees into `HasTwoDarts (1, 1)` and `lift_opW`/`lift_opB` -/

/-- Helper: find a gluing dart `e` on the `w`-cycle of `y` with `oL x (y e) = f` and
    `¬ x.SameCycle (y e) u` in a `HasOneFixedOn` constellation (`1 ≤ f`, `f + 1 ≤ d`). -/
private lemma hasOneFixedOn_glue_dart {d f w : ℕ} {B' : Multiset ℕ}
    {x y z : Perm (Fin d)} {u : Fin d}
    (hf1 : 1 ≤ f) (hfd : f + 1 ≤ d)
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    (hfy : fullCycleType y = w ::ₘ B')
    (hxu : oL x u = 1) :
    ∃ e : Fin d, oL y e = w ∧ oL x (y e) = f ∧ ¬ x.SameCycle (y e) u := by
  by_cases hf2 : 2 ≤ f
  · rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
    rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self w B') with ⟨e₀, he₀⟩
    rcases exists_face_dart_y_gen hxyz htr hf1 hfx hg e₀ with ⟨e, hysc, hxsc⟩
    have hoy : oL y e = w := by rw [← oL_of_sameCycle hysc, he₀]
    have hox : oL x (y e) = f := by rw [← oL_of_sameCycle hxsc, hg]
    exact ⟨e, hoy, hox, fun h => by have := oL_of_sameCycle h; omega⟩
  · have hf_eq : f = 1 := by omega
    have hx1 : x = 1 := Equiv.ext fun v => by
      have hm := oL_mem_fullCycleType x v
      rw [hfx, hf_eq] at hm
      have hv1 : oL x v = 1 := by
        rcases Multiset.mem_cons.mp hm with h | h
        · exact h
        · exact Multiset.eq_of_mem_replicate h
      exact (oL_eq_one_iff x v).mp hv1
    have hcard_y1 : (fullCycleType y).card = 1 := by
      have hne : w ::ₘ B' ≠ 0 := Multiset.cons_ne_zero
      by_contra hne1
      have hge2 : 2 ≤ (fullCycleType y).card := by
        have := Multiset.card_pos.mpr (hfy ▸ hne); omega
      have hzy : z = y⁻¹ := by rw [hx1, one_mul] at hxyz; exact eq_inv_of_mul_eq_one_right hxyz
      have hall_y : ∀ a b : Fin d, y.SameCycle a b := by
        intro a b
        rcases (transitive_iff_yz hxyz).mp htr a b with ⟨p, hp, rfl⟩
        induction hp using Subgroup.closure_induction generalizing a with
        | mem s hs =>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
          rcases hs with rfl | rfl
          · exact ⟨1, by simp⟩
          · rw [hzy]; exact ⟨-1, by simp⟩
        | one => exact SameCycle.refl _ _
        | mul f1 f2 _ _ ih1 ih2 => exact (ih2 a).trans (ih1 (f2 a))
        | inv f _ ih => have h := (ih (f⁻¹ a)).symm; rw [perm_apply_inv] at h; exact h
      have horb : orbSet y u = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun v => mem_orbSet.mpr (hall_y u v))
      have hoLd : oL y u = d := by simp [oL, horb]
      have hd_mem : d ∈ fullCycleType y := by
        have h := oL_mem_fullCycleType y u
        rwa [hoLd] at h
      obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hd_mem
      have hsum : (d ::ₘ rest).sum = d := hrest ▸ fullCycleType_sum_eq y
      rw [Multiset.sum_cons] at hsum
      have hrest0 : rest = 0 := by
        by_contra h0
        rcases Multiset.exists_mem_of_ne_zero h0 with ⟨m, hm⟩
        have hm_pos := fullCycleType_pos y m (hrest ▸ Multiset.mem_cons_of_mem hm)
        have hm_le := Multiset.le_sum_of_mem hm
        omega
      rw [hrest, hrest0] at hge2; simp at hge2
    have hB'0 : B' = 0 := by
      have := hcard_y1; rw [hfy, Multiset.card_cons] at this
      exact Multiset.card_eq_zero.mp (by omega)
    have hwd : w = d := by
      have := fullCycleType_sum_eq y; simp [hfy, hB'0] at this; exact this
    obtain ⟨v, _, hvu⟩ := Finset.exists_mem_ne (show 1 < (Finset.univ : Finset (Fin d)).card by simp; omega) u
    refine ⟨y⁻¹ v, ?_, ?_, ?_⟩
    · have hfys : fullCycleType y = {d} := by rw [hfy, hB'0, hwd]; rfl
      exact (oL_eq_of_fullCycleType_singleton hfys (y⁻¹ v)).trans hwd.symm
    · rw [perm_apply_inv, hf_eq, hx1]; exact (oL_eq_one_iff 1 v).mpr rfl
    · rw [perm_apply_inv, hx1]; intro hsc; exact hvu (hsc.eq_of_left rfl)

/-- 1-vertex gluing of two `HasOneFixedOn` multi-trees into `HasTwoDarts (1, 1)` on `(K₁, K₂)`. -/
private lemma glue_two_oneFixed {d₁ d₂ f₁ f₂ w₁ w₂ K₁ K₂ : ℕ} {B₁' B₂' C₁' C₂' : Multiset ℕ}
    (hf₁ : 1 ≤ f₁) (hf₁d : f₁ + 1 ≤ d₁) (hf₂ : 1 ≤ f₂) (hf₂d : f₂ + 1 ≤ d₂)
    (h1 : HasOneFixedOn d₁ f₁ (w₁ ::ₘ B₁') (K₁ ::ₘ C₁') K₁)
    (h2 : HasOneFixedOn d₂ f₂ (w₂ ::ₘ B₂') (K₂ ::ₘ C₂') K₂) :
    HasTwoDarts (d₁ + d₂)
      ((f₁ + f₂) ::ₘ 1 ::ₘ 1 ::ₘ Multiset.replicate (d₁ + d₂ - (f₁ + f₂) - 2) 1)
      ((w₁ + w₂) ::ₘ (B₁' + B₂'))
      (K₁ ::ₘ K₂ ::ₘ (C₁' + C₂')) 1 1 K₁ K₂ := by
  rcases h1 with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hxu₁, hzu₁⟩
  rcases h2 with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hxu₂, hzu₂⟩
  rcases hasOneFixedOn_glue_dart hf₁ hf₁d hxyz₁ htr₁ hfx₁ hfy₁ hxu₁ with ⟨e₁, hye₁, hxe₁, hnxe₁⟩
  rcases hasOneFixedOn_glue_dart hf₂ hf₂d hxyz₂ htr₂ hfx₂ hfy₂ hxu₂ with ⟨e₂, hye₂, hxe₂, hnxe₂⟩
  let i₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl e₁)
  let i₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr e₂)
  let j₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl (y₁ e₁))
  let j₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr (y₂ e₂))
  let x' := permSum x₁ x₂ * swap j₁ j₂
  let y' := permSum y₁ y₂ * swap i₁ i₂
  let z' := permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := permSum_glue_alg hxyz₁ hxyz₂ e₁ e₂
  have htr' : Transitive x' y' z' := permSum_glue_transitive hxyz₁ hxyz₂ htr₁ htr₂ e₁ e₂
  have hnx : ¬ (permSum x₁ x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x₁ x₂ (y₁ e₁) (y₂ e₂)
  have hny : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ e₁ e₂
  have hfx' : fullCycleType x' =
      (f₁ + f₂) ::ₘ 1 ::ₘ 1 ::ₘ Multiset.replicate (d₁ + d₂ - (f₁ + f₂) - 2) 1 := by
    have hm := fullCycleType_mul_swap (permSum x₁ x₂) hnx
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx₁, hfx₂, hxe₁, hxe₂] at hm
    have hrep : (d₁ - f₁) + (d₂ - f₂) = (d₁ + d₂ - (f₁ + f₂) - 2) + 2 := by omega
    have hcancel : fullCycleType x' + ({f₁} + {f₂}) =
        ((f₁ + f₂) ::ₘ 1 ::ₘ 1 ::ₘ Multiset.replicate (d₁ + d₂ - (f₁ + f₂) - 2) 1) + ({f₁} + {f₂}) := by
      calc fullCycleType x' + ({f₁} + {f₂})
          = fullCycleType x' + {f₁, f₂} := rfl
        _ = (f₁ ::ₘ Multiset.replicate (d₁ - f₁) 1) + (f₂ ::ₘ Multiset.replicate (d₂ - f₂) 1) + {f₁ + f₂} := hm
        _ = ((f₁ + f₂) ::ₘ (Multiset.replicate (d₁ - f₁) 1 + Multiset.replicate (d₂ - f₂) 1)) + ({f₁} + {f₂}) := by
            simp only [← Multiset.singleton_add]; abel
        _ = ((f₁ + f₂) ::ₘ 1 ::ₘ 1 ::ₘ Multiset.replicate (d₁ + d₂ - (f₁ + f₂) - 2) 1) + ({f₁} + {f₂}) := by
            rw [← Multiset.replicate_add, hrep, Multiset.replicate_add]
            have h2r : Multiset.replicate 2 (1 : ℕ) = 1 ::ₘ 1 ::ₘ 0 := rfl
            rw [h2r]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (B₁' + B₂') := by
    have hm := fullCycleType_mul_swap (permSum y₁ y₂) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hye₁, hye₂] at hm
    have hcancel : fullCycleType y' + ({w₁} + {w₂}) = ((w₁ + w₂) ::ₘ (B₁' + B₂')) + ({w₁} + {w₂}) := by
      calc fullCycleType y' + ({w₁} + {w₂})
          = fullCycleType y' + {w₁, w₂} := rfl
        _ = (w₁ ::ₘ B₁') + (w₂ ::ₘ B₂') + {w₁ + w₂} := hm
        _ = ((w₁ + w₂) ::ₘ (B₁' + B₂')) + ({w₁} + {w₂}) := by
            simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = K₁ ::ₘ K₂ ::ₘ (C₁' + C₂') := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_fullCycleType, hfz₁, hfz₂]
    simp only [← Multiset.singleton_add]; abel
  let eu₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  let eu₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂)
  have hnu1_j1 : ¬ (permSum x₁ x₂).SameCycle j₁ eu₁ := fun h =>
    hnxe₁ ((permSum_sameCycle_inl x₁ x₂ (y₁ e₁) u₁).mp h)
  have hnu1_j2 : ¬ (permSum x₁ x₂).SameCycle j₂ eu₁ := fun h =>
    permSum_not_sameCycle_lr x₁ x₂ u₁ (y₂ e₂) h.symm
  have hnu2_j1 : ¬ (permSum x₁ x₂).SameCycle j₁ eu₂ := permSum_not_sameCycle_lr x₁ x₂ (y₁ e₁) u₂
  have hnu2_j2 : ¬ (permSum x₁ x₂).SameCycle j₂ eu₂ := fun h =>
    hnxe₂ ((permSum_sameCycle_inr x₁ x₂ (y₂ e₂) u₂).mp h)
  have hxu1' : oL x' eu₁ = 1 := by
    rw [oL_mul_swap_other (permSum x₁ x₂) hnu1_j1 hnu1_j2, permSum_oL_inl, hxu₁]
  have hxu2' : oL x' eu₂ = 1 := by
    rw [oL_mul_swap_other (permSum x₁ x₂) hnu2_j1 hnu2_j2, permSum_oL_inr, hxu₂]
  have hnxu : ¬ x'.SameCycle eu₁ eu₂ := by
    rw [sameCycle_mul_swap_other (permSum x₁ x₂) hnu1_j1 hnu1_j2]
    exact permSum_not_sameCycle_lr x₁ x₂ u₁ u₂
  have hzu1' : oL z' eu₁ = K₁ := by rw [permSum_oL_inl, hzu₁]
  have hzu2' : oL z' eu₂ = K₂ := by rw [permSum_oL_inr, hzu₂]
  have hnzu : ¬ z'.SameCycle eu₁ eu₂ := permSum_not_sameCycle_lr z₁ z₂ u₁ u₂
  exact ⟨x', y', z', eu₁, eu₂, hxyz', htr', hfx', hfy', hfz', hxu1', hxu2', hnxu, hzu1', hzu2', hnzu⟩

/-- Find a dart on a third cycle `k` of `p` disjoint from two distinct cycles `u, v`. -/
private lemma exists_third_elem_of_fullCycleType {m : ℕ} (p : Perm (Fin m)) (u v : Fin m)
    {k : ℕ} {rest : Multiset ℕ} (_huv : ¬ p.SameCycle u v)
    (h : fullCycleType p = oL p u ::ₘ oL p v ::ₘ k ::ₘ rest) :
    ∃ w : Fin m, ¬ p.SameCycle u w ∧ ¬ p.SameCycle v w ∧ oL p w = k := by
  classical
  have hk_pos : 0 < k := fullCycleType_pos p k (by rw [h]; simp)
  let S := Finset.univ.filter (fun w : Fin m => oL p w = k)
  let U : Finset (Fin m) := if oL p u = k then orbSet p u else ∅
  let V : Finset (Fin m) := if oL p v = k then orbSet p v else ∅
  have hS_card : S.card = k * (fullCycleType p).count k := (mul_count_fullCycleType p k).symm
  have hcnt : (if oL p u = k then 1 else 0) + (if oL p v = k then 1 else 0) + 1 ≤ (fullCycleType p).count k := by
    rw [h]
    simp only [Multiset.count_cons]
    split_ifs <;> omega
  have hU_card : U.card = (if oL p u = k then 1 else 0) * k := by
    dsimp [U]; split_ifs with h1
    · rw [one_mul]; exact h1
    · simp
  have hV_card : V.card = (if oL p v = k then 1 else 0) * k := by
    dsimp [V]; split_ifs with h1
    · rw [one_mul]; exact h1
    · simp
  have hUV_le : (U ∪ V).card ≤ U.card + V.card := Finset.card_union_le U V
  have hlt : (U ∪ V).card < S.card := by
    rw [hS_card]
    have hmul : ((if oL p u = k then 1 else 0) + (if oL p v = k then 1 else 0) + 1) * k ≤
        (fullCycleType p).count k * k := Nat.mul_le_mul_right k hcnt
    rw [Nat.mul_comm k]
    have hexp : ((if oL p u = k then 1 else 0) + (if oL p v = k then 1 else 0) + 1) * k =
        U.card + V.card + k := by
      rw [hU_card, hV_card]; ring
    omega
  obtain ⟨w, hwS, hwUV⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hwk : oL p w = k := (Finset.mem_filter.mp hwS).2
  have hnuw : ¬ p.SameCycle u w := by
    intro hsc
    have hou : oL p u = k := (oL_of_sameCycle hsc).trans hwk
    apply hwUV
    exact Finset.mem_union_left V (by simp [U, hou, mem_orbSet, hsc])
  have hnvw : ¬ p.SameCycle v w := by
    intro hsc
    have hov : oL p v = k := (oL_of_sameCycle hsc).trans hwk
    apply hwUV
    exact Finset.mem_union_right U (by simp [V, hov, mem_orbSet, hsc])
  exact ⟨w, hnuw, hnvw, hwk⟩

/-- `lift_opW` preserves `HasTwoDarts (1, 1)` on `(K₁, K₂)` while adding `1` to `C`, `f → f+1`, `b → b+1`. -/
private lemma hasTwoDarts_11_lift_opW {d f b K₁ K₂ : ℕ} {B' C' : Multiset ℕ}
    (hf2 : 2 ≤ f) (_hfd : f + 2 ≤ d)
    (ht : HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) (b ::ₘ B') (K₁ ::ₘ K₂ ::ₘ C') 1 1 K₁ K₂) :
    HasTwoDarts (d + 1) ((f + 1) ::ₘ Multiset.replicate (d - f) 1)
      ((b + 1) ::ₘ B') (K₁ ::ₘ K₂ ::ₘ 1 ::ₘ C') 1 1 K₁ K₂ := by
  rcases ht with ⟨x, y, z, u, v, hxyz, htr, hfx, hfy, hfz, hxu, hxv, hnx, hzu, hzv, hnz⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self b B') with ⟨e₀, he₀⟩
  rcases exists_face_dart_y_gen hxyz htr (by omega) hfx hg e₀ with ⟨e, hysc, hxsc⟩
  have hoy : oL y e = b := by rw [← oL_of_sameCycle hysc, he₀]
  have hox : oL x (y e) = f := by rw [← oL_of_sameCycle hxsc, hg]
  rcases lift_opW hxyz htr e with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, _, _, _, _, hz_pres⟩
  let sw := swap e.succ (0 : Fin (d + 1))
  let ty := swap (y e).succ (0 : Fin (d + 1))
  let x1 := ext0 x * ty
  let y1 := ext0 y * sw
  let z1 := ext0 z
  have hfx1' : fullCycleType x1 = (f + 1) ::ₘ Multiset.replicate (d - f) 1 := by
    rw [hox, hfx] at hfx1
    have hc : fullCycleType x1 + {f} = ((f + 1) ::ₘ Multiset.replicate (d - f) 1) + {f} := by
      rw [hfx1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfy1' : fullCycleType y1 = (b + 1) ::ₘ B' := by
    rw [hoy, hfy] at hfy1
    have hc : fullCycleType y1 + {b} = ((b + 1) ::ₘ B') + {b} := by
      rw [hfy1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfz1' : fullCycleType z1 = K₁ ::ₘ K₂ ::ₘ 1 ::ₘ C' := by
    rw [hfz1, hfz]; simp only [← Multiset.singleton_add]; abel
  have hnu_ye : ¬ (ext0 x).SameCycle (y e).succ u.succ := fun h => by
    have := oL_of_sameCycle ((ext0_sameCycle_succ x (y e) u).mp h); omega
  have hnu_0 : ¬ (ext0 x).SameCycle (0 : Fin (d + 1)) u.succ := fun h => ext0_not_sameCycle_zero x u h.symm
  have hnv_ye : ¬ (ext0 x).SameCycle (y e).succ v.succ := fun h => by
    have := oL_of_sameCycle ((ext0_sameCycle_succ x (y e) v).mp h); omega
  have hnv_0 : ¬ (ext0 x).SameCycle (0 : Fin (d + 1)) v.succ := fun h => ext0_not_sameCycle_zero x v h.symm
  have hxu1 : oL x1 u.succ = 1 := by rw [oL_mul_swap_other (ext0 x) hnu_ye hnu_0, ext0_oL_succ, hxu]
  have hxv1 : oL x1 v.succ = 1 := by rw [oL_mul_swap_other (ext0 x) hnv_ye hnv_0, ext0_oL_succ, hxv]
  have hnx1 : ¬ x1.SameCycle u.succ v.succ := by
    rw [sameCycle_mul_swap_other (ext0 x) hnu_ye hnu_0, ext0_sameCycle_succ]; exact hnx
  have hzu1 : oL z1 u.succ = K₁ := by rw [(hz_pres u).1, hzu]
  have hzv1 : oL z1 v.succ = K₂ := by rw [(hz_pres v).1, hzv]
  have hnz1 : ¬ z1.SameCycle u.succ v.succ := by rw [(hz_pres u).2 v]; exact hnz
  exact ⟨x1, y1, z1, u.succ, v.succ, hxyz1, htr1, hfx1', hfy1', hfz1', hxu1, hxv1, hnx1, hzu1, hzv1, hnz1⟩

/-- `lift_opB` preserves `HasTwoDarts (1, 1)` on `(K₁, K₂)` while adding `1` to `B`, `f → f+1`, `z₀ → z₀+1`. -/
private lemma hasTwoDarts_11_lift_opB {d f z₀ K₁ K₂ : ℕ} {B C' : Multiset ℕ}
    (hf2 : 2 ≤ f) (_hfd : f + 2 ≤ d)
    (ht : HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B (K₁ ::ₘ K₂ ::ₘ z₀ ::ₘ C') 1 1 K₁ K₂) :
    HasTwoDarts (d + 1) ((f + 1) ::ₘ Multiset.replicate (d - f) 1)
      (1 ::ₘ B) (K₁ ::ₘ K₂ ::ₘ (z₀ + 1) ::ₘ C') 1 1 K₁ K₂ := by
  rcases ht with ⟨x, y, z, u, v, hxyz, htr, hfx, hfy, hfz, hxu, hxv, hnx, hzu, hzv, hnz⟩
  have hfz_eq : fullCycleType z = oL z u ::ₘ oL z v ::ₘ z₀ ::ₘ C' := by rw [hzu, hzv, hfz]
  rcases exists_third_elem_of_fullCycleType z u v hnz hfz_eq with ⟨w₀, hnuw₀, hnvw₀, hzw₀⟩
  rcases exists_dart_oL_p1_on_z hf2 hxyz htr hfx w₀ with ⟨e', hze', hxe'⟩
  let e : Fin d := z e'
  have hze_sc : z.SameCycle w₀ e := hze'.trans ⟨1, by simp [e]⟩
  have hoze : oL z e = z₀ := by rw [← oL_of_sameCycle hze_sc, hzw₀]
  have hye_sc : x.SameCycle e' (y e) := by
    have h1 : x (y e) = e' := by
      have hmul : (x * y) e = z⁻¹ e := by
        have := congrArg (fun p : Perm (Fin d) => p e) (eq_inv_of_mul_eq_one_left hxyz)
        simpa [Perm.mul_apply] using this
      simpa [Perm.mul_apply, e] using hmul
    exact SameCycle.symm ⟨1, by simpa using h1⟩
  have hox : oL x (y e) = f := by rw [← oL_of_sameCycle hye_sc, hxe']
  have hneu : ¬ z.SameCycle e u := fun h => hnuw₀ (hze_sc.trans h).symm
  have hnev : ¬ z.SameCycle e v := fun h => hnvw₀ (hze_sc.trans h).symm
  rcases lift_opB hxyz htr e with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, _, _, hz_other, _, _⟩
  let sw := swap e.succ (0 : Fin (d + 1))
  let ty := swap (y e).succ (0 : Fin (d + 1))
  let x1 := ext0 x * ty
  let y1 := ext0 y
  let z1 := sw * ext0 z
  have hfx1' : fullCycleType x1 = (f + 1) ::ₘ Multiset.replicate (d - f) 1 := by
    rw [hox, hfx] at hfx1
    have hc : fullCycleType x1 + {f} = ((f + 1) ::ₘ Multiset.replicate (d - f) 1) + {f} := by
      rw [hfx1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfy1' : fullCycleType y1 = 1 ::ₘ B := by
    rw [hfy1, hfy]; simp only [← Multiset.singleton_add]; abel
  have hfz1' : fullCycleType z1 = K₁ ::ₘ K₂ ::ₘ (z₀ + 1) ::ₘ C' := by
    rw [hoze, hfz] at hfz1
    have hc : fullCycleType z1 + {z₀} = (K₁ ::ₘ K₂ ::ₘ (z₀ + 1) ::ₘ C') + {z₀} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hnu_ye : ¬ (ext0 x).SameCycle (y e).succ u.succ := fun h => by
    have := oL_of_sameCycle ((ext0_sameCycle_succ x (y e) u).mp h); omega
  have hnu_0 : ¬ (ext0 x).SameCycle (0 : Fin (d + 1)) u.succ := fun h => ext0_not_sameCycle_zero x u h.symm
  have hnv_ye : ¬ (ext0 x).SameCycle (y e).succ v.succ := fun h => by
    have := oL_of_sameCycle ((ext0_sameCycle_succ x (y e) v).mp h); omega
  have hnv_0 : ¬ (ext0 x).SameCycle (0 : Fin (d + 1)) v.succ := fun h => ext0_not_sameCycle_zero x v h.symm
  have hxu1 : oL x1 u.succ = 1 := by rw [oL_mul_swap_other (ext0 x) hnu_ye hnu_0, ext0_oL_succ, hxu]
  have hxv1 : oL x1 v.succ = 1 := by rw [oL_mul_swap_other (ext0 x) hnv_ye hnv_0, ext0_oL_succ, hxv]
  have hnx1 : ¬ x1.SameCycle u.succ v.succ := by
    rw [sameCycle_mul_swap_other (ext0 x) hnu_ye hnu_0, ext0_sameCycle_succ]; exact hnx
  have hzu1 : oL z1 u.succ = K₁ := by rw [(hz_other u hneu).1, hzu]
  have hzv1 : oL z1 v.succ = K₂ := by rw [(hz_other v hnev).1, hzv]
  have hnz1 : ¬ z1.SameCycle u.succ v.succ := by
    have h1 : ¬ (ext0 z).SameCycle e.succ u.succ := fun h => hneu ((ext0_sameCycle_succ z e u).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (d + 1)) u.succ := fun h => ext0_not_sameCycle_zero z u h.symm
    rw [sameCycle_swap_mul_other (ext0 z) h1 h2, ext0_sameCycle_succ]; exact hnz
  exact ⟨x1, y1, z1, u.succ, v.succ, hxyz1, htr1, hfx1', hfy1', hfz1', hxu1, hxv1, hnx1, hzu1, hzv1, hnz1⟩

/-! ### Section 3: Universal Two-Fixed-Point Multi-Tree Theorem (`universal_multiTree_twoFixedAt`) -/

/-- Symmetry of `HasTwoDarts` in `(K₁, K₂)` when `a₁ = a₂ = 1`. -/
private lemma hasTwoDarts_11_swap_K {d f K₁ K₂ : ℕ} {B C' : Multiset ℕ}
    (ht : HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B (K₁ ::ₘ K₂ ::ₘ C') 1 1 K₁ K₂) :
    HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B (K₂ ::ₘ K₁ ::ₘ C') 1 1 K₂ K₁ := by
  rcases ht with ⟨x, y, z, u, v, hxyz, htr, hfx, hfy, hfz, hxu, hxv, hnx, hzu, hzv, hnz⟩
  refine ⟨x, y, z, v, u, hxyz, htr, hfx, hfy, ?_, hxv, hxu, fun h => hnx h.symm, hzv, hzu, fun h => hnz h.symm⟩
  rw [hfz]; simp only [← Multiset.singleton_add]; abel

/-- Prefix dichotomy on a positive list: either an exact split `P ++ Q` with `P.sum = K`,
    or a strict crossing `P ++ W :: Q` with `P.sum < K < P.sum + W`. -/
private lemma list_prefix_split :
    ∀ (L : List ℕ) {K : ℕ}, 1 ≤ K → K < L.sum →
    (∃ P Q : List ℕ, L = P ++ Q ∧ P.sum = K ∧ P ≠ [] ∧ Q ≠ []) ∨
    (∃ (P Q : List ℕ) (W : ℕ), L = P ++ W :: Q ∧ P.sum < K ∧ K < P.sum + W) := by
  intro L
  induction L with
  | nil => intro K hK hlt; simp at hlt
  | cons a t ih =>
    intro K hK hlt
    simp only [List.sum_cons] at hlt
    by_cases h1 : K < a
    · exact Or.inr ⟨[], t, a, rfl, by simp; omega, by simp; omega⟩
    · by_cases h2 : K = a
      · have ht_ne : t ≠ [] := by intro h0; subst h0; simp at hlt; omega
        exact Or.inl ⟨[a], t, rfl, by simp [h2], by simp, ht_ne⟩
      · rcases ih (K := K - a) (by omega) (by omega) with
          ⟨P, Q, rfl, hPs, _, hQne⟩ | ⟨P, Q, W, rfl, hlo, hhi⟩
        · exact Or.inl ⟨a :: P, Q, rfl, by simp [hPs]; omega, by simp, hQne⟩
        · exact Or.inr ⟨a :: P, Q, W, rfl, by simp; omega, by simp; omega⟩

/-- Helper: in any multiset `B` with `r₂(B) = 1`, `B = W ::ₘ replicate (B.card - 1) 1`. -/
private lemma multiset_of_r2_eq_one {B : Multiset ℕ} (hpos : ∀ x ∈ B, 1 ≤ x)
    (hr1 : (B.filter (2 ≤ ·)).card = 1) :
    ∃ W : ℕ, 2 ≤ W ∧ B = W ::ₘ Multiset.replicate (B.card - 1) 1 ∧ B.sum = W + (B.card - 1) := by
  rcases Multiset.card_eq_one.mp hr1 with ⟨W, hW⟩
  have hWmem : W ∈ B.filter (2 ≤ ·) := by rw [hW]; exact Multiset.mem_singleton_self W
  have hWB : W ∈ B := (Multiset.mem_filter.mp hWmem).1
  have hW2 : 2 ≤ W := (Multiset.mem_filter.mp hWmem).2
  have hrest_eq1 : ∀ x ∈ B.erase W, x = 1 := by
    intro x hx
    have hxB : x ∈ B := Multiset.mem_of_mem_erase hx
    have hxpos : 1 ≤ x := hpos x hxB
    by_contra hne1
    have hx2 : 2 ≤ x := by omega
    have hcnt : 2 ≤ (B.filter (2 ≤ ·)).card := by
      have hle : ({W, x} : Multiset ℕ) ≤ B.filter (2 ≤ ·) := by
        rw [Multiset.le_iff_count]; intro a
        rw [Multiset.count_filter]
        by_cases ha : 2 ≤ a
        · rw [if_pos ha]
          have h1 : ({W, x} : Multiset ℕ) ≤ B := by
            have := Multiset.cons_le_cons W (Multiset.singleton_le.mpr hx)
            rwa [Multiset.cons_erase hWB] at this
          exact Multiset.le_iff_count.mp h1 a
        · rw [if_neg ha]
          have h0 : ({W, x} : Multiset ℕ).count a = 0 := by
            apply Multiset.count_eq_zero.mpr; intro hm
            simp at hm
            rcases hm with rfl | rfl <;> omega
          omega
      have := Multiset.card_le_card hle; simpa using this
    omega
  have hrep : B.erase W = Multiset.replicate (B.card - 1) 1 := by
    rw [Multiset.eq_replicate]
    exact ⟨multiset_card_erase_eq hWB, hrest_eq1⟩
  have hBeq : B = W ::ₘ Multiset.replicate (B.card - 1) 1 := by
    rw [← hrep, Multiset.cons_erase hWB]
  have hBsum : B.sum = W + (B.card - 1) := by
    have := congrArg Multiset.sum hBeq
    simpa [Multiset.sum_cons, Multiset.sum_replicate] using this
  exact ⟨W, hW2, hBeq, hBsum⟩

/-- Helper: `r₂(B) ≥ 2` yields two distinct elements `b₁, b₂` with `2 ≤ b₁`, `2 ≤ b₂`. -/
private lemma exists_two_ge2_of_r2_ge2 {B : Multiset ℕ} (hr2 : 2 ≤ (B.filter (2 ≤ ·)).card) :
    ∃ b₁ b₂ : ℕ, 2 ≤ b₁ ∧ 2 ≤ b₂ ∧ ({b₁, b₂} : Multiset ℕ) ≤ B := by
  have hne : B.filter (2 ≤ ·) ≠ 0 := Multiset.card_pos.mp (by omega)
  rcases Multiset.exists_mem_of_ne_zero hne with ⟨b₁, hb₁⟩
  have hb₁B : b₁ ∈ B := (Multiset.mem_filter.mp hb₁).1
  have hb₁2 : 2 ≤ b₁ := (Multiset.mem_filter.mp hb₁).2
  have hne2 : (B.filter (2 ≤ ·)).erase b₁ ≠ 0 := by
    have hc : ((B.filter (2 ≤ ·)).erase b₁).card = (B.filter (2 ≤ ·)).card - 1 :=
      multiset_card_erase_eq hb₁
    exact Multiset.card_pos.mp (by omega)
  rcases Multiset.exists_mem_of_ne_zero hne2 with ⟨b₂, hb₂⟩
  have hb₂2 : 2 ≤ b₂ := (Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hb₂)).2
  have hle : ({b₁, b₂} : Multiset ℕ) ≤ B.filter (2 ≤ ·) := by
    have := Multiset.cons_le_cons b₁ (Multiset.singleton_le.mpr hb₂)
    rwa [Multiset.cons_erase hb₁] at this
  exact ⟨b₁, b₂, hb₁2, hb₂2, hle.trans (Multiset.filter_le _ _)⟩

/-- Base `r₂(B) = 1` case of `universal_multiTree_twoFixedAt` via `hasTwoDarts_r1_1_1`. -/
private lemma twoFixed_of_r2_eq_one {d f K₁ K₂ : ℕ} {B C' : Multiset ℕ}
    (hf2 : 2 ≤ f) (hfd : f + 2 ≤ d) (hK₁ : 2 ≤ K₁) (hK₂ : 2 ≤ K₂)
    (hBpos : ∀ x ∈ B, 1 ≤ x) (hCpos : ∀ y ∈ C', 1 ≤ y)
    (hBsum : B.sum = d) (hCsum : K₁ + K₂ + C'.sum = d) (hcard : B.card + C'.card + 1 = f)
    (hr1 : (B.filter (2 ≤ ·)).card = 1) (hleaf : B.card = 1 ∨ 1 ∈ B ∨ 1 ∈ C') :
    HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B (K₁ ::ₘ K₂ ::ₘ C') 1 1 K₁ K₂ := by
  rcases multiset_of_r2_eq_one hBpos hr1 with ⟨W, hW2, hBeq, hWsum⟩
  have hWd : W ≤ d := by omega
  have hsub : d - W = B.card - 1 := by omega
  have hW4 : 4 ≤ W := by omega
  let B0 : Multiset ℕ := (W - 2) ::ₘ Multiset.replicate (d - W) 1
  let C0 : Multiset ℕ := (K₁ - 1) ::ₘ (K₂ - 1) ::ₘ C'
  have hB0_pos : ∀ x ∈ B0, 0 < x := by
    intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hrep
    · omega
    · rw [Multiset.eq_of_mem_replicate hrep]; omega
  have hC0_pos : ∀ y ∈ C0, 0 < y := by
    intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy1
    · omega
    · rcases Multiset.mem_cons.mp hy1 with rfl | hyc
      · omega
      · exact hCpos y hyc
  have hBcard1 : 1 ≤ B.card := by
    have := congrArg Multiset.card hBeq; simp at this; omega
  have hB0_card : B0.card = B.card := by simp [B0, hsub]; omega
  have hC0_card : C0.card = C'.card + 2 := by simp [C0]
  have hB0_sum : B0.sum = d - 2 := by simp [B0, Multiset.sum_replicate]; omega
  have hC0_sum : C0.sum = d - 2 := by simp [C0]; omega
  have hgcd_le : (B0 + C0).gcd * (B0.card + C0.card - 1) ≤ d - 2 := by
    have hcf : B0.card + C0.card - 1 = f := by omega
    rw [hcf]
    rcases hleaf with hB1 | h1B | h1C
    · have hC0_eq_f : C0.card = f := by omega
      have hg : (B0 + C0).gcd ≤ C0.gcd := by
        have hgpos : 0 < C0.gcd := by
          by_contra h0
          have hg0 : C0.gcd = 0 := by omega
          have := Multiset.gcd_dvd (s := C0) (Multiset.mem_cons_self (K₁ - 1) ((K₂ - 1) ::ₘ C'))
          rw [hg0, zero_dvd_iff] at this; omega
        exact Nat.le_of_dvd hgpos (Multiset.dvd_gcd.mpr fun x hx =>
          Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx)))
      calc (B0 + C0).gcd * f = (B0 + C0).gcd * C0.card := by rw [hC0_eq_f]
        _ ≤ C0.gcd * C0.card := Nat.mul_le_mul_right _ hg
        _ ≤ C0.sum := multiset_gcd_mul_card_le_sum C0 hC0_pos
        _ = d - 2 := hC0_sum
    · have h1B0 : 1 ∈ B0 := by
        have hpos_sub : 0 < d - W := by
          rw [hBeq] at h1B
          rcases Multiset.mem_cons.mp h1B with hW1 | hrep
          · omega
          · have := Multiset.mem_replicate.mp hrep; omega
        exact Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
      have hg1 : (B0 + C0).gcd = 1 :=
        Nat.eq_one_of_dvd_one (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl h1B0)))
      rw [hg1, one_mul]; omega
    · have h1C0 : 1 ∈ C0 := Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h1C)
      have hg1 : (B0 + C0).gcd = 1 :=
        Nat.eq_one_of_dvd_one (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr h1C0)))
      rw [hg1, one_mul]; omega
  have hmt : HasMultiTree (d - 2) B0 C0 :=
    universal_multiTree (B0.card + C0.card) rfl Multiset.cons_ne_zero Multiset.cons_ne_zero
      hB0_pos hC0_pos hB0_sum hC0_sum hgcd_le
  rcases hmt with ⟨x0, y0, z0, _, hxyz0, htr0, _, hfx0, hfy0, hfz0, _, _⟩
  have hcf0 : B0.card + C0.card - 1 = f := by omega
  rw [hcf0] at hfx0
  have hres := hasTwoDarts_r1_1_1 (d := d) (W₁ := W) (K₁ := K₁) (K₂ := K₂)
    (a_rem := f ::ₘ Multiset.replicate (d - 2 - f) 1) (cr := C') hW4 hWd hK₁ hK₂
    ⟨x0, y0, z0, hxyz0, htr0, hfx0, hfy0, hfz0⟩
  have hax : 1 ::ₘ 1 ::ₘ f ::ₘ Multiset.replicate (d - 2 - f) 1 = f ::ₘ Multiset.replicate (d - f) 1 := by
    have hrep : d - f = (d - 2 - f) + 2 := by omega
    rw [hrep, Multiset.replicate_add]
    have h2r : Multiset.replicate 2 (1 : ℕ) = 1 ::ₘ 1 ::ₘ 0 := rfl
    rw [h2r]; simp only [← Multiset.singleton_add]; abel
  rw [hax, hsub, ← hBeq] at hres
  exact hres

/-- Helper: glue `T_a` (`C_a = {K₁}`) and `T_b` (`C_b = {K₂}`) from a strict split `B = B_a' + {W} + B_b'`. -/
private lemma twoFixed_star_from_split {d f K₁ K₂ W : ℕ} {Ba' Bb' : Multiset ℕ}
    (hK₁ : 2 ≤ K₁) (hK₂ : 2 ≤ K₂)
    (hBapos : ∀ x ∈ Ba', 1 ≤ x) (hBbpos : ∀ x ∈ Bb', 1 ≤ x)
    (hlo : Ba'.sum < K₁) (hhi : K₁ < Ba'.sum + W)
    (hsum : Ba'.sum + W + Bb'.sum = d) (hKsum : K₁ + K₂ = d)
    (hcard : Ba'.card + Bb'.card + 2 = f)
    (hsa : Ba'.card + 2 ≤ K₁) (hsb : Bb'.card + 2 ≤ K₂) :
    HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) (W ::ₘ (Ba' + Bb')) {K₁, K₂} 1 1 K₁ K₂ := by
  let wa := K₁ - Ba'.sum
  let wb := Ba'.sum + W - K₁
  have hwa : 1 ≤ wa := by omega
  have hwb : 1 ≤ wb := by omega
  have hwab : wa + wb = W := by omega
  have h1 : HasOneFixedOn K₁ (Ba'.card + 1) (wa ::ₘ Ba') {K₁} K₁ := by
    have := hasOneFixedOn_of_star_C (d := K₁) (B := wa ::ₘ Ba') hK₁
      (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hxa; omega; exact hBapos x hxa)
      (by rw [Multiset.sum_cons]; omega) (by rw [Multiset.card_cons]; omega)
    simpa [Multiset.card_cons] using this
  have h2 : HasOneFixedOn K₂ (Bb'.card + 1) (wb ::ₘ Bb') {K₂} K₂ := by
    have := hasOneFixedOn_of_star_C (d := K₂) (B := wb ::ₘ Bb') hK₂
      (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hxb; omega; exact hBbpos x hxb)
      (by rw [Multiset.sum_cons]; omega) (by rw [Multiset.card_cons]; omega)
    simpa [Multiset.card_cons] using this
  have hg := glue_two_oneFixed (by omega) (by omega) (by omega) (by omega) h1 h2
  have hax : ((Ba'.card + 1) + (Bb'.card + 1)) ::ₘ 1 ::ₘ 1 ::ₘ
      Multiset.replicate (K₁ + K₂ - ((Ba'.card + 1) + (Bb'.card + 1)) - 2) 1 =
      f ::ₘ Multiset.replicate (d - f) 1 := by
    have hf_eq : (Ba'.card + 1) + (Bb'.card + 1) = f := by omega
    have hrep : d - f = (K₁ + K₂ - f - 2) + 2 := by omega
    rw [hf_eq, hrep, Multiset.replicate_add]
    have h2r : Multiset.replicate 2 (1 : ℕ) = 1 ::ₘ 1 ::ₘ 0 := rfl
    rw [h2r]; simp only [← Multiset.singleton_add]; abel
  rw [hax, hwab, add_zero] at hg
  exact hasTwoDarts_cast hKsum hg

/-- Base `C' = 0` (`C = {K₁, K₂}`) case of `universal_multiTree_twoFixedAt` (`r₂(B) ≥ 2`). -/
private lemma twoFixed_star_base {d f K₁ K₂ : ℕ} {B : Multiset ℕ}
    (hf2 : 2 ≤ f) (hfd : f + 2 ≤ d) (hK₁ : 2 ≤ K₁) (hK₂ : 2 ≤ K₂)
    (hBpos : ∀ x ∈ B, 1 ≤ x) (hBsum : B.sum = d) (hKsum : K₁ + K₂ = d)
    (hcard : B.card + 1 = f) (hr2 : 2 ≤ (B.filter (2 ≤ ·)).card)
    (hnot22 : (∃ b ∈ B, 3 ≤ b) ∨ (3 ≤ K₁ ∧ 3 ≤ K₂))
    (hleaf : 1 ∈ B) :
    HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B {K₁, K₂} 1 1 K₁ K₂ := by
  rcases exists_two_ge2_of_r2_ge2 hr2 with ⟨b₁, b₂, hb₁2, hb₂2, hb12_le⟩
  let Bmid := B - ({b₁, b₂} : Multiset ℕ)
  have hBeq_mid : B = b₁ ::ₘ b₂ ::ₘ Bmid := by
    have h1 := multiset_add_sub_cancel_of_le hb12_le
    change ({b₁, b₂} : Multiset ℕ) + Bmid = B at h1
    rw [← h1]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  -- Check if b₁ > K₁: split with Ba' = 0, W = b₁, Bb' = b₂ ::ₘ Bmid!
  by_cases hbig : K₁ < b₁
  · have hBb_sum : (b₂ ::ₘ Bmid).sum = d - b₁ := by
      have := congrArg Multiset.sum hBeq_mid; rw [hBsum, Multiset.sum_cons] at this; omega
    have hBb_card : (b₂ ::ₘ Bmid).card = B.card - 1 := by
      have := congrArg Multiset.card hBeq_mid; rw [Multiset.card_cons] at this; omega
    have hBb_ge : (b₂ ::ₘ Bmid).card + 1 ≤ (b₂ ::ₘ Bmid).sum := by
      have hge1 : Bmid.card ≤ Bmid.sum := by
        have h1 := multiset_sum_ge_mul_card (s := Bmid) (m := 1)
          (fun x hx => hBpos x (Multiset.mem_of_le (Multiset.sub_le_self B {b₁, b₂}) hx))
        omega
      rw [Multiset.card_cons, Multiset.sum_cons]; omega
    have hres := twoFixed_star_from_split (d := d) (f := f) (K₁ := K₁) (K₂ := K₂)
      (W := b₁) (Ba' := 0) (Bb' := b₂ ::ₘ Bmid) hK₁ hK₂
      (fun _ hx => by simp at hx)
      (fun x hx => hBpos x (by rw [hBeq_mid]; exact Multiset.mem_cons_of_mem hx))
      (by simp; omega) (by simp; omega) (by simp [hBb_sum]; omega) hKsum
      (by simp [hBb_card]; omega) (by simp; omega) (by omega)
    simpa [← hBeq_mid] using hres
  · -- Put b₁ first and b₂ last: L = b₁ :: Bmid.toList ++ [b₂]
    let L : List ℕ := b₁ :: (Bmid.toList ++ [b₂])
    have hL_coe : (L : Multiset ℕ) = B := by
      rw [hBeq_mid]; dsimp only [L]
      rw [multiset_coe_cons_eq, ← Multiset.coe_add, Multiset.coe_toList, multiset_coe_cons_eq, Multiset.coe_nil]
      simp only [← Multiset.singleton_add]; abel
    have hL_sum : L.sum = d := by rw [← Multiset.sum_coe, hL_coe, hBsum]
    have hL_len : L.length = B.card := by rw [← Multiset.coe_card, hL_coe]
    have hL_pos : ∀ x ∈ L, 1 ≤ x := fun x hx => hBpos x (hL_coe ▸ Multiset.mem_coe.mpr hx)
    have hLlast : L.getLast? = some b₂ := by
      dsimp only [L]
      rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_append_of_ne_nil _ (by simp)]
      rfl
    rcases list_prefix_split L (K := K₁) (by omega) (by omega) with
      ⟨P, Q, hLPQ, hPsum, hPne, hQne⟩ | ⟨P, Q, W, hLPQW, hlo, hhi⟩
    · -- Exact hit: L = P ++ Q, P.sum = K₁, Q.sum = K₂, b₁ ∈ P, b₂ ∈ Q
      have hb₁P : b₁ ∈ P := by
        cases P with
        | nil => exact absurd rfl hPne
        | cons p ps =>
          have hhd := congrArg List.head? hLPQ
          simp [L] at hhd; rw [← hhd]; exact List.mem_cons_self
      have hb₂Q : b₂ ∈ Q := by
        have hlast := congrArg List.getLast? hLPQ
        rw [List.getLast?_append_of_ne_nil _ hQne, hLlast] at hlast
        exact List.mem_of_getLast? hlast.symm
      have hP_pos : ∀ x ∈ P, 1 ≤ x := fun x hx => hL_pos x (hLPQ ▸ List.mem_append_left Q hx)
      have hQ_pos : ∀ x ∈ Q, 1 ≤ x := fun x hx => hL_pos x (hLPQ ▸ List.mem_append_right P hx)
      have hP_ge1 : P.length + 1 ≤ P.sum := by
        have h1 : ((P : Multiset ℕ).erase b₁).card ≤ ((P : Multiset ℕ).erase b₁).sum := by
          have := multiset_sum_ge_mul_card (s := (P : Multiset ℕ).erase b₁) (m := 1) (fun x hx =>
            hP_pos x (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hx)))
          omega
        have hc := multiset_card_erase_eq (Multiset.mem_coe.mpr hb₁P)
        have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hb₁P))
        simp only [Multiset.coe_card, Multiset.sum_cons, Multiset.sum_coe] at hc hs
        omega
      have hQ_ge1 : Q.length + 1 ≤ Q.sum := by
        have h1 : ((Q : Multiset ℕ).erase b₂).card ≤ ((Q : Multiset ℕ).erase b₂).sum := by
          have := multiset_sum_ge_mul_card (s := (Q : Multiset ℕ).erase b₂) (m := 1) (fun x hx =>
            hQ_pos x (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hx)))
          omega
        have hc := multiset_card_erase_eq (Multiset.mem_coe.mpr hb₂Q)
        have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hb₂Q))
        simp only [Multiset.coe_card, Multiset.sum_cons, Multiset.sum_coe] at hc hs
        omega
      have hQsum : Q.sum = K₂ := by
        have := congrArg List.sum hLPQ; rw [List.sum_append, hL_sum, hPsum] at this; omega
      have hPQlen : P.length + Q.length = B.card := by
        have := congrArg List.length hLPQ; rw [List.length_append, hL_len] at this; omega
      have hPQ_B : (P : Multiset ℕ) + (Q : Multiset ℕ) = B := by
        rw [← hL_coe, hLPQ, Multiset.coe_add]
      -- Since 1 ∈ B and b₁, b₂ ≥ 2, P and Q cannot be all equal; furthermore P.sum - P.length + Q.sum - Q.length = d - B.card ≥ 3!
      have hex_ge2 : P.length + 2 ≤ P.sum ∨ Q.length + 2 ≤ Q.sum := by omega
      have h1PQ : 1 ∈ P ∨ 1 ∈ Q := by
        rw [← hPQ_B, Multiset.mem_add] at hleaf
        exact hleaf.imp Multiset.mem_coe.mp Multiset.mem_coe.mp
      -- Helper to close via swap x ∈ P, y ∈ Q with x > y when P.length + 2 ≤ P.sum
      have hswap_gt : ∀ x ∈ P, ∀ y ∈ Q, y < x → P.length + 2 ≤ P.sum →
          HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B {K₁, K₂} 1 1 K₁ K₂ := by
        intro x hxP y hyQ hyx hPge2
        let Ba' : Multiset ℕ := y ::ₘ ((P : Multiset ℕ).erase x)
        let Bb' : Multiset ℕ := (Q : Multiset ℕ).erase y
        have hBeq' : x ::ₘ (Ba' + Bb') = B := by
          rw [← hPQ_B]
          have h1 := Multiset.cons_erase (Multiset.mem_coe.mpr hxP)
          have h2 := Multiset.cons_erase (Multiset.mem_coe.mpr hyQ)
          rw [← h1, ← h2]; simp only [Ba', Bb', ← Multiset.singleton_add]; abel
        have hBa_sum : Ba'.sum = K₁ - x + y := by
          have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hxP))
          simp only [Multiset.sum_cons, Multiset.sum_coe] at hs
          simp only [Ba', Multiset.sum_cons]; omega
        have hBb_sum : Bb'.sum = K₂ - y := by
          have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hyQ))
          simp only [Multiset.sum_cons, Multiset.sum_coe] at hs
          dsimp only [Bb']; omega
        have hBa_card : Ba'.card = P.length := by
          simp only [Ba', Multiset.card_cons, multiset_card_erase_eq (Multiset.mem_coe.mpr hxP), Multiset.coe_card]
          have := List.length_pos_of_ne_nil hPne; omega
        have hBb_card : Bb'.card = Q.length - 1 := by
          simp only [Bb', multiset_card_erase_eq (Multiset.mem_coe.mpr hyQ), Multiset.coe_card]
        have hxle : x ≤ K₁ := by
          have := Multiset.le_sum_of_mem (Multiset.mem_coe.mpr hxP); rw [Multiset.sum_coe] at this; omega
        have hyle : y ≤ K₂ := by
          have := Multiset.le_sum_of_mem (Multiset.mem_coe.mpr hyQ); rw [Multiset.sum_coe] at this; omega
        have hy1 : 1 ≤ y := hQ_pos y hyQ
        have hQlen1 : 1 ≤ Q.length := List.length_pos_of_ne_nil hQne
        have hres := twoFixed_star_from_split (d := d) (f := f) (K₁ := K₁) (K₂ := K₂)
          (W := x) (Ba' := Ba') (Bb' := Bb') hK₁ hK₂
          (fun a ha => by rcases Multiset.mem_cons.mp ha with rfl | ha'; exact hQ_pos _ hyQ; exact hP_pos a (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase ha')))
          (fun a ha => hQ_pos a (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase ha)))
          (by omega) (by omega) (by omega) hKsum (by omega) (by omega) (by omega)
        rwa [hBeq'] at hres
      have hswap_lt : ∀ x ∈ P, ∀ y ∈ Q, x < y → Q.length + 2 ≤ Q.sum →
          HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B {K₁, K₂} 1 1 K₁ K₂ := by
        intro x hxP y hyQ hxy hQge2
        let Ba' : Multiset ℕ := (P : Multiset ℕ).erase x
        let Bb' : Multiset ℕ := x ::ₘ ((Q : Multiset ℕ).erase y)
        have hBeq' : y ::ₘ (Ba' + Bb') = B := by
          rw [← hPQ_B]
          have h1 := Multiset.cons_erase (Multiset.mem_coe.mpr hxP)
          have h2 := Multiset.cons_erase (Multiset.mem_coe.mpr hyQ)
          rw [← h1, ← h2]; simp only [Ba', Bb', ← Multiset.singleton_add]; abel
        have hBa_sum : Ba'.sum = K₁ - x := by
          have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hxP))
          simp only [Multiset.sum_cons, Multiset.sum_coe] at hs; dsimp only [Ba']; omega
        have hBb_sum : Bb'.sum = K₂ - y + x := by
          have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hyQ))
          simp only [Multiset.sum_cons, Multiset.sum_coe] at hs
          simp only [Bb', Multiset.sum_cons]; omega
        have hBa_card : Ba'.card = P.length - 1 := by
          simp only [Ba', multiset_card_erase_eq (Multiset.mem_coe.mpr hxP), Multiset.coe_card]
        have hBb_card : Bb'.card = Q.length := by
          simp only [Bb', Multiset.card_cons, multiset_card_erase_eq (Multiset.mem_coe.mpr hyQ), Multiset.coe_card]
          have := List.length_pos_of_ne_nil hQne; omega
        have hxle : x ≤ K₁ := by
          have := Multiset.le_sum_of_mem (Multiset.mem_coe.mpr hxP); rw [Multiset.sum_coe] at this; omega
        have hyle : y ≤ K₂ := by
          have := Multiset.le_sum_of_mem (Multiset.mem_coe.mpr hyQ); rw [Multiset.sum_coe] at this; omega
        have hx1 : 1 ≤ x := hP_pos x hxP
        have hPlen1 : 1 ≤ P.length := List.length_pos_of_ne_nil hPne
        have hres := twoFixed_star_from_split (d := d) (f := f) (K₁ := K₁) (K₂ := K₂)
          (W := y) (Ba' := Ba') (Bb' := Bb') hK₁ hK₂
          (fun a ha => hP_pos a (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase ha)))
          (fun a ha => by rcases Multiset.mem_cons.mp ha with rfl | ha'; exact hP_pos _ hxP; exact hQ_pos a (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase ha')))
          (by omega) (by omega) (by omega) hKsum (by omega) (by omega) (by omega)
        rwa [hBeq'] at hres
      rcases hex_ge2 with hPge2 | hQge2
      · by_cases hgt : ∃ x ∈ P, ∃ y ∈ Q, y < x
        · rcases hgt with ⟨x, hxP, y, hyQ, hyx⟩; exact hswap_gt x hxP y hyQ hyx hPge2
        · push Not at hgt
          -- All x ∈ P ≤ all y ∈ Q; since b₁ ∈ P (≥ 2) and 1 ∈ P ∨ 1 ∈ Q, must have 1 ∈ P and 2 ≤ all y ∈ Q!
          have h1P : 1 ∈ P := by
            rcases h1PQ with h | h
            · exact h
            · have := hgt b₁ hb₁P 1 h; omega
          have hQge2' : Q.length + 2 ≤ Q.sum := by
            by_cases hQ1 : Q.length = 1
            · cases Q with
              | nil => simp at hQ1
              | cons q0 qs =>
                cases qs with
                | cons _ _ => simp at hQ1
                | nil =>
                  simp only [List.mem_singleton] at hb₂Q; subst hb₂Q
                  by_cases hb2_3 : 3 ≤ b₂
                  · simp; omega
                  · exfalso
                    rcases hnot22 with ⟨b, hbB, hb3⟩ | ⟨_, hK23⟩
                    · rw [← hPQ_B, Multiset.mem_add] at hbB
                      rcases hbB with hbP | hbQ
                      · have := hgt b (Multiset.mem_coe.mp hbP) b₂ (by simp); omega
                      · simp at hbQ; omega
                    · simp at hQsum; omega
            · have hQlen2 : 2 ≤ Q.length := by have := List.length_pos_of_ne_nil hQne; omega
              have hall2 : ∀ y ∈ Q, 2 ≤ y := fun y hy => by have := hgt b₁ hb₁P y hy; omega
              have hmul := list_length_mul_le_sum hall2
              omega
          exact hswap_lt 1 h1P b₂ hb₂Q (by omega) hQge2'
      · by_cases hlt' : ∃ x ∈ P, ∃ y ∈ Q, x < y
        · rcases hlt' with ⟨x, hxP, y, hyQ, hxy⟩; exact hswap_lt x hxP y hyQ hxy hQge2
        · push Not at hlt'
          have h1Q : 1 ∈ Q := by
            rcases h1PQ with h | h
            · have := hlt' 1 h b₂ hb₂Q; omega
            · exact h
          have hPge2' : P.length + 2 ≤ P.sum := by
            by_cases hP1 : P.length = 1
            · cases P with
              | nil => simp at hP1
              | cons p0 ps =>
                cases ps with
                | cons _ _ => simp at hP1
                | nil =>
                  simp only [List.mem_singleton] at hb₁P; subst hb₁P
                  by_cases hb1_3 : 3 ≤ b₁
                  · simp; omega
                  · exfalso
                    rcases hnot22 with ⟨b, hbB, hb3⟩ | ⟨hK13, _⟩
                    · rw [← hPQ_B, Multiset.mem_add] at hbB
                      rcases hbB with hbP | hbQ
                      · simp at hbP; omega
                      · have := hlt' b₁ (by simp) b (Multiset.mem_coe.mp hbQ); omega
                    · simp at hPsum; omega
            · have hPlen2 : 2 ≤ P.length := by have := List.length_pos_of_ne_nil hPne; omega
              have hall2 : ∀ x ∈ P, 2 ≤ x := fun x hx => by have := hlt' x hx b₂ hb₂Q; omega
              have hmul := list_length_mul_le_sum hall2
              omega
          exact hswap_gt b₁ hb₁P 1 h1Q (by omega) hPge2'
    · -- Strict crossing: L = P ++ W :: Q, P.sum < K₁ < P.sum + W
      have hPne : P ≠ [] := by
        intro h0; subst h0; simp only [List.nil_append] at hLPQW
        have hhd := congrArg List.head? hLPQW; simp [L] at hhd
        rw [← hhd] at hhi; simp at hhi; omega
      have hb₁P : b₁ ∈ P := by
        cases P with
        | nil => exact absurd rfl hPne
        | cons p ps =>
          have hhd := congrArg List.head? hLPQW; simp [L] at hhd; rw [← hhd]; exact List.mem_cons_self
      have hP_pos : ∀ x ∈ P, 1 ≤ x := fun x hx => hL_pos x (hLPQW ▸ List.mem_append_left _ hx)
      have hQ_pos : ∀ x ∈ Q, 1 ≤ x := fun x hx => hL_pos x (hLPQW ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx))
      have hP_ge1 : P.length + 1 ≤ P.sum := by
        have h1 : ((P : Multiset ℕ).erase b₁).card ≤ ((P : Multiset ℕ).erase b₁).sum := by
          have := multiset_sum_ge_mul_card (s := (P : Multiset ℕ).erase b₁) (m := 1) (fun x hx =>
            hP_pos x (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hx)))
          omega
        have hc := multiset_card_erase_eq (Multiset.mem_coe.mpr hb₁P)
        have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hb₁P))
        simp only [Multiset.coe_card, Multiset.sum_cons, Multiset.sum_coe] at hc hs; omega
      have hQ_sb : Q.length + 2 ≤ K₂ := by
        by_cases hQnil : Q = []
        · subst hQnil; simp; omega
        · have hb₂Q : b₂ ∈ Q := by
            have hlast := congrArg List.getLast? hLPQW
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_of_ne_nil hQnil, hLlast] at hlast
            exact List.mem_of_getLast? hlast.symm
          have hQ_ge1 : Q.length + 1 ≤ Q.sum := by
            have h1 : ((Q : Multiset ℕ).erase b₂).card ≤ ((Q : Multiset ℕ).erase b₂).sum := by
              have := multiset_sum_ge_mul_card (s := (Q : Multiset ℕ).erase b₂) (m := 1) (fun x hx =>
                hQ_pos x (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hx)))
              omega
            have hc := multiset_card_erase_eq (Multiset.mem_coe.mpr hb₂Q)
            have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hb₂Q))
            simp only [Multiset.coe_card, Multiset.sum_cons, Multiset.sum_coe] at hc hs; omega
          have hsum_all := congrArg List.sum hLPQW
          rw [hL_sum, List.sum_append, List.sum_cons] at hsum_all
          omega
      have hBeq' : W ::ₘ ((P : Multiset ℕ) + (Q : Multiset ℕ)) = B := by
        rw [← hL_coe, hLPQW, ← Multiset.coe_add, multiset_coe_cons_eq]
        simp only [← Multiset.singleton_add]; abel
      have hsum_all := congrArg List.sum hLPQW
      rw [hL_sum, List.sum_append, List.sum_cons] at hsum_all
      have hlen_all := congrArg List.length hLPQW
      rw [hL_len, List.length_append, List.length_cons] at hlen_all
      have hres := twoFixed_star_from_split (d := d) (f := f) (K₁ := K₁) (K₂ := K₂)
        (W := W) (Ba' := (P : Multiset ℕ)) (Bb' := (Q : Multiset ℕ)) hK₁ hK₂
        (fun x hx => hP_pos x (Multiset.mem_coe.mp hx))
        (fun x hx => hQ_pos x (Multiset.mem_coe.mp hx))
        (by rw [Multiset.sum_coe]; exact hlo) (by rw [Multiset.sum_coe]; exact hhi)
        (by simp only [Multiset.sum_coe]; omega) hKsum
        (by simp only [Multiset.coe_card]; omega)
        (by simp only [Multiset.coe_card]; omega)
        (by simp only [Multiset.coe_card]; exact hQ_sb)
      rwa [hBeq'] at hres

/-- Helper: glue `T_a` (`C_a = {K₁}`, star) and `T_b` (`C_b = K₂ ::ₘ C'`, leaf-guarded or `|B_b| = 1`)
    from a split `B = Ba' + {W} + Bb'`. -/
private lemma twoFixed_star_leaf_split {d f K₁ K₂ W : ℕ} {Ba' Bb' C' : Multiset ℕ}
    (hK₁ : 2 ≤ K₁) (hK₂ : 2 ≤ K₂) (hC'ne : C' ≠ 0)
    (hBapos : ∀ x ∈ Ba', 1 ≤ x) (hBbpos : ∀ x ∈ Bb', 1 ≤ x) (hCpos : ∀ y ∈ C', 1 ≤ y)
    (hlo : Ba'.sum < K₁) (hhi : K₁ < Ba'.sum + W)
    (hsumB : Ba'.sum + W + Bb'.sum = d) (hsumC : K₁ + K₂ + C'.sum = d)
    (hcard : Ba'.card + Bb'.card + C'.card + 2 = f)
    (hsa : Ba'.card + 2 ≤ K₁) (hsb : Bb'.card + C'.card + 2 ≤ d - K₁)
    (hTb_ok : Bb' = 0 ∨ ∃ w ∈ (Ba'.sum + W - K₁) ::ₘ Bb', 2 ≤ w ∧ 5 ≤ w + K₂ ∧
      (1 ∈ ((Ba'.sum + W - K₁) ::ₘ Bb').erase w ∨ 1 ∈ C')) :
    HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) (W ::ₘ (Ba' + Bb')) (K₁ ::ₘ K₂ ::ₘ C') 1 1 K₁ K₂ := by
  let wa := K₁ - Ba'.sum
  let wb := Ba'.sum + W - K₁
  have hwa : 1 ≤ wa := by omega
  have hwb : 1 ≤ wb := by omega
  have hwab : wa + wb = W := by omega
  have h1 : HasOneFixedOn K₁ (Ba'.card + 1) (wa ::ₘ Ba') {K₁} K₁ := by
    have := hasOneFixedOn_of_star_C (d := K₁) (B := wa ::ₘ Ba') hK₁
      (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hxa; omega; exact hBapos x hxa)
      (by rw [Multiset.sum_cons]; omega) (by rw [Multiset.card_cons]; omega)
    simpa [Multiset.card_cons] using this
  have h2 : HasOneFixedOn (d - K₁) (Bb'.card + C'.card + 1) (wb ::ₘ Bb') (K₂ ::ₘ C') K₂ := by
    rcases hTb_ok with rfl | ⟨w, hwB, hw2, hwK, hleaf⟩
    · have hwb_eq : wb = d - K₁ := by simp at hsumB; omega
      rw [hwb_eq]
      have := hasOneFixedOn_of_star_B (d := d - K₁) (K := K₂) (C' := C') hK₂ hCpos (by omega) (by simp at hsb; omega)
      simpa using this
    · have hBb_pos' : ∀ x ∈ (wb ::ₘ Bb'), 0 < x := fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hxb; omega; exact hBbpos x hxb
      have hBb_eq : w ::ₘ (wb ::ₘ Bb').erase w = wb ::ₘ Bb' := Multiset.cons_erase hwB
      have hC'card : 1 ≤ C'.card := Multiset.card_pos.mpr hC'ne
      have hB'card : ((wb ::ₘ Bb').erase w).card = Bb'.card := by
        rw [multiset_card_erase_eq hwB, Multiset.card_cons]; omega
      have hB'sum : w + ((wb ::ₘ Bb').erase w).sum = d - K₁ := by
        have := congrArg Multiset.sum hBb_eq; rw [Multiset.sum_cons, Multiset.sum_cons] at this; omega
      by_cases hBb0 : Bb' = 0
      · subst hBb0
        have hwb_eq : wb = d - K₁ := by simp at hsumB; omega
        rw [hwb_eq]
        have := hasOneFixedOn_of_star_B (d := d - K₁) (K := K₂) (C' := C') hK₂ hCpos (by omega) (by simp at hsb; omega)
        simpa using this
      · have hBb_card1 : 1 ≤ Bb'.card := Multiset.card_pos.mpr hBb0
        rw [← hBb_eq]
        exact hasOneFixedOn_of_leaf (d := d - K₁) (f := Bb'.card + C'.card + 1) (w := w) (K := K₂)
          (B' := (wb ::ₘ Bb').erase w) (C' := C') (by omega) hsb hw2 hK₂ hwK
          (fun x hx => hBb_pos' x (Multiset.mem_of_mem_erase hx)) hCpos
          (by omega) hB'sum (by omega) hleaf
  have h1' : HasOneFixedOn K₁ (Ba'.card + 1) (wa ::ₘ Ba') (K₁ ::ₘ 0) K₁ := h1
  have hg := glue_two_oneFixed (by omega) (by omega) (by omega) (by omega) h1' h2
  have hK1_le : K₁ ≤ d := by omega
  have hd_eq : K₁ + (d - K₁) = d := by omega
  have hax : ((Ba'.card + 1) + (Bb'.card + C'.card + 1)) ::ₘ 1 ::ₘ 1 ::ₘ
      Multiset.replicate (K₁ + (d - K₁) - ((Ba'.card + 1) + (Bb'.card + C'.card + 1)) - 2) 1 =
      f ::ₘ Multiset.replicate (d - f) 1 := by
    have hf_eq : (Ba'.card + 1) + (Bb'.card + C'.card + 1) = f := by omega
    have hrep : d - f = (d - f - 2) + 2 := by omega
    rw [hf_eq, hd_eq, hrep, Multiset.replicate_add]
    have h2r : Multiset.replicate 2 (1 : ℕ) = 1 ::ₘ 1 ::ₘ 0 := rfl
    rw [h2r]; simp only [← Multiset.singleton_add]; abel
  rw [hax, hwab, zero_add] at hg
  exact hasTwoDarts_cast hd_eq hg

/-- Subcase 2b (`C'.count 1 = 1`, `1 ∉ B`, `2 ∉ B`, `r₂(B) ≥ 2`, so every `b ∈ B` has `3 ≤ b`). -/
private lemma twoFixed_case2b {d f K₁ K₂ : ℕ} {B C' : Multiset ℕ}
    (_hf2 : 2 ≤ f) (hfd : f + 2 ≤ d) (hK₁ : 2 ≤ K₁) (hK₂ : 2 ≤ K₂)
    (hBall3 : ∀ x ∈ B, 3 ≤ x) (hCpos : ∀ y ∈ C', 1 ≤ y)
    (hBsum : B.sum = d) (hCsum : K₁ + K₂ + C'.sum = d) (hcard : B.card + C'.card + 1 = f)
    (_hBcard2 : 2 ≤ B.card) (h1C : 1 ∈ C') (hc1C : C'.count 1 = 1) :
    HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B (K₁ ::ₘ K₂ ::ₘ C') 1 1 K₁ K₂ := by
  have hC'ne : C' ≠ 0 := fun h0 => by rw [h0] at h1C; simp at h1C
  let Cr1 := C'.erase 1
  have hC'eq : 1 ::ₘ Cr1 = C' := Multiset.cons_erase h1C
  have hCr1_ge2 : ∀ y ∈ Cr1, 2 ≤ y := by
    intro y hy
    have hypos := hCpos y (Multiset.mem_of_mem_erase hy)
    by_contra hlt
    have hy1 : y = 1 := by omega
    subst hy1
    have hcnt : 2 ≤ C'.count 1 := by
      dsimp only [Cr1] at hy
      have h1 := Multiset.count_erase_self 1 C'
      have h2 := Multiset.count_pos.mpr hy
      omega
    omega
  have hC'_ge : 2 * C'.card - 1 ≤ C'.sum := by
    have h2 : 2 * Cr1.card ≤ Cr1.sum := by
      have := multiset_sum_ge_mul_card hCr1_ge2; omega
    have hc := congrArg Multiset.card hC'eq; rw [Multiset.card_cons] at hc
    have hs := congrArg Multiset.sum hC'eq; rw [Multiset.sum_cons] at hs
    omega
  -- Helper: any strict split `B = Ba' + {W} + Bb'` at `Ka` (with `Kb` on `T_b`) closes immediately!
  have hstrict : ∀ (Ka Kb W : ℕ) (Ba' Bb' : Multiset ℕ),
      2 ≤ Ka → 2 ≤ Kb → Ka + Kb + C'.sum = d →
      W ::ₘ (Ba' + Bb') = B → Ba'.sum < Ka → Ka < Ba'.sum + W →
      Ba'.card + 2 ≤ Ka →
      HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B (Ka ::ₘ Kb ::ₘ C') 1 1 Ka Kb := by
    intro Ka Kb W Ba' Bb' hKa hKb hKsum' hBeq hlo hhi hsa
    have hBapos : ∀ x ∈ Ba', 3 ≤ x := fun x hx =>
      hBall3 x (hBeq ▸ Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
    have hBbpos : ∀ x ∈ Bb', 3 ≤ x := fun x hx =>
      hBall3 x (hBeq ▸ Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
    have hsumB : Ba'.sum + W + Bb'.sum = d := by
      have := congrArg Multiset.sum hBeq; rw [Multiset.sum_cons, Multiset.sum_add, hBsum] at this; omega
    have hcardB : Ba'.card + Bb'.card + 1 = B.card := by
      have := congrArg Multiset.card hBeq; rw [Multiset.card_cons, Multiset.card_add] at this; omega
    have hBb_3 : 3 * Bb'.card ≤ Bb'.sum := by
      have := multiset_sum_ge_mul_card hBbpos; omega
    have hsb : Bb'.card + C'.card + 2 ≤ d - Ka := by
      have h1 : d - Ka = Kb + C'.sum := by omega
      have h2 : d - Ka = (Ba'.sum + W - Ka) + Bb'.sum := by omega
      have hCcard1 : 1 ≤ C'.card := Multiset.card_pos.mpr hC'ne
      by_cases hBb0 : Bb' = 0
      · subst hBb0; simp only [Multiset.card_zero, zero_add]; omega
      · have hBb1 : 1 ≤ Bb'.card := Multiset.card_pos.mpr hBb0
        omega
    have hTb_ok : Bb' = 0 ∨ ∃ w ∈ (Ba'.sum + W - Ka) ::ₘ Bb', 2 ≤ w ∧ 5 ≤ w + Kb ∧
        (1 ∈ ((Ba'.sum + W - Ka) ::ₘ Bb').erase w ∨ 1 ∈ C') := by
      by_cases hBb0 : Bb' = 0
      · exact Or.inl hBb0
      · right
        rcases Multiset.exists_mem_of_ne_zero hBb0 with ⟨w, hwBb⟩
        have hw3 : 3 ≤ w := hBbpos w hwBb
        exact ⟨w, Multiset.mem_cons_of_mem hwBb, by omega, by omega, Or.inr h1C⟩
    have hres := twoFixed_star_leaf_split (d := d) (f := f) (K₁ := Ka) (K₂ := Kb)
      (W := W) (Ba' := Ba') (Bb' := Bb') (C' := C') hKa hKb hC'ne
      (fun x hx => by have := hBapos x hx; omega) (fun x hx => by have := hBbpos x hx; omega) hCpos
      hlo hhi hsumB hKsum' (by omega) hsa hsb hTb_ok
    rwa [hBeq] at hres
  -- Prefix split of B.toList at K₁
  let L := B.toList
  have hL_coe : (L : Multiset ℕ) = B := Multiset.coe_toList B
  have hL_sum : L.sum = d := by rw [← Multiset.sum_coe, hL_coe, hBsum]
  rcases list_prefix_split L (K := K₁) (by omega) (by omega) with
    ⟨P, Q, hLPQ, hPsum, hPne, hQne⟩ | ⟨P, Q, W, hLPQW, hlo, hhi⟩
  · -- Exact hit L = P ++ Q with P.sum = K₁
    have hPQ_B : (P : Multiset ℕ) + (Q : Multiset ℕ) = B := by rw [← hL_coe, hLPQ, Multiset.coe_add]
    have hP3 : ∀ x ∈ P, 3 ≤ x := fun x hx => hBall3 x (hPQ_B ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx)))
    have hQ3 : ∀ y ∈ Q, 3 ≤ y := fun y hy => hBall3 y (hPQ_B ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy)))
    by_cases hne_const : ∃ x ∈ P, ∃ y ∈ Q, x ≠ y
    · rcases hne_const with ⟨x, hxP, y, hyQ, hxy⟩
      have hxle : x ≤ K₁ := by
        have := Multiset.le_sum_of_mem (Multiset.mem_coe.mpr hxP); rw [Multiset.sum_coe] at this; omega
      have hP_3 : 3 * P.length ≤ P.sum := by
        have := list_length_mul_le_sum hP3; omega
      have hPlen1 : 1 ≤ P.length := List.length_pos_of_ne_nil hPne
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · -- x < y: Ba' = P \ {x}, W = y, Bb' = x :: (Q \ {y})
        let Ba' : Multiset ℕ := (P : Multiset ℕ).erase x
        let Bb' : Multiset ℕ := x ::ₘ ((Q : Multiset ℕ).erase y)
        have hBeq : y ::ₘ (Ba' + Bb') = B := by
          rw [← hPQ_B, ← Multiset.cons_erase (Multiset.mem_coe.mpr hxP),
            ← Multiset.cons_erase (Multiset.mem_coe.mpr hyQ)]
          simp only [Ba', Bb', ← Multiset.singleton_add]; abel
        have hBa_sum : Ba'.sum = K₁ - x := by
          have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hxP))
          simp only [Multiset.sum_cons, Multiset.sum_coe] at hs; dsimp only [Ba']; omega
        have hBa_card : Ba'.card = P.length - 1 := by
          simp only [Ba', multiset_card_erase_eq (Multiset.mem_coe.mpr hxP), Multiset.coe_card]
        exact hstrict K₁ K₂ y Ba' Bb' hK₁ hK₂ hCsum hBeq (by have := hP3 x hxP; omega) (by omega) (by omega)
      · -- y < x: Ba' = y :: (P \ {x}), W = x, Bb' = Q \ {y}
        let Ba' : Multiset ℕ := y ::ₘ ((P : Multiset ℕ).erase x)
        let Bb' : Multiset ℕ := (Q : Multiset ℕ).erase y
        have hBeq : x ::ₘ (Ba' + Bb') = B := by
          rw [← hPQ_B, ← Multiset.cons_erase (Multiset.mem_coe.mpr hxP),
            ← Multiset.cons_erase (Multiset.mem_coe.mpr hyQ)]
          simp only [Ba', Bb', ← Multiset.singleton_add]; abel
        have hBa_sum : Ba'.sum = K₁ - x + y := by
          have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hxP))
          simp only [Multiset.sum_cons, Multiset.sum_coe] at hs
          simp only [Ba', Multiset.sum_cons]; omega
        have hBa_card : Ba'.card = P.length := by
          simp only [Ba', Multiset.card_cons, multiset_card_erase_eq (Multiset.mem_coe.mpr hxP), Multiset.coe_card]
          omega
        exact hstrict K₁ K₂ x Ba' Bb' hK₁ hK₂ hCsum hBeq (by omega) (by have := hQ3 y hyQ; omega) (by omega)
    · -- Constant B = replicate m w (w ≥ 3) and w ∣ K₁!
      push Not at hne_const
      rcases List.exists_mem_of_ne_nil P hPne with ⟨w, hwP⟩
      rcases List.exists_mem_of_ne_nil Q hQne with ⟨q0, hq0Q⟩
      have hwq0 : w = q0 := hne_const w hwP q0 hq0Q
      have hB_const : ∀ z ∈ B, z = w := by
        intro z hz; rw [← hPQ_B, Multiset.mem_add] at hz
        rcases hz with hzP | hzQ
        · exact (hne_const z (Multiset.mem_coe.mp hzP) q0 hq0Q).trans hwq0.symm
        · exact (hne_const w hwP z (Multiset.mem_coe.mp hzQ)).symm
      have hB_rep : B = Multiset.replicate B.card w := Multiset.eq_replicate.mpr ⟨rfl, hB_const⟩
      have hw3 : 3 ≤ w := hBall3 w (hPQ_B ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hwP)))
      have hd_mw : d = B.card * w := by
        have := congrArg Multiset.sum hB_rep; simp [Multiset.sum_replicate, hBsum] at this; omega
      have hK1_eq : K₁ = P.length * w := by
        have hP_const : ∀ x ∈ P, x = w := fun x hx => (hne_const x hx q0 hq0Q).trans hwq0.symm
        have hP_rep : (P : Multiset ℕ) = Multiset.replicate P.length w :=
          Multiset.eq_replicate.mpr ⟨by simp, fun x hx => hP_const x (Multiset.mem_coe.mp hx)⟩
        have := congrArg Multiset.sum hP_rep; simp [Multiset.sum_replicate, Multiset.sum_coe, hPsum] at this; omega
      have hPlen1 : 1 ≤ P.length := List.length_pos_of_ne_nil hPne
      -- Check if w ∣ K₂
      by_cases hwK2 : w ∣ K₂
      · -- Both w ∣ K₁ and w ∣ K₂! Split at da = K₁ + 1 with C_a = {K₁, 1} and C_b = K₂ :: Cr1!
        rcases hwK2 with ⟨k2, hk2⟩
        have hk2_pos : 1 ≤ k2 := by
          by_contra h0
          have hk2_0 : k2 = 0 := by omega
          subst hk2_0; simp at hk2; omega
        have hCr1_ne : Cr1 ≠ 0 := by
          intro h0
          have hC1 : C' = {1} := by rw [← hC'eq, h0]; rfl
          rw [hC1, Multiset.sum_singleton] at hCsum
          have hmod : (P.length * w + w * k2 + 1) % w = 1 := by
            have : P.length * w + w * k2 + 1 = (P.length + k2) * w + 1 := by ring
            rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hmod0 : d % w = 0 := by rw [hd_mw, Nat.mul_mod_left]
          have hdeq : P.length * w + w * k2 + 1 = d := by omega
          rw [hdeq, hmod0] at hmod; omega
        have hk_lt : P.length + 1 < B.card := by
          have hCr1_sum : 2 ≤ Cr1.sum := by
            rcases Multiset.exists_mem_of_ne_zero hCr1_ne with ⟨z, hz⟩
            exact le_trans (hCr1_ge2 z hz) (Multiset.le_sum_of_mem hz)
          have hC'sum_eq : C'.sum = 1 + Cr1.sum := by
            have := congrArg Multiset.sum hC'eq; rw [Multiset.sum_cons] at this; omega
          have hlt_mul : (P.length + 1) * w < B.card * w := by
            have hmul_add : (P.length + 1) * w = P.length * w + w := by ring
            have h1 : P.length * w + w * k2 + 1 + Cr1.sum = B.card * w := by omega
            have h2 : w ≤ w * k2 := Nat.le_mul_of_pos_right w hk2_pos
            omega
          exact Nat.lt_of_mul_lt_mul_right hlt_mul
        -- Build T_a (da = K₁ + 1, fa = P.length + 2, Ba = 1 :: replicate P.length w, Ca = {K₁, 1})
        let Ba_a : Multiset ℕ := 1 ::ₘ Multiset.replicate P.length w
        have hP3w : 3 * P.length ≤ P.length * w := by
          have := Nat.mul_le_mul_left P.length hw3; omega
        have hTa : HasOneFixedOn (K₁ + 1) (P.length + 2) Ba_a (K₁ ::ₘ {1}) K₁ := by
          have hBa_eq : w ::ₘ (1 ::ₘ Multiset.replicate (P.length - 1) w) = Ba_a := by
            have hrep : P.length = (P.length - 1) + 1 := by omega
            dsimp [Ba_a]; conv_rhs => rw [hrep, Multiset.replicate_add, Multiset.replicate_one]
            simp only [← Multiset.singleton_add]; abel
          rw [← hBa_eq]
          exact hasOneFixedOn_of_leaf (d := K₁ + 1) (f := P.length + 2) (w := w) (K := K₁)
            (B' := 1 ::ₘ Multiset.replicate (P.length - 1) w) (C' := {1})
            (by omega) (by omega)
            (by omega) hK₁ (by omega)
            (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hrep; omega; rw [Multiset.eq_of_mem_replicate hrep]; omega)
            (fun y hy => by rw [Multiset.mem_singleton.mp hy]; omega)
            (by simp; omega)
            (by
              simp [Multiset.sum_replicate]
              have hmul : (P.length - 1) * w + w = P.length * w := by
                rw [← Nat.add_one_mul, Nat.sub_add_cancel hPlen1]
              omega)
            (by simp) (Or.inr (Multiset.mem_singleton_self 1))
        -- Build T_b (db = d - K₁ - 1, fb = (B.card - P.length) + Cr1.card, Bb = (w - 1) :: replicate (B.card - P.length - 1) w, Cb = K₂ :: Cr1)
        let m2 := B.card - P.length
        let Bb_rem : Multiset ℕ := Multiset.replicate (m2 - 1) w
        have hm2_ge2 : 2 ≤ m2 := by omega
        have hdb_eq : d - (K₁ + 1) = m2 * w - 1 := by
          have : m2 * w + P.length * w = B.card * w := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega
        have hCr1_card_eq : Cr1.card = C'.card - 1 := by
          have := congrArg Multiset.card hC'eq; rw [Multiset.card_cons] at this; omega
        have hCr1_2 : 2 * Cr1.card ≤ Cr1.sum := by
          have := multiset_sum_ge_mul_card hCr1_ge2; omega
        have hdb_K2 : d - (K₁ + 1) = K₂ + Cr1.sum := by
          have := congrArg Multiset.sum hC'eq; rw [Multiset.sum_cons] at this; omega
        have hK2w : w ≤ K₂ := by rw [hk2]; exact Nat.le_mul_of_pos_right w hk2_pos
        have hm2_3 : 3 * m2 ≤ m2 * w := by
          have := Nat.mul_le_mul_left m2 hw3; omega
        have hmw : m2 * 2 + (w - 2) * 2 ≤ m2 * w := by
          have hm2_eq : m2 = (m2 - 2) + 2 := by omega
          have hw_eq : w = (w - 2) + 2 := by omega
          have h3 : (m2 - 2) * (w - 2) + 2 * ((m2 - 2) + 2) + 2 * ((w - 2) + 2) =
              ((m2 - 2) + 2) * ((w - 2) + 2) + 4 := by ring
          rw [← hm2_eq, ← hw_eq] at h3
          omega
        have hsb_w : w - 1 ≤ (d - (K₁ + 1)) - (m2 + Cr1.card) + 1 := by omega
        have hgcd_Tb : (Bb_rem + ((K₂ - (w - 1)) ::ₘ Cr1)).gcd * (m2 + Cr1.card - 1) ≤ (d - (K₁ + 1)) - (w - 1) := by
          have hw_in : w ∈ Bb_rem + ((K₂ - (w - 1)) ::ₘ Cr1) :=
            Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
          have hkw_in : K₂ - (w - 1) ∈ Bb_rem + ((K₂ - (w - 1)) ::ₘ Cr1) :=
            Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))
          have hdg1 : (Bb_rem + ((K₂ - (w - 1)) ::ₘ Cr1)).gcd ∣ w := Multiset.gcd_dvd hw_in
          have hdg2 : (Bb_rem + ((K₂ - (w - 1)) ::ₘ Cr1)).gcd ∣ K₂ - (w - 1) := Multiset.gcd_dvd hkw_in
          have hdg_K2 : (Bb_rem + ((K₂ - (w - 1)) ::ₘ Cr1)).gcd ∣ K₂ := by
            conv_rhs => rw [hk2]
            exact dvd_mul_of_dvd_left hdg1 k2
          have hdg_1 : (Bb_rem + ((K₂ - (w - 1)) ::ₘ Cr1)).gcd ∣ 1 := by
            have heq : (K₂ - (w - 1)) + w = K₂ + 1 := by omega
            have hsum_d := dvd_add hdg2 hdg1
            rw [heq] at hsum_d
            exact (Nat.dvd_add_right hdg_K2).mp hsum_d
          rw [Nat.eq_one_of_dvd_one hdg_1, one_mul]; omega
        have hTb : HasOneFixedOn (d - (K₁ + 1)) (m2 + Cr1.card) ((w - 1) ::ₘ Bb_rem) (K₂ ::ₘ Cr1) K₂ := by
          exact hasOneFixedOn_of_iter_opA_1v (d := d - (K₁ + 1)) (f := m2 + Cr1.card) (w := w - 1) (K := K₂)
            (B' := Bb_rem) (C' := Cr1) (by omega) (by omega) (by omega) (by simp [Bb_rem]; omega)
            hsb_w (by intro h0; have := congrArg Multiset.card h0; simp [Bb_rem] at this; omega)
            (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; omega)
            (fun y hy => by have := hCr1_ge2 y hy; omega)
            (by
              simp [Bb_rem, Multiset.sum_replicate]
              have hmul : (m2 - 1) * w + w = m2 * w := by
                rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
              omega)
            hdb_K2.symm hgcd_Tb
        have hg := glue_two_oneFixed (by omega) (by omega) (by omega) (by omega) hTa hTb
        have hd_eq : (K₁ + 1) + (d - (K₁ + 1)) = d := by omega
        have hf_eq : (P.length + 2) + (m2 + Cr1.card) = f := by
          have := Multiset.card_pos.mpr hC'ne
          dsimp only [m2]; omega
        have hax : ((P.length + 2) + (m2 + Cr1.card)) ::ₘ 1 ::ₘ 1 ::ₘ
            Multiset.replicate ((K₁ + 1) + (d - (K₁ + 1)) - ((P.length + 2) + (m2 + Cr1.card)) - 2) 1 =
            f ::ₘ Multiset.replicate (d - f) 1 := by
          have hrep : d - f = (d - f - 2) + 2 := by omega
          rw [hf_eq, hd_eq, hrep, Multiset.replicate_add]
          have h2r : Multiset.replicate 2 (1 : ℕ) = 1 ::ₘ 1 ::ₘ 0 := rfl
          rw [h2r]; simp only [← Multiset.singleton_add]; abel
        have hBy : (1 + (w - 1)) ::ₘ (Multiset.replicate P.length w + Bb_rem) = B := by
          rw [show 1 + (w - 1) = w by omega, hB_rep]
          dsimp [Bb_rem]; rw [← Multiset.replicate_add]
          have hlen : B.card = (P.length + (m2 - 1)) + 1 := by omega
          conv_rhs => rw [hlen, Multiset.replicate_add, Multiset.replicate_one, add_comm, Multiset.singleton_add]
        have hCz : K₁ ::ₘ K₂ ::ₘ ({1} + Cr1) = K₁ ::ₘ K₂ ::ₘ C' := by
          rw [Multiset.singleton_add, hC'eq]
        rw [hax, hBy, hCz] at hg
        exact hasTwoDarts_cast hd_eq hg
      · -- ¬ (w ∣ K₂): prefix split of L = B.toList at K₂ MUST be strict!
        rcases list_prefix_split L (K := K₂) (by omega) (by omega) with
          ⟨P2, Q2, hLPQ2, hP2sum, _, _⟩ | ⟨P2, Q2, W2, hLPQW2, hlo2, hhi2⟩
        · exfalso
          have hP2_const : ∀ x ∈ P2, x = w := fun x hx =>
            hB_const x (hL_coe ▸ Multiset.mem_coe.mpr (hLPQ2 ▸ List.mem_append_left _ hx))
          have hP2_rep : (P2 : Multiset ℕ) = Multiset.replicate P2.length w :=
            Multiset.eq_replicate.mpr ⟨by simp, fun x hx => hP2_const x (Multiset.mem_coe.mp hx)⟩
          have hsum2 := congrArg Multiset.sum hP2_rep
          simp [Multiset.sum_replicate, Multiset.sum_coe, hP2sum] at hsum2
          exact hwK2 ⟨P2.length, by rw [hsum2, Nat.mul_comm]⟩
        · have hBeq2 : W2 ::ₘ ((P2 : Multiset ℕ) + (Q2 : Multiset ℕ)) = B := by
            rw [← hL_coe, hLPQW2, ← Multiset.coe_add, multiset_coe_cons_eq]
            simp only [← Multiset.singleton_add]; abel
          have hP2_3 : 3 * P2.length ≤ P2.sum := by
            have h3 : ∀ x ∈ P2, 3 ≤ x := fun x hx =>
              hBall3 x (hBeq2 ▸ Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx))))
            have := list_length_mul_le_sum h3; omega
          have hres := hstrict K₂ K₁ W2 (P2 : Multiset ℕ) (Q2 : Multiset ℕ) hK₂ hK₁ (by omega) hBeq2
            (by rw [Multiset.sum_coe]; exact hlo2) (by rw [Multiset.sum_coe]; exact hhi2)
            (by simp only [Multiset.coe_card]; omega)
          exact hasTwoDarts_11_swap_K hres
  · -- Strict crossing L = P ++ W :: Q at K₁
    have hBeq : W ::ₘ ((P : Multiset ℕ) + (Q : Multiset ℕ)) = B := by
      rw [← hL_coe, hLPQW, ← Multiset.coe_add, multiset_coe_cons_eq]
      simp only [← Multiset.singleton_add]; abel
    have hP3 : 3 * P.length ≤ P.sum := by
      have h3 : ∀ x ∈ P, 3 ≤ x := fun x hx =>
        hBall3 x (hBeq ▸ Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx))))
      have := list_length_mul_le_sum h3; omega
    exact hstrict K₁ K₂ W (P : Multiset ℕ) (Q : Multiset ℕ) hK₁ hK₂ hCsum hBeq
      (by rw [Multiset.sum_coe]; exact hlo) (by rw [Multiset.sum_coe]; exact hhi)
      (by simp only [Multiset.coe_card]; omega)

/-- Subcase 3b (`B.count 1 = 1`, `1 ∉ C'`, `2 ∉ C'`, `r₂(B) ≥ 2`, `C' ≠ 0`, so every `z ∈ C'` has `3 ≤ z`). -/
private lemma twoFixed_case3b {d f K₁ K₂ : ℕ} {B C' : Multiset ℕ}
    (hf2 : 2 ≤ f) (hfd : f + 2 ≤ d) (hK₁ : 2 ≤ K₁) (hK₂ : 2 ≤ K₂)
    (hBpos : ∀ x ∈ B, 1 ≤ x) (hCall3 : ∀ y ∈ C', 3 ≤ y)
    (hBsum : B.sum = d) (hCsum : K₁ + K₂ + C'.sum = d) (hcard : B.card + C'.card + 1 = f)
    (hr2 : 2 ≤ (B.filter (2 ≤ ·)).card) (hC'ne : C' ≠ 0)
    (hnot22 : (∃ b ∈ B, 3 ≤ b) ∨ (3 ≤ K₁ ∧ 3 ≤ K₂))
    (h22ok : K₁ = 2 ∧ K₂ = 2 → 2 ≤ (B.filter (3 ≤ ·)).card ∨ ∃ w ∈ B, 5 ≤ w)
    (h1B : 1 ∈ B) (hc1B : B.count 1 = 1) :
    HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B (K₁ ::ₘ K₂ ::ₘ C') 1 1 K₁ K₂ := by
  let B2 := B.erase 1
  have hBeq1 : 1 ::ₘ B2 = B := Multiset.cons_erase h1B
  have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := by
    intro x hx
    have hxpos := hBpos x (Multiset.mem_of_mem_erase hx)
    by_contra hlt
    have hx1 : x = 1 := by omega
    subst hx1
    have hcnt : 2 ≤ B.count 1 := by
      dsimp only [B2] at hx
      have h1 := Multiset.count_erase_self 1 B
      have h2 := Multiset.count_pos.mpr hx
      omega
    omega
  have hB2_sum : B2.sum = d - 1 := by
    have := congrArg Multiset.sum hBeq1; rw [Multiset.sum_cons, hBsum] at this; omega
  have hB2_card : B2.card = B.card - 1 := multiset_card_erase_eq h1B
  have hB2_card2 : 2 ≤ B2.card := by
    have hle : B.filter (2 ≤ ·) ≤ B2 := by
      rw [Multiset.le_iff_count]; intro x
      rw [Multiset.count_filter]; split_ifs with h2
      · rw [show B2 = B.erase 1 from rfl, Multiset.count_erase_of_ne (by omega)]
      · omega
    have := Multiset.card_le_card hle; omega
  have hC'_3 : 3 * C'.card ≤ C'.sum := by
    have := multiset_sum_ge_mul_card hCall3; omega
  have hC'card1 : 1 ≤ C'.card := Multiset.card_pos.mpr hC'ne
  -- Subcase 3b-i: K₁ = 2 ∧ K₂ = 2
  by_cases h22 : K₁ = 2 ∧ K₂ = 2
  · rcases h22 with ⟨rfl, rfl⟩
    have hpick : ∃ b₀ ∈ B2, 3 ≤ b₀ ∧ (5 ≤ b₀ ∨ ∃ b₁ ∈ B2.erase b₀, 3 ≤ b₁) := by
      rcases h22ok ⟨rfl, rfl⟩ with h3card | ⟨w, hwB, hw5⟩
      · have hne1 : B.filter (3 ≤ ·) ≠ 0 := Multiset.card_pos.mp (by omega)
        rcases Multiset.exists_mem_of_ne_zero hne1 with ⟨b₀, hb₀⟩
        have hb₀B : b₀ ∈ B := (Multiset.mem_filter.mp hb₀).1
        have hb₀3 : 3 ≤ b₀ := (Multiset.mem_filter.mp hb₀).2
        have hb₀B2 : b₀ ∈ B2 := (Multiset.mem_erase_of_ne (by omega)).mpr hb₀B
        have hne2 : (B.filter (3 ≤ ·)).erase b₀ ≠ 0 := by
          have := multiset_card_erase_eq hb₀; exact Multiset.card_pos.mp (by omega)
        rcases Multiset.exists_mem_of_ne_zero hne2 with ⟨b₁, hb₁⟩
        have hb₁3 : 3 ≤ b₁ := (Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hb₁)).2
        have hb₁B2 : b₁ ∈ B2.erase b₀ := by
          have hle : (B.filter (3 ≤ ·)).erase b₀ ≤ B2.erase b₀ := by
            rw [Multiset.le_iff_count]; intro x
            rw [multiset_count_erase, multiset_count_erase]
            split_ifs
            · apply Nat.sub_le_sub_right
              rw [Multiset.count_filter, if_pos hb₀3, show B2 = B.erase 1 from rfl, Multiset.count_erase_of_ne (by omega)]
            · rw [Multiset.count_filter]; split_ifs with h3
              · rw [show B2 = B.erase 1 from rfl, Multiset.count_erase_of_ne (by omega)]
              · omega
          exact Multiset.mem_of_le hle hb₁
        exact ⟨b₀, hb₀B2, hb₀3, Or.inr ⟨b₁, hb₁B2, hb₁3⟩⟩
      · have hwB2 : w ∈ B2 := (Multiset.mem_erase_of_ne (by omega)).mpr hwB
        exact ⟨w, hwB2, by omega, Or.inl hw5⟩
    rcases hpick with ⟨b₀, hb₀B2, hb₀3, hgood⟩
    let Bb' : Multiset ℕ := 1 ::ₘ B2.erase b₀
    have hBeq : b₀ ::ₘ (0 + Bb') = B := by
      rw [zero_add, ← hBeq1, ← Multiset.cons_erase hb₀B2]
      simp only [Bb', ← Multiset.singleton_add]; abel
    have hTb_ok : Bb' = 0 ∨ ∃ w ∈ (0 + b₀ - 2) ::ₘ Bb', 2 ≤ w ∧ 5 ≤ w + 2 ∧
        (1 ∈ ((0 + b₀ - 2) ::ₘ Bb').erase w ∨ 1 ∈ C') := by
      right
      rw [zero_add]
      rcases hgood with h5 | ⟨b₁, hb₁, hb₁3⟩
      · refine ⟨b₀ - 2, Multiset.mem_cons_self _ _, by omega, by omega, Or.inl ?_⟩
        rw [Multiset.erase_cons_head]; exact Multiset.mem_cons_self 1 _
      · refine ⟨b₁, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hb₁), by omega, by omega, Or.inl ?_⟩
        rw [Multiset.mem_erase_of_ne (by omega : 1 ≠ b₁)]
        exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self 1 _)
    have hres := twoFixed_star_leaf_split (d := d) (f := f) (K₁ := 2) (K₂ := 2)
      (W := b₀) (Ba' := 0) (Bb' := Bb') (C' := C') (by omega) (by omega) hC'ne
      (fun _ hx => by simp at hx)
      (fun x hx => hBpos x (hBeq ▸ Multiset.mem_cons_of_mem (by simpa using hx)))
      (fun y hy => by have := hCall3 y hy; omega)
      (by simp) (by simp; omega)
      (by have := congrArg Multiset.sum hBeq; rw [zero_add, Multiset.sum_cons, hBsum] at this; simp; omega)
      hCsum
      (by have := congrArg Multiset.card hBeq; rw [zero_add, Multiset.card_cons] at this; simp; omega)
      (by simp)
      (by have := congrArg Multiset.card hBeq; rw [zero_add, Multiset.card_cons] at this; omega)
      (by simpa using hTb_ok)
    rwa [hBeq] at hres
  · -- Subcase 3b-ii: max(K₁, K₂) ≥ 3; orient so 3 ≤ Kb!
    have hsolve : ∀ (Ka Kb : ℕ), 2 ≤ Ka → 3 ≤ Kb → Ka + Kb + C'.sum = d →
        (Ka = K₁ ∨ Ka = K₂) →
        HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B (Ka ::ₘ Kb ::ₘ C') 1 1 Ka Kb := by
      intro Ka Kb hKa hKb hKsum' hKa_in
      -- Helper: any split B = W ::ₘ (Ba' + Bb') with 1 ∈ Bb', Ba' positive, Ba'.sum < Ka < Ba'.sum + W,
      -- Ba'.card + 2 ≤ Ka, and Bb'.card + C'.card + 2 ≤ d - Ka closes immediately!
      have hclose_1Bb : ∀ (W : ℕ) (Ba' Bb' : Multiset ℕ),
          W ::ₘ (Ba' + Bb') = B → 1 ∈ Bb' →
          Ba'.sum < Ka → Ka < Ba'.sum + W →
          Ba'.card + 2 ≤ Ka → Bb'.card + C'.card + 2 ≤ d - Ka →
          HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B (Ka ::ₘ Kb ::ₘ C') 1 1 Ka Kb := by
        intro W Ba' Bb' hBeq h1Bb hlo hhi hsa hsb
        have hsumB : Ba'.sum + W + Bb'.sum = d := by
          have := congrArg Multiset.sum hBeq; rw [Multiset.sum_cons, Multiset.sum_add, hBsum] at this; omega
        have hcardB : Ba'.card + Bb'.card + 1 = B.card := by
          have := congrArg Multiset.card hBeq; rw [Multiset.card_cons, Multiset.card_add] at this; omega
        have hBapos : ∀ x ∈ Ba', 1 ≤ x := fun x hx =>
          hBpos x (hBeq ▸ Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
        have hBbpos : ∀ x ∈ Bb', 1 ≤ x := fun x hx =>
          hBpos x (hBeq ▸ Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))
        have hTb_ok : Bb' = 0 ∨ ∃ w ∈ (Ba'.sum + W - Ka) ::ₘ Bb', 2 ≤ w ∧ 5 ≤ w + Kb ∧
            (1 ∈ ((Ba'.sum + W - Ka) ::ₘ Bb').erase w ∨ 1 ∈ C') := by
          right
          have hex2 : ∃ w ∈ (Ba'.sum + W - Ka) ::ₘ Bb', 2 ≤ w := by
            by_contra hall
            push Not at hall
            have hle : ((Ba'.sum + W - Ka) ::ₘ Bb').sum ≤ ((Ba'.sum + W - Ka) ::ₘ Bb').card :=
              multiset_sum_le_card_of_le_one (fun x hx => by have := hall x hx; omega)
            rw [Multiset.sum_cons, Multiset.card_cons] at hle; omega
          rcases hex2 with ⟨w, hwB, hw2⟩
          refine ⟨w, hwB, hw2, by omega, Or.inl ?_⟩
          rw [Multiset.mem_erase_of_ne (by omega : 1 ≠ w)]
          exact Multiset.mem_cons_of_mem h1Bb
        have hres := twoFixed_star_leaf_split (d := d) (f := f) (K₁ := Ka) (K₂ := Kb)
          (W := W) (Ba' := Ba') (Bb' := Bb') (C' := C') hKa (by omega) hC'ne
          hBapos hBbpos (fun y hy => by have := hCall3 y hy; omega)
          hlo hhi hsumB hKsum' (by omega) hsa hsb hTb_ok
        rwa [hBeq] at hres
      -- Prefix split of B2.toList at Ka (keeping 1 in Bb'!)
      let L := B2.toList
      have hL_coe : (L : Multiset ℕ) = B2 := Multiset.coe_toList B2
      have hL_sum : L.sum = d - 1 := by rw [← Multiset.sum_coe, hL_coe, hB2_sum]
      have hKa_lt : Ka < L.sum := by omega
      rcases list_prefix_split L (K := Ka) (by omega) hKa_lt with
        ⟨P, Q, hLPQ, hPsum, hPne, hQne⟩ | ⟨P, Q, W, hLPQW, hlo, hhi⟩
      · have hPQ_B2 : (P : Multiset ℕ) + (Q : Multiset ℕ) = B2 := by rw [← hL_coe, hLPQ, Multiset.coe_add]
        have hP2 : ∀ x ∈ P, 2 ≤ x := fun x hx => hB2_ge2 x (hPQ_B2 ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx)))
        have hQ2 : ∀ y ∈ Q, 2 ≤ y := fun y hy => hB2_ge2 y (hPQ_B2 ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hy)))
        have hP_2 : 2 * P.length ≤ P.sum := by
          have := list_length_mul_le_sum hP2; omega
        have hQ_2 : 2 * Q.length ≤ Q.sum := by
          have := list_length_mul_le_sum hQ2; omega
        have hQsum : Q.sum = d - 1 - Ka := by
          have := congrArg List.sum hLPQ; rw [List.sum_append, hL_sum, hPsum] at this; omega
        by_cases hne_const : ∃ x ∈ P, ∃ y ∈ Q, x ≠ y
        · rcases hne_const with ⟨x, hxP, y, hyQ, hxy⟩
          have hxle : x ≤ Ka := by
            have := Multiset.le_sum_of_mem (Multiset.mem_coe.mpr hxP); rw [Multiset.sum_coe] at this; omega
          have hPlen1 : 1 ≤ P.length := List.length_pos_of_ne_nil hPne
          have hQlen1 : 1 ≤ Q.length := List.length_pos_of_ne_nil hQne
          rcases lt_or_gt_of_ne hxy with hlt | hgt
          · -- x < y: Ba' = P \ {x}, W = y, Bb' = 1 :: x :: (Q \ {y})
            let Ba' : Multiset ℕ := (P : Multiset ℕ).erase x
            let Bb' : Multiset ℕ := 1 ::ₘ x ::ₘ ((Q : Multiset ℕ).erase y)
            have hBeq : y ::ₘ (Ba' + Bb') = B := by
              rw [← hBeq1, ← hPQ_B2, ← Multiset.cons_erase (Multiset.mem_coe.mpr hxP),
                ← Multiset.cons_erase (Multiset.mem_coe.mpr hyQ)]
              simp only [Ba', Bb', ← Multiset.singleton_add]; abel
            have hBa_sum : Ba'.sum = Ka - x := by
              have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hxP))
              simp only [Multiset.sum_cons, Multiset.sum_coe] at hs; dsimp only [Ba']; omega
            have hBa_card : Ba'.card = P.length - 1 := by
              simp only [Ba', multiset_card_erase_eq (Multiset.mem_coe.mpr hxP), Multiset.coe_card]
            have hBb_card : Bb'.card = Q.length + 1 := by
              simp only [Bb', Multiset.card_cons, multiset_card_erase_eq (Multiset.mem_coe.mpr hyQ), Multiset.coe_card]
              omega
            exact hclose_1Bb y Ba' Bb' hBeq (Multiset.mem_cons_self 1 _)
              (by have := hP2 x hxP; omega) (by omega) (by omega) (by omega)
          · -- y < x: Ba' = y :: (P \ {x}), W = x, Bb' = 1 :: (Q \ {y})
            let Ba' : Multiset ℕ := y ::ₘ ((P : Multiset ℕ).erase x)
            let Bb' : Multiset ℕ := 1 ::ₘ ((Q : Multiset ℕ).erase y)
            have hBeq : x ::ₘ (Ba' + Bb') = B := by
              rw [← hBeq1, ← hPQ_B2, ← Multiset.cons_erase (Multiset.mem_coe.mpr hxP),
                ← Multiset.cons_erase (Multiset.mem_coe.mpr hyQ)]
              simp only [Ba', Bb', ← Multiset.singleton_add]; abel
            have hBa_sum : Ba'.sum = Ka - x + y := by
              have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hxP))
              simp only [Multiset.sum_cons, Multiset.sum_coe] at hs
              simp only [Ba', Multiset.sum_cons]; omega
            have hBa_card : Ba'.card = P.length := by
              simp only [Ba', Multiset.card_cons, multiset_card_erase_eq (Multiset.mem_coe.mpr hxP), Multiset.coe_card]
              omega
            have hBb_card : Bb'.card = Q.length := by
              simp only [Bb', Multiset.card_cons, multiset_card_erase_eq (Multiset.mem_coe.mpr hyQ), Multiset.coe_card]
              omega
            have hP_extra : 2 * P.length + 1 ≤ P.sum := by
              have hx3 : 3 ≤ x := by have := hQ2 y hyQ; omega
              have hrest : 2 * (P.length - 1) ≤ ((P : Multiset ℕ).erase x).sum := by
                have h2s : ∀ z ∈ (P : Multiset ℕ).erase x, 2 ≤ z := fun z hz =>
                  hP2 z (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hz))
                have h1 := multiset_sum_ge_mul_card h2s
                have h2 := multiset_card_erase_eq (Multiset.mem_coe.mpr hxP)
                simp only [Multiset.coe_card] at h2; omega
              have hs := congrArg Multiset.sum (Multiset.cons_erase (Multiset.mem_coe.mpr hxP))
              simp only [Multiset.sum_cons, Multiset.sum_coe] at hs; omega
            exact hclose_1Bb x Ba' Bb' hBeq (Multiset.mem_cons_self 1 _)
              (by omega) (by have := hQ2 y hyQ; omega) (by omega) (by omega)
        · -- Constant B2 = replicate m w (w ≥ 2) and w ∣ Ka! Put 1 in Ba' so wb = 1!
          push Not at hne_const
          rcases List.exists_mem_of_ne_nil P hPne with ⟨w, hwP⟩
          rcases List.exists_mem_of_ne_nil Q hQne with ⟨q0, hq0Q⟩
          have hwq0 : w = q0 := hne_const w hwP q0 hq0Q
          have hB2_const : ∀ z ∈ B2, z = w := by
            intro z hz; rw [← hPQ_B2, Multiset.mem_add] at hz
            rcases hz with hzP | hzQ
            · exact (hne_const z (Multiset.mem_coe.mp hzP) q0 hq0Q).trans hwq0.symm
            · exact (hne_const w hwP z (Multiset.mem_coe.mp hzQ)).symm
          have hB2_rep : B2 = Multiset.replicate B2.card w := Multiset.eq_replicate.mpr ⟨rfl, hB2_const⟩
          have hw2 : 2 ≤ w := hB2_ge2 w (hPQ_B2 ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hwP)))
          have hKa_eq : Ka = P.length * w := by
            have hP_rep : (P : Multiset ℕ) = Multiset.replicate P.length w :=
              Multiset.eq_replicate.mpr ⟨by simp, fun x hx => (hne_const x (Multiset.mem_coe.mp hx) q0 hq0Q).trans hwq0.symm⟩
            have := congrArg Multiset.sum hP_rep; simp [Multiset.sum_replicate, Multiset.sum_coe, hPsum] at this; omega
          have hPlen1 : 1 ≤ P.length := List.length_pos_of_ne_nil hPne
          have hQlen1 : 1 ≤ Q.length := List.length_pos_of_ne_nil hQne
          have hwKa : w ≤ Ka := by rw [hKa_eq]; exact Nat.le_mul_of_pos_left w hPlen1
          have hKa_ge : P.length + 2 ≤ Ka := by
            by_cases hw3 : 3 ≤ w
            · have := Nat.mul_le_mul_left P.length hw3; omega
            · have hw_eq2 : w = 2 := by omega
              -- B ⊆ {1, 2}, so by hnot22 we have 3 ≤ K₁ ∧ 3 ≤ K₂, hence 3 ≤ Ka = 2 * P.length => 2 ≤ P.length!
              have hKa3 : 3 ≤ Ka := by
                rcases hnot22 with ⟨b, hbB, hb3⟩ | ⟨h13, h23⟩
                · rw [← hBeq1] at hbB
                  rcases Multiset.mem_cons.mp hbB with rfl | hbB2
                  · omega
                  · have := hB2_const b hbB2; omega
                · rcases hKa_in with rfl | rfl <;> omega
              omega
          -- Split W = w with Ba' = 1 :: replicate (P.length - 1) w (sum = Ka - w + 1 < Ka < Ka + 1) and Bb' = replicate Q.length w!
          let Ba' : Multiset ℕ := 1 ::ₘ Multiset.replicate (P.length - 1) w
          let Bb' : Multiset ℕ := Multiset.replicate Q.length w
          have hBeq : w ::ₘ (Ba' + Bb') = B := by
            have hPQlen : P.length + Q.length = B2.card := by
              have := congrArg List.length hLPQ; rw [List.length_append, ← Multiset.coe_card, hL_coe] at this; exact this.symm
            rw [← hBeq1, hB2_rep]
            dsimp [Ba', Bb']
            have h1 : w ::ₘ (1 ::ₘ Multiset.replicate (P.length - 1) w + Multiset.replicate Q.length w) =
                1 ::ₘ (w ::ₘ Multiset.replicate (P.length - 1 + Q.length) w) := by
              rw [Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
            rw [h1]
            have hlen : B2.card = (P.length - 1 + Q.length) + 1 := by omega
            conv_rhs => rw [hlen, Multiset.replicate_add, Multiset.replicate_one, add_comm, Multiset.singleton_add]
          have hBa_sum : Ba'.sum = Ka - w + 1 := by
            simp only [Ba', Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
            have hmul : (P.length - 1) * w + w = P.length * w := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hPlen1]
            omega
          have hBb_sum : Bb'.sum = d - 1 - Ka := by
            have := congrArg Multiset.sum hBeq; rw [Multiset.sum_cons, Multiset.sum_add, hBsum] at this; omega
          have hTb_ok : Bb' = 0 ∨ ∃ u ∈ (Ba'.sum + w - Ka) ::ₘ Bb', 2 ≤ u ∧ 5 ≤ u + Kb ∧
              (1 ∈ ((Ba'.sum + w - Ka) ::ₘ Bb').erase u ∨ 1 ∈ C') := by
            right
            have hwb1 : Ba'.sum + w - Ka = 1 := by omega
            rw [hwb1]
            refine ⟨w, Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩), hw2, by omega, Or.inl ?_⟩
            rw [Multiset.mem_erase_of_ne (by omega : 1 ≠ w)]
            exact Multiset.mem_cons_self 1 _
          have hsumB : Ba'.sum + w + Bb'.sum = d := by omega
          have hcardB : Ba'.card + Bb'.card + C'.card + 2 = f := by
            have := congrArg Multiset.card hBeq; rw [Multiset.card_cons, Multiset.card_add] at this; omega
          have hBb_2 : 2 * Bb'.card ≤ Bb'.sum := by
            simp only [Bb', Multiset.card_replicate, Multiset.sum_replicate, smul_eq_mul]
            have := Nat.mul_le_mul_left Q.length hw2; omega
          have hres := twoFixed_star_leaf_split (d := d) (f := f) (K₁ := Ka) (K₂ := Kb)
            (W := w) (Ba' := Ba') (Bb' := Bb') (C' := C') hKa (by omega) hC'ne
            (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hrep; omega; rw [Multiset.eq_of_mem_replicate hrep]; omega)
            (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; omega)
            (fun y hy => by have := hCall3 y hy; omega)
            (by omega) (by omega) hsumB hKsum' hcardB
            (by simp [Ba']; omega)
            (by omega)
            hTb_ok
          rwa [hBeq] at hres
      · -- Strict crossing L = P ++ W :: Q at Ka! Put 1 into Bb' = 1 :: Q!
        let Ba' : Multiset ℕ := (P : Multiset ℕ)
        let Bb' : Multiset ℕ := 1 ::ₘ (Q : Multiset ℕ)
        have hBeq : W ::ₘ (Ba' + Bb') = B := by
          rw [← hBeq1, ← hL_coe, hLPQW, ← Multiset.coe_add, multiset_coe_cons_eq]
          simp only [Ba', Bb', ← Multiset.singleton_add]; abel
        have hP2 : 2 * P.length ≤ P.sum := by
          have h2 : ∀ x ∈ P, 2 ≤ x := fun x hx =>
            hB2_ge2 x (hL_coe ▸ Multiset.mem_coe.mpr (hLPQW ▸ List.mem_append_left _ hx))
          have := list_length_mul_le_sum h2; omega
        have hQ2 : 2 * Q.length ≤ Q.sum := by
          have h2 : ∀ y ∈ Q, 2 ≤ y := fun y hy =>
            hB2_ge2 y (hL_coe ▸ Multiset.mem_coe.mpr (hLPQW ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hy)))
          have := list_length_mul_le_sum h2; omega
        have hsum_all := congrArg List.sum hLPQW
        rw [List.sum_append, List.sum_cons, hL_sum] at hsum_all
        exact hclose_1Bb W Ba' Bb' hBeq (Multiset.mem_cons_self 1 _)
          (by simp [Ba']; exact hlo) (by simp [Ba']; exact hhi)
          (by simp [Ba']; omega) (by simp [Bb']; omega)
    by_cases hK23 : 3 ≤ K₂
    · exact hsolve K₁ K₂ hK₁ hK23 hCsum (Or.inl rfl)
    · have hK13 : 3 ≤ K₁ := by omega
      exact hasTwoDarts_11_swap_K (hsolve K₂ K₁ hK₂ hK13 (by omega) (Or.inr rfl))

/-- **The Universal Two-Fixed-Point Multi-Tree Theorem**:
    Every genus-0 multi-tree `(f ::ₘ 1^{d-f}, B, K₁ ::ₘ K₂ ::ₘ C')` with `d ≥ f + 2`, `K₁, K₂ ≥ 2`,
    `B.card = 1 ∨ 1 ∈ B ∨ 1 ∈ C'`, satisfying the exact necessary conditions
    `(∃ b ∈ B, 3 ≤ b) ∨ (3 ≤ K₁ ∧ 3 ≤ K₂)` and `(K₁ = 2 ∧ K₂ = 2 → B.card = 1 ∨ 2 ≤ r₃(B) ∨ ∃ b ∈ B, 5 ≤ b)`
    admits `HasTwoDarts d (f ::ₘ 1^{d-f}) B (K₁ ::ₘ K₂ ::ₘ C') 1 1 K₁ K₂`. -/
private lemma universal_multiTree_twoFixedAt :
    ∀ (d : ℕ) {f K₁ K₂ : ℕ} {B C' : Multiset ℕ},
    2 ≤ f → f + 2 ≤ d → 2 ≤ K₁ → 2 ≤ K₂ →
    (∀ x ∈ B, 1 ≤ x) → (∀ y ∈ C', 1 ≤ y) →
    B.sum = d → K₁ + K₂ + C'.sum = d → B.card + C'.card + 1 = f →
    ((∃ b ∈ B, 3 ≤ b) ∨ (3 ≤ K₁ ∧ 3 ≤ K₂)) →
    (K₁ = 2 ∧ K₂ = 2 → B.card = 1 ∨ 2 ≤ (B.filter (3 ≤ ·)).card ∨ ∃ b ∈ B, 5 ≤ b) →
    (B.card = 1 ∨ 1 ∈ B ∨ 1 ∈ C') →
    HasTwoDarts d (f ::ₘ Multiset.replicate (d - f) 1) B (K₁ ::ₘ K₂ ::ₘ C') 1 1 K₁ K₂ := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro f K₁ K₂ B C' hf2 hfd hK₁ hK₂ hBpos hCpos hBsum hCsum hcard hnot22 h22ok hleaf
    have hr2_pos : 1 ≤ (B.filter (2 ≤ ·)).card := by
      by_contra h0
      have h0' : (B.filter (2 ≤ ·)).card = 0 := by omega
      have hle : B.sum ≤ B.card :=
        multiset_sum_le_card_of_le_one (fun x hx => by
          by_contra h2
          have : x ∈ B.filter (2 ≤ ·) := Multiset.mem_filter.mpr ⟨hx, by omega⟩
          have := Multiset.card_pos.mpr (multiset_ne_zero_of_mem this); omega)
      omega
    -- Case 0: r₂(B) = 1 (covers B.card = 1 as well!)
    by_cases hr1 : (B.filter (2 ≤ ·)).card = 1
    · exact twoFixed_of_r2_eq_one hf2 hfd hK₁ hK₂ hBpos hCpos hBsum hCsum hcard hr1 hleaf
    · have hr2 : 2 ≤ (B.filter (2 ≤ ·)).card := by omega
      have hBcard2 : 2 ≤ B.card := le_trans hr2 (Multiset.card_le_card (Multiset.filter_le _ _))
      have hleaf' : 1 ∈ B ∨ 1 ∈ C' := by
        rcases hleaf with h1 | h | h
        · omega
        · exact Or.inl h
        · exact Or.inr h
      -- Case 1: C' = 0
      by_cases hC'0 : C' = 0
      · subst hC'0
        have h1B : 1 ∈ B := by
          rcases hleaf' with h | h
          · exact h
          · simp at h
        exact twoFixed_star_base hf2 hfd hK₁ hK₂ hBpos hBsum (by simpa using hCsum) (by simpa using hcard) hr2 hnot22 h1B
      · have hC'card1 : 1 ≤ C'.card := Multiset.card_pos.mpr hC'0
        have hf3 : 3 ≤ f := by omega
        -- Case 2: 1 ∈ C'
        by_cases h1C : 1 ∈ C'
        · let Cr1 := C'.erase 1
          have hC'eq : 1 ::ₘ Cr1 = C' := Multiset.cons_erase h1C
          -- Subcase 2a: 2 ≤ C'.count 1 ∨ 1 ∈ B ∨ 2 ∈ B -> lift_opW!
          by_cases h2a : 2 ≤ C'.count 1 ∨ 1 ∈ B ∨ 2 ∈ B
          · -- Choose b ∈ B with 2 ≤ b: prefer 2 ∈ B, else any b ≥ 3 (pick b ≥ 5 when K₁ = K₂ = 2 and r₃ = 1).
            have hpick : ∃ b ∈ B, 2 ≤ b ∧
                ((∃ x ∈ (b - 1) ::ₘ B.erase b, 3 ≤ x) ∨ (3 ≤ K₁ ∧ 3 ≤ K₂)) ∧
                (K₁ = 2 ∧ K₂ = 2 → ((b - 1) ::ₘ B.erase b).card = 1 ∨
                  2 ≤ (((b - 1) ::ₘ B.erase b).filter (3 ≤ ·)).card ∨ ∃ x ∈ (b - 1) ::ₘ B.erase b, 5 ≤ x) ∧
                (1 ∈ (b - 1) ::ₘ B.erase b ∨ 1 ∈ Cr1) := by
              by_cases h2B : 2 ∈ B
              · refine ⟨2, h2B, le_refl 2, ?_, ?_, Or.inl (Multiset.mem_cons_self 1 _)⟩
                · rcases hnot22 with ⟨x, hxB, hx3⟩ | h33
                  · left; exact ⟨x, Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne (by omega)).mpr hxB), hx3⟩
                  · exact Or.inr h33
                · intro h22
                  rcases h22ok h22 with h1 | h3c | ⟨w, hwB, hw5⟩
                  · omega
                  · right; left
                    have hfilt : (((2 - 1) ::ₘ B.erase 2).filter (3 ≤ ·)) = B.filter (3 ≤ ·) := by
                      ext x; simp only [Multiset.count_filter]; split_ifs with h3
                      · rw [Multiset.count_cons_of_ne (by omega), Multiset.count_erase_of_ne (by omega)]
                      · rfl
                    rw [hfilt]; exact h3c
                  · right; right
                    exact ⟨w, Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne (by omega)).mpr hwB), hw5⟩
              · -- 2 ∉ B, so every element ≥ 2 in B is ≥ 3! And 2 ≤ C'.count 1 ∨ 1 ∈ B!
                have h1_stay : ∀ b ∈ B, 2 ≤ b → 1 ∈ (b - 1) ::ₘ B.erase b ∨ 1 ∈ Cr1 := by
                  intro b _ hb2
                  rcases h2a with hc2 | h1B | h2B'
                  · right; exact Multiset.count_pos.mp (by rw [show Cr1 = C'.erase 1 from rfl, Multiset.count_erase_self]; omega)
                  · left; exact Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne (by omega)).mpr h1B)
                  · exact absurd h2B' h2B
                have hr3_ge2 : 2 ≤ (B.filter (3 ≤ ·)).card := by
                  have hfeq : B.filter (2 ≤ ·) = B.filter (3 ≤ ·) := by
                    ext x; simp only [Multiset.count_filter]; split_ifs with h2 h3
                    · rfl
                    · have hx2 : x = 2 := by omega
                      subst hx2; exact Multiset.count_eq_zero.mpr h2B
                    · omega
                    · rfl
                  rw [← hfeq]; exact hr2
                -- Pick b ∈ B: if ∃ b ∈ B, 4 ≤ b, pick that b (keeps r₃ ≥ 2!). Else all ≥ 2 in B are = 3!
                by_cases hex4 : ∃ b ∈ B, 4 ≤ b
                · rcases hex4 with ⟨b, hbB, hb4⟩
                  refine ⟨b, hbB, by omega, Or.inl ⟨b - 1, Multiset.mem_cons_self _ _, by omega⟩, ?_, h1_stay b hbB (by omega)⟩
                  intro _
                  right; left
                  have hfeq : (((b - 1) ::ₘ B.erase b).filter (3 ≤ ·)).card = (B.filter (3 ≤ ·)).card := by
                    rw [Multiset.filter_cons_of_pos _ (by omega : 3 ≤ b - 1), Multiset.card_cons]
                    have hmem : b ∈ B.filter (3 ≤ ·) := Multiset.mem_filter.mpr ⟨hbB, by omega⟩
                    have h1 : (B.erase b).filter (3 ≤ ·) = (B.filter (3 ≤ ·)).erase b := by
                      ext x; simp only [Multiset.count_filter, multiset_count_erase]
                      split_ifs <;> omega
                    rw [h1, multiset_card_erase_eq hmem]; omega
                  omega
                · push Not at hex4
                  -- Every element >= 2 of B equals 3; if K1 = K2 = 2 then r3(B) >= 3
                  -- (since B = {3, 3, 1^k} forces |C'| <= 1, contradicting d = 6 + k >= 6 vs C.sum = 5).
                  have hr3_ge3_if22 : K₁ = 2 ∧ K₂ = 2 → 3 ≤ (B.filter (3 ≤ ·)).card := by
                    rintro ⟨rfl, rfl⟩
                    by_contra hlt3
                    have hr3_eq2 : (B.filter (3 ≤ ·)).card = 2 := by omega
                    have hfeq23 : B.filter (2 ≤ ·) = B.filter (3 ≤ ·) := by
                      ext x; simp only [Multiset.count_filter]; split_ifs with h2 h3
                      · rfl
                      · have hx2 : x = 2 := by omega
                        subst hx2; exact Multiset.count_eq_zero.mpr h2B
                      · omega
                      · rfl
                    have h1c : (B.filter (fun x => ¬ 2 ≤ x)).card = B.count 1 := by
                      rw [Multiset.count_eq_card_filter_eq]
                      congr 1
                      exact Multiset.filter_congr (fun x hx => by have := hBpos x hx; omega)
                    have hBsum_eq : B.sum = 6 + B.count 1 := by
                      have hsplit := Multiset.filter_add_not (2 ≤ ·) B
                      have hs := congrArg Multiset.sum hsplit
                      have h1_part : (B.filter (fun x => ¬ 2 ≤ x)) = Multiset.replicate (B.count 1) 1 := by
                        rw [Multiset.eq_replicate]
                        exact ⟨h1c, fun x hx => by have := Multiset.mem_filter.mp hx; have := hBpos x this.1; omega⟩
                      have h3_part : B.filter (2 ≤ ·) = Multiset.replicate 2 3 := by
                        rw [Multiset.eq_replicate]
                        exact ⟨by rw [hfeq23, hr3_eq2], fun x hx => by
                          have hxm := Multiset.mem_filter.mp hx
                          have hne2 : x ≠ 2 := fun h => h2B (h ▸ hxm.1)
                          have := hex4 x hxm.1; omega⟩
                      rw [h1_part, h3_part, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate] at hs
                      simpa using hs.symm
                    have hBcard_eq : B.card = 2 + B.count 1 := by
                      have hsplit := Multiset.filter_add_not (2 ≤ ·) B
                      have hc := congrArg Multiset.card hsplit
                      rw [Multiset.card_add, h1c, hfeq23, hr3_eq2] at hc; omega
                    have hC1 : C'.card = 1 := by omega
                    rcases Multiset.card_eq_one.mp hC1 with ⟨z, rfl⟩
                    have hz1 : z = 1 := (Multiset.mem_singleton.mp h1C).symm
                    subst hz1; simp at hCsum; omega
                  have hne3 : B.filter (3 ≤ ·) ≠ 0 := Multiset.card_pos.mp (by omega)
                  rcases Multiset.exists_mem_of_ne_zero hne3 with ⟨b, hb3m⟩
                  have hbB : b ∈ B := (Multiset.mem_filter.mp hb3m).1
                  have hb_eq3 : b = 3 := by have := (Multiset.mem_filter.mp hb3m).2; have := hex4 b hbB; omega
                  subst hb_eq3
                  have hother3 : ∃ x ∈ B.erase 3, 3 ≤ x := by
                    have hne2 : (B.filter (3 ≤ ·)).erase 3 ≠ 0 := by
                      have := multiset_card_erase_eq hb3m; exact Multiset.card_pos.mp (by omega)
                    rcases Multiset.exists_mem_of_ne_zero hne2 with ⟨x, hx⟩
                    refine ⟨x, ?_, (Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hx)).2⟩
                    have hle : (B.filter (3 ≤ ·)).erase 3 ≤ B.erase 3 := by
                      rw [Multiset.le_iff_count]; intro a
                      rw [multiset_count_erase, multiset_count_erase]
                      split_ifs
                      · exact Nat.sub_le_sub_right (Multiset.count_le_of_le 3 (Multiset.filter_le _ _)) 1
                      · exact Multiset.count_le_of_le a (Multiset.filter_le _ _)
                    exact Multiset.mem_of_le hle hx
                  rcases hother3 with ⟨x3, hx3, hx3_ge⟩
                  refine ⟨3, hbB, by omega, Or.inl ⟨x3, Multiset.mem_cons_of_mem hx3, hx3_ge⟩, ?_, h1_stay 3 hbB (by omega)⟩
                  intro h22
                  have h3c := hr3_ge3_if22 h22
                  right; left
                  rw [Multiset.filter_cons_of_neg _ (by omega : ¬ 3 ≤ 3 - 1)]
                  have h1 : (B.erase 3).filter (3 ≤ ·) = (B.filter (3 ≤ ·)).erase 3 := by
                    ext a; simp only [Multiset.count_filter, multiset_count_erase]
                    split_ifs <;> omega
                  rw [h1, multiset_card_erase_eq hb3m]; omega
            rcases hpick with ⟨b, hbB, hb2, hnot22', h22ok', hleaf_next⟩
            have hBeq : b ::ₘ B.erase b = B := Multiset.cons_erase hbB
            have hrec := ih (d - 1) (by omega) (f := f - 1) (K₁ := K₁) (K₂ := K₂)
              (B := (b - 1) ::ₘ B.erase b) (C' := Cr1)
              (by omega) (by omega) hK₁ hK₂
              (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hxb; omega; exact hBpos x (Multiset.mem_of_mem_erase hxb))
              (fun y hy => hCpos y (Multiset.mem_of_mem_erase hy))
              (by have := congrArg Multiset.sum hBeq; rw [Multiset.sum_cons, hBsum] at this; rw [Multiset.sum_cons]; omega)
              (by have := congrArg Multiset.sum hC'eq; rw [Multiset.sum_cons] at this; omega)
              (by dsimp only [Cr1]; rw [Multiset.card_cons, multiset_card_erase_eq hbB, multiset_card_erase_eq h1C]; omega)
              hnot22' h22ok' (Or.inr hleaf_next)
            have hlift := hasTwoDarts_11_lift_opW (by omega) (by omega) hrec
            have hd_eq : d - 1 + 1 = d := by omega
            have hf_eq : f - 1 + 1 = f := by omega
            have hrep_eq : d - 1 - (f - 1) = d - f := by omega
            have hb_eq : b - 1 + 1 = b := by omega
            rw [hf_eq, hrep_eq, hb_eq, hBeq] at hlift
            have hCz : K₁ ::ₘ K₂ ::ₘ 1 ::ₘ Cr1 = K₁ ::ₘ K₂ ::ₘ C' := by rw [hC'eq]
            rw [hCz] at hlift
            exact hasTwoDarts_cast hd_eq hlift
          · -- Subcase 2b: C'.count 1 = 1, 1 ∉ B, 2 ∉ B (all elements of B are ≥ 3!)
            push Not at h2a
            have hc1C : C'.count 1 = 1 := by
              have := Multiset.count_pos.mpr h1C; omega
            have hBall3 : ∀ x ∈ B, 3 ≤ x := fun x hx => by
              have hx1 := hBpos x hx
              have hne1 : x ≠ 1 := fun h => h2a.2.1 (h ▸ hx)
              have hne2 : x ≠ 2 := fun h => h2a.2.2 (h ▸ hx)
              omega
            exact twoFixed_case2b hf2 hfd hK₁ hK₂ hBall3 hCpos hBsum hCsum hcard hBcard2 h1C hc1C
        · -- Case 3: 1 ∉ C' and 1 ∈ B!
          have h1B : 1 ∈ B := by
            rcases hleaf' with h | h
            · exact h
            · exact absurd h h1C
          let Br1 := B.erase 1
          have hBeq1 : 1 ::ₘ Br1 = B := Multiset.cons_erase h1B
          -- Subcase 3a: 2 ≤ B.count 1 ∨ 2 ∈ C' -> lift_opB!
          by_cases h3a : 2 ≤ B.count 1 ∨ 2 ∈ C'
          · have hpickC : ∃ z ∈ C', 2 ≤ z ∧ (1 ∈ Br1 ∨ 1 ∈ (z - 1) ::ₘ C'.erase z) := by
              by_cases h2C : 2 ∈ C'
              · exact ⟨2, h2C, le_refl 2, Or.inr (Multiset.mem_cons_self 1 _)⟩
              · rcases Multiset.exists_mem_of_ne_zero hC'0 with ⟨z, hzC⟩
                have hzpos := hCpos z hzC
                have hzne1 : z ≠ 1 := fun h => h1C (h ▸ hzC)
                have h1Br1 : 1 ∈ Br1 := by
                  rcases h3a with hc2 | h2C'
                  · exact Multiset.count_pos.mp (by rw [show Br1 = B.erase 1 from rfl, Multiset.count_erase_self]; omega)
                  · exact absurd h2C' h2C
                exact ⟨z, hzC, by omega, Or.inl h1Br1⟩
            rcases hpickC with ⟨z, hzC, hz2, hleaf_next⟩
            have hCeq : z ::ₘ C'.erase z = C' := Multiset.cons_erase hzC
            have hBr1_not22 : (∃ b ∈ Br1, 3 ≤ b) ∨ (3 ≤ K₁ ∧ 3 ≤ K₂) := by
              rcases hnot22 with ⟨b, hbB, hb3⟩ | h33
              · exact Or.inl ⟨b, (Multiset.mem_erase_of_ne (by omega)).mpr hbB, hb3⟩
              · exact Or.inr h33
            have hBr1_22ok : K₁ = 2 ∧ K₂ = 2 → Br1.card = 1 ∨ 2 ≤ (Br1.filter (3 ≤ ·)).card ∨ ∃ b ∈ Br1, 5 ≤ b := by
              intro h22
              rcases h22ok h22 with h1 | h3c | ⟨b, hbB, hb5⟩
              · omega
              · right; left
                have hfeq : Br1.filter (3 ≤ ·) = B.filter (3 ≤ ·) := by
                  ext x; simp only [Multiset.count_filter]; split_ifs with h3
                  · rw [show Br1 = B.erase 1 from rfl, Multiset.count_erase_of_ne (by omega)]
                  · rfl
                rw [hfeq]; exact h3c
              · right; right; exact ⟨b, (Multiset.mem_erase_of_ne (by omega)).mpr hbB, hb5⟩
            have hrec := ih (d - 1) (by omega) (f := f - 1) (K₁ := K₁) (K₂ := K₂)
              (B := Br1) (C' := (z - 1) ::ₘ C'.erase z)
              (by omega) (by omega) hK₁ hK₂
              (fun x hx => hBpos x (Multiset.mem_of_mem_erase hx))
              (fun y hy => by rcases Multiset.mem_cons.mp hy with rfl | hyc; omega; exact hCpos y (Multiset.mem_of_mem_erase hyc))
              (by have := congrArg Multiset.sum hBeq1; rw [Multiset.sum_cons, hBsum] at this; omega)
              (by have := congrArg Multiset.sum hCeq; rw [Multiset.sum_cons] at this; rw [Multiset.sum_cons]; omega)
              (by dsimp only [Br1]; rw [Multiset.card_cons, multiset_card_erase_eq h1B, multiset_card_erase_eq hzC]; omega)
              hBr1_not22 hBr1_22ok (Or.inr hleaf_next)
            have hlift := hasTwoDarts_11_lift_opB (by omega) (by omega) hrec
            have hd_eq : d - 1 + 1 = d := by omega
            have hf_eq : f - 1 + 1 = f := by omega
            have hrep_eq : d - 1 - (f - 1) = d - f := by omega
            have hz_eq : z - 1 + 1 = z := by omega
            rw [hf_eq, hrep_eq, hBeq1, hz_eq, hCeq] at hlift
            exact hasTwoDarts_cast hd_eq hlift
          · -- Subcase 3b: B.count 1 = 1, 1 ∉ C', 2 ∉ C' (all elements of C' are ≥ 3!)
            push Not at h3a
            have hc1B : B.count 1 = 1 := by have := Multiset.count_pos.mpr h1B; omega
            have hCall3 : ∀ y ∈ C', 3 ≤ y := fun y hy => by
              have hy1 := hCpos y hy
              have hne1 : y ≠ 1 := fun h => h1C (h ▸ hy)
              have hne2 : y ≠ 2 := fun h => h3a.2 (h ▸ hy)
              omega
            have h22ok' : K₁ = 2 ∧ K₂ = 2 → 2 ≤ (B.filter (3 ≤ ·)).card ∨ ∃ w ∈ B, 5 ≤ w := fun h22 => by
              rcases h22ok h22 with h1 | h3 | h5
              · omega
              · exact Or.inl h3
              · exact Or.inr h5
            exact twoFixed_case3b hf2 hfd hK₁ hK₂ hBpos hCall3 hBsum hCsum hcard hr2 hC'0 hnot22 h22ok' h1B hc1B

/-! ### Section 4: Unified 3-Mode Orthogonal BowTie Realizability (`ortho_bowtie_realizable`) -/

/-- Swap `(x, z)` in `HasTwoDarts` via `(z⁻¹, y⁻¹, x⁻¹)` so `M₂` plugs directly into `bowtie_glue`. -/
private lemma hasTwoDarts_swap_xz {d a₁ a₂ k₁ k₂ : ℕ} {A B C : Multiset ℕ}
    (ht : HasTwoDarts d A B C a₁ a₂ k₁ k₂) :
    HasTwoDarts d C B A k₁ k₂ a₁ a₂ := by
  rcases ht with ⟨x, y, z, u, v, hxyz, htr, hfx, hfy, hfz, hxu, hxv, hnx, hzu, hzv, hnz⟩
  have hxyz' : z⁻¹ * y⁻¹ * x⁻¹ = 1 := by
    calc z⁻¹ * y⁻¹ * x⁻¹ = (x * y * z)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive z⁻¹ y⁻¹ x⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({z⁻¹, y⁻¹, x⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]; intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({z⁻¹, y⁻¹, g⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({z⁻¹, g⁻¹, x⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({g⁻¹, y⁻¹, x⁻¹} : Set (Perm (Fin d)))))
    intro i j; rcases htr i j with ⟨g, hg, hij⟩; exact ⟨g, hsub hg, hij⟩
  exact ⟨z⁻¹, y⁻¹, x⁻¹, u, v, hxyz', htr',
    by rw [fullCycleType_inv, hfz], by rw [fullCycleType_inv, hfy], by rw [fullCycleType_inv, hfx],
    by rw [oL_inv, hzu], by rw [oL_inv, hzv], fun h => hnz ((sameCycle_inv_iff z u v).mp h),
    by rw [oL_inv, hxu], by rw [oL_inv, hxv], fun h => hnx ((sameCycle_inv_iff x u v).mp h)⟩

/-- Unified piece builder for `OrthoBowTie`: constructs either `(f, 1)` (`e = 0`) via `hasTwoDarts_r1_f_1`
    or `(1, 1)` (`e = 1`) via `universal_multiTree_twoFixedAt`. -/
private lemma bowtie_build_piece {d f k₁ k₂ e : ℕ} {B C' : Multiset ℕ}
    (he : e ≤ 1) (hf2 : 2 ≤ f) (hfd : f + 1 + e ≤ d) (hk₁ : 1 + e ≤ k₁) (hk₂ : 2 ≤ k₂)
    (hBpos : ∀ x ∈ B, 1 ≤ x) (hCpos : ∀ y ∈ C', 1 ≤ y)
    (hBsum : B.sum = d) (hCsum : k₁ + k₂ + C'.sum = d) (hcard : B.card + C'.card + 1 = f)
    (hok : B.card = 1 ∨ (1 ∈ B ∨ 1 ∈ C' ∨ e = 0 ∧ k₁ = 1) ∧
      if e = 0 then 3 ≤ f ∧ ∃ w ∈ B, 2 ≤ w ∧ 5 ≤ w + k₂
      else ((∃ w ∈ B, 3 ≤ w) ∨ 3 ≤ k₁ ∧ 3 ≤ k₂) ∧
        (k₁ = 2 ∧ k₂ = 2 → 2 ≤ (B.filter (3 ≤ ·)).card ∨ ∃ w ∈ B, 5 ≤ w)) :
    HasTwoDarts d
      ((if e = 0 then f else 1) ::ₘ 1 ::ₘ
        ((if e = 0 then (0 : Multiset ℕ) else {f}) + Multiset.replicate (d - f - 1 - e) 1))
      B (k₁ ::ₘ k₂ ::ₘ C') (if e = 0 then f else 1) 1 k₁ k₂ := by
  by_cases he0 : e = 0
  · subst he0
    simp only [↓reduceIte, zero_add, Nat.sub_zero]
    have hrep_eq : d - f - 1 = d - 1 - f := by omega
    rw [hrep_eq]
    rcases hok with hB1 | ⟨hleaf, hf3, w, hwB, hw2, hwk2⟩
    · -- B.card = 1 (B = {d}): star on B!
      rcases Multiset.card_eq_one.mp hB1 with ⟨w, rfl⟩
      rw [Multiset.sum_singleton] at hBsum; subst w
      have hd3 : 3 ≤ d := by omega
      have hpos0 : ∀ y ∈ ((k₂ - 1) ::ₘ k₁ ::ₘ C'), 0 < y := fun y hy => by
        rcases Multiset.mem_cons.mp hy with rfl | hy1
        · omega
        · rcases Multiset.mem_cons.mp hy1 with rfl | hyc
          · omega
          · exact hCpos y hyc
      have hgcd_le : ({d - 1} + ((k₂ - 1) ::ₘ k₁ ::ₘ C')).gcd *
          (({d - 1} : Multiset ℕ).card + ((k₂ - 1) ::ₘ k₁ ::ₘ C').card - 1) ≤ d - 1 := by
        have hc : ({d - 1} : Multiset ℕ).card + ((k₂ - 1) ::ₘ k₁ ::ₘ C').card - 1 = ((k₂ - 1) ::ₘ k₁ ::ₘ C').card := by simp
        rw [hc]
        have hg : ({d - 1} + ((k₂ - 1) ::ₘ k₁ ::ₘ C')).gcd ≤ ((k₂ - 1) ::ₘ k₁ ::ₘ C').gcd := by
          have hgpos : 0 < ((k₂ - 1) ::ₘ k₁ ::ₘ C').gcd := by
            by_contra h0
            have hg0 : ((k₂ - 1) ::ₘ k₁ ::ₘ C').gcd = 0 := by omega
            have := Multiset.gcd_dvd (s := (k₂ - 1) ::ₘ k₁ ::ₘ C') (Multiset.mem_cons_self (k₂ - 1) (k₁ ::ₘ C'))
            rw [hg0, zero_dvd_iff] at this; omega
          exact Nat.le_of_dvd hgpos (Multiset.dvd_gcd.mpr fun x hx =>
            Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx)))
        calc ({d - 1} + ((k₂ - 1) ::ₘ k₁ ::ₘ C')).gcd * ((k₂ - 1) ::ₘ k₁ ::ₘ C').card
            ≤ ((k₂ - 1) ::ₘ k₁ ::ₘ C').gcd * ((k₂ - 1) ::ₘ k₁ ::ₘ C').card := Nat.mul_le_mul_right _ hg
          _ ≤ ((k₂ - 1) ::ₘ k₁ ::ₘ C').sum := multiset_gcd_mul_card_le_sum _ hpos0
          _ = d - 1 := by simp; omega
      have hmt : HasMultiTree (d - 1) {d - 1} ((k₂ - 1) ::ₘ k₁ ::ₘ C') :=
        universal_multiTree (1 + ((k₂ - 1) ::ₘ k₁ ::ₘ C').card) (by simp)
          (Multiset.singleton_ne_zero _) Multiset.cons_ne_zero
          (fun x hx => by rw [Multiset.mem_singleton.mp hx]; omega) hpos0
          (Multiset.sum_singleton _) (by simp; omega) hgcd_le
      rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
      rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self (k₂ - 1) _) with ⟨u, hzu⟩
      have hyu : oL y u = d - 1 := oL_eq_of_fullCycleType_singleton hfy u
      have hcf : ({d - 1} : Multiset ℕ).card + ((k₂ - 1) ::ₘ k₁ ::ₘ C').card - 1 = f := by
        simp only [Multiset.card_singleton, Multiset.card_cons] at hcard ⊢; clear * - hcard; omega
      rw [hcf] at hfx
      have hedge : HasEdgeAt (d - 1) (f ::ₘ Multiset.replicate (d - 1 - f) 1)
          ((d - 1) ::ₘ 0) ((k₂ - 1) ::ₘ k₁ ::ₘ C') (d - 1) (k₂ - 1) :=
        ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
      exact hasTwoDarts_r1_f_1 hf2 (by clear * - hfd; omega) (by clear * - hd3; omega) hk₂ hedge
    · -- B.card ≥ 2, f ≥ 3: universal_multiTree_edgeAt!
      have hBeq : w ::ₘ B.erase w = B := Multiset.cons_erase hwB
      have hBcard1 : 1 ≤ B.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hwB)
      have hleaf' : 1 ∈ B.erase w ∨ 1 ∈ k₁ ::ₘ C' := by
        rcases hleaf with h1B | h1C | ⟨_, rfl⟩
        · exact Or.inl ((Multiset.mem_erase_of_ne (by omega)).mpr h1B)
        · exact Or.inr (Multiset.mem_cons_of_mem h1C)
        · exact Or.inr (Multiset.mem_cons_self 1 C')
      have hmte := universal_multiTree_edgeAt (d - 1) (w := w - 1) (v := k₂ - 1)
        (b_rem := B.erase w) (c_rem := k₁ ::ₘ C')
        (by rw [multiset_card_erase_eq hwB, Multiset.card_cons]; clear * - hcard hf3 hBcard1; omega)
        (by clear * - hw2; omega) (by clear * - hk₂; omega) (by clear * - hwk2 hw2 hk₂; omega)
        (fun x hx => hBpos x (Multiset.mem_of_mem_erase hx))
        (fun y hy => by rcases Multiset.mem_cons.mp hy with rfl | hyc; (clear * - hk₁; omega); exact hCpos y hyc)
        (by have := congrArg Multiset.sum hBeq; rw [Multiset.sum_cons, hBsum] at this; clear * - this hw2; omega)
        (by simp; clear * - hCsum hk₂; omega)
        (by rw [multiset_card_erase_eq hwB, Multiset.card_cons]; clear * - hcard hfd hBcard1; omega)
        hleaf'
      have hedge := hasEdgeAt_of_multiTreeEdgeAt hmte
      have hcf : ((w - 1) ::ₘ B.erase w).card + ((k₂ - 1) ::ₘ k₁ ::ₘ C').card - 1 = f := by
        simp only [Multiset.card_cons, multiset_card_erase_eq hwB]; clear * - hcard hBcard1; omega
      rw [hcf] at hedge
      rw [← hBeq]
      exact hasTwoDarts_r1_f_1 hf2 (by clear * - hfd; omega) hw2 hk₂ hedge
  · have he1 : e = 1 := by omega
    subst he1
    simp only [one_ne_zero, ↓reduceIte]
    have hnot22 : (∃ w ∈ B, 3 ≤ w) ∨ (3 ≤ k₁ ∧ 3 ≤ k₂) := by
      rcases hok with hB1 | ⟨_, h1, _⟩
      · rcases Multiset.card_eq_one.mp hB1 with ⟨w, rfl⟩
        rw [Multiset.sum_singleton] at hBsum
        exact Or.inl ⟨w, Multiset.mem_singleton_self w, by omega⟩
      · exact h1
    have h22ok : k₁ = 2 ∧ k₂ = 2 → B.card = 1 ∨ 2 ≤ (B.filter (3 ≤ ·)).card ∨ ∃ w ∈ B, 5 ≤ w := by
      intro h22
      rcases hok with hB1 | ⟨_, _, h2⟩
      · exact Or.inl hB1
      · exact Or.inr (h2 h22)
    have hleaf : B.card = 1 ∨ 1 ∈ B ∨ 1 ∈ C' := by
      rcases hok with hB1 | ⟨hL, _, _⟩
      · exact Or.inl hB1
      · rcases hL with h1 | h2 | ⟨h0, _⟩
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
        · omega
    have ht := universal_multiTree_twoFixedAt d (f := f) (K₁ := k₁) (K₂ := k₂) (B := B) (C' := C')
      hf2 (by omega) (by omega) hk₂ hBpos hCpos hBsum hCsum hcard hnot22 h22ok hleaf
    have hax : f ::ₘ Multiset.replicate (d - f) 1 =
        1 ::ₘ 1 ::ₘ ({f} + Multiset.replicate (d - f - 1 - 1) 1) := by
      have hrep : d - f = (d - f - 1 - 1) + 2 := by clear * - hfd; omega
      have h2r : Multiset.replicate 2 (1 : ℕ) = 1 ::ₘ 1 ::ₘ 0 := rfl
      conv_lhs => rw [hrep, Multiset.replicate_add, h2r]
      simp only [← Multiset.singleton_add, add_zero]; ac_rfl
    rwa [hax] at ht

/-- Helper for `ortho_bowtie_realizable`: decompose `X = sub + (X - sub)` and compute card, sum, and `count 1`. -/
private lemma ortho_bowtie_sub_props {d f x y e r : ℕ} {X : Multiset ℕ}
    (hXsum : X.sum = d) (he : e ≤ 1) (hf : 2 ≤ f) (hx : 1 ≤ x) (hy : 2 ≤ y)
    (hsub : (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X) :
    let sub : Multiset ℕ := (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1
    sub + (X - sub) = X ∧
    (X - sub).card + (2 + e + r) = X.card ∧
    (X - sub).sum + (f + x + y + 1 + e + r) = d ∧
    (X - sub).count 1 = X.count 1 - r := by
  intro sub
  have hXeq : sub + (X - sub) = X := multiset_add_sub_cancel_of_le hsub
  have hsub_card : sub.card = 2 + e + r := by
    dsimp only [sub]; by_cases h0 : e = 0
    · subst h0; simp; omega
    · have he1 : e = 1 := by omega
      subst he1; simp; omega
  have hsub_sum : sub.sum = f + x + y + 1 + e + r := by
    dsimp only [sub]; by_cases h0 : e = 0
    · subst h0; simp [Multiset.sum_replicate]; omega
    · have he1 : e = 1 := by omega
      subst he1; simp [Multiset.sum_replicate]; omega
  have hsub_cnt1 : sub.count 1 = r := by
    dsimp only [sub]; rw [Multiset.count_add, Multiset.count_replicate_self]
    by_cases h0 : e = 0
    · subst h0; rw [if_pos rfl, Multiset.count_eq_zero.mpr (by simp; omega), zero_add]
    · rw [if_neg h0, Multiset.count_eq_zero.mpr (by simp; omega), zero_add]
  refine ⟨hXeq, ?_, ?_, ?_⟩
  · have := congrArg Multiset.card hXeq; rw [Multiset.card_add, hsub_card] at this; clear * - this; omega
  · have := congrArg Multiset.sum hXeq; rw [Multiset.sum_add, hXsum, hsub_sum] at this; clear * - this; omega
  · have := congrArg (fun m : Multiset ℕ => m.count 1) hXeq
    rw [Multiset.count_add, hsub_cnt1] at this; clear * - this; omega

/-- Helper for `ortho_bowtie_realizable`: reassemble `sub + rem = X` after `bowtie_glue`. -/
private lemma ortho_bowtie_reassemble_A {f1 b1 b2 e1 s : ℕ} {A A2' : Multiset ℕ}
    (hA_eq : ((if e1 = 0 then ({f1 + b1, b2 + 1} : Multiset ℕ) else {f1, b1 + 1, b2 + 1}) + Multiset.replicate s 1) + A2' = A) :
    ((if e1 = 0 then f1 else 1) + b1) ::ₘ (1 + b2) ::ₘ
      (((if e1 = 0 then (0 : Multiset ℕ) else {f1}) + Multiset.replicate s 1) + A2') = A := by
  rw [← hA_eq]
  by_cases h0 : e1 = 0
  · subst h0; simp only [↓reduceIte, zero_add, Multiset.insert_eq_cons, ← Multiset.singleton_add]
    rw [show 1 + b2 = b2 + 1 by omega]; abel
  · simp only [h0, ↓reduceIte, Multiset.insert_eq_cons, ← Multiset.singleton_add]
    rw [show 1 + b1 = b1 + 1 by omega, show 1 + b2 = b2 + 1 by omega]; abel

private lemma ortho_bowtie_reassemble_C {g2 k1 k2 e2 t : ℕ} {C C1' : Multiset ℕ}
    (hC_eq : ((if e2 = 0 then ({g2 + k1, k2 + 1} : Multiset ℕ) else {g2, k1 + 1, k2 + 1}) + Multiset.replicate t 1) + C1' = C) :
    (k1 + (if e2 = 0 then g2 else 1)) ::ₘ (k2 + 1) ::ₘ
      (C1' + ((if e2 = 0 then (0 : Multiset ℕ) else {g2}) + Multiset.replicate t 1)) = C := by
  rw [← hC_eq]
  by_cases h0 : e2 = 0
  · subst h0; simp only [↓reduceIte, zero_add, Multiset.insert_eq_cons, ← Multiset.singleton_add]
    rw [show k1 + g2 = g2 + k1 by omega]; abel
  · simp only [h0, ↓reduceIte, Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel

/-- Unconditional realizability of the unified 3-mode Orthogonal BowTie infinite family (`OrthoBowTie`). -/
private lemma ortho_bowtie_realizable {d : ℕ} {a b c : Multiset ℕ}
    (ha : Branch d a) (hb : Branch d b) (hc : Branch d c)
    (hcards : a.card + b.card + c.card = d)
    (hbt : ∃ A B C B1 : Multiset ℕ, ({A, B, C} : Multiset (Multiset ℕ)) = {a, b, c} ∧
      B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
      ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
      f1 + 1 + e1 + s = B1.sum ∧ g2 + 1 + e2 + t = d - B1.sum ∧ B1.card + C.card = f1 + 1 + e2 + t ∧
      ∃ b1 b2 k1 k2 : ℕ, 1 + e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1 + e1 ≤ k1 ∧ 2 ≤ k2 ∧
      let sub (X : Multiset ℕ) (f x y e r : ℕ) : Prop :=
        (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X;
      let ok (M : Multiset ℕ) (f x y e r : ℕ) : Prop := M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
        if e = 0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w + y
        else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
      sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧
      ok B1 f1 k1 k2 e1 (C.count 1 - t) ∧ ok (B - B1) g2 b1 b2 e2 (A.count 1 - s)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases hbt with ⟨A, B, C, B1, htr_eq, hB1_le, hB1_pos, hB1_lt,
    e1, he1, e2, he2, s, hsA, t, htC, f1, hf1, g2, hg2,
    hB1_sum, hB2_sum, hrh1, b1, b2, k1, k2, hb1, hb2, hk1, hk2,
    hsubA, hsubC, hok1, hok2⟩
  rcases ortho_triple_mem htr_eq ha hb hc with ⟨hA, hB, hC⟩
  have hABC_card : A.card + B.card + C.card = d :=
    (ortho_triple_card_sum htr_eq).trans hcards
  let B2 := B - B1
  have hB_eq : B1 + B2 = B := multiset_add_sub_cancel_of_le hB1_le
  have hBsum_split : B1.sum + B2.sum = d := by
    have := congrArg Multiset.sum hB_eq; rw [Multiset.sum_add, hB.2.1] at this; exact this
  have hB2_card_eq : B2.card = B.card - B1.card := by
    have := congrArg Multiset.card hB_eq; rw [Multiset.card_add] at this; clear * - this; omega
  let subA_m : Multiset ℕ :=
    (if e1 = 0 then ({f1 + b1, b2 + 1} : Multiset ℕ) else {f1, b1 + 1, b2 + 1}) + Multiset.replicate s 1
  let subC_m : Multiset ℕ :=
    (if e2 = 0 then ({g2 + k1, k2 + 1} : Multiset ℕ) else {g2, k1 + 1, k2 + 1}) + Multiset.replicate t 1
  let A2' := A - subA_m
  let C1' := C - subC_m
  rcases ortho_bowtie_sub_props hA.2.1 he1 hf1 (by clear * - hb1; omega) hb2 hsubA with
    ⟨hA_eq, hA2'_card, hA2'_sum0, hA2'_cnt1⟩
  rcases ortho_bowtie_sub_props hC.2.1 he2 hg2 (by clear * - hk1; omega) hk2 hsubC with
    ⟨hC_eq, hC1'_card, hC1'_sum0, hC1'_cnt1⟩
  change A2'.card + (2 + e1 + s) = A.card at hA2'_card
  change A2'.sum + (f1 + b1 + b2 + 1 + e1 + s) = d at hA2'_sum0
  change A2'.count 1 = A.count 1 - s at hA2'_cnt1
  change C1'.card + (2 + e2 + t) = C.card at hC1'_card
  change C1'.sum + (g2 + k1 + k2 + 1 + e2 + t) = d at hC1'_sum0
  change C1'.count 1 = C.count 1 - t at hC1'_cnt1
  have hA2'_sum : b1 + b2 + A2'.sum = B2.sum := by
    clear * - hA2'_sum0 hB1_sum hBsum_split; omega
  have hC1'_sum : k1 + k2 + C1'.sum = B1.sum := by
    clear * - hC1'_sum0 hB2_sum hBsum_split; omega
  have hok1' : B1.card = 1 ∨ (1 ∈ B1 ∨ 1 ∈ C1' ∨ e1 = 0 ∧ k1 = 1) ∧
      if e1 = 0 then 3 ≤ f1 ∧ ∃ w ∈ B1, 2 ≤ w ∧ 5 ≤ w + k2
      else ((∃ w ∈ B1, 3 ≤ w) ∨ 3 ≤ k1 ∧ 3 ≤ k2) ∧
        (k1 = 2 ∧ k2 = 2 → 2 ≤ (B1.filter (3 ≤ ·)).card ∨ ∃ w ∈ B1, 5 ≤ w) := by
    rcases hok1 with h1 | ⟨hL, hR⟩
    · exact Or.inl h1
    · refine Or.inr ⟨?_, hR⟩
      rcases hL with h1B | hpos | h0
      · exact Or.inl h1B
      · exact Or.inr (Or.inl (Multiset.count_pos.mp (by clear * - hC1'_cnt1 hpos; omega)))
      · exact Or.inr (Or.inr h0)
  have hok2' : B2.card = 1 ∨ (1 ∈ B2 ∨ 1 ∈ A2' ∨ e2 = 0 ∧ b1 = 1) ∧
      if e2 = 0 then 3 ≤ g2 ∧ ∃ w ∈ B2, 2 ≤ w ∧ 5 ≤ w + b2
      else ((∃ w ∈ B2, 3 ≤ w) ∨ 3 ≤ b1 ∧ 3 ≤ b2) ∧
        (b1 = 2 ∧ b2 = 2 → 2 ≤ (B2.filter (3 ≤ ·)).card ∨ ∃ w ∈ B2, 5 ≤ w) := by
    rcases hok2 with h1 | ⟨hL, hR⟩
    · exact Or.inl h1
    · refine Or.inr ⟨?_, hR⟩
      rcases hL with h1B | hpos | h0
      · exact Or.inl h1B
      · exact Or.inr (Or.inl (Multiset.count_pos.mp (by clear * - hA2'_cnt1 hpos; omega)))
      · exact Or.inr (Or.inr h0)
  have hcard1 : B1.card + C1'.card + 1 = f1 := by
    clear * - hC1'_card hrh1 hB1_pos hf1; omega
  have hcard2 : B2.card + A2'.card + 1 = g2 := by
    clear * - hA2'_card hB2_card_eq hABC_card hB1_sum hB2_sum hrh1 hBsum_split hB1_lt hg2; omega
  have hM1 := bowtie_build_piece (d := B1.sum) (f := f1) (k₁ := k1) (k₂ := k2) (e := e1) (B := B1) (C' := C1')
    he1 hf1 (by clear * - hB1_sum; omega) hk1 hk2
    (fun x hx => hB.1 x (Multiset.mem_of_le hB1_le hx))
    (fun y hy => hC.1 y (Multiset.mem_of_le (Multiset.sub_le_self _ _) hy))
    rfl hC1'_sum hcard1 hok1'
  have hM2_raw := bowtie_build_piece (d := B2.sum) (f := g2) (k₁ := b1) (k₂ := b2) (e := e2) (B := B2) (C' := A2')
    he2 hg2 (by clear * - hB2_sum hBsum_split; omega) hb1 hb2
    (fun x hx => hB.1 x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx))
    (fun y hy => hA.1 y (Multiset.mem_of_le (Multiset.sub_le_self _ _) hy))
    rfl hA2'_sum hcard2 hok2'
  have hM2 := hasTwoDarts_swap_xz hM2_raw
  have hglued := bowtie_glue hM1 hM2
  have hrep1 : B1.sum - f1 - 1 - e1 = s := by clear * - hB1_sum; omega
  have hrep2 : B2.sum - g2 - 1 - e2 = t := by clear * - hB2_sum hBsum_split; omega
  have hA_final := ortho_bowtie_reassemble_A hA_eq
  have hC_final := ortho_bowtie_reassemble_C hC_eq
  rw [hrep1, hrep2, hA_final, hB_eq, hC_final] at hglued
  exact ortho_realizable_of_triple_eq htr_eq (realizable_cast hBsum_split hglued)

/-! ### Section 5: Terminal 4-Way Reduction (`H1`..`H4`) and `main` -/

/-- Helper: `card = count 1 + r₂` for any positive multiset. -/
private lemma card_eq_count_one_add_r2 {M : Multiset ℕ} (hpos : ∀ x ∈ M, 1 ≤ x) :
    M.card = M.count 1 + (M.filter (2 ≤ ·)).card := by
  have hsplit := Multiset.filter_add_not (fun x : ℕ => 2 ≤ x) M
  have hc := congrArg Multiset.card hsplit
  rw [Multiset.card_add] at hc
  have h1c : (M.filter (fun x => ¬ 2 ≤ x)).card = M.count 1 := by
    rw [Multiset.count_eq_card_filter_eq]
    congr 1
    exact Multiset.filter_congr (fun x hx => by have := hpos x hx; omega)
  omega

def H1 : Prop :=
  ∀ (d : ℕ), 12 ≤ d → ∀ a b c : Multiset ℕ,
  let T : Multiset (Multiset ℕ) := {a, b, c};
  (∀ m ∈ T, Branch d m ∧ 3 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
  a.card ≤ b.card → b.card ≤ c.card → a.card + b.card + c.card = d →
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
  (∃ m ∈ T, (m.filter (2 ≤ ·)).card = 3) →
  ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H2 : Prop :=
  ∀ (d : ℕ), 15 ≤ d → ∀ a b c : Multiset ℕ,
  let T : Multiset (Multiset ℕ) := {a, b, c};
  (∀ m ∈ T, Branch d m ∧ 4 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
  a.card ≤ b.card → b.card ≤ c.card → a.card + b.card + c.card = d →
  (2 ≤ a.count 1 ∨ 2 ≤ b.count 1 ∨ 2 ≤ c.count 1) →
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
  1 ∈ a → 1 ∈ b → 1 ∈ c →
  ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H3 : Prop :=
  ∀ (d : ℕ), 15 ≤ d → ∀ a b c : Multiset ℕ,
  let T : Multiset (Multiset ℕ) := {a, b, c};
  (∀ m ∈ T, Branch d m ∧ 4 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
  a.card ≤ b.card → b.card ≤ c.card → a.card + b.card + c.card = d →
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
  ¬ (1 ∈ a ∧ 1 ∈ b ∧ 1 ∈ c) → (2 ∈ a ∨ 2 ∈ b ∨ 2 ∈ c) →
  ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

def H4 : Prop :=
  ∀ (d : ℕ), 15 ≤ d → ∀ a b c : Multiset ℕ,
  let T : Multiset (Multiset ℕ) := {a, b, c};
  (∀ m ∈ T, Branch d m ∧ 4 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card) →
  a.card ≤ b.card → b.card ≤ c.card → a.card + b.card + c.card = d →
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
  ¬ (1 ∈ a ∧ 1 ∈ b ∧ 1 ∈ c) → 2 ∉ a → 2 ∉ b → 2 ∉ c →
  ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro hH1 hH2 hH3 hH4 d h _ _ _ a b c ha hb hc _ hab hbc hrh _ hra hrb hrc hboth1 _ _ _ _ hr3a hr3b hr3c hh1 hmulti1 hno_ortho2
  subst hh1
  have hcards : a.card + b.card + c.card = d := by omega
  have hca_eq := card_eq_count_one_add_r2 ha.1
  have hcb_eq := card_eq_count_one_add_r2 hb.1
  have hcc_eq := card_eq_count_one_add_r2 hc.1
  have hsum1_ge3 : 3 ≤ a.count 1 + b.count 1 + c.count 1 := by
    rcases hboth1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := Multiset.count_pos.mpr h1; have := Multiset.count_pos.mpr h2
      rcases hmulti1 with hm | hm | hm <;> omega
    · have := Multiset.count_pos.mpr h1; have := Multiset.count_pos.mpr h2
      rcases hmulti1 with hm | hm | hm <;> omega
    · have := Multiset.count_pos.mpr h1; have := Multiset.count_pos.mpr h2
      rcases hmulti1 with hm | hm | hm <;> omega
  have hd12 : 12 ≤ d := by omega
  have hno_o2' : ¬ (∃ X Y Z : Multiset ℕ, ({X, Y, Z} : Multiset (Multiset ℕ)) = {a, b, c} ∧
      ∃ p ∈ X, 2 ≤ p ∧ ∃ W ∈ Y, 2 ≤ W ∧ ∃ s ≤ Y.count 1, ∃ h1 ≤ 1, ∃ c2 ≤ Z, 1 ≤ c2.card ∧ c2.card < Z.card ∧
      let f2 := Y.card - 1 - s + c2.card + 2 * (1 - h1); let sb := d - W - s;
      f2 < p ∧ sb + 1 ≤ c2.sum ∧ c2.sum + 1 ≤ sb + W ∧ f2 ≤ c2.sum ∧ c2.sum ≤ f2 + X.count 1 ∧
      (h1 = 0 ∨ s < Y.count 1 ∨ c2.sum = sb + 1 ∨ 1 ∈ c2) ∧ (h1 = 1 ∨ p = f2 + 1 ∨ c2.sum < f2 + X.count 1 ∨ 1 ∈ Z - c2)) := by
    intro ⟨X, Y, Z, htr, p, hpX, hp2, W, hWY, hW2, s, hsY, h1, hh1_le, c2, hc2_le, hc2_pos, hc2_lt,
      hf2_lt, hsb_lo, hsb_hi, hf2_le, hc2_hi, hg1, hg2⟩
    apply hno_ortho2
    refine ⟨X, Y, Z, htr, p, hpX, hp2, W, hWY, hW2, s, hsY, h1, hh1_le, c2, hc2_le, hc2_pos, hc2_lt,
      hf2_lt, hsb_lo, hsb_hi, hf2_le, hc2_hi, ?_, ?_⟩
    · rcases hg1 with h0 | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases hg2 with h1' | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  by_cases hbt : ∃ A B C B1 : Multiset ℕ, ({A, B, C} : Multiset (Multiset ℕ)) = {a, b, c} ∧
      B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
      ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
      f1 + 1 + e1 + s = B1.sum ∧ g2 + 1 + e2 + t = d - B1.sum ∧ B1.card + C.card = f1 + 1 + e2 + t ∧
      ∃ b1 b2 k1 k2 : ℕ, 1 + e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1 + e1 ≤ k1 ∧ 2 ≤ k2 ∧
      let sub (X : Multiset ℕ) (f x y e r : ℕ) : Prop := (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X;
      let ok (M : Multiset ℕ) (f x y e r : ℕ) : Prop := M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
        if e = 0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w + y
        else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
      sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1 - t) ∧ ok (B - B1) g2 b1 b2 e2 (A.count 1 - s)
  · exact ortho_bowtie_realizable ha hb hc hcards hbt
  · by_cases hr3 : (a.filter (2 ≤ ·)).card = 3 ∨ (b.filter (2 ≤ ·)).card = 3 ∨ (c.filter (2 ≤ ·)).card = 3
    · apply hH1 d hd12 a b c
      · intro m hm
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact ⟨ha, hra, hr3a⟩
        · exact ⟨hb, hrb, hr3b⟩
        · exact ⟨hc, hrc, hr3c⟩
      · exact hab
      · exact hbc
      · exact hcards
      · exact hboth1
      · exact hmulti1
      · exact hno_o2'
      · exact hbt
      · rcases hr3 with h3 | h3 | h3
        · exact ⟨a, by simp, h3⟩
        · exact ⟨b, by simp, h3⟩
        · exact ⟨c, by simp, h3⟩
    · push Not at hr3
      have hra4 : 4 ≤ (a.filter (2 ≤ ·)).card := by omega
      have hrb4 : 4 ≤ (b.filter (2 ≤ ·)).card := by omega
      have hrc4 : 4 ≤ (c.filter (2 ≤ ·)).card := by omega
      have hd15 : 15 ≤ d := by omega
      have hall4 : ∀ m ∈ ({a, b, c} : Multiset (Multiset ℕ)),
          Branch d m ∧ 4 ≤ (m.filter (2 ≤ ·)).card ∧ 2 ≤ (m.filter (3 ≤ ·)).card := by
        intro m hm
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact ⟨ha, hra4, hr3a⟩
        · exact ⟨hb, hrb4, hr3b⟩
        · exact ⟨hc, hrc4, hr3c⟩
      by_cases ht1 : 1 ∈ a ∧ 1 ∈ b ∧ 1 ∈ c
      · exact hH2 d hd15 a b c hall4 hab hbc hcards hmulti1 hno_o2' hbt ht1.1 ht1.2.1 ht1.2.2
      · by_cases hhas2 : 2 ∈ a ∨ 2 ∈ b ∨ 2 ∈ c
        · exact hH3 d hd15 a b c hall4 hab hbc hcards hboth1 hmulti1 hno_o2' hbt ht1 hhas2
        · push Not at hhas2
          exact hH4 d hd15 a b c hall4 hab hbc hcards hboth1 hmulti1 hno_o2' hbt ht1 hhas2.1 hhas2.2.1 hhas2.2.2

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1
