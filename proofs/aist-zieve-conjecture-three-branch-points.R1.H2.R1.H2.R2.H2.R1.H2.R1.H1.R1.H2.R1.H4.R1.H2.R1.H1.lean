import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1

-- Higher-genus h = 1 Zieve conjecture (min(r2) = 3, 2 in a, generic sBC <= 1, keep-1-on-M1 regime)
-- Credit: @pokemonlover1234
--
-- Proves H1.R1.H2.R1.H4.R1.H2.R1.H1 (generic sBC <= 1, W + V >= 7, keep-1-on-M1 peel
-- condition holds) unconditionally for all d >= 12 via common-part and leaf-peelable M1 peels coupled with
-- general-list GC discrete IVT, M6/M8 tree-grafting, and ParBowTie constructions.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1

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

private lemma ext0_inv {m : ℕ} (p : Perm (Fin m)) : (ext0 p)⁻¹ = ext0 p⁻¹ := rfl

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

private lemma dvd_le_of_pos {g x : ℕ} (hx : 0 < x) (hdvd : g ∣ x) : g ≤ x :=
  Nat.le_of_dvd hx hdvd

private lemma multiset_sub_replicate {m : Multiset ℕ} {v k : ℕ} (hk : k ≤ m.count v) :
    ∃ r : Multiset ℕ, m = Multiset.replicate k v + r := by
  induction k generalizing m with
  | zero => exact ⟨m, by simp⟩
  | succ k ih =>
    have hvm : v ∈ m := Multiset.count_pos.mp (by omega)
    have hk' : k ≤ (m.erase v).count v := by
      rw [Multiset.count_erase_self]; omega
    rcases ih hk' with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [Multiset.replicate_succ, Multiset.cons_add, ← hr, Multiset.cons_erase hvm]

private lemma multiset_gcd_eq_one_of_mem_two_odd {m : Multiset ℕ}
    (h2 : 2 ∈ m) {u : ℕ} (hu : u ∈ m) (hodd : Odd u) : m.gcd = 1 := by
  have hd2 : m.gcd ∣ 2 := Multiset.gcd_dvd h2
  have hdu : m.gcd ∣ u := Multiset.gcd_dvd hu
  have hle2 : m.gcd ≤ 2 := Nat.le_of_dvd (by decide) hd2
  have hne0 : m.gcd ≠ 0 := by
    intro h0; rw [h0] at hd2; exact absurd (zero_dvd_iff.mp hd2) (by decide)
  have hne2 : m.gcd ≠ 2 := by
    intro h2eq; rw [h2eq] at hdu
    rcases hodd with ⟨t, rfl⟩
    rcases hdu with ⟨r, hr⟩
    omega
  omega

/-- If every element of `m` equals `k`, then `m = Multiset.replicate m.card k`. -/
private lemma multiset_eq_replicate_of_all_eq {m : Multiset ℕ} {k : ℕ}
    (h : ∀ x ∈ m, x = k) : m = Multiset.replicate m.card k :=
  Multiset.eq_replicate_card.mpr h

/-- Cardinality and sum decomposition for a multiset supported on `{1, 2, 3}`. -/
private lemma multiset_card_sum_123 {m : Multiset ℕ}
    (hpos : ∀ x ∈ m, 0 < x) (hle3 : ∀ x ∈ m, x ≤ 3) :
    m.card = m.count 1 + m.count 2 + m.count 3 ∧
    m.sum = m.count 1 + 2 * m.count 2 + 3 * m.count 3 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hxpos : 0 < x := hpos x (Multiset.mem_cons_self _ _)
    have hxle : x ≤ 3 := hle3 x (Multiset.mem_cons_self _ _)
    have ⟨hcard, hsum⟩ := ih (fun y hy => hpos y (Multiset.mem_cons_of_mem hy))
      (fun y hy => hle3 y (Multiset.mem_cons_of_mem hy))
    have hx123 : x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases hx123 with rfl | rfl | rfl <;>
      simp <;> omega

/-- Cardinality and sum decomposition for a multiset supported on `{1, 2}`. -/
private lemma multiset_card_sum_12 {m : Multiset ℕ}
    (hpos : ∀ x ∈ m, 0 < x) (hle2 : ∀ x ∈ m, x ≤ 2) :
    m.card = m.count 1 + m.count 2 ∧
    m.sum = m.count 1 + 2 * m.count 2 := by
  have ⟨hc, hs⟩ := multiset_card_sum_123 hpos (fun x hx => le_trans (hle2 x hx) (by omega))
  have hc3 : m.count 3 = 0 := Multiset.count_eq_zero.mpr (fun h => by have := hle2 3 h; omega)
  omega

/-- Cardinality and sum decomposition for a multiset supported on `{2, 3, 4}`. -/
private lemma multiset_card_sum_234 {m : Multiset ℕ}
    (hge2 : ∀ x ∈ m, 2 ≤ x) (hle4 : ∀ x ∈ m, x ≤ 4) :
    m.card = m.count 2 + m.count 3 + m.count 4 ∧
    m.sum = 2 * m.count 2 + 3 * m.count 3 + 4 * m.count 4 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hxge : 2 ≤ x := hge2 x (Multiset.mem_cons_self _ _)
    have hxle : x ≤ 4 := hle4 x (Multiset.mem_cons_self _ _)
    have ⟨hcard, hsum⟩ := ih (fun y hy => hge2 y (Multiset.mem_cons_of_mem hy))
      (fun y hy => hle4 y (Multiset.mem_cons_of_mem hy))
    have hx234 : x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases hx234 with rfl | rfl | rfl <;>
      simp <;> omega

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

/-- Transitivity of 2-vertex edge gluing `(x₁ ⊕ x₂, (y₁ ⊕ y₂) τ, τ (z₁ ⊕ z₂))`. -/
private lemma glue_2edge_transitive {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let e₁ := finSumFinEquiv (Sum.inl u₁)
    let e₂ := finSumFinEquiv (Sum.inr u₂)
    let τ := swap e₁ e₂
    Transitive (permSum x₁ x₂) (permSum y₁ y₂ * τ) (τ * permSum z₁ z₂) := by
  intro e₁ e₂ τ
  let x' : Perm (Fin (d₁ + d₂)) := permSum x₁ x₂
  let y' : Perm (Fin (d₁ + d₂)) := permSum y₁ y₂ * τ
  let z' : Perm (Fin (d₁ + d₂)) := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  rw [transitive_iff_xy hxyz']
  let H := Subgroup.closure ({x', y'} : Set (Perm (Fin (d₁ + d₂))))
  have hx'H : x' ∈ H := Subgroup.subset_closure (Set.mem_insert x' _)
  have hy'H : y' ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'))
  have hdisj : ¬ (permSum y₁ y₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hsc_e1_e2 : y'.SameCycle e₁ e₂ :=
    (sameCycle_mul_swap (permSum y₁ y₂) hdisj e₂).mpr (Or.inr (SameCycle.refl _ e₂))
  have hsc_e1_y1u1 : y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
    (sameCycle_mul_swap (permSum y₁ y₂) hdisj _).mpr
      (Or.inl ⟨1, by rw [zpow_one]; exact permSum_inl y₁ y₂ u₁⟩)
  have hsc_e2_y2u2 : y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
    hsc_e1_e2.symm.trans ((sameCycle_mul_swap (permSum y₁ y₂) hdisj _).mpr
      (Or.inr ⟨1, by rw [zpow_one]; exact permSum_inr y₁ y₂ u₂⟩))
  rcases hsc_e1_y1u1 with ⟨k₁, hk₁⟩
  rcases hsc_e2_y2u2 with ⟨k₂, hk₂⟩
  rcases hsc_e1_e2 with ⟨km, hkm⟩
  -- Left half: P₁ i := ∃ g ∈ H, g e₁ = inl i
  let P₁ : Fin d₁ → Prop := fun i => ∃ g ∈ H, g e₁ = finSumFinEquiv (Sum.inl i)
  have hP1_u1 : P₁ u₁ := ⟨1, H.one_mem, rfl⟩
  have hP1_all : ∀ i : Fin d₁, P₁ i := by
    let K₁ : Subgroup (Perm (Fin d₁)) := {
      carrier := { g₁ | ∀ i, P₁ i ↔ P₁ (g₁ i) }
      mul_mem' := fun ha hb i => (hb i).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha i => by
        have := (ha (a⁻¹ i)).symm
        simpa using this
    }
    have hle₁ : Subgroup.closure ({x₁, y₁} : Set (Perm (Fin d₁))) ≤ K₁ := by
      rw [Subgroup.closure_le]
      intro g₁ hg₁
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₁
      rcases hg₁ with hg₁ | hg₁
      · rw [hg₁]; intro i
        constructor
        · rintro ⟨g, hg, hgi⟩
          exact ⟨x' * g, H.mul_mem hx'H hg, by rw [Perm.mul_apply, hgi, permSum_inl]⟩
        · rintro ⟨g, hg, hgi⟩
          refine ⟨x'⁻¹ * g, H.mul_mem (H.inv_mem hx'H) hg, ?_⟩
          rw [Perm.mul_apply, hgi]
          change (permSum x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i))) = _
          rw [permSum_inv, permSum_inl, perm_inv_apply]
      · rw [hg₁]; intro i
        constructor
        · rintro ⟨g, hg, hgi⟩
          by_cases hi : i = u₁
          · subst hi; exact ⟨y' ^ k₁, Subgroup.zpow_mem H hy'H k₁, hk₁⟩
          · have hne1 : finSumFinEquiv (Sum.inl i) ≠ e₁ := fun h =>
              hi (Sum.inl.inj (finSumFinEquiv.injective h))
            have hne2 : finSumFinEquiv (Sum.inl i) ≠ e₂ := fun h =>
              Sum.inl_ne_inr (finSumFinEquiv.injective h)
            refine ⟨y' * g, H.mul_mem hy'H hg, ?_⟩
            rw [Perm.mul_apply, hgi]
            change permSum y₁ y₂ (τ (finSumFinEquiv (Sum.inl i))) = _
            rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl]
        · rintro ⟨g, hg, hgi⟩
          by_cases hi : i = u₁
          · subst hi; exact hP1_u1
          · have hne1 : finSumFinEquiv (Sum.inl i) ≠ e₁ := fun h =>
              hi (Sum.inl.inj (finSumFinEquiv.injective h))
            have hne2 : finSumFinEquiv (Sum.inl i) ≠ e₂ := fun h =>
              Sum.inl_ne_inr (finSumFinEquiv.injective h)
            refine ⟨y'⁻¹ * g, H.mul_mem (H.inv_mem hy'H) hg, ?_⟩
            rw [Perm.mul_apply, hgi]
            have hinv : y'⁻¹ = τ * permSum y₁⁻¹ y₂⁻¹ := by
              simp only [y', τ, mul_inv_rev, swap_inv, permSum_inv]
            rw [hinv, Perm.mul_apply, permSum_inl, perm_inv_apply,
              swap_apply_of_ne_of_ne hne1 hne2]
    intro i
    rcases ((transitive_iff_xy hxyz₁).mp htr₁) u₁ i with ⟨g₁, hg₁, hgi⟩
    exact hgi ▸ (hle₁ hg₁ u₁).mp hP1_u1
  -- Right half: P₂ j := ∃ g ∈ H, g e₂ = inr j
  let P₂ : Fin d₂ → Prop := fun j => ∃ g ∈ H, g e₂ = finSumFinEquiv (Sum.inr j)
  have hP2_u2 : P₂ u₂ := ⟨1, H.one_mem, rfl⟩
  have hP2_all : ∀ j : Fin d₂, P₂ j := by
    let K₂ : Subgroup (Perm (Fin d₂)) := {
      carrier := { g₂ | ∀ j, P₂ j ↔ P₂ (g₂ j) }
      mul_mem' := fun ha hb j => (hb j).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha j => by
        have := (ha (a⁻¹ j)).symm
        simpa using this
    }
    have hle₂ : Subgroup.closure ({x₂, y₂} : Set (Perm (Fin d₂))) ≤ K₂ := by
      rw [Subgroup.closure_le]
      intro g₂ hg₂
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₂
      rcases hg₂ with hg₂ | hg₂
      · rw [hg₂]; intro j
        constructor
        · rintro ⟨g, hg, hgj⟩
          exact ⟨x' * g, H.mul_mem hx'H hg, by rw [Perm.mul_apply, hgj, permSum_inr]⟩
        · rintro ⟨g, hg, hgj⟩
          refine ⟨x'⁻¹ * g, H.mul_mem (H.inv_mem hx'H) hg, ?_⟩
          rw [Perm.mul_apply, hgj]
          change (permSum x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j))) = _
          rw [permSum_inv, permSum_inr, perm_inv_apply]
      · rw [hg₂]; intro j
        constructor
        · rintro ⟨g, hg, hgj⟩
          by_cases hj : j = u₂
          · subst hj; exact ⟨y' ^ k₂, Subgroup.zpow_mem H hy'H k₂, hk₂⟩
          · have hne1 : finSumFinEquiv (Sum.inr j) ≠ e₁ := fun h =>
              Sum.inr_ne_inl (finSumFinEquiv.injective h)
            have hne2 : finSumFinEquiv (Sum.inr j) ≠ e₂ := fun h =>
              hj (Sum.inr.inj (finSumFinEquiv.injective h))
            refine ⟨y' * g, H.mul_mem hy'H hg, ?_⟩
            rw [Perm.mul_apply, hgj]
            change permSum y₁ y₂ (τ (finSumFinEquiv (Sum.inr j))) = _
            rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inr]
        · rintro ⟨g, hg, hgj⟩
          by_cases hj : j = u₂
          · subst hj; exact hP2_u2
          · have hne1 : finSumFinEquiv (Sum.inr j) ≠ e₁ := fun h =>
              Sum.inr_ne_inl (finSumFinEquiv.injective h)
            have hne2 : finSumFinEquiv (Sum.inr j) ≠ e₂ := fun h =>
              hj (Sum.inr.inj (finSumFinEquiv.injective h))
            refine ⟨y'⁻¹ * g, H.mul_mem (H.inv_mem hy'H) hg, ?_⟩
            rw [Perm.mul_apply, hgj]
            have hinv : y'⁻¹ = τ * permSum y₁⁻¹ y₂⁻¹ := by
              simp only [y', τ, mul_inv_rev, swap_inv, permSum_inv]
            rw [hinv, Perm.mul_apply, permSum_inr, perm_inv_apply,
              swap_apply_of_ne_of_ne hne1 hne2]
    intro j
    rcases ((transitive_iff_xy hxyz₂).mp htr₂) u₂ j with ⟨g₂, hg₂, hgj⟩
    exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_u2
  -- Every vertex is reachable from e₁
  have hfrom_e1 : ∀ v : Fin (d₁ + d₂), ∃ g ∈ H, g e₁ = v := by
    intro v
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective v
    cases s with
    | inl i => exact hP1_all i
    | inr j =>
      rcases hP2_all j with ⟨g, hg, hgj⟩
      refine ⟨g * y' ^ km, H.mul_mem hg (Subgroup.zpow_mem H hy'H km), ?_⟩
      rw [Perm.mul_apply, hkm, hgj]
  intro a b
  rcases hfrom_e1 a with ⟨ga, hga, hgae⟩
  rcases hfrom_e1 b with ⟨gb, hgb, hgbe⟩
  refine ⟨gb * ga⁻¹, H.mul_mem hgb (H.inv_mem hga), ?_⟩
  rw [Perm.mul_apply, ← hgae, perm_inv_apply, hgbe]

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

/-- Merge two distinct `y`-cycles and two distinct `z`-cycles via a single swap at fixed `d`,
preserving `x`, `x * y * z = 1`, and `Transitive` unconditionally while raising genus by 1. -/
private lemma raise_genus_merge_yz {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    {u v : Fin d} (hny : ¬ y.SameCycle u v) (hnz : ¬ z.SameCycle u v) :
    let t := swap u v
    let y' := y * t
    let z' := t * z
    x * y' * z' = 1 ∧ Transitive x y' z' ∧
    fullCycleType y' + {oL y u, oL y v} = fullCycleType y + {oL y u + oL y v} ∧
    fullCycleType z' + {oL z u, oL z v} = fullCycleType z + {oL z u + oL z v} := by
  intro t y' z'
  have hxyz' : x * y' * z' = 1 := by
    calc x * (y * t) * (t * z) = x * y * (t * t) * z := by group
      _ = x * y * z := by simp [t]
      _ = 1 := hxyz
  have htr' : Transitive x y' z' := by
    rw [transitive_iff_yz hxyz']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G' := Subgroup.closure ({y', z'} : Set (Perm (Fin d)))
    have hy' : y' ∈ G' := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G' := Subgroup.subset_closure (by simp)
    have hstep_y : ∀ a b : Fin d, y.SameCycle a b → ∃ g ∈ G', g a = b := by
      intro a b hab
      have hsc : y'.SameCycle a b := by
        by_cases ha1 : y.SameCycle u a
        · have hb1 : y.SameCycle u b := ha1.trans hab
          have h1 := (sameCycle_mul_swap y hny a).mpr (Or.inl ha1)
          have h2 := (sameCycle_mul_swap y hny b).mpr (Or.inl hb1)
          exact h1.symm.trans h2
        · by_cases ha2 : y.SameCycle v a
          · have hb2 : y.SameCycle v b := ha2.trans hab
            have h1 := (sameCycle_mul_swap y hny a).mpr (Or.inr ha2)
            have h2 := (sameCycle_mul_swap y hny b).mpr (Or.inr hb2)
            exact h1.symm.trans h2
          · exact (sameCycle_mul_swap_other y ha1 ha2).mpr hab
      rcases hsc with ⟨k, hk⟩
      exact ⟨y' ^ k, Subgroup.zpow_mem G' hy' k, hk⟩
    have hstep_z : ∀ a b : Fin d, z.SameCycle a b → ∃ g ∈ G', g a = b := by
      intro a b hab
      have hsc : z'.SameCycle a b := by
        by_cases ha1 : z.SameCycle u a
        · have hb1 : z.SameCycle u b := ha1.trans hab
          have h1 := (sameCycle_swap_mul z hnz a).mpr (Or.inl ha1)
          have h2 := (sameCycle_swap_mul z hnz b).mpr (Or.inl hb1)
          exact h1.symm.trans h2
        · by_cases ha2 : z.SameCycle v a
          · have hb2 : z.SameCycle v b := ha2.trans hab
            have h1 := (sameCycle_swap_mul z hnz a).mpr (Or.inr ha2)
            have h2 := (sameCycle_swap_mul z hnz b).mpr (Or.inr hb2)
            exact h1.symm.trans h2
          · exact (sameCycle_swap_mul_other z ha1 ha2).mpr hab
      rcases hsc with ⟨k, hk⟩
      exact ⟨z' ^ k, Subgroup.zpow_mem G' hz' k, hk⟩
    intro i j
    rcases htr_yz i j with ⟨g0, hg0, rfl⟩
    induction hg0 using Subgroup.closure_induction generalizing i with
    | mem s hs =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · exact hstep_y i (s i) ⟨1, by simp⟩
      · exact hstep_z i (s i) ⟨1, by simp⟩
    | one => exact ⟨1, G'.one_mem, rfl⟩
    | mul f1 f2 _ _ ih1 ih2 =>
      rcases ih2 i with ⟨g2, hg2, heq2⟩
      rcases ih1 (f2 i) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, G'.mul_mem hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv f _ ih =>
      rcases ih (f⁻¹ i) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, G'.inv_mem hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  exact ⟨hxyz', htr', fullCycleType_mul_swap y hny, fullCycleType_swap_mul z hnz⟩

/-- A transitive single-non-digon constellation of arbitrary genus (`x` has cycle type `{f, 1^(d-f)}`). -/
private def HasR1 (d f : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ x y z : Perm (Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c

private lemma hasR1_cast {d d' f f' : ℕ} {b c : Multiset ℕ}
    (hd : d = d') (hf : f = f') (hr : HasR1 d f b c) : HasR1 d' f' b c := by
  subst hd; subst hf; exact hr

private lemma hasR1_symm {d f : ℕ} {b c : Multiset ℕ} (hr : HasR1 d f b c) : HasR1 d f c b := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases realizable_swap_bc ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩ with
    ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩
  exact ⟨x', y', z', hxyz', htr', hfx', hfy', hfz'⟩

private lemma hasR1_of_multiTree {d : ℕ} {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasR1 d (b.card + c.card - 1) b c := by
  rcases ht with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  exact ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩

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

private lemma transitive_of_single_cycle_pow {d : ℕ} [NeZero d] {x y z : Perm (Fin d)}
    (hpow : ∀ k : Fin d, (x ^ k.val) 0 = k) : Transitive x y z := by
  let G := Subgroup.closure ({x, y, z} : Set (Perm (Fin d)))
  have hx : x ∈ G := Subgroup.subset_closure (by simp)
  intro i j
  refine ⟨x ^ j.val * (x ^ i.val)⁻¹, G.mul_mem (G.pow_mem hx j.val) (G.inv_mem (G.pow_mem hx i.val)), ?_⟩
  rw [Perm.mul_apply]
  have hinv : (x ^ i.val)⁻¹ i = 0 := by
    calc (x ^ i.val)⁻¹ i = (x ^ i.val)⁻¹ ((x ^ i.val) 0) := by rw [hpow i]
      _ = 0 := perm_inv_apply (x ^ i.val) 0
  rw [hinv, hpow j]

private lemma oL_eq_two_of_involution {d : ℕ} {p : Perm (Fin d)} {u : Fin d}
    (hne : p u ≠ u) (h2 : p (p u) = u) : oL p u = 2 := by
  have horb : orbSet p u = {u, p u} := by
    ext v
    simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      have haux : ∀ m : ℤ, (p ^ m) u = u ∨ (p ^ m) u = p u := by
        intro m
        have hpi : p⁻¹ u = p u := (Perm.inv_eq_iff_eq).mpr h2.symm
        induction m using Int.induction_on with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
          rcases ih with h | h <;> rw [h]
          · exact Or.inr rfl
          · exact Or.inl h2
        | pred n ih =>
          rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]
          rcases ih with h | h <;> rw [h]
          · exact Or.inr hpi
          · exact Or.inl (perm_inv_apply p u)
      exact haux k
    · rintro (hv | hv)
      · rw [hv]
      · rw [hv]; exact ⟨1, by simp⟩
  simp only [oL, horb, Finset.card_pair hne.symm]

/-- A transitive single-non-digon constellation of arbitrary genus possessing a marked dart
    incident to a white `w`-cycle and a black `v`-cycle. -/
private def HasR1Edge (d f : ℕ) (b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL z u = v

private lemma hasR1Edge_cast {d d' f f' : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (hd : d = d') (hf : f = f') (hr : HasR1Edge d f b c w v) : HasR1Edge d' f' b c w v := by
  subst hd; subst hf; exact hr

private lemma hasR1Edge_symm {d f : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (hr : HasR1Edge d f b c w v) : HasR1Edge d f c b v w := by
  rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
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
      rcases hs with rfl | rfl | rfl
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j
    rcases htr i j with ⟨p, hp, hij⟩
    exact ⟨p, hsub hp, hij⟩
  exact ⟨x⁻¹, z⁻¹, y⁻¹, u, hxyz', htr', by rw [fullCycleType_inv, hfx],
    by rw [fullCycleType_inv, hfz], by rw [fullCycleType_inv, hfy],
    by rw [oL_inv, hzu], by rw [oL_inv, hyu]⟩

private lemma hasR1Edge_of_multiTreeEdgeAt {d : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasR1Edge d (b.card + c.card - 1) b c w v := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩

private lemma hasR1Edge_of_star_left {d f v : ℕ} {cr : Multiset ℕ}
    (hr : HasR1 d f {d} (v ::ₘ cr)) : HasR1Edge d f {d} (v ::ₘ cr) d v := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v cr) with ⟨u, hu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, oL_eq_of_fullCycleType_singleton hfy u, hu⟩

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

/-- Symmetric `z`-cycle version of `exists_face_dart_y_gen`. -/
private lemma exists_face_dart_z_gen {d f : ℕ} {x y z : Perm (Fin d)} {g : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (hf1 : 1 ≤ f)
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    (hg : oL x g = f) (u : Fin d) :
    ∃ e : Fin d, z.SameCycle u e ∧ x.SameCycle g (y e) := by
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
      rcases hs with rfl | rfl | rfl
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j
    rcases htr i j with ⟨p, hp, hij⟩
    exact ⟨p, hsub hp, hij⟩
  have hfx' : fullCycleType x⁻¹ = f ::ₘ Multiset.replicate (d - f) 1 := by
    rw [fullCycleType_inv]; exact hfx
  rcases exists_face_dart_y_gen hxyz' htr' hf1 hfx' (by rw [oL_inv]; exact hg) u with ⟨e, hez, hex⟩
  have hzi : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hex' : x.SameCycle g (y e) := by
    rw [sameCycle_inv_iff, hzi, Perm.mul_apply] at hex
    exact hex.trans ⟨-1, by simp⟩
  exact ⟨e, (sameCycle_inv_iff z u e).mp hez, hex'⟩

/-- Subdivision of a `2`-cycle `(a, b)` of `z`: adds a `2`-cycle to `y` and a `2`-cycle to `z`,
    creates a marked `(2, 2)` edge at `0`, preserves all other cycles of `y` and `z`, and
    extends `x` by `+2` on `a`'s cycle (if `x.SameCycle a b`) or `(+1, +1)` on `a`'s and `b`'s cycles. -/
private lemma subdiv_z2_add_y2 {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    {a b : Fin d} (hab : a ≠ b) (hza : z a = b) (hzb : z b = a) :
    let p0 : Fin (d + 2) := 0
    let p1 : Fin (d + 2) := (0 : Fin (d + 1)).succ
    let a' : Fin (d + 2) := a.succ.succ
    let b' : Fin (d + 2) := b.succ.succ
    let x0 := ext0 (ext0 x)
    let y0 := ext0 (ext0 y)
    let z0 := ext0 (ext0 z)
    let x' := swap b' p0 * swap a' p1 * x0
    let y' := y0 * swap p0 p1
    let z' := (swap b' p0 * z0 * swap b' p0) * swap b' p1
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType y' = 2 ::ₘ fullCycleType y ∧
    fullCycleType z' = 2 ::ₘ fullCycleType z ∧
    oL y' p0 = 2 ∧ oL z' p0 = 2 ∧
    (∀ u : Fin d, oL y' u.succ.succ = oL y u) ∧
    (∀ u : Fin d, u ≠ a → u ≠ b → oL z' u.succ.succ = oL z u) ∧
    (x.SameCycle a b → fullCycleType x' + {oL x a} = fullCycleType x + {oL x a + 2}) ∧
    (¬ x.SameCycle a b →
      fullCycleType x' + {oL x a, oL x b} = fullCycleType x + {oL x a + 1, oL x b + 1}) := by
  intro p0 p1 a' b' x0 y0 z0 x' y' z'
  have hp01 : p0 ≠ p1 := (Fin.succ_ne_zero _).symm
  have ha'0 : a' ≠ p0 := Fin.succ_ne_zero _
  have hb'0 : b' ≠ p0 := Fin.succ_ne_zero _
  have ha'1 : a' ≠ p1 := fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h)
  have hb'1 : b' ≠ p1 := fun h => Fin.succ_ne_zero b (Fin.succ_injective _ h)
  have ha'b' : a' ≠ b' := fun h => hab (Fin.succ_injective _ (Fin.succ_injective _ h))
  have hxinv : x⁻¹ = y * z := by
    calc x⁻¹ = x⁻¹ * (x * y * z) := by rw [hxyz, mul_one]
      _ = y * z := by group
  have hyz_eq : y' * z' = x0⁻¹ * swap a' p1 * swap b' p0 := by
    apply Equiv.ext; intro v
    have h0 : x0⁻¹ = y0 * z0 := by
      simp only [x0, y0, z0, ext0_inv, ← ext0_mul, hxinv]
    refine Fin.cases ?_ (fun v1 => Fin.cases ?_ (fun u => ?_) v1) v
    · show (y' * z') p0 = (x0⁻¹ * swap a' p1 * swap b' p0) p0
      simp only [Perm.mul_apply, y', z', h0,
        swap_apply_of_ne_of_ne hb'0.symm hp01, swap_apply_right,
        swap_apply_of_ne_of_ne ha'b'.symm hb'1]
      have hz0b : z0 b' = a' := by simp only [z0, b', a', ext0_succ, hzb]
      rw [hz0b, swap_apply_of_ne_of_ne ha'b' ha'0, swap_apply_of_ne_of_ne ha'0 ha'1]
    · show (y' * z') p1 = (x0⁻¹ * swap a' p1 * swap b' p0) p1
      simp only [Perm.mul_apply, y', z', h0,
        swap_apply_right, swap_apply_left, swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
      have hz0p0 : z0 p0 = p0 := ext0_zero _
      have hz0a : z0 a' = b' := by simp only [z0, a', b', ext0_succ, hza]
      rw [hz0p0, swap_apply_right, swap_apply_of_ne_of_ne hb'0 hb'1, hz0a]
    · by_cases hua : u = a
      · subst hua
        show (y' * z') a' = (x0⁻¹ * swap a' p1 * swap b' p0) a'
        simp only [Perm.mul_apply, y', z', h0,
          swap_apply_of_ne_of_ne ha'b' ha'1, swap_apply_of_ne_of_ne ha'b' ha'0, swap_apply_left]
        have hz0a : z0 a' = b' := by simp only [z0, a', b', ext0_succ, hza]
        have hz0p1 : z0 p1 = p1 := by simp only [z0, p1, ext0_succ, ext0_zero]
        rw [hz0a, swap_apply_left, swap_apply_left, hz0p1]
      · by_cases hub : u = b
        · subst hub
          show (y' * z') b' = (x0⁻¹ * swap a' p1 * swap b' p0) b'
          simp only [Perm.mul_apply, y', z', h0,
            swap_apply_left, swap_apply_of_ne_of_ne hb'1.symm hp01.symm,
            swap_apply_of_ne_of_ne ha'0.symm hp01]
          have hz0p1 : z0 p1 = p1 := by simp only [z0, p1, ext0_succ, ext0_zero]
          have hz0p0 : z0 p0 = p0 := ext0_zero _
          rw [hz0p1, swap_apply_of_ne_of_ne hb'1.symm hp01.symm, swap_apply_right, hz0p0]
        · have hu'a : u.succ.succ ≠ a' := fun h => hua (Fin.succ_injective _ (Fin.succ_injective _ h))
          have hu'b : u.succ.succ ≠ b' := fun h => hub (Fin.succ_injective _ (Fin.succ_injective _ h))
          have hu'0 : u.succ.succ ≠ p0 := Fin.succ_ne_zero _
          have hu'1 : u.succ.succ ≠ p1 := fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
          have hzub : (z u).succ.succ ≠ b' := fun h => by
            have := Fin.succ_injective _ (Fin.succ_injective _ h)
            exact hua (z.injective (this.trans hza.symm))
          have hzu0 : (z u).succ.succ ≠ p0 := Fin.succ_ne_zero _
          have hzu1 : (z u).succ.succ ≠ p1 := fun h => Fin.succ_ne_zero (z u) (Fin.succ_injective _ h)
          simp only [Perm.mul_apply, z0, y', z', h0,
            swap_apply_of_ne_of_ne hu'b hu'1, swap_apply_of_ne_of_ne hu'b hu'0,
            swap_apply_of_ne_of_ne hu'a hu'1, swap_apply_of_ne_of_ne hzub hzu0,
            swap_apply_of_ne_of_ne hzu0 hzu1, ext0_succ]
  have hxyz' : x' * y' * z' = 1 := by
    rw [mul_assoc, hyz_eq]
    calc (swap b' p0 * swap a' p1 * x0) * (x0⁻¹ * swap a' p1 * swap b' p0)
        = swap b' p0 * swap a' p1 * (x0 * x0⁻¹) * swap a' p1 * swap b' p0 := by group
      _ = swap b' p0 * (swap a' p1 * swap a' p1) * swap b' p0 := by simp [mul_assoc]
      _ = 1 := by simp
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hxyz']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 2))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have hz'p0 : z' p0 = a' := by
      simp only [z', z0, p0, p1, a', b', Perm.mul_apply,
        swap_apply_of_ne_of_ne hb'0.symm hp01, swap_apply_right, ext0_succ, hzb, swap_apply_of_ne_of_ne ha'b' ha'0]
    have hy'p0 : y' p0 = p1 := by
      simp only [y', y0, Perm.mul_apply, swap_apply_left, p1, ext0_succ, ext0_zero]
    have hz'p1 : z' p1 = b' := by
      simp only [z', z0, p0, p1, b', Perm.mul_apply, swap_apply_right, swap_apply_left, ext0_zero]
    have hz'a' : z' a' = p0 := by
      simp only [z', z0, p0, p1, a', b', Perm.mul_apply,
        swap_apply_of_ne_of_ne ha'b' ha'1, swap_apply_of_ne_of_ne ha'b' ha'0,
        ext0_succ, hza, swap_apply_left]
    have hz'b' : z' b' = p1 := by
      simp only [z', z0, p0, p1, b', Perm.mul_apply, swap_apply_left,
        swap_apply_of_ne_of_ne hb'1.symm hp01.symm, ext0_zero, ext0_succ]
    have hstep : ∀ u : Fin d,
        (∃ g ∈ G, g u.succ.succ = (y u).succ.succ) ∧
        (∃ g ∈ G, g u.succ.succ = (z u).succ.succ) := by
      intro u
      have hu0 : u.succ.succ ≠ p0 := Fin.succ_ne_zero _
      have hu1 : u.succ.succ ≠ p1 := fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
      refine ⟨⟨y', hy', by simp only [y', y0, Perm.mul_apply, swap_apply_of_ne_of_ne hu0 hu1, ext0_succ]⟩, ?_⟩
      by_cases hua : u = a
      · subst hua
        refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hz' hy') hz', ?_⟩
        simp only [Perm.mul_apply, hza]
        change z' (y' (z' a')) = b'
        rw [hz'a', hy'p0, hz'p1]
      · by_cases hub : u = b
        · subst hub
          have hy'p1 : y' p1 = p0 := by
            simp only [y', y0, Perm.mul_apply, swap_apply_right, p0, ext0_zero]
          refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hz' hy') hz', ?_⟩
          simp only [Perm.mul_apply, hzb]
          change z' (y' (z' b')) = a'
          rw [hz'b', hy'p1, hz'p0]
        · have hu'b : u.succ.succ ≠ b' := fun h => hub (Fin.succ_injective _ (Fin.succ_injective _ h))
          have hzub : (z u).succ.succ ≠ b' := fun h =>
            hua (z.injective ((Fin.succ_injective _ (Fin.succ_injective _ h)).trans hza.symm))
          have hzu0 : (z u).succ.succ ≠ p0 := Fin.succ_ne_zero _
          refine ⟨z', hz', ?_⟩
          simp only [z', z0, p0, p1, b', Perm.mul_apply, swap_apply_of_ne_of_ne hu'b hu1,
            swap_apply_of_ne_of_ne hu'b hu0, ext0_succ, swap_apply_of_ne_of_ne hzub hzu0]
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ u : Fin d, ∃ g ∈ G, g u.succ.succ = (g0 u).succ.succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with rfl | rfl
        · exact (hstep u).1
        · exact (hstep u).2
      | one => intro u; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro u
        rcases ih2 u with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 u) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by rw [Perm.mul_apply, h2, h1, Perm.mul_apply]⟩
      | inv f _ ih =>
        intro u
        rcases ih (f⁻¹ u) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        rw [perm_apply_inv] at h
        exact (Perm.inv_eq_iff_eq).mpr h.symm
    have hreach0 : ∀ v : Fin (d + 2), ∃ g ∈ G, g p0 = v := by
      intro v
      refine Fin.cases ⟨1, G.one_mem, rfl⟩ (fun v1 => Fin.cases ⟨y', hy', hy'p0⟩ (fun u => ?_) v1) v
      rcases htr_yz a u with ⟨g0, hg0, hga⟩
      rcases hlift g0 hg0 a with ⟨g, hg, hgg⟩
      exact ⟨g * z', G.mul_mem hg hz', by rw [Perm.mul_apply, hz'p0, hgg, hga]⟩
    intro i j
    rcases hreach0 i with ⟨gi, hgi, hi⟩
    rcases hreach0 j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by rw [Perm.mul_apply, ← hi, perm_inv_apply, hj]⟩
  -- fullCycleType y'
  have hny0 : ¬ y0.SameCycle p0 p1 := fun h => ext0_not_sameCycle_zero (ext0 y) 0 h.symm
  have hoy0 : oL y0 p0 = 1 := ext0_oL_zero (ext0 y)
  have hoy1 : oL y0 p1 = 1 := by rw [show oL y0 p1 = oL (ext0 y) 0 from ext0_oL_succ (ext0 y) 0, ext0_oL_zero]
  have hfy' : fullCycleType y' = 2 ::ₘ fullCycleType y := by
    have h := fullCycleType_mul_swap y0 hny0
    rw [hoy0, hoy1, ext0_fullCycleType, ext0_fullCycleType] at h
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at h
    have h1 : fullCycleType y' + ({1} + {1}) = (2 ::ₘ fullCycleType y) + ({1} + {1}) := by
      rw [h]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hoLy'0 : oL y' p0 = 2 := by rw [oL_mul_swap_left y0 hny0, hoy0, hoy1]
  have hoLy'_succ : ∀ u : Fin d, oL y' u.succ.succ = oL y u := by
    intro u
    have h1 : ¬ y0.SameCycle p0 u.succ.succ := fun h => ext0_not_sameCycle_zero (ext0 y) u.succ h.symm
    have h2 : ¬ y0.SameCycle p1 u.succ.succ := fun h =>
      ext0_not_sameCycle_zero y u ((ext0_sameCycle_succ (ext0 y) 0 u.succ).mp h).symm
    rw [oL_mul_swap_other y0 h1 h2, ext0_oL_succ, ext0_oL_succ]
  -- fullCycleType z'
  set z1 := swap b' p0 * z0 * swap b' p0
  have hz1_b' : z1 b' = b' := by simp [z1, z0, p0, b', ext0_zero]
  have hz1_p1 : z1 p1 = p1 := by
    simp only [z1, z0, Perm.mul_apply, swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
    have hz0p1 : ext0 (ext0 z) p1 = p1 := by simp only [p1, ext0_succ, ext0_zero]
    rw [hz0p1, swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
  have hnz1 : ¬ z1.SameCycle b' p1 := by
    intro hsc
    have := orbSet_eq_singleton hz1_b'
    have hmem : p1 ∈ orbSet z1 b' := mem_orbSet.mpr hsc
    rw [this, Finset.mem_singleton] at hmem
    exact hb'1 hmem.symm
  have hoz1_b' : oL z1 b' = 1 := (oL_eq_one_iff z1 b').mpr hz1_b'
  have hoz1_p1 : oL z1 p1 = 1 := (oL_eq_one_iff z1 p1).mpr hz1_p1
  have hfz1 : fullCycleType z1 = fullCycleType z + {1} + {1} := by
    have hinv : swap b' p0 = (swap b' p0)⁻¹ := by simp
    rw [show z1 = swap b' p0 * z0 * (swap b' p0)⁻¹ by rw [← hinv], fullCycleType_conj,
      ext0_fullCycleType, ext0_fullCycleType]
  have hfz' : fullCycleType z' = 2 ::ₘ fullCycleType z := by
    have h := fullCycleType_mul_swap z1 hnz1
    rw [hoz1_b', hoz1_p1, hfz1] at h
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at h
    have h1 : fullCycleType z' + ({1} + {1}) = (2 ::ₘ fullCycleType z) + ({1} + {1}) := by
      rw [h]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hz'p0 : z' p0 = a' := by
    simp only [z', z0, p0, p1, a', b', Perm.mul_apply,
      swap_apply_of_ne_of_ne hb'0.symm hp01, swap_apply_right, ext0_succ, hzb, swap_apply_of_ne_of_ne ha'b' ha'0]
  have hz'a' : z' a' = p0 := by
    simp only [z', z0, p0, p1, a', b', Perm.mul_apply,
      swap_apply_of_ne_of_ne ha'b' ha'1, swap_apply_of_ne_of_ne ha'b' ha'0,
      ext0_succ, hza, swap_apply_left]
  have hoLz'0 : oL z' p0 = 2 := oL_eq_two_of_involution (by rw [hz'p0]; exact ha'0) (by rw [hz'p0, hz'a'])
  have hoLz'_succ : ∀ u : Fin d, u ≠ a → u ≠ b → oL z' u.succ.succ = oL z u := by
    intro u hua hub
    have hu'b : u.succ.succ ≠ b' := fun h => hub (Fin.succ_injective _ (Fin.succ_injective _ h))
    have hu'1 : u.succ.succ ≠ p1 := fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
    have h1 : ¬ z1.SameCycle b' u.succ.succ := by
      intro hsc; have hmem : u.succ.succ ∈ orbSet z1 b' := mem_orbSet.mpr hsc
      rw [orbSet_eq_singleton hz1_b', Finset.mem_singleton] at hmem; exact hu'b hmem
    have h2 : ¬ z1.SameCycle p1 u.succ.succ := by
      intro hsc; have hmem : u.succ.succ ∈ orbSet z1 p1 := mem_orbSet.mpr hsc
      rw [orbSet_eq_singleton hz1_p1, Finset.mem_singleton] at hmem; exact hu'1 hmem
    rw [oL_mul_swap_other z1 h1 h2]
    have hu'0 : u.succ.succ ≠ p0 := Fin.succ_ne_zero _
    have hfix : swap b' p0 u.succ.succ = u.succ.succ := swap_apply_of_ne_of_ne hu'b hu'0
    have hinv : swap b' p0 = (swap b' p0)⁻¹ := by simp
    have hcard : (orbSet z1 u.succ.succ).card = (orbSet z0 u.succ.succ).card := by
      refine Finset.card_bij (fun w _ => swap b' p0 w) ?_ (fun _ _ _ _ h => (swap b' p0).injective h) ?_
      · intro w hw
        rcases mem_orbSet.mp hw with ⟨k, hk⟩
        rw [mem_orbSet]; refine ⟨k, ?_⟩
        rw [show z1 = swap b' p0 * z0 * (swap b' p0)⁻¹ by rw [← hinv], conj_zpow,
          Perm.mul_apply, Perm.mul_apply, ← hinv, hfix] at hk
        have := congrArg (swap b' p0) hk
        simpa using this
      · intro w hw
        rcases mem_orbSet.mp hw with ⟨k, hk⟩
        refine ⟨swap b' p0 w, mem_orbSet.mpr ⟨k, ?_⟩, by simp⟩
        rw [show z1 = swap b' p0 * z0 * (swap b' p0)⁻¹ by rw [← hinv], conj_zpow,
          Perm.mul_apply, Perm.mul_apply, ← hinv, hfix, hk]
    change (orbSet z1 u.succ.succ).card = oL z u
    rw [hcard, show (orbSet z0 u.succ.succ).card = oL z0 u.succ.succ from rfl,
      ext0_oL_succ, ext0_oL_succ]
  -- fullCycleType x' via x1 = swap a' p1 * x0 and x' = swap b' p0 * x1
  set x1 := swap a' p1 * x0
  have hnx0 : ¬ x0.SameCycle a' p1 := fun h =>
    ext0_not_sameCycle_zero x a ((ext0_sameCycle_succ (ext0 x) a.succ 0).mp h)
  have hox0_a : oL x0 a' = oL x a := by rw [ext0_oL_succ, ext0_oL_succ]
  have hox0_b : oL x0 b' = oL x b := by rw [ext0_oL_succ, ext0_oL_succ]
  have hox0_p1 : oL x0 p1 = 1 := by rw [ext0_oL_succ, ext0_oL_zero]
  have hfx1 : fullCycleType x1 + {oL x a} = fullCycleType x + {oL x a + 1} + {1} := by
    have h := fullCycleType_swap_mul x0 hnx0
    rw [hox0_a, hox0_p1, ext0_fullCycleType, ext0_fullCycleType] at h
    have hpair : ({oL x a, 1} : Multiset ℕ) = {oL x a} + {1} := rfl
    rw [hpair] at h
    have h1 : (fullCycleType x1 + {oL x a}) + {1} = (fullCycleType x + {oL x a + 1} + {1}) + {1} := by
      rw [add_assoc, h]; abel
    exact add_right_cancel h1
  have hx1_p0 : x1 p0 = p0 := by
    simp only [x1, x0, Perm.mul_apply]
    have hx0p0 : ext0 (ext0 x) p0 = p0 := ext0_zero _
    rw [hx0p0, swap_apply_of_ne_of_ne ha'0.symm hp01]
  have hnx1 : ¬ x1.SameCycle b' p0 := by
    intro hsc; have hmem : b' ∈ orbSet x1 p0 := mem_orbSet.mpr hsc.symm
    rw [orbSet_eq_singleton hx1_p0, Finset.mem_singleton] at hmem; exact hb'0 hmem
  have hox1_p0 : oL x1 p0 = 1 := (oL_eq_one_iff x1 p0).mpr hx1_p0
  have hx'_eq : x' = swap b' p0 * x1 := mul_assoc _ _ _
  have hfx'_step := fullCycleType_swap_mul x1 hnx1
  rw [← hx'_eq, hox1_p0] at hfx'_step
  refine ⟨hxyz', htr', hfy', hfz', hoLy'0, hoLz'0, hoLy'_succ, hoLz'_succ, ?_, ?_⟩
  · intro hsc
    have hsc0 : x0.SameCycle a' b' :=
      (ext0_sameCycle_succ (ext0 x) a.succ b.succ).mpr ((ext0_sameCycle_succ x a b).mpr hsc)
    have hsc1 : x1.SameCycle a' b' := (sameCycle_swap_mul x0 hnx0 b').mpr (Or.inl hsc0)
    have hox1_b : oL x1 b' = oL x a + 1 := by
      rw [← oL_of_sameCycle hsc1, oL_swap_mul_left x0 hnx0, hox0_a, hox0_p1]
    rw [hox1_b] at hfx'_step
    have hpair : ({oL x a + 1, 1} : Multiset ℕ) = {oL x a + 1} + {1} := rfl
    rw [hpair] at hfx'_step
    have h1 : (fullCycleType x' + {oL x a}) + ({oL x a + 1} + {1}) =
        (fullCycleType x + {oL x a + 2}) + ({oL x a + 1} + {1}) := by
      calc (fullCycleType x' + {oL x a}) + ({oL x a + 1} + {1})
          = (fullCycleType x' + ({oL x a + 1} + {1})) + {oL x a} := by abel
        _ = (fullCycleType x1 + {oL x a}) + {oL x a + 1 + 1} := by rw [hfx'_step]; abel
        _ = (fullCycleType x + {oL x a + 2}) + ({oL x a + 1} + {1}) := by
            rw [hfx1, show oL x a + 1 + 1 = oL x a + 2 by omega]; abel
    exact add_right_cancel h1
  · intro hnsc
    have hna : ¬ x0.SameCycle a' b' := fun h =>
      hnsc ((ext0_sameCycle_succ x a b).mp ((ext0_sameCycle_succ (ext0 x) a.succ b.succ).mp h))
    have hnp1 : ¬ x0.SameCycle p1 b' := fun h =>
      ext0_not_sameCycle_zero x b ((ext0_sameCycle_succ (ext0 x) 0 b.succ).mp h).symm
    have hox1_b : oL x1 b' = oL x b := by rw [oL_swap_mul_other x0 hna hnp1, hox0_b]
    rw [hox1_b] at hfx'_step
    have hpair1 : ({oL x b, 1} : Multiset ℕ) = {oL x b} + {1} := rfl
    have hpair2 : ({oL x a, oL x b} : Multiset ℕ) = {oL x a} + {oL x b} := rfl
    have hpair3 : ({oL x a + 1, oL x b + 1} : Multiset ℕ) = {oL x a + 1} + {oL x b + 1} := rfl
    rw [hpair1] at hfx'_step; rw [hpair2, hpair3]
    have h1 : (fullCycleType x' + ({oL x a} + {oL x b})) + {1} =
        (fullCycleType x + ({oL x a + 1} + {oL x b + 1})) + {1} := by
      calc (fullCycleType x' + ({oL x a} + {oL x b})) + {1}
          = (fullCycleType x' + ({oL x b} + {1})) + {oL x a} := by abel
        _ = (fullCycleType x1 + {oL x a}) + {oL x b + 1} := by rw [hfx'_step]; abel
        _ = (fullCycleType x + ({oL x a + 1} + {oL x b + 1})) + {1} := by rw [hfx1]; abel
    exact add_right_cancel h1

/-- Applying `subdiv_z2_add_y2` to a single-cycle `HasR1 d d b (2 ::ₘ cr)` creates a `(2, 2)` edge
    and adds `2` to `b` and `c`. -/
private lemma hasR1Edge_subdiv_z2_create22 {d : ℕ} {b cr : Multiset ℕ}
    (hr : HasR1 d d b (2 ::ₘ cr)) :
    HasR1Edge (d + 2) (d + 2) (2 ::ₘ b) (2 ::ₘ 2 ::ₘ cr) 2 2 := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  have hfx_sing : fullCycleType x = {d} := by simpa using hfx
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self 2 cr) with ⟨a, ha⟩
  set b0 := z a
  have hab : a ≠ b0 := by
    intro heq
    have := (oL_eq_one_iff z a).mpr heq.symm; omega
  have hzb : z b0 = a := by
    have hsub : ({a, b0} : Finset (Fin d)) ⊆ orbSet z a := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv
      · rw [hv]; exact self_mem_orbSet z a
      · rw [hv]; exact mem_orbSet.mpr ⟨1, by simp [b0]⟩
    have heq : ({a, b0} : Finset (Fin d)) = orbSet z a :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; exact le_of_eq ha)
    have hzb_mem : z b0 ∈ ({a, b0} : Finset (Fin d)) := by
      rw [heq]; exact mem_orbSet.mpr ⟨2, by simp [b0, pow_two]⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzb_mem
    rcases hzb_mem with h | h
    · exact h
    · exact absurd (z.injective h) hab.symm
  rcases subdiv_z2_add_y2 hxyz htr hab rfl hzb with
    ⟨hxyz', htr', hfy', hfz', hoLy0, hoLz0, _, _, hfx_same, _⟩
  have hsc_x : x.SameCycle a b0 := by
    have hoLa : oL x a = d := oL_eq_of_fullCycleType_singleton hfx_sing a
    have huniv : orbSet x a = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hoLa)
    exact mem_orbSet.mp (huniv ▸ Finset.mem_univ b0)
  have hfx_s := hfx_same hsc_x
  rw [oL_eq_of_fullCycleType_singleton hfx_sing a, hfx_sing] at hfx_s
  have hfx' : fullCycleType (swap b0.succ.succ 0 * swap a.succ.succ (0 : Fin (d + 1)).succ * ext0 (ext0 x)) =
      (d + 2) ::ₘ Multiset.replicate (d + 2 - (d + 2)) 1 := by
    have h1 : fullCycleType (swap b0.succ.succ 0 * swap a.succ.succ (0 : Fin (d + 1)).succ * ext0 (ext0 x)) + {d} =
        ({d + 2} : Multiset ℕ) + {d} := by rw [hfx_s, add_comm]
    have h2 := add_right_cancel h1
    simpa using h2
  exact ⟨_, _, _, 0, hxyz', htr', hfx', by rw [hfy', hfy], by rw [hfz', hfz], hoLy0, hoLz0⟩

/-- Applying `subdiv_z2_add_y2` to `HasR1Edge d d (w ::ₘ br) (v ::ₘ 2 ::ₘ cr) w v`
    preserves the marked edge `(w, v)` and adds `2` to both `b` and `c`. -/
private lemma hasR1Edge_subdiv_z2_preserve {d w v : ℕ} {br cr : Multiset ℕ}
    (hr : HasR1Edge d d (w ::ₘ br) (v ::ₘ 2 ::ₘ cr) w v) :
    HasR1Edge (d + 2) (d + 2) (w ::ₘ 2 ::ₘ br) (v ::ₘ 2 ::ₘ 2 ::ₘ cr) w v := by
  rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have hfx_sing : fullCycleType x = {d} := by simpa using hfx
  rcases exists_other_elem_of_fullCycleType z u (by rw [hzu, hfz]) with ⟨a, hnz_u, ha⟩
  set b0 := z a
  have hab : a ≠ b0 := fun heq => by have := (oL_eq_one_iff z a).mpr heq.symm; omega
  have hzb : z b0 = a := by
    have hsub : ({a, b0} : Finset (Fin d)) ⊆ orbSet z a := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with hq | hq
      · rw [hq]; exact self_mem_orbSet z a
      · rw [hq]; exact mem_orbSet.mpr ⟨1, by simp [b0]⟩
    have heq : ({a, b0} : Finset (Fin d)) = orbSet z a :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; exact le_of_eq ha)
    have hzb_mem : z b0 ∈ ({a, b0} : Finset (Fin d)) := by
      rw [heq]; exact mem_orbSet.mpr ⟨2, by simp [b0, pow_two]⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzb_mem
    rcases hzb_mem with h | h
    · exact h
    · exact absurd (z.injective h) hab.symm
  have hua : u ≠ a := fun h => hnz_u (h ▸ SameCycle.refl z u)
  have hub : u ≠ b0 := fun h => hnz_u (h ▸ ⟨1, by simpa using hzb⟩)
  rcases subdiv_z2_add_y2 hxyz htr hab rfl hzb with
    ⟨hxyz', htr', hfy', hfz', _, _, hoLy_s, hoLz_s, hfx_same, _⟩
  have hsc_x : x.SameCycle a b0 := by
    have hoLa : oL x a = d := oL_eq_of_fullCycleType_singleton hfx_sing a
    have huniv : orbSet x a = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hoLa)
    exact mem_orbSet.mp (huniv ▸ Finset.mem_univ b0)
  have hfx_s := hfx_same hsc_x
  rw [oL_eq_of_fullCycleType_singleton hfx_sing a, hfx_sing] at hfx_s
  have hfx' : fullCycleType (swap b0.succ.succ 0 * swap a.succ.succ (0 : Fin (d + 1)).succ * ext0 (ext0 x)) =
      (d + 2) ::ₘ Multiset.replicate (d + 2 - (d + 2)) 1 := by
    have h1 : fullCycleType (swap b0.succ.succ 0 * swap a.succ.succ (0 : Fin (d + 1)).succ * ext0 (ext0 x)) + {d} =
        ({d + 2} : Multiset ℕ) + {d} := by rw [hfx_s, add_comm]
    simpa using add_right_cancel h1
  refine ⟨_, _, _, u.succ.succ, hxyz', htr', hfx', ?_, ?_, (hoLy_s u).trans hyu, (hoLz_s u hua hub).trans hzu⟩
  · rw [hfy', hfy, Multiset.cons_swap]
  · rw [hfz', hfz, Multiset.cons_swap]

/-- Generalized genus-raising handle lift: works for any `1 ≤ f ≤ d` and arbitrary `b_rem, c_rem`
    (possibly empty), returning a marked edge `(w + 2, v + 2)` at dart `0`. -/
private lemma hasR1_lift_handle_2_gen {d f w v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d)
    (hr : HasR1 d f (w ::ₘ b_rem) (v ::ₘ c_rem)) :
    HasR1Edge (d + 2) (f + 2) ((w + 2) ::ₘ b_rem) ((v + 2) ::ₘ c_rem) (w + 2) (v + 2) := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self w b_rem) with ⟨u₁, hu₁⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v c_rem) with ⟨u₂, hu₂⟩
  rcases exists_face_dart_y_gen hxyz htr hf1 hfx hg u₁ with ⟨e₁, he₁_y, he₁_x⟩
  rcases exists_face_dart_z_gen hxyz htr hf1 hfx hg u₂ with ⟨e₂, he₂_z, he₂_x⟩
  have hoe₁_y : oL y e₁ = w := (oL_of_sameCycle he₁_y).symm.trans hu₁
  have hoe₂_z : oL z e₂ = v := (oL_of_sameCycle he₂_z).symm.trans hu₂
  have hoe₁_x : oL x (y e₁) = f := (oL_of_sameCycle he₁_x).symm.trans hg
  rcases lift_opW hxyz htr e₁ with
    ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hoLy₁_0, hoLz₁_0, _, _, _, hoLz₁_succ⟩
  set t₁ := swap e₁.succ (0 : Fin (d + 1))
  set ty₁ := swap (y e₁).succ (0 : Fin (d + 1))
  set x₁ := ext0 x * ty₁
  set y₁ := ext0 y * t₁
  set z₁ := ext0 z
  have hfx₁_eq : fullCycleType x₁ = (f + 1) ::ₘ Multiset.replicate (d - f) 1 := by
    rw [hoe₁_x, hfx] at hfx₁
    exact add_right_cancel (by rw [hfx₁]; simp only [← Multiset.singleton_add]; abel)
  have hfy₁_eq : fullCycleType y₁ = (w + 1) ::ₘ b_rem := by
    rw [hoe₁_y, hfy] at hfy₁
    exact add_right_cancel (by rw [hfy₁]; simp only [← Multiset.singleton_add]; abel)
  have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ v ::ₘ c_rem := by rw [hfz₁, hfz, multiset_add_singleton]
  have hnx₁ : ¬ (ext0 x).SameCycle (y e₁).succ 0 := ext0_not_sameCycle_zero x (y e₁)
  have hoLx₁_ye₂ : oL x₁ (y₁ e₂.succ) = f + 1 := by
    have hleft : oL x₁ (y e₁).succ = f + 1 := by
      rw [oL_mul_swap_left (ext0 x) hnx₁, ext0_oL_succ, ext0_oL_zero, hoe₁_x]
    by_cases heq : e₂ = e₁
    · subst heq
      have hy1_val : y₁ e₂.succ = 0 := by
        show ext0 y (swap e₂.succ 0 e₂.succ) = 0; rw [swap_apply_left, ext0_zero]
      rw [hy1_val]
      have hsc0 : x₁.SameCycle (y e₂).succ 0 :=
        (sameCycle_mul_swap (ext0 x) hnx₁ 0).mpr (Or.inr (SameCycle.refl _ 0))
      rw [← oL_of_sameCycle hsc0, hleft]
    · have hne : e₂.succ ≠ e₁.succ := fun h => heq (Fin.succ_injective _ h)
      have hy1_val : y₁ e₂.succ = (y e₂).succ := by
        show ext0 y (swap e₁.succ 0 e₂.succ) = (y e₂).succ
        rw [swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero e₂), ext0_succ]
      rw [hy1_val]
      have hsc_e : (ext0 x).SameCycle (y e₁).succ (y e₂).succ :=
        (ext0_sameCycle_succ x (y e₁) (y e₂)).mpr (he₁_x.symm.trans he₂_x)
      have hsc1 : x₁.SameCycle (y e₁).succ (y e₂).succ :=
        (sameCycle_mul_swap (ext0 x) hnx₁ (y e₂).succ).mpr (Or.inl hsc_e)
      rw [← oL_of_sameCycle hsc1, hleft]
  have hoLz₁_e₂ : oL z₁ e₂.succ = v := (hoLz₁_succ e₂).1.trans hoe₂_z
  rcases lift_opB hxyz₁ htr₁ e₂.succ with
    ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hoLy₂_0, hoLz₂_0, hz₂_sc0, hz₂_other, _, hy₂_succ⟩
  set t₂ := swap e₂.succ.succ (0 : Fin (d + 2))
  set ty₂ := swap (y₁ e₂.succ).succ (0 : Fin (d + 2))
  set x₂ := ext0 x₁ * ty₂
  set y₂ := ext0 y₁
  set z₂ := t₂ * ext0 z₁
  have hfx₂_eq : fullCycleType x₂ = (f + 2) ::ₘ Multiset.replicate (d + 2 - (f + 2)) 1 := by
    rw [hoLx₁_ye₂, hfx₁_eq] at hfx₂
    have hsub : d + 2 - (f + 2) = d - f := by omega
    rw [hsub]
    exact add_right_cancel (by rw [hfx₂]; simp only [← Multiset.singleton_add]; abel)
  have hfy₂_eq : fullCycleType y₂ = 1 ::ₘ (w + 1) ::ₘ b_rem := by rw [hfy₂, hfy₁_eq, multiset_add_singleton]
  have hfz₂_eq : fullCycleType z₂ = 1 ::ₘ (v + 1) ::ₘ c_rem := by
    rw [hoLz₁_e₂, hfz₁_eq] at hfz₂
    exact add_right_cancel (by rw [hfz₂]; simp only [← Multiset.singleton_add]; abel)
  set p₁ : Fin (d + 2) := (0 : Fin (d + 1)).succ
  set p₂ : Fin (d + 2) := 0
  have hny₂ : ¬ y₂.SameCycle p₁ p₂ := ext0_not_sameCycle_zero y₁ 0
  have hnz₁ : ¬ z₁.SameCycle e₂.succ 0 := ext0_not_sameCycle_zero z e₂
  have hz₂_p₁ := hz₂_other (0 : Fin (d + 1)) hnz₁
  have hnz₂ : ¬ z₂.SameCycle p₁ p₂ := fun hsc => hz₂_p₁.2 (hz₂_sc0.trans hsc.symm)
  have hoLy₂_p₁ : oL y₂ p₁ = w + 1 := by rw [(hy₂_succ 0).1, hoLy₁_0, hoe₁_y]
  have hoLz₂_p₁ : oL z₂ p₁ = 1 := by rw [hz₂_p₁.1, hoLz₁_0]
  have hoLz₂_p₂ : oL z₂ p₂ = v + 1 := by rw [hoLz₂_0, hoLz₁_e₂]
  rcases raise_genus_merge_yz hxyz₂ htr₂ hny₂ hnz₂ with ⟨hxyz₃, htr₃, hfy₃, hfz₃⟩
  have hfy₃_eq : fullCycleType (y₂ * swap p₁ p₂) = (w + 2) ::ₘ b_rem := by
    rw [hoLy₂_p₁, hoLy₂_0, hfy₂_eq] at hfy₃
    have hpair : ({w + 1, 1} : Multiset ℕ) = {w + 1} + {1} := rfl
    rw [hpair] at hfy₃
    exact add_right_cancel (by rw [hfy₃]; simp only [← Multiset.singleton_add]; abel)
  have hfz₃_eq : fullCycleType (swap p₁ p₂ * z₂) = (v + 2) ::ₘ c_rem := by
    rw [hoLz₂_p₁, hoLz₂_p₂, hfz₂_eq] at hfz₃
    have hpair : ({1, v + 1} : Multiset ℕ) = {1} + {v + 1} := rfl
    rw [hpair] at hfz₃
    exact add_right_cancel (by rw [hfz₃, show 1 + (v + 1) = v + 2 by omega]; simp only [← Multiset.singleton_add]; abel)
  have hoLy₃_p₂ : oL (y₂ * swap p₁ p₂) p₂ = w + 2 := by
    have hsc := (sameCycle_mul_swap y₂ hny₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left y₂ hny₂, hoLy₂_p₁, hoLy₂_0]
  have hoLz₃_p₂ : oL (swap p₁ p₂ * z₂) p₂ = v + 2 := by
    have hsc := (sameCycle_swap_mul z₂ hnz₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left z₂ hnz₂, hoLz₂_p₁, hoLz₂_p₂]; omega
  exact ⟨x₂, y₂ * swap p₁ p₂, swap p₁ p₂ * z₂, p₂, hxyz₃, htr₃, hfx₂_eq, hfy₃_eq, hfz₃_eq,
    hoLy₃_p₂, hoLz₃_p₂⟩

/-- Iterate `lift_opA` `t` times on a marked edge `(w, v)` of `HasR1Edge` (preserving `f`, adding `t`
    to `d`, `w`, `v`). -/
private lemma hasR1Edge_lift_opA_iter (t : ℕ) :
    ∀ {d f w v : ℕ} {br cr : Multiset ℕ}, f ≤ d →
    HasR1Edge d f (w ::ₘ br) (v ::ₘ cr) w v →
    HasR1Edge (d + t) f ((w + t) ::ₘ br) ((v + t) ::ₘ cr) (w + t) (v + t) := by
  induction t with
  | zero => intro d f w v br cr _ hr; simpa using hr
  | succ t ih =>
    intro d f w v br cr hfd hr
    rcases ih hfd hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
    rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_same, _, hz_same⟩
    have hfx_eq : fullCycleType (swap u.succ 0 * ext0 x * swap u.succ 0) =
        f ::ₘ Multiset.replicate (d + t + 1 - f) 1 := by
      rw [hfx', hfx, Multiset.cons_add]
      have hrep : Multiset.replicate (d + t - f) 1 + {1} = Multiset.replicate (d + t + 1 - f) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [hrep]
    have hfy_eq : fullCycleType (swap u.succ 0 * ext0 y) = (w + t + 1) ::ₘ br := by
      rw [hyu, hfy] at hfy'
      exact add_right_cancel (by rw [hfy']; simp only [← Multiset.singleton_add]; abel)
    have hfz_eq : fullCycleType (ext0 z * swap u.succ 0) = (v + t + 1) ::ₘ cr := by
      rw [hzu, hfz] at hfz'
      exact add_right_cancel (by rw [hfz']; simp only [← Multiset.singleton_add]; abel)
    exact hasR1Edge_cast (by omega) rfl ⟨_, _, _, u.succ, hxyz', htr', hfx_eq, hfy_eq, hfz_eq,
      by rw [(hy_same u (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_same u (SameCycle.refl _ _)).1, hzu]; omega⟩

/-- Lift a disjoint cycle pair `(w', v')` by a handle lift (`+2` to `d, f, w', v'`) followed by `t`
    applications of `lift_opA` (`+t` to `d, w', v'`), while preserving a marked edge `(w, v)`. -/
private lemma hasR1Edge_lift_handle_2_opA_preserve (t : ℕ) {d f w v w' v' : ℕ}
    {br cr : Multiset ℕ} (hf1 : 1 ≤ f) (hfd : f ≤ d)
    (hr : HasR1Edge d f (w ::ₘ w' ::ₘ br) (v ::ₘ v' ::ₘ cr) w v) :
    HasR1Edge (d + 2 + t) (f + 2) (w ::ₘ (w' + 2 + t) ::ₘ br) (v ::ₘ (v' + 2 + t) ::ₘ cr) w v := by
  have hstep0 : ∃ (x y z : Perm (Fin (d + 2))) (u e : Fin (d + 2)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = (f + 2) ::ₘ Multiset.replicate (d + 2 - (f + 2)) 1 ∧
      fullCycleType y = w ::ₘ (w' + 2) ::ₘ br ∧
      fullCycleType z = v ::ₘ (v' + 2) ::ₘ cr ∧
      oL y u = w ∧ oL z u = v ∧ oL y e = w' + 2 ∧ oL z e = v' + 2 ∧
      ¬ y.SameCycle e u ∧ ¬ z.SameCycle e u := by
    rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
    rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
    rcases exists_other_elem_of_fullCycleType y u (by rw [hyu, hfy]) with ⟨u₁, hny_u, hu₁⟩
    rcases exists_other_elem_of_fullCycleType z u (by rw [hzu, hfz]) with ⟨u₂, hnz_u, hu₂⟩
    rcases exists_face_dart_y_gen hxyz htr hf1 hfx hg u₁ with ⟨e₁, he₁_y, he₁_x⟩
    rcases exists_face_dart_z_gen hxyz htr hf1 hfx hg u₂ with ⟨e₂, he₂_z, he₂_x⟩
    have hoe₁_y : oL y e₁ = w' := (oL_of_sameCycle he₁_y).symm.trans hu₁
    have hoe₂_z : oL z e₂ = v' := (oL_of_sameCycle he₂_z).symm.trans hu₂
    have hoe₁_x : oL x (y e₁) = f := (oL_of_sameCycle he₁_x).symm.trans hg
    have hny_e1u : ¬ y.SameCycle e₁ u := fun h => hny_u (he₁_y.trans h).symm
    have hnz_e2u : ¬ z.SameCycle e₂ u := fun h => hnz_u (he₂_z.trans h).symm
    rcases lift_opW hxyz htr e₁ with
      ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hoLy₁_0, hoLz₁_0, hy1_sc0, hy1_other, _, hoLz₁_succ⟩
    set x₁ := ext0 x * swap (y e₁).succ (0 : Fin (d + 1))
    set y₁ := ext0 y * swap e₁.succ (0 : Fin (d + 1))
    set z₁ := ext0 z
    have hfx₁_eq : fullCycleType x₁ = (f + 1) ::ₘ Multiset.replicate (d - f) 1 := by
      rw [hoe₁_x, hfx] at hfx₁
      exact add_right_cancel (by rw [hfx₁]; simp only [← Multiset.singleton_add]; abel)
    have hfy₁_eq : fullCycleType y₁ = w ::ₘ (w' + 1) ::ₘ br := by
      rw [hoe₁_y, hfy] at hfy₁
      exact add_right_cancel (by rw [hfy₁]; simp only [← Multiset.singleton_add]; abel)
    have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ v ::ₘ v' ::ₘ cr := by rw [hfz₁, hfz, multiset_add_singleton]
    have hnx₁ : ¬ (ext0 x).SameCycle (y e₁).succ 0 := ext0_not_sameCycle_zero x (y e₁)
    have hoLx₁_ye₂ : oL x₁ (y₁ e₂.succ) = f + 1 := by
      have hleft : oL x₁ (y e₁).succ = f + 1 := by
        rw [oL_mul_swap_left (ext0 x) hnx₁, ext0_oL_succ, ext0_oL_zero, hoe₁_x]
      by_cases heq : e₂ = e₁
      · subst heq
        have hy1_val : y₁ e₂.succ = 0 := by
          show ext0 y (swap e₂.succ 0 e₂.succ) = 0; rw [swap_apply_left, ext0_zero]
        rw [hy1_val]
        have hsc0 : x₁.SameCycle (y e₂).succ 0 :=
          (sameCycle_mul_swap (ext0 x) hnx₁ 0).mpr (Or.inr (SameCycle.refl _ 0))
        rw [← oL_of_sameCycle hsc0, hleft]
      · have hne : e₂.succ ≠ e₁.succ := fun h => heq (Fin.succ_injective _ h)
        have hy1_val : y₁ e₂.succ = (y e₂).succ := by
          show ext0 y (swap e₁.succ 0 e₂.succ) = (y e₂).succ
          rw [swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero e₂), ext0_succ]
        rw [hy1_val]
        have hsc_e : (ext0 x).SameCycle (y e₁).succ (y e₂).succ :=
          (ext0_sameCycle_succ x (y e₁) (y e₂)).mpr (he₁_x.symm.trans he₂_x)
        have hsc1 : x₁.SameCycle (y e₁).succ (y e₂).succ :=
          (sameCycle_mul_swap (ext0 x) hnx₁ (y e₂).succ).mpr (Or.inl hsc_e)
        rw [← oL_of_sameCycle hsc1, hleft]
    have hoLz₁_e₂ : oL z₁ e₂.succ = v' := (hoLz₁_succ e₂).1.trans hoe₂_z
    rcases lift_opB hxyz₁ htr₁ e₂.succ with
      ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hoLy₂_0, hoLz₂_0, hz₂_sc0, hz₂_other, _, hy₂_succ⟩
    set x₂ := ext0 x₁ * swap (y₁ e₂.succ).succ (0 : Fin (d + 2))
    set y₂ := ext0 y₁
    set z₂ := swap e₂.succ.succ (0 : Fin (d + 2)) * ext0 z₁
    have hfx₂_eq : fullCycleType x₂ = (f + 2) ::ₘ Multiset.replicate (d + 2 - (f + 2)) 1 := by
      rw [hoLx₁_ye₂, hfx₁_eq] at hfx₂
      rw [show d + 2 - (f + 2) = d - f by omega]
      exact add_right_cancel (by rw [hfx₂]; simp only [← Multiset.singleton_add]; abel)
    have hfy₂_eq : fullCycleType y₂ = 1 ::ₘ w ::ₘ (w' + 1) ::ₘ br := by
      rw [hfy₂, hfy₁_eq, multiset_add_singleton]
    have hfz₂_eq : fullCycleType z₂ = 1 ::ₘ v ::ₘ (v' + 1) ::ₘ cr := by
      rw [hoLz₁_e₂, hfz₁_eq] at hfz₂
      exact add_right_cancel (by rw [hfz₂]; simp only [← Multiset.singleton_add]; abel)
    set p₁ : Fin (d + 2) := (0 : Fin (d + 1)).succ
    set p₂ : Fin (d + 2) := 0
    have hny₂ : ¬ y₂.SameCycle p₁ p₂ := ext0_not_sameCycle_zero y₁ 0
    have hnz₁ : ¬ z₁.SameCycle e₂.succ 0 := ext0_not_sameCycle_zero z e₂
    have hz₂_p₁ := hz₂_other (0 : Fin (d + 1)) hnz₁
    have hnz₂ : ¬ z₂.SameCycle p₁ p₂ := fun hsc => hz₂_p₁.2 (hz₂_sc0.trans hsc.symm)
    have hoLy₂_p₁ : oL y₂ p₁ = w' + 1 := by rw [(hy₂_succ 0).1, hoLy₁_0, hoe₁_y]
    have hoLz₂_p₁ : oL z₂ p₁ = 1 := by rw [hz₂_p₁.1, hoLz₁_0]
    have hoLz₂_p₂ : oL z₂ p₂ = v' + 1 := by rw [hoLz₂_0, hoLz₁_e₂]
    rcases raise_genus_merge_yz hxyz₂ htr₂ hny₂ hnz₂ with ⟨hxyz₃, htr₃, hfy₃, hfz₃⟩
    have hfy₃_eq : fullCycleType (y₂ * swap p₁ p₂) = w ::ₘ (w' + 2) ::ₘ br := by
      rw [hoLy₂_p₁, hoLy₂_0, hfy₂_eq] at hfy₃
      have hpair : ({w' + 1, 1} : Multiset ℕ) = {w' + 1} + {1} := rfl
      rw [hpair] at hfy₃
      exact add_right_cancel (by rw [hfy₃]; simp only [← Multiset.singleton_add]; abel)
    have hfz₃_eq : fullCycleType (swap p₁ p₂ * z₂) = v ::ₘ (v' + 2) ::ₘ cr := by
      rw [hoLz₂_p₁, hoLz₂_p₂, hfz₂_eq] at hfz₃
      have hpair : ({1, v' + 1} : Multiset ℕ) = {1} + {v' + 1} := rfl
      rw [hpair] at hfz₃
      exact add_right_cancel (by rw [hfz₃, show 1 + (v' + 1) = v' + 2 by omega]; simp only [← Multiset.singleton_add]; abel)
    have hny₂_p1u : ¬ y₂.SameCycle p₁ u.succ.succ := by
      intro hsc
      have h1 : y₁.SameCycle 0 u.succ := ((hy₂_succ 0).2 u.succ).mp hsc
      exact (hy1_other u hny_e1u).2 (hy1_sc0.trans h1)
    have hny₂_p2u : ¬ y₂.SameCycle p₂ u.succ.succ := fun h => ext0_not_sameCycle_zero y₁ u.succ h.symm
    have hnz1_e2u : ¬ z₁.SameCycle e₂.succ u.succ := fun h => hnz_e2u ((hoLz₁_succ e₂).2 u |>.mp h)
    have hnz₂_u := hz₂_other u.succ hnz1_e2u
    have hnz₂_p1u : ¬ z₂.SameCycle p₁ u.succ.succ := by
      intro hsc
      have h1 := (sameCycle_swap_zero_mul_iff z₁ e₂.succ 0 u.succ).mp hsc
      exact ext0_not_sameCycle_zero z u h1.symm
    have hnz₂_p2u : ¬ z₂.SameCycle p₂ u.succ.succ := fun h => hnz₂_u.2 (hz₂_sc0.trans h)
    have hoLy₃_u : oL (y₂ * swap p₁ p₂) u.succ.succ = w := by
      rw [oL_mul_swap_other y₂ hny₂_p1u hny₂_p2u, (hy₂_succ u.succ).1, (hy1_other u hny_e1u).1, hyu]
    have hoLz₃_u : oL (swap p₁ p₂ * z₂) u.succ.succ = v := by
      rw [oL_swap_mul_other z₂ hnz₂_p1u hnz₂_p2u, hnz₂_u.1, (hoLz₁_succ u).1, hzu]
    have hoLy₃_p2 : oL (y₂ * swap p₁ p₂) p₂ = w' + 2 := by
      have hsc := (sameCycle_mul_swap y₂ hny₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
      rw [← oL_of_sameCycle hsc, oL_mul_swap_left y₂ hny₂, hoLy₂_p₁, hoLy₂_0]
    have hoLz₃_p2 : oL (swap p₁ p₂ * z₂) p₂ = v' + 2 := by
      have hsc := (sameCycle_swap_mul z₂ hnz₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
      rw [← oL_of_sameCycle hsc, oL_swap_mul_left z₂ hnz₂, hoLz₂_p₁, hoLz₂_p₂]; omega
    have hny₃_p2u : ¬ (y₂ * swap p₁ p₂).SameCycle p₂ u.succ.succ := by
      intro hsc
      have h1 := (sameCycle_mul_swap y₂ hny₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
      rcases (sameCycle_mul_swap y₂ hny₂ u.succ.succ).mp (h1.trans hsc) with ha | hb
      · exact hny₂_p1u ha
      · exact hny₂_p2u hb
    have hnz₃_p2u : ¬ (swap p₁ p₂ * z₂).SameCycle p₂ u.succ.succ := by
      intro hsc
      have h1 := (sameCycle_swap_mul z₂ hnz₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
      rcases (sameCycle_swap_mul z₂ hnz₂ u.succ.succ).mp (h1.trans hsc) with ha | hb
      · exact hnz₂_p1u ha
      · exact hnz₂_p2u hb
    exact ⟨x₂, y₂ * swap p₁ p₂, swap p₁ p₂ * z₂, u.succ.succ, p₂, hxyz₃, htr₃, hfx₂_eq, hfy₃_eq, hfz₃_eq,
      hoLy₃_u, hoLz₃_u, hoLy₃_p2, hoLz₃_p2, hny₃_p2u, hnz₃_p2u⟩
  have hiter : ∀ k : ℕ, ∃ (x y z : Perm (Fin (d + 2 + k))) (u e : Fin (d + 2 + k)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = (f + 2) ::ₘ Multiset.replicate (d + 2 + k - (f + 2)) 1 ∧
      fullCycleType y = w ::ₘ (w' + 2 + k) ::ₘ br ∧
      fullCycleType z = v ::ₘ (v' + 2 + k) ::ₘ cr ∧
      oL y u = w ∧ oL z u = v ∧ oL y e = w' + 2 + k ∧ oL z e = v' + 2 + k ∧
      ¬ y.SameCycle e u ∧ ¬ z.SameCycle e u := by
    intro k
    induction k with
    | zero => simpa using hstep0
    | succ k ih =>
      rcases ih with ⟨x, y, z, u, e, hxyz, htr, hfx, hfy, hfz, hyu, hzu, hye, hze, hny, hnz⟩
      rcases lift_opA hxyz htr e with
        ⟨hxyz', htr', hfx', hfy', hfz', hy_other, hy_same, hz_other, hz_same⟩
      have hfx_eq : fullCycleType (swap e.succ 0 * ext0 x * swap e.succ 0) =
          (f + 2) ::ₘ Multiset.replicate (d + 2 + k + 1 - (f + 2)) 1 := by
        rw [hfx', hfx, Multiset.cons_add]
        have hrep : Multiset.replicate (d + 2 + k - (f + 2)) 1 + {1} =
            Multiset.replicate (d + 2 + k + 1 - (f + 2)) 1 := by
          rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
        rw [hrep]
      have hfy_eq : fullCycleType (swap e.succ 0 * ext0 y) = w ::ₘ (w' + 2 + (k + 1)) ::ₘ br := by
        rw [hye, hfy] at hfy'
        exact add_right_cancel (by rw [hfy', show w' + 2 + (k + 1) = w' + 2 + k + 1 by omega]; simp only [← Multiset.singleton_add]; abel)
      have hfz_eq : fullCycleType (ext0 z * swap e.succ 0) = v ::ₘ (v' + 2 + (k + 1)) ::ₘ cr := by
        rw [hze, hfz] at hfz'
        exact add_right_cancel (by rw [hfz', show v' + 2 + (k + 1) = v' + 2 + k + 1 by omega]; simp only [← Multiset.singleton_add]; abel)
      refine ⟨_, _, _, u.succ, e.succ, hxyz', htr', hfx_eq, hfy_eq, hfz_eq,
        (hy_other u hny).1.trans hyu, (hz_other u hnz).1.trans hzu,
        by rw [(hy_same e (SameCycle.refl _ _)).1, hye]; omega,
        by rw [(hz_same e (SameCycle.refl _ _)).1, hze]; omega,
        (hy_other u hny).2, (hz_other u hnz).2⟩
  rcases hiter t with ⟨x, y, z, u, _, hxyz, htr, hfx, hfy, hfz, hyu, hzu, _, _, _, _⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩

/-- Generalized single-cycle torus gluing onto `HasR1`, allowing `f = 1` and `b_rem = 0`. -/
private lemma hasR1_glue_torus_gen {d d₂ f w w₂ : ℕ} {b_rem c b₂_rem c₂ : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d)
    (hr : HasR1 d f (w ::ₘ b_rem) c)
    {x₂ y₂ z₂ : Perm (Fin d₂)} (u₂ : Fin d₂)
    (hxyz₂ : x₂ * y₂ * z₂ = 1) (htr₂ : Transitive x₂ y₂ z₂)
    (hfx₂ : fullCycleType x₂ = {d₂})
    (hfy₂ : fullCycleType y₂ = w₂ ::ₘ b₂_rem)
    (hfz₂ : fullCycleType z₂ = c₂)
    (hou₂ : oL y₂ u₂ = w₂) :
    HasR1 (d + d₂) (f + d₂) ((w + w₂) ::ₘ (b_rem + b₂_rem)) (c + c₂) := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self w b_rem) with ⟨u₁, hu₁⟩
  rcases exists_face_dart_y_gen hxyz htr hf1 hfx hg u₁ with ⟨e₁, he₁_y, he₁_x⟩
  have hoe₁_y : oL y e₁ = w := (oL_of_sameCycle he₁_y).symm.trans hu₁
  have hoe₁_x : oL x (y e₁) = f := (oL_of_sameCycle he₁_x).symm.trans hg
  have hox₂ : oL x₂ (y₂ u₂) = d₂ := oL_eq_of_fullCycleType_singleton hfx₂ (y₂ u₂)
  set i₁ := finSumFinEquiv (Sum.inl e₁)
  set i₂ := finSumFinEquiv (Sum.inr u₂)
  set j₁ := finSumFinEquiv (Sum.inl (y e₁))
  set j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
  have hnx : ¬ (permSum x x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x x₂ (y e₁) (y₂ u₂)
  have hny : ¬ (permSum y y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y y₂ e₁ u₂
  have hfx' : fullCycleType (permSum x x₂ * swap j₁ j₂) =
      (f + d₂) ::ₘ Multiset.replicate (d + d₂ - (f + d₂)) 1 := by
    have h := fullCycleType_mul_swap (permSum x x₂) hnx
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hoe₁_x, hox₂, hfx, hfx₂] at h
    have hpair : ({f, d₂} : Multiset ℕ) = {f} + {d₂} := rfl
    rw [hpair] at h; rw [show d + d₂ - (f + d₂) = d - f by omega]
    exact add_right_cancel (by rw [h]; simp only [← Multiset.singleton_add]; abel)
  have hfy' : fullCycleType (permSum y y₂ * swap i₁ i₂) = (w + w₂) ::ₘ (b_rem + b₂_rem) := by
    have h := fullCycleType_mul_swap (permSum y y₂) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hoe₁_y, hou₂, hfy, hfy₂] at h
    have hpair : ({w, w₂} : Multiset ℕ) = {w} + {w₂} := rfl
    rw [hpair] at h
    exact add_right_cancel (by rw [h]; simp only [← Multiset.singleton_add]; abel)
  exact ⟨permSum x x₂ * swap j₁ j₂, permSum y y₂ * swap i₁ i₂, permSum z z₂,
    permSum_glue_alg hxyz hxyz₂ e₁ u₂, permSum_glue_transitive hxyz hxyz₂ htr htr₂ e₁ u₂,
    hfx', hfy', by rw [permSum_fullCycleType, hfz, hfz₂]⟩

/-- Single-cycle torus gluing preserving a disjoint marked edge `(w, v)`. -/
private lemma hasR1Edge_glue_torus_preserve {d d₂ f w v w' w₂ : ℕ}
    {br c b₂_rem c₂ : Multiset ℕ} (hf1 : 1 ≤ f) (hfd : f ≤ d)
    (hr : HasR1Edge d f (w ::ₘ w' ::ₘ br) c w v)
    {x₂ y₂ z₂ : Perm (Fin d₂)} (u₂ : Fin d₂)
    (hxyz₂ : x₂ * y₂ * z₂ = 1) (htr₂ : Transitive x₂ y₂ z₂)
    (hfx₂ : fullCycleType x₂ = {d₂}) (hfy₂ : fullCycleType y₂ = w₂ ::ₘ b₂_rem)
    (hfz₂ : fullCycleType z₂ = c₂) (hou₂ : oL y₂ u₂ = w₂) :
    HasR1Edge (d + d₂) (f + d₂) (w ::ₘ (w' + w₂) ::ₘ (br + b₂_rem)) (c + c₂) w v := by
  rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_other_elem_of_fullCycleType y u (by rw [hyu, hfy]) with ⟨u₁, hny_u, hu₁⟩
  rcases exists_face_dart_y_gen hxyz htr hf1 hfx hg u₁ with ⟨e₁, he₁_y, he₁_x⟩
  have hoe₁_y : oL y e₁ = w' := (oL_of_sameCycle he₁_y).symm.trans hu₁
  have hoe₁_x : oL x (y e₁) = f := (oL_of_sameCycle he₁_x).symm.trans hg
  have hox₂ : oL x₂ (y₂ u₂) = d₂ := oL_eq_of_fullCycleType_singleton hfx₂ (y₂ u₂)
  set i₁ := finSumFinEquiv (Sum.inl e₁)
  set i₂ := finSumFinEquiv (Sum.inr u₂)
  set j₁ := finSumFinEquiv (Sum.inl (y e₁))
  set j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
  set u' := finSumFinEquiv (Sum.inl u : Fin d ⊕ Fin d₂)
  have hnx : ¬ (permSum x x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x x₂ (y e₁) (y₂ u₂)
  have hny : ¬ (permSum y y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y y₂ e₁ u₂
  have hfx' : fullCycleType (permSum x x₂ * swap j₁ j₂) =
      (f + d₂) ::ₘ Multiset.replicate (d + d₂ - (f + d₂)) 1 := by
    have h := fullCycleType_mul_swap (permSum x x₂) hnx
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hoe₁_x, hox₂, hfx, hfx₂] at h
    have hpair : ({f, d₂} : Multiset ℕ) = {f} + {d₂} := rfl
    rw [hpair] at h; rw [show d + d₂ - (f + d₂) = d - f by omega]
    exact add_right_cancel (by rw [h]; simp only [← Multiset.singleton_add]; abel)
  have hfy' : fullCycleType (permSum y y₂ * swap i₁ i₂) = w ::ₘ (w' + w₂) ::ₘ (br + b₂_rem) := by
    have h := fullCycleType_mul_swap (permSum y y₂) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hoe₁_y, hou₂, hfy, hfy₂] at h
    have hpair : ({w', w₂} : Multiset ℕ) = {w'} + {w₂} := rfl
    rw [hpair] at h
    exact add_right_cancel (by rw [h]; simp only [← Multiset.singleton_add]; abel)
  have hny_u1 : ¬ (permSum y y₂).SameCycle i₁ u' := fun h =>
    hny_u (he₁_y.trans ((permSum_sameCycle_inl y y₂ e₁ u).mp h)).symm
  have hny_u2 : ¬ (permSum y y₂).SameCycle i₂ u' := fun h =>
    permSum_not_sameCycle_lr y y₂ u u₂ h.symm
  exact ⟨permSum x x₂ * swap j₁ j₂, permSum y y₂ * swap i₁ i₂, permSum z z₂, u',
    permSum_glue_alg hxyz hxyz₂ e₁ u₂, permSum_glue_transitive hxyz hxyz₂ htr htr₂ e₁ u₂,
    hfx', hfy', by rw [permSum_fullCycleType, hfz, hfz₂],
    by rw [oL_mul_swap_other (permSum y y₂) hny_u1 hny_u2, permSum_oL_inl, hyu],
    by rw [permSum_oL_inl, hzu]⟩

/-- Concrete genus-1 torus `T4 = ({4}, {4}, {2, 2})`. -/
private lemma torus_T4_data :
    ∃ (x y z : Perm (Fin 4)) (u : Fin 4),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = {4} ∧ fullCycleType y = 4 ::ₘ 0 ∧ fullCycleType z = {2, 2} ∧ oL y u = 4 := by
  let x : Perm (Fin 4) := formPermProd [[0, 1, 2, 3]]
  let y : Perm (Fin 4) := formPermProd [[0, 1, 2, 3]]
  let z : Perm (Fin 4) := formPermProd [[0, 2], [1, 3]]
  have hfx : fullCycleType x = {4} := by
    have hc := cycleType_formPermProd ([[0, 1, 2, 3]] : List (List (Fin 4))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, x, hc]; decide
  refine ⟨x, y, z, 0, Equiv.ext (fun v => by fin_cases v <;> decide),
    transitive_of_single_cycle_pow (fun k => by fin_cases k <;> decide),
    hfx, hfx, ?_, oL_eq_of_fullCycleType_singleton hfx 0⟩
  have hc := cycleType_formPermProd ([[0, 2], [1, 3]] : List (List (Fin 4))) (by decide) (by decide) (by decide)
  simp only [fullCycleType, z, hc]; decide

/-- Concrete genus-1 torus `T6 = ({6}, {4, 2}, {2, 2, 2})`. -/
private lemma torus_T6_data :
    ∃ (x y z : Perm (Fin 6)) (u : Fin 6),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = {6} ∧ fullCycleType y = 2 ::ₘ {4} ∧ fullCycleType z = {2, 2, 2} ∧ oL y u = 2 := by
  let x : Perm (Fin 6) := formPermProd [[0, 1, 2, 3, 4, 5]]
  let y : Perm (Fin 6) := formPermProd [[0, 3], [1, 2, 4, 5]]
  let z : Perm (Fin 6) := formPermProd [[0, 4], [1, 3], [2, 5]]
  refine ⟨x, y, z, 0, Equiv.ext (fun v => by fin_cases v <;> decide),
    transitive_of_single_cycle_pow (fun k => by fin_cases k <;> decide),
    ?_, ?_, ?_, oL_eq_two_of_involution (by decide) (by decide)⟩
  · have hc := cycleType_formPermProd ([[0, 1, 2, 3, 4, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, x, hc]; decide
  · have hc := cycleType_formPermProd ([[0, 3], [1, 2, 4, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, y, hc]; decide
  · have hc := cycleType_formPermProd ([[0, 4], [1, 3], [2, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, z, hc]; decide

/-- Concrete genus-1 torus `T8 = ({8}, {3, 3, 2}, {2, 2, 2, 2})`. -/
private lemma torus_T8_data :
    ∃ (x y z : Perm (Fin 8)) (u : Fin 8),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = {8} ∧ fullCycleType y = 2 ::ₘ {3, 3} ∧ fullCycleType z = {2, 2, 2, 2} ∧ oL y u = 2 := by
  let x : Perm (Fin 8) := formPermProd [[0, 1, 2, 3, 4, 5, 6, 7]]
  let y : Perm (Fin 8) := formPermProd [[0, 3, 5], [1, 4, 7], [2, 6]]
  let z : Perm (Fin 8) := formPermProd [[0, 4], [1, 5], [2, 7], [3, 6]]
  refine ⟨x, y, z, 2, Equiv.ext (fun v => by fin_cases v <;> decide),
    transitive_of_single_cycle_pow (fun k => by fin_cases k <;> decide),
    ?_, ?_, ?_, oL_eq_two_of_involution (by decide) (by decide)⟩
  · have hc := cycleType_formPermProd ([[0, 1, 2, 3, 4, 5, 6, 7]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, x, hc]; decide
  · have hc := cycleType_formPermProd ([[0, 3, 5], [1, 4, 7], [2, 6]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, y, hc]; decide
  · have hc := cycleType_formPermProd ([[0, 4], [1, 5], [2, 7], [3, 6]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, z, hc]; decide

/-- Explicit genus-1 base map `T5 = ({5}, {2, 3}, {3, 2})` with marked edge `(2, 3)`. -/
private lemma hasR1Edge_T5_23 : HasR1Edge 5 5 {2, 3} {3, 2} 2 3 := by
  let x : Perm (Fin 5) := formPermProd [[0, 1, 2, 3, 4]]
  let y : Perm (Fin 5) := formPermProd [[0, 2], [1, 3, 4]]
  let z : Perm (Fin 5) := formPermProd [[0, 3], [1, 2, 4]]
  have hxyz : x * y * z = 1 := Equiv.ext (fun v => by fin_cases v <;> decide)
  have htr : Transitive x y z := transitive_of_single_cycle_pow (fun k => by fin_cases k <;> decide)
  have hfx : fullCycleType x = 5 ::ₘ Multiset.replicate (5 - 5) 1 := by
    have hc := cycleType_formPermProd ([[0, 1, 2, 3, 4]] : List (List (Fin 5))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, x, hc]; decide
  have hfy : fullCycleType y = {2, 3} := by
    have hc := cycleType_formPermProd ([[0, 2], [1, 3, 4]] : List (List (Fin 5))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, y, hc]; decide
  have hfz : fullCycleType z = {3, 2} := by
    have hc := cycleType_formPermProd ([[0, 3], [1, 2, 4]] : List (List (Fin 5))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, z, hc]; decide
  have hy2 : oL y 2 = 2 := oL_eq_two_of_involution (by decide) (by decide)
  have hz2 : oL z 2 = 3 := by
    have hmem : oL z 2 ∈ ({3, 2} : Multiset ℕ) := hfz ▸ oL_mem_fullCycleType z 2
    have hne2 : oL z 2 ≠ 2 := by
      intro h2
      have hsub : ({2, z 2} : Finset (Fin 5)) ⊆ orbSet z 2 := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hv | hv
        · rw [hv]; exact self_mem_orbSet z 2
        · rw [hv]; exact mem_orbSet.mpr ⟨1, by simp⟩
      have hne : (2 : Fin 5) ≠ z 2 := by decide
      have heq : ({2, z 2} : Finset (Fin 5)) = orbSet z 2 :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; exact le_of_eq h2)
      have hz22 : z (z 2) ∈ ({2, z 2} : Finset (Fin 5)) := by
        rw [heq]; exact mem_orbSet.mpr ⟨2, by simp [pow_two]⟩
      have hne_a : z (z 2) ≠ 2 := by decide
      have hne_b : z (z 2) ≠ z 2 := by decide
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz22
      exact hz22.elim hne_a hne_b
    simp at hmem; omega
  exact ⟨x, y, z, 2, hxyz, htr, hfx, hfy, hfz, hy2, hz2⟩

/-- Explicit genus-1 base map `T6_33 = ({6}, {2, 2, 2}, {3, 3})` with marked edge `(2, 3)`. -/
private lemma hasR1Edge_T6_33 : HasR1Edge 6 6 {2, 2, 2} {3, 3} 2 3 := by
  let x : Perm (Fin 6) := formPermProd [[0, 1, 2, 3, 4, 5]]
  let y : Perm (Fin 6) := formPermProd [[0, 3], [1, 4], [2, 5]]
  let z : Perm (Fin 6) := formPermProd [[0, 2, 4], [1, 3, 5]]
  have hxyz : x * y * z = 1 := Equiv.ext (fun v => by fin_cases v <;> decide)
  have htr : Transitive x y z := transitive_of_single_cycle_pow (fun k => by fin_cases k <;> decide)
  have hfx : fullCycleType x = 6 ::ₘ Multiset.replicate (6 - 6) 1 := by
    have hc := cycleType_formPermProd ([[0, 1, 2, 3, 4, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, x, hc]; decide
  have hfy : fullCycleType y = {2, 2, 2} := by
    have hc := cycleType_formPermProd ([[0, 3], [1, 4], [2, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, y, hc]; decide
  have hfz : fullCycleType z = {3, 3} := by
    have hc := cycleType_formPermProd ([[0, 2, 4], [1, 3, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, z, hc]; decide
  have hy0 : oL y 0 = 2 := oL_eq_two_of_involution (by decide) (by decide)
  have hz0 : oL z 0 = 3 := by
    have hmem : oL z 0 ∈ ({3, 3} : Multiset ℕ) := hfz ▸ oL_mem_fullCycleType z 0
    simp at hmem; omega
  exact ⟨x, y, z, 0, hxyz, htr, hfx, hfy, hfz, hy0, hz0⟩

/-- `lift_opB` on `HasR1`, creating a marked `(1, v + 1)` edge at dart `0`. -/
private lemma hasR1_lift_opB {d f v : ℕ} {b cr : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d) (hr : HasR1 d f b (v ::ₘ cr)) :
    HasR1Edge (d + 1) (f + 1) (1 ::ₘ b) ((v + 1) ::ₘ cr) 1 (v + 1) := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v cr) with ⟨u₀, hu₀⟩
  rcases exists_face_dart_z_gen hxyz htr hf1 hfx hg u₀ with ⟨e, hez, hex⟩
  have hoe_z : oL z e = v := (oL_of_sameCycle hez).symm.trans hu₀
  have hoe_x : oL x (y e) = f := (oL_of_sameCycle hex).symm.trans hg
  rcases lift_opB hxyz htr e with ⟨hxyz', htr', hfx', hfy', hfz', hoLy0, hoLz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (ext0 x * swap (y e).succ 0) =
      (f + 1) ::ₘ Multiset.replicate (d + 1 - (f + 1)) 1 := by
    rw [hoe_x, hfx] at hfx'; rw [show d + 1 - (f + 1) = d - f by omega]
    exact add_right_cancel (by rw [hfx']; simp only [← Multiset.singleton_add]; abel)
  have hfy_eq : fullCycleType (ext0 y) = 1 ::ₘ b := by rw [hfy', hfy, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap e.succ 0 * ext0 z) = (v + 1) ::ₘ cr := by
    rw [hoe_z, hfz] at hfz'
    exact add_right_cancel (by rw [hfz']; simp only [← Multiset.singleton_add]; abel)
  exact ⟨_, _, _, 0, hxyz', htr', hfx_eq, hfy_eq, hfz_eq, hoLy0, by rw [hoLz0, hoe_z]⟩

/-- `lift_opB` on `HasR1Edge`, adding `1` to `b` and `+1` to a disjoint `v' ∈ cr`, preserving `(w, v)`. -/
private lemma hasR1Edge_lift_opB_preserve {d f w v v' : ℕ} {br cr : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d) (hr : HasR1Edge d f (w ::ₘ br) (v ::ₘ v' ::ₘ cr) w v) :
    HasR1Edge (d + 1) (f + 1) (w ::ₘ 1 ::ₘ br) (v ::ₘ (v' + 1) ::ₘ cr) w v := by
  rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_other_elem_of_fullCycleType z u (by rw [hzu, hfz]) with ⟨u₀, hnz_u, hu₀⟩
  rcases exists_face_dart_z_gen hxyz htr hf1 hfx hg u₀ with ⟨e, hez, hex⟩
  have hoe_z : oL z e = v' := (oL_of_sameCycle hez).symm.trans hu₀
  have hoe_x : oL x (y e) = f := (oL_of_sameCycle hex).symm.trans hg
  have hnz_eu : ¬ z.SameCycle e u := fun h => hnz_u (hez.trans h).symm
  rcases lift_opB hxyz htr e with ⟨hxyz', htr', hfx', hfy', hfz', _, _, _, hz_other, _, hy_succ⟩
  have hfx_eq : fullCycleType (ext0 x * swap (y e).succ 0) =
      (f + 1) ::ₘ Multiset.replicate (d + 1 - (f + 1)) 1 := by
    rw [hoe_x, hfx] at hfx'; rw [show d + 1 - (f + 1) = d - f by omega]
    exact add_right_cancel (by rw [hfx']; simp only [← Multiset.singleton_add]; abel)
  have hfy_eq : fullCycleType (ext0 y) = w ::ₘ 1 ::ₘ br := by
    rw [hfy', hfy, multiset_add_singleton, Multiset.cons_swap]
  have hfz_eq : fullCycleType (swap e.succ 0 * ext0 z) = v ::ₘ (v' + 1) ::ₘ cr := by
    rw [hoe_z, hfz] at hfz'
    exact add_right_cancel (by rw [hfz']; simp only [← Multiset.singleton_add]; abel)
  exact ⟨_, _, _, u.succ, hxyz', htr', hfx_eq, hfy_eq, hfz_eq,
    (hy_succ u).1.trans hyu, (hz_other u hnz_eu).1.trans hzu⟩

/-- Composite `lift_opA ∘ lift_opW` on `HasR1`: adds `+2` to `d` and `w`, `+1` to `f`, and `2` to `c`. -/
private lemma hasR1_lift_opWA {d f w : ℕ} {br c : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d) (hr : HasR1 d f (w ::ₘ br) c) :
    HasR1 (d + 2) (f + 1) ((w + 2) ::ₘ br) (2 ::ₘ c) := by
  have h1 := hasR1Edge_symm (hasR1_lift_opB hf1 hfd (hasR1_symm hr))
  have h2 := hasR1Edge_lift_opA_iter 1 (by omega) h1
  rcases h2 with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
  exact ⟨x, y, z, hxyz, htr, hfx, by simpa [add_assoc] using hfy, by simpa using hfz⟩

/-- Composite `lift_opA ∘ lift_opW` preserving a disjoint marked edge `(w, v)`. -/
private lemma hasR1Edge_lift_opWA_preserve {d f w v w' : ℕ} {br cr : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d) (hr : HasR1Edge d f (w ::ₘ w' ::ₘ br) (v ::ₘ cr) w v) :
    HasR1Edge (d + 2) (f + 1) (w ::ₘ (w' + 2) ::ₘ br) (v ::ₘ 2 ::ₘ cr) w v := by
  rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_other_elem_of_fullCycleType y u (by rw [hyu, hfy]) with ⟨u₀, hny_u, hu₀⟩
  rcases exists_face_dart_y_gen hxyz htr hf1 hfx hg u₀ with ⟨e, hey, hex⟩
  have hoe_y : oL y e = w' := (oL_of_sameCycle hey).symm.trans hu₀
  have hoe_x : oL x (y e) = f := (oL_of_sameCycle hex).symm.trans hg
  have hny_eu : ¬ y.SameCycle e u := fun h => hny_u (hey.trans h).symm
  rcases lift_opW hxyz htr e with
    ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, hy1_sc0, hy1_other, _, hz1_succ⟩
  set x₁ := ext0 x * swap (y e).succ (0 : Fin (d + 1))
  set y₁ := ext0 y * swap e.succ (0 : Fin (d + 1))
  set z₁ := ext0 z
  have hfx₁_eq : fullCycleType x₁ = (f + 1) ::ₘ Multiset.replicate (d + 1 - (f + 1)) 1 := by
    rw [hoe_x, hfx] at hfx₁; rw [show d + 1 - (f + 1) = d - f by omega]
    exact add_right_cancel (by rw [hfx₁]; simp only [← Multiset.singleton_add]; abel)
  have hfy₁_eq : fullCycleType y₁ = w ::ₘ (w' + 1) ::ₘ br := by
    rw [hoe_y, hfy] at hfy₁
    exact add_right_cancel (by rw [hfy₁]; simp only [← Multiset.singleton_add]; abel)
  have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ v ::ₘ cr := by rw [hfz₁, hfz, multiset_add_singleton]
  have hny1 : ¬ y₁.SameCycle 0 u.succ := fun h => (hy1_other u hny_eu).2 (hy1_sc0.trans h)
  have hnz1 : ¬ z₁.SameCycle 0 u.succ := fun h => ext0_not_sameCycle_zero z u h.symm
  rcases lift_opA hxyz₁ htr₁ 0 with
    ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hy2_other, _, hz2_other, _⟩
  have hfx₂_eq : fullCycleType (swap (0 : Fin (d + 1)).succ 0 * ext0 x₁ * swap (0 : Fin (d + 1)).succ 0) =
      (f + 1) ::ₘ Multiset.replicate (d + 2 - (f + 1)) 1 := by
    rw [hfx₂, hfx₁_eq, Multiset.cons_add]
    have hrep : Multiset.replicate (d + 1 - (f + 1)) 1 + {1} = Multiset.replicate (d + 2 - (f + 1)) 1 := by
      rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
    rw [hrep]
  have hfy₂_eq : fullCycleType (swap (0 : Fin (d + 1)).succ 0 * ext0 y₁) = w ::ₘ (w' + 2) ::ₘ br := by
    rw [hy1_0, hoe_y, hfy₁_eq] at hfy₂
    exact add_right_cancel (by rw [hfy₂, show w' + 1 + 1 = w' + 2 by omega]; simp only [← Multiset.singleton_add]; abel)
  have hfz₂_eq : fullCycleType (ext0 z₁ * swap (0 : Fin (d + 1)).succ 0) = v ::ₘ 2 ::ₘ cr := by
    rw [hz1_0, hfz₁_eq] at hfz₂
    exact add_right_cancel (by rw [hfz₂]; simp only [← Multiset.singleton_add]; abel)
  exact ⟨_, _, _, u.succ.succ, hxyz₂, htr₂, hfx₂_eq, hfy₂_eq, hfz₂_eq,
    (hy2_other u.succ hny1).1.trans ((hy1_other u hny_eu).1.trans hyu),
    (hz2_other u.succ hnz1).1.trans ((hz1_succ u).1.trans hzu)⟩

/-- Construct a marked `(2, v)` edge for `v ≥ 4` from `HasR1 d f br (1 ::ₘ (v - 3) ::ₘ cr)` via
    two `lift_opB` steps and `raise_genus_merge_yz`. -/
private lemma hasR1Edge_w2_ge4 {d f v : ℕ} {br cr : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d) (hv4 : 4 ≤ v)
    (hr : HasR1 d f br (1 ::ₘ (v - 3) ::ₘ cr)) :
    HasR1Edge (d + 2) (f + 2) (2 ::ₘ br) (v ::ₘ cr) 2 v := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self 1 _) with ⟨u₁, hu₁⟩
  rcases exists_face_dart_z_gen hxyz htr hf1 hfx hg u₁ with ⟨e₁, he₁_z, he₁_x⟩
  have hoe₁_z : oL z e₁ = 1 := (oL_of_sameCycle he₁_z).symm.trans hu₁
  have hoe₁_x : oL x (y e₁) = f := (oL_of_sameCycle he₁_x).symm.trans hg
  rcases lift_opB hxyz htr e₁ with
    ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, _, _, _, _⟩
  set x₁ := ext0 x * swap (y e₁).succ (0 : Fin (d + 1))
  set y₁ := ext0 y
  set z₁ := swap e₁.succ (0 : Fin (d + 1)) * ext0 z
  have hfx₁_eq : fullCycleType x₁ = (f + 1) ::ₘ Multiset.replicate (d + 1 - (f + 1)) 1 := by
    rw [hoe₁_x, hfx] at hfx₁; rw [show d + 1 - (f + 1) = d - f by omega]
    exact add_right_cancel (by rw [hfx₁]; simp only [← Multiset.singleton_add]; abel)
  have hfy₁_eq : fullCycleType y₁ = 1 ::ₘ br := by rw [hfy₁, hfy, multiset_add_singleton]
  have hfz₁_eq : fullCycleType z₁ = 2 ::ₘ (v - 3) ::ₘ cr := by
    rw [hoe₁_z, hfz] at hfz₁
    exact add_right_cancel (by rw [hfz₁]; simp only [← Multiset.singleton_add]; abel)
  have hz1_0_eq : oL z₁ 0 = 2 := by rw [hz1_0, hoe₁_z]
  rcases exists_mem_oL_of_mem_fullCycleType (hfx₁_eq ▸ Multiset.mem_cons_self (f + 1) _) with ⟨g₁, hg₁⟩
  rcases exists_other_elem_of_fullCycleType z₁ 0 (by rw [hz1_0_eq, hfz₁_eq]) with ⟨u₂, hnz₁_0, hu₂⟩
  rcases exists_face_dart_z_gen hxyz₁ htr₁ (by omega) hfx₁_eq hg₁ u₂ with ⟨e₂, he₂_z, he₂_x⟩
  have hoe₂_z : oL z₁ e₂ = v - 3 := (oL_of_sameCycle he₂_z).symm.trans hu₂
  have hoe₂_x : oL x₁ (y₁ e₂) = f + 1 := (oL_of_sameCycle he₂_x).symm.trans hg₁
  have hnz₁_e20 : ¬ z₁.SameCycle e₂ 0 := fun h => hnz₁_0 (he₂_z.trans h).symm
  rcases lift_opB hxyz₁ htr₁ e₂ with
    ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hy2_0, hz2_0, hz2_sc0, hz2_other, _, hy2_succ⟩
  set x₂ := ext0 x₁ * swap (y₁ e₂).succ (0 : Fin (d + 2))
  set y₂ := ext0 y₁
  set z₂ := swap e₂.succ (0 : Fin (d + 2)) * ext0 z₁
  have hfx₂_eq : fullCycleType x₂ = (f + 2) ::ₘ Multiset.replicate (d + 2 - (f + 2)) 1 := by
    rw [hoe₂_x, hfx₁_eq] at hfx₂; rw [show d + 2 - (f + 2) = d + 1 - (f + 1) by omega]
    exact add_right_cancel (by rw [hfx₂]; simp only [← Multiset.singleton_add]; abel)
  have hfy₂_eq : fullCycleType y₂ = 1 ::ₘ 1 ::ₘ br := by rw [hfy₂, hfy₁_eq, multiset_add_singleton]
  have hfz₂_eq : fullCycleType z₂ = 2 ::ₘ (v - 2) ::ₘ cr := by
    rw [hoe₂_z, hfz₁_eq] at hfz₂
    exact add_right_cancel (by rw [hfz₂, show v - 3 + 1 = v - 2 by omega]; simp only [← Multiset.singleton_add]; abel)
  set p₁ : Fin (d + 2) := (0 : Fin (d + 1)).succ
  set p₂ : Fin (d + 2) := 0
  have hny₂ : ¬ y₂.SameCycle p₁ p₂ := ext0_not_sameCycle_zero y₁ 0
  have hz₂_p₁ := hz2_other 0 hnz₁_e20
  have hnz₂ : ¬ z₂.SameCycle p₁ p₂ := fun hsc => hz₂_p₁.2 (hz2_sc0.trans hsc.symm)
  have hoLy₂_p₁ : oL y₂ p₁ = 1 := by rw [(hy2_succ 0).1, hy1_0]
  have hoLz₂_p₁ : oL z₂ p₁ = 2 := by rw [hz₂_p₁.1, hz1_0_eq]
  have hoLz₂_p₂ : oL z₂ p₂ = v - 2 := by rw [hz2_0, hoe₂_z]; omega
  rcases raise_genus_merge_yz hxyz₂ htr₂ hny₂ hnz₂ with ⟨hxyz₃, htr₃, hfy₃, hfz₃⟩
  have hfy₃_eq : fullCycleType (y₂ * swap p₁ p₂) = 2 ::ₘ br := by
    rw [hoLy₂_p₁, hy2_0, hfy₂_eq] at hfy₃
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at hfy₃
    exact add_right_cancel (by rw [hfy₃]; simp only [← Multiset.singleton_add]; abel)
  have hfz₃_eq : fullCycleType (swap p₁ p₂ * z₂) = v ::ₘ cr := by
    rw [hoLz₂_p₁, hoLz₂_p₂, hfz₂_eq] at hfz₃
    have hpair : ({2, v - 2} : Multiset ℕ) = {2} + {v - 2} := rfl
    rw [hpair] at hfz₃
    exact add_right_cancel (by rw [hfz₃, show 2 + (v - 2) = v by omega]; simp only [← Multiset.singleton_add]; abel)
  have hoLy₃_0 : oL (y₂ * swap p₁ p₂) p₂ = 2 := by
    have hsc := (sameCycle_mul_swap y₂ hny₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left y₂ hny₂, hoLy₂_p₁, hy2_0]
  have hoLz₃_0 : oL (swap p₁ p₂ * z₂) p₂ = v := by
    have hsc := (sameCycle_swap_mul z₂ hnz₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left z₂ hnz₂, hoLz₂_p₁, hoLz₂_p₂]; omega
  exact ⟨x₂, y₂ * swap p₁ p₂, swap p₁ p₂ * z₂, p₂, hxyz₃, htr₃, hfx₂_eq, hfy₃_eq, hfz₃_eq,
    hoLy₃_0, hoLz₃_0⟩

/-- Cardinality and sum decomposition for a multiset supported on `{1, 2, 3, 4}`. -/
private lemma multiset_card_sum_1234_u {b : Multiset ℕ}
    (hbpos : ∀ x ∈ b, 1 ≤ x) (hb_le4 : ∀ x ∈ b, x ≤ 4) :
    b.card = b.count 1 + b.count 2 + b.count 3 + b.count 4 ∧
    b.sum = b.count 1 + 2 * b.count 2 + 3 * b.count 3 + 4 * b.count 4 := by
  have hpart := (Multiset.filter_add_not (2 ≤ ·) b).symm
  have hlt : b.filter (fun x => ¬ 2 ≤ x) = Multiset.replicate (b.count 1) 1 := by
    ext x; rw [Multiset.count_filter, Multiset.count_replicate]
    by_cases hx1 : x = 1
    · subst hx1; simp
    · simp only [if_neg (Ne.symm hx1)]
      split_ifs with hx2
      · rfl
      · exact Multiset.count_eq_zero.mpr (fun hm => by have := hbpos x hm; omega)
  rcases multiset_card_sum_234
      (fun x hx => (Multiset.mem_filter.mp hx).2)
      (fun x hx => hb_le4 x (Multiset.mem_filter.mp hx).1) with ⟨hge_c, hge_s⟩
  have hcnt_f : ∀ v, 2 ≤ v → (b.filter (2 ≤ ·)).count v = b.count v := fun v hv => by
    rw [Multiset.count_filter]; simp [hv]
  rw [hcnt_f 2 (by decide), hcnt_f 3 (by decide), hcnt_f 4 (by decide)] at hge_c hge_s
  have hc_eq := congrArg Multiset.card hpart
  have hs_eq := congrArg Multiset.sum hpart
  rw [hlt] at hc_eq hs_eq
  simp only [Multiset.card_add, Multiset.card_replicate, Multiset.sum_add,
    Multiset.sum_replicate, smul_eq_mul, mul_one] at hc_eq hs_eq
  rw [hge_c] at hc_eq; rw [hge_s] at hs_eq
  exact ⟨by omega, by omega⟩

/-- Star case (`|b| = 1`) of universal `HasR1` for all `h ≥ 0`, `1 ≤ f ≤ d`. -/
private lemma hasR1_star_left (h : ℕ) :
    ∀ {d f : ℕ} {c : Multiset ℕ},
    1 ≤ f → f ≤ d → c ≠ 0 → (∀ y ∈ c, 1 ≤ y) → c.sum = d →
    1 + c.card + 2 * h = f + 1 → HasR1 d f {d} c := by
  induction h with
  | zero =>
    intro d f c hf1 hfd hc0 hcpos hcsum hrh
    have hg_le : ({d} + c).gcd * c.card ≤ d := by
      have hge : ∀ y ∈ c, ({d} + c).gcd ≤ y := fun y hy =>
        dvd_le_of_pos (hcpos y hy) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy)))
      have := multiset_sum_ge_mul_card hge
      rw [hcsum, mul_comm] at this; exact this
    have hmt := universal_multiTree (({d} : Multiset ℕ).card + c.card) rfl (by simp) hc0
      (by intro x hx; rw [Multiset.mem_singleton.mp hx]; omega) hcpos (by simp) hcsum
      (by simp only [Multiset.card_singleton]; simpa [show 1 + c.card - 1 = c.card by omega] using hg_le)
    exact hasR1_cast rfl (by simp only [Multiset.card_singleton]; omega) (hasR1_of_multiTree hmt)
  | succ h ih =>
    intro d f c hf1 hfd hc0 hcpos hcsum hrh
    by_cases hge3 : ∃ v ∈ c, 3 ≤ v
    · rcases hge3 with ⟨v, hv_mem, hv3⟩
      obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem hv_mem
      have hc'pos : ∀ y ∈ (v - 2) ::ₘ cr, 1 ≤ y := fun y hy => by
        rcases Multiset.mem_cons.mp hy with rfl | hy'; · omega
        · exact hcpos y (Multiset.mem_cons_of_mem hy')
      have hc'sum : ((v - 2) ::ₘ cr).sum = d - 2 := by
        rw [Multiset.sum_cons] at hcsum ⊢; omega
      have hprev := ih (d := d - 2) (f := f - 2) (c := (v - 2) ::ₘ cr)
        (by rw [Multiset.card_cons] at hrh; omega) (by omega) (by simp) hc'pos hc'sum
        (by rw [Multiset.card_cons] at hrh ⊢; omega)
      have hl := hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2) (w := d - 2) (v := v - 2) (b_rem := 0) (c_rem := cr)
        (by rw [Multiset.card_cons] at hrh; omega) (by omega) hprev
      rcases hl with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
      have hd2 : d - 2 + 2 = d := by rw [Multiset.sum_cons] at hcsum; omega
      have hf2 : f - 2 + 2 = f := by rw [Multiset.card_cons] at hrh; omega
      have hv2 : v - 2 + 2 = v := by omega
      exact hasR1_cast hd2 hf2 ⟨x, y, z, hxyz, htr, hfx, by simpa [hd2] using hfy, by simpa [hv2] using hfz⟩
    · push Not at hge3
      have hcle2 : ∀ y ∈ c, y ≤ 2 := fun y hy => by have := hge3 y hy; omega
      have hcs := multiset_card_sum_12 hcpos hcle2
      have hk2 : 2 ≤ c.count 2 := by clear * - hcs hcsum hfd hrh; omega
      rcases multiset_sub_replicate (m := c) (v := 2) (k := 2) hk2 with ⟨c', hc'_eq⟩
      have hc'_card : c'.card + 2 = c.card := by
        have := congrArg Multiset.card hc'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
      have hc'_sum : c'.sum + 4 = d := by
        have := congrArg Multiset.sum hc'_eq; rw [hcsum] at this
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
      by_cases hc'0 : c' = 0
      · subst hc'0
        have hd4 : d = 4 := by simpa using hc'_sum.symm
        have hf4 : f = 4 := by
          have : c.card = 2 := by simpa using hc'_card.symm
          clear * - hfd hrh hd4 this; omega
        rcases torus_T4_data with ⟨x₂, y₂, z₂, _, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, _⟩
        have hrep : c = {2, 2} := by simpa using hc'_eq
        exact hasR1_cast hd4.symm hf4.symm ⟨x₂, y₂, z₂, hxyz₂, htr₂, by simpa using hfx₂,
          by simpa [hd4] using hfy₂, hrep ▸ hfz₂⟩
      · have hc'pos : ∀ y ∈ c', 1 ≤ y := fun y hy => hcpos y (hc'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))
        have hc'c1 : 1 ≤ c'.card := Multiset.card_pos.mpr hc'0
        have hprev := ih (d := d - 4) (f := f - 4) (c := c')
          (by clear * - hrh hc'_card hc'c1; omega) (by clear * - hfd hrh hc'_card hc'c1 hc'_sum; omega)
          hc'0 hc'pos (by omega) (by clear * - hrh hc'_card; omega)
        rcases torus_T4_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
        have hgl := hasR1_glue_torus_gen (d := d - 4) (f := f - 4) (w := d - 4) (b_rem := 0)
          (by clear * - hrh hc'_card hc'c1; omega)
          (by clear * - hfd hrh hc'_card hc'c1 hc'_sum; omega) hprev
          u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
        have hd4 : d - 4 + 4 = d := by omega
        have hf4 : f - 4 + 4 = f := by clear * - hrh hc'_card hc'c1; omega
        have hrep2 : Multiset.replicate 2 2 = ({2, 2} : Multiset ℕ) := rfl
        have hres := hasR1_cast hd4 hf4 hgl
        rw [hd4, add_zero, add_comm c', ← hrep2, ← hc'_eq] at hres
        exact hres

/-- Helper: genus-1 `HasR1` when `c ⊆ {1, 2}` and `d` is arbitrary (`s ≥ 0`, any `gcd`). -/
private lemma hasR1_h1_c_le2 :
    ∀ (d : ℕ) {f : ℕ} {b c : Multiset ℕ},
    2 ≤ f → f ≤ d → 1 ≤ b.card → 1 ≤ c.card →
    (∀ x ∈ b, 1 ≤ x) → (∀ y ∈ c, 1 ≤ y ∧ y ≤ 2) →
    b.sum = d → c.sum = d →
    b.card + c.card + 2 = f + 1 → HasR1 d f b c := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro f b c hf2 hfd hb1 hc1 hbpos hc12 hbsum hcsum hrh
    by_cases hbc1 : b.card = 1 ∨ c.card = 1
    · rcases hbc1 with hb_eq1 | hc_eq1
      · rcases Multiset.card_eq_one.mp hb_eq1 with ⟨w, rfl⟩
        have hwd : w = d := by simpa using hbsum
        subst hwd
        exact hasR1_star_left 1 (by omega) hfd (Multiset.card_pos.mp (by omega))
          (fun y hy => (hc12 y hy).1) hcsum (by simpa using hrh)
      · rcases Multiset.card_eq_one.mp hc_eq1 with ⟨v, rfl⟩
        have hvd : v = d := by simpa using hcsum
        subst hvd
        exact hasR1_symm (hasR1_star_left 1 (by omega) hfd (Multiset.card_pos.mp (by omega))
          hbpos hbsum (by simpa [add_comm] using hrh))
    · have hb2 : 2 ≤ b.card := by omega
      have hc2 : 2 ≤ c.card := by omega
      have hcs := multiset_card_sum_12 (fun y hy => (hc12 y hy).1) (fun y hy => (hc12 y hy).2)
      have hk_eq : c.count 2 = b.card + (d - f) + 1 := by clear * - hcs hcsum hfd hrh; omega
      -- Check if there is an odd element in b + c
      by_cases hodd : ∃ u ∈ b + c, Odd u
      · -- Case 1: max(b) >= 5 -> T4
        by_cases h5 : ∃ w ∈ b, 5 ≤ w
        · rcases h5 with ⟨w, hw_mem, hw5⟩
          obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem hw_mem
          have hk3 : 3 ≤ c.count 2 := by clear * - hk_eq hb2; omega
          rcases multiset_sub_replicate (m := c) (v := 2) (k := 2) (by omega) with ⟨c', hc'_eq⟩
          have h2c' : 2 ∈ c' := Multiset.count_pos.mp (by
            have := congrArg (Multiset.count 2) hc'_eq
            simp only [Multiset.count_add, Multiset.count_replicate_self] at this; omega)
          have hodd' : ∃ u ∈ ((w - 4) ::ₘ br) + c', Odd u := by
            rcases hodd with ⟨u, hu_mem, hu_odd⟩
            rcases Multiset.mem_add.mp hu_mem with hub | huc
            · rcases Multiset.mem_cons.mp hub with huw | hub'
              · rw [huw] at hu_odd
                exact ⟨w - 4, Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)),
                  by rcases hu_odd with ⟨m, hm⟩; exact ⟨m - 2, by omega⟩⟩
              · exact ⟨u, Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hub')), hu_odd⟩
            · rw [hc'_eq] at huc
              rcases Multiset.mem_add.mp huc with h2 | huc'
              · have := (Multiset.mem_replicate.mp h2).2; rcases hu_odd with ⟨m, hm⟩; omega
              · exact ⟨u, Multiset.mem_add.mpr (Or.inr huc'), hu_odd⟩
          have hgcd1 : (((w - 4) ::ₘ br) + c').gcd = 1 := by
            rcases hodd' with ⟨u, hu_m, hu_o⟩
            exact multiset_gcd_eq_one_of_mem_two_odd (Multiset.mem_add.mpr (Or.inr h2c')) hu_m hu_o
          have hc'_card : c'.card + 2 = c.card := by
            have := congrArg Multiset.card hc'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
          have hc'_sum : c'.sum + 4 = d := by
            have := congrArg Multiset.sum hc'_eq; rw [hcsum] at this
            simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
          have hmt := universal_multiTree (((w - 4) ::ₘ br).card + c'.card) (d := d - 4) rfl
            (by simp) (multiset_ne_zero_of_mem h2c')
            (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
            (fun y hy => (hc12 y (hc'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
            (by rw [Multiset.sum_cons] at hbsum ⊢; omega) (by omega)
            (by rw [hgcd1, one_mul, Multiset.card_cons] at *; clear * - hrh hc'_card hfd hc'_sum; omega)
          rcases torus_T4_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
          have hr0 : HasR1 (d - 4) (f - 4) ((w - 4) ::ₘ br) c' :=
            hasR1_cast rfl (by rw [Multiset.card_cons] at hrh ⊢; clear * - hrh hc'_card; omega)
              (hasR1_of_multiTree hmt)
          have hgl := hasR1_glue_torus_gen (d := d - 4) (f := f - 4)
            (by clear * - hrh hb2 hcs hk_eq; omega)
            (by clear * - hfd hrh hb2 hcs hk_eq; omega) hr0 u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
          have hres := hasR1_cast (d' := d) (f' := f) (by omega) (by clear * - hrh hb2 hcs hk_eq; omega) hgl
          have hrep2 : Multiset.replicate 2 2 = ({2, 2} : Multiset ℕ) := rfl
          rw [show w - 4 + 4 = w by omega, add_zero, add_comm c', ← hrep2, ← hc'_eq] at hres
          exact hres
        · push Not at h5
          have hble4 : ∀ x ∈ b, x ≤ 4 := fun x hx => by have := h5 x hx; omega
          have hb_cs := multiset_card_sum_1234_u hbpos hble4
          have hbal : 2 * b.count 4 + b.count 3 = b.count 1 + 2 * (d - f) + 2 + c.count 1 := by
            clear * - hb_cs hbsum hcs hcsum hk_eq; omega
          -- Case 2: b.count 3 >= 3 -> T8
          by_cases hb3 : 3 ≤ b.count 3
          · rcases multiset_sub_replicate (m := b) (v := 3) (k := 3) hb3 with ⟨br, hbr_eq⟩
            have hk4 : 4 ≤ c.count 2 := by
              have : 3 ≤ b.card := by clear * - hb_cs hb3; omega
              clear * - hk_eq this; omega
            rcases multiset_sub_replicate (m := c) (v := 2) (k := 4) hk4 with ⟨c', hc'_eq⟩
            have hbr_card : br.card + 3 = b.card := by
              have := congrArg Multiset.card hbr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
            have hbr_sum : br.sum + 9 = d := by
              have := congrArg Multiset.sum hbr_eq; rw [hbsum] at this
              simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
            have hc'_card : c'.card + 4 = c.card := by
              have := congrArg Multiset.card hc'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
            have hc'_sum : c'.sum + 8 = d := by
              have := congrArg Multiset.sum hc'_eq; rw [hcsum] at this
              simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
            have hc'_ne : c' ≠ 0 := by intro h0; subst h0; simp at hc'_sum; omega
            have hc'_c1 : 1 ≤ c'.card := Multiset.card_pos.mpr hc'_ne
            have hgcd1 : ((1 ::ₘ br) + c').gcd = 1 :=
              multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 br)))
            have hmt := universal_multiTree ((1 ::ₘ br).card + c'.card) (d := d - 8) rfl
              (by simp) hc'_ne
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (hbr_eq ▸ Multiset.mem_add.mpr (Or.inr hx'))))
              (fun y hy => (hc12 y (hc'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
              (by rw [Multiset.sum_cons]; omega) (by omega)
              (by rw [hgcd1, one_mul, Multiset.card_cons]; clear * - hrh hbr_card hc'_card hfd hbr_sum; omega)
            rcases torus_T8_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
            have hr0 : HasR1 (d - 8) (f - 8) (1 ::ₘ br) c' :=
              hasR1_cast rfl (by rw [Multiset.card_cons]; clear * - hrh hbr_card hc'_card; omega)
                (hasR1_of_multiTree hmt)
            have hgl := hasR1_glue_torus_gen (d := d - 8) (f := f - 8)
              (by clear * - hrh hbr_card hc'_card hc'_c1; omega)
              (by clear * - hfd hrh hbr_card hc'_card hbr_sum; omega) hr0 u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
            have hres := hasR1_cast (d' := d) (f' := f) (by omega)
              (by clear * - hrh hbr_card hc'_card hc'_c1; omega) hgl
            have hrep3 : Multiset.replicate 3 3 = (3 ::ₘ ({3, 3} : Multiset ℕ)) := rfl
            have hrep4 : Multiset.replicate 4 2 = ({2, 2, 2, 2} : Multiset ℕ) := rfl
            rw [show (1 + 2) ::ₘ (br + {3, 3}) = b by rw [hbr_eq, hrep3]; simp only [← Multiset.singleton_add]; abel,
              show c' + {2, 2, 2, 2} = c by rw [add_comm, ← hrep4, ← hc'_eq]] at hres
            exact hres
          -- Case 3: b.count 4 >= 2 -> T6
          · by_cases hb4 : 2 ≤ b.count 4
            · rcases multiset_sub_replicate (m := b) (v := 4) (k := 2) hb4 with ⟨br, hbr_eq⟩
              have hk3 : 3 ≤ c.count 2 := by clear * - hk_eq hb2; omega
              rcases multiset_sub_replicate (m := c) (v := 2) (k := 3) hk3 with ⟨c', hc'_eq⟩
              have hbr_card : br.card + 2 = b.card := by
                have := congrArg Multiset.card hbr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
              have hbr_sum : br.sum + 8 = d := by
                have := congrArg Multiset.sum hbr_eq; rw [hbsum] at this
                simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
              have hc'_card : c'.card + 3 = c.card := by
                have := congrArg Multiset.card hc'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
              have hc'_sum : c'.sum + 6 = d := by
                have := congrArg Multiset.sum hc'_eq; rw [hcsum] at this
                simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
              have hodd' : ∃ u ∈ (2 ::ₘ br) + c', Odd u := by
                rcases hodd with ⟨u, hu_mem, hu_odd⟩
                rcases Multiset.mem_add.mp hu_mem with hub | huc
                · rw [hbr_eq] at hub
                  rcases Multiset.mem_add.mp hub with h4 | hub'
                  · have := (Multiset.mem_replicate.mp h4).2; rcases hu_odd with ⟨m, hm⟩; omega
                  · exact ⟨u, Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hub')), hu_odd⟩
                · rw [hc'_eq] at huc
                  rcases Multiset.mem_add.mp huc with h2 | huc'
                  · have := (Multiset.mem_replicate.mp h2).2; rcases hu_odd with ⟨m, hm⟩; omega
                  · exact ⟨u, Multiset.mem_add.mpr (Or.inr huc'), hu_odd⟩
              have hgcd1 : ((2 ::ₘ br) + c').gcd = 1 := by
                rcases hodd' with ⟨u, hu_m, hu_o⟩
                exact multiset_gcd_eq_one_of_mem_two_odd
                  (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 2 br))) hu_m hu_o
              have hc'_ne : c' ≠ 0 := by intro h0; subst h0; simp at hc'_sum; omega
              have hc'_c1 : 1 ≤ c'.card := Multiset.card_pos.mpr hc'_ne
              have hmt := universal_multiTree ((2 ::ₘ br).card + c'.card) (d := d - 6) rfl
                (by simp) hc'_ne
                (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (hbr_eq ▸ Multiset.mem_add.mpr (Or.inr hx'))))
                (fun y hy => (hc12 y (hc'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
                (by rw [Multiset.sum_cons]; omega) (by omega)
                (by rw [hgcd1, one_mul, Multiset.card_cons]; clear * - hrh hbr_card hc'_card hfd hbr_sum; omega)
              rcases torus_T6_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
              have hr0 : HasR1 (d - 6) (f - 6) (2 ::ₘ br) c' :=
                hasR1_cast rfl (by rw [Multiset.card_cons]; clear * - hrh hbr_card hc'_card; omega)
                  (hasR1_of_multiTree hmt)
              have hgl := hasR1_glue_torus_gen (d := d - 6) (f := f - 6)
                (by clear * - hrh hbr_card hc'_card hc'_c1; omega)
                (by clear * - hfd hrh hbr_card hc'_card hbr_sum; omega) hr0 u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
              have hres := hasR1_cast (d' := d) (f' := f) (by omega)
                (by clear * - hrh hbr_card hc'_card hc'_c1; omega) hgl
              have hrep2_4 : Multiset.replicate 2 4 = (4 ::ₘ ({4} : Multiset ℕ)) := rfl
              have hrep3_2 : Multiset.replicate 3 2 = ({2, 2, 2} : Multiset ℕ) := rfl
              rw [show (2 + 2) ::ₘ (br + {4}) = b by rw [hbr_eq, hrep2_4]; simp only [← Multiset.singleton_add]; abel,
                show c' + {2, 2, 2} = c by rw [add_comm, ← hrep3_2, ← hc'_eq]] at hres
              exact hres
            -- Case 4: b4 <= 1, b3 <= 2 => 2*b4 + b3 <= 4
            · by_cases hs : f < d
              · have hs1 : d - f = 1 := by clear * - hbal hb3 hb4 hs; omega
                have hb4_1 : b.count 4 = 1 := by clear * - hbal hb3 hb4 hs; omega
                have h4b : 4 ∈ b := Multiset.count_pos.mp (by omega)
                have h2c : 2 ∈ c := Multiset.count_pos.mp (by clear * - hk_eq hb2; omega)
                obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem h4b
                obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h2c
                have hprev := ih (d - 2) (by rw [Multiset.sum_cons] at hbsum; omega)
                  (f := f - 1) (b := 2 ::ₘ br) (c := cr)
                  (by clear * - hrh hb2 hc2; omega) (by omega) (by simp)
                  (by rw [Multiset.card_cons] at hc2; omega)
                  (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
                  (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
                  (by rw [Multiset.sum_cons] at hbsum ⊢; omega)
                  (by rw [Multiset.sum_cons] at hcsum; omega)
                  (by simp only [Multiset.card_cons] at hrh ⊢; omega)
                have hres := hasR1_lift_opWA (d := d - 2) (f := f - 1) (by clear * - hrh hb2 hc2; omega) (by omega) hprev
                exact hasR1_cast (by rw [Multiset.sum_cons] at hbsum; omega) (by clear * - hrh hb2 hc2; omega) hres
              · have hfd_eq : f = d := by omega
                subst f
                -- Peel 2 in b via subdiv_z2_add_y2
                by_cases h2b : 2 ∈ b
                · have h2c : 2 ∈ c := Multiset.count_pos.mp (by clear * - hk_eq hb2; omega)
                  obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem h2b
                  obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h2c
                  have hprev := ih (d - 2) (by rw [Multiset.sum_cons] at hbsum; omega)
                    (f := d - 2) (b := br) (c := cr)
                    (by clear * - hrh hb2 hc2; omega) le_rfl
                    (by rw [Multiset.card_cons] at hb2; omega) (by rw [Multiset.card_cons] at hc2; omega)
                    (fun x hx => hbpos x (Multiset.mem_cons_of_mem hx))
                    (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
                    (by rw [Multiset.sum_cons] at hbsum; omega)
                    (by rw [Multiset.sum_cons] at hcsum; omega)
                    (by rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega)
                  have h2c' : 2 ∈ cr := Multiset.count_pos.mp (by
                    have := Multiset.count_cons_self 2 cr
                    clear * - hk_eq hb2 this; omega)
                  obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h2c'
                  rcases hasR1Edge_subdiv_z2_create22 hprev with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
                  exact hasR1_cast (by rw [Multiset.sum_cons] at hbsum; omega)
                    (by rw [Multiset.sum_cons] at hbsum; omega) ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
                -- Peel 1 in b via lift_opB (2 -> 1 in c)
                · by_cases h1b : 1 ∈ b
                  · have h2c : 2 ∈ c := Multiset.count_pos.mp (by clear * - hk_eq hb2; omega)
                    obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem h1b
                    obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h2c
                    have hprev := ih (d - 1) (by rw [Multiset.sum_cons] at hbsum; omega)
                      (f := d - 1) (b := br) (c := 1 ::ₘ cr)
                      (by clear * - hrh hb2 hc2; omega) le_rfl
                      (by rw [Multiset.card_cons] at hb2; omega) (by simp)
                      (fun x hx => hbpos x (Multiset.mem_cons_of_mem hx))
                      (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hc12 y (Multiset.mem_cons_of_mem hy')))
                      (by rw [Multiset.sum_cons] at hbsum; omega)
                      (by rw [Multiset.sum_cons] at hcsum ⊢; omega)
                      (by simp only [Multiset.card_cons] at hrh ⊢; omega)
                    rcases hasR1_lift_opB (d := d - 1) (f := d - 1) (by clear * - hrh hb2 hc2; omega) le_rfl hprev with
                      ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
                    exact hasR1_cast (by rw [Multiset.sum_cons] at hbsum; omega)
                      (by rw [Multiset.sum_cons] at hbsum; omega) ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
                  -- Peel 1 in c via lift_opW (4 -> 3 in b, or if b4=0 then b=(3,3), c=(2,2,2))
                  · by_cases h1c : 1 ∈ c
                    · have hb4_1 : b.count 4 = 1 := by
                        have h1z : b.count 1 = 0 := Multiset.count_eq_zero.mpr h1b
                        have hc1_pos : 1 ≤ c.count 1 := Multiset.count_pos.mpr h1c
                        clear * - hbal hb3 hb4 h1z hc1_pos; omega
                      have h4b : 4 ∈ b := Multiset.count_pos.mp (by omega)
                      obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem h4b
                      obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h1c
                      have hprev := ih (d - 1) (by rw [Multiset.sum_cons] at hbsum; omega)
                        (f := d - 1) (b := 3 ::ₘ br) (c := cr)
                        (by clear * - hrh hb2 hc2; omega) le_rfl
                        (by simp) (by rw [Multiset.card_cons] at hc2; omega)
                        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
                        (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
                        (by rw [Multiset.sum_cons] at hbsum ⊢; omega)
                        (by rw [Multiset.sum_cons] at hcsum; omega)
                        (by simp only [Multiset.card_cons] at hrh ⊢; omega)
                      rcases hasR1Edge_symm (hasR1_lift_opB (d := d - 1) (f := d - 1) (by clear * - hrh hb2 hc2; omega) le_rfl (hasR1_symm hprev)) with
                        ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
                      exact hasR1_cast (by rw [Multiset.sum_cons] at hbsum; omega)
                        (by rw [Multiset.sum_cons] at hbsum; omega) ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
                    -- Remaining: b1=0, b2=0, c1=0, b4<=1, b3<=2, 2*b4+b3=2 => b={3,3}, c={2,2,2}!
                    · have h1z : b.count 1 = 0 := Multiset.count_eq_zero.mpr h1b
                      have h2z : b.count 2 = 0 := Multiset.count_eq_zero.mpr h2b
                      have hc1z : c.count 1 = 0 := Multiset.count_eq_zero.mpr h1c
                      have hb3_2 : b.count 3 = 2 := by clear * - hbal hb_cs hb2 h1z h2z hc1z hb3 hb4; omega
                      have hb4_0 : b.count 4 = 0 := by clear * - hbal h1z hc1z hb3_2; omega
                      have hd6 : d = 6 := by clear * - hb_cs hbsum h1z h2z hb3_2 hb4_0; omega
                      have hb_eq : b = {3, 3} := by
                        have hall : ∀ x ∈ b, x = 3 := fun x hx => by
                          have h1 := hbpos x hx; have h4 := hble4 x hx
                          have hn1 : x ≠ 1 := fun h => h1b (h ▸ hx)
                          have hn2 : x ≠ 2 := fun h => h2b (h ▸ hx)
                          have hn4 : x ≠ 4 := fun h => by
                            have := Multiset.count_pos.mpr (h ▸ hx); omega
                          omega
                        rw [multiset_eq_replicate_of_all_eq hall, show b.card = 2 by clear * - hb_cs h1z h2z hb3_2 hb4_0; omega]; rfl
                      have hc_eq : c = {2, 2, 2} := by
                        have hall : ∀ y ∈ c, y = 2 := fun y hy => by
                          have := hc12 y hy
                          have hn1 : y ≠ 1 := fun h => h1c (h ▸ hy); omega
                        rw [multiset_eq_replicate_of_all_eq hall, show c.card = 3 by clear * - hcs hcsum hc1z hd6; omega]; rfl
                      rcases hasR1Edge_symm hasR1Edge_T6_33 with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
                      exact hasR1_cast hd6.symm hd6.symm ⟨x, y, z, hxyz, htr, hfx, hb_eq.symm ▸ hfy, hc_eq.symm ▸ hfz⟩
      -- Case B: ALL elements of b + c are EVEN (c = 2^k)!
      · push Not at hodd
        have hb_even : ∀ x ∈ b, Even x := fun x hx =>
          Nat.not_odd_iff_even.mp (hodd x (Multiset.mem_add.mpr (Or.inl hx)))
        have hc_eq2 : ∀ y ∈ c, y = 2 := fun y hy => by
          have hev := Nat.not_odd_iff_even.mp (hodd y (Multiset.mem_add.mpr (Or.inr hy)))
          have := hc12 y hy; rcases hev with ⟨m, hm⟩; omega
        have hb_ge2 : ∀ x ∈ b, 2 ≤ x := fun x hx => by
          have := hbpos x hx; rcases hb_even x hx with ⟨m, hm⟩; omega
        have h4b : ∃ w ∈ b, 4 ≤ w := by
          by_contra hno; push Not at hno
          have h2b : ∀ x ∈ b, x = 2 := fun x hx => by
            have := hb_ge2 x hx; have := hno x hx; rcases hb_even x hx with ⟨m, hm⟩; omega
          have hbs : b.sum = 2 * b.card := by
            rw [multiset_eq_replicate_of_all_eq h2b]; simp [mul_comm]
          have hcs2 : c.sum = 2 * c.card := by
            rw [multiset_eq_replicate_of_all_eq hc_eq2]; simp [mul_comm]
          clear * - hbs hcs2 hbsum hcsum hfd hrh; omega
        rcases h4b with ⟨w, hw_mem, hw4⟩
        obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem hw_mem
        have h2c : 2 ∈ c := by
          have hc_ne : c ≠ 0 := Multiset.card_pos.mp (by omega)
          rcases Multiset.exists_mem_of_ne_zero hc_ne with ⟨y, hy⟩
          exact hc_eq2 y hy ▸ hy
        obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h2c
        by_cases hs : f < d
        · have hprev := ih (d - 2) (by rw [Multiset.sum_cons] at hbsum; omega)
            (f := f - 1) (b := (w - 2) ::ₘ br) (c := cr)
            (by clear * - hrh hb2 hc2; omega) (by omega) (by simp) (by rw [Multiset.card_cons] at hc2; omega)
            (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
            (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
            (by rw [Multiset.sum_cons] at hbsum ⊢; omega)
            (by rw [Multiset.sum_cons] at hcsum; omega)
            (by simp only [Multiset.card_cons] at hrh ⊢; omega)
          have hres := hasR1_lift_opWA (d := d - 2) (f := f - 1) (by clear * - hrh hb2 hc2; omega) (by omega) hprev
          have hres' : HasR1 d f ((w - 2 + 2) ::ₘ br) (2 ::ₘ cr) :=
            hasR1_cast (by rw [Multiset.sum_cons] at hbsum; omega) (by clear * - hrh hb2 hc2; omega) hres
          rwa [show w - 2 + 2 = w by omega] at hres'
        · have hfd_eq : f = d := by omega
          subst f
          -- s = 0, all even, c = 2^k => w = 4 and br = 2^r -> T6 + subdiv_z2_add_y2!
          have h2br : 2 ∈ br := by
            by_contra hn2
            have hge4 : ∀ x ∈ br, 4 ≤ x := fun x hx => by
              have := hb_ge2 x (Multiset.mem_cons_of_mem hx)
              have hev := hb_even x (Multiset.mem_cons_of_mem hx)
              have hne : x ≠ 2 := fun h => hn2 (h ▸ hx)
              rcases hev with ⟨m, hm⟩; omega
            have hbrs := multiset_sum_ge_mul_card hge4
            have hcs2 : (2 ::ₘ cr).sum = 2 * (2 ::ₘ cr).card := by
              rw [multiset_eq_replicate_of_all_eq hc_eq2]; simp; omega
            rw [Multiset.sum_cons] at hbsum
            rw [Multiset.card_cons] at hrh hb2
            clear * - hbrs hbsum hcs2 hcsum hrh hb2 hw4; omega
          obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h2br
          have h2cr : 2 ∈ cr := by
            have hcr_ne : cr ≠ 0 := Multiset.card_pos.mp (by rw [Multiset.card_cons] at hc2; omega)
            rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨y, hy⟩
            exact hc_eq2 y (Multiset.mem_cons_of_mem hy) ▸ hy
          obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h2cr
          have hprev := ih (d - 2) (by rw [Multiset.sum_cons, Multiset.sum_cons] at hbsum; omega)
            (f := d - 2) (b := w ::ₘ br') (c := 2 ::ₘ cr')
            (by clear * - hrh hb2 hc2; omega) le_rfl (by simp) (by simp)
            (fun x hx => by
              rcases Multiset.mem_cons.mp hx with rfl | hx'
              · omega
              · exact hbpos x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx')))
            (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
            (by simp only [Multiset.sum_cons] at hbsum ⊢; omega)
            (by simp only [Multiset.sum_cons] at hcsum ⊢; omega)
            (by simp only [Multiset.card_cons] at hrh ⊢; omega)
          rcases hasR1Edge_subdiv_z2_create22 hprev with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
          exact hasR1_cast (by rw [Multiset.sum_cons, Multiset.sum_cons] at hbsum; omega)
            (by rw [Multiset.sum_cons, Multiset.sum_cons] at hbsum; omega)
            ⟨x, y, z, hxyz, htr, hfx, by rw [hfy, Multiset.cons_swap], hfz⟩

/-- Universal Plain `HasR1` Theorem: every higher-genus (`h ≥ 1`) single-non-digon profile
    `(d, f, b, c)` with `2 ≤ f ≤ d`, `b ≠ 0`, `c ≠ 0`, `|b| + |c| + 2h = f + 1` is realizable
    (unconditionally for ALL `s ≥ 0` and ALL `gcd ≥ 1`). -/
private lemma hasR1_universal (h : ℕ) :
    ∀ {d f : ℕ} {b c : Multiset ℕ},
    1 ≤ h → 2 ≤ f → f ≤ d → b ≠ 0 → c ≠ 0 →
    (∀ x ∈ b, 1 ≤ x) → (∀ y ∈ c, 1 ≤ y) →
    b.sum = d → c.sum = d →
    b.card + c.card + 2 * h = f + 1 → HasR1 d f b c := by
  induction h with
  | zero => intro _ _ _ _ hh; omega
  | succ h ih =>
    intro d f b c _ hf2 hfd hb0 hc0 hbpos hcpos hbsum hcsum hrh
    by_cases hstar : b.card = 1 ∨ c.card = 1
    · rcases hstar with hb1 | hc1
      · rcases Multiset.card_eq_one.mp hb1 with ⟨w, rfl⟩
        have hwd : w = d := by simpa using hbsum
        subst hwd
        exact hasR1_star_left (h + 1) (by omega) hfd hc0 hcpos hcsum (by simpa using hrh)
      · rcases Multiset.card_eq_one.mp hc1 with ⟨v, rfl⟩
        have hvd : v = d := by simpa using hcsum
        subst hvd
        exact hasR1_symm (hasR1_star_left (h + 1) (by omega) hfd hb0 hbpos hbsum (by simpa [add_comm] using hrh))
    · have hb2 : 2 ≤ b.card := by have := Multiset.card_pos.mpr hb0; omega
      have hc2 : 2 ≤ c.card := by have := Multiset.card_pos.mpr hc0; omega
      by_cases hh0 : h = 0
      · subst hh0
        by_cases hge3 : (∃ w ∈ b, 3 ≤ w) ∧ (∃ v ∈ c, 3 ≤ v)
        · -- h = 1, max(b) >= 3 and max(c) >= 3
          by_cases heven : 2 ∣ (b + c).gcd
          · rcases hge3 with ⟨⟨w, hw_m, hw3⟩, ⟨v, hv_m, hv3⟩⟩
            obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem hw_m
            obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem hv_m
            have h2dvd : ∀ x ∈ (w ::ₘ br) + (v ::ₘ cr), 2 ∣ x := fun x hx =>
              heven.trans (Multiset.gcd_dvd hx)
            have hw4 : 4 ≤ w := by
              rcases h2dvd w (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) with ⟨m, hm⟩; omega
            have hv4 : 4 ≤ v := by
              rcases h2dvd v (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))) with ⟨m, hm⟩; omega
            have hs1 : f < d := by
              have hge2 : ∀ x ∈ br + cr, 2 ≤ x := fun x hx => by
                have hx' : x ∈ (w ::ₘ br) + (v ::ₘ cr) := by
                  rcases Multiset.mem_add.mp hx with h | h
                  · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
                  · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h))
                rcases h2dvd x hx' with ⟨m, hm⟩
                have hpos : 1 ≤ x := by
                  rcases Multiset.mem_add.mp hx' with h | h
                  · exact hbpos x h
                  · exact hcpos x h
                omega
              have htot := multiset_sum_ge_mul_card hge2
              rw [Multiset.sum_add, Multiset.card_add] at htot
              rw [Multiset.sum_cons] at hbsum hcsum
              rw [Multiset.card_cons, Multiset.card_cons] at hrh
              omega
            set B0 := (w - 3) ::ₘ br
            set C0 := (v - 3) ::ₘ cr
            set g0 := (B0 + C0).gcd
            have hg0_odd : Odd g0 := by
              have hdvd : g0 ∣ w - 3 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
              have hw_odd : Odd (w - 3) := by
                rcases h2dvd w (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) with ⟨m, hm⟩
                exact ⟨m - 2, by omega⟩
              exact Odd.of_dvd_nat hw_odd hdvd
            have hg0_le : g0 * (B0.card + C0.card - 1) ≤ d - 3 := by
              have hcop2 : Nat.Coprime 2 g0 := by
                rcases hg0_odd with ⟨m, hm⟩; rw [hm, Nat.coprime_two_left]; exact ⟨m, rfl⟩
              have hrest_ge : ∀ x ∈ br + cr, 2 * g0 ≤ x := fun x hx => by
                have h2x : 2 ∣ x := h2dvd x (by
                  rcases Multiset.mem_add.mp hx with h | h
                  · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
                  · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h)))
                have hgx : g0 ∣ x := Multiset.gcd_dvd (by
                  rcases Multiset.mem_add.mp hx with h | h
                  · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
                  · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h)))
                have hxpos : 0 < x := by
                  rcases Multiset.mem_add.mp hx with h | h
                  · exact hbpos x (Multiset.mem_cons_of_mem h)
                  · exact hcpos x (Multiset.mem_cons_of_mem h)
                exact dvd_le_of_pos hxpos (hcop2.mul_dvd_of_dvd_of_dvd h2x hgx)
              have hsum_rc := multiset_sum_ge_mul_card hrest_ge
              have hw_ge : g0 ≤ w - 3 := dvd_le_of_pos (by omega)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
              have hv_ge : g0 ≤ v - 3 := dvd_le_of_pos (by omega)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
              have hw_ge' : g0 + 3 ≤ w := by omega
              have hv_ge' : g0 + 3 ≤ v := by omega
              rw [Multiset.sum_add] at hsum_rc
              rw [Multiset.sum_cons] at hbsum hcsum
              simp only [B0, C0, Multiset.card_cons, Multiset.card_add] at hsum_rc ⊢
              have hle2 : 2 * (g0 * (br.card + cr.card + 1) + 3) ≤ 2 * d := by
                nlinarith only [hsum_rc, hw_ge', hv_ge', hbsum, hcsum]
              rw [show br.card + 1 + (cr.card + 1) - 1 = br.card + cr.card + 1 by omega]
              omega
            have hmt := universal_multiTree (B0.card + C0.card) (d := d - 3) rfl
              (by simp [B0]) (by simp [C0])
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
              (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcpos y (Multiset.mem_cons_of_mem hy')))
              (by simp [B0]; rw [Multiset.sum_cons] at hbsum; omega)
              (by simp [C0]; rw [Multiset.sum_cons] at hcsum; omega) hg0_le
            have hr0 : HasR1 (d - 3) (f - 2) B0 C0 :=
              hasR1_cast rfl (by simp only [B0, C0, Multiset.card_cons] at *; omega) (hasR1_of_multiTree hmt)
            have h1 := hasR1_lift_handle_2_gen (d := d - 3) (f := f - 2) (by omega) (by omega) hr0
            have h2 := hasR1Edge_lift_opA_iter 1 (d := d - 3 + 2) (f := f - 2 + 2) (by omega) h1
            rcases h2 with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
            exact hasR1_cast (by omega) (by omega)
              ⟨x, y, z, hxyz, htr, hfx, by rwa [show w - 3 + 2 + 1 = w by omega] at hfy,
                by rwa [show v - 3 + 2 + 1 = v by omega] at hfz⟩
          · -- Not all even: WLOG b has an odd element!
            have hodd_ex : (∃ u ∈ b, Odd u) ∨ (∃ u ∈ c, Odd u) := by
              by_contra hno; push Not at hno
              apply heven
              rw [Multiset.dvd_gcd]
              intro x hx
              rcases Multiset.mem_add.mp hx with h | h
              · rcases Nat.not_odd_iff_even.mp (hno.1 x h) with ⟨m, rfl⟩; exact ⟨m, by omega⟩
              · rcases Nat.not_odd_iff_even.mp (hno.2 x h) with ⟨m, rfl⟩; exact ⟨m, by omega⟩
            have hside : ∀ (X Y : Multiset ℕ), 2 ≤ X.card → 2 ≤ Y.card →
                (∀ x ∈ X, 1 ≤ x) → (∀ y ∈ Y, 1 ≤ y) → X.sum = d → Y.sum = d →
                X.card + Y.card + 2 = f + 1 →
                (∃ w ∈ X, 3 ≤ w) → (∃ v ∈ Y, 3 ≤ v) → (∃ u ∈ X, Odd u) →
                HasR1 d f X Y := by
              intro X Y hX2 hY2 hXp hYp hXs hYs hrhXY ⟨wX, hwX_m, hwX3⟩ ⟨vY, hvY_m, hvY3⟩ ⟨u, hu_m, hu_odd⟩
              obtain ⟨Yr, rfl⟩ := Multiset.exists_cons_of_mem hvY_m
              set Y0 := (vY - 2) ::ₘ Yr
              have hlift_from : ∀ (w0 : ℕ) (Xr : Multiset ℕ), X = w0 ::ₘ Xr → 3 ≤ w0 →
                  (((w0 - 2) ::ₘ Xr) + Y0).gcd * (X.card + (vY ::ₘ Yr).card - 1) ≤ d - 2 →
                  HasR1 d f X (vY ::ₘ Yr) := by
                intro w0 Xr hXeq hw03 hgd
                have hmt := universal_multiTree (((w0 - 2) ::ₘ Xr).card + Y0.card) (d := d - 2) rfl
                  (by simp) (by simp [Y0])
                  (fun x hx => by
                    rcases Multiset.mem_cons.mp hx with rfl | hx'; · omega
                    · exact hXp x (hXeq ▸ Multiset.mem_cons_of_mem hx'))
                  (fun y hy => by
                    rcases Multiset.mem_cons.mp hy with rfl | hy'; · omega
                    · exact hYp y (Multiset.mem_cons_of_mem hy'))
                  (by rw [hXeq, Multiset.sum_cons] at hXs; simp; omega)
                  (by rw [Multiset.sum_cons] at hYs; simp [Y0]; omega)
                  (by simpa [hXeq, Y0] using hgd)
                have hr0 : HasR1 (d - 2) (f - 2) ((w0 - 2) ::ₘ Xr) Y0 :=
                  hasR1_cast rfl (by simp only [Y0, Multiset.card_cons] at *; rw [hXeq, Multiset.card_cons] at hrhXY; omega)
                    (hasR1_of_multiTree hmt)
                rcases hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2) (by omega) (by omega) hr0 with
                  ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
                have hd2 : d - 2 + 2 = d := by rw [Multiset.sum_cons] at hYs; omega
                have hf2' : f - 2 + 2 = f := by omega
                rw [show w0 - 2 + 2 = w0 by omega, ← hXeq] at hfy
                rw [show vY - 2 + 2 = vY by omega] at hfz
                exact hasR1_cast hd2 hf2' ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
              by_cases h1X : 1 ∈ X
              · obtain ⟨Xr, hXeq⟩ := Multiset.exists_cons_of_mem hwX_m
                have h1Xr : 1 ∈ Xr := by
                  rw [hXeq] at h1X
                  exact (Multiset.mem_cons.mp h1X).elim (fun h => by omega) (fun h => h)
                have hg1 : (((wX - 2) ::ₘ Xr) + Y0).gcd = 1 :=
                  multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1Xr)))
                exact hlift_from wX Xr hXeq hwX3 (by rw [hg1, one_mul]; omega)
              · by_cases h2X : 2 ∈ X
                · obtain ⟨Xr, hXeq⟩ := Multiset.exists_cons_of_mem hwX_m
                  have h2Xr : 2 ∈ Xr := by
                    rw [hXeq] at h2X
                    exact (Multiset.mem_cons.mp h2X).elim (fun h => by omega) (fun h => h)
                  have hodd_X0 : ∃ z ∈ (wX - 2) ::ₘ Xr, Odd z := by
                    rw [hXeq] at hu_m
                    rcases Multiset.mem_cons.mp hu_m with huw | hu'
                    · rw [huw] at hu_odd
                      exact ⟨wX - 2, Multiset.mem_cons_self _ _, by rcases hu_odd with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩⟩
                    · exact ⟨u, Multiset.mem_cons_of_mem hu', hu_odd⟩
                  rcases hodd_X0 with ⟨z0, hz0_m, hz0_o⟩
                  have hg1 : (((wX - 2) ::ₘ Xr) + Y0).gcd = 1 :=
                    multiset_gcd_eq_one_of_mem_two_odd
                      (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h2Xr)))
                      (Multiset.mem_add.mpr (Or.inl hz0_m)) hz0_o
                  exact hlift_from wX Xr hXeq hwX3 (by rw [hg1, one_mul]; omega)
                · have hX3 : ∀ x ∈ X, 3 ≤ x := fun x hx => by
                    have := hXp x hx; have hn1 : x ≠ 1 := fun h => h1X (h ▸ hx)
                    have hn2 : x ≠ 2 := fun h => h2X (h ▸ hx); omega
                  obtain ⟨Xr, hXeq⟩ := Multiset.exists_cons_of_mem hu_m
                  have hu3 : 3 ≤ u := hX3 u hu_m
                  by_cases hu_eq3 : u = 3
                  · have hg1 : (((u - 2) ::ₘ Xr) + Y0).gcd = 1 :=
                      multiset_gcd_eq_one_of_mem_one (by rw [hu_eq3]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 Xr)))
                    exact hlift_from u Xr hXeq hu3 (by rw [hg1, one_mul]; omega)
                  · have hXr_ne : Xr ≠ 0 := Multiset.card_pos.mp (by rw [hXeq, Multiset.card_cons] at hX2; omega)
                    rcases Multiset.exists_mem_of_ne_zero hXr_ne with ⟨w2, hw2_m⟩
                    have hw2_3 : 3 ≤ w2 := hX3 w2 (hXeq ▸ Multiset.mem_cons_of_mem hw2_m)
                    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hw2_m
                    set g1 := (((u - 2) ::ₘ w2 ::ₘ R) + Y0).gcd
                    set g2 := (((w2 - 2) ::ₘ u ::ₘ R) + Y0).gcd
                    have hcop : Nat.Coprime g1 g2 := by
                      rw [Nat.coprime_iff_gcd_eq_one]
                      set k := Nat.gcd g1 g2
                      have hk1 : k ∣ g1 := Nat.gcd_dvd_left g1 g2
                      have hk2 : k ∣ g2 := Nat.gcd_dvd_right g1 g2
                      have hku1 : k ∣ u - 2 := hk1.trans (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                      have hku2 : k ∣ u := hk2.trans (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))))
                      have hk2_dvd : k ∣ 2 := by rw [show 2 = u - (u - 2) by omega]; exact Nat.dvd_sub hku2 hku1
                      have hk_odd : Odd k := Odd.of_dvd_nat hu_odd hku2
                      have hk_le : k ≤ 2 := Nat.le_of_dvd (by decide) hk2_dvd
                      rcases hk_odd with ⟨m, hm⟩; omega
                    by_cases hg1_1 : g1 = 1
                    · exact hlift_from u (w2 ::ₘ R) hXeq hu3 (by change g1 * _ ≤ _; rw [hg1_1, one_mul]; omega)
                    · by_cases hg2_1 : g2 = 1
                      · exact hlift_from w2 (u ::ₘ R) (by rw [hXeq, Multiset.cons_swap]) hw2_3
                          (by change g2 * _ ≤ _; rw [hg2_1, one_mul]; omega)
                      · have hg1_odd : Odd g1 := Odd.of_dvd_nat (by rcases hu_odd with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩)
                          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                        have hg2_odd : Odd g2 := Odd.of_dvd_nat hu_odd
                          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))))
                        have hg1_3 : 3 ≤ g1 := by rcases hg1_odd with ⟨m, hm⟩; omega
                        have hg2_3 : 3 ≤ g2 := by rcases hg2_odd with ⟨m, hm⟩; omega
                        have hRY_ge : ∀ x ∈ R + Y0, g1 * g2 ≤ x := fun x hx => by
                          have h1 : g1 ∣ x := Multiset.gcd_dvd (by
                            rcases Multiset.mem_add.mp hx with h | h
                            · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h)))
                            · exact Multiset.mem_add.mpr (Or.inr h))
                          have h2 : g2 ∣ x := Multiset.gcd_dvd (by
                            rcases Multiset.mem_add.mp hx with h | h
                            · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h)))
                            · exact Multiset.mem_add.mpr (Or.inr h))
                          have hpos : 0 < x := by
                            rcases Multiset.mem_add.mp hx with h | h
                            · exact hXp x (hXeq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h))
                            · rcases Multiset.mem_cons.mp h with rfl | hy'; · omega
                              · exact hYp x (Multiset.mem_cons_of_mem hy')
                          exact dvd_le_of_pos hpos (hcop.mul_dvd_of_dvd_of_dvd h1 h2)
                        have hsum_RY := multiset_sum_ge_mul_card hRY_ge
                        have hu1_ge : g1 ≤ u - 2 := dvd_le_of_pos (by omega)
                          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                        have hw2_ge : g1 ≤ w2 := dvd_le_of_pos (by omega)
                          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))))
                        rw [Multiset.sum_add, Multiset.card_add] at hsum_RY
                        rw [hXeq, Multiset.sum_cons, Multiset.sum_cons] at hXs
                        rw [Multiset.sum_cons] at hYs
                        have hY0s : Y0.sum + 2 = d := by simp [Y0]; omega
                        have hY0c : Y0.card = (vY ::ₘ Yr).card := by simp [Y0]
                        have hu1_ge' : g1 + 2 ≤ u := by omega
                        rw [hXeq, Multiset.card_cons, Multiset.card_cons] at hX2
                        have h3g : 3 * g1 ≤ g1 * g2 := by
                          rw [mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
                        have hsum3 : (R.card + Y0.card) * (3 * g1) ≤ R.sum + Y0.sum :=
                          le_trans (Nat.mul_le_mul_left _ h3g) hsum_RY
                        have hle2 : 2 * (g1 * (R.card + Y0.card + 1) + 2) ≤ 2 * d := by
                          nlinarith only [hsum3, hu1_ge', hw2_ge, hXs, hY0s]
                        have hgd1 : g1 * (R.card + 1 + 1 + (vY ::ₘ Yr).card - 1) ≤ d - 2 := by
                          rw [← hY0c, show R.card + 1 + 1 + Y0.card - 1 = R.card + Y0.card + 1 by omega]
                          omega
                        exact hlift_from u (w2 ::ₘ R) hXeq hu3 (by
                          change g1 * (X.card + (vY ::ₘ Yr).card - 1) ≤ d - 2
                          rw [hXeq, Multiset.card_cons, Multiset.card_cons]; exact hgd1)
            rcases hodd_ex with hodd_b | hodd_c
            · exact hside b c hb2 hc2 hbpos hcpos hbsum hcsum hrh hge3.1 hge3.2 hodd_b
            · exact hasR1_symm (hside c b hc2 hb2 hcpos hbpos hcsum hbsum (by omega) hge3.2 hge3.1 hodd_c)
        · -- One of b, c is ⊆ {1, 2}
          by_cases hc_le2 : ∀ y ∈ c, y ≤ 2
          · exact hasR1_h1_c_le2 d hf2 hfd (by omega) (by omega) hbpos
              (fun y hy => ⟨hcpos y hy, hc_le2 y hy⟩) hbsum hcsum hrh
          · have hb_le2 : ∀ x ∈ b, x ≤ 2 := by
              intro x hx; by_contra hgt
              apply hc_le2; intro y hy; by_contra hgt2
              exact hge3 ⟨⟨x, hx, by omega⟩, ⟨y, hy, by omega⟩⟩
            exact hasR1_symm (hasR1_h1_c_le2 d hf2 hfd (by omega) (by omega) hcpos
              (fun x hx => ⟨hbpos x hx, hb_le2 x hx⟩) hcsum hbsum (by omega))
      · -- h + 1 >= 2 (i.e. h >= 1)
        have hh1 : 1 ≤ h := by omega
        by_cases hge3 : (∃ w ∈ b, 3 ≤ w) ∧ (∃ v ∈ c, 3 ≤ v)
        · rcases hge3 with ⟨⟨w, hw_m, hw3⟩, ⟨v, hv_m, hv3⟩⟩
          obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem hw_m
          obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem hv_m
          have hprev := ih (d := d - 2) (f := f - 2) (b := (w - 2) ::ₘ br) (c := (v - 2) ::ₘ cr)
            hh1 (by rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega)
            (by omega) (by simp) (by simp)
            (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
            (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcpos y (Multiset.mem_cons_of_mem hy')))
            (by rw [Multiset.sum_cons] at hbsum ⊢; omega)
            (by rw [Multiset.sum_cons] at hcsum ⊢; omega)
            (by rw [Multiset.card_cons, Multiset.card_cons] at hrh ⊢; omega)
          rcases hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2) (by rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega) (by omega) hprev with
            ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
          have hd2 : d - 2 + 2 = d := by rw [Multiset.sum_cons] at hbsum; omega
          have hf2' : f - 2 + 2 = f := by rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega
          rw [show w - 2 + 2 = w by omega] at hfy
          rw [show v - 2 + 2 = v by omega] at hfz
          exact hasR1_cast hd2 hf2' ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
        · -- h >= 1, one of b, c is ⊆ {1, 2} -> T4, T8, or T6 drops h+1 -> h!
          have hdrop : ∀ (X Y : Multiset ℕ), 2 ≤ X.card → 2 ≤ Y.card →
              (∀ x ∈ X, 1 ≤ x) → (∀ y ∈ Y, 1 ≤ y ∧ y ≤ 2) → X.sum = d → Y.sum = d →
              X.card + Y.card + 2 * (h + 1) = f + 1 → HasR1 d f X Y := by
            intro X Y hX2 hY2 hXp hY12 hXs hYs hrhXY
            have hYcs := multiset_card_sum_12 (fun y hy => (hY12 y hy).1) (fun y hy => (hY12 y hy).2)
            have hk_eq : Y.count 2 = X.card + (d - f) + 2 * h + 1 := by
              clear * - hYcs hYs hfd hrhXY; omega
            by_cases h5 : ∃ w ∈ X, 5 ≤ w
            · rcases h5 with ⟨w, hw_m, hw5⟩
              obtain ⟨Xr, rfl⟩ := Multiset.exists_cons_of_mem hw_m
              have hk2 : 2 ≤ Y.count 2 := by clear * - hk_eq hX2 hh1; omega
              rcases multiset_sub_replicate (m := Y) (v := 2) (k := 2) hk2 with ⟨Y', hY'_eq⟩
              have hY'_card : Y'.card + 2 = Y.card := by
                have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
              have hY'_sum : Y'.sum + 4 = d := by
                have := congrArg Multiset.sum hY'_eq; rw [hYs] at this
                simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
              have hprev := ih (d := d - 4) (f := f - 4) (b := (w - 4) ::ₘ Xr) (c := Y')
                hh1 (by clear * - hrhXY hX2 hY'_card hk_eq hYcs hh1; omega)
                (by clear * - hfd hrhXY hX2 hY'_card hk_eq hYcs hh1; omega)
                (by simp) (Multiset.card_pos.mp (by clear * - hY'_card hk_eq hYcs hX2 hh1; omega))
                (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hXp x (Multiset.mem_cons_of_mem hx')))
                (fun y hy => (hY12 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
                (by rw [Multiset.sum_cons] at hXs ⊢; omega) (by omega)
                (by rw [Multiset.card_cons] at hrhXY ⊢; clear * - hrhXY hY'_card; omega)
              rcases torus_T4_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
              have hgl := hasR1_glue_torus_gen (d := d - 4) (f := f - 4)
                (by clear * - hrhXY hX2 hY'_card hk_eq hYcs hh1; omega)
                (by clear * - hfd hrhXY hX2 hY'_card hk_eq hYcs hh1; omega) hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
              have hres := hasR1_cast (d' := d) (f' := f) (by omega) (by clear * - hrhXY hX2 hY'_card hk_eq hYcs hh1; omega) hgl
              have hrep2 : Multiset.replicate 2 2 = ({2, 2} : Multiset ℕ) := rfl
              rw [show w - 4 + 4 = w by omega, add_zero, add_comm Y', ← hrep2, ← hY'_eq] at hres
              exact hres
            · push Not at h5
              have hXle4 : ∀ x ∈ X, x ≤ 4 := fun x hx => by have := h5 x hx; omega
              have hXcs := multiset_card_sum_1234_u hXp hXle4
              have hbal : 2 * X.count 4 + X.count 3 = X.count 1 + 2 * (d - f) + 4 * h + 2 + Y.count 1 := by
                clear * - hXcs hXs hYcs hYs hk_eq; omega
              by_cases hX3 : 3 ≤ X.count 3
              · rcases multiset_sub_replicate (m := X) (v := 3) (k := 3) hX3 with ⟨Xr, hXr_eq⟩
                have hk4 : 4 ≤ Y.count 2 := by clear * - hk_eq hX2 hh1; omega
                rcases multiset_sub_replicate (m := Y) (v := 2) (k := 4) hk4 with ⟨Y', hY'_eq⟩
                have hXr_card : Xr.card + 3 = X.card := by
                  have := congrArg Multiset.card hXr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
                have hXr_sum : Xr.sum + 9 = d := by
                  have := congrArg Multiset.sum hXr_eq; rw [hXs] at this
                  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
                have hY'_card : Y'.card + 4 = Y.card := by
                  have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
                have hY'_sum : Y'.sum + 8 = d := by
                  have := congrArg Multiset.sum hY'_eq; rw [hYs] at this
                  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
                have hprev := ih (d := d - 8) (f := f - 8) (b := 1 ::ₘ Xr) (c := Y')
                  hh1 (by clear * - hrhXY hXcs hX3 hYcs hk_eq hh1; omega)
                  (by clear * - hfd hrhXY hXcs hX3 hYcs hk_eq hh1; omega)
                  (by simp) (Multiset.card_pos.mp (by clear * - hY'_card hk_eq hYcs hXcs hX3 hh1; omega))
                  (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hXp x (hXr_eq ▸ Multiset.mem_add.mpr (Or.inr hx'))))
                  (fun y hy => (hY12 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
                  (by rw [Multiset.sum_cons]; omega) (by omega)
                  (by rw [Multiset.card_cons]; clear * - hrhXY hXr_card hY'_card; omega)
                rcases torus_T8_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
                have hgl := hasR1_glue_torus_gen (d := d - 8) (f := f - 8)
                  (by clear * - hrhXY hXcs hX3 hYcs hk_eq hh1; omega)
                  (by clear * - hfd hrhXY hXcs hX3 hYcs hk_eq hh1; omega) hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
                have hres := hasR1_cast (d' := d) (f' := f) (by omega) (by clear * - hrhXY hXcs hX3 hYcs hk_eq hh1; omega) hgl
                have hrep3 : Multiset.replicate 3 3 = (3 ::ₘ ({3, 3} : Multiset ℕ)) := rfl
                have hrep4 : Multiset.replicate 4 2 = ({2, 2, 2, 2} : Multiset ℕ) := rfl
                rw [show (1 + 2) ::ₘ (Xr + {3, 3}) = X by rw [hXr_eq, hrep3]; simp only [← Multiset.singleton_add]; abel,
                  show Y' + {2, 2, 2, 2} = Y by rw [add_comm, ← hrep4, ← hY'_eq]] at hres
                exact hres
              · have hX4 : 2 ≤ X.count 4 := by clear * - hbal hX3 hh1; omega
                rcases multiset_sub_replicate (m := X) (v := 4) (k := 2) hX4 with ⟨Xr, hXr_eq⟩
                have hk3 : 3 ≤ Y.count 2 := by clear * - hk_eq hX2 hh1; omega
                rcases multiset_sub_replicate (m := Y) (v := 2) (k := 3) hk3 with ⟨Y', hY'_eq⟩
                have hXr_card : Xr.card + 2 = X.card := by
                  have := congrArg Multiset.card hXr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
                have hXr_sum : Xr.sum + 8 = d := by
                  have := congrArg Multiset.sum hXr_eq; rw [hXs] at this
                  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
                have hY'_card : Y'.card + 3 = Y.card := by
                  have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
                have hY'_sum : Y'.sum + 6 = d := by
                  have := congrArg Multiset.sum hY'_eq; rw [hYs] at this
                  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
                have hprev := ih (d := d - 6) (f := f - 6) (b := 2 ::ₘ Xr) (c := Y')
                  hh1 (by clear * - hrhXY hX2 hYcs hk_eq hh1; omega)
                  (by clear * - hfd hrhXY hX2 hYcs hk_eq hh1; omega)
                  (by simp) (Multiset.card_pos.mp (by clear * - hY'_card hk_eq hYcs hX2 hh1; omega))
                  (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hXp x (hXr_eq ▸ Multiset.mem_add.mpr (Or.inr hx'))))
                  (fun y hy => (hY12 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
                  (by rw [Multiset.sum_cons]; omega) (by omega)
                  (by rw [Multiset.card_cons]; clear * - hrhXY hXr_card hY'_card; omega)
                rcases torus_T6_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
                have hgl := hasR1_glue_torus_gen (d := d - 6) (f := f - 6)
                  (by clear * - hrhXY hX2 hYcs hk_eq hh1; omega)
                  (by clear * - hfd hrhXY hX2 hYcs hk_eq hh1; omega) hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
                have hres := hasR1_cast (d' := d) (f' := f) (by omega) (by clear * - hrhXY hX2 hYcs hk_eq hh1; omega) hgl
                have hrep2_4 : Multiset.replicate 2 4 = (4 ::ₘ ({4} : Multiset ℕ)) := rfl
                have hrep3_2 : Multiset.replicate 3 2 = ({2, 2, 2} : Multiset ℕ) := rfl
                rw [show (2 + 2) ::ₘ (Xr + {4}) = X by rw [hXr_eq, hrep2_4]; simp only [← Multiset.singleton_add]; abel,
                  show Y' + {2, 2, 2} = Y by rw [add_comm, ← hrep3_2, ← hY'_eq]] at hres
                exact hres
          by_cases hc_le2 : ∀ y ∈ c, y ≤ 2
          · exact hdrop b c hb2 hc2 hbpos (fun y hy => ⟨hcpos y hy, hc_le2 y hy⟩) hbsum hcsum hrh
          · have hb_le2 : ∀ x ∈ b, x ≤ 2 := by
              intro x hx; by_contra hgt
              apply hc_le2; intro y hy; by_contra hgt2
              exact hge3 ⟨⟨x, hx, by omega⟩, ⟨y, hy, by omega⟩⟩
            exact hasR1_symm (hdrop c b hc2 hb2 hcpos (fun x hx => ⟨hbpos x hx, hb_le2 x hx⟩) hcsum hbsum (by omega))

/-- Torus drop helper for `hasR1Edge_23_s0` when `h ≥ 2`, `X ≥ 3`, and `Y` is all `2`s. -/
private lemma hasR1Edge_23_s0_torus_drop {d h w0 v0 : ℕ} {X Y : Multiset ℕ}
    (hh2 : 2 ≤ h) (hw2 : 2 ≤ w0) (hwv : w0 + v0 = 5)
    (hX3 : ∀ x ∈ X, 3 ≤ x) (hY2 : ∀ y ∈ Y, y = 2)
    (hXs : w0 + X.sum = d) (hYs : v0 + Y.sum = d)
    (hrhXY : X.card + Y.card + 2 * h + 1 = d)
    (ihXY : ∀ {d' h' : ℕ} {X' Y' : Multiset ℕ}, d' < d → 1 ≤ h' →
      (∀ x ∈ X', 1 ≤ x) → (∀ y ∈ Y', 1 ≤ y) →
      w0 + X'.sum = d' → v0 + Y'.sum = d' →
      (w0 ::ₘ X').card + (v0 ::ₘ Y').card + 2 * h' = d' + 1 →
      HasR1Edge d' d' (w0 ::ₘ X') (v0 ::ₘ Y') w0 v0) :
    HasR1Edge d d (w0 ::ₘ X) (v0 ::ₘ Y) w0 v0 := by
  have hYs_eq : Y.sum = 2 * Y.card := by
    rw [multiset_eq_replicate_of_all_eq hY2]; simp [mul_comm]
  have hYc_eq : Y.card = X.card + 2 * h + 1 - v0 := by clear * - hYs hYs_eq hrhXY; omega
  have hYcnt2 : Y.count 2 = Y.card := by
    conv_lhs => rw [multiset_eq_replicate_of_all_eq hY2]
    exact Multiset.count_replicate_self 2 Y.card
  by_cases h5 : ∃ w' ∈ X, 5 ≤ w'
  · rcases h5 with ⟨w', hw'_m, hw'5⟩
    obtain ⟨Xr, rfl⟩ := Multiset.exists_cons_of_mem hw'_m
    have hk2 : 2 ≤ Y.count 2 := by
      rw [Multiset.card_cons] at hYc_eq; clear * - hYc_eq hYcnt2 hh2 hw2 hwv; omega
    rcases multiset_sub_replicate (m := Y) (v := 2) (k := 2) hk2 with ⟨Y', hY'_eq⟩
    have hY'_card : Y'.card + 2 = Y.card := by
      have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
    have hY'_sum : Y'.sum + 4 = Y.sum := by
      have := congrArg Multiset.sum hY'_eq; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
    have hprev := ihXY (d' := d - 4) (h' := h - 1) (X' := (w' - 4) ::ₘ Xr) (Y' := Y')
      (by rw [Multiset.sum_cons] at hXs; clear * - hXs hw'5; omega) (by clear * - hh2; omega)
      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hX3 x (Multiset.mem_cons_of_mem hx'); omega))
      (fun y hy => by have := hY2 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy)); omega)
      (by rw [Multiset.sum_cons] at hXs ⊢; clear * - hXs hw'5; omega) (by clear * - hYs hY'_sum; omega)
      (by simp only [Multiset.card_cons] at hrhXY ⊢; clear * - hrhXY hY'_card hh2; omega)
    rcases torus_T4_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
    have hgl := hasR1Edge_glue_torus_preserve (d := d - 4) (f := d - 4)
      (by rw [Multiset.sum_cons] at hXs; clear * - hXs hw'5 hw2; omega) le_rfl
      hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
    have hres := hasR1Edge_cast (d' := d) (f' := d)
      (by rw [Multiset.sum_cons] at hXs; clear * - hXs hw'5; omega)
      (by rw [Multiset.sum_cons] at hXs; clear * - hXs hw'5; omega) hgl
    have hrep2 : Multiset.replicate 2 2 = ({2, 2} : Multiset ℕ) := rfl
    rw [show w' - 4 + 4 = w' by omega, add_zero,
      show (v0 ::ₘ Y') + {2, 2} = v0 ::ₘ Y by rw [Multiset.cons_add, add_comm Y', ← hrep2, ← hY'_eq]] at hres
    exact hres
  · push Not at h5
    have hXle4 : ∀ x ∈ X, x ≤ 4 := fun x hx => by have := h5 x hx; omega
    have hXcs := multiset_card_sum_234 (fun x hx => by have := hX3 x hx; omega) hXle4
    have hX2z : X.count 2 = 0 := Multiset.count_eq_zero.mpr (fun hm => by have := hX3 2 hm; omega)
    have hbal : 2 * X.count 4 + X.count 3 = 4 * h - 3 := by
      clear * - hXcs hX2z hXs hYs hYs_eq hrhXY hwv hh2; omega
    by_cases hX3_ge : 3 ≤ X.count 3
    · rcases multiset_sub_replicate (m := X) (v := 3) (k := 3) hX3_ge with ⟨Xr, hXr_eq⟩
      have hXc3 : 3 ≤ X.card := by clear * - hXcs hX3_ge; omega
      have hk4 : 4 ≤ Y.count 2 := by clear * - hYc_eq hYcnt2 hXc3 hh2 hw2 hwv; omega
      rcases multiset_sub_replicate (m := Y) (v := 2) (k := 4) hk4 with ⟨Y', hY'_eq⟩
      have hXr_card : Xr.card + 3 = X.card := by
        have := congrArg Multiset.card hXr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
      have hXr_sum : Xr.sum + 9 = X.sum := by
        have := congrArg Multiset.sum hXr_eq; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
      have hY'_card : Y'.card + 4 = Y.card := by
        have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
      have hY'_sum : Y'.sum + 8 = Y.sum := by
        have := congrArg Multiset.sum hY'_eq; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
      have hprev := ihXY (d' := d - 8) (h' := h - 1) (X' := 1 ::ₘ Xr) (Y' := Y')
        (by clear * - hXs hXr_sum; omega) (by clear * - hh2; omega)
        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hX3 x (hXr_eq ▸ Multiset.mem_add.mpr (Or.inr hx')); omega))
        (fun y hy => by have := hY2 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy)); omega)
        (by rw [Multiset.sum_cons]; clear * - hXs hXr_sum; omega) (by clear * - hYs hY'_sum; omega)
        (by simp only [Multiset.card_cons]; clear * - hrhXY hXr_card hY'_card hh2; omega)
      rcases torus_T8_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
      have hgl := hasR1Edge_glue_torus_preserve (d := d - 8) (f := d - 8)
        (by clear * - hXs hXr_sum; omega) le_rfl hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
      have hres := hasR1Edge_cast (d' := d) (f' := d)
        (by clear * - hXs hXr_sum; omega) (by clear * - hXs hXr_sum; omega) hgl
      have hrep3 : Multiset.replicate 3 3 = (3 ::ₘ ({3, 3} : Multiset ℕ)) := rfl
      have hrep4 : Multiset.replicate 4 2 = ({2, 2, 2, 2} : Multiset ℕ) := rfl
      rw [show (1 + 2) ::ₘ (Xr + {3, 3}) = X by rw [hXr_eq, hrep3]; simp only [← Multiset.singleton_add]; abel,
        show (v0 ::ₘ Y') + {2, 2, 2, 2} = v0 ::ₘ Y by rw [Multiset.cons_add, add_comm Y', ← hrep4, ← hY'_eq]] at hres
      exact hres
    · have hX4_ge : 2 ≤ X.count 4 := by clear * - hbal hX3_ge hh2; omega
      rcases multiset_sub_replicate (m := X) (v := 4) (k := 2) hX4_ge with ⟨Xr, hXr_eq⟩
      have hXc2 : 2 ≤ X.card := by clear * - hXcs hX4_ge; omega
      have hk3 : 3 ≤ Y.count 2 := by clear * - hYc_eq hYcnt2 hXc2 hh2 hw2 hwv; omega
      rcases multiset_sub_replicate (m := Y) (v := 2) (k := 3) hk3 with ⟨Y', hY'_eq⟩
      have hXr_card : Xr.card + 2 = X.card := by
        have := congrArg Multiset.card hXr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
      have hXr_sum : Xr.sum + 8 = X.sum := by
        have := congrArg Multiset.sum hXr_eq; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
      have hY'_card : Y'.card + 3 = Y.card := by
        have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
      have hY'_sum : Y'.sum + 6 = Y.sum := by
        have := congrArg Multiset.sum hY'_eq; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
      have hprev := ihXY (d' := d - 6) (h' := h - 1) (X' := 2 ::ₘ Xr) (Y' := Y')
        (by clear * - hXs hXr_sum; omega) (by clear * - hh2; omega)
        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hX3 x (hXr_eq ▸ Multiset.mem_add.mpr (Or.inr hx')); omega))
        (fun y hy => by have := hY2 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy)); omega)
        (by rw [Multiset.sum_cons]; clear * - hXs hXr_sum; omega) (by clear * - hYs hY'_sum; omega)
        (by simp only [Multiset.card_cons]; clear * - hrhXY hXr_card hY'_card hh2; omega)
      rcases torus_T6_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
      have hgl := hasR1Edge_glue_torus_preserve (d := d - 6) (f := d - 6)
        (by clear * - hXs hXr_sum; omega) le_rfl hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
      have hres := hasR1Edge_cast (d' := d) (f' := d)
        (by clear * - hXs hXr_sum; omega) (by clear * - hXs hXr_sum; omega) hgl
      have hrep2_4 : Multiset.replicate 2 4 = (4 ::ₘ ({4} : Multiset ℕ)) := rfl
      have hrep3_2 : Multiset.replicate 3 2 = ({2, 2, 2} : Multiset ℕ) := rfl
      rw [show (2 + 2) ::ₘ (Xr + {4}) = X by rw [hXr_eq, hrep2_4]; simp only [← Multiset.singleton_add]; abel,
        show (v0 ::ₘ Y') + {2, 2, 2} = v0 ::ₘ Y by rw [Multiset.cons_add, add_comm Y', ← hrep3_2, ← hY'_eq]] at hres
      exact hres

/-- Marked `(2, 3)` edge for `s = 0`, `h ≥ 1`, all `d`. -/
private lemma hasR1Edge_23_s0 :
    ∀ (d : ℕ) {h : ℕ} {br cr : Multiset ℕ},
    1 ≤ h → (∀ x ∈ br, 1 ≤ x) → (∀ y ∈ cr, 1 ≤ y) →
    2 + br.sum = d → 3 + cr.sum = d →
    (2 ::ₘ br).card + (3 ::ₘ cr).card + 2 * h = d + 1 →
    HasR1Edge d d (2 ::ₘ br) (3 ::ₘ cr) 2 3 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro h br cr hh hbrp hcrp hbs hcs hrh
    have hrh' : br.card + cr.card + 2 * h + 1 = d := by
      rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega
    by_cases hstar : br = 0 ∨ cr = 0
    · rcases hstar with rfl | rfl
      · simp only [Multiset.sum_zero, add_zero] at hbs
        simp only [Multiset.card_zero] at hrh'
        omega
      · simp only [Multiset.sum_zero, add_zero] at hcs
        have hbr_ne : br ≠ 0 := by intro h0; subst h0; simp at hbs; omega
        have hbr1 : 1 ≤ br.card := Multiset.card_pos.mpr hbr_ne
        simp only [Multiset.card_zero] at hrh'
        omega
    · have hbr1 : 1 ≤ br.card := Multiset.card_pos.mpr (fun h0 => hstar (Or.inl h0))
      have hcr1 : 1 ≤ cr.card := Multiset.card_pos.mpr (fun h0 => hstar (Or.inr h0))
      -- Case 1: max(br) >= 3 and max(cr) >= 3 -> handle lift preserve
      by_cases h33 : (∃ w' ∈ br, 3 ≤ w') ∧ (∃ v' ∈ cr, 3 ≤ v')
      · rcases h33 with ⟨⟨w', hw'_m, hw'3⟩, ⟨v', hv'_m, hv'3⟩⟩
        obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem hw'_m
        obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem hv'_m
        have hprev : HasR1Edge (d - 2) (d - 2) (2 ::ₘ (w' - 2) ::ₘ br') (3 ::ₘ (v' - 2) ::ₘ cr') 2 3 := by
          by_cases hh1 : h = 1
          · subst hh1
            have h1in : 1 ∈ (w' - 2) ::ₘ br' ∨ 1 ∈ (v' - 2) ::ₘ cr' := by
              by_contra hno; push Not at hno
              have hb2 : ∀ x ∈ (w' - 2) ::ₘ br', 2 ≤ x := fun x hx => by
                have hpos : 1 ≤ x :=
                  (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx'))
                have hne : x ≠ 1 := fun heq => hno.1 (heq ▸ hx); omega
              have hc2 : ∀ y ∈ (v' - 2) ::ₘ cr', 2 ≤ y := fun y hy => by
                have hpos : 1 ≤ y :=
                  (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy'))
                have hne : y ≠ 1 := fun heq => hno.2 (heq ▸ hy); omega
              have hs1 := multiset_sum_ge_mul_card hb2
              have hs2 := multiset_sum_ge_mul_card hc2
              rw [Multiset.sum_cons] at hbs hcs hs1 hs2
              simp only [Multiset.card_cons] at hrh' hs1 hs2
              omega
            have hmt := universal_multiTree_edgeAt (d - 2) (w := 2) (v := 3)
              (b_rem := (w' - 2) ::ₘ br') (c_rem := (v' - 2) ::ₘ cr')
              (by simp only [Multiset.card_cons] at hrh' ⊢; omega) (by omega) (by omega) (by omega)
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx')))
              (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy')))
              (by rw [Multiset.sum_cons] at hbs ⊢; omega)
              (by rw [Multiset.sum_cons] at hcs ⊢; omega)
              (by simp only [Multiset.card_cons] at hrh' ⊢; omega) h1in
            exact hasR1Edge_cast rfl (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
              (hasR1Edge_of_multiTreeEdgeAt hmt)
          · exact ih (d - 2) (by omega) (h := h - 1) (br := (w' - 2) ::ₘ br') (cr := (v' - 2) ::ₘ cr')
              (by omega)
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx')))
              (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy')))
              (by rw [Multiset.sum_cons] at hbs ⊢; omega)
              (by rw [Multiset.sum_cons] at hcs ⊢; omega)
              (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
        have hl := hasR1Edge_lift_handle_2_opA_preserve 0 (d := d - 2) (f := d - 2) (by omega) le_rfl hprev
        have hl' := hasR1Edge_cast (d' := d) (f' := d) (by omega) (by omega) hl
        rwa [show w' - 2 + 2 + 0 = w' by omega, show v' - 2 + 2 + 0 = v' by omega] at hl'
      -- Case 2: 1 in br -> lift_opB_preserve
      · by_cases h1b : 1 ∈ br
        · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h1b
          have hv2 : ∃ v' ∈ cr, 2 ≤ v' := by
            by_contra hno; push Not at hno
            have h1c : ∀ y ∈ cr, y = 1 := fun y hy => by have := hcrp y hy; have := hno y hy; omega
            have hcs1 : cr.sum = cr.card := by rw [multiset_eq_replicate_of_all_eq h1c]; simp
            rw [Multiset.card_cons] at hrh'; omega
          rcases hv2 with ⟨v', hv'_m, hv'2⟩
          obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem hv'_m
          have hprev := ih (d - 1) (by omega) (h := h) (br := br') (cr := (v' - 1) ::ₘ cr') hh
            (fun x hx => hbrp x (Multiset.mem_cons_of_mem hx))
            (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy')))
            (by rw [Multiset.sum_cons] at hbs; omega)
            (by rw [Multiset.sum_cons] at hcs ⊢; omega)
            (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
          have hl := hasR1Edge_lift_opB_preserve (d := d - 1) (f := d - 1) (by omega) le_rfl hprev
          have hl' := hasR1Edge_cast (d' := d) (f' := d) (by omega) (by omega) hl
          rwa [show v' - 1 + 1 = v' by omega] at hl'
        -- Case 3: 1 in cr -> lift_opW_preserve (via symm + lift_opB_preserve)
        · by_cases h1c : 1 ∈ cr
          · obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h1c
            have hw2 : ∃ w' ∈ br, 2 ≤ w' := by
              by_contra hno; push Not at hno
              have h1b' : ∀ x ∈ br, x = 1 := fun x hx => by have := hbrp x hx; have := hno x hx; omega
              have hbs1 : br.sum = br.card := by rw [multiset_eq_replicate_of_all_eq h1b']; simp
              rw [Multiset.card_cons] at hrh'; omega
            rcases hw2 with ⟨w', hw'_m, hw'2⟩
            obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem hw'_m
            have hprev := ih (d - 1) (by omega) (h := h) (br := (w' - 1) ::ₘ br') (cr := cr') hh
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx')))
              (fun y hy => hcrp y (Multiset.mem_cons_of_mem hy))
              (by rw [Multiset.sum_cons] at hbs ⊢; omega)
              (by rw [Multiset.sum_cons] at hcs; omega)
              (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
            have hl := hasR1Edge_symm (hasR1Edge_lift_opB_preserve (d := d - 1) (f := d - 1) (by omega) le_rfl (hasR1Edge_symm hprev))
            have hl' := hasR1Edge_cast (d' := d) (f' := d) (by omega) (by omega) hl
            rwa [show w' - 1 + 1 = w' by omega] at hl'
          -- Now br >= 2, cr >= 2, and one of br, cr is supported on {2}
          · have hbr2 : ∀ x ∈ br, 2 ≤ x := fun x hx => by
              have := hbrp x hx; have hn : x ≠ 1 := fun heq => h1b (heq ▸ hx); omega
            have hcr2 : ∀ y ∈ cr, 2 ≤ y := fun y hy => by
              have := hcrp y hy; have hn : y ≠ 1 := fun heq => h1c (heq ▸ hy); omega
            by_cases hcr_all2 : ∀ y ∈ cr, y = 2
            · by_cases h2b : 2 ∈ br
              · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h2b
                have hcr_ge2 : 2 ≤ cr.card := by
                  by_contra hlt
                  have hcr1' : cr.card = 1 := by omega
                  have hcs_eq : cr.sum = 2 := by
                    rw [multiset_eq_replicate_of_all_eq hcr_all2, hcr1']; rfl
                  have hd5 : d = 5 := by omega
                  rw [Multiset.sum_cons] at hbs
                  have hbr'_ne : br' ≠ 0 := by intro h0; subst h0; simp at hbs; omega
                  rcases Multiset.exists_mem_of_ne_zero hbr'_ne with ⟨x, hx⟩
                  have hx2 := hbr2 x (Multiset.mem_cons_of_mem hx)
                  have hxle := Multiset.le_sum_of_mem hx
                  omega
                have hcr_cnt : 2 ≤ cr.count 2 := by
                  rw [multiset_eq_replicate_of_all_eq hcr_all2, Multiset.count_replicate_self]; exact hcr_ge2
                rcases multiset_sub_replicate (m := cr) (v := 2) (k := 2) hcr_cnt with ⟨cr'', hcr_eq⟩
                have hrep2 : Multiset.replicate 2 2 = (2 ::ₘ 2 ::ₘ (0 : Multiset ℕ)) := rfl
                rw [hrep2, Multiset.cons_add, Multiset.cons_add, zero_add] at hcr_eq
                subst hcr_eq
                have hprev := ih (d - 2) (by omega) (h := h) (br := br') (cr := 2 ::ₘ cr'') hh
                  (fun x hx => hbrp x (Multiset.mem_cons_of_mem hx))
                  (fun y hy => hcrp y (Multiset.mem_cons_of_mem hy))
                  (by rw [Multiset.sum_cons] at hbs; omega)
                  (by rw [Multiset.sum_cons] at hcs; omega)
                  (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
                exact hasR1Edge_cast (by omega) (by omega) (hasR1Edge_subdiv_z2_preserve hprev)
              · have hbr3 : ∀ x ∈ br, 3 ≤ x := fun x hx => by
                  have := hbr2 x hx; have hn : x ≠ 2 := fun heq => h2b (heq ▸ hx); omega
                by_cases hh1 : h = 1
                · subst hh1
                  have hcs_eq : cr.sum = 2 * cr.card := by
                    rw [multiset_eq_replicate_of_all_eq hcr_all2]; simp [mul_comm]
                  have hbr_ge := multiset_sum_ge_mul_card hbr3
                  have hbr_c1 : br.card = 1 := by clear * - hbr_ge hbs hcs hcs_eq hrh' hbr1; omega
                  have hcr_c1 : cr.card = 1 := by clear * - hbr_ge hbs hcs hcs_eq hrh' hbr_c1; omega
                  have hd5 : d = 5 := by clear * - hcs hcs_eq hcr_c1; omega
                  rcases Multiset.card_eq_one.mp hbr_c1 with ⟨x, rfl⟩
                  rcases Multiset.card_eq_one.mp hcr_c1 with ⟨y, rfl⟩
                  have hx3 : x = 3 := by simp [hd5] at hbs; omega
                  have hy2 : y = 2 := by simp [hd5] at hcs; omega
                  subst hx3; subst hy2
                  exact hasR1Edge_cast hd5.symm hd5.symm hasR1Edge_T5_23
                · exact hasR1Edge_23_s0_torus_drop (w0 := 2) (v0 := 3) (by omega) (by omega) (by omega) hbr3 hcr_all2 hbs hcs hrh'
                    (fun hlt hh' hXp hYp hXs' hYs' hrh' => ih _ hlt hh' hXp hYp hXs' hYs' hrh')
            · -- br must be supported on {2}
              have hbr_all2 : ∀ x ∈ br, x = 2 := by
                intro x hx; by_contra hne
                have hx3 : 3 ≤ x := by have := hbr2 x hx; omega
                apply hcr_all2; intro y hy; by_contra hne2
                have hy3 : 3 ≤ y := by have := hcr2 y hy; omega
                exact h33 ⟨⟨x, hx, hx3⟩, ⟨y, hy, hy3⟩⟩
              by_cases h2c : 2 ∈ cr
              · obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h2c
                have hbr_ge2 : 2 ≤ br.card := by
                  by_contra hlt
                  have hbr1' : br.card = 1 := by omega
                  have hbs_eq : br.sum = 2 := by
                    rw [multiset_eq_replicate_of_all_eq hbr_all2, hbr1']; rfl
                  have hd4 : d = 4 := by omega
                  rw [Multiset.sum_cons] at hcs; omega
                have hbr_cnt : 2 ≤ br.count 2 := by
                  rw [multiset_eq_replicate_of_all_eq hbr_all2, Multiset.count_replicate_self]; exact hbr_ge2
                rcases multiset_sub_replicate (m := br) (v := 2) (k := 2) hbr_cnt with ⟨br'', hbr_eq⟩
                have hrep2 : Multiset.replicate 2 2 = (2 ::ₘ 2 ::ₘ (0 : Multiset ℕ)) := rfl
                rw [hrep2, Multiset.cons_add, Multiset.cons_add, zero_add] at hbr_eq
                subst hbr_eq
                have hprev := ih (d - 2) (by omega) (h := h) (br := 2 ::ₘ br'') (cr := cr') hh
                  (fun x hx => hbrp x (Multiset.mem_cons_of_mem hx))
                  (fun y hy => hcrp y (Multiset.mem_cons_of_mem hy))
                  (by rw [Multiset.sum_cons] at hbs; omega)
                  (by rw [Multiset.sum_cons] at hcs; omega)
                  (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
                exact hasR1Edge_cast (by omega) (by omega)
                  (hasR1Edge_symm (hasR1Edge_subdiv_z2_preserve (hasR1Edge_symm hprev)))
              · have hcr3 : ∀ y ∈ cr, 3 ≤ y := fun y hy => by
                  have := hcr2 y hy; have hn : y ≠ 2 := fun heq => h2c (heq ▸ hy); omega
                by_cases hh1 : h = 1
                · subst hh1
                  have hbs_eq : br.sum = 2 * br.card := by
                    rw [multiset_eq_replicate_of_all_eq hbr_all2]; simp [mul_comm]
                  have hcr_ge := multiset_sum_ge_mul_card hcr3
                  have hcr_c1 : cr.card = 1 := by clear * - hcr_ge hbs hcs hbs_eq hrh' hcr1; omega
                  have hbr_c2 : br.card = 2 := by clear * - hcr_ge hbs hcs hbs_eq hrh' hcr_c1; omega
                  have hd6 : d = 6 := by clear * - hbs hbs_eq hbr_c2; omega
                  rcases Multiset.card_eq_one.mp hcr_c1 with ⟨y, rfl⟩
                  have hy3 : y = 3 := by simp [hd6] at hcs; omega
                  subst hy3
                  have hbr_eq : br = {2, 2} := by
                    rw [multiset_eq_replicate_of_all_eq hbr_all2, hbr_c2]; rfl
                  subst hbr_eq
                  exact hasR1Edge_cast hd6.symm hd6.symm hasR1Edge_T6_33
                · exact hasR1Edge_symm (hasR1Edge_23_s0_torus_drop (d := d) (h := h) (w0 := 3) (v0 := 2) (by omega) (by omega) (by omega) hcr3 hbr_all2 hcs hbs
                    (by omega) (fun hlt hh' hXp hYp hXs' hYs' hrh' =>
                      hasR1Edge_symm (ih _ hlt hh' hYp hXp hYs' hXs' (by omega))))

/-- Marked `(2, 2)` edge for `h ≥ 1`, all `2 ≤ f ≤ d`. -/
private lemma hasR1Edge_22 :
    ∀ (d : ℕ) {h f : ℕ} {br cr : Multiset ℕ},
    1 ≤ h → 2 ≤ f → f ≤ d →
    (∀ x ∈ br, 1 ≤ x) → (∀ y ∈ cr, 1 ≤ y) →
    2 + br.sum = d → 2 + cr.sum = d →
    (2 ::ₘ br).card + (2 ::ₘ cr).card + 2 * h = f + 1 →
    HasR1Edge d f (2 ::ₘ br) (2 ::ₘ cr) 2 2 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro h f br cr hh hf2 hfd hbrp hcrp hbs hcs hrh
    have hrh' : br.card + cr.card + 2 * h + 1 = f := by
      rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega
    by_cases hstar : br = 0 ∨ cr = 0
    · rcases hstar with rfl | rfl
      · simp at hbs; omega
      · simp at hcs; omega
    · have hbr1 : 1 ≤ br.card := Multiset.card_pos.mpr (fun h0 => hstar (Or.inl h0))
      have hcr1 : 1 ≤ cr.card := Multiset.card_pos.mpr (fun h0 => hstar (Or.inr h0))
      -- Case 1: s = 0 and (2 in br or 2 in cr) -> subdiv_z2_add_y2 creates (2, 2)!
      by_cases hs2 : f = d ∧ (2 ∈ cr ∨ 2 ∈ br)
      · rcases hs2 with ⟨hfd_eq, h2c | h2b⟩
        · obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h2c
          have hplain := hasR1_universal h (d := d - 2) (f := d - 2) (b := br) (c := 2 ::ₘ cr')
            hh (by omega) le_rfl (fun h0 => hstar (Or.inl h0)) (by simp)
            hbrp hcrp (by omega) (by omega) (by omega)
          exact hasR1Edge_cast (by omega) (by omega) (hasR1Edge_subdiv_z2_create22 hplain)
        · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h2b
          have hplain := hasR1_universal h (d := d - 2) (f := d - 2) (b := cr) (c := 2 ::ₘ br')
            hh (by omega) le_rfl (fun h0 => hstar (Or.inr h0)) (by simp)
            hcrp hbrp (by omega) (by omega) (by omega)
          exact hasR1Edge_cast (by omega) (by omega) (hasR1Edge_symm (hasR1Edge_subdiv_z2_create22 hplain))
      -- Case 2: 1 in br -> lift_opB_preserve
      · by_cases h1b : 1 ∈ br
        · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h1b
          have hv2 : ∃ v' ∈ cr, 2 ≤ v' := by
            by_contra hno; push Not at hno
            have h1c : ∀ y ∈ cr, y = 1 := fun y hy => by have := hcrp y hy; have := hno y hy; omega
            have hcs1 : cr.sum = cr.card := by rw [multiset_eq_replicate_of_all_eq h1c]; simp
            rw [Multiset.card_cons] at hrh'; omega
          rcases hv2 with ⟨v', hv'_m, hv'2⟩
          obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem hv'_m
          have hprev := ih (d - 1) (by omega) (h := h) (f := f - 1) (br := br') (cr := (v' - 1) ::ₘ cr')
            hh (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega)
            (fun x hx => hbrp x (Multiset.mem_cons_of_mem hx))
            (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy')))
            (by rw [Multiset.sum_cons] at hbs; omega)
            (by rw [Multiset.sum_cons] at hcs ⊢; omega)
            (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
          have hl := hasR1Edge_lift_opB_preserve (d := d - 1) (f := f - 1)
            (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega) hprev
          have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
          rwa [show v' - 1 + 1 = v' by omega] at hl'
        -- Case 3: 1 in cr -> lift_opW_preserve
        · by_cases h1c : 1 ∈ cr
          · obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h1c
            have hw2 : ∃ w' ∈ br, 2 ≤ w' := by
              by_contra hno; push Not at hno
              have h1b' : ∀ x ∈ br, x = 1 := fun x hx => by have := hbrp x hx; have := hno x hx; omega
              have hbs1 : br.sum = br.card := by rw [multiset_eq_replicate_of_all_eq h1b']; simp
              rw [Multiset.card_cons] at hrh'; omega
            rcases hw2 with ⟨w', hw'_m, hw'2⟩
            obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem hw'_m
            have hprev := ih (d - 1) (by omega) (h := h) (f := f - 1) (br := (w' - 1) ::ₘ br') (cr := cr')
              hh (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega)
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx')))
              (fun y hy => hcrp y (Multiset.mem_cons_of_mem hy))
              (by rw [Multiset.sum_cons] at hbs ⊢; omega)
              (by rw [Multiset.sum_cons] at hcs; omega)
              (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
            have hl := hasR1Edge_symm (hasR1Edge_lift_opB_preserve (d := d - 1) (f := f - 1)
              (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega) (hasR1Edge_symm hprev))
            have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
            rwa [show w' - 1 + 1 = w' by omega] at hl'
          -- Now br >= 2, cr >= 2
          · have hbr2 : ∀ x ∈ br, 2 ≤ x := fun x hx => by
              have := hbrp x hx; have hn : x ≠ 1 := fun heq => h1b (heq ▸ hx); omega
            have hcr2 : ∀ y ∈ cr, 2 ≤ y := fun y hy => by
              have := hcrp y hy; have hn : y ≠ 1 := fun heq => h1c (heq ▸ hy); omega
            -- Case 4: 2 in cr or 2 in br (so s >= 1, and other side has >= 3!) -> lift_opWA_preserve
            by_cases h2in : 2 ∈ cr ∨ 2 ∈ br
            · have hs1 : f < d := by
                by_contra hge; exact hs2 ⟨by omega, h2in⟩
              have hwa_step : ∀ (X Y : Multiset ℕ), 1 ≤ X.card → 1 ≤ Y.card →
                  (∀ x ∈ X, 2 ≤ x) → (∀ y ∈ Y, 2 ≤ y) →
                  2 + X.sum = d → 2 + Y.sum = d →
                  X.card + Y.card + 2 * h + 1 = f → (∃ w' ∈ X, 3 ≤ w') → 2 ∈ Y →
                  HasR1Edge d f (2 ::ₘ X) (2 ::ₘ Y) 2 2 := by
                intro X Y hX1 hY1 hX2 hY2 hXs hYs hrhXY hX3 h2Y
                rcases hX3 with ⟨w', hw'_m, hw'3⟩
                obtain ⟨Xr, rfl⟩ := Multiset.exists_cons_of_mem hw'_m
                obtain ⟨Yr, rfl⟩ := Multiset.exists_cons_of_mem h2Y
                have hprev : HasR1Edge (d - 2) (f - 1) (2 ::ₘ (w' - 2) ::ₘ Xr) (2 ::ₘ Yr) 2 2 := by
                  by_cases hYr0 : Yr = 0
                  · subst hYr0; simp at hYs; omega
                  · exact ih (d - 2) (by omega) (h := h) (f := f - 1) (br := (w' - 2) ::ₘ Xr) (cr := Yr)
                      hh (by rw [Multiset.card_cons, Multiset.card_cons] at hrhXY; omega) (by omega)
                      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hX2 x (Multiset.mem_cons_of_mem hx'); omega))
                      (fun y hy => by have := hY2 y (Multiset.mem_cons_of_mem hy); omega)
                      (by rw [Multiset.sum_cons] at hXs ⊢; omega)
                      (by rw [Multiset.sum_cons] at hYs; omega)
                      (by simp only [Multiset.card_cons] at hrhXY ⊢; omega)
                have hl := hasR1Edge_lift_opWA_preserve (d := d - 2) (f := f - 1)
                  (by rw [Multiset.card_cons, Multiset.card_cons] at hrhXY; omega) (by omega) hprev
                have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
                rwa [show w' - 2 + 2 = w' by omega] at hl'
              have hpair : ((∃ w' ∈ br, 3 ≤ w') ∧ 2 ∈ cr) ∨ ((∃ v' ∈ cr, 3 ≤ v') ∧ 2 ∈ br) := by
                have hnot_both2 : ¬ ((∀ x ∈ br, x = 2) ∧ (∀ y ∈ cr, y = 2)) := by
                  rintro ⟨h1, h2⟩
                  have hbs2 : br.sum = 2 * br.card := by rw [multiset_eq_replicate_of_all_eq h1]; simp [mul_comm]
                  have hcs2 : cr.sum = 2 * cr.card := by rw [multiset_eq_replicate_of_all_eq h2]; simp [mul_comm]
                  omega
                rcases h2in with h2c | h2b
                · by_cases h3b : ∃ w' ∈ br, 3 ≤ w'
                  · exact Or.inl ⟨h3b, h2c⟩
                  · push Not at h3b
                    have hbr_all2 : ∀ x ∈ br, x = 2 := fun x hx => by have := hbr2 x hx; have := h3b x hx; omega
                    have h2b : 2 ∈ br := by
                      rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hbr1) with ⟨x, hx⟩
                      exact hbr_all2 x hx ▸ hx
                    have h3c : ∃ v' ∈ cr, 3 ≤ v' := by
                      by_contra hno; push Not at hno
                      exact hnot_both2 ⟨hbr_all2, fun y hy => by have := hcr2 y hy; have := hno y hy; omega⟩
                    exact Or.inr ⟨h3c, h2b⟩
                · by_cases h3c : ∃ v' ∈ cr, 3 ≤ v'
                  · exact Or.inr ⟨h3c, h2b⟩
                  · push Not at h3c
                    have hcr_all2 : ∀ y ∈ cr, y = 2 := fun y hy => by have := hcr2 y hy; have := h3c y hy; omega
                    have h2c : 2 ∈ cr := by
                      rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hcr1) with ⟨y, hy⟩
                      exact hcr_all2 y hy ▸ hy
                    have h3b : ∃ w' ∈ br, 3 ≤ w' := by
                      by_contra hno; push Not at hno
                      exact hnot_both2 ⟨fun x hx => by have := hbr2 x hx; have := hno x hx; omega, hcr_all2⟩
                    exact Or.inl ⟨h3b, h2c⟩
              rcases hpair with ⟨h3b, h2c⟩ | ⟨h3c, h2b⟩
              · exact hwa_step br cr hbr1 hcr1 hbr2 hcr2 hbs hcs hrh' h3b h2c
              · exact hasR1Edge_symm (hwa_step cr br hcr1 hbr1 hcr2 hbr2 hcs hbs (by omega) h3c h2b)
            -- Case 5: ALL of br >= 3 and ALL of cr >= 3!
            · push Not at h2in
              have hbr3 : ∀ x ∈ br, 3 ≤ x := fun x hx => by
                have := hbr2 x hx; have hn : x ≠ 2 := fun heq => h2in.2 (heq ▸ hx); omega
              have hcr3 : ∀ y ∈ cr, 3 ≤ y := fun y hy => by
                have := hcr2 y hy; have hn : y ≠ 2 := fun heq => h2in.1 (heq ▸ hy); omega
              rcases multiset_min_exists (Multiset.card_pos.mp hbr1) with ⟨mb, hmb_m, hmb_min⟩
              rcases multiset_min_exists (Multiset.card_pos.mp hcr1) with ⟨mc, hmc_m, hmc_min⟩
              have hmb3 : 3 ≤ mb := hbr3 mb hmb_m
              have hmc3 : 3 ≤ mc := hcr3 mc hmc_m
              by_cases hh2 : 2 ≤ h
              · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem hmb_m
                obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem hmc_m
                have hprev := ih (d - 2) (by omega) (h := h - 1) (f := f - 2)
                  (br := (mb - 2) ::ₘ br') (cr := (mc - 2) ::ₘ cr')
                  (by omega) (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega)
                  (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hbr3 x (Multiset.mem_cons_of_mem hx'); omega))
                  (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => by have := hcr3 y (Multiset.mem_cons_of_mem hy'); omega))
                  (by rw [Multiset.sum_cons] at hbs ⊢; omega)
                  (by rw [Multiset.sum_cons] at hcs ⊢; omega)
                  (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
                have hl := hasR1Edge_lift_handle_2_opA_preserve 0 (d := d - 2) (f := f - 2)
                  (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega) hprev
                have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
                rwa [show mb - 2 + 2 + 0 = mb by omega, show mc - 2 + 2 + 0 = mc by omega] at hl'
              · -- h = 1: WLOG mb <= mc; then t = mb - 3 <= d - f unconditionally!
                have hh1 : h = 1 := by omega
                subst hh1
                have hsolve : ∀ (X Y : Multiset ℕ) (m1 m2 : ℕ),
                    1 ≤ X.card → 1 ≤ Y.card → m1 ∈ X → m2 ∈ Y →
                    (∀ x ∈ X, m1 ≤ x) → (∀ y ∈ Y, m2 ≤ y) →
                    3 ≤ m1 → m1 ≤ m2 → 2 + X.sum = d → 2 + Y.sum = d →
                    X.card + Y.card + 3 = f → HasR1Edge d f (2 ::ₘ X) (2 ::ₘ Y) 2 2 := by
                  intro X Y m1 m2 hX1 hY1 hm1_m hm2_m hm1_min hm2_min hm1_3 hm12 hXs hYs hrhXY
                  obtain ⟨Xr, rfl⟩ := Multiset.exists_cons_of_mem hm1_m
                  obtain ⟨Yr, rfl⟩ := Multiset.exists_cons_of_mem hm2_m
                  set t := m1 - 3
                  have hXge := multiset_sum_ge_mul_card hm1_min
                  have hYge := multiset_sum_ge_mul_card (fun y hy => hm12.trans (hm2_min y hy))
                  have ht_le : t ≤ d - f := by
                    have hK2 : 2 ≤ (m1 ::ₘ Xr).card + (m2 ::ₘ Yr).card := by omega
                    have hm1_eq : m1 = t + 3 := by omega
                    have hle2 : 2 * (t + f) ≤ 2 * d := by
                      nlinarith only [hXge, hYge, hXs, hYs, hrhXY, hK2, hm1_eq]
                    omega
                  have hmt := universal_multiTree_edgeAt (d - 2 - t) (w := 2) (v := 2)
                    (b_rem := 1 ::ₘ Xr) (c_rem := (m2 - m1 + 1) ::ₘ Yr)
                    (by simp only [Multiset.card_cons] at hrhXY ⊢; omega) (by omega) (by omega) (by omega)
                    (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hm1_min x (Multiset.mem_cons_of_mem hx'); omega))
                    (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => by have := hm2_min y (Multiset.mem_cons_of_mem hy'); omega))
                    (by rw [Multiset.sum_cons] at hXs ⊢; omega)
                    (by rw [Multiset.sum_cons] at hYs ⊢; omega)
                    (by simp only [Multiset.card_cons] at hrhXY ⊢; omega)
                    (Or.inl (Multiset.mem_cons_self 1 Xr))
                  have hr0 : HasR1Edge (d - 2 - t) (f - 2) (2 ::ₘ 1 ::ₘ Xr) (2 ::ₘ (m2 - m1 + 1) ::ₘ Yr) 2 2 :=
                    hasR1Edge_cast rfl (by simp only [Multiset.card_cons] at hrhXY ⊢; omega)
                      (hasR1Edge_of_multiTreeEdgeAt hmt)
                  have hl := hasR1Edge_lift_handle_2_opA_preserve t (d := d - 2 - t) (f := f - 2)
                    (by simp only [Multiset.card_cons] at hrhXY; omega) (by omega) hr0
                  have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
                  rwa [show 1 + 2 + t = m1 by omega, show m2 - m1 + 1 + 2 + t = m2 by omega] at hl'
                by_cases hle_m : mb ≤ mc
                · exact hsolve br cr mb mc hbr1 hcr1 hmb_m hmc_m hmb_min hmc_min hmb3 hle_m hbs hcs hrh'
                · exact hasR1Edge_symm (hsolve cr br mc mb hcr1 hbr1 hmc_m hmb_m hmc_min hmb_min hmc3
                    (by omega) hcs hbs (by omega))

/-- Universal Higher-Genus Marked-Edge Theorem: every higher-genus (`h ≥ 1`) single-non-digon
    profile `(d, f, w ::ₘ br, v ::ₘ cr)` with `2 ≤ f ≤ d`, `w, v ≥ 1`, `(w, v) ≠ (1, 1)` admits a
    transitive realization with a marked `(w, v)` edge (unconditionally for ALL `s ≥ 0`, ALL `gcd`). -/
private lemma hasR1Edge_universal {d h f w v : ℕ} {br cr : Multiset ℕ}
    (hh : 1 ≤ h) (hf2 : 2 ≤ f) (hfd : f ≤ d)
    (hw1 : 1 ≤ w) (hv1 : 1 ≤ v) (hwv3 : 3 ≤ w + v)
    (hbrp : ∀ x ∈ br, 1 ≤ x) (hcrp : ∀ y ∈ cr, 1 ≤ y)
    (hbs : w + br.sum = d) (hcs : v + cr.sum = d)
    (hrh : (w ::ₘ br).card + (v ::ₘ cr).card + 2 * h = f + 1) :
    HasR1Edge d f (w ::ₘ br) (v ::ₘ cr) w v := by
  have hrh' : br.card + cr.card + 2 * h + 1 = f := by
    rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega
  -- Case 0: star (br = 0 or cr = 0)
  by_cases hstar : br = 0 ∨ cr = 0
  · rcases hstar with rfl | rfl
    · have hwd : w = d := by simpa using hbs
      subst hwd
      exact hasR1Edge_of_star_left (hasR1_universal h hh hf2 hfd (by simp) (by simp)
        (fun x hx => by rw [Multiset.mem_singleton.mp hx]; exact hw1)
        (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h' => by omega) (fun hy' => hcrp y hy'))
        (by simp) (by simpa using hcs) (by exact hrh))
    · have hvd : v = d := by simpa using hcs
      subst hvd
      exact hasR1Edge_symm (hasR1Edge_of_star_left (hasR1_universal h hh hf2 hfd (by simp) (by simp)
        (fun y hy => by rw [Multiset.mem_singleton.mp hy]; exact hv1)
        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h' => by omega) (fun hx' => hbrp x hx'))
        (by simp) (by simpa using hbs) (by rw [add_comm ({v} : Multiset ℕ).card]; exact hrh)))
  · have hbr_ne : br ≠ 0 := fun h0 => hstar (Or.inl h0)
    have hcr_ne : cr ≠ 0 := fun h0 => hstar (Or.inr h0)
    have hbr1 : 1 ≤ br.card := Multiset.card_pos.mpr hbr_ne
    have hcr1 : 1 ≤ cr.card := Multiset.card_pos.mpr hcr_ne
    -- Case 1: w = 1 or v = 1
    by_cases hw_eq1 : w = 1
    · subst hw_eq1
      have hplain := hasR1_universal h (d := d - 1) (f := f - 1) (b := br) (c := (v - 1) ::ₘ cr)
        hh (by omega) (by omega) hbr_ne (by simp) hbrp
        (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y hy'))
        (by omega) (by rw [Multiset.sum_cons]; omega)
        (by rw [Multiset.card_cons]; omega)
      have hl := hasR1_lift_opB (d := d - 1) (f := f - 1) (by omega) (by omega) hplain
      have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
      rwa [show v - 1 + 1 = v by omega] at hl'
    · by_cases hv_eq1 : v = 1
      · subst hv_eq1
        have hplain := hasR1_universal h (d := d - 1) (f := f - 1) (b := cr) (c := (w - 1) ::ₘ br)
          hh (by omega) (by omega) hcr_ne (by simp) hcrp
          (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x hx'))
          (by omega) (by rw [Multiset.sum_cons]; omega)
          (by rw [Multiset.card_cons]; omega)
        have hl := hasR1Edge_symm (hasR1_lift_opB (d := d - 1) (f := f - 1) (by omega) (by omega) hplain)
        have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
        rwa [show w - 1 + 1 = w by omega] at hl'
      -- Now w >= 2 and v >= 2
      · by_cases h33 : 3 ≤ w ∧ 3 ≤ v
        · rcases h33 with ⟨hw3, hv3⟩
          by_cases hh2 : 2 ≤ h
          · have hplain := hasR1_universal (h - 1) (d := d - 2) (f := f - 2)
              (b := (w - 2) ::ₘ br) (c := (v - 2) ::ₘ cr)
              (by omega) (by omega) (by omega) (by simp) (by simp)
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x hx'))
              (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y hy'))
              (by rw [Multiset.sum_cons]; omega) (by rw [Multiset.sum_cons]; omega)
              (by simp only [Multiset.card_cons]; omega)
            have hl := hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2) (by omega) (by omega) hplain
            have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
            rwa [show w - 2 + 2 = w by omega, show v - 2 + 2 = v by omega] at hl'
          · -- h = 1, w >= 3, v >= 3: coprime dichotomy between (w-2, v-2) and (w-3, v-3)!
            have hh1 : h = 1 := by omega
            subst hh1
            set B1 := (w - 2) ::ₘ br
            set C1 := (v - 2) ::ₘ cr
            set g1 := (B1 + C1).gcd
            set K := br.card + cr.card + 1
            have hR4a : g1 * K ≤ d - 2 → HasR1Edge d f (w ::ₘ br) (v ::ₘ cr) w v := fun hgd => by
              have hmt := universal_multiTree (B1.card + C1.card) (d := d - 2) rfl
                (by simp [B1]) (by simp [C1])
                (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x hx'))
                (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y hy'))
                (by simp [B1]; omega) (by simp [C1]; omega)
                (by rw [show B1.card + C1.card - 1 = K by simp only [B1, C1, K, Multiset.card_cons]; omega]; exact hgd)
              have hr0 : HasR1 (d - 2) (f - 2) B1 C1 :=
                hasR1_cast rfl (by simp only [B1, C1, Multiset.card_cons]; omega) (hasR1_of_multiTree hmt)
              have hl := hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2) (by omega) (by omega) hr0
              have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
              rwa [show w - 2 + 2 = w by omega, show v - 2 + 2 = v by omega] at hl'
            by_cases hg1_le : g1 * K ≤ d - 2
            · exact hR4a hg1_le
            · have hg1_ge2 : 2 ≤ g1 := by
                by_contra hlt
                have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp [B1]) (fun x hx => by
                  rcases Multiset.mem_add.mp hx with h | h
                  · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hx' => hbrp x hx')
                  · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hy' => hcrp x hy'))
                have : g1 = 1 := by omega
                rw [this, one_mul] at hg1_le; omega
              have hw4 : 4 ≤ w := by
                have : g1 ≤ w - 2 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self (w - 2) br))))
                omega
              have hv4 : 4 ≤ v := by
                have : g1 ≤ v - 2 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self (v - 2) cr))))
                omega
              have hs1 : f + 1 ≤ d := by
                have hge := multiset_sum_ge_mul_card (s := B1 + C1) (m := 2) (fun x hx => by
                  have hpos : 0 < x := by
                    rcases Multiset.mem_add.mp hx with h | h
                    · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hx' => hbrp x hx')
                    · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hy' => hcrp x hy')
                  exact le_trans hg1_ge2 (dvd_le_of_pos hpos (Multiset.gcd_dvd hx)))
                simp only [B1, C1, Multiset.sum_add, Multiset.sum_cons, Multiset.card_add, Multiset.card_cons] at hge
                omega
              set B2 := (w - 3) ::ₘ br
              set C2 := (v - 3) ::ₘ cr
              set g2 := (B2 + C2).gcd
              have hcop : Nat.Coprime g1 g2 := by
                rw [Nat.coprime_iff_gcd_eq_one]
                set k := Nat.gcd g1 g2
                have hk1 : k ∣ w - 2 := (Nat.gcd_dvd_left g1 g2).trans
                  (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                have hk2 : k ∣ w - 3 := (Nat.gcd_dvd_right g1 g2).trans
                  (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                have hk_dvd1 : k ∣ 1 := by rw [show 1 = (w - 2) - (w - 3) by omega]; exact Nat.dvd_sub hk1 hk2
                exact Nat.eq_one_of_dvd_one hk_dvd1
              have hR4b : g2 * K ≤ d - 3 → HasR1Edge d f (w ::ₘ br) (v ::ₘ cr) w v := fun hgd => by
                have hmt := universal_multiTree (B2.card + C2.card) (d := d - 3) rfl
                  (by simp [B2]) (by simp [C2])
                  (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x hx'))
                  (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y hy'))
                  (by simp [B2]; omega) (by simp [C2]; omega)
                  (by rw [show B2.card + C2.card - 1 = K by simp only [B2, C2, K, Multiset.card_cons]; omega]; exact hgd)
                have hr0 : HasR1 (d - 3) (f - 2) B2 C2 :=
                  hasR1_cast rfl (by simp only [B2, C2, Multiset.card_cons]; omega) (hasR1_of_multiTree hmt)
                have h1 := hasR1_lift_handle_2_gen (d := d - 3) (f := f - 2) (by omega) (by omega) hr0
                have h2 := hasR1Edge_lift_opA_iter 1 (d := d - 3 + 2) (f := f - 2 + 2) (by omega) h1
                have h2' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) h2
                rwa [show w - 3 + 2 + 1 = w by omega, show v - 3 + 2 + 1 = v by omega] at h2'
              by_cases hg2_le : g2 * K ≤ d - 3
              · exact hR4b hg2_le
              · exfalso
                have hg2_ge2 : 2 ≤ g2 := by
                  by_contra hlt
                  have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp [B2]) (fun x hx => by
                    rcases Multiset.mem_add.mp hx with h | h
                    · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hx' => hbrp x hx')
                    · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hy' => hcrp x hy'))
                  have : g2 = 1 := by omega
                  rw [this, one_mul] at hg2_le; omega
                have hrest_ge : ∀ x ∈ br + cr, g1 * g2 ≤ x := fun x hx => by
                  have h1 : g1 ∣ x := Multiset.gcd_dvd (by
                    rcases Multiset.mem_add.mp hx with h | h
                    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
                    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h)))
                  have h2 : g2 ∣ x := Multiset.gcd_dvd (by
                    rcases Multiset.mem_add.mp hx with h | h
                    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
                    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h)))
                  have hxpos : 0 < x := by
                    rcases Multiset.mem_add.mp hx with h | h; exact hbrp x h; exact hcrp x h
                  exact dvd_le_of_pos hxpos (hcop.mul_dvd_of_dvd_of_dvd h1 h2)
                have hsum_rc := multiset_sum_ge_mul_card hrest_ge
                rw [Multiset.sum_add, Multiset.card_add] at hsum_rc
                have hw1_ge : g1 ≤ w - 2 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                have hv1_ge : g1 ≤ v - 2 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
                have hw2_ge : g2 ≤ w - 3 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                have hv2_ge : g2 ≤ v - 3 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
                have hmax3 : 3 ≤ g1 ∨ 3 ≤ g2 := by
                  by_contra hno; push Not at hno
                  have h1 : g1 = 2 := by omega
                  have h2 : g2 = 2 := by omega
                  rw [h1, h2] at hcop; exact absurd hcop (by decide)
                rcases hmax3 with hg1_3 | hg2_3
                · have hw2_ge' : g2 + 3 ≤ w := by omega
                  have hv2_ge' : g2 + 3 ≤ v := by omega
                  have h3g : 3 * g2 ≤ g1 * g2 := Nat.mul_le_mul_right g2 hg1_3
                  have hsum3 : (br.card + cr.card) * (3 * g2) ≤ br.sum + cr.sum :=
                    le_trans (Nat.mul_le_mul_left _ h3g) hsum_rc
                  have hle2 : 2 * (g2 * K + 3) ≤ 2 * d := by
                    dsimp only [K]; nlinarith only [hsum3, hw2_ge', hv2_ge', hbs, hcs]
                  exact hg2_le (by omega)
                · have hw1_ge' : g1 + 2 ≤ w := by omega
                  have hv1_ge' : g1 + 2 ≤ v := by omega
                  have h3g : 3 * g1 ≤ g1 * g2 := by rw [mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
                  have hsum3 : (br.card + cr.card) * (3 * g1) ≤ br.sum + cr.sum :=
                    le_trans (Nat.mul_le_mul_left _ h3g) hsum_rc
                  have hle2 : 2 * (g1 * K + 2) ≤ 2 * d := by
                    dsimp only [K]; nlinarith only [hsum3, hw1_ge', hv1_ge', hbs, hcs]
                  exact hg1_le (by omega)
        -- Now min(w, v) = 2!
        · have hw2_or_v2 : w = 2 ∨ v = 2 := by omega
          have hcase_w2 : ∀ {v0 : ℕ} {X Y : Multiset ℕ}, 2 ≤ v0 →
              1 ≤ X.card → 1 ≤ Y.card → (∀ x ∈ X, 1 ≤ x) → (∀ y ∈ Y, 1 ≤ y) →
              2 + X.sum = d → v0 + Y.sum = d → X.card + Y.card + 2 * h + 1 = f →
              HasR1Edge d f (2 ::ₘ X) (v0 ::ₘ Y) 2 v0 := by
            intro v0 X Y hv02 hX1 hY1 hXp hYp hXs hYs hrhXY
            by_cases hv4 : 4 ≤ v0
            · have hr0 : HasR1 (d - 2) (f - 2) X (1 ::ₘ (v0 - 3) ::ₘ Y) := by
                by_cases hh1 : h = 1
                · subst hh1
                  have hg1 : (X + (1 ::ₘ (v0 - 3) ::ₘ Y)).gcd = 1 :=
                    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self 1 _)))
                  have hmt := universal_multiTree (X.card + (1 ::ₘ (v0 - 3) ::ₘ Y).card) (d := d - 2) rfl
                    (Multiset.card_pos.mp hX1) (by simp) hXp
                    (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega)
                      (fun hy1 => (Multiset.mem_cons.mp hy1).elim (fun h => by omega) (fun hy2 => hYp y hy2)))
                    (by omega) (by rw [Multiset.sum_cons, Multiset.sum_cons]; omega)
                    (by rw [hg1, one_mul, Multiset.card_cons, Multiset.card_cons]; omega)
                  exact hasR1_cast rfl (by simp only [Multiset.card_cons]; omega) (hasR1_of_multiTree hmt)
                · exact hasR1_universal (h - 1) (d := d - 2) (f := f - 2)
                    (by omega) (by omega) (by omega) (Multiset.card_pos.mp hX1) (by simp) hXp
                    (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega)
                      (fun hy1 => (Multiset.mem_cons.mp hy1).elim (fun h => by omega) (fun hy2 => hYp y hy2)))
                    (by omega) (by rw [Multiset.sum_cons, Multiset.sum_cons]; omega)
                    (by simp only [Multiset.card_cons]; omega)
              exact hasR1Edge_cast (by omega) (by omega) (hasR1Edge_w2_ge4 (d := d - 2) (f := f - 2) (by omega) (by omega) hv4 hr0)
            · by_cases hv3 : v0 = 3
              · subst hv3
                by_cases hs1 : f < d
                · have hplain := hasR1_universal h (d := d - 2) (f := f - 1) (b := X) (c := 1 ::ₘ Y)
                    hh (by omega) (by omega) (Multiset.card_pos.mp hX1) (by simp) hXp
                    (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hYp y hy'))
                    (by omega) (by rw [Multiset.sum_cons]; omega) (by rw [Multiset.card_cons]; omega)
                  have h1 := hasR1_lift_opB (d := d - 2) (f := f - 1) (by omega) (by omega) hplain
                  have h2 := hasR1Edge_lift_opA_iter 1 (d := d - 2 + 1) (f := f - 1 + 1) (by omega) h1
                  exact hasR1Edge_cast (by omega) (by omega) h2
                · exact hasR1Edge_cast rfl (by omega)
                    (hasR1Edge_23_s0 d hh hXp hYp hXs hYs (by simp only [Multiset.card_cons]; omega))
              · have hv_eq2 : v0 = 2 := by omega
                subst hv_eq2
                exact hasR1Edge_22 d hh hf2 hfd hXp hYp hXs hYs (by simp only [Multiset.card_cons]; omega)
          rcases hw2_or_v2 with rfl | rfl
          · exact hcase_w2 (by omega) hbr1 hcr1 hbrp hcrp hbs hcs hrh'
          · exact hasR1Edge_symm (hcase_w2 (by omega) hcr1 hbr1 hcrp hbrp hcs hbs (by omega))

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

/-- A genus-0 map on `Fin d` with arbitrary face profile `a` and a marked edge `(w, v)`. -/
private def HasEdgeAt (d : ℕ) (a b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL z u = v

/-- 2-edge gluing of an arbitrary `HasEdgeAt` base map onto a `HasMultiTreeEdgeAt`. -/
private lemma glue_2edge_gen {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
    {a₁ b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasEdgeAt d₁ a₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x =
        a₁ + ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1) ∧
      fullCycleType y = (w₁ + w₂) ::ₘ (b₁' + b₂') ∧
      fullCycleType z = (v₁ + v₂) ::ₘ (c₁' + c₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  let e₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂)
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂)
  let τ := swap e₁ e₂
  let x' := permSum x₁ x₂
  let y' := permSum y₁ y₂ * τ
  let z' := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  have htr' : Transitive x' y' z' :=
    glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hfx' : fullCycleType x' =
      a₁ + ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1) := by
    rw [permSum_fullCycleType, hfx₁, hfx₂]
    have h2 : (w₂ ::ₘ b₂').card + (v₂ ::ₘ c₂').card - 1 = b₂'.card + c₂'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    rw [h2]
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hmerge := fullCycleType_mul_swap (permSum y₁ y₂) (permSum_not_sameCycle_lr y₁ y₂ u₁ u₂)
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyu₂] at hmerge
    have hcancel : fullCycleType y' + ({w₁} + {w₂}) = ((w₁ + w₂) ::ₘ (b₁' + b₂')) + ({w₁} + {w₂}) := by
      calc fullCycleType y' + ({w₁} + {w₂})
          = fullCycleType y' + {w₁, w₂} := rfl
        _ = (w₁ ::ₘ b₁') + (w₂ ::ₘ b₂') + {w₁ + w₂} := hmerge
        _ = ((w₁ + w₂) ::ₘ (b₁' + b₂')) + ({w₁} + {w₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hmerge := fullCycleType_swap_mul (permSum z₁ z₂) (permSum_not_sameCycle_lr z₁ z₂ u₁ u₂)
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfz₁, hfz₂, hzu₁, hzu₂] at hmerge
    have hcancel : fullCycleType z' + ({v₁} + {v₂}) = ((v₁ + v₂) ::ₘ (c₁' + c₂')) + ({v₁} + {v₂}) := by
      calc fullCycleType z' + ({v₁} + {v₂})
          = fullCycleType z' + {v₁, v₂} := rfl
        _ = (v₁ ::ₘ c₁') + (v₂ ::ₘ c₂') + {v₁ + v₂} := hmerge
        _ = ((v₁ + v₂) ::ₘ (c₁' + c₂')) + ({v₁} + {v₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

/-- Excess above 2: `e2 m = ∑ (x - 2)` over `x ∈ m`. -/
private def e2 (m : Multiset ℕ) : ℕ := (m.map (fun x => x - 2)).sum

private def maxGapOk (G : ℕ) (L : List ℕ) : Prop :=
  ∀ i (hi : i + 1 < L.length), L[i + 1] ≤ L[i] + G

private def minSum (L : List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private def maxSum (L : List ℕ) (k : ℕ) : ℕ := (L.drop (L.length - k)).sum

private lemma list_getElem_mono_of_pairwise {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) : L[i] ≤ L[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

private lemma sum_finset_take {L : List ℕ} {k : ℕ} (hk : k ≤ L.length) :
    (Finset.univ.filter (fun i : Fin L.length => i.val < k)).sum (fun i => L[i.val]) = minSum L k := by
  classical
  induction L generalizing k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp [minSum]
  | cons a t ih =>
    cases k with
    | zero => simp [minSum]
    | succ k' =>
      have hk' : k' ≤ t.length := by simpa using hk
      have hih : (Finset.univ.filter (fun i : Fin t.length => i.val < k')).sum (fun i => t[i.val]) =
          (t.take k').sum := by
        simpa [minSum] using ih hk'
      rw [minSum, List.take_succ_cons, List.sum_cons, ← hih]
      have h0 : (0 : Fin (a :: t).length) ∈
          Finset.univ.filter (fun i : Fin (a :: t).length => i.val < k' + 1) := by simp
      rw [← Finset.add_sum_erase _ (fun i : Fin (a :: t).length => (a :: t)[i.val]) h0]
      congr 1
      let e : Fin t.length ↪ Fin (a :: t).length :=
        ⟨Fin.succ, Fin.succ_injective _⟩
      have heq : (Finset.univ.filter (fun i : Fin (a :: t).length => i.val < k' + 1)).erase 0 =
          (Finset.univ.filter (fun i : Fin t.length => i.val < k')).map e := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        constructor
        · rintro ⟨hx0, hxk⟩
          cases x using Fin.cases with
          | zero => exact absurd rfl hx0
          | succ j => exact ⟨j, by simpa using hxk, rfl⟩
        · rintro ⟨j, hjk, rfl⟩
          exact ⟨Fin.succ_ne_zero j, by simpa using hjk⟩
      rw [heq, Finset.sum_map]
      rfl

private lemma sum_finset_drop {L : List ℕ} {k : ℕ} (hk : k ≤ L.length) :
    (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)).sum (fun i => L[i.val]) =
      maxSum L k := by
  classical
  have hcomp : (Finset.univ.filter (fun i : Fin L.length => i.val < L.length - k)) ∪
      (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin L.length => i.val < L.length - k))
      (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have htot : (Finset.univ : Finset (Fin L.length)).sum (fun i => L[i.val]) = L.sum := by
    have h1 := sum_finset_take (L := L) (k := L.length) le_rfl
    have h2 : Finset.univ.filter (fun i : Fin L.length => i.val < L.length) = Finset.univ := by
      ext i; simp
    rw [h2, minSum, List.take_length] at h1; exact h1
  have hsum := Finset.sum_union hdisj (f := fun i : Fin L.length => L[i.val])
  rw [hcomp, htot, sum_finset_take (by omega : L.length - k ≤ L.length)] at hsum
  have htd := congrArg List.sum (List.take_append_drop (L.length - k) L)
  rw [List.sum_append] at htd
  rw [minSum] at hsum; rw [maxSum]; omega

private lemma finset_card_take {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hk' : k' ≤ n := by omega
      have h0 : (0 : Fin (n + 1)) ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.val < k' + 1) := by simp
      rw [← Finset.card_erase_add_one h0]
      let e : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
      have heq : (Finset.univ.filter (fun i : Fin (n + 1) => i.val < k' + 1)).erase 0 =
          (Finset.univ.filter (fun i : Fin n => i.val < k')).map e := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        constructor
        · rintro ⟨hx0, hxk⟩
          cases x using Fin.cases with
          | zero => exact absurd rfl hx0
          | succ j => exact ⟨j, by simpa using hxk, rfl⟩
        · rintro ⟨j, hjk, rfl⟩
          exact ⟨Fin.succ_ne_zero j, by simpa using hjk⟩
      rw [heq, Finset.card_map, ih hk']

private lemma finset_card_drop {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)).card = k := by
  have hcomp : (Finset.univ.filter (fun i : Fin n => i.val < n - k)) ∪
      (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin n => i.val < n - k))
      (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have h := Finset.card_union_of_disjoint hdisj
  rw [hcomp, Finset.card_univ, Fintype.card_fin, finset_card_take (by omega : n - k ≤ n)] at h
  omega

private lemma finset_exists_adj_step {n k : ℕ} (hk : k ≤ n) (S : Finset (Fin n)) (hcard : S.card = k)
    (hne : S ≠ Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) :
    ∃ (i : Fin n) (hi : i.val + 1 < n), i ∈ S ∧ ⟨i.val + 1, hi⟩ ∉ S := by
  by_contra hall
  push Not at hall
  have hup : ∀ i : Fin n, i ∈ S → ∀ j : Fin n, i.val ≤ j.val → j ∈ S := by
    intro i hi j hij
    obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := ⟨j.val - i.val, by omega⟩
    induction d generalizing j with
    | zero =>
      have : j = i := Fin.ext (by omega)
      exact this ▸ hi
    | succ d ih =>
      have hlt : i.val + d < n := by omega
      have hprev : (⟨i.val + d, hlt⟩ : Fin n) ∈ S := ih ⟨i.val + d, hlt⟩ (Nat.le_add_right _ _) rfl
      have hnext := hall ⟨i.val + d, hlt⟩ (by dsimp; omega) hprev
      have : j = ⟨i.val + d + 1, by omega⟩ := Fin.ext (by omega)
      exact this ▸ hnext
  have hsub : S ⊆ Finset.univ.filter (fun i : Fin n => n - k ≤ i.val) := by
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hlt
    push Not at hlt
    have hge : Finset.univ.filter (fun j : Fin n => i.val ≤ j.val) ⊆ S := by
      intro j hj; exact hup i hi j (Finset.mem_filter.mp hj).2
    have hc1 := Finset.card_le_card hge
    have hc2 : (Finset.univ.filter (fun j : Fin n => i.val ≤ j.val)).card = n - i.val := by
      have := finset_card_drop (n := n) (k := n - i.val) (by omega)
      have heq : n - (n - i.val) = i.val := by omega
      rwa [heq] at this
    rw [hc2, hcard] at hc1; omega
  exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [finset_card_drop hk, hcard]))

private lemma multiset_split_of_finset {L : List ℕ} (S : Finset (Fin L.length)) :
    ∃ s₁ s₂ : Multiset ℕ, (L : Multiset ℕ) = s₁ + s₂ ∧
      s₁.card = S.card ∧ s₁.sum = S.sum (fun i => L[i.val]) := by
  classical
  let s₁ : Multiset ℕ := S.val.map (fun i => L[i.val])
  let s₂ : Multiset ℕ := (Finset.univ \ S).val.map (fun i => L[i.val])
  refine ⟨s₁, s₂, ?_, ?_, ?_⟩
  · have hval : S.val + (Finset.univ \ S).val = (Finset.univ : Finset (Fin L.length)).val := by
      have hu : S.disjUnion (Finset.univ \ S) Finset.disjoint_sdiff = Finset.univ := by
        rw [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
      exact congrArg Finset.val hu
    have hmap : s₁ + s₂ = ((Finset.univ : Finset (Fin L.length)).val).map (fun i => L[i.val]) := by
      dsimp only [s₁, s₂]; rw [← Multiset.map_add, hval]
    rw [hmap]
    have hfl : ((Finset.univ : Finset (Fin L.length)).val).map (fun i => L[i.val]) = (L : Multiset ℕ) := by
      have h1 : (Finset.univ : Finset (Fin L.length)).val = (List.finRange L.length : Multiset (Fin L.length)) := by
        simp [Fin.univ_def]
      have hmap_eq : (List.finRange L.length).map (fun i => L[i.val]) = L := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp
      rw [h1, Multiset.map_coe, hmap_eq]
    exact hfl.symm
  · simp [s₁]
  · rfl

private lemma discrete_ivt_sorted {L : List ℕ} (_hsort : L.Pairwise (· ≤ ·))
    {G k A B : ℕ} (hgap : maxGapOk G L) (hk : k ≤ L.length) (hAB : A ≤ B)
    (hmin_le : minSum L k ≤ B) (hmax_ge : A ≤ maxSum L k)
    (hstep : A ≤ minSum L k ∨ maxSum L k ≤ B ∨ G ≤ B - A + 1) :
    ∃ s₁ s₂ : Multiset ℕ, (L : Multiset ℕ) = s₁ + s₂ ∧
      s₁.card = k ∧ A ≤ s₁.sum ∧ s₁.sum ≤ B := by
  classical
  rcases hstep with hlo | hhi | hG
  · let S := Finset.univ.filter (fun i : Fin L.length => i.val < k)
    rcases multiset_split_of_finset (L := L) S with ⟨s₁, s₂, hsp, hcard, hsum⟩
    exact ⟨s₁, s₂, hsp, by rw [hcard, finset_card_take hk], by rw [hsum, sum_finset_take hk]; exact hlo,
      by rw [hsum, sum_finset_take hk]; exact hmin_le⟩
  · let S := Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)
    rcases multiset_split_of_finset (L := L) S with ⟨s₁, s₂, hsp, hcard, hsum⟩
    exact ⟨s₁, s₂, hsp, by rw [hcard, finset_card_drop hk], by rw [hsum, sum_finset_drop hk]; exact hmax_ge,
      by rw [hsum, sum_finset_drop hk]; exact hhi⟩
  · have hwalk : ∀ (rem : ℕ) (S : Finset (Fin L.length)),
        S.card = k → S.sum (fun i => L[i.val]) ≤ B →
        k * L.length - S.sum (fun i => i.val) ≤ rem →
        ∃ T : Finset (Fin L.length), T.card = k ∧
          A ≤ T.sum (fun i => L[i.val]) ∧ T.sum (fun i => L[i.val]) ≤ B := by
      intro rem
      induction rem with
      | zero =>
        intro S hcard hle hrem
        have hSmax : S.sum (fun i => i.val) < k * L.length ∨ k = 0 := by
          by_cases hk0 : k = 0
          · exact Or.inr hk0
          · left
            have : S.sum (fun i => i.val) < S.sum (fun _ => L.length) :=
              Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) (fun i _ => i.isLt)
            simpa [hcard] using this
        rcases hSmax with hlt | rfl
        · omega
        · have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
          subst hS0
          have hA0 : A = 0 := by
            have := hmax_ge; simp [maxSum] at this; omega
          exact ⟨∅, rfl, by simp [hA0], by simp⟩
      | succ rem ih =>
        intro S hcard hle hrem
        by_cases hge : A ≤ S.sum (fun i => L[i.val])
        · exact ⟨S, hcard, hge, hle⟩
        · have hne : S ≠ Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val) := by
            intro heq; rw [heq, sum_finset_drop hk] at hge; exact hge hmax_ge
          rcases finset_exists_adj_step hk S hcard hne with ⟨i, hi, hi_in, hj_not⟩
          let j : Fin L.length := ⟨i.val + 1, hi⟩
          let S' := insert j (S.erase i)
          have hj_ne_i : j ≠ i := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
          have hj_not_er : j ∉ S.erase i := fun h => hj_not (Finset.mem_of_mem_erase h)
          have hcard' : S'.card = k := by
            rw [Finset.card_insert_of_notMem hj_not_er, Finset.card_erase_of_mem hi_in, hcard]
            have : 0 < k := by rw [← hcard]; exact Finset.card_pos.mpr ⟨i, hi_in⟩
            omega
          have hsum_er : (S.erase i).sum (fun x => L[x.val]) + L[i.val] = S.sum (fun x => L[x.val]) :=
            Finset.sum_erase_add S (fun x => L[x.val]) hi_in
          have hsum' : S'.sum (fun x => L[x.val]) = (S.erase i).sum (fun x => L[x.val]) + L[i.val + 1] := by
            rw [Finset.sum_insert hj_not_er]; dsimp [j]; omega
          have hgap_ij : L[i.val + 1] ≤ L[i.val] + G := hgap i.val hi
          have hle' : S'.sum (fun x => L[x.val]) ≤ B := by omega
          have hidx_er : (S.erase i).sum (fun x => x.val) + i.val = S.sum (fun x => x.val) :=
            Finset.sum_erase_add S (fun x => x.val) hi_in
          have hidx' : S'.sum (fun x => x.val) = S.sum (fun x => x.val) + 1 := by
            rw [Finset.sum_insert hj_not_er]; dsimp [j]; omega
          have hlt_tot : S.sum (fun x => x.val) < k * L.length := by
            have : S.sum (fun x => x.val) < S.sum (fun _ => L.length) :=
              Finset.sum_lt_sum_of_nonempty ⟨i, hi_in⟩ (fun x _ => x.isLt)
            simpa [hcard] using this
          exact ih S' hcard' hle' (by omega)
    let S0 := Finset.univ.filter (fun i : Fin L.length => i.val < k)
    rcases hwalk (k * L.length) S0 (finset_card_take hk) (by rw [sum_finset_take hk]; exact hmin_le) (by omega)
      with ⟨T, hTcard, hTge, hTle⟩
    rcases multiset_split_of_finset (L := L) T with ⟨s₁, s₂, hsp, hcard, hsum⟩
    exact ⟨s₁, s₂, hsp, by rw [hcard, hTcard], by rw [hsum]; exact hTge, by rw [hsum]; exact hTle⟩

private lemma minSum_add_maxSum_compl (L : List ℕ) {k : ℕ} (hk : k ≤ L.length) :
    minSum L k + maxSum L (L.length - k) = L.sum := by
  rw [minSum, maxSum, show L.length - (L.length - k) = k by omega,
    ← List.sum_append, List.take_append_drop]

private lemma minSum_mono (L : List ℕ) {j k : ℕ} (hjk : j ≤ k) : minSum L j ≤ minSum L k := by
  rw [minSum, minSum]
  have h : (L.take k).take j = L.take j := by rw [List.take_take, Nat.min_eq_left hjk]
  rw [← h]
  have := congrArg List.sum (List.take_append_drop j (L.take k))
  rw [List.sum_append] at this; omega

private lemma maxSum_mono (L : List ℕ) {j k : ℕ} (hjk : j ≤ k) : maxSum L j ≤ maxSum L k := by
  rw [maxSum, maxSum]
  have h : (L.drop (L.length - k)).drop (L.length - j - (L.length - k)) = L.drop (L.length - j) := by
    rw [List.drop_drop]; congr 1; omega
  rw [← h]
  have := congrArg List.sum (List.take_append_drop (L.length - j - (L.length - k)) (L.drop (L.length - k)))
  rw [List.sum_append] at this; omega

private lemma minSum_le_maxSum {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k ≤ L.length) :
    minSum L k ≤ maxSum L k := by
  have h1 : minSum L k = ((List.finRange k).map (fun i : Fin k => L[i.val]'(by omega))).sum := by
    rw [minSum]
    have ht : L.take k = (List.finRange k).map (fun i : Fin k => L[i.val]'(by omega)) := by
      apply List.ext_getElem
      · simp [List.length_take, Nat.min_eq_left hk]
      · intro i h1 h2; simp
    rw [ht]
  have h2 : maxSum L k = ((List.finRange k).map (fun i : Fin k => L[L.length - k + i.val]'(by omega))).sum := by
    rw [maxSum]
    have hd : L.drop (L.length - k) = (List.finRange k).map (fun i : Fin k => L[L.length - k + i.val]'(by omega)) := by
      apply List.ext_getElem
      · simp [List.length_drop]; omega
      · intro i h1 h2; simp
    rw [hd]
  rw [h1, h2]
  have hsum_le : ∀ {α : Type} (l : List α) (f g : α → ℕ),
      (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
    intro α l f g hfg
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := hfg a (by simp)
      have ht := ih (fun x hx => hfg x (by simp [hx]))
      omega
  exact hsum_le (List.finRange k) _ _ (fun i _ => by
    have hi := i.isLt
    exact list_getElem_mono_of_pairwise hsort (by omega) (by omega))

private lemma exists_max_below {P : ℕ → Prop} [DecidablePred P] {a b : ℕ}
    (hab : a ≤ b) (ha : P a) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ P k ∧ (k < b → ¬ P (k + 1)) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact ⟨0, le_rfl, le_rfl, ha, by omega⟩
  | succ b ih =>
    by_cases hPb : P (b + 1)
    · exact ⟨b + 1, hab, le_rfl, hPb, by omega⟩
    · by_cases heq : a = b + 1
      · subst heq; exact absurd ha hPb
      · rcases ih (by omega) with ⟨k, hak, hkb, hPk, hnext⟩
        refine ⟨k, hak, by omega, hPk, fun hlt => ?_⟩
        by_cases hkb' : k = b
        · subst hkb'; exact hPb
        · exact hnext (by omega)

/-- Strict unit increase of `maxSum` for positive lists when `k < L.length`. -/
private lemma maxSum_succ_ge_add_one {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x)
    {k : ℕ} (hk : k < L.length) :
    maxSum L k + 1 ≤ maxSum L (k + 1) := by
  have hi : L.length - (k + 1) < L.length := by omega
  have hdrop : L.drop (L.length - (k + 1)) =
      L[L.length - (k + 1)]'hi :: L.drop (L.length - (k + 1) + 1) :=
    List.drop_eq_getElem_cons hi
  have hidx : L.length - (k + 1) + 1 = L.length - k := by omega
  simp only [maxSum]
  rw [hdrop, hidx, List.sum_cons]
  have h1 : 1 ≤ L[L.length - (k + 1)]'hi := hpos _ (List.getElem_mem hi)
  omega

/-- Lower bound `2 * k ≤ maxSum L k` when every element of `L` is `≥ 2`. -/
private lemma maxSum_ge_two_mul {L : List ℕ} (h2 : ∀ x ∈ L, 2 ≤ x) {k : ℕ} (hk : k ≤ L.length) :
    2 * k ≤ maxSum L k := by
  have haux : ∀ (l : List ℕ), (∀ x ∈ l, 2 ≤ x) → 2 * l.length ≤ l.sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons, List.sum_cons]
      have ha := hl a (by simp)
      have ht := ih (fun x hx => hl x (by simp [hx]))
      omega
  have hdrop := haux (L.drop (L.length - k)) (fun x hx => h2 x (List.mem_of_mem_drop hx))
  rw [List.length_drop, show L.length - (L.length - k) = k by omega] at hdrop
  exact hdrop

/-- Pointwise comparison of equal-length lists implies sum comparison. -/
private lemma list_sum_le_of_getElem_le {A B : List ℕ} (hAB : A.length = B.length)
    (hle : ∀ i (hi : i < A.length), A[i]'hi ≤ B[i]'(hAB ▸ hi)) : A.sum ≤ B.sum := by
  induction A generalizing B with
  | nil => cases B <;> simp_all
  | cons a as ih =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      simp only [List.sum_cons]
      have h0 : a ≤ b := hle 0 (Nat.zero_lt_succ _)
      have htl : as.sum ≤ bs.sum := ih (Nat.succ.inj hAB) (fun i hi => hle (i + 1) (Nat.succ_lt_succ hi))
      omega

/-- Head Golden Crossing for sorted lists: `minSum L (k + 1) ≤ maxSum L k + L[0]`. -/
private lemma head_golden_crossing {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k : ℕ} (hk : k < L.length) :
    minSum L (k + 1) ≤ maxSum L k + L[0]'(by omega) := by
  have htake : L.take (k + 1) = L[0]'(by omega) :: (L.tail).take k := by
    cases L with
    | nil => simp at hk
    | cons a t => simp
  rw [minSum, htake, List.sum_cons, maxSum]
  suffices h : ((L.tail).take k).sum ≤ (L.drop (L.length - k)).sum by omega
  have hlen1 : ((L.tail).take k).length = k := by
    rw [List.length_take, List.length_tail]; omega
  have hlen2 : (L.drop (L.length - k)).length = k := by
    rw [List.length_drop]; omega
  apply list_sum_le_of_getElem_le (by omega)
  intro i hi
  rw [hlen1] at hi
  rw [List.getElem_take, List.getElem_tail, List.getElem_drop]
  exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)

private lemma perm_apply_apply_of_oL_two {d : ℕ} {p : Perm (Fin d)} {u : Fin d}
    (h2 : oL p u = 2) : p (p u) = u ∧ p u ≠ u := by
  have hne : p u ≠ u := fun hf => by have := (oL_eq_one_iff p u).mpr hf; omega
  have hcy : (p.cycleOf u).IsCycle := Equiv.Perm.isCycle_cycleOf p hne
  have hord : orderOf (p.cycleOf u) = 2 := by
    rw [Equiv.Perm.IsCycle.orderOf hcy, ← oL_eq_card_cycleOf hne]; exact h2
  have hpow : (p.cycleOf u) ^ 2 = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hpp : (p ^ 2) u = u := by
    have := congrArg (fun q : Perm (Fin d) => q u) hpow
    simpa [Equiv.Perm.cycleOf_pow_apply_self] using this
  exact ⟨by simpa [sq] using hpp, hne⟩

private lemma sameCycle_eq_or_apply_of_oL_two {d : ℕ} {p : Perm (Fin d)} {u v : Fin d}
    (h2 : oL p u = 2) (hsc : p.SameCycle u v) : v = u ∨ v = p u := by
  rcases perm_apply_apply_of_oL_two h2 with ⟨hpp, _⟩
  rcases hsc with ⟨k, rfl⟩
  have hpow : ∀ n : ℕ, (p ^ n) u = u ∨ (p ^ n) u = p u := by
    intro n; induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h, hpp])
  have hinv : p⁻¹ u = p u := by rw [inv_eq_iff_eq]; exact hpp.symm
  cases k with
  | ofNat n => simpa using hpow n
  | negSucc n =>
    have hneg : ∀ m : ℕ, (p⁻¹ ^ m) u = u ∨ (p⁻¹ ^ m) u = p u := by
      intro m; induction m with
      | zero => exact Or.inl rfl
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with h | h
        · exact Or.inr (by rw [h, hinv])
        · exact Or.inl (by rw [h, perm_inv_apply])
    simpa [zpow_negSucc, inv_pow] using hneg (n + 1)

private lemma multiset_card_erase_eq {α : Type*} [DecidableEq α] {s : Multiset α} {a : α}
    (h : a ∈ s) : (s.erase a).card = s.card - 1 := by
  rw [Multiset.card_erase_of_mem h, Nat.pred_eq_sub_one]

/-- Genus-0 multi-tree with TWO disjoint marked edges `(w₁, v₁)` and `(w₂, v₂)`
    (lying on distinct `y`-cycles and distinct `z`-cycles). -/
private def HasMultiTreeTwoEdges (d : ℕ) (b c : Multiset ℕ) (w₁ v₁ w₂ v₂ : ℕ) : Prop :=
  ∃ x y z : Perm (Fin d), ∃ u₁ u₂ : Fin d,
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u₁ = w₁ ∧ oL z u₁ = v₁ ∧
    oL y u₂ = w₂ ∧ oL z u₂ = v₂ ∧
    ¬ y.SameCycle u₁ u₂ ∧ ¬ z.SameCycle u₁ u₂

/-- Arbitrary-face map with TWO disjoint marked edges `(w₁, v₁)` and `(w₂, v₂)`. -/
private def HasTwoEdges (d : ℕ) (a b c : Multiset ℕ) (w₁ v₁ w₂ v₂ : ℕ) : Prop :=
  ∃ x y z : Perm (Fin d), ∃ u₁ u₂ : Fin d,
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u₁ = w₁ ∧ oL z u₁ = v₁ ∧
    oL y u₂ = w₂ ∧ oL z u₂ = v₂ ∧
    ¬ y.SameCycle u₁ u₂ ∧ ¬ z.SameCycle u₁ u₂

private lemma hasMultiTreeTwoEdges_cast {d d' : ℕ} (hd : d = d') {b c : Multiset ℕ}
    {w₁ v₁ w₂ v₂ : ℕ} (h : HasMultiTreeTwoEdges d b c w₁ v₁ w₂ v₂) :
    HasMultiTreeTwoEdges d' b c w₁ v₁ w₂ v₂ := by
  subst hd; exact h

private lemma hasMultiTreeTwoEdges_swap_edges {d : ℕ} {b c : Multiset ℕ} {w₁ v₁ w₂ v₂ : ℕ}
    (h : HasMultiTreeTwoEdges d b c w₁ v₁ w₂ v₂) :
    HasMultiTreeTwoEdges d b c w₂ v₂ w₁ v₁ := by
  rcases h with ⟨x, y, z, u₁, u₂, hxyz, htr, hfx, hfy, hfz, hy1, hz1, hy2, hz2, hny, hnz⟩
  exact ⟨x, y, z, u₂, u₁, hxyz, htr, hfx, hfy, hfz, hy2, hz2, hy1, hz1,
    fun hc => hny hc.symm, fun hc => hnz hc.symm⟩

private lemma hasMultiTreeTwoEdges_symm {d : ℕ} {b c : Multiset ℕ} {w₁ v₁ w₂ v₂ : ℕ}
    (h : HasMultiTreeTwoEdges d b c w₁ v₁ w₂ v₂) :
    HasMultiTreeTwoEdges d c b v₁ w₁ v₂ w₂ := by
  rcases h with ⟨x, y, z, u₁, u₂, hxyz, htr, hfx, hfy, hfz, hy1, hz1, hy2, hz2, hny, hnz⟩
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
      rcases hg with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({g⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x⁻¹, z⁻¹, g⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x⁻¹, g⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    intro i j
    rcases htr i j with ⟨g, hg, hij⟩
    exact ⟨g, hsub hg, hij⟩
  have hfx' : fullCycleType x⁻¹ =
      (c.card + b.card - 1) ::ₘ Multiset.replicate (d - (c.card + b.card - 1)) 1 := by
    rw [fullCycleType_inv, hfx, add_comm c.card b.card]
  exact ⟨x⁻¹, z⁻¹, y⁻¹, u₁, u₂, hxyz', htr', hfx',
    by rw [fullCycleType_inv, hfz], by rw [fullCycleType_inv, hfy],
    by rw [oL_inv, hz1], by rw [oL_inv, hy1],
    by rw [oL_inv, hz2], by rw [oL_inv, hy2],
    fun hc => hnz ((sameCycle_inv_iff z u₁ u₂).mp hc),
    fun hc => hny ((sameCycle_inv_iff y u₁ u₂).mp hc)⟩

private lemma hasTwoEdges_of_multiTreeTwoEdges {d : ℕ} {b c : Multiset ℕ} {w₁ v₁ w₂ v₂ : ℕ}
    (h : HasMultiTreeTwoEdges d b c w₁ v₁ w₂ v₂) :
    HasTwoEdges d ((b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1)
      b c w₁ v₁ w₂ v₂ := by
  rcases h with ⟨x, y, z, u₁, u₂, rest⟩
  exact ⟨x, y, z, u₁, u₂, rest⟩

private lemma hasEdgeAt_of_r1Edge {d f : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (h : HasR1Edge d f b c w v) :
    HasEdgeAt d (f ::ₘ Multiset.replicate (d - f) 1) b c w v := by
  rcases h with ⟨x, y, z, u, rest⟩
  exact ⟨x, y, z, u, rest⟩

private lemma multiset_pair_eq_add (a b : ℕ) : ({a, b} : Multiset ℕ) = {a} + {b} := by
  rw [Multiset.singleton_add]; rfl

private lemma finset_inv_mem_of_mapsTo {α : Type*} [DecidableEq α] (S : Finset α) (a : Perm α)
    (hmaps : ∀ v ∈ S, a v ∈ S) {u : α} (hu : u ∈ S) : a⁻¹ u ∈ S := by
  have hsub : S.image a ⊆ S := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩; exact hmaps v hv
  have hcard : S.card ≤ (S.image a).card := by
    rw [Finset.card_image_of_injective S a.injective]
  have heq : S.image a = S := Finset.eq_of_subset_of_card_le hsub hcard
  have hu' : u ∈ S.image a := by rw [heq]; exact hu
  rcases Finset.mem_image.mp hu' with ⟨v, hv, hav⟩
  rw [← hav, perm_inv_apply]; exact hv

/-- Helper: in any genus-0 multi-tree (`fullCycleType x = f ::ₘ replicate (d - f) 1`),
    `oL x v = f` whenever `v` is NOT fixed by `x` (`x v ≠ v`). -/
private lemma oL_eq_f_of_multiTree {d f : ℕ} {x : Perm (Fin d)}
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    {v : Fin d} (hxv : x v ≠ v) : oL x v = f := by
  have hmem : oL x v ∈ fullCycleType x := oL_mem_fullCycleType x v
  rw [hfx, Multiset.mem_cons] at hmem
  rcases hmem with h | h
  · exact h
  · exfalso
    have h1 : oL x v = 1 := Multiset.eq_of_mem_replicate h
    exact hxv ((oL_eq_one_iff x v).mp h1)

/-- If `oL p u = 2`, then `p (p u) = u`. -/
private lemma apply_apply_of_oL_two {d : ℕ} {p : Perm (Fin d)} {u : Fin d}
    (h2 : oL p u = 2) : p (p u) = u := by
  have hne : p u ≠ u := fun h => by have := (oL_eq_one_iff p u).mpr h; omega
  have hsc : p.SameCycle u (p (p u)) := sameCycle_of_nat_pow (k := 2) (by simp [pow_two])
  rcases sameCycle_eq_or_apply_of_oL_two h2 hsc with h | h
  · exact h
  · exact absurd (p.injective h) hne

/-- For any positive multiset `M`, `2 * M.card ≤ M.sum + M.count 1`. -/
private lemma multiset_sum_add_count1_ge_two_card (M : Multiset ℕ)
    (hpos : ∀ x ∈ M, 0 < x) : 2 * M.card ≤ M.sum + M.count 1 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    have ih' := ih (fun x hx => hpos x (Multiset.mem_cons_of_mem hx))
    by_cases ha1 : a = 1
    · subst ha1
      simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons_self]
      omega
    · simp only [Multiset.card_cons, Multiset.sum_cons,
        Multiset.count_cons_of_ne (Ne.symm ha1)]
      omega

/-- In a transitive triple `(x, y, z)`, if `u₁` and `u₂` lie on distinct `z`-cycles,
    then `u₁`'s `z`-cycle contains a dart `u` with `x (y u) ≠ y u`. -/
private lemma exists_nonfixed_on_z_cycle {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    {u₁ u₂ : Fin d} (hnz : ¬ z.SameCycle u₁ u₂) :
    ∃ u : Fin d, z.SameCycle u₁ u ∧ x (y u) ≠ y u := by
  by_contra hall
  push Not at hall
  have hy_eq_zinv : ∀ u : Fin d, z.SameCycle u₁ u → y u = z⁻¹ u := by
    intro u hu
    have h1 : (x * y * z) (z⁻¹ u) = z⁻¹ u := by rw [hxyz]; rfl
    simp only [Perm.mul_apply, perm_apply_inv] at h1
    rw [hall u hu] at h1
    exact h1
  have hstab : ∀ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))),
      ∀ u : Fin d, z.SameCycle u₁ u → z.SameCycle u₁ (g u) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; intro u hu
        have hzu : z.SameCycle u₁ (z u) := hu.trans ⟨1, rfl⟩
        have hyzu : y (z u) = u := by rw [hy_eq_zinv (z u) hzu, perm_inv_apply]
        have h1 : x u = u := by
          have := hall (z u) hzu; rwa [hyzu] at this
        rwa [h1]
      · rw [hg]; intro u hu; rw [hy_eq_zinv u hu]; exact hu.trans ⟨-1, rfl⟩
      · rw [hg]; intro u hu; exact hu.trans ⟨1, rfl⟩
    | one => intro u hu; exact hu
    | mul a b _ _ ha hb => intro u hu; exact ha (b u) (hb u hu)
    | inv a _ ha =>
      intro u hu
      have hmaps : ∀ v ∈ orbSet z u₁, a v ∈ orbSet z u₁ :=
        fun v hv => mem_orbSet.mpr (ha v (mem_orbSet.mp hv))
      exact mem_orbSet.mp (finset_inv_mem_of_mapsTo (orbSet z u₁) a hmaps (mem_orbSet.mpr hu))
  rcases htr u₁ u₂ with ⟨g, hg, hgu⟩
  exact hnz (by rw [← hgu]; exact hstab g hg u₁ (SameCycle.refl z u₁))

/-- In a transitive triple `(x, y, z)` on `Fin d` with `3 ≤ d`, if `oL y u = 2` and `oL z u = 2`,
    then neither `u` nor `z u` is fixed by `x` (otherwise `{u, z u}` would be invariant). -/
private lemma x_ne_self_of_22_edge {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (hd3 : 3 ≤ d)
    {u : Fin d} (hy2 : oL y u = 2) (hz2 : oL z u = 2) :
    x u ≠ u ∧ x (z u) ≠ z u := by
  have hzu_ne : z u ≠ u := fun h => by
    have := (oL_eq_one_iff z u).mpr h; omega
  have hzzu : z (z u) = u := apply_apply_of_oL_two hz2
  have hyyu : y (y u) = u := apply_apply_of_oL_two hy2
  have hinv_aux : y u ≠ z u := by
    intro hyz
    have hinv : ∀ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))),
        g u = u ∨ g u = z u := by
      have hset : ∀ g ∈ ({x, y, z} : Set (Perm (Fin d))),
          (g u = u ∨ g u = z u) ∧ (g (z u) = u ∨ g (z u) = z u) := by
        intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with hg | hg | hg
        · rw [hg]
          have hx1 : x (z u) = z u := by
            have h2 : (x * y * z) (z u) = z u := by rw [hxyz]; rfl
            simp only [Perm.mul_apply, hzzu, hyz] at h2
            exact h2
          have hx0 : x u = u := by
            have h1 : (x * y * z) u = u := by rw [hxyz]; rfl
            simp only [Perm.mul_apply, ← hyz, hyyu] at h1
            exact h1
          exact ⟨Or.inl hx0, Or.inr hx1⟩
        · rw [hg]; exact ⟨Or.inr hyz, Or.inl (by rw [← hyz, hyyu])⟩
        · rw [hg]; exact ⟨Or.inr rfl, Or.inl hzzu⟩
      let S : Set (Fin d) := {u, z u}
      have hstab : ∀ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))),
          g u ∈ S ∧ g (z u) ∈ S := by
        intro g hg
        induction hg using Subgroup.closure_induction with
        | mem g hg =>
          rcases hset g hg with ⟨h1, h2⟩
          exact ⟨by simpa [S] using h1, by simpa [S] using h2⟩
        | one => exact ⟨by simp [S], by simp [S]⟩
        | mul a b _ _ ha hb =>
          constructor
          · simp only [Perm.mul_apply]
            rcases hb.1 with hb1 | hb1 <;> rw [hb1]
            · exact ha.1
            · exact ha.2
          · simp only [Perm.mul_apply]
            rcases hb.2 with hb2 | hb2 <;> rw [hb2]
            · exact ha.1
            · exact ha.2
        | inv a _ ha =>
          have hsurj : ∀ t ∈ S, ∃ s ∈ S, a s = t := by
            by_cases h1 : a u = u
            · have h2 : a (z u) = z u := by
                rcases ha.2 with h2 | h2
                · exact absurd (a.injective (h2.trans h1.symm)) hzu_ne
                · exact h2
              intro t ht; rcases ht with ht | ht
              · rw [ht]; exact ⟨u, Or.inl rfl, h1⟩
              · rw [ht]; exact ⟨z u, Or.inr rfl, h2⟩
            · have h1' : a u = z u := (ha.1).resolve_left h1
              have h2 : a (z u) = u := by
                rcases ha.2 with h2 | h2
                · exact h2
                · exact absurd (a.injective (h2.trans h1'.symm)) hzu_ne
              intro t ht; rcases ht with ht | ht
              · rw [ht]; exact ⟨z u, Or.inr rfl, h2⟩
              · rw [ht]; exact ⟨u, Or.inl rfl, h1'⟩
          constructor
          · rcases hsurj u (Or.inl rfl) with ⟨s, hs, has⟩
            rw [← has, perm_inv_apply]; exact hs
          · rcases hsurj (z u) (Or.inr rfl) with ⟨s, hs, has⟩
            rw [← has, perm_inv_apply]; exact hs
      intro g hg
      exact (hstab g hg).1
    have hex : ∃ v : Fin d, v ≠ u ∧ v ≠ z u := by
      by_contra hall
      push Not at hall
      have hcard : Fintype.card (Fin d) ≤ ({u, z u} : Finset (Fin d)).card := by
        refine Finset.card_le_card ?_
        intro v _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : v = u
        · exact Or.inl h1
        · exact Or.inr (hall v h1)
      have hle2 : ({u, z u} : Finset (Fin d)).card ≤ 2 := Finset.card_le_two
      simp only [Fintype.card_fin] at hcard
      omega
    rcases hex with ⟨v, hvu, hvz⟩
    rcases htr u v with ⟨g, hg, hguv⟩
    rcases hinv g hg with h1 | h1 <;> rw [hguv] at h1
    · exact hvu h1
    · exact hvz h1
  constructor
  · intro hxu
    have h1 : (x * y * z) u = u := by rw [hxyz]; rfl
    simp only [Perm.mul_apply] at h1
    have hyzu : y (z u) = u := x.injective (h1.trans hxu.symm)
    have hyz : y u = z u := y.injective (by rw [hyyu, hyzu])
    exact hinv_aux hyz
  · intro hxzu
    have h1 : (x * y * z) (z u) = z u := by rw [hxyz]; rfl
    simp only [Perm.mul_apply, hzzu] at h1
    have hyz : y u = z u := x.injective (h1.trans hxzu.symm)
    exact hinv_aux hyz

/-- `lift_opA` on `u₁` (preserving `u₂`, incrementing `w₁` and `v₁` by `+1` and `d` by `+1`). -/
private lemma twoEdges_lift_opA_first {d w₁ v₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ}
    (hfd : b_rem.card + c_rem.card + 3 ≤ d)
    (ht : HasMultiTreeTwoEdges d (w₁ ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) w₁ v₁ w₂ v₂) :
    HasMultiTreeTwoEdges (d + 1) ((w₁ + 1) ::ₘ w₂ ::ₘ b_rem) ((v₁ + 1) ::ₘ v₂ ::ₘ c_rem)
      (w₁ + 1) (v₁ + 1) w₂ v₂ := by
  rcases ht with ⟨x, y, z, u₁, u₂, hxyz, htr, hfx, hfy, hfz, hy1, hz1, hy2, hz2, hny, hnz⟩
  obtain ⟨hxyz', htr', hfx', hfy', hfz', hy_ne, hy_eq, hz_ne, hz_eq⟩ :=
    lift_opA hxyz htr u₁
  have hcard : (w₁ ::ₘ w₂ ::ₘ b_rem).card + (v₁ ::ₘ v₂ ::ₘ c_rem).card - 1 =
      b_rem.card + c_rem.card + 3 := by
    simp only [Multiset.card_cons]; omega
  have hcard' : ((w₁ + 1) ::ₘ w₂ ::ₘ b_rem).card + ((v₁ + 1) ::ₘ v₂ ::ₘ c_rem).card - 1 =
      b_rem.card + c_rem.card + 3 := by
    simp only [Multiset.card_cons]; omega
  refine ⟨_, _, _, u₁.succ, u₂.succ, hxyz', htr', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard', hfx', hfx, hcard]
    have hrep : d + 1 - (b_rem.card + c_rem.card + 3) =
        (d - (b_rem.card + c_rem.card + 3)) + 1 := by omega
    rw [hrep, Multiset.replicate_add, Multiset.replicate_one, Multiset.cons_add]
  · rw [hfy, hy1] at hfy'
    have hc : fullCycleType (swap u₁.succ 0 * ext0 y) + {w₁} =
        ((w₁ + 1) ::ₘ w₂ ::ₘ b_rem) + {w₁} := by
      rw [hfy']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  · rw [hfz, hz1] at hfz'
    have hc : fullCycleType (ext0 z * swap u₁.succ 0) + {v₁} =
        ((v₁ + 1) ::ₘ v₂ ::ₘ c_rem) + {v₁} := by
      rw [hfz']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  · rw [(hy_eq u₁ (SameCycle.refl y u₁)).1, hy1]
  · rw [(hz_eq u₁ (SameCycle.refl z u₁)).1, hz1]
  · rw [(hy_ne u₂ hny).1, hy2]
  · rw [(hz_ne u₂ hnz).1, hz2]
  · exact (hy_ne u₂ hny).2
  · exact (hz_ne u₂ hnz).2

/-- `lift_opW` on `u₁` when `d = f` (`fullCycleType x = {d - 1}`), adding `1` to `c_rem`
    and incrementing `w₁ - 1 ↦ w₁` and `d - 1 ↦ d`. -/
private lemma twoEdges_lift_opW_first {d w₁ v₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw₁ : 2 ≤ w₁) (hdf : b_rem.card + c_rem.card + 4 = d)
    (ht : HasMultiTreeTwoEdges (d - 1) ((w₁ - 1) ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem)
      (w₁ - 1) v₁ w₂ v₂) :
    HasMultiTreeTwoEdges d (w₁ ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ (1 ::ₘ c_rem)) w₁ v₁ w₂ v₂ := by
  rcases ht with ⟨x, y, z, u₁, u₂, hxyz, htr, hfx, hfy, hfz, hy1, hz1, hy2, hz2, hny, hnz⟩
  have hcard_old : ((w₁ - 1) ::ₘ w₂ ::ₘ b_rem).card + (v₁ ::ₘ v₂ ::ₘ c_rem).card - 1 = d - 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_old, Nat.sub_self, Multiset.replicate_zero] at hfx
  have hox : oL x (y u₁) = d - 1 := oL_eq_of_fullCycleType_singleton hfx (y u₁)
  obtain ⟨hxyz', htr', hfx', hfy', hfz', _, _, _, hy_ne, hy_eq, hz_eq⟩ :=
    lift_opW hxyz htr u₁
  apply hasMultiTreeTwoEdges_cast (show (d - 1) + 1 = d by omega)
  have hcard_new : (w₁ ::ₘ w₂ ::ₘ b_rem).card + (v₁ ::ₘ v₂ ::ₘ (1 ::ₘ c_rem)).card - 1 =
      (d - 1) + 1 := by
    simp only [Multiset.card_cons]; omega
  refine ⟨_, _, _, u₁.succ, u₂.succ, hxyz', htr', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard_new, Nat.sub_self, Multiset.replicate_zero]
    rw [hfx, hox] at hfx'
    exact add_right_cancel (by rw [hfx']; simp only [← Multiset.singleton_add]; abel)
  · rw [hfy, hy1, show w₁ - 1 + 1 = w₁ by omega] at hfy'
    have hc : fullCycleType (ext0 y * swap u₁.succ 0) + {w₁ - 1} =
        (w₁ ::ₘ w₂ ::ₘ b_rem) + {w₁ - 1} := by
      rw [hfy']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  · rw [hfz', hfz]; simp only [← Multiset.singleton_add]; abel
  · rw [(hy_eq u₁ (SameCycle.refl y u₁)).1, hy1]; omega
  · rw [(hz_eq u₁).1, hz1]
  · rw [(hy_ne u₂ hny).1, hy2]
  · rw [(hz_eq u₂).1, hz2]
  · exact (hy_ne u₂ hny).2
  · intro hsc; exact hnz (((hz_eq u₁).2 u₂).mp hsc)

/-- Boundary-leaf wrapper (`w₁ = 1`): peels `(1, v₁)` via `lift_opB` from `HasMultiTreeEdgeAt`
    on `(w₂, v₂)` with `(v₁ - 1) ::ₘ c_rem`. -/
private lemma twoEdges_of_w1_eq_one {d v₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv₁ : 2 ≤ v₁) (_hw₂ : 1 ≤ w₂) (_hv₂ : 1 ≤ v₂)
    (hfd : b_rem.card + c_rem.card + 3 ≤ d)
    (ht : HasMultiTreeEdgeAt (d - 1) (w₂ ::ₘ b_rem) (v₂ ::ₘ (v₁ - 1) ::ₘ c_rem) w₂ v₂) :
    HasMultiTreeTwoEdges d (1 ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) 1 v₁ w₂ v₂ := by
  rcases ht with ⟨x, y, z, u₂, hxyz, htr, hfx, hfy, hfz, hy2, hz2⟩
  obtain ⟨u₁, hnz_u2, hzu₁⟩ :=
    exists_other_elem_of_fullCycleType z u₂ (k := v₁ - 1) (rest := c_rem) (by rw [hz2]; exact hfz)
  have hnz : ¬ z.SameCycle u₁ u₂ := fun h => hnz_u2 h.symm
  rcases exists_nonfixed_on_z_cycle hxyz htr hnz with ⟨u, hsc_u, hxyu⟩
  have hzu : oL z u = v₁ - 1 := by rw [← oL_of_sameCycle hsc_u, hzu₁]
  have hnz' : ¬ z.SameCycle u u₂ := fun h => hnz (hsc_u.trans h)
  have hf_old : (w₂ ::ₘ b_rem).card + (v₂ ::ₘ (v₁ - 1) ::ₘ c_rem).card - 1 =
      b_rem.card + c_rem.card + 2 := by
    simp only [Multiset.card_cons]; omega
  have hox : oL x (y u) = b_rem.card + c_rem.card + 2 := by
    rw [hf_old] at hfx
    exact oL_eq_f_of_multiTree hfx hxyu
  obtain ⟨hxyz', htr', hfx', hfy', hfz', hy0, hz0, hsc0, hz_ne, _, hy_eq⟩ :=
    lift_opB hxyz htr u
  apply hasMultiTreeTwoEdges_cast (show (d - 1) + 1 = d by omega)
  have hcard' : (1 ::ₘ w₂ ::ₘ b_rem).card + (v₁ ::ₘ v₂ ::ₘ c_rem).card - 1 =
      b_rem.card + c_rem.card + 3 := by
    simp only [Multiset.card_cons]; omega
  refine ⟨_, _, _, (0 : Fin ((d - 1) + 1)), u₂.succ, hxyz', htr', ?_, ?_, ?_, hy0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf_old] at hfx
    rw [hcard']
    rw [hfx, hox] at hfx'
    have hrep : (d - 1) + 1 - (b_rem.card + c_rem.card + 3) =
        d - 1 - (b_rem.card + c_rem.card + 2) := by omega
    rw [hrep]
    have hc : fullCycleType (ext0 x * swap (y u).succ 0) + {b_rem.card + c_rem.card + 2} =
        ((b_rem.card + c_rem.card + 3) ::ₘ
          Multiset.replicate (d - 1 - (b_rem.card + c_rem.card + 2)) 1) +
        {b_rem.card + c_rem.card + 2} := by
      rw [hfx']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  · rw [hfy', hfy]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, hzu, show v₁ - 1 + 1 = v₁ by omega] at hfz'
    have hc : fullCycleType (swap u.succ 0 * ext0 z) + {v₁ - 1} =
        (v₁ ::ₘ v₂ ::ₘ c_rem) + {v₁ - 1} := by
      rw [hfz']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  · rw [hz0, hzu]; omega
  · rw [(hy_eq u₂).1, hy2]
  · rw [(hz_ne u₂ hnz').1, hz2]
  · exact fun hsc => ext0_not_sameCycle_zero y u₂ hsc.symm
  · intro hsc; exact (hz_ne u₂ hnz').2 (hsc0.trans hsc)

/-- Symmetric boundary-leaf wrapper (`v₁ = 1`). -/
private lemma twoEdges_of_v1_eq_one {d w₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw₁ : 2 ≤ w₁) (hw₂ : 1 ≤ w₂) (hv₂ : 1 ≤ v₂)
    (hfd : b_rem.card + c_rem.card + 3 ≤ d)
    (ht : HasMultiTreeEdgeAt (d - 1) (w₂ ::ₘ (w₁ - 1) ::ₘ b_rem) (v₂ ::ₘ c_rem) w₂ v₂) :
    HasMultiTreeTwoEdges d (w₁ ::ₘ w₂ ::ₘ b_rem) (1 ::ₘ v₂ ::ₘ c_rem) w₁ 1 w₂ v₂ :=
  hasMultiTreeTwoEdges_symm (twoEdges_of_w1_eq_one hw₁ hv₂ hw₂ (by omega) (edgeAt_symm ht))

/-- Singleton-white genus-0 star with two black cycles `{v₁, v₂}`. -/
private lemma edgeAt_star_B {d v₁ v₂ : ℕ} (hv₁ : 1 ≤ v₁) (hv₂ : 1 ≤ v₂) (hs : v₁ + v₂ = d) :
    HasMultiTreeEdgeAt d {d} {v₁, v₂} d v₁ := by
  have hr : HasR1 d 2 {d} {v₁, v₂} :=
    hasR1_star_left 0 (by omega) (by omega) (by simp)
      (fun y hy => by
        simp at hy
        rcases hy with rfl | rfl <;> omega)
      (by simp; omega) (by simp)
  rcases hasR1Edge_of_star_left (v := v₁) (cr := {v₂}) hr with
    ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  refine ⟨x, y, z, u, hxyz, htr, ?_, hfy, hfz, hyu, hzu⟩
  simpa using hfx

/-- Exact `f = 3` base (`b_rem = 0, c_rem = 0`, `w₁ + w₂ = v₁ + v₂ = d ≥ 3`, `w₁ ≠ v₁`):
    built by strong induction on `d` (peeling `lift_opA` whenever all four parts are `≥ 2`,
    and closing the 1-endpoint base via `twoEdges_of_w1_eq_one` + `edgeAt_star_B`). -/
private lemma twoEdges_f3 :
    ∀ (d : ℕ) {w₁ v₁ w₂ v₂ : ℕ},
    1 ≤ w₁ → 1 ≤ v₁ → 1 ≤ w₂ → 1 ≤ v₂ →
    3 ≤ w₁ + v₁ → 3 ≤ w₂ + v₂ →
    w₁ + w₂ = d → v₁ + v₂ = d → w₁ ≠ v₁ →
    HasMultiTreeTwoEdges d {w₁, w₂} {v₁, v₂} w₁ v₁ w₂ v₂ := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w₁ v₁ w₂ v₂ hw1 hv1 hw2 hv2 hwv1 hwv2 hbs hcs hne
    by_cases hw1_1 : w₁ = 1
    · subst hw1_1
      have hsub : HasMultiTreeEdgeAt (d - 1) {w₂} {v₂, v₁ - 1} w₂ v₂ := by
        rw [show w₂ = d - 1 by omega]
        exact edgeAt_star_B hv2 (by omega) (by omega)
      exact twoEdges_of_w1_eq_one (by omega) hw2 hv2 (by simp; omega) hsub
    by_cases hv1_1 : v₁ = 1
    · subst hv1_1
      have hsub : HasMultiTreeEdgeAt (d - 1) {w₂, w₁ - 1} {v₂} w₂ v₂ := by
        rw [show v₂ = d - 1 by omega]
        exact edgeAt_symm (edgeAt_star_B hw2 (by omega) (by omega))
      exact twoEdges_of_v1_eq_one (by omega) hw2 hv2 (by simp; omega) hsub
    by_cases hw2_1 : w₂ = 1
    · subst hw2_1
      have hsub : HasMultiTreeEdgeAt (d - 1) {w₁} {v₁, v₂ - 1} w₁ v₁ := by
        rw [show w₁ = d - 1 by omega]
        exact edgeAt_star_B hv1 (by omega) (by omega)
      have hres := hasMultiTreeTwoEdges_swap_edges
        (twoEdges_of_w1_eq_one (by omega) hw1 hv1 (by simp; omega) hsub)
      rwa [Multiset.cons_swap 1 w₁, Multiset.cons_swap v₂ v₁] at hres
    by_cases hv2_1 : v₂ = 1
    · subst hv2_1
      have hsub : HasMultiTreeEdgeAt (d - 1) {w₁, w₂ - 1} {v₁} w₁ v₁ := by
        rw [show v₁ = d - 1 by omega]
        exact edgeAt_symm (edgeAt_star_B hw1 (by omega) (by omega))
      have hres := hasMultiTreeTwoEdges_swap_edges
        (twoEdges_of_v1_eq_one (by omega) hw1 hv1 (by simp; omega) hsub)
      rwa [Multiset.cons_swap w₂ w₁, Multiset.cons_swap 1 v₁] at hres
    have hsub := ih (d - 1) (by omega) (w₁ := w₁ - 1) (v₁ := v₁ - 1) (w₂ := w₂) (v₂ := v₂)
      (by omega) (by omega) hw2 hv2 (by omega) hwv2 (by omega) (by omega) (by omega)
    have hlift := twoEdges_lift_opA_first (b_rem := 0) (c_rem := 0) (by simp; omega) hsub
    have hres := hasMultiTreeTwoEdges_cast (show d - 1 + 1 = d by omega) hlift
    simpa [show w₁ - 1 + 1 = w₁ by omega, show v₁ - 1 + 1 = v₁ by omega] using hres

/-- Case 2 helper for `universal_multiTree_twoEdges`: `(w₁, v₁, w₂, v₂) = (2, 2, 2, 2)` via
    `subdiv_z2_add_y2` applied to `universal_multiTree_edgeAt (d - 2) (2 ::ₘ b_rem) (2 ::ₘ c_rem) 2 2`. -/
private lemma twoEdges_2222 {d : ℕ} {b_rem c_rem : Multiset ℕ}
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbs : 2 + 2 + b_rem.sum = d) (hcs : 2 + 2 + c_rem.sum = d)
    (hfd : b_rem.card + c_rem.card + 3 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem) :
    HasMultiTreeTwoEdges d (2 ::ₘ 2 ::ₘ b_rem) (2 ::ₘ 2 ::ₘ c_rem) 2 2 2 2 := by
  have hd_ge5 : 5 ≤ d := by
    rcases h1 with h1b | h1c
    · have := Multiset.le_sum_of_mem h1b; omega
    · have := Multiset.le_sum_of_mem h1c; omega
  have hf_sub : 3 ≤ b_rem.card + c_rem.card + 1 := by
    rcases h1 with h1b | h1c
    · have hc1 : 1 ≤ b_rem.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem h1b)
      have hc2 : 1 ≤ c_rem.card := by
        by_contra h0
        have hc0 : c_rem = 0 := Multiset.card_eq_zero.mp (by omega)
        subst hc0; simp at hcs
        have := Multiset.le_sum_of_mem h1b; omega
      omega
    · have hc1 : 1 ≤ c_rem.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem h1c)
      have hc2 : 1 ≤ b_rem.card := by
        by_contra h0
        have hb0 : b_rem = 0 := Multiset.card_eq_zero.mp (by omega)
        subst hb0; simp at hbs
        have := Multiset.le_sum_of_mem h1c; omega
      omega
  have hcard' : (2 ::ₘ 2 ::ₘ b_rem).card + (2 ::ₘ 2 ::ₘ c_rem).card - 1 =
      b_rem.card + c_rem.card + 3 := by
    simp only [Multiset.card_cons]; omega
  have hrep : (d - 2) + 2 - (b_rem.card + c_rem.card + 3) =
      d - 2 - (b_rem.card + c_rem.card + 1) := by omega
  have hsub : HasMultiTreeEdgeAt (d - 2) (2 ::ₘ b_rem) (2 ::ₘ c_rem) 2 2 :=
    universal_multiTree_edgeAt (d - 2) hf_sub (by omega) (by omega) (by omega)
      hbr_pos hcr_pos (by omega) (by omega) (by omega) h1
  rcases hsub with ⟨x, y, z, a, hxyz, htr, hfx, hfy, hfz, hya, hza⟩
  set b := z a
  have hab : a ≠ b := fun h => by
    have := (oL_eq_one_iff z a).mpr h.symm; omega
  have hzb : z b = a := apply_apply_of_oL_two hza
  have ⟨hxa, hxb⟩ := x_ne_self_of_22_edge hxyz htr (by omega) hya hza
  have hf_old : (2 ::ₘ b_rem).card + (2 ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hf_old] at hfx
  have hoxa : oL x a = b_rem.card + c_rem.card + 1 := oL_eq_f_of_multiTree hfx hxa
  have hsc_ab : x.SameCycle a b := by
    by_contra hns
    exact hxb (x_fix_of_not_sameCycle_r1 (by omega) hfx hoxa b hns)
  obtain ⟨hxyz', htr', hfy', hfz', hyp0, hzp0, hy_old, _, hfx_same, _⟩ :=
    subdiv_z2_add_y2 hxyz htr hab rfl hzb
  apply hasMultiTreeTwoEdges_cast (show (d - 2) + 2 = d by omega)
  let p0 : Fin ((d - 2) + 2) := 0
  let p1 : Fin ((d - 2) + 2) := (0 : Fin ((d - 2) + 1)).succ
  let a' : Fin ((d - 2) + 2) := a.succ.succ
  let b' : Fin ((d - 2) + 2) := b.succ.succ
  let x' := swap b' p0 * swap a' p1 * ext0 (ext0 x)
  let y' := ext0 (ext0 y) * swap p0 p1
  let z' := (swap b' p0 * ext0 (ext0 z) * swap b' p0) * swap b' p1
  have hp01 : p0 ≠ p1 := (Fin.succ_ne_zero _).symm
  have ha'0 : a' ≠ p0 := Fin.succ_ne_zero _
  have hb'0 : b' ≠ p0 := Fin.succ_ne_zero _
  have ha'1 : a' ≠ p1 := fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h)
  have hb'1 : b' ≠ p1 := fun h => Fin.succ_ne_zero b (Fin.succ_injective _ h)
  have ha'b' : a' ≠ b' := fun h => hab (Fin.succ_injective _ (Fin.succ_injective _ h))
  have hyp0_val : y' p0 = p1 := by
    simp only [y', Perm.mul_apply, swap_apply_left, p1, ext0_succ, ext0_zero]
  have hyp1_val : y' p1 = p0 := by
    simp only [y', Perm.mul_apply, swap_apply_right, p0, ext0_zero]
  have hyp1 : oL y' p1 = 2 := by
    rw [← oL_of_sameCycle ⟨1, by simpa using hyp0_val⟩, hyp0]
  have hya' : oL y' a' = 2 := by rw [hy_old a, hya]
  have hny : ¬ y'.SameCycle p1 a' := by
    intro hsc
    rcases sameCycle_eq_or_apply_of_oL_two hyp1 hsc with h | h
    · exact ha'1 h
    · rw [hyp1_val] at h; exact ha'0 h
  have hz_p0 : z' p0 = a' := by
    simp only [z', Perm.mul_apply, swap_apply_of_ne_of_ne hb'0.symm hp01, swap_apply_right]
    have : ext0 (ext0 z) b' = a' := by simp only [b', a', ext0_succ, hzb]
    rw [this, swap_apply_of_ne_of_ne ha'b' ha'0]
  have hz_p1 : z' p1 = b' := by
    simp only [z', Perm.mul_apply, swap_apply_right, swap_apply_left]
    have : ext0 (ext0 z) p0 = p0 := by simp only [p0, ext0_zero]
    rw [this, swap_apply_right]
  have hz_b' : z' b' = p1 := by
    simp only [z', Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
    have : ext0 (ext0 z) p1 = p1 := by simp only [p1, ext0_succ, ext0_zero]
    rw [this, swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
  have hza' : oL z' a' = 2 := by
    rw [← oL_of_sameCycle ⟨1, by simpa using hz_p0⟩, hzp0]
  have hzp1 : oL z' p1 = 2 :=
    oL_eq_two_of_involution (by rw [hz_p1]; exact hb'1) (by rw [hz_p1, hz_b'])
  have hnz : ¬ z'.SameCycle p1 a' := by
    intro hsc
    rcases sameCycle_eq_or_apply_of_oL_two hzp1 hsc with h | h
    · exact ha'1 h
    · rw [hz_p1] at h; exact ha'b' h
  refine ⟨x', y', z', p1, a', hxyz', htr', ?_, ?_, ?_, hyp1, hzp1, hya', hza', hny, hnz⟩
  · rw [hcard', hrep]
    have hfx_s := hfx_same hsc_ab
    rw [hoxa, hfx] at hfx_s
    have hc : fullCycleType x' + {b_rem.card + c_rem.card + 1} =
        ((b_rem.card + c_rem.card + 3) ::ₘ
          Multiset.replicate (d - 2 - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card + 1} := by
      rw [hfx_s]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  · rw [hfy', hfy]
  · rw [hfz', hfz]

/-- Boundary helper for `universal_multiTree_twoEdges`: `w₁ = 1`. -/
private lemma twoEdges_step_w1_one {d v₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv₁ : 2 ≤ v₁) (hw₂ : 1 ≤ w₂) (hv₂ : 1 ≤ v₂) (hwv2 : 3 ≤ w₂ + v₂)
    (hbrp : ∀ x ∈ b_rem, 0 < x) (hcrp : ∀ y ∈ c_rem, 0 < y)
    (hbs : 1 + w₂ + b_rem.sum = d) (hcs : v₁ + v₂ + c_rem.sum = d)
    (hfd : b_rem.card + c_rem.card + 3 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem) :
    HasMultiTreeTwoEdges d (1 ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) 1 v₁ w₂ v₂ := by
  have hcard_pos : 1 ≤ b_rem.card + c_rem.card := by
    rcases h1 with h1b | h1c
    · have := Multiset.card_pos.mpr (multiset_ne_zero_of_mem h1b); omega
    · have := Multiset.card_pos.mpr (multiset_ne_zero_of_mem h1c); omega
  have hsub : HasMultiTreeEdgeAt (d - 1) (w₂ ::ₘ b_rem) (v₂ ::ₘ (v₁ - 1) ::ₘ c_rem) w₂ v₂ :=
    universal_multiTree_edgeAt (d - 1) (by simp; omega) hw₂ hv₂ hwv2
      hbrp (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (hcrp y))
      (by omega) (by simp; omega) (by simp; omega)
      (h1.elim Or.inl (fun h => Or.inr (Multiset.mem_cons_of_mem h)))
  exact twoEdges_of_w1_eq_one hv₁ hw₂ hv₂ hfd hsub

/-- Subcase 3b helper for `universal_multiTree_twoEdges`: `d = f`, all four endpoints `≥ 2`,
    and not all four equal to `2`. -/
private lemma twoEdges_step_df {d w₁ v₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw1_2 : 2 ≤ w₁) (hv1_2 : 2 ≤ v₁) (hw2_2 : 2 ≤ w₂) (hv2_2 : 2 ≤ v₂)
    (hnot2222 : ¬ (w₁ = 2 ∧ v₁ = 2 ∧ w₂ = 2 ∧ v₂ = 2))
    (hbrp : ∀ x ∈ b_rem, 0 < x) (hcrp : ∀ y ∈ c_rem, 0 < y)
    (hbs : w₁ + w₂ + b_rem.sum = d) (hcs : v₁ + v₂ + c_rem.sum = d)
    (hdf : d = b_rem.card + c_rem.card + 3) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem)
    (ih : ∀ {w₁' v₁' w₂' v₂' : ℕ} {b' c' : Multiset ℕ},
      1 ≤ w₁' → 1 ≤ v₁' → 1 ≤ w₂' → 1 ≤ v₂' →
      3 ≤ w₁' + v₁' → 3 ≤ w₂' + v₂' →
      (∀ x ∈ b', 0 < x) → (∀ y ∈ c', 0 < y) →
      w₁' + w₂' + b'.sum = d - 1 → v₁' + v₂' + c'.sum = d - 1 →
      b'.card + c'.card + 3 ≤ d - 1 → (1 ∈ b' ∨ 1 ∈ c') →
      HasMultiTreeTwoEdges (d - 1) (w₁' ::ₘ w₂' ::ₘ b') (v₁' ::ₘ v₂' ::ₘ c') w₁' v₁' w₂' v₂') :
    HasMultiTreeTwoEdges d (w₁ ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) w₁ v₁ w₂ v₂ := by
  have h9 : 9 ≤ w₁ + v₁ + w₂ + v₂ := by
    by_contra hlt
    exact hnot2222 ⟨by omega, by omega, by omega, by omega⟩
  have hcnt1_ge : 2 ≤ b_rem.count 1 + c_rem.count 1 := by
    have hb_ge := multiset_sum_add_count1_ge_two_card b_rem hbrp
    have hc_ge := multiset_sum_add_count1_ge_two_card c_rem hcrp
    omega
  by_cases hc1 : 1 ∈ c_rem
  · let c_rem' := c_rem.erase 1
    have hc_eq : 1 ::ₘ c_rem' = c_rem := Multiset.cons_erase hc1
    have hc_card : c_rem'.card + 1 = c_rem.card := by
      have := congrArg Multiset.card hc_eq; simp at this; omega
    have hc_sum : c_rem'.sum + 1 = c_rem.sum := by
      have := congrArg Multiset.sum hc_eq; simp at this; omega
    have hc_pos' : ∀ y ∈ c_rem', 0 < y := fun y hy => hcrp y (Multiset.mem_of_mem_erase hy)
    have h1' : 1 ∈ b_rem ∨ 1 ∈ c_rem' := by
      have hcnt : c_rem'.count 1 = c_rem.count 1 - 1 := by simp [c_rem']
      by_cases hcb : 0 < b_rem.count 1
      · exact Or.inl (Multiset.count_pos.mp hcb)
      · exact Or.inr (Multiset.count_pos.mp (by omega))
    have hsub := ih (w₁' := w₁ - 1) (v₁' := v₁) (w₂' := w₂) (v₂' := v₂)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hbrp hc_pos'
      (by omega) (by omega) (by omega) h1'
    have hlift := twoEdges_lift_opW_first hw1_2 (by omega) hsub
    rwa [hc_eq] at hlift
  · have hb1 : 1 ∈ b_rem := h1.resolve_right hc1
    have hcc0 : c_rem.count 1 = 0 := Multiset.count_eq_zero.mpr hc1
    let b_rem' := b_rem.erase 1
    have hb_eq : 1 ::ₘ b_rem' = b_rem := Multiset.cons_erase hb1
    have hb_card : b_rem'.card + 1 = b_rem.card := by
      have := congrArg Multiset.card hb_eq; simp at this; omega
    have hb_sum : b_rem'.sum + 1 = b_rem.sum := by
      have := congrArg Multiset.sum hb_eq; simp at this; omega
    have hb_pos' : ∀ x ∈ b_rem', 0 < x := fun x hx => hbrp x (Multiset.mem_of_mem_erase hx)
    have h1' : 1 ∈ c_rem ∨ 1 ∈ b_rem' := by
      have hcnt : b_rem'.count 1 = b_rem.count 1 - 1 := by simp [b_rem']
      exact Or.inr (Multiset.count_pos.mp (by omega))
    have hsub := ih (w₁' := v₁ - 1) (v₁' := w₁) (w₂' := v₂) (v₂' := w₂)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hcrp hb_pos'
      (by omega) (by omega) (by omega) h1'
    have hlift := twoEdges_lift_opW_first hv1_2 (by omega) hsub
    rw [hb_eq] at hlift
    exact hasMultiTreeTwoEdges_symm hlift

/-- Universal Multi-Tree Two-Edges Theorem: every genus-0 multi-tree profile
    `(w₁ :: w₂ :: b_rem, v₁ :: v₂ :: c_rem)` with `w₁, v₁, w₂, v₂ ≥ 1`, `w₁ + v₁ ≥ 3`,
    `w₂ + v₂ ≥ 3`, `f = |b_rem| + |c_rem| + 3 ≤ d`, and a reserved leaf `1 ∈ b_rem ∨ 1 ∈ c_rem`
    admits a transitive realization with TWO disjoint marked edges `(w₁, v₁)` and `(w₂, v₂)`. -/
private lemma universal_multiTree_twoEdges :
    ∀ (d : ℕ) {w₁ v₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ},
    1 ≤ w₁ → 1 ≤ v₁ → 1 ≤ w₂ → 1 ≤ v₂ →
    3 ≤ w₁ + v₁ → 3 ≤ w₂ + v₂ →
    (∀ x ∈ b_rem, 0 < x) → (∀ y ∈ c_rem, 0 < y) →
    w₁ + w₂ + b_rem.sum = d → v₁ + v₂ + c_rem.sum = d →
    b_rem.card + c_rem.card + 3 ≤ d →
    (1 ∈ b_rem ∨ 1 ∈ c_rem) →
    HasMultiTreeTwoEdges d (w₁ ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) w₁ v₁ w₂ v₂ := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w₁ v₁ w₂ v₂ b_rem c_rem hw1 hv1 hw2 hv2 hwv1 hwv2 hbrp hcrp hbs hcs hfd h1
    by_cases hw1_1 : w₁ = 1
    · subst hw1_1
      exact twoEdges_step_w1_one (by omega) hw2 hv2 hwv2 hbrp hcrp hbs hcs hfd h1
    by_cases hv1_1 : v₁ = 1
    · subst hv1_1
      exact hasMultiTreeTwoEdges_symm (twoEdges_step_w1_one (v₁ := w₁) (by omega) hv2 hw2 (by omega)
        hcrp hbrp hcs hbs (by omega) h1.symm)
    by_cases hw2_1 : w₂ = 1
    · subst hw2_1
      have hres := hasMultiTreeTwoEdges_swap_edges
        (twoEdges_step_w1_one (v₁ := v₂) (by omega) hw1 hv1 hwv1 hbrp hcrp (by omega) (by omega)
          hfd h1)
      rwa [Multiset.cons_swap 1 w₁, Multiset.cons_swap v₂ v₁] at hres
    by_cases hv2_1 : v₂ = 1
    · subst hv2_1
      have hres := hasMultiTreeTwoEdges_swap_edges (hasMultiTreeTwoEdges_symm
        (twoEdges_step_w1_one (d := d) (v₁ := w₂) (by omega) hv1 hw1 (by omega) hcrp hbrp
          (by omega) (by omega) (by omega) h1.symm))
      rwa [Multiset.cons_swap w₂ w₁, Multiset.cons_swap 1 v₁] at hres
    by_cases h2222 : w₁ = 2 ∧ v₁ = 2 ∧ w₂ = 2 ∧ v₂ = 2
    · rcases h2222 with ⟨rfl, rfl, rfl, rfl⟩
      exact twoEdges_2222 hbrp hcrp hbs hcs hfd h1
    by_cases hgt : b_rem.card + c_rem.card + 3 < d
    · by_cases hsum1 : 5 ≤ w₁ + v₁
      · have hsub := ih (d - 1) (by omega) (w₁ := w₁ - 1) (v₁ := v₁ - 1) (w₂ := w₂) (v₂ := v₂)
          (by omega) (by omega) hw2 hv2 (by omega) hwv2 hbrp hcrp
          (by omega) (by omega) (by omega) h1
        have hlift := twoEdges_lift_opA_first (by omega) hsub
        have hres := hasMultiTreeTwoEdges_cast (show d - 1 + 1 = d by omega) hlift
        simpa [show w₁ - 1 + 1 = w₁ by omega, show v₁ - 1 + 1 = v₁ by omega] using hres
      · have hsub := ih (d - 1) (by omega) (w₁ := w₂ - 1) (v₁ := v₂ - 1) (w₂ := w₁) (v₂ := v₁)
          (by omega) (by omega) hw1 hv1 (by omega) hwv1 hbrp hcrp
          (by omega) (by omega) (by omega) h1
        have hlift := twoEdges_lift_opA_first (by omega) hsub
        have hres := hasMultiTreeTwoEdges_swap_edges
          (hasMultiTreeTwoEdges_cast (show d - 1 + 1 = d by omega) hlift)
        rw [Multiset.cons_swap (w₂ - 1 + 1) w₁, Multiset.cons_swap (v₂ - 1 + 1) v₁] at hres
        simpa [show w₂ - 1 + 1 = w₂ by omega, show v₂ - 1 + 1 = v₂ by omega] using hres
    · exact twoEdges_step_df (by omega) (by omega) (by omega) (by omega) h2222
        hbrp hcrp hbs hcs (by omega) h1 (ih (d - 1) (by omega))

-- ============================================================================
-- Composable 2-Edge & 3-Edge Gluing (Chain2Hub, Triangle3Tree, 2Cycle+Tail)
-- ============================================================================

/-- Glue a `HasEdgeAt` map `M₁` onto the FIRST edge of a `HasTwoEdges` map `M₂`,
    preserving `M₂`'s SECOND disjoint edge as the new `HasEdgeAt` marked edge. -/
private lemma glue_edgeAt_twoEdges_at {d₁ d₂ w₁ w₂ v₁ v₂ w₃ v₃ : ℕ}
    {a₁ a₂ b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasEdgeAt d₁ a₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasTwoEdges d₂ a₂ (w₂ ::ₘ w₃ ::ₘ b₂') (v₂ ::ₘ v₃ ::ₘ c₂') w₂ v₂ w₃ v₃) :
    HasEdgeAt (d₁ + d₂) (a₁ + a₂)
      (w₃ ::ₘ (w₁ + w₂) ::ₘ (b₁' + b₂')) (v₃ ::ₘ (v₁ + v₂) ::ₘ (c₁' + c₂')) w₃ v₃ := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, u₃, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂, hyu₃, hzu₃, hny₂, hnz₂⟩
  let e₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂)
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂)
  let e₃ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₃ : Fin d₁ ⊕ Fin d₂)
  let τ := swap e₁ e₂
  let x' := permSum x₁ x₂
  let y' := permSum y₁ y₂ * τ
  let z' := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  have htr' : Transitive x' y' z' :=
    glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hfx' : fullCycleType x' = a₁ + a₂ := by
    rw [show x' = permSum x₁ x₂ from rfl, permSum_fullCycleType, hfx₁, hfx₂]
  have hny : ¬ (permSum y₁ y₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hnz : ¬ (permSum z₁ z₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr z₁ z₂ u₁ u₂
  have hfy' : fullCycleType y' = w₃ ::ₘ (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hmerge := fullCycleType_mul_swap (permSum y₁ y₂) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyu₂] at hmerge
    have hcancel : fullCycleType y' + {w₁, w₂} =
        (w₃ ::ₘ (w₁ + w₂) ::ₘ (b₁' + b₂')) + {w₁, w₂} := by
      rw [hmerge, multiset_pair_eq_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = v₃ ::ₘ (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hmerge := fullCycleType_swap_mul (permSum z₁ z₂) hnz
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfz₁, hfz₂, hzu₁, hzu₂] at hmerge
    have hcancel : fullCycleType z' + {v₁, v₂} =
        (v₃ ::ₘ (v₁ + v₂) ::ₘ (c₁' + c₂')) + {v₁, v₂} := by
      rw [hmerge, multiset_pair_eq_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hy_e3 : oL y' e₃ = w₃ := by
    have hne1 : ¬ (permSum y₁ y₂).SameCycle e₁ e₃ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₃
    have hne2 : ¬ (permSum y₁ y₂).SameCycle e₂ e₃ :=
      fun h => hny₂ ((permSum_sameCycle_inr y₁ y₂ u₂ u₃).mp h)
    rw [show y' = permSum y₁ y₂ * swap e₁ e₂ from rfl,
      oL_mul_swap_other (permSum y₁ y₂) hne1 hne2, permSum_oL_inr, hyu₃]
  have hz_e3 : oL z' e₃ = v₃ := by
    have hne1 : ¬ (permSum z₁ z₂).SameCycle e₁ e₃ := permSum_not_sameCycle_lr z₁ z₂ u₁ u₃
    have hne2 : ¬ (permSum z₁ z₂).SameCycle e₂ e₃ :=
      fun h => hnz₂ ((permSum_sameCycle_inr z₁ z₂ u₂ u₃).mp h)
    rw [show z' = swap e₁ e₂ * permSum z₁ z₂ from rfl,
      oL_swap_mul_other (permSum z₁ z₂) hne1 hne2, permSum_oL_inr, hzu₃]
  exact ⟨x', y', z', e₃, hxyz', htr', hfx', hfy', hfz', hy_e3, hz_e3⟩

/-- `Chain2Hub` gluing: glues `HasR1Edge` + `HasMultiTreeTwoEdges` + `HasMultiTreeEdgeAt`
    in a 2-hub chain into a realizable triple on `Fin (d₀ + d₁ + d₂)`. -/
private lemma chain2hub_glue {d₀ d₁ d₂ f₀ f₁ f₂ s w₀ v₀ w₁ v₁ w₁' v₁' w₂ v₂ : ℕ}
    {B₀' B₁' B₂' C₀' C₁' C₂' : Multiset ℕ}
    (hf₁ : B₁'.card + C₁'.card + 3 = f₁)
    (hf₂ : B₂'.card + C₂'.card + 1 = f₂)
    (hs : (d₀ - f₀) + (d₁ - f₁) + (d₂ - f₂) = s)
    (ht₀ : HasR1Edge d₀ f₀ (w₀ ::ₘ B₀') (v₀ ::ₘ C₀') w₀ v₀)
    (ht₁ : HasMultiTreeTwoEdges d₁ (w₁ ::ₘ w₁' ::ₘ B₁') (v₁ ::ₘ v₁' ::ₘ C₁') w₁ v₁ w₁' v₁')
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₀ + d₁ + d₂)),
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ f₂ ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = (w₀ + w₁) ::ₘ (w₁' + w₂) ::ₘ (B₀' + B₁' + B₂') ∧
      fullCycleType z = (v₀ + v₁) ::ₘ (v₁' + v₂) ::ₘ (C₀' + C₁' + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcard₁ : (w₁ ::ₘ w₁' ::ₘ B₁').card + (v₁ ::ₘ v₁' ::ₘ C₁').card - 1 = f₁ := by
    simp only [Multiset.card_cons]; omega
  have h1 := hasTwoEdges_of_multiTreeTwoEdges ht₁
  rw [hcard₁] at h1
  have h01 := glue_edgeAt_twoEdges_at (hasEdgeAt_of_r1Edge ht₀) h1
  rcases glue_2edge_gen h01 ht₂ with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hf₂]
    calc (f₀ ::ₘ Multiset.replicate (d₀ - f₀) 1) + (f₁ ::ₘ Multiset.replicate (d₁ - f₁) 1) +
          (f₂ ::ₘ Multiset.replicate (d₂ - f₂) 1)
        = f₀ ::ₘ f₁ ::ₘ f₂ ::ₘ (Multiset.replicate (d₀ - f₀) 1 +
            Multiset.replicate (d₁ - f₁) 1 + Multiset.replicate (d₂ - f₂) 1) := by
          simp only [← Multiset.singleton_add]; abel
      _ = f₀ ::ₘ f₁ ::ₘ f₂ ::ₘ Multiset.replicate s 1 := by
          rw [← Multiset.replicate_add, ← Multiset.replicate_add, hs]
  · rw [hfy]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz]; simp only [← Multiset.singleton_add]; abel

/-- Smallest `k ≤ L.length` with `t ≤ maxSum L k + (w - 1)` (or `L.length + 1` if none). -/
private noncomputable def gcMinK (L : List ℕ) (w t : ℕ) : ℕ := by
  classical
  exact if h : ∃ k ≤ L.length, t ≤ maxSum L k + (w - 1) then Nat.find h else L.length + 1

/-- Largest `k ≤ L.length` with `minSum L k + 1 ≤ t`, dual to `gcMinK`. -/
private noncomputable def gcMaxK (L : List ℕ) (w t : ℕ) : ℕ :=
  L.length - gcMinK L w (L.sum + w - t)

private lemma gcMinK_spec {L : List ℕ} {w t : ℕ} (ht : t ≤ L.sum + (w - 1)) :
    gcMinK L w t ≤ L.length ∧ t ≤ maxSum L (gcMinK L w t) + (w - 1) ∧
    ∀ k < gcMinK L w t, maxSum L k + (w - 1) < t := by
  classical
  have hex : ∃ k ≤ L.length, t ≤ maxSum L k + (w - 1) :=
    ⟨L.length, le_rfl, by simpa [maxSum] using ht⟩
  have hdef : gcMinK L w t = Nat.find hex := dif_pos hex
  rw [hdef]
  have h1 := Nat.find_spec hex
  refine ⟨h1.1, h1.2, fun k hk => ?_⟩
  by_contra hge
  exact Nat.find_min hex hk ⟨le_trans (le_of_lt hk) h1.1, not_lt.mp hge⟩

private lemma gcMaxK_spec {L : List ℕ} {w t : ℕ} (hw1 : 1 ≤ w) (ht1 : 1 ≤ t) (ht : t ≤ L.sum + w) :
    gcMaxK L w t ≤ L.length ∧ minSum L (gcMaxK L w t) + 1 ≤ t ∧
    ∀ k ≤ L.length, gcMaxK L w t < k → t < minSum L k + 1 := by
  have ht' : L.sum + w - t ≤ L.sum + (w - 1) := by omega
  rcases gcMinK_spec (L := L) (w := w) ht' with ⟨hk_le, hk_ge, hk_min⟩
  set m := gcMinK L w (L.sum + w - t)
  have hmax : gcMaxK L w t = L.length - m := rfl
  rw [hmax]
  refine ⟨Nat.sub_le _ _, ?_, ?_⟩
  · have hcomp := minSum_add_maxSum_compl L (Nat.sub_le L.length m)
    rw [show L.length - (L.length - m) = m by omega] at hcomp
    omega
  · intro k hkl hgt
    have hlt : L.length - k < m := by omega
    have hstrict := hk_min (L.length - k) hlt
    have hcomp := minSum_add_maxSum_compl L hkl
    omega

private lemma gcMinK_mono {L : List ℕ} {w t₁ t₂ : ℕ}
    (ht12 : t₁ ≤ t₂) (ht2 : t₂ ≤ L.sum + (w - 1)) :
    gcMinK L w t₁ ≤ gcMinK L w t₂ := by
  rcases gcMinK_spec (L := L) (w := w) (le_trans ht12 ht2) with ⟨_, _, hmin₁⟩
  rcases gcMinK_spec (L := L) (w := w) ht2 with ⟨_, hge₂, _⟩
  by_contra hlt
  have := hmin₁ (gcMinK L w t₂) (not_le.mp hlt)
  omega

private lemma gcMaxK_mono {L : List ℕ} {w t₁ t₂ : ℕ} (hw1 : 1 ≤ w)
    (ht1 : 1 ≤ t₁) (ht12 : t₁ ≤ t₂) (ht2 : t₂ ≤ L.sum + w) :
    gcMaxK L w t₁ ≤ gcMaxK L w t₂ := by
  have hm := gcMinK_mono (L := L) (w := w) (t₁ := L.sum + w - t₂) (t₂ := L.sum + w - t₁)
    (by omega) (by omega)
  simp only [gcMaxK]; omega

private lemma gcMinK_step_le {L : List ℕ} {w t : ℕ}
    (hpos : ∀ x ∈ L, 1 ≤ x) (ht : t + 1 ≤ L.sum + (w - 1)) :
    gcMinK L w (t + 1) ≤ gcMinK L w t + 1 := by
  rcases gcMinK_spec (L := L) (w := w) (by omega : t ≤ L.sum + (w - 1)) with ⟨hle, hge, _⟩
  rcases gcMinK_spec (L := L) (w := w) ht with ⟨hle', _, hmin'⟩
  by_cases hfull : gcMinK L w t = L.length
  · omega
  · have hlt : gcMinK L w t < L.length := by omega
    have hstep := maxSum_succ_ge_add_one hpos hlt
    by_contra hgt
    have := hmin' (gcMinK L w t + 1) (by omega)
    omega

/-- Non-emptiness of `[gcMinK, gcMaxK]` whenever `L` is not constantly equal to `w`. -/
private lemma gcMinK_le_gcMaxK {L : List ℕ} {w t : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ L, 1 ≤ x) (hle : ∀ x ∈ L, x ≤ w)
    (hw2 : 2 ≤ w) (ht1 : 1 ≤ t) (ht : t ≤ L.sum + (w - 1))
    (hnot_all : L = [] ∨ ∃ x ∈ L, x < w) :
    gcMinK L w t ≤ gcMaxK L w t := by
  rcases gcMinK_spec (L := L) (w := w) ht with ⟨_, _, hmin⟩
  rcases gcMaxK_spec (L := L) (w := w) (by omega) ht1 (by omega) with ⟨hk_le, _, hk_max⟩
  set k := gcMaxK L w t
  by_contra hgt
  have hstrict := hmin k (not_le.mp hgt)
  by_cases hfull : k = L.length
  · rw [hfull] at hstrict; simp only [maxSum, Nat.sub_self, List.drop_zero] at hstrict; omega
  · have hkl : k < L.length := by omega
    have hsucc := hk_max (k + 1) (by omega) (by omega)
    have hne : L ≠ [] := by intro h; subst h; simp at hkl
    have h0_lt : L[0]'(by omega) < w := by
      rcases hnot_all with rfl | ⟨x, hx, hxw⟩
      · exact absurd rfl hne
      · rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        exact lt_of_le_of_lt (list_getElem_mono_of_pairwise hsort (Nat.zero_le i) hi) hxw
    have hgc := head_golden_crossing hsort hkl
    omega

/-- Single-list interval hit condition for `discrete_ivt_sorted`. -/
private def gcCanHit (L : List ℕ) (G k A B : ℕ) : Prop :=
  A ≤ B ∧ minSum L k ≤ B ∧ A ≤ maxSum L k ∧ (A ≤ minSum L k ∨ maxSum L k ≤ B ∨ G ≤ B - A + 1)

private lemma gcCanHit_split {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {G k A B : ℕ} (hgap : maxGapOk G L) (hk : k ≤ L.length) (hhit : gcCanHit L G k A B) :
    ∃ s₁ s₂ : Multiset ℕ, (L : Multiset ℕ) = s₁ + s₂ ∧ s₁.card = k ∧ A ≤ s₁.sum ∧ s₁.sum ≤ B :=
  discrete_ivt_sorted hsort hgap hk hhit.1 hhit.2.1 hhit.2.2.1 hhit.2.2.2

/-- Four-option `avoid11` check returning `(b1, b2, w1, w2, c1, c2, v1, v2)` with `w1 + w2 = w`,
    `v1 + v2 = v`, `3 ≤ w1 + v1`, and `3 ≤ w2 + v2`. -/
private lemma gc_avoid11_split {Lb Lc : List ℕ} {Gb Gc w v kb kc tb tc : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hgb : maxGapOk Gb Lb) (hgc : maxGapOk Gc Lc)
    (hkb : kb ≤ Lb.length) (hkc : kc ≤ Lc.length)
    (hw2 : 2 ≤ w) (hv2 : 2 ≤ v) (htb : 1 ≤ tb) (htc : 1 ≤ tc)
    (hopt :
      (gcCanHit Lb Gb kb (tb - (w - 2)) (tb - 2) ∧ gcCanHit Lc Gc kc (tc - (v - 1)) (tc - 1) ∧ 2 ≤ tb) ∨
      (gcCanHit Lc Gc kc (tc - (v - 2)) (tc - 2) ∧ gcCanHit Lb Gb kb (tb - (w - 1)) (tb - 1) ∧ 2 ≤ tc) ∨
      (gcCanHit Lb Gb kb (tb - (w - 1)) (tb - 2) ∧ gcCanHit Lc Gc kc (tc - (v - 2)) (tc - 1) ∧ 2 ≤ tb) ∨
      (gcCanHit Lb Gb kb (tb - (w - 2)) (tb - 1) ∧ gcCanHit Lc Gc kc (tc - (v - 1)) (tc - 2) ∧ 2 ≤ tc)) :
    ∃ (b₁ b₂ c₁ c₂ : Multiset ℕ) (w₁ w₂ v₁ v₂ : ℕ),
      (Lb : Multiset ℕ) = b₁ + b₂ ∧ (Lc : Multiset ℕ) = c₁ + c₂ ∧
      b₁.card = kb ∧ c₁.card = kc ∧
      w₁ + b₁.sum = tb ∧ v₁ + c₁.sum = tc ∧
      w₁ + w₂ = w ∧ v₁ + v₂ = v ∧
      1 ≤ w₁ ∧ 1 ≤ w₂ ∧ 1 ≤ v₁ ∧ 1 ≤ v₂ ∧
      3 ≤ w₁ + v₁ ∧ 3 ≤ w₂ + v₂ := by
  rcases hopt with ⟨hb, hc, htb2⟩ | ⟨hc, hb, htc2⟩ | ⟨hb, hc, htb2⟩ | ⟨hb, hc, htc2⟩
  · rcases gcCanHit_split hsb hgb hkb hb with ⟨b₁, b₂, hbe, hbc, hbl, hbu⟩
    rcases gcCanHit_split hsc hgc hkc hc with ⟨c₁, c₂, hce, hcc, hcl, hcu⟩
    refine ⟨b₁, b₂, c₁, c₂, tb - b₁.sum, w - (tb - b₁.sum), tc - c₁.sum, v - (tc - c₁.sum),
      hbe, hce, hbc, hcc, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rcases gcCanHit_split hsb hgb hkb hb with ⟨b₁, b₂, hbe, hbc, hbl, hbu⟩
    rcases gcCanHit_split hsc hgc hkc hc with ⟨c₁, c₂, hce, hcc, hcl, hcu⟩
    refine ⟨b₁, b₂, c₁, c₂, tb - b₁.sum, w - (tb - b₁.sum), tc - c₁.sum, v - (tc - c₁.sum),
      hbe, hce, hbc, hcc, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rcases gcCanHit_split hsb hgb hkb hb with ⟨b₁, b₂, hbe, hbc, hbl, hbu⟩
    rcases gcCanHit_split hsc hgc hkc hc with ⟨c₁, c₂, hce, hcc, hcl, hcu⟩
    refine ⟨b₁, b₂, c₁, c₂, tb - b₁.sum, w - (tb - b₁.sum), tc - c₁.sum, v - (tc - c₁.sum),
      hbe, hce, hbc, hcc, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rcases gcCanHit_split hsb hgb hkb hb with ⟨b₁, b₂, hbe, hbc, hbl, hbu⟩
    rcases gcCanHit_split hsc hgc hkc hc with ⟨c₁, c₂, hce, hcc, hcl, hcu⟩
    refine ⟨b₁, b₂, c₁, c₂, tb - b₁.sum, w - (tb - b₁.sum), tc - c₁.sum, v - (tc - c₁.sum),
      hbe, hce, hbc, hcc, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma minSum_succ_ge_add_one {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x)
    {k : ℕ} (hk : k < L.length) :
    minSum L k + 1 ≤ minSum L (k + 1) := by
  unfold minSum
  rw [List.take_succ_eq_append_getElem hk, List.sum_append, List.sum_singleton]
  have := hpos L[k] (List.getElem_mem hk)
  omega

/-- Generalized Head Golden Crossing (`head_super_crossing`): if `L` is sorted ascending with
    `L[0] + Δ + 1 ≤ w`, then `gcMinK L w (t + Δ) ≤ gcMaxK L w t` for all `t` in range. -/
private lemma head_super_crossing {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hne : L ≠ []) {w Δ t : ℕ} (hw1 : 1 ≤ w) (hle : ∀ x ∈ L, x ≤ w)
    (hhead : L[0]'(List.length_pos_of_ne_nil hne) + Δ + 1 ≤ w)
    (ht1 : 1 ≤ t) (ht : t + Δ ≤ L.sum + (w - 1)) :
    gcMinK L w (t + Δ) ≤ gcMaxK L w t := by
  have _ := hle
  have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hmax := gcMaxK_spec hw1 ht1 (by omega : t ≤ L.sum + w)
  have hmin := gcMinK_spec (L := L) (w := w) (t := t + Δ) ht
  by_contra hgt
  push Not at hgt
  set k := gcMaxK L w t
  have hk_lt : k < L.length := by omega
  have h1 : maxSum L k + (w - 1) < t + Δ := hmin.2.2 k hgt
  have h2 : t < minSum L (k + 1) + 1 := hmax.2.2 (k + 1) (by omega) (by omega)
  have h3 := head_golden_crossing hsort hk_lt
  omega

private lemma h2_avoid11_of_strict {Lb Lc : List ℕ} {w v kb kc tb tc : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (htb1 : 1 ≤ tb) (htc1 : 1 ≤ tc)
    (hkb_le : kb ≤ Lb.length) (hkc_le : kc ≤ Lc.length)
    (hkb_lo : tb ≤ maxSum Lb kb + (w - 1)) (hkb_hi : minSum Lb kb + 1 ≤ tb)
    (hkc_lo : tc ≤ maxSum Lc kc + (v - 1)) (hkc_hi : minSum Lc kc + 1 ≤ tc)
    (hnot_lt : tb < maxSum Lb kb + (w - 1) ∨ tc < maxSum Lc kc + (v - 1))
    (hnot_rt : minSum Lb kb + 1 < tb ∨ minSum Lc kc + 1 < tc) :
    (gcCanHit Lb (w - 2) kb (tb - (w - 2)) (tb - 2) ∧ gcCanHit Lc (v - 2) kc (tc - (v - 1)) (tc - 1) ∧ 2 ≤ tb) ∨
    (gcCanHit Lc (v - 2) kc (tc - (v - 2)) (tc - 2) ∧ gcCanHit Lb (w - 2) kb (tb - (w - 1)) (tb - 1) ∧ 2 ≤ tc) ∨
    (gcCanHit Lb (w - 2) kb (tb - (w - 1)) (tb - 2) ∧ gcCanHit Lc (v - 2) kc (tc - (v - 2)) (tc - 1) ∧ 2 ≤ tb) ∨
    (gcCanHit Lb (w - 2) kb (tb - (w - 2)) (tb - 1) ∧ gcCanHit Lc (v - 2) kc (tc - (v - 1)) (tc - 2) ∧ 2 ≤ tc) := by
  have hmb : minSum Lb kb ≤ maxSum Lb kb := minSum_le_maxSum hsb hkb_le
  have hmc : minSum Lc kc ≤ maxSum Lc kc := minSum_le_maxSum hsc hkc_le
  by_cases hcr : minSum Lc kc + 1 < tc
  · by_cases hbl : tb < maxSum Lb kb + (w - 1)
    · right; right; right
      refine ⟨⟨by omega, by omega, by omega, ?_⟩, ⟨by omega, by omega, by omega, ?_⟩, by omega⟩
      · by_cases h1 : tb - (w - 2) ≤ minSum Lb kb
        · left; exact h1
        · right; right; omega
      · by_cases h1 : tc - (v - 1) ≤ minSum Lc kc
        · left; exact h1
        · right; right; omega
    · have hcl : tc < maxSum Lc kc + (v - 1) := by omega
      have hbr : minSum Lb kb + 1 < tb := by omega
      right; right; left
      refine ⟨⟨by omega, by omega, by omega, ?_⟩, ⟨by omega, by omega, by omega, ?_⟩, by omega⟩
      · by_cases h1 : tb - (w - 1) ≤ minSum Lb kb
        · left; exact h1
        · right; right; omega
      · by_cases h1 : tc - (v - 2) ≤ minSum Lc kc
        · left; exact h1
        · right; right; omega
  · have hcl : tc < maxSum Lc kc + (v - 1) := by omega
    have hbr : minSum Lb kb + 1 < tb := by omega
    right; right; left
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, ⟨by omega, by omega, by omega, ?_⟩, by omega⟩
    · by_cases h1 : tb - (w - 1) ≤ minSum Lb kb
      · left; exact h1
      · right; right; omega
    · by_cases h1 : tc - (v - 2) ≤ minSum Lc kc
      · left; exact h1
      · right; right; omega

private lemma h2_gc_shift_point {Lb Lc : List ℕ} {w v sb sc d2 target : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hbp : ∀ x ∈ Lb, 1 ≤ x) (hcp : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ w) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hnot_all_b : Lb = [] ∨ ∃ x ∈ Lb, x < w) (hnot_all_c : Lc = [] ∨ ∃ y ∈ Lc, y < v)
    (hgb : maxGapOk (w - 2) Lb) (hgc : maxGapOk (v - 2) Lc)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (htb1 : 1 ≤ d2 - sb) (htc1 : 1 ≤ d2 - sc)
    (htb_hi : d2 - sb ≤ Lb.sum + (w - 1)) (htc_hi : d2 - sc ≤ Lc.sum + (v - 1))
    (hlo : gcMinK Lb w (d2 - sb) + gcMinK Lc v (d2 - sc) ≤ target)
    (hhi : target ≤ gcMaxK Lb w (d2 - sb) + gcMaxK Lc v (d2 - sc))
    (hnot_lt : gcMinK Lb w (d2 - sb) + gcMinK Lc v (d2 - sc) = target →
      d2 - sb < maxSum Lb (gcMinK Lb w (d2 - sb)) + (w - 1) ∨
      d2 - sc < maxSum Lc (gcMinK Lc v (d2 - sc)) + (v - 1))
    (hnot_rt : gcMaxK Lb w (d2 - sb) + gcMaxK Lc v (d2 - sc) = target →
      minSum Lb (gcMaxK Lb w (d2 - sb)) + 1 < d2 - sb ∨
      minSum Lc (gcMaxK Lc v (d2 - sc)) + 1 < d2 - sc) :
    ∃ (b1 b2 c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
      (Lb : Multiset ℕ) = b1 + b2 ∧ (Lc : Multiset ℕ) = c1 + c2 ∧
      b2.card + c2.card = target ∧
      w2 + b2.sum = d2 - sb ∧ v2 + c2.sum = d2 - sc ∧
      w1 + w2 = w ∧ v1 + v2 = v ∧
      1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 := by
  set tb := d2 - sb
  set tc := d2 - sc
  set kbm := gcMinK Lb w tb
  set kbM := gcMaxK Lb w tb
  set kcm := gcMinK Lc v tc
  set kcM := gcMaxK Lc v tc
  have hbm_le : kbm ≤ kbM := gcMinK_le_gcMaxK hsb hbp hble (by omega) htb1 htb_hi hnot_all_b
  have hcm_le : kcm ≤ kcM := gcMinK_le_gcMaxK hsc hcp hcle (by omega) htc1 htc_hi hnot_all_c
  have hbm_sp : kbm ≤ Lb.length ∧ tb ≤ maxSum Lb kbm + (w - 1) ∧
      ∀ k < kbm, maxSum Lb k + (w - 1) < tb := gcMinK_spec (L := Lb) (w := w) (t := tb) htb_hi
  have hbM_sp : kbM ≤ Lb.length ∧ minSum Lb kbM + 1 ≤ tb ∧
      ∀ k ≤ Lb.length, kbM < k → tb < minSum Lb k + 1 :=
    gcMaxK_spec (L := Lb) (w := w) (t := tb) (by omega) htb1 (by omega)
  have hcm_sp : kcm ≤ Lc.length ∧ tc ≤ maxSum Lc kcm + (v - 1) ∧
      ∀ k < kcm, maxSum Lc k + (v - 1) < tc := gcMinK_spec (L := Lc) (w := v) (t := tc) htc_hi
  have hcM_sp : kcM ≤ Lc.length ∧ minSum Lc kcM + 1 ≤ tc ∧
      ∀ k ≤ Lc.length, kcM < k → tc < minSum Lc k + 1 :=
    gcMaxK_spec (L := Lc) (w := v) (t := tc) (by omega) htc1 (by omega)
  set kb := max kbm (target - kcM)
  set kc := target - kb
  have hkb_ge : kbm ≤ kb := le_max_left _ _
  have hkb_le : kb ≤ kbM := max_le hbm_le (by omega)
  have hkc_ge : kcm ≤ kc := by omega
  have hkc_le : kc ≤ kcM := by omega
  have hkb_lo : tb ≤ maxSum Lb kb + (w - 1) :=
    le_trans hbm_sp.2.1 (by have := maxSum_mono Lb hkb_ge; omega)
  have hkb_hi : minSum Lb kb + 1 ≤ tb :=
    le_trans (by have := minSum_mono Lb hkb_le; omega) hbM_sp.2.1
  have hkc_lo : tc ≤ maxSum Lc kc + (v - 1) :=
    le_trans hcm_sp.2.1 (by have := maxSum_mono Lc hkc_ge; omega)
  have hkc_hi : minSum Lc kc + 1 ≤ tc :=
    le_trans (by have := minSum_mono Lc hkc_le; omega) hcM_sp.2.1
  have hnlt : tb < maxSum Lb kb + (w - 1) ∨ tc < maxSum Lc kc + (v - 1) := by
    by_cases heq : kbm + kcm = target
    · have hkb_e : kb = kbm := by omega
      have hkc_e : kc = kcm := by omega
      rw [hkb_e, hkc_e]; exact hnot_lt heq
    · by_cases hb_gt : kbm < kb
      · left
        have h1 : maxSum Lb kbm + 1 ≤ maxSum Lb kb := by
          have hs1 := maxSum_succ_ge_add_one hbp (k := kbm) (by omega)
          have hs2 := maxSum_mono Lb (by omega : kbm + 1 ≤ kb)
          omega
        omega
      · right
        have hc_gt : kcm < kc := by omega
        have h1 : maxSum Lc kcm + 1 ≤ maxSum Lc kc := by
          have hs1 := maxSum_succ_ge_add_one hcp (k := kcm) (by omega)
          have hs2 := maxSum_mono Lc (by omega : kcm + 1 ≤ kc)
          omega
        omega
  have hnrt : minSum Lb kb + 1 < tb ∨ minSum Lc kc + 1 < tc := by
    by_cases heq : kbM + kcM = target
    · have hkb_e : kb = kbM := by omega
      have hkc_e : kc = kcM := by omega
      rw [hkb_e, hkc_e]; exact hnot_rt heq
    · by_cases hb_lt : kb < kbM
      · left
        have h1 : minSum Lb kb + 1 ≤ minSum Lb kbM := by
          have hs1 := minSum_succ_ge_add_one hbp (k := kb) (by omega)
          have hs2 := minSum_mono Lb (by omega : kb + 1 ≤ kbM)
          omega
        omega
      · right
        have hc_lt : kc < kcM := by omega
        have h1 : minSum Lc kc + 1 ≤ minSum Lc kcM := by
          have hs1 := minSum_succ_ge_add_one hcp (k := kc) (by omega)
          have hs2 := minSum_mono Lc (by omega : kc + 1 ≤ kcM)
          omega
        omega
  have hopt := h2_avoid11_of_strict hsb hsc hw3 hv3 htb1 htc1
    (le_trans hkb_le hbM_sp.1) (le_trans hkc_le hcM_sp.1) hkb_lo hkb_hi hkc_lo hkc_hi hnlt hnrt
  rcases gc_avoid11_split hsb hsc hgb hgc (le_trans hkb_le hbM_sp.1) (le_trans hkc_le hcM_sp.1)
      (by omega) (by omega) htb1 htc1 hopt with
    ⟨b2, b1, c2, c1, w2, w1, v2, v1, hspb, hspc, hcb, hcc, hwb, hvc, hww, hvv,
      hw21, hw11, hv21, hv11, hwv2, hwv1⟩
  exact ⟨b1, b2, c1, c2, w1, w2, v1, v2, by rw [hspb, add_comm], by rw [hspc, add_comm],
    by omega, hwb, hvc, by omega, by omega, hw11, hw21, hv11, hv21, hwv1, hwv2⟩

/-- Universal shifted Golden Crossing master theorem on `d2 ∈ [d2_lo, d2_hi]` (`tb = d2 - sb`,
    `tc = d2 - sc`) when `7 ≤ w + v` (so `w = 3 ∧ v = 3` cannot occur!). -/
private lemma h2_gc_shift {Lb Lc : List ℕ} {w v d2_lo d2_hi sb sc target : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hbp : ∀ x ∈ Lb, 1 ≤ x) (hcp : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ w) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hnot_all_b : Lb = [] ∨ ∃ x ∈ Lb, x < w) (hnot_all_c : Lc = [] ∨ ∃ y ∈ Lc, y < v)
    (hgb : maxGapOk (w - 2) Lb) (hgc : maxGapOk (v - 2) Lc)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hd_le : d2_lo ≤ d2_hi) (hsb_lo : sb + 1 ≤ d2_lo) (hsc_lo : sc + 1 ≤ d2_lo)
    (hhi_b : d2_hi ≤ Lb.sum + (w - 1) + sb) (hhi_c : d2_hi ≤ Lc.sum + (v - 1) + sc)
    (hstep : ∀ d2, d2_lo ≤ d2 → d2 < d2_hi →
      gcMinK Lb w (d2 + 1 - sb) + gcMinK Lc v (d2 + 1 - sc) ≤
      gcMaxK Lb w (d2 - sb) + gcMaxK Lc v (d2 - sc) + 1)
    (hlo : gcMinK Lb w (d2_lo - sb) + gcMinK Lc v (d2_lo - sc) ≤ target)
    (hhi : target ≤ gcMaxK Lb w (d2_hi - sb) + gcMaxK Lc v (d2_hi - sc))
    (hleft_ok : gcMinK Lb w (d2_lo - sb) + gcMinK Lc v (d2_lo - sc) = target →
      d2_lo - sb < maxSum Lb (gcMinK Lb w (d2_lo - sb)) + (w - 1) ∨
      d2_lo - sc < maxSum Lc (gcMinK Lc v (d2_lo - sc)) + (v - 1) ∨
      (d2_lo < d2_hi ∧ gcMinK Lb w (d2_lo + 1 - sb) + gcMinK Lc v (d2_lo + 1 - sc) ≤ target))
    (hright_ok : gcMaxK Lb w (d2_hi - sb) + gcMaxK Lc v (d2_hi - sc) = target →
      minSum Lb (gcMaxK Lb w (d2_hi - sb)) + 1 < d2_hi - sb ∨
      minSum Lc (gcMaxK Lc v (d2_hi - sc)) + 1 < d2_hi - sc ∨
      (d2_lo < d2_hi ∧ target ≤ gcMaxK Lb w (d2_hi - 1 - sb) + gcMaxK Lc v (d2_hi - 1 - sc))) :
    ∃ (d2 : ℕ) (b1 b2 c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
      d2_lo ≤ d2 ∧ d2 ≤ d2_hi ∧
      (Lb : Multiset ℕ) = b1 + b2 ∧ (Lc : Multiset ℕ) = c1 + c2 ∧
      b2.card + c2.card = target ∧
      w2 + b2.sum = d2 - sb ∧ v2 + c2.sum = d2 - sc ∧
      w1 + w2 = w ∧ v1 + v2 = v ∧
      1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 := by
  let P : ℕ → Prop := fun d2 => gcMinK Lb w (d2 - sb) + gcMinK Lc v (d2 - sc) ≤ target
  rcases exists_max_below (P := P) hd_le hlo with ⟨d2, hd_lo, hd_hi, hP, hmax⟩
  have hM_ge : target ≤ gcMaxK Lb w (d2 - sb) + gcMaxK Lc v (d2 - sc) := by
    by_cases heq : d2 = d2_hi
    · rwa [heq]
    · have hgt : target < gcMinK Lb w (d2 + 1 - sb) + gcMinK Lc v (d2 + 1 - sc) :=
        lt_of_not_ge (hmax (by omega))
      have hst := hstep d2 hd_lo (by omega)
      omega
  have htry : ∀ d0, d2_lo ≤ d0 → d0 ≤ d2_hi →
      gcMinK Lb w (d0 - sb) + gcMinK Lc v (d0 - sc) ≤ target →
      target ≤ gcMaxK Lb w (d0 - sb) + gcMaxK Lc v (d0 - sc) →
      (gcMinK Lb w (d0 - sb) + gcMinK Lc v (d0 - sc) = target →
        d0 - sb < maxSum Lb (gcMinK Lb w (d0 - sb)) + (w - 1) ∨
        d0 - sc < maxSum Lc (gcMinK Lc v (d0 - sc)) + (v - 1)) →
      (gcMaxK Lb w (d0 - sb) + gcMaxK Lc v (d0 - sc) = target →
        minSum Lb (gcMaxK Lb w (d0 - sb)) + 1 < d0 - sb ∨
        minSum Lc (gcMaxK Lc v (d0 - sc)) + 1 < d0 - sc) →
      ∃ (d2 : ℕ) (b1 b2 c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
        d2_lo ≤ d2 ∧ d2 ≤ d2_hi ∧
        (Lb : Multiset ℕ) = b1 + b2 ∧ (Lc : Multiset ℕ) = c1 + c2 ∧
        b2.card + c2.card = target ∧
        w2 + b2.sum = d2 - sb ∧ v2 + c2.sum = d2 - sc ∧
        w1 + w2 = w ∧ v1 + v2 = v ∧
        1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
        3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 := fun d0 h0l h0h h0m h0M hnlt hnrt => by
    rcases h2_gc_shift_point hsb hsc hbp hcp hble hcle hnot_all_b hnot_all_c hgb hgc
        hw3 hv3 (by omega) (by omega) (by omega) (by omega) h0m h0M hnlt hnrt with
      ⟨b1, b2, c1, c2, w1, w2, v1, v2, rest⟩
    exact ⟨d0, b1, b2, c1, c2, w1, w2, v1, v2, h0l, h0h, rest⟩
  -- Helper: if d2 is not left-tight and not right-tight, done!
  by_cases hlt_bad : gcMinK Lb w (d2 - sb) + gcMinK Lc v (d2 - sc) = target ∧
      d2 - sb = maxSum Lb (gcMinK Lb w (d2 - sb)) + (w - 1) ∧
      d2 - sc = maxSum Lc (gcMinK Lc v (d2 - sc)) + (v - 1)
  · -- d2 is BOTH-left-tight!
    by_cases hd_eq_lo : d2 = d2_lo
    · subst hd_eq_lo
      rcases hleft_ok hlt_bad.1 with h1 | h2 | ⟨hlt_d, hP1⟩
      · omega
      · omega
      · exact absurd hP1 (hmax hlt_d)
    · -- d2 > d2_lo: step to d2 - 1 (since 7 <= w + v, strictly not right-tight at d2 - 1!)
      have hbm_prev : gcMinK Lb w (d2 - 1 - sb) ≤ gcMinK Lb w (d2 - sb) :=
        gcMinK_mono (by omega) (by omega)
      have hcm_prev : gcMinK Lc v (d2 - 1 - sc) ≤ gcMinK Lc v (d2 - sc) :=
        gcMinK_mono (by omega) (by omega)
      have hbm_sp := gcMinK_spec (L := Lb) (w := w) (t := d2 - sb) (by omega)
      have hcm_sp := gcMinK_spec (L := Lc) (w := v) (t := d2 - sc) (by omega)
      have hmb_le : minSum Lb (gcMinK Lb w (d2 - sb)) ≤ maxSum Lb (gcMinK Lb w (d2 - sb)) :=
        minSum_le_maxSum hsb hbm_sp.1
      have hmc_le : minSum Lc (gcMinK Lc v (d2 - sc)) ≤ maxSum Lc (gcMinK Lc v (d2 - sc)) :=
        minSum_le_maxSum hsc hcm_sp.1
      have hkbM_prev : gcMinK Lb w (d2 - sb) ≤ gcMaxK Lb w (d2 - 1 - sb) := by
        by_contra hgt
        have hsp := gcMaxK_spec (L := Lb) (w := w) (t := d2 - 1 - sb) (by omega) (by omega) (by omega)
        have := hsp.2.2 (gcMinK Lb w (d2 - sb)) hbm_sp.1 (by omega)
        omega
      have hkcM_prev : gcMinK Lc v (d2 - sc) ≤ gcMaxK Lc v (d2 - 1 - sc) := by
        by_contra hgt
        have hsp := gcMaxK_spec (L := Lc) (w := v) (t := d2 - 1 - sc) (by omega) (by omega) (by omega)
        have := hsp.2.2 (gcMinK Lc v (d2 - sc)) hcm_sp.1 (by omega)
        omega
      exact htry (d2 - 1) (by omega) (by omega) (by omega) (by omega)
        (fun heq_prev => by
          have hb_e : gcMinK Lb w (d2 - 1 - sb) = gcMinK Lb w (d2 - sb) := by omega
          left; rw [hb_e]; omega)
        (fun heq_prev => by
          have hb_e : gcMaxK Lb w (d2 - 1 - sb) = gcMinK Lb w (d2 - sb) := by omega
          have hc_e : gcMaxK Lc v (d2 - 1 - sc) = gcMinK Lc v (d2 - sc) := by omega
          rw [hb_e, hc_e]
          by_cases hw4 : 4 ≤ w
          · left; omega
          · right; omega)
  · -- d2 is NOT both-left-tight; check right-tightness at d2
    by_cases hrt_bad : gcMaxK Lb w (d2 - sb) + gcMaxK Lc v (d2 - sc) = target ∧
        minSum Lb (gcMaxK Lb w (d2 - sb)) + 1 = d2 - sb ∧
        minSum Lc (gcMaxK Lc v (d2 - sc)) + 1 = d2 - sc
    · by_cases hd_eq_hi : d2 = d2_hi
      · subst hd_eq_hi
        rcases hright_ok hrt_bad.1 with h1 | h2 | ⟨hlt_d, hM_prev⟩
        · omega
        · omega
        · have hbM_p := gcMaxK_spec (L := Lb) (w := w) (t := d2 - 1 - sb) (by omega) (by omega) (by omega)
          have hbM_le := gcMaxK_mono (L := Lb) (w := w) (by omega) (by omega) (by omega : d2 - 1 - sb ≤ d2 - sb) (by omega)
          have hcM_le := gcMaxK_mono (L := Lc) (w := v) (by omega) (by omega) (by omega : d2 - 1 - sc ≤ d2 - sc) (by omega)
          have hb_e : gcMaxK Lb w (d2 - 1 - sb) = gcMaxK Lb w (d2 - sb) := by omega
          rw [hb_e] at hbM_p; omega
      · -- d2 < d2_hi: minSum + 1 = t implies maxSum + (w - 1) >= t + 1, contradicting hmax
        have hbM_sp := gcMaxK_spec (L := Lb) (w := w) (t := d2 - sb) (by clear * - hw3; omega) (by clear * - hd_lo hsb_lo; omega) (by clear * - hd_hi hhi_b; omega)
        have hcM_sp := gcMaxK_spec (L := Lc) (w := v) (t := d2 - sc) (by clear * - hv3; omega) (by clear * - hd_lo hsc_lo; omega) (by clear * - hd_hi hhi_c; omega)
        have hmb_le := minSum_le_maxSum hsb hbM_sp.1
        have hmc_le := minSum_le_maxSum hsc hcM_sp.1
        have hbm1 : gcMinK Lb w (d2 + 1 - sb) ≤ gcMaxK Lb w (d2 - sb) := by
          by_contra hgt
          have hsp := gcMinK_spec (L := Lb) (w := w) (t := d2 + 1 - sb) (by clear * - hd_eq_hi hd_hi hhi_b; omega)
          have hlt := hsp.2.2 (gcMaxK Lb w (d2 - sb)) (by clear * - hgt; omega)
          clear * - hlt hmb_le hrt_bad hw3 hd_lo hsb_lo; omega
        have hcm1 : gcMinK Lc v (d2 + 1 - sc) ≤ gcMaxK Lc v (d2 - sc) := by
          by_contra hgt
          have hsp := gcMinK_spec (L := Lc) (w := v) (t := d2 + 1 - sc) (by clear * - hd_eq_hi hd_hi hhi_c; omega)
          have hlt := hsp.2.2 (gcMaxK Lc v (d2 - sc)) (by clear * - hgt; omega)
          clear * - hlt hmc_le hrt_bad hv3 hd_lo hsc_lo; omega
        exact absurd (show P (d2 + 1) by dsimp only [P]; clear * - hbm1 hcm1 hrt_bad; omega)
          (hmax (by clear * - hd_hi hd_eq_hi; omega))
    · exact htry d2 hd_lo hd_hi hP hM_ge
        (fun heq => by
          have hb_sp := gcMinK_spec (L := Lb) (w := w) (t := d2 - sb) (by clear * - hd_hi hhi_b; omega)
          have hc_sp := gcMinK_spec (L := Lc) (w := v) (t := d2 - sc) (by clear * - hd_hi hhi_c; omega)
          by_contra h; push Not at h
          exact hlt_bad ⟨heq, by clear * - hb_sp h; omega, by clear * - hc_sp h; omega⟩)
        (fun heq => by
          have hb_sp := gcMaxK_spec (L := Lb) (w := w) (t := d2 - sb) (by clear * - hw3; omega) (by clear * - hd_lo hsb_lo; omega) (by clear * - hd_hi hhi_b; omega)
          have hc_sp := gcMaxK_spec (L := Lc) (w := v) (t := d2 - sc) (by clear * - hv3; omega) (by clear * - hd_lo hsc_lo; omega) (by clear * - hd_hi hhi_c; omega)
          by_contra h; push Not at h
          exact hrt_bad ⟨heq, by clear * - hb_sp h; omega, by clear * - hc_sp h; omega⟩)

-- Write your proof section here (keep 'end <namespace>' at the bottom).

private lemma maxGapOk_of_le_add {G lo hi : ℕ} {L : List ℕ}
    (hlo : ∀ x ∈ L, lo ≤ x) (hhi : ∀ x ∈ L, x ≤ hi) (hG : hi ≤ lo + G) :
    maxGapOk G L := fun i h => by
  have h1 := hlo L[i] (List.getElem_mem (by omega))
  have h2 := hhi L[i + 1] (List.getElem_mem h)
  omega

private lemma h1_build_M1_twoEdges {d₁ w₁ v₁ w₁' v₁' : ℕ} {B₁' C₁' : Multiset ℕ}
    (hw₁ : 1 ≤ w₁) (hv₁ : 1 ≤ v₁) (hw₁' : 1 ≤ w₁') (hv₁' : 1 ≤ v₁')
    (hwv₁ : 3 ≤ w₁ + v₁) (hwv₁' : 3 ≤ w₁' + v₁')
    (hBp : ∀ x ∈ B₁', 0 < x) (hCp : ∀ y ∈ C₁', 0 < y)
    (hbs : w₁ + w₁' + B₁'.sum = d₁) (hcs : v₁ + v₁' + C₁'.sum = d₁)
    (hfd : B₁'.card + C₁'.card + 3 ≤ d₁)
    (hok : (1 ∈ B₁' ∨ 1 ∈ C₁') ∨ (w₁' = 1 ∧ v₁' = 2) ∨ (v₁' = 1 ∧ w₁' = 2)) :
    HasMultiTreeTwoEdges d₁ (w₁ ::ₘ w₁' ::ₘ B₁') (v₁ ::ₘ v₁' ::ₘ C₁') w₁ v₁ w₁' v₁' := by
  rcases hok with h1in | ⟨hw1p, hv1p⟩ | ⟨hv1p, hw1p⟩
  · exact universal_multiTree_twoEdges d₁ hw₁ hv₁ hw₁' hv₁' hwv₁ hwv₁' hBp hCp hbs hcs hfd h1in
  · subst hw1p; subst hv1p
    by_cases h0 : B₁'.card + C₁'.card = 0
    · have hB0 : B₁' = 0 := Multiset.card_eq_zero.mp (by omega)
      have hC0 : C₁' = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hB0; subst hC0
      simp only [Multiset.sum_zero, add_zero] at hbs hcs
      simpa [Multiset.insert_eq_cons] using
        twoEdges_f3 d₁ hw₁ hv₁ le_rfl (by omega) hwv₁ (by omega) hbs hcs (by omega)
    · have hsub : HasMultiTreeEdgeAt (d₁ - 1) (w₁ ::ₘ B₁') (v₁ ::ₘ 1 ::ₘ C₁') w₁ v₁ :=
        universal_multiTree_edgeAt (d₁ - 1) (by simp only [Multiset.card_cons]; omega)
          hw₁ hv₁ hwv₁ hBp
          (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (hCp y))
          (by omega) (by simp only [Multiset.sum_cons]; omega)
          (by simp only [Multiset.card_cons]; omega) (Or.inr (Multiset.mem_cons_self 1 C₁'))
      have hres := hasMultiTreeTwoEdges_swap_edges
        (twoEdges_of_w1_eq_one (d := d₁) (v₁ := 2) (w₂ := w₁) (v₂ := v₁)
          le_rfl hw₁ hv₁ (by omega) hsub)
      rwa [Multiset.cons_swap 1 w₁, Multiset.cons_swap 2 v₁] at hres
  · subst hv1p; subst hw1p
    by_cases h0 : B₁'.card + C₁'.card = 0
    · have hB0 : B₁' = 0 := Multiset.card_eq_zero.mp (by omega)
      have hC0 : C₁' = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hB0; subst hC0
      simp only [Multiset.sum_zero, add_zero] at hbs hcs
      simpa [Multiset.insert_eq_cons] using
        twoEdges_f3 d₁ hw₁ hv₁ (by omega) le_rfl hwv₁ (by omega) hbs hcs (by omega)
    · have hsub : HasMultiTreeEdgeAt (d₁ - 1) (w₁ ::ₘ 1 ::ₘ B₁') (v₁ ::ₘ C₁') w₁ v₁ :=
        universal_multiTree_edgeAt (d₁ - 1) (by simp only [Multiset.card_cons]; omega)
          hw₁ hv₁ hwv₁
          (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (hBp x)) hCp
          (by simp only [Multiset.sum_cons]; omega) (by omega)
          (by simp only [Multiset.card_cons]; omega) (Or.inl (Multiset.mem_cons_self 1 B₁'))
      have hres := hasMultiTreeTwoEdges_swap_edges
        (twoEdges_of_v1_eq_one (d := d₁) (w₁ := 2) (w₂ := w₁) (v₂ := v₁)
          le_rfl hw₁ hv₁ (by omega) hsub)
      rwa [Multiset.cons_swap 2 w₁, Multiset.cons_swap 1 v₁] at hres

private lemma h1_build_M1_twoEdges_either {d₁ w₁ v₁ w₁' v₁' : ℕ} {B₁' C₁' : Multiset ℕ}
    (hw₁ : 1 ≤ w₁) (hv₁ : 1 ≤ v₁) (hw₁' : 1 ≤ w₁') (hv₁' : 1 ≤ v₁')
    (hwv₁ : 3 ≤ w₁ + v₁) (hwv₁' : 3 ≤ w₁' + v₁')
    (hBp : ∀ x ∈ B₁', 0 < x) (hCp : ∀ y ∈ C₁', 0 < y)
    (hbs : w₁ + w₁' + B₁'.sum = d₁) (hcs : v₁ + v₁' + C₁'.sum = d₁)
    (hfd : B₁'.card + C₁'.card + 3 ≤ d₁)
    (hok : (1 ∈ B₁' ∨ 1 ∈ C₁') ∨ (w₁ = 1 ∧ v₁ = 2) ∨ (v₁ = 1 ∧ w₁ = 2) ∨
      (w₁' = 1 ∧ v₁' = 2) ∨ (v₁' = 1 ∧ w₁' = 2)) :
    HasMultiTreeTwoEdges d₁ (w₁ ::ₘ w₁' ::ₘ B₁') (v₁ ::ₘ v₁' ::ₘ C₁') w₁ v₁ w₁' v₁' := by
  rcases hok with h1 | h12a | h21a | h12b | h21b
  · exact h1_build_M1_twoEdges hw₁ hv₁ hw₁' hv₁' hwv₁ hwv₁' hBp hCp hbs hcs hfd (Or.inl h1)
  · have hsw := h1_build_M1_twoEdges hw₁' hv₁' hw₁ hv₁ hwv₁' hwv₁ hBp hCp
      (by clear * - hbs; omega) (by clear * - hcs; omega) hfd (Or.inr (Or.inl h12a))
    have hres := hasMultiTreeTwoEdges_swap_edges hsw
    rwa [Multiset.cons_swap w₁' w₁, Multiset.cons_swap v₁' v₁] at hres
  · have hsw := h1_build_M1_twoEdges hw₁' hv₁' hw₁ hv₁ hwv₁' hwv₁ hBp hCp
      (by clear * - hbs; omega) (by clear * - hcs; omega) hfd (Or.inr (Or.inr h21a))
    have hres := hasMultiTreeTwoEdges_swap_edges hsw
    rwa [Multiset.cons_swap w₁' w₁, Multiset.cons_swap v₁' v₁] at hres
  · exact h1_build_M1_twoEdges hw₁ hv₁ hw₁' hv₁' hwv₁ hwv₁' hBp hCp hbs hcs hfd (Or.inr (Or.inl h12b))
  · exact h1_build_M1_twoEdges hw₁ hv₁ hw₁' hv₁' hwv₁ hwv₁' hBp hCp hbs hcs hfd (Or.inr (Or.inr h21b))

/-! ### Section 4B.0: Zero-`1`s `M₁` Builder, `HasEdgeAt` + `hasR1Edge_universal` Gluing, & Concrete Genus-0 Atoms -/

/-- Build `HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v` with zero `1`s in `b_rem` or `c_rem`
    using `universal_multiTree` on `Fin (d - 1)` + `lift_opB`. -/
private lemma edgeAt_of_w_eq_one_no1 {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hb_ne : b_rem ≠ 0)
    (hbp : ∀ x ∈ b_rem, 0 < x) (hcp : ∀ y ∈ c_rem, 0 < y)
    (hbs : 1 + b_rem.sum = d) (hcs : v + c_rem.sum = d)
    (hgcd : (b_rem + ((v - 1) ::ₘ c_rem)).gcd * (b_rem.card + c_rem.card) ≤ d - 1) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hb_sum_pos : 1 ≤ b_rem.sum := by
    rcases Multiset.exists_mem_of_ne_zero hb_ne with ⟨a, ha⟩
    exact le_trans (hbp a ha) (Multiset.le_sum_of_mem ha)
  have hd_eq : d - 1 + 1 = d := by clear * - hbs hb_sum_pos; omega
  have hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem) :=
    universal_multiTree (b_rem.card + ((v - 1) ::ₘ c_rem).card) (d := d - 1) rfl
      hb_ne Multiset.cons_ne_zero hbp
      (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h hv2; omega) (hcp y))
      (by clear * - hbs; omega) (by rw [Multiset.sum_cons]; clear * - hcs hv2; omega)
      (by rw [Multiset.card_cons]; simpa using hgcd)
  rcases hmt with ⟨x, y, z, g, hxyz, htr, hgx, hfx, hfy, hfz, _, hzg⟩
  have hv_mem : v - 1 ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hv_mem with ⟨u₀, hu₀⟩
  rcases hzg u₀ with ⟨w, hzw, hxgw⟩
  have hzw_oL : oL z w = v - 1 := by rw [← oL_of_sameCycle hzw, hu₀]
  have hxw_oL : oL x (y w) = b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 := by
    rw [← oL_of_sameCycle hxgw, hgx]
  have hcard_f : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    rw [Multiset.card_cons]; clear * -; omega
  rcases lift_opB hxyz htr w with ⟨hxyz', htr', hfx', hfy', hfz', hy0, hz0, _, _, _, _⟩
  let t := swap w.succ (0 : Fin (d - 1 + 1))
  let ty := swap (y w).succ (0 : Fin (d - 1 + 1))
  let x' := ext0 x * ty
  let y' := ext0 y
  let z' := t * ext0 z
  have hfx_eq : fullCycleType x' = (b_rem.card + c_rem.card + 1) ::ₘ
      Multiset.replicate (d - 1 + 1 - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x' + {oL x (y w)} = fullCycleType x + {oL x (y w) + 1} at hfx'
    rw [hxw_oL, hcard_f, hfx, hcard_f] at hfx'
    have hsub : d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - 1 - (b_rem.card + c_rem.card) := by clear * -; omega
    rw [hsub]
    exact add_right_cancel (by rw [hfx']; simp only [← Multiset.singleton_add]; abel)
  have hfy_eq : fullCycleType y' = 1 ::ₘ b_rem := by
    change fullCycleType y' = fullCycleType y + {1} at hfy'
    rw [hfy', hfy, add_comm, Multiset.singleton_add]
  have hfz_eq : fullCycleType z' = v ::ₘ c_rem := by
    change fullCycleType z' + {oL z w} = fullCycleType z + {oL z w + 1} at hfz'
    rw [hzw_oL, hfz, show v - 1 + 1 = v by clear * - hv2; omega] at hfz'
    exact add_right_cancel (by rw [hfz']; simp only [← Multiset.singleton_add]; abel)
  have hz0' : oL z' 0 = v := by change oL z' 0 = oL z w + 1 at hz0; rw [hz0, hzw_oL]; clear * - hv2; omega
  have hcard_out : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; clear * -; omega
  exact edgeAt_cast hd_eq ⟨x', y', z', 0, hxyz', htr', by rw [hcard_out]; exact hfx_eq, hfy_eq, hfz_eq, hy0, hz0'⟩

/-- Iterated `twoEdges_lift_opA_first` (`r` steps on edge 1). -/
private lemma twoEdges_lift_opA_first_iter (r : ℕ) :
    ∀ {d w₁ v₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ},
    b_rem.card + c_rem.card + 3 ≤ d →
    HasMultiTreeTwoEdges d (w₁ ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) w₁ v₁ w₂ v₂ →
    HasMultiTreeTwoEdges (d + r) ((w₁ + r) ::ₘ w₂ ::ₘ b_rem) ((v₁ + r) ::ₘ v₂ ::ₘ c_rem)
      (w₁ + r) (v₁ + r) w₂ v₂ := by
  induction r with
  | zero => intro d w₁ v₁ w₂ v₂ b_rem c_rem _ ht; simpa using ht
  | succ r ih =>
    intro d w₁ v₁ w₂ v₂ b_rem c_rem hfd ht
    have h1 := ih hfd ht
    have h2 := twoEdges_lift_opA_first (by omega) h1
    simpa [Nat.add_assoc] using h2

/-- Iterated `twoEdges_lift_opA_first` on edge 2 (`r` steps). -/
private lemma twoEdges_lift_opA_second_iter (r : ℕ) {d w₁ v₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ}
    (hfd : b_rem.card + c_rem.card + 3 ≤ d)
    (ht : HasMultiTreeTwoEdges d (w₁ ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) w₁ v₁ w₂ v₂) :
    HasMultiTreeTwoEdges (d + r) (w₁ ::ₘ (w₂ + r) ::ₘ b_rem) (v₁ ::ₘ (v₂ + r) ::ₘ c_rem)
      w₁ v₁ (w₂ + r) (v₂ + r) := by
  have h1 := hasMultiTreeTwoEdges_swap_edges ht
  rw [Multiset.cons_swap w₁ w₂, Multiset.cons_swap v₁ v₂] at h1
  have h2 := twoEdges_lift_opA_first_iter r hfd h1
  have h3 := hasMultiTreeTwoEdges_swap_edges h2
  rwa [Multiset.cons_swap (w₂ + r) w₁, Multiset.cons_swap (v₂ + r) v₁] at h3

/-- Base case for zero-`1`s `M₁` after peeling `r₁ = min w₁ v₁ - 1` and `r₂ = min w₂ v₂ - 1`
    so `min w₁' v₁' = 1` and `min w₂' v₂' = 1`. -/
private lemma h1_build_M1_twoEdges_no1_base {d' w₁' v₁' w₂' v₂' : ℕ} {B₁' C₁' : Multiset ℕ}
    (hw₁' : 1 ≤ w₁') (hv₁' : 1 ≤ v₁') (hw₂' : 1 ≤ w₂') (hv₂' : 1 ≤ v₂')
    (hmin1 : min w₁' v₁' = 1) (hmin2 : min w₂' v₂' = 1)
    (hne1 : w₁' ≠ v₁') (hne2 : w₂' ≠ v₂')
    (hnot0 : ¬ (B₁' = 0 ∧ C₁' = 0))
    (hBp : ∀ x ∈ B₁', 0 < x) (hCp : ∀ y ∈ C₁', 0 < y)
    (hbs' : w₁' + w₂' + B₁'.sum = d') (hcs' : v₁' + v₂' + C₁'.sum = d')
    (hfd' : B₁'.card + C₁'.card + 3 ≤ d')
    (hneB : w₁' < v₁' → w₂' < v₂' → B₁' ≠ 0 ∨ C₁' = 0)
    (hneC : v₁' < w₁' → v₂' < w₂' → C₁' ≠ 0 ∨ B₁' = 0)
    (hgcd : (B₁' + C₁' + {if w₁' < v₁' then v₁' - w₁' else w₁' - v₁',
      if w₂' < v₂' then v₂' - w₂' else w₂' - v₂'}).gcd * (B₁'.card + C₁'.card + 1) ≤ d' - 2) :
    HasMultiTreeTwoEdges d' (w₁' ::ₘ w₂' ::ₘ B₁') (v₁' ::ₘ v₂' ::ₘ C₁') w₁' v₁' w₂' v₂' := by
  rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1 <;> rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
  · have hBne : B₁' ≠ 0 := (hneB hlt1 hlt2).elim id (fun hC0 hB0 => hnot0 ⟨hB0, hC0⟩)
    have hw1 : w₁' = 1 := by clear * - hmin1 hlt1; omega
    have hw2 : w₂' = 1 := by clear * - hmin2 hlt2; omega
    subst hw1; subst hw2
    have hsub : HasMultiTreeEdgeAt (d' - 1) (1 ::ₘ B₁') (v₂' ::ₘ (v₁' - 1) ::ₘ C₁') 1 v₂' :=
      edgeAt_of_w_eq_one_no1 (by clear * - hlt2; omega) hBne hBp
        (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h hlt1; omega) (hCp y))
        (by clear * - hbs'; omega) (by rw [Multiset.sum_cons]; clear * - hcs' hlt1; omega)
        (by rw [Multiset.card_cons]
            have heq : B₁' + ((v₂' - 1) ::ₘ (v₁' - 1) ::ₘ C₁') =
                B₁' + C₁' + {if 1 < v₁' then v₁' - 1 else 1 - v₁',
                  if 1 < v₂' then v₂' - 1 else 1 - v₂'} := by
              rw [if_pos hlt1, if_pos hlt2]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
            rw [heq]; clear * - hgcd; omega)
    exact twoEdges_of_w1_eq_one (by clear * - hlt1; omega) le_rfl (by clear * - hlt2; omega) hfd' hsub
  · have hw1 : w₁' = 1 := by clear * - hmin1 hlt1; omega
    have hv2 : v₂' = 1 := by clear * - hmin2 hgt2; omega
    subst hw1; subst hv2
    have hsub : HasMultiTreeEdgeAt (d' - 1) (w₂' ::ₘ B₁') (1 ::ₘ (v₁' - 1) ::ₘ C₁') w₂' 1 :=
      edgeAt_symm (edgeAt_of_w_eq_one_no1 (by clear * - hgt2; omega) Multiset.cons_ne_zero
        (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h hlt1; omega) (hCp y)) hBp
        (by rw [Multiset.sum_cons]; clear * - hcs' hlt1; omega) (by clear * - hbs'; omega)
        (by rw [Multiset.card_cons]
            have heq : ((v₁' - 1) ::ₘ C₁') + ((w₂' - 1) ::ₘ B₁') =
                B₁' + C₁' + {if 1 < v₁' then v₁' - 1 else 1 - v₁',
                  if w₂' < 1 then 1 - w₂' else w₂' - 1} := by
              rw [if_pos hlt1, if_neg (by clear * - hgt2; omega)]
              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
            rw [heq, show C₁'.card + 1 + B₁'.card = B₁'.card + C₁'.card + 1 by clear * -; omega]
            clear * - hgcd; omega))
    exact twoEdges_of_w1_eq_one (by clear * - hlt1; omega) (by clear * - hgt2; omega) le_rfl hfd' hsub
  · have hv1 : v₁' = 1 := by clear * - hmin1 hgt1; omega
    have hw2 : w₂' = 1 := by clear * - hmin2 hlt2; omega
    subst hv1; subst hw2
    have hsub : HasMultiTreeEdgeAt (d' - 1) (1 ::ₘ (w₁' - 1) ::ₘ B₁') (v₂' ::ₘ C₁') 1 v₂' :=
      edgeAt_of_w_eq_one_no1 (by clear * - hlt2; omega) Multiset.cons_ne_zero
        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by clear * - h hgt1; omega) (hBp x)) hCp
        (by rw [Multiset.sum_cons]; clear * - hbs' hgt1; omega) (by clear * - hcs'; omega)
        (by rw [Multiset.card_cons]
            have heq : ((w₁' - 1) ::ₘ B₁') + ((v₂' - 1) ::ₘ C₁') =
                B₁' + C₁' + {if w₁' < 1 then 1 - w₁' else w₁' - 1,
                  if 1 < v₂' then v₂' - 1 else 1 - v₂'} := by
              rw [if_neg (by clear * - hgt1; omega), if_pos hlt2]
              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
            rw [heq, show B₁'.card + 1 + C₁'.card = B₁'.card + C₁'.card + 1 by clear * -; omega]
            clear * - hgcd; omega)
    exact twoEdges_of_v1_eq_one (by clear * - hgt1; omega) le_rfl (by clear * - hlt2; omega) hfd' hsub
  · have hCne : C₁' ≠ 0 := (hneC hgt1 hgt2).elim id (fun hB0 hC0 => hnot0 ⟨hB0, hC0⟩)
    have hv1 : v₁' = 1 := by clear * - hmin1 hgt1; omega
    have hv2 : v₂' = 1 := by clear * - hmin2 hgt2; omega
    subst hv1; subst hv2
    have hsub : HasMultiTreeEdgeAt (d' - 1) (w₂' ::ₘ (w₁' - 1) ::ₘ B₁') (1 ::ₘ C₁') w₂' 1 :=
      edgeAt_symm (edgeAt_of_w_eq_one_no1 (by clear * - hgt2; omega) hCne hCp
        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by clear * - h hgt1; omega) (hBp x))
        (by clear * - hcs'; omega) (by rw [Multiset.sum_cons]; clear * - hbs' hgt1; omega)
        (by rw [Multiset.card_cons]
            have heq : C₁' + ((w₂' - 1) ::ₘ (w₁' - 1) ::ₘ B₁') =
                B₁' + C₁' + {if w₁' < 1 then 1 - w₁' else w₁' - 1,
                  if w₂' < 1 then 1 - w₂' else w₂' - 1} := by
              rw [if_neg (by clear * - hgt1; omega), if_neg (by clear * - hgt2; omega)]
              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
            rw [heq, show C₁'.card + (B₁'.card + 1) = B₁'.card + C₁'.card + 1 by clear * -; omega]
            clear * - hgcd; omega))
    exact twoEdges_of_v1_eq_one (by clear * - hgt1; omega) (by clear * - hgt2; omega) le_rfl hfd' hsub

/-- Full `M₁` two-edge genus-0 builder supporting `1 ∈ B₁' ∨ 1 ∈ C₁'`, `|w - v| = 1`, or
    general zero-`1`s `w₁ ≠ v₁ ∧ w₂ ≠ v₂` with exact `gcd` and non-empty check. -/
private lemma h1_build_M1_twoEdges_full {d₁ w₁ v₁ w₂ v₂ : ℕ} {B₁' C₁' : Multiset ℕ}
    (hw₁ : 1 ≤ w₁) (hv₁ : 1 ≤ v₁) (hw₂ : 1 ≤ w₂) (hv₂ : 1 ≤ v₂)
    (hwv₁ : 3 ≤ w₁ + v₁) (hwv₂ : 3 ≤ w₂ + v₂)
    (hBp : ∀ x ∈ B₁', 0 < x) (hCp : ∀ y ∈ C₁', 0 < y)
    (hbs : w₁ + w₂ + B₁'.sum = d₁) (hcs : v₁ + v₂ + C₁'.sum = d₁)
    (hfd : B₁'.card + C₁'.card + 3 ≤ d₁)
    (hok : (1 ∈ B₁' ∨ 1 ∈ C₁') ∨
      (w₁ + 1 = v₁ ∧ w₁ - 1 ≤ d₁ - (B₁'.card + C₁'.card + 3)) ∨
      (v₁ + 1 = w₁ ∧ v₁ - 1 ≤ d₁ - (B₁'.card + C₁'.card + 3)) ∨
      (w₂ + 1 = v₂ ∧ w₂ - 1 ≤ d₁ - (B₁'.card + C₁'.card + 3)) ∨
      (v₂ + 1 = w₂ ∧ v₂ - 1 ≤ d₁ - (B₁'.card + C₁'.card + 3)) ∨
      (w₁ ≠ v₁ ∧ w₂ ≠ v₂ ∧
        (min w₁ v₁ - 1) + (min w₂ v₂ - 1) ≤ d₁ - (B₁'.card + C₁'.card + 3) ∧
        (w₁ < v₁ → w₂ < v₂ → B₁' ≠ 0 ∨ C₁' = 0) ∧
        (v₁ < w₁ → v₂ < w₂ → C₁' ≠ 0 ∨ B₁' = 0) ∧
        (B₁' + C₁' + {if w₁ < v₁ then v₁ - w₁ else w₁ - v₁,
          if w₂ < v₂ then v₂ - w₂ else w₂ - v₂}).gcd * (B₁'.card + C₁'.card + 1) ≤
          d₁ - min w₁ v₁ - min w₂ v₂)) :
    HasMultiTreeTwoEdges d₁ (w₁ ::ₘ w₂ ::ₘ B₁') (v₁ ::ₘ v₂ ::ₘ C₁') w₁ v₁ w₂ v₂ := by
  rcases hok with h1in | ⟨hdiff, hsl⟩ | ⟨hdiff, hsl⟩ | ⟨hdiff, hsl⟩ | ⟨hdiff, hsl⟩ |
      ⟨hne1, hne2, hsl, hneB, hneC, hgcd⟩
  · exact h1_build_M1_twoEdges_either hw₁ hv₁ hw₂ hv₂ hwv₁ hwv₂ hBp hCp hbs hcs hfd (Or.inl h1in)
  · set r := w₁ - 1
    have hbase := h1_build_M1_twoEdges_either (d₁ := d₁ - r) (w₁ := 1) (v₁ := 2) (w₁' := w₂) (v₁' := v₂)
      le_rfl (by decide) hw₂ hv₂ (by decide) hwv₂ hBp hCp (by clear * - hbs hw₁; omega)
      (by clear * - hcs hdiff hw₁; omega) (by clear * - hfd hsl; omega) (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hcast := hasMultiTreeTwoEdges_cast (show d₁ - r + r = d₁ by clear * - hbs hw₁; omega)
      (twoEdges_lift_opA_first_iter r (by clear * - hfd hsl; omega) hbase)
    rwa [show 1 + r = w₁ by clear * - hw₁; omega, show 2 + r = v₁ by clear * - hdiff hw₁; omega] at hcast
  · set r := v₁ - 1
    have hbase := h1_build_M1_twoEdges_either (d₁ := d₁ - r) (w₁ := 2) (v₁ := 1) (w₁' := w₂) (v₁' := v₂)
      (by decide) le_rfl hw₂ hv₂ (by decide) hwv₂ hBp hCp (by clear * - hbs hdiff hv₁; omega)
      (by clear * - hcs hv₁; omega) (by clear * - hfd hsl; omega) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hcast := hasMultiTreeTwoEdges_cast (show d₁ - r + r = d₁ by clear * - hcs hv₁; omega)
      (twoEdges_lift_opA_first_iter r (by clear * - hfd hsl; omega) hbase)
    rwa [show 2 + r = w₁ by clear * - hdiff hv₁; omega, show 1 + r = v₁ by clear * - hv₁; omega] at hcast
  · set r := w₂ - 1
    have hbase := h1_build_M1_twoEdges_either (d₁ := d₁ - r) (w₁ := w₁) (v₁ := v₁) (w₁' := 1) (v₁' := 2)
      hw₁ hv₁ le_rfl (by decide) hwv₁ (by decide) hBp hCp (by clear * - hbs hw₂; omega)
      (by clear * - hcs hdiff hw₂; omega) (by clear * - hfd hsl; omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have hcast := hasMultiTreeTwoEdges_cast (show d₁ - r + r = d₁ by clear * - hbs hw₂; omega)
      (twoEdges_lift_opA_second_iter r (by clear * - hfd hsl; omega) hbase)
    rwa [show 1 + r = w₂ by clear * - hw₂; omega, show 2 + r = v₂ by clear * - hdiff hw₂; omega] at hcast
  · set r := v₂ - 1
    have hbase := h1_build_M1_twoEdges_either (d₁ := d₁ - r) (w₁ := w₁) (v₁ := v₁) (w₁' := 2) (v₁' := 1)
      hw₁ hv₁ (by decide) le_rfl hwv₁ (by decide) hBp hCp (by clear * - hbs hdiff hv₂; omega)
      (by clear * - hcs hv₂; omega) (by clear * - hfd hsl; omega) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    have hcast := hasMultiTreeTwoEdges_cast (show d₁ - r + r = d₁ by clear * - hcs hv₂; omega)
      (twoEdges_lift_opA_second_iter r (by clear * - hfd hsl; omega) hbase)
    rwa [show 2 + r = w₂ by clear * - hdiff hv₂; omega, show 1 + r = v₂ by clear * - hv₂; omega] at hcast
  · by_cases h0 : B₁' = 0 ∧ C₁' = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp only [Multiset.sum_zero, add_zero] at hbs hcs
      simpa [Multiset.insert_eq_cons] using twoEdges_f3 d₁ hw₁ hv₁ hw₂ hv₂ hwv₁ hwv₂ hbs hcs hne1
    · set r₁ := min w₁ v₁ - 1
      set r₂ := min w₂ v₂ - 1
      set d' := d₁ - r₁ - r₂
      set w₁' := w₁ - r₁; set v₁' := v₁ - r₁
      set w₂' := w₂ - r₂; set v₂' := v₂ - r₂
      have hdiff1 : (if w₁' < v₁' then v₁' - w₁' else w₁' - v₁') = (if w₁ < v₁ then v₁ - w₁ else w₁ - v₁) := by
        dsimp only [w₁', v₁', r₁]; clear * - hw₁ hv₁; split_ifs <;> omega
      have hdiff2 : (if w₂' < v₂' then v₂' - w₂' else w₂' - v₂') = (if w₂ < v₂ then v₂ - w₂ else w₂ - v₂) := by
        dsimp only [w₂', v₂', r₂]; clear * - hw₂ hv₂; split_ifs <;> omega
      have hbase := h1_build_M1_twoEdges_no1_base (d' := d') (w₁' := w₁') (v₁' := v₁') (w₂' := w₂') (v₂' := v₂')
        (by clear * - hw₁ hv₁; omega) (by clear * - hw₁ hv₁; omega)
        (by clear * - hw₂ hv₂; omega) (by clear * - hw₂ hv₂; omega)
        (by clear * - hw₁ hv₁; omega) (by clear * - hw₂ hv₂; omega)
        (by clear * - hne1 hw₁ hv₁; omega) (by clear * - hne2 hw₂ hv₂; omega) h0 hBp hCp
        (by clear * - hbs hw₁ hv₁ hw₂ hv₂; omega) (by clear * - hcs hw₁ hv₁ hw₂ hv₂; omega)
        (by clear * - hfd hsl; omega)
        (fun h1 h2 => hneB (by clear * - h1 hw₁ hv₁; omega) (by clear * - h2 hw₂ hv₂; omega))
        (fun h1 h2 => hneC (by clear * - h1 hw₁ hv₁; omega) (by clear * - h2 hw₂ hv₂; omega))
        (by rw [hdiff1, hdiff2]; clear * - hgcd hw₁ hv₁ hw₂ hv₂ hbs; omega)
      have hlift1 := twoEdges_lift_opA_first_iter r₁ (by clear * - hfd hsl; omega) hbase
      have hlift2 := twoEdges_lift_opA_second_iter r₂ (by clear * - hfd hsl; omega) hlift1
      have hcast := hasMultiTreeTwoEdges_cast (show d' + r₁ + r₂ = d₁ by clear * - hbs hw₁ hv₁ hw₂ hv₂; omega) hlift2
      rwa [show w₁' + r₁ = w₁ by clear * - hw₁ hv₁; omega, show v₁' + r₁ = v₁ by clear * - hw₁ hv₁; omega,
           show w₂' + r₂ = w₂ by clear * - hw₂ hv₂; omega, show v₂' + r₂ = v₂ by clear * - hw₂ hv₂; omega] at hcast

/-- Upgraded `post_spread1` `Chain2Hub` builder using `hasR1Edge_universal (h = 1)` + `h1_build_M1_twoEdges_full`. -/
private lemma h1_r2_chain2hub_post_spread1_no1
    {d f₀ f₁ sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf s₂ rB rC d₀ kb w₀ v₀ : ℕ} {Lb Lc : List ℕ}
    (hf₀3 : 3 ≤ f₀) (hf₁3 : 3 ≤ f₁) (hs₂_le : s₂ ≤ sA)
    (hd_eq : f₀ + f₁ + 2 + sA = d)
    (hw₂_eq : w₂ = v₂ + c_leaf) (hs₂_eq : 2 + s₂ = w₂)
    (hw₂_lt : w₂ < W₂) (hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < V₂)
    (hc_pos : 1 ≤ c_leaf) (hwv₁' : 3 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hgb : maxGapOk 1 Lb) (hgc : maxGapOk 1 Lc)
    (hcard : Lb.length + Lc.length + rB + rC = f₀ + f₁ - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d)
    (hd₀_lo : f₀ ≤ d₀) (hd₀_hi : d₀ ≤ f₀ + (sA - s₂))
    (hkb_le : kb ≤ Lb.length) (hkb_K : kb ≤ f₀ - 3) (hkc_le : f₀ - 3 - kb ≤ Lc.length)
    (hw₀1 : 1 ≤ w₀) (hw₀_lt : w₀ < W₁) (hv₀1 : 1 ≤ v₀) (hv₀_lt : v₀ < V₁)
    (hwv₀ : 3 ≤ w₀ + v₀) (hwv₁ : 3 ≤ (W₁ - w₀) + (V₁ - v₀))
    (hb_min : minSum Lb kb + w₀ ≤ d₀) (hb_max : d₀ ≤ maxSum Lb kb + w₀)
    (hc_min : minSum Lc (f₀ - 3 - kb) + v₀ ≤ d₀) (hc_max : d₀ ≤ maxSum Lc (f₀ - 3 - kb) + v₀)
    (hm1_ok : 1 ≤ rB + rC ∨
      ((W₁ - w₀) + 1 = V₁ - v₀ ∧ (W₁ - w₀) - 1 ≤ (d - d₀ - w₂) - f₁) ∨
      ((V₁ - v₀) + 1 = W₁ - w₀ ∧ (V₁ - v₀) - 1 ≤ (d - d₀ - w₂) - f₁) ∨
      ((W₂ - w₂) + 1 = V₂ - v₂ ∧ (W₂ - w₂) - 1 ≤ (d - d₀ - w₂) - f₁) ∨
      ((V₂ - v₂) + 1 = W₂ - w₂ ∧ (V₂ - v₂) - 1 ≤ (d - d₀ - w₂) - f₁) ∨
      (W₁ - w₀ ≠ V₁ - v₀ ∧ W₂ - w₂ ≠ V₂ - v₂ ∧
        (min (W₁ - w₀) (V₁ - v₀) - 1) + (min (W₂ - w₂) (V₂ - v₂) - 1) ≤ (d - d₀ - w₂) - f₁ ∧
        (W₁ - w₀ < V₁ - v₀ → W₂ - w₂ < V₂ - v₂ → kb < Lb.length ∨ f₀ - 3 - kb = Lc.length) ∧
        (V₁ - v₀ < W₁ - w₀ → V₂ - v₂ < W₂ - w₂ → f₀ - 3 - kb < Lc.length ∨ kb = Lb.length) ∧
        (∀ b₁ c₁ : Multiset ℕ, (∀ x ∈ b₁, x ∈ Lb) → (∀ y ∈ c₁, y ∈ Lc) →
          b₁.card = Lb.length - kb → c₁.card = Lc.length - (f₀ - 3 - kb) →
          (b₁ + c₁ + {if W₁ - w₀ < V₁ - v₀ then (V₁ - v₀) - (W₁ - w₀) else (W₁ - w₀) - (V₁ - v₀),
            if W₂ - w₂ < V₂ - v₂ then (V₂ - v₂) - (W₂ - w₂) else (W₂ - w₂) - (V₂ - v₂)}).gcd * (f₁ - 2) ≤
            (d - d₀ - w₂) - min (W₁ - w₀) (V₁ - v₀) - min (W₂ - w₂) (V₂ - v₂)))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate rB 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (c_leaf ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1)) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set kc := f₀ - 3 - kb
  rcases discrete_ivt_sorted (A := d₀ - w₀) (B := d₀ - w₀) hsb hgb hkb_le le_rfl
      (by clear * - hb_min; omega) (by clear * - hb_max; omega) (Or.inr (Or.inr (Nat.le_add_left 1 _))) with
    ⟨b0, b1, hLb_sp, hb0_card, hb0_lo, hb0_hi⟩
  rcases discrete_ivt_sorted (A := d₀ - v₀) (B := d₀ - v₀) hsc hgc hkc_le le_rfl
      (by clear * - hc_min; omega) (by clear * - hc_max; omega) (Or.inr (Or.inr (Nat.le_add_left 1 _))) with
    ⟨c0, c1, hLc_sp, hc0_card, hc0_lo, hc0_hi⟩
  have hb0_sum : w₀ + b0.sum = d₀ := by clear * - hb0_lo hb0_hi hb_min; omega
  have hc0_sum : v₀ + c0.sum = d₀ := by clear * - hc0_lo hc0_hi hc_min; omega
  have hLb_sum : b0.sum + b1.sum = Lb.sum := by
    have := congrArg Multiset.sum hLb_sp; simpa [Multiset.sum_add] using this.symm
  have hLc_sum : c0.sum + c1.sum = Lc.sum := by
    have := congrArg Multiset.sum hLc_sp; simpa [Multiset.sum_add] using this.symm
  have hLb_card : b0.card + b1.card = Lb.length := by
    have := congrArg Multiset.card hLb_sp; simpa [Multiset.card_add] using this.symm
  have hLc_card : c0.card + c1.card = Lc.length := by
    have := congrArg Multiset.card hLc_sp; simpa [Multiset.card_add] using this.symm
  set d₁ := d - d₀ - w₂
  have hd_sum : d₀ + d₁ + w₂ = d := by clear * - hd_eq hs₂_le hs₂_eq hd₀_hi; omega
  have hb0_pos : ∀ x ∈ b0, 1 ≤ x := fun x hx =>
    hb1 x (Multiset.mem_coe.mp (by rw [hLb_sp]; exact Multiset.mem_add.mpr (Or.inl hx)))
  have hc0_pos : ∀ y ∈ c0, 1 ≤ y := fun y hy =>
    hc1 y (Multiset.mem_coe.mp (by rw [hLc_sp]; exact Multiset.mem_add.mpr (Or.inl hy)))
  have hb1_mem : ∀ x ∈ b1, x ∈ Lb := fun x hx =>
    Multiset.mem_coe.mp (by rw [hLb_sp]; exact Multiset.mem_add.mpr (Or.inr hx))
  have hc1_mem : ∀ y ∈ c1, y ∈ Lc := fun y hy =>
    Multiset.mem_coe.mp (by rw [hLc_sp]; exact Multiset.mem_add.mpr (Or.inr hy))
  set B₁' := b1 + Multiset.replicate rB 1
  set C₁' := c1 + Multiset.replicate rC 1
  have hB₁'_pos : ∀ x ∈ B₁', 0 < x := fun x hx => by
    rcases Multiset.mem_add.mp hx with h | h
    · exact hb1 x (hb1_mem x h)
    · rw [Multiset.eq_of_mem_replicate h]; exact Nat.one_pos
  have hC₁'_pos : ∀ y ∈ C₁', 0 < y := fun y hy => by
    rcases Multiset.mem_add.mp hy with h | h
    · exact hc1 y (hc1_mem y h)
    · rw [Multiset.eq_of_mem_replicate h]; exact Nat.one_pos
  have hcard₁ : B₁'.card + C₁'.card + 3 = f₁ := by
    simp only [B₁', C₁', Multiset.card_add, Multiset.card_replicate]
    clear * - hcard hLb_card hLc_card hb0_card hc0_card hkb_K hf₀3 hf₁3; omega
  have ht₀ : HasR1Edge d₀ f₀ (w₀ ::ₘ b0) (v₀ ::ₘ c0) w₀ v₀ :=
    hasR1Edge_universal (h := 1) le_rfl (by clear * - hf₀3; omega) hd₀_lo hw₀1 hv₀1 hwv₀
      hb0_pos hc0_pos hb0_sum hc0_sum
      (by simp only [Multiset.card_cons]; clear * - hb0_card hc0_card hkb_K hf₀3; omega)
  have ht₂ : HasMultiTreeEdgeAt w₂ (w₂ ::ₘ 0) (v₂ ::ₘ {c_leaf}) w₂ v₂ := by
    simpa [Multiset.cons_zero] using edgeAt_star_B hv₂1 hc_pos hw₂_eq.symm
  have ht₁ : HasMultiTreeTwoEdges d₁ ((W₁ - w₀) ::ₘ (W₂ - w₂) ::ₘ B₁')
      ((V₁ - v₀) ::ₘ (V₂ - v₂) ::ₘ C₁') (W₁ - w₀) (V₁ - v₀) (W₂ - w₂) (V₂ - v₂) :=
    h1_build_M1_twoEdges_full (by clear * - hw₀_lt; omega) (by clear * - hv₀_lt; omega)
      (by clear * - hw₂_lt; omega) (by clear * - hv₂_lt; omega) hwv₁ hwv₁'
      hB₁'_pos hC₁'_pos
      (by simp only [B₁', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          clear * - hLb_sum hbsum hd_sum hb0_sum hw₀_lt hw₂_lt; omega)
      (by simp only [C₁', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          clear * - hLc_sum hcsum hd_sum hc0_sum hw₂_eq hv₀_lt hv₂_lt; omega)
      (by clear * - hcard₁ hd_eq hs₂_le hs₂_eq hd₀_hi hd_sum; omega)
      (by rw [hcard₁]
          rcases hm1_ok with hr1 | h1 | h2 | h3 | h4 | ⟨hne1, hne2, hsl, hneB, hneC, hgcd⟩
          · left
            by_cases h1 : 1 ≤ rB
            · left; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - h1; omega, rfl⟩))
            · right; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hr1 h1; omega, rfl⟩))
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
          · by_cases hr1 : 1 ≤ rB + rC
            · left
              by_cases h1 : 1 ≤ rB
              · left; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - h1; omega, rfl⟩))
              · right; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hr1 h1; omega, rfl⟩))
            · have hrB0 : rB = 0 := by clear * - hr1; omega
              have hrC0 : rC = 0 := by clear * - hr1; omega
              refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hne1, hne2, hsl, ?_, ?_, ?_⟩))))
              · intro hlt1 hlt2
                rcases hneB hlt1 hlt2 with hlt | heq
                · left; intro h0; have := congrArg Multiset.card h0
                  simp only [B₁', Multiset.card_add, Multiset.card_replicate, Multiset.card_zero] at this
                  clear * - this hLb_card hb0_card hlt; omega
                · right; rw [← Multiset.card_eq_zero]; simp only [C₁', Multiset.card_add, Multiset.card_replicate]
                  clear * - hLc_card hc0_card heq hrC0; omega
              · intro hgt1 hgt2
                rcases hneC hgt1 hgt2 with hlt | heq
                · left; intro h0; have := congrArg Multiset.card h0
                  simp only [C₁', Multiset.card_add, Multiset.card_replicate, Multiset.card_zero] at this
                  clear * - this hLc_card hc0_card hlt; omega
                · right; rw [← Multiset.card_eq_zero]; simp only [B₁', Multiset.card_add, Multiset.card_replicate]
                  clear * - hLb_card hb0_card heq hrB0; omega
              · have hB1_eq : B₁' = b1 := by simp [B₁', hrB0]
                have hC1_eq : C₁' = c1 := by simp [C₁', hrC0]
                rw [hB1_eq, hC1_eq, show b1.card + c1.card + 1 = f₁ - 2 by
                  rw [hB1_eq, hC1_eq] at hcard₁; clear * - hcard₁ hf₁3; omega]
                exact hgcd b1 c1 hb1_mem hc1_mem (by clear * - hLb_card hb0_card; omega)
                  (by clear * - hLc_card hc0_card; omega))
  have hgl := chain2hub_glue (f₀ := f₀) (f₁ := f₁) (f₂ := 2) (s := sA)
    hcard₁ (by simp) (by clear * - hd_eq hd_sum hs₂_le hs₂_eq hd₀_lo hd₀_hi hf₁3; omega)
    ht₀ ht₁ ht₂
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, show w₀ + (W₁ - w₀) = W₁ by clear * - hw₀_lt; omega,
      show W₂ - w₂ + w₂ = W₂ by clear * - hw₂_lt; omega, add_zero]
    congr 1; congr 1; simp only [B₁']
    calc b0 + (b1 + Multiset.replicate rB 1) = (b0 + b1) + Multiset.replicate rB 1 := by abel
      _ = (Lb : Multiset ℕ) + Multiset.replicate rB 1 := by rw [← hLb_sp]
  · rw [hfz, show v₀ + (V₁ - v₀) = V₁ by clear * - hv₀_lt; omega,
      show V₂ - v₂ + v₂ = V₂ by clear * - hv₂_lt; omega]
    congr 1; congr 1; simp only [C₁']
    calc c0 + (c1 + Multiset.replicate rC 1) + {c_leaf}
        = {c_leaf} + ((c0 + c1) + Multiset.replicate rC 1) := by abel
      _ = c_leaf ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1) := by
          rw [← hLc_sp, Multiset.singleton_add]

/-- Upgraded `post_const1` `Chain2Hub` builder using `hasR1Edge_universal (h = 1)` + `h1_build_M1_twoEdges_full`
    with an explicit subinterval `[v_lo, v_hi]` so both `has1` and zero-`1`s `M₁` work uniformly! -/
private lemma h1_r2_chain2hub_post_const1_no1
    {d f₀ f₁ sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf s₂ rB rC mB sB_av d₀ kb a₀ b₀ w₀ v_lo v_hi : ℕ} {Lc : List ℕ}
    (hf₀3 : 3 ≤ f₀) (hf₁3 : 3 ≤ f₁) (hs₂_le : s₂ ≤ sA)
    (hd_eq : f₀ + f₁ + 2 + sA = d)
    (hw₂_eq : w₂ = v₂ + c_leaf) (hs₂_eq : 2 + s₂ = w₂)
    (hw₂_lt : w₂ < W₂) (hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < V₂)
    (hc_pos : 1 ≤ c_leaf) (hwv₁' : 3 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁)
    (hsc : Lc.Pairwise (· ≤ ·)) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hcard : mB + sB_av + Lc.length + rB + rC = f₀ + f₁ - 6)
    (hbsum : mB * W₁ + sB_av + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d)
    (hd₀_lo : f₀ ≤ d₀) (hd₀_hi : d₀ ≤ f₀ + (sA - s₂))
    (hkb_le : kb ≤ f₀ - 3) (hkc_le : f₀ - 3 - kb ≤ Lc.length)
    (ha₀_le : a₀ ≤ mB) (hb₀_le : b₀ ≤ sB_av) (hab : a₀ + b₀ = kb)
    (hw₀1 : 1 ≤ w₀) (hw₀_lt : w₀ < W₁) (hd₀_B : a₀ * W₁ + b₀ + w₀ = d₀)
    (hv_lo_ge : max 1 (3 - w₀) ≤ v_lo) (hv_le : v_lo ≤ v_hi)
    (hv_hi_le : v_hi ≤ min (V₁ - 1) (V₁ + (W₁ - w₀) - 3))
    (hmin_le : minSum Lc (f₀ - 3 - kb) + v_lo ≤ d₀)
    (hmax_ge : d₀ ≤ maxSum Lc (f₀ - 3 - kb) + v_hi)
    (hstep_c : d₀ - v_hi ≤ minSum Lc (f₀ - 3 - kb) ∨ maxSum Lc (f₀ - 3 - kb) ≤ d₀ - v_lo ∨
      maxGapOk (v_hi - v_lo + 1) Lc)
    (hm1_ok : ∀ v₀ : ℕ, v_lo ≤ v₀ → v₀ ≤ v_hi →
      1 ≤ (sB_av - b₀) + rB + rC ∨
      ((W₁ - w₀) + 1 = V₁ - v₀ ∧ (W₁ - w₀) - 1 ≤ (d - d₀ - w₂) - f₁) ∨
      ((V₁ - v₀) + 1 = W₁ - w₀ ∧ (V₁ - v₀) - 1 ≤ (d - d₀ - w₂) - f₁) ∨
      ((W₂ - w₂) + 1 = V₂ - v₂ ∧ (W₂ - w₂) - 1 ≤ (d - d₀ - w₂) - f₁) ∨
      ((V₂ - v₂) + 1 = W₂ - w₂ ∧ (V₂ - v₂) - 1 ≤ (d - d₀ - w₂) - f₁) ∨
      (W₁ - w₀ ≠ V₁ - v₀ ∧ W₂ - w₂ ≠ V₂ - v₂ ∧
        (min (W₁ - w₀) (V₁ - v₀) - 1) + (min (W₂ - w₂) (V₂ - v₂) - 1) ≤ (d - d₀ - w₂) - f₁ ∧
        (W₁ - w₀ < V₁ - v₀ → W₂ - w₂ < V₂ - v₂ → a₀ < mB ∨ f₀ - 3 - kb = Lc.length) ∧
        (V₁ - v₀ < W₁ - w₀ → V₂ - v₂ < W₂ - w₂ → f₀ - 3 - kb < Lc.length ∨ a₀ = mB) ∧
        (∀ c₁ : Multiset ℕ, (∀ y ∈ c₁, y ∈ Lc) → c₁.card = Lc.length - (f₀ - 3 - kb) →
          (Multiset.replicate (mB - a₀) W₁ + c₁ +
            {if W₁ - w₀ < V₁ - v₀ then (V₁ - v₀) - (W₁ - w₀) else (W₁ - w₀) - (V₁ - v₀),
              if W₂ - w₂ < V₂ - v₂ then (V₂ - v₂) - (W₂ - w₂) else (W₂ - w₂) - (V₂ - v₂)}).gcd * (f₁ - 2) ≤
            (d - d₀ - w₂) - min (W₁ - w₀) (V₁ - v₀) - min (W₂ - w₂) (V₂ - v₂)))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ (Multiset.replicate mB W₁ + Multiset.replicate (sB_av + rB) 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (c_leaf ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1)) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set kc := f₀ - 3 - kb
  have hAB : d₀ - v_hi ≤ d₀ - v_lo := Nat.sub_le_sub_left hv_le d₀
  have hmin_ivt : minSum Lc kc ≤ d₀ - v_lo := by clear * - hmin_le; omega
  have hmax_ivt : d₀ - v_hi ≤ maxSum Lc kc := by clear * - hmax_ge; omega
  have hgap_ivt : ∃ G, maxGapOk G Lc ∧ (d₀ - v_hi ≤ minSum Lc kc ∨ maxSum Lc kc ≤ d₀ - v_lo ∨
      G ≤ (d₀ - v_lo) - (d₀ - v_hi) + 1) := by
    rcases hstep_c with h1 | h2 | h3
    · refine ⟨d, ?_, Or.inl h1⟩
      have hmax : ∀ y ∈ Lc, y ≤ d := fun y hy => by
        have := Multiset.le_sum_of_mem (Multiset.mem_coe.mpr hy)
        simp only [Multiset.sum_coe] at this; clear * - this hcsum; omega
      exact maxGapOk_of_le_add (lo := 0) (hi := d) (fun y _ => Nat.zero_le y) hmax (by clear * -; omega)
    · refine ⟨d, ?_, Or.inr (Or.inl h2)⟩
      have hmax : ∀ y ∈ Lc, y ≤ d := fun y hy => by
        have := Multiset.le_sum_of_mem (Multiset.mem_coe.mpr hy)
        simp only [Multiset.sum_coe] at this; clear * - this hcsum; omega
      exact maxGapOk_of_le_add (lo := 0) (hi := d) (fun y _ => Nat.zero_le y) hmax (by clear * -; omega)
    · refine ⟨v_hi - v_lo + 1, h3, ?_⟩
      by_cases hsm : d₀ ≤ v_hi
      · left; rw [show d₀ - v_hi = 0 by clear * - hsm; omega]; exact Nat.zero_le _
      · right; right; clear * - hsm hv_le; omega
  rcases hgap_ivt with ⟨G, hgc, hstep_G⟩
  rcases discrete_ivt_sorted hsc hgc hkc_le hAB hmin_ivt hmax_ivt hstep_G with
    ⟨c0, c1, hLc_sp, hc0_card, hc0_lo, hc0_hi⟩
  set v₀ := d₀ - c0.sum
  have hv₀_lo : v_lo ≤ v₀ := by clear * - hc0_hi hmin_le hv_le; omega
  have hv₀_hi : v₀ ≤ v_hi := by clear * - hc0_lo hmax_ge hv_le; omega
  have hv₀1 : 1 ≤ v₀ := le_trans (le_trans (Nat.le_max_left _ _) hv_lo_ge) hv₀_lo
  have hv₀_lt : v₀ < V₁ := by
    have : v₀ ≤ V₁ - 1 := le_trans hv₀_hi (le_trans hv_hi_le (Nat.min_le_left _ _))
    clear * - this hV3; omega
  have hwv₀ : 3 ≤ w₀ + v₀ := by
    have : 3 - w₀ ≤ v₀ := le_trans (le_trans (Nat.le_max_right _ _) hv_lo_ge) hv₀_lo
    clear * - this; omega
  have hwv₁ : 3 ≤ (W₁ - w₀) + (V₁ - v₀) := by
    have : v₀ ≤ V₁ + (W₁ - w₀) - 3 := le_trans hv₀_hi (le_trans hv_hi_le (Nat.min_le_right _ _))
    clear * - this hw₀_lt hv₀_lt hW3 hV3; omega
  have hc0_sum : v₀ + c0.sum = d₀ := by clear * - hc0_hi hmin_le; omega
  set d₁ := d - d₀ - w₂
  have hd_sum : d₀ + d₁ + w₂ = d := by clear * - hd_eq hs₂_le hs₂_eq hd₀_hi; omega
  set B₀' := Multiset.replicate a₀ W₁ + Multiset.replicate b₀ 1
  set B₁' := Multiset.replicate (mB - a₀) W₁ + Multiset.replicate (sB_av - b₀ + rB) 1
  set C₁' := c1 + Multiset.replicate rC 1
  have hB₀'_pos : ∀ x ∈ B₀', 1 ≤ x := fun x hx => by
    rcases Multiset.mem_add.mp hx with h | h
    · rw [Multiset.eq_of_mem_replicate h]; clear * - hW3; omega
    · rw [Multiset.eq_of_mem_replicate h]
  have hB₁'_pos : ∀ x ∈ B₁', 0 < x := fun x hx => by
    rcases Multiset.mem_add.mp hx with h | h <;> (rw [Multiset.eq_of_mem_replicate h]; clear * - hW3; omega)
  have hc0_pos : ∀ y ∈ c0, 1 ≤ y := fun y hy =>
    hc1 y (Multiset.mem_coe.mp (by rw [hLc_sp]; exact Multiset.mem_add.mpr (Or.inl hy)))
  have hc1_mem : ∀ y ∈ c1, y ∈ Lc := fun y hy =>
    Multiset.mem_coe.mp (by rw [hLc_sp]; exact Multiset.mem_add.mpr (Or.inr hy))
  have hC₁'_pos : ∀ y ∈ C₁', 0 < y := fun y hy => by
    rcases Multiset.mem_add.mp hy with h | h
    · exact hc1 y (hc1_mem y h)
    · rw [Multiset.eq_of_mem_replicate h]; exact Nat.one_pos
  have hLc_sum : c0.sum + c1.sum = Lc.sum := by
    have := congrArg Multiset.sum hLc_sp; simpa [Multiset.sum_add] using this.symm
  have hLc_card : c0.card + c1.card = Lc.length := by
    have := congrArg Multiset.card hLc_sp; simpa [Multiset.card_add] using this.symm
  have ht₀ : HasR1Edge d₀ f₀ (w₀ ::ₘ B₀') (v₀ ::ₘ c0) w₀ v₀ :=
    hasR1Edge_universal (h := 1) le_rfl (by clear * - hf₀3; omega) hd₀_lo hw₀1 hv₀1 hwv₀
      hB₀'_pos hc0_pos
      (by simp only [B₀', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - hd₀_B; omega)
      hc0_sum
      (by simp only [B₀', Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]
          clear * - hab hc0_card hkb_le hf₀3; omega)
  have ht₂ : HasMultiTreeEdgeAt w₂ (w₂ ::ₘ 0) (v₂ ::ₘ {c_leaf}) w₂ v₂ := by
    simpa [Multiset.cons_zero] using edgeAt_star_B hv₂1 hc_pos hw₂_eq.symm
  have hcard₁ : B₁'.card + C₁'.card + 3 = f₁ := by
    simp only [B₁', C₁', Multiset.card_add, Multiset.card_replicate]
    clear * - hcard ha₀_le hb₀_le hab hLc_card hc0_card hkb_le hf₀3 hf₁3; omega
  have ht₁ : HasMultiTreeTwoEdges d₁ ((W₁ - w₀) ::ₘ (W₂ - w₂) ::ₘ B₁')
      ((V₁ - v₀) ::ₘ (V₂ - v₂) ::ₘ C₁') (W₁ - w₀) (V₁ - v₀) (W₂ - w₂) (V₂ - v₂) :=
    h1_build_M1_twoEdges_full (by clear * - hw₀_lt; omega) (by clear * - hv₀_lt; omega)
      (by clear * - hw₂_lt; omega) (by clear * - hv₂_lt; omega) hwv₁ hwv₁'
      hB₁'_pos hC₁'_pos
      (by simp only [B₁', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          have hmul : a₀ * W₁ + (mB - a₀) * W₁ = mB * W₁ := by
            rw [← add_mul, show a₀ + (mB - a₀) = mB by clear * - ha₀_le; omega]
          clear * - hmul hbsum hd_sum hd₀_B hb₀_le hw₀_lt hw₂_lt; omega)
      (by simp only [C₁', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          clear * - hLc_sum hcsum hd_sum hc0_sum hw₂_eq hv₀_lt hv₂_lt; omega)
      (by clear * - hcard₁ hd_eq hs₂_le hs₂_eq hd₀_hi hd_sum; omega)
      (by rw [hcard₁]
          rcases hm1_ok v₀ hv₀_lo hv₀_hi with hr1 | h1 | h2 | h3 | h4 | ⟨hne1, hne2, hsl, hneB, hneC, hgcd⟩
          · left
            by_cases h1 : 1 ≤ sB_av - b₀ + rB
            · left; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - h1; omega, rfl⟩))
            · right; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hr1 h1; omega, rfl⟩))
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
          · by_cases hr1 : 1 ≤ (sB_av - b₀) + rB + rC
            · left
              by_cases h1 : 1 ≤ sB_av - b₀ + rB
              · left; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - h1; omega, rfl⟩))
              · right; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hr1 h1; omega, rfl⟩))
            · have hs0 : sB_av - b₀ + rB = 0 := by clear * - hr1; omega
              have hrC0 : rC = 0 := by clear * - hr1; omega
              refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hne1, hne2, hsl, ?_, ?_, ?_⟩))))
              · intro hlt1 hlt2
                rcases hneB hlt1 hlt2 with hlt | heq
                · left; intro h0; have := congrArg Multiset.card h0
                  simp only [B₁', Multiset.card_add, Multiset.card_replicate, Multiset.card_zero] at this
                  clear * - this hlt; omega
                · right; rw [← Multiset.card_eq_zero]; simp only [C₁', Multiset.card_add, Multiset.card_replicate]
                  clear * - hLc_card hc0_card heq hrC0; omega
              · intro hgt1 hgt2
                rcases hneC hgt1 hgt2 with hlt | heq
                · left; intro h0; have := congrArg Multiset.card h0
                  simp only [C₁', Multiset.card_add, Multiset.card_replicate, Multiset.card_zero] at this
                  clear * - this hLc_card hc0_card hlt; omega
                · right; rw [← Multiset.card_eq_zero]; simp only [B₁', Multiset.card_add, Multiset.card_replicate]
                  clear * - heq hs0; omega
              · have hB1_eq : B₁' = Multiset.replicate (mB - a₀) W₁ := by simp [B₁', hs0]
                have hC1_eq : C₁' = c1 := by simp [C₁', hrC0]
                rw [hB1_eq, hC1_eq, show (Multiset.replicate (mB - a₀) W₁).card + c1.card + 1 = f₁ - 2 by
                  rw [hB1_eq, hC1_eq] at hcard₁; clear * - hcard₁ hf₁3; omega]
                exact hgcd c1 hc1_mem (by clear * - hLc_card hc0_card; omega))
  have hgl := chain2hub_glue (f₀ := f₀) (f₁ := f₁) (f₂ := 2) (s := sA)
    hcard₁ (by simp) (by clear * - hd_eq hd_sum hs₂_le hs₂_eq hd₀_lo hd₀_hi hf₁3; omega)
    ht₀ ht₁ ht₂
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, show w₀ + (W₁ - w₀) = W₁ by clear * - hw₀_lt; omega,
      show W₂ - w₂ + w₂ = W₂ by clear * - hw₂_lt; omega, add_zero]
    congr 1; congr 1; simp only [B₀', B₁']
    calc (Multiset.replicate a₀ W₁ + Multiset.replicate b₀ 1) +
            (Multiset.replicate (mB - a₀) W₁ + Multiset.replicate (sB_av - b₀ + rB) 1)
        = (Multiset.replicate a₀ W₁ + Multiset.replicate (mB - a₀) W₁) +
            (Multiset.replicate b₀ 1 + Multiset.replicate (sB_av - b₀ + rB) 1) := by abel
      _ = Multiset.replicate mB W₁ + Multiset.replicate (sB_av + rB) 1 := by
          rw [← Multiset.replicate_add, ← Multiset.replicate_add,
            show a₀ + (mB - a₀) = mB by clear * - ha₀_le; omega,
            show b₀ + (sB_av - b₀ + rB) = sB_av + rB by clear * - hb₀_le; omega]
  · rw [hfz, show v₀ + (V₁ - v₀) = V₁ by clear * - hv₀_lt; omega,
      show V₂ - v₂ + v₂ = V₂ by clear * - hv₂_lt; omega]
    congr 1; congr 1; simp only [C₁']
    calc c0 + (c1 + Multiset.replicate rC 1) + {c_leaf}
        = {c_leaf} + ((c0 + c1) + Multiset.replicate rC 1) := by abel
      _ = c_leaf ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1) := by
          rw [← hLc_sp, Multiset.singleton_add]

/-- Glue ANY `HasEdgeAt` map `M₁` onto ANY `HasR1Edge` map `M₂` at one marked edge `(w₁, v₁) ↔ (w₂, v₂)`. -/
private lemma glue_hasEdge_r1Edge {d₁ d₂ f₂ w₁ w₂ v₁ v₂ : ℕ}
    {a₁ b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasEdgeAt d₁ a₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasR1Edge d₂ f₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x = a₁ + (f₂ ::ₘ Multiset.replicate (d₂ - f₂) 1) ∧
      fullCycleType y = (w₁ + w₂) ::ₘ (b₁' + b₂') ∧
      fullCycleType z = (v₁ + v₂) ::ₘ (c₁' + c₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  let e₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂)
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂)
  let τ := swap e₁ e₂
  let x' := permSum x₁ x₂
  let y' := permSum y₁ y₂ * τ
  let z' := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  have htr' : Transitive x' y' z' := glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hfx' : fullCycleType x' = a₁ + (f₂ ::ₘ Multiset.replicate (d₂ - f₂) 1) := by
    rw [permSum_fullCycleType, hfx₁, hfx₂]
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hmerge := fullCycleType_mul_swap (permSum y₁ y₂) (permSum_not_sameCycle_lr y₁ y₂ u₁ u₂)
    rw [permSum_oL_inl, permSum_oL_inr, hyu₁, hyu₂, permSum_fullCycleType, hfy₁, hfy₂] at hmerge
    rw [multiset_pair_eq_add] at hmerge
    exact add_right_cancel (by rw [hmerge]; simp only [← Multiset.singleton_add]; abel)
  have hfz' : fullCycleType z' = (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hmerge := fullCycleType_swap_mul (permSum z₁ z₂) (permSum_not_sameCycle_lr z₁ z₂ u₁ u₂)
    rw [permSum_oL_inl, permSum_oL_inr, hzu₁, hzu₂, permSum_fullCycleType, hfz₁, hfz₂] at hmerge
    rw [multiset_pair_eq_add] at hmerge
    exact add_right_cancel (by rw [hmerge]; simp only [← Multiset.singleton_add]; abel)
  exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

/-- One-shot `HasEdgeAt` + `hasR1Edge_universal (h = 1)` realizability driver for `A = (p, q, 2, 1^{sA})`. -/
private lemma h1_w4b_glue_edge_r1_h1 {d d₁ p q sA s₁ w₁ v₁ W V : ℕ}
    {b₁' c₁' B_rem C_rem : Multiset ℕ}
    (hd_eq : p + q + 2 + sA = d) (hd₁_eq : q + 2 + s₁ = d₁)
    (hp2 : 2 ≤ p) (hs₁_le : s₁ ≤ sA)
    (hw₁ : w₁ < W) (hv₁ : v₁ < V) (hwv_R : 3 ≤ (W - w₁) + (V - v₁))
    (hBp : ∀ x ∈ B_rem, 1 ≤ x) (hCp : ∀ y ∈ C_rem, 1 ≤ y)
    (hb₁_s : w₁ + b₁'.sum = d₁) (hc₁_s : v₁ + c₁'.sum = d₁)
    (hB_s : W + b₁'.sum + B_rem.sum = d) (hC_s : V + c₁'.sum + C_rem.sum = d)
    (hcard_R : B_rem.card + C_rem.card + 3 = p)
    (he : HasEdgeAt d₁ (q ::ₘ 2 ::ₘ Multiset.replicate s₁ 1) (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W ::ₘ (b₁' + B_rem) ∧
      fullCycleType z = V ::ₘ (c₁' + C_rem) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hd₂_eq : d₁ + (d - d₁) = d := by omega
  have hr1 : HasR1Edge (d - d₁) p ((W - w₁) ::ₘ B_rem) ((V - v₁) ::ₘ C_rem) (W - w₁) (V - v₁) :=
    hasR1Edge_universal (h := 1) le_rfl hp2 (by omega) (by omega) (by omega) hwv_R
      hBp hCp (by omega) (by omega) (by simp only [Multiset.card_cons]; omega)
  rcases realizable_cast hd₂_eq (glue_hasEdge_r1Edge he hr1) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show d - d₁ - p = sA - s₁ by omega]
    have hs_eq : s₁ + (sA - s₁) = sA := by omega
    rw [show q ::ₘ 2 ::ₘ Multiset.replicate s₁ 1 + (p ::ₘ Multiset.replicate (sA - s₁) 1) =
        p ::ₘ q ::ₘ 2 ::ₘ (Multiset.replicate s₁ 1 + Multiset.replicate (sA - s₁) 1) by
      simp only [← Multiset.singleton_add]; abel]
    rw [← Multiset.replicate_add, hs_eq]
  · rwa [show w₁ + (W - w₁) = W by omega] at hfy
  · rwa [show v₁ + (V - v₁) = V by omega] at hfz

/-- Map with a marked edge `u₁` on `(y = w₁, z = v₁)` AND a disjoint corner `u₂` on `(x = q₂, y = w₂)`. -/
private def HasEdgeAndYCorner (d : ℕ) (a b c : Multiset ℕ) (w₁ v₁ q₂ w₂ : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u₁ u₂ : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u₁ = w₁ ∧ oL z u₁ = v₁ ∧ oL x u₂ = q₂ ∧ oL y u₂ = w₂ ∧
    ¬ y.SameCycle u₁ u₂ ∧ ¬ z.SameCycle u₁ u₂

private lemma mkEdgeAndYCorner {d w₁ v₁ q₂ w₂ : ℕ} (hd : 0 < d) (hw₁ : 0 < w₁) (hv₁ : 0 < v₁)
    (hq₂ : 0 < q₂) (hw₂ : 0 < w₂) (u₁ u₂ : Fin d)
    (Ly Lz Lx : List (List (Fin d))) (fy fz fx : Fin d → Fin d) (paths : Fin d → List Bool)
    (a b c : Multiset ℕ)
    (hLy : (∀ l ∈ Ly, l.Nodup) ∧ (∀ l ∈ Ly, 2 ≤ l.length) ∧
      Ly.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
    (hLz : (∀ l ∈ Lz, l.Nodup) ∧ (∀ l ∈ Lz, 2 ≤ l.length) ∧
      Lz.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
    (hLx : (∀ l ∈ Lx, l.Nodup) ∧ (∀ l ∈ Lx, 2 ≤ l.length) ∧
      Lx.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
    (hfy_val : ∀ x : Fin d, formPermProd Ly x = fy x)
    (hfz_val : ∀ x : Fin d, formPermProd Lz x = fz x)
    (hfx_val : ∀ x : Fin d, formPermProd Lx x = fx x)
    (hx_eq : ∀ x : Fin d, fy (fz (fx x)) = x)
    (hpaths : ∀ x : Fin d, evalPathFun fy fz (paths x) ⟨0, hd⟩ = x)
    (hfx : (Lx.map List.length : Multiset ℕ) + Multiset.replicate (d - (Lx.map List.length).sum) 1 = a)
    (hfy : (Ly.map List.length : Multiset ℕ) + Multiset.replicate (d - (Ly.map List.length).sum) 1 = b)
    (hfz : (Lz.map List.length : Multiset ℕ) + Multiset.replicate (d - (Lz.map List.length).sum) 1 = c)
    (hy1_cyc : (fy^[w₁]) u₁ = u₁) (hy1_min : ∀ k : Fin w₁, 0 < k.val → (fy^[k.val]) u₁ ≠ u₁)
    (hz1_cyc : (fz^[v₁]) u₁ = u₁) (hz1_min : ∀ k : Fin v₁, 0 < k.val → (fz^[k.val]) u₁ ≠ u₁)
    (hx2_cyc : (fx^[q₂]) u₂ = u₂) (hx2_min : ∀ k : Fin q₂, 0 < k.val → (fx^[k.val]) u₂ ≠ u₂)
    (hy2_cyc : (fy^[w₂]) u₂ = u₂) (hy2_min : ∀ k : Fin w₂, 0 < k.val → (fy^[k.val]) u₂ ≠ u₂)
    (hny : ∀ k : Fin w₁, (fy^[k.val]) u₁ ≠ u₂)
    (hnz : ∀ k : Fin v₁, (fz^[k.val]) u₁ ≠ u₂) :
    HasEdgeAndYCorner d a b c w₁ v₁ q₂ w₂ := by
  let x := formPermProd Lx; let y := formPermProd Ly; let z := formPermProd Lz
  have htr := mkBaseTrans hd x y z fy fz fx paths hfy_val hfz_val hfx_val hx_eq hpaths
  have hfx' := (fullCycleType_of_formPermProd x Lx rfl hLx.1 hLx.2.1 hLx.2.2).trans hfx
  have hfy' := (fullCycleType_of_formPermProd y Ly rfl hLy.1 hLy.2.1 hLy.2.2).trans hfy
  have hfz' := (fullCycleType_of_formPermProd z Lz rfl hLz.1 hLz.2.1 hLz.2.2).trans hfz
  have hy1 := mkBaseOrbit y fy hfy_val u₁ w₁ hw₁ hy1_cyc hy1_min
  have hz1 := mkBaseOrbit z fz hfz_val u₁ v₁ hv₁ hz1_cyc hz1_min
  have hx2 := mkBaseOrbit x fx hfx_val u₂ q₂ hq₂ hx2_cyc hx2_min
  have hy2 := mkBaseOrbit y fy hfy_val u₂ w₂ hw₂ hy2_cyc hy2_min
  have hpow_eq : ∀ (p : Perm (Fin d)) (fp : Fin d → Fin d), (∀ v, p v = fp v) →
      ∀ (k : ℕ) (v : Fin d), (p^[k]) v = (fp^[k]) v := fun p fp hp k => by
    induction k with
    | zero => intro v; rfl
    | succ k ih => intro v; simp only [Function.iterate_succ_apply', ih, hp]
  have hny' : ¬ y.SameCycle u₁ u₂ := fun hsc => by
    have hmem : u₂ ∈ orbSet y u₁ := mem_orbSet.mpr hsc
    rw [hy1.2, Finset.mem_image] at hmem
    rcases hmem with ⟨k, _, hk⟩
    exact hny k (by rw [← hpow_eq y fy hfy_val k.val u₁]; exact hk)
  have hnz' : ¬ z.SameCycle u₁ u₂ := fun hsc => by
    have hmem : u₂ ∈ orbSet z u₁ := mem_orbSet.mpr hsc
    rw [hz1.2, Finset.mem_image] at hmem
    rcases hmem with ⟨k, _, hk⟩
    exact hnz k (by rw [← hpow_eq z fz hfz_val k.val u₁]; exact hk)
  exact ⟨x, y, z, u₁, u₂, htr.1, htr.2, hfx', hfy', hfz', hy1.1, hz1.1, hx2.1, hy2.1, hny', hnz'⟩

/-- Cyclic symmetry of `Transitive`: `Transitive z x y → Transitive x y z`. -/
private lemma transitive_cycle_zxy {d : ℕ} {x y z : Perm (Fin d)}
    (htr : Transitive z x y) : Transitive x y z := by
  intro u v
  have hsub : Subgroup.closure ({z, x, y} : Set (Perm (Fin d))) ≤
      Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) := by
    rw [Subgroup.closure_le]
    intro g hg
    rcases hg with rfl | rfl | rfl
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
  rcases htr u v with ⟨g, hg, hgu⟩
  exact ⟨g, hsub hg, hgu⟩

/-- `x`-glue a genus-0 `HasMultiTree` `M₂` onto the `(x = q₂, y = w₂)` corner of `M₁`,
    preserving `u₁`'s marked `(w₁, v₁)` edge. -/
private lemma xglue_edgeY_multiTree {d₁ d₂ q₂ w₁ v₁ w₂ w_T : ℕ}
    {a₁' b₁' c₁' b₂' c₂ : Multiset ℕ}
    (hM₁ : HasEdgeAndYCorner d₁ (q₂ ::ₘ a₁') (w₁ ::ₘ w₂ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁ q₂ w₂)
    (hM₂ : HasMultiTree d₂ (w_T ::ₘ b₂') c₂) :
    HasEdgeAt (d₁ + d₂)
      ((q₂ + (b₂'.card + c₂.card)) ::ₘ (a₁' + Multiset.replicate (d₂ - (b₂'.card + c₂.card)) 1))
      (w₁ ::ₘ (w₂ + w_T) ::ₘ (b₁' + b₂'))
      (v₁ ::ₘ (c₁' + c₂)) w₁ v₁ := by
  rcases hM₁ with ⟨x₁, y₁, z₁, u₁, u₂, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁, hxu₂, hyu₂, hny₁₂, _⟩
  rcases hM₂ with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgx₂, hfx₂, hfy₂, hfz₂, hyg₂, _⟩
  have hfT_eq : (w_T ::ₘ b₂').card + c₂.card - 1 = b₂'.card + c₂.card := by
    rw [Multiset.card_cons]; omega
  rw [hfT_eq] at hgx₂ hfx₂
  have hwT_mem : w_T ∈ fullCycleType y₂ := by rw [hfy₂]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hwT_mem with ⟨v₀, hv₀⟩
  rcases hyg₂ v₀ with ⟨w₀, hyw₀, hxgw₀⟩
  let u_T : Fin d₂ := y₂ w₀
  have hyuT : oL y₂ u_T = w_T := by
    have hsc : y₂.SameCycle v₀ u_T := hyw₀.trans ⟨1, by simp [u_T]⟩
    rw [← oL_of_sameCycle hsc, hv₀]
  have hxuT : oL x₂ u_T = b₂'.card + c₂.card := by
    rw [← oL_of_sameCycle hxgw₀, hgx₂]
  let e₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₂ : Fin d₁ ⊕ Fin d₂)
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u_T : Fin d₁ ⊕ Fin d₂)
  let τ := swap e₁ e₂
  let x' := permSum x₁ x₂ * τ
  let y' := τ * permSum y₁ y₂
  let z' := permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * (τ * τ) * permSum y₁ y₂ * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  have hzxy₁ : z₁ * x₁ * y₁ = 1 := by
    have h : z₁ * (x₁ * y₁ * z₁) * z₁⁻¹ = z₁ * 1 * z₁⁻¹ := by rw [hxyz₁]
    simpa [mul_assoc] using h
  have hzxy₂ : z₂ * x₂ * y₂ = 1 := by
    have h : z₂ * (x₂ * y₂ * z₂) * z₂⁻¹ = z₂ * 1 * z₂⁻¹ := by rw [hxyz₂]
    simpa [mul_assoc] using h
  have htr' : Transitive x' y' z' :=
    transitive_cycle_zxy (glue_2edge_transitive hzxy₁ hzxy₂
      (transitive_cycle_zxy (transitive_cycle_zxy htr₁))
      (transitive_cycle_zxy (transitive_cycle_zxy htr₂)) u₂ u_T)
  have hfx' : fullCycleType x' =
      (q₂ + (b₂'.card + c₂.card)) ::ₘ (a₁' + Multiset.replicate (d₂ - (b₂'.card + c₂.card)) 1) := by
    have hmerge := fullCycleType_mul_swap (permSum x₁ x₂) (permSum_not_sameCycle_lr x₁ x₂ u₂ u_T)
    rw [permSum_oL_inl, permSum_oL_inr, hxu₂, hxuT, permSum_fullCycleType, hfx₁, hfx₂,
      multiset_pair_eq_add] at hmerge
    exact add_right_cancel (by rw [hmerge]; simp only [← Multiset.singleton_add]; abel)
  have hfy' : fullCycleType y' = w₁ ::ₘ (w₂ + w_T) ::ₘ (b₁' + b₂') := by
    have hmerge := fullCycleType_swap_mul (permSum y₁ y₂) (permSum_not_sameCycle_lr y₁ y₂ u₂ u_T)
    rw [permSum_oL_inl, permSum_oL_inr, hyu₂, hyuT, permSum_fullCycleType, hfy₁, hfy₂,
      multiset_pair_eq_add] at hmerge
    exact add_right_cancel (by rw [hmerge]; simp only [← Multiset.singleton_add]; abel)
  have hfz' : fullCycleType z' = v₁ ::ₘ (c₁' + c₂) := by
    rw [permSum_fullCycleType, hfz₁, hfz₂, Multiset.cons_add]
  let e₀ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂)
  have hze₀ : oL z' e₀ = v₁ := by rw [permSum_oL_inl, hzu₁]
  have hye₀ : oL y' e₀ = w₁ := by
    have hne1 : ¬ (permSum y₁ y₂).SameCycle e₁ e₀ := fun h =>
      hny₁₂ ((permSum_sameCycle_inl y₁ y₂ u₂ u₁).mp h).symm
    have hne2 : ¬ (permSum y₁ y₂).SameCycle e₂ e₀ := fun h =>
      permSum_not_sameCycle_lr y₁ y₂ u₁ u_T h.symm
    rw [oL_swap_mul_other (permSum y₁ y₂) hne1 hne2, permSum_oL_inl, hyu₁]
  exact ⟨x', y', z', e₀, hxyz', htr', hfx', hfy', hfz', hye₀, hze₀⟩

private lemma atom_M6_12 : HasEdgeAndYCorner 6 {4, 2} {3, 2, 1} {2, 2, 2} 1 2 4 2 :=
  mkEdgeAndYCorner (d := 6) (w₁ := 1) (v₁ := 2) (q₂ := 4) (w₂ := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (1 : Fin 6) (3 : Fin 6) ([[0, 5, 2], [3, 4]]) ([[0, 4], [1, 2], [3, 5]]) ([[0, 1, 2, 3], [4, 5]])
    ![5, 1, 0, 4, 3, 2] ![4, 2, 1, 5, 0, 3] ![1, 2, 3, 0, 5, 4] ![[], [true, false, false], [false, false], [true, false], [true], [false]]
    {4, 2} {3, 2, 1} {2, 2, 2}
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- `M_6 + T` driver: `x`-glues any `HasMultiTree dT (1 ::ₘ B_T') C_T` (`fT = q - 4 ≥ 1`) onto `atom_M6_12`,
    then edge-glues at `(1, 2) ↔ (W - 1, V - 2)` onto `hasR1Edge_universal (h = 1, p)`. -/
private lemma h1_w4b_M6_T {d p q sA dT W V : ℕ} {B_T' C_T B_rem C_rem : Multiset ℕ}
    (hq5 : 5 ≤ q) (hp2 : 2 ≤ p) (hW3 : 3 ≤ W) (hV3 : 3 ≤ V)
    (hd_eq : p + q + 2 + sA = d)
    (hdT_lo : q - 4 ≤ dT) (hdT_hi : dT ≤ q - 4 + sA)
    (hBTp : ∀ x ∈ B_T', 1 ≤ x) (hCTp : ∀ y ∈ C_T, 1 ≤ y) (hCT_ne : C_T ≠ 0)
    (hBT_s : 1 + B_T'.sum = dT) (hCT_s : C_T.sum = dT) (hT_card : B_T'.card + C_T.card = q - 4)
    (hBp : ∀ x ∈ B_rem, 1 ≤ x) (hCp : ∀ y ∈ C_rem, 1 ≤ y)
    (hB_s : W + 6 + B_T'.sum + B_rem.sum = d)
    (hC_s : V + 4 + C_T.sum + C_rem.sum = d)
    (hcard_R : B_rem.card + C_rem.card + 3 = p) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W ::ₘ (3 ::ₘ 3 ::ₘ (B_T' + B_rem)) ∧
      fullCycleType z = V ::ₘ (2 ::ₘ 2 ::ₘ (C_T + C_rem)) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hT : HasMultiTree dT (1 ::ₘ B_T') C_T :=
    universal_multiTree ((1 ::ₘ B_T').card + C_T.card) (d := dT) rfl
      Multiset.cons_ne_zero hCT_ne
      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by clear * - h; omega) (hBTp x)) hCTp
      (by rw [Multiset.sum_cons]; exact hBT_s) hCT_s
      (by have hg : ((1 ::ₘ B_T') + C_T).gcd = 1 :=
            multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 _)))
          rw [hg, one_mul, Multiset.card_cons]; clear * - hT_card hdT_lo hq5; omega)
  have hM6 : HasEdgeAndYCorner 6 (4 ::ₘ {2}) (1 ::ₘ 2 ::ₘ {3}) (2 ::ₘ {2, 2}) 1 2 4 2 := by
    rcases atom_M6_12 with ⟨x, y, z, u₁, u₂, hxyz, htr, hfx, hfy, hfz, hy1, hz1, hx2, hy2, hny, hnz⟩
    refine ⟨x, y, z, u₁, u₂, hxyz, htr, hfx, ?_, hfz, hy1, hz1, hx2, hy2, hny, hnz⟩
    rw [hfy]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  have hgl := xglue_edgeY_multiTree hM6 hT
  rw [hT_card, show 4 + (q - 4) = q by clear * - hq5; omega] at hgl
  have he : HasEdgeAt (6 + dT) (q ::ₘ 2 ::ₘ Multiset.replicate (dT - (q - 4)) 1)
      (1 ::ₘ (3 ::ₘ 3 ::ₘ B_T')) (2 ::ₘ (2 ::ₘ 2 ::ₘ C_T)) 1 2 := by
    rcases hgl with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
    refine ⟨x, y, z, u, hxyz, htr, ?_, ?_, ?_, hyu, hzu⟩
    · rw [hfx]; simp only [← Multiset.singleton_add]
    · rw [hfy]; simp only [← Multiset.singleton_add]
    · rw [hfz]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  have hres := h1_w4b_glue_edge_r1_h1 (d₁ := 6 + dT) (s₁ := dT - (q - 4)) (W := W) (V := V) hd_eq
    (by clear * - hdT_lo hq5; omega) hp2
    (by clear * - hdT_hi; omega) (by clear * - hW3; omega) (by clear * - hV3; omega)
    (by clear * - hW3 hV3; omega) hBp hCp
    (by simp only [Multiset.sum_cons]; clear * - hBT_s; omega)
    (by simp only [Multiset.sum_cons]; clear * - hCT_s; omega)
    (by simp only [Multiset.sum_cons]; clear * - hB_s; omega)
    (by simp only [Multiset.sum_cons]; clear * - hC_s; omega) hcard_R he
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy]; simp only [Multiset.cons_add]
  · rw [hfz]; simp only [Multiset.cons_add]

/-- Sort a multiset of natural numbers into an ascending `List ℕ` with the same multiset,
    length, sum, and membership. -/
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

/-- In a sorted `≥ 2` list `L` containing an element `≥ 3`, every non-empty `maxSum` gains `+1`:
    `2 * k + 1 ≤ maxSum L k` for all `1 ≤ k ≤ L.length`. -/
private lemma maxSum_ge_two_mul_add_one {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (h2 : ∀ x ∈ L, 2 ≤ x) (h3 : ∃ x ∈ L, 3 ≤ x) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ L.length) :
    2 * k + 1 ≤ maxSum L k := by
  have hne : L ≠ [] := by rcases h3 with ⟨x, hx, _⟩; exact List.ne_nil_of_mem hx
  have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hlast3 : 3 ≤ L[L.length - 1]'(by omega) := by
    rcases h3 with ⟨x, hx, hx3⟩
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    by_cases hlast : i = L.length - 1
    · subst hlast; exact hx3
    · have hle := List.pairwise_iff_getElem.mp hsort i (L.length - 1) hi (by omega) (by omega)
      omega
  have hdrop : L.drop (L.length - k) = (L.drop (L.length - k)).dropLast ++
      [L[L.length - 1]'(by omega)] := by
    set D := L.drop (L.length - k)
    have hD_len : D.length = k := by simp [D]; omega
    have hD_ne : D ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast_eq : D.getLast hD_ne = L[L.length - 1]'(by omega) := by
      rw [List.getLast_eq_getElem]
      have : D[D.length - 1]'(by omega) = L[L.length - k + (D.length - 1)]'(by omega) :=
        List.getElem_drop
      rw [this]; congr 1; omega
    rw [← hlast_eq]; exact (List.dropLast_append_getLast hD_ne).symm
  have hdl_len : (L.drop (L.length - k)).dropLast.length = k - 1 := by
    rw [List.length_dropLast, List.length_drop]; omega
  have hdl_ge2 : ∀ x ∈ (L.drop (L.length - k)).dropLast, 2 ≤ x := fun x hx =>
    h2 x (List.mem_of_mem_drop (List.dropLast_subset _ hx))
  have hdl_sum : 2 * (k - 1) ≤ ((L.drop (L.length - k)).dropLast).sum := by
    have haux : ∀ M : List ℕ, (∀ x ∈ M, 2 ≤ x) → 2 * M.length ≤ M.sum := fun M => by
      induction M with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hM; simp only [List.length_cons, List.sum_cons]
        have := hM a List.mem_cons_self
        have := ih (fun y hy => hM y (List.mem_cons_of_mem _ hy))
        omega
    have := haux (L.drop (L.length - k)).dropLast hdl_ge2
    rw [hdl_len] at this; exact this
  unfold maxSum
  rw [hdrop, List.sum_append, List.sum_singleton]
  omega

/-- General step bound for `h2_gc_shift` with arbitrary `sb, sc` (identical to `h2_c1_step`
    without the `sb + sc = 1` restriction). -/
private lemma h1_gc_step_of_sp2 {Lb Lc : List ℕ} {w v sb sc d_lo d_hi d2 : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hbp : ∀ x ∈ Lb, 1 ≤ x) (hcp : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ w) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hnot_all_b : ∃ x ∈ Lb, x < w) (hnot_all_c : ∃ y ∈ Lc, y < v)
    (hsp2 : (∃ x ∈ Lb, x + 2 ≤ w) ∨ (∃ y ∈ Lc, y + 2 ≤ v))
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hsb_lo : sb + 1 ≤ d_lo) (hsc_lo : sc + 1 ≤ d_lo)
    (hhi_b : d_hi ≤ Lb.sum + (w - 1) + sb) (hhi_c : d_hi ≤ Lc.sum + (v - 1) + sc)
    (hd_lo : d_lo ≤ d2) (hd_lt : d2 < d_hi) :
    gcMinK Lb w (d2 + 1 - sb) + gcMinK Lc v (d2 + 1 - sc) ≤
    gcMaxK Lb w (d2 - sb) + gcMaxK Lc v (d2 - sc) + 1 := by
  have hLb_ne : Lb ≠ [] := by rcases hnot_all_b with ⟨x, hx, _⟩; exact List.ne_nil_of_mem hx
  have hLc_ne : Lc ≠ [] := by rcases hnot_all_c with ⟨y, hy, _⟩; exact List.ne_nil_of_mem hy
  have htb_step : d2 + 1 - sb = d2 - sb + 1 := by omega
  have htc_step : d2 + 1 - sc = d2 - sc + 1 := by omega
  rw [htb_step, htc_step]
  rcases hsp2 with ⟨x, hx, hx2⟩ | ⟨y, hy, hy2⟩
  · have hhd : Lb[0]'(List.length_pos_of_ne_nil hLb_ne) + 1 + 1 ≤ w := by
      rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
      have hle0 : Lb[0]'(List.length_pos_of_ne_nil hLb_ne) ≤ Lb[i]'hi := by
        by_cases hi0 : i = 0
        · subst hi0; exact le_rfl
        · exact List.pairwise_iff_getElem.mp hsb 0 i (by omega) hi (by omega)
      omega
    have h1 := head_super_crossing hsb hLb_ne (Δ := 1) (t := d2 - sb) (by omega) hble hhd (by omega) (by omega)
    have h2 := gcMinK_step_le hcp (w := v) (t := d2 - sc) (by omega)
    have h3 := gcMinK_le_gcMaxK hsc hcp hcle (by omega) (by omega : 1 ≤ d2 - sc) (by omega) (Or.inr hnot_all_c)
    have hsum := add_le_add h1 (le_trans h2 (Nat.add_le_add_right h3 1))
    omega
  · have hhd : Lc[0]'(List.length_pos_of_ne_nil hLc_ne) + 1 + 1 ≤ v := by
      rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
      have hle0 : Lc[0]'(List.length_pos_of_ne_nil hLc_ne) ≤ Lc[i]'hi := by
        by_cases hi0 : i = 0
        · subst hi0; exact le_rfl
        · exact List.pairwise_iff_getElem.mp hsc 0 i (by omega) hi (by omega)
      omega
    have h1 := head_super_crossing hsc hLc_ne (Δ := 1) (t := d2 - sc) (by omega) hcle hhd (by omega) (by omega)
    have h2 := gcMinK_step_le hbp (w := w) (t := d2 - sb) (by omega)
    have h3 := gcMinK_le_gcMaxK hsb hbp hble (by omega) (by omega : 1 ≤ d2 - sb) (by omega) (Or.inr hnot_all_b)
    have h23 : gcMinK Lb w (d2 - sb + 1) ≤ gcMaxK Lb w (d2 - sb) + 1 :=
      le_trans h2 (Nat.add_le_add_right h3 1)
    have hsum := add_le_add h23 h1
    omega

/-- Pure `≥ 2` upper bound on `gcMinK`: for any sorted `≥ 2` list `L` with `3 ≤ w`,
    `t ≤ L.sum + (w - 1)`, setting `e = 1` if `∃ x ∈ L, 3 ≤ x` else `0`:
    - `gcMinK L w t = 0` if `t ≤ w - 1`;
    - `2 * gcMinK L w t ≤ t - w + 2` always when `1 ≤ gcMinK L w t`;
    - `2 * gcMinK L w t ≤ t - w + 2 - e` when `2 ≤ gcMinK L w t`;
    - strictness: if `2 * gcMinK L w t = t - w + 2 - e` and `t = maxSum L (gcMinK L w t) + (w - 1)`
      then `gcMinK` is tight. -/
private lemma h1_gcMinK_ge2_bound {L : List ℕ} {w t : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (h2 : ∀ x ∈ L, 2 ≤ x) (hw3 : 3 ≤ w)
    (ht : t ≤ L.sum + (w - 1)) :
    let k := gcMinK L w t
    (k = 0 → t ≤ w - 1) ∧
    (1 ≤ k → 2 * k + w ≤ t + 2) ∧
    (2 ≤ k → (∃ x ∈ L, 3 ≤ x) → 2 * k + w + 1 ≤ t + 2) := by
  intro k
  have hspec : k ≤ L.length ∧ t ≤ maxSum L k + (w - 1) ∧ ∀ j < k, maxSum L j + (w - 1) < t :=
    gcMinK_spec ht
  refine ⟨fun hk0 => by have := hspec.2.1; rw [hk0] at this; simp [maxSum] at this; omega,
    fun hk1 => ?_, fun hk2 h3 => ?_⟩
  · have hlt := hspec.2.2 (k - 1) (by omega)
    have hms := maxSum_ge_two_mul h2 (k := k - 1) (by omega)
    omega
  · have hlt := hspec.2.2 (k - 1) (by omega)
    have hms := maxSum_ge_two_mul_add_one hsort h2 h3 (k := k - 1) (by omega) (by omega)
    omega

/-- Splitting a sorted `≥ 1` list `L` into `replicate o 1 ++ L2` where `L2 = L.filter (2 ≤ ·)`. -/
private lemma sorted_eq_replicate_one_append_ge2 {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (h1 : ∀ x ∈ L, 1 ≤ x) :
    ∃ o : ℕ, L = List.replicate o 1 ++ L.filter (fun x => decide (2 ≤ x)) := by
  induction L with
  | nil => exact ⟨0, rfl⟩
  | cons a tl ih =>
    have htl_s : tl.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
    have htl_1 : ∀ x ∈ tl, 1 ≤ x := fun x hx => h1 x (List.mem_cons_of_mem _ hx)
    have ha1 : 1 ≤ a := h1 a List.mem_cons_self
    by_cases ha_eq1 : a = 1
    · subst ha_eq1
      rcases ih htl_s htl_1 with ⟨o, ho⟩
      refine ⟨o + 1, ?_⟩
      simp only [List.filter_cons, show decide (2 ≤ (1 : ℕ)) = false by decide,
        Bool.false_eq_true, ↓reduceIte, List.replicate_succ, List.cons_append]
      exact congrArg (1 :: ·) ho
    · have ha2 : 2 ≤ a := by omega
      have htl_ge2 : ∀ x ∈ tl, 2 ≤ x := fun x hx =>
        le_trans ha2 ((List.pairwise_cons.mp hsort).1 x hx)
      have hfilt_tl : tl.filter (fun x => decide (2 ≤ x)) = tl :=
        List.filter_eq_self.mpr (fun x hx => decide_eq_true (htl_ge2 x hx))
      refine ⟨0, ?_⟩
      simp [decide_eq_true ha2, hfilt_tl]

/-- For a sorted `≥ 1` list `L = replicate o 1 ++ L2`, if `t ≤ L2.sum + (w - 1)`,
    then `gcMinK L w t = gcMinK L2 w t` and `maxSum L (gcMinK L w t) = maxSum L2 (gcMinK L2 w t)`. -/
private lemma gcMinK_eq_filter_ge2 {L : List ℕ} {w t : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (h1 : ∀ x ∈ L, 1 ≤ x)
    (ht : t ≤ (L.filter (fun x => decide (2 ≤ x))).sum + (w - 1)) :
    let L2 := L.filter (fun x => decide (2 ≤ x))
    gcMinK L w t = gcMinK L2 w t ∧ maxSum L (gcMinK L w t) = maxSum L2 (gcMinK L2 w t) := by
  intro L2
  rcases sorted_eq_replicate_one_append_ge2 hsort h1 with ⟨o, hL⟩
  have hmax_eq : ∀ k ≤ L2.length, maxSum L k = maxSum L2 k := fun k hk => by
    unfold maxSum
    have hlen : L.length = o + L2.length := by
      conv_lhs => rw [hL]
      rw [List.length_append, List.length_replicate]
    rw [hlen, show o + L2.length - k = o + (L2.length - k) by omega]
    conv_lhs => rw [hL]
    rw [List.drop_append, List.length_replicate,
      List.drop_eq_nil_of_le (by rw [List.length_replicate]; omega), List.nil_append,
      Nat.add_sub_cancel_left]
  have hsp2 := gcMinK_spec (L := L2) (w := w) (t := t) ht
  have htL : t ≤ L.sum + (w - 1) := by
    have ht' : t ≤ L2.sum + (w - 1) := ht
    have hsum_L : L.sum = o + L2.sum := by
      conv_lhs => rw [hL]
      rw [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
    omega
  have hspL := gcMinK_spec (L := L) (w := w) (t := t) htL
  have hle1 : gcMinK L w t ≤ gcMinK L2 w t := by
    by_contra hlt
    have h1' := hspL.2.2 (gcMinK L2 w t) (by omega)
    rw [hmax_eq (gcMinK L2 w t) hsp2.1] at h1'
    omega
  have hle2 : gcMinK L2 w t ≤ gcMinK L w t := by
    by_contra hlt
    have h2' := hsp2.2.2 (gcMinK L w t) (by omega)
    rw [← hmax_eq (gcMinK L w t) (by omega)] at h2'
    omega
  have heq : gcMinK L w t = gcMinK L2 w t := by omega
  exact ⟨heq, by rw [heq, hmax_eq _ hsp2.1]⟩

/-- General `r_tot = 1` (and zero-1-`M₁`) GC master accepting `1 ≤ x ≤ W₁` lists `Lb, Lc`,
    clamped `d_hi ≤ f₀ + (sA - s₂)`, and arbitrary `(f₀, f₁)` (`{p, q}` in either order!). -/
private lemma h1_r2_gc_master_r1
    {d f₀ f₁ sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf s₂ rB rC d_hi : ℕ} {Lb Lc : List ℕ}
    (hf₀4 : 4 ≤ f₀) (hf₁3 : 3 ≤ f₁) (hs₂_le : s₂ ≤ sA)
    (hd_eq : f₀ + f₁ + 2 + sA = d)
    (hw₂_eq : w₂ = v₂ + c_leaf) (hs₂_eq : 2 + s₂ = w₂)
    (_hw₂1 : 1 ≤ w₂) (hw₂_lt : w₂ < W₂) (hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < V₂)
    (hc_pos : 1 ≤ c_leaf) (_hwv₂ : 3 ≤ w₂ + v₂) (hwv₁' : 3 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hgb : maxGapOk (W₁ - 2) Lb) (hgc : maxGapOk (V₁ - 2) Lc)
    (hnot_all_b : ∃ x ∈ Lb, x < W₁) (hnot_all_c : ∃ y ∈ Lc, y < V₁)
    (hsp2 : (∃ x ∈ Lb, x + 2 ≤ W₁) ∨ (∃ y ∈ Lc, y + 2 ≤ V₁))
    (hcard : Lb.length + Lc.length + rB + rC = f₀ + f₁ - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d)
    (hm1_ok : 1 ≤ rB + rC ∨ (W₂ - w₂ = 1 ∧ V₂ - v₂ = 2) ∨ (V₂ - v₂ = 1 ∧ W₂ - w₂ = 2))
    (hd_hi_lo : f₀ ≤ d_hi) (hd_hi_sA : d_hi ≤ f₀ + (sA - s₂))
    (hd_hi_b : d_hi ≤ Lb.sum + (W₁ - 1)) (hd_hi_c : d_hi ≤ Lc.sum + (V₁ - 1))
    (hlo_cond : gcMinK Lb W₁ f₀ + gcMinK Lc V₁ f₀ ≤ f₀ - 3)
    (hhi_cond : f₀ - 3 ≤ gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi)
    (hleft_ok : gcMinK Lb W₁ f₀ + gcMinK Lc V₁ f₀ = f₀ - 3 →
      f₀ < maxSum Lb (gcMinK Lb W₁ f₀) + (W₁ - 1) ∨
      f₀ < maxSum Lc (gcMinK Lc V₁ f₀) + (V₁ - 1) ∨
      (f₀ < d_hi ∧ gcMinK Lb W₁ (f₀ + 1) + gcMinK Lc V₁ (f₀ + 1) ≤ f₀ - 3))
    (hright_ok : gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi = f₀ - 3 →
      minSum Lb (gcMaxK Lb W₁ d_hi) + 1 < d_hi ∨
      minSum Lc (gcMaxK Lc V₁ d_hi) + 1 < d_hi ∨
      (f₀ < d_hi ∧ f₀ - 3 ≤ gcMaxK Lb W₁ (d_hi - 1) + gcMaxK Lc V₁ (d_hi - 1))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate rB 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (c_leaf ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1)) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hstep : ∀ d0, f₀ ≤ d0 → d0 < d_hi →
      gcMinK Lb W₁ (d0 + 1 - 0) + gcMinK Lc V₁ (d0 + 1 - 0) ≤
      gcMaxK Lb W₁ (d0 - 0) + gcMaxK Lc V₁ (d0 - 0) + 1 := fun d0 hlo hlt =>
    h1_gc_step_of_sp2 hsb hsc hb1 hc1 hble hcle hnot_all_b hnot_all_c hsp2 hW3 hV3
      (by clear * - hf₀4; omega) (by clear * - hf₀4; omega)
      (by clear * - hd_hi_b; omega) (by clear * - hd_hi_c; omega) hlo hlt
  rcases h2_gc_shift hsb hsc hb1 hc1 hble hcle (Or.inr hnot_all_b) (Or.inr hnot_all_c)
      hgb hgc hW3 hV3 hWV7 hd_hi_lo (by clear * - hf₀4; omega) (by clear * - hf₀4; omega)
      (by clear * - hd_hi_b; omega) (by clear * - hd_hi_c; omega) hstep
      (by simpa using hlo_cond) (by simpa using hhi_cond)
      (by simpa using hleft_ok) (by simpa using hright_ok) with
    ⟨d₀, b1, b0, c1, c0, w₁, w₀, v₁, v₀, hd₀_lo, hd₀_hi, hLb_sp, hLc_sp, hcd0,
      hwb0, hvc0, hww, hvv, hw₁1, hw₀1, hv₁1, hv₀1, hwv₁, hwv₀⟩
  simp only [Nat.sub_zero] at hwb0 hvc0
  set d₁ := d - d₀ - w₂
  have hd_sum : d₀ + d₁ + w₂ = d := by clear * - hd_eq hs₂_le hs₂_eq hd₀_hi hd_hi_sA; omega
  have hb0_pos : ∀ x ∈ b0, 1 ≤ x := fun x hx =>
    hb1 x (Multiset.mem_coe.mp (by rw [hLb_sp]; exact Multiset.mem_add.mpr (Or.inr hx)))
  have hc0_pos : ∀ y ∈ c0, 1 ≤ y := fun y hy =>
    hc1 y (Multiset.mem_coe.mp (by rw [hLc_sp]; exact Multiset.mem_add.mpr (Or.inr hy)))
  have hb1_pos : ∀ x ∈ b1, 0 < x := fun x hx => by
    have := hb1 x (Multiset.mem_coe.mp (by rw [hLb_sp]; exact Multiset.mem_add.mpr (Or.inl hx))); clear * - this; omega
  have hc1_pos : ∀ y ∈ c1, 0 < y := fun y hy => by
    have := hc1 y (Multiset.mem_coe.mp (by rw [hLc_sp]; exact Multiset.mem_add.mpr (Or.inl hy))); clear * - this; omega
  have hLb_card : b1.card + b0.card = Lb.length := by
    have := congrArg Multiset.card hLb_sp; simpa using this.symm
  have hLc_card : c1.card + c0.card = Lc.length := by
    have := congrArg Multiset.card hLc_sp; simpa using this.symm
  have hLb_sum : b1.sum + b0.sum = Lb.sum := by
    have := congrArg Multiset.sum hLb_sp; simpa using this.symm
  have hLc_sum : c1.sum + c0.sum = Lc.sum := by
    have := congrArg Multiset.sum hLc_sp; simpa using this.symm
  have ht₀ : HasR1Edge d₀ f₀ (w₀ ::ₘ b0) (v₀ ::ₘ c0) w₀ v₀ :=
    hasR1Edge_universal (h := 1) le_rfl (by clear * - hf₀4; omega) hd₀_lo hw₀1 hv₀1 hwv₀ hb0_pos hc0_pos hwb0 hvc0
      (by simp only [Multiset.card_cons]; clear * - hcd0 hf₀4; omega)
  have ht₂ : HasMultiTreeEdgeAt w₂ (w₂ ::ₘ 0) (v₂ ::ₘ {c_leaf}) w₂ v₂ := by
    simpa [Multiset.cons_zero] using edgeAt_star_B (d := w₂) (v₁ := v₂) (v₂ := c_leaf) hv₂1 hc_pos hw₂_eq.symm
  set B₁' := b1 + Multiset.replicate rB 1
  set C₁' := c1 + Multiset.replicate rC 1
  have hB₁'_pos : ∀ x ∈ B₁', 0 < x := fun x hx => by
    rcases Multiset.mem_add.mp hx with h | h
    · exact hb1_pos x h
    · rw [Multiset.eq_of_mem_replicate h]; exact Nat.one_pos
  have hC₁'_pos : ∀ y ∈ C₁', 0 < y := fun y hy => by
    rcases Multiset.mem_add.mp hy with h | h
    · exact hc1_pos y h
    · rw [Multiset.eq_of_mem_replicate h]; exact Nat.one_pos
  have hcard₁ : B₁'.card + C₁'.card + 3 = f₁ := by
    have hBc : B₁'.card = b1.card + rB := by simp [B₁']
    have hCc : C₁'.card = c1.card + rC := by simp [C₁']
    clear * - hBc hCc hLb_card hLc_card hcd0 hcard hf₀4 hf₁3; omega
  have hbsum₁ : w₁ + (W₂ - w₂) + B₁'.sum = d₁ := by
    have hBs : B₁'.sum = b1.sum + rB := by simp [B₁']
    clear * - hBs hLb_sum hbsum hwb0 hww hw₂_lt hd_sum; omega
  have hcsum₁ : v₁ + (V₂ - v₂) + C₁'.sum = d₁ := by
    have hCs : C₁'.sum = c1.sum + rC := by simp [C₁']
    clear * - hCs hLc_sum hcsum hvc0 hvv hw₂_eq hv₂_lt hd_sum; omega
  have hd₁_ge : f₁ ≤ d₁ := by clear * - hd_eq hs₂_le hs₂_eq hd₀_hi hd_hi_sA hd_sum; omega
  have hok₁ : (1 ∈ B₁' ∨ 1 ∈ C₁') ∨ (W₂ - w₂ = 1 ∧ V₂ - v₂ = 2) ∨ (V₂ - v₂ = 1 ∧ W₂ - w₂ = 2) := by
    rcases hm1_ok with hr1 | h12 | h21
    · left
      by_cases hrB1 : 1 ≤ rB
      · left; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hrB1; omega, rfl⟩))
      · right; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hr1 hrB1; omega, rfl⟩))
    · exact Or.inr (Or.inl h12)
    · exact Or.inr (Or.inr h21)
  have ht₁ : HasMultiTreeTwoEdges d₁ (w₁ ::ₘ (W₂ - w₂) ::ₘ B₁') (v₁ ::ₘ (V₂ - v₂) ::ₘ C₁')
      w₁ v₁ (W₂ - w₂) (V₂ - v₂) :=
    h1_build_M1_twoEdges hw₁1 hv₁1 (by clear * - hw₂_lt; omega) (by clear * - hv₂_lt; omega)
      hwv₁ hwv₁' hB₁'_pos hC₁'_pos hbsum₁ hcsum₁ (by clear * - hcard₁ hd₁_ge; omega) hok₁
  have hgl := chain2hub_glue (f₀ := f₀) (f₁ := f₁) (f₂ := 2) (s := sA)
    hcard₁ (by simp) (by clear * - hd_eq hd_sum hd₀_lo hd₁_ge hs₂_eq; omega) ht₀ ht₁ ht₂
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, show w₀ + w₁ = W₁ by clear * - hww; omega, show W₂ - w₂ + w₂ = W₂ by clear * - hw₂_lt; omega, add_zero]
    have hB_eq : b0 + B₁' = (Lb : Multiset ℕ) + Multiset.replicate rB 1 := by
      rw [hLb_sp]; simp only [B₁']; abel
    rw [hB_eq]
  · rw [hfz, show v₀ + v₁ = V₁ by clear * - hvv; omega, show V₂ - v₂ + v₂ = V₂ by clear * - hv₂_lt; omega]
    have hC_eq : c0 + C₁' + {c_leaf} = c_leaf ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1) := by
      rw [hLc_sp]; simp only [C₁', ← Multiset.singleton_add]; abel
    rw [hC_eq]

/-- Averaging inequality for any sorted ascending list `L`: `k * L.sum ≤ L.length * maxSum L k`. -/
private lemma sorted_maxSum_avg {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ}
    (hk : k ≤ L.length) :
    k * L.sum ≤ L.length * maxSum L k := by
  set m := L.length - k
  have hsplit : L = L.take m ++ L.drop m := (List.take_append_drop m L).symm
  have hlen_t : (L.take m).length = m := by simp [m]
  have hlen_d : (L.drop m).length = k := by simp [m]; omega
  have hsum_eq : L.sum = (L.take m).sum + (L.drop m).sum := by
    conv_lhs => rw [hsplit]
    exact List.sum_append
  have hpw_app := hsort
  rw [hsplit, List.pairwise_append] at hpw_app
  have hcross : ∀ a ∈ L.take m, ∀ b ∈ L.drop m, a ≤ b := hpw_app.2.2
  have hmul : k * (L.take m).sum ≤ m * (L.drop m).sum := by
    have haux : ∀ (A B : List ℕ), (∀ a ∈ A, ∀ b ∈ B, a ≤ b) →
        B.length * A.sum ≤ A.length * B.sum := fun A B hAB => by
      induction A with
      | nil => simp
      | cons a tl ih =>
        have htl : B.length * tl.sum ≤ tl.length * B.sum :=
          ih (fun x hx y hy => hAB x (List.mem_cons_of_mem _ hx) y hy)
        have haB : B.length * a ≤ B.sum := by
          have h1 : ∀ C : List ℕ, (∀ y ∈ C, a ≤ y) → C.length * a ≤ C.sum := fun C => by
            induction C with
            | nil => intro _; simp
            | cons b tr ih2 =>
              intro hC
              simp only [List.length_cons, List.sum_cons, add_mul, one_mul]
              have := hC b List.mem_cons_self
              have := ih2 (fun z hz => hC z (List.mem_cons_of_mem _ hz))
              omega
          exact h1 B (fun y hy => hAB a List.mem_cons_self y hy)
        simp only [List.length_cons, List.sum_cons, mul_add, add_mul, one_mul]
        omega
    have h := haux (L.take m) (L.drop m) hcross
    rwa [hlen_t, hlen_d] at h
  unfold maxSum
  change k * L.sum ≤ L.length * (L.drop m).sum
  rw [hsum_eq, mul_add, show L.length = m + k by omega, add_mul]
  omega

/-- Refined lower bound for sorted `≥ 2` lists: `2 * k + min k c3 ≤ maxSum L k`. -/
private lemma maxSum_ge_2k_add_min_c3 {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (h2 : ∀ x ∈ L, 2 ≤ x) {k : ℕ} (hk : k ≤ L.length) :
    2 * k + min k (L.filter (3 ≤ ·)).length ≤ maxSum L k := by
  set D := L.drop (L.length - k)
  have hD_len : D.length = k := by simp [D]; omega
  have hsplit : L = L.take (L.length - k) ++ D := (List.take_append_drop _ L).symm
  have hpw := hsort
  rw [hsplit, List.pairwise_append] at hpw
  have hD_ge2 : ∀ x ∈ D, 2 ≤ x := fun x hx => h2 x (List.mem_of_mem_drop hx)
  have hsum_filt : ∀ M : List ℕ, (∀ x ∈ M, 2 ≤ x) →
      2 * M.length + (M.filter (3 ≤ ·)).length ≤ M.sum := fun M => by
    induction M with
    | nil => intro _; simp
    | cons a tl ih =>
      intro hM
      have ha := hM a List.mem_cons_self
      have htl := ih (fun x hx => hM x (List.mem_cons_of_mem _ hx))
      simp only [List.length_cons, List.sum_cons, List.filter_cons]
      by_cases ha3 : 3 ≤ a
      · simp only [decide_eq_true ha3, ↓reduceIte, List.length_cons]; omega
      · simp only [decide_eq_false ha3, Bool.false_eq_true, ↓reduceIte]; omega
  have hD_bound := hsum_filt D hD_ge2
  rw [hD_len] at hD_bound
  by_cases hall3 : ∀ x ∈ D, 3 ≤ x
  · have hDf : (D.filter (3 ≤ ·)).length = k := by
      rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (hall3 x hx)), hD_len]
    unfold maxSum; change 2 * k + min k (L.filter (3 ≤ ·)).length ≤ D.sum
    omega
  · push Not at hall3
    rcases hall3 with ⟨d0, hd0, hd0_lt⟩
    have htake0 : (L.take (L.length - k)).filter (3 ≤ ·) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      have hle := hpw.2.2 a ha d0 hd0
      simp only [decide_eq_true_eq]; omega
    have hLf : (L.filter (3 ≤ ·)).length = (D.filter (3 ≤ ·)).length := by
      conv_lhs => rw [hsplit]
      rw [List.filter_append, htake0, List.nil_append]
    unfold maxSum; change 2 * k + min k (L.filter (3 ≤ ·)).length ≤ D.sum
    omega

/-- Upper bound on `gcMinK` via `sorted_maxSum_avg` when `t ≤ L2.sum + W - 1`. -/
private lemma gcMinK_le_of_avg {L : List ℕ} {W t k : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ L, 1 ≤ x)
    (ht : t ≤ (L.filter (2 ≤ ·)).sum + (W - 1))
    (hk_le : k ≤ (L.filter (2 ≤ ·)).length)
    (hk_avg : (L.filter (2 ≤ ·)).length * (t - (W - 1)) ≤ k * (L.filter (2 ≤ ·)).sum) :
    gcMinK L W t ≤ k := by
  have heq := gcMinK_eq_filter_ge2 hsort hpos ht
  rw [heq.1]
  set L2 := L.filter (2 ≤ ·)
  have hL2_sort : L2.Pairwise (· ≤ ·) := hsort.filter _
  by_cases hlen0 : L2.length = 0
  · have hL2_nil : L2 = [] := List.eq_nil_of_length_eq_zero hlen0
    have hsum0 : L2.sum = 0 := by rw [hL2_nil]; rfl
    have hk0 : k = 0 := by omega
    rw [hk0]
    by_contra hlt
    have hsp := (gcMinK_spec (L := L2) (w := W) (t := t) ht).2.2 0 (by omega)
    unfold maxSum at hsp; simp at hsp; omega
  · have havg := sorted_maxSum_avg hL2_sort hk_le
    have hms : t - (W - 1) ≤ maxSum L2 k := by
      have : L2.length * (t - (W - 1)) ≤ L2.length * maxSum L2 k := le_trans hk_avg havg
      exact Nat.le_of_mul_le_mul_left this (Nat.pos_of_ne_zero hlen0)
    by_contra hlt
    have hsp := (gcMinK_spec (L := L2) (w := W) (t := t) ht).2.2 k (by omega)
    omega

/-- Upper bound on `gcMinK` via `maxSum_ge_2k_add_min_c3` when `t ≤ L2.sum + W - 1`. -/
private lemma gcMinK_le_of_c3 {L : List ℕ} {W t k : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ L, 1 ≤ x)
    (ht : t ≤ (L.filter (2 ≤ ·)).sum + (W - 1))
    (hk_le : k ≤ (L.filter (2 ≤ ·)).length)
    (hk_c3 : t ≤ 2 * k + min k ((L.filter (2 ≤ ·)).filter (3 ≤ ·)).length + (W - 1)) :
    gcMinK L W t ≤ k := by
  have heq := gcMinK_eq_filter_ge2 hsort hpos ht
  rw [heq.1]
  set L2 := L.filter (2 ≤ ·)
  have hL2_sort : L2.Pairwise (· ≤ ·) := hsort.filter _
  have hL2_ge2 : ∀ x ∈ L2, 2 ≤ x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hms := maxSum_ge_2k_add_min_c3 hL2_sort hL2_ge2 hk_le
  by_contra hlt
  have hsp := (gcMinK_spec (L := L2) (w := W) (t := t) ht).2.2 k (by omega)
  omega

/-- Direct duality between `gcMaxK` and `gcMinK`. -/
private lemma le_gcMaxK_of_gcMinK_le {L : List ℕ} {W t k : ℕ}
    (hW1 : 1 ≤ W) (ht1 : 1 ≤ t) (ht_hi : t ≤ L.sum + (W - 1))
    (hk_le : k ≤ L.length)
    (hmin : gcMinK L W (L.sum + W - t) ≤ L.length - k) :
    k ≤ gcMaxK L W t := by
  have _ := hW1; have _ := ht1; have _ := ht_hi
  unfold gcMaxK
  omega

/-- Strict `gcMaxK` bound from strict `gcMinK` sum bound. -/
private lemma gcMaxK_strict_of_gcMinK_lt {Lb Lc : List ℕ} {W₁ V₁ d_hi target : ℕ}
    (hW1 : 1 ≤ W₁) (hV1 : 1 ≤ V₁) (hd1 : 1 ≤ d_hi)
    (hdb : d_hi ≤ Lb.sum + (W₁ - 1)) (hdc : d_hi ≤ Lc.sum + (V₁ - 1))
    (hsum : gcMinK Lb W₁ (Lb.sum + W₁ - d_hi) + gcMinK Lc V₁ (Lc.sum + V₁ - d_hi) <
      Lb.length + Lc.length - target) :
    target < gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi := by
  have hkb_le : gcMinK Lb W₁ (Lb.sum + W₁ - d_hi) ≤ Lb.length :=
    (gcMinK_spec (L := Lb) (w := W₁) (t := Lb.sum + W₁ - d_hi) (by omega)).1
  have hkc_le : gcMinK Lc V₁ (Lc.sum + V₁ - d_hi) ≤ Lc.length :=
    (gcMinK_spec (L := Lc) (w := V₁) (t := Lc.sum + V₁ - d_hi) (by omega)).1
  have h1 := le_gcMaxK_of_gcMinK_le hW1 hd1 hdb (Nat.sub_le _ _)
    (by rw [Nat.sub_sub_self hkb_le])
  have h2 := le_gcMaxK_of_gcMinK_le hV1 hd1 hdc (Nat.sub_le _ _)
    (by rw [Nat.sub_sub_self hkc_le])
  omega

private lemma maxSum_zero (L : List ℕ) : maxSum L 0 = 0 := by
  unfold maxSum; simp

private lemma gcMinK_eq_zero_of_le {L : List ℕ} {W t : ℕ} (ht : t ≤ W - 1) :
    gcMinK L W t = 0 := by
  have hsp := gcMinK_spec (L := L) (w := W) (t := t) (le_trans ht (Nat.le_add_left _ _))
  by_contra hne
  have := hsp.2.2 0 (by omega)
  rw [maxSum_zero] at this; omega

/-- `ParBowTie` for `q = 5, V₁ = 5, V₂ = 5, 1 ∈ C`: `B₂ = {3, 3, 1}, C₂' = {1}, l₁ = 4, l₂ = 2, k₁ = 1, k₂ = 3`. -/


private def spLo (bl cl : ℕ) : ℕ :=
  max (max (bl + 1) (cl + 1)) ((bl + cl + 4) / 2)

private def spHi (bh W₁ ch V₁ : ℕ) : ℕ :=
  min (min (bh + (W₁ - 1)) (ch + (V₁ - 1))) ((bh + ch + W₁ + V₁ - 3) / 2)

private lemma sp_pick_w0_v0 {bl bh W₁ cl ch V₁ d₀ : ℕ}
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hb : bl ≤ bh) (hc : cl ≤ ch)
    (hlo : spLo bl cl ≤ d₀) (hhi : d₀ ≤ spHi bh W₁ ch V₁) :
    ∃ w₀ v₀ : ℕ, 1 ≤ w₀ ∧ w₀ < W₁ ∧ 1 ≤ v₀ ∧ v₀ < V₁ ∧
      3 ≤ w₀ + v₀ ∧ 3 ≤ (W₁ - w₀) + (V₁ - v₀) ∧
      bl + w₀ ≤ d₀ ∧ d₀ ≤ bh + w₀ ∧ cl + v₀ ≤ d₀ ∧ d₀ ≤ ch + v₀ := by
  simp only [spLo, spHi] at hlo hhi
  set w_lo := max 1 (d₀ - bh)
  set w_hi := min (W₁ - 1) (d₀ - bl)
  set v_lo := max 1 (d₀ - ch)
  set v_hi := min (V₁ - 1) (d₀ - cl)
  have hw_le : w_lo ≤ w_hi := by clear * - hW3 hb hlo hhi; omega
  have hv_le : v_lo ≤ v_hi := by clear * - hV3 hc hlo hhi; omega
  have hsum_hi : 3 ≤ w_hi + v_hi := by clear * - hW3 hV3 hb hc hlo hhi; omega
  have hsum_lo : w_lo + v_lo + 3 ≤ W₁ + V₁ := by clear * - hW3 hV3 hb hc hlo hhi; omega
  by_cases h1 : 3 ≤ w_lo + v_hi
  · refine ⟨w_lo, max v_lo (3 - w_lo), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · refine ⟨2, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private lemma find_crossing {L R : ℕ} (f g : ℕ → ℕ) (hLR : L ≤ R)
    (hf : ∀ k, L ≤ k → k < R → f k ≤ f (k + 1))
    (hg : ∀ k, L ≤ k → k < R → g (k + 1) ≤ g k) :
    g L < f L ∨ f R ≤ g R ∨ ∃ k, L ≤ k ∧ k < R ∧ f k ≤ g k ∧ g (k + 1) < f (k + 1) := by
  by_cases hL : g L < f L
  · exact Or.inl hL
  · by_cases hR : f R ≤ g R
    · exact Or.inr (Or.inl hR)
    · right; right
      obtain ⟨m, hm⟩ : ∃ m, R = L + m := ⟨R - L, by omega⟩
      subst hm
      have hL' : f L ≤ g L := by omega
      have hR' : g (L + m) < f (L + m) := by omega
      clear hL hR hLR
      induction m with
      | zero => simp only [add_zero] at hR'; omega
      | succ m ih =>
        by_cases hm' : g (L + m) < f (L + m)
        · rcases ih (fun k hk1 hk2 => hf k hk1 (by omega))
            (fun k hk1 hk2 => hg k hk1 (by omega)) hm' with ⟨k, hk1, hk2, h1, h2⟩
          exact ⟨k, hk1, by omega, h1, h2⟩
        · exact ⟨L + m, by omega, by omega, by omega, by rwa [show L + m + 1 = L + (m + 1) by omega]⟩



-- ============================================================================
-- Section 4B.3a: Case E Branch A (`h1_2inA_gen_sbc1_keep`)
-- ============================================================================

/-- Every list with elements in `[2, W]` satisfies `maxGapOk (W - 2)`. -/
private lemma maxGapOk_of_ge2_le {L : List ℕ} {W : ℕ}
    (h2 : ∀ x ∈ L, 2 ≤ x) (hle : ∀ x ∈ L, x ≤ W) : maxGapOk (W - 2) L :=
  maxGapOk_of_le_add h2 hle (by omega)

/-- Sufficient condition for `spLo ≤ spHi` when `W₁ + V₁ ≥ 7`. -/
private lemma s3a_spLo_le_spHi {bl bh W₁ cl ch V₁ : ℕ}
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁) (hb : bl ≤ bh) (hc : cl ≤ ch)
    (hbc : bl ≤ ch + V₁ - 2) (hcb : cl ≤ bh + W₁ - 2) :
    spLo bl cl ≤ spHi bh W₁ ch V₁ := by
  unfold spLo spHi; omega

/-- Sum of a list of elements `≥ 2` is at least `2 * length`. -/
private lemma s3a_sum_ge_two_len {L : List ℕ} (h2 : ∀ x ∈ L, 2 ≤ x) : 2 * L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.length_cons, List.sum_cons, mul_add, mul_one]
    have := h2 a List.mem_cons_self
    have := ih (fun x hx => h2 x (List.mem_cons_of_mem _ hx))
    omega

/-- Upper bound `L.sum ≤ U * L.length` for elements `≤ U`. -/
private lemma s3a_sum_le_mul_len {L : List ℕ} {U : ℕ} (hle : ∀ x ∈ L, x ≤ U) :
    L.sum ≤ U * L.length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.length_cons, List.sum_cons, mul_add, mul_one]
    have := hle a List.mem_cons_self
    have := ih (fun x hx => hle x (List.mem_cons_of_mem _ hx))
    omega

/-- Lower bound `lo * L.length ≤ L.sum` for elements `≥ lo`. -/
private lemma s3a_sum_ge_mul_len {L : List ℕ} {lo : ℕ} (hge : ∀ x ∈ L, lo ≤ x) :
    lo * L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.length_cons, List.sum_cons, mul_add, mul_one]
    have := hge a List.mem_cons_self
    have := ih (fun x hx => hge x (List.mem_cons_of_mem _ hx))
    omega

/-- Upper bound `L.sum ≤ 2 * L.length + (U - 2) * c3` for elements in `[2, U]`. -/
private lemma s3a_sum_le_two_add_c3 {L : List ℕ} {U : ℕ}
    (h2 : ∀ x ∈ L, 2 ≤ x) (hle : ∀ x ∈ L, x ≤ U) :
    L.sum ≤ 2 * L.length + (U - 2) * (L.filter (3 ≤ ·)).length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha2 := h2 a List.mem_cons_self
    have hale := hle a List.mem_cons_self
    have htl := ih (fun x hx => h2 x (List.mem_cons_of_mem _ hx))
      (fun x hx => hle x (List.mem_cons_of_mem _ hx))
    simp only [List.sum_cons, List.length_cons, List.filter_cons, decide_eq_true_eq]
    by_cases h3 : 3 ≤ a
    · simp only [h3, ↓reduceIte, List.length_cons, mul_add, mul_one]; omega
    · simp only [h3, ↓reduceIte]; omega

/-- If `∀ x ∈ L, 2 ≤ x`, then `L.filter (2 ≤ ·) = L`. -/
private lemma s3a_filter_ge2_eq {L : List ℕ} (h2 : ∀ x ∈ L, 2 ≤ x) :
    L.filter (fun x => decide (2 ≤ x)) = L :=
  List.filter_eq_self.mpr (fun x hx => decide_eq_true (h2 x hx))

/-- Coercion of a constant list to a `Multiset.replicate`. -/
private lemma s3a_coe_replicate_of_all {L : List ℕ} {W : ℕ} (hall : ∀ x ∈ L, x = W) :
    (L : Multiset ℕ) = Multiset.replicate L.length W := by
  conv_lhs => rw [List.eq_replicate_iff.mpr ⟨rfl, hall⟩]
  exact Multiset.coe_replicate L.length W

/-- Sum of a constant list equals `L.length * W`. -/
private lemma s3a_sum_const {L : List ℕ} {W : ℕ} (hall : ∀ x ∈ L, x = W) :
    L.sum = L.length * W := by
  conv_lhs => rw [List.eq_replicate_iff.mpr ⟨rfl, hall⟩]
  rw [List.sum_replicate, smul_eq_mul]

/-- `minSum L k` for a constant list equals `k * W`. -/
private lemma s3a_minSum_const {L : List ℕ} {W k : ℕ} (hall : ∀ x ∈ L, x = W) (hk : k ≤ L.length) :
    minSum L k = k * W := by
  have hrep : L = List.replicate L.length W := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
  unfold minSum
  rw [hrep, List.take_replicate, Nat.min_eq_left hk, List.sum_replicate, smul_eq_mul]

/-- `maxSum L k` for a constant list equals `k * W`. -/
private lemma s3a_maxSum_const {L : List ℕ} {W k : ℕ} (hall : ∀ x ∈ L, x = W) (hk : k ≤ L.length) :
    maxSum L k = k * W := by
  have hrep : L = List.replicate L.length W := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
  unfold maxSum
  rw [hrep, List.length_replicate, List.drop_replicate, List.sum_replicate, smul_eq_mul,
    show L.length - (L.length - k) = k by omega]

/-- `minSum L k ≥ lo * k` when all elements are `≥ lo`. -/
private lemma s3a_minSum_ge_mul {L : List ℕ} {lo k : ℕ} (hge : ∀ x ∈ L, lo ≤ x) (hk : k ≤ L.length) :
    lo * k ≤ minSum L k := by
  unfold minSum
  have hlen : (L.take k).length = k := by simp [hk]
  have := s3a_sum_ge_mul_len (L := L.take k) (fun x hx => hge x (List.mem_of_mem_take hx))
  rw [hlen] at this; exact this

/-- `minSum L k + 2 * (L.length - k) ≤ L.sum` when all elements are `≥ 2`. -/
private lemma s3a_minSum_add_two_compl_le {L : List ℕ} (h2 : ∀ x ∈ L, 2 ≤ x) {k : ℕ} (hk : k ≤ L.length) :
    minSum L k + 2 * (L.length - k) ≤ L.sum := by
  have hc := minSum_add_maxSum_compl L hk
  have hm := maxSum_ge_two_mul h2 (k := L.length - k) (Nat.sub_le _ _)
  omega

/-- `maxSum L k + 2 * (L.length - k) ≤ L.sum` when all elements are `≥ 2`. -/
private lemma s3a_maxSum_add_two_compl_le {L : List ℕ} (h2 : ∀ x ∈ L, 2 ≤ x) {k : ℕ} (hk : k ≤ L.length) :
    maxSum L k + 2 * (L.length - k) ≤ L.sum := by
  have hc := minSum_add_maxSum_compl L (k := L.length - k) (Nat.sub_le _ _)
  rw [show L.length - (L.length - k) = k by omega] at hc
  have hm := s3a_minSum_ge_mul h2 (Nat.sub_le L.length k)
  omega

/-- `2 * minSum L k ≤ L.sum` when `2 * k ≤ L.length` and `L` is sorted. -/
private lemma s3a_two_mul_minSum_le_sum {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ}
    (h2k : 2 * k ≤ L.length) : 2 * minSum L k ≤ L.sum := by
  have hk : k ≤ L.length := by omega
  have hc := minSum_add_maxSum_compl L hk
  have hm1 : minSum L k ≤ maxSum L k := minSum_le_maxSum hsort hk
  have hm2 : maxSum L k ≤ maxSum L (L.length - k) := maxSum_mono L (by omega)
  omega

/-- `maxSum L 1 ≥ x` for any `x ∈ L` when `L` is sorted. -/
private lemma s3a_maxSum_one_ge_of_mem {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {x : ℕ} (hx : x ∈ L) :
    x ≤ maxSum L 1 := by
  rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
  have hlast : L.length - 1 < L.length := by omega
  have hle : L[i] ≤ L[L.length - 1] := by
    rcases eq_or_lt_of_le (show i ≤ L.length - 1 by omega) with heq | hlt
    · simp [heq]
    · exact List.pairwise_iff_getElem.mp hsort i (L.length - 1) hi hlast hlt
  have hm1 : maxSum L 1 = L[L.length - 1] := by
    unfold maxSum
    have hlen : (L.drop (L.length - 1)).length = 1 := by simp; omega
    rcases List.length_eq_one_iff.mp hlen with ⟨a, ha⟩
    have h0 : (L.drop (L.length - 1))[0]'(by rw [ha]; simp) = a := by simp [ha]
    rw [List.getElem_drop] at h0; simp only [add_zero] at h0
    rw [ha, ← h0]; simp
  rw [hm1]; exact hle

/-- If `∀ x ∈ L, 2 ≤ x` and `maxSum L k ≤ 2 * k` with `1 ≤ k ≤ L.length`, then `∀ x ∈ L, x = 2`. -/
private lemma s3a_all_two_of_maxSum_le_two_mul {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (h2 : ∀ x ∈ L, 2 ≤ x) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ L.length) (hms : maxSum L k ≤ 2 * k) :
    ∀ x ∈ L, x = 2 := by
  intro x hx
  have hge := h2 x hx
  by_contra hne
  have h3 : ∃ z ∈ L, 3 ≤ z := ⟨x, hx, by omega⟩
  have := maxSum_ge_two_mul_add_one hsort h2 h3 hk1 hk
  omega

/-- Universal 1-step bound: if `L` is sorted and has an element `< U`,
    then `minSum L j ≤ maxSum L (j - 1) + (U - 1)` for all `1 ≤ j ≤ L.length`. -/
private lemma s3a_minSum_le_maxSum_pred_add_pred {L : List ℕ} {U j : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hlt : ∃ x ∈ L, x < U)
    (hj1 : 1 ≤ j) (hjle : j ≤ L.length) :
    minSum L j ≤ maxSum L (j - 1) + (U - 1) := by
  cases L with
  | nil => simp at hjle; omega
  | cons a tl =>
    have ha_lt : a < U := by
      rcases hlt with ⟨x, hx, hxlt⟩
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact hxlt
      · have hle_ax : a ≤ x := (List.pairwise_cons.mp hsort).1 x hxtl
        omega
    have htake : (a :: tl).take j = a :: tl.take (j - 1) := by
      cases j with
      | zero => omega
      | succ k => simp
    have hms_tl : (tl.take (j - 1)).sum ≤ maxSum (a :: tl) (j - 1) := by
      have hsort_tl : tl.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
      have h1 : (tl.take (j - 1)).sum ≤ maxSum tl (j - 1) :=
        minSum_le_maxSum hsort_tl (by simp only [List.length_cons] at hjle; omega)
      have h2 : maxSum tl (j - 1) = maxSum (a :: tl) (j - 1) := by
        unfold maxSum; simp only [List.length_cons]
        rw [show tl.length + 1 - (j - 1) = (tl.length - (j - 1)) + 1 by
          simp only [List.length_cons] at hjle; omega]; rfl
      omega
    unfold minSum; rw [htake, List.sum_cons]; omega

/-- Sharp 1-step bound: if `L` is sorted and has an element `≤ U - 2`,
    then `minSum L j ≤ maxSum L (j - 1) + (U - 2)` for all `1 ≤ j ≤ L.length`. -/
private lemma s3a_minSum_le_maxSum_pred_add_sub2 {L : List ℕ} {U j : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hlt : ∃ x ∈ L, x + 2 ≤ U)
    (hj1 : 1 ≤ j) (hjle : j ≤ L.length) :
    minSum L j ≤ maxSum L (j - 1) + (U - 2) := by
  have := s3a_minSum_le_maxSum_pred_add_pred (U := U - 1) hsort
    (by rcases hlt with ⟨x, hx, h2⟩; exact ⟨x, hx, by omega⟩) hj1 hjle
  omega

/-- Strict `gcMinK` ceiling bound when `∀ x ∈ L, 2 ≤ x`. -/
private lemma s3a_gcMinK_ceil_ge2 {L : List ℕ} {W t : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (h2 : ∀ x ∈ L, 2 ≤ x) (hW3 : 3 ≤ W)
    (ht : t ≤ L.sum + (W - 1)) :
    let k := gcMinK L W t
    let cap := if t ≤ W - 1 then 0 else (t - (W - 1) + 1) / 2
    k ≤ cap ∧
    (k = cap → ((t < W - 1) ∨ (W ≤ t ∧ (t - (W - 1)) % 2 = 1)) →
      t < maxSum L k + (W - 1)) := by
  intro k cap
  have hspec := gcMinK_spec ht
  by_cases hleW : t ≤ W - 1
  · have hk0 : k = 0 := gcMinK_eq_zero_of_le hleW
    have hcap0 : cap = 0 := if_pos hleW
    refine ⟨by omega, fun _ hor => ?_⟩
    rcases hor with hlt | ⟨hge, _⟩
    · rw [hk0]; simp [maxSum]; omega
    · omega
  · have hcap_eq : cap = (t - (W - 1) + 1) / 2 := if_neg hleW
    have hbd := h1_gcMinK_ge2_bound hsort h2 hW3 ht
    have hle : k ≤ cap := by
      by_cases hk0 : k = 0
      · omega
      · have := hbd.2.1 (by omega); omega
    refine ⟨hle, fun heq hor => ?_⟩
    rcases hor with hlt | ⟨_, hodd⟩
    · omega
    · have hms : 2 * k ≤ maxSum L k := maxSum_ge_two_mul h2 hspec.1
      omega

/-- Branch-free `gcMinK` ceiling bound when `∀ x ∈ L, 2 ≤ x`. -/
private lemma s3a_ceil_le {L : List ℕ} {W t : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (h2 : ∀ x ∈ L, 2 ≤ x) (hW3 : 3 ≤ W)
    (ht : t ≤ L.sum + (W - 1)) :
    gcMinK L W t ≤ (t - (W - 1) + 1) / 2 := by
  have h := (s3a_gcMinK_ceil_ge2 hsort h2 hW3 ht).1
  by_cases hle : t ≤ W - 1
  · rw [if_pos hle] at h; omega
  · rw [if_neg hle] at h; exact h

/-- Strict `gcMinK` from strict average inequality when `∀ x ∈ L, 2 ≤ x`. -/
private lemma s3a_gcMinK_strict_of_avg_ge2 {L : List ℕ} {W t k : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (h2 : ∀ x ∈ L, 2 ≤ x)
    (ht : t ≤ L.sum + (W - 1)) (hk_le : k ≤ L.length)
    (hlt : L.length * (t - (W - 1)) < k * L.sum) :
    gcMinK L W t < k ∨ (gcMinK L W t = k ∧ t < maxSum L k + (W - 1)) := by
  have hpos : ∀ x ∈ L, 1 ≤ x := fun x hx => le_trans (by decide) (h2 x hx)
  have hf := s3a_filter_ge2_eq h2
  have hle : gcMinK L W t ≤ k := by
    apply gcMinK_le_of_avg hsort hpos (by rw [hf]; exact ht) (by rw [hf]; exact hk_le)
    rw [hf]; exact le_of_lt hlt
  by_cases heq : gcMinK L W t = k
  · right; refine ⟨heq, ?_⟩
    have havg := sorted_maxSum_avg hsort hk_le
    have hlt_m : L.length * (t - (W - 1)) < L.length * maxSum L k := lt_of_lt_of_le hlt havg
    have hlt_s : t - (W - 1) < maxSum L k := Nat.lt_of_mul_lt_mul_left hlt_m
    omega
  · exact Or.inl (by omega)

/-- `gcMinK` upper bound from `c3` when `∀ x ∈ L, 2 ≤ x`. -/
private lemma s3a_gcMinK_le_of_c3_ge2 {L : List ℕ} {W t k : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (h2 : ∀ x ∈ L, 2 ≤ x)
    (ht : t ≤ L.sum + (W - 1)) (hk_le : k ≤ L.length)
    (hc3 : t ≤ 2 * k + min k (L.filter (3 ≤ ·)).length + (W - 1)) :
    gcMinK L W t ≤ k := by
  have hpos : ∀ x ∈ L, 1 ≤ x := fun x hx => le_trans (by decide) (h2 x hx)
  have hf := s3a_filter_ge2_eq h2
  apply gcMinK_le_of_c3 hsort hpos (by rw [hf]; exact ht) (by rw [hf]; exact hk_le)
  rw [hf]; exact hc3

/-- `gcMinK L W t ≤ 1` when `∃ x ∈ L, t ≤ x + (W - 1)`. -/
private lemma s3a_gcMinK_le_one_of_mem {L : List ℕ} {W t : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (ht : t ≤ L.sum + (W - 1))
    {x : ℕ} (hx : x ∈ L) (hxt : t ≤ x + (W - 1)) :
    gcMinK L W t ≤ 1 := by
  have hms := s3a_maxSum_one_ge_of_mem hsort hx
  have hsp := gcMinK_spec ht
  by_contra hgt
  have := hsp.2.2 1 (by omega)
  omega

/-- Convert dual `gcMinK` bound into `gcMaxK` + `hright_ok`. -/
private lemma s3a_hi_of_dual_ge2 {Lb Lc : List ℕ} {W₁ V₁ d_hi f₀ target : ℕ}
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hd1 : 1 ≤ d_hi)
    (hdb : d_hi ≤ Lb.sum + (W₁ - 1)) (hdc : d_hi ≤ Lc.sum + (V₁ - 1))
    (htarg : target ≤ Lb.length + Lc.length)
    (hsum : gcMinK Lb W₁ (Lb.sum + W₁ - d_hi) + gcMinK Lc V₁ (Lc.sum + V₁ - d_hi) ≤
      Lb.length + Lc.length - target)
    (hstrict : gcMinK Lb W₁ (Lb.sum + W₁ - d_hi) + gcMinK Lc V₁ (Lc.sum + V₁ - d_hi) =
      Lb.length + Lc.length - target →
      Lb.sum + W₁ - d_hi < maxSum Lb (gcMinK Lb W₁ (Lb.sum + W₁ - d_hi)) + (W₁ - 1) ∨
      Lc.sum + V₁ - d_hi < maxSum Lc (gcMinK Lc V₁ (Lc.sum + V₁ - d_hi)) + (V₁ - 1)) :
    target ≤ gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi ∧
    (gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi = target →
      minSum Lb (gcMaxK Lb W₁ d_hi) + 1 < d_hi ∨
      minSum Lc (gcMaxK Lc V₁ d_hi) + 1 < d_hi ∨
      (f₀ < d_hi ∧ target ≤ gcMaxK Lb W₁ (d_hi - 1) + gcMaxK Lc V₁ (d_hi - 1))) := by
  set rb := gcMinK Lb W₁ (Lb.sum + W₁ - d_hi)
  set rc := gcMinK Lc V₁ (Lc.sum + V₁ - d_hi)
  have hsb := gcMinK_spec (L := Lb) (w := W₁) (t := Lb.sum + W₁ - d_hi) (by omega)
  have hsc := gcMinK_spec (L := Lc) (w := V₁) (t := Lc.sum + V₁ - d_hi) (by omega)
  have hkb : Lb.length - rb ≤ gcMaxK Lb W₁ d_hi :=
    le_gcMaxK_of_gcMinK_le (by omega) hd1 hdb (Nat.sub_le _ _) (by omega)
  have hkc : Lc.length - rc ≤ gcMaxK Lc V₁ d_hi :=
    le_gcMaxK_of_gcMinK_le (by omega) hd1 hdc (Nat.sub_le _ _) (by omega)
  have hge : target ≤ gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi := by omega
  refine ⟨hge, fun heq => ?_⟩
  by_cases hlt : rb + rc < Lb.length + Lc.length - target
  · have := gcMaxK_strict_of_gcMinK_lt (by omega) (by omega) hd1 hdb hdc hlt
    omega
  · have heq_r : rb + rc = Lb.length + Lc.length - target := by omega
    have hkb_eq : gcMaxK Lb W₁ d_hi = Lb.length - rb := by omega
    have hkc_eq : gcMaxK Lc V₁ d_hi = Lc.length - rc := by omega
    rcases hstrict heq_r with hlt_b | hlt_c
    · left; rw [hkb_eq]
      have hc := minSum_add_maxSum_compl Lb (Nat.sub_le Lb.length rb)
      rw [show Lb.length - (Lb.length - rb) = rb by omega] at hc; omega
    · right; left; rw [hkc_eq]
      have hc := minSum_add_maxSum_compl Lc (Nat.sub_le Lc.length rc)
      rw [show Lc.length - (Lc.length - rc) = rc by omega] at hc; omega

/-- Core parity lemma for two `≥ 2` lists: given `tb + tc ≤ 2 * M + W₁ + V₁ - 3`,
    `gcMinK Lb W₁ tb + gcMinK Lc V₁ tc ≤ M` with strictness. -/
private lemma s3a_two_ceil_sum_strict {Lb Lc : List ℕ} {W₁ V₁ tb tc M : ℕ}
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (htb : tb ≤ Lb.sum + (W₁ - 1)) (htc : tc ≤ Lc.sum + (V₁ - 1))
    (hsum : tb + tc ≤ 2 * M + W₁ + V₁ - 3)
    (hsingle_b : tc ≤ V₁ - 1 → tb ≤ 2 * M + (W₁ - 1) ∧ (tb = 2 * M + (W₁ - 1) → tc < V₁ - 1))
    (hsingle_c : tb ≤ W₁ - 1 → tc ≤ 2 * M + (V₁ - 1) ∧ (tc = 2 * M + (V₁ - 1) → tb < W₁ - 1)) :
    gcMinK Lb W₁ tb + gcMinK Lc V₁ tc ≤ M ∧
    (gcMinK Lb W₁ tb + gcMinK Lc V₁ tc = M →
      tb < maxSum Lb (gcMinK Lb W₁ tb) + (W₁ - 1) ∨
      tc < maxSum Lc (gcMinK Lc V₁ tc) + (V₁ - 1)) := by
  have hb := s3a_gcMinK_ceil_ge2 hsb hb2 hW3 htb
  have hc := s3a_gcMinK_ceil_ge2 hsc hc2 hV3 htc
  set rb := gcMinK Lb W₁ tb
  set rc := gcMinK Lc V₁ tc
  by_cases htb0 : tb ≤ W₁ - 1
  · have hrb0 : rb = 0 := gcMinK_eq_zero_of_le htb0
    rcases hsingle_c htb0 with ⟨htc_ub, htc_st⟩
    by_cases htc0 : tc ≤ V₁ - 1
    · have hrc0 : rc = 0 := gcMinK_eq_zero_of_le htc0
      refine ⟨by omega, fun heq => ?_⟩
      by_cases hltb : tb < W₁ - 1
      · left; rw [hrb0]; simp [maxSum]; omega
      · right; rw [hrc0]; simp [maxSum]; omega
    · have hrc_le : rc ≤ (tc - (V₁ - 1) + 1) / 2 := by simpa [htc0] using hc.1
      refine ⟨by omega, fun heq => ?_⟩
      by_cases hodd : (tc - (V₁ - 1)) % 2 = 1
      · right; exact hc.2 (by simp [htc0]; omega) (Or.inr ⟨by omega, hodd⟩)
      · left
        have htc_eq : tc = 2 * M + (V₁ - 1) := by omega
        have hltb := htc_st htc_eq
        rw [hrb0]; simp [maxSum]; omega
  · by_cases htc0 : tc ≤ V₁ - 1
    · have hrc0 : rc = 0 := gcMinK_eq_zero_of_le htc0
      rcases hsingle_b htc0 with ⟨htb_ub, htb_st⟩
      have hrb_le : rb ≤ (tb - (W₁ - 1) + 1) / 2 := by simpa [htb0] using hb.1
      refine ⟨by omega, fun heq => ?_⟩
      by_cases hodd : (tb - (W₁ - 1)) % 2 = 1
      · left; exact hb.2 (by simp [htb0]; omega) (Or.inr ⟨by omega, hodd⟩)
      · right
        have htb_eq : tb = 2 * M + (W₁ - 1) := by omega
        have hltc := htb_st htb_eq
        rw [hrc0]; simp [maxSum]; omega
    · have hrb_le : rb ≤ (tb - (W₁ - 1) + 1) / 2 := by simpa [htb0] using hb.1
      have hrc_le : rc ≤ (tc - (V₁ - 1) + 1) / 2 := by simpa [htc0] using hc.1
      set Xb := tb - (W₁ - 1)
      set Xc := tc - (V₁ - 1)
      have hXsum : Xb + Xc ≤ 2 * M - 1 := by omega
      refine ⟨by omega, fun heq => ?_⟩
      by_cases hodd_b : Xb % 2 = 1
      · by_cases hrb_eq : rb = (Xb + 1) / 2
        · left; exact hb.2 (by simp [htb0]; omega) (Or.inr ⟨by omega, hodd_b⟩)
        · right
          have hodd_c : Xc % 2 = 1 := by omega
          exact hc.2 (by simp [htc0]; omega) (Or.inr ⟨by omega, hodd_c⟩)
      · have hodd_c : Xc % 2 = 1 := by omega
        right
        exact hc.2 (by simp [htc0]; omega) (Or.inr ⟨by omega, hodd_c⟩)

/-- Helper for `h1_r2_sbc1_keep_hi_q`: dual bound when `d_hi = q + (sA - s₂)`. -/
private lemma s3a_hi_q_dual_case1
    {d p q sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf s₂ rB rC d_hi M tb tc : ℕ} {Lb Lc : List ℕ}
    (hp5 : 5 ≤ p) (hs₂_le : s₂ ≤ sA) (hd_eq : q + p + 2 + sA = d)
    (hw₂_eq : w₂ = v₂ + c_leaf) (hs₂_eq : 2 + s₂ = w₂)
    (hw₂_lt : w₂ < W₂) (hv₂_lt : v₂ < V₂)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁) (hr_le1 : rB + rC ≤ 1)
    (hslack_sum : (w₂ + v₂) + 3 ≤ W₂ + V₂)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d) (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d)
    (hsingle_ok : rB + rC = 1 → 4 ≤ W₁ ∧ v₂ + 2 ≤ V₂ + rC)
    (hM_eq : M = p - 3 - (rB + rC)) (h1 : d_hi = q + (sA - s₂))
    (htb_def : tb = Lb.sum + W₁ - d_hi) (htc_def : tc = Lc.sum + V₁ - d_hi)
    (htb_ub : tb ≤ Lb.sum + (W₁ - 1)) (htc_ub : tc ≤ Lc.sum + (V₁ - 1)) :
    gcMinK Lb W₁ tb + gcMinK Lc V₁ tc ≤ M ∧
    (gcMinK Lb W₁ tb + gcMinK Lc V₁ tc = M →
      tb < maxSum Lb (gcMinK Lb W₁ tb) + (W₁ - 1) ∨
      tc < maxSum Lc (gcMinK Lc V₁ tc) + (V₁ - 1)) := by
  have htb_eq : tb = p + w₂ - W₂ - rB := by clear * - htb_def h1 hd_eq hs₂_le hs₂_eq hbsum hw₂_lt; omega
  have htc_eq : tc = p + v₂ - V₂ - rC := by clear * - htc_def h1 hd_eq hs₂_le hs₂_eq hw₂_eq hcsum hv₂_lt; omega
  have htb_tc : tb + tc ≤ 2 * M + W₁ + V₁ - 3 := by
    clear * - htb_eq htc_eq hslack_sum hM_eq hWV7 hw₂_lt hv₂_lt hr_le1 hp5; omega
  exact s3a_two_ceil_sum_strict hW3 hV3 hWV7 hsb hsc hb2 hc2 htb_ub htc_ub htb_tc
    (fun _ => ⟨by
      by_cases hr0 : rB + rC = 0
      · clear * - hr0 hM_eq htb_eq hw₂_lt hW3 hp5; omega
      · have hr1 : rB + rC = 1 := by clear * - hr0 hr_le1; omega
        have hso := (hsingle_ok hr1).1
        clear * - hr1 hso hM_eq htb_eq hw₂_lt hp5; omega,
      fun htb_eq' => by
        by_cases hr0 : rB + rC = 0
        · clear * - hr0 htb_eq' hM_eq htb_eq hw₂_lt hW3 hp5; omega
        · have hr1 : rB + rC = 1 := by clear * - hr0 hr_le1; omega
          have hso := (hsingle_ok hr1).1
          clear * - hr1 hso htb_eq' hM_eq htb_eq hw₂_lt hp5; omega⟩)
    (fun _ => ⟨by
      by_cases hr0 : rB + rC = 0
      · clear * - hr0 hM_eq htc_eq hv₂_lt hV3 hp5; omega
      · have hr1 : rB + rC = 1 := by clear * - hr0 hr_le1; omega
        have hso := (hsingle_ok hr1).2
        clear * - hr1 hso hM_eq htc_eq hv₂_lt hV3 hp5; omega,
      fun htc_eq' => by
        by_cases hr0 : rB + rC = 0
        · clear * - hr0 htc_eq' hM_eq htc_eq hv₂_lt hV3 hp5; omega
        · have hr1 : rB + rC = 1 := by clear * - hr0 hr_le1; omega
          have hso := (hsingle_ok hr1).2
          clear * - hr1 hso htc_eq' hM_eq htc_eq hv₂_lt hV3 hp5; omega⟩)

/-- Helper for `h1_r2_sbc1_keep_hi_q`: endpoint average bound for one side when the other side saturates. -/
private lemma s3a_hi_q_dual_end {L : List ℕ} {V q d_hi M t len_other : ℕ}
    (hq4 : 4 ≤ q) (hV3 : 3 ≤ V) (hd_lo : q ≤ d_hi) (hM1 : 1 ≤ M)
    (hsL : L.Pairwise (· ≤ ·)) (hL2 : ∀ x ∈ L, 2 ≤ x) (hL_ne : 1 ≤ L.length)
    (ht_def : t = L.sum + V - d_hi) (ht_ub : t ≤ L.sum + (V - 1))
    (hM_def : M = len_other + L.length - (q - 3))
    (h2d : q - 3 > len_other → L.sum < 2 * (d_hi - 1))
    (h2q : q - 3 > len_other → 2 * (q - 3 - len_other) ≤ L.length) :
    gcMinK L V t ≤ M := by
  by_cases hlen : q - 3 ≤ len_other
  · exact le_trans (gcMinK_spec ht_ub).1 (by clear * - hlen hM_def; omega)
  · have hgt : q - 3 > len_other := by clear * - hlen; omega
    have h2d' := h2d hgt
    have h2q' := h2q hgt
    have hL2s := s3a_sum_ge_two_len hL2
    have havg : L.length * (t - (V - 1)) < M * L.sum := by
      by_cases hz : t ≤ V - 1
      · rw [Nat.sub_eq_zero_of_le hz, mul_zero]; nlinarith only [hM1, hL2s, hL_ne]
      · have ht_add : (t - (V - 1)) + (d_hi - 1) ≤ L.sum := by clear * - ht_def hz hd_lo hq4 hV3; omega
        have hM_add : M + (q - 3 - len_other) = L.length := by clear * - hM_def hlen h2q'; omega
        nlinarith only [ht_add, hM_add, h2d', h2q', hL_ne, hL2s]
    rcases s3a_gcMinK_strict_of_avg_ge2 hsL hL2 ht_ub (by clear * - hM_def hlen h2q'; omega) havg with h | ⟨h, _⟩
    · clear * - h; omega
    · clear * - h; omega

/-- Unconditional `hi` + `hright_ok` at `f₀ = q` for ALL Branch A moves (`M1, M2, M3`). -/
private lemma h1_r2_sbc1_keep_hi_q
    {d p q sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf s₂ rB rC : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (hs₂_le : s₂ ≤ sA)
    (hd_eq : q + p + 2 + sA = d)
    (hw₂_eq : w₂ = v₂ + c_leaf) (hs₂_eq : 2 + s₂ = w₂)
    (hw₂_lt : w₂ < W₂) (hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < V₂) (hc_pos : 1 ≤ c_leaf)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (_hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hr_le1 : rB + rC ≤ 1)
    (hslack_sum : (w₂ + v₂) + 3 ≤ W₂ + V₂)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hb_ne : 1 ≤ Lb.length) (hc_ne : 1 ≤ Lc.length)
    (hcard : Lb.length + Lc.length + rB + rC = q + p - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d)
    (hsingle_ok : rB + rC = 1 → 4 ≤ W₁ ∧ v₂ + 2 ≤ V₂ + rC) :
    let d_hi := min (q + (sA - s₂)) (min (Lb.sum + (W₁ - 1)) (Lc.sum + (V₁ - 1)))
    q ≤ d_hi ∧
    q - 3 ≤ gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi ∧
    (gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi = q - 3 →
      minSum Lb (gcMaxK Lb W₁ d_hi) + 1 < d_hi ∨
      minSum Lc (gcMaxK Lc V₁ d_hi) + 1 < d_hi ∨
      (q < d_hi ∧ q - 3 ≤ gcMaxK Lb W₁ (d_hi - 1) + gcMaxK Lc V₁ (d_hi - 1))) := by
  intro d_hi
  have hLb2 := s3a_sum_ge_two_len hb2
  have hLc2 := s3a_sum_ge_two_len hc2
  have hq_b : q ≤ Lb.sum + (W₁ - 1) := by
    clear * - hd_eq hqp hbsum hLb2 hb_ne hr_le1 hW3 hW21; omega
  have hq_c : q ≤ Lc.sum + (V₁ - 1) := by
    clear * - hd_eq hqp hcsum hLc2 hc_ne hr_le1 hV3 hV21 hs₂_le hs₂_eq hw₂_eq hv₂1; omega
  have hd_lo : q ≤ d_hi := le_min (by omega) (le_min hq_b hq_c)
  have hdb : d_hi ≤ Lb.sum + (W₁ - 1) := le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have hdc : d_hi ≤ Lc.sum + (V₁ - 1) := le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  set M := Lb.length + Lc.length - (q - 3)
  have hM_eq : M = p - 3 - (rB + rC) := by clear * - hcard hq4 hp5 hr_le1; omega
  have hM1 : 1 ≤ M := by clear * - hM_eq hp5 hr_le1; omega
  set tb := Lb.sum + W₁ - d_hi
  set tc := Lc.sum + V₁ - d_hi
  have htb_ub : tb ≤ Lb.sum + (W₁ - 1) := by clear * - hd_lo hq4 hW3; omega
  have htc_ub : tc ≤ Lc.sum + (V₁ - 1) := by clear * - hd_lo hq4 hV3; omega
  have hdual : gcMinK Lb W₁ tb + gcMinK Lc V₁ tc ≤ M ∧
      (gcMinK Lb W₁ tb + gcMinK Lc V₁ tc = M →
        tb < maxSum Lb (gcMinK Lb W₁ tb) + (W₁ - 1) ∨
        tc < maxSum Lc (gcMinK Lc V₁ tc) + (V₁ - 1)) := by
    by_cases h1 : d_hi = q + (sA - s₂)
    · exact s3a_hi_q_dual_case1 hp5 hs₂_le hd_eq hw₂_eq hs₂_eq hw₂_lt hv₂_lt hW3 hV3 hWV7 hr_le1
        hslack_sum hsb hsc hb2 hc2 hbsum hcsum hsingle_ok hM_eq h1 rfl rfl htb_ub htc_ub
    · by_cases h2 : d_hi = Lb.sum + (W₁ - 1)
      · have htb1 : tb = 1 := by clear * - h2 hW3; omega
        have hrb0 : gcMinK Lb W₁ tb = 0 := gcMinK_eq_zero_of_le (by clear * - htb1 hW3; omega)
        refine ⟨?_, fun _ => Or.inl (by rw [hrb0]; simp only [maxSum, Nat.sub_zero, List.drop_length, List.sum_nil]; clear * - htb1 hW3; omega)⟩
        rw [hrb0, zero_add]
        exact s3a_hi_q_dual_end hq4 hV3 hd_lo hM1 hsc hc2 hc_ne rfl htc_ub rfl
          (fun _ => by clear * - h2 hbsum hcsum hW21 hLb2 hb_ne hV3 hV23 hc_pos hr_le1; omega)
          (fun hgt => by clear * - hcard hqp hb_ne hr_le1 hgt hq4; omega)
      · have h3 : d_hi = Lc.sum + (V₁ - 1) := by
          rcases min_cases (q + (sA - s₂)) (min (Lb.sum + (W₁ - 1)) (Lc.sum + (V₁ - 1))) with ⟨h, _⟩ | ⟨h, _⟩
          · exact False.elim (h1 h)
          · rcases min_cases (Lb.sum + (W₁ - 1)) (Lc.sum + (V₁ - 1)) with ⟨h', _⟩ | ⟨h', _⟩
            · exact False.elim (h2 (h.trans h'))
            · exact h.trans h'
        have htc1 : tc = 1 := by clear * - h3 hV3; omega
        have hrc0 : gcMinK Lc V₁ tc = 0 := gcMinK_eq_zero_of_le (by clear * - htc1 hV3; omega)
        refine ⟨?_, fun _ => Or.inr (by rw [hrc0]; simp only [maxSum, Nat.sub_zero, List.drop_length, List.sum_nil]; clear * - htc1 hV3; omega)⟩
        rw [hrc0, add_zero]
        exact s3a_hi_q_dual_end (len_other := Lc.length) hq4 hW3 hd_lo hM1 hsb hb2 hb_ne rfl htb_ub
          (by show Lb.length + Lc.length - (q - 3) = Lc.length + Lb.length - (q - 3); rw [Nat.add_comm])
          (fun _ => by clear * - h3 hbsum hcsum hV21 hV3 hLc2 hc_ne hW3 hw₂_eq hw₂_lt hv₂1 hr_le1; omega)
          (fun hgt => by clear * - hcard hqp hc_ne hr_le1 hgt hq4; omega)
  exact ⟨hd_lo, s3a_hi_of_dual_ge2 hW3 hV3 (by clear * - hd_lo hq4; omega) hdb hdc
    (by clear * - hcard hq4 hp5 hr_le1; omega) hdual.1 hdual.2⟩

/-- `lo` + `hleft_ok` at `f₀` when `9 ≤ W₁ + V₁`. -/
private lemma h1_r2_sbc1_keep_lo_wv9 {f₀ W₁ V₁ : ℕ} {Lb Lc : List ℕ}
    (hf4 : 4 ≤ f₀) (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV9 : 9 ≤ W₁ + V₁)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hb_hi : f₀ ≤ Lb.sum + (W₁ - 1)) (hc_hi : f₀ ≤ Lc.sum + (V₁ - 1)) :
    gcMinK Lb W₁ f₀ + gcMinK Lc V₁ f₀ ≤ f₀ - 3 ∧
    (gcMinK Lb W₁ f₀ + gcMinK Lc V₁ f₀ = f₀ - 3 →
      f₀ < maxSum Lb (gcMinK Lb W₁ f₀) + (W₁ - 1) ∨
      f₀ < maxSum Lc (gcMinK Lc V₁ f₀) + (V₁ - 1)) :=
  s3a_two_ceil_sum_strict hW3 hV3 (by omega) hsb hsc hb2 hc2 hb_hi hc_hi (by omega)
    (fun htc0 => ⟨by omega, fun htb_eq => by omega⟩)
    (fun htb0 => ⟨by omega, fun htc_eq => by omega⟩)

/-- Helper for `h1_r2_sbc1_keep_lo_ge6` when `W₁ + V₁ = 8`. -/
private lemma s3a_lo_ge6_wv8 {f₀ W₁ V₁ : ℕ} {Lb Lc : List ℕ}
    (hf6 : 6 ≤ f₀) (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (h8 : W₁ + V₁ = 8)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hb_hi : f₀ ≤ Lb.sum + (W₁ - 1)) (hc_hi : f₀ ≤ Lc.sum + (V₁ - 1))
    (hE1 : 1 ≤ (Lb.sum - 2 * Lb.length) + (Lc.sum - 2 * Lc.length)) :
    gcMinK Lb W₁ f₀ + gcMinK Lc V₁ f₀ ≤ f₀ - 3 ∧
    (gcMinK Lb W₁ f₀ + gcMinK Lc V₁ f₀ = f₀ - 3 →
      f₀ < maxSum Lb (gcMinK Lb W₁ f₀) + (W₁ - 1) ∨
      f₀ < maxSum Lc (gcMinK Lc V₁ f₀) + (V₁ - 1)) := by
  have hb_c := s3a_gcMinK_ceil_ge2 hsb hb2 hW3 hb_hi
  have hc_c := s3a_gcMinK_ceil_ge2 hsc hc2 hV3 hc_hi
  have hsb_u := s3a_sum_le_two_add_c3 hb2 hble
  have hsc_u := s3a_sum_le_two_add_c3 hc2 hcle
  have hspb := gcMinK_spec hb_hi
  have hspc := gcMinK_spec hc_hi
  have hkb_le : gcMinK Lb W₁ f₀ ≤ (f₀ - (W₁ - 1) + 1) / 2 := s3a_ceil_le hsb hb2 hW3 hb_hi
  have hkc_le : gcMinK Lc V₁ f₀ ≤ (f₀ - (V₁ - 1) + 1) / 2 := s3a_ceil_le hsc hc2 hV3 hc_hi
  have h1_c3 : 1 ≤ (Lb.filter (3 ≤ ·)).length ∨ 1 ≤ (Lc.filter (3 ≤ ·)).length := by
    by_contra h0; push Not at h0
    have hc3b0 : (Lb.filter (3 ≤ ·)).length = 0 := by clear * - h0; omega
    have hc3c0 : (Lc.filter (3 ≤ ·)).length = 0 := by clear * - h0; omega
    rw [hc3b0] at hsb_u; rw [hc3c0] at hsc_u
    clear * - hE1 hsb_u hsc_u; omega
  by_cases hpar : (f₀ - (W₁ - 1)) % 2 = 0 ∨ (f₀ - (V₁ - 1)) % 2 = 0
  · refine ⟨by clear * - hkb_le hkc_le hpar h8 hW3 hV3 hf6; omega, fun heq => ?_⟩
    rcases h1_c3 with hb3 | hc3
    · have hex : ∃ x ∈ Lb, 3 ≤ x := by
        have hne : Lb.filter (3 ≤ ·) ≠ [] := by intro h; simp [h] at hb3
        rcases List.exists_mem_of_ne_nil _ hne with ⟨x, hx⟩
        exact ⟨x, (List.mem_filter.mp hx).1, of_decide_eq_true (List.mem_filter.mp hx).2⟩
      left; have hms := maxSum_ge_two_mul_add_one hsb hb2 hex (by clear * - heq hkc_le hpar h8 hW3 hV3 hf6; omega) hspb.1
      clear * - hms heq hkb_le hkc_le hpar h8 hW3 hV3 hf6; omega
    · have hex : ∃ y ∈ Lc, 3 ≤ y := by
        have hne : Lc.filter (3 ≤ ·) ≠ [] := by intro h; simp [h] at hc3
        rcases List.exists_mem_of_ne_nil _ hne with ⟨y, hy⟩
        exact ⟨y, (List.mem_filter.mp hy).1, of_decide_eq_true (List.mem_filter.mp hy).2⟩
      right; have hms := maxSum_ge_two_mul_add_one hsc hc2 hex (by clear * - heq hkb_le hpar h8 hW3 hV3 hf6; omega) hspc.1
      clear * - hms heq hkb_le hkc_le hpar h8 hW3 hV3 hf6; omega
  · have hbo : (f₀ - (W₁ - 1)) % 2 = 1 := by clear * - hpar; omega
    have hco : (f₀ - (V₁ - 1)) % 2 = 1 := by clear * - hpar; omega
    rcases h1_c3 with hb3 | hc3
    · have hkb_s : gcMinK Lb W₁ f₀ ≤ (f₀ - (W₁ - 1)) / 2 := by
        by_cases hlen : (f₀ - (W₁ - 1)) / 2 ≤ Lb.length
        · apply s3a_gcMinK_le_of_c3_ge2 hsb hb2 hb_hi hlen
          clear * - hb3 hbo hW3 hV3 h8 hf6; omega
        · exact le_trans hspb.1 (by clear * - hlen; omega)
      refine ⟨by clear * - hkb_s hkc_le hbo hco h8 hW3 hV3 hf6; omega, fun heq => ?_⟩
      right
      have hntc : ¬ (f₀ ≤ V₁ - 1) := by clear * - hf6 h8 hW3; omega
      exact hc_c.2 (by rw [if_neg hntc]; clear * - heq hkb_s hkc_le hbo hco h8 hW3 hV3 hf6; omega)
        (Or.inr ⟨by clear * - hntc hV3; omega, hco⟩)
    · have hkc_s : gcMinK Lc V₁ f₀ ≤ (f₀ - (V₁ - 1)) / 2 := by
        by_cases hlen : (f₀ - (V₁ - 1)) / 2 ≤ Lc.length
        · apply s3a_gcMinK_le_of_c3_ge2 hsc hc2 hc_hi hlen
          clear * - hc3 hco hW3 hV3 h8 hf6; omega
        · exact le_trans hspc.1 (by clear * - hlen; omega)
      refine ⟨by clear * - hkb_le hkc_s hbo hco h8 hW3 hV3 hf6; omega, fun heq => ?_⟩
      left
      have hntb : ¬ (f₀ ≤ W₁ - 1) := by clear * - hf6 h8 hV3; omega
      exact hb_c.2 (by rw [if_neg hntb]; clear * - heq hkb_le hkc_s hbo hco h8 hW3 hV3 hf6; omega)
        (Or.inr ⟨by clear * - hntb hW3; omega, hbo⟩)

/-- Helper for `h1_r2_sbc1_keep_lo_ge6` when `W₁ + V₁ = 7`. -/
private lemma s3a_lo_ge6_wv7 {f₀ W₁ V₁ : ℕ} {Lb Lc : List ℕ}
    (hf6 : 6 ≤ f₀) (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (h7 : W₁ + V₁ = 7)
    (hnot_f6_b : f₀ = 6 → W₁ = 4 → V₁ = 3 → (∃ x ∈ Lb, 3 ≤ x) ∧ ((∃ x ∈ Lb, 4 ≤ x) ∨ (∃ y ∈ Lc, 3 ≤ y)))
    (hnot_f6_c : f₀ = 6 → W₁ = 3 → V₁ = 4 → (∃ y ∈ Lc, 3 ≤ y) ∧ ((∃ y ∈ Lc, 4 ≤ y) ∨ (∃ x ∈ Lb, 3 ≤ x)))
    (hnot_f7_b : f₀ = 7 → W₁ = 4 → V₁ = 3 → (∃ x ∈ Lb, 4 ≤ x) ∨ (∃ y ∈ Lc, 3 ≤ y))
    (hnot_f7_c : f₀ = 7 → W₁ = 3 → V₁ = 4 → (∃ y ∈ Lc, 4 ≤ y) ∨ (∃ x ∈ Lb, 3 ≤ x))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hb_hi : f₀ ≤ Lb.sum + (W₁ - 1)) (hc_hi : f₀ ≤ Lc.sum + (V₁ - 1))
    (hE4 : 4 ≤ (Lb.sum - 2 * Lb.length) + (Lc.sum - 2 * Lc.length)) :
    gcMinK Lb W₁ f₀ + gcMinK Lc V₁ f₀ ≤ f₀ - 3 ∧
    (gcMinK Lb W₁ f₀ + gcMinK Lc V₁ f₀ = f₀ - 3 →
      f₀ < maxSum Lb (gcMinK Lb W₁ f₀) + (W₁ - 1) ∨
      f₀ < maxSum Lc (gcMinK Lc V₁ f₀) + (V₁ - 1)) := by
  have hb_c := s3a_gcMinK_ceil_ge2 hsb hb2 hW3 hb_hi
  have hc_c := s3a_gcMinK_ceil_ge2 hsc hc2 hV3 hc_hi
  have hsb_u := s3a_sum_le_two_add_c3 hb2 hble
  have hsc_u := s3a_sum_le_two_add_c3 hc2 hcle
  have hspb := gcMinK_spec hb_hi
  have hspc := gcMinK_spec hc_hi
  have hkb_le : gcMinK Lb W₁ f₀ ≤ (f₀ - (W₁ - 1) + 1) / 2 := s3a_ceil_le hsb hb2 hW3 hb_hi
  have hkc_le : gcMinK Lc V₁ f₀ ≤ (f₀ - (V₁ - 1) + 1) / 2 := s3a_ceil_le hsc hc2 hV3 hc_hi
  have hc3_cases : 2 ≤ (Lb.filter (3 ≤ ·)).length ∨ 2 ≤ (Lc.filter (3 ≤ ·)).length ∨
      (1 ≤ (Lb.filter (3 ≤ ·)).length ∧ 1 ≤ (Lc.filter (3 ≤ ·)).length) := by
    rcases (by clear * - h7 hW3 hV3; omega : (W₁ = 4 ∧ V₁ = 3) ∨ (W₁ = 3 ∧ V₁ = 4)) with ⟨hW4, hV3'⟩ | ⟨hW3', hV4⟩
    · rw [hW4] at hsb_u; rw [hV3'] at hsc_u; clear * - hE4 hsb_u hsc_u; omega
    · rw [hW3'] at hsb_u; rw [hV4] at hsc_u; clear * - hE4 hsb_u hsc_u; omega
  by_cases hb_odd : (f₀ - (W₁ - 1)) % 2 = 1
  · have hc_even : (f₀ - (V₁ - 1)) % 2 = 0 := by clear * - hb_odd h7 hW3 hV3 hf6; omega
    rcases hc3_cases with hb2' | hc2' | ⟨hb1', hc1'⟩
    · have hkb_s : gcMinK Lb W₁ f₀ ≤ (f₀ - (W₁ - 1) - 1) / 2 := by
        by_cases hlen : (f₀ - (W₁ - 1) - 1) / 2 ≤ Lb.length
        · apply s3a_gcMinK_le_of_c3_ge2 hsb hb2 hb_hi hlen
          clear * - hb2' hb_odd hW3 hV3 h7 hf6; omega
        · exact le_trans hspb.1 (by clear * - hlen; omega)
      refine ⟨by clear * - hkb_s hkc_le hb_odd hc_even h7 hW3 hV3 hf6; omega, fun heq => ?_⟩
      by_cases hkb2 : 2 ≤ gcMinK Lb W₁ f₀
      · left; have hms := maxSum_ge_2k_add_min_c3 hsb hb2 hspb.1
        clear * - hms hkb2 hb2' heq hkb_s hkc_le hb_odd hc_even hW3 hV3 h7 hf6; omega
      · have hf6_eq : f₀ = 6 := by clear * - hkb2 heq hkb_s hkc_le hb_odd hc_even hW3 hV3 h7 hf6; omega
        have hW4 : W₁ = 4 := by clear * - hf6_eq hb_odd hW3 hV3 h7; omega
        have hV3' : V₁ = 3 := by clear * - hW4 h7; omega
        rcases (hnot_f6_b hf6_eq hW4 hV3').2 with ⟨x, hx, hx4⟩ | ⟨y, hy, hy3⟩
        · left; have hms := s3a_maxSum_one_ge_of_mem hsb hx
          have hkb1 : gcMinK Lb W₁ f₀ = 1 := by clear * - hkb2 heq hkb_s hkc_le hf6_eq hW4 hV3'; omega
          rw [hkb1]; clear * - hms hx4 hf6_eq hW4; omega
        · right; have hms := maxSum_ge_two_mul_add_one hsc hc2 ⟨y, hy, hy3⟩
            (by clear * - hkb2 heq hkb_s hf6_eq hW4 hV3'; omega) hspc.1
          clear * - hms heq hkb_s hkc_le hf6_eq hW4 hV3'; omega
    · by_cases hge6 : 6 ≤ f₀ - (V₁ - 1)
      · have hkc_s : gcMinK Lc V₁ f₀ ≤ (f₀ - (V₁ - 1) - 1) / 2 := by
          by_cases hlen : (f₀ - (V₁ - 1) - 1) / 2 ≤ Lc.length
          · apply s3a_gcMinK_le_of_c3_ge2 hsc hc2 hc_hi hlen
            clear * - hc2' hc_even hW3 hV3 h7 hge6; omega
          · exact le_trans hspc.1 (by clear * - hlen; omega)
        refine ⟨by clear * - hkb_le hkc_s hb_odd hc_even h7 hW3 hV3 hf6; omega, fun heq => ?_⟩
        left
        have hntb : ¬ (f₀ ≤ W₁ - 1) := by clear * - hf6 h7 hV3; omega
        exact hb_c.2 (by rw [if_neg hntb]; clear * - heq hkb_le hkc_s hb_odd hc_even h7 hW3 hV3 hf6; omega)
          (Or.inr ⟨by clear * - hntb hW3; omega, hb_odd⟩)
      · by_cases hf6_eq : f₀ = 6
        · have hW4 : W₁ = 4 := by clear * - hf6_eq hb_odd hW3 hV3 h7; omega
          have hV3' : V₁ = 3 := by clear * - hW4 h7; omega
          rcases (hnot_f6_b hf6_eq hW4 hV3').1 with ⟨x, hx, hx3⟩
          have hkb1 : gcMinK Lb W₁ f₀ ≤ 1 := s3a_gcMinK_le_one_of_mem hsb hb_hi hx (by clear * - hx3 hf6_eq hW4; omega)
          refine ⟨by clear * - hkb1 hkc_le hf6_eq hV3'; omega, fun heq => ?_⟩
          right; have hms := maxSum_ge_2k_add_min_c3 hsc hc2 hspc.1
          clear * - hms hc2' heq hkb1 hkc_le hf6_eq hV3'; omega
        · have hf7_eq : f₀ = 7 := by clear * - hf6 hf6_eq hge6 hc_even h7 hW3 hV3; omega
          have hW3' : W₁ = 3 := by clear * - hf7_eq hb_odd hW3 hV3 h7; omega
          have hV4 : V₁ = 4 := by clear * - hW3' h7; omega
          rcases hnot_f7_c hf7_eq hW3' hV4 with ⟨y, hy, hy4⟩ | ⟨x, hx, hx3⟩
          · have hkc1 : gcMinK Lc V₁ f₀ ≤ 1 := s3a_gcMinK_le_one_of_mem hsc hc_hi hy (by clear * - hy4 hf7_eq hV4; omega)
            refine ⟨by clear * - hkb_le hkc1 hf7_eq hW3'; omega, fun heq => ?_⟩
            left
            have hntb : ¬ (f₀ ≤ W₁ - 1) := by clear * - hf7_eq hW3'; omega
            exact hb_c.2 (by rw [if_neg hntb]; clear * - heq hkb_le hkc1 hf7_eq hW3'; omega)
              (Or.inr ⟨by clear * - hf7_eq hW3'; omega, hb_odd⟩)
          · have hkb2 : gcMinK Lb W₁ f₀ ≤ 2 := by
              by_cases hlen : 2 ≤ Lb.length
              · have hms := maxSum_ge_two_mul_add_one hsb hb2 ⟨x, hx, hx3⟩ (by decide) hlen
                by_contra hgt; have := hspb.2.2 2 (by clear * - hgt; omega); clear * - this hms hf7_eq hW3'; omega
              · exact le_trans hspb.1 (by clear * - hlen; omega)
            refine ⟨by clear * - hkb2 hkc_le hf7_eq hV4; omega, fun heq => ?_⟩
            right; have hms := maxSum_ge_2k_add_min_c3 hsc hc2 hspc.1
            clear * - hms hc2' heq hkb2 hkc_le hf7_eq hV4; omega
    · have hkb_s : gcMinK Lb W₁ f₀ ≤ (f₀ - (W₁ - 1) - 1) / 2 := by
        by_cases hlen : (f₀ - (W₁ - 1) - 1) / 2 ≤ Lb.length
        · apply s3a_gcMinK_le_of_c3_ge2 hsb hb2 hb_hi hlen
          clear * - hb1' hb_odd hW3 hV3 h7 hf6; omega
        · exact le_trans hspb.1 (by clear * - hlen; omega)
      refine ⟨by clear * - hkb_s hkc_le hb_odd hc_even h7 hW3 hV3 hf6; omega, fun heq => ?_⟩
      have hex : ∃ y ∈ Lc, 3 ≤ y := by
        have hne : Lc.filter (3 ≤ ·) ≠ [] := by intro h; simp [h] at hc1'
        rcases List.exists_mem_of_ne_nil _ hne with ⟨y, hy⟩
        exact ⟨y, (List.mem_filter.mp hy).1, of_decide_eq_true (List.mem_filter.mp hy).2⟩
      right; have hms := maxSum_ge_two_mul_add_one hsc hc2 hex
        (by clear * - heq hkb_s hb_odd hc_even h7 hW3 hV3 hf6; omega) hspc.1
      clear * - hms heq hkb_s hkc_le hb_odd hc_even h7 hW3 hV3 hf6; omega
  · have hb_even : (f₀ - (W₁ - 1)) % 2 = 0 := by clear * - hb_odd; omega
    have hc_odd : (f₀ - (V₁ - 1)) % 2 = 1 := by clear * - hb_even h7 hW3 hV3 hf6; omega
    rcases hc3_cases with hb2' | hc2' | ⟨hb1', hc1'⟩
    · by_cases hge6 : 6 ≤ f₀ - (W₁ - 1)
      · have hkb_s : gcMinK Lb W₁ f₀ ≤ (f₀ - (W₁ - 1) - 1) / 2 := by
          by_cases hlen : (f₀ - (W₁ - 1) - 1) / 2 ≤ Lb.length
          · apply s3a_gcMinK_le_of_c3_ge2 hsb hb2 hb_hi hlen
            clear * - hb2' hb_even hW3 hV3 h7 hge6; omega
          · exact le_trans hspb.1 (by clear * - hlen; omega)
        refine ⟨by clear * - hkb_s hkc_le hb_even hc_odd h7 hW3 hV3 hf6; omega, fun heq => ?_⟩
        right
        have hntc : ¬ (f₀ ≤ V₁ - 1) := by clear * - hf6 h7 hW3; omega
        exact hc_c.2 (by rw [if_neg hntc]; clear * - heq hkb_s hkc_le hb_even hc_odd h7 hW3 hV3 hf6; omega)
          (Or.inr ⟨by clear * - hntc hV3; omega, hc_odd⟩)
      · by_cases hf6_eq : f₀ = 6
        · have hW3' : W₁ = 3 := by clear * - hf6_eq hb_even hW3 hV3 h7; omega
          have hV4 : V₁ = 4 := by clear * - hW3' h7; omega
          rcases (hnot_f6_c hf6_eq hW3' hV4).1 with ⟨y, hy, hy3⟩
          have hkc1 : gcMinK Lc V₁ f₀ ≤ 1 := s3a_gcMinK_le_one_of_mem hsc hc_hi hy (by clear * - hy3 hf6_eq hV4; omega)
          refine ⟨by clear * - hkb_le hkc1 hf6_eq hW3'; omega, fun heq => ?_⟩
          left; have hms := maxSum_ge_2k_add_min_c3 hsb hb2 hspb.1
          clear * - hms hb2' heq hkc1 hkb_le hf6_eq hW3'; omega
        · have hf7_eq : f₀ = 7 := by clear * - hf6 hf6_eq hge6 hb_even h7 hW3 hV3; omega
          have hW4 : W₁ = 4 := by clear * - hf7_eq hb_even hW3 hV3 h7; omega
          have hV3' : V₁ = 3 := by clear * - hW4 h7; omega
          rcases hnot_f7_b hf7_eq hW4 hV3' with ⟨x, hx, hx4⟩ | ⟨y, hy, hy3⟩
          · have hkb1 : gcMinK Lb W₁ f₀ ≤ 1 := s3a_gcMinK_le_one_of_mem hsb hb_hi hx (by clear * - hx4 hf7_eq hW4; omega)
            refine ⟨by clear * - hkb1 hkc_le hf7_eq hV3'; omega, fun heq => ?_⟩
            right
            have hntc : ¬ (f₀ ≤ V₁ - 1) := by clear * - hf7_eq hV3'; omega
            exact hc_c.2 (by rw [if_neg hntc]; clear * - heq hkb1 hkc_le hf7_eq hV3'; omega)
              (Or.inr ⟨by clear * - hf7_eq hV3'; omega, hc_odd⟩)
          · have hkc2 : gcMinK Lc V₁ f₀ ≤ 2 := by
              by_cases hlen : 2 ≤ Lc.length
              · have hms := maxSum_ge_two_mul_add_one hsc hc2 ⟨y, hy, hy3⟩ (by decide) hlen
                by_contra hgt; have := hspc.2.2 2 (by clear * - hgt; omega); clear * - this hms hf7_eq hV3'; omega
              · exact le_trans hspc.1 (by clear * - hlen; omega)
            refine ⟨by clear * - hkb_le hkc2 hf7_eq hW4; omega, fun heq => ?_⟩
            left; have hms := maxSum_ge_2k_add_min_c3 hsb hb2 hspb.1
            clear * - hms hb2' heq hkc2 hkb_le hf7_eq hW4; omega
    · have hkc_s : gcMinK Lc V₁ f₀ ≤ (f₀ - (V₁ - 1) - 1) / 2 := by
        by_cases hlen : (f₀ - (V₁ - 1) - 1) / 2 ≤ Lc.length
        · apply s3a_gcMinK_le_of_c3_ge2 hsc hc2 hc_hi hlen
          clear * - hc2' hc_odd hW3 hV3 h7 hf6; omega
        · exact le_trans hspc.1 (by clear * - hlen; omega)
      refine ⟨by clear * - hkb_le hkc_s hb_even hc_odd h7 hW3 hV3 hf6; omega, fun heq => ?_⟩
      by_cases hkc2 : 2 ≤ gcMinK Lc V₁ f₀
      · right; have hms := maxSum_ge_2k_add_min_c3 hsc hc2 hspc.1
        clear * - hms hkc2 hc2' heq hkc_s hkb_le hb_even hc_odd hW3 hV3 h7 hf6; omega
      · have hf6_eq : f₀ = 6 := by clear * - hkc2 heq hkc_s hkb_le hb_even hc_odd hW3 hV3 h7 hf6; omega
        have hW3' : W₁ = 3 := by clear * - hf6_eq hb_even hW3 hV3 h7; omega
        have hV4 : V₁ = 4 := by clear * - hW3' h7; omega
        rcases (hnot_f6_c hf6_eq hW3' hV4).2 with ⟨y, hy, hy4⟩ | ⟨x, hx, hx3⟩
        · right; have hms := s3a_maxSum_one_ge_of_mem hsc hy
          have hkc1 : gcMinK Lc V₁ f₀ = 1 := by clear * - hkc2 heq hkc_s hkb_le hf6_eq hW3' hV4; omega
          rw [hkc1]; clear * - hms hy4 hf6_eq hV4; omega
        · left; have hms := maxSum_ge_two_mul_add_one hsb hb2 ⟨x, hx, hx3⟩
            (by clear * - hkc2 heq hkc_s hf6_eq hW3' hV4; omega) hspb.1
          clear * - hms heq hkc_s hkb_le hf6_eq hW3' hV4; omega
    · have hkc_s : gcMinK Lc V₁ f₀ ≤ (f₀ - (V₁ - 1) - 1) / 2 := by
        by_cases hlen : (f₀ - (V₁ - 1) - 1) / 2 ≤ Lc.length
        · apply s3a_gcMinK_le_of_c3_ge2 hsc hc2 hc_hi hlen
          clear * - hc1' hc_odd hW3 hV3 h7 hf6; omega
        · exact le_trans hspc.1 (by clear * - hlen; omega)
      refine ⟨by clear * - hkb_le hkc_s hb_even hc_odd h7 hW3 hV3 hf6; omega, fun heq => ?_⟩
      have hex : ∃ x ∈ Lb, 3 ≤ x := by
        have hne : Lb.filter (3 ≤ ·) ≠ [] := by intro h; simp [h] at hb1'
        rcases List.exists_mem_of_ne_nil _ hne with ⟨x, hx⟩
        exact ⟨x, (List.mem_filter.mp hx).1, of_decide_eq_true (List.mem_filter.mp hx).2⟩
      left; have hms := maxSum_ge_two_mul_add_one hsb hb2 hex
        (by clear * - heq hkc_s hb_even hc_odd h7 hW3 hV3 hf6; omega) hspb.1
      clear * - hms heq hkc_s hkb_le hb_even hc_odd h7 hW3 hV3 hf6; omega

/-- `lo` + `hleft_ok` at `f₀ ≥ 6` when `W₁ + V₁ ∈ {7, 8}`, excluding only `f₀ ∈ {6, 7} ∧ W₁ + V₁ = 7`
    degenerate corners. -/
private lemma h1_r2_sbc1_keep_lo_ge6 {d f₀ f₁ sA W₁ W₂ V₁ V₂ c_leaf rB rC : ℕ} {Lb Lc : List ℕ}
    (hf6 : 6 ≤ f₀) (hf₁4 : 4 ≤ f₁) (hsA2 : 2 ≤ sA) (hd_eq : f₀ + f₁ + 2 + sA = d)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁) (hWV8 : W₁ + V₁ ≤ 8)
    (hW21 : W₂ ≤ W₁) (hV21 : V₂ ≤ V₁) (_hr_le1 : rB + rC ≤ 1)
    (hc_ub : c_leaf + 2 ≤ W₂ ∨ (c_leaf = 1 ∧ W₂ = V₂))
    (hnot_f6_b : f₀ = 6 → W₁ = 4 → V₁ = 3 → (∃ x ∈ Lb, 3 ≤ x) ∧ ((∃ x ∈ Lb, 4 ≤ x) ∨ (∃ y ∈ Lc, 3 ≤ y)))
    (hnot_f6_c : f₀ = 6 → W₁ = 3 → V₁ = 4 → (∃ y ∈ Lc, 3 ≤ y) ∧ ((∃ y ∈ Lc, 4 ≤ y) ∨ (∃ x ∈ Lb, 3 ≤ x)))
    (hnot_f7_b : f₀ = 7 → W₁ = 4 → V₁ = 3 → (∃ x ∈ Lb, 4 ≤ x) ∨ (∃ y ∈ Lc, 3 ≤ y))
    (hnot_f7_c : f₀ = 7 → W₁ = 3 → V₁ = 4 → (∃ y ∈ Lc, 4 ≤ y) ∨ (∃ x ∈ Lb, 3 ≤ x))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hb_hi : f₀ ≤ Lb.sum + (W₁ - 1)) (hc_hi : f₀ ≤ Lc.sum + (V₁ - 1))
    (hcard : Lb.length + Lc.length + rB + rC = f₀ + f₁ - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d) :
    gcMinK Lb W₁ f₀ + gcMinK Lc V₁ f₀ ≤ f₀ - 3 ∧
    (gcMinK Lb W₁ f₀ + gcMinK Lc V₁ f₀ = f₀ - 3 →
      f₀ < maxSum Lb (gcMinK Lb W₁ f₀) + (W₁ - 1) ∨
      f₀ < maxSum Lc (gcMinK Lc V₁ f₀) + (V₁ - 1)) := by
  have hLb2 := s3a_sum_ge_two_len hb2
  have hLc2 := s3a_sum_ge_two_len hc2
  have hE : (Lb.sum - 2 * Lb.length) + (Lc.sum - 2 * Lc.length) =
      2 * sA + 16 + (rB + rC) - (W₁ + W₂ + V₁ + V₂ + c_leaf) := by
    clear * - hd_eq hcard hbsum hcsum hLb2 hLc2 hf6 hf₁4; omega
  by_cases h8 : W₁ + V₁ = 8
  · have hE1 : 1 ≤ (Lb.sum - 2 * Lb.length) + (Lc.sum - 2 * Lc.length) := by
      rcases hc_ub with hc2' | ⟨hc1, hWVeq⟩
      · clear * - hE h8 hW21 hV21 hsA2 hW3 hV3 hc2'; omega
      · clear * - hE h8 hW21 hV21 hsA2 hW3 hV3 hc1 hWVeq; omega
    exact s3a_lo_ge6_wv8 hf6 hW3 hV3 h8 hsb hsc hb2 hc2 hble hcle hb_hi hc_hi hE1
  · have h7 : W₁ + V₁ = 7 := by clear * - hWV7 hWV8 h8; omega
    have hE4 : 4 ≤ (Lb.sum - 2 * Lb.length) + (Lc.sum - 2 * Lc.length) := by
      rcases hc_ub with hc2' | ⟨hc1, hWVeq⟩
      · clear * - hE h7 hW21 hV21 hsA2 hW3 hV3 hc2'; omega
      · clear * - hE h7 hW21 hV21 hsA2 hW3 hV3 hc1 hWVeq; omega
    exact s3a_lo_ge6_wv7 hf6 hW3 hV3 h7 hnot_f6_b hnot_f6_c hnot_f7_b hnot_f7_c
      hsb hsc hb2 hc2 hble hcle hb_hi hc_hi hE4

/-- Helper: `lo` + `hleft_ok` at `f₀ = p` when `W₁ + V₁ ∈ {7, 8}` and `q ≤ 7`. -/
private lemma h1_r2_sbc1_keep_lo_p
    {d p q sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf rB rC : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (hsA2 : 2 ≤ sA)
    (hd_eq : p + q + 2 + sA = d)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁) (hWV8 : W₁ + V₁ ≤ 8)
    (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hr_le1 : rB + rC ≤ 1)
    (hmove_type : (c_leaf = 1 ∧ W₂ = V₂ ∧ w₂ = W₂ - 1 ∧ v₂ = V₂ - 2 ∧ rB = 0 ∧ rC = 0) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 0 ∧ rC = 1) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 1 ∧ rC = 0))
    (hq_case : q ≤ 5 ∨ (q = 6 ∧ W₁ + V₁ = 7 ∧
      ((W₁ = 4 ∧ ((∀ x ∈ Lb, x ≤ 2) ∨ ((∀ x ∈ Lb, x ≤ 3) ∧ (∀ y ∈ Lc, y ≤ 2)))) ∨
       (V₁ = 4 ∧ ((∀ y ∈ Lc, y ≤ 2) ∨ ((∀ y ∈ Lc, y ≤ 3) ∧ (∀ x ∈ Lb, x ≤ 2)))))) ∨
      (q = 7 ∧ W₁ + V₁ = 7 ∧
      ((W₁ = 4 ∧ (∀ x ∈ Lb, x ≤ 3) ∧ (∀ y ∈ Lc, y ≤ 2)) ∨
       (V₁ = 4 ∧ (∀ y ∈ Lc, y ≤ 3) ∧ (∀ x ∈ Lb, x ≤ 2)))))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hc_min : ∀ y ∈ Lc, c_leaf ≤ y)
    (hnot_all_b : ∃ x ∈ Lb, x < W₁) (hnot_all_c : ∃ y ∈ Lc, y < V₁)
    (hb_ne : 1 ≤ Lb.length) (hc_ne : 1 ≤ Lc.length)
    (hp_b : p ≤ Lb.sum + (W₁ - 1)) (hp_c : p ≤ Lc.sum + (V₁ - 1))
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d) :
    gcMinK Lb W₁ p + gcMinK Lc V₁ p ≤ p - 3 ∧
    (gcMinK Lb W₁ p + gcMinK Lc V₁ p = p - 3 →
      p < maxSum Lb (gcMinK Lb W₁ p) + (W₁ - 1) ∨
      p < maxSum Lc (gcMinK Lc V₁ p) + (V₁ - 1)) := by
  have hLb2 := s3a_sum_ge_two_len hb2
  have hLc2 := s3a_sum_ge_two_len hc2
  have hc_ub : c_leaf + 2 ≤ W₂ ∨ (c_leaf = 1 ∧ W₂ = V₂) := by
    rcases hmove_type with ⟨hc1, hWV, _, _, _, _⟩ | ⟨_, hc2', _, _, _, _⟩ | ⟨_, hc2', _, _, _, _⟩
    · exact Or.inr ⟨hc1, hWV⟩
    · exact Or.inl hc2'
    · exact Or.inl hc2'
  have hE : (Lb.sum - 2 * Lb.length) + (Lc.sum - 2 * Lc.length) =
      2 * sA + 16 + (rB + rC) - (W₁ + W₂ + V₁ + V₂ + c_leaf) := by
    clear * - hd_eq hcard hbsum hcsum hLb2 hLc2 hp5 hq4; omega
  have hnot_p6_all2b : p = 6 → q ≤ 6 → W₁ = 4 → V₁ = 3 → (∀ x ∈ Lb, x ≤ 2) → False := by
    intro hp6' hq6 hW4 hV3' hall2
    have hLb_eq : Lb.sum = 2 * Lb.length := by have := s3a_sum_le_mul_len hall2; clear * - this hLb2; omega
    have hLc_ub : Lc.sum ≤ 3 * Lc.length := s3a_sum_le_mul_len (fun y hy => by have := hcle y hy; clear * - this hV3'; omega)
    rcases hmove_type with ⟨hc1, hWV, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩
    · clear * - hd_eq hbsum hcsum hLb_eq hLc_ub hcard hp6' hq4 hq6 hsA2 hW4 hV3' hW21 hV21 hV23 hc1 hWV hrB hrC hc_ne; omega
    · clear * - hd_eq hbsum hcsum hLb_eq hLc_ub hcard hp6' hq4 hq6 hsA2 hW4 hV3' hW21 hV21 hV23 hc2' hc2W hrB hrC hc_ne; omega
    · clear * - hd_eq hbsum hcsum hLb_eq hLc_ub hcard hp6' hq4 hq6 hsA2 hW4 hV3' hW21 hV21 hV23 hc2' hc2W hrB hrC hc_ne; omega
  have hnot_p6_all2c : p = 6 → q ≤ 6 → W₁ = 3 → V₁ = 4 → (∀ y ∈ Lc, y ≤ 2) → False := by
    intro hp6' hq6 hW3' hV4 hall2
    have hLc_eq : Lc.sum = 2 * Lc.length := by have := s3a_sum_le_mul_len hall2; clear * - this hLc2; omega
    have hLb_ub : Lb.sum ≤ 3 * Lb.length := s3a_sum_le_mul_len (fun x hx => by have := hble x hx; clear * - this hW3'; omega)
    rcases hmove_type with ⟨hc1, hWV, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩
    · clear * - hd_eq hbsum hcsum hLc_eq hLb_ub hcard hp6' hq4 hq6 hsA2 hW3' hV4 hW21 hV21 hW23 hc1 hWV hrB hrC hb_ne; omega
    · clear * - hc2' hc2W hW21 hW3'; omega
    · clear * - hc2' hc2W hW21 hW3'; omega
  have hnot_p67_b3c2 : p ≤ 7 → q ≤ 7 → W₁ = 4 → V₁ = 3 → (∀ x ∈ Lb, x ≤ 3) → (∀ y ∈ Lc, y ≤ 2) → False := by
    intro hp7 hq7 hW4 hV3' hb3 hc2'
    have hLc_eq : Lc.sum = 2 * Lc.length := by have := s3a_sum_le_mul_len hc2'; clear * - this hLc2; omega
    have hE4 : 4 ≤ Lb.sum - 2 * Lb.length := by
      rcases hc_ub with hc2'' | ⟨hc1, hWV⟩
      · clear * - hE hLc_eq hW4 hV3' hW21 hV21 hsA2 hc2''; omega
      · clear * - hE hLc_eq hW4 hV3' hW21 hV21 hsA2 hc1 hWV; omega
    have hsb3 := s3a_sum_le_two_add_c3 hb2 hb3
    have hLb_len4 : 4 ≤ Lb.length := by
      have := List.length_filter_le (fun x => decide (3 ≤ x)) Lb; clear * - this hsb3 hE4; omega
    rcases hmove_type with ⟨hc1, hWV, _, _, hrB, hrC⟩ | ⟨hc2'', hc2W, _, _, hrB, hrC⟩ | ⟨hc2'', hc2W, _, _, hrB, hrC⟩
    · clear * - hcard hLb_len4 hd_eq hcsum hLc_eq hW4 hV3' hW21 hV21 hrB hrC hsA2 hp5 hp7 hq4 hq7 hqp hc1 hWV; omega
    · clear * - hcard hLb_len4 hd_eq hcsum hLc_eq hW4 hV3' hW21 hV21 hrB hrC hsA2 hp5 hp7 hq4 hq7 hqp hc2'' hc2W; omega
    · clear * - hcard hLb_len4 hd_eq hcsum hLc_eq hW4 hV3' hW21 hV21 hrB hrC hsA2 hp5 hp7 hq4 hq7 hqp hc2'' hc2W; omega
  have hnot_p67_c3b2 : p ≤ 7 → q ≤ 7 → W₁ = 3 → V₁ = 4 → (∀ y ∈ Lc, y ≤ 3) → (∀ x ∈ Lb, x ≤ 2) → False := by
    intro hp7 hq7 hW3' hV4 hc3 hb2'
    have hLb_eq : Lb.sum = 2 * Lb.length := by have := s3a_sum_le_mul_len hb2'; clear * - this hLb2; omega
    have hE4 : 4 ≤ Lc.sum - 2 * Lc.length := by
      rcases hc_ub with hc2'' | ⟨hc1, hWV⟩
      · clear * - hE hLb_eq hW3' hV4 hW21 hV21 hsA2 hc2''; omega
      · clear * - hE hLb_eq hW3' hV4 hW21 hV21 hsA2 hc1 hWV; omega
    have hsc3 := s3a_sum_le_two_add_c3 hc2 hc3
    have hLc_len4 : 4 ≤ Lc.length := by
      have := List.length_filter_le (fun y => decide (3 ≤ y)) Lc; clear * - this hsc3 hE4; omega
    clear * - hcard hLc_len4 hd_eq hbsum hLb_eq hW3' hW21 hr_le1 hsA2 hp5 hp7 hq4 hq7 hqp; omega
  have hq7 : q ≤ 7 := by
    rcases hq_case with h | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> (clear * - h; omega)
  by_cases hp6 : 6 ≤ p
  · have hnf6b : p = 6 → W₁ = 4 → V₁ = 3 → (∃ x ∈ Lb, 3 ≤ x) ∧ ((∃ x ∈ Lb, 4 ≤ x) ∨ (∃ y ∈ Lc, 3 ≤ y)) := by
      intro hp6' hW4 hV3'
      have hq6 : q ≤ 6 := by clear * - hqp hp6'; omega
      refine ⟨by by_contra h0; push Not at h0; exact hnot_p6_all2b hp6' hq6 hW4 hV3' (fun x hx => by have := h0 x hx; omega),
              by by_contra h0; push Not at h0; exact hnot_p67_b3c2 (by omega) hq7 hW4 hV3'
                   (fun x hx => by have := h0.1 x hx; omega) (fun y hy => by have := h0.2 y hy; omega)⟩
    have hnf6c : p = 6 → W₁ = 3 → V₁ = 4 → (∃ y ∈ Lc, 3 ≤ y) ∧ ((∃ y ∈ Lc, 4 ≤ y) ∨ (∃ x ∈ Lb, 3 ≤ x)) := by
      intro hp6' hW3' hV4
      have hq6 : q ≤ 6 := by clear * - hqp hp6'; omega
      refine ⟨by by_contra h0; push Not at h0; exact hnot_p6_all2c hp6' hq6 hW3' hV4 (fun y hy => by have := h0 y hy; omega),
              by by_contra h0; push Not at h0; exact hnot_p67_c3b2 (by omega) hq7 hW3' hV4
                   (fun y hy => by have := h0.1 y hy; omega) (fun x hx => by have := h0.2 x hx; omega)⟩
    have hnf7b : p = 7 → W₁ = 4 → V₁ = 3 → (∃ x ∈ Lb, 4 ≤ x) ∨ (∃ y ∈ Lc, 3 ≤ y) := by
      intro hp7' hW4 hV3'
      by_contra h0; push Not at h0
      exact hnot_p67_b3c2 (by omega) hq7 hW4 hV3'
        (fun x hx => by have := h0.1 x hx; omega) (fun y hy => by have := h0.2 y hy; omega)
    have hnf7c : p = 7 → W₁ = 3 → V₁ = 4 → (∃ y ∈ Lc, 4 ≤ y) ∨ (∃ x ∈ Lb, 3 ≤ x) := by
      intro hp7' hW3' hV4
      by_contra h0; push Not at h0
      exact hnot_p67_c3b2 (by omega) hq7 hW3' hV4
        (fun y hy => by have := h0.1 y hy; omega) (fun x hx => by have := h0.2 x hx; omega)
    exact h1_r2_sbc1_keep_lo_ge6 hp6 hq4 hsA2 hd_eq hW3 hV3 hWV7 hWV8 hW21 hV21 hr_le1
      hc_ub hnf6b hnf6c hnf7b hnf7c hsb hsc hb2 hc2 hble hcle hp_b hp_c hcard hbsum hcsum
  · have hp5' : p = 5 := by omega
    subst hp5'
    have hq5 : q ≤ 5 := by omega
    have hkb_c := s3a_gcMinK_ceil_ge2 hsb hb2 hW3 hp_b
    have hkc_c := s3a_gcMinK_ceil_ge2 hsc hc2 hV3 hp_c
    have hsum_lt_4len : ∀ {M : List ℕ}, (∀ x ∈ M, x ≤ 4) → (∃ x ∈ M, x < 4) → M.sum + 1 ≤ 4 * M.length := by
      intro M hM hlt
      induction M with
      | nil => rcases hlt with ⟨x, hx, _⟩; simp at hx
      | cons a tl ih =>
        have ha := hM a List.mem_cons_self
        have htl_u := s3a_sum_le_mul_len (fun z hz => hM z (List.mem_cons_of_mem _ hz))
        simp only [List.length_cons, List.sum_cons, mul_add, mul_one]
        rcases hlt with ⟨x, hx, hxlt⟩
        rcases List.mem_cons.mp hx with rfl | hxtl
        · omega
        · have := ih (fun z hz => hM z (List.mem_cons_of_mem _ hz)) ⟨x, hxtl, hxlt⟩; omega
    by_cases h44 : W₁ = 4 ∧ V₁ = 4
    · rcases h44 with ⟨rfl, rfl⟩
      have hkb1 : gcMinK Lb 4 5 ≤ 1 := s3a_ceil_le hsb hb2 (by decide) hp_b
      have hkc1 : gcMinK Lc 4 5 ≤ 1 := s3a_ceil_le hsc hc2 (by decide) hp_c
      refine ⟨by omega, fun heq => ?_⟩
      have hE1 : 1 ≤ (Lb.sum - 2 * Lb.length) + (Lc.sum - 2 * Lc.length) := by
        rcases hc_ub with hc2' | ⟨hc1, hWV⟩
        · clear * - hE hW21 hV21 hsA2 hc2'; omega
        · clear * - hE hW21 hV21 hsA2 hc1 hWV; omega
      have h3ex : (∃ x ∈ Lb, 3 ≤ x) ∨ (∃ y ∈ Lc, 3 ≤ y) := by
        by_contra h0; push Not at h0
        have hb_eq : Lb.sum = 2 * Lb.length := by
          have := s3a_sum_le_mul_len (U := 2) (fun x hx => by have := h0.1 x hx; omega); omega
        have hc_eq : Lc.sum = 2 * Lc.length := by
          have := s3a_sum_le_mul_len (U := 2) (fun y hy => by have := h0.2 y hy; omega); omega
        omega
      rcases h3ex with ⟨x, hx, hx3⟩ | ⟨y, hy, hy3⟩
      · left; have := s3a_maxSum_one_ge_of_mem hsb hx; rw [show gcMinK Lb 4 5 = 1 by omega]; omega
      · right; have := s3a_maxSum_one_ge_of_mem hsc hy; rw [show gcMinK Lc 4 5 = 1 by omega]; omega
    · by_cases h53 : W₁ = 5 ∧ V₁ = 3
      · rcases h53 with ⟨rfl, rfl⟩
        have hkb1 : gcMinK Lb 5 5 ≤ 1 := s3a_ceil_le hsb hb2 (by decide) hp_b
        have h3c : ∃ y ∈ Lc, 3 ≤ y := by
          by_contra h0; push Not at h0
          have hLc_eq : Lc.sum = 2 * Lc.length := by
            have := s3a_sum_le_mul_len (U := 2) (fun y hy => by have := h0 y hy; omega); omega
          have hV23' : V₂ = 3 := by omega
          have hc_le2 : c_leaf ≤ 2 := by
            have hne : Lc ≠ [] := by intro h; simp [h] at hc_ne
            rcases List.exists_mem_of_ne_nil Lc hne with ⟨y, hy⟩
            have := hc_min y hy; have := h0 y hy; omega
          rcases hmove_type with ⟨hc1, _, _, _, hrB, hrC⟩ | ⟨_, _, _, _, hrB, hrC⟩ | ⟨_, _, _, _, hrB, hrC⟩
          · clear * - hd_eq hcsum hLc_eq hcard hb_ne hq4 hq5 hsA2 hV23' hc1 hrB hrC; omega
          · clear * - hd_eq hcsum hLc_eq hcard hb_ne hq4 hq5 hsA2 hV23' hc_le2 hrB hrC; omega
          · clear * - hd_eq hcsum hLc_eq hcard hb_ne hq4 hq5 hsA2 hV23' hc_le2 hrB hrC; omega
        rcases h3c with ⟨y, hy, hy3⟩
        have hkc1 : gcMinK Lc 3 5 ≤ 1 := s3a_gcMinK_le_one_of_mem hsc (by omega) hy (by omega)
        refine ⟨by omega, fun heq => ?_⟩
        left; exact hkb_c.2 (by simp; omega) (Or.inr ⟨by decide, by decide⟩)
      · by_cases h35 : W₁ = 3 ∧ V₁ = 5
        · rcases h35 with ⟨rfl, rfl⟩
          have hkc1 : gcMinK Lc 5 5 ≤ 1 := s3a_ceil_le hsc hc2 (by decide) hp_c
          have h3b : ∃ x ∈ Lb, 3 ≤ x := by
            by_contra h0; push Not at h0
            have hLb_eq : Lb.sum = 2 * Lb.length := by
              have := s3a_sum_le_mul_len (U := 2) (fun x hx => by have := h0 x hx; omega); omega
            have hW23' : W₂ = 3 := by omega
            clear * - hd_eq hbsum hLb_eq hcard hc_ne hq4 hq5 hsA2 hW23' hr_le1; omega
          rcases h3b with ⟨x, hx, hx3⟩
          have hkb1 : gcMinK Lb 3 5 ≤ 1 := s3a_gcMinK_le_one_of_mem hsb (by omega) hx (by omega)
          refine ⟨by omega, fun heq => ?_⟩
          right; exact hkc_c.2 (by simp; omega) (Or.inr ⟨by decide, by decide⟩)
        · have h7 : W₁ + V₁ = 7 := by omega
          have hE4 : 4 ≤ (Lb.sum - 2 * Lb.length) + (Lc.sum - 2 * Lc.length) := by
            rcases hc_ub with hc2' | ⟨hc1, hWV⟩
            · clear * - hE h7 hW21 hV21 hsA2 hW3 hV3 hc2'; omega
            · clear * - hE h7 hW21 hV21 hsA2 hW3 hV3 hc1 hWV; omega
          by_cases h43 : W₁ = 4 ∧ V₁ = 3
          · rcases h43 with ⟨rfl, rfl⟩
            have hkb1 : gcMinK Lb 4 5 ≤ 1 := s3a_ceil_le hsb hb2 (by decide) hp_b
            have h3c : ∃ y ∈ Lc, 3 ≤ y := by
              by_contra h0; push Not at h0
              have hLc_eq : Lc.sum = 2 * Lc.length := by
                have := s3a_sum_le_mul_len (U := 2) (fun y hy => by have := h0 y hy; omega); omega
              have hLb_ub := hsum_lt_4len hble hnot_all_b
              rcases hc_ub with hc2' | ⟨hc1, _⟩
              · clear * - hcard hLb_ub hLc_eq hE4 hd_eq hcsum hW21 hV21 hr_le1 hsA2 hq4 hq5 hc2'; omega
              · clear * - hcard hLb_ub hLc_eq hE4 hd_eq hcsum hW21 hV21 hr_le1 hsA2 hq4 hq5 hc1; omega
            rcases h3c with ⟨y, hy, hy3⟩
            have hkc1 : gcMinK Lc 3 5 ≤ 1 := s3a_gcMinK_le_one_of_mem hsc (by omega) hy (by omega)
            refine ⟨by omega, fun heq => ?_⟩
            have h3b : ∃ x ∈ Lb, 3 ≤ x := by
              by_contra h0; push Not at h0
              have hLb_eq : Lb.sum = 2 * Lb.length := by
                have := s3a_sum_le_mul_len (U := 2) (fun x hx => by have := h0 x hx; omega); omega
              have hLc_ub := s3a_sum_le_mul_len hcle
              clear * - hE4 hLb_eq hLc_ub hcard hb_ne hq5; omega
            rcases h3b with ⟨x, hx, hx3⟩
            left; have := s3a_maxSum_one_ge_of_mem hsb hx; rw [show gcMinK Lb 4 5 = 1 by omega]; omega
          · have h34 : W₁ = 3 ∧ V₁ = 4 := by omega
            rcases h34 with ⟨rfl, rfl⟩
            have hkc1 : gcMinK Lc 4 5 ≤ 1 := s3a_ceil_le hsc hc2 (by decide) hp_c
            have h3b : ∃ x ∈ Lb, 3 ≤ x := by
              by_contra h0; push Not at h0
              have hLb_eq : Lb.sum = 2 * Lb.length := by
                have := s3a_sum_le_mul_len (U := 2) (fun x hx => by have := h0 x hx; omega); omega
              have hLc_ub := hsum_lt_4len hcle hnot_all_c
              clear * - hcard hLc_ub hLb_eq hE4 hd_eq hbsum hW21 hr_le1 hsA2 hq4 hq5; omega
            rcases h3b with ⟨x, hx, hx3⟩
            have hkb1 : gcMinK Lb 3 5 ≤ 1 := s3a_gcMinK_le_one_of_mem hsb (by omega) hx (by omega)
            refine ⟨by omega, fun heq => ?_⟩
            have h3c : ∃ y ∈ Lc, 3 ≤ y := by
              by_contra h0; push Not at h0
              have hLc_eq : Lc.sum = 2 * Lc.length := by
                have := s3a_sum_le_mul_len (U := 2) (fun y hy => by have := h0 y hy; omega); omega
              have hLb_ub := s3a_sum_le_mul_len hble
              clear * - hE4 hLc_eq hLb_ub hcard hc_ne hq5; omega
            rcases h3c with ⟨y, hy, hy3⟩
            right; have := s3a_maxSum_one_ge_of_mem hsc hy; rw [show gcMinK Lc 4 5 = 1 by omega]; omega

/-- Helper: dual sum bound for `h1_r2_sbc1_keep_hi_p`. -/
private lemma s3a_hi_p_sum
    {p q W₁ W₂ V₁ V₂ w₂ v₂ c_leaf rB rC tb tc : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hp5 : 5 ≤ p)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (hV23 : 3 ≤ V₂)
    (hmove_type : (c_leaf = 1 ∧ W₂ = V₂ ∧ w₂ = W₂ - 1 ∧ v₂ = V₂ - 2 ∧ rB = 0 ∧ rC = 0) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 0 ∧ rC = 1) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 1 ∧ rC = 0))
    (hq_case : q ≤ 5 ∨ ((q = 6 ∨ q = 7) ∧ W₁ + V₁ = 7))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (htb_eq : tb = q + w₂ - W₂ - rB) (htc_eq : tc = q + v₂ - V₂ - rC)
    (htb_ub : tb ≤ Lb.sum + (W₁ - 1)) (htc_ub : tc ≤ Lc.sum + (V₁ - 1)) :
    gcMinK Lb W₁ tb + gcMinK Lc V₁ tc ≤ Lb.length + Lc.length - (p - 3) := by
  have hrb_le : gcMinK Lb W₁ tb ≤ (tb - (W₁ - 1) + 1) / 2 := s3a_ceil_le hsb hb2 hW3 htb_ub
  have hrc_le : gcMinK Lc V₁ tc ≤ (tc - (V₁ - 1) + 1) / 2 := s3a_ceil_le hsc hc2 hV3 htc_ub
  by_cases hq4' : q = 4
  · rcases hmove_type with ⟨_, _, hw, hv, hrB, hrC⟩ | ⟨hc2, hc2', hw, hv, hrB, hrC⟩ | ⟨hc2, hc2', hw, hv, hrB, hrC⟩
    · have hrc0 : gcMinK Lc V₁ tc = 0 := gcMinK_eq_zero_of_le (by clear * - htc_eq hq4' hv hrC hV23 hV3; omega)
      clear * - hcard hrb_le hrc0 htb_eq hq4' hw hrB hrC hW3 hW23 hp5; omega
    · rw [gcMinK_eq_zero_of_le (by clear * - htb_eq hq4' hw hc2 hc2' hrB hW21 hW3; omega),
          gcMinK_eq_zero_of_le (by clear * - htc_eq hq4' hv hrC hV23 hV3; omega)]
      clear * - hcard hq4' hrB hrC hp5; omega
    · rw [gcMinK_eq_zero_of_le (by clear * - htb_eq hq4' hw hc2 hc2' hrB hW21 hW3; omega),
          gcMinK_eq_zero_of_le (by clear * - htc_eq hq4' hv hrC hV23 hV3; omega)]
      clear * - hcard hq4' hrB hrC hp5; omega
  · by_cases hq5' : q = 5
    · rcases hmove_type with ⟨_, _, hw, hv, hrB, hrC⟩ | ⟨hc2, hc2', hw, hv, hrB, hrC⟩ | ⟨hc2, hc2', hw, hv, hrB, hrC⟩
      · clear * - hcard hrb_le hrc_le htb_eq htc_eq hq5' hw hv hrB hrC hW3 hV3 hWV7 hW23 hV23 hp5; omega
      · clear * - hcard hrb_le hrc_le htb_eq htc_eq hq5' hw hv hc2 hc2' hrB hrC hW3 hV3 hW21 hV23 hp5; omega
      · clear * - hcard hrb_le hrc_le htb_eq htc_eq hq5' hw hv hc2 hc2' hrB hrC hW3 hV3 hW21 hV23 hp5; omega
    · have hq67 : q = 6 ∨ q = 7 := hq_case.elim (fun h => by clear * - h hq4 hq4' hq5'; omega) (fun h => h.1)
      have h7 : W₁ + V₁ = 7 := hq_case.elim (fun h => by clear * - h hq4 hq4' hq5'; omega) (fun h => h.2)
      rcases hmove_type with ⟨_, _, hw, hv, hrB, hrC⟩ | ⟨hc2, hc2', hw, hv, hrB, hrC⟩ | ⟨hc2, hc2', hw, hv, hrB, hrC⟩
      · clear * - hcard hrb_le hrc_le htb_eq htc_eq hq67 h7 hw hv hrB hrC hW3 hV3 hW23 hV23 hp5; omega
      · clear * - hcard hrb_le hrc_le htb_eq htc_eq hq67 h7 hw hv hc2 hc2' hrB hrC hW3 hV3 hW21 hV23 hp5; omega
      · clear * - hcard hrb_le hrc_le htb_eq htc_eq hq67 h7 hw hv hc2 hc2' hrB hrC hW3 hV3 hW21 hV23 hp5; omega

/-- Helper: strict dual inequality for `h1_r2_sbc1_keep_hi_p`. -/
private lemma s3a_hi_p_strict
    {p q W₁ W₂ V₁ V₂ w₂ v₂ c_leaf rB rC tb tc : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hp5 : 5 ≤ p)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hmove_type : (c_leaf = 1 ∧ W₂ = V₂ ∧ w₂ = W₂ - 1 ∧ v₂ = V₂ - 2 ∧ rB = 0 ∧ rC = 0) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 0 ∧ rC = 1) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 1 ∧ rC = 0))
    (hq_case : q ≤ 5 ∨ ((q = 6 ∨ q = 7) ∧ W₁ + V₁ = 7))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (htb_eq : tb = q + w₂ - W₂ - rB) (htc_eq : tc = q + v₂ - V₂ - rC)
    (htb_ub : tb ≤ Lb.sum + (W₁ - 1)) (htc_ub : tc ≤ Lc.sum + (V₁ - 1))
    (heq : gcMinK Lb W₁ tb + gcMinK Lc V₁ tc = Lb.length + Lc.length - (p - 3)) :
    tb < maxSum Lb (gcMinK Lb W₁ tb) + (W₁ - 1) ∨
    tc < maxSum Lc (gcMinK Lc V₁ tc) + (V₁ - 1) := by
  have hrb_c := s3a_gcMinK_ceil_ge2 hsb hb2 hW3 htb_ub
  have hrc_c := s3a_gcMinK_ceil_ge2 hsc hc2 hV3 htc_ub
  have hrb_le : gcMinK Lb W₁ tb ≤ (tb - (W₁ - 1) + 1) / 2 := s3a_ceil_le hsb hb2 hW3 htb_ub
  have hrc_le : gcMinK Lc V₁ tc ≤ (tc - (V₁ - 1) + 1) / 2 := s3a_ceil_le hsc hc2 hV3 htc_ub
  by_cases hq4' : q = 4
  · rcases hmove_type with ⟨_, _, hw, hv, hrB, hrC⟩ | ⟨hc2, hc2', hw, hv, hrB, hrC⟩ | ⟨hc2, hc2', hw, hv, hrB, hrC⟩
    · have hrc0 : gcMinK Lc V₁ tc = 0 := gcMinK_eq_zero_of_le (by clear * - htc_eq hq4' hv hrC hV23 hV3; omega)
      by_cases hW4 : 4 ≤ W₁
      · have hrb0 := gcMinK_eq_zero_of_le (L := Lb) (W := W₁) (t := tb) (by clear * - htb_eq hq4' hw hrB hW4 hW23; omega)
        clear * - heq hrb0 hrc0 hcard hq4' hrB hrC hp5; omega
      · left
        have hrb1 : gcMinK Lb W₁ tb = 1 := by clear * - heq hrc0 hcard hq4' hrB hrC hp5; omega
        have hms := maxSum_ge_two_mul hb2 (gcMinK_spec htb_ub).1
        rw [hrb1] at hms ⊢; clear * - hms htb_eq hq4' hw hrB hW3 hW4 hW23; omega
    · right; rw [gcMinK_eq_zero_of_le (by clear * - htc_eq hq4' hv hrC hV23 hV3; omega)]
      simp only [maxSum, Nat.sub_zero, List.drop_length, List.sum_nil]
      clear * - htc_eq hq4' hv hrC hV23 hV3; omega
    · left; rw [gcMinK_eq_zero_of_le (by clear * - htb_eq hq4' hw hc2 hc2' hrB hW21 hW3; omega)]
      simp only [maxSum, Nat.sub_zero, List.drop_length, List.sum_nil]
      clear * - htb_eq hq4' hw hc2 hc2' hrB hW21 hW3 hW23; omega
  · by_cases hq5' : q = 5
    · rcases hmove_type with ⟨_, _, hw, hv, hrB, hrC⟩ | ⟨hc2_l, hc2', hw, hv, hrB, hrC⟩ | ⟨hc2_l, hc2', hw, hv, hrB, hrC⟩
      · by_cases hW4 : 4 ≤ W₁
        · by_cases hV4 : 4 ≤ V₁
          · have hrc0 : gcMinK Lc V₁ tc = 0 := gcMinK_eq_zero_of_le (by clear * - htc_eq hq5' hv hrC hV23 hV4; omega)
            clear * - heq hrb_le hrc0 hcard htb_eq hq5' hw hrB hrC hW4 hW23 hp5; omega
          · right
            have hrc1 : gcMinK Lc V₁ tc = 1 := by
              clear * - heq hrb_le hrc_le hcard htb_eq htc_eq hq5' hw hv hrB hrC hW4 hV3 hV4 hW23 hV23 hp5; omega
            have hms := maxSum_ge_two_mul hc2 (gcMinK_spec htc_ub).1
            rw [hrc1] at hms ⊢; clear * - hms htc_eq hq5' hv hrC hV3 hV4 hV23; omega
        · have hrc0 : gcMinK Lc V₁ tc = 0 := gcMinK_eq_zero_of_le (by clear * - htc_eq hq5' hv hrC hV23 hV3 hW4 hWV7; omega)
          clear * - heq hrb_le hrc0 hcard htb_eq hq5' hw hrB hrC hW3 hW4 hW23 hp5; omega
      · have hrc0 : gcMinK Lc V₁ tc = 0 := gcMinK_eq_zero_of_le (by clear * - htc_eq hq5' hv hrC hV23 hV3; omega)
        by_cases hW5 : 5 ≤ W₁
        · have hrb0 := gcMinK_eq_zero_of_le (L := Lb) (W := W₁) (t := tb) (by clear * - htb_eq hq5' hw hc2_l hc2' hrB hW5 hW23; omega)
          clear * - heq hrb0 hrc0 hcard hq5' hrB hrC hp5; omega
        · left
          have hrb1 : gcMinK Lb W₁ tb = 1 := by clear * - heq hrc0 hcard hq5' hrB hrC hp5; omega
          have hms := maxSum_ge_two_mul hb2 (gcMinK_spec htb_ub).1
          rw [hrb1] at hms ⊢; clear * - hms htb_eq hq5' hw hc2_l hc2' hrB hW3 hW5 hW21 hW23; omega
      · have hrb0 : gcMinK Lb W₁ tb = 0 := gcMinK_eq_zero_of_le (by clear * - htb_eq hq5' hw hc2_l hc2' hrB hW21 hW3; omega)
        by_cases hV4 : 4 ≤ V₁
        · have hrc0 := gcMinK_eq_zero_of_le (L := Lc) (W := V₁) (t := tc) (by clear * - htc_eq hq5' hv hrC hV4 hV23; omega)
          clear * - heq hrb0 hrc0 hcard hq5' hrB hrC hp5; omega
        · right
          have hrc1 : gcMinK Lc V₁ tc = 1 := by clear * - heq hrb0 hcard hq5' hrB hrC hp5; omega
          have hms := maxSum_ge_two_mul hc2 (gcMinK_spec htc_ub).1
          rw [hrc1] at hms ⊢; clear * - hms htc_eq hq5' hv hrC hV3 hV4 hV23; omega
    · have hq67 : q = 6 ∨ q = 7 := hq_case.elim (fun h => by clear * - h hq4 hq4' hq5'; omega) (fun h => h.1)
      have h7 : W₁ + V₁ = 7 := hq_case.elim (fun h => by clear * - h hq4 hq4' hq5'; omega) (fun h => h.2)
      rcases hq67 with hq6' | hq7'
      · rcases hmove_type with ⟨_, _, hw, hv, hrB, hrC⟩ | ⟨hc2, hc2', hw, hv, hrB, hrC⟩ | ⟨hc2, hc2', hw, hv, hrB, hrC⟩
        · by_cases hW4 : W₁ = 4
          · clear * - heq hrb_le hrc_le hcard htb_eq htc_eq hq6' h7 hW4 hw hv hrB hrC hW3 hV3 hW23 hV23 hp5; omega
          · left
            have hntb : ¬ (tb ≤ W₁ - 1) := by clear * - htb_eq hq6' hw hrB hW3 hW4 h7 hV3 hW23; omega
            exact hrb_c.2 (by rw [if_neg hntb]; clear * - heq hrb_le hrc_le hcard htb_eq htc_eq hq6' h7 hW4 hw hv hrB hrC hW3 hV3 hW23 hV23 hp5; omega)
              (Or.inr ⟨by clear * - hntb hW3; omega, by clear * - htb_eq hq6' hw hrB hW3 hW4 h7 hV3 hW23; omega⟩)
        · right
          have hntc : ¬ (tc ≤ V₁ - 1) := by
            by_contra hle
            have hrc0 := gcMinK_eq_zero_of_le (L := Lc) (W := V₁) (t := tc) hle
            clear * - heq hrb_le hrc0 hcard htb_eq hq6' h7 hw hc2 hc2' hrB hrC hW3 hV3 hW21 hW23 hp5; omega
          exact hrc_c.2 (by rw [if_neg hntc]; clear * - heq hrb_le hrc_le hcard htb_eq htc_eq hq6' h7 hw hv hc2 hc2' hrB hrC hW3 hV3 hW21 hV23 hp5; omega)
            (Or.inr ⟨by clear * - hntc hV3; omega, by clear * - hntc htc_eq hq6' h7 hv hc2 hc2' hrC hW3 hV3 hW21 hV23; omega⟩)
        · left
          have hntb : ¬ (tb ≤ W₁ - 1) := by
            by_contra hle
            have hrb0 := gcMinK_eq_zero_of_le (L := Lb) (W := W₁) (t := tb) hle
            clear * - heq hrb0 hrc_le hcard htc_eq hq6' h7 hv hc2 hc2' hrB hrC hW3 hV3 hW21 hV23 hp5; omega
          exact hrb_c.2 (by rw [if_neg hntb]; clear * - heq hrb_le hrc_le hcard htb_eq htc_eq hq6' h7 hw hv hc2 hc2' hrB hrC hW3 hV3 hW21 hV23 hp5; omega)
            (Or.inr ⟨by clear * - hntb hW3; omega, by clear * - hntb htb_eq hq6' h7 hw hc2 hc2' hrB hW3 hV3 hW21 hW23; omega⟩)
      · rcases hmove_type with ⟨_, _, hw, hv, hrB, hrC⟩ | ⟨hc2, hc2', hw, hv, hrB, hrC⟩ | ⟨hc2, hc2', hw, hv, hrB, hrC⟩
        · by_cases hW4 : W₁ = 4
          · left
            have hntb : ¬ (tb ≤ W₁ - 1) := by clear * - htb_eq hq7' hw hrB hW4 hW23; omega
            exact hrb_c.2 (by rw [if_neg hntb]; clear * - heq hrb_le hrc_le hcard htb_eq htc_eq hq7' h7 hW4 hw hv hrB hrC hW3 hV3 hW23 hV23 hp5; omega)
              (Or.inr ⟨by clear * - hntb hW3; omega, by clear * - htb_eq hq7' hw hrB hW4 hW23; omega⟩)
          · clear * - heq hrb_le hrc_le hcard htb_eq htc_eq hq7' h7 hW4 hw hv hrB hrC hW3 hV3 hW23 hV23 hp5; omega
        · left
          have hntb : ¬ (tb ≤ W₁ - 1) := by clear * - htb_eq hq7' hw hc2 hc2' hrB hW21 h7 hV3; omega
          exact hrb_c.2 (by rw [if_neg hntb]; clear * - heq hrb_le hrc_le hcard htb_eq htc_eq hq7' h7 hw hv hc2 hc2' hrB hrC hW3 hV3 hW21 hV23 hp5; omega)
            (Or.inr ⟨by clear * - hntb hW3; omega, by clear * - htb_eq hq7' hw hc2 hc2' hrB hW21 h7 hV3; omega⟩)
        · right
          have hntc : ¬ (tc ≤ V₁ - 1) := by clear * - htc_eq hq7' hv hc2 hc2' hrC hW21 h7 hV3 hV23 hV21; omega
          exact hrc_c.2 (by rw [if_neg hntc]; clear * - heq hrb_le hrc_le hcard htb_eq htc_eq hq7' h7 hw hv hc2 hc2' hrB hrC hW3 hV3 hW21 hV23 hV21 hp5; omega)
            (Or.inr ⟨by clear * - hntc hV3; omega, by clear * - htc_eq hq7' hv hc2 hc2' hrC hW21 h7 hV3 hV23 hV21; omega⟩)

/-- Helper: `hi` + `hright_ok` at `f₀ = p` when `W₁ + V₁ ∈ {7, 8}` and `q ≤ 7`. -/
private lemma h1_r2_sbc1_keep_hi_p
    {d p q sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf s₂ rB rC : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp5 : 5 ≤ p) (_hsA2 : 2 ≤ sA) (hs₂_le : s₂ ≤ sA)
    (hd_eq : p + q + 2 + sA = d)
    (hw₂_eq : w₂ = v₂ + c_leaf) (hs₂_eq : 2 + s₂ = w₂)
    (_hw₂_lt : w₂ < W₂) (_hv₂1 : 1 ≤ v₂) (_hv₂_lt : v₂ < V₂)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁) (hWV8 : W₁ + V₁ ≤ 8)
    (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hr_le1 : rB + rC ≤ 1)
    (hmove_type : (c_leaf = 1 ∧ W₂ = V₂ ∧ w₂ = W₂ - 1 ∧ v₂ = V₂ - 2 ∧ rB = 0 ∧ rC = 0) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 0 ∧ rC = 1) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 1 ∧ rC = 0))
    (hq_case : q ≤ 5 ∨ ((q = 6 ∨ q = 7) ∧ W₁ + V₁ = 7))
    (hno_r1_44 : rB + rC = 1 → q = 4 → W₁ = 4 → V₁ = 4 → rC = 1 → V₂ = 3)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d) :
    let d_hi := min (p + (sA - s₂)) (min (Lb.sum + (W₁ - 1)) (Lc.sum + (V₁ - 1)))
    p ≤ d_hi ∧
    p - 3 ≤ gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi ∧
    (gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi = p - 3 →
      minSum Lb (gcMaxK Lb W₁ d_hi) + 1 < d_hi ∨
      minSum Lc (gcMaxK Lc V₁ d_hi) + 1 < d_hi ∨
      (p < d_hi ∧ p - 3 ≤ gcMaxK Lb W₁ (d_hi - 1) + gcMaxK Lc V₁ (d_hi - 1))) := by
  intro d_hi
  have hd_eq_ps : d_hi = p + (sA - s₂) := by
    have h1 : p + (sA - s₂) ≤ Lb.sum + (W₁ - 1) := by
      rcases hmove_type with ⟨_, _, hw, _, hrB, _⟩ | ⟨hc2', _, hw, _, hrB, _⟩ | ⟨hc2', _, hw, _, hrB, _⟩
      · clear * - hd_eq hs₂_le hs₂_eq hbsum hq4 hW21 hW3 hV3 hWV8 hw hrB; omega
      · clear * - hd_eq hs₂_le hs₂_eq hbsum hq4 hW21 hW3 hV3 hWV8 hc2' hw hrB; omega
      · clear * - hd_eq hs₂_le hs₂_eq hbsum hq4 hW21 hW3 hV3 hWV8 hc2' hw hrB; omega
    have h2 : p + (sA - s₂) ≤ Lc.sum + (V₁ - 1) := by
      rcases hmove_type with ⟨hc1, hWV, hw, hv, _, hrC⟩ | ⟨hc2, hc2', hw, hv, hrB, hrC⟩ | ⟨hc2, hc2', hw, hv, _, hrC⟩
      · clear * - hd_eq hs₂_le hs₂_eq hw₂_eq hcsum hq4 hV21 hW3 hV3 hWV8 hc1 hWV hw hv hrC; omega
      · by_cases h44 : q = 4 ∧ W₁ = 4 ∧ V₁ = 4
        · have hV23' : V₂ = 3 := hno_r1_44 (by clear * - hrB hrC; omega) h44.1 h44.2.1 h44.2.2 hrC
          clear * - hd_eq hs₂_le hs₂_eq hw₂_eq hcsum hq4 hV23' hc2 hc2' hw hv hrC; omega
        · have hW24 : 4 ≤ W₂ := by clear * - hc2 hc2'; omega
          have hV2_ub : V₂ ≤ q - 1 := by clear * - h44 hq4 hW24 hW21 hV21 hW3 hV3 hWV8; omega
          clear * - hd_eq hs₂_le hs₂_eq hw₂_eq hcsum hV2_ub hc2 hc2' hw hv hrC hq4; omega
      · have hW24 : 4 ≤ W₂ := by clear * - hc2 hc2'; omega
        have hV24 : V₂ ≤ 4 := by clear * - hW24 hW21 hV21 hW3 hV3 hWV8; omega
        clear * - hd_eq hs₂_le hs₂_eq hw₂_eq hcsum hq4 hV24 hc2 hc2' hw hv hrC; omega
    exact min_eq_left (le_min h1 h2)
  have hd_hi_lo : p ≤ d_hi := by clear * - hd_eq_ps; omega
  have hd_hi_b : d_hi ≤ Lb.sum + (W₁ - 1) := le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have hd_hi_c : d_hi ≤ Lc.sum + (V₁ - 1) := le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  set tb := Lb.sum + W₁ - d_hi
  set tc := Lc.sum + V₁ - d_hi
  have htb_eq : tb = q + w₂ - W₂ - rB := by clear * - hd_eq_ps hd_eq hs₂_le hs₂_eq hbsum; omega
  have htc_eq : tc = q + v₂ - V₂ - rC := by clear * - hd_eq_ps hd_eq hs₂_le hs₂_eq hw₂_eq hcsum; omega
  have htb_ub : tb ≤ Lb.sum + (W₁ - 1) := by clear * - hd_hi_lo hp5 hW3; omega
  have htc_ub : tc ≤ Lc.sum + (V₁ - 1) := by clear * - hd_hi_lo hp5 hV3; omega
  exact ⟨hd_hi_lo, s3a_hi_of_dual_ge2 hW3 hV3 (by clear * - hd_hi_lo hp5; omega) hd_hi_b hd_hi_c
    (by clear * - hcard hp5 hq4 hr_le1; omega)
    (s3a_hi_p_sum hq4 hp5 hW3 hV3 hWV7 hW23 hW21 hV23 hmove_type hq_case
      hsb hsc hb2 hc2 hcard htb_eq htc_eq htb_ub htc_ub)
    (fun heq => s3a_hi_p_strict hq4 hp5 hW3 hV3 hWV7 hW23 hW21 hV23 hV21 hmove_type hq_case
      hsb hsc hb2 hc2 hcard htb_eq htc_eq htb_ub htc_ub heq)⟩

/-- Master Branch A GC theorem: unifies `S1_M1_GC`, `S2_M3` (GC), `S3_M2` (GC) for ALL `d ≥ 12`. -/
private lemma h1_r2_sbc1_keep_gc
    {d p q sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf s₂ rB rC : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (hsA2 : 2 ≤ sA) (hs₂_le : s₂ ≤ sA)
    (hd_eq : p + q + 2 + sA = d)
    (hw₂_eq : w₂ = v₂ + c_leaf) (hs₂_eq : 2 + s₂ = w₂)
    (hw₂_lt : w₂ < W₂) (hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < V₂) (hc_pos : 1 ≤ c_leaf)
    (hwv₁' : 3 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hr_le1 : rB + rC ≤ 1)
    (hmove_type : (c_leaf = 1 ∧ W₂ = V₂ ∧ w₂ = W₂ - 1 ∧ v₂ = V₂ - 2 ∧ rB = 0 ∧ rC = 0) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 0 ∧ rC = 1) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 1 ∧ rC = 0))
    (hno_r1_44 : rB + rC = 1 → q = 4 → W₁ = 4 → V₁ = 4 → rC = 1 → V₂ = 3)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hc_min : ∀ y ∈ Lc, c_leaf ≤ y)
    (hnot_all_b : ∃ x ∈ Lb, x < W₁) (hnot_all_c : ∃ y ∈ Lc, y < V₁)
    (hsp2 : (∃ x ∈ Lb, x + 2 ≤ W₁) ∨ (∃ y ∈ Lc, y + 2 ≤ V₁))
    (hb_ne : 1 ≤ Lb.length) (hc_ne : 1 ≤ Lc.length)
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate rB 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (c_leaf ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1)) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hm1_ok : 1 ≤ rB + rC ∨ (W₂ - w₂ = 1 ∧ V₂ - v₂ = 2) ∨ (V₂ - v₂ = 1 ∧ W₂ - w₂ = 2) := by
    rcases hmove_type with ⟨_, _, hw, hv, _, _⟩ | ⟨_, _, _, _, hrB, hrC⟩ | ⟨_, _, _, _, hrB, hrC⟩
    · right; left; clear * - hw hv hW23 hV23; omega
    · left; clear * - hrB hrC; omega
    · left; clear * - hrB hrC; omega
  have hp4 : 4 ≤ p := by clear * - hp5; omega
  have hq3 : 3 ≤ q := by clear * - hq4; omega
  have hw₂1 : 1 ≤ w₂ := by clear * - hs₂_eq; omega
  have hwv₂ : 3 ≤ w₂ + v₂ := by clear * - hs₂_eq hv₂1; omega
  by_cases hpc : W₁ + V₁ ≤ 8 ∧ (q ≤ 5 ∨ (q = 6 ∧ W₁ + V₁ = 7 ∧
      ((W₁ = 4 ∧ ((∀ x ∈ Lb, x ≤ 2) ∨ ((∀ x ∈ Lb, x ≤ 3) ∧ (∀ y ∈ Lc, y ≤ 2)))) ∨
       (V₁ = 4 ∧ ((∀ y ∈ Lc, y ≤ 2) ∨ ((∀ y ∈ Lc, y ≤ 3) ∧ (∀ x ∈ Lb, x ≤ 2)))))) ∨
      (q = 7 ∧ W₁ + V₁ = 7 ∧
      ((W₁ = 4 ∧ (∀ x ∈ Lb, x ≤ 3) ∧ (∀ y ∈ Lc, y ≤ 2)) ∨
       (V₁ = 4 ∧ (∀ y ∈ Lc, y ≤ 3) ∧ (∀ x ∈ Lb, x ≤ 2)))))
  · have hhi_p := h1_r2_sbc1_keep_hi_p hq4 hqp hp5 hsA2 hs₂_le hd_eq hw₂_eq hs₂_eq hw₂_lt hv₂1 hv₂_lt
      hW3 hV3 hWV7 hpc.1 hW23 hW21 hV23 hV21 hr_le1 hmove_type
      (hpc.2.elim Or.inl (fun h => h.elim (fun ⟨h1, h2, _⟩ => Or.inr ⟨Or.inl h1, h2⟩)
        (fun ⟨h1, h2, _⟩ => Or.inr ⟨Or.inr h1, h2⟩))) hno_r1_44 hsb hsc hb2 hc2 hcard hbsum hcsum
    set d_hi := min (p + (sA - s₂)) (min (Lb.sum + (W₁ - 1)) (Lc.sum + (V₁ - 1)))
    have hd_hi_lo : p ≤ d_hi := hhi_p.1
    have hd_hi_sA : d_hi ≤ p + (sA - s₂) := Nat.min_le_left _ _
    have hd_hi_b : d_hi ≤ Lb.sum + (W₁ - 1) := le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
    have hd_hi_c : d_hi ≤ Lc.sum + (V₁ - 1) := le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
    have hlo_p := h1_r2_sbc1_keep_lo_p hq4 hqp hp5 hsA2 hd_eq hW3 hV3 hWV7 hpc.1 hW23 hW21 hV23 hV21
      hr_le1 hmove_type hpc.2 hsb hsc hb2 hc2 hble hcle hc_min hnot_all_b hnot_all_c hb_ne hc_ne
      (le_trans hd_hi_lo hd_hi_b) (le_trans hd_hi_lo hd_hi_c) hcard hbsum hcsum
    exact h1_r2_gc_master_r1 hp4 hq3 hs₂_le hd_eq hw₂_eq hs₂_eq hw₂1 hw₂_lt hv₂1 hv₂_lt
      hc_pos hwv₂ hwv₁' hW3 hV3 hWV7 hsb hsc
      (fun x hx => le_trans (by decide) (hb2 x hx)) (fun y hy => le_trans (by decide) (hc2 y hy))
      hble hcle (maxGapOk_of_ge2_le hb2 hble) (maxGapOk_of_ge2_le hc2 hcle)
      hnot_all_b hnot_all_c hsp2 hcard hbsum hcsum hm1_ok
      hd_hi_lo hd_hi_sA hd_hi_b hd_hi_c hlo_p.1 hhi_p.2.1
      (fun heq => (hlo_p.2 heq).elim Or.inl (fun h => Or.inr (Or.inl h))) hhi_p.2.2
  · have hslack_sum : (w₂ + v₂) + 3 ≤ W₂ + V₂ := by
      clear * - hwv₁' hw₂_lt hv₂_lt; omega
    have hsingle_ok : rB + rC = 1 → 4 ≤ W₁ ∧ v₂ + 2 ≤ V₂ + rC := by
      intro hr1
      rcases hmove_type with ⟨_, _, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, hv, hrB, hrC⟩ | ⟨hc2', hc2W, _, hv, hrB, hrC⟩
      · clear * - hr1 hrB hrC; omega
      · exact ⟨by clear * - hc2' hc2W hW21; omega, by clear * - hv hV23 hrC; omega⟩
      · exact ⟨by clear * - hc2' hc2W hW21; omega, by clear * - hv hV23 hrC; omega⟩
    have hd_eq_q : q + p + 2 + sA = d := by clear * - hd_eq; omega
    have hcard_q : Lb.length + Lc.length + rB + rC = q + p - 6 := by clear * - hcard; omega
    have hp3 : 3 ≤ p := by clear * - hp5; omega
    have hhi := h1_r2_sbc1_keep_hi_q hq4 hqp hp5 hs₂_le hd_eq_q hw₂_eq hs₂_eq hw₂_lt hv₂1 hv₂_lt
      hc_pos hW3 hV3 hWV7 hW23 hW21 hV23 hV21 hr_le1 hslack_sum hsb hsc hb2 hc2 hb_ne hc_ne
      hcard_q hbsum hcsum hsingle_ok
    set d_hi := min (q + (sA - s₂)) (min (Lb.sum + (W₁ - 1)) (Lc.sum + (V₁ - 1)))
    have hd_hi_lo : q ≤ d_hi := hhi.1
    have hd_hi_sA : d_hi ≤ q + (sA - s₂) := Nat.min_le_left _ _
    have hd_hi_b : d_hi ≤ Lb.sum + (W₁ - 1) := le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
    have hd_hi_c : d_hi ≤ Lc.sum + (V₁ - 1) := le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
    have hlo : gcMinK Lb W₁ q + gcMinK Lc V₁ q ≤ q - 3 ∧
        (gcMinK Lb W₁ q + gcMinK Lc V₁ q = q - 3 →
          q < maxSum Lb (gcMinK Lb W₁ q) + (W₁ - 1) ∨
          q < maxSum Lc (gcMinK Lc V₁ q) + (V₁ - 1)) := by
      by_cases h9 : 9 ≤ W₁ + V₁
      · exact h1_r2_sbc1_keep_lo_wv9 hq4 hW3 hV3 h9 hsb hsc hb2 hc2 (le_trans hd_hi_lo hd_hi_b) (le_trans hd_hi_lo hd_hi_c)
      · have h8 : W₁ + V₁ ≤ 8 := by clear * - h9; omega
        have hq6 : 6 ≤ q := by by_contra h; exact hpc ⟨h8, Or.inl (by clear * - h; omega)⟩
        have hc_ub : c_leaf + 2 ≤ W₂ ∨ (c_leaf = 1 ∧ W₂ = V₂) := by
          rcases hmove_type with ⟨hc1, hWV, _, _, _, _⟩ | ⟨_, hc2', _, _, _, _⟩ | ⟨_, hc2', _, _, _, _⟩
          · exact Or.inr ⟨hc1, hWV⟩
          · exact Or.inl hc2'
          · exact Or.inl hc2'
        have hnf6b : q = 6 → W₁ = 4 → V₁ = 3 → (∃ x ∈ Lb, 3 ≤ x) ∧ ((∃ x ∈ Lb, 4 ≤ x) ∨ (∃ y ∈ Lc, 3 ≤ y)) := by
          intro hq6' hW4 hV3'
          refine ⟨by by_contra h0; push Not at h0
                     exact hpc ⟨h8, Or.inr (Or.inl ⟨hq6', by clear * - hW4 hV3'; omega, Or.inl ⟨hW4,
                       Or.inl (fun x hx => by have := h0 x hx; clear * - this; omega)⟩⟩)⟩,
                  by by_contra h0; push Not at h0
                     exact hpc ⟨h8, Or.inr (Or.inl ⟨hq6', by clear * - hW4 hV3'; omega, Or.inl ⟨hW4,
                       Or.inr ⟨fun x hx => by have := h0.1 x hx; clear * - this; omega,
                               fun y hy => by have := h0.2 y hy; clear * - this; omega⟩⟩⟩)⟩⟩
        have hnf6c : q = 6 → W₁ = 3 → V₁ = 4 → (∃ y ∈ Lc, 3 ≤ y) ∧ ((∃ y ∈ Lc, 4 ≤ y) ∨ (∃ x ∈ Lb, 3 ≤ x)) := by
          intro hq6' hW3' hV4
          refine ⟨by by_contra h0; push Not at h0
                     exact hpc ⟨h8, Or.inr (Or.inl ⟨hq6', by clear * - hW3' hV4; omega, Or.inr ⟨hV4,
                       Or.inl (fun y hy => by have := h0 y hy; clear * - this; omega)⟩⟩)⟩,
                  by by_contra h0; push Not at h0
                     exact hpc ⟨h8, Or.inr (Or.inl ⟨hq6', by clear * - hW3' hV4; omega, Or.inr ⟨hV4,
                       Or.inr ⟨fun y hy => by have := h0.1 y hy; clear * - this; omega,
                               fun x hx => by have := h0.2 x hx; clear * - this; omega⟩⟩⟩)⟩⟩
        have hnf7b : q = 7 → W₁ = 4 → V₁ = 3 → (∃ x ∈ Lb, 4 ≤ x) ∨ (∃ y ∈ Lc, 3 ≤ y) := by
          intro hq7' hW4 hV3'
          by_contra h0; push Not at h0
          exact hpc ⟨h8, Or.inr (Or.inr ⟨hq7', by clear * - hW4 hV3'; omega, Or.inl ⟨hW4,
            fun x hx => by have := h0.1 x hx; clear * - this; omega,
            fun y hy => by have := h0.2 y hy; clear * - this; omega⟩⟩)⟩
        have hnf7c : q = 7 → W₁ = 3 → V₁ = 4 → (∃ y ∈ Lc, 4 ≤ y) ∨ (∃ x ∈ Lb, 3 ≤ x) := by
          intro hq7' hW3' hV4
          by_contra h0; push Not at h0
          exact hpc ⟨h8, Or.inr (Or.inr ⟨hq7', by clear * - hW3' hV4; omega, Or.inr ⟨hV4,
            fun y hy => by have := h0.1 y hy; clear * - this; omega,
            fun x hx => by have := h0.2 x hx; clear * - this; omega⟩⟩)⟩
        exact h1_r2_sbc1_keep_lo_ge6 hq6 hp4 hsA2 hd_eq_q hW3 hV3 hWV7 h8 hW21 hV21 hr_le1
          hc_ub hnf6b hnf6c hnf7b hnf7c hsb hsc hb2 hc2 hble hcle (le_trans hd_hi_lo hd_hi_b) (le_trans hd_hi_lo hd_hi_c)
          hcard_q hbsum hcsum
    rcases h1_r2_gc_master_r1 hq4 hp3 hs₂_le hd_eq_q hw₂_eq hs₂_eq hw₂1 hw₂_lt hv₂1 hv₂_lt
      hc_pos hwv₂ hwv₁' hW3 hV3 hWV7 hsb hsc
      (fun x hx => le_trans (by decide) (hb2 x hx)) (fun y hy => le_trans (by decide) (hc2 y hy))
      hble hcle (maxGapOk_of_ge2_le hb2 hble) (maxGapOk_of_ge2_le hc2 hcle)
      hnot_all_b hnot_all_c hsp2 hcard_q hbsum hcsum hm1_ok
      hd_hi_lo hd_hi_sA hd_hi_b hd_hi_c hlo.1 hhi.2.1
      (fun heq => (hlo.2 heq).elim Or.inl (fun h => Or.inr (Or.inl h))) hhi.2.2 with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap q p], hfy, hfz, hxyz, htr⟩

/-- Symmetric mirror of `h1_r2_chain2hub_post_const1_no1` for constant `C` (`mC` copies of `V₁`)
    and general `Lb` (`c_leaf` on `z`). -/
private lemma h1_r2_chain2hub_post_const1_C
    {d f₀ f₁ sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf s₂ rB rC mC d₀ kb v₀ w_lo w_hi : ℕ} {Lb : List ℕ}
    (hf₀3 : 3 ≤ f₀) (hf₁3 : 3 ≤ f₁) (hs₂_le : s₂ ≤ sA)
    (hd_eq : f₀ + f₁ + 2 + sA = d)
    (hw₂_eq : w₂ = v₂ + c_leaf) (hs₂_eq : 2 + s₂ = w₂)
    (hw₂_lt : w₂ < W₂) (hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < V₂)
    (hc_pos : 1 ≤ c_leaf) (hwv₁' : 3 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁)
    (hsb : Lb.Pairwise (· ≤ ·)) (hb1 : ∀ x ∈ Lb, 1 ≤ x)
    (hcard : Lb.length + mC + rB + rC = f₀ + f₁ - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : mC * V₁ + V₁ + V₂ + c_leaf + rC = d)
    (hd₀_lo : f₀ ≤ d₀) (hd₀_hi : d₀ ≤ f₀ + (sA - s₂))
    (hkb_le : kb ≤ Lb.length) (hkb_K : kb ≤ f₀ - 3) (hkc_le : f₀ - 3 - kb ≤ mC)
    (hv₀1 : 1 ≤ v₀) (hv₀_lt : v₀ < V₁) (hd₀_C : (f₀ - 3 - kb) * V₁ + v₀ = d₀)
    (hw_lo_ge : max 1 (3 - v₀) ≤ w_lo) (hw_le : w_lo ≤ w_hi)
    (hw_hi_le : w_hi ≤ min (W₁ - 1) (W₁ + (V₁ - v₀) - 3))
    (hmin_le : minSum Lb kb + w_lo ≤ d₀)
    (hmax_ge : d₀ ≤ maxSum Lb kb + w_hi)
    (hgap_b : maxGapOk (w_hi - w_lo + 1) Lb)
    (hm1_ok : 1 ≤ rB + rC ∨ (W₂ - w₂ = 1 ∧ V₂ - v₂ = 2) ∨ (V₂ - v₂ = 1 ∧ W₂ - w₂ = 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate rB 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (c_leaf ::ₘ (Multiset.replicate mC V₁ + Multiset.replicate rC 1)) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set kc := f₀ - 3 - kb
  have hAB : d₀ - w_hi ≤ d₀ - w_lo := Nat.sub_le_sub_left hw_le d₀
  have hstep_G : d₀ - w_hi ≤ minSum Lb kb ∨ maxSum Lb kb ≤ d₀ - w_lo ∨
      w_hi - w_lo + 1 ≤ (d₀ - w_lo) - (d₀ - w_hi) + 1 := by
    by_cases hsm : d₀ ≤ w_hi
    · left; rw [show d₀ - w_hi = 0 by clear * - hsm; omega]; exact Nat.zero_le _
    · right; right; clear * - hsm hw_le; omega
  rcases discrete_ivt_sorted hsb hgap_b hkb_le hAB (by clear * - hmin_le; omega) (by clear * - hmax_ge; omega) hstep_G with
    ⟨b0, b1, hLb_sp, hb0_card, hb0_lo, hb0_hi⟩
  set w₀ := d₀ - b0.sum
  have hw₀_lo : w_lo ≤ w₀ := by clear * - hb0_hi hmin_le; omega
  have hw₀_hi : w₀ ≤ w_hi := by clear * - hb0_lo; omega
  have hw₀1 : 1 ≤ w₀ := le_trans (le_trans (Nat.le_max_left _ _) hw_lo_ge) hw₀_lo
  have hw₀_lt : w₀ < W₁ := by
    have : w₀ ≤ W₁ - 1 := le_trans hw₀_hi (le_trans hw_hi_le (Nat.min_le_left _ _))
    clear * - this hW3; omega
  have hwv₀ : 3 ≤ w₀ + v₀ := by
    have : 3 - v₀ ≤ w₀ := le_trans (le_trans (Nat.le_max_right _ _) hw_lo_ge) hw₀_lo
    clear * - this hv₀1; omega
  have hwv₁ : 3 ≤ (W₁ - w₀) + (V₁ - v₀) := by
    have : w₀ ≤ W₁ + (V₁ - v₀) - 3 := le_trans hw₀_hi (le_trans hw_hi_le (Nat.min_le_right _ _))
    clear * - this hw₀_lt hv₀_lt hW3 hV3; omega
  have hb0_sum : w₀ + b0.sum = d₀ := by clear * - hb0_hi hmin_le; omega
  set d₁ := d - d₀ - w₂
  have hd_sum : d₀ + d₁ + w₂ = d := by clear * - hd_eq hd₀_hi hs₂_le hs₂_eq hf₁3; omega
  set B₁' := b1 + Multiset.replicate rB 1
  set C₀' := Multiset.replicate kc V₁
  set C₁' := Multiset.replicate (mC - kc) V₁ + Multiset.replicate rC 1
  have hb0_pos : ∀ x ∈ b0, 1 ≤ x := fun x hx =>
    hb1 x (Multiset.mem_coe.mp (by rw [hLb_sp]; exact Multiset.mem_add.mpr (Or.inl hx)))
  have hB₁'_pos : ∀ x ∈ B₁', 0 < x := fun x hx => by
    rcases Multiset.mem_add.mp hx with h | h
    · exact hb1 x (Multiset.mem_coe.mp (by rw [hLb_sp]; exact Multiset.mem_add.mpr (Or.inr h)))
    · rw [Multiset.eq_of_mem_replicate h]; exact Nat.one_pos
  have hC₀'_pos : ∀ y ∈ C₀', 1 ≤ y := fun y hy => by rw [Multiset.eq_of_mem_replicate hy]; clear * - hV3; omega
  have hC₁'_pos : ∀ y ∈ C₁', 0 < y := fun y hy => by
    rcases Multiset.mem_add.mp hy with h | h
    · rw [Multiset.eq_of_mem_replicate h]; clear * - hV3; omega
    · rw [Multiset.eq_of_mem_replicate h]; exact Nat.one_pos
  have hLb_sum : b0.sum + b1.sum = Lb.sum := by
    have := congrArg Multiset.sum hLb_sp; simpa [Multiset.sum_add] using this.symm
  have hLb_card : b0.card + b1.card = Lb.length := by
    have := congrArg Multiset.card hLb_sp; simpa [Multiset.card_add] using this.symm
  have hf₀2 : 2 ≤ f₀ := by clear * - hf₀3; omega
  have hC₀'_sum : v₀ + C₀'.sum = d₀ := by
    simp only [C₀', Multiset.sum_replicate, smul_eq_mul]; clear * - hd₀_C; omega
  have hC₀'_card : (w₀ ::ₘ b0).card + (v₀ ::ₘ C₀').card + 2 * 1 = f₀ + 1 := by
    simp only [C₀', Multiset.card_cons, Multiset.card_replicate]
    clear * - hb0_card hkb_K hf₀3; omega
  have hW₁_rem : 1 ≤ W₁ - w₀ := by clear * - hw₀_lt; omega
  have hV₁_rem : 1 ≤ V₁ - v₀ := by clear * - hv₀_lt; omega
  have hW₂_rem : 1 ≤ W₂ - w₂ := by clear * - hw₂_lt; omega
  have hV₂_rem : 1 ≤ V₂ - v₂ := by clear * - hv₂_lt; omega
  have hB₁'_sum : (W₁ - w₀) + (W₂ - w₂) + B₁'.sum = d₁ := by
    simp only [B₁', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    clear * - hLb_sum hb0_sum hbsum hd_sum hw₀_lt hw₂_lt; omega
  have hC₁'_sum : (V₁ - v₀) + (V₂ - v₂) + C₁'.sum = d₁ := by
    simp only [C₁', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have hmul : kc * V₁ + (mC - kc) * V₁ = mC * V₁ := by
      rw [← add_mul, show kc + (mC - kc) = mC by clear * - hkc_le; omega]
    clear * - hmul hcsum hd_sum hd₀_C hw₂_eq hv₀_lt hv₂_lt; omega
  have hcard₁ : B₁'.card + C₁'.card + 3 = f₁ := by
    simp only [B₁', C₁', Multiset.card_add, Multiset.card_replicate]
    clear * - hLb_card hb0_card hcard hkb_K hkc_le hf₀3 hf₁3; omega
  have hfd₁ : B₁'.card + C₁'.card + 3 ≤ d₁ := by
    clear * - hcard₁ hd_sum hd_eq hd₀_hi hs₂_le hs₂_eq; omega
  have hm1_edge : (1 ∈ B₁' ∨ 1 ∈ C₁') ∨ (W₂ - w₂ = 1 ∧ V₂ - v₂ = 2) ∨ (V₂ - v₂ = 1 ∧ W₂ - w₂ = 2) := by
    rcases hm1_ok with hr1 | h1 | h2
    · left
      by_cases hrB1 : 1 ≤ rB
      · left; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hrB1; omega, rfl⟩))
      · right; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hr1 hrB1; omega, rfl⟩))
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  have hd₁_ge : f₁ ≤ d₁ := by clear * - hcard₁ hfd₁; omega
  have hglue_w₂ : 2 ≤ w₂ := by clear * - hs₂_eq; omega
  have hglue_sA : d₀ + d₁ + w₂ - f₀ - f₁ - 2 = sA := by clear * - hd_sum hd_eq; omega
  have hglue_card_b : (w₀ ::ₘ b0).card + (v₀ ::ₘ C₀').card + 2 = f₀ + 1 := by
    clear * - hC₀'_card; omega
  have hglue_card_1 : ((W₁ - w₀) ::ₘ (W₂ - w₂) ::ₘ B₁').card + ((V₁ - v₀) ::ₘ (V₂ - v₂) ::ₘ C₁').card = f₁ + 1 := by
    simp only [Multiset.card_cons]; clear * - hcard₁; omega
  have hglue_card_2 : (w₂ ::ₘ (0 : Multiset ℕ)).card + (v₂ ::ₘ ({c_leaf} : Multiset ℕ)).card = 3 := by simp
  have ht₀ : HasR1Edge d₀ f₀ (w₀ ::ₘ b0) (v₀ ::ₘ C₀') w₀ v₀ :=
    hasR1Edge_universal (h := 1) le_rfl hf₀2 hd₀_lo hw₀1 hv₀1 hwv₀ hb0_pos hC₀'_pos hb0_sum hC₀'_sum hC₀'_card
  have ht₂ : HasMultiTreeEdgeAt w₂ (w₂ ::ₘ 0) (v₂ ::ₘ {c_leaf}) w₂ v₂ := by
    simpa [Multiset.cons_zero] using edgeAt_star_B hv₂1 hc_pos hw₂_eq.symm
  have ht₁ : HasMultiTreeTwoEdges d₁ ((W₁ - w₀) ::ₘ (W₂ - w₂) ::ₘ B₁')
      ((V₁ - v₀) ::ₘ (V₂ - v₂) ::ₘ C₁') (W₁ - w₀) (V₁ - v₀) (W₂ - w₂) (V₂ - v₂) :=
    h1_build_M1_twoEdges hW₁_rem hV₁_rem hW₂_rem hV₂_rem hwv₁ hwv₁' hB₁'_pos hC₁'_pos hB₁'_sum hC₁'_sum hfd₁ hm1_edge
  have hgl := chain2hub_glue (f₀ := f₀) (f₁ := f₁) (f₂ := 2) (s := sA)
    hcard₁ (by simp) (by clear * - hd_eq hd_sum hs₂_le hs₂_eq hd₀_lo hd₀_hi hf₁3; omega)
    ht₀ ht₁ ht₂
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, show w₀ + (W₁ - w₀) = W₁ by clear * - hw₀_lt; omega,
        show W₂ - w₂ + w₂ = W₂ by clear * - hw₂_lt; omega, add_zero]
    congr 1; congr 1; simp only [B₁', ← add_assoc, ← hLb_sp]
  · rw [hfz, show v₀ + (V₁ - v₀) = V₁ by clear * - hv₀_lt; omega,
        show V₂ - v₂ + v₂ = V₂ by clear * - hv₂_lt; omega]
    congr 1; congr 1; simp only [C₀', C₁']
    have hrep : Multiset.replicate kc V₁ + Multiset.replicate (mC - kc) V₁ = Multiset.replicate mC V₁ := by
      rw [← Multiset.replicate_add, show kc + (mC - kc) = mC by clear * - hkc_le; omega]
    calc Multiset.replicate kc V₁ + (Multiset.replicate (mC - kc) V₁ + Multiset.replicate rC 1) + {c_leaf}
        = {c_leaf} + ((Multiset.replicate kc V₁ + Multiset.replicate (mC - kc) V₁) + Multiset.replicate rC 1) := by abel
      _ = c_leaf ::ₘ (Multiset.replicate mC V₁ + Multiset.replicate rC 1) := by
          rw [hrep, Multiset.singleton_add]

/-- Unconditional upper bound: `spLo ≤ spHi` AUTOMATICALLY implies `spLo ≤ f₀ + (sA - s₂)` for all Branch A moves. -/
private lemma s3a_spLo_le_d0max_of_ovl
    {d f₀ f₁ sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf s₂ rB rC k : ℕ} {Lb Lc : List ℕ}
    (hf₀4 : 4 ≤ f₀) (hf₁4 : 4 ≤ f₁) (hs₂_le : s₂ ≤ sA)
    (hd_eq : f₀ + f₁ + 2 + sA = d)
    (hw₂_eq : w₂ = v₂ + c_leaf) (hs₂_eq : 2 + s₂ = w₂)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁) (hr_le1 : rB + rC ≤ 1)
    (hslack_sum : (w₂ + v₂) + 3 ≤ W₂ + V₂)
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hcard : Lb.length + Lc.length + rB + rC = f₀ + f₁ - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d)
    (hk_le : k ≤ Lb.length) (hk_K : k ≤ f₀ - 3) (hkc_le : f₀ - 3 - k ≤ Lc.length)
    (hovl : spLo (minSum Lb k) (minSum Lc (f₀ - 3 - k)) ≤
            spHi (maxSum Lb k) W₁ (maxSum Lc (f₀ - 3 - k)) V₁) :
    spLo (minSum Lb k) (minSum Lc (f₀ - 3 - k)) ≤ f₀ + (sA - s₂) := by
  set kc := f₀ - 3 - k
  have h1b := s3a_minSum_add_two_compl_le hb2 hk_le
  have h2b := s3a_maxSum_add_two_compl_le hb2 hk_le
  have h1c := s3a_minSum_add_two_compl_le hc2 hkc_le
  have h2c := s3a_maxSum_add_two_compl_le hc2 hkc_le
  have hrem : (Lb.length - k) + (Lc.length - kc) = f₁ - 3 - (rB + rC) := by
    clear * - hcard hk_le hk_K hkc_le hf₀4 hf₁4 hr_le1; omega
  have hbh_cl : maxSum Lb k + minSum Lc kc + (W₁ + V₁) ≤ 2 * (f₀ + (sA - s₂)) + 3 + (rB + rC) := by
    clear * - h2b h1c hrem hd_eq hs₂_le hs₂_eq hw₂_eq hbsum hcsum hslack_sum hf₁4 hr_le1; omega
  have hbl_ch : minSum Lb k + maxSum Lc kc + (W₁ + V₁) ≤ 2 * (f₀ + (sA - s₂)) + 3 + (rB + rC) := by
    clear * - h1b h2c hrem hd_eq hs₂_le hs₂_eq hw₂_eq hbsum hcsum hslack_sum hf₁4 hr_le1; omega
  have hbl_cl : minSum Lb k + minSum Lc kc + (W₁ + V₁) ≤ 2 * (f₀ + (sA - s₂)) + 3 + (rB + rC) := by
    clear * - h1b h1c hrem hd_eq hs₂_le hs₂_eq hw₂_eq hbsum hcsum hslack_sum hf₁4 hr_le1; omega
  change spLo (minSum Lb k) (minSum Lc kc) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc kc) V₁ at hovl
  change spLo (minSum Lb k) (minSum Lc kc) ≤ f₀ + (sA - s₂)
  unfold spLo at hovl ⊢
  unfold spHi at hovl
  clear * - hovl hbh_cl hbl_ch hbl_cl hW3 hV3 hWV7 hr_le1; omega

/-- Unified single-step dispatcher: given `k` with `spLo ≤ spHi` and `f₀ ≤ spHi`, closes the goal. -/
private lemma h1_r2_sbc1_keep_sp_apply
    {d f₀ f₁ sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf s₂ rB rC k : ℕ} {Lb Lc : List ℕ}
    (hf₀4 : 4 ≤ f₀) (hf₁4 : 4 ≤ f₁) (hs₂_le : s₂ ≤ sA)
    (hd_eq : f₀ + f₁ + 2 + sA = d)
    (hw₂_eq : w₂ = v₂ + c_leaf) (hs₂_eq : 2 + s₂ = w₂)
    (hw₂_lt : w₂ < W₂) (hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < V₂)
    (hc_pos : 1 ≤ c_leaf) (hwv₁' : 3 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁) (hr_le1 : rB + rC ≤ 1)
    (hslack_sum : (w₂ + v₂) + 3 ≤ W₂ + V₂)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hcard : Lb.length + Lc.length + rB + rC = f₀ + f₁ - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d)
    (hm1_ok : 1 ≤ rB + rC ∨ (W₂ - w₂ = 1 ∧ V₂ - v₂ = 2) ∨ (V₂ - v₂ = 1 ∧ W₂ - w₂ = 2))
    (hpost : (∀ x ∈ Lb, x = W₁) ∨ (∀ y ∈ Lc, y = V₁) ∨ (maxGapOk 1 Lb ∧ maxGapOk 1 Lc))
    (hk_le : k ≤ Lb.length) (hk_K : k ≤ f₀ - 3) (hkc_le : f₀ - 3 - k ≤ Lc.length)
    (hovl : spLo (minSum Lb k) (minSum Lc (f₀ - 3 - k)) ≤
            spHi (maxSum Lb k) W₁ (maxSum Lc (f₀ - 3 - k)) V₁)
    (hhi_lb : f₀ ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (f₀ - 3 - k)) V₁) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate rB 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (c_leaf ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1)) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hlo_ub := s3a_spLo_le_d0max_of_ovl hf₀4 hf₁4 hs₂_le hd_eq hw₂_eq hs₂_eq hW3 hV3 hWV7 hr_le1
    hslack_sum hb2 hc2 hcard hbsum hcsum hk_le hk_K hkc_le hovl
  set d₀ := max f₀ (spLo (minSum Lb k) (minSum Lc (f₀ - 3 - k)))
  have hd₀_lo : f₀ ≤ d₀ := le_max_left _ _
  have hd₀_hi : d₀ ≤ f₀ + (sA - s₂) := max_le (by clear * -; omega) hlo_ub
  have hd₀_spLo : spLo (minSum Lb k) (minSum Lc (f₀ - 3 - k)) ≤ d₀ := le_max_right _ _
  have hd₀_spHi : d₀ ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (f₀ - 3 - k)) V₁ := max_le hhi_lb hovl
  rcases sp_pick_w0_v0 hW3 hV3 (minSum_le_maxSum hsb hk_le) (minSum_le_maxSum hsc hkc_le)
    hd₀_spLo hd₀_spHi with ⟨w₀, v₀, hw₀1, hw₀_lt, hv₀1, hv₀_lt, hwv₀, hwv₁, hb_min, hb_max, hc_min, hc_max⟩
  have hf₀3 : 3 ≤ f₀ := by clear * - hf₀4; omega
  have hf₁3 : 3 ≤ f₁ := by clear * - hf₁4; omega
  have hrem_f₁ : 0 ≤ (d - d₀ - w₂) - f₁ := Nat.zero_le _
  rcases hpost with hallB | hallC | ⟨hgb1, hgc1⟩
  · have hLb_rep : (Lb : Multiset ℕ) = Multiset.replicate Lb.length W₁ := s3a_coe_replicate_of_all hallB
    have hLb_sum : Lb.sum = Lb.length * W₁ := s3a_sum_const hallB
    have hmin_eq := s3a_minSum_const hallB hk_le
    have hmax_eq := s3a_maxSum_const hallB hk_le
    have hd₀_B : k * W₁ + 0 + w₀ = d₀ := by clear * - hmin_eq hmax_eq hb_min hb_max; omega
    set v_lo := max 1 (3 - w₀)
    set v_hi := min (V₁ - 1) (V₁ + (W₁ - w₀) - 3)
    have hv_le : v_lo ≤ v_hi := by dsimp only [v_lo, v_hi]; clear * - hv₀1 hv₀_lt hwv₀ hwv₁; omega
    have hmin_v : minSum Lc (f₀ - 3 - k) + v_lo ≤ d₀ := by
      dsimp only [v_lo]; clear * - hc_min hv₀1 hwv₀; omega
    have hmax_v : d₀ ≤ maxSum Lc (f₀ - 3 - k) + v_hi := by
      dsimp only [v_hi]; clear * - hc_max hv₀_lt hwv₁; omega
    have hgap_v : maxGapOk (v_hi - v_lo + 1) Lc := by
      have hV2_le : V₁ - 2 ≤ v_hi - v_lo + 1 := by dsimp only [v_lo, v_hi]; clear * - hw₀1 hw₀_lt hW3 hV3 hWV7; omega
      exact maxGapOk_of_le_add hc2 hcle (by clear * - hV2_le hV3; omega)
    have hcard_b : Lb.length + 0 + Lc.length + rB + rC = f₀ + f₁ - 6 := by clear * - hcard; omega
    have hbsum_b : Lb.length * W₁ + 0 + W₁ + W₂ + rB = d := by clear * - hbsum hLb_sum; omega
    have hres := h1_r2_chain2hub_post_const1_no1 (sB_av := 0) (a₀ := k) (b₀ := 0) (mB := Lb.length)
      (v_lo := v_lo) (v_hi := v_hi) hf₀3 hf₁3 hs₂_le hd_eq hw₂_eq hs₂_eq hw₂_lt hv₂1 hv₂_lt
      hc_pos hwv₁' hW3 hV3 hsc (fun y hy => le_trans (by decide) (hc2 y hy))
      hcard_b hbsum_b hcsum hd₀_lo hd₀_hi hk_K hkc_le hk_le le_rfl (add_zero k)
      hw₀1 hw₀_lt hd₀_B le_rfl hv_le le_rfl hmin_v hmax_v (Or.inr (Or.inr hgap_v))
      (fun _ _ _ => by
        rcases hm1_ok with hr1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; clear * - hr1; omega
        · right; right; right; left; exact ⟨by clear * - h1 h2; omega, by clear * - h1 hrem_f₁; omega⟩
        · right; right; right; right; left; exact ⟨by clear * - h1 h2; omega, by clear * - h1 hrem_f₁; omega⟩)
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, hfx, by rw [hfy, hLb_rep, zero_add], hfz, hxyz, htr⟩
  · have hLc_rep : (Lc : Multiset ℕ) = Multiset.replicate Lc.length V₁ := s3a_coe_replicate_of_all hallC
    have hLc_sum : Lc.sum = Lc.length * V₁ := s3a_sum_const hallC
    have hmin_eq := s3a_minSum_const hallC hkc_le
    have hmax_eq := s3a_maxSum_const hallC hkc_le
    have hd₀_C : (f₀ - 3 - k) * V₁ + v₀ = d₀ := by clear * - hmin_eq hmax_eq hc_min hc_max; omega
    set w_lo := max 1 (3 - v₀)
    set w_hi := min (W₁ - 1) (W₁ + (V₁ - v₀) - 3)
    have hw_le : w_lo ≤ w_hi := by dsimp only [w_lo, w_hi]; clear * - hw₀1 hw₀_lt hwv₀ hwv₁; omega
    have hmin_w : minSum Lb k + w_lo ≤ d₀ := by
      dsimp only [w_lo]; clear * - hb_min hw₀1 hwv₀; omega
    have hmax_w : d₀ ≤ maxSum Lb k + w_hi := by
      dsimp only [w_hi]; clear * - hb_max hw₀_lt hwv₁; omega
    have hgap_w : maxGapOk (w_hi - w_lo + 1) Lb := by
      have hW2_le : W₁ - 2 ≤ w_hi - w_lo + 1 := by dsimp only [w_lo, w_hi]; clear * - hv₀1 hv₀_lt hW3 hV3 hWV7; omega
      exact maxGapOk_of_le_add hb2 hble (by clear * - hW2_le hW3; omega)
    have hcsum_c : Lc.length * V₁ + V₁ + V₂ + c_leaf + rC = d := by clear * - hcsum hLc_sum; omega
    have hres := h1_r2_chain2hub_post_const1_C (mC := Lc.length) (w_lo := w_lo) (w_hi := w_hi)
      hf₀3 hf₁3 hs₂_le hd_eq hw₂_eq hs₂_eq hw₂_lt hv₂1 hv₂_lt hc_pos hwv₁' hW3 hV3
      hsb (fun x hx => le_trans (by decide) (hb2 x hx)) hcard hbsum hcsum_c
      hd₀_lo hd₀_hi hk_le hk_K hkc_le hv₀1 hv₀_lt hd₀_C le_rfl hw_le le_rfl hmin_w hmax_w hgap_w hm1_ok
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, hfx, hfy, by rw [hfz, hLc_rep], hxyz, htr⟩
  · exact h1_r2_chain2hub_post_spread1_no1 hf₀3 hf₁3 hs₂_le hd_eq hw₂_eq hs₂_eq hw₂_lt hv₂1 hv₂_lt
      hc_pos hwv₁' hsb hsc
      (fun x hx => le_trans (by decide) (hb2 x hx)) (fun y hy => le_trans (by decide) (hc2 y hy))
      hgb1 hgc1 hcard hbsum hcsum hd₀_lo hd₀_hi hk_le hk_K hkc_le
      hw₀1 hw₀_lt hv₀1 hv₀_lt hwv₀ hwv₁ hb_min hb_max hc_min hc_max
      (by rcases hm1_ok with hr1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; clear * - hr1; omega
          · right; right; right; left; exact ⟨by clear * - h1 h2; omega, by clear * - h1 hrem_f₁; omega⟩
          · right; right; right; right; left; exact ⟨by clear * - h1 h2; omega, by clear * - h1 hrem_f₁; omega⟩)

/-- Helper: extracts the exact crossing failure signature at `f₀` when no `k` hits `[spLo, spHi] ∩ [f₀, ∞)`. -/
private lemma s3a_cross_fail_sig {f₀ W₁ V₁ : ℕ} {Lb Lc : List ℕ}
    (hf₀4 : 4 ≤ f₀) (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hK_le : f₀ - 3 ≤ Lb.length + Lc.length)
    (hno_hit : ∀ k, k ≤ Lb.length → k ≤ f₀ - 3 → f₀ - 3 - k ≤ Lc.length →
      ¬ (spLo (minSum Lb k) (minSum Lc (f₀ - 3 - k)) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (f₀ - 3 - k)) V₁ ∧
         f₀ ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (f₀ - 3 - k)) V₁))
    (hnot_tight : ∀ k, k ≤ Lb.length → k ≤ f₀ - 3 → f₀ - 3 - k ≤ Lc.length →
      ¬ (maxSum Lb k + (W₁ - 1) = f₀ ∧ maxSum Lc (f₀ - 3 - k) + (V₁ - 1) = f₀))
    (hch_ge : ∀ j, j ≤ Lb.length → j ≤ f₀ - 3 → f₀ - 3 - j ≤ Lc.length →
      minSum Lb j ≤ minSum Lc (f₀ - 3 - j) → f₀ ≤ maxSum Lc (f₀ - 3 - j) + (V₁ - 1)) :
    (Lc.length ≤ f₀ - 3 ∧ Lc.sum < minSum Lb (f₀ - 3 - Lc.length) ∧
      (Lc.sum + (V₁ - 1) ≤ minSum Lb (f₀ - 3 - Lc.length) ∨ Lc.sum + (V₁ - 1) < f₀)) ∨
    (Lb.length ≤ f₀ - 3 ∧ Lb.sum ≤ minSum Lc (f₀ - 3 - Lb.length) ∧
      (Lb.sum + (W₁ - 1) ≤ minSum Lc (f₀ - 3 - Lb.length) ∨ Lb.sum + (W₁ - 1) < f₀)) ∨
    (∃ k, k < Lb.length ∧ k < f₀ - 3 ∧ f₀ - 3 - k ≤ Lc.length ∧
      minSum Lb k ≤ minSum Lc (f₀ - 3 - k) ∧ minSum Lc (f₀ - 3 - (k + 1)) < minSum Lb (k + 1) ∧
      (maxSum Lb k + (W₁ - 1) ≤ minSum Lc (f₀ - 3 - k) ∨ maxSum Lb k + (W₁ - 1) < f₀) ∧
      (maxSum Lc (f₀ - 3 - (k + 1)) + (V₁ - 1) ≤ minSum Lb (k + 1) ∨ maxSum Lc (f₀ - 3 - (k + 1)) + (V₁ - 1) < f₀)) := by
  set K := f₀ - 3
  set L := K - Lc.length
  set R := min K Lb.length
  have hLR : L ≤ R := by omega
  have hfc := find_crossing (fun k => minSum Lb k) (fun k => minSum Lc (K - k)) hLR
    (fun k _ _ => minSum_mono Lb (by omega))
    (fun k _ _ => minSum_mono Lc (by omega))
  have hnot_both2 : ∀ k, k ≤ Lb.length → k ≤ K → K - k ≤ Lc.length →
      spLo (minSum Lb k) (minSum Lc (K - k)) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (K - k)) V₁ →
      f₀ ≤ maxSum Lb k + (W₁ - 1) → f₀ ≤ maxSum Lc (K - k) + (V₁ - 1) → False := by
    intro k hk1 hk2 hk3 hovl hbh hch
    apply hno_hit k hk1 hk2 hk3
    refine ⟨hovl, ?_⟩
    have hnt := hnot_tight k hk1 hk2 hk3
    unfold spHi
    clear * - hbh hch hnt hW3 hV3; omega
  have hmin_full_b : minSum Lb Lb.length = Lb.sum := by simp [minSum]
  have hmax_full_b : maxSum Lb Lb.length = Lb.sum := by simp [maxSum]
  have hmin_full_c : minSum Lc Lc.length = Lc.sum := by simp [minSum]
  have hmax_full_c : maxSum Lc Lc.length = Lc.sum := by simp [maxSum]
  rcases hfc with hL | hR | ⟨k, hkL, hkR, hle_k, hlt_k1⟩
  · have hL_pos : 1 ≤ L := by
      by_contra h0; push Not at h0
      have hL0 : L = 0 := by omega
      rw [hL0] at hL; simp [minSum] at hL
    have hK_ge : Lc.length ≤ K := by omega
    have hKL : K - L = Lc.length := by omega
    have hlt' : Lc.sum < minSum Lb L := by simpa [L, hKL, hmin_full_c] using hL
    left; refine ⟨hK_ge, hlt', ?_⟩
    by_contra hgood; push Not at hgood
    have hmb_le : minSum Lb L ≤ maxSum Lb L := minSum_le_maxSum hsb (k := L) (by omega)
    have hovl := s3a_spLo_le_spHi hW3 hV3 hWV7 hmb_le
      (minSum_le_maxSum hsc (k := Lc.length) le_rfl)
      (by rw [hmax_full_c]; clear * - hgood hV3; omega)
      (by rw [hmin_full_c]; clear * - hlt' hmb_le hW3; omega)
    have hbh : f₀ ≤ maxSum Lb L + (W₁ - 1) := by
      have h1 := maxSum_ge_two_mul hb2 (k := L) (by omega)
      have h2 := s3a_sum_ge_two_len hc2
      clear * - h1 h2 hlt' hmb_le hKL hf₀4 hW3; omega
    exact hnot_both2 L (by omega) (by omega) (by omega) (by simpa [hKL] using hovl) hbh
      (by simpa [hKL, hmax_full_c] using hgood.2)
  · have hR_lt : R < K := by
      by_contra hge; push Not at hge
      have hRK : R = K := by omega
      rw [hRK, Nat.sub_self] at hR
      have := s3a_minSum_ge_mul hb2 (k := K) (by omega)
      have hzero : minSum Lc 0 = 0 := by simp [minSum]
      rw [hzero] at hR; omega
    have hR_eq : R = Lb.length := by omega
    have hle' : Lb.sum ≤ minSum Lc (K - Lb.length) := by simpa [hR_eq, hmin_full_b] using hR
    right; left; refine ⟨by omega, hle', ?_⟩
    by_contra hgood; push Not at hgood
    have hmc_le : minSum Lc (K - Lb.length) ≤ maxSum Lc (K - Lb.length) :=
      minSum_le_maxSum hsc (k := K - Lb.length) (by omega)
    have hovl := s3a_spLo_le_spHi hW3 hV3 hWV7 (minSum_le_maxSum hsb (k := Lb.length) le_rfl) hmc_le
      (by rw [hmin_full_b]; clear * - hle' hmc_le hV3; omega)
      (by rw [hmax_full_b]; clear * - hgood hW3; omega)
    have hch : f₀ ≤ maxSum Lc (K - Lb.length) + (V₁ - 1) :=
      hch_ge Lb.length le_rfl (by omega) (by omega) (by rw [hmin_full_b]; exact hle')
    exact hnot_both2 Lb.length le_rfl (by omega) (by omega) hovl (by rw [hmax_full_b]; exact hgood.2) hch
  · right; right
    refine ⟨k, by omega, by omega, by omega, hle_k, hlt_k1, ?_, ?_⟩
    · by_contra hgood; push Not at hgood
      have hmc_le := minSum_le_maxSum hsc (k := K - k) (by omega)
      have hmb_le := minSum_le_maxSum hsb (k := k) (by omega)
      have hovl := s3a_spLo_le_spHi hW3 hV3 hWV7 hmb_le hmc_le
        (by clear * - hle_k hmc_le hV3; omega) (by clear * - hgood hW3; omega)
      have hch : f₀ ≤ maxSum Lc (K - k) + (V₁ - 1) :=
        hch_ge k (by omega) (by omega) (by omega) hle_k
      exact hnot_both2 k (by omega) (by omega) (by omega) hovl hgood.2 hch
    · by_contra hgood; push Not at hgood
      have hmb_le := minSum_le_maxSum hsb (k := k + 1) (by omega)
      have hmc_le := minSum_le_maxSum hsc (k := K - (k + 1)) (by omega)
      have hovl := s3a_spLo_le_spHi hW3 hV3 hWV7 hmb_le hmc_le
        (by clear * - hgood hV3; omega) (by clear * - hlt_k1 hmb_le hW3; omega)
      have hbh : f₀ ≤ maxSum Lb (k + 1) + (W₁ - 1) := by
        have h1 := maxSum_ge_two_mul hb2 (k := k + 1) (by omega)
        have h2 := s3a_minSum_ge_mul hc2 (k := K - (k + 1)) (by omega)
        clear * - h1 h2 hlt_k1 hmb_le hkR hf₀4 hW3; omega
      exact hnot_both2 (k + 1) (by omega) (by omega) (by omega) hovl hbh hgood.2

/-- Endpoints `L` and `R` at `f₀ = q` NEVER fail for any Branch A move. -/
private lemma s3a_q_endpoints_ok
    {d p q sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf s₂ rB rC : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (hs₂_le : s₂ ≤ sA)
    (hd_eq : p + q + 2 + sA = d)
    (hw₂_eq : w₂ = v₂ + c_leaf) (hs₂_eq : 2 + s₂ = w₂)
    (hw₂_lt : w₂ < W₂) (hv₂1 : 1 ≤ v₂) (_hv₂_lt : v₂ < V₂) (hc_pos : 1 ≤ c_leaf)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (_hWV7 : 7 ≤ W₁ + V₁)
    (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁ ∨ (c_leaf = 1 ∧ W₂ = V₂ ∧ w₂ = W₂ - 1))
    (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁) (hr_le1 : rB + rC ≤ 1)
    (_hc_le_W2 : c_leaf = 1 ∨ c_leaf + 2 ≤ W₂)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hb_ne : 1 ≤ Lb.length) (hc_ne : 1 ≤ Lc.length)
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d) :
    (Lc.length ≤ q - 3 → minSum Lb (q - 3 - Lc.length) < Lc.sum + (V₁ - 1) ∧ q ≤ Lc.sum + (V₁ - 1)) ∧
    (Lb.length ≤ q - 3 → minSum Lc (q - 3 - Lb.length) < Lb.sum + (W₁ - 1) ∧ q ≤ Lb.sum + (W₁ - 1)) := by
  have hLb2 := s3a_sum_ge_two_len hb2
  have hLc2 := s3a_sum_ge_two_len hc2
  constructor
  · intro hK_ge
    have h2k : 2 * (q - 3 - Lc.length) ≤ Lb.length := by clear * - hcard hqp hc_ne hr_le1 hK_ge hq4; omega
    have h2m := s3a_two_mul_minSum_le_sum hsb h2k
    have hq_c : q ≤ Lc.sum + (V₁ - 1) := by
      clear * - hd_eq hqp hcsum hLc2 hc_ne hr_le1 hV3 hV21 hs₂_le hs₂_eq hw₂_eq hv₂1; omega
    refine ⟨?_, hq_c⟩
    rcases hW21 with hW21 | ⟨hc1, hWV, hw⟩
    · clear * - h2m hbsum hcsum hV21 hW3 hW23 hw₂_eq hw₂_lt hv₂1 hLc2 hc_ne hr_le1 hV3; omega
    · clear * - h2m hbsum hcsum hV21 hW3 hW23 hc1 hWV hLc2 hc_ne hr_le1 hV3; omega
  · intro hK_ge
    have h2k : 2 * (q - 3 - Lb.length) ≤ Lc.length := by clear * - hcard hqp hb_ne hr_le1 hK_ge hq4; omega
    have h2m := s3a_two_mul_minSum_le_sum hsc h2k
    have hq_b : q ≤ Lb.sum + (W₁ - 1) := by
      rcases hW21 with hW21 | ⟨hc1, hWV, hw⟩
      · clear * - hd_eq hqp hbsum hLb2 hb_ne hr_le1 hW3 hW21; omega
      · clear * - hd_eq hqp hp5 hbsum hs₂_le hs₂_eq hc1 hWV hw hq4 hr_le1 hW3 hW23; omega
    refine ⟨?_, hq_b⟩
    rcases hW21 with hW21 | ⟨hc1, hWV, hw⟩
    · clear * - h2m hbsum hcsum hW21 hV3 hV23 hc_pos hLb2 hb_ne hr_le1 hW3; omega
    · clear * - h2m hbsum hcsum hc1 hWV hV3 hV23 hLb2 hb_ne hr_le1 hW3; omega

/-- Helper for `s3a_const_mid_fail_le`: `j = 0` case. -/
private lemma s3a_const_mid_fail_le_j0 {f₀ U V : ℕ} {L₂ : List ℕ}
    (hf₀4 : 4 ≤ f₀) (hU3 : 3 ≤ U) (hUV7 : 7 ≤ U + V)
    (h2₂ : ∀ y ∈ L₂, 2 ≤ y) (hj₂_le : f₀ - 3 ≤ L₂.length)
    (hmul : U ≤ f₀)
    (h2 : maxSum L₂ (f₀ - 3 - 1) + (V - 1) ≤ U) :
    ((0 + 1) * U - 1 ≤ minSum L₂ (f₀ - 3 - 0) ∧
     maxSum L₂ (f₀ - 3 - (0 + 1)) + (V - 1) ≤ (0 + 1) * U) ∨
    (f₀ = 4 ∧ (0 : ℕ) = 0 ∧ ((U = 4 ∧ V ≤ 5) ∨ (U = 3 ∧ V = 4))) ∨
    (U = 3 ∧ V = 5 ∧ (0 : ℕ) = 1 ∧ f₀ = 6 ∧ ∀ y ∈ L₂, y = 2) ∨
    (U = 3 ∧ V = 4 ∧ (((0 : ℕ) = 1 ∧ f₀ = 6 ∧ maxSum L₂ 1 ≤ 3) ∨ ((0 : ℕ) = 2 ∧ f₀ = 9 ∧ ∀ y ∈ L₂, y = 2))) ∨
    (U = 4 ∧ V = 3 ∧ (0 : ℕ) = 1 ∧ f₀ = 8 ∧ ∀ y ∈ L₂, y = 2) := by
  have hms0 : maxSum L₂ 0 = 0 := by simp [maxSum]
  by_cases hf4 : f₀ = 4
  · by_cases hU4 : U = 4
    · have hV5 : V ≤ 5 := by
        rw [hf4, hU4, show 4 - 3 - 1 = 0 by decide, hms0] at h2; clear * - h2; omega
      right; left; exact ⟨hf4, rfl, Or.inl ⟨hU4, hV5⟩⟩
    · by_cases hU3' : U = 3
      · have hV4 : V = 4 := by
          rw [hf4, hU3', show 4 - 3 - 1 = 0 by decide, hms0] at h2; clear * - h2 hUV7 hU3'; omega
        right; left; exact ⟨hf4, rfl, Or.inr ⟨hU3', hV4⟩⟩
      · exfalso; clear * - hmul hf4 hU3 hU4 hU3'; omega
  · left; simp only [zero_add, one_mul, Nat.sub_zero]
    have hms := s3a_minSum_ge_mul h2₂ (k := f₀ - 3) hj₂_le
    clear * - hmul h2 hms hf4 hf₀4; omega

/-- Helper for `s3a_const_mid_fail_le`: `j ≠ 0, U = 3` case. -/
private lemma s3a_const_mid_fail_le_u3 {f₀ V j : ℕ} {L₂ : List ℕ}
    (hV3 : 3 ≤ V) (hUV7 : 7 ≤ 3 + V)
    (hs₂ : L₂.Pairwise (· ≤ ·)) (h2₂ : ∀ y ∈ L₂, 2 ≤ y)
    (hj0 : j ≠ 0) (hj_K : j < f₀ - 3) (hj₂_le : f₀ - 3 - j ≤ L₂.length)
    (hmul : (j + 1) * 3 ≤ f₀)
    (hch_ub : 2 * (f₀ - 3 - (j + 1)) + (V - 1) ≤ (j + 1) * 3)
    (h2 : maxSum L₂ (f₀ - 3 - (j + 1)) + (V - 1) ≤ (j + 1) * 3) :
    ((j + 1) * 3 - 1 ≤ minSum L₂ (f₀ - 3 - j) ∧
     maxSum L₂ (f₀ - 3 - (j + 1)) + (V - 1) ≤ (j + 1) * 3) ∨
    (f₀ = 4 ∧ j = 0 ∧ ((3 = 4 ∧ V ≤ 5) ∨ ((3 : ℕ) = 3 ∧ V = 4))) ∨
    ((3 : ℕ) = 3 ∧ V = 5 ∧ j = 1 ∧ f₀ = 6 ∧ ∀ y ∈ L₂, y = 2) ∨
    ((3 : ℕ) = 3 ∧ V = 4 ∧ ((j = 1 ∧ f₀ = 6 ∧ maxSum L₂ 1 ≤ 3) ∨ (j = 2 ∧ f₀ = 9 ∧ ∀ y ∈ L₂, y = 2))) ∨
    (3 = 4 ∧ V = 3 ∧ j = 1 ∧ f₀ = 8 ∧ ∀ y ∈ L₂, y = 2) := by
  have hj2 : j ≤ 2 := by clear * - hmul hch_ub hV3 hUV7 hj_K; omega
  have hV5 : V ≤ 5 := by clear * - hmul hch_ub hj0 hV3 hUV7 hj_K; omega
  by_cases hV5' : V = 5
  · subst hV5'
    have hj1 : j = 1 := by clear * - hmul hch_ub hj0 hj_K; omega
    have hf6 : f₀ = 6 := by clear * - hmul hch_ub hj1 hj_K; omega
    subst hj1; rw [hf6, show 6 - 3 - (1 + 1) = 1 by decide] at h2
    right; right; left
    exact ⟨rfl, rfl, rfl, hf6, s3a_all_two_of_maxSum_le_two_mul hs₂ h2₂ (k := 1) le_rfl
      (by clear * - hj₂_le hf6; omega) (by clear * - h2; omega)⟩
  · have hV4 : V = 4 := by clear * - hV5 hV5' hUV7; omega
    subst hV4
    right; right; right; left
    refine ⟨rfl, rfl, ?_⟩
    by_cases hj1 : j = 1
    · subst hj1
      have hf6 : f₀ = 6 := by clear * - hmul hch_ub hj_K; omega
      left; rw [hf6, show 6 - 3 - (1 + 1) = 1 by decide] at h2
      exact ⟨rfl, hf6, by clear * - h2; omega⟩
    · have hj2' : j = 2 := by clear * - hj0 hj1 hj2; omega
      subst hj2'
      have hf9 : f₀ = 9 := by clear * - hmul hch_ub hj_K; omega
      right; rw [hf9, show 9 - 3 - (2 + 1) = 3 by decide] at h2
      exact ⟨rfl, hf9, s3a_all_two_of_maxSum_le_two_mul hs₂ h2₂ (k := 3) (by decide)
        (by clear * - hj₂_le hf9; omega) (by clear * - h2; omega)⟩

/-- Helper for `s3a_const_mid_fail_classify`: case `maxSum L₂ (f₀ - 3 - (j + 1)) + (V - 1) ≤ (j + 1) * U`. -/
private lemma s3a_const_mid_fail_le {f₀ U V j : ℕ} {L₂ : List ℕ}
    (hf₀4 : 4 ≤ f₀) (hU3 : 3 ≤ U) (hV3 : 3 ≤ V) (hUV7 : 7 ≤ U + V)
    (hs₂ : L₂.Pairwise (· ≤ ·)) (h2₂ : ∀ y ∈ L₂, 2 ≤ y)
    (hj_K : j < f₀ - 3) (hj₂_le : f₀ - 3 - j ≤ L₂.length)
    (hmul : (j + 1) * U ≤ f₀)
    (h2 : maxSum L₂ (f₀ - 3 - (j + 1)) + (V - 1) ≤ (j + 1) * U) :
    ((j + 1) * U - 1 ≤ minSum L₂ (f₀ - 3 - j) ∧
     maxSum L₂ (f₀ - 3 - (j + 1)) + (V - 1) ≤ (j + 1) * U) ∨
    (f₀ = 4 ∧ j = 0 ∧ ((U = 4 ∧ V ≤ 5) ∨ (U = 3 ∧ V = 4))) ∨
    (U = 3 ∧ V = 5 ∧ j = 1 ∧ f₀ = 6 ∧ ∀ y ∈ L₂, y = 2) ∨
    (U = 3 ∧ V = 4 ∧ ((j = 1 ∧ f₀ = 6 ∧ maxSum L₂ 1 ≤ 3) ∨ (j = 2 ∧ f₀ = 9 ∧ ∀ y ∈ L₂, y = 2))) ∨
    (U = 4 ∧ V = 3 ∧ j = 1 ∧ f₀ = 8 ∧ ∀ y ∈ L₂, y = 2) := by
  have hc_ge2 := maxSum_ge_two_mul h2₂ (k := f₀ - 3 - (j + 1)) (by clear * - hj₂_le; omega)
  have hch_ub : 2 * (f₀ - 3 - (j + 1)) + (V - 1) ≤ (j + 1) * U := by clear * - hc_ge2 h2; omega
  by_cases hj0 : j = 0
  · subst hj0; simp only [zero_add, one_mul] at hmul hch_ub h2
    exact s3a_const_mid_fail_le_j0 hf₀4 hU3 hUV7 h2₂ (by clear * - hj₂_le; omega) hmul h2
  · by_cases hU3' : U = 3
    · subst hU3'
      exact s3a_const_mid_fail_le_u3 hV3 hUV7 hs₂ h2₂ hj0 hj_K hj₂_le hmul hch_ub h2
    · by_cases hU4 : U = 4
      · subst hU4
        have hj1 : j = 1 := by clear * - hmul hch_ub hj0 hV3 hj_K; omega
        subst hj1
        have hf8 : f₀ = 8 := by clear * - hmul hch_ub hV3 hj_K; omega
        have hV3' : V = 3 := by clear * - hmul hch_ub hV3 hj_K; omega
        subst hV3'; rw [hf8, show 8 - 3 - (1 + 1) = 3 by decide] at h2
        right; right; right; right
        exact ⟨rfl, rfl, rfl, hf8, s3a_all_two_of_maxSum_le_two_mul hs₂ h2₂ (k := 3) (by decide)
          (by clear * - hj₂_le hf8; omega) (by clear * - h2; omega)⟩
      · exfalso
        have h5 : 5 * (j + 1) ≤ (j + 1) * U := by
          rw [mul_comm 5]; exact Nat.mul_le_mul_left (j + 1) (by clear * - hU3 hU3' hU4; omega)
        clear * - h5 hmul hch_ub hj0 hV3 hj_K; omega

/-- Helper for `s3a_const_mid_fail_classify`: case `maxSum L₂ (f₀ - 3 - (j + 1)) + (V - 1) < f₀`. -/
private lemma s3a_const_mid_fail_lt {f₀ U V j : ℕ} {L₂ : List ℕ}
    (hf₀4 : 4 ≤ f₀) (hU3 : 3 ≤ U) (hV3 : 3 ≤ V) (hUV7 : 7 ≤ U + V)
    (h2₂ : ∀ y ∈ L₂, 2 ≤ y)
    (hj_K : j < f₀ - 3) (hj₂_le : f₀ - 3 - j ≤ L₂.length)
    (hmul : (j + 1) * U ≤ f₀)
    (h2 : maxSum L₂ (f₀ - 3 - (j + 1)) + (V - 1) < f₀) :
    ((j + 1) * U - 1 ≤ minSum L₂ (f₀ - 3 - j) ∧
     maxSum L₂ (f₀ - 3 - (j + 1)) + (V - 1) ≤ (j + 1) * U) ∨
    (f₀ = 4 ∧ j = 0 ∧ ((U = 4 ∧ V ≤ 5) ∨ (U = 3 ∧ V = 4))) ∨
    (U = 3 ∧ V = 5 ∧ j = 1 ∧ f₀ = 6 ∧ ∀ y ∈ L₂, y = 2) ∨
    (U = 3 ∧ V = 4 ∧ ((j = 1 ∧ f₀ = 6 ∧ maxSum L₂ 1 ≤ 3) ∨ (j = 2 ∧ f₀ = 9 ∧ ∀ y ∈ L₂, y = 2))) ∨
    (U = 4 ∧ V = 3 ∧ j = 1 ∧ f₀ = 8 ∧ ∀ y ∈ L₂, y = 2) := by
  have hc_ge2 := maxSum_ge_two_mul h2₂ (k := f₀ - 3 - (j + 1)) (by clear * - hj₂_le; omega)
  have hms0 : maxSum L₂ 0 = 0 := by simp [maxSum]
  have hch_lt : 2 * (f₀ - 3 - (j + 1)) + V ≤ f₀ := by clear * - hc_ge2 h2 hV3; omega
  by_cases hj0 : j = 0
  · subst hj0; simp only [zero_add, one_mul] at hmul hch_lt h2
    by_cases hf4 : f₀ = 4
    · by_cases hU4 : U = 4
      · have hV5 : V ≤ 5 := by
          rw [hf4, show 4 - 3 - 1 = 0 by decide, hms0] at h2; clear * - h2; omega
        right; left; exact ⟨hf4, rfl, Or.inl ⟨hU4, hV5⟩⟩
      · by_cases hU3' : U = 3
        · have hV4 : V = 4 := by
            rw [hf4, show 4 - 3 - 1 = 0 by decide, hms0] at h2; clear * - h2 hUV7 hU3'; omega
          right; left; exact ⟨hf4, rfl, Or.inr ⟨hU3', hV4⟩⟩
        · exfalso; clear * - hmul hf4 hU3 hU4 hU3'; omega
    · left; simp only [zero_add, one_mul, Nat.sub_zero]
      have hms := s3a_minSum_ge_mul h2₂ (k := f₀ - 3) (by clear * - hj₂_le; omega)
      clear * - hmul hch_lt h2 hms hf4 hf₀4 hU3 hV3 hUV7; omega
  · have hU3' : U = 3 := by
      by_contra hne3
      have h4 : 4 * (j + 1) ≤ (j + 1) * U := by
        rw [mul_comm 4]; exact Nat.mul_le_mul_left (j + 1) (by clear * - hU3 hne3; omega)
      clear * - h4 hmul hch_lt hj0 hV3 hUV7 hj_K; omega
    subst hU3'
    have hj1 : j = 1 := by clear * - hmul hch_lt hj0 hV3 hUV7 hj_K; omega
    subst hj1
    have hV4 : V = 4 := by clear * - hmul hch_lt hV3 hUV7 hj_K; omega
    subst hV4
    have hf6 : f₀ = 6 := by clear * - hmul hch_lt hj_K; omega
    right; right; right; left
    refine ⟨rfl, rfl, Or.inl ⟨rfl, hf6, ?_⟩⟩
    rw [hf6, show 6 - 3 - (1 + 1) = 1 by decide] at h2; clear * - h2; omega

/-- Helper: characterizes `MID` failure when one side is constant `U` (`L₁ = U^{m₁}`, `L₂` not all `V`).
    Symmetrically used for BOTH `allB` (`L₁ = Lb, U = W₁`) and `allC` (`L₁ = Lc, U = V₁`)! -/
private lemma s3a_const_mid_fail_classify {f₀ U V j : ℕ} {L₁ L₂ : List ℕ}
    (hf₀4 : 4 ≤ f₀) (hU3 : 3 ≤ U) (hV3 : 3 ≤ V) (hUV7 : 7 ≤ U + V)
    (hs₂ : L₂.Pairwise (· ≤ ·)) (h2₂ : ∀ y ∈ L₂, 2 ≤ y) (hnot₂ : ∃ y ∈ L₂, y < V)
    (hall₁ : ∀ x ∈ L₁, x = U)
    (hj_lt : j < L₁.length) (hj_K : j < f₀ - 3) (hj₂_le : f₀ - 3 - j ≤ L₂.length)
    (hfail_j : maxSum L₁ j + (U - 1) ≤ minSum L₂ (f₀ - 3 - j) ∨ maxSum L₁ j + (U - 1) < f₀)
    (hfail_j1 : maxSum L₂ (f₀ - 3 - (j + 1)) + (V - 1) ≤ minSum L₁ (j + 1) ∨
                maxSum L₂ (f₀ - 3 - (j + 1)) + (V - 1) < f₀) :
    ((j + 1) * U - 1 ≤ minSum L₂ (f₀ - 3 - j) ∧
     maxSum L₂ (f₀ - 3 - (j + 1)) + (V - 1) ≤ (j + 1) * U) ∨
    (f₀ = 4 ∧ j = 0 ∧ ((U = 4 ∧ V ≤ 5) ∨ (U = 3 ∧ V = 4))) ∨
    (U = 3 ∧ V = 5 ∧ j = 1 ∧ f₀ = 6 ∧ ∀ y ∈ L₂, y = 2) ∨
    (U = 3 ∧ V = 4 ∧ ((j = 1 ∧ f₀ = 6 ∧ maxSum L₂ 1 ≤ 3) ∨ (j = 2 ∧ f₀ = 9 ∧ ∀ y ∈ L₂, y = 2))) ∨
    (U = 4 ∧ V = 3 ∧ j = 1 ∧ f₀ = 8 ∧ ∀ y ∈ L₂, y = 2) := by
  have hm₁_j := s3a_maxSum_const hall₁ (k := j) (by clear * - hj_lt; omega)
  have hm₁_j1 := s3a_minSum_const hall₁ (k := j + 1) (by clear * - hj_lt; omega)
  have hcm := s3a_minSum_le_maxSum_pred_add_pred hs₂ hnot₂ (j := f₀ - 3 - j) (by clear * - hj_K; omega) hj₂_le
  rw [show f₀ - 3 - j - 1 = f₀ - 3 - (j + 1) by clear * - hj_K; omega] at hcm
  rw [hm₁_j] at hfail_j
  rw [hm₁_j1] at hfail_j1
  have hmul_eq : j * U + U = (j + 1) * U := by ring
  rcases hfail_j1 with h2 | h2
  · rcases hfail_j with h1 | h1
    · left; exact ⟨by clear * - h1 hU3 hmul_eq; omega, h2⟩
    · exact s3a_const_mid_fail_le hf₀4 hU3 hV3 hUV7 hs₂ h2₂ hj_K hj₂_le
        (by clear * - h1 hU3 hmul_eq; omega) h2
  · have hmul : (j + 1) * U ≤ f₀ := by
      rcases hfail_j with h1 | h1
      · clear * - h1 h2 hcm hU3 hmul_eq; omega
      · clear * - h1 hU3 hmul_eq; omega
    exact s3a_const_mid_fail_lt hf₀4 hU3 hV3 hUV7 h2₂ hj_K hj₂_le hmul h2

/-- Helper: when `Lb = 2^{mB}, Lc = 3^{mC}, W₁ = 4, V₁ = 3, q = 6` (`M2` or `M3` standard form),
    `h1_w4b_M6_T` closes the case directly in 10 lines (`B_T' = {3}, C_T = {4}`). -/
private lemma s3a_allC_v3_w4_q6_M6
    {d p sA W₂ V₂ rB rC : ℕ} {Lb Lc : List ℕ}
    (hp5 : 5 ≤ p) (hsA2 : 2 ≤ sA) (hd_eq : p + 6 + 2 + sA = d)
    (hW24 : W₂ = 4) (hV23 : V₂ = 3) (hr_tot : rB + rC = 1)
    (hallB2 : ∀ x ∈ Lb, x = 2) (hallC3 : ∀ y ∈ Lc, y = 3)
    (hcard : Lb.length + Lc.length + rB + rC = p + 6 - 6)
    (hbsum : Lb.sum + 4 + W₂ + rB = d)
    (hcsum : Lc.sum + 3 + V₂ + 2 + rC = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ 6 ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = 4 ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate rB 1) ∧
      fullCycleType z = 3 ::ₘ V₂ ::ₘ (2 ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1)) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLb_rep : (Lb : Multiset ℕ) = Multiset.replicate Lb.length 2 := s3a_coe_replicate_of_all hallB2
  have hLc_rep : (Lc : Multiset ℕ) = Multiset.replicate Lc.length 3 := s3a_coe_replicate_of_all hallC3
  have hLb_sum : Lb.sum = 2 * Lb.length := by have := s3a_sum_const hallB2; omega
  have hLc_sum : Lc.sum = 3 * Lc.length := by have := s3a_sum_const hallC3; omega
  have hLb2 : 2 ≤ Lb.length := by clear * - hd_eq hbsum hLb_sum hW24 hp5 hsA2 hr_tot; omega
  have hLc2 : 2 ≤ Lc.length := by clear * - hd_eq hcsum hLc_sum hV23 hp5 hsA2 hr_tot; omega
  -- Apply `h1_w4b_M6_T` with y_M6 = z (3s!), z_M6 = y (4s & 2s!), B_T' = {3}, C_T = {4}, dT = 4!
  have hM6 := h1_w4b_M6_T (d := d) (p := p) (q := 6) (sA := sA) (dT := 4) (W := 3) (V := 4)
    (B_T' := {3}) (C_T := {4})
    (B_rem := 2 ::ₘ (Multiset.replicate (Lc.length - 2) 3 + Multiset.replicate rC 1))
    (C_rem := Multiset.replicate (Lb.length - 2) 2 + Multiset.replicate rB 1)
    (by decide) (by omega) (by decide) (by decide) hd_eq (by decide) (by omega)
    (fun x hx => by simp at hx; omega) (fun y hy => by simp at hy; omega) (by simp)
    (by simp) (by simp) (by simp)
    (fun x hx => by
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · decide
      · rcases Multiset.mem_add.mp hx with h | h
        · rw [Multiset.eq_of_mem_replicate h]; decide
        · rw [Multiset.eq_of_mem_replicate h])
    (fun y hy => by
      rcases Multiset.mem_add.mp hy with h | h
      · rw [Multiset.eq_of_mem_replicate h]; decide
      · rw [Multiset.eq_of_mem_replicate h])
    (by simp only [Multiset.sum_singleton, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        clear * - hcsum hLc_sum hV23 hLc2; omega)
    (by simp only [Multiset.sum_singleton, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        clear * - hbsum hLb_sum hW24 hLb2; omega)
    (by simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]
        clear * - hcard hLb2 hLc2; omega)
  rcases realizable_swap_bc hM6 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, hW24, hLb_rep]
    have hrep2 : 2 ::ₘ 2 ::ₘ Multiset.replicate (Lb.length - 2) 2 = Multiset.replicate Lb.length 2 := by
      conv_rhs => rw [show Lb.length = (Lb.length - 2) + 2 by omega]
      simp only [Multiset.replicate_succ]
    calc 4 ::ₘ 2 ::ₘ 2 ::ₘ ({4} + (Multiset.replicate (Lb.length - 2) 2 + Multiset.replicate rB 1))
        = 4 ::ₘ 4 ::ₘ ((2 ::ₘ 2 ::ₘ Multiset.replicate (Lb.length - 2) 2) + Multiset.replicate rB 1) := by
          simp only [← Multiset.singleton_add]; abel
      _ = 4 ::ₘ 4 ::ₘ (Multiset.replicate Lb.length 2 + Multiset.replicate rB 1) := by rw [hrep2]
  · rw [hfz, hV23, hLc_rep]
    have hrep3 : 3 ::ₘ 3 ::ₘ Multiset.replicate (Lc.length - 2) 3 = Multiset.replicate Lc.length 3 := by
      conv_rhs => rw [show Lc.length = (Lc.length - 2) + 2 by omega]
      simp only [Multiset.replicate_succ]
    calc 3 ::ₘ 3 ::ₘ 3 ::ₘ ({3} + (2 ::ₘ (Multiset.replicate (Lc.length - 2) 3 + Multiset.replicate rC 1)))
        = 3 ::ₘ 3 ::ₘ (2 ::ₘ ((3 ::ₘ 3 ::ₘ Multiset.replicate (Lc.length - 2) 3) + Multiset.replicate rC 1)) := by
          simp only [← Multiset.singleton_add]; abel
      _ = 3 ::ₘ 3 ::ₘ (2 ::ₘ (Multiset.replicate Lc.length 3 + Multiset.replicate rC 1)) := by rw [hrep3]

/-- Helper: when `Lb = 2^{mB}, Lc = 3^{mC}, W₁ = W₂ = 4, V₁ = V₂ = 3, q = 5, rB = 1, rC = 0` (`M3` standard form),
    `h1_w4b_M6_T` closes the case directly (`B_T' = 0, C_T = {1}, dT = 1`). -/
private lemma s3a_allC_v3_w4_q5_M6
    {d p sA W₂ V₂ : ℕ} {Lb Lc : List ℕ}
    (hp5 : 5 ≤ p) (hsA2 : 2 ≤ sA) (hd_eq : p + 5 + 2 + sA = d)
    (hW24 : W₂ = 4) (hV23 : V₂ = 3)
    (hallB2 : ∀ x ∈ Lb, x = 2) (hallC3 : ∀ y ∈ Lc, y = 3)
    (hc_ne : 1 ≤ Lc.length)
    (hcard : Lb.length + Lc.length + 1 + 0 = p + 5 - 6)
    (hbsum : Lb.sum + 4 + W₂ + 1 = d)
    (hcsum : Lc.sum + 3 + V₂ + 2 + 0 = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ 5 ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = 4 ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate 1 1) ∧
      fullCycleType z = 3 ::ₘ V₂ ::ₘ (2 ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate 0 1)) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLb_rep : (Lb : Multiset ℕ) = Multiset.replicate Lb.length 2 := s3a_coe_replicate_of_all hallB2
  have hLc_rep : (Lc : Multiset ℕ) = Multiset.replicate Lc.length 3 := s3a_coe_replicate_of_all hallC3
  have hLb_sum : Lb.sum = 2 * Lb.length := by have := s3a_sum_const hallB2; omega
  have hLc_sum : Lc.sum = 3 * Lc.length := by have := s3a_sum_const hallC3; omega
  have hLb2 : 2 ≤ Lb.length := by clear * - hd_eq hbsum hLb_sum hW24 hp5 hsA2; omega
  have hM6 := h1_w4b_M6_T (d := d) (p := p) (q := 5) (sA := sA) (dT := 1) (W := 3) (V := 4)
    (B_T' := 0) (C_T := {1})
    (B_rem := 2 ::ₘ Multiset.replicate (Lc.length - 1) 3)
    (C_rem := 4 ::ₘ Multiset.replicate (Lb.length - 2) 2)
    le_rfl (by omega) (by decide) (by decide) hd_eq (by decide) (by omega)
    (by simp) (fun y hy => by simp at hy; omega) (by simp)
    (by simp) (by simp) (by simp)
    (fun x hx => by
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · decide
      · rw [Multiset.eq_of_mem_replicate hx]; decide)
    (fun y hy => by
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · decide
      · rw [Multiset.eq_of_mem_replicate hy]; decide)
    (by simp only [Multiset.sum_zero, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
        clear * - hcsum hLc_sum hV23 hc_ne; omega)
    (by simp only [Multiset.sum_singleton, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
        clear * - hbsum hLb_sum hW24 hLb2; omega)
    (by simp only [Multiset.card_cons, Multiset.card_replicate]
        clear * - hcard hLb2 hc_ne; omega)
  rcases realizable_swap_bc hM6 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, hW24, hLb_rep]
    have hrep2 : 2 ::ₘ 2 ::ₘ Multiset.replicate (Lb.length - 2) 2 = Multiset.replicate Lb.length 2 := by
      conv_rhs => rw [show Lb.length = (Lb.length - 2) + 2 by omega]
      simp only [Multiset.replicate_succ]
    calc 4 ::ₘ 2 ::ₘ 2 ::ₘ ({1} + (4 ::ₘ Multiset.replicate (Lb.length - 2) 2))
        = 4 ::ₘ 4 ::ₘ ((2 ::ₘ 2 ::ₘ Multiset.replicate (Lb.length - 2) 2) + Multiset.replicate 1 1) := by
          simp only [Multiset.replicate_one, ← Multiset.singleton_add]; abel
      _ = 4 ::ₘ 4 ::ₘ (Multiset.replicate Lb.length 2 + Multiset.replicate 1 1) := by rw [hrep2]
  · rw [hfz, hV23, hLc_rep, Multiset.replicate_zero, add_zero, zero_add]
    have hrep3 : 3 ::ₘ Multiset.replicate (Lc.length - 1) 3 = Multiset.replicate Lc.length 3 := by
      conv_rhs => rw [show Lc.length = (Lc.length - 1) + 1 by omega]
      simp only [Multiset.replicate_succ]
    calc 3 ::ₘ 3 ::ₘ 3 ::ₘ (2 ::ₘ Multiset.replicate (Lc.length - 1) 3)
        = 3 ::ₘ 3 ::ₘ (2 ::ₘ (3 ::ₘ Multiset.replicate (Lc.length - 1) 3)) := by
          simp only [← Multiset.singleton_add]; abel
      _ = 3 ::ₘ 3 ::ₘ (2 ::ₘ Multiset.replicate Lc.length 3) := by rw [hrep3]

/-- Helper: contradiction when neither `q` nor `p` hits in `h1_r2_sbc1_keep_post_allB`. -/
private lemma s3a_allB_contra
    {d p q sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf s₂ rB rC : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (hs₂_le : s₂ ≤ sA)
    (hd_eq : p + q + 2 + sA = d)
    (hw₂_eq : w₂ = v₂ + c_leaf) (hs₂_eq : 2 + s₂ = w₂)
    (hw₂_lt : w₂ < W₂) (hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < V₂) (hc_pos : 1 ≤ c_leaf)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hW23 : 3 ≤ W₂) (hW4 : 4 ≤ W₁) (hV5_ge : 5 ≤ V₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hM1 : c_leaf = 1 ∧ W₂ = V₂ ∧ w₂ = W₂ - 1 ∧ v₂ = V₂ - 2 ∧ rB = 0 ∧ rC = 0)
    (hm1_no_res : ¬ (∀ y ∈ Lc, V₁ - 1 ≤ y))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hallB : ∀ x ∈ Lb, x = W₁) (hnotC : ∃ y ∈ Lc, y < V₁)
    (hb_ne : 1 ≤ Lb.length) (hc_ne : 1 ≤ Lc.length)
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d)
    (hLb_sum : Lb.sum = Lb.length * W₁)
    (hLc_sum_eq : Lc.sum + V₁ + 1 = (Lb.length + 1) * W₁)
    (hno_q : ∀ k, k ≤ Lb.length → k ≤ q - 3 → q - 3 - k ≤ Lc.length →
      ¬ (spLo (minSum Lb k) (minSum Lc (q - 3 - k)) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (q - 3 - k)) V₁ ∧
         q ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (q - 3 - k)) V₁))
    (hno_p : ∀ k, k ≤ Lb.length → k ≤ p - 3 → p - 3 - k ≤ Lc.length →
      ¬ (spLo (minSum Lb k) (minSum Lc (p - 3 - k)) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁ ∧
         p ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁)) :
    False := by
  have hV4 : 4 ≤ V₁ := by clear * - hV5_ge; omega
  have h1' : (Lb.length + 1) * W₁ = Lb.length * W₁ + W₁ := by ring
  have h2' : (Lb.length + 2) * W₁ = (Lb.length + 1) * W₁ + W₁ := by ring
  have hnot_tight_fn : ∀ f₀, 4 ≤ f₀ → ∀ k, k ≤ Lb.length → k ≤ f₀ - 3 → f₀ - 3 - k ≤ Lc.length →
      ¬ (maxSum Lb k + (W₁ - 1) = f₀ ∧ maxSum Lc (f₀ - 3 - k) + (V₁ - 1) = f₀) := by
    intro f₀ hf₀4 k hk1 hk2 hk3 ⟨h1, h2⟩
    rw [s3a_maxSum_const hallB hk1] at h1
    have hmc := maxSum_ge_two_mul hc2 hk3
    by_cases hk0 : k = 0
    · subst hk0; clear * - h1 h2 hmc hf₀4 hW4 hV4; omega
    · have hge4 : 4 * k ≤ k * W₁ := by rw [mul_comm]; exact Nat.mul_le_mul_left k hW4
      clear * - h1 h2 hmc hge4 hk0 hf₀4 hW4 hV4; omega
  have hch_ge_fn : ∀ f₀, 4 ≤ f₀ → ∀ j, j ≤ Lb.length → j ≤ f₀ - 3 → f₀ - 3 - j ≤ Lc.length →
      minSum Lb j ≤ minSum Lc (f₀ - 3 - j) → f₀ ≤ maxSum Lc (f₀ - 3 - j) + (V₁ - 1) := by
    intro f₀ hf₀4 j hj1 hj2 hj3 hle
    have h1 := s3a_minSum_ge_mul hb2 hj1
    have h2 := maxSum_ge_two_mul hc2 hj3
    have h3 := minSum_le_maxSum hsc hj3
    clear * - h1 h2 h3 hle hj2 hf₀4 hV4; omega
  have hq_end := s3a_q_endpoints_ok hq4 hqp hp5 hs₂_le hd_eq hw₂_eq hs₂_eq hw₂_lt hv₂1 hv₂_lt hc_pos
    hW3 hV3 hWV7 hW23 (Or.inr ⟨hM1.1, hM1.2.1, hM1.2.2.1⟩) hV23 hV21 (by clear * - hM1; omega)
    (Or.inl hM1.1) hsb hsc hb2 hc2 hb_ne hc_ne hcard hbsum hcsum
  have hq_sig := s3a_cross_fail_sig hq4 hW3 hV3 hWV7 hsb hsc hb2 hc2
    (by clear * - hcard hM1 hq4 hp5; omega) hno_q (hnot_tight_fn q hq4) (hch_ge_fn q hq4)
  rcases hq_sig with ⟨hL1, _, hL3⟩ | ⟨hR1, _, hR3⟩ | ⟨kq, hkq_lt, hkq_K, hkcq_le, _, _, hqf1, hqf2⟩
  · have h := hq_end.1 hL1; rcases hL3 with h1 | h1 <;> (clear * - h h1; omega)
  · have h := hq_end.2 hR1; rcases hR3 with h1 | h1 <;> (clear * - h h1; omega)
  · have hqc := s3a_const_mid_fail_classify hq4 hW3 hV3 hWV7 hsc hc2 hnotC hallB hkq_lt hkq_K hkcq_le hqf1 hqf2
    rcases hqc with ⟨hq_lb, hq_ub⟩ | ⟨hq4', _, hWVq4⟩ | ⟨hU3, _⟩ | ⟨hU3, _⟩ | ⟨_, hV3', _⟩
    · have hkq1 : W₁ ≤ (kq + 1) * W₁ := Nat.le_mul_of_pos_left W₁ (Nat.succ_pos kq)
      have hp_sig := s3a_cross_fail_sig (by clear * - hp5; omega) hW3 hV3 hWV7 hsb hsc hb2 hc2
        (by clear * - hcard hM1 hq4 hp5; omega) hno_p
        (hnot_tight_fn p (by clear * - hp5; omega)) (hch_ge_fn p (by clear * - hp5; omega))
      rcases hp_sig with ⟨hLp1, _, hLp3⟩ | ⟨hRp1, _, hRp3⟩ | ⟨kp, hkp_lt, hkp_K, hkcp_le, _, _, hpf1, hpf2⟩
      · rcases hLp3 with h1 | h2
        · have hV1_le : V₁ - 1 ≤ (kq + 1) * W₁ := by clear * - hq_ub; omega
          have hkp_add : (p - 3 - Lc.length) + (kq + 1) ≤ Lb.length := by
            clear * - hcard hM1 hLp1 hkq_K hkcq_le hq4 hp5; omega
          have hmul_add : (p - 3 - Lc.length) * W₁ + (kq + 1) * W₁ ≤ Lb.length * W₁ := by
            rw [← add_mul]; exact Nat.mul_le_mul_right W₁ hkp_add
          rw [s3a_minSum_const hallB (by clear * - hcard hM1 hLp1 hq4 hp5; omega)] at h1
          clear * - h1 hV1_le hmul_add hLc_sum_eq h1' hW3 hV3; omega
        · clear * - h2 hcsum hd_eq hs₂_le hs₂_eq hM1 hq4; omega
      · rcases hRp3 with h1 | h2
        · have hkcs : (q - 3 - kq) + (p - 3 - Lb.length) ≤ Lc.length := by
            clear * - hcard hM1 hkq_K hRp1 hq4 hp5; omega
          have hc := minSum_add_maxSum_compl Lc hkcq_le
          have hm1 : minSum Lc (p - 3 - Lb.length) ≤ maxSum Lc (p - 3 - Lb.length) :=
            minSum_le_maxSum hsc (by clear * - hkcs; omega)
          have hm2 : maxSum Lc (p - 3 - Lb.length) ≤ maxSum Lc (Lc.length - (q - 3 - kq)) :=
            maxSum_mono Lc (by clear * - hkcs; omega)
          clear * - hc hm1 hm2 hq_lb h1 hLb_sum hLc_sum_eq h1' hkq1 hW4 hV3; omega
        · clear * - h2 hbsum hd_eq hs₂_le hs₂_eq hM1 hq4; omega
      · have hpc := s3a_const_mid_fail_classify (by clear * - hp5; omega) hW3 hV3 hWV7 hsc hc2 hnotC hallB
          hkp_lt hkp_K hkcp_le hpf1 hpf2
        rcases hpc with ⟨hp_lb, hp_ub⟩ | ⟨hp4', _⟩ | ⟨hU3, _⟩ | ⟨hU3, _⟩ | ⟨_, hV3', _⟩
        · have hkp1 : W₁ ≤ (kp + 1) * W₁ := Nat.le_mul_of_pos_left W₁ (Nat.succ_pos kp)
          set kcq := q - 3 - kq; set kcp := p - 3 - kp
          have htot : (kq + kp) + (kcq + kcp) = Lb.length + Lc.length := by
            clear * - hcard hM1 hkq_K hkp_K hq4 hp5; omega
          by_cases hs_ge0 : Lb.length ≤ kq + kp
          · have hkcs : kcq + kcp ≤ Lc.length := by clear * - htot hs_ge0; omega
            have hc := minSum_add_maxSum_compl Lc hkcq_le
            have hm1 : minSum Lc kcp ≤ maxSum Lc kcp := minSum_le_maxSum hsc hkcp_le
            have hm2 : maxSum Lc kcp ≤ maxSum Lc (Lc.length - kcq) := maxSum_mono Lc (by clear * - hkcs; omega)
            have hmul : (Lb.length + 2) * W₁ ≤ (kq + 1) * W₁ + (kp + 1) * W₁ := by
              rw [← add_mul]; exact Nat.mul_le_mul_right W₁ (by clear * - hs_ge0; omega)
            clear * - hc hm1 hm2 hq_lb hp_lb hmul h2' hkq1 hkp1 hLc_sum_eq hW4 hV3; omega
          · by_cases hs_m1 : kq + kp = Lb.length - 1
            · have hsp2_c : ∃ y ∈ Lc, y + 2 ≤ V₁ := by
                by_contra h0; push Not at h0
                exact hm1_no_res (fun y hy => by have := h0 y hy; clear * - this; omega)
              have hstep2 := s3a_minSum_le_maxSum_pred_add_sub2 hsc hsp2_c (j := kcp)
                (by clear * - hkp_K; omega) hkcp_le
              have hc := minSum_add_maxSum_compl Lc hkcq_le
              rw [show Lc.length - kcq = kcp - 1 by clear * - htot hs_m1 hb_ne hkp_K; omega] at hc
              have hmul : (Lb.length + 1) * W₁ = (kq + 1) * W₁ + (kp + 1) * W₁ := by
                rw [← add_mul, show kq + 1 + (kp + 1) = Lb.length + 1 by clear * - hs_m1 hb_ne; omega]
              clear * - hc hstep2 hq_lb hp_lb hmul hkq1 hkp1 hLc_sum_eq hW4 hV3; omega
            · have hkcs : Lc.length ≤ (kcq - 1) + (kcp - 1) := by
                clear * - htot hs_ge0 hs_m1 hkq_K hkp_K; omega
              have hc := minSum_add_maxSum_compl Lc (k := Lc.length - (kcq - 1)) (Nat.sub_le _ _)
              rw [show Lc.length - (Lc.length - (kcq - 1)) = kcq - 1 by clear * - hkcq_le hkq_K; omega] at hc
              have hm1 := minSum_le_maxSum hsc (k := Lc.length - (kcq - 1)) (Nat.sub_le _ _)
              have hm2 : maxSum Lc (Lc.length - (kcq - 1)) ≤ maxSum Lc (kcp - 1) :=
                maxSum_mono Lc (by clear * - hkcs; omega)
              have hmul : (kq + 1) * W₁ + (kp + 1) * W₁ ≤ Lb.length * W₁ := by
                rw [← add_mul]; exact Nat.mul_le_mul_right W₁ (by clear * - hs_ge0 hs_m1; omega)
              have hqu' : maxSum Lc (kcq - 1) + (V₁ - 1) ≤ (kq + 1) * W₁ := by
                simpa [kcq, show q - 3 - (kq + 1) = q - 3 - kq - 1 by clear * - hkq_K; omega] using hq_ub
              have hpu' : maxSum Lc (kcp - 1) + (V₁ - 1) ≤ (kp + 1) * W₁ := by
                simpa [kcp, show p - 3 - (kp + 1) = p - 3 - kp - 1 by clear * - hkp_K; omega] using hp_ub
              clear * - hc hm1 hm2 hqu' hpu' hmul h1' hLc_sum_eq hW4 hV3; omega
        · clear * - hp4' hp5; omega
        · clear * - hU3 hW4; omega
        · clear * - hU3 hW4; omega
        · clear * - hV3' hV4; omega
    · have hW4' : W₁ = 4 := by rcases hWVq4 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (clear * - h1 hW4; omega)
      have hV5 : V₁ = 5 := by
        rcases hWVq4 with ⟨_, h2⟩ | ⟨h1, _⟩
        · clear * - h2 hV5_ge; omega
        · clear * - h1 hW4; omega
      subst hq4' hW4' hV5
      have hLc_eq : Lc.sum = 4 * Lb.length - 2 := by clear * - hLc_sum_eq; omega
      have hLc2 := s3a_sum_ge_two_len hc2
      have hkb : Lb.length - 1 ≤ Lb.length := Nat.sub_le _ _
      have hk_K : Lb.length - 1 ≤ p - 3 := by clear * - hcard hM1 hc_ne hb_ne hp5; omega
      have hkc : p - 3 - (Lb.length - 1) = Lc.length := by clear * - hcard hM1 hc_ne hb_ne hp5; omega
      apply hno_p (Lb.length - 1) hkb hk_K (by clear * - hkc; omega)
      rw [hkc, s3a_minSum_const hallB hkb, s3a_maxSum_const hallB hkb]
      have hmin_c : minSum Lc Lc.length = Lc.sum := by simp [minSum]
      have hmax_c : maxSum Lc Lc.length = Lc.sum := by simp [maxSum]
      rw [hmin_c, hmax_c]
      refine ⟨s3a_spLo_le_spHi (by decide) (by decide) (by decide) le_rfl le_rfl
        (by clear * - hLc_eq hb_ne; omega) (by clear * - hLc_eq hb_ne; omega), ?_⟩
      unfold spHi
      clear * - hLc_eq hLc2 hcard hM1 hb_ne hc_ne hp5; omega
    · clear * - hU3 hW4; omega
    · clear * - hU3 hW4; omega
    · clear * - hV3' hV4; omega

/-- Closes `allB` (`Lb = W₁^{mB}`, `Lc` not all `V₁`) — which in Branch A standard form ONLY arises from `S4_M1_FB`! -/
private lemma h1_r2_sbc1_keep_post_allB
    {d p q sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf s₂ rB rC : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (_hsA2 : 2 ≤ sA) (hs₂_le : s₂ ≤ sA)
    (hd_eq : p + q + 2 + sA = d)
    (hw₂_eq : w₂ = v₂ + c_leaf) (hs₂_eq : 2 + s₂ = w₂)
    (hw₂_lt : w₂ < W₂) (hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < V₂) (hc_pos : 1 ≤ c_leaf)
    (hwv₁' : 3 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hW23 : 3 ≤ W₂) (hW4 : 4 ≤ W₁) (hV5_ge : 5 ≤ V₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hM1 : c_leaf = 1 ∧ W₂ = V₂ ∧ w₂ = W₂ - 1 ∧ v₂ = V₂ - 2 ∧ rB = 0 ∧ rC = 0)
    (hm1_no_res : ¬ (∀ y ∈ Lc, V₁ - 1 ≤ y))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hallB : ∀ x ∈ Lb, x = W₁) (hnotC : ∃ y ∈ Lc, y < V₁)
    (hb_ne : 1 ≤ Lb.length) (hc_ne : 1 ≤ Lc.length)
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate rB 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (c_leaf ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1)) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLb_sum : Lb.sum = Lb.length * W₁ := s3a_sum_const hallB
  have hLc_sum_eq : Lc.sum + V₁ + 1 = (Lb.length + 1) * W₁ := by
    nlinarith only [hbsum, hcsum, hLb_sum, hM1]
  have hm1_ok : 1 ≤ rB + rC ∨ (W₂ - w₂ = 1 ∧ V₂ - v₂ = 2) ∨ (V₂ - v₂ = 1 ∧ W₂ - w₂ = 2) :=
    Or.inr (Or.inl ⟨by clear * - hM1 hW23; omega, by clear * - hM1 hV23; omega⟩)
  have hslack : (w₂ + v₂) + 3 ≤ W₂ + V₂ := by clear * - hwv₁' hw₂_lt hv₂_lt; omega
  by_cases hq_hit : ∃ k, k ≤ Lb.length ∧ k ≤ q - 3 ∧ q - 3 - k ≤ Lc.length ∧
      spLo (minSum Lb k) (minSum Lc (q - 3 - k)) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (q - 3 - k)) V₁ ∧
      q ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (q - 3 - k)) V₁
  · rcases hq_hit with ⟨k, h1, h2, h3, hovl, hhi⟩
    rcases h1_r2_sbc1_keep_sp_apply (f₀ := q) (f₁ := p) hq4 (by clear * - hp5; omega) hs₂_le
      (by clear * - hd_eq; omega) hw₂_eq hs₂_eq hw₂_lt hv₂1 hv₂_lt hc_pos hwv₁' hW3 hV3 hWV7
      (by clear * - hM1; omega) hslack hsb hsc hb2 hc2 hble hcle (by clear * - hcard; omega)
      hbsum hcsum hm1_ok (Or.inl hallB) h1 h2 h3 hovl hhi with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap q p], hfy, hfz, hxyz, htr⟩
  · by_cases hp_hit : ∃ k, k ≤ Lb.length ∧ k ≤ p - 3 ∧ p - 3 - k ≤ Lc.length ∧
        spLo (minSum Lb k) (minSum Lc (p - 3 - k)) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁ ∧
        p ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁
    · rcases hp_hit with ⟨k, h1, h2, h3, hovl, hhi⟩
      exact h1_r2_sbc1_keep_sp_apply (f₀ := p) (f₁ := q) (by clear * - hp5; omega) hq4 hs₂_le hd_eq
        hw₂_eq hs₂_eq hw₂_lt hv₂1 hv₂_lt hc_pos hwv₁' hW3 hV3 hWV7 (by clear * - hM1; omega)
        hslack hsb hsc hb2 hc2 hble hcle hcard hbsum hcsum hm1_ok (Or.inl hallB) h1 h2 h3 hovl hhi
    · exact False.elim (s3a_allB_contra hq4 hqp hp5 hs₂_le hd_eq hw₂_eq hs₂_eq hw₂_lt hv₂1 hv₂_lt
        hc_pos hW3 hV3 hWV7 hW23 hW4 hV5_ge hV23 hV21 hM1 hm1_no_res hsb hsc hb2 hc2 hallB hnotC
        hb_ne hc_ne hcard hbsum hcsum hLb_sum hLc_sum_eq
        (fun k h1 h2 h3 h => hq_hit ⟨k, h1, h2, h3, h.1, h.2⟩)
        (fun k h1 h2 h3 h => hp_hit ⟨k, h1, h2, h3, h.1, h.2⟩))

/-- Helper for `h1_r2_sbc1_keep_post_allC`: eliminates `q = 4` (`(V₁ = 4, W₁ ≤ 5)` or `(V₁ = 3, W₁ = 4)`). -/
private lemma s3a_allC_kill_q4
    {d p q sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf rB rC : ℕ} {Lb Lc : List ℕ}
    (hp5 : 5 ≤ p) (hsA2 : 2 ≤ sA) (hd_eq : p + q + 2 + sA = d)
    (hW4 : 4 ≤ W₁) (hW21 : W₂ ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hmove_type : (c_leaf = 1 ∧ W₂ = V₂ ∧ w₂ = W₂ - 1 ∧ v₂ = V₂ - 2 ∧ rB = 0 ∧ rC = 0) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 0 ∧ rC = 1) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 1 ∧ rC = 0))
    (hM1_guard : rB + rC = 0 → V₂ < V₁ ∧ ¬ (∀ x ∈ Lb, W₁ - 1 ≤ x))
    (hM1_5W : rB + rC = 0 → 5 ≤ W₁)
    (hM1_45_guard : rB + rC = 0 → q = 4 → W₁ = 5 → V₁ = 4 → ∃ x ∈ Lb, x ≤ 3)
    (hno_r1_44 : rB = 0 → rC = 1 → q = 4 → W₁ = 4 → V₁ = 4 → V₂ = 3)
    (hsb : Lb.Pairwise (· ≤ ·)) (hb2 : ∀ x ∈ Lb, 2 ≤ x)
    (hallC : ∀ y ∈ Lc, y = V₁) (hb_ne : 1 ≤ Lb.length) (hc_ne : 1 ≤ Lc.length)
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d)
    (hLc_sum : Lc.sum = Lc.length * V₁)
    (hLb_eq : Lb.sum + W₁ + W₂ + rB = (Lc.length + 1) * V₁ + V₂ + c_leaf + rC)
    (hno_p : ∀ k, k ≤ Lb.length → k ≤ p - 3 → p - 3 - k ≤ Lc.length →
      ¬ (spLo (minSum Lb k) (minSum Lc (p - 3 - k)) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁ ∧
         p ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁))
    (hq4' : q = 4) (hVWq4 : (V₁ = 4 ∧ W₁ ≤ 5) ∨ (V₁ = 3 ∧ W₁ = 4)) :
    False := by
  have hLb2 := s3a_sum_ge_two_len hb2
  have hmin_b : minSum Lb Lb.length = Lb.sum := by simp [minSum]
  have hmax_b : maxSum Lb Lb.length = Lb.sum := by simp [maxSum]
  rcases hmove_type with ⟨hc1, hWV, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩
  · have hW5 : W₁ = 5 := by
      have h5 := hM1_5W (by clear * - hrB hrC; omega)
      rcases hVWq4 with ⟨_, h⟩ | ⟨_, h⟩ <;> (clear * - h5 h; omega)
    have hV4 : V₁ = 4 := by
      rcases hVWq4 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · clear * - h2 hW5; omega
    have h3b := hM1_45_guard (by clear * - hrB hrC; omega) hq4' hW5 hV4
    have hV23' : V₂ = 3 := by have := (hM1_guard (by clear * - hrB hrC; omega)).1; clear * - this hV23 hV4; omega
    subst hq4' hV4 hW5
    have hLb_eq' : Lb.sum = 4 * Lc.length := by clear * - hLb_eq hV23' hc1 hWV hrB hrC; omega
    have hbh_m : 4 * Lc.length - 3 ≤ maxSum Lb (Lb.length - 1) := by
      have hc := minSum_add_maxSum_compl Lb (k := 1) hb_ne
      have hmin1 : minSum Lb 1 ≤ 3 := by
        rcases h3b with ⟨x, hx, hx3⟩
        cases Lb with
        | nil => simp at hx
        | cons a tl =>
          simp only [minSum, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
          rcases List.mem_cons.mp hx with rfl | hxtl
          · exact hx3
          · have := (List.pairwise_cons.mp hsb).1 x hxtl; clear * - this hx3; omega
      clear * - hc hmin1 hLb_eq'; omega
    have hbl_m : minSum Lb (Lb.length - 1) ≤ 4 * Lc.length - 2 := by
      have := s3a_minSum_add_two_compl_le hb2 (k := Lb.length - 1) (Nat.sub_le _ _)
      clear * - this hLb_eq' hb_ne; omega
    apply hno_p (Lb.length - 1) (Nat.sub_le _ _) (by clear * - hcard hrB hrC hc_ne hb_ne; omega)
      (by clear * - hcard hrB hrC hc_ne hb_ne; omega)
    rw [show p - 3 - (Lb.length - 1) = Lc.length by clear * - hcard hrB hrC hc_ne hb_ne; omega,
      s3a_minSum_const hallC le_rfl, s3a_maxSum_const hallC le_rfl]
    refine ⟨s3a_spLo_le_spHi (by decide) (by decide) (by decide)
      (minSum_le_maxSum hsb (Nat.sub_le _ _)) le_rfl
      (by clear * - hbl_m; omega) (by clear * - hbh_m hc_ne; omega), ?_⟩
    unfold spHi
    clear * - hbh_m hLb_eq' hLb2 hcard hrB hrC hp5 hc_ne; omega
  · apply hno_p Lb.length le_rfl (by clear * - hcard hrB hrC hq4'; omega) (by clear * - hcard hrB hrC hq4'; omega)
    rw [show p - 3 - Lb.length = Lc.length by clear * - hcard hrB hrC hq4'; omega,
      hmin_b, hmax_b, s3a_minSum_const hallC le_rfl, s3a_maxSum_const hallC le_rfl]
    rcases hVWq4 with ⟨rfl, hWle5⟩ | ⟨rfl, rfl⟩
    · by_cases hW5 : W₁ = 5
      · subst hW5
        have hdiff : Lb.sum + W₂ = 4 * Lc.length + V₂ + c_leaf := by clear * - hLb_eq hrB hrC; omega
        refine ⟨s3a_spLo_le_spHi (by decide) (by decide) (by decide) le_rfl le_rfl
          (by clear * - hdiff hV21 hc2W; omega) (by clear * - hdiff hW21 hV23 hc2'; omega), ?_⟩
        unfold spHi
        clear * - hdiff hLb2 hcard hrB hrC hq4' hp5 hW21 hV21 hV23 hc2' hc2W hc_ne; omega
      · have hW4' : W₁ = 4 := by clear * - hW4 hWle5 hW5; omega
        have hV23' := hno_r1_44 hrB hrC hq4' hW4' rfl
        subst hW4'
        have hW24 : W₂ = 4 := by clear * - hc2' hc2W hW21; omega
        have hc2_eq : c_leaf = 2 := by clear * - hc2' hc2W hW24; omega
        have hdiff : Lb.sum = 4 * Lc.length + 2 := by clear * - hLb_eq hW24 hc2_eq hV23' hrB hrC; omega
        refine ⟨s3a_spLo_le_spHi (by decide) (by decide) (by decide) le_rfl le_rfl
          (by clear * - hdiff; omega) (by clear * - hdiff; omega), ?_⟩
        unfold spHi
        clear * - hdiff hLb2 hcard hrB hrC hq4' hp5 hc_ne; omega
    · have hW24 : W₂ = 4 := by clear * - hc2' hc2W hW21; omega
      have hc2_eq : c_leaf = 2 := by clear * - hc2' hc2W hW24; omega
      have hV23' : V₂ = 3 := by clear * - hV23 hV21; omega
      have hdiff : Lb.sum = 3 * Lc.length + 1 := by clear * - hLb_eq hW24 hc2_eq hV23' hrB hrC; omega
      have hp_ub : p ≤ 3 * Lc.length + 1 := by
        clear * - hd_eq hcsum hLc_sum hsA2 hq4' hV23' hc2_eq hrC; omega
      refine ⟨s3a_spLo_le_spHi (by decide) (by decide) (by decide) le_rfl le_rfl
        (by clear * - hdiff; omega) (by clear * - hdiff; omega), ?_⟩
      unfold spHi
      clear * - hdiff hp_ub; omega
  · apply hno_p Lb.length le_rfl (by clear * - hcard hrB hrC hq4'; omega) (by clear * - hcard hrB hrC hq4'; omega)
    rw [show p - 3 - Lb.length = Lc.length by clear * - hcard hrB hrC hq4'; omega,
      hmin_b, hmax_b, s3a_minSum_const hallC le_rfl, s3a_maxSum_const hallC le_rfl]
    rcases hVWq4 with ⟨rfl, hWle5⟩ | ⟨rfl, rfl⟩
    · by_cases hW5 : W₁ = 5
      · subst hW5
        have hdiff : Lb.sum + W₂ + 2 = 4 * Lc.length + V₂ + c_leaf := by clear * - hLb_eq hrB hrC; omega
        refine ⟨s3a_spLo_le_spHi (by decide) (by decide) (by decide) le_rfl le_rfl
          (by clear * - hdiff hV21 hc2W; omega) (by clear * - hdiff hW21 hV23 hc2'; omega), ?_⟩
        unfold spHi
        clear * - hdiff hLb2 hcard hrB hrC hq4' hp5 hW21 hV21 hV23 hc2' hc2W hc_ne; omega
      · have hW4' : W₁ = 4 := by clear * - hW4 hWle5 hW5; omega
        subst hW4'
        have hW24 : W₂ = 4 := by clear * - hc2' hc2W hW21; omega
        have hc2_eq : c_leaf = 2 := by clear * - hc2' hc2W hW24; omega
        have hdiff : Lb.sum + 3 = 4 * Lc.length + V₂ := by clear * - hLb_eq hW24 hc2_eq hrB hrC; omega
        refine ⟨s3a_spLo_le_spHi (by decide) (by decide) (by decide) le_rfl le_rfl
          (by clear * - hdiff hV21; omega) (by clear * - hdiff hV23; omega), ?_⟩
        unfold spHi
        clear * - hdiff hLb2 hcard hrB hrC hq4' hp5 hV23 hV21 hc_ne; omega
    · have hW24 : W₂ = 4 := by clear * - hc2' hc2W hW21; omega
      have hc2_eq : c_leaf = 2 := by clear * - hc2' hc2W hW24; omega
      have hV23' : V₂ = 3 := by clear * - hV23 hV21; omega
      have hdiff : Lb.sum + 1 = 3 * Lc.length := by clear * - hLb_eq hW24 hc2_eq hV23' hrB hrC; omega
      have hp_ub : p ≤ 3 * Lc.length := by
        clear * - hd_eq hcsum hLc_sum hsA2 hq4' hV23' hc2_eq hrC; omega
      refine ⟨s3a_spLo_le_spHi (by decide) (by decide) (by decide) le_rfl le_rfl
        (by clear * - hdiff; omega) (by clear * - hdiff; omega), ?_⟩
      unfold spHi
      clear * - hdiff hp_ub hc_ne; omega

/-- Helper for `h1_r2_sbc1_keep_post_allC`: eliminates `(V₁ = 3, W₁ = 5, q = 6, Lb all 2s)`. -/
private lemma s3a_allC_kill_v3_w5
    {d p q sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf rB rC : ℕ} {Lb Lc : List ℕ}
    (hqp : q ≤ p) (hsA2 : 2 ≤ sA) (hd_eq : p + q + 2 + sA = d)
    (_hc_pos : 1 ≤ c_leaf) (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (_hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁) (hr_le1 : rB + rC ≤ 1)
    (hmove_type : (c_leaf = 1 ∧ W₂ = V₂ ∧ w₂ = W₂ - 1 ∧ v₂ = V₂ - 2 ∧ rB = 0 ∧ rC = 0) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 0 ∧ rC = 1) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 1 ∧ rC = 0))
    (hM1_guard : rB + rC = 0 → V₂ < V₁ ∧ ¬ (∀ x ∈ Lb, W₁ - 1 ≤ x))
    (hnot_all_z : V₂ < V₁ ∨ c_leaf < V₁)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hnotB : ∃ x ∈ Lb, x < W₁) (hallC : ∀ y ∈ Lc, y = V₁)
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d)
    (hLc_sum : Lc.sum = Lc.length * V₁)
    (hLb_eq : Lb.sum + W₁ + W₂ + rB = (Lc.length + 1) * V₁ + V₂ + c_leaf + rC)
    (hno_p : ∀ k, k ≤ Lb.length → k ≤ p - 3 → p - 3 - k ≤ Lc.length →
      ¬ (spLo (minSum Lb k) (minSum Lc (p - 3 - k)) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁ ∧
         p ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁))
    (hnot_tight_p : ∀ k, k ≤ Lb.length → k ≤ p - 3 → p - 3 - k ≤ Lc.length →
      ¬ (maxSum Lb k + (W₁ - 1) = p ∧ maxSum Lc (p - 3 - k) + (V₁ - 1) = p))
    (hch_ge_p : ∀ j, j ≤ Lb.length → j ≤ p - 3 → p - 3 - j ≤ Lc.length →
      minSum Lb j ≤ minSum Lc (p - 3 - j) → p ≤ maxSum Lc (p - 3 - j) + (V₁ - 1))
    (hV3' : V₁ = 3) (hW5 : W₁ = 5) (hq6 : q = 6) (hallB2 : ∀ x ∈ Lb, x = 2) :
    False := by
  subst hV3' hW5 hq6
  have hLb2_eq : Lb.sum = 2 * Lb.length := by have := s3a_sum_const hallB2; clear * - this; omega
  have hm23 : 2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ rB + rC = 1 := by
    rcases hmove_type with ⟨_, _, _, _, hrB, hrC⟩ | ⟨h1, h2, _, _, hrB, hrC⟩ | ⟨h1, h2, _, _, hrB, hrC⟩
    · have := (hM1_guard (by clear * - hrB hrC; omega)).1; clear * - this hV23; omega
    · exact ⟨h1, h2, by clear * - hrB hrC; omega⟩
    · exact ⟨h1, h2, by clear * - hrB hrC; omega⟩
  have hp7 : 7 ≤ p := by
    by_contra hlt
    have hp6 : p = 6 := by clear * - hlt hqp; omega
    clear * - hd_eq hbsum hcsum hLb2_eq hLc_sum hcard hp6 hsA2 hW21 hV21 hV23 hm23 hnot_all_z; omega
  have hp_sig := s3a_cross_fail_sig (by clear * - hp7; omega) hW3 hV3 hWV7 hsb hsc hb2 hc2
    (by clear * - hcard hr_le1 hp7; omega) hno_p hnot_tight_p hch_ge_p
  rcases hp_sig with ⟨hLp1, _, hLp3⟩ | ⟨hRp1, _, hRp3⟩ | ⟨kp, hkp_lt, hkp_K, hkcp_le, _, _, hpf1, hpf2⟩
  · rw [s3a_minSum_const hallB2 (by clear * - hcard hr_le1 hp7 hLp1; omega)] at hLp3
    clear * - hLp1 hLp3 hLc_sum hLb2_eq hLb_eq hcard hV21 hW21 hV23 hm23 hp7; omega
  · rw [s3a_minSum_const hallC (by clear * - hcard hr_le1 hp7 hRp1; omega)] at hRp3
    clear * - hRp1 hRp3 hLc_sum hLb2_eq hLb_eq hcard hV21 hW21 hV23 hm23 hp7; omega
  · set jp := p - 3 - (kp + 1)
    have hjp_b : p - 3 - jp = kp + 1 := by clear * - hkp_K; omega
    have hjp_b1 : p - 3 - (jp + 1) = kp := by clear * - hkp_K; omega
    have hjp_c1 : jp + 1 = p - 3 - kp := by clear * - hkp_K; omega
    have hpc := s3a_const_mid_fail_classify (f₀ := p) (j := jp) (by clear * - hp7; omega) hV3 hW3 (by clear * - hWV7; omega)
      hsb hb2 hnotB hallC (by clear * - hkcp_le hjp_c1; omega) (by clear * - hjp_c1 hkp_K; omega)
      (by clear * - hjp_b hkp_lt; omega) (by rw [hjp_b]; exact hpf2) (by rw [hjp_b1, hjp_c1]; exact hpf1)
    rcases hpc with ⟨hp_lb, hp_ub⟩ | ⟨hp4', _⟩ | ⟨_, _, _, hp6, _⟩ | ⟨_, hW4', _⟩ | ⟨hV4, _⟩
    · rw [s3a_minSum_const hallB2 (by clear * - hjp_b hkp_lt; omega)] at hp_lb
      rw [s3a_maxSum_const hallB2 (by clear * - hjp_b1 hkp_lt; omega)] at hp_ub
      clear * - hp_lb hp_ub hjp_b hjp_b1; omega
    · clear * - hp4' hp7; omega
    · clear * - hp6 hp7; omega
    · clear * - hW4'; omega
    · clear * - hV4; omega

/-- Helper for `h1_r2_sbc1_keep_post_allC`: eliminates `(V₁ = 3, W₁ = 4, Lb all 2s, q = 9)`. -/
private lemma s3a_allC_kill_v3_w4_q9
    {p q W₁ W₂ V₁ V₂ w₂ v₂ c_leaf rB rC : ℕ} {Lb Lc : List ℕ}
    (hqp : q ≤ p) (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hW21 : W₂ ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁) (hr_le1 : rB + rC ≤ 1)
    (hmove_type : (c_leaf = 1 ∧ W₂ = V₂ ∧ w₂ = W₂ - 1 ∧ v₂ = V₂ - 2 ∧ rB = 0 ∧ rC = 0) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 0 ∧ rC = 1) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 1 ∧ rC = 0))
    (hM1_guard : rB + rC = 0 → V₂ < V₁ ∧ ¬ (∀ x ∈ Lb, W₁ - 1 ≤ x))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hnotB : ∃ x ∈ Lb, x < W₁) (hallC : ∀ y ∈ Lc, y = V₁)
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (hLc_sum : Lc.sum = Lc.length * V₁)
    (hLb_eq : Lb.sum + W₁ + W₂ + rB = (Lc.length + 1) * V₁ + V₂ + c_leaf + rC)
    (hno_p : ∀ k, k ≤ Lb.length → k ≤ p - 3 → p - 3 - k ≤ Lc.length →
      ¬ (spLo (minSum Lb k) (minSum Lc (p - 3 - k)) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁ ∧
         p ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁))
    (hnot_tight_p : ∀ k, k ≤ Lb.length → k ≤ p - 3 → p - 3 - k ≤ Lc.length →
      ¬ (maxSum Lb k + (W₁ - 1) = p ∧ maxSum Lc (p - 3 - k) + (V₁ - 1) = p))
    (hch_ge_p : ∀ j, j ≤ Lb.length → j ≤ p - 3 → p - 3 - j ≤ Lc.length →
      minSum Lb j ≤ minSum Lc (p - 3 - j) → p ≤ maxSum Lc (p - 3 - j) + (V₁ - 1))
    (hV3' : V₁ = 3) (hW4' : W₁ = 4) (hallB2 : ∀ x ∈ Lb, x = 2) (hq9 : q = 9) :
    False := by
  subst hV3' hW4' hq9
  have hr1 : rB + rC = 1 := by
    by_contra h0
    have := (hM1_guard (by clear * - h0 hr_le1; omega)).1; clear * - this hV23; omega
  have hLb2_eq : Lb.sum = 2 * Lb.length := by have := s3a_sum_const hallB2; clear * - this; omega
  have h5mB : 5 * Lb.length + 2 * rB = 3 * (p + 2) + 1 := by
    rcases hmove_type with ⟨_, _, _, _, h1, h2⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩
    · clear * - hr1 h1 h2; omega
    · have hW24 : W₂ = 4 := by clear * - hc2' hc2W hW21; omega
      have hc2_eq : c_leaf = 2 := by clear * - hc2' hc2W hW24; omega
      have hV23' : V₂ = 3 := by clear * - hV23 hV21; omega
      clear * - hLb_eq hLb2_eq hcard hW24 hc2_eq hV23' hrB hrC; omega
    · have hW24 : W₂ = 4 := by clear * - hc2' hc2W hW21; omega
      have hc2_eq : c_leaf = 2 := by clear * - hc2' hc2W hW24; omega
      have hV23' : V₂ = 3 := by clear * - hV23 hV21; omega
      clear * - hLb_eq hLb2_eq hcard hW24 hc2_eq hV23' hrB hrC; omega
  have hp_sig := s3a_cross_fail_sig (by clear * - hqp; omega) hW3 hV3 hWV7 hsb hsc hb2 hc2
    (by clear * - hcard hr1 hqp; omega) hno_p hnot_tight_p hch_ge_p
  rcases hp_sig with ⟨hLp1, _, hLp3⟩ | ⟨hRp1, _, hRp3⟩ | ⟨kp, hkp_lt, hkp_K, hkcp_le, _, _, hpf1, hpf2⟩
  · rw [s3a_minSum_const hallB2 (by clear * - hcard hr1 hqp hLp1; omega)] at hLp3
    clear * - hLp1 hLp3 hLc_sum hLb2_eq h5mB hcard hr1 hqp; omega
  · rw [s3a_minSum_const hallC (by clear * - hcard hr1 hqp hRp1; omega)] at hRp3
    clear * - hRp1 hRp3 hLc_sum hLb2_eq h5mB hcard hr1 hqp; omega
  · set jp := p - 3 - (kp + 1)
    have hjp_b : p - 3 - jp = kp + 1 := by clear * - hkp_K; omega
    have hjp_b1 : p - 3 - (jp + 1) = kp := by clear * - hkp_K; omega
    have hjp_c1 : jp + 1 = p - 3 - kp := by clear * - hkp_K; omega
    have hpc := s3a_const_mid_fail_classify (f₀ := p) (j := jp) (by clear * - hqp; omega) hV3 hW3 (by clear * - hWV7; omega)
      hsb hb2 hnotB hallC (by clear * - hkcp_le hjp_c1; omega) (by clear * - hjp_c1 hkp_K; omega)
      (by clear * - hjp_b hkp_lt; omega) (by rw [hjp_b]; exact hpf2) (by rw [hjp_b1, hjp_c1]; exact hpf1)
    rcases hpc with ⟨hp_lb, hp_ub⟩ | ⟨hp4', _⟩ | ⟨_, hW5, _⟩ | ⟨_, _, h96⟩ | ⟨hV4, _⟩
    · rw [s3a_minSum_const hallB2 (by clear * - hjp_b hkp_lt; omega)] at hp_lb
      rw [s3a_maxSum_const hallB2 (by clear * - hjp_b1 hkp_lt; omega)] at hp_ub
      have h5eq : 5 * Lb.length + 2 * rB = 5 * kp + 19 := by
        clear * - hp_lb hp_ub hjp_b hjp_b1 hjp_c1 hkp_K hqp h5mB; omega
      clear * - h5eq hr1; omega
    · clear * - hp4' hqp; omega
    · clear * - hW5; omega
    · rcases h96 with ⟨_, hp6, _⟩ | ⟨_, hp9, _⟩
      · clear * - hp6 hqp; omega
      · clear * - hp9 h5mB hr1; omega
    · clear * - hV4; omega

/-- Helper for `s3a_allC_no_ovl_contra`: endpoint-failure contradictions (`L` and `R`) of `p`. -/
private lemma s3a_allC_no_ovl_ends
    {d p q sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf s₂ rB rC jq : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (hs₂_le : s₂ ≤ sA)
    (hd_eq : p + q + 2 + sA = d)
    (hw₂_eq : w₂ = v₂ + c_leaf) (hs₂_eq : 2 + s₂ = w₂)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁)
    (hW21 : W₂ ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁) (hr_le1 : rB + rC ≤ 1)
    (hmove_type : (c_leaf = 1 ∧ W₂ = V₂ ∧ w₂ = W₂ - 1 ∧ v₂ = V₂ - 2 ∧ rB = 0 ∧ rC = 0) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 0 ∧ rC = 1) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 1 ∧ rC = 0))
    (hM2_guard : rB = 0 → rC = 1 → ¬ (V₂ = V₁ ∧ c_leaf + 2 = W₂ ∧ ∀ x ∈ Lb, W₁ - 1 ≤ x))
    (hsb : Lb.Pairwise (· ≤ ·)) (hb2 : ∀ x ∈ Lb, 2 ≤ x)
    (hnotB : ∃ x ∈ Lb, x < W₁) (hallC : ∀ y ∈ Lc, y = V₁)
    (hc_ne : 1 ≤ Lc.length)
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d)
    (hLc_sum : Lc.sum = Lc.length * V₁)
    (hLb_eq : Lb.sum + W₁ + W₂ + rB = (Lc.length + 1) * V₁ + V₂ + c_leaf + rC)
    (hjq_K : jq < q - 3) (hjq_b_le : q - 3 - jq ≤ Lb.length)
    (hq_lb : (jq + 1) * V₁ - 1 ≤ minSum Lb (q - 3 - jq))
    (hq_ub : maxSum Lb (q - 3 - (jq + 1)) + (W₁ - 1) ≤ (jq + 1) * V₁)
    (hend : (Lc.length ≤ p - 3 ∧ (Lc.sum + (V₁ - 1) ≤ minSum Lb (p - 3 - Lc.length) ∨ Lc.sum + (V₁ - 1) < p)) ∨
            (Lb.length ≤ p - 3 ∧ (Lb.sum + (W₁ - 1) ≤ minSum Lc (p - 3 - Lb.length) ∨ Lb.sum + (W₁ - 1) < p))) :
    False := by
  have hLb2 := s3a_sum_ge_two_len hb2
  have hLc3 : 3 * Lc.length ≤ Lc.sum := by
    rw [hLc_sum, mul_comm]; exact Nat.mul_le_mul_left Lc.length hV3
  have hLc_ge_V1 : V₁ ≤ Lc.sum := by
    rw [hLc_sum]; exact Nat.le_mul_of_pos_left V₁ hc_ne
  have hlc1 : (Lc.length + 1) * V₁ = Lc.length * V₁ + V₁ := by ring
  have hlc3 : (Lc.length + 3) * V₁ = Lc.length * V₁ + 3 * V₁ := by ring
  have hjq_v : V₁ ≤ (jq + 1) * V₁ := Nat.le_mul_of_pos_left V₁ (Nat.succ_pos jq)
  rcases hend with ⟨hLp1, hLp3⟩ | ⟨hRp1, hRp3⟩
  · rcases hLp3 with h1 | h2
    · set kbp := p - 3 - Lc.length
      have htot : jq + (q - 3 - jq) + kbp = Lb.length + (rB + rC) := by
        clear * - hcard hLp1 hjq_K hq4 hp5; omega
      by_cases hjq1 : 1 ≤ jq
      · have hkbs : (q - 3 - jq) + kbp ≤ Lb.length := by clear * - htot hjq1 hr_le1; omega
        have hc := minSum_add_maxSum_compl Lb (k := q - 3 - jq) hjq_b_le
        have hm1 : minSum Lb kbp ≤ maxSum Lb kbp := minSum_le_maxSum hsb (by clear * - hkbs; omega)
        have hm2 : maxSum Lb kbp ≤ maxSum Lb (Lb.length - (q - 3 - jq)) :=
          maxSum_mono Lb (by clear * - hkbs; omega)
        have hge : (Lc.length + 3) * V₁ - 2 ≤ Lb.sum := by
          have hmul : (Lc.length + 3) * V₁ ≤ (jq + 1) * V₁ + (Lc.length + 1) * V₁ := by
            rw [← add_mul]; exact Nat.mul_le_mul_right V₁ (by clear * - hjq1; omega)
          clear * - hc hm1 hm2 hq_lb h1 hLc_sum hmul hlc1 hlc3 hjq_v hV3; omega
        rcases hmove_type with ⟨hc1, hWV, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩
        · clear * - hge hLb_eq hlc1 hlc3 hW3 hV3 hc1 hWV hrB hrC; omega
        · clear * - hge hLb_eq hlc1 hlc3 hW3 hV3 hV21 hc2' hc2W hrB hrC; omega
        · clear * - hge hLb_eq hlc1 hlc3 hW3 hV3 hV21 hc2' hc2W hrB hrC; omega
      · have hjq0 : jq = 0 := by clear * - hjq1; omega
        have hkbp_pos : 1 ≤ kbp := by
          by_contra h0
          have hk0 : kbp = 0 := by clear * - h0; omega
          rw [hk0, show minSum Lb 0 = 0 by simp [minSum]] at h1
          clear * - h1 hV3; omega
        have hkbp_le : kbp ≤ Lb.length := by clear * - hcard hr_le1 hLp1 hq4 hp5; omega
        have hstep := s3a_minSum_le_maxSum_pred_add_pred hsb hnotB (j := kbp) hkbp_pos hkbp_le
        rw [hjq0, zero_add, one_mul, Nat.sub_zero] at hq_lb
        rcases hmove_type with ⟨hc1, hWV, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩
        · have hc := minSum_add_maxSum_compl Lb (k := q - 3) (by clear * - hjq0 hjq_b_le; omega)
          rw [show Lb.length - (q - 3) = kbp by clear * - htot hjq0 hrB hrC; omega] at hc
          have hm1 : minSum Lb kbp ≤ maxSum Lb kbp := minSum_le_maxSum hsb hkbp_le
          clear * - hc hm1 hq_lb h1 hLc_sum hLb_eq hlc1 hW3 hV3 hc1 hWV hrB hrC; omega
        · have hc := minSum_add_maxSum_compl Lb (k := q - 3) (by clear * - hjq0 hjq_b_le; omega)
          rw [show Lb.length - (q - 3) = kbp - 1 by clear * - htot hjq0 hrB hrC hkbp_pos; omega] at hc
          by_cases hsp2_b : ∃ x ∈ Lb, x + 2 ≤ W₁
          · have hstep2 := s3a_minSum_le_maxSum_pred_add_sub2 hsb hsp2_b (j := kbp) hkbp_pos hkbp_le
            clear * - hc hstep2 hq_lb h1 hLc_sum hLb_eq hlc1 hW3 hV3 hV21 hc2' hc2W hrB hrC; omega
          · push Not at hsp2_b
            have heq_m2 : V₂ = V₁ ∧ c_leaf + 2 = W₂ := by
              clear * - hc hstep hq_lb h1 hLc_sum hLb_eq hlc1 hW3 hV3 hV21 hc2' hc2W hrB hrC; omega
            exact hM2_guard hrB hrC ⟨heq_m2.1, heq_m2.2, fun x hx => by have := hsp2_b x hx; clear * - this; omega⟩
        · have hc := minSum_add_maxSum_compl Lb (k := q - 3) (by clear * - hjq0 hjq_b_le; omega)
          rw [show Lb.length - (q - 3) = kbp - 1 by clear * - htot hjq0 hrB hrC hkbp_pos; omega] at hc
          clear * - hc hstep hq_lb h1 hLc_sum hLb_eq hlc1 hW3 hV3 hV21 hc2' hc2W hrB hrC; omega
    · rcases hmove_type with ⟨hc1, hWV, hw, hv, hrB, hrC⟩ | ⟨hc2', hc2W, hw, hv, hrB, hrC⟩ | ⟨hc2', hc2W, hw, hv, hrB, hrC⟩
      · clear * - h2 hcsum hd_eq hs₂_le hs₂_eq hw₂_eq hc1 hWV hw hv hrC hV21 hW21 hW3 hV3 hq4 hqp; omega
      · clear * - h2 hbsum hcsum hd_eq hs₂_le hs₂_eq hw₂_eq hcard hLb2 hLc3 hLc_ge_V1 hc2' hc2W hw hv hrB hrC hV21 hW21 hV3 hq4 hqp; omega
      · clear * - h2 hbsum hcsum hd_eq hs₂_le hs₂_eq hw₂_eq hcard hLb2 hLc3 hLc_ge_V1 hc2' hc2W hw hv hrB hrC hV21 hW21 hV3 hq4 hqp; omega
  · rcases hRp3 with h1 | h2
    · rw [s3a_minSum_const hallC (by clear * - hcard hr_le1 hRp1 hq4 hp5; omega)] at h1
      have hW1_le : W₁ - 1 ≤ (jq + 1) * V₁ := by clear * - hq_ub; omega
      have hjp_add : (p - 3 - Lb.length) + (jq + 1) ≤ Lc.length + (rB + rC) := by
        clear * - hcard hRp1 hjq_K hjq_b_le hq4 hp5; omega
      have hmul_add : (p - 3 - Lb.length) * V₁ + (jq + 1) * V₁ ≤ (Lc.length + (rB + rC)) * V₁ := by
        rw [← add_mul]; exact Nat.mul_le_mul_right V₁ hjp_add
      rcases hmove_type with ⟨hc1, hWV, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩
      · rw [hrB, hrC, add_zero, add_zero] at hmul_add
        clear * - h1 hW1_le hmul_add hLb_eq hlc1 hW3 hV3 hc1 hWV hrB hrC; omega
      · rw [hrB, hrC, zero_add] at hmul_add
        clear * - h1 hW1_le hmul_add hLb_eq hW3 hV3 hW21 hV23 hc2' hrB hrC; omega
      · rw [hrB, hrC, add_zero] at hmul_add
        clear * - h1 hW1_le hmul_add hLb_eq hW3 hV3 hW21 hV23 hc2' hrB hrC; omega
    · rcases hmove_type with ⟨_, _, hw, _, hrB, _⟩ | ⟨hc2', hc2W, hw, _, hrB, hrC⟩ | ⟨hc2', hc2W, hw, _, hrB, hrC⟩
      · clear * - h2 hbsum hd_eq hs₂_le hs₂_eq hw hrB hW21 hW3 hq4 hqp; omega
      · clear * - h2 hbsum hcsum hcard hLb2 hLc3 hc2' hc2W hrB hrC hW21 hV3 hV23 hq4 hp5; omega
      · clear * - h2 hbsum hcsum hcard hLb2 hLc3 hc2' hc2W hrB hrC hW21 hV3 hV23 hq4 hp5; omega

/-- Helper for `h1_r2_sbc1_keep_post_allC`: pure NO_OVL contradiction between `q` and `p`. -/
private lemma s3a_allC_no_ovl_contra
    {d p q sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf s₂ rB rC jq : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (hsA2 : 2 ≤ sA) (hs₂_le : s₂ ≤ sA)
    (hd_eq : p + q + 2 + sA = d)
    (hw₂_eq : w₂ = v₂ + c_leaf) (hs₂_eq : 2 + s₂ = w₂)
    (hW3 : 3 ≤ W₁) (hW4 : 4 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (_hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁) (hr_le1 : rB + rC ≤ 1)
    (hmove_type : (c_leaf = 1 ∧ W₂ = V₂ ∧ w₂ = W₂ - 1 ∧ v₂ = V₂ - 2 ∧ rB = 0 ∧ rC = 0) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 0 ∧ rC = 1) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 1 ∧ rC = 0))
    (hM1_guard : rB + rC = 0 → V₂ < V₁ ∧ ¬ (∀ x ∈ Lb, W₁ - 1 ≤ x))
    (hM2_guard : rB = 0 → rC = 1 → ¬ (V₂ = V₁ ∧ c_leaf + 2 = W₂ ∧ ∀ x ∈ Lb, W₁ - 1 ≤ x))
    (hM6_neg : ¬ (rB + rC = 1 ∧ q = 6 ∧ W₁ = 4 ∧ V₁ = 3 ∧ maxSum Lb 1 ≤ 3))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hnotB : ∃ x ∈ Lb, x < W₁) (hallC : ∀ y ∈ Lc, y = V₁)
    (_hb_ne : 1 ≤ Lb.length) (hc_ne : 1 ≤ Lc.length)
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d)
    (hLc_sum : Lc.sum = Lc.length * V₁)
    (hLb_eq : Lb.sum + W₁ + W₂ + rB = (Lc.length + 1) * V₁ + V₂ + c_leaf + rC)
    (hno_p : ∀ k, k ≤ Lb.length → k ≤ p - 3 → p - 3 - k ≤ Lc.length →
      ¬ (spLo (minSum Lb k) (minSum Lc (p - 3 - k)) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁ ∧
         p ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁))
    (hnot_tight_p : ∀ k, k ≤ Lb.length → k ≤ p - 3 → p - 3 - k ≤ Lc.length →
      ¬ (maxSum Lb k + (W₁ - 1) = p ∧ maxSum Lc (p - 3 - k) + (V₁ - 1) = p))
    (hch_ge_p : ∀ j, j ≤ Lb.length → j ≤ p - 3 → p - 3 - j ≤ Lc.length →
      minSum Lb j ≤ minSum Lc (p - 3 - j) → p ≤ maxSum Lc (p - 3 - j) + (V₁ - 1))
    (_hjq_lt : jq < Lc.length) (hjq_K : jq < q - 3) (hjq_b_le : q - 3 - jq ≤ Lb.length)
    (hq_lb : (jq + 1) * V₁ - 1 ≤ minSum Lb (q - 3 - jq))
    (hq_ub : maxSum Lb (q - 3 - (jq + 1)) + (W₁ - 1) ≤ (jq + 1) * V₁) :
    False := by
  have hlc1 : (Lc.length + 1) * V₁ = Lc.length * V₁ + V₁ := by ring
  have hlc2 : (Lc.length + 2) * V₁ = Lc.length * V₁ + 2 * V₁ := by ring
  have hlc3 : (Lc.length + 3) * V₁ = Lc.length * V₁ + 3 * V₁ := by ring
  have hjq_v : V₁ ≤ (jq + 1) * V₁ := Nat.le_mul_of_pos_left V₁ (Nat.succ_pos jq)
  have hp_sig := s3a_cross_fail_sig (by clear * - hp5; omega) hW3 hV3 hWV7 hsb hsc hb2 hc2
    (by clear * - hcard hr_le1 hq4 hp5; omega) hno_p hnot_tight_p hch_ge_p
  rcases hp_sig with ⟨hLp1, _, hLp3⟩ | ⟨hRp1, _, hRp3⟩ | ⟨kp, hkp_lt, hkp_K, hkcp_le, _, _, hpf1, hpf2⟩
  · exact s3a_allC_no_ovl_ends hq4 hqp hp5 hs₂_le hd_eq hw₂_eq hs₂_eq hW3 hV3 hW21 hV23 hV21 hr_le1
      hmove_type hM2_guard hsb hb2 hnotB hallC hc_ne hcard hbsum hcsum hLc_sum hLb_eq hjq_K hjq_b_le hq_lb hq_ub
      (Or.inl ⟨hLp1, hLp3⟩)
  · exact s3a_allC_no_ovl_ends hq4 hqp hp5 hs₂_le hd_eq hw₂_eq hs₂_eq hW3 hV3 hW21 hV23 hV21 hr_le1
      hmove_type hM2_guard hsb hb2 hnotB hallC hc_ne hcard hbsum hcsum hLc_sum hLb_eq hjq_K hjq_b_le hq_lb hq_ub
      (Or.inr ⟨hRp1, hRp3⟩)
  · set jp := p - 3 - (kp + 1)
    have hjp_b : p - 3 - jp = kp + 1 := by clear * - hkp_K; omega
    have hjp_b1 : p - 3 - (jp + 1) = kp := by clear * - hkp_K; omega
    have hjp_c1 : jp + 1 = p - 3 - kp := by clear * - hkp_K; omega
    have hjp_v : V₁ ≤ (jp + 1) * V₁ := Nat.le_mul_of_pos_left V₁ (Nat.succ_pos jp)
    have hpc := s3a_const_mid_fail_classify (f₀ := p) (j := jp) (by clear * - hp5; omega) hV3 hW3 (by clear * - hWV7; omega)
      hsb hb2 hnotB hallC (by clear * - hkcp_le hjp_c1; omega) (by clear * - hjp_c1 hkp_K; omega)
      (by clear * - hjp_b hkp_lt; omega) (by rw [hjp_b]; exact hpf2) (by rw [hjp_b1, hjp_c1]; exact hpf1)
    rcases hpc with ⟨hp_lb, hp_ub⟩ | ⟨hp4', _⟩ | ⟨hV3', hW5, _, _, hallB2⟩ | ⟨hV3', hW4', hp69⟩ | ⟨_, hW3', _⟩
    · set kbq := q - 3 - jq; set kbp := p - 3 - jp
      have htot : (jq + jp) + (kbq + kbp) = Lb.length + Lc.length + (rB + rC) := by
        clear * - hcard hjq_K hkp_K hjp_b hjp_c1 hq4 hp5; omega
      by_cases hs_ge1 : Lc.length + 1 ≤ jq + jp
      · have hkbs : kbq + kbp ≤ Lb.length := by clear * - htot hs_ge1 hr_le1; omega
        have hc := minSum_add_maxSum_compl Lb (k := kbq) hjq_b_le
        have hm1 : minSum Lb kbp ≤ maxSum Lb kbp := minSum_le_maxSum hsb (by clear * - hjp_b hkp_lt; omega)
        have hm2 : maxSum Lb kbp ≤ maxSum Lb (Lb.length - kbq) := maxSum_mono Lb (by clear * - hkbs; omega)
        have hge : (Lc.length + 3) * V₁ - 2 ≤ Lb.sum := by
          have hmul : (Lc.length + 3) * V₁ ≤ (jq + 1) * V₁ + (jp + 1) * V₁ := by
            rw [← add_mul]; exact Nat.mul_le_mul_right V₁ (by clear * - hs_ge1; omega)
          clear * - hc hm1 hm2 hq_lb hp_lb hmul hjq_v hjp_v hV3; omega
        rcases hmove_type with ⟨hc1, hWV, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩
        · clear * - hge hLb_eq hlc1 hlc3 hW3 hV3 hc1 hWV hrB hrC; omega
        · clear * - hge hLb_eq hlc1 hlc3 hW3 hV3 hV21 hc2' hc2W hrB hrC; omega
        · clear * - hge hLb_eq hlc1 hlc3 hW3 hV3 hV21 hc2' hc2W hrB hrC; omega
      · by_cases hs_eq0 : jq + jp = Lc.length
        · have hmul : (Lc.length + 2) * V₁ = (jq + 1) * V₁ + (jp + 1) * V₁ := by
            rw [← add_mul, show jq + 1 + (jp + 1) = Lc.length + 2 by clear * - hs_eq0; omega]
          rcases hmove_type with ⟨hc1, hWV, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩
          · have hc := minSum_add_maxSum_compl Lb (k := kbq) hjq_b_le
            rw [show Lb.length - kbq = kbp by clear * - htot hs_eq0 hrB hrC; omega] at hc
            have hm1 := minSum_le_maxSum hsb (k := kbp) (by clear * - hjp_b hkp_lt; omega)
            clear * - hc hm1 hq_lb hp_lb hmul hlc1 hlc2 hjq_v hjp_v hLb_eq hW3 hV3 hc1 hWV hrB hrC; omega
          · have hstep := s3a_minSum_le_maxSum_pred_add_pred hsb hnotB (j := kbp)
              (by clear * - hjp_b; omega) (by clear * - hjp_b hkp_lt; omega)
            have hc := minSum_add_maxSum_compl Lb (k := kbq) hjq_b_le
            rw [show Lb.length - kbq = kbp - 1 by clear * - htot hs_eq0 hrB hrC hjp_b; omega] at hc
            by_cases hsp2_b : ∃ x ∈ Lb, x + 2 ≤ W₁
            · have hstep2 := s3a_minSum_le_maxSum_pred_add_sub2 hsb hsp2_b (j := kbp)
                (by clear * - hjp_b; omega) (by clear * - hjp_b hkp_lt; omega)
              clear * - hc hstep2 hq_lb hp_lb hmul hlc1 hlc2 hjq_v hjp_v hLb_eq hW3 hV3 hV21 hc2' hc2W hrB hrC; omega
            · push Not at hsp2_b
              have heq_m2 : V₂ = V₁ ∧ c_leaf + 2 = W₂ := by
                clear * - hc hstep hq_lb hp_lb hmul hlc1 hlc2 hjq_v hjp_v hLb_eq hW3 hV3 hV21 hc2' hc2W hrB hrC; omega
              exact hM2_guard hrB hrC ⟨heq_m2.1, heq_m2.2, fun x hx => by have := hsp2_b x hx; clear * - this; omega⟩
          · have hstep := s3a_minSum_le_maxSum_pred_add_pred hsb hnotB (j := kbp)
              (by clear * - hjp_b; omega) (by clear * - hjp_b hkp_lt; omega)
            have hc := minSum_add_maxSum_compl Lb (k := kbq) hjq_b_le
            rw [show Lb.length - kbq = kbp - 1 by clear * - htot hs_eq0 hrB hrC hjp_b; omega] at hc
            clear * - hc hstep hq_lb hp_lb hmul hlc1 hlc2 hjq_v hjp_v hLb_eq hW3 hV3 hV21 hc2' hc2W hrB hrC; omega
        · by_cases hs_m1 : rB + rC = 0 ∧ jq + jp = Lc.length - 1
          · have hM1g := hM1_guard hs_m1.1
            have hsp2_b : ∃ x ∈ Lb, x + 2 ≤ W₁ := by
              by_contra h0; push Not at h0
              exact hM1g.2 (fun x hx => by have := h0 x hx; clear * - this; omega)
            have hstep2 := s3a_minSum_le_maxSum_pred_add_sub2 hsb hsp2_b (j := kbq)
              (by clear * - hjq_K; omega) hjq_b_le
            have hc := minSum_add_maxSum_compl Lb (k := kbq) hjq_b_le
            rw [show Lb.length - kbq = kbp - 1 by clear * - htot hs_m1 hc_ne hjp_b; omega] at hc
            have hqu' : maxSum Lb (kbq - 1) + (W₁ - 1) ≤ (jq + 1) * V₁ := by
              simpa [kbq, show q - 3 - (jq + 1) = q - 3 - jq - 1 by clear * - hjq_K; omega] using hq_ub
            have hpu' : maxSum Lb (kbp - 1) + (W₁ - 1) ≤ (jp + 1) * V₁ := by
              simpa [kbp, show p - 3 - (jp + 1) = p - 3 - jp - 1 by clear * - hjp_b hjp_b1; omega] using hp_ub
            have hmul : (Lc.length + 1) * V₁ = (jq + 1) * V₁ + (jp + 1) * V₁ := by
              rw [← add_mul, show jq + 1 + (jp + 1) = Lc.length + 1 by clear * - hs_m1 hc_ne; omega]
            rcases hmove_type with ⟨hc1, hWV, _, _, hrB, hrC⟩ | ⟨_, _, _, _, hrB, hrC⟩ | ⟨_, _, _, _, hrB, hrC⟩
            · clear * - hc hstep2 hqu' hpu' hmul hLb_eq hW3 hc1 hWV hrB hrC; omega
            · clear * - hs_m1 hrB hrC; omega
            · clear * - hs_m1 hrB hrC; omega
          · have hkbq_pos : 1 ≤ kbq := by clear * - hjq_K; omega
            have hkbp_pos : 1 ≤ kbp := by clear * - hjp_b; omega
            have hkbs : Lb.length ≤ (kbq - 1) + (kbp - 1) := by
              rcases not_and_or.mp hs_m1 with h | h <;>
                (clear * - h htot hs_ge1 hs_eq0 hr_le1 hc_ne hkbq_pos hkbp_pos; omega)
            have hc := minSum_add_maxSum_compl Lb (k := Lb.length - (kbq - 1)) (Nat.sub_le _ _)
            rw [show Lb.length - (Lb.length - (kbq - 1)) = kbq - 1 by clear * - hjq_b_le; omega] at hc
            have hm1 := minSum_le_maxSum hsb (k := Lb.length - (kbq - 1)) (Nat.sub_le _ _)
            have hm2 : maxSum Lb (Lb.length - (kbq - 1)) ≤ maxSum Lb (kbp - 1) :=
              maxSum_mono Lb (by clear * - hkbs; omega)
            have hle_sum : Lb.sum + 2 * (W₁ - 1) ≤ (jq + jp + 2) * V₁ := by
              have h1 : (jq + jp + 2) * V₁ = (jq + 1) * V₁ + (jp + 1) * V₁ := by ring
              have hqu' : maxSum Lb (kbq - 1) + (W₁ - 1) ≤ (jq + 1) * V₁ := by
                simpa [kbq, show q - 3 - (jq + 1) = q - 3 - jq - 1 by clear * - hjq_K; omega] using hq_ub
              have hpu' : maxSum Lb (kbp - 1) + (W₁ - 1) ≤ (jp + 1) * V₁ := by
                simpa [kbp, show p - 3 - (jp + 1) = p - 3 - jp - 1 by clear * - hjp_b hjp_b1; omega] using hp_ub
              clear * - hc hm1 hm2 hqu' hpu' h1; omega
            rcases hmove_type with ⟨hc1, hWV, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩
            · have hmul : (jq + jp + 2) * V₁ ≤ Lc.length * V₁ :=
                Nat.mul_le_mul_right V₁ (by clear * - hs_ge1 hs_eq0 hs_m1 hrB hrC hc_ne; omega)
              clear * - hle_sum hmul hLb_eq hlc1 hW3 hV3 hWV hc1 hrB hrC; omega
            · have hmul : (jq + jp + 2) * V₁ ≤ (Lc.length + 1) * V₁ :=
                Nat.mul_le_mul_right V₁ (by clear * - hs_ge1 hs_eq0; omega)
              clear * - hle_sum hmul hLb_eq hW3 hV3 hW21 hV23 hc2' hrB hrC; omega
            · have hmul : (jq + jp + 2) * V₁ ≤ (Lc.length + 1) * V₁ :=
                Nat.mul_le_mul_right V₁ (by clear * - hs_ge1 hs_eq0; omega)
              clear * - hle_sum hmul hLb_eq hW3 hV3 hW21 hV23 hc2' hrB hrC; omega
    · clear * - hp4' hp5; omega
    · rw [s3a_minSum_const hallB2 hjq_b_le] at hq_lb
      rw [s3a_maxSum_const hallB2 (by clear * - hjq_b_le; omega)] at hq_ub
      rw [hV3'] at hq_lb; rw [hV3', hW5] at hq_ub; clear * - hq_lb hq_ub hjq_K; omega
    · rcases hp69 with ⟨_, hp6, hms1⟩ | ⟨_, hp9, hallB2⟩
      · have hr1 : rB + rC = 1 := by
          by_contra h0; have := (hM1_guard (by clear * - h0 hr_le1; omega)).1; clear * - this hV23 hV3'; omega
        have hW24 : W₂ = 4 := by
          rcases hmove_type with ⟨_, _, _, _, h1, h2⟩ | ⟨hc2', h, _, _, _, _⟩ | ⟨hc2', h, _, _, _, _⟩
          · clear * - hr1 h1 h2; omega
          · clear * - hc2' h hW21 hW4'; omega
          · clear * - hc2' h hW21 hW4'; omega
        have hc2_eq : c_leaf = 2 := by
          rcases hmove_type with ⟨_, _, _, _, h1, h2⟩ | ⟨h1, h2, _, _, _, _⟩ | ⟨h1, h2, _, _, _, _⟩
          · clear * - hr1 h1 h2; omega
          · clear * - h1 h2 hW24; omega
          · clear * - h1 h2 hW24; omega
        have hV23' : V₂ = 3 := by clear * - hV23 hV21 hV3'; omega
        have hq6_ne : q ≠ 6 := fun h => hM6_neg ⟨hr1, h, hW4', hV3', hms1⟩
        have hq5_le : q ≤ 5 := by clear * - hqp hp6 hq6_ne; omega
        have hLb2_lo := s3a_sum_ge_two_len hb2
        have hLb_ub3 : Lb.sum ≤ 3 * Lb.length :=
          s3a_sum_le_mul_len (fun x hx => le_trans (s3a_maxSum_one_ge_of_mem hsb hx) hms1)
        rw [hV3'] at hLc_sum
        clear * - hd_eq hbsum hcsum hLc_sum hcard hLb2_lo hLb_ub3 hW4' hV3' hW24 hV23' hc2_eq hr1 hp6 hq5_le hq4 hsA2 hc_ne; omega
      · have hr1 : rB + rC = 1 := by
          by_contra h0; have := (hM1_guard (by clear * - h0 hr_le1; omega)).1; clear * - this hV23 hV3'; omega
        have hW24 : W₂ = 4 := by
          rcases hmove_type with ⟨_, _, _, _, h1, h2⟩ | ⟨hc2', h, _, _, _, _⟩ | ⟨hc2', h, _, _, _, _⟩
          · clear * - hr1 h1 h2; omega
          · clear * - hc2' h hW21 hW4'; omega
          · clear * - hc2' h hW21 hW4'; omega
        have hc2_eq : c_leaf = 2 := by
          rcases hmove_type with ⟨_, _, _, _, h1, h2⟩ | ⟨h1, h2, _, _, _, _⟩ | ⟨h1, h2, _, _, _, _⟩
          · clear * - hr1 h1 h2; omega
          · clear * - h1 h2 hW24; omega
          · clear * - h1 h2 hW24; omega
        have hV23' : V₂ = 3 := by clear * - hV23 hV21 hV3'; omega
        have hLb2_eq : Lb.sum = 2 * Lb.length := by have := s3a_sum_const hallB2; clear * - this; omega
        rw [s3a_minSum_const hallB2 hjq_b_le] at hq_lb
        rw [s3a_maxSum_const hallB2 (by clear * - hjq_b_le; omega)] at hq_ub
        rw [hV3'] at hq_lb; rw [hV3', hW4'] at hq_ub hLb_eq
        clear * - hq_lb hq_ub hLb_eq hLb2_eq hcard hW24 hV23' hc2_eq hr1 hp9 hjq_K hq4; omega
    · clear * - hW3' hW4; omega

/-- Closes `allC` (`Lc = V₁^{mC}`, `Lb` not all `W₁`) for `S2_M3`, `S3_M2`, and `S4_M1_FB`! -/
private lemma h1_r2_sbc1_keep_post_allC
    {d p q sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf s₂ rB rC : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (hsA2 : 2 ≤ sA) (hs₂_le : s₂ ≤ sA)
    (hd_eq : p + q + 2 + sA = d)
    (hw₂_eq : w₂ = v₂ + c_leaf) (hs₂_eq : 2 + s₂ = w₂)
    (hw₂_lt : w₂ < W₂) (hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < V₂) (hc_pos : 1 ≤ c_leaf)
    (hwv₁' : 3 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁) (hr_le1 : rB + rC ≤ 1)
    (hmove_type : (c_leaf = 1 ∧ W₂ = V₂ ∧ w₂ = W₂ - 1 ∧ v₂ = V₂ - 2 ∧ rB = 0 ∧ rC = 0) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 0 ∧ rC = 1) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 1 ∧ rC = 0))
    (hM1_guard : rB + rC = 0 → V₂ < V₁ ∧ ¬ (∀ x ∈ Lb, W₁ - 1 ≤ x))
    (hM1_5W : rB + rC = 0 → 5 ≤ W₁)
    (hM2_guard : rB = 0 → rC = 1 →
      ¬ (V₂ = V₁ ∧ c_leaf + 2 = W₂ ∧ ∀ x ∈ Lb, W₁ - 1 ≤ x))
    (hM1_45_guard : rB + rC = 0 → q = 4 → W₁ = 5 → V₁ = 4 → ∃ x ∈ Lb, x ≤ 3)
    (hno_r1_44 : rB = 0 → rC = 1 → q = 4 → W₁ = 4 → V₁ = 4 → V₂ = 3)
    (hM23_q6_guard : rB + rC = 1 → q = 6 → W₁ = 4 → V₁ = 3 → maxSum Lb 1 ≤ 3 → ∀ x ∈ Lb, x = 2)
    (hnot_all_z : V₂ < V₁ ∨ c_leaf < V₁)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hnotB : ∃ x ∈ Lb, x < W₁) (hallC : ∀ y ∈ Lc, y = V₁)
    (hb_ne : 1 ≤ Lb.length) (hc_ne : 1 ≤ Lc.length)
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate rB 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (c_leaf ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1)) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLc_sum : Lc.sum = Lc.length * V₁ := s3a_sum_const hallC
  have hW4 : 4 ≤ W₁ := by
    rcases hmove_type with ⟨_, _, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, _, _⟩ | ⟨hc2', hc2W, _, _, _, _⟩
    · by_contra hlt
      exact (hM1_guard (by clear * - hrB hrC; omega)).2 (fun x hx => by have := hb2 x hx; clear * - this hlt; omega)
    · clear * - hc2' hc2W hW21; omega
    · clear * - hc2' hc2W hW21; omega
  have hLb_eq : Lb.sum + W₁ + W₂ + rB = (Lc.length + 1) * V₁ + V₂ + c_leaf + rC := by
    nlinarith only [hbsum, hcsum, hLc_sum]
  have hm1_ok : 1 ≤ rB + rC ∨ (W₂ - w₂ = 1 ∧ V₂ - v₂ = 2) ∨ (V₂ - v₂ = 1 ∧ W₂ - w₂ = 2) := by
    rcases hmove_type with ⟨_, _, hw, hv, _, _⟩ | ⟨_, _, _, _, hrB, hrC⟩ | ⟨_, _, _, _, hrB, hrC⟩
    · right; left; clear * - hw hv hW23 hV23; omega
    · left; clear * - hrB hrC; omega
    · left; clear * - hrB hrC; omega
  have hslack : (w₂ + v₂) + 3 ≤ W₂ + V₂ := by clear * - hwv₁' hw₂_lt hv₂_lt; omega
  have hc_le_W2 : c_leaf = 1 ∨ c_leaf + 2 ≤ W₂ := by
    rcases hmove_type with ⟨hc1, _, _, _, _, _⟩ | ⟨_, hc2', _, _, _, _⟩ | ⟨_, hc2', _, _, _, _⟩
    · exact Or.inl hc1
    · exact Or.inr hc2'
    · exact Or.inr hc2'
  by_cases hM6_case : rB + rC = 1 ∧ q = 6 ∧ W₁ = 4 ∧ V₁ = 3 ∧ maxSum Lb 1 ≤ 3
  · rcases hM6_case with ⟨hr1, rfl, rfl, rfl, hms1⟩
    have hW24 : W₂ = 4 := by rcases hmove_type with ⟨_, _, _, _, h1, h2⟩ | ⟨hc2', h, _, _, _, _⟩ | ⟨hc2', h, _, _, _, _⟩ <;> omega
    have hV23' : V₂ = 3 := by clear * - hV23 hV21; omega
    have hc2_eq : c_leaf = 2 := by rcases hmove_type with ⟨_, _, _, _, h1, h2⟩ | ⟨h1, h2, _, _, _, _⟩ | ⟨h1, h2, _, _, _, _⟩ <;> omega
    have hallB2 := hM23_q6_guard hr1 rfl rfl rfl hms1
    subst hc2_eq
    exact s3a_allC_v3_w4_q6_M6 hp5 hsA2 hd_eq hW24 hV23' hr1 hallB2 hallC hcard hbsum hcsum
  · by_cases hM5_case : rB + rC = 1 ∧ q = 5 ∧ W₁ = 4 ∧ V₁ = 3 ∧ ∀ x ∈ Lb, x = 2
    · rcases hM5_case with ⟨hr1, rfl, rfl, rfl, hallB2⟩
      have hW24 : W₂ = 4 := by rcases hmove_type with ⟨_, _, _, _, h1, h2⟩ | ⟨hc2', h, _, _, _, _⟩ | ⟨hc2', h, _, _, _, _⟩ <;> omega
      have hV23' : V₂ = 3 := by clear * - hV23 hV21; omega
      have hc2_eq : c_leaf = 2 := by rcases hmove_type with ⟨_, _, _, _, h1, h2⟩ | ⟨h1, h2, _, _, _, _⟩ | ⟨h1, h2, _, _, _, _⟩ <;> omega
      subst hc2_eq
      by_cases hrB1 : rB = 1
      · have hrC0 : rC = 0 := by clear * - hr1 hrB1; omega
        subst hrB1 hrC0
        exact s3a_allC_v3_w4_q5_M6 hp5 hsA2 hd_eq hW24 hV23' hallB2 hallC hc_ne hcard hbsum hcsum
      · have hrB0 : rB = 0 := by clear * - hr1 hrB1; omega
        have hrC1 : rC = 1 := by clear * - hr1 hrB0; omega
        have hLb2_s : Lb.sum = 2 * Lb.length := by have := s3a_sum_const hallB2; clear * - this; omega
        have hkb : Lb.length - 1 ≤ Lb.length := Nat.sub_le _ _
        have hk_K : Lb.length - 1 ≤ p - 3 := by clear * - hcard hrB0 hrC1 hc_ne hb_ne; omega
        have hkc_eq : p - 3 - (Lb.length - 1) = Lc.length := by clear * - hcard hrB0 hrC1 hc_ne hb_ne; omega
        have hmin_b := s3a_minSum_const hallB2 hkb
        have hmax_b := s3a_maxSum_const hallB2 hkb
        have hmin_c := s3a_minSum_const hallC le_rfl
        have hmax_c := s3a_maxSum_const hallC le_rfl
        have hrel : 2 * Lb.length = 3 * Lc.length + 1 := by
          clear * - hbsum hcsum hLb2_s hLc_sum hW24 hV23' hrB0 hrC1; omega
        have hlen_gap : Lc.length + 3 ≤ Lb.length := by
          clear * - hd_eq hbsum hLb2_s hW24 hrB0 hcard hrC1 hsA2 hrel; omega
        have hovl : spLo (minSum Lb (Lb.length - 1)) (minSum Lc (p - 3 - (Lb.length - 1))) ≤
            spHi (maxSum Lb (Lb.length - 1)) 4 (maxSum Lc (p - 3 - (Lb.length - 1))) 3 := by
          rw [hkc_eq, hmin_b, hmax_b, hmin_c, hmax_c]
          exact s3a_spLo_le_spHi (by decide) (by decide) (by decide) le_rfl le_rfl
            (by clear * - hrel hb_ne; omega) (by clear * - hrel hb_ne; omega)
        have hhi_lb : p ≤ spHi (maxSum Lb (Lb.length - 1)) 4 (maxSum Lc (p - 3 - (Lb.length - 1))) 3 := by
          rw [hkc_eq, hmax_b, hmax_c]; unfold spHi
          clear * - hrel hlen_gap hcard hrB0 hrC1 hb_ne; omega
        exact h1_r2_sbc1_keep_sp_apply (f₀ := p) (f₁ := 5) (by clear * - hp5; omega) hq4 hs₂_le hd_eq
          hw₂_eq hs₂_eq hw₂_lt hv₂1 hv₂_lt hc_pos hwv₁' hW3 hV3 hWV7 hr_le1 hslack hsb hsc hb2 hc2
          hble hcle hcard hbsum hcsum hm1_ok (Or.inr (Or.inl hallC)) hkb hk_K (by clear * - hkc_eq; omega) hovl hhi_lb
    · by_cases hq_hit : ∃ k, k ≤ Lb.length ∧ k ≤ q - 3 ∧ q - 3 - k ≤ Lc.length ∧
          spLo (minSum Lb k) (minSum Lc (q - 3 - k)) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (q - 3 - k)) V₁ ∧
          q ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (q - 3 - k)) V₁
      · rcases hq_hit with ⟨k, h1, h2, h3, hovl, hhi⟩
        rcases h1_r2_sbc1_keep_sp_apply (f₀ := q) (f₁ := p) hq4 (by clear * - hp5; omega) hs₂_le
          (by clear * - hd_eq; omega) hw₂_eq hs₂_eq hw₂_lt hv₂1 hv₂_lt hc_pos hwv₁' hW3 hV3 hWV7 hr_le1
          hslack hsb hsc hb2 hc2 hble hcle (by clear * - hcard; omega) hbsum hcsum
          hm1_ok (Or.inr (Or.inl hallC)) h1 h2 h3 hovl hhi with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap q p], hfy, hfz, hxyz, htr⟩
      · by_cases hp_hit : ∃ k, k ≤ Lb.length ∧ k ≤ p - 3 ∧ p - 3 - k ≤ Lc.length ∧
            spLo (minSum Lb k) (minSum Lc (p - 3 - k)) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁ ∧
            p ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁
        · rcases hp_hit with ⟨k, h1, h2, h3, hovl, hhi⟩
          exact h1_r2_sbc1_keep_sp_apply (f₀ := p) (f₁ := q) (by clear * - hp5; omega) hq4 hs₂_le hd_eq
            hw₂_eq hs₂_eq hw₂_lt hv₂1 hv₂_lt hc_pos hwv₁' hW3 hV3 hWV7 hr_le1 hslack hsb hsc hb2 hc2
            hble hcle hcard hbsum hcsum hm1_ok (Or.inr (Or.inl hallC)) h1 h2 h3 hovl hhi
        · exfalso
          have hnot_tight_gen : ∀ f₀, 4 ≤ f₀ →
              (rB + rC = 1 → f₀ = 5 → W₁ = 4 → V₁ = 3 → ¬ (∀ x ∈ Lb, x = 2)) →
              ∀ k, k ≤ Lb.length → k ≤ f₀ - 3 → f₀ - 3 - k ≤ Lc.length →
              ¬ (maxSum Lb k + (W₁ - 1) = f₀ ∧ maxSum Lc (f₀ - 3 - k) + (V₁ - 1) = f₀) := by
            intro f₀ hf₀4 hno5 k hk1 hk2 hk3 ⟨h1, h2⟩
            rw [s3a_maxSum_const hallC hk3] at h2
            have hmb := maxSum_ge_two_mul hb2 hk1
            by_cases hkc0 : f₀ - 3 - k = 0
            · rw [hkc0, zero_mul, zero_add] at h2; clear * - h1 h2 hmb hkc0 hk2 hf₀4 hW4 hV3; omega
            · by_cases hV4 : 4 ≤ V₁
              · have hge4 : 4 * (f₀ - 3 - k) ≤ (f₀ - 3 - k) * V₁ := by
                  rw [mul_comm]; exact Nat.mul_le_mul_left _ hV4
                clear * - h1 h2 hmb hge4 hkc0 hk2 hf₀4 hW4 hV4; omega
              · have hV3' : V₁ = 3 := by clear * - hV3 hV4; omega
                rw [hV3'] at h2
                have hr1 : rB + rC = 1 := by
                  by_contra h0; have := (hM1_guard (by clear * - h0 hr_le1; omega)).1
                  clear * - this hV23 hV3'; omega
                have hW4' : W₁ = 4 := by clear * - h1 h2 hmb hkc0 hk2 hf₀4 hW4 hV3'; omega
                have hkc1 : f₀ - 3 - k = 1 := by clear * - h1 h2 hmb hkc0 hk2 hf₀4 hW4' hV3'; omega
                have hf5 : f₀ = 5 := by clear * - h2 hkc1; omega
                have hk1_eq : k = 1 := by clear * - hf5 hkc1 hk2; omega
                have hms1 : maxSum Lb 1 ≤ 2 * 1 := by rw [hk1_eq, hW4', hf5] at h1; clear * - h1; omega
                exact hno5 hr1 hf5 hW4' hV3'
                  (s3a_all_two_of_maxSum_le_two_mul hsb hb2 le_rfl (by clear * - hk1 hk1_eq; omega) hms1)
          have hnot_tight_q : ∀ k, k ≤ Lb.length → k ≤ q - 3 → q - 3 - k ≤ Lc.length →
              ¬ (maxSum Lb k + (W₁ - 1) = q ∧ maxSum Lc (q - 3 - k) + (V₁ - 1) = q) :=
            hnot_tight_gen q hq4 (fun hr1 hq5 hW4' hV3' hall2 => hM5_case ⟨hr1, hq5, hW4', hV3', hall2⟩)
          have hnot_tight_p : ∀ k, k ≤ Lb.length → k ≤ p - 3 → p - 3 - k ≤ Lc.length →
              ¬ (maxSum Lb k + (W₁ - 1) = p ∧ maxSum Lc (p - 3 - k) + (V₁ - 1) = p) :=
            hnot_tight_gen p (by clear * - hp5; omega) (fun hr1 hp5' hW4' hV3' hall2 => by
              by_cases hq5 : q = 5
              · exact hM5_case ⟨hr1, hq5, hW4', hV3', hall2⟩
              · have hq4' : q = 4 := by clear * - hq4 hqp hp5' hq5; omega
                have hLb2_s : Lb.sum = 2 * Lb.length := by have := s3a_sum_const hall2; clear * - this; omega
                clear * - hd_eq hbsum hLb2_s hcard hr1 hp5' hq4' hW4' hW21 hsA2 hb_ne hc_ne; omega)
          have hch_ge_fn : ∀ f₀, 4 ≤ f₀ → ∀ j, j ≤ Lb.length → j ≤ f₀ - 3 → f₀ - 3 - j ≤ Lc.length →
              minSum Lb j ≤ minSum Lc (f₀ - 3 - j) → f₀ ≤ maxSum Lc (f₀ - 3 - j) + (V₁ - 1) := by
            intro f₀ hf₀4 j hj1 hj2 hj3 hle
            have h1 := s3a_minSum_ge_mul hb2 hj1
            rw [s3a_minSum_const hallC hj3] at hle
            rw [s3a_maxSum_const hallC hj3]
            by_cases hV4 : 4 ≤ V₁
            · have h4 : 4 * (f₀ - 3 - j) ≤ (f₀ - 3 - j) * V₁ := by
                rw [mul_comm]; exact Nat.mul_le_mul_left _ hV4
              clear * - h1 hle h4 hj2 hf₀4 hV4; omega
            · have hV3' : V₁ = 3 := by clear * - hV3 hV4; omega
              rw [hV3'] at hle ⊢; clear * - h1 hle hj2 hf₀4; omega
          have hno_q : ∀ k, k ≤ Lb.length → k ≤ q - 3 → q - 3 - k ≤ Lc.length →
              ¬ (spLo (minSum Lb k) (minSum Lc (q - 3 - k)) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (q - 3 - k)) V₁ ∧
                 q ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (q - 3 - k)) V₁) := fun k h1 h2 h3 h => hq_hit ⟨k, h1, h2, h3, h.1, h.2⟩
          have hno_p : ∀ k, k ≤ Lb.length → k ≤ p - 3 → p - 3 - k ≤ Lc.length →
              ¬ (spLo (minSum Lb k) (minSum Lc (p - 3 - k)) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁ ∧
                 p ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁) := fun k h1 h2 h3 h => hp_hit ⟨k, h1, h2, h3, h.1, h.2⟩
          have hq_end := s3a_q_endpoints_ok hq4 hqp hp5 hs₂_le hd_eq hw₂_eq hs₂_eq hw₂_lt hv₂1 hv₂_lt hc_pos
            hW3 hV3 hWV7 hW23 (Or.inl hW21) hV23 hV21 hr_le1 hc_le_W2 hsb hsc hb2 hc2 hb_ne hc_ne hcard hbsum hcsum
          have hq_sig := s3a_cross_fail_sig hq4 hW3 hV3 hWV7 hsb hsc hb2 hc2
            (by clear * - hcard hr_le1 hq4 hp5; omega) hno_q hnot_tight_q (hch_ge_fn q hq4)
          rcases hq_sig with ⟨hL1, _, hL3⟩ | ⟨hR1, _, hR3⟩ | ⟨kq, hkq_lt, hkq_K, hkcq_le, _, _, hqf1, hqf2⟩
          · have h := hq_end.1 hL1; rcases hL3 with h1 | h1 <;> (clear * - h h1; omega)
          · have h := hq_end.2 hR1; rcases hR3 with h1 | h1 <;> (clear * - h h1; omega)
          · set jq := q - 3 - (kq + 1)
            have hjq_lt : jq < Lc.length := by clear * - hkcq_le hkq_K; omega
            have hjq_K : jq < q - 3 := by clear * - hkq_K; omega
            have hjq_b : q - 3 - jq = kq + 1 := by clear * - hkq_K; omega
            have hjq_b1 : q - 3 - (jq + 1) = kq := by clear * - hkq_K; omega
            have hjq_c1 : jq + 1 = q - 3 - kq := by clear * - hkq_K; omega
            have hqc := s3a_const_mid_fail_classify (f₀ := q) (j := jq) hq4 hV3 hW3 (by clear * - hWV7; omega) hsb hb2 hnotB hallC
              hjq_lt hjq_K (by clear * - hjq_b hkq_lt; omega) (by rw [hjq_b]; exact hqf2) (by rw [hjq_b1, hjq_c1]; exact hqf1)
            rcases hqc with ⟨hq_lb, hq_ub⟩ | ⟨hq4', _, hVWq4⟩ | ⟨hV3', hW5, _, hq6, hallB2⟩ | ⟨hV3', hW4', hq69⟩ | ⟨_, hW3', _⟩
            · exact s3a_allC_no_ovl_contra hq4 hqp hp5 hsA2 hs₂_le hd_eq hw₂_eq hs₂_eq hW3 hW4 hV3 hWV7
                hW23 hW21 hV23 hV21 hr_le1 hmove_type hM1_guard hM2_guard hM6_case hsb hsc hb2 hc2
                hnotB hallC hb_ne hc_ne hcard hbsum hcsum hLc_sum hLb_eq hno_p hnot_tight_p
                (hch_ge_fn p (by clear * - hp5; omega)) hjq_lt hjq_K (by clear * - hjq_b hkq_lt; omega) hq_lb hq_ub
            · exact s3a_allC_kill_q4 hp5 hsA2 hd_eq hW4 hW21 hV23 hV21 hmove_type hM1_guard hM1_5W
                hM1_45_guard hno_r1_44 hsb hb2 hallC hb_ne hc_ne hcard hcsum hLc_sum hLb_eq hno_p hq4' hVWq4
            · exact s3a_allC_kill_v3_w5 hqp hsA2 hd_eq hc_pos hW3 hV3 hWV7 hW23 hW21 hV23 hV21 hr_le1
                hmove_type hM1_guard hnot_all_z hsb hsc hb2 hc2 hnotB hallC hcard hbsum hcsum hLc_sum hLb_eq
                hno_p hnot_tight_p (hch_ge_fn p (by clear * - hp5; omega)) hV3' hW5 hq6 hallB2
            · rcases hq69 with ⟨_, hq6, hms1⟩ | ⟨_, hq9, hallB2⟩
              · have hr1 : rB + rC = 1 := by
                  by_contra h0; have := (hM1_guard (by clear * - h0 hr_le1; omega)).1; clear * - this hV23 hV3'; omega
                exact hM6_case ⟨hr1, hq6, hW4', hV3', hms1⟩
              · exact s3a_allC_kill_v3_w4_q9 hqp hW3 hV3 hWV7 hW21 hV23 hV21 hr_le1 hmove_type hM1_guard
                  hsb hsc hb2 hc2 hnotB hallC hcard hLc_sum hLb_eq hno_p hnot_tight_p
                  (hch_ge_fn p (by clear * - hp5; omega)) hV3' hW4' hallB2 hq9
            · clear * - hW3' hW4; omega

/-- Helper: closes `Lc = []` (`r₂(z) = 3`) in `S2_M3` (`rB = 1, rC = 0`) and `S3_M2` (`rB = 0, rC = 1`). -/
private lemma s3a_lc_nil
    {d p q sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf s₂ rB rC : ℕ} {Lb : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (_hsA2 : 2 ≤ sA) (hs₂_le : s₂ ≤ sA)
    (hd_eq : p + q + 2 + sA = d)
    (hw₂_eq : w₂ = v₂ + c_leaf) (hs₂_eq : 2 + s₂ = w₂)
    (hw₂_lt : w₂ < W₂) (hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < V₂) (hc_pos : 1 ≤ c_leaf)
    (hwv₁' : 3 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (_hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (_hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hmove_type : (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 0 ∧ rC = 1) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 1 ∧ rC = 0))
    (hM2_guard : rB = 0 → rC = 1 →
      ¬ (V₂ = V₁ ∧ c_leaf + 2 = W₂ ∧ ∀ x ∈ Lb, W₁ - 1 ≤ x))
    (hsb : Lb.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hble : ∀ x ∈ Lb, x ≤ W₁) (hnotB : ∃ x ∈ Lb, x < W₁)
    (hcard : Lb.length + 0 + rB + rC = p + q - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : 0 + V₁ + V₂ + c_leaf + rC = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate rB 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (c_leaf ::ₘ ((([] : List ℕ) : Multiset ℕ) + Multiset.replicate rC 1)) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLb2 := s3a_sum_ge_two_len hb2
  have hW4 : 4 ≤ W₁ := by
    rcases hmove_type with ⟨hc2', hc2W, _, _, _, _⟩ | ⟨hc2', hc2W, _, _, _, _⟩ <;> (clear * - hc2' hc2W hW21; omega)
  have hr1 : rB + rC = 1 := by
    rcases hmove_type with ⟨_, _, _, _, hrB, hrC⟩ | ⟨_, _, _, _, hrB, hrC⟩ <;> (clear * - hrB hrC; omega)
  have hslack : (w₂ + v₂) + 3 ≤ W₂ + V₂ := by clear * - hwv₁' hw₂_lt hv₂_lt; omega
  have hq_le_len : q - 3 ≤ Lb.length := by clear * - hcard hr1 hq4 hqp hp5; omega
  have hV1_ge : q + 1 ≤ V₁ := by
    rcases hmove_type with ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ <;>
      (clear * - hbsum hcsum hLb2 hcard hW21 hV21 hW4 hp5 hq4 hqp hc2' hc2W hrB hrC; omega)
  have hbl_ub : minSum Lb (q - 3) ≤ V₁ - 2 := by
    by_cases hlt : q + 1 ≤ p
    · have h2k : 2 * (q - 3) ≤ Lb.length := by clear * - hcard hr1 hlt hq4; omega
      have h2m := s3a_two_mul_minSum_le_sum hsb h2k
      rcases hmove_type with ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ <;>
        (clear * - h2m hbsum hcsum hW21 hV21 hW4 hc2' hc2W hrB hrC; omega)
    · have hpq : p = q := by clear * - hlt hqp; omega
      have hq5 : 5 ≤ q := by clear * - hpq hp5; omega
      have hcomp := minSum_add_maxSum_compl Lb hq_le_len
      rw [show Lb.length - (q - 3) = q - 4 by clear * - hcard hr1 hpq hq5; omega] at hcomp
      rcases hmove_type with ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩
      · by_cases hsp2 : ∃ x ∈ Lb, x + 2 ≤ W₁
        · have hst := s3a_minSum_le_maxSum_pred_add_sub2 hsb hsp2 (j := q - 3) (by clear * - hq5; omega) hq_le_len
          rw [show q - 3 - 1 = q - 4 by clear * - hq5; omega] at hst
          clear * - hcomp hst hbsum hcsum hV21 hc2W hrB hrC hW4 hV3; omega
        · push Not at hsp2
          have hst := s3a_minSum_le_maxSum_pred_add_pred hsb hnotB (j := q - 3) (by clear * - hq5; omega) hq_le_len
          rw [show q - 3 - 1 = q - 4 by clear * - hq5; omega] at hst
          by_contra hbad
          have heq : V₂ = V₁ ∧ c_leaf + 2 = W₂ := by
            clear * - hbad hcomp hst hbsum hcsum hV21 hc2W hrB hrC hW4 hV3; omega
          exact hM2_guard hrB hrC ⟨heq.1, heq.2, fun x hx => by have := hsp2 x hx; clear * - this; omega⟩
      · have hst := s3a_minSum_le_maxSum_pred_add_pred hsb hnotB (j := q - 3) (by clear * - hq5; omega) hq_le_len
        rw [show q - 3 - 1 = q - 4 by clear * - hq5; omega] at hst
        clear * - hcomp hst hbsum hcsum hV21 hc2W hrB hrC hW4 hV3; omega
  have hbh_ge := maxSum_ge_two_mul hb2 hq_le_len
  have h0m : minSum ([] : List ℕ) 0 = 0 := by simp [minSum]
  have h0M : maxSum ([] : List ℕ) 0 = 0 := by simp [maxSum]
  have hovl : spLo (minSum Lb (q - 3)) (minSum ([] : List ℕ) (q - 3 - (q - 3))) ≤
      spHi (maxSum Lb (q - 3)) W₁ (maxSum ([] : List ℕ) (q - 3 - (q - 3))) V₁ := by
    rw [Nat.sub_self, h0m, h0M]
    have hle := minSum_le_maxSum hsb hq_le_len
    exact s3a_spLo_le_spHi hW3 hV3 hWV7 hle le_rfl (by clear * - hbl_ub hV3; omega) (by clear * - hW3; omega)
  have hhi_lb : q ≤ spHi (maxSum Lb (q - 3)) W₁ (maxSum ([] : List ℕ) (q - 3 - (q - 3))) V₁ := by
    rw [Nat.sub_self, h0M]; unfold spHi
    clear * - hbh_ge hV1_ge hW4 hV3 hq4; omega
  rcases h1_r2_sbc1_keep_sp_apply (f₀ := q) (f₁ := p) (Lb := Lb) (Lc := []) hq4 (by clear * - hp5; omega)
    hs₂_le (by clear * - hd_eq; omega) hw₂_eq hs₂_eq hw₂_lt hv₂1 hv₂_lt hc_pos hwv₁' hW3 hV3 hWV7
    (by clear * - hr1; omega) hslack hsb List.Pairwise.nil hb2 (by simp) hble (by simp)
    (by simp only [List.length_nil]; clear * - hcard; omega) hbsum hcsum (Or.inl (by clear * - hr1; omega))
    (Or.inr (Or.inl (by simp))) hq_le_len le_rfl (by simp) hovl hhi_lb with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap q p], hfy, hfz, hxyz, htr⟩

/-- Helper for `h1_r2_sbc1_keep_post_sp1`: contradiction when `q = 4`. -/
private lemma s3a_sp1_contra_q4
    {d p q sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf rB rC : ℕ} {Lb Lc : List ℕ}
    (hp5 : 5 ≤ p) (hsA2 : 2 ≤ sA) (hd_eq : p + q + 2 + sA = d)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hW21 : W₂ ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hmove_type : (c_leaf = 1 ∧ W₂ = V₂ ∧ w₂ = W₂ - 1 ∧ v₂ = V₂ - 2 ∧ rB = 0 ∧ rC = 0) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 0 ∧ rC = 1) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 1 ∧ rC = 0))
    (hM2_guard : rB = 0 → rC = 1 → ¬ (V₂ = V₁ ∧ c_leaf + 2 = W₂))
    (hM1_not_sp1 : rB + rC = 0 → W₂ + 2 ≤ W₁ ∨ V₂ + 2 ≤ V₁)
    (hnot_43 : ¬ (W₁ = 4 ∧ V₁ = 3)) (hnot_34 : ¬ (W₁ = 3 ∧ V₁ = 4))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hblo : ∀ x ∈ Lb, W₁ - 1 ≤ x) (_hble : ∀ x ∈ Lb, x ≤ W₁)
    (hclo : ∀ y ∈ Lc, V₁ - 1 ≤ y)
    (_hnotB : ∃ x ∈ Lb, x < W₁)
    (hb_ne : 1 ≤ Lb.length) (hc_ne : 1 ≤ Lc.length)
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d)
    (hmin1_b : minSum Lb 1 = W₁ - 1) (hmin1_c : minSum Lc 1 = V₁ - 1)
    (hno_q : ∀ k, k ≤ Lb.length → k ≤ q - 3 → q - 3 - k ≤ Lc.length →
      ¬ (spLo (minSum Lb k) (minSum Lc (q - 3 - k)) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (q - 3 - k)) V₁ ∧
         q ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (q - 3 - k)) V₁))
    (hno_p : ∀ k, k ≤ Lb.length → k ≤ p - 3 → p - 3 - k ≤ Lc.length →
      ¬ (spLo (minSum Lb k) (minSum Lc (p - 3 - k)) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁ ∧
         p ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁))
    (hq4' : q = 4) :
    False := by
  have hLb_lo := s3a_sum_ge_mul_len hblo
  have hLc_lo := s3a_sum_ge_mul_len hclo
  have hWV_q4 : W₁ = V₁ ∨ (W₁ = 5 ∧ V₁ = 3) ∨ (W₁ = 3 ∧ V₁ = 5) := by
    by_contra hnone
    by_cases hWV : V₁ + 1 ≤ W₁
    · apply hno_q 0 (Nat.zero_le _) (by clear * - hq4'; omega) (by clear * - hq4' hc_ne; omega)
      rw [hq4']; simp only [show 4 - 3 - 0 = 1 by decide]
      have hmc1 := minSum_le_maxSum hsc hc_ne
      have h0b1 : minSum Lb 0 = 0 := by simp [minSum]
      have h0b2 : maxSum Lb 0 = 0 := by simp [maxSum]
      rw [hmin1_c] at hmc1 ⊢; rw [h0b1, h0b2]; unfold spLo spHi
      clear * - hmc1 hWV hW3 hV3 hWV7 hnone hnot_43; omega
    · have hVW : W₁ + 1 ≤ V₁ := by
        by_cases heq : W₁ = V₁
        · exact False.elim (hnone (Or.inl heq))
        · clear * - hWV heq; omega
      apply hno_q 1 hb_ne (by clear * - hq4'; omega) (by clear * - hq4'; omega)
      rw [hq4']; simp only [show 4 - 3 - 1 = 0 by decide]
      have hmb1 := minSum_le_maxSum hsb hb_ne
      have h0c1 : minSum Lc 0 = 0 := by simp [minSum]
      have h0c2 : maxSum Lc 0 = 0 := by simp [maxSum]
      rw [hmin1_b] at hmb1 ⊢; rw [h0c1, h0c2]; unfold spLo spHi
      clear * - hmb1 hVW hW3 hV3 hWV7 hnone hnot_34; omega
  have hmin_full_b : minSum Lb Lb.length = Lb.sum := by simp [minSum]
  have hmax_full_b : maxSum Lb Lb.length = Lb.sum := by simp [maxSum]
  have hmin_full_c : minSum Lc Lc.length = Lc.sum := by simp [minSum]
  have hmax_full_c : maxSum Lc Lc.length = Lc.sum := by simp [maxSum]
  rcases hmove_type with ⟨hc1, hWV, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩
  · have h5_or : 5 ≤ W₁ ∨ 5 ≤ V₁ := by
      have := hM1_not_sp1 (by clear * - hrB hrC; omega)
      clear * - this hW21 hV21 hV23 hWV; omega
    have hsum_rel : Lb.sum + W₁ = Lc.sum + V₁ + 1 := by clear * - hbsum hcsum hc1 hWV hrB hrC; omega
    by_cases hWleV : W₁ ≤ V₁
    · have hcomp := minSum_add_maxSum_compl Lb hb_ne
      have hbh : maxSum Lb (Lb.length - 1) = Lb.sum - (W₁ - 1) := by rw [hmin1_b] at hcomp; clear * - hcomp; omega
      have hbl_le : minSum Lb (Lb.length - 1) ≤ Lb.sum - (W₁ - 1) := by
        have := minSum_le_maxSum hsb (Nat.sub_le Lb.length 1); clear * - this hbh; omega
      apply hno_p (Lb.length - 1) (Nat.sub_le _ _) (by clear * - hcard hrB hrC hq4' hc_ne hb_ne; omega)
        (by clear * - hcard hrB hrC hq4' hc_ne hb_ne; omega)
      rw [show p - 3 - (Lb.length - 1) = Lc.length by clear * - hcard hrB hrC hq4' hc_ne hb_ne; omega,
        hmin_full_c, hmax_full_c, hbh]
      refine ⟨s3a_spLo_le_spHi hW3 hV3 hWV7 (by clear * - hbl_le; omega) le_rfl
        (by clear * - hbl_le hsum_rel hW3 hV3 hWleV; omega)
        (by clear * - hsum_rel hW3 hV3 hWleV; omega), ?_⟩
      unfold spHi
      rcases hWV_q4 with rfl | h53 | ⟨rfl, rfl⟩
      · have hW5 : 5 ≤ W₁ := by clear * - h5_or; omega
        have hLb4 : 4 * Lb.length ≤ Lb.sum := le_trans (Nat.mul_le_mul_right _ (by clear * - hW5; omega)) hLb_lo
        have hLc4 : 4 * Lc.length ≤ Lc.sum := le_trans (Nat.mul_le_mul_right _ (by clear * - hW5; omega)) hLc_lo
        clear * - hLb4 hLc4 hsum_rel hcard hrB hrC hq4' hp5 hW5 hb_ne hc_ne; omega
      · clear * - h53 hWleV; omega
      · clear * - hLb_lo hLc_lo hsum_rel hcard hrB hrC hq4' hp5; omega
    · have h53 : W₁ = 5 ∧ V₁ = 3 := by rcases hWV_q4 with h | h | h <;> (clear * - h hWleV; omega)
      rcases h53 with ⟨rfl, rfl⟩
      have hcomp := minSum_add_maxSum_compl Lc hc_ne
      have hch : maxSum Lc (Lc.length - 1) = Lc.sum - 2 := by rw [hmin1_c] at hcomp; clear * - hcomp; omega
      have hcl_le : minSum Lc (Lc.length - 1) ≤ Lc.sum - 2 := by
        have := minSum_le_maxSum hsc (Nat.sub_le Lc.length 1); clear * - this hch; omega
      apply hno_p Lb.length le_rfl (by clear * - hcard hrB hrC hq4' hc_ne; omega)
        (by clear * - hcard hrB hrC hq4' hc_ne; omega)
      rw [show p - 3 - Lb.length = Lc.length - 1 by clear * - hcard hrB hrC hq4' hc_ne; omega,
        hmin_full_b, hmax_full_b, hch]
      refine ⟨s3a_spLo_le_spHi (by decide) (by decide) (by decide) le_rfl (by clear * - hcl_le; omega)
        (by clear * - hsum_rel; omega) (by clear * - hcl_le hsum_rel; omega), ?_⟩
      unfold spHi
      clear * - hLb_lo hLc_lo hsum_rel hcard hrB hrC hq4' hp5 hb_ne hc_ne; omega
  · have hW4 : 4 ≤ W₁ := by clear * - hc2' hc2W hW21; omega
    apply hno_p Lb.length le_rfl (by clear * - hcard hrB hrC hq4'; omega) (by clear * - hcard hrB hrC hq4'; omega)
    rw [show p - 3 - Lb.length = Lc.length by clear * - hcard hrB hrC hq4'; omega,
      hmin_full_b, hmax_full_b, hmin_full_c, hmax_full_c]
    have hsum_rel : Lb.sum + W₁ + W₂ = Lc.sum + V₁ + V₂ + c_leaf + 1 := by clear * - hbsum hcsum hrB hrC; omega
    have hng := hM2_guard hrB hrC
    have hbc : Lb.sum ≤ Lc.sum + V₁ - 2 := by
      rcases hWV_q4 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_contra hbad
        have : V₂ = W₁ ∧ c_leaf + 2 = W₂ := by clear * - hbad hsum_rel hW21 hV21 hc2W; omega
        exact hng this
      · clear * - hsum_rel hW21 hV21 hc2W; omega
      · clear * - hW4; omega
    have hcb : Lc.sum ≤ Lb.sum + W₁ - 2 := by
      rcases hWV_q4 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - hsum_rel hW21 hV23 hc2' hW4; omega)
    refine ⟨s3a_spLo_le_spHi hW3 hV3 hWV7 le_rfl le_rfl hbc hcb, ?_⟩
    unfold spHi
    rcases hWV_q4 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hLb3 : 3 * Lb.length ≤ Lb.sum := le_trans (Nat.mul_le_mul_right _ (by clear * - hW4; omega)) hLb_lo
      have hLc3 : 3 * Lc.length ≤ Lc.sum := le_trans (Nat.mul_le_mul_right _ (by clear * - hW4; omega)) hLc_lo
      clear * - hLb3 hLc3 hbc hcb hcard hrB hrC hq4' hp5 hW4; omega
    · clear * - hd_eq hbsum hcsum hLb_lo hLc_lo hcard hrB hrC hq4' hp5 hsA2 hW21 hV21 hc2W hb_ne; omega
    · clear * - hW4; omega
  · have hW4 : 4 ≤ W₁ := by clear * - hc2' hc2W hW21; omega
    apply hno_p Lb.length le_rfl (by clear * - hcard hrB hrC hq4'; omega) (by clear * - hcard hrB hrC hq4'; omega)
    rw [show p - 3 - Lb.length = Lc.length by clear * - hcard hrB hrC hq4'; omega,
      hmin_full_b, hmax_full_b, hmin_full_c, hmax_full_c]
    have hsum_rel : Lb.sum + W₁ + W₂ + 1 = Lc.sum + V₁ + V₂ + c_leaf := by clear * - hbsum hcsum hrB hrC; omega
    have hbc : Lb.sum ≤ Lc.sum + V₁ - 2 := by
      rcases hWV_q4 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - hsum_rel hW21 hV21 hc2W hW4; omega)
    have hcb : Lc.sum ≤ Lb.sum + W₁ - 2 := by
      rcases hWV_q4 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - hsum_rel hW21 hV23 hc2' hW4; omega)
    refine ⟨s3a_spLo_le_spHi hW3 hV3 hWV7 le_rfl le_rfl hbc hcb, ?_⟩
    unfold spHi
    rcases hWV_q4 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hLb3 : 3 * Lb.length ≤ Lb.sum := le_trans (Nat.mul_le_mul_right _ (by clear * - hW4; omega)) hLb_lo
      have hLc3 : 3 * Lc.length ≤ Lc.sum := le_trans (Nat.mul_le_mul_right _ (by clear * - hW4; omega)) hLc_lo
      clear * - hLb3 hLc3 hbc hcb hcard hrB hrC hq4' hp5 hW4; omega
    · clear * - hd_eq hbsum hcsum hLb_lo hLc_lo hcard hrB hrC hq4' hp5 hsA2 hW21 hV21 hc2W hb_ne; omega
    · clear * - hW4; omega

/-- Helper for `h1_r2_sbc1_keep_post_sp1`: exact 3-way MID equality when `5 ≤ f₀` and `8 ≤ W₁ + V₁`. -/
private lemma s3a_sp1_mid_eq {f₀ W₁ V₁ k : ℕ} {Lb Lc : List ℕ}
    (hf₀5 : 5 ≤ f₀) (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV8 : 8 ≤ W₁ + V₁)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hblo : ∀ x ∈ Lb, W₁ - 1 ≤ x) (hclo : ∀ y ∈ Lc, V₁ - 1 ≤ y)
    (hnotB : ∃ x ∈ Lb, x < W₁) (hnotC : ∃ y ∈ Lc, y < V₁)
    (hk_lt : k < Lb.length) (hk_K : k < f₀ - 3) (hkc_le : f₀ - 3 - k ≤ Lc.length)
    (hf1 : maxSum Lb k + (W₁ - 1) ≤ minSum Lc (f₀ - 3 - k) ∨ maxSum Lb k + (W₁ - 1) < f₀)
    (hf2 : maxSum Lc (f₀ - 3 - (k + 1)) + (V₁ - 1) ≤ minSum Lb (k + 1) ∨
           maxSum Lc (f₀ - 3 - (k + 1)) + (V₁ - 1) < f₀) :
    minSum Lb (k + 1) = maxSum Lb k + (W₁ - 1) ∧
    minSum Lc (f₀ - 3 - k) = minSum Lb (k + 1) ∧
    maxSum Lc (f₀ - 3 - (k + 1)) + (V₁ - 1) = minSum Lb (k + 1) := by
  have hstepB := s3a_minSum_le_maxSum_pred_add_pred hsb hnotB (j := k + 1) (Nat.succ_pos k) (by clear * - hk_lt; omega)
  simp only [Nat.add_sub_cancel] at hstepB
  have hstepC := s3a_minSum_le_maxSum_pred_add_pred hsc hnotC (j := f₀ - 3 - k) (by clear * - hk_K; omega) hkc_le
  rw [show f₀ - 3 - k - 1 = f₀ - 3 - (k + 1) by clear * - hk_K; omega] at hstepC
  have hmb_lo : (W₁ - 1) * k ≤ maxSum Lb k :=
    le_trans (s3a_minSum_ge_mul hblo (k := k) (by clear * - hk_lt; omega))
      (minSum_le_maxSum hsb (k := k) (by clear * - hk_lt; omega))
  have hmc_lo : (V₁ - 1) * (f₀ - 3 - (k + 1)) ≤ maxSum Lc (f₀ - 3 - (k + 1)) :=
    le_trans (s3a_minSum_ge_mul hclo (k := f₀ - 3 - (k + 1)) (by clear * - hkc_le; omega))
      (minSum_le_maxSum hsc (k := f₀ - 3 - (k + 1)) (by clear * - hkc_le; omega))
  have hge_cl := s3a_minSum_ge_mul hclo (k := f₀ - 3 - k) hkc_le
  have hge_bl := s3a_minSum_ge_mul hblo (k := k + 1) (by clear * - hk_lt; omega)
  have hmulB_eq : (W₁ - 1) * (k + 1) = (W₁ - 1) * k + (W₁ - 1) := by ring
  have hmulC_eq : (V₁ - 1) * (f₀ - 3 - k) = (V₁ - 1) * (f₀ - 3 - (k + 1)) + (V₁ - 1) := by
    rw [show f₀ - 3 - k = (f₀ - 3 - (k + 1)) + 1 by clear * - hk_K; omega]; ring
  have h1_eq : maxSum Lb k + (W₁ - 1) ≤ minSum Lc (f₀ - 3 - k) := by
    rcases hf1 with h | h
    · exact h
    · have hmulB : (W₁ - 1) * (k + 1) ≤ f₀ - 1 := by clear * - h hmb_lo hmulB_eq hW3; omega
      have hmulC : (V₁ - 1) * (f₀ - 3 - k) ≤ f₀ - 1 := by
        rcases hf2 with h2 | h2
        · clear * - h h2 hstepB hmc_lo hmulC_eq hV3; omega
        · clear * - h2 hmc_lo hmulC_eq hV3; omega
      by_cases hW4 : 4 ≤ W₁
      · by_cases hV4 : 4 ≤ V₁
        · have h1 : 3 * (k + 1) ≤ (W₁ - 1) * (k + 1) := Nat.mul_le_mul_right _ (by clear * - hW4; omega)
          have h2 : 3 * (f₀ - 3 - k) ≤ (V₁ - 1) * (f₀ - 3 - k) := Nat.mul_le_mul_right _ (by clear * - hV4; omega)
          clear * - h1 h2 hmulB hmulC hf₀5 hk_K; omega
        · have hV3' : V₁ = 3 := by clear * - hV3 hV4; omega
          have hW5 : 5 ≤ W₁ := by clear * - hWV8 hV3'; omega
          have h4k : 4 * (k + 1) ≤ (W₁ - 1) * (k + 1) := Nat.mul_le_mul_right _ (by clear * - hW5; omega)
          rw [hV3'] at hmulC hge_cl
          have hk0 : k = 0 := by clear * - h4k hmulB hmulC hf₀5 hk_K; omega
          subst hk0; simp only [Nat.sub_zero] at hge_cl ⊢
          have hmb0 : maxSum Lb 0 = 0 := by simp [maxSum]
          rw [hmb0] at h ⊢; clear * - h hge_cl h4k hmulB hmulC hW5 hf₀5; omega
      · have hW3' : W₁ = 3 := by clear * - hW3 hW4; omega
        have hV5 : 5 ≤ V₁ := by clear * - hWV8 hW3'; omega
        rw [hW3'] at hmulB
        have h4c : 4 * (f₀ - 3 - k) ≤ (V₁ - 1) * (f₀ - 3 - k) := Nat.mul_le_mul_right _ (by clear * - hV5; omega)
        have hk1 : f₀ - 3 - k = 1 := by clear * - h4c hmulB hmulC hf₀5 hk_K; omega
        have hV5' : V₁ = 5 := by rw [hk1, mul_one] at hmulC; clear * - hmulC hV5 h4c hmulB hk1 hf₀5 hk_K; omega
        rw [hk1] at hge_cl ⊢; rw [hV5', mul_one] at hge_cl
        clear * - h hge_cl h4c hmulB hmulC hW3' hV5' hk1 hf₀5; omega
  have h2_eq : maxSum Lc (f₀ - 3 - (k + 1)) + (V₁ - 1) ≤ minSum Lb (k + 1) := by
    rcases hf2 with h | h
    · exact h
    · have hmulC : (V₁ - 1) * (f₀ - 3 - k) ≤ f₀ - 1 := by clear * - h hmc_lo hmulC_eq hV3; omega
      have hmulB : (W₁ - 1) * (k + 1) ≤ f₀ - 1 := by clear * - h h1_eq hstepC hmb_lo hmulB_eq hW3; omega
      by_cases hV4 : 4 ≤ V₁
      · by_cases hW4 : 4 ≤ W₁
        · have h1 : 3 * (k + 1) ≤ (W₁ - 1) * (k + 1) := Nat.mul_le_mul_right _ (by clear * - hW4; omega)
          have h2 : 3 * (f₀ - 3 - k) ≤ (V₁ - 1) * (f₀ - 3 - k) := Nat.mul_le_mul_right _ (by clear * - hV4; omega)
          clear * - h1 h2 hmulB hmulC hf₀5 hk_K; omega
        · have hW3' : W₁ = 3 := by clear * - hW3 hW4; omega
          have hV5 : 5 ≤ V₁ := by clear * - hWV8 hW3'; omega
          rw [hW3'] at hmulB hge_bl
          have h4c : 4 * (f₀ - 3 - k) ≤ (V₁ - 1) * (f₀ - 3 - k) := Nat.mul_le_mul_right _ (by clear * - hV5; omega)
          have hk1 : f₀ - 3 - k = 1 := by clear * - h4c hmulB hmulC hf₀5 hk_K; omega
          have hV5' : V₁ = 5 := by rw [hk1, mul_one] at hmulC; clear * - hmulC hV5 h4c hmulB hk1 hf₀5 hk_K; omega
          have hmc0 : maxSum Lc 0 = 0 := by simp [maxSum]
          rw [show f₀ - 3 - (k + 1) = 0 by clear * - hk1 hk_K; omega, hmc0]
          clear * - h hge_bl h4c hmulB hmulC hW3' hV5' hk1 hf₀5; omega
      · have hV3' : V₁ = 3 := by clear * - hV3 hV4; omega
        have hW5 : 5 ≤ W₁ := by clear * - hWV8 hV3'; omega
        rw [hV3'] at hmulC
        have h4k : 4 * (k + 1) ≤ (W₁ - 1) * (k + 1) := Nat.mul_le_mul_right _ (by clear * - hW5; omega)
        have hk0 : k = 0 := by clear * - h4k hmulB hmulC hf₀5 hk_K; omega
        subst hk0; simp only [zero_add, mul_one] at h hmulB hge_bl ⊢
        have hW5' : W₁ = 5 := by clear * - hmulB hmulC h4k hW5 hf₀5; omega
        clear * - h hge_bl h4k hmulB hmulC hW5' hV3' hf₀5; omega
  clear * - hstepB hstepC h1_eq h2_eq; omega

/-- Helper for `h1_r2_sbc1_keep_post_sp1`: contradiction when `5 ≤ q`. -/
private lemma s3a_sp1_contra_ge5
    {d p q sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf s₂ rB rC : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) (hs₂_le : s₂ ≤ sA)
    (hd_eq : p + q + 2 + sA = d)
    (hw₂_eq : w₂ = v₂ + c_leaf) (hs₂_eq : 2 + s₂ = w₂)
    (hw₂_lt : w₂ < W₂) (hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < V₂) (hc_pos : 1 ≤ c_leaf)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁) (hWV8 : 8 ≤ W₁ + V₁)
    (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁) (hr_le1 : rB + rC ≤ 1)
    (hmove_type : (c_leaf = 1 ∧ W₂ = V₂ ∧ w₂ = W₂ - 1 ∧ v₂ = V₂ - 2 ∧ rB = 0 ∧ rC = 0) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 0 ∧ rC = 1) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 1 ∧ rC = 0))
    (hM2_guard : rB = 0 → rC = 1 → ¬ (V₂ = V₁ ∧ c_leaf + 2 = W₂))
    (hc_le_W2 : c_leaf = 1 ∨ c_leaf + 2 ≤ W₂)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hblo : ∀ x ∈ Lb, W₁ - 1 ≤ x) (hclo : ∀ y ∈ Lc, V₁ - 1 ≤ y)
    (hnotB : ∃ x ∈ Lb, x < W₁) (hnotC : ∃ y ∈ Lc, y < V₁)
    (hb_ne : 1 ≤ Lb.length) (hc_ne : 1 ≤ Lc.length)
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d)
    (hno_q : ∀ k, k ≤ Lb.length → k ≤ q - 3 → q - 3 - k ≤ Lc.length →
      ¬ (spLo (minSum Lb k) (minSum Lc (q - 3 - k)) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (q - 3 - k)) V₁ ∧
         q ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (q - 3 - k)) V₁))
    (hno_p : ∀ k, k ≤ Lb.length → k ≤ p - 3 → p - 3 - k ≤ Lc.length →
      ¬ (spLo (minSum Lb k) (minSum Lc (p - 3 - k)) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁ ∧
         p ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁)) :
    False := by
  have hLb_lo := s3a_sum_ge_mul_len hblo
  have hnot_tight_fn : ∀ f₀, 5 ≤ f₀ → ∀ k, k ≤ Lb.length → k ≤ f₀ - 3 → f₀ - 3 - k ≤ Lc.length →
      ¬ (maxSum Lb k + (W₁ - 1) = f₀ ∧ maxSum Lc (f₀ - 3 - k) + (V₁ - 1) = f₀) := by
    intro f₀ hf₀5 k hk1 hk2 hk3 ⟨h1, h2⟩
    have hmb_lo : (W₁ - 1) * k ≤ maxSum Lb k :=
      le_trans (s3a_minSum_ge_mul hblo hk1) (minSum_le_maxSum hsb hk1)
    have hmc_lo : (V₁ - 1) * (f₀ - 3 - k) ≤ maxSum Lc (f₀ - 3 - k) :=
      le_trans (s3a_minSum_ge_mul hclo hk3) (minSum_le_maxSum hsc hk3)
    by_cases hW4 : 4 ≤ W₁
    · by_cases hV4 : 4 ≤ V₁
      · have h1' : 3 * k ≤ maxSum Lb k := le_trans (Nat.mul_le_mul_right k (by clear * - hW4; omega)) hmb_lo
        have h2' : 3 * (f₀ - 3 - k) ≤ maxSum Lc (f₀ - 3 - k) :=
          le_trans (Nat.mul_le_mul_right _ (by clear * - hV4; omega)) hmc_lo
        clear * - h1 h2 h1' h2' hk2 hf₀5 hW4 hV4; omega
      · have hV3' : V₁ = 3 := by clear * - hV3 hV4; omega
        have hW5 : 5 ≤ W₁ := by clear * - hWV8 hV3'; omega
        have h1' : 4 * k ≤ maxSum Lb k := le_trans (Nat.mul_le_mul_right k (by clear * - hW5; omega)) hmb_lo
        have h2' : 2 * (f₀ - 3 - k) ≤ maxSum Lc (f₀ - 3 - k) := maxSum_ge_two_mul hc2 hk3
        by_cases hk0 : k = 0
        · subst hk0; simp [maxSum] at h1; clear * - h1 h2 h2' hf₀5 hW5 hV3'; omega
        · clear * - h1 h2 h1' h2' hk0 hk2 hf₀5 hW5 hV3'; omega
    · have hW3' : W₁ = 3 := by clear * - hW3 hW4; omega
      have hV5 : 5 ≤ V₁ := by clear * - hWV8 hW3'; omega
      have h1' : 2 * k ≤ maxSum Lb k := maxSum_ge_two_mul hb2 hk1
      have h2' : 4 * (f₀ - 3 - k) ≤ maxSum Lc (f₀ - 3 - k) :=
        le_trans (Nat.mul_le_mul_right _ (by clear * - hV5; omega)) hmc_lo
      by_cases hkc0 : f₀ - 3 - k = 0
      · rw [hkc0] at h2; simp [maxSum] at h2; clear * - h1 h2 h1' hf₀5 hW3' hV5 hkc0; omega
      · clear * - h1 h2 h1' h2' hkc0 hk2 hf₀5 hW3' hV5; omega
  have hch_ge_fn : ∀ f₀, 5 ≤ f₀ → ∀ j, j ≤ Lb.length → j ≤ f₀ - 3 → f₀ - 3 - j ≤ Lc.length →
      minSum Lb j ≤ minSum Lc (f₀ - 3 - j) → f₀ ≤ maxSum Lc (f₀ - 3 - j) + (V₁ - 1) := by
    intro f₀ hf₀5 j hj1 hj2 hj3 hle
    have hmc := maxSum_ge_two_mul hc2 hj3
    have hmc_le := minSum_le_maxSum hsc hj3
    by_cases hV4 : 4 ≤ V₁
    · have hmb := s3a_minSum_ge_mul hb2 hj1
      clear * - hmb hmc hmc_le hle hj2 hf₀5 hV4; omega
    · have hW5 : 5 ≤ W₁ := by clear * - hWV8 hV3 hV4; omega
      have hmb : 4 * j ≤ minSum Lb j :=
        le_trans (Nat.mul_le_mul_right j (by clear * - hW5; omega)) (s3a_minSum_ge_mul hblo hj1)
      clear * - hmb hmc hmc_le hle hj2 hf₀5 hV3; omega
  have hp_c_ok : p ≤ Lc.sum + (V₁ - 1) := by
    rcases hmove_type with ⟨hc1, hWV, hw, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩
    · clear * - hd_eq hcsum hs₂_le hs₂_eq hc1 hWV hw hrC hW23 hq5 hV3; omega
    · have hLc2' := s3a_sum_ge_two_len hc2
      have hLb3 : 3 * Lb.length ≤ Lb.sum :=
        le_trans (Nat.mul_le_mul_right _ (by clear * - hc2' hc2W hW21; omega)) hLb_lo
      clear * - hbsum hcsum hcard hLb3 hLc2' hb_ne hV21 hW21 hc2' hc2W hrB hrC hq5 hV3; omega
    · have hLc2' := s3a_sum_ge_two_len hc2
      have hLb3 : 3 * Lb.length ≤ Lb.sum :=
        le_trans (Nat.mul_le_mul_right _ (by clear * - hc2' hc2W hW21; omega)) hLb_lo
      clear * - hbsum hcsum hcard hLb3 hLc2' hb_ne hV21 hW21 hc2' hc2W hrB hrC hq5 hV3; omega
  have hp_b_ok : p ≤ Lb.sum + (W₁ - 1) := by
    rcases hmove_type with ⟨hc1, hWV, hw, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩
    · clear * - hd_eq hbsum hs₂_le hs₂_eq hc1 hWV hw hrB hW23 hq5 hW3; omega
    · have hLb2' := s3a_sum_ge_two_len hb2
      have hLc2' := s3a_sum_ge_two_len hc2
      clear * - hbsum hcsum hcard hLb2' hLc2' hW21 hV23 hc2' hc2W hrB hrC hq5 hV3 hW3; omega
    · have hLb2' := s3a_sum_ge_two_len hb2
      have hLc2' := s3a_sum_ge_two_len hc2
      clear * - hbsum hcsum hcard hLb2' hLc2' hW21 hV23 hc2' hc2W hrB hrC hq5 hV3 hW3; omega
  have hq_end := s3a_q_endpoints_ok hq4 hqp hp5 hs₂_le hd_eq hw₂_eq hs₂_eq hw₂_lt hv₂1 hv₂_lt hc_pos
    hW3 hV3 hWV7 hW23 (Or.inl hW21) hV23 hV21 hr_le1 hc_le_W2 hsb hsc hb2 hc2 hb_ne hc_ne hcard hbsum hcsum
  have hq_sig := s3a_cross_fail_sig hq4 hW3 hV3 hWV7 hsb hsc hb2 hc2
    (by clear * - hcard hr_le1 hq5 hp5; omega) hno_q (hnot_tight_fn q hq5) (hch_ge_fn q hq5)
  rcases hq_sig with ⟨hL1, _, hL3⟩ | ⟨hR1, _, hR3⟩ | ⟨kq, hkq_lt, hkq_K, hkcq_le, _, _, hqf1, hqf2⟩
  · have h := hq_end.1 hL1; rcases hL3 with h1 | h1 <;> (clear * - h h1; omega)
  · have h := hq_end.2 hR1; rcases hR3 with h1 | h1 <;> (clear * - h h1; omega)
  · rcases s3a_sp1_mid_eq hq5 hW3 hV3 hWV8 hsb hsc hblo hclo hnotB hnotC hkq_lt hkq_K hkcq_le hqf1 hqf2 with ⟨hQ1, hQ3, hQ2⟩
    set kcq := q - 3 - kq
    have hp_sig := s3a_cross_fail_sig (by clear * - hp5; omega) hW3 hV3 hWV7 hsb hsc hb2 hc2
      (by clear * - hcard hr_le1 hq5 hp5; omega) hno_p (hnot_tight_fn p hp5) (hch_ge_fn p hp5)
    rcases hp_sig with ⟨hLp1, _, hLp3⟩ | ⟨hRp1, _, hRp3⟩ | ⟨kp, hkp_lt, hkp_K, hkcp_le, _, _, hpf1, hpf2⟩
    · rcases hLp3 with h1 | h2
      · set kbp := p - 3 - Lc.length
        by_cases hsum_le : kbp + (kq + 1) ≤ Lb.length
        · have hc := minSum_add_maxSum_compl Lb (k := kq + 1) (by clear * - hkq_lt; omega)
          have hm1 := minSum_le_maxSum hsb (k := kbp) (by clear * - hsum_le; omega)
          have hm2 : maxSum Lb kbp ≤ maxSum Lb (Lb.length - (kq + 1)) := maxSum_mono Lb (by clear * - hsum_le; omega)
          have hge : Lc.sum + 2 * (V₁ - 1) ≤ Lb.sum := by clear * - hc hm1 hm2 h1 hQ2; omega
          rcases hmove_type with ⟨hc1, hWV, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩
          · clear * - hge hbsum hcsum hW3 hV3 hWV7 hW21 hV21 hc1 hWV hrB hrC; omega
          · clear * - hge hbsum hcsum hW3 hV3 hWV7 hW21 hV21 hc2' hc2W hrB hrC; omega
          · clear * - hge hbsum hcsum hW3 hV3 hWV7 hW21 hV21 hc2' hc2W hrB hrC; omega
        · have hr1 : rB + rC = 1 := by clear * - hsum_le hcard hLp1 hkq_K hkcq_le hr_le1 hq5 hp5; omega
          have hkbp_eq : Lb.length - (kq + 1) = kbp - 1 := by
            clear * - hsum_le hcard hLp1 hkq_K hkcq_le hr1 hq5 hp5; omega
          have hst := s3a_minSum_le_maxSum_pred_add_pred hsb hnotB (j := kbp)
            (by clear * - hsum_le hkq_lt; omega) (by clear * - hcard hr1 hLp1 hq5 hp5; omega)
          have hc := minSum_add_maxSum_compl Lb (k := kq + 1) (by clear * - hkq_lt; omega)
          rw [hkbp_eq] at hc
          have hge : Lc.sum + 2 * (V₁ - 1) ≤ Lb.sum + (W₁ - 1) := by clear * - hc hst h1 hQ2; omega
          rcases hmove_type with ⟨_, _, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩
          · clear * - hr1 hrB hrC; omega
          · exact hM2_guard hrB hrC (by clear * - hge hbsum hcsum hV21 hc2W hrB hrC hW3 hV3; omega)
          · clear * - hge hbsum hcsum hV21 hc2W hrB hrC hW3 hV3; omega
      · clear * - h2 hp_c_ok; omega
    · rcases hRp3 with h1 | h2
      · set kcp := p - 3 - Lb.length
        by_cases hsum_le : kcq + kcp ≤ Lc.length
        · have hc := minSum_add_maxSum_compl Lc hkcq_le
          have hm1 := minSum_le_maxSum hsc (k := kcp) (by clear * - hsum_le; omega)
          have hm2 : maxSum Lc kcp ≤ maxSum Lc (Lc.length - kcq) := maxSum_mono Lc (by clear * - hsum_le; omega)
          have hge : Lb.sum + 2 * (W₁ - 1) ≤ Lc.sum := by clear * - hc hm1 hm2 h1 hQ1 hQ3; omega
          rcases hmove_type with ⟨hc1, hWV, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩
          · clear * - hge hbsum hcsum hW3 hV3 hW21 hV23 hc_pos hc1 hWV hrB hrC; omega
          · clear * - hge hbsum hcsum hW3 hV3 hW21 hV23 hc_pos hc2' hc2W hrB hrC; omega
          · clear * - hge hbsum hcsum hW3 hV3 hW21 hV23 hc_pos hc2' hc2W hrB hrC; omega
        · have hr1 : rB + rC = 1 := by clear * - hsum_le hcard hRp1 hkq_lt hkq_K hr_le1 hq5 hp5; omega
          have hst := s3a_minSum_le_maxSum_pred_add_pred hsc hnotC (j := kcp)
            (by clear * - hsum_le hkcq_le; omega) (by clear * - hcard hr1 hRp1 hq5 hp5; omega)
          have hc := minSum_add_maxSum_compl Lc hkcq_le
          rw [show Lc.length - kcq = kcp - 1 by clear * - hsum_le hcard hRp1 hkq_lt hkq_K hr1 hq5 hp5; omega] at hc
          have hge : Lb.sum + 2 * (W₁ - 1) ≤ Lc.sum + (V₁ - 1) := by clear * - hc hst h1 hQ1 hQ3; omega
          rcases hmove_type with ⟨_, _, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩
          · clear * - hr1 hrB hrC; omega
          · clear * - hge hbsum hcsum hW3 hV3 hW21 hV23 hc2' hc2W hrB hrC; omega
          · clear * - hge hbsum hcsum hW3 hV3 hW21 hV23 hc2' hc2W hrB hrC; omega
      · clear * - h2 hp_b_ok; omega
    · rcases s3a_sp1_mid_eq hp5 hW3 hV3 hWV8 hsb hsc hblo hclo hnotB hnotC hkp_lt hkp_K hkcp_le hpf1 hpf2 with ⟨hP1, hP3, hP2⟩
      set kcp := p - 3 - kp
      have htot : (kq + kp) + (kcq + kcp) = Lb.length + Lc.length + (rB + rC) := by
        clear * - hcard hkq_K hkp_K hq5 hp5; omega
      by_cases hsA : Lb.length ≤ kq + kp
      · have hcB := minSum_add_maxSum_compl Lb (k := kq) (by clear * - hkq_lt; omega)
        have hmB1 := minSum_le_maxSum hsb (k := kq) (by clear * - hkq_lt; omega)
        have hmB2 : maxSum Lb (Lb.length - kq) ≤ maxSum Lb kp := maxSum_mono Lb (by clear * - hsA; omega)
        have hLb_ub : Lb.sum + 2 * (W₁ - 1) ≤ minSum Lc kcq + minSum Lc kcp := by
          clear * - hcB hmB1 hmB2 hQ1 hQ3 hP1 hP3; omega
        by_cases hc_le : kcq + kcp ≤ Lc.length
        · have hcC := minSum_add_maxSum_compl Lc hkcq_le
          have hmC1 := minSum_le_maxSum hsc hkcp_le
          have hmC2 : maxSum Lc kcp ≤ maxSum Lc (Lc.length - kcq) := maxSum_mono Lc (by clear * - hc_le; omega)
          rcases hmove_type with ⟨hc1, hWV, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩
          · clear * - hLb_ub hcC hmC1 hmC2 hbsum hcsum hW3 hV3 hW21 hV23 hc_pos hc1 hWV hrB hrC; omega
          · clear * - hLb_ub hcC hmC1 hmC2 hbsum hcsum hW3 hV3 hW21 hV23 hc_pos hc2' hc2W hrB hrC; omega
          · clear * - hLb_ub hcC hmC1 hmC2 hbsum hcsum hW3 hV3 hW21 hV23 hc_pos hc2' hc2W hrB hrC; omega
        · have hr1 : rB + rC = 1 := by clear * - htot hsA hc_le hr_le1; omega
          have hcC := minSum_add_maxSum_compl Lc hkcq_le
          rw [show Lc.length - kcq = kcp - 1 by clear * - htot hsA hc_le hr1 hkp_K; omega] at hcC
          have hst := s3a_minSum_le_maxSum_pred_add_pred hsc hnotC (j := kcp) (by clear * - hkp_K; omega) hkcp_le
          rcases hmove_type with ⟨_, _, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩
          · clear * - hr1 hrB hrC; omega
          · clear * - hLb_ub hcC hst hbsum hcsum hW3 hV3 hW21 hV23 hc2' hc2W hrB hrC; omega
          · clear * - hLb_ub hcC hst hbsum hcsum hW3 hV3 hW21 hV23 hc2' hc2W hrB hrC; omega
      · by_cases hsB2 : rB + rC = 0 ∧ kq + kp = Lb.length - 1
        · have hcB := minSum_add_maxSum_compl Lb (k := kq + 1) (by clear * - hkq_lt; omega)
          rw [show Lb.length - (kq + 1) = kp by clear * - hsB2 hb_ne; omega] at hcB
          have hcC := minSum_add_maxSum_compl Lc hkcq_le
          rw [show Lc.length - kcq = kcp - 1 by clear * - htot hsB2 hb_ne hkp_K; omega] at hcC
          have hP2' : maxSum Lc (kcp - 1) + (V₁ - 1) = minSum Lb (kp + 1) := by
            simpa [kcp, show p - 3 - (kp + 1) = p - 3 - kp - 1 by clear * - hkp_K; omega] using hP2
          rcases hmove_type with ⟨hc1, hWV, _, _, hrB, hrC⟩ | ⟨_, _, _, _, hrB, hrC⟩ | ⟨_, _, _, _, hrB, hrC⟩
          · clear * - hcB hcC hQ3 hP1 hP3 hP2' hbsum hcsum hc1 hWV hrB hrC hW3 hV3; omega
          · clear * - hsB2 hrB hrC; omega
          · clear * - hsB2 hrB hrC; omega
        · have hcC := minSum_add_maxSum_compl Lc (k := kcq - 1) (by clear * - hkcq_le; omega)
          have hmC1 := minSum_le_maxSum hsc (k := kcq - 1) (by clear * - hkcq_le; omega)
          have hmC2 : maxSum Lc (Lc.length - (kcq - 1)) ≤ maxSum Lc (kcp - 1) :=
            maxSum_mono Lc (by clear * - htot hsA hsB2 hr_le1 hkq_K hkp_K; omega)
          have hQ2' : maxSum Lc (kcq - 1) + (V₁ - 1) = minSum Lb (kq + 1) := by
            simpa [kcq, show q - 3 - (kq + 1) = q - 3 - kq - 1 by clear * - hkq_K; omega] using hQ2
          have hP2' : maxSum Lc (kcp - 1) + (V₁ - 1) = minSum Lb (kp + 1) := by
            simpa [kcp, show p - 3 - (kp + 1) = p - 3 - kp - 1 by clear * - hkp_K; omega] using hP2
          have hLc_ub : Lc.sum + 2 * (V₁ - 1) ≤ minSum Lb (kq + 1) + minSum Lb (kp + 1) := by
            clear * - hcC hmC1 hmC2 hQ2' hP2'; omega
          by_cases hb_le : (kq + 1) + (kp + 1) ≤ Lb.length
          · have hcB := minSum_add_maxSum_compl Lb (k := kq + 1) (by clear * - hkq_lt; omega)
            have hmB1 := minSum_le_maxSum hsb (k := kp + 1) (by clear * - hkp_lt; omega)
            have hmB2 : maxSum Lb (kp + 1) ≤ maxSum Lb (Lb.length - (kq + 1)) := maxSum_mono Lb (by clear * - hb_le; omega)
            rcases hmove_type with ⟨hc1, hWV, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩
            · clear * - hLc_ub hcB hmB1 hmB2 hbsum hcsum hW3 hV3 hWV7 hW21 hV21 hc1 hWV hrB hrC; omega
            · clear * - hLc_ub hcB hmB1 hmB2 hbsum hcsum hW3 hV3 hWV7 hW21 hV21 hc2' hc2W hrB hrC; omega
            · clear * - hLc_ub hcB hmB1 hmB2 hbsum hcsum hW3 hV3 hWV7 hW21 hV21 hc2' hc2W hrB hrC; omega
          · have hr1 : rB + rC = 1 := by clear * - hsA hsB2 hb_le hr_le1 hb_ne; omega
            have hcB := minSum_add_maxSum_compl Lb (k := kq + 1) (by clear * - hkq_lt; omega)
            rw [show Lb.length - (kq + 1) = kp by clear * - hsA hb_le hb_ne; omega] at hcB
            have hst := s3a_minSum_le_maxSum_pred_add_pred hsb hnotB (j := kp + 1) (Nat.succ_pos kp) (by clear * - hkp_lt; omega)
            simp only [Nat.add_sub_cancel] at hst
            rcases hmove_type with ⟨_, _, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, hrB, hrC⟩
            · clear * - hr1 hrB hrC; omega
            · exact hM2_guard hrB hrC (by clear * - hLc_ub hcB hst hbsum hcsum hV21 hc2W hrB hrC hW3 hV3; omega)
            · clear * - hLc_ub hcB hst hbsum hcsum hV21 hc2W hrB hrC hW3 hV3; omega

/-- Closes `POST_SP1` (`¬sp2`, `¬allB`, `¬allC`: `Lb ⊆ {W₁ - 1, W₁}` and `Lc ⊆ {V₁ - 1, V₁}`)
    for ALL Branch A moves (`S2_M3`, `S3_M2`, `S4_M1_FB`)! -/
private lemma h1_r2_sbc1_keep_post_sp1
    {d p q sA W₁ W₂ V₁ V₂ w₂ v₂ c_leaf s₂ rB rC : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (hsA2 : 2 ≤ sA) (hs₂_le : s₂ ≤ sA)
    (hd_eq : p + q + 2 + sA = d)
    (hw₂_eq : w₂ = v₂ + c_leaf) (hs₂_eq : 2 + s₂ = w₂)
    (hw₂_lt : w₂ < W₂) (hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < V₂) (hc_pos : 1 ≤ c_leaf)
    (hwv₁' : 3 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁) (hr_le1 : rB + rC ≤ 1)
    (hmove_type : (c_leaf = 1 ∧ W₂ = V₂ ∧ w₂ = W₂ - 1 ∧ v₂ = V₂ - 2 ∧ rB = 0 ∧ rC = 0) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 0 ∧ rC = 1) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ w₂ = c_leaf + 1 ∧ v₂ = 1 ∧ rB = 1 ∧ rC = 0))
    (hM2_guard : rB = 0 → rC = 1 → ¬ (V₂ = V₁ ∧ c_leaf + 2 = W₂))
    (hM1_not_sp1 : rB + rC = 0 → W₂ + 2 ≤ W₁ ∨ V₂ + 2 ≤ V₁)
    (hnot_43 : ¬ (W₁ = 4 ∧ V₁ = 3))
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hblo : ∀ x ∈ Lb, W₁ - 1 ≤ x) (hble : ∀ x ∈ Lb, x ≤ W₁)
    (hclo : ∀ y ∈ Lc, V₁ - 1 ≤ y) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hnotB : ∃ x ∈ Lb, x < W₁) (hnotC : ∃ y ∈ Lc, y < V₁)
    (hb_ne : 1 ≤ Lb.length) (hc_ne : 1 ≤ Lc.length)
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate rB 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (c_leaf ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1)) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hgb1 : maxGapOk 1 Lb := maxGapOk_of_le_add hblo hble (by clear * - hW3; omega)
  have hgc1 : maxGapOk 1 Lc := maxGapOk_of_le_add hclo hcle (by clear * - hV3; omega)
  have hm1_ok : 1 ≤ rB + rC ∨ (W₂ - w₂ = 1 ∧ V₂ - v₂ = 2) ∨ (V₂ - v₂ = 1 ∧ W₂ - w₂ = 2) := by
    rcases hmove_type with ⟨_, _, hw, hv, _, _⟩ | ⟨_, _, _, _, hrB, hrC⟩ | ⟨_, _, _, _, hrB, hrC⟩
    · right; left; clear * - hw hv hW23 hV23; omega
    · left; clear * - hrB hrC; omega
    · left; clear * - hrB hrC; omega
  have hslack : (w₂ + v₂) + 3 ≤ W₂ + V₂ := by clear * - hwv₁' hw₂_lt hv₂_lt; omega
  have hc_le_W2 : c_leaf = 1 ∨ c_leaf + 2 ≤ W₂ := by
    rcases hmove_type with ⟨hc1, _, _, _, _, _⟩ | ⟨_, hc2', _, _, _, _⟩ | ⟨_, hc2', _, _, _, _⟩
    · exact Or.inl hc1
    · exact Or.inr hc2'
    · exact Or.inr hc2'
  by_cases hq_hit : ∃ k, k ≤ Lb.length ∧ k ≤ q - 3 ∧ q - 3 - k ≤ Lc.length ∧
      spLo (minSum Lb k) (minSum Lc (q - 3 - k)) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (q - 3 - k)) V₁ ∧
      q ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (q - 3 - k)) V₁
  · rcases hq_hit with ⟨k, h1, h2, h3, hovl, hhi⟩
    rcases h1_r2_sbc1_keep_sp_apply (f₀ := q) (f₁ := p) hq4 (by clear * - hp5; omega) hs₂_le
      (by clear * - hd_eq; omega) hw₂_eq hs₂_eq hw₂_lt hv₂1 hv₂_lt hc_pos hwv₁' hW3 hV3 hWV7 hr_le1
      hslack hsb hsc hb2 hc2 hble hcle (by clear * - hcard; omega) hbsum hcsum
      hm1_ok (Or.inr (Or.inr ⟨hgb1, hgc1⟩)) h1 h2 h3 hovl hhi with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap q p], hfy, hfz, hxyz, htr⟩
  · by_cases hp_hit : ∃ k, k ≤ Lb.length ∧ k ≤ p - 3 ∧ p - 3 - k ≤ Lc.length ∧
        spLo (minSum Lb k) (minSum Lc (p - 3 - k)) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁ ∧
        p ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁
    · rcases hp_hit with ⟨k, h1, h2, h3, hovl, hhi⟩
      exact h1_r2_sbc1_keep_sp_apply (f₀ := p) (f₁ := q) (by clear * - hp5; omega) hq4 hs₂_le hd_eq
        hw₂_eq hs₂_eq hw₂_lt hv₂1 hv₂_lt hc_pos hwv₁' hW3 hV3 hWV7 hr_le1 hslack hsb hsc hb2 hc2
        hble hcle hcard hbsum hcsum hm1_ok (Or.inr (Or.inr ⟨hgb1, hgc1⟩)) h1 h2 h3 hovl hhi
    · exfalso
      have hno_q : ∀ k, k ≤ Lb.length → k ≤ q - 3 → q - 3 - k ≤ Lc.length →
          ¬ (spLo (minSum Lb k) (minSum Lc (q - 3 - k)) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (q - 3 - k)) V₁ ∧
             q ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (q - 3 - k)) V₁) := fun k h1 h2 h3 h => hq_hit ⟨k, h1, h2, h3, h.1, h.2⟩
      have hno_p : ∀ k, k ≤ Lb.length → k ≤ p - 3 → p - 3 - k ≤ Lc.length →
          ¬ (spLo (minSum Lb k) (minSum Lc (p - 3 - k)) ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁ ∧
             p ≤ spHi (maxSum Lb k) W₁ (maxSum Lc (p - 3 - k)) V₁) := fun k h1 h2 h3 h => hp_hit ⟨k, h1, h2, h3, h.1, h.2⟩
      have hmin1_b : minSum Lb 1 = W₁ - 1 := by
        have hlo := s3a_minSum_ge_mul hblo hb_ne
        have hhi : minSum Lb 1 ≤ W₁ - 1 := by
          rcases hnotB with ⟨x, hx, hxlt⟩
          cases Lb with
          | nil => simp at hx
          | cons a tl =>
            simp only [minSum, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
            rcases List.mem_cons.mp hx with rfl | hxtl
            · clear * - hxlt; omega
            · have := (List.pairwise_cons.mp hsb).1 x hxtl; clear * - this hxlt; omega
        clear * - hlo hhi; omega
      have hmin1_c : minSum Lc 1 = V₁ - 1 := by
        have hlo := s3a_minSum_ge_mul hclo hc_ne
        have hhi : minSum Lc 1 ≤ V₁ - 1 := by
          rcases hnotC with ⟨y, hy, hylt⟩
          cases Lc with
          | nil => simp at hy
          | cons a tl =>
            simp only [minSum, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
            rcases List.mem_cons.mp hy with rfl | hytl
            · clear * - hylt; omega
            · have := (List.pairwise_cons.mp hsc).1 y hytl; clear * - this hylt; omega
        clear * - hlo hhi; omega
      have hnot_34 : ¬ (W₁ = 3 ∧ V₁ = 4) := by
        intro ⟨h1, h2⟩
        rcases hmove_type with ⟨_, _, _, _, hrB, hrC⟩ | ⟨hc2', hc2W, _, _, _, _⟩ | ⟨hc2', hc2W, _, _, _, _⟩
        · have := hM1_not_sp1 (by clear * - hrB hrC; omega); clear * - this h1 h2 hW23 hV23; omega
        · clear * - hc2' hc2W hW21 h1; omega
        · clear * - hc2' hc2W hW21 h1; omega
      by_cases hq4' : q = 4
      · exact s3a_sp1_contra_q4 hp5 hsA2 hd_eq hW3 hV3 hWV7 hW21 hV23 hV21 hmove_type hM2_guard
          hM1_not_sp1 hnot_43 hnot_34 hsb hsc hblo hble hclo hnotB hb_ne hc_ne hcard hbsum hcsum
          hmin1_b hmin1_c hno_q hno_p hq4'
      · have hq5 : 5 ≤ q := by clear * - hq4 hq4'; omega
        have hWV8 : 8 ≤ W₁ + V₁ := by
          by_contra hlt
          by_cases hW4 : W₁ = 4
          · exact hnot_43 ⟨hW4, by clear * - hlt hWV7 hW4; omega⟩
          · exact hnot_34 ⟨by clear * - hlt hWV7 hW3 hV3 hW4; omega, by clear * - hlt hWV7 hW3 hV3 hW4; omega⟩
        exact s3a_sp1_contra_ge5 hq4 hqp hp5 hq5 hs₂_le hd_eq hw₂_eq hs₂_eq hw₂_lt hv₂1 hv₂_lt hc_pos
          hW3 hV3 hWV7 hWV8 hW23 hW21 hV23 hV21 hr_le1 hmove_type hM2_guard hc_le_W2 hsb hsc hb2 hc2
          hblo hclo hnotB hnotC hb_ne hc_ne hcard hbsum hcsum hno_q hno_p


-- === Section 4B.3a Top-Level Branch A Dispatcher (`h1_2inA_gen_sbc1_keep`) ===

/-- Every non-empty `Multiset ℕ` attains a maximum element. -/
private lemma s3a_ms_exists_max {M : Multiset ℕ} (hne : M ≠ 0) :
    ∃ m ∈ M, ∀ x ∈ M, x ≤ m := by
  have hne' : M.toFinset.Nonempty := by
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨x, hx⟩
    exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
  refine ⟨M.toFinset.max' hne', Multiset.mem_toFinset.mp (Finset.max'_mem _ _), fun x hx => ?_⟩
  exact Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hx)

/-- Every non-empty `Multiset ℕ` attains a minimum element. -/
private lemma s3a_ms_exists_min {M : Multiset ℕ} (hne : M ≠ 0) :
    ∃ m ∈ M, ∀ x ∈ M, m ≤ x := by
  have hne' : M.toFinset.Nonempty := by
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨x, hx⟩
    exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
  refine ⟨M.toFinset.min' hne', Multiset.mem_toFinset.mp (Finset.min'_mem _ _), fun x hx => ?_⟩
  exact Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hx)

/-- Every non-empty predicate subset of `Multiset ℕ` attains a maximum element. -/
private lemma s3a_ms_exists_max_prop {M : Multiset ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hex : ∃ x ∈ M, P x) : ∃ m ∈ M, P m ∧ ∀ x ∈ M, P x → x ≤ m := by
  have hne : M.filter P ≠ 0 := by
    intro h
    rcases hex with ⟨x, hx, hpx⟩
    have hmem : x ∈ M.filter P := Multiset.mem_filter.mpr ⟨hx, hpx⟩
    simp [h] at hmem
  rcases s3a_ms_exists_max hne with ⟨m, hm, hmax⟩
  rcases Multiset.mem_filter.mp hm with ⟨hmM, hpm⟩
  exact ⟨m, hmM, hpm, fun x hx hpx => hmax x (Multiset.mem_filter.mpr ⟨hx, hpx⟩)⟩

/-- Optimality of picking `V₂ = max(M)` and `c_leaf = min(M.erase V₂)` over any pair `{a, b} ≤ M`. -/
private lemma s3a_min_after_max_le {M : Multiset ℕ} {V₂ c_leaf a b : ℕ}
    (_hV2_mem : V₂ ∈ M) (hV2_max : ∀ x ∈ M, x ≤ V₂)
    (hc_min : ∀ x ∈ M.erase V₂, c_leaf ≤ x)
    (hpair : ({a, b} : Multiset ℕ) ≤ M) :
    c_leaf ≤ b := by
  by_cases hbV : b = V₂
  · subst hbV
    have ha_in : a ∈ M.erase b := by
      have h1 : ({a} : Multiset ℕ) + {b} ≤ M := by
        simpa [Multiset.insert_eq_cons, Multiset.singleton_add] using hpair
      have h2 := Multiset.le_iff_exists_add.mp h1
      rcases h2 with ⟨t, rfl⟩
      rw [show ({a} : Multiset ℕ) + {b} + t = {b} + ({a} + t) by abel,
        Multiset.erase_add_left_pos _ (Multiset.mem_singleton_self b),
        Multiset.erase_singleton, zero_add]
      simp
    exact le_trans (hc_min a ha_in) (hV2_max a (Multiset.mem_of_mem_erase ha_in))
  · have hb_in : b ∈ M.erase V₂ :=
      (Multiset.mem_erase_of_ne hbV).mpr (Multiset.mem_of_le hpair (by simp))
    exact hc_min b hb_in

/-- Helper: `M1_top` closes the unique `S3_M2` resonance `W₁ = V₁ = V₂ = k + 1, W₂ = k, c_leaf = k - 2, Lb = k^{mB}, Lc = (k + 1)^{mC}`! -/
private lemma s3a_M1_top
    {d p q sA k mB mC : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (hsA2 : 2 ≤ sA) (hk4 : 4 ≤ k)
    (hd_eq : p + q + 2 + sA = d) (_hmB1 : 1 ≤ mB)
    (hcard : mB + mC + 1 = p + q - 6)
    (hbsum : mB * k + (k + 1) + k = d)
    (hcsum : mC * (k + 1) + (k + 1) + (k + 1) + (k - 2) + 1 = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = (k + 1) ::ₘ k ::ₘ Multiset.replicate mB k ∧
      fullCycleType z = (k + 1) ::ₘ (k + 1) ::ₘ ((k - 2) ::ₘ (Multiset.replicate mC (k + 1) + Multiset.replicate 1 1)) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcsum' : mC * (k + 1) + 3 * k + 1 = d := by clear * - hcsum hk4; omega
  have hrel : k * mB = (k + 1) * mC + k := by nlinarith only [hbsum, hcsum']
  have hmB_ge2 : 2 ≤ mB := by
    have : mC + 1 ≤ mB := by nlinarith only [hrel, hk4]
    clear * - this hcard hq4 hp5; omega
  have hs2_le : k - 2 ≤ sA := by
    have hmc_lt : mC + 1 ≤ mB := by nlinarith only [hrel, hk4]
    have hkm : 2 * k + 2 * mB ≤ mB * k + 4 := by nlinarith only [hmB_ge2, hk4]
    clear * - hbsum hd_eq hcard hmc_lt hkm hk4 hq4 hp5; omega
  set Lb : List ℕ := List.replicate mB k
  set Lc : List ℕ := (k - 2) :: List.replicate mC (k + 1)
  have hsb : Lb.Pairwise (· ≤ ·) := List.pairwise_replicate.mpr (Or.inr le_rfl)
  have hsc : Lc.Pairwise (· ≤ ·) := List.pairwise_cons.mpr
    ⟨fun y hy => by rw [List.eq_of_mem_replicate hy]; omega, List.pairwise_replicate.mpr (Or.inr le_rfl)⟩
  have hLb_sum : Lb.sum = mB * k := by simp only [Lb, List.sum_replicate, smul_eq_mul]
  have hLc_sum : Lc.sum = (k - 2) + mC * (k + 1) := by simp only [Lc, List.sum_cons, List.sum_replicate, smul_eq_mul]
  rcases h1_r2_sbc1_keep_post_allB (Lb := Lb) (Lc := Lc) (W₁ := k) (W₂ := k + 1) (V₁ := k + 1) (V₂ := k + 1)
    (w₂ := k) (v₂ := k - 1) (c_leaf := 1) (s₂ := k - 2) (rB := 0) (rC := 0)
    hq4 hqp hp5 hsA2 hs2_le hd_eq (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl
    (by omega) (by omega) (by omega) (by omega) (by omega) hk4 (by omega) (by omega) le_rfl
    ⟨rfl, rfl, by omega, by omega, rfl, rfl⟩
    (fun h => by have := h (k - 2) List.mem_cons_self; omega)
    hsb hsc
    (fun x hx => by rw [List.eq_of_mem_replicate hx]; omega)
    (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · rw [List.eq_of_mem_replicate hy]; omega)
    (fun x hx => by rw [List.eq_of_mem_replicate hx])
    (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · rw [List.eq_of_mem_replicate hy])
    (fun x hx => List.eq_of_mem_replicate hx)
    ⟨k - 2, List.mem_cons_self, by omega⟩
    (by simp [Lb]; omega) (by simp [Lc])
    (by simp [Lb, Lc]; omega)
    (by rw [hLb_sum]; omega)
    (by rw [hLc_sum]; omega) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, Multiset.replicate_zero, add_zero, Multiset.cons_swap k (k + 1)]; rfl
  · rw [hfz, Multiset.replicate_zero, add_zero, Multiset.replicate_one,
      add_comm (Multiset.replicate mC (k + 1)) ({1} : Multiset ℕ), Multiset.singleton_add]
    change (k + 1) ::ₘ (k + 1) ::ₘ 1 ::ₘ (k - 2) ::ₘ Multiset.replicate mC (k + 1) = _
    rw [Multiset.cons_swap 1 (k - 2)]

/-- Helper: `k`-cancellation contradiction when `k ≥ sA + 2` in `S4_M1_FB` (`rB = rC = 0`). -/
private lemma s3a_m1_k_cancel {d p q sA W₁ V₁ k : ℕ} {Lb Lc : List ℕ}
    (hsA2 : 2 ≤ sA) (hd_eq : p + q + 2 + sA = d)
    (hk_ge : sA + 2 ≤ k) (hW_ge : k ≤ W₁) (hV_ge : k ≤ V₁) (_hWV_strict : k < W₁ ∨ k < V₁)
    (hb_ne : 1 ≤ Lb.length) (hc_ne : 1 ≤ Lc.length)
    (hcard : Lb.length + Lc.length = p + q - 6)
    (hbsum : Lb.sum + W₁ + k = d) (hcsum : Lc.sum + V₁ + k + 1 = d)
    (hsum_lb : (Lb.length * (W₁ - 1) ≤ Lb.sum ∧ Lc.length * V₁ ≤ Lc.sum ∧ k < V₁) ∨
               (Lb.length * W₁ ≤ Lb.sum ∧ Lc.length * (V₁ - 1) ≤ Lc.sum ∧ k < W₁)) :
    False := by
  have hk4 : 4 ≤ k := by omega
  have h1 : Lb.sum + W₁ ≤ Lb.length + Lc.length + 6 := by clear * - hd_eq hcard hbsum hk_ge; omega
  have h2 : Lc.sum + V₁ + 1 ≤ Lb.length + Lc.length + 6 := by clear * - hd_eq hcard hcsum hk_ge; omega
  rcases hsum_lb with ⟨hb, hc, hV_lt⟩ | ⟨hb, hc, hW_lt⟩
  · have h3 : Lb.length * (W₁ - 1) + Lc.length * V₁ + W₁ + V₁ + 1 ≤ 2 * Lb.length + 2 * Lc.length + 12 := by omega
    have h4 : 3 * Lb.length ≤ Lb.length * (W₁ - 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left Lb.length (by omega)
    have h5 : 5 * Lc.length ≤ Lc.length * V₁ := by
      rw [mul_comm]; exact Nat.mul_le_mul_left Lc.length (by omega)
    clear * - h3 h4 h5 hb_ne hc_ne hk4 hW_ge hV_lt; omega
  · have h3 : Lb.length * W₁ + Lc.length * (V₁ - 1) + W₁ + V₁ + 1 ≤ 2 * Lb.length + 2 * Lc.length + 12 := by omega
    have h4 : 5 * Lb.length ≤ Lb.length * W₁ := by
      rw [mul_comm]; exact Nat.mul_le_mul_left Lb.length (by omega)
    have h5 : 3 * Lc.length ≤ Lc.length * (V₁ - 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left Lc.length (by omega)
    clear * - h3 h4 h5 hb_ne hc_ne hk4 hV_ge hW_lt; omega

/-- Helper: dispatches `S2_M3` (`rB = 1, rC = 0`) and `S3_M2` (`rB = 0, rC = 1`) in standard form once guards hold. -/
private lemma s3a_dispatch_M23
    {d p q sA W₁ W₂ V₁ V₂ c_leaf rB rC : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (hsA2 : 2 ≤ sA)
    (hd_eq : p + q + 2 + sA = d)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hc2 : 2 ≤ c_leaf) (hc2W : c_leaf + 2 ≤ W₂) (hc_sA : c_leaf ≤ sA + 1)
    (hr_case : (rB = 0 ∧ rC = 1) ∨ (rB = 1 ∧ rC = 0))
    (hno_r1_44 : rC = 1 → q = 4 → W₁ = 4 → V₁ = 4 → V₂ = 3)
    (hM2_guard : rB = 0 → rC = 1 → (∀ y ∈ Lc, V₁ - 1 ≤ y) →
      ¬ (V₂ = V₁ ∧ c_leaf + 2 = W₂ ∧ ∀ x ∈ Lb, W₁ - 1 ≤ x))
    (hM23_q6_guard : q = 6 → W₁ = 4 → V₁ = 3 → (∀ y ∈ Lc, y = V₁) → maxSum Lb 1 ≤ 3 → ∀ x ∈ Lb, x = 2)
    (hnot_sp1_43 : W₁ = 4 → V₁ = 3 → (∃ x ∈ Lb, x + 2 ≤ 4) ∨ (∃ y ∈ Lc, y + 2 ≤ 3))
    (hnot_all_z : (∀ y ∈ Lc, y = V₁) → V₂ < V₁ ∨ c_leaf < V₁)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb, 2 ≤ x) (hc2' : ∀ y ∈ Lc, 2 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hc_min : ∀ y ∈ Lc, c_leaf ≤ y)
    (hnotB : ∃ x ∈ Lb, x < W₁) (hb_ne : 1 ≤ Lb.length)
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (hbsum : Lb.sum + W₁ + W₂ + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + c_leaf + rC = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate rB 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (c_leaf ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1)) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmt23 : (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ c_leaf + 1 = c_leaf + 1 ∧ 1 = 1 ∧ rB = 0 ∧ rC = 1) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ c_leaf + 1 = c_leaf + 1 ∧ 1 = 1 ∧ rB = 1 ∧ rC = 0) :=
    hr_case.elim (fun ⟨h1, h2⟩ => Or.inl ⟨hc2, hc2W, rfl, rfl, h1, h2⟩)
                 (fun ⟨h1, h2⟩ => Or.inr ⟨hc2, hc2W, rfl, rfl, h1, h2⟩)
  have hmt : (c_leaf = 1 ∧ W₂ = V₂ ∧ c_leaf + 1 = W₂ - 1 ∧ 1 = V₂ - 2 ∧ rB = 0 ∧ rC = 0) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ c_leaf + 1 = c_leaf + 1 ∧ 1 = 1 ∧ rB = 0 ∧ rC = 1) ∨
      (2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ c_leaf + 1 = c_leaf + 1 ∧ 1 = 1 ∧ rB = 1 ∧ rC = 0) := Or.inr hmt23
  by_cases hcnil : Lc = []
  · subst hcnil
    exact s3a_lc_nil (w₂ := c_leaf + 1) (v₂ := 1) (s₂ := c_leaf - 1) hq4 hqp hp5 hsA2 (by omega) hd_eq (by omega) (by omega) (by omega) le_rfl (by omega)
      (by omega) (by omega) hW3 hV3 hWV7 hW23 hW21 hV23 hV21 hmt23
      (fun h1 h2 => hM2_guard h1 h2 (by simp)) hsb hb2 hble hnotB
      (by simpa using hcard) hbsum (by simpa using hcsum)
  · have hc_ne : 1 ≤ Lc.length := List.length_pos_of_ne_nil hcnil
    by_cases hallC : ∀ y ∈ Lc, y = V₁
    · exact h1_r2_sbc1_keep_post_allC (w₂ := c_leaf + 1) (v₂ := 1) (s₂ := c_leaf - 1) hq4 hqp hp5 hsA2 (by omega) hd_eq (by omega) (by omega)
        (by omega) le_rfl (by omega) (by omega) (by omega) hW3 hV3 hWV7 hW23 hW21 hV23 hV21
        (by rcases hr_case with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega) hmt
        (fun h => by rcases hr_case with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (fun h => by rcases hr_case with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (fun h1 h2 => hM2_guard h1 h2 (fun y hy => by rw [hallC y hy]; omega))
        (fun h => by rcases hr_case with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (fun _ hrC1 hq4' hW4 hV4 => hno_r1_44 hrC1 hq4' hW4 hV4)
        (fun _ hq6 hW4 hV3' hms1 => hM23_q6_guard hq6 hW4 hV3' hallC hms1)
        (hnot_all_z hallC)
        hsb hsc hb2 hc2' hble hcle hnotB hallC hb_ne hc_ne hcard hbsum hcsum
    · have hnotC : ∃ y ∈ Lc, y < V₁ := by
        push Not at hallC; rcases hallC with ⟨y, hy, hne⟩; exact ⟨y, hy, by have := hcle y hy; omega⟩
      by_cases hsp2 : (∃ x ∈ Lb, x + 2 ≤ W₁) ∨ (∃ y ∈ Lc, y + 2 ≤ V₁)
      · exact h1_r2_sbc1_keep_gc (w₂ := c_leaf + 1) (v₂ := 1) (s₂ := c_leaf - 1) hq4 hqp hp5 hsA2 (by omega) hd_eq (by omega) (by omega)
          (by omega) le_rfl (by omega) (by omega) (by omega) hW3 hV3 hWV7 hW23 hW21 hV23 hV21
          (by rcases hr_case with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega) hmt
          (fun _ hq4' hW4 hV4 hrC1 => hno_r1_44 hrC1 hq4' hW4 hV4)
          hsb hsc hb2 hc2' hble hcle hc_min hnotB hnotC hsp2 hb_ne hc_ne hcard hbsum hcsum
      · push Not at hsp2
        exact h1_r2_sbc1_keep_post_sp1 (w₂ := c_leaf + 1) (v₂ := 1) (s₂ := c_leaf - 1) hq4 hqp hp5 hsA2 (by omega) hd_eq (by omega) (by omega)
          (by omega) le_rfl (by omega) (by omega) (by omega) hW3 hV3 hWV7 hW23 hW21 hV23 hV21
          (by rcases hr_case with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega) hmt
          (fun h1 h2 ⟨h3, h4⟩ => hM2_guard h1 h2 (fun y hy => by have := hsp2.2 y hy; omega)
            ⟨h3, h4, fun x hx => by have := hsp2.1 x hx; omega⟩)
          (fun h => by rcases hr_case with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
          (fun ⟨hW4, hV3'⟩ => by
            rcases hnot_sp1_43 hW4 hV3' with ⟨x, hx, hle⟩ | ⟨y, hy, hle⟩
            · have := hsp2.1 x hx; omega
            · have := hsp2.2 y hy; omega)
          hsb hsc hb2 hc2' (fun x hx => by have := hsp2.1 x hx; omega) hble
          (fun y hy => by have := hsp2.2 y hy; omega) hcle hnotB hnotC hb_ne hc_ne hcard hbsum hcsum

/-- Helper for `h1_2inA_gen_sbc1_keep_oriented`: Step 2 (`S2_M3`, swapped to standard form). -/
private lemma s3a_oriented_S2
    {d p q sA W₁ V₁ W₂ V₂ b_leaf : ℕ} {B C B' C' : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (hsA2 : 2 ≤ sA)
    (hd_eq : p + q + 2 + sA = d)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hB_eq : B = W₁ ::ₘ B') (hC_eq : C = V₁ ::ₘ (1 ::ₘ C'))
    (hB'_ge2 : ∀ x ∈ B', 2 ≤ x) (hC'_ge2 : ∀ y ∈ C', 2 ≤ y)
    (hB'_le : ∀ x ∈ B', x ≤ W₁) (hC'_le : ∀ y ∈ C', y ≤ V₁)
    (hB'_card : 2 ≤ B'.card) (hC'_card : 2 ≤ C'.card)
    (hB'_not_all : ∃ x ∈ B', x < W₁)
    (hB'_sum : B'.sum + W₁ = d) (hC'_sum : C'.sum + V₁ + 1 = d)
    (hBC'_card : B'.card + C'.card = p + q - 4)
    (hnot_both_sp1 : (∃ x ∈ B, 2 ≤ x ∧ x + 2 ≤ W₁) ∨ (∃ y ∈ C, 2 ≤ y ∧ y + 2 ≤ V₁))
    (hS1 : ¬ ∃ k, k ∈ B' ∧ k ∈ C' ∧ 3 ≤ k ∧ k ≤ sA + 3 ∧
      (∃ x ∈ B'.erase k, x < W₁) ∧ (∃ y ∈ C'.erase k, y < V₁) ∧
      ((∃ x ∈ B'.erase k, x + 2 ≤ W₁) ∨ (∃ y ∈ C'.erase k, y + 2 ≤ V₁)))
    (hW2_mem : W₂ ∈ B') (hV2_mem : V₂ ∈ C')
    (hW2_3 : 3 ≤ W₂) (hV2_3 : 3 ≤ V₂) (hW2_le : W₂ ≤ W₁) (hV2_le : V₂ ≤ V₁)
    (hbl_mem : b_leaf ∈ B'.erase W₂) (hbl_min : ∀ x ∈ B'.erase W₂, b_leaf ≤ x) (hbl2 : 2 ≤ b_leaf)
    (hnot_all_C'' : ∃ y ∈ C'.erase V₂, y < V₁)
    (hS2 : b_leaf + 2 ≤ V₂ ∧ b_leaf ≤ sA + 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Lb_s := (C'.erase V₂).sort (· ≤ ·)
  set Lc_s := ((B'.erase W₂).erase b_leaf).sort (· ≤ ·)
  have hLb_coe : (Lb_s : Multiset ℕ) = C'.erase V₂ := Multiset.sort_eq _ (· ≤ ·)
  have hLc_coe : (Lc_s : Multiset ℕ) = (B'.erase W₂).erase b_leaf := Multiset.sort_eq _ (· ≤ ·)
  have hLb_sum : Lb_s.sum + V₂ = C'.sum := by
    have := congrArg Multiset.sum (Multiset.cons_erase hV2_mem)
    rw [← hLb_coe, Multiset.sum_cons, Multiset.sum_coe] at this; clear * - this; omega
  have hLc_sum : Lc_s.sum + b_leaf + W₂ = B'.sum := by
    have h1 := congrArg Multiset.sum (Multiset.cons_erase hW2_mem)
    have h2 := congrArg Multiset.sum (Multiset.cons_erase hbl_mem)
    rw [← hLc_coe, Multiset.sum_cons, Multiset.sum_coe] at h2
    rw [Multiset.sum_cons] at h1; clear * - h1 h2; omega
  have hLb_len : Lb_s.length + 1 = C'.card := by
    dsimp only [Lb_s]; rw [Multiset.length_sort, multiset_card_erase_eq hV2_mem]; clear * - hC'_card; omega
  have hLc_len : Lc_s.length + 2 = B'.card := by
    dsimp only [Lc_s]; rw [Multiset.length_sort, multiset_card_erase_eq hbl_mem, multiset_card_erase_eq hW2_mem]; clear * - hB'_card; omega
  have hM3_q6 : q = 6 → V₁ = 4 → W₁ = 3 → (∀ x ∈ Lc_s, x = W₁) → maxSum Lb_s 1 ≤ 3 → ∀ y ∈ Lb_s, y = 2 := by
    intro _ hV4 hW3' _hall3 hms1 y hy
    have hy2 : 2 ≤ y := hC'_ge2 y (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hy))
    have hy3 : y ≤ 3 := le_trans (s3a_maxSum_one_ge_of_mem (Multiset.pairwise_sort _ _) hy) hms1
    by_contra hne2
    have hy3' : y = 3 := by omega
    subst hy3'
    have h3inB : (3 : ℕ) ∈ B' := by
      have hW2_3' : W₂ = 3 := by omega
      rwa [← hW2_3']
    have h3inC : (3 : ℕ) ∈ C' := Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hy)
    have h2inLb : ∃ u ∈ Lb_s, u = 2 := by
      by_contra hno2; push Not at hno2
      rcases hnot_both_sp1 with ⟨x, _hx, hx2, hxle⟩ | ⟨u, hu, hu2, hule⟩
      · omega
      · rw [hC_eq, Multiset.mem_cons, Multiset.mem_cons] at hu
        rcases hu with rfl | rfl | hu'
        · omega
        · omega
        · by_cases huV : u = V₂
          · omega
          · have huL : u ∈ Lb_s := (Multiset.mem_sort _).mpr ((Multiset.mem_erase_of_ne huV).mpr hu')
            have := hno2 u huL; omega
    rcases h2inLb with ⟨u, huL, rfl⟩
    have h2inC' : (2 : ℕ) ∈ C'.erase 3 :=
      (Multiset.mem_erase_of_ne (by decide)).mpr (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp huL))
    have hbl2' : b_leaf = 2 := by omega
    have h2inB' : (2 : ℕ) ∈ B'.erase 3 := by
      rw [show W₂ = 3 by omega] at hbl_mem; rwa [← hbl2']
    exact hS1 ⟨3, h3inB, h3inC, le_rfl, by omega, ⟨2, h2inB', by omega⟩, ⟨2, h2inC', by omega⟩,
      Or.inr ⟨2, h2inC', by omega⟩⟩
  have hM3_not_sp1_43 : V₁ = 4 → W₁ = 3 → (∃ y ∈ Lb_s, y + 2 ≤ 4) ∨ (∃ x ∈ Lc_s, x + 2 ≤ 3) := by
    intro hV4 hW3'
    have hV24 : V₂ = 4 := by omega
    rcases hnot_both_sp1 with ⟨x, _hx, hx2, hxle⟩ | ⟨y, hy, hy2, hyle⟩
    · omega
    · rw [hC_eq, Multiset.mem_cons, Multiset.mem_cons] at hy
      rcases hy with rfl | rfl | hy'
      · omega
      · omega
      · left; exact ⟨y, (Multiset.mem_sort _).mpr ((Multiset.mem_erase_of_ne (by omega)).mpr hy'), by omega⟩
  have hres := s3a_dispatch_M23 (Lb := Lb_s) (Lc := Lc_s) (W₁ := V₁) (W₂ := V₂) (V₁ := W₁) (V₂ := W₂)
    (c_leaf := b_leaf) (rB := 1) (rC := 0) hq4 hqp hp5 hsA2 hd_eq hV3 hW3 (by clear * - hWV7; omega) hV2_3 hV2_le
    hW2_3 hW2_le hbl2 hS2.1 hS2.2 (Or.inr ⟨rfl, rfl⟩) (fun h => by clear * - h; omega) (fun h => by clear * - h; omega)
    hM3_q6 hM3_not_sp1_43
    (fun hall => by
      by_contra h0; push Not at h0
      have hW2_eq : W₂ = W₁ := le_antisymm hW2_le h0.1
      have hbl_eq : b_leaf = W₁ := le_antisymm (hB'_le b_leaf (Multiset.mem_of_mem_erase hbl_mem)) h0.2
      rcases hB'_not_all with ⟨x, hx, hxlt⟩
      have hxW : x ≠ W₂ := by omega
      have hxbl : x ≠ b_leaf := by omega
      have hxL : x ∈ Lc_s := (Multiset.mem_sort _).mpr ((Multiset.mem_erase_of_ne hxbl).mpr ((Multiset.mem_erase_of_ne hxW).mpr hx))
      have := hall x hxL; omega)
    (Multiset.pairwise_sort _ _) (Multiset.pairwise_sort _ _)
    (fun y hy => hC'_ge2 y (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hy)))
    (fun x hx => hB'_ge2 x (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hx))))
    (fun y hy => hC'_le y (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hy)))
    (fun x hx => hB'_le x (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hx))))
    (fun x hx => hbl_min x (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hx)))
    (by rcases hnot_all_C'' with ⟨y, hy, hlt⟩; exact ⟨y, (Multiset.mem_sort _).mpr hy, hlt⟩)
    (by clear * - hLb_len hC'_card; omega)
    (by clear * - hLb_len hLc_len hBC'_card hq4 hp5; omega)
    (by clear * - hLb_sum hC'_sum; omega) (by clear * - hLc_sum hB'_sum; omega)
  rcases realizable_swap_bc hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, Multiset.replicate_zero, add_zero, hLc_coe, Multiset.cons_erase hbl_mem,
      Multiset.cons_erase hW2_mem, ← hB_eq]
  · rw [hfz, hLb_coe, Multiset.replicate_one, add_comm _ ({1} : Multiset ℕ), Multiset.singleton_add,
      Multiset.cons_swap V₂ 1, Multiset.cons_erase hV2_mem, ← hC_eq]

/-- Helper for `s3a_oriented_S3`: proves `hM2_g` outside the unique `M1_top` exception. -/
private lemma s3a_oriented_S3_guard
    {d p q sA W₁ V₁ W₂ V₂ b_leaf c_leaf : ℕ} {B C B' C' : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hp5 : 5 ≤ p) (hsA2 : 2 ≤ sA) (hd_eq : p + q + 2 + sA = d)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁)
    (hB_eq : B = W₁ ::ₘ B') (hC_eq : C = V₁ ::ₘ (1 ::ₘ C'))
    (hC'_ge2 : ∀ y ∈ C', 2 ≤ y) (hC'_le : ∀ y ∈ C', y ≤ V₁)
    (hB'_sum : B'.sum + W₁ = d) (hC'_sum : C'.sum + V₁ + 1 = d)
    (hBC'_card : B'.card + C'.card = p + q - 4)
    (hnot_both_sp1 : (∃ x ∈ B, 2 ≤ x ∧ x + 2 ≤ W₁) ∨ (∃ y ∈ C, 2 ≤ y ∧ y + 2 ≤ V₁))
    (hS1 : ¬ ∃ k, k ∈ B' ∧ k ∈ C' ∧ 3 ≤ k ∧ k ≤ sA + 3 ∧
      (∃ x ∈ B'.erase k, x < W₁) ∧ (∃ y ∈ C'.erase k, y < V₁) ∧
      ((∃ x ∈ B'.erase k, x + 2 ≤ W₁) ∨ (∃ y ∈ C'.erase k, y + 2 ≤ V₁)))
    (hS2 : ¬ (b_leaf + 2 ≤ V₂ ∧ b_leaf ≤ sA + 1))
    (hW2_mem : W₂ ∈ B') (hW2_max : ∀ x ∈ B', x ≤ W₂) (hV2_mem : V₂ ∈ C')
    (hW2_3 : 3 ≤ W₂) (hW2_le : W₂ ≤ W₁)
    (hbl_mem : b_leaf ∈ B'.erase W₂) (hbl_min : ∀ x ∈ B'.erase W₂, b_leaf ≤ x)
    (hcl_mem : c_leaf ∈ C'.erase V₂) (hcl_min : ∀ y ∈ C'.erase V₂, c_leaf ≤ y) (hcl2 : 2 ≤ c_leaf)
    (hnot_all_B'' : ∃ x ∈ B'.erase W₂, x < W₁)
    (hLb_def : Lb = (B'.erase W₂).sort (· ≤ ·))
    (hLc_def : Lc = ((C'.erase V₂).erase c_leaf).sort (· ≤ ·))
    (hLb_sum : Lb.sum + W₂ = B'.sum) (hLc_sum : Lc.sum + c_leaf + V₂ = C'.sum)
    (hLb_len : Lb.length + 1 = B'.card) (hLc_len : Lc.length + 2 = C'.card)
    (hM1_top : ¬ (V₂ = V₁ ∧ c_leaf + 2 = W₂ ∧ W₁ = V₁ ∧ W₂ + 1 = W₁ ∧
      (∀ x ∈ Lb, x = W₂) ∧ (∀ y ∈ Lc, y = V₁)))
    (hclo : ∀ y ∈ Lc, V₁ - 1 ≤ y) :
    ¬ (V₂ = V₁ ∧ c_leaf + 2 = W₂ ∧ ∀ x ∈ Lb, W₁ - 1 ≤ x) := by
  subst hLb_def hLc_def
  rintro ⟨hV21', hc2W', hblo⟩
  have hbl_eq : b_leaf = W₁ - 1 := by
    have h1 : W₁ - 1 ≤ b_leaf := hblo b_leaf ((Multiset.mem_sort _).mpr hbl_mem)
    rcases hnot_all_B'' with ⟨x, hx, hxlt⟩
    have h2 := hbl_min x hx; omega
  have hLc_ge := s3a_sum_ge_two_len (L := ((C'.erase V₂).erase c_leaf).sort (· ≤ ·)) (fun y hy =>
    hC'_ge2 y (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase ((Multiset.mem_sort (· ≤ ·)).mp hy))))
  by_cases hlt : W₁ + 1 ≤ V₁
  · have hW_big : sA + 3 ≤ W₁ := by by_contra hle; exact hS2 ⟨by omega, by omega⟩
    have hLb4 : 4 * ((B'.erase W₂).sort (· ≤ ·)).length ≤ ((B'.erase W₂).sort (· ≤ ·)).sum := by
      have := s3a_sum_ge_mul_len (lo := 4) (fun x hx => by have := hblo x hx; omega); omega
    clear * - hd_eq hB'_sum hC'_sum hLb_sum hLc_sum hLb_len hLc_len hBC'_card hLb4 hLc_ge
      hW_big hlt hV21' hc2W' hcl2 hsA2 hq4 hp5; omega
  · by_cases heq : W₁ = V₁
    · by_cases hW2_top : W₂ = W₁
      · have hW_le : W₁ ≤ sA + 3 := by
          by_contra hbig
          have hLb4 : 4 * ((B'.erase W₂).sort (· ≤ ·)).length ≤ ((B'.erase W₂).sort (· ≤ ·)).sum := by
            have := s3a_sum_ge_mul_len (lo := 4) (fun x hx => by have := hblo x hx; omega); omega
          clear * - hd_eq hB'_sum hC'_sum hLb_sum hLc_sum hLb_len hLc_len hBC'_card hLb4 hLc_ge
            hbig heq hW2_top hV21' hc2W' hcl2 hsA2 hq4 hp5; omega
        exact hS1 ⟨W₁, by rwa [← hW2_top], by rwa [heq, ← hV21'], hW3, hW_le,
          by rw [hW2_top] at hnot_all_B''; exact hnot_all_B'',
          ⟨c_leaf, by rw [heq, ← hV21']; exact hcl_mem, by omega⟩,
          Or.inr ⟨c_leaf, by rw [heq, ← hV21']; exact hcl_mem, by omega⟩⟩
      · have hW2_p : W₂ + 1 = W₁ := by
          have h1 : W₁ - 1 ≤ W₂ := by
            rcases hnot_all_B'' with ⟨x, hx, _⟩
            have := hblo x ((Multiset.mem_sort _).mpr hx)
            have := hW2_max x (Multiset.mem_of_mem_erase hx); omega
          omega
        have hallB_W2 : ∀ x ∈ (B'.erase W₂).sort (· ≤ ·), x = W₂ := fun x hx => by
          have h1 := hblo x hx
          have h2 := hW2_max x (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hx))
          omega
        have hnot_allC : ∃ y ∈ ((C'.erase V₂).erase c_leaf).sort (· ≤ ·), y < V₁ := by
          by_contra hall; push Not at hall
          exact hM1_top ⟨hV21', hc2W', heq, hW2_p, hallB_W2, fun y hy =>
            le_antisymm (hC'_le y (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hy)))) (hall y hy)⟩
        rcases hnot_allC with ⟨y, hyL, hylt⟩
        have hy_eq : y = W₂ := by have := hclo y hyL; omega
        rw [hy_eq] at hyL
        have hW2_inC : W₂ ∈ C' :=
          Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase ((Multiset.mem_sort (· ≤ ·)).mp hyL))
        have hW2_le_sA : W₂ ≤ sA + 3 := by
          by_contra hbig
          have hLb4 : 4 * ((B'.erase W₂).sort (· ≤ ·)).length ≤ ((B'.erase W₂).sort (· ≤ ·)).sum := by
            have := s3a_sum_ge_mul_len (lo := 4) (fun x hx => by have := hblo x hx; omega); omega
          clear * - hd_eq hB'_sum hC'_sum hLb_sum hLc_sum hLb_len hLc_len hBC'_card hLb4 hLc_ge
            hbig heq hW2_p hV21' hc2W' hcl2 hsA2 hq4 hp5; omega
        have hcl_inC' : c_leaf ∈ C'.erase W₂ :=
          (Multiset.mem_erase_of_ne (by omega)).mpr (Multiset.mem_of_mem_erase hcl_mem)
        exact hS1 ⟨W₂, hW2_mem, hW2_inC, hW2_3, hW2_le_sA, hnot_all_B'',
          ⟨c_leaf, hcl_inC', by omega⟩, Or.inr ⟨c_leaf, hcl_inC', by omega⟩⟩
    · have hWgt : V₁ + 1 ≤ W₁ := by omega
      by_cases hW_eq : W₁ = V₁ + 1 ∧ W₂ = V₁
      · have hV_le : V₁ ≤ sA + 3 := by
          by_contra hbig
          have hLb4 : 4 * ((B'.erase W₂).sort (· ≤ ·)).length ≤ ((B'.erase W₂).sort (· ≤ ·)).sum := by
            have := s3a_sum_ge_mul_len (lo := 4) (fun x hx => by have := hblo x hx; omega); omega
          clear * - hd_eq hB'_sum hC'_sum hLb_sum hLc_sum hLb_len hLc_len hBC'_card hLb4 hLc_ge
            hbig hW_eq hV21' hc2W' hcl2 hsA2 hq4 hp5; omega
        exact hS1 ⟨V₁, by rw [← hW_eq.2]; exact hW2_mem, by rw [← hV21']; exact hV2_mem,
          hV3, hV_le, by rw [← hW_eq.2]; exact hnot_all_B'',
          ⟨c_leaf, by rw [← hV21']; exact hcl_mem, by omega⟩,
          Or.inr ⟨c_leaf, by rw [← hV21']; exact hcl_mem, by omega⟩⟩
      · have hc_big : V₁ - 1 ≤ c_leaf := by
          have hW2_lo : W₁ - 1 ≤ W₂ := by
            rcases hnot_all_B'' with ⟨x, hx, _⟩
            have := hblo x ((Multiset.mem_sort _).mpr hx)
            have := hW2_max x (Multiset.mem_of_mem_erase hx); omega
          omega
        rcases hnot_both_sp1 with ⟨x, hx, _hx2, hxle⟩ | ⟨y, hy, hy2, hyle⟩
        · rw [hB_eq, Multiset.mem_cons] at hx
          rcases hx with rfl | hx'
          · omega
          · by_cases hxW : x = W₂
            · subst hxW; have := hblo b_leaf ((Multiset.mem_sort _).mpr hbl_mem)
              have := hW2_max b_leaf (Multiset.mem_of_mem_erase hbl_mem); omega
            · have := hblo x ((Multiset.mem_sort _).mpr ((Multiset.mem_erase_of_ne hxW).mpr hx')); omega
        · rw [hC_eq, Multiset.mem_cons, Multiset.mem_cons] at hy
          rcases hy with rfl | rfl | hy'
          · omega
          · omega
          · by_cases hyV : y = V₂
            · omega
            · have := hcl_min y ((Multiset.mem_erase_of_ne hyV).mpr hy'); omega

/-- Helper for `h1_2inA_gen_sbc1_keep_oriented`: Step 3 (`S3_M2`, original orientation). -/
private lemma s3a_oriented_S3
    {d p q sA W₁ V₁ W₂ V₂ b_leaf c_leaf : ℕ} {B C B' C' : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (hsA2 : 2 ≤ sA)
    (hd_eq : p + q + 2 + sA = d)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hB_eq : B = W₁ ::ₘ B') (hC_eq : C = V₁ ::ₘ (1 ::ₘ C'))
    (hB'_ge2 : ∀ x ∈ B', 2 ≤ x) (hC'_ge2 : ∀ y ∈ C', 2 ≤ y)
    (hB'_le : ∀ x ∈ B', x ≤ W₁) (hC'_le : ∀ y ∈ C', y ≤ V₁)
    (hB'_card : 2 ≤ B'.card) (hC'_card : 2 ≤ C'.card)
    (hC'_not_all : ∃ y ∈ C', y < V₁)
    (hB'_sum : B'.sum + W₁ = d) (hC'_sum : C'.sum + V₁ + 1 = d)
    (hBC'_card : B'.card + C'.card = p + q - 4)
    (hnot_both_sp1 : (∃ x ∈ B, 2 ≤ x ∧ x + 2 ≤ W₁) ∨ (∃ y ∈ C, 2 ≤ y ∧ y + 2 ≤ V₁))
    (hS1 : ¬ ∃ k, k ∈ B' ∧ k ∈ C' ∧ 3 ≤ k ∧ k ≤ sA + 3 ∧
      (∃ x ∈ B'.erase k, x < W₁) ∧ (∃ y ∈ C'.erase k, y < V₁) ∧
      ((∃ x ∈ B'.erase k, x + 2 ≤ W₁) ∨ (∃ y ∈ C'.erase k, y + 2 ≤ V₁)))
    (hS2 : ¬ (b_leaf + 2 ≤ V₂ ∧ b_leaf ≤ sA + 1))
    (hW2_mem : W₂ ∈ B') (hW2_max : ∀ x ∈ B', x ≤ W₂) (hV2_mem : V₂ ∈ C')
    (hW2_3 : 3 ≤ W₂) (hV2_3 : 3 ≤ V₂) (hW2_le : W₂ ≤ W₁) (hV2_le : V₂ ≤ V₁)
    (hbl_mem : b_leaf ∈ B'.erase W₂) (hbl_min : ∀ x ∈ B'.erase W₂, b_leaf ≤ x)
    (hcl_mem : c_leaf ∈ C'.erase V₂) (hcl_min : ∀ y ∈ C'.erase V₂, c_leaf ≤ y) (hcl2 : 2 ≤ c_leaf)
    (hnot_all_B'' : ∃ x ∈ B'.erase W₂, x < W₁)
    (hS3 : c_leaf + 2 ≤ W₂ ∧ c_leaf ≤ sA + 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Lb := (B'.erase W₂).sort (· ≤ ·)
  set Lc := ((C'.erase V₂).erase c_leaf).sort (· ≤ ·)
  have hLb_coe : (Lb : Multiset ℕ) = B'.erase W₂ := Multiset.sort_eq _ (· ≤ ·)
  have hLc_coe : (Lc : Multiset ℕ) = (C'.erase V₂).erase c_leaf := Multiset.sort_eq _ (· ≤ ·)
  have hLb_sum : Lb.sum + W₂ = B'.sum := by
    have := congrArg Multiset.sum (Multiset.cons_erase hW2_mem)
    rw [← hLb_coe, Multiset.sum_cons, Multiset.sum_coe] at this; clear * - this; omega
  have hLc_sum : Lc.sum + c_leaf + V₂ = C'.sum := by
    have h1 := congrArg Multiset.sum (Multiset.cons_erase hV2_mem)
    have h2 := congrArg Multiset.sum (Multiset.cons_erase hcl_mem)
    rw [← hLc_coe, Multiset.sum_cons, Multiset.sum_coe] at h2
    rw [Multiset.sum_cons] at h1; clear * - h1 h2; omega
  have hLb_len : Lb.length + 1 = B'.card := by
    dsimp only [Lb]; rw [Multiset.length_sort, multiset_card_erase_eq hW2_mem]; clear * - hB'_card; omega
  have hLc_len : Lc.length + 2 = C'.card := by
    dsimp only [Lc]; rw [Multiset.length_sort, multiset_card_erase_eq hcl_mem, multiset_card_erase_eq hV2_mem]; clear * - hC'_card; omega
  by_cases hM1_top : V₂ = V₁ ∧ c_leaf + 2 = W₂ ∧ W₁ = V₁ ∧ W₂ + 1 = W₁ ∧
      (∀ x ∈ Lb, x = W₂) ∧ (∀ y ∈ Lc, y = V₁)
  · rcases hM1_top with ⟨hV21', hc2W', hW1V1, hW2_pred, hallB_W2, hallC_V1⟩
    have hLb_rep : (Lb : Multiset ℕ) = Multiset.replicate Lb.length W₂ := s3a_coe_replicate_of_all hallB_W2
    have hLc_rep : (Lc : Multiset ℕ) = Multiset.replicate Lc.length V₁ := s3a_coe_replicate_of_all hallC_V1
    have hLb_s : Lb.sum = Lb.length * W₂ := s3a_sum_const hallB_W2
    have hLc_s : Lc.sum = Lc.length * V₁ := s3a_sum_const hallC_V1
    rcases s3a_M1_top (k := W₂) (mB := Lb.length) (mC := Lc.length)
      hq4 hqp hp5 hsA2 (by omega) hd_eq (by clear * - hLb_len hB'_card; omega)
      (by clear * - hLb_len hLc_len hBC'_card hq4 hp5; omega)
      (by clear * - hLb_s hLb_sum hB'_sum hW2_pred; omega)
      (by rw [show W₂ + 1 = V₁ by omega, show W₂ - 2 = c_leaf by omega]; clear * - hLc_s hLc_sum hC'_sum hV21'; omega) with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
    · rw [hfy, show W₂ + 1 = W₁ by omega, ← hLb_rep, hLb_coe, Multiset.cons_erase hW2_mem, ← hB_eq]
    · rw [hfz, show W₂ + 1 = V₁ by omega, show W₂ - 2 = c_leaf by omega, ← hLc_rep, hLc_coe,
        Multiset.replicate_one, add_comm _ ({1} : Multiset ℕ), Multiset.singleton_add,
        Multiset.cons_swap c_leaf 1, Multiset.cons_erase hcl_mem, hC_eq]
      congr 1; rw [← hV21', Multiset.cons_swap V₂ 1, Multiset.cons_erase hV2_mem]
  · have h44_guard : (1 : ℕ) = 1 → q = 4 → W₁ = 4 → V₁ = 4 → V₂ = 3 := by
      intro _ _ hW4 hV4
      by_contra hne3
      have hV24 : V₂ = 4 := by omega
      have hW24 : W₂ = 4 := by omega
      have hcl2' : c_leaf = 2 := by omega
      have h4inB : (4 : ℕ) ∈ B' := by rwa [← hW24]
      have h4inC : (4 : ℕ) ∈ C' := by rwa [← hV24]
      have h2inC : (2 : ℕ) ∈ C'.erase 4 := by rw [← hV24, ← hcl2']; exact hcl_mem
      exact hS1 ⟨4, h4inB, h4inC, by decide, by omega,
        by rw [← hW24]; exact hnot_all_B'',
        ⟨2, h2inC, by omega⟩, Or.inr ⟨2, h2inC, by omega⟩⟩
    have hM2_g : (0 : ℕ) = 0 → (1 : ℕ) = 1 → (∀ y ∈ Lc, V₁ - 1 ≤ y) →
        ¬ (V₂ = V₁ ∧ c_leaf + 2 = W₂ ∧ ∀ x ∈ Lb, W₁ - 1 ≤ x) := fun _ _ hclo =>
      s3a_oriented_S3_guard hq4 hp5 hsA2 hd_eq hW3 hV3 hB_eq hC_eq hC'_ge2 hC'_le hB'_sum hC'_sum
        hBC'_card hnot_both_sp1 hS1 hS2 hW2_mem hW2_max hV2_mem hW2_3 hW2_le hbl_mem hbl_min
        hcl_mem hcl_min hcl2 hnot_all_B'' rfl rfl hLb_sum hLc_sum hLb_len hLc_len hM1_top hclo
    have hM2_q6 : q = 6 → W₁ = 4 → V₁ = 3 → (∀ y ∈ Lc, y = V₁) → maxSum Lb 1 ≤ 3 → ∀ x ∈ Lb, x = 2 := by
      intro _ hW4 hV3' _hall3 hms1 x hx
      have hx2 : 2 ≤ x := hB'_ge2 x (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hx))
      have hx3 : x ≤ 3 := le_trans (s3a_maxSum_one_ge_of_mem (Multiset.pairwise_sort _ _) hx) hms1
      by_contra hne2
      have hx3' : x = 3 := by omega
      subst hx3'
      have h3inB : (3 : ℕ) ∈ B' := Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hx)
      have h3inC : (3 : ℕ) ∈ C' := by
        have hV2_3' : V₂ = 3 := by omega
        rwa [← hV2_3']
      have h2inLb : ∃ u ∈ Lb, u = 2 := by
        by_contra hno2; push Not at hno2
        rcases hnot_both_sp1 with ⟨u, hu, _hu2, hule⟩ | ⟨y, _hy, hy2, hyle⟩
        · rw [hB_eq, Multiset.mem_cons] at hu
          rcases hu with rfl | hu'
          · omega
          · by_cases huW : u = W₂
            · omega
            · have := hno2 u ((Multiset.mem_sort _).mpr ((Multiset.mem_erase_of_ne huW).mpr hu')); omega
        · omega
      rcases h2inLb with ⟨u, huL, rfl⟩
      have h2inB' : (2 : ℕ) ∈ B'.erase 3 :=
        (Multiset.mem_erase_of_ne (by decide)).mpr (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp huL))
      have hcl2' : c_leaf = 2 := by omega
      have h2inC' : (2 : ℕ) ∈ C'.erase 3 := by
        rw [show V₂ = 3 by omega] at hcl_mem; rwa [← hcl2']
      exact hS1 ⟨3, h3inB, h3inC, le_rfl, by omega, ⟨2, h2inB', by omega⟩, ⟨2, h2inC', by omega⟩,
        Or.inl ⟨2, h2inB', by omega⟩⟩
    have hM2_not_sp1_43 : W₁ = 4 → V₁ = 3 → (∃ x ∈ Lb, x + 2 ≤ 4) ∨ (∃ y ∈ Lc, y + 2 ≤ 3) := by
      intro hW4 hV3'
      have hW24 : W₂ = 4 := by omega
      rcases hnot_both_sp1 with ⟨x, hx, _hx2, hxle⟩ | ⟨y, _hy, hy2, hyle⟩
      · rw [hB_eq, Multiset.mem_cons] at hx
        rcases hx with rfl | hx'
        · omega
        · left; exact ⟨x, (Multiset.mem_sort _).mpr ((Multiset.mem_erase_of_ne (by omega)).mpr hx'), by omega⟩
      · omega
    rcases s3a_dispatch_M23 (Lb := Lb) (Lc := Lc) (W₁ := W₁) (W₂ := W₂) (V₁ := V₁) (V₂ := V₂)
      (c_leaf := c_leaf) (rB := 0) (rC := 1) hq4 hqp hp5 hsA2 hd_eq hW3 hV3 hWV7 hW2_3 hW2_le
      hV2_3 hV2_le hcl2 hS3.1 hS3.2 (Or.inl ⟨rfl, rfl⟩) h44_guard hM2_g hM2_q6 hM2_not_sp1_43
      (fun hall => by
        by_contra h0; push Not at h0
        have hV2_eq : V₂ = V₁ := le_antisymm hV2_le h0.1
        have hcl_eq : c_leaf = V₁ := le_antisymm (hC'_le c_leaf (Multiset.mem_of_mem_erase hcl_mem)) h0.2
        rcases hC'_not_all with ⟨y, hy, hylt⟩
        have hyV : y ≠ V₂ := by omega
        have hycl : y ≠ c_leaf := by omega
        have hyL : y ∈ Lc := (Multiset.mem_sort _).mpr ((Multiset.mem_erase_of_ne hycl).mpr ((Multiset.mem_erase_of_ne hyV).mpr hy))
        have := hall y hyL; omega)
      (Multiset.pairwise_sort _ _) (Multiset.pairwise_sort _ _)
      (fun x hx => hB'_ge2 x (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hx)))
      (fun y hy => hC'_ge2 y (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hy))))
      (fun x hx => hB'_le x (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hx)))
      (fun y hy => hC'_le y (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hy))))
      (fun y hy => hcl_min y (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hy)))
      (by rcases hnot_all_B'' with ⟨x, hx, hlt⟩; exact ⟨x, (Multiset.mem_sort _).mpr hx, hlt⟩)
      (by clear * - hLb_len hB'_card; omega)
      (by clear * - hLb_len hLc_len hBC'_card hq4 hp5; omega)
      (by clear * - hLb_sum hB'_sum; omega) (by clear * - hLc_sum hC'_sum; omega) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
    · rw [hfy, Multiset.replicate_zero, add_zero, hLb_coe, Multiset.cons_erase hW2_mem, ← hB_eq]
    · rw [hfz, hLc_coe, Multiset.replicate_one, add_comm _ ({1} : Multiset ℕ), Multiset.singleton_add,
        Multiset.cons_swap c_leaf 1, Multiset.cons_erase hcl_mem,
        Multiset.cons_swap V₂ 1, Multiset.cons_erase hV2_mem, ← hC_eq]

/-- Helper for `s3a_oriented_S4`: `allB` branch (`∀ x ∈ Lb, x = W₁`). -/
private lemma s3a_oriented_S4_allB
    {d p q sA W₁ V₁ W₂ V₂ b_leaf c_leaf k : ℕ} {B C B' C' : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (hsA2 : 2 ≤ sA) (hd_eq : p + q + 2 + sA = d)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hB_eq : B = W₁ ::ₘ B') (hC_eq : C = V₁ ::ₘ (1 ::ₘ C'))
    (hB'_ge2 : ∀ x ∈ B', 2 ≤ x) (hC'_ge2 : ∀ y ∈ C', 2 ≤ y)
    (hB'_le : ∀ x ∈ B', x ≤ W₁) (hC'_le : ∀ y ∈ C', y ≤ V₁)
    (hB'_not_all : ∃ x ∈ B', x < W₁)
    (hB'_sum : B'.sum + W₁ = d) (hC'_sum : C'.sum + V₁ + 1 = d)
    (hBC'_card : B'.card + C'.card = p + q - 4)
    (hnot_both_sp1 : (∃ x ∈ B, 2 ≤ x ∧ x + 2 ≤ W₁) ∨ (∃ y ∈ C, 2 ≤ y ∧ y + 2 ≤ V₁))
    (hS2 : ¬ (b_leaf + 2 ≤ V₂ ∧ b_leaf ≤ sA + 1))
    (hS3 : ¬ (c_leaf + 2 ≤ W₂ ∧ c_leaf ≤ sA + 1))
    (hW2_mem : W₂ ∈ B') (hW2_max : ∀ x ∈ B', x ≤ W₂) (hV2_mem : V₂ ∈ C') (hV2_max : ∀ y ∈ C', y ≤ V₂)
    (hV2_3 : 3 ≤ V₂)
    (hbl_min : ∀ x ∈ B'.erase W₂, b_leaf ≤ x) (hcl_min : ∀ y ∈ C'.erase V₂, c_leaf ≤ y)
    (hkB : k ∈ B') (hkC : k ∈ C') (hk3 : 3 ≤ k) (hksA : k ≤ sA + 3)
    (hk_max : ∀ m ∈ B', m ∈ C' ∧ 3 ≤ m ∧ m ≤ sA + 3 → m ≤ k)
    (hLb_def : Lb = (B'.erase k).sort (· ≤ ·)) (hLc_def : Lc = (C'.erase k).sort (· ≤ ·))
    (hLb_coe : (Lb : Multiset ℕ) = B'.erase k) (hLc_coe : (Lc : Multiset ℕ) = C'.erase k)
    (hLb_sum : Lb.sum + k = B'.sum) (hLc_sum : Lc.sum + k = C'.sum)
    (hLb_len : Lb.length + 1 = B'.card) (hLc_len : Lc.length + 1 = C'.card)
    (hLb_ne : 1 ≤ Lb.length) (hLc_ne : 1 ≤ Lc.length)
    (hallB : ∀ x ∈ Lb, x = W₁) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst hLb_def hLc_def
  have hsb := Multiset.pairwise_sort (B'.erase k) (· ≤ ·)
  have hsc := Multiset.pairwise_sort (C'.erase k) (· ≤ ·)
  have hb2 : ∀ x ∈ (B'.erase k).sort (· ≤ ·), 2 ≤ x := fun x hx => hB'_ge2 x (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hx))
  have hc2 : ∀ y ∈ (C'.erase k).sort (· ≤ ·), 2 ≤ y := fun y hy => hC'_ge2 y (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hy))
  have hble : ∀ x ∈ (B'.erase k).sort (· ≤ ·), x ≤ W₁ := fun x hx => hB'_le x (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hx))
  have hcle : ∀ y ∈ (C'.erase k).sort (· ≤ ·), y ≤ V₁ := fun y hy => hC'_le y (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hy))
  have hk_ltW : k < W₁ := by
    rcases hB'_not_all with ⟨x, hx, hxlt⟩
    by_cases hxk : x = k
    · omega
    · have := hallB x ((Multiset.mem_sort _).mpr ((Multiset.mem_erase_of_ne hxk).mpr hx)); omega
  have hW2_eq : W₂ = W₁ := by
    have hne : (B'.erase k).sort (· ≤ ·) ≠ [] := by intro h; simp [h] at hLb_ne
    rcases List.exists_mem_of_ne_nil _ hne with ⟨x, hx⟩
    have := hW2_max x (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hx))
    have := hB'_le W₂ hW2_mem
    have := hallB x hx; omega
  have hLb_s_eq : ((B'.erase k).sort (· ≤ ·)).length * W₁ ≤ ((B'.erase k).sort (· ≤ ·)).sum :=
    le_of_eq (s3a_sum_const hallB).symm
  have hno_res_C : ¬ (∀ y ∈ (C'.erase k).sort (· ≤ ·), V₁ - 1 ≤ y) := by
    intro hclo
    by_cases hks : sA + 2 ≤ k
    · exact s3a_m1_k_cancel hsA2 hd_eq hks (hB'_le k hkB) (hC'_le k hkC) (Or.inl hk_ltW)
        hLb_ne hLc_ne (by clear * - hLb_len hLc_len hBC'_card hq4 hp5; omega)
        (by clear * - hLb_sum hB'_sum; omega) (by clear * - hLc_sum hC'_sum; omega)
        (Or.inr ⟨hLb_s_eq, by rw [mul_comm]; exact s3a_sum_ge_mul_len hclo, hk_ltW⟩)
    · have hks1 : k ≤ sA + 1 := by omega
      by_cases hk_leW2 : k + 2 ≤ W₁
      · have hcl_le : c_leaf ≤ k := by
          by_cases hkV : k = V₂
          · subst hkV
            have hne : (C'.erase k).sort (· ≤ ·) ≠ [] := by intro h; simp [h] at hLc_ne
            rcases List.exists_mem_of_ne_nil _ hne with ⟨y, hy⟩
            have hy_mem : y ∈ C'.erase k := (Multiset.mem_sort _).mp hy
            exact le_trans (hcl_min y hy_mem) (hV2_max y (Multiset.mem_of_mem_erase hy_mem))
          · exact hcl_min k ((Multiset.mem_erase_of_ne hkV).mpr hkC)
        exact hS3 ⟨by omega, by omega⟩
      · have hk_W1 : k = W₁ - 1 := by omega
        have hk_ltV2 : k + 2 ≤ V₁ := by
          rcases hnot_both_sp1 with ⟨x, hx, _hx2, hxle⟩ | ⟨y, hy, hy2, hyle⟩
          · rw [hB_eq, Multiset.mem_cons] at hx
            rcases hx with rfl | hx'
            · omega
            · by_cases hxk : x = k
              · omega
              · have := hallB x ((Multiset.mem_sort _).mpr ((Multiset.mem_erase_of_ne hxk).mpr hx')); omega
          · rw [hC_eq, Multiset.mem_cons, Multiset.mem_cons] at hy
            rcases hy with rfl | rfl | hy'
            · omega
            · omega
            · by_cases hyk : y = k
              · omega
              · have := hclo y ((Multiset.mem_sort _).mpr ((Multiset.mem_erase_of_ne hyk).mpr hy')); omega
        have hbl_le : b_leaf ≤ k := hbl_min k ((Multiset.mem_erase_of_ne (by omega)).mpr hkB)
        by_cases hV2_ge : k + 2 ≤ V₂
        · exact hS2 ⟨by omega, by omega⟩
        · have hV2_eq : V₂ = W₁ := by
            have hne : (C'.erase k).sort (· ≤ ·) ≠ [] := by intro h; simp [h] at hLc_ne
            rcases List.exists_mem_of_ne_nil _ hne with ⟨y, hy⟩
            have h1 := hclo y hy
            have h2 := hV2_max y (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hy)); omega
          have hW1_inB : W₁ ∈ B' := by rwa [← hW2_eq]
          have hW1_inC : W₁ ∈ C' := by rwa [← hV2_eq]
          have hW1_big : sA + 4 ≤ W₁ := by
            by_contra hle
            have := hk_max W₁ hW1_inB ⟨hW1_inC, hW3, by omega⟩; omega
          exact s3a_m1_k_cancel hsA2 hd_eq (by clear * - hW1_big hk_W1; omega)
            (hB'_le k hkB) (hC'_le k hkC) (Or.inl hk_ltW) hLb_ne hLc_ne
            (by clear * - hLb_len hLc_len hBC'_card hq4 hp5; omega)
            (by clear * - hLb_sum hB'_sum; omega) (by clear * - hLc_sum hC'_sum; omega)
            (Or.inr ⟨hLb_s_eq, by rw [mul_comm]; exact s3a_sum_ge_mul_len hclo, hk_ltW⟩)
  have hnotC : ∃ y ∈ (C'.erase k).sort (· ≤ ·), y < V₁ := by
    by_contra h0; push Not at h0
    exact hno_res_C (fun y hy => by have := h0 y hy; omega)
  have hV5_ge : 5 ≤ V₁ := by
    by_contra hlt
    have hex : ∃ y ∈ (C'.erase k).sort (· ≤ ·), y + 2 ≤ V₁ := by
      by_contra h0; push Not at h0
      exact hno_res_C (fun y hy => by have := h0 y hy; omega)
    rcases hex with ⟨y, hy, hyle⟩
    have hy2 := hc2 y hy
    have hy_mem : y ∈ C'.erase V₂ :=
      (Multiset.mem_erase_of_ne (by omega)).mpr (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hy))
    have hcl_le := hcl_min y hy_mem
    exact hS3 ⟨by omega, by omega⟩
  rcases h1_r2_sbc1_keep_post_allB (Lb := (B'.erase k).sort (· ≤ ·)) (Lc := (C'.erase k).sort (· ≤ ·))
    (W₁ := W₁) (W₂ := k) (V₁ := V₁) (V₂ := k)
    (w₂ := k - 1) (v₂ := k - 2) (c_leaf := 1) (s₂ := k - 3) (rB := 0) (rC := 0)
    hq4 hqp hp5 hsA2 (by clear * - hksA; omega) hd_eq (by clear * - hk3; omega) (by clear * - hk3; omega)
    (by clear * - hk3; omega) (by clear * - hk3; omega) (by clear * - hk3; omega) le_rfl
    (by clear * - hk3; omega) hW3 hV3 hWV7 hk3 (by clear * - hk3 hk_ltW; omega) hV5_ge hk3 (hC'_le k hkC)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hno_res_C hsb hsc hb2 hc2 hble hcle hallB hnotC
    hLb_ne hLc_ne (by clear * - hLb_len hLc_len hBC'_card hq4 hp5; omega)
    (by clear * - hLb_sum hB'_sum; omega) (by clear * - hLc_sum hC'_sum; omega) with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, Multiset.replicate_zero, add_zero, hLb_coe, Multiset.cons_erase hkB, ← hB_eq]
  · rw [hfz, Multiset.replicate_zero, add_zero, hLc_coe, Multiset.cons_swap k 1,
      Multiset.cons_erase hkC, ← hC_eq]

/-- Helper for `s3a_oriented_S4`: `allC` branch (`∀ y ∈ Lc, y = V₁`, `∃ x ∈ Lb, x < W₁`). -/
private lemma s3a_oriented_S4_allC
    {d p q sA W₁ V₁ W₂ V₂ b_leaf c_leaf k : ℕ} {B C B' C' : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (hsA2 : 2 ≤ sA) (hd_eq : p + q + 2 + sA = d)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hB_eq : B = W₁ ::ₘ B') (hC_eq : C = V₁ ::ₘ (1 ::ₘ C'))
    (hB'_ge2 : ∀ x ∈ B', 2 ≤ x) (hC'_ge2 : ∀ y ∈ C', 2 ≤ y)
    (hB'_le : ∀ x ∈ B', x ≤ W₁) (hC'_le : ∀ y ∈ C', y ≤ V₁)
    (hC'_not_all : ∃ y ∈ C', y < V₁)
    (hB'_sum : B'.sum + W₁ = d) (hC'_sum : C'.sum + V₁ + 1 = d)
    (hBC'_card : B'.card + C'.card = p + q - 4)
    (hnot_both_sp1 : (∃ x ∈ B, 2 ≤ x ∧ x + 2 ≤ W₁) ∨ (∃ y ∈ C, 2 ≤ y ∧ y + 2 ≤ V₁))
    (hS2 : ¬ (b_leaf + 2 ≤ V₂ ∧ b_leaf ≤ sA + 1))
    (hS3 : ¬ (c_leaf + 2 ≤ W₂ ∧ c_leaf ≤ sA + 1))
    (hW2_mem : W₂ ∈ B') (hW2_max : ∀ x ∈ B', x ≤ W₂) (hV2_mem : V₂ ∈ C') (hV2_max : ∀ y ∈ C', y ≤ V₂)
    (hW2_3 : 3 ≤ W₂)
    (hbl_min : ∀ x ∈ B'.erase W₂, b_leaf ≤ x) (hcl_min : ∀ y ∈ C'.erase V₂, c_leaf ≤ y)
    (hkB : k ∈ B') (hkC : k ∈ C') (hk3 : 3 ≤ k) (hksA : k ≤ sA + 3)
    (hk_max : ∀ m ∈ B', m ∈ C' ∧ 3 ≤ m ∧ m ≤ sA + 3 → m ≤ k)
    (hLb_def : Lb = (B'.erase k).sort (· ≤ ·)) (hLc_def : Lc = (C'.erase k).sort (· ≤ ·))
    (hLb_coe : (Lb : Multiset ℕ) = B'.erase k) (hLc_coe : (Lc : Multiset ℕ) = C'.erase k)
    (hLb_sum : Lb.sum + k = B'.sum) (hLc_sum : Lc.sum + k = C'.sum)
    (hLb_len : Lb.length + 1 = B'.card) (hLc_len : Lc.length + 1 = C'.card)
    (hLb_ne : 1 ≤ Lb.length) (hLc_ne : 1 ≤ Lc.length)
    (hnotB : ∃ x ∈ Lb, x < W₁) (hallC : ∀ y ∈ Lc, y = V₁) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst hLb_def hLc_def
  have hsb := Multiset.pairwise_sort (B'.erase k) (· ≤ ·)
  have hsc := Multiset.pairwise_sort (C'.erase k) (· ≤ ·)
  have hb2 : ∀ x ∈ (B'.erase k).sort (· ≤ ·), 2 ≤ x := fun x hx => hB'_ge2 x (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hx))
  have hc2 : ∀ y ∈ (C'.erase k).sort (· ≤ ·), 2 ≤ y := fun y hy => hC'_ge2 y (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hy))
  have hble : ∀ x ∈ (B'.erase k).sort (· ≤ ·), x ≤ W₁ := fun x hx => hB'_le x (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hx))
  have hcle : ∀ y ∈ (C'.erase k).sort (· ≤ ·), y ≤ V₁ := fun y hy => hC'_le y (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hy))
  have hk_ltV : k < V₁ := by
    rcases hC'_not_all with ⟨y, hy, hylt⟩
    by_cases hyk : y = k
    · omega
    · have := hallC y ((Multiset.mem_sort _).mpr ((Multiset.mem_erase_of_ne hyk).mpr hy)); omega
  have hV2_eq : V₂ = V₁ := by
    have hne : (C'.erase k).sort (· ≤ ·) ≠ [] := by intro h; simp [h] at hLc_ne
    rcases List.exists_mem_of_ne_nil _ hne with ⟨y, hy⟩
    have := hV2_max y (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hy))
    have := hC'_le V₂ hV2_mem
    have := hallC y hy; omega
  have hLc_s_eq : ((C'.erase k).sort (· ≤ ·)).length * V₁ ≤ ((C'.erase k).sort (· ≤ ·)).sum :=
    le_of_eq (s3a_sum_const hallC).symm
  have hno_res_B : ¬ (∀ x ∈ (B'.erase k).sort (· ≤ ·), W₁ - 1 ≤ x) := by
    intro hblo
    by_cases hks : sA + 2 ≤ k
    · exact s3a_m1_k_cancel hsA2 hd_eq hks (hB'_le k hkB) (hC'_le k hkC) (Or.inr hk_ltV)
        hLb_ne hLc_ne (by clear * - hLb_len hLc_len hBC'_card hq4 hp5; omega)
        (by clear * - hLb_sum hB'_sum; omega) (by clear * - hLc_sum hC'_sum; omega)
        (Or.inl ⟨by rw [mul_comm]; exact s3a_sum_ge_mul_len hblo, hLc_s_eq, hk_ltV⟩)
    · have hks1 : k ≤ sA + 1 := by omega
      by_cases hk_leV2 : k + 2 ≤ V₁
      · have hbl_le : b_leaf ≤ k := by
          by_cases hkW : k = W₂
          · subst hkW
            have hne : (B'.erase k).sort (· ≤ ·) ≠ [] := by intro h; simp [h] at hLb_ne
            rcases List.exists_mem_of_ne_nil _ hne with ⟨x, hx⟩
            have hx_mem : x ∈ B'.erase k := (Multiset.mem_sort _).mp hx
            exact le_trans (hbl_min x hx_mem) (hW2_max x (Multiset.mem_of_mem_erase hx_mem))
          · exact hbl_min k ((Multiset.mem_erase_of_ne hkW).mpr hkB)
        exact hS2 ⟨by omega, by omega⟩
      · have hk_V1 : k = V₁ - 1 := by omega
        have hk_ltW2 : k + 2 ≤ W₁ := by
          rcases hnot_both_sp1 with ⟨x, hx, _hx2, hxle⟩ | ⟨y, hy, hy2, hyle⟩
          · rw [hB_eq, Multiset.mem_cons] at hx
            rcases hx with rfl | hx'
            · omega
            · by_cases hxk : x = k
              · omega
              · have := hblo x ((Multiset.mem_sort _).mpr ((Multiset.mem_erase_of_ne hxk).mpr hx')); omega
          · rw [hC_eq, Multiset.mem_cons, Multiset.mem_cons] at hy
            rcases hy with rfl | rfl | hy'
            · omega
            · omega
            · by_cases hyk : y = k
              · omega
              · have := hallC y ((Multiset.mem_sort _).mpr ((Multiset.mem_erase_of_ne hyk).mpr hy')); omega
        have hcl_le : c_leaf ≤ k := hcl_min k ((Multiset.mem_erase_of_ne (by omega)).mpr hkC)
        by_cases hW2_ge : k + 2 ≤ W₂
        · exact hS3 ⟨by omega, by omega⟩
        · have hW2_eq : W₂ = V₁ := by
            have hne : (B'.erase k).sort (· ≤ ·) ≠ [] := by intro h; simp [h] at hLb_ne
            rcases List.exists_mem_of_ne_nil _ hne with ⟨x, hx⟩
            have h1 := hblo x hx
            have h2 := hW2_max x (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hx)); omega
          have hV1_inB : V₁ ∈ B' := by rwa [← hW2_eq]
          have hV1_inC : V₁ ∈ C' := by rwa [← hV2_eq]
          have hV1_big : sA + 4 ≤ V₁ := by
            by_contra hle
            have := hk_max V₁ hV1_inB ⟨hV1_inC, hV3, by omega⟩; omega
          exact s3a_m1_k_cancel hsA2 hd_eq (by clear * - hV1_big hk_V1; omega)
            (hB'_le k hkB) (hC'_le k hkC) (Or.inr hk_ltV) hLb_ne hLc_ne
            (by clear * - hLb_len hLc_len hBC'_card hq4 hp5; omega)
            (by clear * - hLb_sum hB'_sum; omega) (by clear * - hLc_sum hC'_sum; omega)
            (Or.inl ⟨by rw [mul_comm]; exact s3a_sum_ge_mul_len hblo, hLc_s_eq, hk_ltV⟩)
  have hW5_ge : 5 ≤ W₁ := by
    by_contra hlt
    have hex : ∃ x ∈ (B'.erase k).sort (· ≤ ·), x + 2 ≤ W₁ := by
      by_contra h0; push Not at h0
      exact hno_res_B (fun x hx => by have := h0 x hx; omega)
    rcases hex with ⟨x, hx, hxle⟩
    have hx2 := hb2 x hx
    have hx_mem : x ∈ B'.erase W₂ :=
      (Multiset.mem_erase_of_ne (by omega)).mpr (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hx))
    have hbl_le := hbl_min x hx_mem
    exact hS2 ⟨by omega, by omega⟩
  rcases h1_r2_sbc1_keep_post_allC (Lb := (B'.erase k).sort (· ≤ ·)) (Lc := (C'.erase k).sort (· ≤ ·))
    (W₁ := W₁) (W₂ := k) (V₁ := V₁) (V₂ := k)
    (w₂ := k - 1) (v₂ := k - 2) (c_leaf := 1) (s₂ := k - 3) (rB := 0) (rC := 0)
    hq4 hqp hp5 hsA2 (by clear * - hksA; omega) hd_eq (by clear * - hk3; omega) (by clear * - hk3; omega)
    (by clear * - hk3; omega) (by clear * - hk3; omega) (by clear * - hk3; omega) le_rfl
    (by clear * - hk3; omega) hW3 hV3 hWV7 hk3 (hB'_le k hkB) hk3 (hC'_le k hkC) (by decide)
    (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fun _ => ⟨hk_ltV, hno_res_B⟩)
    (fun _ => hW5_ge)
    (fun _ h => by clear * - h; omega)
    (fun _ _ hW5 _ => by
      by_contra h0; push Not at h0
      exact hno_res_B (fun x hx => by have := h0 x hx; omega))
    (fun _ h => by clear * - h; omega)
    (fun h => by clear * - h; omega)
    (Or.inl hk_ltV)
    hsb hsc hb2 hc2 hble hcle hnotB hallC hLb_ne hLc_ne
    (by clear * - hLb_len hLc_len hBC'_card hq4 hp5; omega)
    (by clear * - hLb_sum hB'_sum; omega) (by clear * - hLc_sum hC'_sum; omega) with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, Multiset.replicate_zero, add_zero, hLb_coe, Multiset.cons_erase hkB, ← hB_eq]
  · rw [hfz, Multiset.replicate_zero, add_zero, hLc_coe, Multiset.cons_swap k 1,
      Multiset.cons_erase hkC, ← hC_eq]

/-- Helper for `h1_2inA_gen_sbc1_keep_oriented`: Step 4 (`S4_M1_FB`). -/
private lemma s3a_oriented_S4
    {d p q sA W₁ V₁ W₂ V₂ b_leaf c_leaf : ℕ} {B C B' C' : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (hsA2 : 2 ≤ sA) (hd_eq : p + q + 2 + sA = d)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hB_eq : B = W₁ ::ₘ B') (hC_eq : C = V₁ ::ₘ (1 ::ₘ C'))
    (hB'_ge2 : ∀ x ∈ B', 2 ≤ x) (hC'_ge2 : ∀ y ∈ C', 2 ≤ y)
    (hB'_le : ∀ x ∈ B', x ≤ W₁) (hC'_le : ∀ y ∈ C', y ≤ V₁)
    (hB'_card : 2 ≤ B'.card) (hC'_card : 2 ≤ C'.card)
    (hB'_not_all : ∃ x ∈ B', x < W₁) (hC'_not_all : ∃ y ∈ C', y < V₁)
    (hB'_sum : B'.sum + W₁ = d) (hC'_sum : C'.sum + V₁ + 1 = d)
    (hBC'_card : B'.card + C'.card = p + q - 4)
    (hnot_both_sp1 : (∃ x ∈ B, 2 ≤ x ∧ x + 2 ≤ W₁) ∨ (∃ y ∈ C, 2 ≤ y ∧ y + 2 ≤ V₁))
    (hkeep :
      (∃ k, k ∈ B' ∧ k ∈ C' ∧ 3 ≤ k ∧ k ≤ sA + 3) ∨
      (∃ W₂ V₂ c_leaf, {W₂} ≤ B' ∧ ({V₂, c_leaf} : Multiset ℕ) ≤ C' ∧
        3 ≤ W₂ ∧ 3 ≤ V₂ ∧ 2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ c_leaf ≤ sA + 1) ∨
      (∃ V₂ W₂ b_leaf, {V₂} ≤ C' ∧ ({W₂, b_leaf} : Multiset ℕ) ≤ B' ∧
        3 ≤ V₂ ∧ 3 ≤ W₂ ∧ 2 ≤ b_leaf ∧ b_leaf + 2 ≤ V₂ ∧ b_leaf ≤ sA + 1))
    (hS1 : ¬ ∃ k, k ∈ B' ∧ k ∈ C' ∧ 3 ≤ k ∧ k ≤ sA + 3 ∧
      (∃ x ∈ B'.erase k, x < W₁) ∧ (∃ y ∈ C'.erase k, y < V₁) ∧
      ((∃ x ∈ B'.erase k, x + 2 ≤ W₁) ∨ (∃ y ∈ C'.erase k, y + 2 ≤ V₁)))
    (hS2 : ¬ (b_leaf + 2 ≤ V₂ ∧ b_leaf ≤ sA + 1))
    (hS3 : ¬ (c_leaf + 2 ≤ W₂ ∧ c_leaf ≤ sA + 1))
    (hW2_mem : W₂ ∈ B') (hW2_max : ∀ x ∈ B', x ≤ W₂) (hV2_mem : V₂ ∈ C') (hV2_max : ∀ y ∈ C', y ≤ V₂)
    (hW2_3 : 3 ≤ W₂) (hV2_3 : 3 ≤ V₂)
    (hbl_min : ∀ x ∈ B'.erase W₂, b_leaf ≤ x) (hcl_min : ∀ y ∈ C'.erase V₂, c_leaf ≤ y) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hex_k : ∃ k ∈ B', k ∈ C' ∧ 3 ≤ k ∧ k ≤ sA + 3 := by
    rcases hkeep with ⟨k, hkB, hkC, hk3, hksA⟩ | ⟨W₂', V₂', cl', hW', hV', _, _, _, hclW, hcls⟩ |
        ⟨V₂', W₂', bl', hV', hW', _, _, _, hblV, hbls⟩
    · exact ⟨k, hkB, hkC, hk3, hksA⟩
    · have h1 : W₂' ≤ W₂ := hW2_max W₂' (Multiset.mem_of_le hW' (by simp))
      have h2 : c_leaf ≤ cl' := s3a_min_after_max_le hV2_mem hV2_max hcl_min hV'
      exact False.elim (hS3 ⟨by omega, by omega⟩)
    · have h1 : V₂' ≤ V₂ := hV2_max V₂' (Multiset.mem_of_le hV' (by simp))
      have h2 : b_leaf ≤ bl' := s3a_min_after_max_le hW2_mem hW2_max hbl_min hW'
      exact False.elim (hS2 ⟨by omega, by omega⟩)
  rcases s3a_ms_exists_max_prop (fun k => k ∈ C' ∧ 3 ≤ k ∧ k ≤ sA + 3) hex_k with
    ⟨k, hkB, ⟨hkC, hk3, hksA⟩, hk_max⟩
  set Lb := (B'.erase k).sort (· ≤ ·)
  set Lc := (C'.erase k).sort (· ≤ ·)
  have hLb_coe : (Lb : Multiset ℕ) = B'.erase k := Multiset.sort_eq _ (· ≤ ·)
  have hLc_coe : (Lc : Multiset ℕ) = C'.erase k := Multiset.sort_eq _ (· ≤ ·)
  have hLb_sum : Lb.sum + k = B'.sum := by
    have := congrArg Multiset.sum (Multiset.cons_erase hkB)
    rw [← hLb_coe, Multiset.sum_cons, Multiset.sum_coe] at this; clear * - this; omega
  have hLc_sum : Lc.sum + k = C'.sum := by
    have := congrArg Multiset.sum (Multiset.cons_erase hkC)
    rw [← hLc_coe, Multiset.sum_cons, Multiset.sum_coe] at this; clear * - this; omega
  have hLb_len : Lb.length + 1 = B'.card := by
    dsimp only [Lb]; rw [Multiset.length_sort, multiset_card_erase_eq hkB]; clear * - hB'_card; omega
  have hLc_len : Lc.length + 1 = C'.card := by
    dsimp only [Lc]; rw [Multiset.length_sort, multiset_card_erase_eq hkC]; clear * - hC'_card; omega
  have hLb_ne : 1 ≤ Lb.length := by clear * - hLb_len hB'_card; omega
  have hLc_ne : 1 ≤ Lc.length := by clear * - hLc_len hC'_card; omega
  by_cases hallB : ∀ x ∈ Lb, x = W₁
  · exact s3a_oriented_S4_allB hq4 hqp hp5 hsA2 hd_eq hW3 hV3 hWV7 hB_eq hC_eq hB'_ge2 hC'_ge2
      hB'_le hC'_le hB'_not_all hB'_sum hC'_sum hBC'_card hnot_both_sp1 hS2 hS3
      hW2_mem hW2_max hV2_mem hV2_max hV2_3 hbl_min hcl_min hkB hkC hk3 hksA hk_max
      rfl rfl hLb_coe hLc_coe hLb_sum hLc_sum hLb_len hLc_len hLb_ne hLc_ne hallB
  · have hble : ∀ x ∈ Lb, x ≤ W₁ := fun x hx => hB'_le x (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hx))
    have hcle : ∀ y ∈ Lc, y ≤ V₁ := fun y hy => hC'_le y (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hy))
    have hnotB : ∃ x ∈ Lb, x < W₁ := by
      push Not at hallB; rcases hallB with ⟨x, hx, hne⟩; exact ⟨x, hx, by have := hble x hx; omega⟩
    by_cases hallC : ∀ y ∈ Lc, y = V₁
    · exact s3a_oriented_S4_allC hq4 hqp hp5 hsA2 hd_eq hW3 hV3 hWV7 hB_eq hC_eq hB'_ge2 hC'_ge2
        hB'_le hC'_le hC'_not_all hB'_sum hC'_sum hBC'_card hnot_both_sp1 hS2 hS3
        hW2_mem hW2_max hV2_mem hV2_max hW2_3 hbl_min hcl_min hkB hkC hk3 hksA hk_max
        rfl rfl hLb_coe hLc_coe hLb_sum hLc_sum hLb_len hLc_len hLb_ne hLc_ne hnotB hallC
    · have hnotC : ∃ y ∈ Lc, y < V₁ := by
        push Not at hallC; rcases hallC with ⟨y, hy, hne⟩; exact ⟨y, hy, by have := hcle y hy; omega⟩
      have hnot_sp2 : ¬ ((∃ x ∈ Lb, x + 2 ≤ W₁) ∨ (∃ y ∈ Lc, y + 2 ≤ V₁)) := by
        intro hsp
        apply hS1
        refine ⟨k, hkB, hkC, hk3, hksA,
          by rcases hnotB with ⟨x, hx, hlt⟩; exact ⟨x, (Multiset.mem_sort _).mp hx, hlt⟩,
          by rcases hnotC with ⟨y, hy, hlt⟩; exact ⟨y, (Multiset.mem_sort _).mp hy, hlt⟩,
          hsp.elim (fun ⟨x, hx, h⟩ => Or.inl ⟨x, (Multiset.mem_sort _).mp hx, h⟩)
                   (fun ⟨y, hy, h⟩ => Or.inr ⟨y, (Multiset.mem_sort _).mp hy, h⟩)⟩
      push Not at hnot_sp2
      have hk_not_sp1 : k + 2 ≤ W₁ ∨ k + 2 ≤ V₁ := by
        rcases hnot_both_sp1 with ⟨x, hx, _hx2, hxle⟩ | ⟨y, hy, hy2, hyle⟩
        · rw [hB_eq, Multiset.mem_cons] at hx
          rcases hx with rfl | hx'
          · omega
          · by_cases hxk : x = k
            · left; omega
            · have := hnot_sp2.1 x ((Multiset.mem_sort _).mpr ((Multiset.mem_erase_of_ne hxk).mpr hx')); omega
        · rw [hC_eq, Multiset.mem_cons, Multiset.mem_cons] at hy
          rcases hy with rfl | rfl | hy'
          · omega
          · omega
          · by_cases hyk : y = k
            · right; omega
            · have := hnot_sp2.2 y ((Multiset.mem_sort _).mpr ((Multiset.mem_erase_of_ne hyk).mpr hy')); omega
      rcases h1_r2_sbc1_keep_post_sp1 (Lb := Lb) (Lc := Lc) (W₁ := W₁) (W₂ := k) (V₁ := V₁) (V₂ := k)
        (w₂ := k - 1) (v₂ := k - 2) (c_leaf := 1) (s₂ := k - 3) (rB := 0) (rC := 0)
        hq4 hqp hp5 hsA2 (by clear * - hksA; omega) hd_eq (by clear * - hk3; omega) (by clear * - hk3; omega)
        (by clear * - hk3; omega) (by clear * - hk3; omega) (by clear * - hk3; omega) le_rfl
        (by clear * - hk3; omega) hW3 hV3 hWV7 hk3 (hB'_le k hkB) hk3 (hC'_le k hkC) (by decide)
        (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun _ h => by clear * - h; omega) (fun _ => hk_not_sp1)
        (fun ⟨hW4, hV3'⟩ => by rcases hk_not_sp1 with h | h <;> (clear * - h hk3 hW4 hV3'; omega))
        (Multiset.pairwise_sort _ _) (Multiset.pairwise_sort _ _)
        (fun x hx => hB'_ge2 x (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hx)))
        (fun y hy => hC'_ge2 y (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hy)))
        (fun x hx => by have := hnot_sp2.1 x hx; omega) hble
        (fun y hy => by have := hnot_sp2.2 y hy; omega) hcle hnotB hnotC
        hLb_ne hLc_ne (by clear * - hLb_len hLc_len hBC'_card hq4 hp5; omega)
        (by clear * - hLb_sum hB'_sum; omega) (by clear * - hLc_sum hC'_sum; omega) with
        ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
      · rw [hfy, Multiset.replicate_zero, add_zero, hLb_coe, Multiset.cons_erase hkB, ← hB_eq]
      · rw [hfz, Multiset.replicate_zero, add_zero, hLc_coe, Multiset.cons_swap k 1,
          Multiset.cons_erase hkC, ← hC_eq]

/-- Oriented Branch A (`B.count 1 = 0 ∧ C.count 1 = 1`): deterministic 4-step `S1_M1_GC -> S2_M3 -> S3_M2 -> S4_M1_FB`. -/
private lemma h1_2inA_gen_sbc1_keep_oriented
    {d p q sA W₁ V₁ : ℕ} {B C : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (hsA2 : 2 ≤ sA)
    (hd_eq : p + q + 2 + sA = d)
    (hB_pos : ∀ x ∈ B, 0 < x) (hC_pos : ∀ y ∈ C, 0 < y)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hcard_BC : B.card + C.card = p + q - 1)
    (hB_r2 : 3 ≤ (B.filter (2 ≤ ·)).card) (hC_r2 : 3 ≤ (C.filter (2 ≤ ·)).card)
    (hB_r3 : 2 ≤ (B.filter (3 ≤ ·)).card) (hC_r3 : 2 ≤ (C.filter (3 ≤ ·)).card)
    (hW1_mem : W₁ ∈ B) (hW1_max : ∀ x ∈ B, x ≤ W₁)
    (hV1_mem : V₁ ∈ C) (hV1_max : ∀ y ∈ C, y ≤ V₁)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hB_c1 : B.count 1 = 0) (hC_c1 : C.count 1 = 1)
    (hnot_c1_B : ¬ (∀ x ∈ B, x = 1 ∨ x = W₁))
    (hnot_c1_C : ¬ (∀ y ∈ C, y = 1 ∨ y = V₁))
    (hnot_both_sp1 : (∃ x ∈ B, 2 ≤ x ∧ x + 2 ≤ W₁) ∨ (∃ y ∈ C, 2 ≤ y ∧ y + 2 ≤ V₁))
    (hkeep :
      (∃ k, k ∈ (B.erase W₁).filter (2 ≤ ·) ∧ k ∈ (C.erase V₁).filter (2 ≤ ·) ∧ 3 ≤ k ∧ k ≤ sA + 3) ∨
      (∃ W₂ V₂ c_leaf, {W₂} ≤ (B.erase W₁).filter (2 ≤ ·) ∧ ({V₂, c_leaf} : Multiset ℕ) ≤ (C.erase V₁).filter (2 ≤ ·) ∧
        3 ≤ W₂ ∧ 3 ≤ V₂ ∧ 2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ c_leaf ≤ sA + 1) ∨
      (∃ V₂ W₂ b_leaf, {V₂} ≤ (C.erase V₁).filter (2 ≤ ·) ∧ ({W₂, b_leaf} : Multiset ℕ) ≤ (B.erase W₁).filter (2 ≤ ·) ∧
        3 ≤ V₂ ∧ 3 ≤ W₂ ∧ 2 ≤ b_leaf ∧ b_leaf + 2 ≤ V₂ ∧ b_leaf ≤ sA + 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB_ge2 : ∀ x ∈ B, 2 ≤ x := fun x hx => by
    have h1 := hB_pos x hx
    have hne : x ≠ 1 := fun h => by subst h; exact absurd (Multiset.count_pos.mpr hx) (by omega)
    omega
  have h1inC : (1 : ℕ) ∈ C := Multiset.count_pos.mp (by omega)
  set C₂ := C.erase 1
  have hC_eq_1 : C = 1 ::ₘ C₂ := (Multiset.cons_erase h1inC).symm
  have hC2_ge2 : ∀ y ∈ C₂, 2 ≤ y := fun y hy => by
    have h1 := hC_pos y (Multiset.mem_of_mem_erase hy)
    have hne : y ≠ 1 := fun h => by
      subst h
      have hcnt := Multiset.count_erase_self (1 : ℕ) C
      have hpos : 0 < (C.erase 1).count 1 := Multiset.count_pos.mpr (show (1 : ℕ) ∈ C.erase 1 from hy)
      clear * - hcnt hpos hC_c1; omega
    omega
  have hV1_C2 : V₁ ∈ C₂ := (Multiset.mem_erase_of_ne (by omega)).mpr hV1_mem
  set B' := B.erase W₁
  set C' := C₂.erase V₁
  have hB_eq : B = W₁ ::ₘ B' := (Multiset.cons_erase hW1_mem).symm
  have hC_eq : C = V₁ ::ₘ (1 ::ₘ C') := by
    rw [hC_eq_1, ← Multiset.cons_erase hV1_C2, Multiset.cons_swap]
  have hB'_ge2 : ∀ x ∈ B', 2 ≤ x := fun x hx => hB_ge2 x (Multiset.mem_of_mem_erase hx)
  have hC'_ge2 : ∀ y ∈ C', 2 ≤ y := fun y hy => hC2_ge2 y (Multiset.mem_of_mem_erase hy)
  have hB'_le : ∀ x ∈ B', x ≤ W₁ := fun x hx => hW1_max x (Multiset.mem_of_mem_erase hx)
  have hC'_le : ∀ y ∈ C', y ≤ V₁ := fun y hy => hV1_max y (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hy))
  have hB'_flt : (B.erase W₁).filter (2 ≤ ·) = B' :=
    Multiset.filter_eq_self.mpr (fun x hx => hB'_ge2 x hx)
  have hC'_flt : (C.erase V₁).filter (2 ≤ ·) = C' := by
    rw [hC_eq, Multiset.erase_cons_head, Multiset.filter_cons, if_neg (by decide), zero_add]
    exact Multiset.filter_eq_self.mpr (fun y hy => hC'_ge2 y hy)
  rw [hB'_flt, hC'_flt] at hkeep
  have hB'_card : 2 ≤ B'.card := by
    have hf : B.filter (2 ≤ ·) = B := Multiset.filter_eq_self.mpr hB_ge2
    rw [hf, hB_eq, Multiset.card_cons] at hB_r2; clear * - hB_r2; omega
  have hC'_card : 2 ≤ C'.card := by
    have hf : C.filter (2 ≤ ·) = C₂ := by
      rw [hC_eq_1, Multiset.filter_cons, if_neg (by decide), zero_add]
      exact Multiset.filter_eq_self.mpr hC2_ge2
    rw [hf, ← Multiset.cons_erase hV1_C2, Multiset.card_cons] at hC_r2
    change 3 ≤ C'.card + 1 at hC_r2; clear * - hC_r2; omega
  have hB'_r3 : ∃ x ∈ B', 3 ≤ x := by
    rw [hB_eq, Multiset.filter_cons, if_pos hW3, Multiset.singleton_add, Multiset.card_cons] at hB_r3
    have hne : B'.filter (3 ≤ ·) ≠ 0 := by intro h; simp [h] at hB_r3
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨x, hx⟩
    exact ⟨x, (Multiset.mem_filter.mp hx).1, (Multiset.mem_filter.mp hx).2⟩
  have hC'_r3 : ∃ y ∈ C', 3 ≤ y := by
    rw [hC_eq, Multiset.filter_cons, if_pos hV3, Multiset.filter_cons, if_neg (by decide),
      zero_add, Multiset.singleton_add, Multiset.card_cons] at hC_r3
    have hne : C'.filter (3 ≤ ·) ≠ 0 := by intro h; simp [h] at hC_r3
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨y, hy⟩
    exact ⟨y, (Multiset.mem_filter.mp hy).1, (Multiset.mem_filter.mp hy).2⟩
  have hB'_not_all : ∃ x ∈ B', x < W₁ := by
    by_contra h0; push Not at h0
    apply hnot_c1_B; intro x hx
    rw [hB_eq, Multiset.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact Or.inr rfl
    · exact Or.inr (le_antisymm (hB'_le x hx') (h0 x hx'))
  have hC'_not_all : ∃ y ∈ C', y < V₁ := by
    by_contra h0; push Not at h0
    apply hnot_c1_C; intro y hy
    rw [hC_eq, Multiset.mem_cons, Multiset.mem_cons] at hy
    rcases hy with rfl | rfl | hy'
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr (le_antisymm (hC'_le y hy') (h0 y hy'))
  have hB'_sum : B'.sum + W₁ = d := by rw [← hB_sum, hB_eq, Multiset.sum_cons]; omega
  have hC'_sum : C'.sum + V₁ + 1 = d := by rw [← hC_sum, hC_eq, Multiset.sum_cons, Multiset.sum_cons]; omega
  have hBC'_card : B'.card + C'.card = p + q - 4 := by
    have h1 : B.card = B'.card + 1 := by rw [hB_eq, Multiset.card_cons]
    have h2 : C.card = C'.card + 2 := by rw [hC_eq, Multiset.card_cons, Multiset.card_cons]
    clear * - hcard_BC h1 h2 hq4 hp5; omega
  by_cases hS1 : ∃ k, k ∈ B' ∧ k ∈ C' ∧ 3 ≤ k ∧ k ≤ sA + 3 ∧
      (∃ x ∈ B'.erase k, x < W₁) ∧ (∃ y ∈ C'.erase k, y < V₁) ∧
      ((∃ x ∈ B'.erase k, x + 2 ≤ W₁) ∨ (∃ y ∈ C'.erase k, y + 2 ≤ V₁))
  · rcases hS1 with ⟨k, hkB, hkC, hk3, hksA, hnb, hnc, hsp2⟩
    set Lb := (B'.erase k).sort (· ≤ ·)
    set Lc := (C'.erase k).sort (· ≤ ·)
    have hLb_coe : (Lb : Multiset ℕ) = B'.erase k := Multiset.sort_eq _ (· ≤ ·)
    have hLc_coe : (Lc : Multiset ℕ) = C'.erase k := Multiset.sort_eq _ (· ≤ ·)
    have hLb_sum : Lb.sum + k = B'.sum := by
      have := congrArg Multiset.sum (Multiset.cons_erase hkB)
      rw [← hLb_coe, Multiset.sum_cons, Multiset.sum_coe] at this; clear * - this; omega
    have hLc_sum : Lc.sum + k = C'.sum := by
      have := congrArg Multiset.sum (Multiset.cons_erase hkC)
      rw [← hLc_coe, Multiset.sum_cons, Multiset.sum_coe] at this; clear * - this; omega
    have hLb_len : Lb.length + 1 = B'.card := by
      dsimp only [Lb]; rw [Multiset.length_sort, multiset_card_erase_eq hkB]; clear * - hB'_card; omega
    have hLc_len : Lc.length + 1 = C'.card := by
      dsimp only [Lc]; rw [Multiset.length_sort, multiset_card_erase_eq hkC]; clear * - hC'_card; omega
    rcases h1_r2_sbc1_keep_gc (Lb := Lb) (Lc := Lc) (W₁ := W₁) (W₂ := k) (V₁ := V₁) (V₂ := k)
      (w₂ := k - 1) (v₂ := k - 2) (c_leaf := 1) (s₂ := k - 3) (rB := 0) (rC := 0)
      hq4 hqp hp5 hsA2 (by clear * - hksA; omega) hd_eq (by clear * - hk3; omega) (by clear * - hk3; omega)
      (by clear * - hk3; omega) (by clear * - hk3; omega) (by clear * - hk3; omega) le_rfl
      (by clear * - hk3; omega) hW3 hV3 hWV7 hk3 (hB'_le k hkB) hk3 (hC'_le k hkC) (by decide)
      (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun h => by clear * - h; omega)
      (Multiset.pairwise_sort _ _) (Multiset.pairwise_sort _ _)
      (fun x hx => hB'_ge2 x (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hx)))
      (fun y hy => hC'_ge2 y (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hy)))
      (fun x hx => hB'_le x (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hx)))
      (fun y hy => hC'_le y (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hy)))
      (fun y hy => le_trans (by decide) (hC'_ge2 y (Multiset.mem_of_mem_erase ((Multiset.mem_sort _).mp hy))))
      (by rcases hnb with ⟨x, hx, hlt⟩; exact ⟨x, (Multiset.mem_sort _).mpr hx, hlt⟩)
      (by rcases hnc with ⟨y, hy, hlt⟩; exact ⟨y, (Multiset.mem_sort _).mpr hy, hlt⟩)
      (by rcases hsp2 with ⟨x, hx, h⟩ | ⟨y, hy, h⟩
          · exact Or.inl ⟨x, (Multiset.mem_sort _).mpr hx, h⟩
          · exact Or.inr ⟨y, (Multiset.mem_sort _).mpr hy, h⟩)
      (by clear * - hLb_len hB'_card; omega) (by clear * - hLc_len hC'_card; omega)
      (by clear * - hLb_len hLc_len hBC'_card hq4 hp5; omega)
      (by clear * - hLb_sum hB'_sum; omega) (by clear * - hLc_sum hC'_sum; omega) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
    · rw [hfy, Multiset.replicate_zero, add_zero, hLb_coe, Multiset.cons_erase hkB, ← hB_eq]
    · rw [hfz, Multiset.replicate_zero, add_zero, hLc_coe, Multiset.cons_swap k 1,
        Multiset.cons_erase hkC, ← hC_eq]
  · rcases s3a_ms_exists_max (Multiset.card_pos.mp (by clear * - hB'_card; omega : 0 < B'.card)) with ⟨W₂, hW2_mem, hW2_max⟩
    rcases s3a_ms_exists_max (Multiset.card_pos.mp (by clear * - hC'_card; omega : 0 < C'.card)) with ⟨V₂, hV2_mem, hV2_max⟩
    have hW2_3 : 3 ≤ W₂ := by rcases hB'_r3 with ⟨x, hx, hx3⟩; exact le_trans hx3 (hW2_max x hx)
    have hV2_3 : 3 ≤ V₂ := by rcases hC'_r3 with ⟨y, hy, hy3⟩; exact le_trans hy3 (hV2_max y hy)
    have hW2_le : W₂ ≤ W₁ := hB'_le W₂ hW2_mem
    have hV2_le : V₂ ≤ V₁ := hC'_le V₂ hV2_mem
    have hB''_ne : B'.erase W₂ ≠ 0 := Multiset.card_pos.mp (by rw [multiset_card_erase_eq hW2_mem]; clear * - hB'_card; omega)
    have hC''_ne : C'.erase V₂ ≠ 0 := Multiset.card_pos.mp (by rw [multiset_card_erase_eq hV2_mem]; clear * - hC'_card; omega)
    rcases s3a_ms_exists_min hB''_ne with ⟨b_leaf, hbl_mem, hbl_min⟩
    rcases s3a_ms_exists_min hC''_ne with ⟨c_leaf, hcl_mem, hcl_min⟩
    have hbl2 : 2 ≤ b_leaf := hB'_ge2 b_leaf (Multiset.mem_of_mem_erase hbl_mem)
    have hcl2 : 2 ≤ c_leaf := hC'_ge2 c_leaf (Multiset.mem_of_mem_erase hcl_mem)
    have hnot_all_B'' : ∃ x ∈ B'.erase W₂, x < W₁ := by
      rcases hB'_not_all with ⟨x, hx, hxlt⟩
      by_cases hxW : x = W₂
      · subst hxW
        rcases Multiset.exists_mem_of_ne_zero hB''_ne with ⟨u, hu⟩
        exact ⟨u, hu, lt_of_le_of_lt (hW2_max u (Multiset.mem_of_mem_erase hu)) hxlt⟩
      · exact ⟨x, (Multiset.mem_erase_of_ne hxW).mpr hx, hxlt⟩
    have hnot_all_C'' : ∃ y ∈ C'.erase V₂, y < V₁ := by
      rcases hC'_not_all with ⟨y, hy, hylt⟩
      by_cases hyV : y = V₂
      · subst hyV
        rcases Multiset.exists_mem_of_ne_zero hC''_ne with ⟨u, hu⟩
        exact ⟨u, hu, lt_of_le_of_lt (hV2_max u (Multiset.mem_of_mem_erase hu)) hylt⟩
      · exact ⟨y, (Multiset.mem_erase_of_ne hyV).mpr hy, hylt⟩
    by_cases hS2 : b_leaf + 2 ≤ V₂ ∧ b_leaf ≤ sA + 1
    · exact s3a_oriented_S2 hq4 hqp hp5 hsA2 hd_eq hW3 hV3 hWV7 hB_eq hC_eq hB'_ge2 hC'_ge2
        hB'_le hC'_le hB'_card hC'_card hB'_not_all hB'_sum hC'_sum hBC'_card hnot_both_sp1
        hS1 hW2_mem hV2_mem hW2_3 hV2_3 hW2_le hV2_le hbl_mem hbl_min hbl2 hnot_all_C'' hS2
    · by_cases hS3 : c_leaf + 2 ≤ W₂ ∧ c_leaf ≤ sA + 1
      · exact s3a_oriented_S3 hq4 hqp hp5 hsA2 hd_eq hW3 hV3 hWV7 hB_eq hC_eq hB'_ge2 hC'_ge2
          hB'_le hC'_le hB'_card hC'_card hC'_not_all hB'_sum hC'_sum hBC'_card hnot_both_sp1
          hS1 hS2 hW2_mem hW2_max hV2_mem hW2_3 hV2_3 hW2_le hV2_le hbl_mem hbl_min
          hcl_mem hcl_min hcl2 hnot_all_B'' hS3
      · exact s3a_oriented_S4 hq4 hqp hp5 hsA2 hd_eq hW3 hV3 hWV7 hB_eq hC_eq hB'_ge2 hC'_ge2
          hB'_le hC'_le hB'_card hC'_card hB'_not_all hC'_not_all hB'_sum hC'_sum hBC'_card
          hnot_both_sp1 hkeep hS1 hS2 hS3 hW2_mem hW2_max hV2_mem hV2_max hW2_3 hV2_3 hbl_min hcl_min

/-- Top-level Case E Branch A (`h1_2inA_gen_sbc1_keep`): symmetric in `(B, C)`. -/
private lemma h1_2inA_gen_sbc1_keep
    {d p q sA W₁ V₁ : ℕ} {B C : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp5 : 5 ≤ p) (hsA2 : 2 ≤ sA)
    (hd_eq : p + q + 2 + sA = d)
    (hB_pos : ∀ x ∈ B, 0 < x) (hC_pos : ∀ y ∈ C, 0 < y)
    (hB_sum : B.sum = d) (hC_sum : C.sum = d)
    (hcard_BC : B.card + C.card = p + q - 1)
    (hB_r2 : 3 ≤ (B.filter (2 ≤ ·)).card) (hC_r2 : 3 ≤ (C.filter (2 ≤ ·)).card)
    (hB_r3 : 2 ≤ (B.filter (3 ≤ ·)).card) (hC_r3 : 2 ≤ (C.filter (3 ≤ ·)).card)
    (hW1_mem : W₁ ∈ B) (hW1_max : ∀ x ∈ B, x ≤ W₁)
    (hV1_mem : V₁ ∈ C) (hV1_max : ∀ y ∈ C, y ≤ V₁)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hsBC : B.count 1 + C.count 1 = 1)
    (hnot_c1_B : ¬ (∀ x ∈ B, x = 1 ∨ x = W₁))
    (hnot_c1_C : ¬ (∀ y ∈ C, y = 1 ∨ y = V₁))
    (hnot_both_sp1 : (∃ x ∈ B, 2 ≤ x ∧ x + 2 ≤ W₁) ∨ (∃ y ∈ C, 2 ≤ y ∧ y + 2 ≤ V₁))
    (hkeep :
      (∃ k, k ∈ (B.erase W₁).filter (2 ≤ ·) ∧ k ∈ (C.erase V₁).filter (2 ≤ ·) ∧ 3 ≤ k ∧ k ≤ sA + 3) ∨
      (∃ W₂ V₂ c_leaf, {W₂} ≤ (B.erase W₁).filter (2 ≤ ·) ∧ ({V₂, c_leaf} : Multiset ℕ) ≤ (C.erase V₁).filter (2 ≤ ·) ∧
        3 ≤ W₂ ∧ 3 ≤ V₂ ∧ 2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ c_leaf ≤ sA + 1) ∨
      (∃ V₂ W₂ b_leaf, {V₂} ≤ (C.erase V₁).filter (2 ≤ ·) ∧ ({W₂, b_leaf} : Multiset ℕ) ≤ (B.erase W₁).filter (2 ≤ ·) ∧
        3 ≤ V₂ ∧ 3 ≤ W₂ ∧ 2 ≤ b_leaf ∧ b_leaf + 2 ≤ V₂ ∧ b_leaf ≤ sA + 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hB0 : B.count 1 = 0
  · exact h1_2inA_gen_sbc1_keep_oriented hq4 hqp hp5 hsA2 hd_eq hB_pos hC_pos hB_sum hC_sum hcard_BC
      hB_r2 hC_r2 hB_r3 hC_r3 hW1_mem hW1_max hV1_mem hV1_max hW3 hV3 hWV7 hB0 (by omega)
      hnot_c1_B hnot_c1_C hnot_both_sp1 hkeep
  · have hC0 : C.count 1 = 0 := by omega
    have hB1 : B.count 1 = 1 := by omega
    have hkeep_sw :
        (∃ k, k ∈ (C.erase V₁).filter (2 ≤ ·) ∧ k ∈ (B.erase W₁).filter (2 ≤ ·) ∧ 3 ≤ k ∧ k ≤ sA + 3) ∨
        (∃ W₂ V₂ c_leaf, {W₂} ≤ (C.erase V₁).filter (2 ≤ ·) ∧ ({V₂, c_leaf} : Multiset ℕ) ≤ (B.erase W₁).filter (2 ≤ ·) ∧
          3 ≤ W₂ ∧ 3 ≤ V₂ ∧ 2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ c_leaf ≤ sA + 1) ∨
        (∃ V₂ W₂ b_leaf, {V₂} ≤ (B.erase W₁).filter (2 ≤ ·) ∧ ({W₂, b_leaf} : Multiset ℕ) ≤ (C.erase V₁).filter (2 ≤ ·) ∧
          3 ≤ V₂ ∧ 3 ≤ W₂ ∧ 2 ≤ b_leaf ∧ b_leaf + 2 ≤ V₂ ∧ b_leaf ≤ sA + 1) := by
      rcases hkeep with ⟨k, h1, h2, h3, h4⟩ | h2 | h3
      · exact Or.inl ⟨k, h2, h1, h3, h4⟩
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl h3)
    exact realizable_swap_bc (h1_2inA_gen_sbc1_keep_oriented hq4 hqp hp5 hsA2 hd_eq hC_pos hB_pos hC_sum hB_sum
      (by omega) hC_r2 hB_r2 hC_r3 hB_r3 hV1_mem hV1_max hW1_mem hW1_max hV3 hW3 (by omega) hC0 hB1
      hnot_c1_C hnot_c1_B hnot_both_sp1.symm hkeep_sw)

private theorem solution_impl : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro d hd12 a b c
  dsimp only
  intro hall hra3 hcards hboth1 hmulti1 h2in h3notin hc4 hnot_le3 hnot_c1b hnot_c1c hsBC1_le hnot_sp1 hkeep_ex
  have ha_i := hall a (by simp)
  have hb_i := hall b (by simp)
  have hc_i := hall c (by simp)
  rcases decomp_r2_eq3_2in ha_i.1 hra3 ha_i.2.2 h2in with ⟨p, q, sA, hq3, hqp, ha_eq, hd_eq, ha_c1⟩
  have ha_card : a.card = 3 + sA := by rw [ha_eq]; simp; omega
  have hq4 : 4 ≤ q := by
    by_contra hlt; have hq3' : q = 3 := by omega
    exact h3notin (by rw [ha_eq, hq3']; simp)
  have hp5 : 5 ≤ p := by
    by_contra hlt
    have hp4 : p = 4 ∧ q = 4 := by omega
    have hcnt4 : a.count 4 = 2 := by
      rw [ha_eq, hp4.1, hp4.2, Multiset.count_cons_self, Multiset.count_cons_self,
        Multiset.count_cons_of_ne (by decide), Multiset.count_replicate]
      simp only [show (1 : ℕ) ≠ 4 by decide, ↓reduceIte]
    omega
  have hb_ne : b ≠ 0 := by
    intro h0; have := hb_i.2.1; rw [h0] at this; simp at this
  have hc_ne : c ≠ 0 := by
    intro h0; have := hc_i.2.1; rw [h0] at this; simp at this
  have hW_ex : ∃ W ∈ b, ∀ x ∈ b, x ≤ W := by
    refine ⟨b.toFinset.max' (Multiset.toFinset_nonempty.mpr hb_ne), ?_, ?_⟩
    · exact Multiset.mem_toFinset.mp (Finset.max'_mem _ _)
    · intro x hx; exact Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hx)
  have hV_ex : ∃ V ∈ c, ∀ y ∈ c, y ≤ V := by
    refine ⟨c.toFinset.max' (Multiset.toFinset_nonempty.mpr hc_ne), ?_, ?_⟩
    · exact Multiset.mem_toFinset.mp (Finset.max'_mem _ _)
    · intro y hy; exact Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hy)
  rcases hW_ex with ⟨W₁, hW1_mem, hW1_max⟩
  rcases hV_ex with ⟨V₁, hV1_mem, hV1_max⟩
  have hW3 : 3 ≤ W₁ := by
    rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by have := hb_i.2.2; omega : 0 < (b.filter (3 ≤ ·)).card)) with ⟨u, hu⟩
    exact le_trans (Multiset.mem_filter.mp hu).2 (hW1_max u (Multiset.mem_filter.mp hu).1)
  have hV3 : 3 ≤ V₁ := by
    rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by have := hc_i.2.2; omega : 0 < (c.filter (3 ≤ ·)).card)) with ⟨u, hu⟩
    exact le_trans (Multiset.mem_filter.mp hu).2 (hV1_max u (Multiset.mem_filter.mp hu).1)
  have hWV7 : 7 ≤ W₁ + V₁ := by
    by_contra hlt
    apply hnot_le3
    exact ⟨fun x hx => le_trans (hW1_max x hx) (by omega), fun y hy => le_trans (hV1_max y hy) (by omega)⟩
  have hsBC1 : b.count 1 + c.count 1 = 1 := by
    rcases hboth1 with ⟨_, hb1⟩ | ⟨_, hc1⟩ | ⟨hb1, hc1⟩
    · have : 1 ≤ b.count 1 := Multiset.count_pos.mpr hb1; omega
    · have : 1 ≤ c.count 1 := Multiset.count_pos.mpr hc1; omega
    · have h1 : 1 ≤ b.count 1 := Multiset.count_pos.mpr hb1
      have h2 : 1 ≤ c.count 1 := Multiset.count_pos.mpr hc1; omega
  have hsA2 : 2 ≤ sA := by
    rw [ha_c1] at hmulti1
    rcases hmulti1 with h | h | h
    · exact h
    · omega
    · omega
  have hnot_both_sp1 : (∃ x ∈ b, 2 ≤ x ∧ x + 2 ≤ W₁) ∨ (∃ y ∈ c, 2 ≤ y ∧ y + 2 ≤ V₁) := by
    by_contra h
    push Not at h
    apply hnot_sp1
    refine ⟨W₁, V₁, hW1_max, hW1_mem, hV1_max, hV1_mem, fun x hx => ?_, fun y hy => ?_⟩
    · have hx1 := hb_i.1.1 x hx
      by_cases hx2 : 2 ≤ x
      · right; have := h.1 x hx hx2; omega
      · left; omega
    · have hy1 := hc_i.1.1 y hy
      by_cases hy2 : 2 ≤ y
      · right; have := h.2 y hy hy2; omega
      · left; omega

  have hkeep :
      (∃ k, k ∈ (b.erase W₁).filter (2 ≤ ·) ∧ k ∈ (c.erase V₁).filter (2 ≤ ·) ∧ 3 ≤ k ∧ k ≤ sA + 3) ∨
      (∃ W₂ V₂ c_leaf, {W₂} ≤ (b.erase W₁).filter (2 ≤ ·) ∧ ({V₂, c_leaf} : Multiset ℕ) ≤ (c.erase V₁).filter (2 ≤ ·) ∧
        3 ≤ W₂ ∧ 3 ≤ V₂ ∧ 2 ≤ c_leaf ∧ c_leaf + 2 ≤ W₂ ∧ c_leaf ≤ sA + 1) ∨
      (∃ V₂ W₂ b_leaf, {V₂} ≤ (c.erase V₁).filter (2 ≤ ·) ∧ ({W₂, b_leaf} : Multiset ℕ) ≤ (b.erase W₁).filter (2 ≤ ·) ∧
        3 ≤ V₂ ∧ 3 ≤ W₂ ∧ 2 ≤ b_leaf ∧ b_leaf + 2 ≤ V₂ ∧ b_leaf ≤ sA + 1) := by
    rcases hkeep_ex with ⟨W, V, hWm, hWmax, hVm, hVmax, hP⟩
    have hWW : W = W₁ := le_antisymm (hW1_max W hWm) (hWmax W₁ hW1_mem)
    have hVV : V = V₁ := le_antisymm (hV1_max V hVm) (hVmax V₁ hV1_mem)
    subst hWW; subst hVV; rw [ha_c1] at hP; exact hP
  rcases h1_2inA_gen_sbc1_keep hq4 hqp hp5 hsA2 hd_eq
      (fun x hx => by have := hb_i.1.1 x hx; omega) (fun y hy => by have := hc_i.1.1 y hy; omega)
      hb_i.1.2.1 hc_i.1.2.1 (by omega) hb_i.2.1 hc_i.2.1 hb_i.2.2 hc_i.2.2
      hW1_mem hW1_max hV1_mem hV1_max hW3 hV3 hWV7 hsBC1
      (fun h => hnot_c1b ⟨W₁, h⟩) (fun h => hnot_c1c ⟨V₁, h⟩) hnot_both_sp1 hkeep with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hfx, ha_eq], hfy, hfz, hxyz, htr⟩

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1.solution_impl
