import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Proof of H3.R1.H2.R1.H3 (4 <= max(c) and 3 in c.erase (max c) in H3.R1.H2)
-- Credit: @pokemonlover1234
--
-- Proves 100% of H3.R1.H2.R1.H3: genus-0 r(a) = 3, a.count 2 = 1, 3 notin a,
-- one-sided leaves with 3 <= b.count 1, 4 <= max(c), and 3 in c.erase (max c).
-- Uses reserved-3 2-edge Helly, tight s=1/s=2 analyses, and B=(w^a,1^3) / D1 / D2 closers.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

/-- Excess above 2: `e2 m = ∑ (x - 2)` over `x ∈ m`. -/
private def e2 (m : Multiset ℕ) : ℕ := (m.map (fun x => x - 2)).sum

private lemma e2_cons (x : ℕ) (m : Multiset ℕ) : e2 (x ::ₘ m) = (x - 2) + e2 m := by
  simp [e2]

private lemma e2_add_two_card {m : Multiset ℕ} (hpos : ∀ x ∈ m, 0 < x) :
    e2 m + 2 * m.card = m.sum + m.count 1 := by
  induction m using Multiset.induction_on with
  | empty => simp [e2]
  | cons a s ih =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self _ _)
    have hs : ∀ x ∈ s, 0 < x := fun x hx => hpos x (Multiset.mem_cons_of_mem hx)
    have h1 := ih hs
    rw [e2_cons, Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons]
    by_cases ha1 : a = 1
    · subst ha1; simp only [↓reduceIte]; omega
    · simp only [if_neg (Ne.symm ha1)]; omega

/-- Exact excess formula for multisets bounded by `3`. -/
private lemma e2_eq_count3 {m : Multiset ℕ} (hle3 : ∀ x ∈ m, x ≤ 3) :
    e2 m = m.count 3 := by
  induction m using Multiset.induction_on with
  | empty => simp [e2]
  | cons a s ih =>
    have ha3 := hle3 a (Multiset.mem_cons_self _ _)
    have hs := ih (fun x hx => hle3 x (Multiset.mem_cons_of_mem hx))
    rw [e2_cons, Multiset.count_cons]
    by_cases h3 : a = 3
    · subst h3; simp only [↓reduceIte]; omega
    · simp only [if_neg (Ne.symm h3)]; omega

/-- Count of parts at least `2` plus count of `1`s equals cardinality for positive multisets. -/
private lemma card_filter_ge2_add_count1 {m : Multiset ℕ} (hpos : ∀ x ∈ m, 0 < x) :
    (m.filter (2 ≤ ·)).card + m.count 1 = m.card := by
  have h1 := Multiset.filter_add_not (2 ≤ ·) m
  have hlt : m.filter (fun x => ¬ 2 ≤ x) = Multiset.replicate (m.count 1) 1 := by
    ext x
    rw [Multiset.count_filter, Multiset.count_replicate]
    by_cases hx1 : x = 1
    · subst hx1; simp
    · simp only [if_neg (Ne.symm hx1)]
      split_ifs with h
      · rfl
      · exact Multiset.count_eq_zero.mpr (fun hm => by have := hpos x hm; omega)
  have hcard := congrArg Multiset.card h1
  rw [hlt, Multiset.card_add, Multiset.card_replicate] at hcard
  exact hcard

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

private lemma dvd_le_of_pos {g x : ℕ} (hx : 0 < x) (hdvd : g ∣ x) : g ≤ x :=
  Nat.le_of_dvd hx hdvd

private lemma multiset_coe_cons_eq {α : Type*} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = a ::ₘ (l : Multiset α) := rfl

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

/-- Decompose a multiset supported on `{1, 2, 3}` into replicates. -/
private lemma multiset_eq_123 {m : Multiset ℕ}
    (hpos : ∀ x ∈ m, 0 < x) (hle3 : ∀ x ∈ m, x ≤ 3) :
    m = Multiset.replicate (m.count 1) 1 + Multiset.replicate (m.count 2) 2 +
      Multiset.replicate (m.count 3) 3 := by
  ext x
  simp only [Multiset.count_add, Multiset.count_replicate]
  by_cases h1 : x = 1
  · subst h1; simp
  · by_cases h2 : x = 2
    · subst h2; simp
    · by_cases h3 : x = 3
      · subst h3; simp
      · simp only [Ne.symm h1, Ne.symm h2, Ne.symm h3, ↓reduceIte, add_zero]
        rw [Multiset.count_eq_zero]
        intro hmem
        have := hpos x hmem; have := hle3 x hmem; omega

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

/-- Kernel-checked builder for `HasEdgeAt`. -/
private lemma mkEdgeAt {d w v : ℕ} (hd : 0 < d) (hw : 0 < w) (hv : 0 < v)
    (u : Fin d)
    (Ly Lz Lx : List (List (Fin d)))
    (fy fz fx : Fin d → Fin d) (paths : Fin d → List Bool)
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
    (hfx : (Lx.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (Lx.map List.length).sum) 1 = a)
    (hfy : (Ly.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (Ly.map List.length).sum) 1 = b)
    (hfz : (Lz.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (Lz.map List.length).sum) 1 = c)
    (hy_cyc : (fy^[w]) u = u)
    (hy_min : ∀ k : Fin w, 0 < k.val → (fy^[k.val]) u ≠ u)
    (hz_cyc : (fz^[v]) u = u)
    (hz_min : ∀ k : Fin v, 0 < k.val → (fz^[k.val]) u ≠ u) :
    HasEdgeAt d a b c w v := by
  let y := formPermProd Ly; let z := formPermProd Lz; let x := formPermProd Lx
  have htr := mkBaseTrans hd x y z fy fz fx paths hfy_val hfz_val hfx_val hx_eq hpaths
  have hoy := mkBaseOrbit y fy hfy_val u w hw hy_cyc hy_min
  have hoz := mkBaseOrbit z fz hfz_val u v hv hz_cyc hz_min
  refine ⟨x, y, z, u, htr.1, htr.2, ?_, ?_, ?_, hoy.1, hoz.1⟩
  · rw [fullCycleType_of_formPermProd x Lx rfl hLx.1 hLx.2.1 hLx.2.2, hfx]
  · rw [fullCycleType_of_formPermProd y Ly rfl hLy.1 hLy.2.1 hLy.2.2, hfy]
  · rw [fullCycleType_of_formPermProd z Lz rfl hLz.1 hLz.2.1 hLz.2.2, hfz]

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

/-- A genus-0 map on `Fin d` with arbitrary face profile `a` and a tracked `(f0, w0)` corner. -/
private def HasFaceAtGen (d f₀ w₀ : ℕ) (a b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w₀ ∧ oL x (y u) = f₀

/-- Kernel-checked builder for `HasFaceAtGen`. -/
private lemma mkFaceAtGen {d f₀ w₀ : ℕ} (hd : 0 < d) (hf : 0 < f₀) (hw : 0 < w₀)
    (u : Fin d)
    (Ly Lz Lx : List (List (Fin d)))
    (fy fz fx : Fin d → Fin d) (paths : Fin d → List Bool)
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
    (hfx : (Lx.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (Lx.map List.length).sum) 1 = a)
    (hfy : (Ly.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (Ly.map List.length).sum) 1 = b)
    (hfz : (Lz.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (Lz.map List.length).sum) 1 = c)
    (hy_cyc : (fy^[w₀]) u = u)
    (hy_min : ∀ k : Fin w₀, 0 < k.val → (fy^[k.val]) u ≠ u)
    (hx_cyc : (fx^[f₀]) (fy u) = fy u)
    (hx_min : ∀ k : Fin f₀, 0 < k.val → (fx^[k.val]) (fy u) ≠ fy u) :
    HasFaceAtGen d f₀ w₀ a b c := by
  let y := formPermProd Ly; let z := formPermProd Lz; let x := formPermProd Lx
  have htr := mkBaseTrans hd x y z fy fz fx paths hfy_val hfz_val hfx_val hx_eq hpaths
  have hoy := mkBaseOrbit y fy hfy_val u w₀ hw hy_cyc hy_min
  have hox := mkBaseOrbit x fx hfx_val (fy u) f₀ hf hx_cyc hx_min
  refine ⟨x, y, z, u, htr.1, htr.2, ?_, ?_, ?_, hoy.1, by rw [hfy_val]; exact hox.1⟩
  · rw [fullCycleType_of_formPermProd x Lx rfl hLx.1 hLx.2.1 hLx.2.2, hfx]
  · rw [fullCycleType_of_formPermProd y Ly rfl hLy.1 hLy.2.1 hLy.2.2, hfy]
  · rw [fullCycleType_of_formPermProd z Lz rfl hLz.1 hLz.2.1 hLz.2.2, hfz]

private lemma hasEdgeAt_cast {d d' : ℕ} (h : d = d') {a b c : Multiset ℕ} {w v : ℕ}
    (ht : HasEdgeAt d a b c w v) : HasEdgeAt d' a b c w v := by
  subst h; exact ht

private lemma hasEdgeAt_symm {d : ℕ} {a b c : Multiset ℕ} {w v : ℕ}
    (ht : HasEdgeAt d a b c w v) : HasEdgeAt d a c b v w := by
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
  exact ⟨x⁻¹, z⁻¹, y⁻¹, u, hxyz', htr',
    by rw [fullCycleType_inv, hfx], by rw [fullCycleType_inv, hfz], by rw [fullCycleType_inv, hfy],
    by rw [oL_inv, hzu], by rw [oL_inv, hyu]⟩

/-- Embed a genus-0 multi-tree with marked edge `(w, v)` directly into `HasEdgeAt`. -/
private lemma hasEdgeAt_of_multiTreeEdgeAt {d : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) :
    HasEdgeAt d ((b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1) b c w v := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩

/-- Composable 2-edge gluing of ANY two `HasEdgeAt` maps (arbitrary face profiles `a₁, a₂`
    and arbitrary genera): merges `(w₁, w₂) ↦ w₁ + w₂` and `(v₁, v₂) ↦ v₁ + v₂`, adds face
    profiles `a₁ + a₂`, and preserves `HasEdgeAt` at the merged `(w₁ + w₂, v₁ + v₂)` edge. -/
private lemma glue_2edge_edgeAt_at {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
    {a₁ a₂ b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasEdgeAt d₁ a₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasEdgeAt d₂ a₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    HasEdgeAt (d₁ + d₂) (a₁ + a₂) ((w₁ + w₂) ::ₘ (b₁' + b₂')) ((v₁ + v₂) ::ₘ (c₁' + c₂'))
      (w₁ + w₂) (v₁ + v₂) := by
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
  have hfx' : fullCycleType x' = a₁ + a₂ := by
    rw [show x' = permSum x₁ x₂ from rfl, permSum_fullCycleType, hfx₁, hfx₂]
  have hny : ¬ (permSum y₁ y₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hnz : ¬ (permSum z₁ z₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr z₁ z₂ u₁ u₂
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hmerge := fullCycleType_mul_swap (permSum y₁ y₂) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyu₂] at hmerge
    have hcancel : fullCycleType y' + ({w₁} + {w₂}) = ((w₁ + w₂) ::ₘ (b₁' + b₂')) + ({w₁} + {w₂}) := by
      calc fullCycleType y' + ({w₁} + {w₂})
          = fullCycleType y' + {w₁, w₂} := rfl
        _ = (w₁ ::ₘ b₁') + (w₂ ::ₘ b₂') + {w₁ + w₂} := hmerge
        _ = ((w₁ + w₂) ::ₘ (b₁' + b₂')) + ({w₁} + {w₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hmerge := fullCycleType_swap_mul (permSum z₁ z₂) hnz
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfz₁, hfz₂, hzu₁, hzu₂] at hmerge
    have hcancel : fullCycleType z' + ({v₁} + {v₂}) = ((v₁ + v₂) ::ₘ (c₁' + c₂')) + ({v₁} + {v₂}) := by
      calc fullCycleType z' + ({v₁} + {v₂})
          = fullCycleType z' + {v₁, v₂} := rfl
        _ = (v₁ ::ₘ c₁') + (v₂ ::ₘ c₂') + {v₁ + v₂} := hmerge
        _ = ((v₁ + v₂) ::ₘ (c₁' + c₂')) + ({v₁} + {v₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hy_e1 : oL y' e₁ = w₁ + w₂ := by
    rw [oL_mul_swap_left (permSum y₁ y₂) hny, permSum_oL_inl, permSum_oL_inr, hyu₁, hyu₂]
  have hz_e1 : oL z' e₁ = v₁ + v₂ := by
    have hconj : z' = permSum z₁ z₂ * swap ((permSum z₁ z₂)⁻¹ e₁) ((permSum z₁ z₂)⁻¹ e₂) := by
      have h1 : τ * permSum z₁ z₂ = permSum z₁ z₂ * ((permSum z₁ z₂)⁻¹ * τ * permSum z₁ z₂) := by group
      rw [show z' = τ * permSum z₁ z₂ from rfl, h1]
      congr 1
      apply Equiv.ext; intro k
      simp only [τ, Perm.mul_apply]
      by_cases h1k : permSum z₁ z₂ k = e₁
      · rw [h1k, swap_apply_left]
        have hk : k = (permSum z₁ z₂)⁻¹ e₁ := by rw [← h1k, perm_inv_apply]
        rw [hk, swap_apply_left]
      · by_cases h2k : permSum z₁ z₂ k = e₂
        · rw [h2k, swap_apply_right]
          have hk : k = (permSum z₁ z₂)⁻¹ e₂ := by rw [← h2k, perm_inv_apply]
          rw [hk, swap_apply_right]
        · rw [swap_apply_of_ne_of_ne h1k h2k, perm_inv_apply]
          have hne1 : k ≠ (permSum z₁ z₂)⁻¹ e₁ := fun h => h1k (by rw [h, perm_apply_inv])
          have hne2 : k ≠ (permSum z₁ z₂)⁻¹ e₂ := fun h => h2k (by rw [h, perm_apply_inv])
          rw [swap_apply_of_ne_of_ne hne1 hne2]
    have hsc1 : (permSum z₁ z₂).SameCycle e₁ ((permSum z₁ z₂)⁻¹ e₁) := ⟨-1, rfl⟩
    have hsc2 : (permSum z₁ z₂).SameCycle e₂ ((permSum z₁ z₂)⁻¹ e₂) := ⟨-1, rfl⟩
    have hnz_inv : ¬ (permSum z₁ z₂).SameCycle ((permSum z₁ z₂)⁻¹ e₁) ((permSum z₁ z₂)⁻¹ e₂) :=
      fun h => hnz ((hsc1.trans h).trans hsc2.symm)
    have hsc_z' : z'.SameCycle ((permSum z₁ z₂)⁻¹ e₁) e₁ := by
      have h1 : z' ((permSum z₁ z₂)⁻¹ e₁) = e₂ := by
        rw [hconj, Perm.mul_apply, swap_apply_left, perm_apply_inv]
      have h2 : z'.SameCycle ((permSum z₁ z₂)⁻¹ e₁) ((permSum z₁ z₂)⁻¹ e₂) := by
        rw [hconj]
        exact (sameCycle_mul_swap (permSum z₁ z₂) hnz_inv ((permSum z₁ z₂)⁻¹ e₂)).mpr
          (Or.inr (SameCycle.refl _ _))
      have h3 : z' ((permSum z₁ z₂)⁻¹ e₂) = e₁ := by
        rw [hconj, Perm.mul_apply, swap_apply_right, perm_apply_inv]
      exact h2.trans ⟨1, by simpa using h3⟩
    rw [← oL_of_sameCycle hsc_z', hconj, oL_mul_swap_left (permSum z₁ z₂) hnz_inv,
      ← oL_of_sameCycle hsc1, ← oL_of_sameCycle hsc2, permSum_oL_inl, permSum_oL_inr, hzu₁, hzu₂]
  exact ⟨x', y', z', e₁, hxyz', htr', hfx', hfy', hfz', hy_e1, hz_e1⟩

/-- Edge-preserving 2-edge gluing of a `HasEdgeAt` map onto a `HasMultiTreeEdgeAt`. -/
private lemma glue_2edge_gen_at {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
    {a₁ b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasEdgeAt d₁ a₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    HasEdgeAt (d₁ + d₂)
      (a₁ + ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1))
      ((w₁ + w₂) ::ₘ (b₁' + b₂')) ((v₁ + v₂) ::ₘ (c₁' + c₂')) (w₁ + w₂) (v₁ + v₂) := by
  have h2 := hasEdgeAt_of_multiTreeEdgeAt ht₂
  have hc : (w₂ ::ₘ b₂').card + (v₂ ::ₘ c₂').card - 1 = b₂'.card + c₂'.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hc] at h2
  exact glue_2edge_edgeAt_at ht₁ h2

private lemma hasFaceAtGen_cast {d d' f₀ w₀ : ℕ} (h : d = d') {a b c : Multiset ℕ}
    (ht : HasFaceAtGen d f₀ w₀ a b c) : HasFaceAtGen d' f₀ w₀ a b c := by
  subst h; exact ht

/-- Composable 1-vertex gluing of ANY two `HasFaceAtGen` maps (arbitrary face profiles and
    arbitrary genera): merges corners `(f₁, w₁)` and `(f₂, w₂)` into `(f₁ + f₂, w₁ + w₂)`,
    retaining `HasFaceAtGen` at the merged corner so further gluings can iterate. -/
private lemma glue_faceAtGen_faceAtGen {d₁ d₂ f₁ f₂ w₁ w₂ : ℕ}
    {a₁_rem a₂_rem b₁_rem b₂_rem c₁ c₂ : Multiset ℕ}
    (h1 : HasFaceAtGen d₁ f₁ w₁ (f₁ ::ₘ a₁_rem) (w₁ ::ₘ b₁_rem) c₁)
    (h2 : HasFaceAtGen d₂ f₂ w₂ (f₂ ::ₘ a₂_rem) (w₂ ::ₘ b₂_rem) c₂) :
    HasFaceAtGen (d₁ + d₂) (f₁ + f₂) (w₁ + w₂)
      ((f₁ + f₂) ::ₘ (a₁_rem + a₂_rem))
      ((w₁ + w₂) ::ₘ (b₁_rem + b₂_rem))
      (c₁ + c₂) := by
  rcases h1 with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hxu₁⟩
  rcases h2 with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hxu₂⟩
  let i₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  let i₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂)
  let j₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl (y₁ u₁))
  let j₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr (y₂ u₂))
  let x' := permSum x₁ x₂ * swap j₁ j₂
  let y' := permSum y₁ y₂ * swap i₁ i₂
  let z' := permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := permSum_glue_alg hxyz₁ hxyz₂ u₁ u₂
  have htr' : Transitive x' y' z' := permSum_glue_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hnot_y : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hnot_x : ¬ (permSum x₁ x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x₁ x₂ (y₁ u₁) (y₂ u₂)
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (b₁_rem + b₂_rem) := by
    have h := fullCycleType_mul_swap (permSum y₁ y₂) hnot_y
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyu₂] at h
    have h2 : fullCycleType y' + ({w₁} + {w₂}) =
        ((w₁ + w₂) ::ₘ (b₁_rem + b₂_rem)) + ({w₁} + {w₂}) := by
      calc fullCycleType y' + ({w₁} + {w₂})
          = fullCycleType y' + {w₁, w₂} := rfl
        _ = (w₁ ::ₘ b₁_rem) + (w₂ ::ₘ b₂_rem) + {w₁ + w₂} := h
        _ = ((w₁ + w₂) ::ₘ (b₁_rem + b₂_rem)) + ({w₁} + {w₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz' : fullCycleType z' = c₁ + c₂ := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_fullCycleType, hfz₁, hfz₂]
  have hfx' : fullCycleType x' = (f₁ + f₂) ::ₘ (a₁_rem + a₂_rem) := by
    have h := fullCycleType_mul_swap (permSum x₁ x₂) hnot_x
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx₁, hfx₂, hxu₁, hxu₂] at h
    have h2 : fullCycleType x' + ({f₁} + {f₂}) =
        ((f₁ + f₂) ::ₘ (a₁_rem + a₂_rem)) + ({f₁} + {f₂}) := by
      calc fullCycleType x' + ({f₁} + {f₂})
          = fullCycleType x' + {f₁, f₂} := rfl
        _ = (f₁ ::ₘ a₁_rem) + (f₂ ::ₘ a₂_rem) + {f₁ + f₂} := h
        _ = ((f₁ + f₂) ::ₘ (a₁_rem + a₂_rem)) + ({f₁} + {f₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  -- Tracked corner at `i₂`: `y' i₂ = permSum y₁ y₂ i₁ = j₁`, so `oL y' i₂ = w₁ + w₂` and `oL x' (y' i₂) = f₁ + f₂`.
  have hy'_i2 : y' i₂ = j₁ := by
    simp only [y', Perm.mul_apply, swap_apply_right, i₁, j₁, permSum_inl]
  have hsc_y' : y'.SameCycle i₁ i₂ :=
    (sameCycle_mul_swap (permSum y₁ y₂) hnot_y i₂).mpr (Or.inr (SameCycle.refl _ _))
  have hoL_y' : oL y' i₂ = w₁ + w₂ := by
    rw [← oL_of_sameCycle hsc_y', oL_mul_swap_left (permSum y₁ y₂) hnot_y,
      permSum_oL_inl, permSum_oL_inr, hyu₁, hyu₂]
  have hoL_x' : oL x' (y' i₂) = f₁ + f₂ := by
    rw [hy'_i2, oL_mul_swap_left (permSum x₁ x₂) hnot_x,
      permSum_oL_inl, permSum_oL_inr, hxu₁, hxu₂]
  exact ⟨x', y', z', i₂, hxyz', htr', hfx', hfy', hfz', hoL_y', hoL_x'⟩

/-- Corner-preserving 1-vertex gluing of `HasFaceAtGen` onto `HasMultiTree`. -/
private lemma glue_faceAtGen_multiTree_at {d₁ d₂ f₀ w₀ w₂ k₂ : ℕ}
    {a₁_rem b₁_rem b₂_rem c₁ c₂ : Multiset ℕ}
    (hk₂ : b₂_rem.card + 1 + c₂.card - 1 = k₂)
    (h1 : HasFaceAtGen d₁ f₀ w₀ (f₀ ::ₘ a₁_rem) (w₀ ::ₘ b₁_rem) c₁)
    (h2 : HasMultiTree d₂ (w₂ ::ₘ b₂_rem) c₂) :
    HasFaceAtGen (d₁ + d₂) (f₀ + k₂) (w₀ + w₂)
      ((f₀ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1))
      ((w₀ + w₂) ::ₘ (b₁_rem + b₂_rem))
      (c₁ + c₂) := by
  rcases h2 with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, hyf₂, _⟩
  have hk2_eq : (w₂ ::ₘ b₂_rem).card + c₂.card - 1 = k₂ := by simpa using hk₂
  rw [hk2_eq] at hgoL₂ hfx₂
  have hw2_mem : w₂ ∈ fullCycleType y₂ := by rw [hfy₂]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hw2_mem with ⟨v₂0, hv₂0⟩
  rcases hyf₂ v₂0 with ⟨v₂, hyv₂_sc, hxv₂_sc⟩
  have hyv₂ : oL y₂ v₂ = w₂ := by rw [← oL_of_sameCycle hyv₂_sc, hv₂0]
  have hxv₂ : oL x₂ (y₂ v₂) = k₂ := by rw [← oL_of_sameCycle hxv₂_sc, hgoL₂]
  have h2_face : HasFaceAtGen d₂ k₂ w₂ (k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1) (w₂ ::ₘ b₂_rem) c₂ :=
    ⟨x₂, y₂, z₂, v₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyv₂, hxv₂⟩
  exact glue_faceAtGen_faceAtGen h1 h2_face

private def HasMultiTreeDigonAt (d : ℕ) (b c : Multiset ℕ) (w : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    oL x g = b.card + c.card - 1 ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL x (y u) = 1 ∧
    (∀ v : Fin d, ∃ e : Fin d, y.SameCycle v e ∧ x.SameCycle g (y e)) ∧
    (∀ v : Fin d, ∃ e : Fin d, z.SameCycle v e ∧ x.SameCycle g (y e))

private lemma digonAt_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ} {w : ℕ}
    (ht : HasMultiTreeDigonAt d b c w) : HasMultiTreeDigonAt d' b c w := by
  subst h; exact ht

private lemma multiTree_inflate_digonAt {d g w0 : ℕ} {b c : Multiset ℕ}
    (_hd : 1 ≤ d) (hg2 : 2 ≤ g) (hw0 : w0 ∈ b)
    (ht : HasMultiTree d b c) :
    HasMultiTreeDigonAt (d * g) (b.map (g * ·)) (c.map (g * ·)) (g * w0) := by
  have hg : 1 ≤ g := by omega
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
      have heq : (⟨g - 1 - (g - 1 - k.val), by omega⟩ : Fin g) = k :=
        Fin.ext (by change g - 1 - (g - 1 - k.val) = k.val; omega)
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
      exact ⟨q, congrArg Prod.fst hm⟩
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
      exact (hsc_congr P u (φ.symm a)).mp (by simpa using ha)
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
  have hmem_w0 : w0 ∈ fullCycleType y := by rw [hfy]; exact hw0
  rcases exists_mem_oL_of_mem_fullCycleType hmem_w0 with ⟨e0, he0⟩
  have hYu : oL Y (φ (e0, z0)) = g * w0 := by
    rw [show Y = Φ Yp from rfl, hoL_congr, hoL_Y, he0]
  have hzu : oL X (Y (φ (e0, z0))) = 1 := by
    have hlt1 : z0.val + 1 < g := by change 0 + 1 < g; omega
    have hY_eq : Y (φ (e0, z0)) = φ (e0, ⟨1, hlt1⟩) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : z0.val + 1 < g then (e0, ⟨z0.val + 1, h⟩) else (y e0, z0)) = _
      rw [dif_pos hlt1]
    rw [hY_eq, show X = Φ Xp from rfl, hoL_congr]
    exact hoL_Xk e0 ⟨1, hlt1⟩ (fun h => by have := congrArg Fin.val h; change 1 = 0 at this; omega)
  refine ⟨X, Y, Z, φ (gf, z0), φ (e0, z0), hXYZ', htr', ?_, ?_, ?_, ?_, hYu, hzu, ?_, ?_⟩
  · rw [hcard_map, show X = Φ Xp from rfl, hoL_congr, hoL_X0, hgoL]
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

private lemma multiTree_opA_iter_digonAt (r : ℕ) :
    ∀ {d k s1 s2 : ℕ} {b c : Multiset ℕ},
    k ≤ d →
    (∃ (x y z : Perm (Fin d)) (g u u0 : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d - k) 1 ∧
      fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2 ∧
      oL y u0 = s1 ∧ oL x (y u0) = 1 ∧ y.SameCycle u u0 ∧
      (∀ v : Fin d, ∃ w : Fin d, y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin d, ∃ w : Fin d, z.SameCycle v w ∧ x.SameCycle g (y w))) →
    ∃ (x y z : Perm (Fin (d + r))) (g u u0 : Fin (d + r)),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d + r - k) 1 ∧
      fullCycleType y = (s1 + r) ::ₘ b ∧ fullCycleType z = (s2 + r) ::ₘ c ∧
      oL y u = s1 + r ∧ oL z u = s2 + r ∧
      oL y u0 = s1 + r ∧ oL x (y u0) = 1 ∧ y.SameCycle u u0 ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), z.SameCycle v w ∧ x.SameCycle g (y w)) := by
  induction r with
  | zero =>
    intro d k s1 s2 b c _ h; simpa using h
  | succ r ih =>
    intro d k s1 s2 b c hk h
    rcases ih hk h with ⟨x, y, z, g, u, u0, hxyz, htr, hgoL, hfx, hfy, hfz, hyu, hzu, hyu0, hxu0,
      hyuu0, hyf, hzf⟩
    rcases lift_opA hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, hy_sc, _, hz_sc⟩
    let t := swap u.succ (0 : Fin (d + r + 1))
    let x1 := t * ext0 x * t
    let y1 := t * ext0 y
    let z1 := ext0 z * t
    let g1 := t g.succ
    have hsc_x1 : ∀ a b : Fin (d + r + 1), x1.SameCycle a b ↔ (ext0 x).SameCycle (t a) (t b) := by
      intro a b
      have hconj : x1 = t * ext0 x * t⁻¹ := by simp [x1, t]
      rw [hconj]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply] at hn
        have h2 := congrArg t hn
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti] at h2; simpa [t] using h2
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply]
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti, hn]; simp [t]
    have hoL_x1 : ∀ a : Fin (d + r), oL x1 (t a.succ) = oL x a := by
      intro a
      have hcard : (orbSet x1 (t a.succ)).card = (orbSet (ext0 x) a.succ).card := by
        refine Finset.card_bij (fun v _ => t v) ?_ ?_ ?_
        · intro v hv; rw [mem_orbSet] at hv ⊢; rw [hsc_x1] at hv; simpa [t] using hv
        · intro v1 _ v2 _ hv; exact t.injective hv
        · intro v hv; rw [mem_orbSet] at hv
          refine ⟨t v, ?_, by simp [t]⟩
          rw [mem_orbSet, hsc_x1]; simpa [t] using hv
      rw [oL, hcard, ← oL, ext0_oL_succ]
    have hfx1' : fullCycleType x1 = k ::ₘ Multiset.replicate (d + (r + 1) - k) 1 := by
      rw [hfx1, hfx]
      have hrep : Multiset.replicate (d + r - k) 1 + {1} = Multiset.replicate (d + (r + 1) - k) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [Multiset.cons_add, hrep]
    have hfy1' : fullCycleType y1 = (s1 + (r + 1)) ::ₘ b := by
      rw [hfy, hyu] at hfy1
      have h2 : fullCycleType y1 + {s1 + r} = ((s1 + (r + 1)) ::ₘ b) + {s1 + r} := by
        rw [hfy1, show s1 + r + 1 = s1 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h2
    have hfz1' : fullCycleType z1 = (s2 + (r + 1)) ::ₘ c := by
      rw [hfz, hzu] at hfz1
      have h2 : fullCycleType z1 + {s2 + r} = ((s2 + (r + 1)) ::ₘ c) + {s2 + r} := by
        rw [hfz1, show s2 + r + 1 = s2 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h2
    have hy_face_lift : ∀ e : Fin (d + r), x.SameCycle g (y e) → x1.SameCycle g1 (y1 e.succ) := by
      intro e he
      rw [hsc_x1]
      have h1 : t g1 = g.succ := by simp [g1, t]
      have h2 : t (y1 e.succ) = (y e).succ := by simp [y1, t, ext0_succ]
      rw [h1, h2, ext0_sameCycle_iff]; exact he
    have h0_y : y1.SameCycle 0 u.succ := ⟨1, by simp [y1, t, ext0_zero]⟩
    have h0_z : z1.SameCycle u.succ 0 := ⟨1, by simp [z1, t, ext0_zero]⟩
    have hx_u0_oL : oL x1 (y1 u0.succ) = 1 := by
      have hy1_eq : y1 u0.succ = t (y u0).succ := by simp [y1, ext0_succ]
      rw [hy1_eq, hoL_x1, hxu0]
    refine ⟨x1, y1, z1, g1, u.succ, u0.succ, hxyz1, htr1, by rw [hoL_x1, hgoL], hfx1', hfy1', hfz1',
      by rw [(hy_sc u (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_sc u (SameCycle.refl _ _)).1, hzu]; omega,
      by rw [(hy_sc u0 hyuu0).1, hyu0]; omega,
      hx_u0_oL, (sameCycle_swap_zero_mul_iff y u u u0).mpr hyuu0, ?_, ?_⟩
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

private lemma multiTree_attach_white_creates_digon {d w y0 : ℕ} {b c : Multiset ℕ}
    (hw : 2 ≤ w) (hwy : w < y0) (hk_le : b.card + c.card ≤ d)
    (ht : HasMultiTree d b ((y0 - w) ::ₘ c)) :
    HasMultiTreeDigonAt (d + w) (w ::ₘ b) (y0 ::ₘ c) w := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hmem : y0 - w ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hmem with ⟨u0, hu0⟩
  rcases hzf u0 with ⟨u, hu_sc, hu_face⟩
  have hu_oL : oL z u = y0 - w := by rw [← oL_of_sameCycle hu_sc, hu0]
  have hxu_oL : oL x (y u) = b.card + ((y0 - w) ::ₘ c).card - 1 := by
    rw [← oL_of_sameCycle hu_face, hgoL]
  rcases lift_opB hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, _, _, _, _⟩
  let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y1 := ext0 y
  let z1 := swap u.succ (0 : Fin (d + 1)) * ext0 z
  let g1 : Fin (d + 1) := g.succ
  have hL : b.card + ((y0 - w) ::ₘ c).card - 1 = b.card + c.card := by simp
  rw [hL] at hfx hgoL hxu_oL
  have hg1_oL : oL x1 g1 = b.card + c.card + 1 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    rw [oL_of_sameCycle hsc_gu, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y u)),
      ext0_oL_succ, ext0_oL_zero, hxu_oL]
  have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 := by
    rw [hfx, hxu_oL] at hfx1
    have hsub : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
    have h2 : fullCycleType x1 + {b.card + c.card} =
        ((b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
      rw [hfx1, hsub]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy1' : fullCycleType y1 = 1 ::ₘ b := by
    rw [hfy1, hfy, add_comm, Multiset.singleton_add]
  have hfz1' : fullCycleType z1 = (y0 - w + 1) ::ₘ c := by
    rw [hfz, hu_oL] at hfz1
    have h2 : fullCycleType z1 + {y0 - w} = ((y0 - w + 1) ::ₘ c) + {y0 - w} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hz0' : oL z1 0 = y0 - w + 1 := by rw [hz0, hu_oL]
  have hx1_g0 : x1.SameCycle g1 0 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    exact hsc_gu.trans ⟨1, by simp [x1, ext0_zero]⟩
  have hyf1 : ∀ v : Fin (d + 1), ∃ e : Fin (d + 1), y1.SameCycle v e ∧ x1.SameCycle g1 (y1 e) := by
    intro v
    refine Fin.cases ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩ (fun e => ?_) v
    rcases hyf e with ⟨w0, hw1, hw2⟩
    exact ⟨w0.succ, (ext0_sameCycle_iff y e w0).mpr hw1,
      by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w0)).mpr hw2⟩
  have hzf1 : ∀ v : Fin (d + 1), ∃ e : Fin (d + 1), z1.SameCycle v e ∧ x1.SameCycle g1 (y1 e) := by
    intro v
    refine Fin.cases ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩ (fun e => ?_) v
    rcases hzf e with ⟨w0, hw1, hw2⟩
    exact ⟨w0.succ, (sameCycle_swap_zero_mul_iff z u e w0).mpr hw1,
      by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w0)).mpr hw2⟩
  -- Now apply FIRST lift_opA at 0 (creates the digon at y2 0 = (0 : Fin (d + 1)).succ!)
  rcases lift_opA hxyz1 htr1 (0 : Fin (d + 1)) with
    ⟨hxyz2, htr2, hfx2, hfy2, hfz2, _, hy2_sc, _, hz2_sc⟩
  let t2 := swap (0 : Fin (d + 1)).succ (0 : Fin (d + 1 + 1))
  let x2 := t2 * ext0 x1 * t2
  let y2 := t2 * ext0 y1
  let z2 := ext0 z1 * t2
  let g2 := t2 g1.succ
  have hsc_x2 : ∀ a b : Fin (d + 1 + 1), x2.SameCycle a b ↔ (ext0 x1).SameCycle (t2 a) (t2 b) := by
    intro a b
    have hconj : x2 = t2 * ext0 x1 * t2⁻¹ := by simp [x2, t2]
    rw [hconj]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h1 : (t2 * ext0 x1 * t2⁻¹) ^ n = t2 * (ext0 x1) ^ n * t2⁻¹ := conj_zpow
      rw [h1, Perm.mul_apply, Perm.mul_apply] at hn
      have h2 := congrArg t2 hn
      have hti : t2⁻¹ a = t2 a := by simp [t2]
      rw [hti] at h2; simpa [t2] using h2
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h1 : (t2 * ext0 x1 * t2⁻¹) ^ n = t2 * (ext0 x1) ^ n * t2⁻¹ := conj_zpow
      rw [h1, Perm.mul_apply, Perm.mul_apply]
      have hti : t2⁻¹ a = t2 a := by simp [t2]
      rw [hti, hn]; simp [t2]
  have hoL_x2 : ∀ a : Fin (d + 1), oL x2 (t2 a.succ) = oL x1 a := by
    intro a
    have hcard : (orbSet x2 (t2 a.succ)).card = (orbSet (ext0 x1) a.succ).card := by
      refine Finset.card_bij (fun v _ => t2 v) ?_ ?_ ?_
      · intro v hv; rw [mem_orbSet] at hv ⊢; rw [hsc_x2] at hv; simpa [t2] using hv
      · intro v1 _ v2 _ hv; exact t2.injective hv
      · intro v hv; rw [mem_orbSet] at hv
        refine ⟨t2 v, ?_, by simp [t2]⟩
        rw [mem_orbSet, hsc_x2]; simpa [t2] using hv
    rw [oL, hcard, ← oL, ext0_oL_succ]
  have hx2_fix_y20 : oL x2 (y2 0) = 1 := by
    have hy20_eq : y2 0 = (0 : Fin (d + 1)).succ := by simp [y2, t2, ext0_zero]
    rw [hy20_eq]
    exact (oL_eq_one_iff x2 _).mpr (by simp [x2, t2, ext0_zero])
  have hfx2' : fullCycleType x2 =
      (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 + 1 - (b.card + c.card + 1)) 1 := by
    rw [hfx2, hfx1']
    have hrep : Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 + {1} =
        Multiset.replicate (d + 1 + 1 - (b.card + c.card + 1)) 1 := by
      rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
    rw [Multiset.cons_add, hrep]
  have hfy2' : fullCycleType y2 = 2 ::ₘ b := by
    rw [hfy1', hy0] at hfy2
    have h2 : fullCycleType y2 + {1} = (2 ::ₘ b) + {1} := by
      rw [hfy2]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz2' : fullCycleType z2 = (y0 - w + 2) ::ₘ c := by
    rw [hfz1', hz0'] at hfz2
    have h2 : fullCycleType z2 + {y0 - w + 1} = ((y0 - w + 2) ::ₘ c) + {y0 - w + 1} := by
      rw [hfz2, show y0 - w + 1 + 1 = y0 - w + 2 by omega]
      simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have h0_y2 : y2.SameCycle 0 (0 : Fin (d + 1)).succ := ⟨1, by simp [y2, t2, ext0_zero]⟩
  have h0_z2 : z2.SameCycle (0 : Fin (d + 1)).succ 0 := ⟨1, by simp [z2, t2, ext0_zero]⟩
  have hy2_0' : oL y2 0 = 2 := by
    rw [oL_of_sameCycle h0_y2, (hy2_sc 0 (SameCycle.refl _ _)).1, hy0]
  have hz2_0' : oL z2 0 = y0 - w + 2 := by
    rw [← oL_of_sameCycle h0_z2, (hz2_sc 0 (SameCycle.refl _ _)).1, hz0']
  have hy2_face_lift : ∀ e : Fin (d + 1), x1.SameCycle g1 (y1 e) → x2.SameCycle g2 (y2 e.succ) := by
    intro e he
    rw [hsc_x2]
    have h1 : t2 g2 = g1.succ := by simp [g2, t2]
    have h2 : t2 (y2 e.succ) = (y1 e).succ := by simp [y2, t2, ext0_succ]
    rw [h1, h2, ext0_sameCycle_iff]; exact he
  have hyf2 : ∀ v : Fin (d + 1 + 1), ∃ e : Fin (d + 1 + 1), y2.SameCycle v e ∧ x2.SameCycle g2 (y2 e) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · rcases hyf1 0 with ⟨w0, hw1, hw2⟩
      exact ⟨w0.succ, h0_y2.trans ((sameCycle_swap_zero_mul_iff y1 0 0 w0).mpr hw1), hy2_face_lift w0 hw2⟩
    · rcases hyf1 e with ⟨w0, hw1, hw2⟩
      exact ⟨w0.succ, (sameCycle_swap_zero_mul_iff y1 0 e w0).mpr hw1, hy2_face_lift w0 hw2⟩
  have hzf2 : ∀ v : Fin (d + 1 + 1), ∃ e : Fin (d + 1 + 1), z2.SameCycle v e ∧ x2.SameCycle g2 (y2 e) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · rcases hzf1 0 with ⟨w0, hw1, hw2⟩
      exact ⟨w0.succ, h0_z2.symm.trans ((sameCycle_mul_swap_zero_iff z1 0 0 w0).mpr hw1), hy2_face_lift w0 hw2⟩
    · rcases hzf1 e with ⟨w0, hw1, hw2⟩
      exact ⟨w0.succ, (sameCycle_mul_swap_zero_iff z1 0 e w0).mpr hw1, hy2_face_lift w0 hw2⟩
  rcases multiTree_opA_iter_digonAt (w - 2) (by omega : b.card + c.card + 1 ≤ d + 1 + 1)
    ⟨x2, y2, z2, g2, 0, 0, hxyz2, htr2, by rw [hoL_x2, hg1_oL], hfx2', hfy2', hfz2',
      hy2_0', hz2_0', hy2_0', hx2_fix_y20, SameCycle.refl _ _, hyf2, hzf2⟩ with
    ⟨xf, yf, zf, gf, _, uf, hxyzf, htrf, hgfoL, hfxf, hfyf, hfzf, _, _, hyuf, hxuf, _, hyff, hzff⟩
  have hdim : d + 1 + 1 + (w - 2) = d + w := by omega
  have hcard : (w ::ₘ b).card + (y0 ::ₘ c).card - 1 = b.card + c.card + 1 := by
    simp only [Multiset.card_cons]; omega
  have hw_eq : 2 + (w - 2) = w := by omega
  have hy0_eq : y0 - w + 2 + (w - 2) = y0 := by omega
  rw [hw_eq] at hfyf hyuf
  rw [hy0_eq] at hfzf
  rw [← hcard] at hgfoL hfxf
  exact digonAt_cast hdim ⟨xf, yf, zf, gf, uf, hxyzf, htrf, hgfoL, hfxf, hfyf, hfzf, hyuf, hxuf, hyff, hzff⟩

private lemma multiTree_opA_iter_other_digon (r : ℕ) :
    ∀ {d k s1 s2 w : ℕ} {b c : Multiset ℕ},
    k ≤ d →
    (∃ (x y z : Perm (Fin d)) (g u u0 : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d - k) 1 ∧
      fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2 ∧
      oL y u0 = w ∧ oL x (y u0) = 1 ∧ ¬ y.SameCycle u u0 ∧
      (∀ v : Fin d, ∃ e : Fin d, y.SameCycle v e ∧ x.SameCycle g (y e)) ∧
      (∀ v : Fin d, ∃ e : Fin d, z.SameCycle v e ∧ x.SameCycle g (y e))) →
    ∃ (x y z : Perm (Fin (d + r))) (g u u0 : Fin (d + r)),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d + r - k) 1 ∧
      fullCycleType y = (s1 + r) ::ₘ b ∧ fullCycleType z = (s2 + r) ::ₘ c ∧
      oL y u = s1 + r ∧ oL z u = s2 + r ∧
      oL y u0 = w ∧ oL x (y u0) = 1 ∧ ¬ y.SameCycle u u0 ∧
      (∀ v : Fin (d + r), ∃ e : Fin (d + r), y.SameCycle v e ∧ x.SameCycle g (y e)) ∧
      (∀ v : Fin (d + r), ∃ e : Fin (d + r), z.SameCycle v e ∧ x.SameCycle g (y e)) := by
  induction r with
  | zero =>
    intro d k s1 s2 w b c _ h; simpa using h
  | succ r ih =>
    intro d k s1 s2 w b c hk h
    rcases ih hk h with ⟨x, y, z, g, u, u0, hxyz, htr, hgoL, hfx, hfy, hfz, hyu, hzu, hyu0, hxu0,
      hne_sc, hyf, hzf⟩
    rcases lift_opA hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy_other1, hy_sc, _, hz_sc⟩
    let t := swap u.succ (0 : Fin (d + r + 1))
    let x1 := t * ext0 x * t
    let y1 := t * ext0 y
    let z1 := ext0 z * t
    let g1 := t g.succ
    have hsc_x1 : ∀ a b : Fin (d + r + 1), x1.SameCycle a b ↔ (ext0 x).SameCycle (t a) (t b) := by
      intro a b
      have hconj : x1 = t * ext0 x * t⁻¹ := by simp [x1, t]
      rw [hconj]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply] at hn
        have h2 := congrArg t hn
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti] at h2; simpa [t] using h2
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply]
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti, hn]; simp [t]
    have hoL_x1 : ∀ a : Fin (d + r), oL x1 (t a.succ) = oL x a := by
      intro a
      have hcard : (orbSet x1 (t a.succ)).card = (orbSet (ext0 x) a.succ).card := by
        refine Finset.card_bij (fun v _ => t v) ?_ ?_ ?_
        · intro v hv; rw [mem_orbSet] at hv ⊢; rw [hsc_x1] at hv; simpa [t] using hv
        · intro v1 _ v2 _ hv; exact t.injective hv
        · intro v hv; rw [mem_orbSet] at hv
          refine ⟨t v, ?_, by simp [t]⟩
          rw [mem_orbSet, hsc_x1]; simpa [t] using hv
      rw [oL, hcard, ← oL, ext0_oL_succ]
    have hfx1' : fullCycleType x1 = k ::ₘ Multiset.replicate (d + (r + 1) - k) 1 := by
      rw [hfx1, hfx]
      have hrep : Multiset.replicate (d + r - k) 1 + {1} = Multiset.replicate (d + (r + 1) - k) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [Multiset.cons_add, hrep]
    have hfy1' : fullCycleType y1 = (s1 + (r + 1)) ::ₘ b := by
      rw [hfy, hyu] at hfy1
      have h2 : fullCycleType y1 + {s1 + r} = ((s1 + (r + 1)) ::ₘ b) + {s1 + r} := by
        rw [hfy1, show s1 + r + 1 = s1 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h2
    have hfz1' : fullCycleType z1 = (s2 + (r + 1)) ::ₘ c := by
      rw [hfz, hzu] at hfz1
      have h2 : fullCycleType z1 + {s2 + r} = ((s2 + (r + 1)) ::ₘ c) + {s2 + r} := by
        rw [hfz1, show s2 + r + 1 = s2 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h2
    have hy_face_lift : ∀ e : Fin (d + r), x.SameCycle g (y e) → x1.SameCycle g1 (y1 e.succ) := by
      intro e he
      rw [hsc_x1]
      have h1 : t g1 = g.succ := by simp [g1, t]
      have h2 : t (y1 e.succ) = (y e).succ := by simp [y1, t, ext0_succ]
      rw [h1, h2, ext0_sameCycle_iff]; exact he
    have h0_y : y1.SameCycle 0 u.succ := ⟨1, by simp [y1, t, ext0_zero]⟩
    have h0_z : z1.SameCycle u.succ 0 := ⟨1, by simp [z1, t, ext0_zero]⟩
    have hx_u0_oL : oL x1 (y1 u0.succ) = 1 := by
      have hy1_eq : y1 u0.succ = t (y u0).succ := by simp [y1, ext0_succ]
      rw [hy1_eq, hoL_x1, hxu0]
    refine ⟨x1, y1, z1, g1, u.succ, u0.succ, hxyz1, htr1, by rw [hoL_x1, hgoL], hfx1', hfy1', hfz1',
      by rw [(hy_sc u (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_sc u (SameCycle.refl _ _)).1, hzu]; omega,
      by rw [(hy_other1 u0 hne_sc).1, hyu0], hx_u0_oL, (hy_other1 u0 hne_sc).2, ?_, ?_⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hyf u with ⟨e0, he1, he2⟩
        exact ⟨e0.succ, h0_y.trans ((sameCycle_swap_zero_mul_iff y u u e0).mpr he1), hy_face_lift e0 he2⟩
      · rcases hyf e with ⟨e0, he1, he2⟩
        exact ⟨e0.succ, (sameCycle_swap_zero_mul_iff y u e e0).mpr he1, hy_face_lift e0 he2⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hzf u with ⟨e0, he1, he2⟩
        exact ⟨e0.succ, h0_z.symm.trans ((sameCycle_mul_swap_zero_iff z u u e0).mpr he1), hy_face_lift e0 he2⟩
      · rcases hzf e with ⟨e0, he1, he2⟩
        exact ⟨e0.succ, (sameCycle_mul_swap_zero_iff z u e e0).mpr he1, hy_face_lift e0 he2⟩

private lemma digonAt_preserve_attach_white {d m y0 w : ℕ} {b c : Multiset ℕ}
    (hm : 1 ≤ m) (hmy : m < y0) (hL2 : 2 ≤ b.card + c.card) (hk_le : b.card + c.card ≤ d)
    (ht : HasMultiTreeDigonAt d b ((y0 - m) ::ₘ c) w) :
    HasMultiTreeDigonAt (d + m) (m ::ₘ b) (y0 ::ₘ c) w := by
  rcases ht with ⟨x, y, z, g, ud, hxyz, htr, hgoL, hfx, hfy, hfz, hyud, hxud, hyf, hzf⟩
  have hL : b.card + ((y0 - m) ::ₘ c).card - 1 = b.card + c.card := by simp
  rw [hL] at hfx hgoL
  have hmem : y0 - m ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hmem with ⟨u0, hu0⟩
  rcases hzf u0 with ⟨u, hu_sc, hu_face⟩
  have hu_oL : oL z u = y0 - m := by rw [← oL_of_sameCycle hu_sc, hu0]
  have hxu_oL : oL x (y u) = b.card + c.card := by rw [← oL_of_sameCycle hu_face, hgoL]
  rcases lift_opB hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, _, _, _, hy_sc1⟩
  let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y1 := ext0 y
  let z1 := swap u.succ (0 : Fin (d + 1)) * ext0 z
  let g1 : Fin (d + 1) := g.succ
  have hg1_oL : oL x1 g1 = b.card + c.card + 1 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    rw [oL_of_sameCycle hsc_gu, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y u)),
      ext0_oL_succ, ext0_oL_zero, hxu_oL]
  have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 := by
    rw [hfx, hxu_oL] at hfx1
    have hsub : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
    have h2 : fullCycleType x1 + {b.card + c.card} =
        ((b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
      rw [hfx1, hsub]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy1' : fullCycleType y1 = 1 ::ₘ b := by
    rw [hfy1, hfy, add_comm, Multiset.singleton_add]
  have hfz1' : fullCycleType z1 = (y0 - m + 1) ::ₘ c := by
    rw [hfz, hu_oL] at hfz1
    have h2 : fullCycleType z1 + {y0 - m} = ((y0 - m + 1) ::ₘ c) + {y0 - m} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hz0' : oL z1 0 = y0 - m + 1 := by rw [hz0, hu_oL]
  have hx1_g0 : x1.SameCycle g1 0 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    exact hsc_gu.trans ⟨1, by simp [x1, ext0_zero]⟩
  have hne_x : ¬ x.SameCycle (y u) (y ud) := fun h => by
    have := oL_of_sameCycle h; omega
  have hx1_ud : oL x1 (y1 ud.succ) = 1 := by
    have hy1ud : y1 ud.succ = (y ud).succ := ext0_succ y ud
    rw [hy1ud]
    have hna : ¬ (ext0 x).SameCycle (y u).succ (y ud).succ := fun h =>
      hne_x ((ext0_sameCycle_succ x _ _).mp h)
    have hnb : ¬ (ext0 x).SameCycle (0 : Fin (d + 1)) (y ud).succ := fun h =>
      ext0_not_sameCycle_zero x (y ud) h.symm
    rw [oL_mul_swap_other (ext0 x) hna hnb, ext0_oL_succ, hxud]
  have hy1_ud : oL y1 ud.succ = w := by rw [(hy_sc1 ud).1, hyud]
  have hy1_ne0 : ¬ y1.SameCycle 0 ud.succ := fun h => ext0_not_sameCycle_zero y ud h.symm
  have hyf1 : ∀ v : Fin (d + 1), ∃ e : Fin (d + 1), y1.SameCycle v e ∧ x1.SameCycle g1 (y1 e) := by
    intro v
    refine Fin.cases ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩ (fun e => ?_) v
    rcases hyf e with ⟨w0, hw1, hw2⟩
    exact ⟨w0.succ, (ext0_sameCycle_iff y e w0).mpr hw1,
      by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w0)).mpr hw2⟩
  have hzf1 : ∀ v : Fin (d + 1), ∃ e : Fin (d + 1), z1.SameCycle v e ∧ x1.SameCycle g1 (y1 e) := by
    intro v
    refine Fin.cases ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩ (fun e => ?_) v
    rcases hzf e with ⟨w0, hw1, hw2⟩
    exact ⟨w0.succ, (sameCycle_swap_zero_mul_iff z u e w0).mpr hw1,
      by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w0)).mpr hw2⟩
  rcases multiTree_opA_iter_other_digon (m - 1) (by omega : b.card + c.card + 1 ≤ d + 1)
    ⟨x1, y1, z1, g1, 0, ud.succ, hxyz1, htr1, hg1_oL, hfx1', hfy1', hfz1', hy0, hz0',
      hy1_ud, hx1_ud, hy1_ne0, hyf1, hzf1⟩ with
    ⟨xf, yf, zf, gf, _, uf, hxyzf, htrf, hgfoL, hfxf, hfyf, hfzf, _, _, hyuf, hxuf, _, hyff, hzff⟩
  have hdim : d + 1 + (m - 1) = d + m := by omega
  have hcard : (m ::ₘ b).card + (y0 ::ₘ c).card - 1 = b.card + c.card + 1 := by
    simp only [Multiset.card_cons]; omega
  have hm_eq : 1 + (m - 1) = m := by omega
  have hy0_eq : y0 - m + 1 + (m - 1) = y0 := by omega
  rw [hm_eq] at hfyf
  rw [hy0_eq] at hfzf
  rw [← hcard] at hgfoL hfxf
  exact digonAt_cast hdim ⟨xf, yf, zf, gf, uf, hxyzf, htrf, hgfoL, hfxf, hfyf, hfzf, hyuf, hxuf, hyff, hzff⟩

private lemma exists_other_orbit_of_count_ge2 {d k : ℕ} (p : Perm (Fin d)) (u0 : Fin d)
    (hcnt : 2 ≤ (fullCycleType p).count k) (hk : 0 < k) :
    ∃ u : Fin d, oL p u = k ∧ ¬ p.SameCycle u u0 := by
  by_contra hno
  push Not at hno
  have hsub : Finset.univ.filter (fun v : Fin d => oL p v = k) ⊆ orbSet p u0 := by
    intro v hv
    rw [Finset.mem_filter] at hv
    exact mem_orbSet.mpr (hno v hv.2).symm
  have hle := Finset.card_le_card hsub
  rw [← mul_count_fullCycleType p k] at hle
  by_cases hu0 : oL p u0 = k
  · change k * (fullCycleType p).count k ≤ oL p u0 at hle
    rw [hu0] at hle
    nlinarith
  · have hemp : Finset.univ.filter (fun v : Fin d => oL p v = k) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rw [Finset.mem_filter] at hv
      have hsc := hno v hv.2
      exact hu0 (by rw [← oL_of_sameCycle hsc, hv.2])
    have h0 := mul_count_fullCycleType p k
    rw [hemp, Finset.card_empty] at h0
    nlinarith

private lemma digonAt_preserve_attach_black_other {d m x0 w : ℕ} {b c : Multiset ℕ}
    (hm : 1 ≤ m) (hmx : m < x0) (hw_in : w ∈ b) (hL2 : 2 ≤ b.card + c.card)
    (hk_le : b.card + c.card ≤ d)
    (ht : HasMultiTreeDigonAt d ((x0 - m) ::ₘ b) c w) :
    HasMultiTreeDigonAt (d + m) (x0 ::ₘ b) (m ::ₘ c) w := by
  rcases ht with ⟨x, y, z, g, ud, hxyz, htr, hgoL, hfx, hfy, hfz, hyud, hxud, hyf, hzf⟩
  have hL : ((x0 - m) ::ₘ b).card + c.card - 1 = b.card + c.card := by simp
  rw [hL] at hfx hgoL
  have hu_ex : ∃ u : Fin d, oL y u = x0 - m ∧ ¬ y.SameCycle u ud := by
    by_cases hxw : x0 - m = w
    · have hcnt : 2 ≤ (fullCycleType y).count (x0 - m) := by
        rw [hfy, Multiset.count_cons_self]
        have h1 : 1 ≤ b.count (x0 - m) := Multiset.count_pos.mpr (hxw ▸ hw_in)
        omega
      exact exists_other_orbit_of_count_ge2 y ud hcnt (by omega)
    · have hmem : x0 - m ∈ fullCycleType y := by rw [hfy]; exact Multiset.mem_cons_self _ _
      rcases exists_mem_oL_of_mem_fullCycleType hmem with ⟨u, hu⟩
      exact ⟨u, hu, fun h => hxw (by rw [← hu, oL_of_sameCycle h, hyud])⟩
  rcases hu_ex with ⟨u0, hu0, hne_u0⟩
  rcases hyf u0 with ⟨u, hu_sc, hu_face⟩
  have hu_oL : oL y u = x0 - m := by rw [← oL_of_sameCycle hu_sc, hu0]
  have hne_sc : ¬ y.SameCycle u ud := fun h => hne_u0 (hu_sc.trans h)
  have hxu_oL : oL x (y u) = b.card + c.card := by rw [← oL_of_sameCycle hu_face, hgoL]
  rcases lift_opW hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, hy_sc0, hy_other1, hy_same1, hz_sc1⟩
  let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y1 := ext0 y * swap u.succ (0 : Fin (d + 1))
  let z1 := ext0 z
  let g1 : Fin (d + 1) := g.succ
  have hg1_sc_yu : x1.SameCycle g1 (y u).succ :=
    (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
  have hg1_oL : oL x1 g1 = b.card + c.card + 1 := by
    rw [oL_of_sameCycle hg1_sc_yu, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y u)),
      ext0_oL_succ, ext0_oL_zero, hxu_oL]
  have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 := by
    rw [hfx, hxu_oL] at hfx1
    have hsub : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
    have h2 : fullCycleType x1 + {b.card + c.card} =
        ((b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
      rw [hfx1, hsub]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy1' : fullCycleType y1 = (x0 - m + 1) ::ₘ b := by
    rw [hfy, hu_oL] at hfy1
    have h2 : fullCycleType y1 + {x0 - m} = ((x0 - m + 1) ::ₘ b) + {x0 - m} := by
      rw [hfy1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz1' : fullCycleType z1 = 1 ::ₘ c := by
    rw [hfz1, hfz, add_comm, Multiset.singleton_add]
  have hy0' : oL y1 0 = x0 - m + 1 := by rw [hy0, hu_oL]
  have hne_u_ud : ud ≠ u := fun h => hne_sc (h ▸ SameCycle.refl _ _)
  have hy1_ud_eq : y1 ud.succ = (y ud).succ := by
    have hne1 : ud.succ ≠ u.succ := fun h => hne_u_ud (Fin.succ_injective _ h)
    simp [y1, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero _), ext0_succ]
  have hne_x : ¬ x.SameCycle (y u) (y ud) := fun h => by
    have := oL_of_sameCycle h; omega
  have hx1_ud : oL x1 (y1 ud.succ) = 1 := by
    rw [hy1_ud_eq]
    have hna : ¬ (ext0 x).SameCycle (y u).succ (y ud).succ := fun h =>
      hne_x ((ext0_sameCycle_succ x _ _).mp h)
    have hnb : ¬ (ext0 x).SameCycle (0 : Fin (d + 1)) (y ud).succ := fun h =>
      ext0_not_sameCycle_zero x (y ud) h.symm
    rw [oL_mul_swap_other (ext0 x) hna hnb, ext0_oL_succ, hxud]
  have hy1_ud_oL : oL y1 ud.succ = w := by rw [(hy_other1 ud hne_sc).1, hyud]
  have hy1_ud_ne : ¬ y1.SameCycle 0 ud.succ := fun h => (hy_other1 ud hne_sc).2 (hy_sc0.trans h)
  have h0_face : x1.SameCycle g1 (y1 0) := by
    have hy10 : y1 0 = (y u).succ := by
      change ext0 y (swap u.succ 0 0) = (y u).succ
      rw [swap_apply_right, ext0_succ]
    rw [hy10]; exact hg1_sc_yu
  have hyf1 : ∀ v : Fin (d + 1), ∃ e : Fin (d + 1), y1.SameCycle v e ∧ x1.SameCycle g1 (y1 e) := by
    intro v
    refine Fin.cases ⟨0, SameCycle.refl _ _, h0_face⟩ (fun i => ?_) v
    rcases hyf i with ⟨e, he_sc, he_face⟩
    by_cases hiu : y.SameCycle u i
    · exact ⟨0, (hy_same1 i hiu).2.symm.trans hy_sc0, h0_face⟩
    · have hene : e ≠ u := fun h => hiu (h ▸ he_sc.symm)
      have hye : y1 e.succ = (y e).succ := by
        have hne1 : e.succ ≠ u.succ := fun h => hene (Fin.succ_injective _ h)
        simp [y1, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero _), ext0_succ]
      refine ⟨e.succ, (sameCycle_mul_swap_zero_iff y u i e).mpr he_sc, ?_⟩
      rw [hye]; exact (sameCycle_mul_swap_zero_iff x (y u) g (y e)).mpr he_face
  have hzf1 : ∀ v : Fin (d + 1), ∃ e : Fin (d + 1), z1.SameCycle v e ∧ x1.SameCycle g1 (y1 e) := by
    intro v
    refine Fin.cases ⟨0, SameCycle.refl _ _, h0_face⟩ (fun i => ?_) v
    rcases hzf i with ⟨e, he_sc, he_face⟩
    by_cases heu : e = u
    · subst heu
      have hyu1 : y1 e.succ = 0 := by
        change ext0 y (swap e.succ 0 e.succ) = 0
        rw [swap_apply_left, ext0_zero]
      have h0sc : x1.SameCycle g1 0 := hg1_sc_yu.trans ⟨1, by simp [x1, ext0_zero]⟩
      refine ⟨e.succ, (hz_sc1 i).2 e |>.mpr he_sc, ?_⟩
      rw [hyu1]; exact h0sc
    · have hye : y1 e.succ = (y e).succ := by
        have hne1 : e.succ ≠ u.succ := fun h => heu (Fin.succ_injective _ h)
        simp [y1, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero _), ext0_succ]
      refine ⟨e.succ, (hz_sc1 i).2 e |>.mpr he_sc, ?_⟩
      rw [hye]; exact (sameCycle_mul_swap_zero_iff x (y u) g (y e)).mpr he_face
  rcases multiTree_opA_iter_other_digon (m - 1) (by omega : b.card + c.card + 1 ≤ d + 1)
    ⟨x1, y1, z1, g1, 0, ud.succ, hxyz1, htr1, hg1_oL, hfx1', hfy1', hfz1', hy0', hz0,
      hy1_ud_oL, hx1_ud, hy1_ud_ne, hyf1, hzf1⟩ with
    ⟨xf, yf, zf, gf, _, uf, hxyzf, htrf, hgfoL, hfxf, hfyf, hfzf, _, _, hyuf, hxuf, _, hyff, hzff⟩
  have hdim : d + 1 + (m - 1) = d + m := by omega
  have hcard : (x0 ::ₘ b).card + (m ::ₘ c).card - 1 = b.card + c.card + 1 := by
    simp only [Multiset.card_cons]; omega
  have hx0_eq : x0 - m + 1 + (m - 1) = x0 := by omega
  have hm_eq : 1 + (m - 1) = m := by omega
  rw [hx0_eq] at hfyf
  rw [hm_eq] at hfzf
  rw [← hcard] at hgfoL hfxf
  exact digonAt_cast hdim ⟨xf, yf, zf, gf, uf, hxyzf, htrf, hgfoL, hfxf, hfyf, hfzf, hyuf, hxuf, hyff, hzff⟩

private lemma digonAt_min_le_gap {d w n : ℕ} {b_rem c : Multiset ℕ}
    (hn : b_rem.card + 1 + c.card = n) (hbr_ne : b_rem ≠ 0) (hc2 : 2 ≤ c.card)
    (hw2 : 2 ≤ w) (_hbr_pos : ∀ x ∈ b_rem, 0 < x) (_hc_pos : ∀ y ∈ c, 0 < y)
    (hbsum : w + b_rem.sum = d) (hcsum : c.sum = d) (hn_le : n ≤ d)
    (hg1 : ((w ::ₘ b_rem) + c).gcd = 1)
    {m : ℕ} (hm_b : ∀ x ∈ b_rem, m ≤ x) (hm_c : ∀ y ∈ c, m ≤ y) :
    n - 1 ≤ d - m := by
  have hbr_c : 1 ≤ b_rem.card := Multiset.card_pos.mpr hbr_ne
  have hsb : b_rem.card * m ≤ b_rem.sum := multiset_sum_ge_mul_card hm_b
  have hsc : c.card * m ≤ c.sum := multiset_sum_ge_mul_card hm_c
  by_cases hm1 : m ≤ 1
  · omega
  · by_cases hm2 : m = 2
    · subst hm2
      by_contra hlt
      have hdeq : d = n := by omega
      have hall2 : ∀ x ∈ (w ::ₘ b_rem) + c, 2 ∣ x := by
        intro x hx
        have hsum_all : ((w ::ₘ b_rem) + c).sum = 2 * d := by
          simp only [Multiset.sum_add, Multiset.sum_cons, hbsum, hcsum]; omega
        have hge2 : ∀ y ∈ (w ::ₘ b_rem) + c, 2 ≤ y := by
          intro y hy
          simp only [Multiset.mem_add, Multiset.mem_cons] at hy
          rcases hy with (rfl | h1) | h2
          · exact hw2
          · exact hm_b y h1
          · exact hm_c y h2
        obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hx
        have hx2 : 2 ≤ x := hge2 x hx
        have ht_ge : t.card * 2 ≤ t.sum :=
          multiset_sum_ge_mul_card (fun y hy => hge2 y (ht ▸ Multiset.mem_cons_of_mem hy))
        have htc : t.card + 1 = d := by
          have := congrArg Multiset.card ht
          simp only [Multiset.card_add, Multiset.card_cons] at this
          omega
        have hts : x + t.sum = 2 * d := by
          have := congrArg Multiset.sum ht
          rw [hsum_all, Multiset.sum_cons] at this
          exact this.symm
        have hx_eq : x = 2 := by omega
        rw [hx_eq]
      have hdvd : 2 ∣ ((w ::ₘ b_rem) + c).gcd := Multiset.dvd_gcd.mpr hall2
      rw [hg1] at hdvd; omega
    · by_cases hm3 : m = 3
      · subst hm3
        have hsum3 : (b_rem.card + c.card) * 3 ≤ b_rem.sum + c.sum := by rw [Nat.add_mul]; omega
        omega
      · have hm4 : 4 ≤ m := by omega
        have h2m_d : 2 * m ≤ d := by
          have := Nat.mul_le_mul_right m hc2; omega
        by_cases hn4 : n = 4
        · omega
        · have hn5 : 5 ≤ n := by omega
          have hsum_m : (n - 1) * m ≤ 2 * d - 2 := by
            have hbc : b_rem.card + c.card = n - 1 := by omega
            have h1 : (b_rem.card + c.card) * m ≤ b_rem.sum + c.sum := by rw [Nat.add_mul]; omega
            rw [hbc] at h1; omega
          have h4 : 4 ≤ (n - 3) * (m - 2) := by
            have := Nat.mul_le_mul (show 2 ≤ n - 3 by omega) (show 2 ≤ m - 2 by omega); omega
          have hexp : (n - 1) * m = (n - 3) * (m - 2) + 2 * (n - 3) + 2 * (m - 2) + 4 := by
            have hn1 : n - 1 = (n - 3) + 2 := by omega
            have hm1' : m = (m - 2) + 2 := by omega
            conv_lhs => rw [hn1, hm1']
            ring
          omega

private lemma digonAt_step_w2 {d n : ℕ} {b_rem c : Multiset ℕ}
    (hn : b_rem.card + 1 + c.card = n) (hbr_ne : b_rem ≠ 0) (hc2 : 2 ≤ c.card)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hc_pos : ∀ y ∈ c, 0 < y)
    (hbsum : 2 + b_rem.sum = d) (hcsum : c.sum = d) (hn_le : n ≤ d)
    (hg1 : ((2 ::ₘ b_rem) + c).gcd = 1) (hc3 : ∃ y ∈ c, 3 ≤ y) :
    (∃ v ∈ c, 2 < v ∧ (b_rem + ((v - 2) ::ₘ c.erase v)).gcd * (n - 2) ≤ d - 2) ∨
    (∃ u ∈ b_rem, ∃ v ∈ c, u < v ∧ n - 1 ≤ d - u ∧
      ((2 ::ₘ b_rem.erase u) + ((v - u) ::ₘ c.erase v)).gcd * (n - 2) ≤ d - u ∧
      ∃ y ∈ (v - u) ::ₘ c.erase v, 3 ≤ y) ∨
    (∃ u ∈ c, ∃ v ∈ b_rem, u < v ∧ n - 1 ≤ d - u ∧
      ((2 ::ₘ (v - u) ::ₘ b_rem.erase v) + c.erase u).gcd * (n - 2) ≤ d - u ∧
      ∃ y ∈ c.erase u, 3 ≤ y) := by
  have hc_ne : c ≠ 0 := Multiset.card_pos.mp (by omega)
  rcases multiset_max_exists hc_ne with ⟨Mc, hMc_in, hMc_ge⟩
  have hMc3 : 3 ≤ Mc := by rcases hc3 with ⟨y, hy, hy3⟩; exact le_trans hy3 (hMc_ge y hy)
  set c_rest := c.erase Mc
  have hcr_card : c_rest.card = c.card - 1 := Multiset.card_erase_of_mem hMc_in
  have hcr_ne : c_rest ≠ 0 := Multiset.card_pos.mp (by omega)
  have hcr_sum : Mc + c_rest.sum = d := by
    have := congrArg Multiset.sum (Multiset.cons_erase hMc_in)
    rw [hcsum, Multiset.sum_cons] at this; exact this
  set g1 := (b_rem + ((Mc - 2) ::ₘ c_rest)).gcd
  by_cases hg1_ok : g1 * (n - 2) ≤ d - 2
  · exact Or.inl ⟨Mc, hMc_in, by omega, hg1_ok⟩
  · have hg1_ge2 : 2 ≤ g1 := by
      by_contra hlt
      have h1 : g1 ≤ 1 := by omega
      have h2 := Nat.mul_le_mul_right (n - 2) h1
      simp only [one_mul] at h2; omega
    have hg1_br : ∀ x ∈ b_rem, g1 ∣ x := fun x hx =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx))
    have hg1_cr : ∀ y ∈ c_rest, g1 ∣ y := fun y hy =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hy)))
    have hg1_Mc2 : g1 ∣ (Mc - 2) :=
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
    have hg1_ndvd2 : ¬ g1 ∣ 2 := by
      intro hd2
      have hall : ∀ x ∈ (2 ::ₘ b_rem) + c, g1 ∣ x := by
        intro x hx
        simp only [Multiset.mem_add, Multiset.mem_cons] at hx
        rcases hx with (rfl | h1) | h2
        · exact hd2
        · exact hg1_br x h1
        · by_cases hxM : x = Mc
          · rw [hxM]
            have hadd : Mc = (Mc - 2) + 2 := by omega
            rw [hadd]; exact Nat.dvd_add hg1_Mc2 hd2
          · exact hg1_cr x ((Multiset.mem_erase_of_ne hxM).mpr h2)
      have hgd : g1 ∣ ((2 ::ₘ b_rem) + c).gcd := Multiset.dvd_gcd.mpr hall
      rw [hg1] at hgd
      have := Nat.eq_one_of_dvd_one hgd; omega
    have hg1_ge3 : 3 ≤ g1 := by
      by_contra hlt
      have h2 : g1 = 2 := by omega
      rw [h2] at hg1_ndvd2
      exact hg1_ndvd2 (dvd_refl 2)
    have hbr_ge : ∀ x ∈ b_rem, g1 ≤ x := fun x hx => dvd_le_of_pos (hbr_pos x hx) (hg1_br x hx)
    have hcr_ge : ∀ y ∈ c_rest, g1 ≤ y := fun y hy =>
      dvd_le_of_pos (hc_pos y (Multiset.mem_of_mem_erase hy)) (hg1_cr y hy)
    have hMc2_ge : g1 ≤ Mc - 2 := dvd_le_of_pos (by omega) hg1_Mc2
    rcases multiset_min_exists hbr_ne with ⟨mb, hmb_in, hmb_le⟩
    rcases multiset_max_exists hbr_ne with ⟨Mb, hMb_in, hMb_ge⟩
    rcases multiset_min_exists hcr_ne with ⟨mc, hmc_in, hmc_le⟩
    have hmc_in_c : mc ∈ c := Multiset.mem_of_mem_erase hmc_in
    have hcr_sum_ge : c_rest.card * g1 ≤ c_rest.sum := multiset_sum_ge_mul_card hcr_ge
    by_cases hbr1 : b_rem.card = 1
    · have hMb_eq : Mb = d - 2 := by
        rcases Multiset.card_eq_one.mp hbr1 with ⟨v, hv⟩
        rw [hv] at hMb_in hbsum
        simp at hMb_in hbsum; omega
      have hmc_lt : mc < Mb := by
        have := Multiset.le_sum_of_mem hmc_in
        omega
      have hMc_in_er : Mc ∈ c.erase mc := by
        by_cases hne : Mc = mc
        · have := hg1_cr mc hmc_in
          rw [← hne] at this
          have hadd : Mc = (Mc - 2) + 2 := by omega
          have hd2 : g1 ∣ 2 := (Nat.dvd_add_right hg1_Mc2).mp (hadd ▸ this)
          exact absurd hd2 hg1_ndvd2
        · exact (Multiset.mem_erase_of_ne hne).mpr hMc_in
      set g2 := ((2 ::ₘ (Mb - mc) ::ₘ b_rem.erase Mb) + c.erase mc).gcd
      have hg2_dvd2 : g2 ∣ 2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
      have hg2_le2 : g2 ≤ 2 := Nat.le_of_dvd (by omega) hg2_dvd2
      have hcr_er_sum : mc + (c_rest.erase mc).sum = c_rest.sum := by
        have := congrArg Multiset.sum (Multiset.cons_erase hmc_in)
        simpa [Multiset.sum_cons] using this
      have hcr_er_ge : (c_rest.card - 1) * g1 ≤ (c_rest.erase mc).sum := by
        rw [← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem hmc_in]
        exact multiset_sum_ge_mul_card (fun y hy => hcr_ge y (Multiset.mem_of_mem_erase hy))
      have hcr_er_3 : (c_rest.card - 1) * 3 ≤ (c_rest.erase mc).sum :=
        le_trans (Nat.mul_le_mul_left _ hg1_ge3) hcr_er_ge
      have hbound : 2 * (n - 2) ≤ d - mc := by omega
      exact Or.inr (Or.inr ⟨mc, hmc_in_c, Mb, hMb_in, hmc_lt, by omega,
        le_trans (Nat.mul_le_mul_right _ hg2_le2) hbound, ⟨Mc, hMc_in_er, hMc3⟩⟩)
    · have hbr2 : 2 ≤ b_rem.card := by
        have := Multiset.card_pos.mpr hbr_ne; omega
      by_cases hmb_lt : mb < Mc
      · have hbe : mb + (b_rem.erase mb).sum = d - 2 := by
          have := congrArg Multiset.sum (Multiset.cons_erase hmb_in)
          rw [Multiset.sum_cons] at this; omega
        have hbr_er_3 : (b_rem.card - 1) * 3 ≤ (b_rem.erase mb).sum := by
          rw [← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem hmb_in]
          exact multiset_sum_ge_mul_card (fun x hx => le_trans hg1_ge3 (hbr_ge x (Multiset.mem_of_mem_erase hx)))
        have hcr_3 : c_rest.card * 3 ≤ c_rest.sum :=
          le_trans (Nat.mul_le_mul_left _ hg1_ge3) hcr_sum_ge
        have hgap : n - 1 ≤ d - mb := by omega
        set g2 := ((2 ::ₘ b_rem.erase mb) + ((Mc - mb) ::ₘ c_rest)).gcd
        have hg2_dvd2 : g2 ∣ 2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
        have hg2_le2 : g2 ≤ 2 := Nat.le_of_dvd (by omega) hg2_dvd2
        have hg2_ok : g2 * (n - 2) ≤ d - mb := by
          by_cases hg2_1 : g2 ≤ 1
          · have h1 := Nat.mul_le_mul_right (n - 2) hg2_1
            simp only [one_mul] at h1; omega
          · have hg2_eq : g2 = 2 := by omega
            have hcop : Nat.Coprime 2 g1 := by
              rw [Nat.coprime_two_left]
              by_contra hev
              rw [Nat.not_odd_iff_even] at hev
              rcases hev with ⟨k, hk⟩
              have hd2 : 2 ∣ g1 := ⟨k, by omega⟩
              have hall2 : ∀ x ∈ (2 ::ₘ b_rem) + c, 2 ∣ x := by
                intro x hx
                simp only [Multiset.mem_add, Multiset.mem_cons] at hx
                rcases hx with (rfl | h1) | h2
                · exact dvd_refl 2
                · exact dvd_trans hd2 (hg1_br x h1)
                · by_cases hxM : x = Mc
                  · rw [hxM]
                    have hadd : Mc = (Mc - 2) + 2 := by omega
                    rw [hadd]; exact Nat.dvd_add (dvd_trans hd2 hg1_Mc2) (dvd_refl 2)
                  · exact dvd_trans hd2 (hg1_cr x ((Multiset.mem_erase_of_ne hxM).mpr h2))
              have h2d : 2 ∣ ((2 ::ₘ b_rem) + c).gcd := Multiset.dvd_gcd.mpr hall2
              rw [hg1] at h2d; omega
            have h6_br : ∀ x ∈ b_rem.erase mb, 2 * g1 ≤ x := fun x hx =>
              dvd_le_of_pos (hbr_pos x (Multiset.mem_of_mem_erase hx))
                (hcop.mul_dvd_of_dvd_of_dvd
                  (hg2_eq ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hx))))
                  (hg1_br x (Multiset.mem_of_mem_erase hx)))
            have h6_cr : ∀ y ∈ c_rest, 2 * g1 ≤ y := fun y hy =>
              dvd_le_of_pos (hc_pos y (Multiset.mem_of_mem_erase hy))
                (hcop.mul_dvd_of_dvd_of_dvd
                  (hg2_eq ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hy))))
                  (hg1_cr y hy))
            have hs1 : (b_rem.card - 1) * 6 ≤ (b_rem.erase mb).sum := by
              have h1 : (b_rem.card - 1) * (2 * g1) ≤ (b_rem.erase mb).sum := by
                rw [← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem hmb_in]; exact multiset_sum_ge_mul_card h6_br
              exact le_trans (Nat.mul_le_mul_left _ (by omega : 6 ≤ 2 * g1)) h1
            have hs2 : c_rest.card * 6 ≤ c_rest.sum := by
              have h1 : c_rest.card * (2 * g1) ≤ c_rest.sum := multiset_sum_ge_mul_card h6_cr
              exact le_trans (Nat.mul_le_mul_left _ (by omega : 6 ≤ 2 * g1)) h1
            rw [hg2_eq]; omega
        rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨y0, hy0⟩
        exact Or.inr (Or.inl ⟨mb, hmb_in, Mc, hMc_in, hmb_lt, hgap, hg2_ok,
          ⟨y0, Multiset.mem_cons_of_mem hy0, le_trans hg1_ge3 (hcr_ge y0 hy0)⟩⟩)
      · have hMc_le_mb : Mc ≤ mb := by omega
        have hmc_lt_Mc : mc < Mc := by
          have hle := hMc_ge mc hmc_in_c
          by_contra hge
          have heq : mc = Mc := by omega
          have hd := hg1_cr mc hmc_in
          rw [heq] at hd
          have hadd : Mc = (Mc - 2) + 2 := by omega
          exact hg1_ndvd2 ((Nat.dvd_add_right hg1_Mc2).mp (hadd ▸ hd))
        have hmc_lt_Mb : mc < Mb := lt_of_lt_of_le hmc_lt_Mc (le_trans hMc_le_mb (hmb_le Mb hMb_in))
        have hMc_in_er : Mc ∈ c.erase mc := (Multiset.mem_erase_of_ne (by omega)).mpr hMc_in
        have hbe : Mb + (b_rem.erase Mb).sum = d - 2 := by
          have := congrArg Multiset.sum (Multiset.cons_erase hMb_in)
          rw [Multiset.sum_cons] at this; omega
        have hce : mc + (c_rest.erase mc).sum = c_rest.sum := by
          have := congrArg Multiset.sum (Multiset.cons_erase hmc_in)
          rw [Multiset.sum_cons] at this; exact this
        have hbr_er_3 : (b_rem.card - 1) * 3 ≤ (b_rem.erase Mb).sum := by
          rw [← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem hMb_in]
          exact multiset_sum_ge_mul_card (fun x hx => le_trans hg1_ge3 (hbr_ge x (Multiset.mem_of_mem_erase hx)))
        have hcr_er_3 : (c_rest.card - 1) * 3 ≤ (c_rest.erase mc).sum := by
          rw [← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem hmc_in]
          exact multiset_sum_ge_mul_card (fun y hy => le_trans hg1_ge3 (hcr_ge y (Multiset.mem_of_mem_erase hy)))
        have hgap : n - 1 ≤ d - mc := by omega
        set g2 := ((2 ::ₘ (Mb - mc) ::ₘ b_rem.erase Mb) + c.erase mc).gcd
        have hg2_dvd2 : g2 ∣ 2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
        have hg2_ok : g2 * (n - 2) ≤ d - mc := by
          by_cases hg2_1 : g2 ≤ 1
          · have h1 := Nat.mul_le_mul_right (n - 2) hg2_1
            simp only [one_mul] at h1; omega
          · have hg2_eq : g2 = 2 := by have := Nat.le_of_dvd (by omega) hg2_dvd2; omega
            have hcop : Nat.Coprime 2 g1 := by
              rw [Nat.coprime_two_left]
              by_contra hev
              rw [Nat.not_odd_iff_even] at hev
              rcases hev with ⟨k, hk⟩
              have hd2 : 2 ∣ g1 := ⟨k, by omega⟩
              have hall2 : ∀ x ∈ (2 ::ₘ b_rem) + c, 2 ∣ x := by
                intro x hx
                simp only [Multiset.mem_add, Multiset.mem_cons] at hx
                rcases hx with (rfl | h1) | h2
                · exact dvd_refl 2
                · exact dvd_trans hd2 (hg1_br x h1)
                · by_cases hxM : x = Mc
                  · rw [hxM]
                    have hadd : Mc = (Mc - 2) + 2 := by omega
                    rw [hadd]; exact Nat.dvd_add (dvd_trans hd2 hg1_Mc2) (dvd_refl 2)
                  · exact dvd_trans hd2 (hg1_cr x ((Multiset.mem_erase_of_ne hxM).mpr h2))
              have h2d : 2 ∣ ((2 ::ₘ b_rem) + c).gcd := Multiset.dvd_gcd.mpr hall2
              rw [hg1] at h2d; omega
            have h6_br : ∀ x ∈ b_rem.erase Mb, 2 * g1 ≤ x := fun x hx =>
              dvd_le_of_pos (hbr_pos x (Multiset.mem_of_mem_erase hx))
                (hcop.mul_dvd_of_dvd_of_dvd
                  (hg2_eq ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)))))
                  (hg1_br x (Multiset.mem_of_mem_erase hx)))
            have h6_cr : ∀ y ∈ c_rest.erase mc, 2 * g1 ≤ y := fun y hy => by
              have hy_ermc : y ∈ c.erase mc := by
                rw [show c_rest = c.erase Mc from rfl, Multiset.erase_comm] at hy
                exact Multiset.mem_of_mem_erase hy
              exact dvd_le_of_pos (hc_pos y (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hy)))
                (hcop.mul_dvd_of_dvd_of_dvd
                  (hg2_eq ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy_ermc)))
                  (hg1_cr y (Multiset.mem_of_mem_erase hy)))
            have hs1 : (b_rem.card - 1) * 6 ≤ (b_rem.erase Mb).sum := by
              have h1 : (b_rem.card - 1) * (2 * g1) ≤ (b_rem.erase Mb).sum := by
                rw [← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem hMb_in]; exact multiset_sum_ge_mul_card h6_br
              exact le_trans (Nat.mul_le_mul_left _ (by omega : 6 ≤ 2 * g1)) h1
            have hs2 : (c_rest.card - 1) * 6 ≤ (c_rest.erase mc).sum := by
              have h1 : (c_rest.card - 1) * (2 * g1) ≤ (c_rest.erase mc).sum := by
                rw [← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem hmc_in]; exact multiset_sum_ge_mul_card h6_cr
              exact le_trans (Nat.mul_le_mul_left _ (by omega : 6 ≤ 2 * g1)) h1
            rw [hg2_eq]; omega
        exact Or.inr (Or.inr ⟨mc, hmc_in_c, Mb, hMb_in, hmc_lt_Mb, hgap, hg2_ok,
          ⟨Mc, hMc_in_er, hMc3⟩⟩)

private lemma digonAt_step_w3 {d w n : ℕ} {b_rem c : Multiset ℕ}
    (hn : b_rem.card + 1 + c.card = n) (hbr_ne : b_rem ≠ 0) (hc2 : 2 ≤ c.card)
    (hw3 : 3 ≤ w) (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hc_pos : ∀ y ∈ c, 0 < y)
    (hbsum : w + b_rem.sum = d) (hcsum : c.sum = d) (hn_le : n ≤ d)
    (hg1 : ((w ::ₘ b_rem) + c).gcd = 1) :
    (∃ v ∈ c, w < v ∧ (b_rem + ((v - w) ::ₘ c.erase v)).gcd * (n - 2) ≤ d - w) ∨
    (∃ u ∈ b_rem, ∃ v ∈ c, u < v ∧ n - 1 ≤ d - u ∧
      ((w ::ₘ b_rem.erase u) + ((v - u) ::ₘ c.erase v)).gcd * (n - 2) ≤ d - u) ∨
    (∃ u ∈ c, ∃ v ∈ b_rem, u < v ∧ n - 1 ≤ d - u ∧
      ((w ::ₘ (v - u) ::ₘ b_rem.erase v) + c.erase u).gcd * (n - 2) ≤ d - u) := by
  have hc_ne : c ≠ 0 := Multiset.card_pos.mp (by omega)
  rcases multiset_min_exists hbr_ne with ⟨mb, hmb_in, hmb_le⟩
  rcases multiset_max_exists hbr_ne with ⟨Mb, hMb_in, hMb_ge⟩
  rcases multiset_min_exists hc_ne with ⟨mc, hmc_in, hmc_le⟩
  rcases multiset_max_exists hc_ne with ⟨Mc, hMc_in, hMc_ge⟩
  by_cases hcase1 : mb ≤ mc ∧ mb < Mc
  · rcases hcase1 with ⟨hmb_mc, hmb_Mc⟩
    have hgap : n - 1 ≤ d - mb :=
      digonAt_min_le_gap hn hbr_ne hc2 (by omega) hbr_pos hc_pos hbsum hcsum hn_le hg1
        hmb_le (fun y hy => le_trans hmb_mc (hmc_le y hy))
    set g1 := ((w ::ₘ b_rem.erase mb) + ((Mc - mb) ::ₘ c.erase Mc)).gcd
    by_cases hg1_ok : g1 * (n - 2) ≤ d - mb
    · exact Or.inr (Or.inl ⟨mb, hmb_in, Mc, hMc_in, hmb_Mc, hgap, hg1_ok⟩)
    · have hg1_ge2 : 2 ≤ g1 := by
        by_contra hlt; have h1 : g1 ≤ 1 := by omega
        have h2 := Nat.mul_le_mul_right (n - 2) h1; simp only [one_mul] at h2; omega
      have hg1_w : g1 ∣ w :=
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
      have hg1_br : ∀ x ∈ b_rem.erase mb, g1 ∣ x := fun x hx =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hx)))
      have hg1_cr : ∀ y ∈ c.erase Mc, g1 ∣ y := fun y hy =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hy)))
      have hg1_diff : g1 ∣ (Mc - mb) :=
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
      have hcr_ne : c.erase Mc ≠ 0 :=
        Multiset.card_pos.mp (by rw [Multiset.card_erase_of_mem hMc_in, Nat.pred_eq_sub_one]; omega)
      rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨y0, hy0_in⟩
      have hy0_c : y0 ∈ c := Multiset.mem_of_mem_erase hy0_in
      have hg1_ndvd_mb : ¬ g1 ∣ mb := by
        intro hdm
        have hall : ∀ x ∈ (w ::ₘ b_rem) + c, g1 ∣ x := by
          intro x hx
          simp only [Multiset.mem_add, Multiset.mem_cons] at hx
          rcases hx with (rfl | h1) | h2
          · exact hg1_w
          · by_cases hxmb : x = mb
            · subst hxmb; exact hdm
            · exact hg1_br x ((Multiset.mem_erase_of_ne hxmb).mpr h1)
          · by_cases hxMc : x = Mc
            · rw [hxMc]
              have hadd : (Mc - mb) + mb = Mc := Nat.sub_add_cancel (by omega)
              rw [← hadd]; exact Nat.dvd_add hg1_diff hdm
            · exact hg1_cr x ((Multiset.mem_erase_of_ne hxMc).mpr h2)
        have hd := Multiset.dvd_gcd.mpr hall
        rw [hg1] at hd
        have := Nat.eq_one_of_dvd_one hd; omega
      have hmb_lt_y0 : mb < y0 := by
        have hle := le_trans hmb_mc (hmc_le y0 hy0_c)
        have hne : mb ≠ y0 := fun h => hg1_ndvd_mb (h ▸ hg1_cr y0 hy0_in)
        omega
      set g2 := ((w ::ₘ b_rem.erase mb) + ((y0 - mb) ::ₘ c.erase y0)).gcd
      have hg2_ok : g2 * (n - 2) ≤ d - mb := by
        by_cases hg2_1 : g2 ≤ 1
        · have h1 := Nat.mul_le_mul_right (n - 2) hg2_1; simp only [one_mul] at h1; omega
        · have hg2_ge2 : 2 ≤ g2 := by omega
          have hMc_ne_y0 : Mc ≠ y0 := by
            intro heq
            have hdMc : g1 ∣ Mc := heq ▸ hg1_cr y0 hy0_in
            have hadd : (Mc - mb) + mb = Mc := Nat.sub_add_cancel (by omega)
            exact hg1_ndvd_mb ((Nat.dvd_add_right hg1_diff).mp (hadd.symm ▸ hdMc))
          have hMc_in_ery0 : Mc ∈ c.erase y0 := (Multiset.mem_erase_of_ne hMc_ne_y0).mpr hMc_in
          have hg2_Mc : g2 ∣ Mc :=
            Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hMc_in_ery0)))
          have hg2_w : g2 ∣ w :=
            Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
          have hg2_br : ∀ x ∈ b_rem.erase mb, g2 ∣ x := fun x hx =>
            Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hx)))
          have hg2_y0mb : g2 ∣ (y0 - mb) :=
            Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
          have hcop : Nat.Coprime g1 g2 := by
            rw [Nat.coprime_iff_gcd_eq_one]
            set p := Nat.gcd g1 g2
            have hp1 : p ∣ g1 := Nat.gcd_dvd_left g1 g2
            have hp2 : p ∣ g2 := Nat.gcd_dvd_right g1 g2
            have hpMc : p ∣ Mc := dvd_trans hp2 hg2_Mc
            have hpdiff : p ∣ (Mc - mb) := dvd_trans hp1 hg1_diff
            have hpmb : p ∣ mb := by
              have hadd : (Mc - mb) + mb = Mc := Nat.sub_add_cancel (by omega)
              exact (Nat.dvd_add_right hpdiff).mp (hadd.symm ▸ hpMc)
            have hall : ∀ x ∈ (w ::ₘ b_rem) + c, p ∣ x := by
              intro x hx
              simp only [Multiset.mem_add, Multiset.mem_cons] at hx
              rcases hx with (rfl | h1) | h2
              · exact dvd_trans hp1 hg1_w
              · by_cases hxmb : x = mb
                · subst hxmb; exact hpmb
                · exact dvd_trans hp1 (hg1_br x ((Multiset.mem_erase_of_ne hxmb).mpr h1))
              · by_cases hxMc : x = Mc
                · subst hxMc; exact hpMc
                · exact dvd_trans hp1 (hg1_cr x ((Multiset.mem_erase_of_ne hxMc).mpr h2))
            have hd := Multiset.dvd_gcd.mpr hall
            rw [hg1] at hd
            exact Nat.eq_one_of_dvd_one hd
          have hw_ge : g1 * g2 ≤ w :=
            dvd_le_of_pos (by omega) (hcop.mul_dvd_of_dvd_of_dvd hg1_w hg2_w)
          have hbr_ge : ∀ x ∈ b_rem.erase mb, g1 * g2 ≤ x := fun x hx =>
            dvd_le_of_pos (hbr_pos x (Multiset.mem_of_mem_erase hx))
              (hcop.mul_dvd_of_dvd_of_dvd (hg1_br x hx) (hg2_br x hx))
          have hcr2_ge : ∀ y ∈ (c.erase Mc).erase y0, g1 * g2 ≤ y := fun y hy => by
            have hy1 : y ∈ c.erase Mc := Multiset.mem_of_mem_erase hy
            have hy2 : y ∈ c.erase y0 := by
              rw [Multiset.erase_comm] at hy
              exact Multiset.mem_of_mem_erase hy
            exact dvd_le_of_pos (hc_pos y (Multiset.mem_of_mem_erase hy1))
              (hcop.mul_dvd_of_dvd_of_dvd (hg1_cr y hy1)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hy2)))))
          have hs_b : (b_rem.card - 1) * (g1 * g2) ≤ (b_rem.erase mb).sum := by
            rw [← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem hmb_in]; exact multiset_sum_ge_mul_card hbr_ge
          have hs_c : (c.card - 2) * (g1 * g2) ≤ ((c.erase Mc).erase y0).sum := by
            have hc2_eq : ((c.erase Mc).erase y0).card = c.card - 2 := by
              rw [Multiset.card_erase_of_mem hy0_in, Multiset.card_erase_of_mem hMc_in,
                Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]; omega
            rw [← hc2_eq]; exact multiset_sum_ge_mul_card hcr2_ge
          have hb_sum_eq : mb + (b_rem.erase mb).sum = d - w := by
            have := congrArg Multiset.sum (Multiset.cons_erase hmb_in)
            rw [Multiset.sum_cons] at this; omega
          have hc_sum_eq : Mc + y0 + ((c.erase Mc).erase y0).sum = d := by
            have h1 := congrArg Multiset.sum (Multiset.cons_erase hMc_in)
            have h2 := congrArg Multiset.sum (Multiset.cons_erase hy0_in)
            rw [hcsum, Multiset.sum_cons] at h1
            rw [Multiset.sum_cons] at h2
            omega
          have hMc_ge_g2 : g2 ≤ Mc := dvd_le_of_pos (hc_pos Mc hMc_in) hg2_Mc
          have hy0mb_ge_g2 : g2 ≤ y0 - mb := dvd_le_of_pos (by omega) hg2_y0mb
          have hbr_c : 1 ≤ b_rem.card := Multiset.card_pos.mpr hbr_ne
          have h2g2_le : 2 * g2 ≤ g1 * g2 := Nat.mul_le_mul_right g2 hg1_ge2
          have hsb2 : (b_rem.card - 1) * (2 * g2) ≤ (b_rem.erase mb).sum :=
            le_trans (Nat.mul_le_mul_left _ h2g2_le) hs_b
          have hsc2 : (c.card - 2) * (2 * g2) ≤ ((c.erase Mc).erase y0).sum :=
            le_trans (Nat.mul_le_mul_left _ h2g2_le) hs_c
          have hside_b : b_rem.card * (2 * g2) ≤ d - mb := by
            have h1 : b_rem.card * (2 * g2) = (b_rem.card - 1) * (2 * g2) + 2 * g2 := by
              conv_lhs => rw [show b_rem.card = (b_rem.card - 1) + 1 by omega]
              rw [Nat.add_mul, one_mul]
            omega
          have hside_c : (c.card - 1) * (2 * g2) ≤ d - mb := by
            have h1 : (c.card - 1) * (2 * g2) = (c.card - 2) * (2 * g2) + 2 * g2 := by
              conv_lhs => rw [show c.card - 1 = (c.card - 2) + 1 by omega]
              rw [Nat.add_mul, one_mul]
            omega
          have hsum_sides : (n - 2) * (2 * g2) ≤ 2 * (d - mb) := by
            have hcard_eq : b_rem.card + (c.card - 1) = n - 2 := by omega
            rw [← hcard_eq, Nat.add_mul]; omega
          have hmul_eq : 2 * (g2 * (n - 2)) = (n - 2) * (2 * g2) := by ring
          omega
      exact Or.inr (Or.inl ⟨mb, hmb_in, y0, hy0_c, hmb_lt_y0, hgap, hg2_ok⟩)
  · by_cases hmc_Mb : mc < Mb
    · have hmc_mb : mc ≤ mb := by
        have := hmc_le Mc hMc_in
        by_contra hlt; push Not at hlt
        omega
      have hgap : n - 1 ≤ d - mc :=
        digonAt_min_le_gap hn hbr_ne hc2 (by omega) hbr_pos hc_pos hbsum hcsum hn_le hg1
          (fun x hx => le_trans hmc_mb (hmb_le x hx)) hmc_le
      set g1 := ((w ::ₘ (Mb - mc) ::ₘ b_rem.erase Mb) + c.erase mc).gcd
      by_cases hg1_ok : g1 * (n - 2) ≤ d - mc
      · exact Or.inr (Or.inr ⟨mc, hmc_in, Mb, hMb_in, hmc_Mb, hgap, hg1_ok⟩)
      · have hg1_ge2 : 2 ≤ g1 := by
          by_contra hlt; have h1 : g1 ≤ 1 := by omega
          have h2 := Nat.mul_le_mul_right (n - 2) h1; simp only [one_mul] at h2; omega
        have hg1_w : g1 ∣ w :=
          Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
        have hg1_diff : g1 ∣ (Mb - mc) :=
          Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))
        have hg1_br : ∀ x ∈ b_rem.erase Mb, g1 ∣ x := fun x hx =>
          Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))))
        have hg1_cr : ∀ y ∈ c.erase mc, g1 ∣ y := fun y hy =>
          Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy))
        have hg1_ndvd_mc : ¬ g1 ∣ mc := by
          intro hdm
          have hall : ∀ x ∈ (w ::ₘ b_rem) + c, g1 ∣ x := by
            intro x hx
            simp only [Multiset.mem_add, Multiset.mem_cons] at hx
            rcases hx with (rfl | h1) | h2
            · exact hg1_w
            · by_cases hxMb : x = Mb
              · rw [hxMb]
                have hadd : (Mb - mc) + mc = Mb := Nat.sub_add_cancel (by omega)
                rw [← hadd]; exact Nat.dvd_add hg1_diff hdm
              · exact hg1_br x ((Multiset.mem_erase_of_ne hxMb).mpr h1)
            · by_cases hxmc : x = mc
              · subst hxmc; exact hdm
              · exact hg1_cr x ((Multiset.mem_erase_of_ne hxmc).mpr h2)
          have hd := Multiset.dvd_gcd.mpr hall
          rw [hg1] at hd
          have := Nat.eq_one_of_dvd_one hd; omega
        by_cases hbr1 : b_rem.card = 1
        · have hb_single : b_rem = {Mb} := by
            rcases Multiset.card_eq_one.mp hbr1 with ⟨v, hv⟩
            rw [hv] at hMb_in; simp at hMb_in; subst hMb_in; exact hv
          have hMb_sum : w + Mb = d := by rw [hb_single, Multiset.sum_singleton] at hbsum; exact hbsum
          have hn_eq : n = c.card + 2 := by omega
          have hcer_ne : c.erase mc ≠ 0 :=
            Multiset.card_pos.mp (by rw [Multiset.card_erase_of_mem hmc_in, Nat.pred_eq_sub_one]; omega)
          have hcer_sum : (c.erase mc).sum = d - mc := by
            have := congrArg Multiset.sum (Multiset.cons_erase hmc_in)
            rw [hcsum, Multiset.sum_cons] at this; omega
          have hcer_ge : ∀ y ∈ c.erase mc, g1 ≤ y := fun y hy =>
            dvd_le_of_pos (hc_pos y (Multiset.mem_of_mem_erase hy)) (hg1_cr y hy)
          have hcer_sum_ge : (c.card - 1) * g1 ≤ (c.erase mc).sum := by
            rw [← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem hmc_in]; exact multiset_sum_ge_mul_card hcer_ge
          have hcer_dvd : g1 ∣ (c.erase mc).sum :=
            Multiset.dvd_sum (fun y hy => hg1_cr y hy)
          have hcer_sum_eq : (c.erase mc).sum = g1 * (c.card - 1) := by
            rcases hcer_dvd with ⟨q, hq⟩
            have hq_ge : c.card - 1 ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hcer_sum_ge) (by omega)
            have hq_lt : q < c.card := by
              have : g1 * q < g1 * c.card := by
                have hnc : n - 2 = c.card := by omega
                rw [← hq, hcer_sum, ← hnc]
                exact Nat.lt_of_not_le hg1_ok
              exact Nat.lt_of_mul_lt_mul_left this
            have hq_eq : q = c.card - 1 := by omega
            rw [hq, hq_eq]
          have hall_g1 : ∀ y ∈ c.erase mc, y = g1 := by
            intro y hy
            obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hy
            have hy_ge : g1 ≤ y := hcer_ge y hy
            have ht_ge : t.card * g1 ≤ t.sum :=
              multiset_sum_ge_mul_card (fun z hz => hcer_ge z (ht ▸ Multiset.mem_cons_of_mem hz))
            have htc : t.card + 1 = c.card - 1 := by
              have := congrArg Multiset.card ht
              rw [Multiset.card_erase_of_mem hmc_in, Multiset.card_cons, Nat.pred_eq_sub_one] at this; omega
            have hts : y + t.sum = g1 * (c.card - 1) := by
              have := congrArg Multiset.sum ht
              rw [hcer_sum_eq, Multiset.sum_cons] at this; exact this.symm
            have hmul : g1 * (c.card - 1) = g1 + t.card * g1 := by
              rw [← htc, mul_add, mul_one]; ring
            omega
          have hw_ge_g1 : g1 ≤ w := dvd_le_of_pos (by omega) hg1_w
          have hdiff_ge_g1 : g1 ≤ Mb - mc := dvd_le_of_pos (by omega) hg1_diff
          have hc3 : 3 ≤ c.card := by
            have hsum_w : w + (Mb - mc) = g1 * (c.card - 1) := by omega
            have : g1 * 2 ≤ g1 * (c.card - 1) := by omega
            have : 2 ≤ c.card - 1 := Nat.le_of_mul_le_mul_left this (by omega)
            omega
          rcases Multiset.exists_mem_of_ne_zero hcer_ne with ⟨y0, hy0_in⟩
          have hy0_eq : y0 = g1 := hall_g1 y0 hy0_in
          have hy0_c : y0 ∈ c := Multiset.mem_of_mem_erase hy0_in
          have hy0_lt_Mb : y0 < Mb := by have := hc_pos mc hmc_in; omega
          have hgap_y0 : n - 1 ≤ d - y0 := by
            have hmc_pos : 1 ≤ mc := hc_pos mc hmc_in
            by_cases hg1_2 : g1 = 2
            · have hw4 : 4 ≤ w := by
                rcases hg1_w with ⟨k, hk⟩; rw [hg1_2] at hk; omega
              have hsum_w : w + (Mb - mc) = 2 * (c.card - 1) := by rw [← hg1_2]; omega
              have hc4 : 4 ≤ c.card := by omega
              omega
            · have hg1_3 : 3 ≤ g1 := by omega
              have h1 : g1 * (c.card - 1) = g1 + g1 * (c.card - 2) := by
                conv_lhs => rw [show c.card - 1 = 1 + (c.card - 2) by omega]
                rw [mul_add, mul_one]
              have h2 : 3 * (c.card - 2) ≤ g1 * (c.card - 2) := Nat.mul_le_mul_right _ hg1_3
              omega
          set g2 := ((w ::ₘ (Mb - y0) ::ₘ b_rem.erase Mb) + c.erase y0).gcd
          have hg2_eq1 : g2 = 1 := by
            have hcer2_ne : (c.erase mc).erase y0 ≠ 0 :=
              Multiset.card_pos.mp (by
                rw [Multiset.card_erase_of_mem hy0_in, Multiset.card_erase_of_mem hmc_in,
                  Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]; omega)
            rcases Multiset.exists_mem_of_ne_zero hcer2_ne with ⟨z0, hz0_in⟩
            have hz0_cer : z0 ∈ c.erase mc := Multiset.mem_of_mem_erase hz0_in
            have hz0_eq : z0 = g1 := hall_g1 z0 hz0_cer
            have hz0_ery0 : z0 ∈ c.erase y0 := by
              rw [Multiset.erase_comm] at hz0_in; exact Multiset.mem_of_mem_erase hz0_in
            have hg2_dvd_g1 : g2 ∣ g1 := by
              rw [← hz0_eq]
              exact Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz0_ery0))
            have hmc_ne_y0 : mc ≠ y0 := fun h => hg1_ndvd_mc (by rw [h, hy0_eq])
            have hmc_ery0 : mc ∈ c.erase y0 := (Multiset.mem_erase_of_ne hmc_ne_y0).mpr hmc_in
            have hg2_mc : g2 ∣ mc := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hmc_ery0))
            have hg2_Mb : g2 ∣ Mb := by
              have hadd : (Mb - mc) + mc = Mb := Nat.sub_add_cancel (by omega)
              rw [← hadd]; exact Nat.dvd_add (dvd_trans hg2_dvd_g1 hg1_diff) hg2_mc
            have hall : ∀ x ∈ (w ::ₘ b_rem) + c, g2 ∣ x := by
              intro x hx
              rw [hb_single] at hx
              simp only [Multiset.mem_add, Multiset.mem_cons, Multiset.mem_singleton] at hx
              rcases hx with (rfl | rfl) | h2
              · exact dvd_trans hg2_dvd_g1 hg1_w
              · exact hg2_Mb
              · by_cases hxmc : x = mc
                · subst hxmc; exact hg2_mc
                · exact dvd_trans hg2_dvd_g1 (hg1_cr x ((Multiset.mem_erase_of_ne hxmc).mpr h2))
            have hd := Multiset.dvd_gcd.mpr hall
            rw [hg1] at hd
            exact Nat.eq_one_of_dvd_one hd
          have hg2_ok : g2 * (n - 2) ≤ d - y0 := by rw [hg2_eq1, one_mul]; omega
          exact Or.inr (Or.inr ⟨y0, hy0_c, Mb, hMb_in, hy0_lt_Mb, hgap_y0, hg2_ok⟩)
        · have hbr2 : 2 ≤ b_rem.card := by have := Multiset.card_pos.mpr hbr_ne; omega
          have hber_ne : b_rem.erase Mb ≠ 0 :=
            Multiset.card_pos.mp (by rw [Multiset.card_erase_of_mem hMb_in, Nat.pred_eq_sub_one]; omega)
          rcases Multiset.exists_mem_of_ne_zero hber_ne with ⟨x0, hx0_in⟩
          have hx0_br : x0 ∈ b_rem := Multiset.mem_of_mem_erase hx0_in
          have hmc_lt_x0 : mc < x0 := by
            have hle := le_trans hmc_mb (hmb_le x0 hx0_br)
            have hne : mc ≠ x0 := fun h => hg1_ndvd_mc (h ▸ hg1_br x0 hx0_in)
            omega
          set g2 := ((w ::ₘ (x0 - mc) ::ₘ b_rem.erase x0) + c.erase mc).gcd
          have hg2_ok : g2 * (n - 2) ≤ d - mc := by
            by_cases hg2_1 : g2 ≤ 1
            · have h1 := Nat.mul_le_mul_right (n - 2) hg2_1; simp only [one_mul] at h1; omega
            · have hg2_ge2 : 2 ≤ g2 := by omega
              have hMb_ne_x0 : Mb ≠ x0 := by
                intro heq
                have hdMb : g1 ∣ Mb := heq ▸ hg1_br x0 hx0_in
                have hadd : (Mb - mc) + mc = Mb := Nat.sub_add_cancel (by omega)
                exact hg1_ndvd_mc ((Nat.dvd_add_right hg1_diff).mp (hadd.symm ▸ hdMb))
              have hMb_erx0 : Mb ∈ b_rem.erase x0 := (Multiset.mem_erase_of_ne hMb_ne_x0).mpr hMb_in
              have hg2_w : g2 ∣ w :=
                Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
              have hg2_diff : g2 ∣ (x0 - mc) :=
                Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))
              have hg2_Mb : g2 ∣ Mb :=
                Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hMb_erx0))))
              have hg2_cr : ∀ y ∈ c.erase mc, g2 ∣ y := fun y hy =>
                Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy))
              have hcop : Nat.Coprime g1 g2 := by
                rw [Nat.coprime_iff_gcd_eq_one]
                set p := Nat.gcd g1 g2
                have hp1 : p ∣ g1 := Nat.gcd_dvd_left g1 g2
                have hp2 : p ∣ g2 := Nat.gcd_dvd_right g1 g2
                have hpMb : p ∣ Mb := dvd_trans hp2 hg2_Mb
                have hpdiff : p ∣ (Mb - mc) := dvd_trans hp1 hg1_diff
                have hpmc : p ∣ mc := by
                  have hadd : (Mb - mc) + mc = Mb := Nat.sub_add_cancel (by omega)
                  exact (Nat.dvd_add_right hpdiff).mp (hadd.symm ▸ hpMb)
                have hall : ∀ x ∈ (w ::ₘ b_rem) + c, p ∣ x := by
                  intro x hx
                  simp only [Multiset.mem_add, Multiset.mem_cons] at hx
                  rcases hx with (rfl | h1) | h2
                  · exact dvd_trans hp1 hg1_w
                  · by_cases hxMb : x = Mb
                    · subst hxMb; exact hpMb
                    · exact dvd_trans hp1 (hg1_br x ((Multiset.mem_erase_of_ne hxMb).mpr h1))
                  · by_cases hxmc : x = mc
                    · subst hxmc; exact hpmc
                    · exact dvd_trans hp1 (hg1_cr x ((Multiset.mem_erase_of_ne hxmc).mpr h2))
                have hd := Multiset.dvd_gcd.mpr hall
                rw [hg1] at hd
                exact Nat.eq_one_of_dvd_one hd
              have hw_ge : g1 * g2 ≤ w :=
                dvd_le_of_pos (by omega) (hcop.mul_dvd_of_dvd_of_dvd hg1_w hg2_w)
              have hbr2_ge : ∀ x ∈ (b_rem.erase Mb).erase x0, g1 * g2 ≤ x := fun x hx => by
                have hx1 : x ∈ b_rem.erase Mb := Multiset.mem_of_mem_erase hx
                have hx2 : x ∈ b_rem.erase x0 := by
                  rw [Multiset.erase_comm] at hx; exact Multiset.mem_of_mem_erase hx
                exact dvd_le_of_pos (hbr_pos x (Multiset.mem_of_mem_erase hx1))
                  (hcop.mul_dvd_of_dvd_of_dvd (hg1_br x hx1)
                    (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx2))))))
              have hcr_ge : ∀ y ∈ c.erase mc, g1 * g2 ≤ y := fun y hy =>
                dvd_le_of_pos (hc_pos y (Multiset.mem_of_mem_erase hy))
                  (hcop.mul_dvd_of_dvd_of_dvd (hg1_cr y hy) (hg2_cr y hy))
              have hs_b : (b_rem.card - 2) * (g1 * g2) ≤ ((b_rem.erase Mb).erase x0).sum := by
                have hb2_eq : ((b_rem.erase Mb).erase x0).card = b_rem.card - 2 := by
                  rw [Multiset.card_erase_of_mem hx0_in, Multiset.card_erase_of_mem hMb_in,
                    Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]; omega
                rw [← hb2_eq]; exact multiset_sum_ge_mul_card hbr2_ge
              have hs_c : (c.card - 1) * (g1 * g2) ≤ (c.erase mc).sum := by
                rw [← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem hmc_in]; exact multiset_sum_ge_mul_card hcr_ge
              have hb_sum_eq : Mb + x0 + ((b_rem.erase Mb).erase x0).sum = d - w := by
                have h1 := congrArg Multiset.sum (Multiset.cons_erase hMb_in)
                have h2 := congrArg Multiset.sum (Multiset.cons_erase hx0_in)
                rw [Multiset.sum_cons] at h1 h2; omega
              have hc_sum_eq : mc + (c.erase mc).sum = d := by
                have := congrArg Multiset.sum (Multiset.cons_erase hmc_in)
                rw [hcsum, Multiset.sum_cons] at this; exact this
              have hMb_ge_g2 : g2 ≤ Mb := dvd_le_of_pos (hbr_pos Mb hMb_in) hg2_Mb
              have hx0mc_ge_g2 : g2 ≤ x0 - mc := dvd_le_of_pos (by omega) hg2_diff
              have h2g2_le : 2 * g2 ≤ g1 * g2 := Nat.mul_le_mul_right g2 hg1_ge2
              have hsb2 : (b_rem.card - 2) * (2 * g2) ≤ ((b_rem.erase Mb).erase x0).sum :=
                le_trans (Nat.mul_le_mul_left _ h2g2_le) hs_b
              have hsc2 : (c.card - 1) * (2 * g2) ≤ (c.erase mc).sum :=
                le_trans (Nat.mul_le_mul_left _ h2g2_le) hs_c
              have hside_b : b_rem.card * (2 * g2) ≤ d - mc := by
                have h1 : b_rem.card * (2 * g2) = (b_rem.card - 2) * (2 * g2) + 2 * g2 + 2 * g2 := by
                  conv_lhs => rw [show b_rem.card = (b_rem.card - 2) + 1 + 1 by omega]
                  rw [Nat.add_mul, Nat.add_mul, one_mul]
                omega
              have hside_c : (c.card - 1) * (2 * g2) ≤ d - mc := by omega
              have hsum_sides : (n - 2) * (2 * g2) ≤ 2 * (d - mc) := by
                have hcard_eq : b_rem.card + (c.card - 1) = n - 2 := by omega
                rw [← hcard_eq, Nat.add_mul]; omega
              have hmul_eq : 2 * (g2 * (n - 2)) = (n - 2) * (2 * g2) := by ring
              omega
          exact Or.inr (Or.inr ⟨mc, hmc_in, x0, hx0_br, hmc_lt_x0, hgap, hg2_ok⟩)
    · exfalso
      have hMb_le_mc : Mb ≤ mc := by omega
      have hmb_le_Mb : mb ≤ Mb := hmb_le Mb hMb_in
      have hmc_le_Mc : mc ≤ Mc := hmc_le Mc hMc_in
      have hMc_le_mb : Mc ≤ mb := by omega
      have hall_br : ∀ x ∈ b_rem, x = mb := fun x hx => by
        have := hmb_le x hx; have := hMb_ge x hx; omega
      have hall_c : ∀ y ∈ c, y = mb := fun y hy => by
        have := hmc_le y hy; have := hMc_ge y hy; omega
      have hbr_sum : b_rem.sum = mb * b_rem.card := by
        have h1 : b_rem = Multiset.replicate b_rem.card mb := Multiset.eq_replicate.mpr ⟨rfl, hall_br⟩
        conv_lhs => rw [h1]; simp [mul_comm]
      have hc_sum : c.sum = mb * c.card := by
        have h1 : c = Multiset.replicate c.card mb := Multiset.eq_replicate.mpr ⟨rfl, hall_c⟩
        conv_lhs => rw [h1]; simp [mul_comm]
      have hmb_dvd_w : mb ∣ w := by
        have hsub : w = mb * (c.card - b_rem.card) := by
          rw [Nat.mul_sub_left_distrib]; omega
        exact ⟨c.card - b_rem.card, hsub⟩
      have hall_dvd : ∀ x ∈ (w ::ₘ b_rem) + c, mb ∣ x := by
        intro x hx
        simp only [Multiset.mem_add, Multiset.mem_cons] at hx
        rcases hx with (rfl | h1) | h2
        · exact hmb_dvd_w
        · rw [hall_br x h1]
        · rw [hall_c x h2]
      have hmb_dvd1 : mb ∣ 1 := by rw [← hg1]; exact Multiset.dvd_gcd.mpr hall_dvd
      have hmb_eq1 : mb = 1 := Nat.eq_one_of_dvd_one hmb_dvd1
      have hbr_c : 1 ≤ b_rem.card := Multiset.card_pos.mpr hbr_ne
      rw [hmb_eq1, one_mul] at hc_sum
      omega

private lemma universal_multiTree_digonAt :
    ∀ (n : ℕ) {d w : ℕ} {b_rem c : Multiset ℕ},
    b_rem.card + 1 + c.card = n → c ≠ 0 → 2 ≤ w →
    (∀ x ∈ b_rem, 0 < x) → (∀ y ∈ c, 0 < y) →
    w + b_rem.sum = d → c.sum = d → n ≤ d →
    ((w ::ₘ b_rem) + c).gcd * (n - 1) ≤ d →
    (3 ≤ w ∨ (∃ y ∈ c, 3 ≤ y) ∨ n = 2) →
    HasMultiTreeDigonAt d (w ::ₘ b_rem) c w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d w b_rem c hn hc0 hw2 hbr_pos hc_pos hbsum hcsum hn_le hgd hcond
    have hbc_ne : (w ::ₘ b_rem) + c ≠ 0 := by
      intro h; have := congrArg Multiset.card h; simp at this
    have hbc_pos : ∀ x ∈ (w ::ₘ b_rem) + c, 0 < x := fun x hx => by
      simp only [Multiset.mem_add, Multiset.mem_cons] at hx
      rcases hx with (rfl | h1) | h2
      · omega
      · exact hbr_pos x h1
      · exact hc_pos x h2
    set g := ((w ::ₘ b_rem) + c).gcd
    have hg_pos : 0 < g := multiset_gcd_pos hbc_ne hbc_pos
    by_cases hg2 : 2 ≤ g
    · have hgw : g ∣ w := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
      have hgb : ∀ x ∈ w ::ₘ b_rem, g ∣ x := fun x hx =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx))
      have hgc : ∀ y ∈ c, g ∣ y := fun y hy =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy))
      have hdb := multiset_div_gcd hg_pos hgb
      have hdc := multiset_div_gcd hg_pos hgc
      have hdg : g ∣ d := by
        rw [← hcsum]; exact ⟨(c.map (· / g)).sum, by rw [← hdc.2, mul_comm]⟩
      set b' := (w ::ₘ b_rem).map (· / g)
      set c' := c.map (· / g)
      set d' := d / g
      have hb'sum : b'.sum = d' := by
        apply Nat.eq_of_mul_eq_mul_right hg_pos
        rw [hdb.2, Multiset.sum_cons, hbsum, Nat.div_mul_cancel hdg]
      have hc'sum : c'.sum = d' := by
        apply Nat.eq_of_mul_eq_mul_right hg_pos
        rw [hdc.2, hcsum, Nat.div_mul_cancel hdg]
      have hb'pos : ∀ y ∈ b', 0 < y := fun y hy => by
        rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
        have hxpos : 0 < x := by
          rcases Multiset.mem_cons.mp hx with rfl | h1
          · omega
          · exact hbr_pos x h1
        exact Nat.div_pos (Nat.le_of_dvd hxpos (hgb x hx)) hg_pos
      have hc'pos : ∀ y ∈ c', 0 < y := fun y hy => by
        rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact Nat.div_pos (Nat.le_of_dvd (hc_pos x hx) (hgc x hx)) hg_pos
      have hgd' : (b' + c').gcd * (b'.card + c'.card - 1) ≤ d' := by
        have hgcd1 : (b' + c').gcd = 1 := by
          apply Nat.eq_one_of_dvd_one
          have hall : ∀ x ∈ (w ::ₘ b_rem) + c, g * (b' + c').gcd ∣ x := by
            intro x hx
            have hgx : g ∣ x := Multiset.gcd_dvd hx
            have hx_in : x / g ∈ b' + c' := by
              rcases Multiset.mem_add.mp hx with h | h
              · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
              · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
            have h3 := Nat.mul_dvd_mul_left g (Multiset.gcd_dvd hx_in)
            rwa [Nat.mul_div_cancel' hgx] at h3
          have h5 : g * (b' + c').gcd ≤ g := Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hall)
          have hle1 : (b' + c').gcd ≤ 1 :=
            Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b' + c').gcd ≤ g * 1) hg_pos
          have hpos' : 0 < (b' + c').gcd := multiset_gcd_pos (by simp [b', c']) (fun y hy => by
            rcases Multiset.mem_add.mp hy with h | h; exact hb'pos y h; exact hc'pos y h)
          have : (b' + c').gcd = 1 := by omega
          rw [this]
        rw [hgcd1, one_mul]
        have hcard_eq : b'.card + c'.card = n := by simp [b', c']; omega
        rw [hcard_eq]
        have : g * (n - 1) ≤ g * d' := by rwa [Nat.mul_div_cancel' hdg]
        exact Nat.le_of_mul_le_mul_left this hg_pos
      have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd (by omega) hdg) hg_pos
      have hmt := universal_multiTree (b'.card + c'.card) rfl (by simp [b']) (by simp [c', hc0])
        hb'pos hc'pos hb'sum hc'sum hgd'
      have hw'_mem : w / g ∈ b' := Multiset.mem_map_of_mem _ (Multiset.mem_cons_self _ _)
      have hinf := multiTree_inflate_digonAt hd'_pos hg2 hw'_mem hmt
      rw [hdb.1, hdc.1, Nat.mul_div_cancel' hgw] at hinf
      exact digonAt_cast (Nat.div_mul_cancel hdg) hinf
    · have hg1 : ((w ::ₘ b_rem) + c).gcd = 1 := by omega
      by_cases hbr0 : b_rem = 0
      · subst hbr0
        have hw_eq : w = d := by simpa using hbsum
        subst hw_eq
        have hcard_c : 1 + c.card = n := by simpa using hn
        by_cases hc1 : c.card = 1
        · exfalso
          rcases Multiset.card_eq_one.mp hc1 with ⟨y, hy⟩
          rw [hy, Multiset.sum_singleton] at hcsum
          subst y
          have hdvd : w ∣ ((w ::ₘ (0 : Multiset ℕ)) + {w}).gcd := by
            apply Multiset.dvd_gcd.mpr
            intro x hx; simp at hx; rw [hx]
          rw [hy] at hg1
          rw [hg1] at hdvd
          have := Nat.eq_one_of_dvd_one hdvd; omega
        · have hc2 : 2 ≤ c.card := by have := Multiset.card_pos.mpr hc0; omega
          have hex_y2 : ∃ y0 ∈ c, 2 ≤ y0 := by
            by_contra hall1
            push Not at hall1
            have h1 : ∀ y ∈ c, y = 1 := fun y hy => by have := hc_pos y hy; have := hall1 y hy; omega
            have hcs : c.sum = c.card := by
              have hrep : c = Multiset.replicate c.card 1 := Multiset.eq_replicate.mpr ⟨rfl, h1⟩
              conv_lhs => rw [hrep]; simp
            omega
          rcases hex_y2 with ⟨y0, hy0_in, hy0_2⟩
          set c_er := c.erase y0
          have hc1_sum : ((y0 - 1) ::ₘ c_er).sum = w - 1 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hy0_in)
            rw [hcsum, Multiset.sum_cons] at this
            simp only [Multiset.sum_cons, c_er]; omega
          have hc1_card : ((y0 - 1) ::ₘ c_er).card = c.card := by
            simp only [Multiset.card_cons, c_er, Multiset.card_erase_of_mem hy0_in, Nat.pred_eq_sub_one]; omega
          have hmt := universal_multiTree (1 + c.card) (by simp [hc1_card])
            (d := w - 1) (b := {w - 1}) (c := (y0 - 1) ::ₘ c_er)
            (by simp) (by simp)
            (fun x hx => by simp at hx; omega)
            (fun y hy => by
              rcases Multiset.mem_cons.mp hy with rfl | h1
              · omega
              · exact hc_pos y (Multiset.mem_of_mem_erase h1))
            (by simp) hc1_sum
            (by
              have hcard_mt : ({w - 1} : Multiset ℕ).card + ((y0 - 1) ::ₘ c_er).card - 1 = c.card := by
                rw [Multiset.card_singleton, hc1_card]; omega
              rw [hcard_mt]
              set g' := (({w - 1} : Multiset ℕ) + ((y0 - 1) ::ₘ c_er)).gcd
              have hge : ∀ y ∈ (y0 - 1) ::ₘ c_er, g' ≤ y := fun y hy => by
                have hypos : 0 < y := by
                  rcases Multiset.mem_cons.mp hy with rfl | h1
                  · omega
                  · exact hc_pos y (Multiset.mem_of_mem_erase h1)
                exact dvd_le_of_pos hypos (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy)))
              have hsm := multiset_sum_ge_mul_card hge
              rw [hc1_card, hc1_sum, mul_comm] at hsm
              exact hsm)
          rcases hmt with ⟨x, y, z, gf, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
          have hy0_mem_z : y0 - 1 ∈ fullCycleType z := by rw [hfz]; simp
          rcases exists_mem_oL_of_mem_fullCycleType hy0_mem_z with ⟨u, hzu⟩
          have hyu : oL y u = w - 1 := by
            have hm : oL y u ∈ fullCycleType y := oL_mem_fullCycleType y u
            rw [hfy, Multiset.mem_singleton] at hm; exact hm
          rcases lift_opA hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, _, _, _⟩
          let t := swap u.succ (0 : Fin (w - 1 + 1))
          let x1 := t * ext0 x * t
          let y1 := t * ext0 y
          let z1 := ext0 z * t
          have hsc_x1 : ∀ a b : Fin (w - 1), x1.SameCycle (t a.succ) (t b.succ) ↔ x.SameCycle a b := by
            intro a b
            rw [show x1 = t * ext0 x * t⁻¹ from by simp [x1, t]]
            constructor
            · intro hs
              have h1 : (ext0 x).SameCycle a.succ b.succ := by
                rcases hs with ⟨m, hm⟩; refine ⟨m, ?_⟩
                rw [conj_zpow] at hm; have := congrArg t hm; simpa [t] using this
              exact (ext0_sameCycle_succ x a b).mp h1
            · intro hs
              rcases (ext0_sameCycle_succ x a b).mpr hs with ⟨m, hm⟩
              exact ⟨m, by rw [conj_zpow]; simp [t, hm]⟩
          have hoL_x1 : ∀ a : Fin (w - 1), oL x1 (t a.succ) = oL x a := by
            intro a
            have hconj : x1 = t * ext0 x * t⁻¹ := by simp [x1, t]
            have horb : orbSet x1 (t a.succ) = (orbSet (ext0 x) a.succ).image t := by
              ext v; simp only [mem_orbSet, Finset.mem_image]
              constructor
              · intro hv; refine ⟨t v, ?_, by simp [t]⟩
                rcases hv with ⟨m, hm⟩; refine ⟨m, ?_⟩
                rw [hconj, conj_zpow] at hm; have := congrArg t hm; simpa [t] using this
              · rintro ⟨v0, hv0, rfl⟩; rcases hv0 with ⟨m, hm⟩
                exact ⟨m, by rw [hconj, conj_zpow]; simp [t, hm]⟩
            rw [oL, horb, Finset.card_image_of_injective _ t.injective]
            exact ext0_oL_succ x a
          have hy1_0 : y1 0 = u.succ := by simp [y1, t, ext0_zero]
          have hx1_fix : x1 (y1 0) = y1 0 := by rw [hy1_0]; simp [x1, t, ext0_zero]
          have hfx1' : fullCycleType x1 =
              (({w} : Multiset ℕ).card + c.card - 1) ::ₘ
                Multiset.replicate (w - 1 + 1 - (({w} : Multiset ℕ).card + c.card - 1)) 1 := by
            have hc_eq : ({w - 1} : Multiset ℕ).card + ((y0 - 1) ::ₘ c_er).card - 1 = c.card := by
              rw [Multiset.card_singleton, hc1_card]; omega
            have hc_eq2 : ({w} : Multiset ℕ).card + c.card - 1 = c.card := by simp
            rw [hfx1, hfx, hc_eq, hc_eq2]
            have hrep : Multiset.replicate (w - 1 - c.card) 1 + {1} =
                Multiset.replicate (w - 1 + 1 - c.card) 1 := by
              rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
            rw [Multiset.cons_add, hrep]
          have hfy1' : fullCycleType y1 = {w} := by
            rw [hfy, hyu] at hfy1
            have h2 : fullCycleType y1 + {w - 1} = {w} + {w - 1} := by
              rw [hfy1, (by omega : w - 1 + 1 = w)]; exact add_comm _ _
            exact add_right_cancel h2
          have hfz1' : fullCycleType z1 = c := by
            rw [hfz, hzu] at hfz1
            have h2 : fullCycleType z1 + {y0 - 1} = (y0 ::ₘ c_er) + {y0 - 1} := by
              rw [hfz1, (by omega : y0 - 1 + 1 = y0)]
              simp only [← Multiset.singleton_add]; abel
            have h3 := add_right_cancel h2
            rw [h3]; exact Multiset.cons_erase hy0_in
          have hy1_oL0 : oL y1 0 = w := by
            have hm : oL y1 0 ∈ fullCycleType y1 := oL_mem_fullCycleType y1 0
            rw [hfy1', Multiset.mem_singleton] at hm; exact hm
          have hres : HasMultiTreeDigonAt (w - 1 + 1) {w} c w := by
            refine ⟨x1, y1, z1, t gf.succ, 0, hxyz1, htr1, ?_, hfx1', hfy1', hfz1', hy1_oL0,
              (oL_eq_one_iff x1 (y1 0)).mpr hx1_fix, ?_, ?_⟩
            · rw [hoL_x1, hgoL]
              simp only [Multiset.card_singleton, hc1_card]
            · intro v
              rcases hyf u with ⟨e, _, he_face⟩
              refine ⟨e.succ, ?_, ?_⟩
              · have hall_y : ∀ a b : Fin (w - 1 + 1), y1.SameCycle a b := by
                  intro a b
                  have hcard_orb : (orbSet y1 a).card = w - 1 + 1 := by
                    have := oL_mem_fullCycleType y1 a
                    rw [hfy1', Multiset.mem_singleton] at this
                    show oL y1 a = w - 1 + 1; omega
                  have huniv : orbSet y1 a = Finset.univ :=
                    Finset.eq_univ_of_card _ (by rw [hcard_orb, Fintype.card_fin])
                  have hb_mem : b ∈ orbSet y1 a := by rw [huniv]; exact Finset.mem_univ b
                  exact mem_orbSet.mp hb_mem
                exact hall_y v e.succ
              · have hye : y1 e.succ = t (y e).succ := by simp [y1, ext0_succ]
                rw [hye]; exact (hsc_x1 gf (y e)).mpr he_face
            · intro v
              refine Fin.cases ?_ (fun i => ?_) v
              · rcases hzf u with ⟨e, he_sc, he_face⟩
                refine ⟨e.succ, ?_, ?_⟩
                · have hu0 : z1.SameCycle u.succ 0 := ⟨1, by simp [z1, t, ext0_zero]⟩
                  exact hu0.symm.trans ((sameCycle_mul_swap_zero_iff z u u e).mpr he_sc)
                · have hye : y1 e.succ = t (y e).succ := by simp [y1, ext0_succ]
                  rw [hye]; exact (hsc_x1 gf (y e)).mpr he_face
              · rcases hzf i with ⟨e, he_sc, he_face⟩
                refine ⟨e.succ, (sameCycle_mul_swap_zero_iff z u i e).mpr he_sc, ?_⟩
                have hye : y1 e.succ = t (y e).succ := by simp [y1, ext0_succ]
                rw [hye]; exact (hsc_x1 gf (y e)).mpr he_face
          exact digonAt_cast (by omega) hres
      · by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨y0, hy0⟩
          rw [hy0, Multiset.sum_singleton] at hcsum
          subst y0
          have hw_lt : w < d := by
            rcases Multiset.exists_mem_of_ne_zero hbr0 with ⟨x0, hx0⟩
            have := Multiset.le_sum_of_mem hx0
            have := hbr_pos x0 hx0; omega
          have hmt := universal_multiTree (b_rem.card + 1) (by simp)
            (d := d - w) (b := b_rem) (c := {d - w})
            hbr0 (by simp) hbr_pos (fun y hy => by simp at hy; omega) (by omega) (by simp)
            (by
              have hcard_mt : b_rem.card + ({d - w} : Multiset ℕ).card - 1 = b_rem.card := by simp
              rw [hcard_mt]
              set g' := (b_rem + {d - w}).gcd
              have hge : ∀ x ∈ b_rem, g' ≤ x := fun x hx =>
                dvd_le_of_pos (hbr_pos x hx) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx)))
              have hsm := multiset_sum_ge_mul_card hge
              rw [mul_comm] at hsm; omega)
          have hbr_le_dw : b_rem.card + (0 : Multiset ℕ).card ≤ d - w := by
            have := multiset_sum_ge_mul_card (m := 1) (s := b_rem) (fun x hx => hbr_pos x hx)
            simp at this ⊢; omega
          have hres := multiTree_attach_white_creates_digon (d := d - w) (w := w) (y0 := d)
            (b := b_rem) (c := 0) hw2 hw_lt hbr_le_dw hmt
          rw [hy0]
          exact digonAt_cast (by omega) hres
        · have hc2 : 2 ≤ c.card := by have := Multiset.card_pos.mpr hc0; omega
          have hbr_c : 1 ≤ b_rem.card := Multiset.card_pos.mpr hbr0
          have hn4 : 4 ≤ n := by omega
          by_cases hw3 : 3 ≤ w
          · rcases digonAt_step_w3 hn hbr0 hc2 hw3 hbr_pos hc_pos hbsum hcsum hn_le hg1 with
              ⟨v, hv_in, hw_lt_v, hgd_next⟩ |
              ⟨u, hu_in, v, hv_in, hu_lt_v, hgap, hgd_next⟩ |
              ⟨u, hu_in, v, hv_in, hu_lt_v, hgap, hgd_next⟩
            · set c_er := c.erase v
              have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hv_in
              have hcer_sum : ((v - w) ::ₘ c_er).sum = d - w := by
                have := congrArg Multiset.sum (Multiset.cons_erase hv_in)
                rw [hcsum, Multiset.sum_cons] at this
                simp only [Multiset.sum_cons, c_er]; omega
              have hmt := universal_multiTree (n - 1) (by simp [hcer_card]; omega)
                (d := d - w) (b := b_rem) (c := (v - w) ::ₘ c_er)
                hbr0 (by simp) hbr_pos
                (fun y hy => by
                  rcases Multiset.mem_cons.mp hy with rfl | h1
                  · omega
                  · exact hc_pos y (Multiset.mem_of_mem_erase h1))
                (by omega) hcer_sum
                (by
                  have hcard_eq : b_rem.card + ((v - w) ::ₘ c_er).card - 1 = n - 2 := by
                    simp [hcer_card]; omega
                  rw [hcard_eq]; exact hgd_next)
              have hk_le_dw : b_rem.card + c_er.card ≤ d - w := by
                have hg'_pos : 0 < (b_rem + ((v - w) ::ₘ c_er)).gcd :=
                  multiset_gcd_pos (by simp) (fun z hz => by
                    rcases Multiset.mem_add.mp hz with h | h
                    · exact hbr_pos z h
                    · rcases Multiset.mem_cons.mp h with rfl | h1
                      · omega
                      · exact hc_pos z (Multiset.mem_of_mem_erase h1))
                have h1 := Nat.mul_le_mul_right (n - 2) (show 1 ≤ _ from hg'_pos)
                rw [one_mul] at h1; omega
              have hres := multiTree_attach_white_creates_digon (d := d - w) (w := w) (y0 := v)
                (b := b_rem) (c := c_er) hw2 hw_lt_v hk_le_dw hmt
              have hv_le_d : v ≤ d := hcsum ▸ Multiset.le_sum_of_mem hv_in
              have hcast := digonAt_cast (by omega : d - w + w = d) hres
              rw [Multiset.cons_erase hv_in] at hcast
              exact hcast
            · set b_er := b_rem.erase u
              set c_er := c.erase v
              have hber_card : b_er.card = b_rem.card - 1 := Multiset.card_erase_of_mem hu_in
              have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hv_in
              have hber_sum : w + b_er.sum = d - u := by
                have := congrArg Multiset.sum (Multiset.cons_erase hu_in)
                rw [Multiset.sum_cons] at this; dsimp only [b_er]; omega
              have hcer_sum : ((v - u) ::ₘ c_er).sum = d - u := by
                have := congrArg Multiset.sum (Multiset.cons_erase hv_in)
                rw [hcsum, Multiset.sum_cons] at this
                simp only [Multiset.sum_cons, c_er]; omega
              have hsub := ih (n - 1) (by omega) (d := d - u) (w := w) (b_rem := b_er) (c := (v - u) ::ₘ c_er)
                (by simp [hber_card, hcer_card]; omega) (by simp) hw2
                (fun x hx => hbr_pos x (Multiset.mem_of_mem_erase hx))
                (fun y hy => by
                  rcases Multiset.mem_cons.mp hy with rfl | h1
                  · omega
                  · exact hc_pos y (Multiset.mem_of_mem_erase h1))
                hber_sum hcer_sum hgap
                (by rw [show n - 1 - 1 = n - 2 by omega]; exact hgd_next) (Or.inl hw3)
              have hatt := digonAt_preserve_attach_white (d := d - u) (m := u) (y0 := v) (w := w)
                (b := w ::ₘ b_er) (c := c_er) (hbr_pos u hu_in) hu_lt_v
                (by simp [hber_card, hcer_card]; omega) (by simp [hber_card, hcer_card]; omega) hsub
              have hu_le_d : u ≤ d := by
                have := Multiset.le_sum_of_mem hu_in; omega
              have hcast := digonAt_cast (by omega : d - u + u = d) hatt
              rw [Multiset.cons_swap u w b_er, Multiset.cons_erase hu_in, Multiset.cons_erase hv_in] at hcast
              exact hcast
            · set b_er := b_rem.erase v
              set c_er := c.erase u
              have hber_card : b_er.card = b_rem.card - 1 := Multiset.card_erase_of_mem hv_in
              have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hu_in
              have hcer_ne : c_er ≠ 0 := Multiset.card_pos.mp (by omega)
              have hber_sum : w + ((v - u) ::ₘ b_er).sum = d - u := by
                have := congrArg Multiset.sum (Multiset.cons_erase hv_in)
                rw [Multiset.sum_cons] at this; simp only [Multiset.sum_cons, b_er]; omega
              have hcer_sum : c_er.sum = d - u := by
                have := congrArg Multiset.sum (Multiset.cons_erase hu_in)
                rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
              have hsub := ih (n - 1) (by omega) (d := d - u) (w := w) (b_rem := (v - u) ::ₘ b_er) (c := c_er)
                (by simp [hber_card, hcer_card]; omega) hcer_ne hw2
                (fun x hx => by
                  rcases Multiset.mem_cons.mp hx with rfl | h1
                  · omega
                  · exact hbr_pos x (Multiset.mem_of_mem_erase h1))
                (fun y hy => hc_pos y (Multiset.mem_of_mem_erase hy))
                hber_sum hcer_sum hgap
                (by rw [show n - 1 - 1 = n - 2 by omega]; exact hgd_next) (Or.inl hw3)
              have hsw : w ::ₘ (v - u) ::ₘ b_er = (v - u) ::ₘ w ::ₘ b_er := Multiset.cons_swap _ _ _
              rw [hsw] at hsub
              have hatt := digonAt_preserve_attach_black_other (d := d - u) (m := u) (x0 := v) (w := w)
                (b := w ::ₘ b_er) (c := c_er) (hc_pos u hu_in) hu_lt_v (Multiset.mem_cons_self _ _)
                (by simp [hber_card, hcer_card]; omega) (by simp [hber_card, hcer_card]; omega) hsub
              have hu_le_d : u ≤ d := hcsum ▸ Multiset.le_sum_of_mem hu_in
              have hcast := digonAt_cast (by omega : d - u + u = d) hatt
              rw [Multiset.cons_swap v w b_er, Multiset.cons_erase hv_in, Multiset.cons_erase hu_in] at hcast
              exact hcast
          · have hw_eq2 : w = 2 := by omega
            subst hw_eq2
            have hc3 : ∃ y ∈ c, 3 ≤ y := by
              rcases hcond with h | h | h
              · omega
              · exact h
              · omega
            rcases digonAt_step_w2 hn hbr0 hc2 hbr_pos hc_pos hbsum hcsum hn_le hg1 hc3 with
              ⟨v, hv_in, hw_lt_v, hgd_next⟩ |
              ⟨u, hu_in, v, hv_in, hu_lt_v, hgap, hgd_next, hc3_next⟩ |
              ⟨u, hu_in, v, hv_in, hu_lt_v, hgap, hgd_next, hc3_next⟩
            · set c_er := c.erase v
              have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hv_in
              have hcer_sum : ((v - 2) ::ₘ c_er).sum = d - 2 := by
                have := congrArg Multiset.sum (Multiset.cons_erase hv_in)
                rw [hcsum, Multiset.sum_cons] at this; simp only [Multiset.sum_cons, c_er]; omega
              have hmt := universal_multiTree (n - 1) (by simp [hcer_card]; omega)
                (d := d - 2) (b := b_rem) (c := (v - 2) ::ₘ c_er)
                hbr0 (by simp) hbr_pos
                (fun y hy => by
                  rcases Multiset.mem_cons.mp hy with rfl | h1
                  · omega
                  · exact hc_pos y (Multiset.mem_of_mem_erase h1))
                (by omega) hcer_sum
                (by
                  have hcard_eq : b_rem.card + ((v - 2) ::ₘ c_er).card - 1 = n - 2 := by
                    simp [hcer_card]; omega
                  rw [hcard_eq]; exact hgd_next)
              have hk_le_dw : b_rem.card + c_er.card ≤ d - 2 := by
                have hg'_pos : 0 < (b_rem + ((v - 2) ::ₘ c_er)).gcd :=
                  multiset_gcd_pos (by simp) (fun z hz => by
                    rcases Multiset.mem_add.mp hz with h | h
                    · exact hbr_pos z h
                    · rcases Multiset.mem_cons.mp h with rfl | h1
                      · omega
                      · exact hc_pos z (Multiset.mem_of_mem_erase h1))
                have h1 := Nat.mul_le_mul_right (n - 2) (show 1 ≤ _ from hg'_pos)
                rw [one_mul] at h1; omega
              have hres := multiTree_attach_white_creates_digon (d := d - 2) (w := 2) (y0 := v)
                (b := b_rem) (c := c_er) (by omega) hw_lt_v hk_le_dw hmt
              have hv_le_d : v ≤ d := hcsum ▸ Multiset.le_sum_of_mem hv_in
              have hcast := digonAt_cast (by omega : d - 2 + 2 = d) hres
              rw [Multiset.cons_erase hv_in] at hcast
              exact hcast
            · set b_er := b_rem.erase u
              set c_er := c.erase v
              have hber_card : b_er.card = b_rem.card - 1 := Multiset.card_erase_of_mem hu_in
              have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hv_in
              have hber_sum : 2 + b_er.sum = d - u := by
                have := congrArg Multiset.sum (Multiset.cons_erase hu_in)
                rw [Multiset.sum_cons] at this; dsimp only [b_er]; omega
              have hcer_sum : ((v - u) ::ₘ c_er).sum = d - u := by
                have := congrArg Multiset.sum (Multiset.cons_erase hv_in)
                rw [hcsum, Multiset.sum_cons] at this; simp only [Multiset.sum_cons, c_er]; omega
              have hsub := ih (n - 1) (by omega) (d := d - u) (w := 2) (b_rem := b_er) (c := (v - u) ::ₘ c_er)
                (by simp [hber_card, hcer_card]; omega) (by simp) (by omega)
                (fun x hx => hbr_pos x (Multiset.mem_of_mem_erase hx))
                (fun y hy => by
                  rcases Multiset.mem_cons.mp hy with rfl | h1
                  · omega
                  · exact hc_pos y (Multiset.mem_of_mem_erase h1))
                hber_sum hcer_sum hgap
                (by rw [show n - 1 - 1 = n - 2 by omega]; exact hgd_next) (Or.inr (Or.inl hc3_next))
              have hatt := digonAt_preserve_attach_white (d := d - u) (m := u) (y0 := v) (w := 2)
                (b := 2 ::ₘ b_er) (c := c_er) (hbr_pos u hu_in) hu_lt_v
                (by simp [hber_card, hcer_card]; omega) (by simp [hber_card, hcer_card]; omega) hsub
              have hu_le_d : u ≤ d := by have := Multiset.le_sum_of_mem hu_in; omega
              have hcast := digonAt_cast (by omega : d - u + u = d) hatt
              rw [Multiset.cons_swap u 2 b_er, Multiset.cons_erase hu_in, Multiset.cons_erase hv_in] at hcast
              exact hcast
            · set b_er := b_rem.erase v
              set c_er := c.erase u
              have hber_card : b_er.card = b_rem.card - 1 := Multiset.card_erase_of_mem hv_in
              have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hu_in
              have hcer_ne : c_er ≠ 0 := Multiset.card_pos.mp (by omega)
              have hber_sum : 2 + ((v - u) ::ₘ b_er).sum = d - u := by
                have := congrArg Multiset.sum (Multiset.cons_erase hv_in)
                rw [Multiset.sum_cons] at this; simp only [Multiset.sum_cons, b_er]; omega
              have hcer_sum : c_er.sum = d - u := by
                have := congrArg Multiset.sum (Multiset.cons_erase hu_in)
                rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
              have hsub := ih (n - 1) (by omega) (d := d - u) (w := 2) (b_rem := (v - u) ::ₘ b_er) (c := c_er)
                (by simp [hber_card, hcer_card]; omega) hcer_ne (by omega)
                (fun x hx => by
                  rcases Multiset.mem_cons.mp hx with rfl | h1
                  · omega
                  · exact hbr_pos x (Multiset.mem_of_mem_erase h1))
                (fun y hy => hc_pos y (Multiset.mem_of_mem_erase hy))
                hber_sum hcer_sum hgap
                (by rw [show n - 1 - 1 = n - 2 by omega]; exact hgd_next) (Or.inr (Or.inl hc3_next))
              have hsw : 2 ::ₘ (v - u) ::ₘ b_er = (v - u) ::ₘ 2 ::ₘ b_er := Multiset.cons_swap _ _ _
              rw [hsw] at hsub
              have hatt := digonAt_preserve_attach_black_other (d := d - u) (m := u) (x0 := v) (w := 2)
                (b := 2 ::ₘ b_er) (c := c_er) (hc_pos u hu_in) hu_lt_v (Multiset.mem_cons_self _ _)
                (by simp [hber_card, hcer_card]; omega) (by simp [hber_card, hcer_card]; omega) hsub
              have hu_le_d : u ≤ d := hcsum ▸ Multiset.le_sum_of_mem hu_in
              have hcast := digonAt_cast (by omega : d - u + u = d) hatt
              rw [Multiset.cons_swap v 2 b_er, Multiset.cons_erase hv_in, Multiset.cons_erase hu_in] at hcast
              exact hcast

private lemma base_p2_12 :
    HasEdgeAt 2 ({2}) (1 ::ₘ {1}) ({2}) 1 2 :=
  mkEdgeAt (d := 2) (w := 1) (v := 2) (by decide) (by decide) (by decide)
    (0 : Fin 2)
    []
    [[0, 1]]
    [[0, 1]]
    ![0, 1]
    ![1, 0]
    ![1, 0]
    ![[], [true]]
    ({2}) (1 ::ₘ {1}) ({2})
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- A genus-0 map with a face-gluing corner `(f₀, w₀)` and a white-disjoint untouched edge `(we, ve)`. -/
private def HasFaceAndEdge (d f₀ w₀ we ve : ℕ) (a b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u u_e : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w₀ ∧ oL x (y u) = f₀ ∧
    oL y u_e = we ∧ oL z u_e = ve ∧ ¬ y.SameCycle u u_e

private lemma mkFaceAndEdge {d f₀ w₀ we ve : ℕ}
    (hd : 0 < d) (hf : 0 < f₀) (hw : 0 < w₀) (hwe : 0 < we) (hve : 0 < ve)
    (u u_e : Fin d)
    (Ly Lz Lx : List (List (Fin d)))
    (fy fz fx : Fin d → Fin d) (paths : Fin d → List Bool)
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
    (hfx : (Lx.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (Lx.map List.length).sum) 1 = a)
    (hfy : (Ly.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (Ly.map List.length).sum) 1 = b)
    (hfz : (Lz.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (Lz.map List.length).sum) 1 = c)
    (hy_cyc : (fy^[w₀]) u = u)
    (hy_min : ∀ k : Fin w₀, 0 < k.val → (fy^[k.val]) u ≠ u)
    (hx_cyc : (fx^[f₀]) (fy u) = fy u)
    (hx_min : ∀ k : Fin f₀, 0 < k.val → (fx^[k.val]) (fy u) ≠ fy u)
    (hye_cyc : (fy^[we]) u_e = u_e)
    (hye_min : ∀ k : Fin we, 0 < k.val → (fy^[k.val]) u_e ≠ u_e)
    (hze_cyc : (fz^[ve]) u_e = u_e)
    (hze_min : ∀ k : Fin ve, 0 < k.val → (fz^[k.val]) u_e ≠ u_e)
    (hdisj : ∀ k : Fin w₀, (fy^[k.val]) u ≠ u_e) :
    HasFaceAndEdge d f₀ w₀ we ve a b c := by
  let y := formPermProd Ly; let z := formPermProd Lz; let x := formPermProd Lx
  have htr := mkBaseTrans hd x y z fy fz fx paths hfy_val hfz_val hfx_val hx_eq hpaths
  have hoy := mkBaseOrbit y fy hfy_val u w₀ hw hy_cyc hy_min
  have hox := mkBaseOrbit x fx hfx_val (fy u) f₀ hf hx_cyc hx_min
  have hoye := mkBaseOrbit y fy hfy_val u_e we hwe hye_cyc hye_min
  have hoze := mkBaseOrbit z fz hfz_val u_e ve hve hze_cyc hze_min
  have hnot_sc : ¬ y.SameCycle u u_e := by
    intro hsc
    rcases hsc with ⟨m, hm⟩
    have hpow_eq : ∀ n : ℕ, (y ^ n) u = (fy^[n]) u := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply, ih, Function.iterate_succ_apply', hfy_val]
    have hperiod : ∀ q : ℤ, (y ^ ((w₀ : ℤ) * q)) u = u := by
      intro q
      have hstep : (y ^ (w₀ : ℤ)) u = u := by
        rw [zpow_natCast, hpow_eq]; exact hy_cyc
      have hstep_inv : (y ^ (-(w₀ : ℤ))) u = u := by
        rw [zpow_neg]
        have := congrArg (fun a => (y ^ (w₀ : ℤ))⁻¹ a) hstep
        simpa using this.symm
      induction q using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [show (w₀ : ℤ) * (↑k + 1) = (w₀ : ℤ) * ↑k + (w₀ : ℤ) by ring, zpow_add, Perm.mul_apply, hstep, ih]
      | pred k ih =>
        rw [show (w₀ : ℤ) * (-(↑k) - 1) = (w₀ : ℤ) * (-(↑k)) + -(w₀ : ℤ) by ring,
          zpow_add, Perm.mul_apply, hstep_inv, ih]
    have hnonneg : 0 ≤ m % (w₀ : ℤ) := Int.emod_nonneg m (by omega)
    have hmod_eq : (y ^ (m % (w₀ : ℤ)).toNat) u = u_e := by
      have hdiv : m = (w₀ : ℤ) * (m / (w₀ : ℤ)) + m % (w₀ : ℤ) := (Int.mul_ediv_add_emod m w₀).symm
      have h2 : (y ^ (m % (w₀ : ℤ))) u = u_e := by
        rw [← hm]
        conv_rhs => rw [hdiv, add_comm, zpow_add, Perm.mul_apply, hperiod]
      rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg]
      exact h2
    have hlt : (m % (w₀ : ℤ)).toNat < w₀ := by
      have h1 := Int.emod_lt_of_pos m (show (0 : ℤ) < w₀ by omega)
      omega
    have hcontr := hdisj ⟨(m % (w₀ : ℤ)).toNat, hlt⟩
    rw [← hpow_eq] at hcontr
    exact hcontr hmod_eq
  refine ⟨x, y, z, u, u_e, htr.1, htr.2, ?_, ?_, ?_, hoy.1, by rw [hfy_val]; exact hox.1,
    hoye.1, hoze.1, hnot_sc⟩
  · rw [fullCycleType_of_formPermProd x Lx rfl hLx.1 hLx.2.1 hLx.2.2, hfx]
  · rw [fullCycleType_of_formPermProd y Ly rfl hLy.1 hLy.2.1 hLy.2.2, hfy]
  · rw [fullCycleType_of_formPermProd z Lz rfl hLz.1 hLz.2.1 hLz.2.2, hfz]

/-- 1-vertex face gluing of `HasFaceAndEdge` onto `HasMultiTree`, preserving the untouched `(we, ve)` edge. -/
private lemma glue_faceAndEdge_multiTree {d₁ d₂ f₀ w₀ we ve w₂ k₂ : ℕ}
    {a₁_rem b₁_rem b₂_rem c₁ c₂ : Multiset ℕ}
    (hk₂ : b₂_rem.card + 1 + c₂.card - 1 = k₂)
    (h1 : HasFaceAndEdge d₁ f₀ w₀ we ve (f₀ ::ₘ a₁_rem) (w₀ ::ₘ b₁_rem) c₁)
    (h2 : HasMultiTree d₂ (w₂ ::ₘ b₂_rem) c₂) :
    HasEdgeAt (d₁ + d₂)
      ((f₀ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1))
      ((w₂ + w₀) ::ₘ (b₁_rem + b₂_rem))
      (c₁ + c₂) we ve := by
  rcases h1 with ⟨x₁, y₁, z₁, u₁, u_e, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hxu₁, hye₁, hze₁, hdisj⟩
  rcases h2 with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, hyf₂, _⟩
  have hk2_eq : (w₂ ::ₘ b₂_rem).card + c₂.card - 1 = k₂ := by simpa using hk₂
  rw [hk2_eq] at hgoL₂ hfx₂
  have hw2_mem : w₂ ∈ fullCycleType y₂ := by rw [hfy₂]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hw2_mem with ⟨v₂0, hv₂0⟩
  rcases hyf₂ v₂0 with ⟨v₂, hyv₂_sc, hxv₂_sc⟩
  have hyv₂ : oL y₂ v₂ = w₂ := by rw [← oL_of_sameCycle hyv₂_sc, hv₂0]
  have hxv₂ : oL x₂ (y₂ v₂) = k₂ := by rw [← oL_of_sameCycle hxv₂_sc, hgoL₂]
  let i₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  let i₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr v₂)
  let j₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl (y₁ u₁))
  let j₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr (y₂ v₂))
  let ie : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u_e)
  let x' := permSum x₁ x₂ * swap j₁ j₂
  let y' := permSum y₁ y₂ * swap i₁ i₂
  let z' := permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := permSum_glue_alg hxyz₁ hxyz₂ u₁ v₂
  have htr' : Transitive x' y' z' := permSum_glue_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ v₂
  have hnot_y : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ v₂
  have hnot_x : ¬ (permSum x₁ x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x₁ x₂ (y₁ u₁) (y₂ v₂)
  have hfy' : fullCycleType y' = (w₂ + w₀) ::ₘ (b₁_rem + b₂_rem) := by
    have h := fullCycleType_mul_swap (permSum y₁ y₂) hnot_y
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyv₂] at h
    have h2 : fullCycleType y' + ({w₀} + {w₂}) =
        ((w₂ + w₀) ::ₘ (b₁_rem + b₂_rem)) + ({w₀} + {w₂}) := by
      calc fullCycleType y' + ({w₀} + {w₂})
          = fullCycleType y' + {w₀, w₂} := rfl
        _ = (w₀ ::ₘ b₁_rem) + (w₂ ::ₘ b₂_rem) + {w₀ + w₂} := h
        _ = ((w₂ + w₀) ::ₘ (b₁_rem + b₂_rem)) + ({w₀} + {w₂}) := by
          rw [show w₀ + w₂ = w₂ + w₀ by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz' : fullCycleType z' = c₁ + c₂ := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_fullCycleType, hfz₁, hfz₂]
  have hfx' : fullCycleType x' = (f₀ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1) := by
    have h := fullCycleType_mul_swap (permSum x₁ x₂) hnot_x
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx₁, hfx₂, hxu₁, hxv₂] at h
    have h2 : fullCycleType x' + ({f₀} + {k₂}) =
        ((f₀ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1)) + ({f₀} + {k₂}) := by
      calc fullCycleType x' + ({f₀} + {k₂})
          = fullCycleType x' + {f₀, k₂} := rfl
        _ = (f₀ ::ₘ a₁_rem) + (k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1) + {f₀ + k₂} := h
        _ = ((f₀ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1)) + ({f₀} + {k₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hnot_i1 : ¬ (permSum y₁ y₂).SameCycle i₁ ie := by
    rw [permSum_sameCycle_inl]; exact hdisj
  have hnot_i2 : ¬ (permSum y₁ y₂).SameCycle i₂ ie := fun h =>
    permSum_not_sameCycle_lr y₁ y₂ u_e v₂ h.symm
  have hoye : oL y' ie = we := by
    rw [oL_mul_swap_other (permSum y₁ y₂) hnot_i1 hnot_i2, permSum_oL_inl, hye₁]
  have hoze : oL z' ie = ve := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_oL_inl, hze₁]
  exact ⟨x', y', z', ie, hxyz', htr', hfx', hfy', hfz', hoye, hoze⟩

/-- Concrete d = 6 gadget (swapped: C on y, B on z) for Case 4a of multiTree_edgeAt_lift_p2. -/
private lemma gadget_1_22_v3_z3 :
    HasFaceAndEdge 6 4 3 3 1 (4 ::ₘ {2}) (3 ::ₘ {3}) (1 ::ₘ 1 ::ₘ 2 ::ₘ {2}) :=
  mkFaceAndEdge (d := 6) (f₀ := 4) (w₀ := 3) (we := 3) (ve := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (1 : Fin 6) (4 : Fin 6)
    [[0, 2, 4], [1, 5, 3]]
    [[0, 1], [2, 3]]
    [[0, 4, 3, 5], [1, 2]]
    ![2, 5, 4, 1, 0, 3]
    ![1, 0, 3, 2, 4, 5]
    ![4, 2, 1, 5, 3, 0]
    ![[], [true], [false], [true, false], [false, false], [false, true]]
    (4 ::ₘ {2}) (3 ::ₘ {3}) (1 ::ₘ 1 ::ₘ 2 ::ₘ {2})
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Concrete d = 6 gadget (white corner w0 = 1) for Case 4b of multiTree_edgeAt_lift_p2. -/
private lemma gadget_1_22_v3_y1 :
    HasFaceAndEdge 6 4 1 1 3 (4 ::ₘ {2}) (1 ::ₘ 1 ::ₘ 2 ::ₘ {2}) (3 ::ₘ {3}) :=
  mkFaceAndEdge (d := 6) (f₀ := 4) (w₀ := 1) (we := 1) (ve := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (2 : Fin 6) (4 : Fin 6)
    [[0, 3], [1, 5]]
    [[0, 1, 2], [3, 4, 5]]
    [[0, 5], [1, 4, 3, 2]]
    ![3, 5, 2, 0, 4, 1]
    ![1, 2, 0, 4, 5, 3]
    ![5, 4, 1, 2, 3, 0]
    ![[], [true], [true, true], [false], [true, false], [false, true]]
    (4 ::ₘ {2}) (1 ::ₘ 1 ::ₘ 2 ::ₘ {2}) (3 ::ₘ {3})
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Every `HasMultiTreeEdgeAt` with `k₂ = b.card + c.card - 1 ≥ 2` has a `(w₂, v₂)` edge on its large face. -/
private lemma edgeAt_on_large_face {d₂ w₂ v₂ : ℕ} {b₂ c₂ : Multiset ℕ}
    (hk2 : 2 ≤ b₂.card + c₂.card - 1)
    (ht : HasMultiTreeEdgeAt d₂ b₂ c₂ w₂ v₂) :
    ∃ (x₂ y₂ z₂ : Perm (Fin d₂)) (u₂ : Fin d₂),
      x₂ * y₂ * z₂ = 1 ∧ Transitive x₂ y₂ z₂ ∧
      fullCycleType x₂ = (b₂.card + c₂.card - 1) ::ₘ Multiset.replicate (d₂ - (b₂.card + c₂.card - 1)) 1 ∧
      fullCycleType y₂ = b₂ ∧ fullCycleType z₂ = c₂ ∧
      oL y₂ u₂ = w₂ ∧ oL z₂ u₂ = v₂ ∧ oL x₂ (y₂ u₂) = b₂.card + c₂.card - 1 := by
  classical
  rcases ht with ⟨x₂, y₂, z₂, u₀, hxyz, htr, hfx, hfy, hfz, hyu₀, hzu₀⟩
  have hstep_z : ∀ e : Fin d₂, oL x₂ (y₂ e) = 1 → z₂ (y₂ e) = e := by
    intro e ho1
    have hfix : x₂ (y₂ e) = y₂ e := (oL_eq_one_iff x₂ (y₂ e)).mp ho1
    have h1 : x₂ (y₂ (z₂ (y₂ e))) = y₂ e := by
      have := congrArg (fun p : Perm (Fin d₂) => p (y₂ e)) hxyz
      simpa [Perm.mul_apply] using this
    conv_rhs at h1 => rw [← hfix]
    exact y₂.injective (x₂.injective h1)
  have hex : ∃ m : ℕ, oL x₂ (y₂ ((y₂ ^ m) u₀)) ≠ 1 := by
    by_contra hall
    push Not at hall
    have hz_inv : ∀ m : ℕ, z₂ ((y₂ ^ (m + 1)) u₀) = (y₂ ^ m) u₀ := fun m => by
      rw [pow_succ', Perm.mul_apply]; exact hstep_z ((y₂ ^ m) u₀) (hall m)
    have hzy : ∀ e : Fin d₂, y₂.SameCycle u₀ e → z₂ e = y₂⁻¹ e := by
      intro e hsc
      rcases hsc with ⟨m, rfl⟩
      have hpow_nat : ∃ r : ℕ, (y₂ ^ m) u₀ = (y₂ ^ (r + 1)) u₀ := by
        have hord : orderOf y₂ > 0 := orderOf_pos y₂
        let k := orderOf y₂
        have hku : (y₂ ^ k) u₀ = u₀ := by rw [pow_orderOf_eq_one]; rfl
        have hper : ∀ q : ℤ, (y₂ ^ ((k : ℤ) * q)) u₀ = u₀ := by
          intro q
          have hk1 : (y₂ ^ (k : ℤ)) u₀ = u₀ := by rw [zpow_natCast]; exact hku
          have hkn1 : (y₂ ^ (-(k : ℤ))) u₀ = u₀ := by
            rw [zpow_neg]; have := congrArg (fun a => (y₂ ^ (k : ℤ))⁻¹ a) hk1; simpa using this.symm
          induction q using Int.induction_on with
          | zero => simp
          | succ n ih =>
            rw [show (k : ℤ) * (↑n + 1) = (k : ℤ) * ↑n + (k : ℤ) by ring, zpow_add, Perm.mul_apply, hk1, ih]
          | pred n ih =>
            rw [show (k : ℤ) * (-(↑n) - 1) = (k : ℤ) * (-(↑n)) + -(k : ℤ) by ring,
              zpow_add, Perm.mul_apply, hkn1, ih]
        let r0 := (m % (k : ℤ)).toNat
        have hr0_nonneg : 0 ≤ m % (k : ℤ) := Int.emod_nonneg m (by omega)
        have hm_eq : (y₂ ^ m) u₀ = (y₂ ^ r0) u₀ := by
          have hdiv : m = (k : ℤ) * (m / (k : ℤ)) + m % (k : ℤ) := (Int.mul_ediv_add_emod m k).symm
          have h2 : (y₂ ^ (m % (k : ℤ))) u₀ = (y₂ ^ m) u₀ := by
            conv_rhs => rw [hdiv, add_comm, zpow_add, Perm.mul_apply, hper]
          rw [← h2, ← zpow_natCast, Int.toNat_of_nonneg hr0_nonneg]
        by_cases hr0 : r0 = 0
        · refine ⟨k - 1, ?_⟩
          rw [hm_eq, hr0, pow_zero, show k - 1 + 1 = k by omega, hku]; rfl
        · exact ⟨r0 - 1, by rw [hm_eq, show r0 - 1 + 1 = r0 by omega]⟩
      rcases hpow_nat with ⟨r, hr⟩
      rw [hr, hz_inv r, pow_succ', Perm.mul_apply, perm_inv_apply]
    have hinv_iff : ∀ g ∈ Subgroup.closure ({y₂, z₂} : Set (Perm (Fin d₂))),
        ∀ e : Fin d₂, y₂.SameCycle u₀ (g e) ↔ y₂.SameCycle u₀ e := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem s hs =>
        intro e
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with hsy | hsz
        · rw [hsy]
          constructor
          · intro h; exact h.trans ⟨-1, by simp⟩
          · intro h; exact h.trans ⟨1, by simp⟩
        · rw [hsz]
          constructor
          · intro hsc
            have hye' : y₂.SameCycle u₀ (y₂ (z₂ e)) := hsc.trans ⟨1, by simp⟩
            have hz_eq : z₂ (y₂ (z₂ e)) = z₂ e := by rw [hzy _ hye', perm_inv_apply]
            have he_eq : e = y₂ (z₂ e) := (z₂.injective hz_eq).symm
            rw [he_eq]; exact hye'
          · intro hsc
            rw [hzy e hsc]; exact hsc.trans ⟨-1, by simp⟩
      | one => intro e; rfl
      | mul f1 f2 _ _ ih1 ih2 => intro e; rw [Perm.mul_apply, ih1, ih2]
      | inv f _ ih => intro e; rw [← ih (f⁻¹ e), perm_apply_inv]
    have hall_sc : ∀ v : Fin d₂, y₂.SameCycle u₀ v := by
      intro v
      rcases (transitive_iff_yz hxyz).mp htr u₀ v with ⟨g, hg, rfl⟩
      exact (hinv_iff g hg u₀).mpr (SameCycle.refl _ _)
    have hz_eq_yinv : z₂ = y₂⁻¹ := by
      apply Equiv.ext; intro v; exact hzy v (hall_sc v)
    have hx_eq_one : x₂ = 1 := by
      have : x₂ * (y₂ * y₂⁻¹) = 1 := by rw [← mul_assoc, ← hz_eq_yinv]; exact hxyz
      simpa using this
    have hk_mem : (b₂.card + c₂.card - 1) ∈ fullCycleType x₂ := by
      rw [hfx]; exact Multiset.mem_cons_self _ _
    rcases exists_mem_oL_of_mem_fullCycleType hk_mem with ⟨v, hv⟩
    rw [hx_eq_one] at hv
    have h1 : oL (1 : Perm (Fin d₂)) v = 1 := (oL_eq_one_iff 1 v).mpr rfl
    omega
  let m := Nat.find hex
  have hm_ne : oL x₂ (y₂ ((y₂ ^ m) u₀)) ≠ 1 := Nat.find_spec hex
  have hm_lt : ∀ j < m, oL x₂ (y₂ ((y₂ ^ j) u₀)) = 1 := fun j hj => by
    by_contra hne; exact Nat.find_min hex hj hne
  have hz_sc : ∀ j ≤ m, z₂.SameCycle u₀ ((y₂ ^ j) u₀) := by
    intro j
    induction j with
    | zero => intro _; exact SameCycle.refl _ _
    | succ j ih =>
      intro hle
      have hprev := ih (by omega)
      have hz1 : z₂ ((y₂ ^ (j + 1)) u₀) = (y₂ ^ j) u₀ := by
        rw [pow_succ', Perm.mul_apply]; exact hstep_z ((y₂ ^ j) u₀) (hm_lt j (by omega))
      have hstep : z₂.SameCycle ((y₂ ^ j) u₀) ((y₂ ^ (j + 1)) u₀) :=
        ⟨-1, by rw [zpow_neg_one]; exact (z₂.injective (by rw [perm_apply_inv, hz1])).symm⟩
      exact hprev.trans hstep
  let u₂ := (y₂ ^ m) u₀
  have hy_sc : y₂.SameCycle u₀ u₂ := ⟨(m : ℤ), by simp [u₂]⟩
  have hoy₂ : oL y₂ u₂ = w₂ := by rw [← oL_of_sameCycle hy_sc, hyu₀]
  have hoz₂ : oL z₂ u₂ = v₂ := by rw [← oL_of_sameCycle (hz_sc m le_rfl), hzu₀]
  have hox_mem := oL_mem_fullCycleType x₂ (y₂ u₂)
  rw [hfx, Multiset.mem_cons] at hox_mem
  have hox₂ : oL x₂ (y₂ u₂) = b₂.card + c₂.card - 1 := by
    rcases hox_mem with heq | hrep
    · exact heq
    · exfalso; exact hm_ne (Multiset.eq_of_mem_replicate hrep)
  exact ⟨x₂, y₂, z₂, u₂, hxyz, htr, hfx, hfy, hfz, hoy₂, hoz₂, hox₂⟩

/-- 2-vertex gluing of the 4-edge tree `G4` onto a large-face edge `u₂` of a multi-tree `T₂`,
    producing `HasEdgeAt (4 + d₂)` with face `(k₂ + 2, 2, 1^{d₂ - k₂})` and untouched edge `(2, 3)`. -/
private lemma glue_G4_edgeAt {d₂ w_T v_T k₂ : ℕ} {b₂' c₂' : Multiset ℕ}
    {x₂ y₂ z₂ : Perm (Fin d₂)} {u₂ : Fin d₂}
    (hxyz₂ : x₂ * y₂ * z₂ = 1) (htr₂ : Transitive x₂ y₂ z₂)
    (hfx₂ : fullCycleType x₂ = k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1)
    (hfy₂ : fullCycleType y₂ = w_T ::ₘ b₂') (hfz₂ : fullCycleType z₂ = v_T ::ₘ c₂')
    (hyu₂ : oL y₂ u₂ = w_T) (hzu₂ : oL z₂ u₂ = v_T) (hxu₂ : oL x₂ (y₂ u₂) = k₂) :
    HasEdgeAt (4 + d₂)
      ((k₂ + 2) ::ₘ 2 ::ₘ Multiset.replicate (d₂ - k₂) 1)
      (2 ::ₘ 1 ::ₘ (w_T + 1) ::ₘ b₂')
      (3 ::ₘ (v_T + 1) ::ₘ c₂') 2 3 := by
  let Ly₀ : List (List (Fin 4)) := [[0, 2]]
  let Lz₀ : List (List (Fin 4)) := [[0, 1, 3]]
  let Lx₀ : List (List (Fin 4)) := [[0, 2, 3, 1]]
  let y₀ : Perm (Fin 4) := formPermProd Ly₀
  let z₀ : Perm (Fin 4) := formPermProd Lz₀
  let x₀ : Perm (Fin 4) := formPermProd Lx₀
  let fy₀ : Fin 4 → Fin 4 := ![2, 1, 0, 3]
  let fz₀ : Fin 4 → Fin 4 := ![1, 3, 2, 0]
  let fx₀ : Fin 4 → Fin 4 := ![2, 0, 3, 1]
  have hy0v : ∀ i : Fin 4, y₀ i = fy₀ i := by decide
  have hz0v : ∀ i : Fin 4, z₀ i = fz₀ i := by decide
  have hx0v : ∀ i : Fin 4, x₀ i = fx₀ i := by decide
  have htr0 := mkBaseTrans (d := 4) (by decide) x₀ y₀ z₀ fy₀ fz₀ fx₀
    ![[], [true], [false], [true, true]] hy0v hz0v hx0v (by decide) (by decide)
  have hxyz₀ : x₀ * y₀ * z₀ = 1 := htr0.1
  have hfx₀ : fullCycleType x₀ = {4} := by
    rw [fullCycleType_of_formPermProd x₀ Lx₀ rfl (by decide) (by decide) (by decide)]; decide
  have hfy₀ : fullCycleType y₀ = 2 ::ₘ 1 ::ₘ {1} := by
    rw [fullCycleType_of_formPermProd y₀ Ly₀ rfl (by decide) (by decide) (by decide)]; decide
  have hfz₀ : fullCycleType z₀ = 3 ::ₘ {1} := by
    rw [fullCycleType_of_formPermProd z₀ Lz₀ rfl (by decide) (by decide) (by decide)]; decide
  have hoy0_0 : oL y₀ 0 = 2 := (mkBaseOrbit y₀ fy₀ hy0v 0 2 (by decide) (by decide) (by decide)).1
  have hoy0_3 : oL y₀ 3 = 1 := (mkBaseOrbit y₀ fy₀ hy0v 3 1 (by decide) (by decide) (by decide)).1
  have hoz0_0 : oL z₀ 0 = 3 := (mkBaseOrbit z₀ fz₀ hz0v 0 3 (by decide) (by decide) (by decide)).1
  have hoz0_2 : oL z₀ 2 = 1 := (mkBaseOrbit z₀ fz₀ hz0v 2 1 (by decide) (by decide) (by decide)).1
  have hox0_0 : oL x₀ 0 = 4 := (mkBaseOrbit x₀ fx₀ hx0v 0 4 (by decide) (by decide) (by decide)).1
  let e0 : Fin (4 + d₂) := finSumFinEquiv (Sum.inl (0 : Fin 4))
  let e1 : Fin (4 + d₂) := finSumFinEquiv (Sum.inl (1 : Fin 4))
  let e2 : Fin (4 + d₂) := finSumFinEquiv (Sum.inl (2 : Fin 4))
  let e3 : Fin (4 + d₂) := finSumFinEquiv (Sum.inl (3 : Fin 4))
  let eu : Fin (4 + d₂) := finSumFinEquiv (Sum.inr u₂)
  let eyu : Fin (4 + d₂) := finSumFinEquiv (Sum.inr (y₂ u₂))
  have hne_inl : ∀ {a b : Fin 4}, a ≠ b →
      (finSumFinEquiv (Sum.inl a) : Fin (4 + d₂)) ≠ finSumFinEquiv (Sum.inl b) := fun hab h =>
    hab (Sum.inl.inj (finSumFinEquiv.injective h))
  have hne_lr : ∀ (a : Fin 4) (b : Fin d₂), finSumFinEquiv (Sum.inl a) ≠ finSumFinEquiv (Sum.inr b) := by
    intro a b h; exact Sum.inl_ne_inr (finSumFinEquiv.injective h)
  have hne_01 : e0 ≠ e1 := hne_inl (by decide)
  have hne_02 : e0 ≠ e2 := hne_inl (by decide)
  have hne_03 : e0 ≠ e3 := hne_inl (by decide)
  have hne_12 : e1 ≠ e2 := hne_inl (by decide)
  have hne_13 : e1 ≠ e3 := hne_inl (by decide)
  have hne_23 : e2 ≠ e3 := hne_inl (by decide)
  have hy0_0 : y₀ 0 = 2 := by rw [hy0v]; rfl
  have hy0_1 : y₀ 1 = 1 := by rw [hy0v]; rfl
  have hy0_2 : y₀ 2 = 0 := by rw [hy0v]; rfl
  have hy0_3 : y₀ 3 = 3 := by rw [hy0v]; rfl
  have hz0_0 : z₀ 0 = 1 := by rw [hz0v]; rfl
  have hz0_1 : z₀ 1 = 3 := by rw [hz0v]; rfl
  have hz0_2 : z₀ 2 = 2 := by rw [hz0v]; rfl
  have hz0_3 : z₀ 3 = 0 := by rw [hz0v]; rfl
  have hx0_0 : x₀ 0 = 2 := by rw [hx0v]; rfl
  have hx0_1 : x₀ 1 = 0 := by rw [hx0v]; rfl
  have hx0_2 : x₀ 2 = 3 := by rw [hx0v]; rfl
  have hx0_3 : x₀ 3 = 1 := by rw [hx0v]; rfl
  let X₁ := permSum x₀ x₂ * swap e0 eyu
  let x' := X₁ * swap e3 eyu
  let y' := permSum y₀ y₂ * swap e3 eu
  let z' := swap e2 eu * permSum z₀ z₂
  have hconj : permSum y₀ y₂ * (swap e3 eu * swap e2 eu) =
      (swap e3 eyu * swap e0 eyu) * permSum y₀ y₂ := by
    apply Equiv.ext; intro v
    rcases finSumFinEquiv.surjective v with ⟨s, rfl⟩
    rcases s with i | j
    · fin_cases i
      · change permSum y₀ y₂ (swap e3 eu (swap e2 eu e0)) = swap e3 eyu (swap e0 eyu (permSum y₀ y₂ e0))
        rw [swap_apply_of_ne_of_ne hne_02 (hne_lr 0 u₂), swap_apply_of_ne_of_ne hne_03 (hne_lr 0 u₂),
          permSum_inl, hy0_0, swap_apply_of_ne_of_ne hne_02.symm (hne_lr 2 (y₂ u₂)),
          swap_apply_of_ne_of_ne hne_23 (hne_lr 2 (y₂ u₂))]
      · change permSum y₀ y₂ (swap e3 eu (swap e2 eu e1)) = swap e3 eyu (swap e0 eyu (permSum y₀ y₂ e1))
        rw [swap_apply_of_ne_of_ne hne_12 (hne_lr 1 u₂), swap_apply_of_ne_of_ne hne_13 (hne_lr 1 u₂),
          permSum_inl, hy0_1, swap_apply_of_ne_of_ne hne_01.symm (hne_lr 1 (y₂ u₂)),
          swap_apply_of_ne_of_ne hne_13 (hne_lr 1 (y₂ u₂))]
      · change permSum y₀ y₂ (swap e3 eu (swap e2 eu e2)) = swap e3 eyu (swap e0 eyu (permSum y₀ y₂ e2))
        rw [swap_apply_left, swap_apply_right, permSum_inl, permSum_inl, hy0_3, hy0_2,
          swap_apply_left, swap_apply_right]
      · change permSum y₀ y₂ (swap e3 eu (swap e2 eu e3)) = swap e3 eyu (swap e0 eyu (permSum y₀ y₂ e3))
        rw [swap_apply_of_ne_of_ne hne_23.symm (hne_lr 3 u₂), swap_apply_left,
          permSum_inr, permSum_inl, hy0_3, swap_apply_of_ne_of_ne hne_03.symm (hne_lr 3 (y₂ u₂)),
          swap_apply_left]
    · by_cases hj : j = u₂
      · rw [hj]
        change permSum y₀ y₂ (swap e3 eu (swap e2 eu eu)) = swap e3 eyu (swap e0 eyu (permSum y₀ y₂ eu))
        rw [swap_apply_right, swap_apply_of_ne_of_ne hne_23 (hne_lr 2 u₂), permSum_inl, permSum_inr,
          hy0_2, swap_apply_right, swap_apply_of_ne_of_ne hne_03 (hne_lr 0 (y₂ u₂))]
      · have hne1 : finSumFinEquiv (Sum.inr j) ≠ eu := fun h => hj (Sum.inr.inj (finSumFinEquiv.injective h))
        have hne2 : finSumFinEquiv (Sum.inr (y₂ j)) ≠ eyu := fun h =>
          hj (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
        simp only [Perm.mul_apply, permSum_inr]
        rw [swap_apply_of_ne_of_ne (hne_lr 2 j).symm hne1,
          swap_apply_of_ne_of_ne (hne_lr 3 j).symm hne1, permSum_inr,
          swap_apply_of_ne_of_ne (hne_lr 0 (y₂ j)).symm hne2,
          swap_apply_of_ne_of_ne (hne_lr 3 (y₂ j)).symm hne2]
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z'
        = permSum x₀ x₂ * (swap e0 eyu * swap e3 eyu) *
            (permSum y₀ y₂ * (swap e3 eu * swap e2 eu)) * permSum z₀ z₂ := by
          simp only [x', X₁, y', z', mul_assoc]
      _ = permSum x₀ x₂ * (swap e0 eyu * swap e3 eyu) *
            ((swap e3 eyu * swap e0 eyu) * permSum y₀ y₂) * permSum z₀ z₂ := by rw [hconj]
      _ = permSum x₀ x₂ * (swap e0 eyu * (swap e3 eyu * swap e3 eyu) * swap e0 eyu) *
            permSum y₀ y₂ * permSum z₀ z₂ := by group
      _ = permSum (x₀ * y₀ * z₀) (x₂ * y₂ * z₂) := by
          simp only [swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₀, hxyz₂, permSum_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hxyz']
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (4 + d₂))))
    have hy'G : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz'G : z' ∈ G := Subgroup.subset_closure (by simp)
    have hy_e2 : y' e2 = e0 := by
      change permSum y₀ y₂ (swap e3 eu e2) = e0
      rw [swap_apply_of_ne_of_ne hne_23 (hne_lr 2 u₂), permSum_inl, hy0_2]
    have hy_e3 : y' e3 = eyu := by
      change permSum y₀ y₂ (swap e3 eu e3) = eyu
      rw [swap_apply_left, permSum_inr]
    have hy_eu : y' eu = e3 := by
      change permSum y₀ y₂ (swap e3 eu eu) = e3
      rw [swap_apply_right, permSum_inl, hy0_3]
    have hz_e0 : z' e0 = e1 := by
      change swap e2 eu (permSum z₀ z₂ e0) = e1
      rw [permSum_inl, hz0_0, swap_apply_of_ne_of_ne hne_12 (hne_lr 1 u₂)]
    have hz_e1 : z' e1 = e3 := by
      change swap e2 eu (permSum z₀ z₂ e1) = e3
      rw [permSum_inl, hz0_1, swap_apply_of_ne_of_ne hne_23.symm (hne_lr 3 u₂)]
    have hreach_inl : ∀ i : Fin 4, ∃ g ∈ G, g (finSumFinEquiv (Sum.inl i)) = e3 := by
      intro i
      fin_cases i
      · exact ⟨z' * z', G.mul_mem hz'G hz'G, by simp only [Perm.mul_apply]; exact hz_e0 ▸ hz_e1⟩
      · exact ⟨z', hz'G, hz_e1⟩
      · exact ⟨z' * z' * y', G.mul_mem (G.mul_mem hz'G hz'G) hy'G,
          by simp only [Perm.mul_apply]; change z' (z' (y' e2)) = e3; rw [hy_e2, hz_e0, hz_e1]⟩
      · exact ⟨1, G.one_mem, rfl⟩
    have hstep_r : ∀ a : Fin d₂,
        (∃ g ∈ G, g (finSumFinEquiv (Sum.inr a)) = finSumFinEquiv (Sum.inr (y₂ a))) ∧
        (∃ g ∈ G, g (finSumFinEquiv (Sum.inr a)) = finSumFinEquiv (Sum.inr (z₂ a))) := by
      intro a
      constructor
      · by_cases ha : a = u₂
        · subst ha; exact ⟨y' * y', G.mul_mem hy'G hy'G,
            by simp only [Perm.mul_apply]; change y' (y' eu) = eyu; rw [hy_eu, hy_e3]⟩
        · have hne : finSumFinEquiv (Sum.inr a) ≠ eu := fun h => ha (Sum.inr.inj (finSumFinEquiv.injective h))
          exact ⟨y', hy'G, by
            change permSum y₀ y₂ (swap e3 eu (finSumFinEquiv (Sum.inr a))) = _
            rw [swap_apply_of_ne_of_ne (hne_lr 3 a).symm hne, permSum_inr]⟩
      · by_cases ha : z₂ a = u₂
        · refine ⟨y'⁻¹ * (z' * z' * y' * z'),
            G.mul_mem (G.inv_mem hy'G) (G.mul_mem (G.mul_mem (G.mul_mem hz'G hz'G) hy'G) hz'G), ?_⟩
          have hz_a : z' (finSumFinEquiv (Sum.inr a)) = e2 := by
            change swap e2 eu (permSum z₀ z₂ (finSumFinEquiv (Sum.inr a))) = e2
            rw [permSum_inr, ha]; exact swap_apply_right e2 eu
          simp only [Perm.mul_apply, hz_a, hy_e2, hz_e0, hz_e1]
          have : y'⁻¹ e3 = eu := by rw [← hy_eu, perm_inv_apply]
          rw [this]; dsimp only [eu]; rw [← ha]
        · have hne : finSumFinEquiv (Sum.inr (z₂ a)) ≠ eu := fun h =>
            ha (Sum.inr.inj (finSumFinEquiv.injective h))
          exact ⟨z', hz'G, by
            change swap e2 eu (permSum z₀ z₂ (finSumFinEquiv (Sum.inr a))) = _
            rw [permSum_inr, swap_apply_of_ne_of_ne (hne_lr 2 (z₂ a)).symm hne]⟩
    have hlift_r : ∀ g2 ∈ Subgroup.closure ({y₂, z₂} : Set (Perm (Fin d₂))),
        ∀ a : Fin d₂, ∃ g ∈ G, g (finSumFinEquiv (Sum.inr a)) = finSumFinEquiv (Sum.inr (g2 a)) := by
      intro g2 hg2
      induction hg2 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep_r a).1
        · exact (hstep_r a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2', hg2', h2⟩
        rcases ih1 (f2 a) with ⟨g1', hg1', h1⟩
        exact ⟨g1' * g2', G.mul_mem hg1' hg2', by rw [Perm.mul_apply, h2, h1]; rfl⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g', hg', h⟩
        refine ⟨g'⁻¹, G.inv_mem hg', ?_⟩
        have h' : g' (finSumFinEquiv (Sum.inr (f⁻¹ a))) = finSumFinEquiv (Sum.inr a) := by simpa using h
        rw [← h', perm_inv_apply]
    have hreach_all : ∀ v : Fin (4 + d₂), ∃ g ∈ G, g v = e3 := by
      intro v
      rcases finSumFinEquiv.surjective v with ⟨s, rfl⟩
      rcases s with i | j
      · exact hreach_inl i
      · rcases (transitive_iff_yz hxyz₂).mp htr₂ j u₂ with ⟨g2, hg2, hgj⟩
        rcases hlift_r g2 hg2 j with ⟨g, hg, hgg⟩
        exact ⟨y' * g, G.mul_mem hy'G hg, by rw [Perm.mul_apply, hgg, hgj]; exact hy_eu⟩
    intro i j
    rcases hreach_all i with ⟨gi, hgi, hi⟩
    rcases hreach_all j with ⟨gj, hgj, hj⟩
    exact ⟨gj⁻¹ * gi, G.mul_mem (G.inv_mem hgj) hgi, by rw [Perm.mul_apply, hi, ← hj, perm_inv_apply]⟩
  have hny : ¬ (permSum y₀ y₂).SameCycle e3 eu := permSum_not_sameCycle_lr y₀ y₂ 3 u₂
  have hnz : ¬ (permSum z₀ z₂).SameCycle e2 eu := permSum_not_sameCycle_lr z₀ z₂ 2 u₂
  have hfy' : fullCycleType y' = 2 ::ₘ 1 ::ₘ (w_T + 1) ::ₘ b₂' := by
    have h := fullCycleType_mul_swap (permSum y₀ y₂) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₀, hfy₂, hoy0_3, hyu₂] at h
    have hc : fullCycleType y' + ({1} + {w_T}) =
        (2 ::ₘ 1 ::ₘ (w_T + 1) ::ₘ b₂') + ({1} + {w_T}) := by
      calc fullCycleType y' + ({1} + {w_T})
          = fullCycleType y' + {1, w_T} := rfl
        _ = (2 ::ₘ 1 ::ₘ {1}) + (w_T ::ₘ b₂') + {1 + w_T} := h
        _ = (2 ::ₘ 1 ::ₘ (w_T + 1) ::ₘ b₂') + ({1} + {w_T}) := by
          rw [show 1 + w_T = w_T + 1 by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfz' : fullCycleType z' = 3 ::ₘ (v_T + 1) ::ₘ c₂' := by
    have h := fullCycleType_swap_mul (permSum z₀ z₂) hnz
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfz₀, hfz₂, hoz0_2, hzu₂] at h
    have hc : fullCycleType z' + ({1} + {v_T}) =
        (3 ::ₘ (v_T + 1) ::ₘ c₂') + ({1} + {v_T}) := by
      calc fullCycleType z' + ({1} + {v_T})
          = fullCycleType z' + {1, v_T} := rfl
        _ = (3 ::ₘ {1}) + (v_T ::ₘ c₂') + {1 + v_T} := h
        _ = (3 ::ₘ (v_T + 1) ::ₘ c₂') + ({1} + {v_T}) := by
          rw [show 1 + v_T = v_T + 1 by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hoy_e0 : oL y' e0 = 2 := by
    have h1 : ¬ (permSum y₀ y₂).SameCycle e3 e0 := by
      rw [permSum_sameCycle_inl]
      rintro ⟨m, hm⟩
      have hfix : (y₀ ^ m) 3 = 3 := by
        clear hm
        have h3 : y₀ 3 = 3 := by rw [hy0v]; rfl
        have h3i : y₀⁻¹ 3 = 3 := by conv_lhs => rw [← h3]; exact perm_inv_apply y₀ 3
        induction m using Int.induction_on with
        | zero => simp
        | succ k ih => rw [zpow_add, zpow_one, Perm.mul_apply, h3, ih]
        | pred k ih => rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Perm.mul_apply, h3i, ih]
      rw [hfix] at hm; exact absurd hm (by decide)
    have h2 : ¬ (permSum y₀ y₂).SameCycle eu e0 := fun h =>
      (permSum_not_sameCycle_lr y₀ y₂ 0 u₂) h.symm
    rw [oL_mul_swap_other (permSum y₀ y₂) h1 h2, permSum_oL_inl, hoy0_0]
  have hoz_e0 : oL z' e0 = 3 := by
    have h1 : ¬ (permSum z₀ z₂).SameCycle e2 e0 := by
      rw [permSum_sameCycle_inl]
      rintro ⟨m, hm⟩
      have hfix : (z₀ ^ m) 2 = 2 := by
        clear hm
        have h2 : z₀ 2 = 2 := by rw [hz0v]; rfl
        have h2i : z₀⁻¹ 2 = 2 := by conv_lhs => rw [← h2]; exact perm_inv_apply z₀ 2
        induction m using Int.induction_on with
        | zero => simp
        | succ k ih => rw [zpow_add, zpow_one, Perm.mul_apply, h2, ih]
        | pred k ih => rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Perm.mul_apply, h2i, ih]
      rw [hfix] at hm; exact absurd hm (by decide)
    have h2 : ¬ (permSum z₀ z₂).SameCycle eu e0 := fun h =>
      (permSum_not_sameCycle_lr z₀ z₂ 0 u₂) h.symm
    rw [oL_swap_mul_other (permSum z₀ z₂) h1 h2, permSum_oL_inl, hoz0_0]
  have hnx0 : ¬ (permSum x₀ x₂).SameCycle e0 eyu := permSum_not_sameCycle_lr x₀ x₂ 0 (y₂ u₂)
  have hfx1 : fullCycleType X₁ = (4 + k₂) ::ₘ Multiset.replicate (d₂ - k₂) 1 := by
    have h := fullCycleType_mul_swap (permSum x₀ x₂) hnx0
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx₀, hfx₂, hox0_0, hxu₂] at h
    have hc : fullCycleType X₁ + ({4} + {k₂}) =
        ((4 + k₂) ::ₘ Multiset.replicate (d₂ - k₂) 1) + ({4} + {k₂}) := by
      calc fullCycleType X₁ + ({4} + {k₂})
          = fullCycleType X₁ + {4, k₂} := rfl
        _ = {4} + (k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1) + {4 + k₂} := h
        _ = ((4 + k₂) ::ₘ Multiset.replicate (d₂ - k₂) 1) + ({4} + {k₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hx'_e3 : x' e3 = e2 := by
    change permSum x₀ x₂ (swap e0 eyu (swap e3 eyu e3)) = e2
    rw [swap_apply_left, swap_apply_right, permSum_inl, hx0_0]
  have hx'_e2 : x' e2 = e3 := by
    change permSum x₀ x₂ (swap e0 eyu (swap e3 eyu e2)) = e3
    rw [swap_apply_of_ne_of_ne hne_23 (hne_lr 2 (y₂ u₂)),
      swap_apply_of_ne_of_ne hne_02.symm (hne_lr 2 (y₂ u₂)), permSum_inl, hx0_2]
  have hx'_orb : ∀ m : ℤ, (x' ^ m) e3 = e3 ∨ (x' ^ m) e3 = e2 := by
    have hx'_i3 : x'⁻¹ e3 = e2 := by rw [← hx'_e2, perm_inv_apply]
    have hx'_i2 : x'⁻¹ e2 = e3 := by rw [← hx'_e3, perm_inv_apply]
    intro m
    induction m using Int.induction_on with
    | zero => left; simp
    | succ k ih =>
      rw [zpow_add, zpow_one, Perm.mul_apply, hx'_e3]
      have h1 : ∀ n : ℤ, ((x' ^ n) e3 = e3 ∨ (x' ^ n) e3 = e2) →
          (x' ^ n) e2 = e3 ∨ (x' ^ n) e2 = e2 := fun n hn => by
        have hx2 := congrArg (fun a => x' a) (show (x' ^ n) e3 = (x' ^ n) e3 from rfl)
        rcases hn with h | h
        · have : (x' ^ n) (x' e3) = x' ((x' ^ n) e3) := by
            rw [← Perm.mul_apply, ← Perm.mul_apply, show x' ^ n * x' = x' * x' ^ n by group]
          rw [hx'_e3, h, hx'_e3] at this; right; exact this
        · have : (x' ^ n) (x' e3) = x' ((x' ^ n) e3) := by
            rw [← Perm.mul_apply, ← Perm.mul_apply, show x' ^ n * x' = x' * x' ^ n by group]
          rw [hx'_e3, h, hx'_e2] at this; left; exact this
      exact h1 k ih
    | pred k ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Perm.mul_apply, hx'_i3]
      rcases ih with h | h
      · have : (x' ^ (-(k : ℤ))) (x' e3) = x' ((x' ^ (-(k : ℤ))) e3) := by
          rw [← Perm.mul_apply, ← Perm.mul_apply, show x' ^ (-(k : ℤ)) * x' = x' * x' ^ (-(k : ℤ)) by group]
        rw [hx'_e3, h, hx'_e3] at this; right; exact this
      · have : (x' ^ (-(k : ℤ))) (x' e3) = x' ((x' ^ (-(k : ℤ))) e3) := by
          rw [← Perm.mul_apply, ← Perm.mul_apply, show x' ^ (-(k : ℤ)) * x' = x' * x' ^ (-(k : ℤ)) by group]
        rw [hx'_e3, h, hx'_e2] at this; left; exact this
  have hnot_x' : ¬ x'.SameCycle e3 eyu := by
    rintro ⟨m, hm⟩
    rcases hx'_orb m with h | h
    · rw [h] at hm; exact hne_lr 3 (y₂ u₂) hm
    · rw [h] at hm; exact hne_lr 2 (y₂ u₂) hm
  have hox'_e3 : oL x' e3 = 2 := by
    refine (mkBaseOrbit x' (fun v => x' v) (fun _ => rfl) e3 2 (by decide) ?_ ?_).1
    · change x' (x' e3) = e3; rw [hx'_e3, hx'_e2]
    · intro k hk
      have hk1 : k.val = 1 := by omega
      rw [hk1]; change x' e3 ≠ e3; rw [hx'_e3]; exact hne_23
  have hX1_eq : x' * swap e3 eyu = X₁ := by simp [x', mul_assoc]
  have hX1_sc : X₁.SameCycle e0 e3 := by
    have hX1_e3 : X₁ e3 = e1 := by
      change permSum x₀ x₂ (swap e0 eyu e3) = e1
      rw [swap_apply_of_ne_of_ne hne_03.symm (hne_lr 3 (y₂ u₂)), permSum_inl, hx0_3]
    have hX1_e1 : X₁ e1 = e0 := by
      change permSum x₀ x₂ (swap e0 eyu e1) = e0
      rw [swap_apply_of_ne_of_ne hne_01.symm (hne_lr 1 (y₂ u₂)), permSum_inl, hx0_1]
    have h30 : X₁.SameCycle e3 e0 :=
      ⟨2, by rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Perm.mul_apply, hX1_e3, hX1_e1]⟩
    exact h30.symm
  have hoX1_e3 : oL X₁ e3 = 4 + k₂ := by
    rw [← oL_of_sameCycle hX1_sc, oL_mul_swap_left (permSum x₀ x₂) hnx0, permSum_oL_inl, permSum_oL_inr, hox0_0, hxu₂]
  have hox'_eyu : oL x' eyu = k₂ + 2 := by
    have h := oL_mul_swap_left x' hnot_x'
    rw [hX1_eq, hoX1_e3, hox'_e3] at h; omega
  have hfx' : fullCycleType x' = (k₂ + 2) ::ₘ 2 ::ₘ Multiset.replicate (d₂ - k₂) 1 := by
    have h := fullCycleType_mul_swap x' hnot_x'
    rw [hX1_eq, hfx1, hox'_e3, hox'_eyu] at h
    have hc : fullCycleType x' + {4 + k₂} =
        ((k₂ + 2) ::ₘ 2 ::ₘ Multiset.replicate (d₂ - k₂) 1) + {4 + k₂} := by
      calc fullCycleType x' + {4 + k₂}
          = fullCycleType x' + {2 + (k₂ + 2)} := by rw [show 4 + k₂ = 2 + (k₂ + 2) by omega]
        _ = ((4 + k₂) ::ₘ Multiset.replicate (d₂ - k₂) 1) + {2, k₂ + 2} := h.symm
        _ = ((k₂ + 2) ::ₘ 2 ::ₘ Multiset.replicate (d₂ - k₂) 1) + {4 + k₂} := by
          have : ({2, k₂ + 2} : Multiset ℕ) = {2} + {k₂ + 2} := rfl
          rw [this]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  exact ⟨x', y', z', e0, hxyz', htr', hfx', hfy', hfz', hoy_e0, hoz_e0⟩

/-! ### Section 2: Universal `multiTree_edgeAt_lift_p2` Theorem -/

private lemma split_sub_with_one {m sub : Multiset ℕ}
    (hle : sub ≤ m) (h1 : sub.count 1 + 1 ≤ m.count 1) :
    ∃ r, m = sub + r ∧ 1 ∈ r := by
  refine ⟨m - sub, (add_tsub_cancel_of_le hle).symm, Multiset.count_pos.mp ?_⟩
  rw [Multiset.count_sub]; omega

/-- Universal lift theorem turning any leaf-containing multi-tree `T` with `s₁ ≥ 1`, `v₁ ≥ 2`
    into a `HasEdgeAt (d₁ + 1)` with face `(f₁, 2, 1^{s₁ - 1})`, white `(w₁, 1, B₁')`,
    black `(v₁ + 1, C₁')`, and marked edge `(w₁, v₁ + 1)`. -/
private lemma multiTree_edgeAt_lift_p2 {d₁ w₁ v₁ : ℕ} {B₁' C₁' : Multiset ℕ}
    (hf1_ge3 : 3 ≤ B₁'.card + C₁'.card + 1)
    (hw1 : 1 ≤ w₁) (hv1 : 2 ≤ v₁) (hwv1 : 3 ≤ w₁ + v₁)
    (hB_pos : ∀ x ∈ B₁', 0 < x) (hC_ge2 : ∀ y ∈ C₁', 2 ≤ y)
    (hB_sum : w₁ + B₁'.sum = d₁) (hC_sum : v₁ + C₁'.sum = d₁)
    (hs1 : B₁'.card + C₁'.card + 2 ≤ d₁)
    (h1B : 1 ∈ B₁') :
    HasEdgeAt (d₁ + 1)
      ((B₁'.card + C₁'.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (d₁ - (B₁'.card + C₁'.card + 1) - 1) 1)
      (w₁ ::ₘ 1 ::ₘ B₁') ((v₁ + 1) ::ₘ C₁') w₁ (v₁ + 1) := by
  have hC_pos : ∀ y ∈ C₁', 0 < y := fun y hy => by have := hC_ge2 y hy; omega
  -- Case 1: w1 >= 2 and w1 + v1 >= 5 -> glue base_p2_12 onto universal_multiTree_edgeAt (d1 - 1)
  by_cases hcase1 : 2 ≤ w₁ ∧ 5 ≤ w₁ + v₁
  · have hT' : HasMultiTreeEdgeAt (d₁ - 1) ((w₁ - 1) ::ₘ B₁') ((v₁ - 1) ::ₘ C₁') (w₁ - 1) (v₁ - 1) :=
      universal_multiTree_edgeAt (d₁ - 1) hf1_ge3 (by omega) (by omega) (by omega)
        hB_pos hC_pos (by omega) (by omega) (by omega) (Or.inl h1B)
    have hg := glue_2edge_gen_at base_p2_12 hT'
    have hcast := hasEdgeAt_cast (show 2 + (d₁ - 1) = d₁ + 1 by omega) hg
    have hfx_eq : ({2} : Multiset ℕ) + ((B₁'.card + C₁'.card + 1) ::ₘ
        Multiset.replicate (d₁ - 1 - (B₁'.card + C₁'.card + 1)) 1) =
        (B₁'.card + C₁'.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (d₁ - (B₁'.card + C₁'.card + 1) - 1) 1 := by
      rw [show d₁ - 1 - (B₁'.card + C₁'.card + 1) = d₁ - (B₁'.card + C₁'.card + 1) - 1 by omega]
      simp only [Multiset.singleton_add, Multiset.cons_swap]
    have hfy_eq : (1 + (w₁ - 1)) ::ₘ ({1} + B₁') = w₁ ::ₘ 1 ::ₘ B₁' := by
      rw [show 1 + (w₁ - 1) = w₁ by omega, Multiset.singleton_add]
    have hfz_eq : (2 + (v₁ - 1)) ::ₘ (0 + C₁') = (v₁ + 1) ::ₘ C₁' := by
      rw [show 2 + (v₁ - 1) = v₁ + 1 by omega, zero_add]
    rw [hfx_eq, hfy_eq, hfz_eq, show 1 + (w₁ - 1) = w₁ by omega, show 2 + (v₁ - 1) = v₁ + 1 by omega] at hcast
    exact hcast
  -- Case 2: w1 = 2 and v1 = 2 -> glue_G4_edgeAt onto T2 (d1 - 3)
  by_cases hcase2 : w₁ = 2 ∧ v₁ = 2
  · rcases hcase2 with ⟨rfl, rfl⟩
    have hC_ne : C₁' ≠ 0 := by
      intro h0; rw [h0, Multiset.sum_zero] at hC_sum; omega
    have hC_card_pos : 1 ≤ C₁'.card := Multiset.card_pos.mpr hC_ne
    have hB_has_ge2 : ∃ x₀ ∈ B₁', 2 ≤ x₀ := by
      by_contra hno; push Not at hno
      have hall1 : ∀ x ∈ B₁', x = 1 := fun x hx => by have := hB_pos x hx; have := hno x hx; omega
      have hsum1 : B₁'.sum = B₁'.card := by
        have hrep : B₁' = Multiset.replicate B₁'.card 1 := by
          ext x; rw [Multiset.count_replicate]
          by_cases hx1 : x = 1
          · subst hx1; rw [if_pos rfl, Multiset.count_eq_card.mpr (fun y hy => (hall1 y hy).symm)]
          · rw [if_neg (Ne.symm hx1)]; exact Multiset.count_eq_zero.mpr (fun hm => hx1 (hall1 x hm))
        conv_lhs => rw [hrep]
        simp
      omega
    have hpair : ∃ x₀ ∈ B₁', ∃ y₀ ∈ C₁', 2 ≤ x₀ ∧ 2 ≤ y₀ ∧ 5 ≤ x₀ + y₀ := by
      by_cases hB3 : ∃ x₀ ∈ B₁', 3 ≤ x₀
      · rcases hB3 with ⟨x₀, hx₀, hx3⟩
        rcases Multiset.exists_mem_of_ne_zero hC_ne with ⟨y₀, hy₀⟩
        exact ⟨x₀, hx₀, y₀, hy₀, by omega, hC_ge2 y₀ hy₀, by have := hC_ge2 y₀ hy₀; omega⟩
      · push Not at hB3
        rcases hB_has_ge2 with ⟨x₀, hx₀, hx2⟩
        have hC3 : ∃ y₀ ∈ C₁', 3 ≤ y₀ := by
          by_contra hnoC; push Not at hnoC
          have hall2C : ∀ y ∈ C₁', y = 2 := fun y hy => by
            have := hC_ge2 y hy; have := hnoC y hy; omega
          have hCsum2 : C₁'.sum = 2 * C₁'.card := by
            have hrep : C₁' = Multiset.replicate C₁'.card 2 := by
              ext y; rw [Multiset.count_replicate]
              by_cases hy2 : y = 2
              · subst hy2; rw [if_pos rfl, Multiset.count_eq_card.mpr (fun z hz => (hall2C z hz).symm)]
              · rw [if_neg (Ne.symm hy2)]; exact Multiset.count_eq_zero.mpr (fun hm => hy2 (hall2C y hm))
            conv_lhs => rw [hrep]
            simp only [Multiset.sum_replicate, smul_eq_mul, mul_comm]
          have hBsum_le : B₁'.sum + 1 ≤ 2 * B₁'.card := by
            have h1 := Multiset.cons_erase h1B
            have hle2 : ∀ x ∈ B₁'.erase 1, x ≤ 2 := fun x hx => by
              have := hB3 x (Multiset.mem_of_mem_erase hx); omega
            have hsum_er : (B₁'.erase 1).sum ≤ 2 * (B₁'.erase 1).card := by
              have h := Multiset.sum_le_card_nsmul (B₁'.erase 1) 2 hle2
              simpa [smul_eq_mul, mul_comm] using h
            have hca := congrArg Multiset.card h1
            have hsu := congrArg Multiset.sum h1
            simp only [Multiset.card_cons, Multiset.sum_cons] at hca hsu; omega
          omega
        rcases hC3 with ⟨y₀, hy₀, hy3⟩
        exact ⟨x₀, hx₀, y₀, hy₀, hx2, by omega, by omega⟩
    rcases hpair with ⟨x₀, hx₀, y₀, hy₀, hx2, hy2, hxy5⟩
    have h1_ber : 1 ∈ B₁'.erase x₀ := (Multiset.mem_erase_of_ne (by omega)).mpr h1B
    have hB_er_card : (B₁'.erase x₀).card + 1 = B₁'.card := by
      have := congrArg Multiset.card (Multiset.cons_erase hx₀); simp at this; omega
    have hC_er_card : (C₁'.erase y₀).card + 1 = C₁'.card := by
      have := congrArg Multiset.card (Multiset.cons_erase hy₀); simp at this; omega
    have hB_er_sum : x₀ + (B₁'.erase x₀).sum = B₁'.sum := by
      have := congrArg Multiset.sum (Multiset.cons_erase hx₀); simp at this; exact this
    have hC_er_sum : y₀ + (C₁'.erase y₀).sum = C₁'.sum := by
      have := congrArg Multiset.sum (Multiset.cons_erase hy₀); simp at this; exact this
    have hB_card_ge2 : 2 ≤ B₁'.card := by
      have := Multiset.card_pos.mpr (fun h => Multiset.notMem_zero 1 (h ▸ h1_ber)); omega
    have hk2_val : ((x₀ - 1) ::ₘ B₁'.erase x₀).card + ((y₀ - 1) ::ₘ C₁'.erase y₀).card - 1 =
        B₁'.card + C₁'.card - 1 := by simp only [Multiset.card_cons]; omega
    have hT2_data : ∃ (x₂ y₂ z₂ : Perm (Fin (d₁ - 3))) (u₂ : Fin (d₁ - 3)),
        x₂ * y₂ * z₂ = 1 ∧ Transitive x₂ y₂ z₂ ∧
        fullCycleType x₂ = (B₁'.card + C₁'.card - 1) ::ₘ Multiset.replicate ((d₁ - 3) - (B₁'.card + C₁'.card - 1)) 1 ∧
        fullCycleType y₂ = (x₀ - 1) ::ₘ B₁'.erase x₀ ∧
        fullCycleType z₂ = (y₀ - 1) ::ₘ C₁'.erase y₀ ∧
        oL y₂ u₂ = x₀ - 1 ∧ oL z₂ u₂ = y₀ - 1 ∧ oL x₂ (y₂ u₂) = B₁'.card + C₁'.card - 1 := by
      by_cases hk2_ge3 : 3 ≤ (B₁'.erase x₀).card + (C₁'.erase y₀).card + 1
      · have hT2 : HasMultiTreeEdgeAt (d₁ - 3) ((x₀ - 1) ::ₘ B₁'.erase x₀) ((y₀ - 1) ::ₘ C₁'.erase y₀)
            (x₀ - 1) (y₀ - 1) :=
          universal_multiTree_edgeAt (d₁ - 3) hk2_ge3 (by omega) (by omega) (by omega)
            (fun x hx => hB_pos x (Multiset.mem_of_mem_erase hx))
            (fun y hy => hC_pos y (Multiset.mem_of_mem_erase hy))
            (by omega) (by omega) (by omega) (Or.inl h1_ber)
        have hres := edgeAt_on_large_face (by rw [hk2_val]; omega) hT2
        rw [hk2_val] at hres; exact hres
      · have hCer0 : C₁'.erase y₀ = 0 := Multiset.card_eq_zero.mp (by omega)
        have hgcd1 : (((x₀ - 1) ::ₘ B₁'.erase x₀) + ((y₀ - 1) ::ₘ C₁'.erase y₀)).gcd = 1 :=
          multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1_ber)))
        have hmt : HasMultiTree (d₁ - 3) ((x₀ - 1) ::ₘ B₁'.erase x₀) ((y₀ - 1) ::ₘ C₁'.erase y₀) := by
          apply universal_multiTree (((x₀ - 1) ::ₘ B₁'.erase x₀).card + ((y₀ - 1) ::ₘ C₁'.erase y₀).card)
            rfl (by simp) (by simp)
          · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | h
            · omega
            · exact hB_pos x (Multiset.mem_of_mem_erase h)
          · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | h
            · omega
            · exact hC_pos y (Multiset.mem_of_mem_erase h)
          · simp only [Multiset.sum_cons]; omega
          · simp only [Multiset.sum_cons]; omega
          · rw [hgcd1, one_mul, hk2_val]; omega
        rcases hmt with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, hyf₂, _⟩
        rw [hk2_val] at hgoL₂ hfx₂
        have hxm : x₀ - 1 ∈ fullCycleType y₂ := by rw [hfy₂]; exact Multiset.mem_cons_self _ _
        rcases exists_mem_oL_of_mem_fullCycleType hxm with ⟨u0, hu0⟩
        rcases hyf₂ u0 with ⟨u₂, hysc, hxsc⟩
        have hoy₂ : oL y₂ u₂ = x₀ - 1 := by rw [← oL_of_sameCycle hysc, hu0]
        have hox₂ : oL x₂ (y₂ u₂) = B₁'.card + C₁'.card - 1 := by rw [← oL_of_sameCycle hxsc, hgoL₂]
        have hoz₂ : oL z₂ u₂ = y₀ - 1 := by
          have hm := oL_mem_fullCycleType z₂ u₂
          rw [hfz₂, hCer0] at hm; simpa using hm
        exact ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hoy₂, hoz₂, hox₂⟩
    rcases hT2_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hoy₂, hoz₂, hox₂⟩
    have hg := glue_G4_edgeAt hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hoy₂ hoz₂ hox₂
    have hcast := hasEdgeAt_cast (show 4 + (d₁ - 3) = d₁ + 1 by omega) hg
    have hfx_eq : ((B₁'.card + C₁'.card - 1 + 2) ::ₘ 2 ::ₘ
        Multiset.replicate (d₁ - 3 - (B₁'.card + C₁'.card - 1)) 1) =
        (B₁'.card + C₁'.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (d₁ - (B₁'.card + C₁'.card + 1) - 1) 1 := by
      rw [show B₁'.card + C₁'.card - 1 + 2 = B₁'.card + C₁'.card + 1 by omega,
        show d₁ - 3 - (B₁'.card + C₁'.card - 1) = d₁ - (B₁'.card + C₁'.card + 1) - 1 by omega]
    have hfy_eq : (2 ::ₘ 1 ::ₘ (x₀ - 1 + 1) ::ₘ B₁'.erase x₀) = 2 ::ₘ 1 ::ₘ B₁' := by
      rw [show x₀ - 1 + 1 = x₀ by omega, Multiset.cons_erase hx₀]
    have hfz_eq : (3 ::ₘ (y₀ - 1 + 1) ::ₘ C₁'.erase y₀) = 3 ::ₘ C₁' := by
      rw [show y₀ - 1 + 1 = y₀ by omega, Multiset.cons_erase hy₀]
    rw [hfx_eq, hfy_eq, hfz_eq] at hcast
    exact hcast
  have hw1_eq : w₁ = 1 := by omega
  subst hw1_eq
  -- Case 3: w1 = 1 and (3 <= v1 or exists x in B1', 3 <= x) -> lift_opW on universal_multiTree_digonAt
  by_cases hcase3 : 3 ≤ v₁ ∨ ∃ x ∈ B₁', 3 ≤ x
  · have hgcd1 : ((v₁ ::ₘ C₁') + (1 ::ₘ B₁')).gcd = 1 :=
      multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self 1 B₁')))
    have hdig : HasMultiTreeDigonAt d₁ (v₁ ::ₘ C₁') (1 ::ₘ B₁') v₁ := by
      apply universal_multiTree_digonAt (C₁'.card + 1 + (1 ::ₘ B₁').card)
        rfl (by simp) hv1 hC_pos
        (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | h; exact Nat.one_pos; exact hB_pos x h)
        hC_sum (by simp only [Multiset.sum_cons]; omega)
        (by simp only [Multiset.card_cons]; omega)
        (by rw [hgcd1, one_mul]; simp only [Multiset.card_cons]; omega)
      rcases hcase3 with hv3 | ⟨x, hx, hx3⟩
      · exact Or.inl hv3
      · exact Or.inr (Or.inl ⟨x, Multiset.mem_cons_of_mem hx, hx3⟩)
    rcases hdig with ⟨x, y, z, _, u, hxyz, htr, _, hfx, hfy, hfz, hyu, hxu, _, _⟩
    have hcard_f : (v₁ ::ₘ C₁').card + (1 ::ₘ B₁').card - 1 = B₁'.card + C₁'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    rw [hcard_f] at hfx
    have hlift := lift_opW hxyz htr u
    dsimp only at hlift
    rcases hlift with ⟨hxyz', htr', hfx', hfy', hfz', hoy0, hoz0, _, _, _, _⟩
    rw [hxu, hfx] at hfx'
    rw [hyu, hfy] at hfy'
    rw [hfz] at hfz'
    have hfx_fin : fullCycleType (ext0 x * swap (y u).succ 0) =
        (B₁'.card + C₁'.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (d₁ - (B₁'.card + C₁'.card + 1) - 1) 1 := by
      have hrep : Multiset.replicate (d₁ - (B₁'.card + C₁'.card + 1)) 1 =
          1 ::ₘ Multiset.replicate (d₁ - (B₁'.card + C₁'.card + 1) - 1) 1 := by
        rw [← Multiset.replicate_succ, show d₁ - (B₁'.card + C₁'.card + 1) - 1 + 1 =
          d₁ - (B₁'.card + C₁'.card + 1) by omega]
      rw [hrep] at hfx'
      have hc : fullCycleType (ext0 x * swap (y u).succ 0) + {1} =
          ((B₁'.card + C₁'.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (d₁ - (B₁'.card + C₁'.card + 1) - 1) 1) + {1} := by
        calc fullCycleType (ext0 x * swap (y u).succ 0) + {1}
            = ((B₁'.card + C₁'.card + 1) ::ₘ 1 ::ₘ Multiset.replicate (d₁ - (B₁'.card + C₁'.card + 1) - 1) 1) + {1 + 1} := hfx'
          _ = ((B₁'.card + C₁'.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (d₁ - (B₁'.card + C₁'.card + 1) - 1) 1) + {1} := by
            simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel hc
    have hfy_fin : fullCycleType (ext0 y * swap u.succ 0) = (v₁ + 1) ::ₘ C₁' := by
      have hc : fullCycleType (ext0 y * swap u.succ 0) + {v₁} = ((v₁ + 1) ::ₘ C₁') + {v₁} := by
        calc fullCycleType (ext0 y * swap u.succ 0) + {v₁}
            = (v₁ ::ₘ C₁') + {v₁ + 1} := hfy'
          _ = ((v₁ + 1) ::ₘ C₁') + {v₁} := by simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel hc
    have hfz_fin : fullCycleType (ext0 z) = 1 ::ₘ 1 ::ₘ B₁' := by
      rw [hfz']; simp only [← Multiset.singleton_add]; abel
    have hsw : HasEdgeAt (d₁ + 1)
        ((B₁'.card + C₁'.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (d₁ - (B₁'.card + C₁'.card + 1) - 1) 1)
        ((v₁ + 1) ::ₘ C₁') (1 ::ₘ 1 ::ₘ B₁') (v₁ + 1) 1 :=
      ⟨ext0 x * swap (y u).succ 0, ext0 y * swap u.succ 0, ext0 z, 0,
        hxyz', htr', hfx_fin, hfy_fin, hfz_fin, by rw [hoy0, hyu], hoz0⟩
    exact hasEdgeAt_symm hsw
  -- Case 4: w1 = 1, v1 = 2, ∀ x ∈ B1', x ≤ 2
  · push Not at hcase3
    rcases hcase3 with ⟨hv1_lt3, hB_lt3⟩
    have hv1_eq2 : v₁ = 2 := by omega
    subst hv1_eq2
    have hB_le2 : ∀ x ∈ B₁', x = 1 ∨ x = 2 := fun x hx => by
      have := hB_pos x hx; have := hB_lt3 x hx; omega
    have hB_card_sum : B₁'.card = B₁'.count 1 + B₁'.count 2 ∧ B₁'.sum = B₁'.count 1 + 2 * B₁'.count 2 := by
      have hsplit : B₁' = Multiset.replicate (B₁'.count 1) 1 + Multiset.replicate (B₁'.count 2) 2 := by
        ext x; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
        by_cases h1 : x = 1
        · subst h1; simp
        · by_cases h2 : x = 2
          · subst h2; simp
          · simp only [if_neg (Ne.symm h1), if_neg (Ne.symm h2), add_zero]
            exact Multiset.count_eq_zero.mpr fun hm => by rcases hB_le2 x hm with rfl | rfl <;> contradiction
      have hca := congrArg Multiset.card hsplit
      have hsu := congrArg Multiset.sum hsplit
      simp only [Multiset.card_add, Multiset.card_replicate, Multiset.sum_add, Multiset.sum_replicate,
        smul_eq_mul, mul_one] at hca hsu
      exact ⟨hca, by omega⟩
    have hB2_ge : C₁'.card + 1 ≤ B₁'.count 2 := by omega
    have hC_ne : C₁' ≠ 0 := by intro h0; rw [h0, Multiset.sum_zero] at hC_sum; omega
    have hC_card_pos : 1 ≤ C₁'.card := Multiset.card_pos.mpr hC_ne
    have h1B_cnt : 1 ≤ B₁'.count 1 := Multiset.count_pos.mpr h1B
    -- Case 4a: exists y0 in C1', 4 <= y0 -> glue gadget_1_22_v3_z3
    by_cases hC4 : ∃ y₀ ∈ C₁', 4 ≤ y₀
    · rcases hC4 with ⟨y₀, hy₀, hy4⟩
      rcases split_sub_with_one (m := B₁') (sub := 2 ::ₘ {2})
        (Multiset.le_iff_count.mpr fun x => by
          simp only [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> (try subst_vars) <;> omega)
        (by simp only [Multiset.count_cons, Multiset.count_singleton, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]; omega)
        with ⟨B2, hB2_eq, h1B2⟩
      have hB2_card : B2.card + 2 = B₁'.card := by
        have := congrArg Multiset.card hB2_eq; simp at this; omega
      have hB2_sum : B2.sum + 4 = B₁'.sum := by
        have := congrArg Multiset.sum hB2_eq; simp at this; omega
      have hCer_card : (C₁'.erase y₀).card + 1 = C₁'.card := by
        have := congrArg Multiset.card (Multiset.cons_erase hy₀); simp at this; omega
      have hCer_sum : y₀ + (C₁'.erase y₀).sum = C₁'.sum := by
        have := congrArg Multiset.sum (Multiset.cons_erase hy₀); simp at this; exact this
      have hgcd1 : (((y₀ - 3) ::ₘ C₁'.erase y₀) + B2).gcd = 1 :=
        multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inr h1B2))
      have hmt : HasMultiTree (d₁ - 5) ((y₀ - 3) ::ₘ C₁'.erase y₀) B2 := by
        apply universal_multiTree (((y₀ - 3) ::ₘ C₁'.erase y₀).card + B2.card)
          rfl (by simp) (fun h => Multiset.notMem_zero 1 (h ▸ h1B2))
        · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | h
          · omega
          · exact hC_pos y (Multiset.mem_of_mem_erase h)
        · intro x hx; exact hB_pos x (hB2_eq ▸ Multiset.mem_add.mpr (Or.inr hx))
        · simp only [Multiset.sum_cons]; omega
        · omega
        · rw [hgcd1, one_mul]; simp only [Multiset.card_cons]; omega
      have hk2 : (C₁'.erase y₀).card + 1 + B2.card - 1 = B₁'.card + C₁'.card - 3 := by omega
      have hg := glue_faceAndEdge_multiTree hk2 gadget_1_22_v3_z3 hmt
      have hcast := hasEdgeAt_cast (show 6 + (d₁ - 5) = d₁ + 1 by omega) hg
      have hfx_eq : ((4 + (B₁'.card + C₁'.card - 3)) ::ₘ
          ({2} + Multiset.replicate (d₁ - 5 - (B₁'.card + C₁'.card - 3)) 1)) =
          (B₁'.card + C₁'.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (d₁ - (B₁'.card + C₁'.card + 1) - 1) 1 := by
        rw [show 4 + (B₁'.card + C₁'.card - 3) = B₁'.card + C₁'.card + 1 by omega,
          show d₁ - 5 - (B₁'.card + C₁'.card - 3) = d₁ - (B₁'.card + C₁'.card + 1) - 1 by omega,
          Multiset.singleton_add]
      have hfy_eq : ((y₀ - 3 + 3) ::ₘ ({3} + C₁'.erase y₀)) = 3 ::ₘ C₁' := by
        rw [show y₀ - 3 + 3 = y₀ by omega, Multiset.singleton_add, Multiset.cons_swap, Multiset.cons_erase hy₀]
      have hfz_eq : (1 ::ₘ 1 ::ₘ 2 ::ₘ {2}) + B2 = 1 ::ₘ 1 ::ₘ B₁' := by
        rw [hB2_eq]; simp only [← Multiset.singleton_add]; abel
      rw [hfx_eq, hfy_eq, hfz_eq] at hcast
      exact hasEdgeAt_symm hcast
    -- Case 4b: ∀ y ∈ C1', y ≤ 3 -> 2 <= C1'.card, 3 <= B1'.count 2, 3 in C1' -> glue gadget_1_22_v3_y1
    · push Not at hC4
      have hC_card_ge2 : 2 ≤ C₁'.card := by
        by_contra hlt
        have hc1 : C₁'.card = 1 := by omega
        rcases Multiset.card_eq_one.mp hc1 with ⟨y0, hy0⟩
        have hy0_le3 : y0 ≤ 3 := by have := hC4 y0 (by rw [hy0]; exact Multiset.mem_singleton_self y0); omega
        have hd_le5 : d₁ ≤ 5 := by rw [hy0, Multiset.sum_singleton] at hC_sum; omega
        omega
      have hB2_ge3 : 3 ≤ B₁'.count 2 := by omega
      have h3C : 3 ∈ C₁' := by
        by_contra h3nC
        have hall2C : ∀ y ∈ C₁', y = 2 := fun y hy => by
          have := hC_ge2 y hy; have := hC4 y hy
          have hne3 : y ≠ 3 := fun h => h3nC (h ▸ hy)
          omega
        have hCsum2 : C₁'.sum = 2 * C₁'.card := by
          have hrep : C₁' = Multiset.replicate C₁'.card 2 := by
            ext y; rw [Multiset.count_replicate]
            by_cases hy2 : y = 2
            · subst hy2; rw [if_pos rfl, Multiset.count_eq_card.mpr (fun z hz => (hall2C z hz).symm)]
            · rw [if_neg (Ne.symm hy2)]; exact Multiset.count_eq_zero.mpr (fun hm => hy2 (hall2C y hm))
          conv_lhs => rw [hrep]
          simp only [Multiset.sum_replicate, smul_eq_mul, mul_comm]
        omega
      rcases split_sub_with_one (m := B₁') (sub := 2 ::ₘ 2 ::ₘ {2})
        (Multiset.le_iff_count.mpr fun x => by
          simp only [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> (try subst_vars) <;> omega)
        (by simp only [Multiset.count_cons, Multiset.count_singleton, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]; omega)
        with ⟨B2, hB2_eq, h1B2⟩
      have hB2_card : B2.card + 3 = B₁'.card := by
        have := congrArg Multiset.card hB2_eq; simp at this; omega
      have hB2_sum : B2.sum + 6 = B₁'.sum := by
        have := congrArg Multiset.sum hB2_eq; simp at this; omega
      have hCer_card : (C₁'.erase 3).card + 1 = C₁'.card := by
        have := congrArg Multiset.card (Multiset.cons_erase h3C); simp at this; omega
      have hCer_sum : 3 + (C₁'.erase 3).sum = C₁'.sum := by
        have := congrArg Multiset.sum (Multiset.cons_erase h3C); simp at this; exact this
      have hCer_ne : C₁'.erase 3 ≠ 0 := Multiset.card_pos.mp (by omega)
      have hgcd1 : ((1 ::ₘ 1 ::ₘ B2) + C₁'.erase 3).gcd = 1 :=
        multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 _)))
      have hmt : HasMultiTree (d₁ - 5) (1 ::ₘ 1 ::ₘ B2) (C₁'.erase 3) := by
        apply universal_multiTree ((1 ::ₘ 1 ::ₘ B2).card + (C₁'.erase 3).card)
          rfl (by simp) hCer_ne
        · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx1
          · exact Nat.one_pos
          · rcases Multiset.mem_cons.mp hx1 with rfl | h
            · exact Nat.one_pos
            · exact hB_pos x (hB2_eq ▸ Multiset.mem_add.mpr (Or.inr h))
        · intro y hy; exact hC_pos y (Multiset.mem_of_mem_erase hy)
        · simp only [Multiset.sum_cons]; omega
        · omega
        · rw [hgcd1, one_mul]; simp only [Multiset.card_cons]; omega
      have hk2 : (1 ::ₘ B2).card + 1 + (C₁'.erase 3).card - 1 = B₁'.card + C₁'.card - 3 := by
        simp only [Multiset.card_cons]; omega
      have hg := glue_faceAndEdge_multiTree hk2 gadget_1_22_v3_y1 hmt
      have hcast := hasEdgeAt_cast (show 6 + (d₁ - 5) = d₁ + 1 by omega) hg
      have hfx_eq : ((4 + (B₁'.card + C₁'.card - 3)) ::ₘ
          ({2} + Multiset.replicate (d₁ - 5 - (B₁'.card + C₁'.card - 3)) 1)) =
          (B₁'.card + C₁'.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (d₁ - (B₁'.card + C₁'.card + 1) - 1) 1 := by
        rw [show 4 + (B₁'.card + C₁'.card - 3) = B₁'.card + C₁'.card + 1 by omega,
          show d₁ - 5 - (B₁'.card + C₁'.card - 3) = d₁ - (B₁'.card + C₁'.card + 1) - 1 by omega,
          Multiset.singleton_add]
      have hfy_eq : ((1 + 1) ::ₘ ((1 ::ₘ 2 ::ₘ {2}) + (1 ::ₘ B2))) = 1 ::ₘ 1 ::ₘ B₁' := by
        rw [hB2_eq]; simp only [← Multiset.singleton_add]; abel
      have hfz_eq : (3 ::ₘ {3}) + C₁'.erase 3 = 3 ::ₘ C₁' := by
        rw [Multiset.cons_add, Multiset.singleton_add, Multiset.cons_erase h3C]
      rw [hfx_eq, hfy_eq, hfz_eq] at hcast
      exact hcast

/-! ### Section 3: Decomposition of `a` (`4 ≤ q ≤ t`), `q = 4` Driver, and Helly `5 ≤ q ≤ t` Driver -/

/-- Decompose `a` with `r(a) = 3`, `a.count 2 = 1`, `3 ∉ a` as `t ::ₘ q ::ₘ 2 ::ₘ replicate s 1` (`4 ≤ q ≤ t`). -/
private lemma a_split_p2_ge4 {d : ℕ} {a : Multiset ℕ}
    (ha : Branch d a) (ha4 : 4 ≤ a.card)
    (hr3 : (a.filter (2 ≤ ·)).card = 3) (ha2 : a.count 2 = 1) (h3na : 3 ∉ a) :
    ∃ q t s : ℕ, 4 ≤ q ∧ q ≤ t ∧ 1 ≤ s ∧
      a = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧ t + q + 2 + s = d ∧ a.card = s + 3 := by
  have h2a : 2 ∈ a := Multiset.count_pos.mp (by omega)
  have hfilt_eq : a.filter (fun x => ¬ 2 ≤ x) = Multiset.replicate (a.count 1) 1 := by
    ext x
    rw [Multiset.count_filter, Multiset.count_replicate]
    by_cases hx1 : x = 1
    · subst hx1; simp
    · simp only [if_neg (Ne.symm hx1)]
      split_ifs with h
      · rfl
      · exact Multiset.count_eq_zero.mpr (fun hm => by have := ha.1 x hm; omega)
  have h2f : 2 ∈ a.filter (2 ≤ ·) := Multiset.mem_filter.mpr ⟨h2a, by decide⟩
  let rem := (a.filter (2 ≤ ·)).erase 2
  have hrem_card : rem.card = 2 := by
    have h1 := congrArg Multiset.card (Multiset.cons_erase h2f)
    simp only [Multiset.card_cons] at h1; dsimp only [rem]; omega
  rcases Multiset.card_eq_two.mp hrem_card with ⟨u, v, huv⟩
  let q := min u v
  let t := max u v
  have hqt_le : q ≤ t := min_le_max
  have hrem_eq : rem = t ::ₘ {q} := by
    rw [huv]
    rcases le_total u v with hle | hle
    · simp only [q, t, min_eq_left hle, max_eq_right hle]
      exact Multiset.cons_swap u v 0
    · simp only [q, t, min_eq_right hle, max_eq_left hle]; rfl
  have hf_eq : a.filter (2 ≤ ·) = t ::ₘ q ::ₘ {2} := by
    have h2 := (Multiset.cons_erase h2f).symm
    change a.filter (2 ≤ ·) = 2 ::ₘ rem at h2
    rw [h2, hrem_eq]; simp only [← Multiset.singleton_add]; abel
  have ha_eq : a = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate (a.count 1) 1 := by
    have hsp := (Multiset.filter_add_not (2 ≤ ·) a).symm
    rw [hf_eq, hfilt_eq] at hsp
    simpa only [Multiset.cons_add, Multiset.singleton_add] using hsp
  have hqf : q ∈ a.filter (2 ≤ ·) := by rw [hf_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
  have hq_ge2 : 2 ≤ q := (Multiset.mem_filter.mp hqf).2
  have hq_ne2 : q ≠ 2 := by
    intro hq2
    have hc2 := congrArg (Multiset.count 2) ha_eq
    rw [hq2] at hc2
    simp only [Multiset.count_cons, Multiset.count_replicate, ha2, ↓reduceIte] at hc2
    split_ifs at hc2 <;> omega
  have hq_ne3 : q ≠ 3 := fun h => h3na (h ▸ (Multiset.mem_filter.mp hqf).1)
  have ha_card : a.card = a.count 1 + 3 := by
    have := congrArg Multiset.card ha_eq
    simp only [Multiset.card_cons, Multiset.card_replicate] at this; omega
  have ha_sum : t + q + 2 + a.count 1 = d := by
    have := congrArg Multiset.sum ha_eq
    rw [ha.2.1] at this
    simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at this; omega
  exact ⟨q, t, a.count 1, by omega, hqt_le, by omega, ha_eq, ha_sum, ha_card⟩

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

/-- Any sorted ascending list `L` of positive integers with `∀ x ∈ L, x ≤ M` has consecutive gap `≤ M - 1`. -/
private lemma maxGapOk_of_pos_le {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) {M : ℕ}
    (hle : ∀ x ∈ L, x ≤ M) : maxGapOk (M - 1) L := by
  intro i hi
  have h1 : 1 ≤ L[i] := hpos _ (List.getElem_mem (by omega))
  have h2 : L[i + 1] ≤ M := hle _ (List.getElem_mem hi)
  omega

private lemma minSum_add_maxSum_compl (L : List ℕ) {k : ℕ} (hk : k ≤ L.length) :
    minSum L k + maxSum L (L.length - k) = L.sum := by
  rw [minSum, maxSum, show L.length - (L.length - k) = k by omega,
    ← List.sum_append, List.take_append_drop]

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

private lemma list_sum_ge_len_of_pos {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) : L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons]
    have ha := hpos a (by simp)
    have ht := ih (fun x hx => hpos x (by simp [hx]))
    omega

/-- If a sorted ascending list of positive integers has `L.length < L.sum`, then its top `k ≥ 1`
    elements sum to at least `k + 1`. -/
private lemma maxSum_ge_add_one {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ L, 1 ≤ x) (hgt : L.length < L.sum) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ L.length) :
    k + 1 ≤ maxSum L k := by
  have hne : L ≠ [] := by intro h; subst h; simp at hk1 hk; omega
  have hlast_ge2 : 2 ≤ L[L.length - 1]'(by omega) := by
    by_contra hle1
    have hall1 : ∀ x ∈ L, x ≤ 1 := by
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      have := list_getElem_mono_of_pairwise hsort (show i ≤ L.length - 1 by omega) (by omega)
      omega
    have hsum_le : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ 1) → l.sum ≤ l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.sum_cons, List.length_cons]
        have := hl a (by simp)
        have := ih (fun x hx => hl x (by simp [hx]))
        omega
    have := hsum_le L hall1
    omega
  have hdrop : L.drop (L.length - k) =
      (L.drop (L.length - k)).dropLast ++ [L[L.length - 1]'(by omega)] := by
    have hdne : L.drop (L.length - k) ≠ [] := by
      intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
    have hlast : (L.drop (L.length - k)).getLast hdne = L[L.length - 1]'(by omega) := by
      rw [List.getLast_eq_getElem]
      simp only [List.getElem_drop, List.length_drop]
      congr 1; omega
    rw [← hlast, List.dropLast_append_getLast hdne]
  have hdl_len : ((L.drop (L.length - k)).dropLast).length = k - 1 := by
    rw [List.length_dropLast, List.length_drop]; omega
  have hdl_ge : k - 1 ≤ ((L.drop (L.length - k)).dropLast).sum := by
    have hpos_dl : ∀ x ∈ (L.drop (L.length - k)).dropLast, 1 ≤ x := fun x hx =>
      hpos x (List.mem_of_mem_drop (List.mem_of_mem_dropLast hx))
    have hsum_ge : ∀ (l : List ℕ), (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.sum_cons, List.length_cons]
        have := hl a (by simp)
        have := ih (fun x hx => hl x (by simp [hx]))
        omega
    have := hsum_ge _ hpos_dl
    omega
  rw [maxSum, hdrop, List.sum_append, List.sum_singleton]
  omega

/-- Weak upper bound on `minSum L r`: either `minSum L r ≤ r`, or every element in the top
    `L.length - r` entries is `≥ 2`, giving `minSum L r + 2 * (L.length - r) ≤ L.sum`. -/
private lemma minSum_upper_weak {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ L, 1 ≤ x) {r : ℕ} (hr : r ≤ L.length) :
    minSum L r ≤ r ∨ minSum L r + 2 * (L.length - r) ≤ L.sum := by
  by_cases hrl : r = L.length
  · subst hrl; right; rw [minSum, List.take_length]; omega
  have hrlt : r < L.length := by omega
  by_cases hLr : L[r]'hrlt = 1
  · left
    have htake : ∀ x ∈ L.take r, x ≤ 1 := by
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      rw [List.length_take, Nat.min_eq_left hr] at hi
      rw [List.getElem_take]
      have := list_getElem_mono_of_pairwise hsort (show i ≤ r by omega) hrlt
      omega
    have hsum_le : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ 1) → l.sum ≤ l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.sum_cons, List.length_cons]
        have := hl a (by simp)
        have := ih (fun x hx => hl x (by simp [hx]))
        omega
    have := hsum_le (L.take r) htake
    rw [List.length_take, Nat.min_eq_left hr] at this
    exact this
  · right
    have hLr2 : 2 ≤ L[r]'hrlt := by
      have := hpos _ (List.getElem_mem hrlt); omega
    have hdrop2 : ∀ x ∈ L.drop r, 2 ≤ x := by
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      rw [List.length_drop] at hi
      rw [List.getElem_drop]
      have := list_getElem_mono_of_pairwise hsort (show r ≤ r + i by omega) (by omega)
      omega
    have hsum2 : ∀ (l : List ℕ), (∀ x ∈ l, 2 ≤ x) → 2 * l.length ≤ l.sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.sum_cons, List.length_cons]
        have := hl a (by simp)
        have := ih (fun x hx => hl x (by simp [hx]))
        omega
    have hge := hsum2 (L.drop r) hdrop2
    rw [List.length_drop] at hge
    have hsplit := congrArg List.sum (List.take_append_drop r L)
    rw [List.sum_append] at hsplit
    rw [minSum]; omega

/-- 1D Helly theorem for 3 upward-closed predicates `P₁, P₂, P₃` and 3 downward-closed predicates
    `Q₁, Q₂, Q₃` on `[lo, hi]`. -/
private lemma helly_1d_3x3 {lo hi : ℕ} (hlohi : lo ≤ hi)
    (P₁ P₂ P₃ Q₁ Q₂ Q₃ : ℕ → Prop)
    (hP_hi : P₁ hi ∧ P₂ hi ∧ P₃ hi)
    (hQ_lo : Q₁ lo ∧ Q₂ lo ∧ Q₃ lo)
    (hnojump : ∀ k, lo ≤ k → k < hi →
      (¬ P₁ k → Q₁ (k + 1) ∧ Q₂ (k + 1) ∧ Q₃ (k + 1)) ∧
      (¬ P₂ k → Q₁ (k + 1) ∧ Q₂ (k + 1) ∧ Q₃ (k + 1)) ∧
      (¬ P₃ k → Q₁ (k + 1) ∧ Q₂ (k + 1) ∧ Q₃ (k + 1))) :
    ∃ k, lo ≤ k ∧ k ≤ hi ∧ P₁ k ∧ P₂ k ∧ P₃ k ∧ Q₁ k ∧ Q₂ k ∧ Q₃ k := by
  classical
  let P : ℕ → Prop := fun k => P₁ k ∧ P₂ k ∧ P₃ k
  have hex : ∃ n, n ≤ hi - lo ∧ P (lo + n) := ⟨hi - lo, le_rfl, by rwa [Nat.add_sub_of_le hlohi]⟩
  let n₀ := Nat.find hex
  have hn₀_spec : n₀ ≤ hi - lo ∧ P (lo + n₀) := Nat.find_spec hex
  have hk_hi : lo + n₀ ≤ hi := by omega
  by_cases hn0 : n₀ = 0
  · refine ⟨lo, le_rfl, hlohi, ?_, ?_, ?_, hQ_lo.1, hQ_lo.2.1, hQ_lo.2.2⟩
    · have := hn₀_spec.2.1; rwa [hn0, Nat.add_zero] at this
    · have := hn₀_spec.2.2.1; rwa [hn0, Nat.add_zero] at this
    · have := hn₀_spec.2.2.2; rwa [hn0, Nat.add_zero] at this
  · have hlt : n₀ - 1 < n₀ := by omega
    have hnot : ¬ (n₀ - 1 ≤ hi - lo ∧ P (lo + (n₀ - 1))) := Nat.find_min hex hlt
    have hnotP : ¬ P (lo + (n₀ - 1)) := fun h => hnot ⟨by omega, h⟩
    have hkm : lo + (n₀ - 1) + 1 = lo + n₀ := by omega
    have hnj := hnojump (lo + (n₀ - 1)) (by omega) (by omega)
    have hQ : Q₁ (lo + n₀) ∧ Q₂ (lo + n₀) ∧ Q₃ (lo + n₀) := by
      rw [← hkm]
      by_cases h1 : P₁ (lo + (n₀ - 1))
      · by_cases h2 : P₂ (lo + (n₀ - 1))
        · exact hnj.2.2 (fun h3 => hnotP ⟨h1, h2, h3⟩)
        · exact hnj.2.1 h2
      · exact hnj.1 h1
    exact ⟨lo + n₀, by omega, hk_hi, hn₀_spec.2.1, hn₀_spec.2.2.1, hn₀_spec.2.2.2,
      hQ.1, hQ.2.1, hQ.2.2⟩

/-- Head Golden Crossing for any sorted ascending list `L` bounded above by `w`. -/
private lemma minSum_succ_le_maxSum_add_max {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k w : ℕ} (hk : k < L.length) (hle : ∀ x ∈ L, x ≤ w) :
    minSum L (k + 1) ≤ maxSum L k + w := by
  cases L with
  | nil => simp at hk
  | cons a t =>
    have ha : a ≤ w := hle a (by simp)
    have hk' : k ≤ t.length := by simpa using Nat.lt_succ_iff.mp hk
    have ht_sort : t.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
    have hmin : minSum (a :: t) (k + 1) = a + minSum t k := by simp [minSum]
    have hmax : maxSum (a :: t) k = maxSum t k := by
      rw [maxSum, maxSum, List.length_cons]
      have hpos : t.length + 1 - k = (t.length - k) + 1 := by omega
      rw [hpos, List.drop_succ_cons]
    rw [hmin, hmax]
    have := minSum_le_maxSum ht_sort hk'
    omega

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

/-- Lower bound on `minSum L k` for lists with elements `≥ 2`. -/
private lemma minSum_ge_two_mul {L : List ℕ} (h2 : ∀ x ∈ L, 2 ≤ x) {k : ℕ} (hk : k ≤ L.length) :
    2 * k ≤ minSum L k := by
  have hlen : (L.take k).length = k := by rw [List.length_take, Nat.min_eq_left hk]
  have htake2 : ∀ x ∈ L.take k, 2 ≤ x := fun x hx => h2 x (List.mem_of_mem_take hx)
  have hsum : ∀ (A : List ℕ), (∀ x ∈ A, 2 ≤ x) → 2 * A.length ≤ A.sum := by
    intro A hA
    induction A with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons, List.sum_cons]
      have := hA a (by simp)
      have := ih (fun x hx => hA x (by simp [hx]))
      omega
  have := hsum (L.take k) htake2
  rw [hlen] at this; exact this

/-- Split a sorted ascending list `L` whose elements are in `{1, w}` (`3 ≤ w`) into
    replicates of `1` and `w`, and extract a `k`-submultiset with exact sum in `[A, B]`
    whenever `B - A = w - 3` and `(B + 1 - minSum L k) % (w - 1) ≠ 0`. -/
private lemma sorted_1w_split_in_range {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {w k A B : ℕ} (hw3 : 3 ≤ w) (h1w : ∀ x ∈ L, x = 1 ∨ x = w)
    (hk : k ≤ L.length) (hBA : B = A + (w - 3))
    (hmin_le : minSum L k ≤ B) (hmax_ge : A ≤ maxSum L k)
    (hmod : (B + 1 - minSum L k) % (w - 1) ≠ 0) :
    ∃ s₁ s₂ : Multiset ℕ, (L : Multiset ℕ) = s₁ + s₂ ∧
      s₁.card = k ∧ A ≤ s₁.sum ∧ s₁.sum ≤ B := by
  let M : Multiset ℕ := (L : Multiset ℕ)
  let n1 := M.count 1
  let nw := M.count w
  have hM_eq : M = Multiset.replicate n1 1 + Multiset.replicate nw w := by
    apply Multiset.ext.mpr; intro x
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases hx1 : x = 1
    · subst hx1
      have hne : w ≠ 1 := by omega
      simp [n1, hne]
    · by_cases hxw : x = w
      · rw [hxw]
        have hne : (1 : ℕ) ≠ w := by omega
        simp [nw, hne]
      · have h0 : M.count x = 0 := Multiset.count_eq_zero.mpr (fun h => by
          rcases h1w x (Multiset.mem_coe.mp h) with rfl | rfl <;> contradiction)
        simp [h0, Ne.symm hx1, Ne.symm hxw]
  have hcardM : n1 + nw = L.length := by
    have := congrArg Multiset.card hM_eq
    simp only [M, Multiset.coe_card, Multiset.card_add, Multiset.card_replicate] at this
    omega
  have hL_eq : L = List.replicate n1 1 ++ List.replicate nw w := by
    have hperm : L.Perm (List.replicate n1 1 ++ List.replicate nw w) := by
      rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate]
      exact hM_eq
    have hsort2 : (List.replicate n1 1 ++ List.replicate nw w).Pairwise (· ≤ ·) := by
      rw [List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
        List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
      intro a ha b hb
      rw [List.mem_replicate.mp ha |>.2, List.mem_replicate.mp hb |>.2]; omega
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hsort hsort2
  have hmin_eq : minSum L k = k + (k - n1) * (w - 1) := by
    rw [minSum, hL_eq, List.take_append, List.sum_append,
      List.take_replicate, List.take_replicate, List.sum_replicate, List.sum_replicate]
    simp only [List.length_replicate, smul_eq_mul, mul_one]
    rw [Nat.min_eq_left (by omega : k - n1 ≤ nw)]
    have hw_eq : (k - n1) * w = (k - n1) + (k - n1) * (w - 1) := by
      have h := Nat.mul_add (k - n1) 1 (w - 1)
      rw [mul_one, show 1 + (w - 1) = w by omega] at h; exact h
    omega
  have hmax_eq : maxSum L k = k + min k nw * (w - 1) := by
    have hmin_c : minSum L (L.length - k) = (L.length - k) + (L.length - k - n1) * (w - 1) := by
      set r := L.length - k
      rw [minSum, hL_eq, List.take_append, List.sum_append,
        List.take_replicate, List.take_replicate, List.sum_replicate, List.sum_replicate]
      simp only [List.length_replicate, smul_eq_mul, mul_one]
      rw [Nat.min_eq_left (by omega : r - n1 ≤ nw)]
      have hw_eq : (r - n1) * w = (r - n1) + (r - n1) * (w - 1) := by
        have h := Nat.mul_add (r - n1) 1 (w - 1)
        rw [mul_one, show 1 + (w - 1) = w by omega] at h; exact h
      omega
    have hsumL : L.sum = n1 + nw * w := by
      rw [hL_eq, List.sum_append, List.sum_replicate, List.sum_replicate]
      simp [smul_eq_mul]
    have hcompl : minSum L (L.length - k) + maxSum L k = L.sum := by
      have h := minSum_add_maxSum_compl L (by omega : L.length - k ≤ L.length)
      rwa [Nat.sub_sub_self hk] at h
    have haux : (L.length - k - n1) + min k nw = nw := by omega
    have hw_nw : nw * w = nw + nw * (w - 1) := by
      have h := Nat.mul_add nw 1 (w - 1)
      rw [mul_one, show 1 + (w - 1) = w by omega] at h; exact h
    have hmul_add : (L.length - k - n1) * (w - 1) + min k nw * (w - 1) = nw * (w - 1) := by
      rw [← Nat.add_mul, haux]
    omega
  let q_step := (B - minSum L k) / (w - 1)
  let r_step := (B - minSum L k) % (w - 1)
  have hqr : q_step * (w - 1) + r_step = B - minSum L k := by
    dsimp only [q_step, r_step]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hr_lt : r_step < w - 1 := Nat.mod_lt _ (by omega)
  have hr_ne : r_step ≠ w - 2 := by
    intro heq
    have hmul : (q_step + 1) * (w - 1) = q_step * (w - 1) + (w - 1) := by
      rw [Nat.add_mul, one_mul]
    have : B + 1 - minSum L k = (q_step + 1) * (w - 1) := by omega
    rw [this, Nat.mul_mod_left] at hmod; exact hmod rfl
  have hr_le : r_step ≤ w - 3 := by omega
  let t := (k - n1) + q_step
  have ht_sum : k + t * (w - 1) = B - r_step := by
    have : t * (w - 1) = (k - n1) * (w - 1) + q_step * (w - 1) := Nat.add_mul _ _ _
    omega
  have ht_le_min : t ≤ min k nw := by
    by_contra hgt
    have hgt' : min k nw + 1 ≤ t := by omega
    have : maxSum L k + (w - 1) ≤ k + t * (w - 1) := by
      rw [hmax_eq]
      have h1 := Nat.mul_le_mul_right (w - 1) hgt'
      rw [Nat.add_mul, one_mul] at h1
      omega
    omega
  have ht_le_k : t ≤ k := le_trans ht_le_min (Nat.min_le_left _ _)
  have ht_le_nw : t ≤ nw := le_trans ht_le_min (Nat.min_le_right _ _)
  have hkt_le_n1 : k - t ≤ n1 := by
    have hkn : k - n1 ≤ t := Nat.le_add_right _ _
    omega
  refine ⟨Multiset.replicate (k - t) 1 + Multiset.replicate t w,
    Multiset.replicate (n1 - (k - t)) 1 + Multiset.replicate (nw - t) w, ?_, ?_, ?_, ?_⟩
  · change M = _
    rw [hM_eq]
    have h1 : Multiset.replicate (k - t) 1 + Multiset.replicate (n1 - (k - t)) 1 =
        Multiset.replicate n1 1 := by
      rw [← Multiset.replicate_add, Nat.add_sub_of_le hkt_le_n1]
    have h2 : Multiset.replicate t w + Multiset.replicate (nw - t) w =
        Multiset.replicate nw w := by
      rw [← Multiset.replicate_add, Nat.add_sub_of_le ht_le_nw]
    rw [← h1, ← h2]; ac_rfl
  · simp only [Multiset.card_add, Multiset.card_replicate]; omega
  · simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have : (k - t) + t * w = k + t * (w - 1) := by
      have h : t * w = t + t * (w - 1) := by
        have h1 := Nat.mul_add t 1 (w - 1); rw [mul_one, show 1 + (w - 1) = w by omega] at h1
        exact h1
      omega
    omega
  · simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have : (k - t) + t * w = k + t * (w - 1) := by
      have h : t * w = t + t * (w - 1) := by
        have h1 := Nat.mul_add t 1 (w - 1); rw [mul_one, show 1 + (w - 1) = w by omega] at h1
        exact h1
      omega
    omega

/-- Either `L` has consecutive gap `≤ w - 2`, or every element of `L` is `1` or `w`. -/
private lemma maxGapOk_w_sub2_or_1w {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {w : ℕ} (hw3 : 3 ≤ w) (hlo : ∀ x ∈ L, 1 ≤ x) (hhi : ∀ x ∈ L, x ≤ w) :
    maxGapOk (w - 2) L ∨ (∀ x ∈ L, x = 1 ∨ x = w) := by
  by_cases hgap : maxGapOk (w - 2) L
  · exact Or.inl hgap
  · right
    unfold maxGapOk at hgap
    push Not at hgap
    rcases hgap with ⟨i, hi, hlt⟩
    have hi_len : i < L.length := by omega
    have hLi1 : L[i]'hi_len = 1 := by
      have h1 := hlo L[i] (List.getElem_mem hi_len)
      have h2 := hhi L[i + 1] (List.getElem_mem hi)
      omega
    have hLi2 : L[i + 1]'hi = w := by
      have h1 := hlo L[i] (List.getElem_mem hi_len)
      have h2 := hhi L[i + 1] (List.getElem_mem hi)
      omega
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    by_cases hji : j ≤ i
    · left
      have h1 := hlo L[j] (List.getElem_mem hj)
      have h2 := list_getElem_mono_of_pairwise hsort hji hi_len
      omega
    · right
      have h1 := list_getElem_mono_of_pairwise hsort (by omega : i + 1 ≤ j) hj
      have h2 := hhi L[j] (List.getElem_mem hj)
      omega

/-- Exact `minSum L k % (w - 1) = k % (w - 1)` for a sorted list supported on `{1, w}`. -/
private lemma minSum_mod_of_1w {L : List ℕ} {w : ℕ} (hw3 : 3 ≤ w)
    (h1w : ∀ x ∈ L, x = 1 ∨ x = w) {k : ℕ} (hk : k ≤ L.length) :
    minSum L k % (w - 1) = k % (w - 1) := by
  have hsub : ∀ (M : List ℕ), (∀ x ∈ M, x = 1 ∨ x = w) → M.sum % (w - 1) = M.length % (w - 1) := by
    intro M hM
    induction M with
    | nil => simp
    | cons a t ih =>
      have ha := hM a (List.mem_cons_self)
      have ht := ih (fun x hx => hM x (List.mem_cons_of_mem a hx))
      simp only [List.sum_cons, List.length_cons]
      rcases ha with ha | ha
      · rw [ha, Nat.add_mod, ht, ← Nat.add_mod, Nat.add_comm 1]
      · have hw' : (w + t.sum) % (w - 1) = (1 + t.sum) % (w - 1) := by
          have h1 : w + t.sum = (w - 1) + (1 + t.sum) := by omega
          rw [h1, Nat.add_mod_left]
        rw [ha, hw', Nat.add_mod, ht, ← Nat.add_mod, Nat.add_comm 1]
  rw [minSum]
  have htake : ∀ x ∈ L.take k, x = 1 ∨ x = w := fun x hx => h1w x (List.mem_of_mem_take hx)
  rw [hsub (L.take k) htake, List.length_take, Nat.min_eq_left hk]

private lemma mod_eq_of_sub_mod_zero {a b m : ℕ} (hab : a ≤ b) (h : (b - a) % m = 0) :
    a % m = b % m := by
  have hb : b = a + (b - a) := by omega
  rw [hb, Nat.add_mod, h, add_zero, Nat.mod_mod]

private lemma dvd_sub_of_mod_eq {a b m : ℕ} (hab : a ≤ b) (h : a % m = b % m) :
    m ∣ (b - a) := by
  have h1 := Nat.div_add_mod a m
  have h2 := Nat.div_add_mod b m
  refine ⟨b / m - a / m, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

/-- If `A, B : List ℕ` have equal length, `A.sum = B.sum`, and `A[t] ≤ B[t]` pointwise,
    then `A[t] = B[t]` for every index `t`. -/
private lemma list_getElem_eq_of_sum_eq_le {A B : List ℕ} (hlen : A.length = B.length)
    (hsum : A.sum = B.sum) (hle : ∀ t (ht : t < A.length), A[t]'ht ≤ B[t]'(hlen ▸ ht)) :
    ∀ t (ht : t < A.length), A[t]'ht = B[t]'(hlen ▸ ht) := by
  induction A generalizing B with
  | nil => intro t ht; simp at ht
  | cons a as ih =>
    cases B with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      have hab : a ≤ b := hle 0 (by simp)
      have hle' : ∀ t (ht : t < as.length), as[t]'ht ≤ bs[t]'(hlen' ▸ ht) :=
        fun t ht => hle (t + 1) (by simp; omega)
      have hsum_le : as.sum ≤ bs.sum := list_sum_le_of_getElem_le hlen' hle'
      simp only [List.sum_cons] at hsum
      have ha_eq : a = b := by omega
      have hsum' : as.sum = bs.sum := by omega
      intro t ht
      cases t with
      | zero => exact ha_eq
      | succ t' => exact ih hlen' hsum' hle' t' (by simpa using ht)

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

/-- A genus-0 `r = 2` map with all black vertices of degree `2` (`c = 2^(d/2)`),
    tracking disjoint white-vertex orbit representatives partitioned into cycle (`bC`),
    `p`-face (`bP`), and `q`-face (`bQ`) buckets. -/
private def HasC2List (d p q s : ℕ) (bC bP bQ : List ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (fp fq : Fin d) (uC uP uQ : List (Fin d)),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = ((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ) ∧
    fullCycleType z = Multiset.replicate (d / 2) 2 ∧
    2 * (d / 2) = d ∧
    oL x fp = p ∧ oL x fq = q ∧ ¬ x.SameCycle fp fq ∧
    uC.map (oL y) = bC ∧ uP.map (oL y) = bP ∧ uQ.map (oL y) = bQ ∧
    (uC ++ uP ++ uQ).Pairwise (fun a b => ¬ y.SameCycle a b) ∧
    (∀ u ∈ uC, (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fp) ∧
               (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fq)) ∧
    (∀ u ∈ uP, ∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fp) ∧
    (∀ u ∈ uQ, ∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fq)

private lemma HasC2List.swap_pq {d p q s : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2List d p q s bC bP bQ) : HasC2List d q p s bC bQ bP := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩
  refine ⟨x, y, z, fq, fp, uC, uQ, uP, hxyz, htr, ?_, ?_, hfz, hd2, hfq, hfp,
    fun h => hne h.symm, hmC, hmQ, hmP, ?_, fun u hu => ⟨(hiC u hu).2, (hiC u hu).1⟩, hiQ, hiP⟩
  · rw [hfx, Multiset.cons_swap]
  · rw [hfy]
    have hperm : (bC ++ bP ++ bQ).Perm (bC ++ bQ ++ bP) := by
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left bC List.perm_append_comm
    exact Multiset.coe_eq_coe.mpr hperm
  · have hperm : (uC ++ uP ++ uQ).Perm (uC ++ uQ ++ uP) := by
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left uC List.perm_append_comm
    exact (hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw

private lemma HasC2List.perm {d p q s : ℕ} {bC bC' bP bP' bQ bQ' : List ℕ}
    (hC : bC.Perm bC') (hP : bP.Perm bP') (hQ : bQ.Perm bQ')
    (h : HasC2List d p q s bC bP bQ) : HasC2List d p q s bC' bP' bQ' := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩
  have liftPerm : ∀ {b b' : List ℕ}, b.Perm b' →
      ∀ {u : List (Fin d)}, u.map (oL y) = b → ∃ u' : List (Fin d), u.Perm u' ∧ u'.map (oL y) = b' := by
    intro b b' hp
    induction hp with
    | nil =>
      intro u hm
      have hu : u = [] := List.map_eq_nil_iff.mp hm
      subst hu; exact ⟨[], List.Perm.refl _, rfl⟩
    | cons _ _ ih =>
      intro u hm
      rcases u with _ | ⟨a, us⟩
      · simp at hm
      simp only [List.map_cons, List.cons.injEq] at hm
      rcases ih hm.2 with ⟨us', hus', hms'⟩
      exact ⟨a :: us', hus'.cons a, by simp [hm.1, hms']⟩
    | swap _ _ _ =>
      intro u hm
      rcases u with _ | ⟨a, _ | ⟨b, us⟩⟩
      · simp at hm
      · simp at hm
      simp only [List.map_cons, List.cons.injEq] at hm
      exact ⟨b :: a :: us, List.Perm.swap b a us, by simp [hm.1, hm.2.1, hm.2.2]⟩
    | trans _ _ ih1 ih2 =>
      intro u hm
      rcases ih1 hm with ⟨u1, hu1, hm1⟩
      rcases ih2 hm1 with ⟨u2, hu2, hm2⟩
      exact ⟨u2, hu1.trans hu2, hm2⟩
  rcases liftPerm hC hmC with ⟨uC', huC, hmC'⟩
  rcases liftPerm hP hmP with ⟨uP', huP, hmP'⟩
  rcases liftPerm hQ hmQ with ⟨uQ', huQ, hmQ'⟩
  have hperm_u : (uC ++ uP ++ uQ).Perm (uC' ++ uP' ++ uQ') := (huC.append huP).append huQ
  have hperm_b : (bC ++ bP ++ bQ).Perm (bC' ++ bP' ++ bQ') := (hC.append hP).append hQ
  refine ⟨x, y, z, fp, fq, uC', uP', uQ', hxyz, htr, hfx, ?_, hfz, hd2,
    hfp, hfq, hne, hmC', hmP', hmQ', ?_,
    fun u hu => hiC u (huC.mem_iff.mpr hu),
    fun u hu => hiP u (huP.mem_iff.mpr hu),
    fun u hu => hiQ u (huQ.mem_iff.mpr hu)⟩
  · rw [hfy]; exact Multiset.coe_eq_coe.mpr hperm_b
  · exact (hperm_u.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw

private lemma HasC2List.base_one : HasC2List 2 1 1 0 [2] [] [] := by
  have hct : (swap (0 : Fin 2) 1).cycleType = {2} := by
    have hcy : (swap (0 : Fin 2) 1).IsCycle := Equiv.Perm.isCycle_swap (by decide)
    rw [hcy.cycleType]; decide
  refine ⟨1, swap (0 : Fin 2) 1, swap (0 : Fin 2) 1, 1, 0, [0], [], [],
    by decide, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, rfl, rfl,
    by simp, ?_, by simp, by simp⟩
  · rw [transitive_iff_yz (by decide)]
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
    · exact ⟨swap 0 1, Subgroup.subset_closure (by simp), by decide⟩
    · exact ⟨swap 0 1, Subgroup.subset_closure (by simp), by decide⟩
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
  · simp [fullCycleType]
  · simp [fullCycleType, hct]
  · simp [fullCycleType, hct]
  · exact (oL_eq_one_iff (1 : Perm (Fin 2)) 1).mpr rfl
  · exact (oL_eq_one_iff (1 : Perm (Fin 2)) 0).mpr rfl
  · rintro ⟨k, hk⟩; simp at hk
  · have ho : oL (swap (0 : Fin 2) 1) 0 = 2 := by
      have hcy : (swap (0 : Fin 2) 1).IsCycle := Equiv.Perm.isCycle_swap (by decide)
      rw [oL_eq_card_cycleOf (by decide), hcy.cycleOf_eq (by decide)]; decide
    simp [ho]
  · intro u hu; simp at hu; subst hu
    exact ⟨⟨0, SameCycle.refl _ 0, by simp [SameCycle.refl]⟩,
           ⟨1, ⟨1, by decide⟩, by simp [SameCycle.refl]⟩⟩

private lemma HasC2List.subdiv_cycle_core {d r : ℕ} (hr : 1 ≤ r) (hd : d = 2 * r)
    (h : HasC2List d r r 0 (List.replicate r 2) [] []) :
    HasC2List (d + 2) (r + 1) (r + 1) 0 (List.replicate (r + 1) 2) [] [] := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, _, _⟩
  have huP_nil : uP = [] := List.map_eq_nil_iff.mp hmP
  have huQ_nil : uQ = [] := List.map_eq_nil_iff.mp hmQ
  subst huP_nil; subst huQ_nil
  have huC_ne : uC ≠ [] := by intro h0; rw [h0] at hmC; simp at hmC; omega
  rcases List.exists_cons_of_ne_nil huC_ne with ⟨u0, uC_rest, huC_eq⟩
  have hu0_in : u0 ∈ uC := by rw [huC_eq]; simp
  have hy_u0_2 : oL y u0 = 2 := by
    have hmem : oL y u0 ∈ List.replicate r 2 := by
      rw [← hmC]; exact List.mem_map.mpr ⟨u0, hu0_in, rfl⟩
    exact (List.mem_replicate.mp hmem).2
  rcases (hiC u0 hu0_in).1 with ⟨a1, hya1, hxa1_fp⟩
  rcases (hiC u0 hu0_in).2 with ⟨a2, hya2, hxa2_fq⟩
  have hy_a1_2 : oL y a1 = 2 := by rw [← oL_of_sameCycle hya1]; exact hy_u0_2
  have ha12_sc : y.SameCycle a1 a2 := hya1.symm.trans hya2
  have ha12_ne : a1 ≠ a2 := by
    intro heq; subst heq; exact hne (hxa1_fp.symm.trans hxa2_fq)
  rcases perm_apply_apply_of_oL_two hy_a1_2 with ⟨hyya1, _⟩
  have ha2_eq : a2 = y a1 := by
    rcases sameCycle_eq_or_apply_of_oL_two hy_a1_2 ha12_sc with h0 | h0
    · exact absurd h0.symm ha12_ne
    · exact h0
  let u : Fin d := a1
  have hxu_fq : x.SameCycle u fq := by
    have : y a2 = u := by rw [ha2_eq, hyya1]
    rw [← this]; exact hxa2_fq
  have hzu_2 : oL z u = 2 := by
    have hm := oL_mem_fullCycleType z u
    rw [hfz, Multiset.mem_replicate] at hm; exact hm.2
  rcases perm_apply_apply_of_oL_two hzu_2 with ⟨hzzu, huv_ne⟩
  let v : Fin d := z u
  have hxv_fp : x.SameCycle v fp := by
    have hxyv : x (y u) = v := by
      calc x (y u) = x (y (z v)) := by rw [hzzu]
        _ = (x * y * z) v := by simp [Perm.mul_apply]
        _ = v := by rw [hxyz]; rfl
    have h1 : x.SameCycle (y u) v := ⟨1, by simpa using hxyv⟩
    exact h1.symm.trans hxa1_fp
  -- Build the subdivided map on Fin (d + 2)
  have h01 : (0 : Fin (d + 2)) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
  have h10 : (1 : Fin (d + 2)) ≠ 0 := h01.symm
  have h1_eq : (1 : Fin (d + 2)) = (0 : Fin (d + 1)).succ := by ext; simp
  let s2 : Fin d → Fin (d + 2) := fun i => i.succ.succ
  have hs2_ne0 : ∀ i : Fin d, s2 i ≠ 0 := fun i => Fin.succ_ne_zero _
  have hs2_ne1 : ∀ i : Fin d, s2 i ≠ 1 := fun i h => by
    rw [h1_eq] at h; exact Fin.succ_ne_zero i (Fin.succ_injective _ h)
  have hs2_inj : Function.Injective s2 := fun _ _ h => Fin.succ_injective _ (Fin.succ_injective _ h)
  let t : Perm (Fin (d + 2)) := swap (0 : Fin (d + 2)) (s2 u)
  let x0 : Perm (Fin (d + 2)) := ext0 (ext0 x)
  let y0 : Perm (Fin (d + 2)) := ext0 (ext0 y)
  let z0 : Perm (Fin (d + 2)) := ext0 (ext0 z)
  let x' : Perm (Fin (d + 2)) := swap (s2 v) 1 * swap (s2 u) 0 * x0
  let y' : Perm (Fin (d + 2)) := y0 * swap (0 : Fin (d + 2)) 1
  let z' : Perm (Fin (d + 2)) := t * z0 * t * swap (1 : Fin (d + 2)) (s2 u)
  have hx0_0 : x0 0 = 0 := ext0_zero _
  have hx0_1 : x0 1 = 1 := by rw [h1_eq]; simp only [x0, ext0_succ, ext0_zero]
  have hx0_s : ∀ i : Fin d, x0 (s2 i) = s2 (x i) := fun i => by simp only [x0, s2, ext0_succ]
  have hy0_0 : y0 0 = 0 := ext0_zero _
  have hy0_1 : y0 1 = 1 := by rw [h1_eq]; simp only [y0, ext0_succ, ext0_zero]
  have hy0_s : ∀ i : Fin d, y0 (s2 i) = s2 (y i) := fun i => by simp only [y0, s2, ext0_succ]
  have hz0_0 : z0 0 = 0 := ext0_zero _
  have hz0_1 : z0 1 = 1 := by rw [h1_eq]; simp only [z0, ext0_succ, ext0_zero]
  have hz0_s : ∀ i : Fin d, z0 (s2 i) = s2 (z i) := fun i => by simp only [z0, s2, ext0_succ]
  have huv_s : s2 v ≠ s2 u := fun h => huv_ne (hs2_inj h)
  have hyz_inv : ∀ i : Fin d, x (y (z i)) = i := fun i => by
    have := congrArg (fun p : Perm (Fin d) => p i) hxyz
    simpa [Perm.mul_apply] using this
  have hmul : x' * y' * z' = 1 := by
    refine Equiv.ext fun w => ?_
    refine Fin.cases ?_ (fun w1 => Fin.cases ?_ (fun i => ?_) w1) w
    · simp only [Perm.mul_apply, Perm.one_apply, x', y', z', t]
      rw [swap_apply_of_ne_of_ne h01 (hs2_ne0 u).symm,
        swap_apply_left, hz0_s, swap_apply_of_ne_of_ne (hs2_ne0 v) huv_s,
        swap_apply_of_ne_of_ne (hs2_ne0 v) (hs2_ne1 v), hy0_s, hx0_s, hyz_inv,
        swap_apply_left, swap_apply_of_ne_of_ne (hs2_ne0 v).symm h01]
    · rw [← h1_eq]
      simp only [Perm.mul_apply, Perm.one_apply, x', y', z', t]
      rw [swap_apply_left, swap_apply_right, hz0_0, swap_apply_left,
        swap_apply_of_ne_of_ne (hs2_ne0 u) (hs2_ne1 u), hy0_s, hx0_s,
        show x (y u) = v from by rw [← hzzu]; exact hyz_inv v,
        swap_apply_of_ne_of_ne huv_s (hs2_ne0 v), swap_apply_left]
    · change (x' * y' * z') (s2 i) = s2 i
      by_cases hiu : i = u
      · subst hiu
        simp only [Perm.mul_apply, x', y', z', t]
        rw [swap_apply_right, swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm,
          hz0_1, swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm,
          swap_apply_right, hy0_0, hx0_0, swap_apply_right,
          swap_apply_of_ne_of_ne huv_s.symm (hs2_ne1 u)]
      · by_cases hiv : i = v
        · subst hiv
          simp only [Perm.mul_apply, x', y', z', t]
          rw [swap_apply_of_ne_of_ne (hs2_ne1 v) huv_s,
            swap_apply_of_ne_of_ne (hs2_ne0 v) huv_s, hz0_s, hzzu,
            swap_apply_right, swap_apply_left, hy0_1, hx0_1,
            swap_apply_of_ne_of_ne (hs2_ne1 u).symm h10, swap_apply_right]
        · have hzi_ne_u : z i ≠ u := fun h => hiv (z.injective (by rw [h]; exact hzzu.symm))
          have hzi_ne_v : z i ≠ v := fun h => hiu (z.injective h)
          simp only [Perm.mul_apply, x', y', z', t]
          rw [swap_apply_of_ne_of_ne (hs2_ne1 i) (fun h => hiu (hs2_inj h)),
            swap_apply_of_ne_of_ne (hs2_ne0 i) (fun h => hiu (hs2_inj h)),
            hz0_s,
            swap_apply_of_ne_of_ne (hs2_ne0 (z i)) (fun h => hzi_ne_u (hs2_inj h)),
            swap_apply_of_ne_of_ne (hs2_ne0 (z i)) (hs2_ne1 (z i)),
            hy0_s, hx0_s, hyz_inv,
            swap_apply_of_ne_of_ne (fun h => hiu (hs2_inj h)) (hs2_ne0 i),
            swap_apply_of_ne_of_ne (fun h => hiv (hs2_inj h)) (hs2_ne1 i)]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 2))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have hy01 : y' 0 = 1 := by simp only [y', Perm.mul_apply, swap_apply_left, hy0_1]
    have hz1u : z' 1 = s2 u := by
      simp only [z', t, Perm.mul_apply, swap_apply_left, swap_apply_right, hz0_0]
    have hz0v : z' 0 = s2 v := by
      simp only [z', t, Perm.mul_apply]
      rw [swap_apply_of_ne_of_ne h01 (hs2_ne0 u).symm, swap_apply_left, hz0_s,
        swap_apply_of_ne_of_ne (hs2_ne0 v) huv_s]
    have hstep : ∀ i : Fin d,
        (∃ g ∈ G, g (s2 i) = s2 (y i)) ∧ (∃ g ∈ G, g (s2 i) = s2 (z i)) := by
      intro i
      refine ⟨⟨y', hy', by
        simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne (hs2_ne0 i) (hs2_ne1 i), hy0_s]⟩, ?_⟩
      by_cases hiu : i = u
      · refine ⟨z' * y'⁻¹ * z', G.mul_mem (G.mul_mem hz' (G.inv_mem hy')) hz', ?_⟩
        have hzu' : z' (s2 u) = 1 := by
          simp only [z', t, Perm.mul_apply]
          rw [swap_apply_right, swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm, hz0_1,
            swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm]
        have hy10 : y'⁻¹ 1 = 0 := by rw [inv_eq_iff_eq]; exact hy01.symm
        rw [hiu]
        simp only [Perm.mul_apply, hzu', hy10, hz0v]
        rfl
      · by_cases hiv : i = v
        · refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hz' hy') hz', ?_⟩
          have hzv' : z' (s2 v) = 0 := by
            simp only [z', t, Perm.mul_apply]
            rw [swap_apply_of_ne_of_ne (hs2_ne1 v) huv_s,
              swap_apply_of_ne_of_ne (hs2_ne0 v) huv_s, hz0_s, hzzu, swap_apply_right]
          rw [hiv]
          simp only [Perm.mul_apply, hzv', hy01, hz1u]
          exact congrArg s2 hzzu.symm
        · have hzi_ne_u : z i ≠ u := fun h => hiv (z.injective (by rw [h]; exact hzzu.symm))
          refine ⟨z', hz', ?_⟩
          simp only [z', t, Perm.mul_apply]
          rw [swap_apply_of_ne_of_ne (hs2_ne1 i) (fun h => hiu (hs2_inj h)),
            swap_apply_of_ne_of_ne (hs2_ne0 i) (fun h => hiu (hs2_inj h)),
            hz0_s,
            swap_apply_of_ne_of_ne (hs2_ne0 (z i)) (fun h => hzi_ne_u (hs2_inj h))]
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ i : Fin d, ∃ g ∈ G, g (s2 i) = s2 (g0 i) := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs => intro i; rcases hs with rfl | rfl; exact (hstep i).1; exact (hstep i).2
      | one => intro i; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro i; rcases ih2 i with ⟨g2, hg2, h2⟩; rcases ih1 (f2 i) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro i; rcases ih (f⁻¹ i) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (s2 (f⁻¹ i)) = s2 i := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ w : Fin (d + 2), ∃ g ∈ G, g 0 = w := by
      intro w
      refine Fin.cases ⟨1, G.one_mem, rfl⟩ (fun w1 => Fin.cases ?_ (fun i => ?_) w1) w
      · rw [← h1_eq]; exact ⟨y', hy', hy01⟩
      · rcases htr_yz u i with ⟨g0, hg0, hgi⟩
        rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
        exact ⟨g * z' * y', G.mul_mem (G.mul_mem hg hz') hy',
          by simp only [Perm.mul_apply, hy01, hz1u, hgg, hgi]; rfl⟩
    intro a b
    rcases hreach0 a with ⟨ga, hga, ha⟩
    rcases hreach0 b with ⟨gb, hgb, hb⟩
    exact ⟨gb * ga⁻¹, G.mul_mem hgb (G.inv_mem hga), by simp [← ha, hb]⟩
  -- Compute fullCycleType of x', y', z'
  have hx0_sc : ∀ i j : Fin d, x0.SameCycle (s2 i) (s2 j) ↔ x.SameCycle i j := fun i j => by
    simp only [x0, s2, ext0_sameCycle_succ]
  have hx0_n0 : ∀ i : Fin d, ¬ x0.SameCycle (s2 i) 0 := fun i => ext0_not_sameCycle_zero (ext0 x) i.succ
  have hx0_n1 : ∀ i : Fin d, ¬ x0.SameCycle (s2 i) 1 := fun i h => by
    rw [h1_eq] at h
    exact ext0_not_sameCycle_zero x i ((ext0_sameCycle_succ (ext0 x) i.succ 0).mp h)
  have hx0_n01 : ¬ x0.SameCycle 0 1 := fun h => by
    rw [h1_eq] at h; exact ext0_not_sameCycle_zero (ext0 x) 0 h.symm
  have hx0_oL : ∀ i : Fin d, oL x0 (s2 i) = oL x i := fun i => by simp only [x0, s2, ext0_oL_succ]
  have hx0_oL0 : oL x0 0 = 1 := ext0_oL_zero _
  have hx0_oL1 : oL x0 1 = 1 := by rw [h1_eq]; simp only [x0, ext0_oL_succ, ext0_oL_zero]
  have hnuv : ¬ x0.SameCycle (s2 u) (s2 v) := fun hc =>
    hne (hxv_fp.symm.trans (((hx0_sc u v).mp hc).symm.trans hxu_fq))
  have hn0v : ¬ x0.SameCycle 0 (s2 v) := fun hc => hx0_n0 v hc.symm
  let x1 : Perm (Fin (d + 2)) := swap (s2 u) 0 * x0
  have hx1_n1 : ¬ x1.SameCycle (s2 v) 1 := by
    intro hsc
    have h := (sameCycle_swap_mul_other x0 hnuv hn0v (y := 1)).mp hsc
    exact hx0_n1 v h
  have hfx1 : fullCycleType x1 + {r} = (r ::ₘ r ::ₘ {1}) + {r + 1} := by
    have h := fullCycleType_swap_mul x0 (hx0_n0 u)
    have hct0 : fullCycleType x0 = fullCycleType x + {1} + {1} := by
      simp only [x0, ext0_fullCycleType]
    rw [hct0, hfx, hx0_oL, hx0_oL0, oL_of_sameCycle hxu_fq, hfq] at h
    have hpair : ({r, 1} : Multiset ℕ) = {r} + {1} := rfl
    rw [hpair] at h
    have h2 : fullCycleType x1 + {r} + {1} = ((r ::ₘ r ::ₘ {1}) + {r + 1}) + {1} := by
      simpa [x1, Multiset.replicate_zero, ← Multiset.singleton_add, add_assoc, add_comm, add_left_comm] using h
    exact add_right_cancel h2
  have hfx' : fullCycleType x' = (r + 1) ::ₘ (r + 1) ::ₘ Multiset.replicate 0 1 := by
    have hfx1_eq : fullCycleType x1 = (r + 1) ::ₘ r ::ₘ {1} := by
      have h1 : fullCycleType x1 + {r} = ((r + 1) ::ₘ r ::ₘ {1}) + {r} := by
        rw [hfx1]; simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have h := fullCycleType_swap_mul x1 hx1_n1
    have hoLv : oL x1 (s2 v) = r := by
      rw [oL_swap_mul_other x0 hnuv hn0v, hx0_oL, oL_of_sameCycle hxv_fp, hfp]
    have hoL1 : oL x1 1 = 1 := by
      rw [oL_swap_mul_other x0 (hx0_n1 u) hx0_n01, hx0_oL1]
    rw [hoLv, hoL1, hfx1_eq] at h
    have hpair : ({r, 1} : Multiset ℕ) = {r} + {1} := rfl
    rw [hpair] at h
    have h2 : fullCycleType (swap (s2 v) 1 * x1) + ({r} + {1}) =
        ((r + 1) ::ₘ (r + 1) ::ₘ Multiset.replicate 0 1) + ({r} + {1}) := by
      rw [h]; simp only [Multiset.replicate_zero, ← Multiset.singleton_add, add_zero]; abel
    have h3 := add_right_cancel h2
    have hx'_eq0 : x' = swap (s2 v) 1 * x1 := mul_assoc _ _ _
    rw [hx'_eq0]
    exact h3
  have hny01 : ¬ y0.SameCycle 0 1 := fun h => by
    rw [h1_eq] at h; exact ext0_not_sameCycle_zero (ext0 y) 0 h.symm
  have hy0_oL1 : oL y0 1 = 1 := by rw [h1_eq]; simp only [y0, ext0_oL_succ, ext0_oL_zero]
  have hfy' : fullCycleType y' = ((List.replicate (r + 1) 2 ++ [] ++ [] : List ℕ) : Multiset ℕ) := by
    have h := fullCycleType_mul_swap y0 hny01
    have hct0 : fullCycleType y0 = fullCycleType y + {1} + {1} := by simp only [y0, ext0_fullCycleType]
    rw [hct0, hfy, ext0_oL_zero, hy0_oL1] at h
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at h
    have h2 : fullCycleType y' + ({1} + {1}) = (2 ::ₘ ((List.replicate r 2 : List ℕ) : Multiset ℕ)) + ({1} + {1}) := by
      simpa [y', List.append_nil, ← Multiset.singleton_add, add_assoc, add_comm, add_left_comm] using h
    have h3 := add_right_cancel h2
    simpa [List.replicate_succ, List.append_nil] using h3
  have hfz' : fullCycleType z' = Multiset.replicate ((d + 2) / 2) 2 := by
    let z1 : Perm (Fin (d + 2)) := t * z0 * t
    have hct_z1 : fullCycleType z1 = fullCycleType z0 := by
      have : z1 = t * z0 * t⁻¹ := by simp [z1, t]
      rw [this, fullCycleType_conj]
    have hz1_1 : z1 1 = 1 := by
      simp only [z1, t, Perm.mul_apply]
      rw [swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm, hz0_1,
        swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm]
    have hz1_su : z1 (s2 u) = s2 u := by
      simp only [z1, t, Perm.mul_apply, swap_apply_right, hz0_0, swap_apply_left]
    have hnz1 : ¬ z1.SameCycle 1 (s2 u) := by
      rintro ⟨k, hk⟩
      have hfix : (z1 ^ k) 1 = 1 := by
        have : ∀ n : ℕ, (z1 ^ n) 1 = 1 := fun n => by
          induction n with | zero => rfl | succ n ih => rw [pow_succ', Perm.mul_apply, ih, hz1_1]
        have hinv1 : z1⁻¹ 1 = 1 := by rw [inv_eq_iff_eq]; exact hz1_1.symm
        have hneg : ∀ n : ℕ, (z1⁻¹ ^ n) 1 = 1 := fun n => by
          induction n with | zero => rfl | succ n ih => rw [pow_succ', Perm.mul_apply, ih, hinv1]
        cases k with
        | ofNat n => simpa using this n
        | negSucc n => simpa [zpow_negSucc, inv_pow] using hneg (n + 1)
      exact hs2_ne1 u (hfix ▸ hk).symm
    have h := fullCycleType_mul_swap z1 hnz1
    rw [hct_z1, show fullCycleType z0 = fullCycleType z + {1} + {1} from by simp only [z0, ext0_fullCycleType],
      hfz, (oL_eq_one_iff z1 1).mpr hz1_1, (oL_eq_one_iff z1 (s2 u)).mpr hz1_su] at h
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at h
    have h2 : fullCycleType z' + ({1} + {1}) =
        (2 ::ₘ Multiset.replicate (d / 2) 2) + ({1} + {1}) := by
      simpa [z', ← Multiset.singleton_add, add_assoc, add_comm, add_left_comm] using h
    have h3 := add_right_cancel h2
    have hdiv : (d + 2) / 2 = d / 2 + 1 := by omega
    rw [hdiv, Multiset.replicate_succ]; exact h3
  -- Orbit lengths and incidence on the new map
  have hy'_sc_s : ∀ i j : Fin d, y'.SameCycle (s2 i) (s2 j) ↔ y.SameCycle i j := by
    intro i j
    have hni0 : ¬ y0.SameCycle 0 (s2 i) := fun h => ext0_not_sameCycle_zero (ext0 y) i.succ h.symm
    have hni1 : ¬ y0.SameCycle 1 (s2 i) := fun h => by
      rw [h1_eq] at h
      exact ext0_not_sameCycle_zero y i ((ext0_sameCycle_succ (ext0 y) 0 i.succ).mp h).symm
    rw [sameCycle_mul_swap_other y0 hni0 hni1]
    simp only [y0, s2, ext0_sameCycle_succ]
  have hy'_n0_s : ∀ i : Fin d, ¬ y'.SameCycle 0 (s2 i) := by
    intro i hsc
    rcases (sameCycle_mul_swap y0 hny01 (s2 i)).mp hsc with h0 | h1
    · exact ext0_not_sameCycle_zero (ext0 y) i.succ h0.symm
    · rw [h1_eq] at h1
      exact ext0_not_sameCycle_zero y i ((ext0_sameCycle_succ (ext0 y) 0 i.succ).mp h1).symm
  have hy'_oL_0 : oL y' 0 = 2 := by
    rw [oL_mul_swap_left y0 hny01, ext0_oL_zero, hy0_oL1]
  have hy'_oL_s : ∀ i : Fin d, oL y' (s2 i) = oL y i := by
    intro i
    have hni0 : ¬ y0.SameCycle 0 (s2 i) := fun h => ext0_not_sameCycle_zero (ext0 y) i.succ h.symm
    have hni1 : ¬ y0.SameCycle 1 (s2 i) := fun h => by
      rw [h1_eq] at h
      exact ext0_not_sameCycle_zero y i ((ext0_sameCycle_succ (ext0 y) 0 i.succ).mp h).symm
    rw [oL_mul_swap_other y0 hni0 hni1]; simp only [y0, s2, ext0_oL_succ]
  have hx1_ni1 : ∀ i : Fin d, ¬ x1.SameCycle 1 (s2 i) := by
    intro i hc
    exact hx0_n1 i ((sameCycle_swap_mul_other x0 (hx0_n1 u) hx0_n01 (y := s2 i)).mp hc).symm
  have hx'_eq : x' = swap (s2 v) 1 * x1 := mul_assoc _ _ _
  have hx'_sc_s : ∀ i j : Fin d, x'.SameCycle (s2 i) (s2 j) ↔ x.SameCycle i j := by
    intro i j
    have h1 : x1.SameCycle (s2 i) (s2 j) ↔ x.SameCycle i j := by
      simp only [x1, x0, s2, sameCycle_swap_zero_mul_iff, ext0_sameCycle_succ]
    have h2 : x'.SameCycle (s2 i) (s2 j) ↔ x1.SameCycle (s2 i) (s2 j) := by
      rw [hx'_eq]
      by_cases hsc : x1.SameCycle (s2 v) (s2 i)
      · rw [show (swap (s2 v) 1 * x1).SameCycle (s2 i) (s2 j) ↔
            (swap (s2 v) 1 * x1).SameCycle (s2 v) (s2 j) from
          ⟨fun h => ((sameCycle_swap_mul x1 hx1_n1 (s2 i)).mpr (Or.inl hsc)).trans h,
           fun h => ((sameCycle_swap_mul x1 hx1_n1 (s2 i)).mpr (Or.inl hsc)).symm.trans h⟩,
          sameCycle_swap_mul x1 hx1_n1 (s2 j)]
        constructor
        · rintro (hj | hj)
          · exact hsc.symm.trans hj
          · exact absurd hj (hx1_ni1 j)
        · intro hij; exact Or.inl (hsc.trans hij)
      · exact sameCycle_swap_mul_other x1 hsc (hx1_ni1 i) (y := s2 j)
    exact h2.trans h1
  have hx'_fp : oL x' (s2 fp) = r + 1 := by
    have hsc : x'.SameCycle (s2 v) (s2 fp) := (hx'_sc_s v fp).mpr hxv_fp
    rw [← oL_of_sameCycle hsc, hx'_eq, oL_swap_mul_left x1 hx1_n1]
    have hoLv : oL x1 (s2 v) = r := by
      rw [oL_swap_mul_other x0 hnuv hn0v, hx0_oL, oL_of_sameCycle hxv_fp, hfp]
    have hoL1 : oL x1 1 = 1 := by
      rw [oL_swap_mul_other x0 (hx0_n1 u) hx0_n01, hx0_oL1]
    omega
  have hx'_fq : oL x' (s2 fq) = r + 1 := by
    have hsc1 : x1.SameCycle (s2 u) (s2 fq) := by
      simp only [x1, x0, s2, sameCycle_swap_zero_mul_iff, ext0_sameCycle_succ]; exact hxu_fq
    have hne_vq : ¬ x1.SameCycle (s2 v) (s2 fq) := by
      intro hc
      have : x.SameCycle v fq := by
        simpa [x1, x0, s2, sameCycle_swap_zero_mul_iff, ext0_sameCycle_succ] using hc
      exact hne (hxv_fp.symm.trans this)
    rw [hx'_eq, oL_swap_mul_other x1 hne_vq (hx1_ni1 fq), ← oL_of_sameCycle hsc1,
      oL_swap_mul_left x0 (hx0_n0 u), hx0_oL, hx0_oL0, oL_of_sameCycle hxu_fq, hfq]
  have hx'_1_fp : x'.SameCycle 1 (s2 fp) := by
    have h1 : x'.SameCycle (s2 v) 1 := (sameCycle_swap_mul x1 hx1_n1 1).mpr (Or.inr (SameCycle.refl _ 1))
    exact h1.symm.trans ((hx'_sc_s v fp).mpr hxv_fp)
  have hx'_0_fq : x'.SameCycle 0 (s2 fq) := by
    have h0u : x1.SameCycle (s2 u) 0 := (sameCycle_swap_mul x0 (hx0_n0 u) 0).mpr (Or.inr (SameCycle.refl _ 0))
    have h0q : x1.SameCycle 0 (s2 fq) := h0u.symm.trans (by
      simp only [x1, x0, s2, sameCycle_swap_zero_mul_iff, ext0_sameCycle_succ]; exact hxu_fq)
    have hne_v0 : ¬ x1.SameCycle (s2 v) 0 := fun hc => by
      have : x1.SameCycle (s2 v) (s2 u) := hc.trans h0u.symm
      have : x.SameCycle v u := by simpa [x1, x0, s2, sameCycle_swap_zero_mul_iff, ext0_sameCycle_succ] using this
      exact hne (hxv_fp.symm.trans (this.trans hxu_fq))
    have hne_10 : ¬ x1.SameCycle 1 0 := fun hc =>
      hx1_ni1 u (hc.trans h0u.symm)
    exact (sameCycle_swap_mul_other x1 hne_v0 hne_10 (y := s2 fq)).mpr h0q
  refine ⟨x', y', z', s2 fp, s2 fq, 0 :: uC.map s2, [], [],
    hmul, htr', hfx', hfy', hfz', by omega, hx'_fp, hx'_fq,
    fun hc => hne ((hx'_sc_s fp fq).mp hc), ?_, rfl, rfl, ?_, ?_, by simp, by simp⟩
  · simp only [List.map_cons, List.map_map, hy'_oL_0, List.replicate_succ]
    congr 1
    simpa [Function.comp_def, hy'_oL_s] using hmC
  · simp only [List.append_nil, List.pairwise_cons, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine ⟨fun i _ => hy'_n0_s i, ?_⟩
    rw [List.pairwise_map]
    simp only [List.append_nil] at hpw
    exact hpw.imp (fun {a b} hab hsc => hab ((hy'_sc_s a b).mp hsc))
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · refine ⟨⟨0, SameCycle.refl _ 0, by simpa [y', hy0_1] using hx'_1_fp⟩,
              ⟨1, ⟨1, by simp only [zpow_one, y', Perm.mul_apply, swap_apply_left, hy0_1]⟩,
               by simpa [y', hy0_0] using hx'_0_fq⟩⟩
    · rcases List.mem_map.mp hw' with ⟨i, hi, rfl⟩
      rcases (hiC i hi).1 with ⟨a, hya, hxa⟩
      rcases (hiC i hi).2 with ⟨b, hyb, hxb⟩
      have hy'_s : ∀ k : Fin d, y' (s2 k) = s2 (y k) := fun k => by
        simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne (hs2_ne0 k) (hs2_ne1 k), hy0_s]
      exact ⟨⟨s2 a, (hy'_sc_s i a).mpr hya, by rw [hy'_s]; exact (hx'_sc_s (y a) fp).mpr hxa⟩,
             ⟨s2 b, (hy'_sc_s i b).mpr hyb, by rw [hy'_s]; exact (hx'_sc_s (y b) fq).mpr hxb⟩⟩

private lemma HasC2List.subdiv_cycle {r : ℕ} (hr : 1 ≤ r)
    (h : HasC2List (2 * r) r r 0 (List.replicate r 2) [] []) :
    HasC2List (2 * (r + 1)) (r + 1) (r + 1) 0 (List.replicate (r + 1) 2) [] [] :=
  HasC2List.subdiv_cycle_core hr rfl h

private lemma hasC2_cycle (r : ℕ) (hr : 1 ≤ r) :
    HasC2List (2 * r) r r 0 (List.replicate r 2) [] [] := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => exact HasC2List.base_one
    | succ r' => exact HasC2List.subdiv_cycle (by omega) (ih (by omega))

/-- Core loop lift: applies `lift_opA 0 ∘ lift_opW a` at an edge `a` touching `fp`,
    increasing `oL y a` by `+2`, `p` by `+1`, `s` by `+1`, and adding a `2`-cycle to `z`. -/
private lemma lift_loop_at_core {d p q s : ℕ} {x y z : Perm (Fin d)} {fp fq a : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hfz : fullCycleType z = Multiset.replicate (d / 2) 2)
    (hfp : oL x fp = p) (hfq : oL x fq = q) (hne : ¬ x.SameCycle fp fq)
    (hxa : x.SameCycle (y a) fp) :
    ∃ (x2 y2 z2 : Perm (Fin (d + 2))),
      x2 * y2 * z2 = 1 ∧ Transitive x2 y2 z2 ∧
      fullCycleType x2 = (p + 1) ::ₘ q ::ₘ Multiset.replicate (s + 1) 1 ∧
      fullCycleType y2 + {oL y a} = fullCycleType y + {oL y a + 2} ∧
      fullCycleType z2 = Multiset.replicate ((d + 2) / 2) 2 ∧
      oL x2 fp.succ.succ = p + 1 ∧ oL x2 fq.succ.succ = q ∧
      ¬ x2.SameCycle fp.succ.succ fq.succ.succ ∧
      (∀ e : Fin d, oL y2 e.succ.succ = if y.SameCycle a e then oL y e + 2 else oL y e) ∧
      (∀ e1 e2 : Fin d, y2.SameCycle e1.succ.succ e2.succ.succ ↔ y.SameCycle e1 e2) ∧
      (∀ e : Fin d, x.SameCycle (y e) fp → x2.SameCycle (y2 e.succ.succ) fp.succ.succ) ∧
      (∀ e : Fin d, x.SameCycle (y e) fq → x2.SameCycle (y2 e.succ.succ) fq.succ.succ) := by
  rcases lift_opW hxyz htr a with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy1_0, hz1_0, hy1_a0,
    hy1_other, hy1_same, _⟩
  let x1 := ext0 x * swap (y a).succ (0 : Fin (d + 1))
  let y1 := ext0 y * swap a.succ (0 : Fin (d + 1))
  let z1 := ext0 z
  have hx1_sc : ∀ i j : Fin d, x1.SameCycle i.succ j.succ ↔ x.SameCycle i j :=
    fun i j => sameCycle_mul_swap_zero_iff x (y a) i j
  have hx1_0_fp : x1.SameCycle 0 fp.succ := by
    have h1 : x1.SameCycle (y a).succ 0 :=
      (sameCycle_mul_swap (ext0 x) (ext0_not_sameCycle_zero x (y a)) 0).mpr (Or.inr (SameCycle.refl _ 0))
    exact h1.symm.trans ((hx1_sc (y a) fp).mpr hxa)
  have hx1_fp : oL x1 fp.succ = p + 1 := by
    have hsc : x1.SameCycle (y a).succ fp.succ := (hx1_sc (y a) fp).mpr hxa
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y a)),
      ext0_oL_succ, ext0_oL_zero, oL_of_sameCycle hxa, hfp]
  have hx1_fq : oL x1 fq.succ = q := by
    have hnq : ¬ (ext0 x).SameCycle (y a).succ fq.succ := fun hc =>
      hne (hxa.symm.trans ((ext0_sameCycle_succ x (y a) fq).mp hc))
    rw [oL_mul_swap_other (ext0 x) hnq (fun hc => ext0_not_sameCycle_zero x fq hc.symm),
      ext0_oL_succ, hfq]
  have hfx1' : fullCycleType x1 = (p + 1) ::ₘ q ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx1; rw [oL_of_sameCycle hxa, hfp, hfx] at h1
    have h2 : fullCycleType x1 + {p} = ((p + 1) ::ₘ q ::ₘ Multiset.replicate s 1) + {p} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  -- Step 2: lift_opA at 0 : Fin (d + 1)
  rcases lift_opA hxyz1 htr1 (0 : Fin (d + 1)) with ⟨hxyz2, htr2, hfx2, hfy2, hfz2,
    hy2_nsc, hy2_sc, _, _⟩
  let t2 : Perm (Fin (d + 2)) := swap (0 : Fin (d + 1)).succ (0 : Fin (d + 2))
  let x2 := t2 * ext0 x1 * t2
  let y2 := t2 * ext0 y1
  let z2 := ext0 z1 * t2
  have ht2_s : ∀ i : Fin d, t2 i.succ.succ = i.succ.succ := fun i =>
    swap_apply_of_ne_of_ne (fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)) (Fin.succ_ne_zero _)
  have hx2_conj : ∀ u v : Fin (d + 2), x2.SameCycle (t2 u) (t2 v) ↔ (ext0 x1).SameCycle u v := by
    intro u v
    have : x2 = t2 * ext0 x1 * t2⁻¹ := by simp [x2, t2]
    rw [this]
    constructor
    · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
      rw [conj_zpow] at hk
      have := congrArg (fun w => t2⁻¹ w) hk
      simpa [Perm.mul_apply] using this
    · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
      rw [conj_zpow]; simp [Perm.mul_apply, hk]
  have hx2_sc_s : ∀ i j : Fin d, x2.SameCycle i.succ.succ j.succ.succ ↔ x.SameCycle i j := by
    intro i j
    rw [← ht2_s i, ← ht2_s j, hx2_conj, ext0_sameCycle_succ, hx1_sc]
  have hx2_oL_s : ∀ i : Fin d, oL x2 i.succ.succ = oL x1 i.succ := by
    intro i
    have hcard : (orbSet x2 i.succ.succ).card = (orbSet (ext0 x1) i.succ.succ).card := by
      refine Finset.card_bij (fun w _ => t2 w) (fun w hw => ?_) (fun _ _ _ _ h => t2.injective h)
        (fun w hw => ⟨t2 w, ?_, by simp [t2]⟩)
      · rw [mem_orbSet] at hw ⊢; rw [← ht2_s i] at hw; exact (hx2_conj _ _).mp (by simpa [t2] using hw)
      · rw [mem_orbSet] at hw ⊢; rw [← ht2_s i]; exact (hx2_conj _ _).mpr hw
    change (orbSet x2 i.succ.succ).card = oL x1 i.succ
    rw [hcard]
    exact ext0_oL_succ x1 i.succ
  have hfx2' : fullCycleType x2 = (p + 1) ::ₘ q ::ₘ Multiset.replicate (s + 1) 1 := by
    rw [hfx2, hfx1', Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
  have hfy2' : fullCycleType y2 + {oL y a} = fullCycleType y + {oL y a + 2} := by
    have h2 := hfy2; rw [hy1_0] at h2
    have h3 : (fullCycleType y2 + {oL y a}) + {oL y a + 1} =
        (fullCycleType y + {oL y a + 2}) + {oL y a + 1} := by
      calc (fullCycleType y2 + {oL y a}) + {oL y a + 1}
          = (fullCycleType y2 + {oL y a + 1}) + {oL y a} := by abel
        _ = (fullCycleType y1 + {oL y a + 2}) + {oL y a} := by rw [h2]
        _ = (fullCycleType y1 + {oL y a}) + {oL y a + 2} := by abel
        _ = (fullCycleType y + {oL y a + 1}) + {oL y a + 2} := by rw [hfy1]
        _ = (fullCycleType y + {oL y a + 2}) + {oL y a + 1} := by abel
    exact add_right_cancel h3
  have hfz2' : fullCycleType z2 = Multiset.replicate ((d + 2) / 2) 2 := by
    have h2 := hfz2; rw [hz1_0, hfz1, hfz] at h2
    have h3 : fullCycleType z2 + {1} = (2 ::ₘ Multiset.replicate (d / 2) 2) + {1} := by
      rw [h2]; simp only [← Multiset.singleton_add]; abel
    have h4 := add_right_cancel h3
    have hdiv : (d + 2) / 2 = d / 2 + 1 := by omega
    rw [hdiv, Multiset.replicate_succ]; exact h4
  refine ⟨x2, y2, z2, hxyz2, htr2, hfx2', hfy2', hfz2',
    by rw [hx2_oL_s, hx1_fp], by rw [hx2_oL_s, hx1_fq],
    fun hc => hne ((hx2_sc_s fp fq).mp hc), ?_, ?_, ?_, ?_⟩
  · intro e
    by_cases hsc : y.SameCycle a e
    · simp only [hsc, ↓reduceIte]
      have h1 : oL y1 e.succ = oL y e + 1 := (hy1_same e hsc).1
      have hsc1 : y1.SameCycle 0 e.succ := hy1_a0.symm.trans (hy1_same e hsc).2
      have h2 : oL y2 e.succ.succ = oL y1 e.succ + 1 := (hy2_sc e.succ hsc1).1
      omega
    · simp only [hsc, ↓reduceIte]
      have h1 : oL y1 e.succ = oL y e := (hy1_other e hsc).1
      have hnsc1 : ¬ y1.SameCycle 0 e.succ := fun hc => (hy1_other e hsc).2 (hy1_a0.trans hc)
      have h2 : oL y2 e.succ.succ = oL y1 e.succ := (hy2_nsc e.succ hnsc1).1
      omega
  · intro e1 e2
    simp only [y2, t2, sameCycle_swap_zero_mul_iff, y1, sameCycle_mul_swap_zero_iff]
  · intro e hxe
    by_cases hea : e = a
    · subst hea
      have hy2e : y2 e.succ.succ = 0 := by
        simp only [y2, t2, y1, Perm.mul_apply, swap_apply_left, ext0_zero, ext0_succ]
      rw [hy2e, ← show t2 (0 : Fin (d + 1)).succ = 0 from swap_apply_left _ _, ← ht2_s fp,
        hx2_conj, ext0_sameCycle_succ]
      exact hx1_0_fp
    · have hy1e : y1 e.succ = (y e).succ := by
        simp [y1, ext0_succ, swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
      have hy2e : y2 e.succ.succ = (y e).succ.succ := by
        simp [y2, ext0_succ, hy1e, ht2_s]
      rw [hy2e]; exact (hx2_sc_s (y e) fp).mpr hxe
  · intro e hxe
    have hea : e ≠ a := fun h => hne (hxa.symm.trans (h ▸ hxe))
    have hy1e : y1 e.succ = (y e).succ := by
      simp [y1, ext0_succ, swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
    have hy2e : y2 e.succ.succ = (y e).succ.succ := by
      simp [y2, ext0_succ, hy1e, ht2_s]
    rw [hy2e]; exact (hx2_sc_s (y e) fq).mpr hxe

/-- Core pendant lift: applies `lift_opB 0 ∘ lift_opW a` at an edge `a` touching `fp`,
    increasing `oL y a` by `+1`, `p` by `+2`, adding a new white leaf `0` touching `fp`,
    and adding a `2`-cycle to `z`. -/
private lemma lift_pendant_at_core {d p q s : ℕ} {x y z : Perm (Fin d)} {fp fq a : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hfz : fullCycleType z = Multiset.replicate (d / 2) 2)
    (hfp : oL x fp = p) (hfq : oL x fq = q) (hne : ¬ x.SameCycle fp fq)
    (hxa : x.SameCycle (y a) fp) :
    ∃ (x2 y2 z2 : Perm (Fin (d + 2))),
      x2 * y2 * z2 = 1 ∧ Transitive x2 y2 z2 ∧
      fullCycleType x2 = (p + 2) ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y2 + {oL y a} = fullCycleType y + {oL y a + 1} + {1} ∧
      fullCycleType z2 = Multiset.replicate ((d + 2) / 2) 2 ∧
      oL x2 fp.succ.succ = p + 2 ∧ oL x2 fq.succ.succ = q ∧
      ¬ x2.SameCycle fp.succ.succ fq.succ.succ ∧
      oL y2 0 = 1 ∧ x2.SameCycle (y2 0) fp.succ.succ ∧
      (∀ e : Fin d, ¬ y2.SameCycle 0 e.succ.succ) ∧
      (∀ e : Fin d, oL y2 e.succ.succ = if y.SameCycle a e then oL y e + 1 else oL y e) ∧
      (∀ e1 e2 : Fin d, y2.SameCycle e1.succ.succ e2.succ.succ ↔ y.SameCycle e1 e2) ∧
      (∀ e : Fin d, x.SameCycle (y e) fp → x2.SameCycle (y2 e.succ.succ) fp.succ.succ) ∧
      (∀ e : Fin d, x.SameCycle (y e) fq → x2.SameCycle (y2 e.succ.succ) fq.succ.succ) := by
  rcases lift_opW hxyz htr a with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, hz1_0, _,
    hy1_other, hy1_same, _⟩
  let x1 := ext0 x * swap (y a).succ (0 : Fin (d + 1))
  let y1 := ext0 y * swap a.succ (0 : Fin (d + 1))
  let z1 := ext0 z
  have hx1_sc : ∀ i j : Fin d, x1.SameCycle i.succ j.succ ↔ x.SameCycle i j :=
    fun i j => sameCycle_mul_swap_zero_iff x (y a) i j
  have hx1_0_fp : x1.SameCycle 0 fp.succ := by
    have h1 : x1.SameCycle (y a).succ 0 :=
      (sameCycle_mul_swap (ext0 x) (ext0_not_sameCycle_zero x (y a)) 0).mpr (Or.inr (SameCycle.refl _ 0))
    exact h1.symm.trans ((hx1_sc (y a) fp).mpr hxa)
  have hx1_fp : oL x1 fp.succ = p + 1 := by
    have hsc : x1.SameCycle (y a).succ fp.succ := (hx1_sc (y a) fp).mpr hxa
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y a)),
      ext0_oL_succ, ext0_oL_zero, oL_of_sameCycle hxa, hfp]
  have hx1_fq : oL x1 fq.succ = q := by
    have hnq : ¬ (ext0 x).SameCycle (y a).succ fq.succ := fun hc =>
      hne (hxa.symm.trans ((ext0_sameCycle_succ x (y a) fq).mp hc))
    rw [oL_mul_swap_other (ext0 x) hnq (fun hc => ext0_not_sameCycle_zero x fq hc.symm),
      ext0_oL_succ, hfq]
  have hfx1' : fullCycleType x1 = (p + 1) ::ₘ q ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx1; rw [oL_of_sameCycle hxa, hfp, hfx] at h1
    have h2 : fullCycleType x1 + {p} = ((p + 1) ::ₘ q ::ₘ Multiset.replicate s 1) + {p} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hy1_0_val : y1 0 = (y a).succ := by simp [y1, ext0_succ]
  have hx1_y10 : x1.SameCycle (y1 0) fp.succ := by rw [hy1_0_val]; exact (hx1_sc (y a) fp).mpr hxa
  -- Step 2: lift_opB at 0 : Fin (d + 1)
  rcases lift_opB hxyz1 htr1 (0 : Fin (d + 1)) with ⟨hxyz2, htr2, hfx2, hfy2, hfz2, hy2_0, _, _, _, _, hy2_pres⟩
  let x2 := ext0 x1 * swap (y1 0).succ (0 : Fin (d + 2))
  let y2 := ext0 y1
  let z2 := swap (0 : Fin (d + 1)).succ (0 : Fin (d + 2)) * ext0 z1
  have hx2_sc : ∀ i j : Fin (d + 1), x2.SameCycle i.succ j.succ ↔ x1.SameCycle i j :=
    fun i j => sameCycle_mul_swap_zero_iff x1 (y1 0) i j
  have hx2_0_fp : x2.SameCycle 0 fp.succ.succ := by
    have h1 : x2.SameCycle (y1 0).succ 0 :=
      (sameCycle_mul_swap (ext0 x1) (ext0_not_sameCycle_zero x1 (y1 0)) 0).mpr (Or.inr (SameCycle.refl _ 0))
    exact h1.symm.trans ((hx2_sc (y1 0) fp.succ).mpr hx1_y10)
  have hx2_fp : oL x2 fp.succ.succ = p + 2 := by
    have hsc : x2.SameCycle (y1 0).succ fp.succ.succ := (hx2_sc (y1 0) fp.succ).mpr hx1_y10
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 x1) (ext0_not_sameCycle_zero x1 (y1 0)),
      ext0_oL_succ, ext0_oL_zero, oL_of_sameCycle hx1_y10, hx1_fp]
  have hx2_fq : oL x2 fq.succ.succ = q := by
    have hnq : ¬ (ext0 x1).SameCycle (y1 0).succ fq.succ.succ := fun hc =>
      hne ((hx1_sc fp fq).mp (hx1_y10.symm.trans ((ext0_sameCycle_succ x1 (y1 0) fq.succ).mp hc)))
    rw [oL_mul_swap_other (ext0 x1) hnq (fun hc => ext0_not_sameCycle_zero x1 fq.succ hc.symm),
      ext0_oL_succ, hx1_fq]
  have hfx2' : fullCycleType x2 = (p + 2) ::ₘ q ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx2; rw [oL_of_sameCycle hx1_y10, hx1_fp, hfx1'] at h1
    have h2 : fullCycleType x2 + {p + 1} = ((p + 2) ::ₘ q ::ₘ Multiset.replicate s 1) + {p + 1} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy2' : fullCycleType y2 + {oL y a} = fullCycleType y + {oL y a + 1} + {1} := by
    rw [hfy2, add_right_comm, hfy1]
  have hfz2' : fullCycleType z2 = Multiset.replicate ((d + 2) / 2) 2 := by
    have h1 := hfz2; rw [hz1_0, hfz1, hfz] at h1
    have h2 : fullCycleType z2 + {1} = (2 ::ₘ Multiset.replicate (d / 2) 2) + {1} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    have h3 := add_right_cancel h2
    have hdiv : (d + 2) / 2 = d / 2 + 1 := by omega
    rw [hdiv, Multiset.replicate_succ]; exact h3
  refine ⟨x2, y2, z2, hxyz2, htr2, hfx2', hfy2', hfz2', hx2_fp, hx2_fq,
    fun hc => hne ((hx1_sc fp fq).mp ((hx2_sc fp.succ fq.succ).mp hc)),
    hy2_0, by simpa [y2, ext0_zero] using hx2_0_fp,
    fun e hc => ext0_not_sameCycle_zero y1 e.succ hc.symm, ?_, ?_, ?_, ?_⟩
  · intro e
    rw [(hy2_pres e.succ).1]
    by_cases hsc : y.SameCycle a e
    · simp only [hsc, ↓reduceIte]; exact (hy1_same e hsc).1
    · simp only [hsc, ↓reduceIte]; exact (hy1_other e hsc).1
  · intro e1 e2
    rw [(hy2_pres e1.succ).2 e2.succ]; exact sameCycle_mul_swap_zero_iff y a e1 e2
  · intro e hxe
    by_cases hea : e = a
    · subst hea
      have hy2e : y2 e.succ.succ = (0 : Fin (d + 1)).succ := by
        simp only [y2, y1, Perm.mul_apply, ext0_succ, swap_apply_left, ext0_zero]
      rw [hy2e]; exact (hx2_sc 0 fp.succ).mpr hx1_0_fp
    · have hy1e : y1 e.succ = (y e).succ := by
        simp [y1, ext0_succ, swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
      have hy2e : y2 e.succ.succ = (y e).succ.succ := by simp [y2, ext0_succ, hy1e]
      rw [hy2e]; exact (hx2_sc (y e).succ fp.succ).mpr ((hx1_sc (y e) fp).mpr hxe)
  · intro e hxe
    have hea : e ≠ a := fun h => hne (hxa.symm.trans (h ▸ hxe))
    have hy1e : y1 e.succ = (y e).succ := by
      simp [y1, ext0_succ, swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
    have hy2e : y2 e.succ.succ = (y e).succ.succ := by simp [y2, ext0_succ, hy1e]
    rw [hy2e]; exact (hx2_sc (y e).succ fq.succ).mpr ((hx1_sc (y e) fq).mpr hxe)

private lemma HasC2List.add_loop_C {d p q s w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2List d p q s (w :: bC) bP bQ) :
    HasC2List (d + 2) (p + 1) q (s + 1) ((w + 2) :: bC) bP bQ := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩
  rcases uC with _ | ⟨u0, uC'⟩
  · simp at hmC
  simp only [List.map_cons, List.cons.injEq] at hmC
  rcases hmC with ⟨hw0, hmC'⟩
  rcases (hiC u0 (by simp)).1 with ⟨a, hya, hxa⟩
  have hoLa : oL y a = w := by rw [← oL_of_sameCycle hya]; exact hw0
  rcases lift_loop_at_core hxyz htr hfx hfz hfp hfq hne hxa with
    ⟨x2, y2, z2, hxyz2, htr2, hfx2, hfy2, hfz2, hfp2, hfq2, hne2, hy2_oL, hy2_sc, hi2p, hi2q⟩
  let s2 : Fin d → Fin (d + 2) := fun i => i.succ.succ
  have hpw_u0 : ∀ e ∈ uC' ++ uP ++ uQ, ¬ y.SameCycle a e := by
    simp only [List.cons_append, List.pairwise_cons] at hpw
    intro e he hc; exact hpw.1 e he (hya.trans hc)
  have hfy2' : fullCycleType y2 = ((((w + 2) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ) := by
    rw [hoLa, hfy] at hfy2
    have h2 : fullCycleType y2 + {w} = ((((w + 2) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ) + {w} := by
      rw [hfy2]; simp only [List.cons_append, multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hmap_other : ∀ {u : List (Fin d)} {b : List ℕ},
      (∀ e ∈ u, ¬ y.SameCycle a e) → u.map (oL y) = b → (u.map s2).map (oL y2) = b := by
    intro u b hno hm
    rw [List.map_map, ← hm]
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp_def, s2, hy2_oL e, hno e he, ↓reduceIte]
  refine ⟨x2, y2, z2, fp.succ.succ, fq.succ.succ, (u0 :: uC').map s2, uP.map s2, uQ.map s2,
    hxyz2, htr2, hfx2, hfy2', hfz2, by omega, hfp2, hfq2, hne2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.map_cons, s2, hy2_oL u0, hya.symm, ↓reduceIte, hw0, List.cons.injEq, true_and]
    exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmC'
  · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmP
  · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmQ
  · rw [← List.map_append, ← List.map_append, List.pairwise_map]
    exact hpw.imp (fun {e1 e2} hno hsc => hno ((hy2_sc e1 e2).mp hsc))
  · intro u hu; rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    rcases (hiC i hi).1 with ⟨e1, hye1, hxe1⟩
    rcases (hiC i hi).2 with ⟨e2, hye2, hxe2⟩
    exact ⟨⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2p e1 hxe1⟩,
           ⟨s2 e2, (hy2_sc i e2).mpr hye2, hi2q e2 hxe2⟩⟩
  · intro u hu; rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    rcases hiP i hi with ⟨e1, hye1, hxe1⟩
    exact ⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2p e1 hxe1⟩
  · intro u hu; rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    rcases hiQ i hi with ⟨e1, hye1, hxe1⟩
    exact ⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2q e1 hxe1⟩

private lemma HasC2List.add_loop_P {d p q s w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2List d p q s bC (w :: bP) bQ) :
    HasC2List (d + 2) (p + 1) q (s + 1) bC ((w + 2) :: bP) bQ := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩
  rcases uP with _ | ⟨u0, uP'⟩
  · simp at hmP
  simp only [List.map_cons, List.cons.injEq] at hmP
  rcases hmP with ⟨hw0, hmP'⟩
  rcases hiP u0 (by simp) with ⟨a, hya, hxa⟩
  have hoLa : oL y a = w := by rw [← oL_of_sameCycle hya]; exact hw0
  rcases lift_loop_at_core hxyz htr hfx hfz hfp hfq hne hxa with
    ⟨x2, y2, z2, hxyz2, htr2, hfx2, hfy2, hfz2, hfp2, hfq2, hne2, hy2_oL, hy2_sc, hi2p, hi2q⟩
  let s2 : Fin d → Fin (d + 2) := fun i => i.succ.succ
  have hpw_rot : (u0 :: (uC ++ uP' ++ uQ)).Pairwise (fun e1 e2 => ¬ y.SameCycle e1 e2) := by
    have hperm : (uC ++ (u0 :: uP') ++ uQ).Perm (u0 :: (uC ++ uP' ++ uQ)) := by
      have h1 : (uC ++ (u0 :: uP')).Perm (u0 :: (uC ++ uP')) := List.perm_middle
      exact h1.append_right uQ
    exact (hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw
  have hpw_u0 : ∀ e ∈ uC ++ uP' ++ uQ, ¬ y.SameCycle a e := by
    rw [List.pairwise_cons] at hpw_rot
    intro e he hc; exact hpw_rot.1 e he (hya.trans hc)
  have hfy2' : fullCycleType y2 = ((bC ++ ((w + 2) :: bP) ++ bQ : List ℕ) : Multiset ℕ) := by
    rw [hoLa, hfy] at hfy2
    have h2 : fullCycleType y2 + {w} = ((bC ++ ((w + 2) :: bP) ++ bQ : List ℕ) : Multiset ℕ) + {w} := by
      rw [hfy2]; simp only [← Multiset.coe_add, multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hmap_other : ∀ {u : List (Fin d)} {b : List ℕ},
      (∀ e ∈ u, ¬ y.SameCycle a e) → u.map (oL y) = b → (u.map s2).map (oL y2) = b := by
    intro u b hno hm
    rw [List.map_map, ← hm]
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp_def, s2, hy2_oL e, hno e he, ↓reduceIte]
  refine ⟨x2, y2, z2, fp.succ.succ, fq.succ.succ, uC.map s2, (u0 :: uP').map s2, uQ.map s2,
    hxyz2, htr2, hfx2, hfy2', hfz2, by omega, hfp2, hfq2, hne2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmC
  · simp only [List.map_cons, s2, hy2_oL u0, hya.symm, ↓reduceIte, hw0, List.cons.injEq, true_and]
    exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmP'
  · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmQ
  · rw [← List.map_append, ← List.map_append, List.pairwise_map]
    exact hpw.imp (fun {e1 e2} hno hsc => hno ((hy2_sc e1 e2).mp hsc))
  · intro u hu; rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    rcases (hiC i hi).1 with ⟨e1, hye1, hxe1⟩
    rcases (hiC i hi).2 with ⟨e2, hye2, hxe2⟩
    exact ⟨⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2p e1 hxe1⟩,
           ⟨s2 e2, (hy2_sc i e2).mpr hye2, hi2q e2 hxe2⟩⟩
  · intro u hu; rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    rcases hiP i hi with ⟨e1, hye1, hxe1⟩
    exact ⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2p e1 hxe1⟩
  · intro u hu; rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    rcases hiQ i hi with ⟨e1, hye1, hxe1⟩
    exact ⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2q e1 hxe1⟩

private lemma HasC2List.add_pendant_C {d p q s w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2List d p q s (w :: bC) bP bQ) :
    HasC2List (d + 2) (p + 2) q s ((w + 1) :: bC) (1 :: bP) bQ := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩
  rcases uC with _ | ⟨u0, uC'⟩
  · simp at hmC
  simp only [List.map_cons, List.cons.injEq] at hmC
  rcases hmC with ⟨hw0, hmC'⟩
  rcases (hiC u0 (by simp)).1 with ⟨a, hya, hxa⟩
  have hoLa : oL y a = w := by rw [← oL_of_sameCycle hya]; exact hw0
  rcases lift_pendant_at_core hxyz htr hfx hfz hfp hfq hne hxa with
    ⟨x2, y2, z2, hxyz2, htr2, hfx2, hfy2, hfz2, hfp2, hfq2, hne2, hy2_0, hx2_0, hy2_n0,
     hy2_oL, hy2_sc, hi2p, hi2q⟩
  let s2 : Fin d → Fin (d + 2) := fun i => i.succ.succ
  have hpw_u0 : ∀ e ∈ uC' ++ uP ++ uQ, ¬ y.SameCycle a e := by
    simp only [List.cons_append, List.pairwise_cons] at hpw
    intro e he hc; exact hpw.1 e he (hya.trans hc)
  have hfy2' : fullCycleType y2 = ((((w + 1) :: bC) ++ (1 :: bP) ++ bQ : List ℕ) : Multiset ℕ) := by
    rw [hoLa, hfy] at hfy2
    have h2 : fullCycleType y2 + {w} = ((((w + 1) :: bC) ++ (1 :: bP) ++ bQ : List ℕ) : Multiset ℕ) + {w} := by
      rw [hfy2]; simp only [← Multiset.coe_add, multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hmap_other : ∀ {u : List (Fin d)} {b : List ℕ},
      (∀ e ∈ u, ¬ y.SameCycle a e) → u.map (oL y) = b → (u.map s2).map (oL y2) = b := by
    intro u b hno hm
    rw [List.map_map, ← hm]
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp_def, s2, hy2_oL e, hno e he, ↓reduceIte]
  refine ⟨x2, y2, z2, fp.succ.succ, fq.succ.succ, (u0 :: uC').map s2, 0 :: uP.map s2, uQ.map s2,
    hxyz2, htr2, hfx2, hfy2', hfz2, by omega, hfp2, hfq2, hne2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.map_cons, s2, hy2_oL u0, hya.symm, ↓reduceIte, hw0, List.cons.injEq, true_and]
    exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmC'
  · simp only [List.map_cons, hy2_0, List.cons.injEq, true_and]
    exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmP
  · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmQ
  · have hperm : (((u0 :: uC').map s2) ++ (0 :: uP.map s2) ++ uQ.map s2).Perm
        (0 :: (((u0 :: uC') ++ uP ++ uQ).map s2)) := by
      have h1 : (((u0 :: uC').map s2) ++ (0 :: uP.map s2)).Perm (0 :: (((u0 :: uC').map s2) ++ uP.map s2)) :=
        List.perm_middle
      simpa [List.map_append] using h1.append_right (uQ.map s2)
    rw [hperm.pairwise_iff (fun {_ _} h h' => h h'.symm), List.pairwise_cons]
    refine ⟨by intro w hw; rcases List.mem_map.mp hw with ⟨i, _, rfl⟩; exact hy2_n0 i, ?_⟩
    rw [List.pairwise_map]
    exact hpw.imp (fun {e1 e2} hno hsc => hno ((hy2_sc e1 e2).mp hsc))
  · intro u hu; rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    rcases (hiC i hi).1 with ⟨e1, hye1, hxe1⟩
    rcases (hiC i hi).2 with ⟨e2, hye2, hxe2⟩
    exact ⟨⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2p e1 hxe1⟩,
           ⟨s2 e2, (hy2_sc i e2).mpr hye2, hi2q e2 hxe2⟩⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact ⟨0, SameCycle.refl _ 0, hx2_0⟩
    · rcases List.mem_map.mp hu' with ⟨i, hi, rfl⟩
      rcases hiP i hi with ⟨e1, hye1, hxe1⟩
      exact ⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2p e1 hxe1⟩
  · intro u hu; rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    rcases hiQ i hi with ⟨e1, hye1, hxe1⟩
    exact ⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2q e1 hxe1⟩

private lemma HasC2List.add_pendant_P {d p q s w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2List d p q s bC (w :: bP) bQ) :
    HasC2List (d + 2) (p + 2) q s bC (1 :: (w + 1) :: bP) bQ := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩
  rcases uP with _ | ⟨u0, uP'⟩
  · simp at hmP
  simp only [List.map_cons, List.cons.injEq] at hmP
  rcases hmP with ⟨hw0, hmP'⟩
  rcases hiP u0 (by simp) with ⟨a, hya, hxa⟩
  have hoLa : oL y a = w := by rw [← oL_of_sameCycle hya]; exact hw0
  rcases lift_pendant_at_core hxyz htr hfx hfz hfp hfq hne hxa with
    ⟨x2, y2, z2, hxyz2, htr2, hfx2, hfy2, hfz2, hfp2, hfq2, hne2, hy2_0, hx2_0, hy2_n0,
     hy2_oL, hy2_sc, hi2p, hi2q⟩
  let s2 : Fin d → Fin (d + 2) := fun i => i.succ.succ
  have hpw_rot : (u0 :: (uC ++ uP' ++ uQ)).Pairwise (fun e1 e2 => ¬ y.SameCycle e1 e2) := by
    have hperm : (uC ++ (u0 :: uP') ++ uQ).Perm (u0 :: (uC ++ uP' ++ uQ)) :=
      (List.perm_middle : (uC ++ (u0 :: uP')).Perm (u0 :: (uC ++ uP'))).append_right uQ
    exact (hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw
  have hpw_u0 : ∀ e ∈ uC ++ uP' ++ uQ, ¬ y.SameCycle a e := by
    rw [List.pairwise_cons] at hpw_rot
    intro e he hc; exact hpw_rot.1 e he (hya.trans hc)
  have hfy2' : fullCycleType y2 = ((bC ++ (1 :: (w + 1) :: bP) ++ bQ : List ℕ) : Multiset ℕ) := by
    rw [hoLa, hfy] at hfy2
    have h2 : fullCycleType y2 + {w} = ((bC ++ (1 :: (w + 1) :: bP) ++ bQ : List ℕ) : Multiset ℕ) + {w} := by
      rw [hfy2]; simp only [← Multiset.coe_add, multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hmap_other : ∀ {u : List (Fin d)} {b : List ℕ},
      (∀ e ∈ u, ¬ y.SameCycle a e) → u.map (oL y) = b → (u.map s2).map (oL y2) = b := by
    intro u b hno hm
    rw [List.map_map, ← hm]
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp_def, s2, hy2_oL e, hno e he, ↓reduceIte]
  refine ⟨x2, y2, z2, fp.succ.succ, fq.succ.succ, uC.map s2, 0 :: (u0 :: uP').map s2, uQ.map s2,
    hxyz2, htr2, hfx2, hfy2', hfz2, by omega, hfp2, hfq2, hne2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmC
  · simp only [List.map_cons, hy2_0, s2, hy2_oL u0, hya.symm, ↓reduceIte, hw0, List.cons.injEq, true_and]
    exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmP'
  · exact hmap_other (fun e he => hpw_u0 e (by simp [he])) hmQ
  · have hperm : (uC.map s2 ++ (0 :: (u0 :: uP').map s2) ++ uQ.map s2).Perm
        (0 :: ((uC ++ (u0 :: uP') ++ uQ).map s2)) := by
      have h1 : (uC.map s2 ++ (0 :: (u0 :: uP').map s2)).Perm (0 :: (uC.map s2 ++ (u0 :: uP').map s2)) :=
        List.perm_middle
      rw [List.map_append, List.map_append]
      exact h1.append_right (uQ.map s2)
    rw [hperm.pairwise_iff (fun {_ _} h h' => h h'.symm), List.pairwise_cons]
    refine ⟨by intro w hw; rcases List.mem_map.mp hw with ⟨i, _, rfl⟩; exact hy2_n0 i, ?_⟩
    rw [List.pairwise_map]
    exact hpw.imp (fun {e1 e2} hno hsc => hno ((hy2_sc e1 e2).mp hsc))
  · intro u hu; rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    rcases (hiC i hi).1 with ⟨e1, hye1, hxe1⟩
    rcases (hiC i hi).2 with ⟨e2, hye2, hxe2⟩
    exact ⟨⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2p e1 hxe1⟩,
           ⟨s2 e2, (hy2_sc i e2).mpr hye2, hi2q e2 hxe2⟩⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact ⟨0, SameCycle.refl _ 0, hx2_0⟩
    · rcases List.mem_map.mp hu' with ⟨i, hi, rfl⟩
      rcases hiP i hi with ⟨e1, hye1, hxe1⟩
      exact ⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2p e1 hxe1⟩
  · intro u hu; rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    rcases hiQ i hi with ⟨e1, hye1, hxe1⟩
    exact ⟨s2 e1, (hy2_sc i e1).mpr hye1, hi2q e1 hxe1⟩

private lemma HasC2List.add_loops_C_head (m : ℕ) {d p q s w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2List d p q s (w :: bC) bP bQ) :
    HasC2List (d + 2 * m) (p + m) q (s + m) ((w + 2 * m) :: bC) bP bQ := by
  induction m generalizing d p s w with
  | zero => simpa using h
  | succ m ih =>
    have h2 := ih h.add_loop_C
    have hd : d + 2 + 2 * m = d + 2 * (m + 1) := by omega
    have hp : p + 1 + m = p + (m + 1) := by omega
    have hs : s + 1 + m = s + (m + 1) := by omega
    have hw : w + 2 + 2 * m = w + 2 * (m + 1) := by omega
    rw [hd, hp, hs, hw] at h2
    exact h2

private lemma HasC2List.add_loops_C_aux {bC0 bC : List ℕ}
    (hrel : List.Forall₂ (fun a b => ∃ m, b = a + 2 * m) bC0 bC) :
    ∀ {d p q s : ℕ} {pre bP bQ : List ℕ},
    HasC2List d p q s (bC0 ++ pre) bP bQ →
    ∃ lp, bC.sum = bC0.sum + 2 * lp ∧
      HasC2List (d + 2 * lp) (p + lp) q (s + lp) (bC ++ pre) bP bQ := by
  induction hrel with
  | nil =>
    intro d p q s pre bP bQ h
    exact ⟨0, by simp, by simpa using h⟩
  | @cons a b l1 l2 hhead _ ih =>
    intro d p q s pre bP bQ h
    rcases hhead with ⟨m, rfl⟩
    have h1 : HasC2List (d + 2 * m) (p + m) q (s + m) ((a + 2 * m) :: (l1 ++ pre)) bP bQ :=
      h.add_loops_C_head m
    have h2 : HasC2List (d + 2 * m) (p + m) q (s + m) (l1 ++ ((a + 2 * m) :: pre)) bP bQ :=
      h1.perm List.perm_middle.symm (List.Perm.refl _) (List.Perm.refl _)
    rcases ih h2 with ⟨lp', hsum', h3⟩
    have h4 : HasC2List (d + 2 * m + 2 * lp') (p + m + lp') q (s + m + lp')
        (((a + 2 * m) :: l2) ++ pre) bP bQ :=
      h3.perm List.perm_middle (List.Perm.refl _) (List.Perm.refl _)
    refine ⟨m + lp', by simp only [List.sum_cons]; omega, ?_⟩
    have hd : d + 2 * m + 2 * lp' = d + 2 * (m + lp') := by omega
    have hp : p + m + lp' = p + (m + lp') := by omega
    have hs : s + m + lp' = s + (m + lp') := by omega
    rw [hd, hp, hs] at h4
    exact h4

private lemma HasC2List.add_loops_C {d p q s : ℕ} {bC0 bC bP bQ : List ℕ}
    (hrel : List.Forall₂ (fun a b => ∃ m, b = a + 2 * m) bC0 bC)
    (h : HasC2List d p q s bC0 bP bQ) :
    HasC2List (d + 2 * ((bC.sum - bC0.sum) / 2)) (p + (bC.sum - bC0.sum) / 2) q
      (s + (bC.sum - bC0.sum) / 2) bC bP bQ := by
  rcases HasC2List.add_loops_C_aux hrel (pre := []) (by simpa using h) with ⟨lp, hsum, h1⟩
  have hlp : (bC.sum - bC0.sum) / 2 = lp := by omega
  rw [hlp]; simpa using h1

private lemma HasC2List.add_loops_P_head (m : ℕ) {d p q s w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2List d p q s bC (w :: bP) bQ) :
    HasC2List (d + 2 * m) (p + m) q (s + m) bC ((w + 2 * m) :: bP) bQ := by
  induction m generalizing d p s w with
  | zero => simpa using h
  | succ m ih =>
    have h2 := ih h.add_loop_P
    have hd : d + 2 + 2 * m = d + 2 * (m + 1) := by omega
    have hp : p + 1 + m = p + (m + 1) := by omega
    have hs : s + 1 + m = s + (m + 1) := by omega
    have hw : w + 2 + 2 * m = w + 2 * (m + 1) := by omega
    rw [hd, hp, hs, hw] at h2
    exact h2

private lemma HasC2List.add_loops_P_aux {bP0 bP : List ℕ}
    (hrel : List.Forall₂ (fun a b => ∃ m, b = a + 2 * m) bP0 bP) :
    ∀ {d p q s : ℕ} {pre bC bQ : List ℕ},
    HasC2List d p q s bC (bP0 ++ pre) bQ →
    ∃ lp, bP.sum = bP0.sum + 2 * lp ∧
      HasC2List (d + 2 * lp) (p + lp) q (s + lp) bC (bP ++ pre) bQ := by
  induction hrel with
  | nil =>
    intro d p q s pre bC bQ h
    exact ⟨0, by simp, by simpa using h⟩
  | @cons a b l1 l2 hhead _ ih =>
    intro d p q s pre bC bQ h
    rcases hhead with ⟨m, rfl⟩
    have h1 : HasC2List (d + 2 * m) (p + m) q (s + m) bC ((a + 2 * m) :: (l1 ++ pre)) bQ :=
      h.add_loops_P_head m
    have h2 : HasC2List (d + 2 * m) (p + m) q (s + m) bC (l1 ++ ((a + 2 * m) :: pre)) bQ :=
      h1.perm (List.Perm.refl _) List.perm_middle.symm (List.Perm.refl _)
    rcases ih h2 with ⟨lp', hsum', h3⟩
    have h4 : HasC2List (d + 2 * m + 2 * lp') (p + m + lp') q (s + m + lp')
        bC (((a + 2 * m) :: l2) ++ pre) bQ :=
      h3.perm (List.Perm.refl _) List.perm_middle (List.Perm.refl _)
    refine ⟨m + lp', by simp only [List.sum_cons]; omega, ?_⟩
    have hd : d + 2 * m + 2 * lp' = d + 2 * (m + lp') := by omega
    have hp : p + m + lp' = p + (m + lp') := by omega
    have hs : s + m + lp' = s + (m + lp') := by omega
    rw [hd, hp, hs] at h4
    exact h4

private lemma HasC2List.add_loops_P {d p q s : ℕ} {bC bP0 bP bQ : List ℕ}
    (hrel : List.Forall₂ (fun a b => ∃ m, b = a + 2 * m) bP0 bP)
    (h : HasC2List d p q s bC bP0 bQ) :
    HasC2List (d + 2 * ((bP.sum - bP0.sum) / 2)) (p + (bP.sum - bP0.sum) / 2) q
      (s + (bP.sum - bP0.sum) / 2) bC bP bQ := by
  rcases HasC2List.add_loops_P_aux hrel (pre := []) (by simpa using h) with ⟨lp, hsum, h1⟩
  have hlp : (bP.sum - bP0.sum) / 2 = lp := by omega
  rw [hlp]; simpa using h1

private lemma forall₂_le_sum_le {L0 L1 : List ℕ} (h : List.Forall₂ (· ≤ ·) L0 L1) :
    L0.sum ≤ L1.sum := by
  induction h with
  | nil => exact le_refl 0
  | cons hab _ ih => simp only [List.sum_cons]; omega

private lemma forall₂_le_eq_of_sum_le {L0 L1 : List ℕ} (h : List.Forall₂ (· ≤ ·) L0 L1)
    (hsum : L1.sum ≤ L0.sum) : L0 = L1 := by
  induction h with
  | nil => rfl
  | cons hab htail ih =>
    have hts := forall₂_le_sum_le htail
    simp only [List.sum_cons] at hsum
    congr 1
    · omega
    · exact ih (by omega)

private lemma forall₂_le_dec_one {L0 L1 : List ℕ}
    (hle : List.Forall₂ (· ≤ ·) L0 L1) (hlt : L0.sum < L1.sum) :
    ∃ (L1' rest : List ℕ) (w : ℕ),
      List.Forall₂ (· ≤ ·) L0 L1' ∧ L1'.sum + 1 = L1.sum ∧
      L1'.Perm (w :: rest) ∧ L1.Perm ((w + 1) :: rest) := by
  induction hle with
  | nil => simp at hlt
  | @cons a b t0 t1 hab htail ih =>
    by_cases hlt_ab : a < b
    · refine ⟨(b - 1) :: t1, t1, b - 1, List.Forall₂.cons (by omega) htail,
        by simp only [List.sum_cons]; omega, List.Perm.refl _, ?_⟩
      rw [show b - 1 + 1 = b by omega]
    · simp only [List.sum_cons] at hlt
      rcases ih (by omega) with ⟨t1', rest', w, hle', hsum', hp1, hp2⟩
      refine ⟨b :: t1', b :: rest', w, List.Forall₂.cons hab hle',
        by simp only [List.sum_cons]; omega,
        (hp1.cons b).trans (List.Perm.swap w b rest'),
        (hp2.cons b).trans (List.Perm.swap (w + 1) b rest')⟩

private lemma list_two_mul_len_le_sum {L : List ℕ} (h2 : ∀ x ∈ L, 2 ≤ x) :
    2 * L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx := h2 x (by simp)
    have hxs := ih (fun y hy => h2 y (by simp [hy]))
    simp only [List.length_cons, List.sum_cons]; omega

private lemma list_exists_eq_one_of_sum_lt {L : List ℕ}
    (hpos : ∀ x ∈ L, 1 ≤ x) (hlt : L.sum < 2 * L.length) : 1 ∈ L := by
  by_contra h1
  have h2 : ∀ x ∈ L, 2 ≤ x := fun x hx => by
    have hge := hpos x hx
    have hne : x ≠ 1 := fun h => h1 (h ▸ hx)
    omega
  have := list_two_mul_len_le_sum h2
  omega

private lemma list_exists_ge_two_of_len_lt_sum {L : List ℕ}
    (hlt : L.length < L.sum) : ∃ y ∈ L, 2 ≤ y := by
  by_contra hno
  have hle1 : ∀ x ∈ L, x ≤ 1 := fun x hx => by
    by_contra hx2
    exact hno ⟨x, hx, by omega⟩
  have hle : ∀ M : List ℕ, (∀ x ∈ M, x ≤ 1) → M.sum ≤ M.length := by
    intro M
    induction M with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hM
      have hx := hM x (by simp)
      have hxs := ih (fun y hy => hM y (by simp [hy]))
      simp only [List.sum_cons, List.length_cons]; omega
  have := hle L hle1
  omega

private lemma HasC2List.grow_tree_P {d p q s : ℕ} {bC0 bC1 bP0 bQ : List ℕ}
    (h : HasC2List d p q s bC0 [] bQ)
    (hle : List.Forall₂ (· ≤ ·) bC0 bC1)
    (hPpos : ∀ x ∈ bP0, 1 ≤ x)
    (hdeg : (bC1.sum - bC0.sum) + (bP0.sum - bP0.length) = bP0.length)
    (hCgt : bP0 ≠ [] → bC0.sum < bC1.sum) :
    HasC2List (d + 2 * bP0.length) (p + 2 * bP0.length) q s bC1 bP0 bQ := by
  suffices key : ∀ n : ℕ, ∀ {bC1 bP0 : List ℕ},
      bP0.length = n →
      List.Forall₂ (· ≤ ·) bC0 bC1 →
      (∀ x ∈ bP0, 1 ≤ x) →
      (bC1.sum - bC0.sum) + (bP0.sum - bP0.length) = bP0.length →
      (bP0 ≠ [] → bC0.sum < bC1.sum) →
      HasC2List (d + 2 * n) (p + 2 * n) q s bC1 bP0 bQ by
    exact key bP0.length rfl hle hPpos hdeg hCgt
  intro n
  induction n with
  | zero =>
    intro bC1 bP0 hlen hle' _ hdeg' _
    have hP0 : bP0 = [] := List.eq_nil_of_length_eq_zero hlen
    subst hP0
    have hsum_le : bC1.sum ≤ bC0.sum := by simp at hdeg'; omega
    have hCeq : bC0 = bC1 := forall₂_le_eq_of_sum_le hle' hsum_le
    subst hCeq; simpa using h
  | succ k ih =>
    intro bC1 bP0 hlen hle' hPpos' hdeg' hCgt'
    have hne : bP0 ≠ [] := fun h0 => by simp [h0] at hlen
    have hClt : bC0.sum < bC1.sum := hCgt' hne
    have hPsum_ge : bP0.length ≤ bP0.sum := list_sum_ge_len_of_pos hPpos'
    have hPsum_lt : bP0.sum < 2 * bP0.length := by omega
    have h1_mem : 1 ∈ bP0 := list_exists_eq_one_of_sum_lt hPpos' hPsum_lt
    rcases List.perm_cons_erase h1_mem with hp1
    set bP_rem := bP0.erase 1
    have hp1_len : bP_rem.length = k := by
      have := hp1.length_eq; simp only [List.length_cons] at this; omega
    have hp1_sum : bP0.sum = 1 + bP_rem.sum := by
      have := hp1.sum_eq; simp only [List.sum_cons] at this; exact this
    have hrem_pos : ∀ x ∈ bP_rem, 1 ≤ x := fun x hx =>
      hPpos' x (hp1.mem_iff.mpr (List.mem_cons_of_mem 1 hx))
    by_cases hall1 : bP0.sum = bP0.length
    · rcases forall₂_le_dec_one hle' hClt with ⟨bC1', rest, w, hle1, hsum1, hpc1, hpc2⟩
      have hC0_le : bC0.sum ≤ bC1'.sum := forall₂_le_sum_le hle1
      have hih := ih (bC1 := bC1') (bP0 := bP_rem) hp1_len hle1 hrem_pos (by omega)
        (fun hne' => by
          have hk_pos : 0 < k := by
            cases hbr : bP_rem with
            | nil => exact absurd hbr hne'
            | cons _ _ => rw [hbr] at hp1_len; simp at hp1_len; omega
          omega)
      have hih_p := hih.perm hpc1 (List.Perm.refl _) (List.Perm.refl _)
      have hstep := hih_p.add_pendant_C
      have hstep_p := hstep.perm hpc2.symm hp1.symm (List.Perm.refl _)
      have hd : d + 2 * k + 2 = d + 2 * (k + 1) := by omega
      have hp : p + 2 * k + 2 = p + 2 * (k + 1) := by omega
      rw [hd, hp] at hstep_p
      exact hstep_p
    · have hrem_gt : bP_rem.length < bP_rem.sum := by omega
      rcases list_exists_ge_two_of_len_lt_sum hrem_gt with ⟨y, hy_mem, hy2⟩
      have hpy : bP_rem.Perm (y :: bP_rem.erase y) := List.perm_cons_erase hy_mem
      set bP_rest := bP_rem.erase y
      set bP' := (y - 1) :: bP_rest
      have hP'_len : bP'.length = k := by
        have := hpy.length_eq; simp only [bP', List.length_cons] at this ⊢; omega
      have hP'_pos : ∀ x ∈ bP', 1 ≤ x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hrem_pos x (hpy.mem_iff.mpr (List.mem_cons_of_mem y hx'))
      have hP'_sum : bP'.sum + 1 = bP_rem.sum := by
        have := hpy.sum_eq; simp only [bP', List.sum_cons] at this ⊢; omega
      have hih := ih (bC1 := bC1) (bP0 := bP') hP'_len hle' hP'_pos (by omega) (fun _ => hClt)
      have hstep := hih.add_pendant_P
      have hy_eq : y - 1 + 1 = y := by omega
      rw [hy_eq] at hstep
      have hperm_P : (1 :: y :: bP_rest).Perm bP0 :=
        (hpy.symm.cons 1).trans hp1.symm
      have hstep_p := hstep.perm (List.Perm.refl _) hperm_P (List.Perm.refl _)
      have hd : d + 2 * k + 2 = d + 2 * (k + 1) := by omega
      have hp : p + 2 * k + 2 = p + 2 * (k + 1) := by omega
      rw [hd, hp] at hstep_p
      exact hstep_p

private lemma list_filter_even_le_sub_len {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) :
    (L.filter (fun x => decide (Even x))).length ≤ L.sum - L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx := hpos x (by simp)
    have hxs_pos : ∀ y ∈ xs, 1 ≤ y := fun y hy => hpos y (by simp [hy])
    have hxs_sum := list_sum_ge_len_of_pos hxs_pos
    have hih := ih hxs_pos
    by_cases he : Even x
    · have hmod : x % 2 = 0 := Nat.even_iff.mp he
      simp only [List.filter_cons, he, decide_true, ↓reduceIte, List.length_cons, List.sum_cons]; omega
    · simp only [List.filter_cons, he, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.sum_cons]; omega

private lemma list_sub_even_ge1 {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) {m : ℕ}
    (hm : 2 * m + (L.filter (fun x => decide (Even x))).length ≤ L.sum - L.length) :
    ∃ L0 : List ℕ, (∀ x ∈ L0, 1 ≤ x) ∧
      List.Forall₂ (fun a b => ∃ k, b = a + 2 * k) L0 L ∧
      L.sum = L0.sum + 2 * m := by
  induction L generalizing m with
  | nil =>
    simp at hm
    exact ⟨[], by simp, List.Forall₂.nil, by simp [hm]⟩
  | cons x xs ih =>
    have hx := hpos x (by simp)
    have hxs_pos : ∀ y ∈ xs, 1 ≤ y := fun y hy => hpos y (by simp [hy])
    have hxs_sum := list_sum_ge_len_of_pos hxs_pos
    have hxs_fe := list_filter_even_le_sub_len hxs_pos
    let kmax := (x - 1) / 2
    let k := min m kmax
    have hk_eq : 2 * kmax + (if Even x then 1 else 0) = x - 1 := by
      by_cases he : Even x
      · have hmod : x % 2 = 0 := Nat.even_iff.mp he; simp [he, kmax]; omega
      · have hmod : x % 2 ≠ 0 := fun h => he (Nat.even_iff.mpr h); simp [he, kmax]; omega
    have hm' : 2 * (m - k) + (xs.filter (fun y => decide (Even y))).length ≤ xs.sum - xs.length := by
      by_cases hmk : m ≤ kmax
      · have : m - k = 0 := by simp [k]; omega
        rw [this]; simpa using hxs_fe
      · have hk_val : k = kmax := by simp [k]; omega
        rw [hk_val]
        by_cases he : Even x
        · simp only [List.filter_cons, he, decide_true, ↓reduceIte, List.length_cons, List.sum_cons] at hm
          simp only [he, ↓reduceIte] at hk_eq
          omega
        · simp only [List.filter_cons, he, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.length_cons, List.sum_cons] at hm
          simp only [he, ↓reduceIte] at hk_eq
          omega
    rcases ih hxs_pos hm' with ⟨xs0, hxs0_pos, hrel, hsum⟩
    refine ⟨(x - 2 * k) :: xs0, ?_, List.Forall₂.cons ⟨k, by omega⟩ hrel, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · exact hxs0_pos y hy'
    · simp only [List.sum_cons]; omega

private lemma list_filter_odd_le_sub_two_len {L : List ℕ} (h2 : ∀ x ∈ L, 2 ≤ x) :
    (L.filter (fun x => decide (Odd x))).length ≤ L.sum - 2 * L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx := h2 x (by simp)
    have hxs_2 : ∀ y ∈ xs, 2 ≤ y := fun y hy => h2 y (by simp [hy])
    have hxs_sum := list_two_mul_len_le_sum hxs_2
    have hih := ih hxs_2
    by_cases ho : Odd x
    · have hmod : x % 2 = 1 := Nat.odd_iff.mp ho
      simp only [List.filter_cons, ho, decide_true, ↓reduceIte, List.length_cons, List.sum_cons]; omega
    · simp only [List.filter_cons, ho, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.sum_cons]; omega

private lemma list_sub_even_ge2 {L : List ℕ} (h2 : ∀ x ∈ L, 2 ≤ x) {m : ℕ}
    (hm : 2 * m + (L.filter (fun x => decide (Odd x))).length ≤ L.sum - 2 * L.length) :
    ∃ L0 : List ℕ, (∀ x ∈ L0, 2 ≤ x) ∧
      List.Forall₂ (fun a b => ∃ k, b = a + 2 * k) L0 L ∧
      L.sum = L0.sum + 2 * m := by
  induction L generalizing m with
  | nil =>
    simp at hm
    exact ⟨[], by simp, List.Forall₂.nil, by simp [hm]⟩
  | cons x xs ih =>
    have hx := h2 x (by simp)
    have hxs_2 : ∀ y ∈ xs, 2 ≤ y := fun y hy => h2 y (by simp [hy])
    have hxs_sum := list_two_mul_len_le_sum hxs_2
    have hxs_fo := list_filter_odd_le_sub_two_len hxs_2
    let kmax := (x - 2) / 2
    let k := min m kmax
    have hk_eq : 2 * kmax + (if Odd x then 1 else 0) = x - 2 := by
      by_cases ho : Odd x
      · have hmod : x % 2 = 1 := Nat.odd_iff.mp ho; simp [ho, kmax]; omega
      · have hmod : x % 2 ≠ 1 := fun h => ho (Nat.odd_iff.mpr h); simp [ho, kmax]; omega
    have hm' : 2 * (m - k) + (xs.filter (fun y => decide (Odd y))).length ≤ xs.sum - 2 * xs.length := by
      by_cases hmk : m ≤ kmax
      · have : m - k = 0 := by simp [k]; omega
        rw [this]; simpa using hxs_fo
      · have hk_val : k = kmax := by simp [k]; omega
        rw [hk_val]
        by_cases ho : Odd x
        · simp only [List.filter_cons, ho, decide_true, ↓reduceIte, List.length_cons, List.sum_cons] at hm
          simp only [ho, ↓reduceIte] at hk_eq
          omega
        · simp only [List.filter_cons, ho, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.length_cons, List.sum_cons] at hm
          simp only [ho, ↓reduceIte] at hk_eq
          omega
    rcases ih hxs_2 hm' with ⟨xs0, hxs0_2, hrel, hsum⟩
    refine ⟨(x - 2 * k) :: xs0, ?_, List.Forall₂.cons ⟨k, by omega⟩ hrel, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · exact hxs0_2 y hy'
    · simp only [List.sum_cons]; omega

private lemma forall₂_replicate_le {L : List ℕ} {m : ℕ} (h : ∀ x ∈ L, m ≤ x) :
    List.Forall₂ (· ≤ ·) (List.replicate L.length m) L := by
  induction L with
  | nil => exact List.Forall₂.nil
  | cons x xs ih =>
    rw [List.length_cons, List.replicate_succ]
    exact List.Forall₂.cons (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private lemma forall₂_le_split {A B : List ℕ} (hle : List.Forall₂ (· ≤ ·) A B) :
    ∀ {d1 d2 : ℕ}, B.sum - A.sum = d1 + d2 →
    ∃ M : List ℕ, List.Forall₂ (· ≤ ·) A M ∧ List.Forall₂ (· ≤ ·) M B ∧
      M.sum - A.sum = d1 ∧ B.sum - M.sum = d2 := by
  induction hle with
  | nil =>
    intro d1 d2 hsum
    simp at hsum
    exact ⟨[], .nil, .nil, by simp; omega, by simp; omega⟩
  | @cons a b ta tb hab htail ih =>
    intro d1 d2 hsum
    have hts := forall₂_le_sum_le htail
    simp only [List.sum_cons] at hsum
    let t := min d1 (b - a)
    rcases ih (d1 := d1 - t) (d2 := d2 - ((b - a) - t)) (by omega) with
      ⟨tm, hAM, hMB, h1, h2⟩
    have hts1 := forall₂_le_sum_le hAM
    have hts2 := forall₂_le_sum_le hMB
    refine ⟨(a + t) :: tm, List.Forall₂.cons (by omega) hAM,
      List.Forall₂.cons (by omega) hMB,
      by simp only [List.sum_cons]; omega,
      by simp only [List.sum_cons]; omega⟩

private lemma forall₂_even_sum_le {A B : List ℕ}
    (h : List.Forall₂ (fun a b => ∃ k, b = a + 2 * k) A B) : A.sum ≤ B.sum := by
  induction h with
  | nil => exact le_refl 0
  | cons hk _ ih => rcases hk with ⟨k, rfl⟩; simp only [List.sum_cons]; omega

private lemma forall₂_even_split {A B : List ℕ}
    (hrel : List.Forall₂ (fun a b => ∃ k, b = a + 2 * k) A B) :
    ∀ {m1 m2 : ℕ}, B.sum = A.sum + 2 * (m1 + m2) →
    ∃ M : List ℕ,
      List.Forall₂ (fun a b => ∃ k, b = a + 2 * k) A M ∧
      List.Forall₂ (fun a b => ∃ k, b = a + 2 * k) M B ∧
      M.sum = A.sum + 2 * m1 ∧ B.sum = M.sum + 2 * m2 := by
  induction hrel with
  | nil =>
    intro m1 m2 hsum
    simp at hsum
    exact ⟨[], .nil, .nil, by simp; omega, by simp; omega⟩
  | @cons a b ta tb hk htail ih =>
    intro m1 m2 hsum
    rcases hk with ⟨k, rfl⟩
    have hts := forall₂_even_sum_le htail
    simp only [List.sum_cons] at hsum
    let t := min m1 k
    rcases ih (m1 := m1 - t) (m2 := m2 - (k - t)) (by omega) with ⟨tm, hAM, hMB, h1, h2⟩
    refine ⟨(a + 2 * t) :: tm,
      List.Forall₂.cons ⟨t, rfl⟩ hAM,
      List.Forall₂.cons ⟨k - t, by omega⟩ hMB,
      by simp only [List.sum_cons]; omega,
      by simp only [List.sum_cons]; omega⟩

private lemma hasC2_of_CPQ {p q s lp lq dpP dpQ : ℕ} {C P Q : List ℕ}
    (hCne : C ≠ []) (hC2 : ∀ x ∈ C, 2 ≤ x)
    (hP1 : ∀ x ∈ P, 1 ≤ x) (hQ1 : ∀ x ∈ Q, 1 ≤ x)
    (hs_eq : lp + lq = s)
    (hp_eq : p = C.length + 2 * P.length + lp)
    (hq_eq : q = C.length + 2 * Q.length + lq)
    (hdpP_nil : P = [] → dpP = 0) (hdpP_lt : P ≠ [] → dpP < P.length)
    (hdpQ_nil : Q = [] → dpQ = 0) (hdpQ_lt : Q ≠ [] → dpQ < Q.length)
    (hP_fe : (P.filter (fun x => decide (Even x))).length ≤ dpP)
    (hP_ub : dpP ≤ P.sum - P.length)
    (hP_ev : Even (P.sum - P.length - dpP))
    (hP_lp : (P.sum - P.length - dpP) / 2 ≤ lp)
    (hQ_fe : (Q.filter (fun x => decide (Even x))).length ≤ dpQ)
    (hQ_ub : dpQ ≤ Q.sum - Q.length)
    (hQ_ev : Even (Q.sum - Q.length - dpQ))
    (hQ_lq : (Q.sum - Q.length - dpQ) / 2 ≤ lq)
    (hC_odd : (C.filter (fun x => decide (Odd x))).length ≤ (P.length - dpP) + (Q.length - dpQ))
    (hsum_eq : C.sum + P.sum + Q.sum = p + q + s) :
    HasC2List (p + q + s) p q s C P Q := by
  have hr_pos : 1 ≤ C.length := by
    cases C with
    | nil => exact absurd rfl hCne
    | cons _ _ => simp
  have hdpP_le : dpP ≤ P.length := by
    by_cases h0 : P = []
    · simp [h0, hdpP_nil h0]
    · have := hdpP_lt h0; omega
  have hdpQ_le : dpQ ≤ Q.length := by
    by_cases h0 : Q = []
    · simp [h0, hdpQ_nil h0]
    · have := hdpQ_lt h0; omega
  have hP_sum_ge : P.length ≤ P.sum := list_sum_ge_len_of_pos hP1
  have hQ_sum_ge : Q.length ≤ Q.sum := list_sum_ge_len_of_pos hQ1
  have hC_sum_ge : 2 * C.length ≤ C.sum := list_two_mul_len_le_sum hC2
  set lpP := (P.sum - P.length - dpP) / 2
  set lqQ := (Q.sum - Q.length - dpQ) / 2
  have hlpP_eq : 2 * lpP = P.sum - P.length - dpP := by
    rcases hP_ev with ⟨k, hk⟩; simp only [lpP]; omega
  have hlqQ_eq : 2 * lqQ = Q.sum - Q.length - dpQ := by
    rcases hQ_ev with ⟨k, hk⟩; simp only [lqQ]; omega
  set lpC := lp - lpP
  set lqC := lq - lqQ
  rcases list_sub_even_ge1 hP1 (m := lpP) (by omega) with ⟨P0, hP0_1, hP0_rel, hP0_sum⟩
  rcases list_sub_even_ge1 hQ1 (m := lqQ) (by omega) with ⟨Q0, hQ0_1, hQ0_rel, hQ0_sum⟩
  have hP0_len : P0.length = P.length := hP0_rel.length_eq
  have hQ0_len : Q0.length = Q.length := hQ0_rel.length_eq
  rcases list_sub_even_ge2 hC2 (m := lpC + lqC) (by omega) with ⟨C2, hC2_2, hC2_rel, hC2_sum⟩
  have hC2_len : C2.length = C.length := hC2_rel.length_eq
  rcases forall₂_even_split hC2_rel (m1 := lpC) (m2 := lqC) hC2_sum with
    ⟨C3, hC23_rel, hC3C_rel, hC3_sum, hC_sum3⟩
  set C0 := List.replicate C.length 2
  have hC0_sum : C0.sum = 2 * C.length := by simp [C0, Nat.mul_comm]
  have hC02_le : List.Forall₂ (· ≤ ·) C0 C2 := by
    have := forall₂_replicate_le hC2_2
    rwa [hC2_len] at this
  rcases forall₂_le_split hC02_le (d1 := P.length - dpP) (d2 := Q.length - dpQ) (by omega) with
    ⟨C1, hC01_le, hC12_le, hC1_sub, hC2_sub⟩
  have h0 : HasC2List (2 * C.length) C.length C.length 0 C0 [] [] :=
    hasC2_cycle C.length hr_pos
  have h1 : HasC2List (2 * C.length + 2 * P0.length) (C.length + 2 * P0.length) C.length 0 C1 P0 [] :=
    h0.grow_tree_P hC01_le hP0_1 (by omega) (fun hne0 => by
      have hneP : P ≠ [] := fun h => hne0 (List.eq_nil_of_length_eq_zero (by simp [hP0_len, h]))
      have := hdpP_lt hneP
      omega)
  have h2a := h1.swap_pq
  have h2b := h2a.grow_tree_P hC12_le hQ0_1 (by omega) (fun hne0 => by
    have hneQ : Q ≠ [] := fun h => hne0 (List.eq_nil_of_length_eq_zero (by simp [hQ0_len, h]))
    have := hdpQ_lt hneQ
    omega)
  have h2 := h2b.swap_pq
  have h3 := h2.add_loops_P hP0_rel
  have h4 := h3.add_loops_C hC23_rel
  have h5a := h4.swap_pq
  have h5b := h5a.add_loops_P hQ0_rel
  have h5c := h5b.add_loops_C hC3C_rel
  have h5 := h5c.swap_pq
  have hlpP_div : (P.sum - P0.sum) / 2 = lpP := by omega
  have hlpC_div : (C3.sum - C2.sum) / 2 = lpC := by omega
  have hlqQ_div : (Q.sum - Q0.sum) / 2 = lqQ := by omega
  have hlqC_div : (C.sum - C3.sum) / 2 = lqC := by omega
  have hd_eq : 2 * C.length + 2 * P0.length + 2 * Q0.length +
      2 * ((P.sum - P0.sum) / 2) + 2 * ((C3.sum - C2.sum) / 2) +
      2 * ((Q.sum - Q0.sum) / 2) + 2 * ((C.sum - C3.sum) / 2) = p + q + s := by omega
  have hp_fin : C.length + 2 * P0.length + (P.sum - P0.sum) / 2 + (C3.sum - C2.sum) / 2 = p := by omega
  have hq_fin : C.length + 2 * Q0.length + (Q.sum - Q0.sum) / 2 + (C.sum - C3.sum) / 2 = q := by omega
  have hs_fin : 0 + (P.sum - P0.sum) / 2 + (C3.sum - C2.sum) / 2 +
      (Q.sum - Q0.sum) / 2 + (C.sum - C3.sum) / 2 = s := by omega
  rw [hd_eq, hp_fin, hq_fin, hs_fin] at h5
  exact h5

-- ============================================================================
-- Section 1B: `O_small / O_big` Midpoint Theorem for `c = (2^k, 1)`
-- ============================================================================

/-- Helper: move a target element `t ∈ L` to the head of `L`. -/
private lemma list_perm_cons_of_mem {α : Type*} [DecidableEq α] {t : α} {L : List α} (ht : t ∈ L) :
    ∃ L', L.Perm (t :: L') :=
  ⟨L.erase t, List.perm_cons_erase ht⟩

/-- Convert a black corner `(f₀, v₀)` (`oL z u = v₀, oL x (y u) = f₀`) into a white-corner
    `HasFaceAtGen d f₀ v₀ a c b` by passing to `(x⁻¹, z⁻¹, y⁻¹, u)`. -/
private lemma hasFaceAtGen_of_black_corner {d f₀ v₀ : ℕ} {a b c : Multiset ℕ}
    (x y z : Perm (Fin d)) (u : Fin d)
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = a) (hfy : fullCycleType y = b) (hfz : fullCycleType z = c)
    (hzu : oL z u = v₀) (hxu : oL x (y u) = f₀) :
    HasFaceAtGen d f₀ v₀ a c b := by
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
  have hinv_z : z⁻¹ u = x (y u) := by
    have h1 : x * y = z⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
    rw [← h1, Perm.mul_apply]
  have hox' : oL x⁻¹ (z⁻¹ u) = f₀ := by
    rw [oL_inv, hinv_z]
    have hsc : x.SameCycle (y u) (x (y u)) := ⟨1, by simp⟩
    rw [← oL_of_sameCycle hsc, hxu]
  exact ⟨x⁻¹, z⁻¹, y⁻¹, u, hxyz', htr',
    by rw [fullCycleType_inv, hfx], by rw [fullCycleType_inv, hfz], by rw [fullCycleType_inv, hfy],
    by rw [oL_inv, hzu], hox'⟩

/-- In any transitive triple `(x, y, z)` with `fullCycleType x = f ::ₘ replicate s 1` (`2 ≤ f`),
    every non-full `y`-cycle contains a dart `a` with `oL x (y a) = f`. -/
private lemma exists_large_face_corner_of_multiTree {d f s : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate s 1) (hf2 : 2 ≤ f)
    (u0 : Fin d) (hnot_all : ∃ j : Fin d, ¬ y.SameCycle u0 j) :
    ∃ a : Fin d, y.SameCycle u0 a ∧ oL x (y a) = f := by
  have _ := hf2
  by_contra hno
  push Not at hno
  have hfix : ∀ a : Fin d, y.SameCycle u0 a → x (y a) = y a := by
    intro a hsc
    have hmem : oL x (y a) ∈ fullCycleType x := oL_mem_fullCycleType x (y a)
    rw [hfx, Multiset.mem_cons] at hmem
    rcases hmem with hf_eq | hrep
    · exact absurd hf_eq (hno a hsc)
    · rw [Multiset.mem_replicate] at hrep
      exact (oL_eq_one_iff x (y a)).mp hrep.2
  have hza_eq : ∀ a : Fin d, y.SameCycle u0 a → z a = y⁻¹ a := by
    intro a ha
    have h1 : y (z a) = x⁻¹ a := by
      have hxyz_a := congrArg (fun p : Perm (Fin d) => p a) hxyz
      simp only [Perm.mul_apply, Perm.one_apply] at hxyz_a
      have h2 := congrArg (fun t => x⁻¹ t) hxyz_a; simpa [perm_inv_apply] using h2
    have hxa : x a = a := by
      have h := hfix (y⁻¹ a) (ha.trans ⟨-1, rfl⟩)
      rwa [perm_apply_inv] at h
    have hxa_inv : x⁻¹ a = a := by
      have := congrArg (fun t => x⁻¹ t) hxa; simpa [perm_inv_apply] using this.symm
    rw [hxa_inv] at h1
    have := congrArg (fun t => y⁻¹ t) h1; simpa [perm_inv_apply] using this
  have hzinv_eq : ∀ a : Fin d, y.SameCycle u0 a → z⁻¹ a = y a := by
    intro a ha
    have h1 := hza_eq (y a) (ha.trans ⟨1, by simp⟩)
    rw [perm_inv_apply] at h1
    have := congrArg (fun t => z⁻¹ t) h1; simpa [perm_inv_apply] using this.symm
  have hstab : ∀ g ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
      (∀ a, y.SameCycle u0 a → y.SameCycle u0 (g a)) ∧
      (∀ a, y.SameCycle u0 a → y.SameCycle u0 (g⁻¹ a)) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem p hp =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact ⟨fun a ha => ha.trans ⟨1, by simp⟩, fun a ha => ha.trans ⟨-1, rfl⟩⟩
      · exact ⟨fun a ha => by rw [hza_eq a ha]; exact ha.trans ⟨-1, rfl⟩,
               fun a ha => by rw [hzinv_eq a ha]; exact ha.trans ⟨1, by simp⟩⟩
    | one => exact ⟨fun _ ha => ha, fun _ ha => ha⟩
    | mul p q _ _ ihp ihq =>
      exact ⟨fun a ha => ihp.1 (q a) (ihq.1 a ha),
             fun a ha => by rw [mul_inv_rev]; exact ihq.2 (p⁻¹ a) (ihp.2 a ha)⟩
    | inv p _ ihp =>
      exact ⟨ihp.2, fun a ha => by rw [inv_inv]; exact ihp.1 a ha⟩
  rcases hnot_all with ⟨j, hj⟩
  rcases (transitive_iff_yz hxyz).mp htr u0 j with ⟨g, hg, rfl⟩
  exact hj ((hstab g hg).1 u0 (SameCycle.refl y u0))

/-- Applying `lift_opA` to a `HasEdgeAt` map yields BOTH a `HasEdgeAt` at `(w + 1, v + 1)`
    and a `HasFaceAtGen` digon corner `(1, w + 1)` (with an added `1`-face). -/
private lemma lift_opA_edgeAt_both {d w v : ℕ} {a b' c' : Multiset ℕ}
    (ht : HasEdgeAt d a (w ::ₘ b') (v ::ₘ c') w v) :
    HasEdgeAt (d + 1) (1 ::ₘ a) ((w + 1) ::ₘ b') ((v + 1) ::ₘ c') (w + 1) (v + 1) ∧
    HasFaceAtGen (d + 1) 1 (w + 1) (1 ::ₘ a) ((w + 1) ::ₘ b') ((v + 1) ::ₘ c') := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  rcases lift_opA hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, hy_sc, _, hz_sc⟩
  let t := swap u.succ (0 : Fin (d + 1))
  let x' := t * ext0 x * t
  let y' := t * ext0 y
  let z' := ext0 z * t
  have hfx' : fullCycleType x' = 1 ::ₘ a := by
    rw [hfx1, hfx]; simp only [← Multiset.singleton_add]; abel
  have hfy' : fullCycleType y' = (w + 1) ::ₘ b' := by
    rw [hyu, hfy] at hfy1
    have h2 : fullCycleType y' + {w} = ((w + 1) ::ₘ b') + {w} := by
      rw [hfy1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz' : fullCycleType z' = (v + 1) ::ₘ c' := by
    rw [hzu, hfz] at hfz1
    have h2 : fullCycleType z' + {v} = ((v + 1) ::ₘ c') + {v} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hy_u : oL y' u.succ = w + 1 := by
    rw [(hy_sc u (SameCycle.refl y u)).1, hyu]
  have hz_u : oL z' u.succ = v + 1 := by
    rw [(hz_sc u (SameCycle.refl z u)).1, hzu]
  have hy0 : y' 0 = u.succ := by
    simp only [y', t, Perm.mul_apply, ext0_zero, swap_apply_right]
  have hy_0 : oL y' 0 = w + 1 := by
    have hsc : y'.SameCycle 0 u.succ := ⟨1, by simpa using hy0⟩
    rw [oL_of_sameCycle hsc, hy_u]
  have hx_y0 : oL x' (y' 0) = 1 := by
    rw [hy0]
    exact (oL_eq_one_iff x' u.succ).mpr (by
      simp only [x', t, Perm.mul_apply, swap_apply_left, ext0_zero, swap_apply_right])
  exact ⟨⟨x', y', z', u.succ, hxyz1, htr1, hfx', hfy', hfz', hy_u, hz_u⟩,
         ⟨x', y', z', 0, hxyz1, htr1, hfx', hfy', hfz', hy_0, hx_y0⟩⟩

/-- `lift_opW` on a `HasFaceAtGen` corner `(f₀, w₀)` creates an edge `(w₀ + 1, 1)` at dart `0`
    and increments `f₀ ↦ f₀ + 1`, `w₀ ↦ w₀ + 1`, adding `1` to `c`. -/
private lemma lift_opW_faceAtGen_edge {d f₀ w₀ : ℕ} {a' b' c : Multiset ℕ}
    (ht : HasFaceAtGen d f₀ w₀ (f₀ ::ₘ a') (w₀ ::ₘ b') c) :
    HasEdgeAt (d + 1) ((f₀ + 1) ::ₘ a') ((w₀ + 1) ::ₘ b') (1 ::ₘ c) (w₀ + 1) 1 := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hxu⟩
  rcases lift_opW hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, _, _, _⟩
  let x' := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y' := ext0 y * swap u.succ (0 : Fin (d + 1))
  let z' := ext0 z
  have hfx' : fullCycleType x' = (f₀ + 1) ::ₘ a' := by
    rw [hxu, hfx] at hfx1
    have h2 : fullCycleType x' + {f₀} = ((f₀ + 1) ::ₘ a') + {f₀} := by
      rw [hfx1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy' : fullCycleType y' = (w₀ + 1) ::ₘ b' := by
    rw [hyu, hfy] at hfy1
    have h2 : fullCycleType y' + {w₀} = ((w₀ + 1) ::ₘ b') + {w₀} := by
      rw [hfy1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz' : fullCycleType z' = 1 ::ₘ c := by
    rw [hfz1, hfz]; simp only [← Multiset.singleton_add]; abel
  exact ⟨x', y', z', 0, hxyz1, htr1, hfx', hfy', hfz', by rw [hy0, hyu], hz0⟩

/-- `base_M3`: `d = 3, a = (1, 2), B = (2, 1), C = {3}`, marked corner `(f₀ = 1, w₀ = 2)`. -/
private lemma base_M3 :
    HasFaceAtGen 3 1 2 (1 ::ₘ ({2} : Multiset ℕ)) (2 ::ₘ ({1} : Multiset ℕ)) ({3} : Multiset ℕ) := by
  let Ly : List (List (Fin 3)) := [[0, 1]]
  let Lz : List (List (Fin 3)) := [[0, 1, 2]]
  let Lx : List (List (Fin 3)) := [[1, 2]]
  let fy : Fin 3 → Fin 3 := ![1, 0, 2]
  let fz : Fin 3 → Fin 3 := ![1, 2, 0]
  let fx : Fin 3 → Fin 3 := ![0, 2, 1]
  let paths : Fin 3 → List Bool := fun i => match i with
    | 0 => [] | 1 => [false] | 2 => [true, false]
  exact mkFaceAtGen (by decide) (by decide) (by decide) (1 : Fin 3)
    Ly Lz Lx fy fz fx paths _ _ _
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- `base_M3` swapped to black corner `(f₀ = 1, c₀ = 3)`. -/
private lemma base_M3_black :
    HasFaceAtGen 3 1 3 (1 ::ₘ ({2} : Multiset ℕ)) ({3} : Multiset ℕ) (2 ::ₘ ({1} : Multiset ℕ)) := by
  rcases base_M3 with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, _, hxu⟩
  have hzu : oL z u = 3 := by
    have hm := oL_mem_fullCycleType z u
    rw [hfz, Multiset.mem_singleton] at hm; exact hm
  exact hasFaceAtGen_of_black_corner x y z u hxyz htr hfx hfy hfz hzu hxu

/-- Glue `base_M3` on its black `3`-vertex onto `HasMultiTree d₂ (v₂ ::ₘ c₂') b₂`,
    yielding an untouched white `2`-vertex incident to the merged black `(3 + v₂)`-vertex. -/
private lemma base_M3_black_glue_edge2 {d₂ v₂ k₂ : ℕ} {b₂ c₂' : Multiset ℕ}
    (hk₂ : (v₂ ::ₘ c₂').card + b₂.card - 1 = k₂)
    (ht₂ : HasMultiTree d₂ (v₂ ::ₘ c₂') b₂) :
    HasEdgeAt (3 + d₂) ((1 + k₂) ::ₘ 2 ::ₘ Multiset.replicate (d₂ - k₂) 1)
      (2 ::ₘ 1 ::ₘ b₂) ((3 + v₂) ::ₘ c₂') 2 (3 + v₂) := by
  rcases base_M3 with ⟨x₀, y₀, z₀, u₀, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu₀, hxu₀⟩
  have hzu₀ : oL z₀ u₀ = 3 := by
    have hm := oL_mem_fullCycleType z₀ u₀
    rw [hfz₀, Multiset.mem_singleton] at hm; exact hm
  let x₁ := x₀⁻¹; let y₁ := z₀⁻¹; let z₁ := y₀⁻¹
  have hxyz₁ : x₁ * y₁ * z₁ = 1 := by
    calc x₀⁻¹ * z₀⁻¹ * y₀⁻¹ = (y₀ * z₀ * x₀)⁻¹ := by group
      _ = (x₀⁻¹ * (x₀ * y₀ * z₀) * x₀)⁻¹ := by group
      _ = 1 := by rw [hxyz₀]; group
  have htr₁ : Transitive x₁ y₁ z₁ := by
    have hsub : Subgroup.closure ({x₀, y₀, z₀} : Set (Perm (Fin 3))) ≤
        Subgroup.closure ({x₁, y₁, z₁} : Set (Perm (Fin 3))) := by
      rw [Subgroup.closure_le]; intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · simpa [x₁] using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({g⁻¹, y₁, z₁} : Set _)))
      · simpa [z₁] using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x₁, y₁, g⁻¹} : Set _)))
      · simpa [y₁] using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x₁, g⁻¹, z₁} : Set _)))
    intro i j; rcases htr₀ i j with ⟨g, hg, hij⟩; exact ⟨g, hsub hg, hij⟩
  have hfx₁ : fullCycleType x₁ = 1 ::ₘ ({2} : Multiset ℕ) := by rw [show x₁ = x₀⁻¹ from rfl, fullCycleType_inv, hfx₀]
  have hfy₁ : fullCycleType y₁ = ({3} : Multiset ℕ) := by rw [show y₁ = z₀⁻¹ from rfl, fullCycleType_inv, hfz₀]
  have hfz₁ : fullCycleType z₁ = 2 ::ₘ ({1} : Multiset ℕ) := by rw [show z₁ = y₀⁻¹ from rfl, fullCycleType_inv, hfy₀]
  have hyu₁ : oL y₁ u₀ = 3 := by rw [show y₁ = z₀⁻¹ from rfl, oL_inv, hzu₀]
  have hzu₁ : oL z₁ u₀ = 2 := by rw [show z₁ = y₀⁻¹ from rfl, oL_inv, hyu₀]
  have hxu₁ : oL x₁ (y₁ u₀) = 1 := by
    have h1 : y₁ u₀ = x₀ (y₀ u₀) := by
      have hxy : x₀ * y₀ = z₀⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz₀)
      rw [show y₁ = z₀⁻¹ from rfl, ← hxy, Perm.mul_apply]
    rw [show x₁ = x₀⁻¹ from rfl, oL_inv, h1, ← oL_of_sameCycle (⟨1, by simp⟩ : x₀.SameCycle (y₀ u₀) (x₀ (y₀ u₀))), hxu₀]
  rcases ht₂ with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, hyf₂, _⟩
  rw [hk₂] at hgoL₂ hfx₂
  have hv2_mem : v₂ ∈ fullCycleType y₂ := by rw [hfy₂]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hv2_mem with ⟨v20, hv20⟩
  rcases hyf₂ v20 with ⟨v_gl, hyv_sc, hxv_sc⟩
  have hyv₂ : oL y₂ v_gl = v₂ := by rw [← oL_of_sameCycle hyv_sc, hv20]
  have hxv₂ : oL x₂ (y₂ v_gl) = k₂ := by rw [← oL_of_sameCycle hxv_sc, hgoL₂]
  let i₁ : Fin (3 + d₂) := finSumFinEquiv (Sum.inl u₀)
  let i₂ : Fin (3 + d₂) := finSumFinEquiv (Sum.inr v_gl)
  let j₁ : Fin (3 + d₂) := finSumFinEquiv (Sum.inl (y₁ u₀))
  let j₂ : Fin (3 + d₂) := finSumFinEquiv (Sum.inr (y₂ v_gl))
  let x' := permSum x₁ x₂ * swap j₁ j₂
  let y' := permSum y₁ y₂ * swap i₁ i₂
  let z' := permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := permSum_glue_alg hxyz₁ hxyz₂ u₀ v_gl
  have htr' : Transitive x' y' z' := permSum_glue_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₀ v_gl
  have hnot_y : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₀ v_gl
  have hnot_x : ¬ (permSum x₁ x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x₁ x₂ (y₁ u₀) (y₂ v_gl)
  have hfy' : fullCycleType y' = (3 + v₂) ::ₘ c₂' := by
    have h := fullCycleType_mul_swap (permSum y₁ y₂) hnot_y
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyv₂] at h
    have h2 : fullCycleType y' + ({3} + {v₂}) = ((3 + v₂) ::ₘ c₂') + ({3} + {v₂}) := by
      calc fullCycleType y' + ({3} + {v₂}) = fullCycleType y' + {3, v₂} := rfl
        _ = ({3} : Multiset ℕ) + (v₂ ::ₘ c₂') + {3 + v₂} := h
        _ = ((3 + v₂) ::ₘ c₂') + ({3} + {v₂}) := by simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz' : fullCycleType z' = 2 ::ₘ 1 ::ₘ b₂ := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_fullCycleType, hfz₁, hfz₂]
    simp only [← Multiset.singleton_add]; abel
  have hfx' : fullCycleType x' = (1 + k₂) ::ₘ 2 ::ₘ Multiset.replicate (d₂ - k₂) 1 := by
    have h := fullCycleType_mul_swap (permSum x₁ x₂) hnot_x
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx₁, hfx₂, hxu₁, hxv₂] at h
    have h2 : fullCycleType x' + ({1} + {k₂}) =
        ((1 + k₂) ::ₘ 2 ::ₘ Multiset.replicate (d₂ - k₂) 1) + ({1} + {k₂}) := by
      calc fullCycleType x' + ({1} + {k₂}) = fullCycleType x' + {1, k₂} := rfl
        _ = (1 ::ₘ ({2} : Multiset ℕ)) + (k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1) + {1 + k₂} := h
        _ = ((1 + k₂) ::ₘ 2 ::ₘ Multiset.replicate (d₂ - k₂) 1) + ({1} + {k₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hoy_i1 : oL y' i₁ = 3 + v₂ := by
    rw [oL_mul_swap_left (permSum y₁ y₂) hnot_y, permSum_oL_inl, permSum_oL_inr, hyu₁, hyv₂]
  have hoz_i1 : oL z' i₁ = 2 := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_oL_inl, hzu₁]
  exact hasEdgeAt_symm ⟨x', y', z', i₁, hxyz', htr', hfx', hfy', hfz', hoy_i1, hoz_i1⟩

/-- `base_G8_233`: concrete `d = 8` map with `a = (6, 2)`, `B = (2, 2, 2, 1, 1)`, `C = (2, 3, 3)`
    and marked edge `(2, 2)` at dart `0`. -/
private lemma base_G8_233 :
    HasEdgeAt 8 (6 ::ₘ ({2} : Multiset ℕ))
      (2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ ({1} : Multiset ℕ))
      (2 ::ₘ 3 ::ₘ ({3} : Multiset ℕ)) 2 2 := by
  let Ly : List (List (Fin 8)) := [[0, 1], [2, 3], [4, 5]]
  let Lz : List (List (Fin 8)) := [[0, 2], [1, 3, 4], [5, 6, 7]]
  let Lx : List (List (Fin 8)) := [[0, 4, 7, 6, 5, 3], [1, 2]]
  let fy : Fin 8 → Fin 8 := ![1, 0, 3, 2, 5, 4, 6, 7]
  let fz : Fin 8 → Fin 8 := ![2, 3, 0, 4, 1, 6, 7, 5]
  let fx : Fin 8 → Fin 8 := ![4, 2, 1, 0, 7, 3, 5, 6]
  let paths : Fin 8 → List Bool := fun i => match i with
    | 0 => []
    | 1 => [false]
    | 2 => [true]
    | 3 => [true, false]
    | 4 => [true, true, false]
    | 5 => [false, true, true, false]
    | 6 => [true, false, true, true, false]
    | 7 => [true, true, false, true, true, false]
  exact mkEdgeAt (by decide) (by decide) (by decide) (0 : Fin 8)
    Ly Lz Lx fy fz fx paths _ _ _
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- `G6_33` at white `1`-vertex on `4`-face (dart `4`). -/
private lemma G6_33_at_w1 :
    HasFaceAtGen 6 4 1 (4 ::ₘ ({2} : Multiset ℕ)) (1 ::ₘ 2 ::ₘ 2 ::ₘ ({1} : Multiset ℕ))
      (3 ::ₘ ({3} : Multiset ℕ)) := by
  let Ly : List (List (Fin 6)) := [[0, 1], [2, 3]]
  let Lz : List (List (Fin 6)) := [[0, 2, 4], [1, 5, 3]]
  let Lx : List (List (Fin 6)) := [[0, 3], [1, 4, 2, 5]]
  let fy : Fin 6 → Fin 6 := ![1, 0, 3, 2, 4, 5]
  let fz : Fin 6 → Fin 6 := ![2, 5, 4, 1, 0, 3]
  let fx : Fin 6 → Fin 6 := ![3, 4, 5, 0, 2, 1]
  let paths : Fin 6 → List Bool := fun i => match i with
    | 0 => [] | 1 => [false] | 2 => [true] | 3 => [false, true]
    | 4 => [true, true] | 5 => [true, false]
  exact mkFaceAtGen (by decide) (by decide) (by decide) (4 : Fin 6)
    Ly Lz Lx fy fz fx paths _ _ _
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- `G6_33` at white `2`-vertex on `4`-face (dart `0`). -/
private lemma G6_33_at_w2 :
    HasFaceAtGen 6 4 2 (4 ::ₘ ({2} : Multiset ℕ)) (2 ::ₘ 2 ::ₘ 1 ::ₘ ({1} : Multiset ℕ))
      (3 ::ₘ ({3} : Multiset ℕ)) := by
  let Ly : List (List (Fin 6)) := [[0, 1], [2, 3]]
  let Lz : List (List (Fin 6)) := [[0, 2, 4], [1, 5, 3]]
  let Lx : List (List (Fin 6)) := [[0, 3], [1, 4, 2, 5]]
  let fy : Fin 6 → Fin 6 := ![1, 0, 3, 2, 4, 5]
  let fz : Fin 6 → Fin 6 := ![2, 5, 4, 1, 0, 3]
  let fx : Fin 6 → Fin 6 := ![3, 4, 5, 0, 2, 1]
  let paths : Fin 6 → List Bool := fun i => match i with
    | 0 => [] | 1 => [false] | 2 => [true] | 3 => [false, true]
    | 4 => [true, true] | 5 => [true, false]
  exact mkFaceAtGen (by decide) (by decide) (by decide) (0 : Fin 6)
    Ly Lz Lx fy fz fx paths _ _ _
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- `G6_33` at black `3`-vertex on `4`-face (swapped `y ↔ z`, dart `4`). -/
private lemma G6_33_at_c3 :
    HasFaceAtGen 6 4 3 (4 ::ₘ ({2} : Multiset ℕ)) (3 ::ₘ ({3} : Multiset ℕ))
      (2 ::ₘ 2 ::ₘ 1 ::ₘ ({1} : Multiset ℕ)) := by
  rcases G6_33_at_w1 with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, _, hxu⟩
  have hzu : oL z u = 3 := by
    have hm := oL_mem_fullCycleType z u
    rw [hfz] at hm; simp at hm; exact hm
  have hfy' : 1 ::ₘ 2 ::ₘ 2 ::ₘ ({1} : Multiset ℕ) = 2 ::ₘ 2 ::ₘ 1 ::ₘ ({1} : Multiset ℕ) := by
    simp only [← Multiset.singleton_add]; abel
  exact hasFaceAtGen_of_black_corner x y z u hxyz htr hfx (hfy.trans hfy') hfz hzu hxu

/-- `G6_33` with corner `(4, 1)` at dart `5` and disjoint untouched edge `(2, 3)` at dart `0`. -/
private lemma G6_33_face1_edge23 :
    HasFaceAndEdge 6 4 1 2 3 (4 ::ₘ ({2} : Multiset ℕ)) (1 ::ₘ 2 ::ₘ 2 ::ₘ ({1} : Multiset ℕ))
      (3 ::ₘ ({3} : Multiset ℕ)) := by
  let Ly : List (List (Fin 6)) := [[0, 1], [2, 3]]
  let Lz : List (List (Fin 6)) := [[0, 2, 4], [1, 5, 3]]
  let Lx : List (List (Fin 6)) := [[0, 3], [1, 4, 2, 5]]
  let fy : Fin 6 → Fin 6 := ![1, 0, 3, 2, 4, 5]
  let fz : Fin 6 → Fin 6 := ![2, 5, 4, 1, 0, 3]
  let fx : Fin 6 → Fin 6 := ![3, 4, 5, 0, 2, 1]
  let paths : Fin 6 → List Bool := fun i => match i with
    | 0 => [] | 1 => [false] | 2 => [true] | 3 => [false, true]
    | 4 => [true, true] | 5 => [true, false]
  exact mkFaceAndEdge (by decide) (by decide) (by decide) (by decide) (by decide)
    (5 : Fin 6) (0 : Fin 6) Ly Lz Lx fy fz fx paths _ _ _
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `G6_33` glued at dart `4` (`w = 1`, `f = 4`) onto `HasMultiTree d₂ (1 ::ₘ b₂') c₂`,
    yielding: (1) white corner `(4 + k₂, 1)` at dart `5`, (2) white corner `(4 + k₂, 2)` at merged dart `4`,
    and (3) black corner `(4 + k₂, 3)` at dart `5` (swapped `y ↔ z`). -/
private lemma G6_33_glue_multiTree_all {d₂ k₂ : ℕ} {b₂' c₂ : Multiset ℕ}
    (hk₂ : b₂'.card + 1 + c₂.card - 1 = k₂)
    (ht₂ : HasMultiTree d₂ (1 ::ₘ b₂') c₂) :
    HasFaceAtGen (6 + d₂) (4 + k₂) 1
      ((4 + k₂) ::ₘ 2 ::ₘ Multiset.replicate (d₂ - k₂) 1)
      (1 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ b₂') (3 ::ₘ 3 ::ₘ c₂) ∧
    HasFaceAtGen (6 + d₂) (4 + k₂) 2
      ((4 + k₂) ::ₘ 2 ::ₘ Multiset.replicate (d₂ - k₂) 1)
      (2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ b₂') (3 ::ₘ 3 ::ₘ c₂) ∧
    HasFaceAtGen (6 + d₂) (4 + k₂) 3
      ((4 + k₂) ::ₘ 2 ::ₘ Multiset.replicate (d₂ - k₂) 1)
      (3 ::ₘ 3 ::ₘ c₂) (1 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ b₂') := by
  have h2_res : HasFaceAtGen (6 + d₂) (4 + k₂) 2
      ((4 + k₂) ::ₘ 2 ::ₘ Multiset.replicate (d₂ - k₂) 1)
      (2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ b₂') (3 ::ₘ 3 ::ₘ c₂) := by
    have hg := glue_faceAtGen_multiTree_at hk₂ G6_33_at_w1 ht₂
    have hfx : (4 + k₂) ::ₘ (({2} : Multiset ℕ) + Multiset.replicate (d₂ - k₂) 1) =
        (4 + k₂) ::ₘ 2 ::ₘ Multiset.replicate (d₂ - k₂) 1 := by
      simp only [Multiset.singleton_add]
    have hfy : (1 + 1) ::ₘ (2 ::ₘ 2 ::ₘ ({1} : Multiset ℕ) + b₂') = 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ b₂' := by
      simp only [← Multiset.singleton_add]; abel
    have hfz : 3 ::ₘ ({3} : Multiset ℕ) + c₂ = 3 ::ₘ 3 ::ₘ c₂ := by
      simp only [← Multiset.singleton_add]; abel
    rw [hfx, hfy, hfz] at hg; exact hg
  rcases ht₂ with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, hyf₂, _⟩
  have hk2_eq : (1 ::ₘ b₂').card + c₂.card - 1 = k₂ := by simpa using hk₂
  rw [hk2_eq] at hgoL₂ hfx₂
  have hw2_mem : (1 : ℕ) ∈ fullCycleType y₂ := by rw [hfy₂]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hw2_mem with ⟨v₂0, hv₂0⟩
  rcases hyf₂ v₂0 with ⟨v₂, hyv₂_sc, hxv₂_sc⟩
  have hyv₂ : oL y₂ v₂ = 1 := by rw [← oL_of_sameCycle hyv₂_sc, hv₂0]
  have hxv₂ : oL x₂ (y₂ v₂) = k₂ := by rw [← oL_of_sameCycle hxv₂_sc, hgoL₂]
  let x₁ : Perm (Fin 6) := formPermProd [[0, 3], [1, 4, 2, 5]]
  let y₁ : Perm (Fin 6) := formPermProd [[0, 1], [2, 3]]
  let z₁ : Perm (Fin 6) := formPermProd [[0, 2, 4], [1, 5, 3]]
  have hG : x₁ * y₁ * z₁ = 1 ∧ Transitive x₁ y₁ z₁ ∧
      fullCycleType x₁ = 4 ::ₘ ({2} : Multiset ℕ) ∧
      fullCycleType y₁ = 1 ::ₘ 2 ::ₘ 2 ::ₘ ({1} : Multiset ℕ) ∧
      fullCycleType z₁ = 3 ::ₘ ({3} : Multiset ℕ) ∧
      oL y₁ 4 = 1 ∧ oL x₁ (y₁ 4) = 4 ∧ oL y₁ 5 = 1 ∧ oL z₁ 5 = 3 ∧
      ¬ y₁.SameCycle 4 5 ∧ x₁.SameCycle (y₁ 4) (y₁ 5) := by
    let fy : Fin 6 → Fin 6 := ![1, 0, 3, 2, 4, 5]
    let fz : Fin 6 → Fin 6 := ![2, 5, 4, 1, 0, 3]
    let fx : Fin 6 → Fin 6 := ![3, 4, 5, 0, 2, 1]
    let paths : Fin 6 → List Bool := fun i => match i with
      | 0 => [] | 1 => [false] | 2 => [true] | 3 => [false, true]
      | 4 => [true, true] | 5 => [true, false]
    have htr1 := mkBaseTrans (by decide : 0 < 6) x₁ y₁ z₁ fy fz fx paths
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hfx1 : fullCycleType x₁ = 4 ::ₘ ({2} : Multiset ℕ) := by
      rw [fullCycleType_of_formPermProd x₁ [[0, 3], [1, 4, 2, 5]] rfl (by decide) (by decide) (by decide)]
      decide
    have hfy1 : fullCycleType y₁ = 1 ::ₘ 2 ::ₘ 2 ::ₘ ({1} : Multiset ℕ) := by
      rw [fullCycleType_of_formPermProd y₁ [[0, 1], [2, 3]] rfl (by decide) (by decide) (by decide)]
      decide
    have hfz1 : fullCycleType z₁ = 3 ::ₘ ({3} : Multiset ℕ) := by
      rw [fullCycleType_of_formPermProd z₁ [[0, 2, 4], [1, 5, 3]] rfl (by decide) (by decide) (by decide)]
      decide
    have hy4 : oL y₁ 4 = 1 := (mkBaseOrbit y₁ fy (by decide) 4 1 (by decide) (by decide) (by decide)).1
    have hy5 : oL y₁ 5 = 1 := (mkBaseOrbit y₁ fy (by decide) 5 1 (by decide) (by decide) (by decide)).1
    have hz5 : oL z₁ 5 = 3 := by
      have hm := oL_mem_fullCycleType z₁ 5; rw [hfz1] at hm; simp at hm; exact hm
    have hx4 : oL x₁ (y₁ 4) = 4 := by
      have hy4v : y₁ 4 = (4 : Fin 6) := by decide
      rw [hy4v]
      exact (mkBaseOrbit x₁ fx (by decide) 4 4 (by decide) (by decide) (by decide)).1
    have hny45 : ¬ y₁.SameCycle 4 5 := by
      intro hsc
      have h5 : (5 : Fin 6) ∈ orbSet y₁ 4 := mem_orbSet.mpr hsc
      rw [orbSet_eq_singleton ((oL_eq_one_iff y₁ 4).mp hy4), Finset.mem_singleton] at h5
      exact (by decide : (5 : Fin 6) ≠ 4) h5
    have hxsc45 : x₁.SameCycle (y₁ 4) (y₁ 5) := ⟨2, by decide⟩
    exact ⟨htr1.1, htr1.2, hfx1, hfy1, hfz1, hy4, hx4, hy5, hz5, hny45, hxsc45⟩
  rcases hG with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy4, hx4, hy5, hz5, hny45, hxsc45⟩
  let i₁ : Fin (6 + d₂) := finSumFinEquiv (Sum.inl 4)
  let i₂ : Fin (6 + d₂) := finSumFinEquiv (Sum.inr v₂)
  let j₁ : Fin (6 + d₂) := finSumFinEquiv (Sum.inl (y₁ 4))
  let j₂ : Fin (6 + d₂) := finSumFinEquiv (Sum.inr (y₂ v₂))
  let e5 : Fin (6 + d₂) := finSumFinEquiv (Sum.inl 5)
  let x' := permSum x₁ x₂ * swap j₁ j₂
  let y' := permSum y₁ y₂ * swap i₁ i₂
  let z' := permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := permSum_glue_alg hxyz₁ hxyz₂ 4 v₂
  have htr' : Transitive x' y' z' := permSum_glue_transitive hxyz₁ hxyz₂ htr₁ htr₂ 4 v₂
  have hnot_y : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ 4 v₂
  have hnot_x : ¬ (permSum x₁ x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x₁ x₂ (y₁ 4) (y₂ v₂)
  have hfy' : fullCycleType y' = 1 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ b₂' := by
    have h := fullCycleType_mul_swap (permSum y₁ y₂) hnot_y
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hy4, hyv₂] at h
    have h2 : fullCycleType y' + ({1} + {1}) = (1 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ b₂') + ({1} + {1}) := by
      calc fullCycleType y' + ({1} + {1}) = fullCycleType y' + {1, 1} := rfl
        _ = (1 ::ₘ 2 ::ₘ 2 ::ₘ ({1} : Multiset ℕ)) + (1 ::ₘ b₂') + {1 + 1} := h
        _ = (1 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ b₂') + ({1} + {1}) := by simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz' : fullCycleType z' = 3 ::ₘ 3 ::ₘ c₂ := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_fullCycleType, hfz₁, hfz₂]
    simp only [← Multiset.singleton_add]; abel
  have hfx' : fullCycleType x' = (4 + k₂) ::ₘ 2 ::ₘ Multiset.replicate (d₂ - k₂) 1 := by
    have h := fullCycleType_mul_swap (permSum x₁ x₂) hnot_x
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx₁, hfx₂, hx4, hxv₂] at h
    have h2 : fullCycleType x' + ({4} + {k₂}) =
        ((4 + k₂) ::ₘ 2 ::ₘ Multiset.replicate (d₂ - k₂) 1) + ({4} + {k₂}) := by
      calc fullCycleType x' + ({4} + {k₂}) = fullCycleType x' + {4, k₂} := rfl
        _ = (4 ::ₘ ({2} : Multiset ℕ)) + (k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1) + {4 + k₂} := h
        _ = ((4 + k₂) ::ₘ 2 ::ₘ Multiset.replicate (d₂ - k₂) 1) + ({4} + {k₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hoy5 : oL y' e5 = 1 := by
    have hne1 : ¬ (permSum y₁ y₂).SameCycle i₁ e5 := by
      intro hsc; exact hny45 ((permSum_sameCycle_inl y₁ y₂ 4 5).mp hsc)
    have hne2 : ¬ (permSum y₁ y₂).SameCycle i₂ e5 := fun hsc =>
      permSum_not_sameCycle_lr y₁ y₂ 5 v₂ hsc.symm
    rw [oL_mul_swap_other (permSum y₁ y₂) hne1 hne2, permSum_oL_inl, hy5]
  have hoz5 : oL z' e5 = 3 := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_oL_inl, hz5]
  have hox5 : oL x' (y' e5) = 4 + k₂ := by
    have hne_e5_i1 : e5 ≠ i₁ := fun h => (by decide : (5 : Fin 6) ≠ 4)
      (Sum.inl.inj (finSumFinEquiv.injective h))
    have hne_e5_i2 : e5 ≠ i₂ := fun h => by
      have := finSumFinEquiv.injective h; cases this
    have hy'5 : y' e5 = finSumFinEquiv (Sum.inl (y₁ 5)) := by
      simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne hne_e5_i1 hne_e5_i2, e5, permSum_inl]
    rw [hy'5]
    have hsc_x : (permSum x₁ x₂).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ 5))) :=
      (permSum_sameCycle_inl x₁ x₂ (y₁ 4) (y₁ 5)).mpr hxsc45
    have hsc_x' : x'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ 5))) :=
      (sameCycle_mul_swap (permSum x₁ x₂) hnot_x _).mpr (Or.inl hsc_x)
    rw [← oL_of_sameCycle hsc_x', oL_mul_swap_left (permSum x₁ x₂) hnot_x,
      permSum_oL_inl, permSum_oL_inr, hx4, hxv₂]
  exact ⟨⟨x', y', z', e5, hxyz', htr', hfx', hfy', hfz', hoy5, hox5⟩, h2_res,
         hasFaceAtGen_of_black_corner x' y' z' e5 hxyz' htr' hfx' hfy' hfz' hoz5 hox5⟩

/-- 1-vertex gluing of `HasFaceAtGen` onto `HasMultiTree`, keeping any black vertex `v₂ ∈ c₂`
    on the merged large face `(f₁ + k₂)` (returned as white corner of swapped `HasFaceAtGen`). -/
private lemma glue_faceAtGen_multiTree_keep_black {d₁ d₂ f₁ w₁ w₂ v₂ k₂ : ℕ}
    {a₁_rem b₁_rem b₂' c₁ c₂' : Multiset ℕ}
    (hk₂ : (w₂ ::ₘ b₂').card + (v₂ ::ₘ c₂').card - 1 = k₂)
    (h1 : HasFaceAtGen d₁ f₁ w₁ (f₁ ::ₘ a₁_rem) (w₁ ::ₘ b₁_rem) c₁)
    (h2 : HasMultiTree d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂')) :
    HasFaceAtGen (d₁ + d₂) (f₁ + k₂) v₂
      ((f₁ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1))
      (v₂ ::ₘ (c₁ + c₂')) ((w₁ + w₂) ::ₘ (b₁_rem + b₂')) := by
  rcases h1 with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hxu₁⟩
  rcases h2 with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, hyf₂, hzf₂⟩
  rw [hk₂] at hgoL₂ hfx₂
  have hw2_mem : w₂ ∈ fullCycleType y₂ := by rw [hfy₂]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hw2_mem with ⟨v20, hv20⟩
  rcases hyf₂ v20 with ⟨v_gl, hyv_sc, hxv_sc⟩
  have hyv₂ : oL y₂ v_gl = w₂ := by rw [← oL_of_sameCycle hyv_sc, hv20]
  have hxv₂ : oL x₂ (y₂ v_gl) = k₂ := by rw [← oL_of_sameCycle hxv_sc, hgoL₂]
  have hv2_mem : v₂ ∈ fullCycleType z₂ := by rw [hfz₂]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hv2_mem with ⟨a0, ha0⟩
  rcases hzf₂ a0 with ⟨a, hza_sc, hxa_sc⟩
  have hza : oL z₂ a = v₂ := by rw [← oL_of_sameCycle hza_sc, ha0]
  let i₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  let i₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr v_gl)
  let j₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl (y₁ u₁))
  let j₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr (y₂ v_gl))
  let e : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr a)
  let x' := permSum x₁ x₂ * swap j₁ j₂
  let y' := permSum y₁ y₂ * swap i₁ i₂
  let z' := permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := permSum_glue_alg hxyz₁ hxyz₂ u₁ v_gl
  have htr' : Transitive x' y' z' := permSum_glue_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ v_gl
  have hnot_y : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ v_gl
  have hnot_x : ¬ (permSum x₁ x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x₁ x₂ (y₁ u₁) (y₂ v_gl)
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (b₁_rem + b₂') := by
    have h := fullCycleType_mul_swap (permSum y₁ y₂) hnot_y
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyv₂] at h
    have h2 : fullCycleType y' + ({w₁} + {w₂}) = ((w₁ + w₂) ::ₘ (b₁_rem + b₂')) + ({w₁} + {w₂}) := by
      calc fullCycleType y' + ({w₁} + {w₂}) = fullCycleType y' + {w₁, w₂} := rfl
        _ = (w₁ ::ₘ b₁_rem) + (w₂ ::ₘ b₂') + {w₁ + w₂} := h
        _ = ((w₁ + w₂) ::ₘ (b₁_rem + b₂')) + ({w₁} + {w₂}) := by simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz' : fullCycleType z' = v₂ ::ₘ (c₁ + c₂') := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_fullCycleType, hfz₁, hfz₂]
    simp only [← Multiset.singleton_add]; abel
  have hfx' : fullCycleType x' = (f₁ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1) := by
    have h := fullCycleType_mul_swap (permSum x₁ x₂) hnot_x
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx₁, hfx₂, hxu₁, hxv₂] at h
    have h2 : fullCycleType x' + ({f₁} + {k₂}) =
        ((f₁ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1)) + ({f₁} + {k₂}) := by
      calc fullCycleType x' + ({f₁} + {k₂}) = fullCycleType x' + {f₁, k₂} := rfl
        _ = (f₁ ::ₘ a₁_rem) + (k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1) + {f₁ + k₂} := h
        _ = ((f₁ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1)) + ({f₁} + {k₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hoz_e : oL z' e = v₂ := by rw [show z' = permSum z₁ z₂ from rfl, permSum_oL_inr, hza]
  have hox_j1 : oL x' j₁ = f₁ + k₂ := by
    rw [oL_mul_swap_left (permSum x₁ x₂) hnot_x, permSum_oL_inl, permSum_oL_inr, hxu₁, hxv₂]
  have hox_e : oL x' (y' e) = f₁ + k₂ := by
    by_cases he : e = i₂
    · have hy'e : y' e = j₁ := by
        rw [he]; simp only [y', Perm.mul_apply, swap_apply_right, i₁, j₁, permSum_inl]
      rw [hy'e, hox_j1]
    · have he1 : e ≠ i₁ := fun h => by have := finSumFinEquiv.injective h; cases this
      have hy'e : y' e = finSumFinEquiv (Sum.inr (y₂ a)) := by
        simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne he1 he, e, permSum_inr]
      rw [hy'e]
      have hsc2 : (permSum x₁ x₂).SameCycle j₂ (finSumFinEquiv (Sum.inr (y₂ a))) :=
        (permSum_sameCycle_inr x₁ x₂ (y₂ v_gl) (y₂ a)).mpr (hxv_sc.symm.trans hxa_sc)
      have hsc' : x'.SameCycle j₁ (finSumFinEquiv (Sum.inr (y₂ a))) :=
        (sameCycle_mul_swap (permSum x₁ x₂) hnot_x _).mpr (Or.inr hsc2)
      rw [← oL_of_sameCycle hsc', hox_j1]
  exact hasFaceAtGen_of_black_corner x' y' z' e hxyz' htr' hfx' hfy' hfz' hoz_e hox_e

/-- 1-vertex gluing of `HasFaceAtGen` onto `HasMultiTree`, keeping a DISJOINT white vertex
    `w₃` of the multi-tree on the merged large face `(f₁ + k₂)`. -/
private lemma glue_faceAtGen_multiTree_keep_white {d₁ d₂ f₁ w₁ w₂ w₃ k₂ : ℕ}
    {a₁_rem b₁_rem b₂'' c₁ c₂ : Multiset ℕ}
    (hk₂ : (w₂ ::ₘ w₃ ::ₘ b₂'').card + c₂.card - 1 = k₂)
    (h1 : HasFaceAtGen d₁ f₁ w₁ (f₁ ::ₘ a₁_rem) (w₁ ::ₘ b₁_rem) c₁)
    (h2 : HasMultiTree d₂ (w₂ ::ₘ w₃ ::ₘ b₂'') c₂) :
    HasFaceAtGen (d₁ + d₂) (f₁ + k₂) w₃
      ((f₁ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1))
      (w₃ ::ₘ (w₁ + w₂) ::ₘ (b₁_rem + b₂'')) (c₁ + c₂) := by
  rcases h1 with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hxu₁⟩
  rcases h2 with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, hyf₂, _⟩
  rw [hk₂] at hgoL₂ hfx₂
  have hw2_mem : w₂ ∈ fullCycleType y₂ := by rw [hfy₂]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hw2_mem with ⟨v20, hv20⟩
  rcases hyf₂ v20 with ⟨v_gl, hyv_sc, hxv_sc⟩
  have hyv₂ : oL y₂ v_gl = w₂ := by rw [← oL_of_sameCycle hyv_sc, hv20]
  have hxv₂ : oL x₂ (y₂ v_gl) = k₂ := by rw [← oL_of_sameCycle hxv_sc, hgoL₂]
  have hfy2_cons : fullCycleType y₂ = oL y₂ v_gl ::ₘ w₃ ::ₘ b₂'' := by rw [hfy₂, hyv₂]
  rcases exists_other_elem_of_fullCycleType y₂ v_gl hfy2_cons with ⟨a0, hna0, ha0⟩
  rcases hyf₂ a0 with ⟨a, hya_sc, hxa_sc⟩
  have hya : oL y₂ a = w₃ := by rw [← oL_of_sameCycle hya_sc, ha0]
  have hna : ¬ y₂.SameCycle v_gl a := fun h => hna0 (h.trans hya_sc.symm)
  let i₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  let i₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr v_gl)
  let j₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl (y₁ u₁))
  let j₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr (y₂ v_gl))
  let e : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr a)
  let x' := permSum x₁ x₂ * swap j₁ j₂
  let y' := permSum y₁ y₂ * swap i₁ i₂
  let z' := permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := permSum_glue_alg hxyz₁ hxyz₂ u₁ v_gl
  have htr' : Transitive x' y' z' := permSum_glue_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ v_gl
  have hnot_y : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ v_gl
  have hnot_x : ¬ (permSum x₁ x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x₁ x₂ (y₁ u₁) (y₂ v_gl)
  have hfy' : fullCycleType y' = w₃ ::ₘ (w₁ + w₂) ::ₘ (b₁_rem + b₂'') := by
    have h := fullCycleType_mul_swap (permSum y₁ y₂) hnot_y
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyv₂] at h
    have h2 : fullCycleType y' + ({w₁} + {w₂}) =
        (w₃ ::ₘ (w₁ + w₂) ::ₘ (b₁_rem + b₂'')) + ({w₁} + {w₂}) := by
      calc fullCycleType y' + ({w₁} + {w₂}) = fullCycleType y' + {w₁, w₂} := rfl
        _ = (w₁ ::ₘ b₁_rem) + (w₂ ::ₘ w₃ ::ₘ b₂'') + {w₁ + w₂} := h
        _ = (w₃ ::ₘ (w₁ + w₂) ::ₘ (b₁_rem + b₂'')) + ({w₁} + {w₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz' : fullCycleType z' = c₁ + c₂ := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_fullCycleType, hfz₁, hfz₂]
  have hfx' : fullCycleType x' = (f₁ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1) := by
    have h := fullCycleType_mul_swap (permSum x₁ x₂) hnot_x
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx₁, hfx₂, hxu₁, hxv₂] at h
    have h2 : fullCycleType x' + ({f₁} + {k₂}) =
        ((f₁ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1)) + ({f₁} + {k₂}) := by
      calc fullCycleType x' + ({f₁} + {k₂}) = fullCycleType x' + {f₁, k₂} := rfl
        _ = (f₁ ::ₘ a₁_rem) + (k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1) + {f₁ + k₂} := h
        _ = ((f₁ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1)) + ({f₁} + {k₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hoy_e : oL y' e = w₃ := by
    have hne1 : ¬ (permSum y₁ y₂).SameCycle i₁ e := permSum_not_sameCycle_lr y₁ y₂ u₁ a
    have hne2 : ¬ (permSum y₁ y₂).SameCycle i₂ e := fun h =>
      hna ((permSum_sameCycle_inr y₁ y₂ v_gl a).mp h)
    rw [oL_mul_swap_other (permSum y₁ y₂) hne1 hne2, permSum_oL_inr, hya]
  have hox_e : oL x' (y' e) = f₁ + k₂ := by
    have he1 : e ≠ i₁ := fun h => by have := finSumFinEquiv.injective h; cases this
    have he2 : e ≠ i₂ := fun h => hna (by
      have := Sum.inr.inj (finSumFinEquiv.injective h); subst this; exact SameCycle.refl _ _)
    have hy'e : y' e = finSumFinEquiv (Sum.inr (y₂ a)) := by
      simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne he1 he2, e, permSum_inr]
    rw [hy'e]
    have hsc2 : (permSum x₁ x₂).SameCycle j₂ (finSumFinEquiv (Sum.inr (y₂ a))) :=
      (permSum_sameCycle_inr x₁ x₂ (y₂ v_gl) (y₂ a)).mpr (hxv_sc.symm.trans hxa_sc)
    have hsc' : x'.SameCycle j₁ (finSumFinEquiv (Sum.inr (y₂ a))) :=
      (sameCycle_mul_swap (permSum x₁ x₂) hnot_x _).mpr (Or.inr hsc2)
    rw [← oL_of_sameCycle hsc', oL_mul_swap_left (permSum x₁ x₂) hnot_x,
      permSum_oL_inl, permSum_oL_inr, hxu₁, hxv₂]
  exact ⟨x', y', z', e, hxyz', htr', hfx', hfy', hfz', hoy_e, hox_e⟩

/-- 1-vertex gluing of `HasFaceAtGen` onto the marked white vertex `w₂` of a `HasMultiTreeEdgeAt`,
    turning the marked edge `(w₂, v₂)` into `(w₁ + w₂, v₂)`. -/
private lemma glue_faceAtGen_multiTreeEdgeAt {d₁ d₂ f₁ w₁ w₂ v₂ k₂ : ℕ}
    {a₁_rem b₁_rem b₂' c₁ c₂' : Multiset ℕ}
    (hk₂ : (w₂ ::ₘ b₂').card + (v₂ ::ₘ c₂').card - 1 = k₂) (hk2_ge2 : 2 ≤ k₂)
    (hb2_ge2 : 2 ≤ (w₂ ::ₘ b₂').card)
    (h1 : HasFaceAtGen d₁ f₁ w₁ (f₁ ::ₘ a₁_rem) (w₁ ::ₘ b₁_rem) c₁)
    (h2 : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    HasEdgeAt (d₁ + d₂)
      ((f₁ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1))
      ((w₁ + w₂) ::ₘ (b₁_rem + b₂')) (v₂ ::ₘ (c₁ + c₂')) (w₁ + w₂) v₂ := by
  rcases h1 with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hxu₁⟩
  rcases h2 with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  rw [hk₂] at hfx₂
  have hb'_ne : b₂' ≠ 0 := by intro h0; rw [h0] at hb2_ge2; simp at hb2_ge2
  rcases Multiset.exists_mem_of_ne_zero hb'_ne with ⟨xb, hxb⟩
  have hfy2_cons : fullCycleType y₂ = oL y₂ u₂ ::ₘ xb ::ₘ b₂'.erase xb := by
    rw [hfy₂, hyu₂, Multiset.cons_erase hxb]
  rcases exists_other_elem_of_fullCycleType y₂ u₂ hfy2_cons with ⟨j_out, hj_out, _⟩
  rcases exists_large_face_corner_of_multiTree hxyz₂ htr₂ hfx₂ hk2_ge2 u₂ ⟨j_out, hj_out⟩ with
    ⟨v_gl, hyv_sc, hxv_k2⟩
  have hyv_oL : oL y₂ v_gl = w₂ := by rw [← oL_of_sameCycle hyv_sc, hyu₂]
  let i₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  let i₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr v_gl)
  let j₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl (y₁ u₁))
  let j₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr (y₂ v_gl))
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂)
  let x' := permSum x₁ x₂ * swap j₁ j₂
  let y' := permSum y₁ y₂ * swap i₁ i₂
  let z' := permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := permSum_glue_alg hxyz₁ hxyz₂ u₁ v_gl
  have htr' : Transitive x' y' z' := permSum_glue_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ v_gl
  have hnot_y : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ v_gl
  have hnot_x : ¬ (permSum x₁ x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x₁ x₂ (y₁ u₁) (y₂ v_gl)
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (b₁_rem + b₂') := by
    have h := fullCycleType_mul_swap (permSum y₁ y₂) hnot_y
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyv_oL] at h
    have h2 : fullCycleType y' + ({w₁} + {w₂}) = ((w₁ + w₂) ::ₘ (b₁_rem + b₂')) + ({w₁} + {w₂}) := by
      calc fullCycleType y' + ({w₁} + {w₂}) = fullCycleType y' + {w₁, w₂} := rfl
        _ = (w₁ ::ₘ b₁_rem) + (w₂ ::ₘ b₂') + {w₁ + w₂} := h
        _ = ((w₁ + w₂) ::ₘ (b₁_rem + b₂')) + ({w₁} + {w₂}) := by simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz' : fullCycleType z' = v₂ ::ₘ (c₁ + c₂') := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_fullCycleType, hfz₁, hfz₂]
    simp only [← Multiset.singleton_add]; abel
  have hfx' : fullCycleType x' = (f₁ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1) := by
    have h := fullCycleType_mul_swap (permSum x₁ x₂) hnot_x
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx₁, hfx₂, hxu₁, hxv_k2] at h
    have h2 : fullCycleType x' + ({f₁} + {k₂}) =
        ((f₁ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1)) + ({f₁} + {k₂}) := by
      calc fullCycleType x' + ({f₁} + {k₂}) = fullCycleType x' + {f₁, k₂} := rfl
        _ = (f₁ ::ₘ a₁_rem) + (k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1) + {f₁ + k₂} := h
        _ = ((f₁ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1)) + ({f₁} + {k₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hoy_e2 : oL y' e₂ = w₁ + w₂ := by
    have hsc2 : (permSum y₁ y₂).SameCycle i₂ e₂ :=
      (permSum_sameCycle_inr y₁ y₂ v_gl u₂).mpr hyv_sc.symm
    have hsc' : y'.SameCycle i₁ e₂ :=
      (sameCycle_mul_swap (permSum y₁ y₂) hnot_y e₂).mpr (Or.inr hsc2)
    rw [← oL_of_sameCycle hsc', oL_mul_swap_left (permSum y₁ y₂) hnot_y,
      permSum_oL_inl, permSum_oL_inr, hyu₁, hyv_oL]
  have hoz_e2 : oL z' e₂ = v₂ := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_oL_inr, hzu₂]
  exact ⟨x', y', z', e₂, hxyz', htr', hfx', hfy', hfz', hoy_e2, hoz_e2⟩

/-- 1-vertex gluing of `HasFaceAtGen` onto a white vertex `x₂ ∈ b₂'` DISJOINT from `w₂` of
    `HasMultiTreeEdgeAt`, preserving the marked edge `(w₂, v₂)` untouched. -/
private lemma glue_faceAtGen_multiTreeEdgeAt_other {d₁ d₂ f₁ w₁ w₂ v₂ x₂ k₂ : ℕ}
    {a₁_rem b₁_rem b₂'' c₁ c₂' : Multiset ℕ}
    (hk₂ : (w₂ ::ₘ x₂ ::ₘ b₂'').card + (v₂ ::ₘ c₂').card - 1 = k₂) (hk2_ge2 : 2 ≤ k₂)
    (h1 : HasFaceAtGen d₁ f₁ w₁ (f₁ ::ₘ a₁_rem) (w₁ ::ₘ b₁_rem) c₁)
    (h2 : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ x₂ ::ₘ b₂'') (v₂ ::ₘ c₂') w₂ v₂) :
    HasEdgeAt (d₁ + d₂)
      ((f₁ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1))
      (w₂ ::ₘ (w₁ + x₂) ::ₘ (b₁_rem + b₂'')) (v₂ ::ₘ (c₁ + c₂')) w₂ v₂ := by
  rcases h1 with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hxu₁⟩
  rcases h2 with ⟨x₂p, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  rw [hk₂] at hfx₂
  have hfy2_cons : fullCycleType y₂ = oL y₂ u₂ ::ₘ x₂ ::ₘ b₂'' := by rw [hfy₂, hyu₂]
  rcases exists_other_elem_of_fullCycleType y₂ u₂ hfy2_cons with ⟨v0, hnv0, hv0_oL⟩
  rcases exists_large_face_corner_of_multiTree hxyz₂ htr₂ hfx₂ hk2_ge2 v0 ⟨u₂, fun h => hnv0 h.symm⟩ with
    ⟨v_gl, hyv_sc, hxv_k2⟩
  have hnv_gl : ¬ y₂.SameCycle u₂ v_gl := fun h => hnv0 (h.trans hyv_sc.symm)
  have hyv_oL : oL y₂ v_gl = x₂ := by rw [← oL_of_sameCycle hyv_sc, hv0_oL]
  let i₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  let i₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr v_gl)
  let j₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl (y₁ u₁))
  let j₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr (y₂ v_gl))
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂)
  let x' := permSum x₁ x₂p * swap j₁ j₂
  let y' := permSum y₁ y₂ * swap i₁ i₂
  let z' := permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := permSum_glue_alg hxyz₁ hxyz₂ u₁ v_gl
  have htr' : Transitive x' y' z' := permSum_glue_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ v_gl
  have hnot_y : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ v_gl
  have hnot_x : ¬ (permSum x₁ x₂p).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x₁ x₂p (y₁ u₁) (y₂ v_gl)
  have hfy' : fullCycleType y' = w₂ ::ₘ (w₁ + x₂) ::ₘ (b₁_rem + b₂'') := by
    have h := fullCycleType_mul_swap (permSum y₁ y₂) hnot_y
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyv_oL] at h
    have h2 : fullCycleType y' + ({w₁} + {x₂}) =
        (w₂ ::ₘ (w₁ + x₂) ::ₘ (b₁_rem + b₂'')) + ({w₁} + {x₂}) := by
      calc fullCycleType y' + ({w₁} + {x₂}) = fullCycleType y' + {w₁, x₂} := rfl
        _ = (w₁ ::ₘ b₁_rem) + (w₂ ::ₘ x₂ ::ₘ b₂'') + {w₁ + x₂} := h
        _ = (w₂ ::ₘ (w₁ + x₂) ::ₘ (b₁_rem + b₂'')) + ({w₁} + {x₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz' : fullCycleType z' = v₂ ::ₘ (c₁ + c₂') := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_fullCycleType, hfz₁, hfz₂]
    simp only [← Multiset.singleton_add]; abel
  have hfx' : fullCycleType x' = (f₁ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1) := by
    have h := fullCycleType_mul_swap (permSum x₁ x₂p) hnot_x
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx₁, hfx₂, hxu₁, hxv_k2] at h
    have h2 : fullCycleType x' + ({f₁} + {k₂}) =
        ((f₁ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1)) + ({f₁} + {k₂}) := by
      calc fullCycleType x' + ({f₁} + {k₂}) = fullCycleType x' + {f₁, k₂} := rfl
        _ = (f₁ ::ₘ a₁_rem) + (k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1) + {f₁ + k₂} := h
        _ = ((f₁ + k₂) ::ₘ (a₁_rem + Multiset.replicate (d₂ - k₂) 1)) + ({f₁} + {k₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hoy_e2 : oL y' e₂ = w₂ := by
    have hne1 : ¬ (permSum y₁ y₂).SameCycle i₁ e₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
    have hne2 : ¬ (permSum y₁ y₂).SameCycle i₂ e₂ := fun h =>
      hnv_gl ((permSum_sameCycle_inr y₁ y₂ v_gl u₂).mp h).symm
    rw [oL_mul_swap_other (permSum y₁ y₂) hne1 hne2, permSum_oL_inr, hyu₂]
  have hoz_e2 : oL z' e₂ = v₂ := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_oL_inr, hzu₂]
  exact ⟨x', y', z', e₂, hxyz', htr', hfx', hfy', hfz', hoy_e2, hoz_e2⟩

/-! ### Section 2: `multiTree_lift_p2_at_w` and `multiTree_edgeAt_lift_other_p2_y3` -/

/-- Exact `{1, 2}`-multiset counting identities: when every element of `m` is `1` or `2`,
    `m.count 1 + m.count 2 = m.card` and `m.count 1 + 2 * m.count 2 = m.sum`. -/
private lemma multiset_12_card_sum {m : Multiset ℕ}
    (hpos : ∀ x ∈ m, 0 < x) (hle2 : ∀ x ∈ m, x ≤ 2) :
    m.count 1 + m.count 2 = m.card ∧ m.count 1 + 2 * m.count 2 = m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hpos a (Multiset.mem_cons_self _ _)
    have ha2 := hle2 a (Multiset.mem_cons_self _ _)
    have hih := ih (fun x hx => hpos x (Multiset.mem_cons_of_mem hx))
      (fun x hx => hle2 x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.count_cons, Multiset.card_cons, Multiset.sum_cons]
    rcases (show a = 1 ∨ a = 2 by omega) with rfl | rfl <;> simp <;> omega

/-- If `e2 m ≥ 1`, then `m` contains an element `≥ 3`. -/
private lemma exists_ge3_of_e2_pos {m : Multiset ℕ} (h : 1 ≤ e2 m) :
    ∃ y ∈ m, 3 ≤ y := by
  induction m using Multiset.induction_on with
  | empty => simp [e2] at h
  | cons a s ih =>
    rw [e2_cons] at h
    by_cases ha : 3 ≤ a
    · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
    · rcases ih (by omega) with ⟨y, hy, hy3⟩
      exact ⟨y, Multiset.mem_cons_of_mem hy, hy3⟩

/-- Lift a digon on `y₀` of a multi-tree `T₀` (`d₁`, `B₀ = w₁ ::ₘ B₁'`, `C₀ = y₀ ::ₘ C₁'`)
    to a `2`-face via `lift_opB` while keeping a large-face corner `(f₁, w₁)`. -/
private lemma lift_digon_p2_at_w {d₁ w₁ y₀ f₁ s₁ : ℕ} {B₁' C₁' : Multiset ℕ}
    (hf1 : (w₁ ::ₘ B₁').card + (y₀ ::ₘ C₁').card - 1 = f₁) (hf1_ge2 : 2 ≤ f₁)
    (hs1 : d₁ - f₁ = s₁) (hs1_ge1 : 1 ≤ s₁) (hB1_ne : B₁' ≠ 0)
    (hdig : HasMultiTreeDigonAt d₁ (y₀ ::ₘ C₁') (w₁ ::ₘ B₁') y₀) :
    HasFaceAtGen (d₁ + 1) f₁ w₁
      (f₁ ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1) (w₁ ::ₘ 1 ::ₘ B₁') ((y₀ + 1) ::ₘ C₁') := by
  rcases hdig with ⟨x₀, y₀p, z₀, g₀, u₀, hxyz₀, htr₀, hgoL₀, hfx₀, hfy₀, hfz₀, hyu₀, hxu₀, _, _⟩
  have hxyz : x₀⁻¹ * z₀⁻¹ * y₀p⁻¹ = 1 := by
    calc x₀⁻¹ * z₀⁻¹ * y₀p⁻¹ = (y₀p * z₀ * x₀)⁻¹ := by group
      _ = (x₀⁻¹ * (x₀ * y₀p * z₀) * x₀)⁻¹ := by group
      _ = 1 := by rw [hxyz₀]; group
  have htr : Transitive x₀⁻¹ z₀⁻¹ y₀p⁻¹ := by
    have hsub : Subgroup.closure ({x₀, y₀p, z₀} : Set (Perm (Fin d₁))) ≤
        Subgroup.closure ({x₀⁻¹, z₀⁻¹, y₀p⁻¹} : Set (Perm (Fin d₁))) := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({g⁻¹, z₀⁻¹, y₀p⁻¹} : Set _)))
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x₀⁻¹, z₀⁻¹, g⁻¹} : Set _)))
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x₀⁻¹, g⁻¹, y₀p⁻¹} : Set _)))
    intro i j; rcases htr₀ i j with ⟨g, hg, hij⟩; exact ⟨g, hsub hg, hij⟩
  let x := x₀⁻¹; let y := z₀⁻¹; let z := y₀p⁻¹
  have hf_eq : (y₀ ::ₘ C₁').card + (w₁ ::ₘ B₁').card - 1 = f₁ := by
    rw [add_comm]; exact hf1
  have hfx : fullCycleType x = f₁ ::ₘ Multiset.replicate s₁ 1 := by
    rw [show x = x₀⁻¹ from rfl, fullCycleType_inv, hfx₀, hf_eq, hs1]
  have hfy : fullCycleType y = w₁ ::ₘ B₁' := by rw [show y = z₀⁻¹ from rfl, fullCycleType_inv, hfz₀]
  have hfz : fullCycleType z = y₀ ::ₘ C₁' := by rw [show z = y₀p⁻¹ from rfl, fullCycleType_inv, hfy₀]
  have hzu : oL z u₀ = y₀ := by rw [show z = y₀p⁻¹ from rfl, oL_inv, hyu₀]
  have hxu : oL x (y u₀) = 1 := by
    have h1 : x (y u₀) = z⁻¹ u₀ := by
      have hxy : x * y = z⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
      rw [← hxy, Perm.mul_apply]
    have h2 : z⁻¹ u₀ = y₀p u₀ := inv_inv y₀p ▸ rfl
    have hsc : x.SameCycle (y u₀) (x (y u₀)) := ⟨1, by simp⟩
    rw [oL_of_sameCycle hsc, h1, h2, show x = x₀⁻¹ from rfl, oL_inv, hxu₀]
  have hw1_mem : w₁ ∈ fullCycleType y := by rw [hfy]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hw1_mem with ⟨a0, ha0⟩
  rcases Multiset.exists_mem_of_ne_zero hB1_ne with ⟨xb, hxb⟩
  have hfy_cons : fullCycleType y = oL y a0 ::ₘ xb ::ₘ B₁'.erase xb := by
    rw [hfy, ha0, Multiset.cons_erase hxb]
  rcases exists_other_elem_of_fullCycleType y a0 hfy_cons with ⟨j_out, hj_out, _⟩
  rcases exists_large_face_corner_of_multiTree hxyz htr hfx hf1_ge2 a0 ⟨j_out, hj_out⟩ with
    ⟨a, hya_sc, hxa_f1⟩
  have hya : oL y a = w₁ := by rw [← oL_of_sameCycle hya_sc, ha0]
  rcases lift_opB hxyz htr u₀ with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, _, _, _, _⟩
  let ty := swap (y u₀).succ (0 : Fin (d₁ + 1))
  let x' := ext0 x * ty
  let y' := ext0 y
  let z' := swap u₀.succ (0 : Fin (d₁ + 1)) * ext0 z
  have hfx' : fullCycleType x' = f₁ ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1 := by
    rw [hxu, hfx] at hfx1
    have hrep : Multiset.replicate s₁ 1 = 1 ::ₘ Multiset.replicate (s₁ - 1) 1 := by
      conv_lhs => rw [show s₁ = (s₁ - 1) + 1 by clear * - hs1_ge1; omega]
      rw [Multiset.replicate_succ]
    have h2 : fullCycleType x' + {1} = (f₁ ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1) + {1} := by
      rw [hfx1, show (1 : ℕ) + 1 = 2 from rfl, hrep]
      simp only [← Multiset.singleton_add]; ac_rfl
    exact add_right_cancel h2
  have hfy' : fullCycleType y' = w₁ ::ₘ 1 ::ₘ B₁' := by
    rw [hfy1, hfy]; simp only [← Multiset.singleton_add]; abel
  have hfz' : fullCycleType z' = (y₀ + 1) ::ₘ C₁' := by
    rw [hzu, hfz] at hfz1
    have h2 : fullCycleType z' + {y₀} = ((y₀ + 1) ::ₘ C₁') + {y₀} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hoy_a : oL y' a.succ = w₁ := by rw [show y' = ext0 y from rfl, ext0_oL_succ, hya]
  have hox_a : oL x' (y' a.succ) = f₁ := by
    have hya' : y' a.succ = (y a).succ := by simp [y', ext0_succ]
    rw [hya']
    have hne1 : ¬ (ext0 x).SameCycle (y u₀).succ (y a).succ := by
      intro hsc
      have hsc_x : x.SameCycle (y u₀) (y a) := (ext0_sameCycle_succ x (y u₀) (y a)).mp hsc
      have heq := oL_of_sameCycle hsc_x
      have hxa' : oL x (y a) = f₁ := hxa_f1
      clear * - heq hxu hxa' hf1_ge2; omega
    have hne2 : ¬ (ext0 x).SameCycle 0 (y a).succ := fun hsc =>
      ext0_not_sameCycle_zero x (y a) hsc.symm
    rw [show x' = ext0 x * ty from rfl, oL_mul_swap_other (ext0 x) hne1 hne2,
      ext0_oL_succ, hxa_f1]
  exact ⟨x', y', z', a.succ, hxyz1, htr1, hfx', hfy', hfz', hoy_a, hox_a⟩

/-- Helper: when `∀ x ∈ B_out, x ≤ 2`, `B_out.count 1 ≥ 2`, `3 ∈ C₁'`, `s₁ ≥ 1`,
    builds `HasFaceAtGen (d₁ + 1) f₁ w₁` via `G6_33` (directly if `d₁ + 1 = 6`, or glued to
    `universal_multiTree` if `d₁ + 1 > 6`), for `w₁ ∈ {1, 2}`. -/
private lemma lift_p2_all_le2_at_w {d₁ w₁ : ℕ} {B₁' C₁' : Multiset ℕ}
    (hw1_pos : 1 ≤ w₁) (hw1_le2 : w₁ ≤ 2)
    (hB_pos : ∀ x ∈ B₁', 0 < x) (hB_le2 : ∀ x ∈ B₁', x ≤ 2)
    (hC_ge2 : ∀ y ∈ C₁', 2 ≤ y)
    (hB_sum : w₁ + B₁'.sum = d₁) (hC_sum : 2 + C₁'.sum = d₁)
    (hs1 : B₁'.card + C₁'.card + 2 ≤ d₁)
    (h1B : 1 ∈ w₁ ::ₘ B₁') (h3C : 3 ∈ C₁') :
    HasFaceAtGen (d₁ + 1) (B₁'.card + C₁'.card + 1) w₁
      ((B₁'.card + C₁'.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (d₁ - (B₁'.card + C₁'.card + 1) - 1) 1)
      (w₁ ::ₘ 1 ::ₘ B₁') (3 ::ₘ C₁') := by
  let B_out : Multiset ℕ := w₁ ::ₘ 1 ::ₘ B₁'
  have hBout_pos : ∀ x ∈ B_out, 0 < x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | h1
    · omega
    · rcases Multiset.mem_cons.mp h1 with rfl | h2
      · exact Nat.one_pos
      · exact hB_pos x h2
  have hBout_le2 : ∀ x ∈ B_out, x ≤ 2 := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | h1
    · exact hw1_le2
    · rcases Multiset.mem_cons.mp h1 with rfl | h2
      · omega
      · exact hB_le2 x h2
  have hBout_sum : B_out.sum = d₁ + 1 := by simp only [B_out, Multiset.sum_cons]; omega
  have hBout_card : B_out.card = B₁'.card + 2 := by simp only [B_out, Multiset.card_cons]
  have hBout_c1 : 2 ≤ B_out.count 1 := by
    have h1 := Multiset.count_pos.mpr h1B
    have h2 : B_out.count 1 = (w₁ ::ₘ B₁').count 1 + 1 := by
      have : B_out = 1 ::ₘ (w₁ ::ₘ B₁') := by simp only [B_out, ← Multiset.singleton_add]; abel
      rw [this, Multiset.count_cons_self]
    omega
  rcases multiset_12_card_sum hBout_pos hBout_le2 with ⟨hBout_c12, hBout_s12⟩
  have hC1_ge : 2 * C₁'.card + 1 ≤ C₁'.sum := by
    have h1 := Multiset.cons_erase h3C
    have hge2 : ∀ y ∈ C₁'.erase 3, 2 ≤ y := fun y hy => hC_ge2 y (Multiset.mem_of_mem_erase hy)
    have hsum_er : 2 * (C₁'.erase 3).card ≤ (C₁'.erase 3).sum := by
      have h := multiset_sum_ge_mul_card hge2; omega
    have hca := congrArg Multiset.card h1
    have hsu := congrArg Multiset.sum h1
    simp only [Multiset.card_cons, Multiset.sum_cons] at hca hsu; omega
  have hC1_card_pos : 1 ≤ C₁'.card := Multiset.card_pos.mpr (fun h0 => by rw [h0] at h3C; simp at h3C)
  have hB_c2_ge2 : 2 ≤ B_out.count 2 := by omega
  by_cases hd6 : d₁ + 1 = 6
  · have hBout_eq : B_out = 2 ::ₘ 2 ::ₘ 1 ::ₘ ({1} : Multiset ℕ) := by
      have hc1 : B_out.count 1 = 2 := by omega
      have hc2 : B_out.count 2 = 2 := by omega
      ext x
      have hx_le : x ∈ B_out → x = 1 ∨ x = 2 := fun hx => by
        have := hBout_pos x hx; have := hBout_le2 x hx; omega
      by_cases hx1 : x = 1
      · subst hx1; simp [hc1]
      · by_cases hx2 : x = 2
        · subst hx2; simp [hc2]
        · have h0 : B_out.count x = 0 := Multiset.count_eq_zero.mpr (fun hm => by rcases hx_le hm with h | h <;> omega)
          rw [h0]; simp [hx1, hx2]
    have hC1_eq : C₁' = {3} := by
      have h1 := Multiset.cons_erase h3C
      have hsu := congrArg Multiset.sum h1
      rw [Multiset.sum_cons] at hsu
      have hzero : (C₁'.erase 3).sum = 0 := by omega
      have hem : C₁'.erase 3 = 0 := by
        by_contra hne
        rcases Multiset.exists_mem_of_ne_zero hne with ⟨y, hy⟩
        have := hC_ge2 y (Multiset.mem_of_mem_erase hy)
        have := Multiset.le_sum_of_mem hy; omega
      rw [← h1, hem]; rfl
    have hf_eq : B₁'.card + C₁'.card + 1 = 4 := by
      have hc := congrArg Multiset.card hBout_eq; simp at hc; rw [hC1_eq] at *; simp at *; omega
    have hs_eq : d₁ - (B₁'.card + C₁'.card + 1) - 1 = 0 := by omega
    rw [hs_eq, hf_eq, Multiset.replicate_zero]
    have hcast : 6 = d₁ + 1 := hd6.symm
    rcases (show w₁ = 1 ∨ w₁ = 2 by omega) with rfl | rfl
    · have h1 := hasFaceAtGen_cast hcast G6_33_at_w1
      have hfy_eq : 1 ::ₘ 2 ::ₘ 2 ::ₘ ({1} : Multiset ℕ) = 1 ::ₘ 1 ::ₘ B₁' := by
        change 1 ::ₘ 2 ::ₘ 2 ::ₘ ({1} : Multiset ℕ) = B_out
        rw [hBout_eq]; simp only [← Multiset.singleton_add]; abel
      rw [hfy_eq, ← hC1_eq] at h1; exact h1
    · have h2 := hasFaceAtGen_cast hcast G6_33_at_w2
      have hfy_eq : 2 ::ₘ 2 ::ₘ 1 ::ₘ ({1} : Multiset ℕ) = 2 ::ₘ 1 ::ₘ B₁' := hBout_eq.symm
      rw [hfy_eq, ← hC1_eq] at h2; exact h2
  · have hB_c2_ge3 : 3 ≤ B_out.count 2 := by
      have hC1_card : 1 ≤ C₁'.card := Multiset.card_pos.mpr (fun h0 => by rw [h0] at h3C; simp at h3C)
      by_contra hlt
      have hc2 : B_out.count 2 = 2 := by omega
      have hC1_eq1 : C₁'.card = 1 := by omega
      have h1 := Multiset.cons_erase h3C
      have hca := congrArg Multiset.card h1
      rw [Multiset.card_cons] at hca
      have her0 : C₁'.erase 3 = 0 := Multiset.card_eq_zero.mp (by omega)
      have hC1_s : C₁' = {3} := by rw [← h1, her0]; rfl
      rw [hC1_s, Multiset.sum_singleton] at hC_sum; omega
    have hsubB : (1 ::ₘ 2 ::ₘ 2 ::ₘ ({2} : Multiset ℕ)) ≤ B_out := by
      rw [Multiset.le_iff_count]; intro x; simp only [Multiset.count_cons, Multiset.count_singleton]
      split_ifs <;> (try subst_vars) <;> omega
    rcases split_sub_with_one hsubB (by simp; omega) with ⟨b_rem', hBout_split, _⟩
    let c_rem := C₁'.erase 3
    have hC1_split : C₁' = 3 ::ₘ c_rem := (Multiset.cons_erase h3C).symm
    have hdim : 6 + (d₁ + 1 - 6) = d₁ + 1 := by omega
    have hcrem_sum : c_rem.sum = d₁ + 1 - 6 := by
      have := congrArg Multiset.sum hC1_split; rw [Multiset.sum_cons] at this; omega
    have hbrem_sum : (1 ::ₘ b_rem').sum = d₁ + 1 - 6 := by
      have := congrArg Multiset.sum hBout_split
      simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_singleton] at this ⊢; omega
    have hcrem_ne : c_rem ≠ 0 := by
      intro h0; rw [h0, Multiset.sum_zero] at hcrem_sum; omega
    have hbrem_pos : ∀ x ∈ 1 ::ₘ b_rem', 0 < x := fun x hx => by
      rcases Multiset.mem_cons.mp hx with rfl | h
      · exact Nat.one_pos
      · exact hBout_pos x (hBout_split ▸ Multiset.mem_add.mpr (Or.inr h))
    have hcrem_pos : ∀ y ∈ c_rem, 0 < y := fun y hy => by
      have := hC_ge2 y (Multiset.mem_of_mem_erase hy); omega
    have hcard_brem : b_rem'.card + 4 = B₁'.card + 2 := by
      have := congrArg Multiset.card hBout_split; simp only [Multiset.card_add, Multiset.card_cons,
        Multiset.card_singleton] at this; omega
    have hcard_crem : c_rem.card + 1 = C₁'.card := by
      have := congrArg Multiset.card hC1_split; rw [Multiset.card_cons] at this; omega
    have hgcd1 : ((1 ::ₘ b_rem') + c_rem).gcd = 1 :=
      multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 _)))
    have hgd_le : ((1 ::ₘ b_rem') + c_rem).gcd * ((1 ::ₘ b_rem').card + c_rem.card - 1) ≤ d₁ + 1 - 6 := by
      rw [hgcd1, one_mul, Multiset.card_cons]
      clear * - hcard_brem hcard_crem hs1 hBout_s12 hBout_c1 hB_c2_ge3 hBout_sum; omega
    have ht_rem : HasMultiTree (d₁ + 1 - 6) (1 ::ₘ b_rem') c_rem :=
      universal_multiTree ((1 ::ₘ b_rem').card + c_rem.card) rfl (by simp) hcrem_ne
        hbrem_pos hcrem_pos hbrem_sum hcrem_sum hgd_le
    have hk2_eq : b_rem'.card + 1 + c_rem.card - 1 = B₁'.card + C₁'.card + 1 - 4 := by
      clear * - hcard_brem hcard_crem; omega
    rcases G6_33_glue_multiTree_all hk2_eq ht_rem with ⟨hg1, hg2, _⟩
    have hf_add : 4 + (B₁'.card + C₁'.card + 1 - 4) = B₁'.card + C₁'.card + 1 := by
      clear * - hcard_brem hcard_crem; omega
    have hs_sub : d₁ + 1 - 6 - (B₁'.card + C₁'.card + 1 - 4) = d₁ - (B₁'.card + C₁'.card + 1) - 1 := by
      clear * - hcard_brem hcard_crem hs1 hBout_s12 hBout_c1 hB_c2_ge3 hBout_sum; omega
    have hcz : 3 ::ₘ 3 ::ₘ c_rem = 3 ::ₘ C₁' := by rw [← hC1_split]
    rcases (show w₁ = 1 ∨ w₁ = 2 by clear * - hw1_pos hw1_le2; omega) with rfl | rfl
    · have hres := hasFaceAtGen_cast hdim hg1
      have hby : 1 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ b_rem' = 1 ::ₘ 1 ::ₘ B₁' := by
        change 1 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ b_rem' = B_out
        rw [hBout_split]; simp only [← Multiset.singleton_add]; abel
      rw [hf_add, hs_sub, hby, hcz] at hres; exact hres
    · have hres := hasFaceAtGen_cast hdim hg2
      have hby : 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ b_rem' = 2 ::ₘ 1 ::ₘ B₁' := by
        change 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ b_rem' = B_out
        rw [hBout_split]; simp only [← Multiset.singleton_add]; abel
      rw [hf_add, hs_sub, hby, hcz] at hres; exact hres

/-- Universal corner-preserving `p = 2` multi-tree lift on a black vertex `y₀`:
    produces `HasFaceAtGen (d₁ + 1) f₁ w₁ (f₁ ::ₘ 2 ::ₘ replicate (s₁ - 1) 1) (w₁ ::ₘ 1 ::ₘ B₁') ((y₀ + 1) ::ₘ C₁')`
    whenever `3 ≤ y₀ ∨ (∃ x ∈ w₁ ::ₘ B₁', 3 ≤ x) ∨ (y₀ = 2 ∧ 3 ∈ C₁')`. -/
private lemma multiTree_lift_p2_at_w {d₁ w₁ y₀ : ℕ} {B₁' C₁' : Multiset ℕ}
    (hw1 : 1 ≤ w₁) (hy0 : 2 ≤ y₀) (hB1_ne : B₁' ≠ 0)
    (hB_pos : ∀ x ∈ B₁', 0 < x) (hC_ge2 : ∀ y ∈ C₁', 2 ≤ y)
    (hB_sum : w₁ + B₁'.sum = d₁) (hC_sum : y₀ + C₁'.sum = d₁)
    (hs1 : B₁'.card + C₁'.card + 2 ≤ d₁)
    (h1B : 1 ∈ w₁ ::ₘ B₁')
    (hcond : 3 ≤ y₀ ∨ (∃ x ∈ w₁ ::ₘ B₁', 3 ≤ x) ∨ (y₀ = 2 ∧ 3 ∈ C₁')) :
    HasFaceAtGen (d₁ + 1) (B₁'.card + C₁'.card + 1) w₁
      ((B₁'.card + C₁'.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (d₁ - (B₁'.card + C₁'.card + 1) - 1) 1)
      (w₁ ::ₘ 1 ::ₘ B₁') ((y₀ + 1) ::ₘ C₁') := by
  have hB_card : 1 ≤ B₁'.card := Multiset.card_pos.mpr hB1_ne
  have hf1_ge2 : 2 ≤ B₁'.card + C₁'.card + 1 := by omega
  by_cases hdig_ok : 3 ≤ y₀ ∨ ∃ x ∈ w₁ ::ₘ B₁', 3 ≤ x
  · have hC_pos : ∀ y ∈ C₁', 0 < y := fun y hy => by have := hC_ge2 y hy; omega
    have hdig : HasMultiTreeDigonAt d₁ (y₀ ::ₘ C₁') (w₁ ::ₘ B₁') y₀ := by
      have hg1 : ((y₀ ::ₘ C₁') + (w₁ ::ₘ B₁')).gcd = 1 :=
        multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inr h1B))
      apply universal_multiTree_digonAt (C₁'.card + 1 + (w₁ ::ₘ B₁').card) rfl (by simp) hy0 hC_pos
        (fun x hx => by
          rcases Multiset.mem_cons.mp hx with rfl | h
          · omega
          · exact hB_pos x h)
        hC_sum (by rw [Multiset.sum_cons]; exact hB_sum) (by simp; omega)
        (by rw [hg1, one_mul]; simp; omega)
      rcases hdig_ok with hy3 | hx3
      · exact Or.inl hy3
      · exact Or.inr (Or.inl hx3)
    exact lift_digon_p2_at_w (by simp; omega) hf1_ge2 rfl (by omega) hB1_ne hdig
  · push Not at hdig_ok
    rcases hcond with hy3 | hx3 | ⟨rfl, h3C⟩
    · omega
    · rcases hx3 with ⟨x, hx, hx3⟩; exact absurd hx3 (not_le.mpr (hdig_ok.2 x hx))
    · have hw1_le2 : w₁ ≤ 2 := by have := hdig_ok.2 w₁ (Multiset.mem_cons_self _ _); omega
      have hB_le2 : ∀ x ∈ B₁', x ≤ 2 := fun x hx => by
        have := hdig_ok.2 x (Multiset.mem_cons_of_mem hx); omega
      exact lift_p2_all_le2_at_w hw1 hw1_le2 hB_pos hB_le2 hC_ge2 hB_sum hC_sum hs1 h1B h3C

/-- Case A (`5 ≤ v₁`) of `lift_other_y3_w1_all_le2`. -/
private lemma lift_other_y3_w1_le2_hv5 {d₁ v₁ s₁ : ℕ} {B₁' C₁'' : Multiset ℕ}
    (hv5 : 5 ≤ v₁) (hs1 : 1 ≤ s₁)
    (hB_pos : ∀ x ∈ B₁', 0 < x) (hC_pos : ∀ y ∈ C₁'', 0 < y)
    (hB_sum : 1 + B₁'.sum = d₁) (hC_sum : v₁ + 2 + C₁''.sum = d₁)
    (hs1_eq : d₁ - (B₁'.card + C₁''.card + 2) = s₁)
    (hd_ge : B₁'.card + C₁''.card + 3 ≤ d₁)
    (hBmid_c1 : 2 ≤ (1 ::ₘ B₁').count 1) (hBmid_c2 : 2 ≤ (1 ::ₘ B₁').count 2) :
    HasFaceAtGen d₁ (B₁'.card + C₁''.card + 1) (v₁ - 1)
      ((B₁'.card + C₁''.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1)
      ((v₁ - 1) ::ₘ 3 ::ₘ C₁'') (1 ::ₘ B₁') := by
  set B_mid : Multiset ℕ := 1 ::ₘ B₁'
  have hBmid_pos : ∀ x ∈ B_mid, 0 < x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | h
    · exact Nat.one_pos
    · exact hB_pos x h
  have hBmid_sum : B_mid.sum = d₁ := by simp only [B_mid, Multiset.sum_cons]; exact hB_sum
  have hsubB : (1 ::ₘ ({2} : Multiset ℕ)) ≤ B_mid := by
    rw [Multiset.le_iff_count]; intro x; simp only [Multiset.count_cons, Multiset.count_singleton]
    split_ifs <;> (try subst_vars) <;> (clear * - hBmid_c1 hBmid_c2; omega)
  rcases split_sub_with_one hsubB (by
      have h1 : (1 ::ₘ ({2} : Multiset ℕ)).count 1 = 1 := by decide
      clear * - h1 hBmid_c1; omega) with ⟨b_rem, hB_sp, h1_brem⟩
  have hbrem_sum : b_rem.sum = d₁ - 3 := by
    have := congrArg Multiset.sum hB_sp; simp at this; clear * - this hBmid_sum; omega
  have hbrem_card : b_rem.card + 2 = B₁'.card + 1 := by
    have := congrArg Multiset.card hB_sp; simp [B_mid] at this; clear * - this; omega
  have hbrem_pos : ∀ x ∈ b_rem, 0 < x := fun x hx =>
    hBmid_pos x (hB_sp ▸ Multiset.mem_add.mpr (Or.inr hx))
  have hgcd1 : (((v₁ - 4) ::ₘ 3 ::ₘ C₁'') + b_rem).gcd = 1 :=
    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inr h1_brem))
  have hT2 : HasMultiTree (d₁ - 3) ((v₁ - 4) ::ₘ 3 ::ₘ C₁'') b_rem :=
    universal_multiTree (((v₁ - 4) ::ₘ 3 ::ₘ C₁'').card + b_rem.card) rfl (by simp)
      (fun h0 => by rw [h0] at h1_brem; simp at h1_brem)
      (fun y hy => by
        rcases Multiset.mem_cons.mp hy with rfl | h1
        · clear * - hv5; omega
        · rcases Multiset.mem_cons.mp h1 with rfl | h2
          · omega
          · exact hC_pos y h2)
      hbrem_pos (by simp only [Multiset.sum_cons]; clear * - hv5 hC_sum; omega) hbrem_sum
      (by rw [hgcd1, one_mul]; simp; clear * - hbrem_card hd_ge; omega)
  have hk2 : (3 ::ₘ C₁'').card + 1 + b_rem.card - 1 = B₁'.card + C₁''.card := by
    simp; clear * - hbrem_card; omega
  have hg := glue_faceAtGen_multiTree_at (k₂ := B₁'.card + C₁''.card) hk2 base_M3_black hT2
  have hres := hasFaceAtGen_cast (show 3 + (d₁ - 3) = d₁ by clear * - hd_ge; omega) hg
  have hfx : (1 + (B₁'.card + C₁''.card)) ::ₘ (({2} : Multiset ℕ) +
      Multiset.replicate (d₁ - 3 - (B₁'.card + C₁''.card)) 1) =
      (B₁'.card + C₁''.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1 := by
    rw [show 1 + (B₁'.card + C₁''.card) = B₁'.card + C₁''.card + 1 by clear * -; omega,
        show d₁ - 3 - (B₁'.card + C₁''.card) = s₁ - 1 by clear * - hs1_eq hd_ge hs1; omega,
        Multiset.singleton_add]
  have hfy : (3 + (v₁ - 4)) ::ₘ (0 + (3 ::ₘ C₁'')) = (v₁ - 1) ::ₘ 3 ::ₘ C₁'' := by
    rw [zero_add, show 3 + (v₁ - 4) = v₁ - 1 by clear * - hv5; omega]
  have hfz : 2 ::ₘ ({1} : Multiset ℕ) + b_rem = B_mid := by
    rw [hB_sp]; simp only [← Multiset.singleton_add]; abel
  rw [hfx, hfy, hfz, show 3 + (v₁ - 4) = v₁ - 1 by clear * - hv5; omega,
      show 1 + (B₁'.card + C₁''.card) = B₁'.card + C₁''.card + 1 by clear * -; omega] at hres
  exact hres

/-- Case B (`v₁ = 4`) of `lift_other_y3_w1_all_le2`. -/
private lemma lift_other_y3_w1_le2_hv4 {d₁ s₁ : ℕ} {B₁' C₁'' : Multiset ℕ}
    (hs1 : 1 ≤ s₁)
    (hB_pos : ∀ x ∈ B₁', 0 < x) (hB_le2 : ∀ x ∈ B₁', x ≤ 2)
    (hC_ge2 : ∀ y ∈ C₁'', 2 ≤ y)
    (hB_sum : 1 + B₁'.sum = d₁) (hC_sum : 4 + 2 + C₁''.sum = d₁)
    (hs1_eq : d₁ - (B₁'.card + C₁''.card + 2) = s₁)
    (hd_ge : B₁'.card + C₁''.card + 3 ≤ d₁)
    (hBmid_c1 : 2 ≤ (1 ::ₘ B₁').count 1)
    (hBmid_c12 : (1 ::ₘ B₁').count 1 + (1 ::ₘ B₁').count 2 = B₁'.card + 1)
    (hBmid_s12 : (1 ::ₘ B₁').count 1 + 2 * (1 ::ₘ B₁').count 2 = d₁) :
    HasFaceAtGen d₁ (B₁'.card + C₁''.card + 1) 3
      ((B₁'.card + C₁''.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1)
      (3 ::ₘ 3 ::ₘ C₁'') (1 ::ₘ B₁') := by
  set B_mid : Multiset ℕ := 1 ::ₘ B₁'
  have hBmid_pos : ∀ x ∈ B_mid, 0 < x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | h
    · exact Nat.one_pos
    · exact hB_pos x h
  have hBmid_le2 : ∀ x ∈ B_mid, x ≤ 2 := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | h
    · omega
    · exact hB_le2 x h
  have hC_pos : ∀ y ∈ C₁'', 0 < y := fun y hy => by have := hC_ge2 y hy; omega
  have hBmid_sum : B_mid.sum = d₁ := by simp only [B_mid, Multiset.sum_cons]; exact hB_sum
  by_cases hd6 : d₁ = 6
  · have hC1_0 : C₁'' = 0 := by
      by_contra hne
      rcases Multiset.exists_mem_of_ne_zero hne with ⟨y, hy⟩
      have := hC_ge2 y hy; have := Multiset.le_sum_of_mem hy; omega
    have hBmid_eq : B_mid = 2 ::ₘ 2 ::ₘ 1 ::ₘ ({1} : Multiset ℕ) := by
      have hc1 : B_mid.count 1 = 2 := by
        have h0 : C₁''.card = 0 := by rw [hC1_0]; rfl
        clear * - hBmid_c1 hBmid_c12 hBmid_s12 hd6 hd_ge h0; omega
      have hc2 : B_mid.count 2 = 2 := by
        clear * - hc1 hBmid_s12 hd6; omega
      ext x
      have hx_le : x ∈ B_mid → x = 1 ∨ x = 2 := fun hx => by
        have := hBmid_pos x hx; have := hBmid_le2 x hx; omega
      by_cases hx1 : x = 1
      · subst hx1; simp [hc1]
      · by_cases hx2 : x = 2
        · subst hx2; simp [hc2]
        · have h0 : B_mid.count x = 0 := Multiset.count_eq_zero.mpr (fun hm => by rcases hx_le hm with h | h <;> omega)
          rw [h0]; simp [hx1, hx2]
    have hf_eq : B₁'.card + C₁''.card + 1 = 4 := by
      have hc := congrArg Multiset.card hBmid_eq; simp [B_mid, hC1_0] at hc ⊢; omega
    have hs_eq : s₁ - 1 = 0 := by
      have hc : C₁''.card = 0 := by rw [hC1_0]; rfl
      clear * - hs1_eq hf_eq hd6 hc; omega
    have hres := hasFaceAtGen_cast hd6.symm G6_33_at_c3
    rw [hf_eq, hs_eq, Multiset.replicate_zero, hC1_0]
    change HasFaceAtGen d₁ 4 3 (4 ::ₘ 2 ::ₘ 0) (3 ::ₘ 3 ::ₘ 0) B_mid
    rw [hBmid_eq]; exact hres
  · have hC1_ne : C₁'' ≠ 0 := fun h0 => by rw [h0, Multiset.sum_zero] at hC_sum; omega
    have hC1_card : 1 ≤ C₁''.card := Multiset.card_pos.mpr hC1_ne
    have hBmid_c2_3 : 3 ≤ B_mid.count 2 := by
      clear * - hBmid_c12 hBmid_s12 hs1_eq hd_ge hs1 hC1_card; omega
    have hsubB : (1 ::ₘ 2 ::ₘ 2 ::ₘ ({2} : Multiset ℕ)) ≤ B_mid := by
      rw [Multiset.le_iff_count]; intro x
      by_cases hx1 : x = 1
      · subst hx1
        have hc : (1 ::ₘ 2 ::ₘ 2 ::ₘ ({2} : Multiset ℕ)).count 1 = 1 := by decide
        clear * - hc hBmid_c1; omega
      · by_cases hx2 : x = 2
        · subst hx2
          have hc : (1 ::ₘ 2 ::ₘ 2 ::ₘ ({2} : Multiset ℕ)).count 2 = 3 := by decide
          clear * - hc hBmid_c2_3; omega
        · simp [hx1, hx2]
    rcases split_sub_with_one hsubB (by
        have h1 : (1 ::ₘ 2 ::ₘ 2 ::ₘ ({2} : Multiset ℕ)).count 1 = 1 := by decide
        clear * - h1 hBmid_c1; omega) with ⟨b_rem', hB_sp, _⟩
    have hbrem_sum : (1 ::ₘ b_rem').sum = d₁ - 6 := by
      have := congrArg Multiset.sum hB_sp
      simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_singleton] at this ⊢
      clear * - this hBmid_sum; omega
    have hbrem_card : b_rem'.card + 4 = B₁'.card + 1 := by
      have := congrArg Multiset.card hB_sp; simp [B_mid] at this; clear * - this; omega
    have hbrem_pos : ∀ x ∈ 1 ::ₘ b_rem', 0 < x := fun x hx => by
      rcases Multiset.mem_cons.mp hx with rfl | h
      · exact Nat.one_pos
      · exact hBmid_pos x (hB_sp ▸ Multiset.mem_add.mpr (Or.inr h))
    have hgcd1 : ((1 ::ₘ b_rem') + C₁'').gcd = 1 :=
      multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 _)))
    have hT_rem : HasMultiTree (d₁ - 6) (1 ::ₘ b_rem') C₁'' :=
      universal_multiTree ((1 ::ₘ b_rem').card + C₁''.card) rfl (by simp) hC1_ne
        hbrem_pos hC_pos hbrem_sum (by clear * - hC_sum; omega)
        (by rw [hgcd1, one_mul, Multiset.card_cons]; clear * - hbrem_card hd_ge hBmid_c1 hBmid_c2_3 hBmid_s12; omega)
    have hk2 : b_rem'.card + 1 + C₁''.card - 1 = B₁'.card + C₁''.card + 1 - 4 := by
      clear * - hbrem_card; omega
    have hg := (G6_33_glue_multiTree_all hk2 hT_rem).2.2
    have hres := hasFaceAtGen_cast (show 6 + (d₁ - 6) = d₁ by clear * - hC_sum; omega) hg
    have hf_add : 4 + (B₁'.card + C₁''.card + 1 - 4) = B₁'.card + C₁''.card + 1 := by
      clear * - hbrem_card hC1_card; omega
    have hs_sub : d₁ - 6 - (B₁'.card + C₁''.card + 1 - 4) = s₁ - 1 := by
      clear * - hs1_eq hd_ge hs1 hbrem_card hC1_card; omega
    have hfz : 1 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ b_rem' = B_mid := by
      rw [hB_sp]; simp only [← Multiset.singleton_add]; abel
    rw [hf_add, hs_sub, hfz] at hres; exact hres

/-- Case C (`v₁ ∈ {2, 3}`) of `lift_other_y3_w1_all_le2`. -/
private lemma lift_other_y3_w1_le2_hv23 {d₁ v₁ s₁ : ℕ} {B₁' C₁'' : Multiset ℕ}
    (hv1 : 2 ≤ v₁) (hv_le3 : v₁ ≤ 3) (hs1 : 1 ≤ s₁)
    (hB_pos : ∀ x ∈ B₁', 0 < x)
    (hC_ge2 : ∀ y ∈ C₁'', 2 ≤ y)
    (hB_sum : 1 + B₁'.sum = d₁) (hC_sum : v₁ + 2 + C₁''.sum = d₁)
    (hs1_eq : d₁ - (B₁'.card + C₁''.card + 2) = s₁)
    (hd_ge : B₁'.card + C₁''.card + 3 ≤ d₁)
    (hBmid_c1 : 2 ≤ (1 ::ₘ B₁').count 1) (hBmid_c2 : 2 ≤ (1 ::ₘ B₁').count 2)
    (hBmid_c12 : (1 ::ₘ B₁').count 1 + (1 ::ₘ B₁').count 2 = B₁'.card + 1)
    (hBmid_s12 : (1 ::ₘ B₁').count 1 + 2 * (1 ::ₘ B₁').count 2 = d₁) :
    HasFaceAtGen d₁ (B₁'.card + C₁''.card + 1) (v₁ - 1)
      ((B₁'.card + C₁''.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1)
      ((v₁ - 1) ::ₘ 3 ::ₘ C₁'') (1 ::ₘ B₁') := by
  set B_mid : Multiset ℕ := 1 ::ₘ B₁'
  have hBmid_pos : ∀ x ∈ B_mid, 0 < x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | h
    · exact Nat.one_pos
    · exact hB_pos x h
  have hC_pos : ∀ y ∈ C₁'', 0 < y := fun y hy => by have := hC_ge2 y hy; omega
  have hBmid_sum : B_mid.sum = d₁ := by simp only [B_mid, Multiset.sum_cons]; exact hB_sum
  have he2_C1 : 1 ≤ e2 C₁'' := by
    have h1 := e2_add_two_card hC_pos
    have h1nc : C₁''.count 1 = 0 := Multiset.count_eq_zero.mpr (fun hm => by have := hC_ge2 1 hm; omega)
    rw [h1nc] at h1
    clear * - h1 hv_le3 hC_sum hs1_eq hd_ge hs1 hBmid_c1 hBmid_c12 hBmid_s12; omega
  rcases exists_ge3_of_e2_pos he2_C1 with ⟨y₀, hy0_in, hy0_3⟩
  have hC1_card : 1 ≤ C₁''.card := Multiset.card_pos.mpr (fun h0 => by rw [h0] at hy0_in; simp at hy0_in)
  by_cases hy4 : 4 ≤ y₀
  · have hsubB : (1 ::ₘ ({2} : Multiset ℕ)) ≤ B_mid := by
      rw [Multiset.le_iff_count]; intro x; simp only [Multiset.count_cons, Multiset.count_singleton]
      split_ifs <;> (try subst_vars) <;> (clear * - hBmid_c1 hBmid_c2; omega)
    rcases split_sub_with_one hsubB (by
        have h1 : (1 ::ₘ ({2} : Multiset ℕ)).count 1 = 1 := by decide
        clear * - h1 hBmid_c1; omega) with ⟨b_rem, hB_sp, h1_brem⟩
    let C_er := C₁''.erase y₀
    have hC1_sp : C₁'' = y₀ ::ₘ C_er := (Multiset.cons_erase hy0_in).symm
    have hCer_sum : C_er.sum + y₀ = C₁''.sum := by
      have := congrArg Multiset.sum hC1_sp; rw [Multiset.sum_cons] at this; omega
    have hCer_card : C_er.card + 1 = C₁''.card := by
      have := congrArg Multiset.card hC1_sp; rw [Multiset.card_cons] at this; omega
    have hbrem_sum : b_rem.sum = d₁ - 3 := by
      have := congrArg Multiset.sum hB_sp; simp [B_mid] at this; clear * - this hB_sum; omega
    have hbrem_card : b_rem.card + 2 = B₁'.card + 1 := by
      have := congrArg Multiset.card hB_sp; simp [B_mid] at this; clear * - this; omega
    have hbrem_pos : ∀ x ∈ b_rem, 0 < x := fun x hx =>
      hBmid_pos x (hB_sp ▸ Multiset.mem_add.mpr (Or.inr hx))
    have hgcd1 : (((y₀ - 3) ::ₘ (v₁ - 1) ::ₘ 3 ::ₘ C_er) + b_rem).gcd = 1 :=
      multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inr h1_brem))
    have hT2 : HasMultiTree (d₁ - 3) ((y₀ - 3) ::ₘ (v₁ - 1) ::ₘ 3 ::ₘ C_er) b_rem :=
      universal_multiTree (((y₀ - 3) ::ₘ (v₁ - 1) ::ₘ 3 ::ₘ C_er).card + b_rem.card) rfl (by simp)
        (fun h0 => by rw [h0] at h1_brem; simp at h1_brem)
        (fun y hy => by
          rcases Multiset.mem_cons.mp hy with rfl | h1
          · clear * - hy4; omega
          · rcases Multiset.mem_cons.mp h1 with rfl | h2
            · clear * - hv1; omega
            · rcases Multiset.mem_cons.mp h2 with rfl | h3
              · omega
              · exact hC_pos y (Multiset.mem_of_mem_erase h3))
        hbrem_pos (by simp only [Multiset.sum_cons]; clear * - hv1 hy4 hCer_sum hC_sum; omega) hbrem_sum
        (by rw [hgcd1, one_mul]; simp; clear * - hbrem_card hCer_card hd_ge; omega)
    have hk2 : ((y₀ - 3) ::ₘ (v₁ - 1) ::ₘ 3 ::ₘ C_er).card + b_rem.card - 1 = B₁'.card + C₁''.card := by
      simp; clear * - hbrem_card hCer_card; omega
    have hg := glue_faceAtGen_multiTree_keep_white (k₂ := B₁'.card + C₁''.card) hk2 base_M3_black hT2
    have hres := hasFaceAtGen_cast (show 3 + (d₁ - 3) = d₁ by clear * - hd_ge; omega) hg
    have hfx : (1 + (B₁'.card + C₁''.card)) ::ₘ (({2} : Multiset ℕ) +
        Multiset.replicate (d₁ - 3 - (B₁'.card + C₁''.card)) 1) =
        (B₁'.card + C₁''.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1 := by
      rw [show 1 + (B₁'.card + C₁''.card) = B₁'.card + C₁''.card + 1 by clear * -; omega,
          show d₁ - 3 - (B₁'.card + C₁''.card) = s₁ - 1 by clear * - hs1_eq hd_ge hs1; omega,
          Multiset.singleton_add]
    have hfy : (v₁ - 1) ::ₘ (3 + (y₀ - 3)) ::ₘ (0 + (3 ::ₘ C_er)) = (v₁ - 1) ::ₘ 3 ::ₘ C₁'' := by
      rw [zero_add, show 3 + (y₀ - 3) = y₀ by clear * - hy4; omega, hC1_sp]
      simp only [← Multiset.singleton_add]; abel
    have hfz : 2 ::ₘ ({1} : Multiset ℕ) + b_rem = B_mid := by
      rw [hB_sp]; simp only [← Multiset.singleton_add]; abel
    rw [hfx, hfy, hfz, show 1 + (B₁'.card + C₁''.card) = B₁'.card + C₁''.card + 1 by clear * -; omega] at hres
    exact hres
  · have hy3 : y₀ = 3 := by clear * - hy0_3 hy4; omega
    subst hy3
    let C_er := C₁''.erase 3
    have hC1_sp : C₁'' = 3 ::ₘ C_er := (Multiset.cons_erase hy0_in).symm
    have hCer_sum : C_er.sum + 3 = C₁''.sum := by
      have := congrArg Multiset.sum hC1_sp; rw [Multiset.sum_cons] at this; omega
    have hCer_card : C_er.card + 1 = C₁''.card := by
      have := congrArg Multiset.card hC1_sp; rw [Multiset.card_cons] at this; omega
    have hBmid_c2_3 : 3 ≤ B_mid.count 2 := by
      clear * - hBmid_c12 hBmid_s12 hs1_eq hd_ge hs1 hC1_card; omega
    have hsubB : (1 ::ₘ 2 ::ₘ 2 ::ₘ ({2} : Multiset ℕ)) ≤ B_mid := by
      rw [Multiset.le_iff_count]; intro x
      by_cases hx1 : x = 1
      · subst hx1
        have hc : (1 ::ₘ 2 ::ₘ 2 ::ₘ ({2} : Multiset ℕ)).count 1 = 1 := by decide
        clear * - hc hBmid_c1; omega
      · by_cases hx2 : x = 2
        · subst hx2
          have hc : (1 ::ₘ 2 ::ₘ 2 ::ₘ ({2} : Multiset ℕ)).count 2 = 3 := by decide
          clear * - hc hBmid_c2_3; omega
        · simp [hx1, hx2]
    rcases split_sub_with_one hsubB (by
        have h1 : (1 ::ₘ 2 ::ₘ 2 ::ₘ ({2} : Multiset ℕ)).count 1 = 1 := by decide
        clear * - h1 hBmid_c1; omega) with ⟨b_rem', hB_sp, _⟩
    have hbrem_sum : (1 ::ₘ b_rem').sum = d₁ - 6 := by
      have := congrArg Multiset.sum hB_sp
      simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_singleton] at this ⊢
      clear * - this hBmid_sum; omega
    have hbrem_card : b_rem'.card + 4 = B₁'.card + 1 := by
      have := congrArg Multiset.card hB_sp; simp [B_mid] at this; clear * - this; omega
    have hbrem_pos : ∀ x ∈ 1 ::ₘ b_rem', 0 < x := fun x hx => by
      rcases Multiset.mem_cons.mp hx with rfl | h
      · exact Nat.one_pos
      · exact hBmid_pos x (hB_sp ▸ Multiset.mem_add.mpr (Or.inr h))
    have hgcd1 : ((1 ::ₘ b_rem') + ((v₁ - 1) ::ₘ C_er)).gcd = 1 :=
      multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 _)))
    have hT_rem : HasMultiTree (d₁ - 6) (1 ::ₘ b_rem') ((v₁ - 1) ::ₘ C_er) :=
      universal_multiTree ((1 ::ₘ b_rem').card + ((v₁ - 1) ::ₘ C_er).card) rfl (by simp) (by simp)
        hbrem_pos
        (fun y hy => by
          rcases Multiset.mem_cons.mp hy with rfl | h
          · clear * - hv1; omega
          · exact hC_pos y (Multiset.mem_of_mem_erase h))
        hbrem_sum (by simp only [Multiset.sum_cons]; clear * - hv1 hCer_sum hC_sum; omega)
        (by rw [hgcd1, one_mul]; simp; clear * - hbrem_card hCer_card hd_ge hBmid_c1 hBmid_c2_3 hBmid_s12; omega)
    have hk2 : (1 ::ₘ b_rem').card + ((v₁ - 1) ::ₘ C_er).card - 1 = B₁'.card + C₁''.card + 1 - 4 := by
      simp; clear * - hbrem_card hCer_card; omega
    have hg := glue_faceAtGen_multiTree_keep_black (k₂ := B₁'.card + C₁''.card + 1 - 4) hk2 G6_33_at_w1 hT_rem
    have hres := hasFaceAtGen_cast (show 6 + (d₁ - 6) = d₁ by clear * - hBmid_c1 hBmid_c2_3 hBmid_s12; omega) hg
    have hf_add : 4 + (B₁'.card + C₁''.card + 1 - 4) = B₁'.card + C₁''.card + 1 := by
      clear * - hbrem_card hC1_card; omega
    have hfx : (4 + (B₁'.card + C₁''.card + 1 - 4)) ::ₘ (({2} : Multiset ℕ) +
        Multiset.replicate (d₁ - 6 - (B₁'.card + C₁''.card + 1 - 4)) 1) =
        (B₁'.card + C₁''.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1 := by
      rw [hf_add, show d₁ - 6 - (B₁'.card + C₁''.card + 1 - 4) = s₁ - 1 by
            clear * - hs1_eq hd_ge hs1 hbrem_card hC1_card; omega, Multiset.singleton_add]
    have hfy : (v₁ - 1) ::ₘ ((3 ::ₘ ({3} : Multiset ℕ)) + C_er) = (v₁ - 1) ::ₘ 3 ::ₘ C₁'' := by
      rw [hC1_sp]; simp only [← Multiset.singleton_add]; abel
    have hfz : (1 + 1) ::ₘ ((2 ::ₘ 2 ::ₘ ({1} : Multiset ℕ)) + b_rem') = B_mid := by
      rw [hB_sp]; simp only [← Multiset.singleton_add]; abel
    rw [hfx, hfy, hfz, hf_add] at hres; exact hres

/-- Subcase 1b helper: `w₁ = 1, v₁ ≥ 2, ∀ x ∈ B₁', x ≤ 2` -> build black corner `(f₁ - 1, v₁ - 1)`
    on `(d₁, 1 ::ₘ B₁', (v₁ - 1) ::ₘ 3 ::ₘ C₁'')` and attach white leaf via `lift_opW_faceAtGen_edge`. -/
private lemma lift_other_y3_w1_all_le2 {d₁ v₁ s₁ : ℕ} {B₁' C₁'' : Multiset ℕ}
    (hv1 : 2 ≤ v₁) (hs1 : 1 ≤ s₁)
    (hB_pos : ∀ x ∈ B₁', 0 < x) (hB_le2 : ∀ x ∈ B₁', x ≤ 2)
    (hC_ge2 : ∀ y ∈ C₁'', 2 ≤ y)
    (hB_sum : 1 + B₁'.sum = d₁) (hC_sum : v₁ + 2 + C₁''.sum = d₁)
    (hs1_eq : d₁ - (B₁'.card + C₁''.card + 2) = s₁)
    (hd_ge : B₁'.card + C₁''.card + 3 ≤ d₁)
    (h1B : 1 ∈ B₁') :
    HasEdgeAt (d₁ + 1)
      ((B₁'.card + C₁''.card + 2) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1)
      (1 ::ₘ 1 ::ₘ B₁') (v₁ ::ₘ 3 ::ₘ C₁'') 1 v₁ := by
  let B_mid : Multiset ℕ := 1 ::ₘ B₁'
  have hBmid_pos : ∀ x ∈ B_mid, 0 < x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | h
    · exact Nat.one_pos
    · exact hB_pos x h
  have hBmid_le2 : ∀ x ∈ B_mid, x ≤ 2 := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | h
    · omega
    · exact hB_le2 x h
  have hBmid_sum : B_mid.sum = d₁ := by simp only [B_mid, Multiset.sum_cons]; exact hB_sum
  have hBmid_card : B_mid.card = B₁'.card + 1 := by simp only [B_mid, Multiset.card_cons]
  rcases multiset_12_card_sum hBmid_pos hBmid_le2 with ⟨hBmid_c12, hBmid_s12⟩
  rw [hBmid_card] at hBmid_c12; rw [hBmid_sum] at hBmid_s12
  have hBmid_c1 : 2 ≤ B_mid.count 1 := by
    have h1 := Multiset.count_pos.mpr h1B
    simp only [B_mid, Multiset.count_cons_self]; omega
  have hBmid_c2 : 2 ≤ B_mid.count 2 := by
    clear * - hBmid_c12 hBmid_s12 hs1_eq hd_ge hs1; omega
  have hC_pos : ∀ y ∈ C₁'', 0 < y := fun y hy => by have := hC_ge2 y hy; omega
  suffices hface : HasFaceAtGen d₁ (B₁'.card + C₁''.card + 1) (v₁ - 1)
      ((B₁'.card + C₁''.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1)
      ((v₁ - 1) ::ₘ 3 ::ₘ C₁'') B_mid by
    have hedge := lift_opW_faceAtGen_edge hface
    have hsw := hasEdgeAt_symm hedge
    rw [show B₁'.card + C₁''.card + 1 + 1 = B₁'.card + C₁''.card + 2 by omega,
        show v₁ - 1 + 1 = v₁ by omega] at hsw
    exact hsw
  by_cases hv5 : 5 ≤ v₁
  · exact lift_other_y3_w1_le2_hv5 hv5 hs1 hB_pos hC_pos hB_sum hC_sum hs1_eq hd_ge hBmid_c1 hBmid_c2
  · by_cases hv4 : v₁ = 4
    · subst hv4
      exact lift_other_y3_w1_le2_hv4 hs1 hB_pos hB_le2 hC_ge2 hB_sum hC_sum hs1_eq hd_ge
        hBmid_c1 hBmid_c12 hBmid_s12
    · exact lift_other_y3_w1_le2_hv23 hv1 (by omega) hs1 hB_pos hC_ge2 hB_sum hC_sum hs1_eq hd_ge
        hBmid_c1 hBmid_c2 hBmid_c12 hBmid_s12

/-- Case 1a (`w₁ = 1, 2 ≤ v₁, ∃ x ∈ B₁', 3 ≤ x`) of `multiTree_edgeAt_lift_other_p2_y3`. -/
private lemma lift_other_y3_w1_has3 {d₁ v₁ s₁ : ℕ} {B₁' C₁'' : Multiset ℕ}
    (hv1 : 2 ≤ v₁) (hs1 : 1 ≤ s₁)
    (hB_pos : ∀ x ∈ B₁', 0 < x) (hC_pos : ∀ y ∈ C₁'', 0 < y)
    (hB_sum : 1 + B₁'.sum = d₁) (hC_sum : v₁ + 2 + C₁''.sum = d₁)
    (hs1_eq : d₁ - (B₁'.card + C₁''.card + 2) = s₁)
    (hd_ge : B₁'.card + C₁''.card + 3 ≤ d₁)
    (h1B : 1 ∈ B₁') (hB3 : ∃ x ∈ B₁', 3 ≤ x) :
    HasEdgeAt (d₁ + 1)
      ((B₁'.card + C₁''.card + 2) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1)
      (1 ::ₘ 1 ::ₘ B₁') (v₁ ::ₘ 3 ::ₘ C₁'') 1 v₁ := by
  have hB1_ne : B₁' ≠ 0 := fun h0 => by rw [h0] at h1B; simp at h1B
  have hB1_card : 1 ≤ B₁'.card := Multiset.card_pos.mpr hB1_ne
  have hdig : HasMultiTreeDigonAt (d₁ - 1) (2 ::ₘ (v₁ - 1) ::ₘ C₁'') B₁' 2 := by
    have hg1 : ((2 ::ₘ (v₁ - 1) ::ₘ C₁'') + B₁').gcd = 1 :=
      multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inr h1B))
    apply universal_multiTree_digonAt (((v₁ - 1) ::ₘ C₁'').card + 1 + B₁'.card) rfl hB1_ne le_rfl
      (fun y hy => by
        rcases Multiset.mem_cons.mp hy with rfl | h
        · clear * - hv1; omega
        · exact hC_pos y h)
      hB_pos (by simp only [Multiset.sum_cons]; clear * - hv1 hC_sum; omega)
      (by clear * - hB_sum; omega) (by simp; clear * - hd_ge; omega)
      (by rw [hg1, one_mul]; simp; clear * - hd_ge; omega)
      (Or.inr (Or.inl hB3))
  rcases hdig with ⟨x₀, y₀p, z₀, g₀, u₀, hxyz₀, htr₀, _, hfx₀, hfy₀, hfz₀, hyu₀, hxu₀, _, _⟩
  have hxyz : x₀⁻¹ * z₀⁻¹ * y₀p⁻¹ = 1 := by
    calc x₀⁻¹ * z₀⁻¹ * y₀p⁻¹ = (y₀p * z₀ * x₀)⁻¹ := by group
      _ = (x₀⁻¹ * (x₀ * y₀p * z₀) * x₀)⁻¹ := by group
      _ = 1 := by rw [hxyz₀]; group
  have htr : Transitive x₀⁻¹ z₀⁻¹ y₀p⁻¹ := by
    have hsub : Subgroup.closure ({x₀, y₀p, z₀} : Set (Perm (Fin (d₁ - 1)))) ≤
        Subgroup.closure ({x₀⁻¹, z₀⁻¹, y₀p⁻¹} : Set (Perm (Fin (d₁ - 1)))) := by
      rw [Subgroup.closure_le]; intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({g⁻¹, z₀⁻¹, y₀p⁻¹} : Set _)))
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x₀⁻¹, z₀⁻¹, g⁻¹} : Set _)))
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x₀⁻¹, g⁻¹, y₀p⁻¹} : Set _)))
    intro i j; rcases htr₀ i j with ⟨g, hg, hij⟩; exact ⟨g, hsub hg, hij⟩
  let x := x₀⁻¹; let y := z₀⁻¹; let z := y₀p⁻¹
  set f0 := B₁'.card + C₁''.card + 1
  have hf0_ge2 : 2 ≤ f0 := by clear * - hB1_card; omega
  have hf0_eq : (2 ::ₘ (v₁ - 1) ::ₘ C₁'').card + B₁'.card - 1 = f0 := by
    simp only [Multiset.card_cons, f0]; omega
  have hs0_eq : d₁ - 1 - f0 = s₁ := by clear * - hs1_eq hd_ge; omega
  have hfx : fullCycleType x = f0 ::ₘ Multiset.replicate s₁ 1 := by
    rw [show x = x₀⁻¹ from rfl, fullCycleType_inv, hfx₀, hf0_eq, hs0_eq]
  have hfy : fullCycleType y = B₁' := by rw [show y = z₀⁻¹ from rfl, fullCycleType_inv, hfz₀]
  have hfz : fullCycleType z = 2 ::ₘ (v₁ - 1) ::ₘ C₁'' := by
    rw [show z = y₀p⁻¹ from rfl, fullCycleType_inv, hfy₀]
  have hzu : oL z u₀ = 2 := by rw [show z = y₀p⁻¹ from rfl, oL_inv, hyu₀]
  have hxu : oL x (y u₀) = 1 := by
    have h1 : x (y u₀) = z⁻¹ u₀ := by
      have hxy : x * y = z⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
      rw [← hxy, Perm.mul_apply]
    have h2 : z⁻¹ u₀ = y₀p u₀ := inv_inv y₀p ▸ rfl
    have hsc : x.SameCycle (y u₀) (x (y u₀)) := ⟨1, by simp⟩
    rw [oL_of_sameCycle hsc, h1, h2, show x = x₀⁻¹ from rfl, oL_inv, hxu₀]
  have hfz_cons : fullCycleType z = oL z u₀ ::ₘ (v₁ - 1) ::ₘ C₁'' := by rw [hfz, hzu]
  rcases exists_other_elem_of_fullCycleType z u₀ hfz_cons with ⟨a0, hna0, ha0⟩
  have hfx₀' : fullCycleType x₀ = f0 ::ₘ Multiset.replicate s₁ 1 := by rw [hfx₀, hf0_eq, hs0_eq]
  have hny0 : ¬ y₀p.SameCycle a0 u₀ := fun h => hna0 (((sameCycle_inv_iff y₀p a0 u₀).mpr h).symm)
  rcases exists_large_face_corner_of_multiTree hxyz₀ htr₀ hfx₀' hf0_ge2 a0 ⟨u₀, hny0⟩ with
    ⟨a, hza_sc0, hxa_f0⟩
  have hza_sc : z.SameCycle a0 a := (sameCycle_inv_iff y₀p a0 a).mpr hza_sc0
  have hza : oL z a = v₁ - 1 := by rw [← oL_of_sameCycle hza_sc, ha0]
  have hna_u : ¬ z.SameCycle u₀ a := fun h => hna0 (h.trans hza_sc.symm)
  have hxa_f0' : oL x (y a) = f0 := by
    have h1 : x (y a) = z⁻¹ a := by
      have hxy : x * y = z⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
      rw [← hxy, Perm.mul_apply]
    have h2 : z⁻¹ a = y₀p a := inv_inv y₀p ▸ rfl
    have hsc : x.SameCycle (y a) (x (y a)) := ⟨1, by simp⟩
    rw [oL_of_sameCycle hsc, h1, h2, show x = x₀⁻¹ from rfl, oL_inv, hxa_f0]
  rcases lift_opB hxyz htr u₀ with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, _, _, hz_ne, _⟩
  let x1 := ext0 x * swap (y u₀).succ (0 : Fin ((d₁ - 1) + 1))
  let y1 := ext0 y
  let z1 := swap u₀.succ (0 : Fin ((d₁ - 1) + 1)) * ext0 z
  have hfx1' : fullCycleType x1 = f0 ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1 := by
    rw [hxu, hfx] at hfx1
    have hrep : Multiset.replicate s₁ 1 = 1 ::ₘ Multiset.replicate (s₁ - 1) 1 := by
      conv_lhs => rw [show s₁ = (s₁ - 1) + 1 by clear * - hs1; omega]
      rw [Multiset.replicate_succ]
    have h2 : fullCycleType x1 + {1} = (f0 ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1) + {1} := by
      rw [hfx1, show (1 : ℕ) + 1 = 2 from rfl, hrep]
      simp only [← Multiset.singleton_add]; ac_rfl
    exact add_right_cancel h2
  have hfy1' : fullCycleType y1 = 1 ::ₘ B₁' := by
    rw [hfy1, hfy]; simp only [← Multiset.singleton_add]; abel
  have hfz1' : fullCycleType z1 = 3 ::ₘ (v₁ - 1) ::ₘ C₁'' := by
    rw [hzu, hfz] at hfz1
    have h2 : fullCycleType z1 + {2} = (3 ::ₘ (v₁ - 1) ::ₘ C₁'') + {2} := by
      rw [hfz1, show (2 : ℕ) + 1 = 3 from rfl]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hz1_a : oL z1 a.succ = v₁ - 1 := by rw [(hz_ne a hna_u).1, hza]
  have hx1_a : oL x1 (y1 a.succ) = f0 := by
    have hya' : y1 a.succ = (y a).succ := by simp [y1, ext0_succ]
    rw [hya']
    have hne1 : ¬ (ext0 x).SameCycle (y u₀).succ (y a).succ := fun hsc => by
      have heq := oL_of_sameCycle ((ext0_sameCycle_succ x (y u₀) (y a)).mp hsc)
      clear * - heq hxu hxa_f0' hf0_ge2; omega
    have hne2 : ¬ (ext0 x).SameCycle 0 (y a).succ := fun hsc =>
      ext0_not_sameCycle_zero x (y a) hsc.symm
    rw [show x1 = ext0 x * swap (y u₀).succ 0 from rfl,
      oL_mul_swap_other (ext0 x) hne1 hne2, ext0_oL_succ, hxa_f0']
  rcases lift_opB hxyz1 htr1 a.succ with ⟨hxyz2, htr2, hfx2, hfy2, hfz2, hy20, hz20, _, _, _⟩
  let x2 := ext0 x1 * swap (y1 a.succ).succ (0 : Fin ((d₁ - 1) + 1 + 1))
  let y2 := ext0 y1
  let z2 := swap a.succ.succ (0 : Fin ((d₁ - 1) + 1 + 1)) * ext0 z1
  have hfx2' : fullCycleType x2 = (B₁'.card + C₁''.card + 2) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1 := by
    rw [hx1_a, hfx1'] at hfx2
    have h2 : fullCycleType x2 + {f0} =
        ((f0 + 1) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1) + {f0} := by
      rw [hfx2]; simp only [← Multiset.singleton_add]; abel
    have h3 := add_right_cancel h2
    rwa [show f0 + 1 = B₁'.card + C₁''.card + 2 by omega] at h3
  have hfy2' : fullCycleType y2 = 1 ::ₘ 1 ::ₘ B₁' := by
    rw [hfy2, hfy1']; simp only [← Multiset.singleton_add]; abel
  have hfz2' : fullCycleType z2 = v₁ ::ₘ 3 ::ₘ C₁'' := by
    rw [hz1_a, hfz1'] at hfz2
    have h2 : fullCycleType z2 + {v₁ - 1} = (v₁ ::ₘ 3 ::ₘ C₁'') + {v₁ - 1} := by
      rw [hfz2, show v₁ - 1 + 1 = v₁ by clear * - hv1; omega]
      simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hres : HasEdgeAt ((d₁ - 1) + 1 + 1)
      ((B₁'.card + C₁''.card + 2) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1)
      (1 ::ₘ 1 ::ₘ B₁') (v₁ ::ₘ 3 ::ₘ C₁'') 1 v₁ :=
    ⟨x2, y2, z2, 0, hxyz2, htr2, hfx2', hfy2', hfz2', hy20,
      by rw [hz20, hz1_a]; clear * - hv1; omega⟩
  exact hasEdgeAt_cast (by clear * - hd_ge; omega) hres

/-- Case 2 (`v₁ = 1, 2 ≤ w₁`) of `multiTree_edgeAt_lift_other_p2_y3`. -/
private lemma lift_other_y3_v1_eq1 {d₁ w₁ s₁ : ℕ} {B₁' C₁'' : Multiset ℕ}
    (hw1 : 2 ≤ w₁) (hs1 : 1 ≤ s₁)
    (hB_pos : ∀ x ∈ B₁', 0 < x) (hC_ge2 : ∀ y ∈ C₁'', 2 ≤ y)
    (hB_sum : w₁ + B₁'.sum = d₁) (hC_sum : 1 + 2 + C₁''.sum = d₁)
    (hs1_eq : d₁ - (B₁'.card + C₁''.card + 2) = s₁)
    (hd_ge : B₁'.card + C₁''.card + 3 ≤ d₁)
    (h1B : 1 ∈ B₁') :
    HasEdgeAt (d₁ + 1)
      ((B₁'.card + C₁''.card + 2) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1)
      (w₁ ::ₘ 1 ::ₘ B₁') (1 ::ₘ 3 ::ₘ C₁'') w₁ 1 := by
  have hB1_ne : B₁' ≠ 0 := fun h0 => by rw [h0] at h1B; simp at h1B
  have hB1_card : 1 ≤ B₁'.card := Multiset.card_pos.mpr hB1_ne
  have hC_pos : ∀ y ∈ C₁'', 0 < y := fun y hy => by have := hC_ge2 y hy; omega
  by_cases hcond : (∃ x ∈ (w₁ - 1) ::ₘ B₁', 3 ≤ x) ∨ 3 ∈ C₁''
  · have hface := multiTree_lift_p2_at_w (d₁ := d₁ - 1) (w₁ := w₁ - 1) (y₀ := 2) (B₁' := B₁') (C₁' := C₁'')
      (by omega) le_rfl hB1_ne hB_pos hC_ge2 (by omega) (by omega) (by omega)
      (Multiset.mem_cons_of_mem h1B)
      (by
        rcases hcond with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨rfl, h⟩))
    have hedge := lift_opW_faceAtGen_edge hface
    have hres := hasEdgeAt_cast (show d₁ - 1 + 1 + 1 = d₁ + 1 by clear * - hd_ge; omega) hedge
    have h1 : B₁'.card + C₁''.card + 1 + 1 = B₁'.card + C₁''.card + 2 := by omega
    have h2 : d₁ - 1 - (B₁'.card + C₁''.card + 1) - 1 = s₁ - 1 := by
      clear * - hs1_eq hd_ge hs1; omega
    have h3 : w₁ - 1 + 1 = w₁ := by clear * - hw1; omega
    rw [h1, h2, h3] at hres; exact hres
  · push Not at hcond
    let B_mid : Multiset ℕ := (w₁ - 1) ::ₘ 1 ::ₘ B₁'
    have hw_le2 : w₁ - 1 ≤ 2 := by have := hcond.1 (w₁ - 1) (Multiset.mem_cons_self _ _); omega
    have hBmid_pos : ∀ x ∈ B_mid, 0 < x := fun x hx => by
      rcases Multiset.mem_cons.mp hx with rfl | h1
      · clear * - hw1; omega
      · rcases Multiset.mem_cons.mp h1 with rfl | h2
        · exact Nat.one_pos
        · exact hB_pos x h2
    have hBmid_le2 : ∀ x ∈ B_mid, x ≤ 2 := fun x hx => by
      rcases Multiset.mem_cons.mp hx with rfl | h1
      · exact hw_le2
      · rcases Multiset.mem_cons.mp h1 with rfl | h2
        · omega
        · have := hcond.1 x (Multiset.mem_cons_of_mem h2); omega
    have hBmid_sum : B_mid.sum = d₁ := by simp only [B_mid, Multiset.sum_cons]; omega
    have hBmid_card : B_mid.card = B₁'.card + 2 := by simp only [B_mid, Multiset.card_cons]
    rcases multiset_12_card_sum hBmid_pos hBmid_le2 with ⟨hBmid_c12, hBmid_s12⟩
    have hBmid_c1 : 2 ≤ B_mid.count 1 := by
      have h1 := Multiset.count_pos.mpr h1B
      have h2 : B_mid.count 1 = ((w₁ - 1) ::ₘ B₁').count 1 + 1 := by
        have : B_mid = 1 ::ₘ ((w₁ - 1) ::ₘ B₁') := by simp only [B_mid, ← Multiset.singleton_add]; abel
        rw [this, Multiset.count_cons_self]
      have h3 : B₁'.count 1 ≤ ((w₁ - 1) ::ₘ B₁').count 1 := by
        rw [Multiset.count_cons]; split_ifs <;> omega
      omega
    have hC1_card : 1 ≤ C₁''.card := by
      by_contra h0
      have hem : C₁'' = 0 := Multiset.card_eq_zero.mp (by omega)
      rw [hem, Multiset.sum_zero] at hC_sum; clear * - hC_sum hd_ge hB1_card; omega
    have hBmid_c2 : 2 ≤ B_mid.count 2 := by
      clear * - hBmid_c12 hBmid_s12 hBmid_card hBmid_sum hs1_eq hd_ge hs1 hC1_card; omega
    have he2_C1 : 1 ≤ e2 C₁'' := by
      have h1 := e2_add_two_card hC_pos
      have h1nc : C₁''.count 1 = 0 := Multiset.count_eq_zero.mpr (fun hm => by have := hC_ge2 1 hm; omega)
      rw [h1nc] at h1
      clear * - h1 hC_sum hs1_eq hd_ge hs1 hBmid_c1 hBmid_c12 hBmid_s12 hBmid_card hBmid_sum; omega
    rcases exists_ge3_of_e2_pos he2_C1 with ⟨y₀, hy0_in, hy0_3⟩
    have hy0_4 : 4 ≤ y₀ := by
      have hne3 : y₀ ≠ 3 := fun h => hcond.2 (h ▸ hy0_in)
      omega
    have hsubB : (1 ::ₘ ({2} : Multiset ℕ)) ≤ B_mid := by
      rw [Multiset.le_iff_count]; intro x; simp only [Multiset.count_cons, Multiset.count_singleton]
      split_ifs <;> (try subst_vars) <;> (clear * - hBmid_c1 hBmid_c2; omega)
    rcases split_sub_with_one hsubB (by simp; clear * - hBmid_c1; omega) with ⟨b_rem, hB_sp, h1_brem⟩
    have h2_brem : 2 ∈ b_rem := by
      have hc := congrArg (Multiset.count 2) hB_sp
      simp at hc
      exact Multiset.count_pos.mp (by clear * - hc hBmid_c2; omega)
    have hwm1_in : w₁ - 1 ∈ b_rem := by
      rcases (show w₁ - 1 = 1 ∨ w₁ - 1 = 2 by clear * - hw1 hw_le2; omega) with h | h <;> rw [h]
      · exact h1_brem
      · exact h2_brem
    let b_er := b_rem.erase (w₁ - 1)
    have hbrem_sp : b_rem = (w₁ - 1) ::ₘ b_er := (Multiset.cons_erase hwm1_in).symm
    let C_er := C₁''.erase y₀
    have hC1_sp : C₁'' = y₀ ::ₘ C_er := (Multiset.cons_erase hy0_in).symm
    have hCer_sum : C_er.sum + y₀ = C₁''.sum := by
      have := congrArg Multiset.sum hC1_sp; rw [Multiset.sum_cons] at this; omega
    have hCer_card : C_er.card + 1 = C₁''.card := by
      have := congrArg Multiset.card hC1_sp; rw [Multiset.card_cons] at this; omega
    have hbrem_sum : b_rem.sum = d₁ - 3 := by
      have := congrArg Multiset.sum hB_sp; simp at this; clear * - this hBmid_sum; omega
    have hbrem_card : b_rem.card + 2 = B₁'.card + 2 := by
      have := congrArg Multiset.card hB_sp; simp at this; clear * - this hBmid_card; omega
    have hbrem_pos : ∀ x ∈ b_rem, 0 < x := fun x hx =>
      hBmid_pos x (hB_sp ▸ Multiset.mem_add.mpr (Or.inr hx))
    have hgcd1 : (((y₀ - 3) ::ₘ 3 ::ₘ C_er) + ((w₁ - 1) ::ₘ b_er)).gcd = 1 :=
      multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inr (hbrem_sp ▸ h1_brem)))
    have hT2 : HasMultiTree (d₁ - 3) ((y₀ - 3) ::ₘ 3 ::ₘ C_er) ((w₁ - 1) ::ₘ b_er) :=
      universal_multiTree (((y₀ - 3) ::ₘ 3 ::ₘ C_er).card + ((w₁ - 1) ::ₘ b_er).card) rfl (by simp) (by simp)
        (fun y hy => by
          rcases Multiset.mem_cons.mp hy with rfl | h1
          · clear * - hy0_4; omega
          · rcases Multiset.mem_cons.mp h1 with rfl | h2
            · omega
            · exact hC_pos y (Multiset.mem_of_mem_erase h2))
        (fun x hx => hbrem_pos x (hbrem_sp ▸ hx))
        (by simp only [Multiset.sum_cons]; clear * - hy0_4 hCer_sum hC_sum; omega)
        (by rw [← hbrem_sp]; exact hbrem_sum)
        (by rw [hgcd1, one_mul, ← hbrem_sp]; simp; clear * - hbrem_card hCer_card hd_ge; omega)
    have hk2 : ((y₀ - 3) ::ₘ 3 ::ₘ C_er).card + ((w₁ - 1) ::ₘ b_er).card - 1 = B₁'.card + C₁''.card := by
      rw [← hbrem_sp]; simp; clear * - hbrem_card hCer_card; omega
    have hg := glue_faceAtGen_multiTree_keep_black (k₂ := B₁'.card + C₁''.card) hk2 base_M3_black hT2
    have hface := hasFaceAtGen_cast (show 3 + (d₁ - 3) = d₁ by clear * - hd_ge; omega) hg
    have hfx : (1 + (B₁'.card + C₁''.card)) ::ₘ (({2} : Multiset ℕ) +
        Multiset.replicate (d₁ - 3 - (B₁'.card + C₁''.card)) 1) =
        (B₁'.card + C₁''.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1 := by
      rw [show 1 + (B₁'.card + C₁''.card) = B₁'.card + C₁''.card + 1 by clear * -; omega,
          show d₁ - 3 - (B₁'.card + C₁''.card) = s₁ - 1 by clear * - hs1_eq hd_ge hs1; omega,
          Multiset.singleton_add]
    have hfy : (w₁ - 1) ::ₘ ((2 ::ₘ ({1} : Multiset ℕ)) + b_er) = (w₁ - 1) ::ₘ 1 ::ₘ B₁' := by
      change (w₁ - 1) ::ₘ ((2 ::ₘ ({1} : Multiset ℕ)) + b_er) = B_mid
      rw [hB_sp, hbrem_sp]; simp only [← Multiset.singleton_add]; abel
    have hfz : (3 + (y₀ - 3)) ::ₘ (0 + (3 ::ₘ C_er)) = 3 ::ₘ C₁'' := by
      rw [zero_add, show 3 + (y₀ - 3) = y₀ by clear * - hy0_4; omega, hC1_sp]
      simp only [← Multiset.singleton_add]; abel
    rw [hfx, hfy, hfz, show 1 + (B₁'.card + C₁''.card) = B₁'.card + C₁''.card + 1 by clear * -; omega] at hface
    have hedge := lift_opW_faceAtGen_edge hface
    rw [show B₁'.card + C₁''.card + 1 + 1 = B₁'.card + C₁''.card + 2 by clear * -; omega,
        show w₁ - 1 + 1 = w₁ by clear * - hw1; omega] at hedge
    exact hedge

/-- Case 4 (`3 ≤ w₁, 2 ≤ v₁, s₁ = 1`) of `multiTree_edgeAt_lift_other_p2_y3`. -/
private lemma lift_other_y3_w_ge3 {d₁ w₁ v₁ : ℕ} {B₁' C₁'' : Multiset ℕ}
    (hw3 : 3 ≤ w₁) (hv2 : 2 ≤ v₁)
    (hB_pos : ∀ x ∈ B₁', 0 < x) (hC_pos : ∀ y ∈ C₁'', 0 < y)
    (hB_sum : w₁ + B₁'.sum = d₁) (hC_sum : v₁ + 2 + C₁''.sum = d₁)
    (hs1_eq : d₁ - (B₁'.card + C₁''.card + 2) = 1)
    (hd_ge : B₁'.card + C₁''.card + 3 ≤ d₁)
    (h1B : 1 ∈ B₁') :
    HasEdgeAt (d₁ + 1)
      ((B₁'.card + C₁''.card + 2) ::ₘ 2 ::ₘ Multiset.replicate 0 1)
      (w₁ ::ₘ 1 ::ₘ B₁') (v₁ ::ₘ 3 ::ₘ C₁'') w₁ v₁ := by
  have hB1_card : 1 ≤ B₁'.card := Multiset.card_pos.mpr (fun h0 => by rw [h0] at h1B; simp at h1B)
  by_cases hsmall : B₁'.card + C₁''.card = 1
  · have hC0 : C₁'' = 0 := Multiset.card_eq_zero.mp (by omega)
    have hB1_eq : B₁' = {1} := by
      have h1 := Multiset.cons_erase h1B
      have hca := congrArg Multiset.card h1
      rw [Multiset.card_cons] at hca
      have her0 : B₁'.erase 1 = 0 := Multiset.card_eq_zero.mp (by omega)
      rw [← h1, her0]; rfl
    subst hC0; subst hB1_eq
    simp only [Multiset.card_singleton, Multiset.card_zero, Multiset.sum_singleton,
      Multiset.sum_zero, Multiset.replicate_zero] at hB_sum hC_sum hs1_eq hd_ge ⊢
    have hd4 : d₁ = 4 := by omega
    have hw_eq : w₁ = 3 := by omega
    have hv_eq : v₁ = 2 := by omega
    subst hd4; subst hw_eq; subst hv_eq
    rcases base_p2_12 with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
    have hmt2 : HasMultiTreeEdgeAt 2 (1 ::ₘ ({1} : Multiset ℕ)) (2 ::ₘ (0 : Multiset ℕ)) 1 2 :=
      ⟨x, y, z, u, hxyz, htr, by simpa using hfx, hfy, by simpa using hfz, hyu, hzu⟩
    have hg := glue_faceAtGen_multiTreeEdgeAt (k₂ := 2) (by decide) (by omega) (by decide) base_M3 hmt2
    simpa [Multiset.singleton_add] using hg
  · have hT2 : HasMultiTreeEdgeAt (d₁ - 2) ((w₁ - 2) ::ₘ B₁') (v₁ ::ₘ C₁'') (w₁ - 2) v₁ :=
      universal_multiTree_edgeAt (d₁ - 2) (by clear * - hB1_card hsmall; omega)
        (by clear * - hw3; omega) (by clear * - hv2; omega) (by clear * - hw3 hv2; omega)
        hB_pos hC_pos (by clear * - hw3 hB_sum; omega) (by clear * - hC_sum; omega)
        (by clear * - hd_ge; omega) (Or.inl h1B)
    have hg := glue_faceAtGen_multiTreeEdgeAt (k₂ := B₁'.card + C₁''.card + 1)
      (by simp; omega) (by clear * - hB1_card; omega) (by simp; clear * - hB1_card; omega) base_M3 hT2
    have hres := hasEdgeAt_cast (show 3 + (d₁ - 2) = d₁ + 1 by clear * - hd_ge; omega) hg
    have hfx : (1 + (B₁'.card + C₁''.card + 1)) ::ₘ (({2} : Multiset ℕ) +
        Multiset.replicate (d₁ - 2 - (B₁'.card + C₁''.card + 1)) 1) =
        (B₁'.card + C₁''.card + 2) ::ₘ 2 ::ₘ Multiset.replicate 0 1 := by
      rw [show 1 + (B₁'.card + C₁''.card + 1) = B₁'.card + C₁''.card + 2 by omega,
          show d₁ - 2 - (B₁'.card + C₁''.card + 1) = 0 by clear * - hs1_eq hd_ge; omega,
          Multiset.singleton_add]
    have hfy : (2 + (w₁ - 2)) ::ₘ (({1} : Multiset ℕ) + B₁') = w₁ ::ₘ 1 ::ₘ B₁' := by
      rw [show 2 + (w₁ - 2) = w₁ by clear * - hw3; omega, Multiset.singleton_add]
    have hfz : v₁ ::ₘ (({3} : Multiset ℕ) + C₁'') = v₁ ::ₘ 3 ::ₘ C₁'' := by
      rw [Multiset.singleton_add]
    rw [hfx, hfy, hfz, show 2 + (w₁ - 2) = w₁ by clear * - hw3; omega] at hres; exact hres

/-- Case 5 (`w₁ = 2, 2 ≤ v₁, 1 ≤ s₁, ∃ x₀ ∈ B₁', 3 ≤ x₀`) of `multiTree_edgeAt_lift_other_p2_y3`. -/
private lemma lift_other_y3_w2_has3 {d₁ v₁ s₁ : ℕ} {B₁' C₁'' : Multiset ℕ}
    (hv2 : 2 ≤ v₁) (hs1 : 1 ≤ s₁)
    (hB_pos : ∀ x ∈ B₁', 0 < x) (hC_pos : ∀ y ∈ C₁'', 0 < y)
    (hB_sum : 2 + B₁'.sum = d₁) (hC_sum : v₁ + 2 + C₁''.sum = d₁)
    (hs1_eq : d₁ - (B₁'.card + C₁''.card + 2) = s₁)
    (hd_ge : B₁'.card + C₁''.card + 3 ≤ d₁)
    (h1B : 1 ∈ B₁') (hB3 : ∃ x₀ ∈ B₁', 3 ≤ x₀) :
    HasEdgeAt (d₁ + 1)
      ((B₁'.card + C₁''.card + 2) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1)
      (2 ::ₘ 1 ::ₘ B₁') (v₁ ::ₘ 3 ::ₘ C₁'') 2 v₁ := by
  rcases hB3 with ⟨x₀, hx0_in, hx0_3⟩
  let B₁'' := B₁'.erase x₀
  have hB1_sp : B₁' = x₀ ::ₘ B₁'' := (Multiset.cons_erase hx0_in).symm
  have h1_B1'' : 1 ∈ B₁'' := (Multiset.mem_erase_of_ne (by omega)).mpr h1B
  have hB1''_pos : 1 ≤ B₁''.card := Multiset.card_pos.mpr (fun h0 => by rw [h0] at h1_B1''; simp at h1_B1'')
  have hB1_card_eq : B₁'.card = B₁''.card + 1 := by
    have hc := congrArg Multiset.card hB1_sp; rw [Multiset.card_cons] at hc; omega
  have hB1_sum_eq : B₁'.sum = x₀ + B₁''.sum := by
    have hs := congrArg Multiset.sum hB1_sp; rw [Multiset.sum_cons] at hs; omega
  have hT2 : HasMultiTreeEdgeAt (d₁ - 2) (2 ::ₘ (x₀ - 2) ::ₘ B₁'') (v₁ ::ₘ C₁'') 2 v₁ :=
    universal_multiTree_edgeAt (d₁ - 2) (by simp; clear * - hB1''_pos; omega)
      (by omega) (by clear * - hv2; omega) (by clear * - hv2; omega)
      (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | h
        · clear * - hx0_3; omega
        · exact hB_pos x (Multiset.mem_of_mem_erase h))
      hC_pos (by simp only [Multiset.sum_cons]; clear * - hx0_3 hB1_sum_eq hB_sum; omega)
      (by clear * - hC_sum; omega)
      (by simp; clear * - hB1_card_eq hd_ge; omega)
      (Or.inl (Multiset.mem_cons_of_mem h1_B1''))
  have hg := glue_faceAtGen_multiTreeEdgeAt_other (k₂ := B₁'.card + C₁''.card + 1)
    (by simp; clear * - hB1_card_eq; omega) (by clear * - hB1_card_eq hB1''_pos; omega) base_M3 hT2
  have hres := hasEdgeAt_cast (show 3 + (d₁ - 2) = d₁ + 1 by clear * - hd_ge; omega) hg
  have hfx : (1 + (B₁'.card + C₁''.card + 1)) ::ₘ (({2} : Multiset ℕ) +
      Multiset.replicate (d₁ - 2 - (B₁'.card + C₁''.card + 1)) 1) =
      (B₁'.card + C₁''.card + 2) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1 := by
    rw [show 1 + (B₁'.card + C₁''.card + 1) = B₁'.card + C₁''.card + 2 by omega,
        show d₁ - 2 - (B₁'.card + C₁''.card + 1) = s₁ - 1 by clear * - hs1_eq hd_ge hs1; omega,
        Multiset.singleton_add]
  have hfy : 2 ::ₘ (2 + (x₀ - 2)) ::ₘ (({1} : Multiset ℕ) + B₁'') = 2 ::ₘ 1 ::ₘ B₁' := by
    rw [show 2 + (x₀ - 2) = x₀ by clear * - hx0_3; omega, hB1_sp]
    simp only [← Multiset.singleton_add]; abel
  have hfz : v₁ ::ₘ (({3} : Multiset ℕ) + C₁'') = v₁ ::ₘ 3 ::ₘ C₁'' := by
    rw [Multiset.singleton_add]
  rw [hfx, hfy, hfz] at hres; exact hres

/-- Case 6a (`w₁ = 2, 4 ≤ v₁, 1 ≤ s₁`) of `multiTree_edgeAt_lift_other_p2_y3`. -/
private lemma lift_other_y3_w2_le2_v_ge4 {d₁ v₁ s₁ : ℕ} {B₁' C₁'' : Multiset ℕ}
    (hv4 : 4 ≤ v₁) (hs1 : 1 ≤ s₁)
    (hB_pos : ∀ x ∈ B₁', 0 < x) (hC_pos : ∀ y ∈ C₁'', 0 < y)
    (hB_sum : 2 + B₁'.sum = d₁) (hC_sum : v₁ + 2 + C₁''.sum = d₁)
    (hs1_eq : d₁ - (B₁'.card + C₁''.card + 2) = s₁)
    (hd_ge : B₁'.card + C₁''.card + 3 ≤ d₁)
    (h1B : 1 ∈ B₁') :
    HasEdgeAt (d₁ + 1)
      ((B₁'.card + C₁''.card + 2) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1)
      (2 ::ₘ 1 ::ₘ B₁') (v₁ ::ₘ 3 ::ₘ C₁'') 2 v₁ := by
  have hB1_ne : B₁' ≠ 0 := fun h0 => by rw [h0] at h1B; simp at h1B
  have hgcd1 : (((v₁ - 3) ::ₘ 3 ::ₘ C₁'') + B₁').gcd = 1 :=
    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inr h1B))
  have hT2 : HasMultiTree (d₁ - 2) ((v₁ - 3) ::ₘ 3 ::ₘ C₁'') B₁' :=
    universal_multiTree (((v₁ - 3) ::ₘ 3 ::ₘ C₁'').card + B₁'.card) rfl (by simp) hB1_ne
      (fun y hy => by
        rcases Multiset.mem_cons.mp hy with rfl | h1
        · clear * - hv4; omega
        · rcases Multiset.mem_cons.mp h1 with rfl | h2
          · omega
          · exact hC_pos y h2)
      hB_pos (by simp only [Multiset.sum_cons]; clear * - hv4 hC_sum; omega)
      (by clear * - hB_sum; omega)
      (by rw [hgcd1, one_mul]; simp; clear * - hd_ge; omega)
  have hg := base_M3_black_glue_edge2 (k₂ := B₁'.card + C₁''.card + 1) (by simp; omega) hT2
  have hres := hasEdgeAt_cast (show 3 + (d₁ - 2) = d₁ + 1 by clear * - hd_ge; omega) hg
  rw [show 1 + (B₁'.card + C₁''.card + 1) = B₁'.card + C₁''.card + 2 by omega,
      show d₁ - 2 - (B₁'.card + C₁''.card + 1) = s₁ - 1 by clear * - hs1_eq hd_ge hs1; omega,
      show 3 + (v₁ - 3) = v₁ by clear * - hv4; omega] at hres
  exact hres

/-- Case 6b (`w₁ = 2, v₁ = 3, s₁ = 1, ∀ x ∈ B₁', x ≤ 2`) of `multiTree_edgeAt_lift_other_p2_y3`. -/
private lemma lift_other_y3_w2_le2_v3 {d₁ : ℕ} {B₁' C₁'' : Multiset ℕ}
    (hB_pos : ∀ x ∈ B₁', 0 < x) (hB_le2 : ∀ x ∈ B₁', x ≤ 2)
    (hC_ge2 : ∀ y ∈ C₁'', 2 ≤ y)
    (hB_sum : 2 + B₁'.sum = d₁) (hC_sum : 3 + 2 + C₁''.sum = d₁)
    (hs1_eq : d₁ - (B₁'.card + C₁''.card + 2) = 1)
    (hd_ge : B₁'.card + C₁''.card + 3 ≤ d₁)
    (h1B : 1 ∈ B₁') :
    HasEdgeAt (d₁ + 1)
      ((B₁'.card + C₁''.card + 2) ::ₘ 2 ::ₘ Multiset.replicate 0 1)
      (2 ::ₘ 1 ::ₘ B₁') (3 ::ₘ 3 ::ₘ C₁'') 2 3 := by
  let B_out : Multiset ℕ := 2 ::ₘ 1 ::ₘ B₁'
  have hC_pos : ∀ y ∈ C₁'', 0 < y := fun y hy => by have := hC_ge2 y hy; omega
  have hBout_pos : ∀ x ∈ B_out, 0 < x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | h1
    · omega
    · rcases Multiset.mem_cons.mp h1 with rfl | h2
      · exact Nat.one_pos
      · exact hB_pos x h2
  have hBout_le2 : ∀ x ∈ B_out, x ≤ 2 := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | h1
    · omega
    · rcases Multiset.mem_cons.mp h1 with rfl | h2
      · omega
      · exact hB_le2 x h2
  have hBout_sum : B_out.sum = d₁ + 1 := by simp only [B_out, Multiset.sum_cons]; omega
  have hBout_card : B_out.card = B₁'.card + 2 := by simp only [B_out, Multiset.card_cons]
  rcases multiset_12_card_sum hBout_pos hBout_le2 with ⟨hBout_c12, hBout_s12⟩
  have hBout_c1 : 2 ≤ B_out.count 1 := by
    have h1 := Multiset.count_pos.mpr h1B
    simp only [B_out, Multiset.count_cons]; split_ifs <;> omega
  have hBout_c2_eq : B_out.count 2 = C₁''.card + 2 := by
    clear * - hBout_c12 hBout_s12 hBout_card hBout_sum hs1_eq hd_ge; omega
  by_cases hC0 : C₁'' = 0
  · subst hC0
    have hd5 : d₁ = 5 := by simp at hC_sum; omega
    have hBout_eq : B_out = 2 ::ₘ 2 ::ₘ 1 ::ₘ ({1} : Multiset ℕ) := by
      have hc2 : B_out.count 2 = 2 := by simp at hBout_c2_eq; exact hBout_c2_eq
      have hc1 : B_out.count 1 = 2 := by clear * - hc2 hBout_s12 hBout_sum hd5; omega
      ext x
      have hx_le : x ∈ B_out → x = 1 ∨ x = 2 := fun hx => by
        have := hBout_pos x hx; have := hBout_le2 x hx; omega
      by_cases hx1 : x = 1
      · subst hx1; simp [hc1]
      · by_cases hx2 : x = 2
        · subst hx2; simp [hc2]
        · have h0 : B_out.count x = 0 := Multiset.count_eq_zero.mpr (fun hm => by rcases hx_le hm with h | h <;> omega)
          rw [h0]; simp [hx1, hx2]
    rcases G6_33_face1_edge23 with ⟨x, y, z, u, e, hxyz, htr, hfx, hfy, hfz, _, _, hye, hze, _⟩
    have hres := hasEdgeAt_cast (show 6 = d₁ + 1 by omega)
      (⟨x, y, z, e, hxyz, htr, hfx, hfy, hfz, hye, hze⟩ : HasEdgeAt 6 _ _ _ 2 3)
    have hf4 : B₁'.card + (0 : Multiset ℕ).card + 2 = 4 := by
      have hc := congrArg Multiset.card hBout_eq; simp [B_out] at hc; omega
    have hby : 1 ::ₘ 2 ::ₘ 2 ::ₘ ({1} : Multiset ℕ) = 2 ::ₘ 1 ::ₘ B₁' := by
      change 1 ::ₘ 2 ::ₘ 2 ::ₘ ({1} : Multiset ℕ) = B_out
      rw [hBout_eq]; simp only [← Multiset.singleton_add]; abel
    rw [hf4, Multiset.replicate_zero]
    rw [hby] at hres; exact hres
  · have hC1_card : 1 ≤ C₁''.card := Multiset.card_pos.mpr hC0
    have hsubB : (1 ::ₘ 2 ::ₘ 2 ::ₘ ({2} : Multiset ℕ)) ≤ B_out := by
      rw [Multiset.le_iff_count]; intro x
      by_cases hx1 : x = 1
      · subst hx1
        have hc : (1 ::ₘ 2 ::ₘ 2 ::ₘ ({2} : Multiset ℕ)).count 1 = 1 := by decide
        clear * - hc hBout_c1; omega
      · by_cases hx2 : x = 2
        · subst hx2
          have hc : (1 ::ₘ 2 ::ₘ 2 ::ₘ ({2} : Multiset ℕ)).count 2 = 3 := by decide
          clear * - hc hBout_c2_eq hC1_card; omega
        · simp [hx1, hx2]
    rcases split_sub_with_one hsubB (by
        have h1 : (1 ::ₘ 2 ::ₘ 2 ::ₘ ({2} : Multiset ℕ)).count 1 = 1 := by decide
        clear * - h1 hBout_c1; omega) with ⟨b_rem', hB_sp, _⟩
    have hbrem_sum : (1 ::ₘ b_rem').sum = d₁ + 1 - 6 := by
      have := congrArg Multiset.sum hB_sp
      simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_singleton] at this ⊢
      clear * - this hBout_sum; omega
    have hbrem_card : b_rem'.card + 4 = B₁'.card + 2 := by
      have := congrArg Multiset.card hB_sp; simp [B_out] at this; clear * - this; omega
    have hbrem_pos : ∀ x ∈ 1 ::ₘ b_rem', 0 < x := fun x hx => by
      rcases Multiset.mem_cons.mp hx with rfl | h
      · exact Nat.one_pos
      · exact hBout_pos x (hB_sp ▸ Multiset.mem_add.mpr (Or.inr h))
    have hgcd1 : ((1 ::ₘ b_rem') + C₁'').gcd = 1 :=
      multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 _)))
    have hT_rem : HasMultiTree (d₁ + 1 - 6) (1 ::ₘ b_rem') C₁'' :=
      universal_multiTree ((1 ::ₘ b_rem').card + C₁''.card) rfl (by simp) hC0
        hbrem_pos hC_pos hbrem_sum (by clear * - hC_sum; omega)
        (by rw [hgcd1, one_mul, Multiset.card_cons]; clear * - hbrem_card hd_ge hBout_c1 hBout_c2_eq hC1_card hBout_s12 hBout_sum; omega)
    have hk2 : b_rem'.card + 1 + C₁''.card - 1 = B₁'.card + C₁''.card + 2 - 4 := by
      clear * - hbrem_card; omega
    have hg := glue_faceAndEdge_multiTree hk2 G6_33_face1_edge23 hT_rem
    have hres := hasEdgeAt_cast (show 6 + (d₁ + 1 - 6) = d₁ + 1 by clear * - hC_sum; omega) hg
    have hf_add : 4 + (B₁'.card + C₁''.card + 2 - 4) = B₁'.card + C₁''.card + 2 := by
      clear * - hbrem_card hC1_card; omega
    have hfx : (4 + (B₁'.card + C₁''.card + 2 - 4)) ::ₘ (({2} : Multiset ℕ) +
        Multiset.replicate (d₁ + 1 - 6 - (B₁'.card + C₁''.card + 2 - 4)) 1) =
        (B₁'.card + C₁''.card + 2) ::ₘ 2 ::ₘ Multiset.replicate 0 1 := by
      rw [hf_add, show d₁ + 1 - 6 - (B₁'.card + C₁''.card + 2 - 4) = 0 by
            clear * - hs1_eq hd_ge hbrem_card hC1_card; omega, Multiset.singleton_add]
    have hfy : (1 + 1) ::ₘ ((2 ::ₘ 2 ::ₘ ({1} : Multiset ℕ)) + b_rem') = 2 ::ₘ 1 ::ₘ B₁' := by
      change (1 + 1) ::ₘ ((2 ::ₘ 2 ::ₘ ({1} : Multiset ℕ)) + b_rem') = B_out
      rw [hB_sp]; simp only [← Multiset.singleton_add]; abel
    have hfz : (3 ::ₘ ({3} : Multiset ℕ)) + C₁'' = 3 ::ₘ 3 ::ₘ C₁'' := by
      simp only [← Multiset.singleton_add]; abel
    rw [hfx, hfy, hfz] at hres; exact hres

/-- Case 6c (`w₁ = 2, v₁ = 2, 1 ≤ s₁, ∀ x ∈ B₁', x ≤ 2`) of `multiTree_edgeAt_lift_other_p2_y3`. -/
private lemma lift_other_y3_w2_le2_v2 {d₁ s₁ : ℕ} {B₁' C₁'' : Multiset ℕ}
    (hs1 : 1 ≤ s₁)
    (hB_pos : ∀ x ∈ B₁', 0 < x) (hB_le2 : ∀ x ∈ B₁', x ≤ 2)
    (hC_ge2 : ∀ y ∈ C₁'', 2 ≤ y)
    (hB_sum : 2 + B₁'.sum = d₁) (hC_sum : 2 + 2 + C₁''.sum = d₁)
    (hs1_eq : d₁ - (B₁'.card + C₁''.card + 2) = s₁)
    (hd_ge : B₁'.card + C₁''.card + 3 ≤ d₁)
    (h1B : 1 ∈ B₁') :
    HasEdgeAt (d₁ + 1)
      ((B₁'.card + C₁''.card + 2) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1)
      (2 ::ₘ 1 ::ₘ B₁') (2 ::ₘ 3 ::ₘ C₁'') 2 2 := by
  let B_out : Multiset ℕ := 2 ::ₘ 1 ::ₘ B₁'
  have hC_pos : ∀ y ∈ C₁'', 0 < y := fun y hy => by have := hC_ge2 y hy; omega
  have hBout_pos : ∀ x ∈ B_out, 0 < x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | h1
    · omega
    · rcases Multiset.mem_cons.mp h1 with rfl | h2
      · exact Nat.one_pos
      · exact hB_pos x h2
  have hBout_le2 : ∀ x ∈ B_out, x ≤ 2 := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | h1
    · omega
    · rcases Multiset.mem_cons.mp h1 with rfl | h2
      · omega
      · exact hB_le2 x h2
  have hBout_sum : B_out.sum = d₁ + 1 := by simp only [B_out, Multiset.sum_cons]; omega
  have hBout_card : B_out.card = B₁'.card + 2 := by simp only [B_out, Multiset.card_cons]
  rcases multiset_12_card_sum hBout_pos hBout_le2 with ⟨hBout_c12, hBout_s12⟩
  have hBout_c1 : 2 ≤ B_out.count 1 := by
    have h1 := Multiset.count_pos.mpr h1B
    simp only [B_out, Multiset.count_cons]; split_ifs <;> omega
  have hBout_c2_eq : B_out.count 2 = C₁''.card + s₁ + 1 := by
    clear * - hBout_c12 hBout_s12 hBout_card hBout_sum hs1_eq hd_ge; omega
  have he2_C1 : 1 ≤ e2 C₁'' := by
    have h1 := e2_add_two_card hC_pos
    have h1nc : C₁''.count 1 = 0 := Multiset.count_eq_zero.mpr (fun hm => by have := hC_ge2 1 hm; omega)
    rw [h1nc] at h1
    clear * - h1 hC_sum hs1_eq hd_ge hs1 hBout_c1 hBout_c2_eq hBout_c12 hBout_card; omega
  rcases exists_ge3_of_e2_pos he2_C1 with ⟨y₀, hy0_in, hy0_3⟩
  have hC1_card : 1 ≤ C₁''.card := Multiset.card_pos.mpr (fun h0 => by rw [h0] at hy0_in; simp at hy0_in)
  by_cases hy4 : 4 ≤ y₀
  · have h2_B1 : 2 ∈ B₁' := by
      have hc : B_out.count 2 = B₁'.count 2 + 1 := by
        simp only [B_out, Multiset.count_cons]; split_ifs <;> omega
      exact Multiset.count_pos.mp (by clear * - hc hBout_c2_eq hC1_card hs1; omega)
    let B₁_er := B₁'.erase 2
    have hB1_sp : B₁' = 2 ::ₘ B₁_er := (Multiset.cons_erase h2_B1).symm
    have h1_B1er : 1 ∈ B₁_er := (Multiset.mem_erase_of_ne (by omega)).mpr h1B
    let C_er := C₁''.erase y₀
    have hC1_sp : C₁'' = y₀ ::ₘ C_er := (Multiset.cons_erase hy0_in).symm
    have hCer_sum : C_er.sum + y₀ = C₁''.sum := by
      have := congrArg Multiset.sum hC1_sp; rw [Multiset.sum_cons] at this; omega
    have hCer_card : C_er.card + 1 = C₁''.card := by
      have := congrArg Multiset.card hC1_sp; rw [Multiset.card_cons] at this; omega
    have hBer_sum : B₁_er.sum + 2 = B₁'.sum := by
      have := congrArg Multiset.sum hB1_sp; rw [Multiset.sum_cons] at this; omega
    have hBer_card : B₁_er.card + 1 = B₁'.card := by
      have := congrArg Multiset.card hB1_sp; rw [Multiset.card_cons] at this; omega
    have hT2 : HasMultiTreeEdgeAt (d₁ - 2) (2 ::ₘ (y₀ - 3) ::ₘ 3 ::ₘ C_er) (2 ::ₘ B₁_er) 2 2 :=
      universal_multiTree_edgeAt (d₁ - 2) (by simp; omega) (by omega) (by omega) (by omega)
        (fun y hy => by
          rcases Multiset.mem_cons.mp hy with rfl | h1
          · clear * - hy4; omega
          · rcases Multiset.mem_cons.mp h1 with rfl | h2
            · omega
            · exact hC_pos y (Multiset.mem_of_mem_erase h2))
        (fun x hx => hB_pos x (Multiset.mem_of_mem_erase hx))
        (by simp only [Multiset.sum_cons]; clear * - hy4 hCer_sum hC_sum; omega)
        (by clear * - hBer_sum hB_sum; omega)
        (by simp; clear * - hBer_card hCer_card hd_ge; omega) (Or.inr h1_B1er)
    have hg := glue_faceAtGen_multiTreeEdgeAt_other (k₂ := B₁'.card + C₁''.card + 1)
      (by simp; clear * - hBer_card hCer_card; omega) (by clear * - hC1_card; omega) base_M3_black hT2
    have hres := hasEdgeAt_cast (show 3 + (d₁ - 2) = d₁ + 1 by clear * - hd_ge; omega) (hasEdgeAt_symm hg)
    have hfx : (1 + (B₁'.card + C₁''.card + 1)) ::ₘ (({2} : Multiset ℕ) +
        Multiset.replicate (d₁ - 2 - (B₁'.card + C₁''.card + 1)) 1) =
        (B₁'.card + C₁''.card + 2) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1 := by
      rw [show 1 + (B₁'.card + C₁''.card + 1) = B₁'.card + C₁''.card + 2 by omega,
          show d₁ - 2 - (B₁'.card + C₁''.card + 1) = s₁ - 1 by clear * - hs1_eq hd_ge hs1; omega,
          Multiset.singleton_add]
    have hfy : 2 ::ₘ ((2 ::ₘ ({1} : Multiset ℕ)) + B₁_er) = 2 ::ₘ 1 ::ₘ B₁' := by
      rw [hB1_sp]; simp only [← Multiset.singleton_add]; abel
    have hfz : 2 ::ₘ (3 + (y₀ - 3)) ::ₘ (0 + (3 ::ₘ C_er)) = 2 ::ₘ 3 ::ₘ C₁'' := by
      rw [zero_add, show 3 + (y₀ - 3) = y₀ by clear * - hy4; omega, hC1_sp]
      simp only [← Multiset.singleton_add]; abel
    rw [hfx, hfy, hfz] at hres; exact hres
  · have hy3 : y₀ = 3 := by clear * - hy0_3 hy4; omega
    subst hy3
    let C_er := C₁''.erase 3
    have hC1_sp : C₁'' = 3 ::ₘ C_er := (Multiset.cons_erase hy0_in).symm
    have hCer_sum : C_er.sum + 3 = C₁''.sum := by
      have := congrArg Multiset.sum hC1_sp; rw [Multiset.sum_cons] at this; omega
    have hCer_card : C_er.card + 1 = C₁''.card := by
      have := congrArg Multiset.card hC1_sp; rw [Multiset.card_cons] at this; omega
    by_cases hCer0 : C_er = 0
    · have hC1_eq : C₁'' = {3} := by rw [hC1_sp, hCer0]; rfl
      have hd7 : d₁ = 7 := by rw [hC1_eq, Multiset.sum_singleton] at hC_sum; omega
      have hC1_c1 : C₁''.card = 1 := by rw [hC1_eq]; rfl
      have hs1_is1 : s₁ = 1 := by
        clear * - hd7 hC1_c1 hs1_eq hd_ge hs1 hBout_c1 hBout_c2_eq hBout_c12 hBout_card; omega
      have hBout_eq : B_out = 2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ ({1} : Multiset ℕ) := by
        have hc2 : B_out.count 2 = 3 := by clear * - hBout_c2_eq hC1_c1 hs1_is1; omega
        have hc1 : B_out.count 1 = 2 := by clear * - hc2 hBout_s12 hBout_sum hd7; omega
        ext x
        have hx_le : x ∈ B_out → x = 1 ∨ x = 2 := fun hx => by
          have := hBout_pos x hx; have := hBout_le2 x hx; omega
        by_cases hx1 : x = 1
        · subst hx1; simp [hc1]
        · by_cases hx2 : x = 2
          · subst hx2; simp [hc2]
          · have h0 : B_out.count x = 0 := Multiset.count_eq_zero.mpr (fun hm => by rcases hx_le hm with h | h <;> omega)
            rw [h0]; simp [hx1, hx2]
      have hf6 : B₁'.card + C₁''.card + 2 = 6 := by
        have hc := congrArg Multiset.card hBout_eq; simp [B_out] at hc; clear * - hc hC1_c1; omega
      have hres := hasEdgeAt_cast (show 8 = d₁ + 1 by omega) base_G8_233
      rw [hf6, hs1_is1, show 1 - 1 = 0 from rfl, Multiset.replicate_zero, hC1_eq]
      change HasEdgeAt (d₁ + 1) (6 ::ₘ 2 ::ₘ 0) B_out (2 ::ₘ 3 ::ₘ ({3} : Multiset ℕ)) 2 2
      rw [hBout_eq]; exact hres
    · have hCer_pos : 1 ≤ C_er.card := Multiset.card_pos.mpr hCer0
      have hBout_c2_4 : 4 ≤ B_out.count 2 := by
        clear * - hBout_c2_eq hCer_card hCer_pos hs1; omega
      have hsubB : (1 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ ({2} : Multiset ℕ)) ≤ B_out := by
        rw [Multiset.le_iff_count]; intro x
        by_cases hx1 : x = 1
        · subst hx1
          have hc : (1 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ ({2} : Multiset ℕ)).count 1 = 1 := by decide
          clear * - hc hBout_c1; omega
        · by_cases hx2 : x = 2
          · subst hx2
            have hc : (1 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ ({2} : Multiset ℕ)).count 2 = 4 := by decide
            clear * - hc hBout_c2_4; omega
          · simp [hx1, hx2]
      rcases split_sub_with_one hsubB (by
          have h1 : (1 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ ({2} : Multiset ℕ)).count 1 = 1 := by decide
          clear * - h1 hBout_c1; omega) with ⟨b_rem, hB_sp, _⟩
      have hbrem_sum : b_rem.sum + 9 = d₁ + 1 := by
        have := congrArg Multiset.sum hB_sp; simp at this; clear * - this hBout_sum; omega
      have hbrem_card : b_rem.card + 5 = B₁'.card + 2 := by
        have := congrArg Multiset.card hB_sp; simp at this; clear * - this hBout_card; omega
      have hbrem_pos : ∀ x ∈ b_rem, 0 < x := fun x hx =>
        hBout_pos x (hB_sp ▸ Multiset.mem_add.mpr (Or.inr hx))
      have hT2 : HasMultiTreeEdgeAt (d₁ - 5) (2 ::ₘ 1 ::ₘ b_rem) (2 ::ₘ C_er) 2 2 :=
        universal_multiTree_edgeAt (d₁ - 5) (by simp; clear * - hCer_pos; omega)
          (by omega) (by omega) (by omega)
          (fun x hx => by
            rcases Multiset.mem_cons.mp hx with rfl | h
            · exact Nat.one_pos
            · exact hbrem_pos x h)
          (fun y hy => hC_pos y (Multiset.mem_of_mem_erase hy))
          (by simp only [Multiset.sum_cons]; clear * - hbrem_sum; omega)
          (by clear * - hCer_sum hC_sum; omega)
          (by simp; clear * - hbrem_card hCer_card hd_ge hbrem_sum; omega)
          (Or.inl (Multiset.mem_cons_self 1 _))
      have hg := glue_faceAtGen_multiTreeEdgeAt_other (k₂ := B₁'.card + C₁''.card + 2 - 4)
        (by simp; clear * - hbrem_card hCer_card hCer_pos; omega)
        (by clear * - hbrem_card hCer_card hCer_pos; omega) G6_33_at_w1 hT2
      have hres := hasEdgeAt_cast (show 6 + (d₁ - 5) = d₁ + 1 by clear * - hbrem_sum; omega) hg
      have hf_add : 4 + (B₁'.card + C₁''.card + 2 - 4) = B₁'.card + C₁''.card + 2 := by
        clear * - hbrem_card hCer_card hCer_pos; omega
      have hfx : (4 + (B₁'.card + C₁''.card + 2 - 4)) ::ₘ (({2} : Multiset ℕ) +
          Multiset.replicate (d₁ - 5 - (B₁'.card + C₁''.card + 2 - 4)) 1) =
          (B₁'.card + C₁''.card + 2) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1 := by
        rw [hf_add, show d₁ - 5 - (B₁'.card + C₁''.card + 2 - 4) = s₁ - 1 by
              clear * - hs1_eq hd_ge hs1 hbrem_card hCer_card hCer_pos hbrem_sum; omega,
            Multiset.singleton_add]
      have hfy : 2 ::ₘ (1 + 1) ::ₘ ((2 ::ₘ 2 ::ₘ ({1} : Multiset ℕ)) + b_rem) = 2 ::ₘ 1 ::ₘ B₁' := by
        change 2 ::ₘ (1 + 1) ::ₘ ((2 ::ₘ 2 ::ₘ ({1} : Multiset ℕ)) + b_rem) = B_out
        rw [hB_sp]; simp only [← Multiset.singleton_add]; abel
      have hfz : 2 ::ₘ ((3 ::ₘ ({3} : Multiset ℕ)) + C_er) = 2 ::ₘ 3 ::ₘ C₁'' := by
        rw [hC1_sp]; simp only [← Multiset.singleton_add]; abel
      rw [hfx, hfy, hfz] at hres; exact hres

/-- Universal non-glued `2 → 3` lift preserving ANY marked edge `(w₁, v₁)`
    (`w₁ ≥ 1, v₁ ≥ 1, w₁ + v₁ ≥ 3, s₁ ≥ 1, 1 ∈ B₁', ∀ y ∈ C₁'', 2 ≤ y`). -/
private lemma multiTree_edgeAt_lift_other_p2_y3 :
    ∀ s₁ : ℕ, 1 ≤ s₁ → ∀ {d₁ w₁ v₁ : ℕ} {B₁' C₁'' : Multiset ℕ},
      1 ≤ w₁ → 1 ≤ v₁ → 3 ≤ w₁ + v₁ →
      (∀ x ∈ B₁', 0 < x) → (∀ y ∈ C₁'', 2 ≤ y) →
      w₁ + B₁'.sum = d₁ → v₁ + 2 + C₁''.sum = d₁ →
      d₁ - (B₁'.card + C₁''.card + 2) = s₁ →
      B₁'.card + C₁''.card + 3 ≤ d₁ →
      1 ∈ B₁' →
      HasEdgeAt (d₁ + 1)
        ((B₁'.card + C₁''.card + 2) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1)
        (w₁ ::ₘ 1 ::ₘ B₁') (v₁ ::ₘ 3 ::ₘ C₁'') w₁ v₁ := by
  intro s₁
  induction s₁ using Nat.strong_induction_on with
  | h s₁ ih =>
    intro hs1 d₁ w₁ v₁ B₁' C₁'' hw1 hv1 hwv1 hB_pos hC_ge2 hB_sum hC_sum hs1_eq hd_ge h1B
    have hC_pos : ∀ y ∈ C₁'', 0 < y := fun y hy => by have := hC_ge2 y hy; omega
    by_cases hw1_eq : w₁ = 1
    · subst hw1_eq
      by_cases hB3 : ∃ x ∈ B₁', 3 ≤ x
      · exact lift_other_y3_w1_has3 (by omega) hs1 hB_pos hC_pos hB_sum hC_sum hs1_eq hd_ge h1B hB3
      · push Not at hB3
        exact lift_other_y3_w1_all_le2 (by omega) hs1 hB_pos (fun x hx => by have := hB3 x hx; omega)
          hC_ge2 hB_sum hC_sum hs1_eq hd_ge h1B
    by_cases hv1_eq : v₁ = 1
    · subst hv1_eq
      exact lift_other_y3_v1_eq1 (by omega) hs1 hB_pos hC_ge2 hB_sum hC_sum hs1_eq hd_ge h1B
    by_cases hs2 : 2 ≤ s₁ ∧ 5 ≤ w₁ + v₁
    · have hih := ih (s₁ - 1) (by omega) (by omega) (d₁ := d₁ - 1) (w₁ := w₁ - 1) (v₁ := v₁ - 1)
        (B₁' := B₁') (C₁'' := C₁'') (by omega) (by omega) (by omega)
        hB_pos hC_ge2 (by omega) (by omega) (by omega) (by omega) h1B
      have hstep := (lift_opA_edgeAt_both hih).1
      have hres := hasEdgeAt_cast (show d₁ - 1 + 1 + 1 = d₁ + 1 by clear * - hd_ge; omega) hstep
      have hfx : 1 ::ₘ (B₁'.card + C₁''.card + 2) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1 - 1) 1 =
          (B₁'.card + C₁''.card + 2) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1 := by
        rw [show s₁ - 1 = (s₁ - 1 - 1) + 1 by clear * - hs2; omega, Multiset.replicate_succ]
        simp only [← Multiset.singleton_add]; abel
      rw [hfx, show w₁ - 1 + 1 = w₁ by clear * - hw1; omega,
          show v₁ - 1 + 1 = v₁ by clear * - hv1; omega] at hres
      exact hres
    by_cases hw3 : 3 ≤ w₁
    · have hs1_is1 : s₁ = 1 := by omega
      subst hs1_is1
      exact lift_other_y3_w_ge3 hw3 (by omega) hB_pos hC_pos hB_sum hC_sum hs1_eq hd_ge h1B
    have hw2 : w₁ = 2 := by omega
    subst hw2
    by_cases hB3 : ∃ x₀ ∈ B₁', 3 ≤ x₀
    · exact lift_other_y3_w2_has3 (by omega) hs1 hB_pos hC_pos hB_sum hC_sum hs1_eq hd_ge h1B hB3
    push Not at hB3
    have hB_le2 : ∀ x ∈ B₁', x ≤ 2 := fun x hx => by have := hB3 x hx; omega
    by_cases hv4 : 4 ≤ v₁
    · exact lift_other_y3_w2_le2_v_ge4 hv4 hs1 hB_pos hC_pos hB_sum hC_sum hs1_eq hd_ge h1B
    by_cases hv3 : v₁ = 3
    · subst hv3
      have hs1_is1 : s₁ = 1 := by omega
      subst hs1_is1
      exact lift_other_y3_w2_le2_v3 hB_pos hB_le2 hC_ge2 hB_sum hC_sum hs1_eq hd_ge h1B
    have hv2 : v₁ = 2 := by omega
    subst hv2
    exact lift_other_y3_w2_le2_v2 hs1 hB_pos hB_le2 hC_ge2 hB_sum hC_sum hs1_eq hd_ge h1B

/-! ### Section 3: Reserved-2-in-`C₁'` Helly, Mode W Digon Gluing, `HasC2List` Corners, and 1D IVT -/

/-- Any list `L` with all elements in `[2 .. M]` (`2 ≤ M`) satisfies `maxGapOk (M - 2) L`. -/
private lemma maxGapOk_of_ge2_le {L : List ℕ} {M : ℕ} (hM : 2 ≤ M)
    (hbounds : ∀ x ∈ L, 2 ≤ x ∧ x ≤ M) : maxGapOk (M - 2) L := by
  intro i hi
  have h1 := hbounds L[i] (List.getElem_mem (by omega))
  have h2 := hbounds L[i + 1] (List.getElem_mem hi)
  omega

/-- Exact `s₁'` selector for Reserved-2-in-`C₁'` Helly (`1 ≤ f_a, w ≥ 3, v ≥ 3, w + v ≥ 7, s ≥ 1`):
    guarantees `1 ≤ w₁ < w`, `1 ≤ v₁ < v`, `3 ≤ w₁ + v₁`, and `w₁ + v₁ + 3 ≤ w + v`. -/
private lemma choose_s1_valid_res2 {f_a s w v sc sb : ℕ}
    (hfa : 1 ≤ f_a) (hs : 1 ≤ s) (hw : 3 ≤ w) (hv : 3 ≤ v) (hwv : 7 ≤ w + v)
    (hsc_lo : f_a + 1 ≤ sc + v) (hsc_hi : sc + 3 ≤ f_a + s)
    (hsb_lo : f_a + 1 + (sc + 2 - f_a) ≤ sb + w)
    (hsb_hi : sb + 1 ≤ f_a + min s (sc + v - f_a)) :
    ∃ s1' ≤ s,
      let w₁ := f_a + s1' - sb
      let v₁ := f_a - 1 + s1' - sc
      1 ≤ w₁ ∧ w₁ < w ∧ 1 ≤ v₁ ∧ v₁ < v ∧
      3 ≤ w₁ + v₁ ∧ w₁ + v₁ + 3 ≤ w + v ∧
      sb + w₁ = f_a + s1' ∧ sc + v₁ + 1 = f_a + s1' := by
  have _ := hs
  obtain ⟨s1_lo, hs1_lo⟩ : ∃ x, x = sc + 2 - f_a := ⟨_, rfl⟩
  obtain ⟨s1_hi, hs1_hi⟩ : ∃ x, x = min s (sc + v - f_a) := ⟨_, rfl⟩
  have hs1_hi_s : s1_hi ≤ s := by rw [hs1_hi]; exact min_le_left _ _
  have hs1_hi_v : s1_hi ≤ sc + v - f_a := by rw [hs1_hi]; exact min_le_right _ _
  have hs1_hi_eq : s1_hi = s ∨ s1_hi = sc + v - f_a := by rw [hs1_hi]; exact min_choice _ _
  have hsb_lo' : f_a + 1 + s1_lo ≤ sb + w := by rw [hs1_lo]; exact hsb_lo
  have hsb_hi' : sb + 1 ≤ f_a + s1_hi := by rw [hs1_hi]; exact hsb_hi
  obtain ⟨lo, hlo⟩ : ∃ x, x = max s1_lo (sb + 1 - f_a) := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ x, x = min s1_hi (sb + w - 1 - f_a) := ⟨_, rfl⟩
  have hlo_ge1 : s1_lo ≤ lo := by rw [hlo]; exact le_max_left _ _
  have hlo_ge2 : sb + 1 - f_a ≤ lo := by rw [hlo]; exact le_max_right _ _
  have hlo_or : lo = s1_lo ∨ lo = sb + 1 - f_a := by rw [hlo]; exact max_choice _ _
  have hhi_le1 : hi ≤ s1_hi := by rw [hhi]; exact min_le_left _ _
  have hhi_le2 : hi ≤ sb + w - 1 - f_a := by rw [hhi]; exact min_le_right _ _
  have hlo_le_hi : lo ≤ hi := by
    rw [hlo, hhi, max_le_iff, le_min_iff, le_min_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [hs1_hi, le_min_iff]
      exact ⟨by clear * - hs1_lo hsc_hi; omega, by clear * - hs1_lo hv; omega⟩
    · clear * - hsb_lo' hw; omega
    · clear * - hsb_hi'; omega
    · clear * - hw; omega
  clear hs1_hi hlo hhi hsb_lo hsb_hi hs1_hi_eq
  by_cases hbad : f_a + lo - sb = 1 ∧ f_a - 1 + lo - sc = 1
  · rcases hbad with ⟨hbad1, hbad2⟩
    refine ⟨lo + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · have hnot2 : ¬ (f_a + lo - sb = w - 1 ∧ f_a - 1 + lo - sc = v - 1) := by
      rintro ⟨h1, h2⟩
      rcases hlo_or with rfl | rfl <;> omega
    have hne1_or := not_and_or.mp hbad
    have hne2_or := not_and_or.mp hnot2
    clear hbad hnot2
    rcases hne1_or with hne1 | hne1 <;>
    rcases hne2_or with hne2 | hne2 <;>
    (refine ⟨lo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)

/-- Genus-0 multi-tree with `f = 2` and `r` digons: `a = (2, 1^r)`, `B = (1 + r, 1)`, `C = {2 + r}`,
    marked edge `(1 + r, 2 + r)` via `r` iterated `lift_opA_edgeAt_both` steps on `base_p2_12`. -/
private lemma multiTree_edgeAt_f2 (r : ℕ) :
    HasMultiTreeEdgeAt (2 + r) ((1 + r) ::ₘ ({1} : Multiset ℕ)) ({2 + r} : Multiset ℕ) (1 + r) (2 + r) := by
  have hedge : HasEdgeAt (2 + r) (2 ::ₘ Multiset.replicate r 1)
      ((1 + r) ::ₘ ({1} : Multiset ℕ)) ({2 + r} : Multiset ℕ) (1 + r) (2 + r) := by
    induction r with
    | zero => simpa using base_p2_12
    | succ k ih =>
      have hstep := (lift_opA_edgeAt_both (c' := 0) ih).1
      have hres := hasEdgeAt_cast (show 2 + k + 1 = 2 + (k + 1) by omega) hstep
      have hfx : 1 ::ₘ 2 ::ₘ Multiset.replicate k 1 = 2 ::ₘ Multiset.replicate (k + 1) 1 := by
        rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
      rw [hfx, show 1 + k + 1 = 1 + (k + 1) by omega,
          show 2 + k + 1 = 2 + (k + 1) by omega] at hres
      exact hres
  rcases hedge with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  refine ⟨x, y, z, u, hxyz, htr, ?_, hfy, hfz, hyu, hzu⟩
  have hc : ((1 + r) ::ₘ ({1} : Multiset ℕ)).card + ({2 + r} : Multiset ℕ).card - 1 = 2 := by simp
  rw [hc, show 2 + r - 2 = r by omega]
  exact hfx

/-- Reserved-2-in-`C₁'` 6-inequality Helly driver:
    reserves `w, 1, 1, 1` from `b` and `v, 3` from `c`, puts `2 = 3 - 1` into `C₁'`,
    lifts `2 → 3` via `multiTree_edgeAt_lift_other_p2_y3` on `T₁`, and glues via `glue_2edge_gen`!
    Requires ZERO gap restriction on `Lb` or `Lc` and works for ALL `s ≥ 1`! -/
private lemma realizable_res2_C1_of_6ineq {d f_a f_b s w v kb kc : ℕ}
    {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hd : d = f_a + f_b + 2 + s) (hfa : 3 ≤ f_a) (hfb : 2 ≤ f_b) (hs : 1 ≤ s)
    (hw : 3 ≤ w) (hv : 3 ≤ v) (hwv : 7 ≤ w + v)
    (hcard : b.card + c.card = f_a + f_b + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_pos : ∀ x ∈ b, 0 < x) (hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (hkb_le : kb ≤ Lb.length) (hkc_le : kc ≤ Lc.length) (hK : kb + kc = f_a - 3)
    (h1 : f_a + 1 ≤ maxSum Lb kb + w)
    (h2 : minSum Lc kc + 3 ≤ f_a + s)
    (h3 : minSum Lc kc + 3 ≤ maxSum Lb kb + w)
    (h4 : minSum Lb kb + 1 ≤ f_a + s)
    (h5 : f_a + 1 ≤ maxSum Lc kc + v)
    (h6 : minSum Lb kb + 1 ≤ maxSum Lc kc + v) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLb_pos : ∀ x ∈ Lb, 1 ≤ x := fun x hx =>
    hb_pos x (hb_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)))))
  have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
    hc_ge2 y (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)))
  have hgapB : maxGapOk (w - 1) Lb := maxGapOk_of_pos_le hLb_pos hLb_le
  have hgapC : maxGapOk (v - 2) Lc :=
    maxGapOk_of_ge2_le (by omega) (fun y hy => ⟨hLc_ge2 y hy, hLc_le y hy⟩)
  have hmb_le_Mb : minSum Lb kb ≤ maxSum Lb kb := minSum_le_maxSum hLb_sort hkb_le
  obtain ⟨L_sc, hL_sc⟩ : ∃ x, x = max (f_a + 1 - v) (minSum Lb kb + 1 - v) := ⟨_, rfl⟩
  obtain ⟨R_sc, hR_sc⟩ : ∃ x, x = min (f_a + s - 3) (maxSum Lb kb + w - 3) := ⟨_, rfl⟩
  have hL_sc_or : L_sc = f_a + 1 - v ∨ L_sc = minSum Lb kb + 1 - v := by rw [hL_sc]; exact max_choice _ _
  have hR_sc_or : R_sc = f_a + s - 3 ∨ R_sc = maxSum Lb kb + w - 3 := by rw [hR_sc]; exact min_choice _ _
  have hC_ivt := discrete_ivt_sorted hLc_sort hgapC hkc_le
    (A := L_sc) (B := R_sc)
    (by rcases hL_sc_or with hL | hL <;> rcases hR_sc_or with hR | hR <;> (clear * - hL hR h1 h4 hmb_le_Mb hs hw hv; omega))
    (by rcases hR_sc_or with hR | hR <;> (clear * - hR h2 h3; omega))
    (by rcases hL_sc_or with hL | hL <;> (clear * - hL h5 h6; omega))
    (by
      by_cases h0 : L_sc = 0
      · left; rw [h0]; exact Nat.zero_le _
      · right; right
        rcases hL_sc_or with hL | hL <;> rcases hR_sc_or with hR | hR <;>
          (clear * - h0 hL hR h1 h4 hmb_le_Mb hs hw hv; omega))
  rcases hC_ivt with ⟨Sc1, Sc2, hLc_sp, hSc1_card, hsc_lo, hsc_hi⟩
  have hsc_lo1 : f_a + 1 ≤ Sc1.sum + v := by
    have : f_a + 1 - v ≤ L_sc := by rw [hL_sc]; exact le_max_left _ _
    clear * - this hsc_lo; omega
  have hsc_lo2 : minSum Lb kb + 1 ≤ Sc1.sum + v := by
    have : minSum Lb kb + 1 - v ≤ L_sc := by rw [hL_sc]; exact le_max_right _ _
    clear * - this hsc_lo; omega
  have hsc_hi1 : Sc1.sum + 3 ≤ f_a + s := by
    have : R_sc ≤ f_a + s - 3 := by rw [hR_sc]; exact min_le_left _ _
    clear * - this hsc_hi hfa hs; omega
  have hsc_hi2 : Sc1.sum + 3 ≤ maxSum Lb kb + w := by
    have : R_sc ≤ maxSum Lb kb + w - 3 := by rw [hR_sc]; exact min_le_right _ _
    clear * - this hsc_hi hw; omega
  obtain ⟨s1_lo, hs1_lo⟩ : ∃ x, x = Sc1.sum + 2 - f_a := ⟨_, rfl⟩
  obtain ⟨s1_hi, hs1_hi⟩ : ∃ x, x = min s (Sc1.sum + v - f_a) := ⟨_, rfl⟩
  have hs1_hi_or : s1_hi = s ∨ s1_hi = Sc1.sum + v - f_a := by rw [hs1_hi]; exact min_choice _ _
  have hslo_lt : s1_lo + 1 ≤ s1_hi := by
    rcases hs1_hi_or with h | h <;> (clear * - h hs1_lo hsc_hi1 hsc_lo1 hs hv; omega)
  obtain ⟨L_sb, hL_sb⟩ : ∃ x, x = f_a + 1 + s1_lo - w := ⟨_, rfl⟩
  obtain ⟨R_sb, hR_sb⟩ : ∃ x, x = f_a + s1_hi - 1 := ⟨_, rfl⟩
  have hB_ivt := discrete_ivt_sorted hLb_sort hgapB hkb_le
    (A := L_sb) (B := R_sb)
    (by clear * - hL_sb hR_sb hslo_lt hw; omega)
    (by rcases hs1_hi_or with h | h <;> (clear * - h hR_sb h4 hsc_lo2 hsc_lo1; omega))
    (by clear * - hL_sb hs1_lo h1 hsc_hi2; omega)
    (by
      by_cases h0 : L_sb = 0
      · left; rw [h0]; exact Nat.zero_le _
      · right; right; clear * - h0 hL_sb hR_sb hslo_lt hw; omega)
  rcases hB_ivt with ⟨Sb1, Sb2, hLb_sp, hSb1_card, hsb_lo, hsb_hi⟩
  rcases choose_s1_valid_res2 (f_a := f_a) (s := s) (w := w) (v := v) (sc := Sc1.sum) (sb := Sb1.sum)
    (by clear * - hfa; omega) hs hw hv hwv hsc_lo1 hsc_hi1
    (by clear * - hsb_lo hL_sb hs1_lo; omega)
    (by
      rw [← hs1_hi]
      clear * - hsb_hi hR_sb hfa; omega) with
    ⟨s1', hs1'_le, hw1_1, hw1_lt, hv1_1, hv1_lt, hwv1, hwv2, hsb_eq, hsc_eq⟩
  obtain ⟨w₁, hw1_def⟩ : ∃ x, x = f_a + s1' - Sb1.sum := ⟨_, rfl⟩
  obtain ⟨v₁, hv1_def⟩ : ∃ x, x = f_a - 1 + s1' - Sc1.sum := ⟨_, rfl⟩
  rw [← hw1_def] at hw1_1 hw1_lt hwv1 hwv2 hsb_eq
  rw [← hv1_def] at hv1_1 hv1_lt hwv1 hwv2 hsc_eq
  obtain ⟨d₁_in, hd1_def⟩ : ∃ x, x = f_a + s1' + 1 := ⟨_, rfl⟩
  have hSb1_pos : ∀ x ∈ Sb1, 0 < x := fun x hx =>
    hLb_pos x (Multiset.mem_coe.mp (hLb_sp ▸ Multiset.mem_add.mpr (Or.inl hx)))
  have hSb2_pos : ∀ x ∈ Sb2, 0 < x := fun x hx =>
    hLb_pos x (Multiset.mem_coe.mp (hLb_sp ▸ Multiset.mem_add.mpr (Or.inr hx)))
  have hSc1_ge2 : ∀ y ∈ Sc1, 2 ≤ y := fun y hy =>
    hLc_ge2 y (Multiset.mem_coe.mp (hLc_sp ▸ Multiset.mem_add.mpr (Or.inl hy)))
  have hSc2_pos : ∀ y ∈ Sc2, 0 < y := fun y hy => by
    have := hLc_ge2 y (Multiset.mem_coe.mp (hLc_sp ▸ Multiset.mem_add.mpr (Or.inr hy))); omega
  have hT1 := multiTree_edgeAt_lift_other_p2_y3 (s₁ := s1' + 1) (by omega)
    (d₁ := d₁_in) (w₁ := w₁) (v₁ := v₁) (B₁' := 1 ::ₘ Sb1) (C₁'' := Sc1)
    hw1_1 hv1_1 hwv1
    (fun x hx => by
      rcases Multiset.mem_cons.mp hx with rfl | h
      · exact Nat.one_pos
      · exact hSb1_pos x h)
    hSc1_ge2
    (by simp only [Multiset.sum_cons]; clear * - hsb_eq hd1_def; omega)
    (by clear * - hsc_eq hd1_def; omega)
    (by simp only [Multiset.card_cons, hSb1_card, hSc1_card]; clear * - hK hfa hd1_def; omega)
    (by simp only [Multiset.card_cons, hSb1_card, hSc1_card]; clear * - hK hfa hd1_def; omega)
    (Multiset.mem_cons_self 1 _)
  have hb_card_eq : Lb.length + 4 = b.card := by
    have := congrArg Multiset.card hb_eq; simp at this; clear * - this; omega
  have hc_card_eq : Lc.length + 2 = c.card := by
    have := congrArg Multiset.card hc_eq; simp at this; clear * - this; omega
  have hSb2_card : Sb2.card + kb = Lb.length := by
    have := congrArg Multiset.card hLb_sp; simp [hSb1_card] at this; clear * - this; omega
  have hSc2_card : Sc2.card + kc = Lc.length := by
    have := congrArg Multiset.card hLc_sp; simp [hSc1_card] at this; clear * - this; omega
  have hSb2_sum : Sb1.sum + Sb2.sum + w + 3 = d := by
    have h1 := congrArg Multiset.sum hb_eq
    have h2 := congrArg Multiset.sum hLb_sp
    simp at h1 h2; clear * - h1 h2 hb_sum; omega
  have hSc2_sum : Sc1.sum + Sc2.sum + v + 3 = d := by
    have h1 := congrArg Multiset.sum hc_eq
    have h2 := congrArg Multiset.sum hLc_sp
    simp at h1 h2; clear * - h1 h2 hc_sum; omega
  obtain ⟨d₂, hd2_def⟩ : ∃ x, x = f_b + (s - s1') := ⟨_, rfl⟩
  have hT2 : HasMultiTreeEdgeAt d₂ ((w - w₁) ::ₘ 1 ::ₘ Sb2) ((v - v₁) ::ₘ Sc2) (w - w₁) (v - v₁) := by
    by_cases hfb3 : 3 ≤ f_b
    · exact universal_multiTree_edgeAt d₂
        (by simp; clear * - hSb2_card hSc2_card hb_card_eq hc_card_eq hcard hK hfa hfb3; omega)
        (by clear * - hw1_lt; omega) (by clear * - hv1_lt; omega)
        (by clear * - hw1_lt hv1_lt hwv2; omega)
        (fun x hx => by
          rcases Multiset.mem_cons.mp hx with rfl | h
          · exact Nat.one_pos
          · exact hSb2_pos x h)
        hSc2_pos
        (by simp only [Multiset.sum_cons]; clear * - hSb2_sum hsb_eq hd hs1'_le hd2_def hw1_lt; omega)
        (by clear * - hSc2_sum hsc_eq hd hs1'_le hd2_def hv1_lt; omega)
        (by simp only [Multiset.card_cons]; clear * - hSb2_card hSc2_card hb_card_eq hc_card_eq hcard hK hfa hd2_def; omega)
        (Or.inl (Multiset.mem_cons_self 1 _))
    · have hfb2 : f_b = 2 := by clear * - hfb hfb3; omega
      have hSb2_0 : Sb2 = 0 := Multiset.card_eq_zero.mp
        (by clear * - hSb2_card hSc2_card hb_card_eq hc_card_eq hcard hK hfa hfb2; omega)
      have hSc2_0 : Sc2 = 0 := Multiset.card_eq_zero.mp
        (by clear * - hSb2_card hSc2_card hb_card_eq hc_card_eq hcard hK hfa hfb2; omega)
      have hSb2_s0 : Sb2.sum = 0 := by rw [hSb2_0]; rfl
      have hSc2_s0 : Sc2.sum = 0 := by rw [hSc2_0]; rfl
      have hw_eq : w - w₁ = 1 + (s - s1') := by
        clear * - hSb2_sum hSb2_s0 hsb_eq hd hs1'_le hfb2 hw1_lt; omega
      have hv_eq : v - v₁ = 2 + (s - s1') := by
        clear * - hSc2_sum hSc2_s0 hsc_eq hd hs1'_le hfb2 hv1_lt; omega
      have hd2_eq : 2 + (s - s1') = d₂ := by clear * - hd2_def hfb2; omega
      have hmt := edgeAt_cast hd2_eq (multiTree_edgeAt_f2 (s - s1'))
      rw [hSb2_0, hSc2_0, hw_eq, hv_eq]
      exact hmt
  rcases glue_2edge_gen hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hdim : d₁_in + 1 + d₂ = d := by clear * - hd1_def hd2_def hd hs1'_le; omega
  subst hdim
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have hf1_eq : (1 ::ₘ Sb1).card + Sc1.card + 2 = f_a := by
      simp only [Multiset.card_cons, hSb1_card, hSc1_card]; clear * - hK hfa; omega
    have hf2_eq : (1 ::ₘ Sb2).card + Sc2.card + 1 = f_b := by
      simp only [Multiset.card_cons]; clear * - hSb2_card hSc2_card hb_card_eq hc_card_eq hcard hK hfa; omega
    have hs2_eq : d₂ - f_b = s - s1' := by clear * - hd2_def; omega
    rw [hf1_eq, hf2_eq, hs2_eq, show s1' + 1 - 1 = s1' by omega]
    have hrep : Multiset.replicate s1' 1 + Multiset.replicate (s - s1') 1 = Multiset.replicate s 1 := by
      rw [← Multiset.replicate_add, show s1' + (s - s1') = s by clear * - hs1'_le; omega]
    calc (f_a ::ₘ 2 ::ₘ Multiset.replicate s1' 1) + (f_b ::ₘ Multiset.replicate (s - s1') 1)
        = f_a ::ₘ f_b ::ₘ 2 ::ₘ (Multiset.replicate s1' 1 + Multiset.replicate (s - s1') 1) := by
            simp only [← Multiset.singleton_add]; abel
      _ = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 := by rw [hrep]
  · rw [hfy, hb_eq, hLb_sp, show w₁ + (w - w₁) = w by clear * - hw1_lt; omega]
    simp only [← Multiset.singleton_add]; abel
  · rw [hfz, hc_eq, hLc_sp, show v₁ + (v - v₁) = v by clear * - hv1_lt; omega]
    simp only [← Multiset.singleton_add]; abel

/-! ### Part A: Core Engines for `H3.R1.H2` -/

/-- Convert `HasC2List d p 2 s bC (w :: bP) bQ` into a `HasEdgeAt` at `(w, 2)`. -/
private lemma HasC2List.toEdgeAt_q2_P {d p s w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2List d p 2 s bC (w :: bP) bQ) :
    HasEdgeAt d (p ::ₘ 2 ::ₘ Multiset.replicate s 1)
      (w ::ₘ ((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ))
      (2 ::ₘ Multiset.replicate (d / 2 - 1) 2) w 2 := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd_ev, _, _, _, _, huP, _, _, _, _, _⟩
  cases uP with
  | nil => simp at huP
  | cons u uP' =>
    simp only [List.map_cons, List.cons.injEq] at huP
    have hzu : oL z u = 2 := by
      have hm := oL_mem_fullCycleType z u
      rw [hfz, Multiset.mem_replicate] at hm; exact hm.2
    have hd2 : 2 ≤ d := by
      have hpos : 0 < d := Fin.pos u
      omega
    have hcoe : ((bC ++ (w :: bP) ++ bQ : List ℕ) : Multiset ℕ) =
        w ::ₘ ((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ) := by
      rw [← multiset_coe_cons_eq]
      exact Multiset.coe_eq_coe.mpr ((List.perm_middle (l₁ := bC) (l₂ := bP) (a := w)).append_right bQ)
    refine ⟨x, y, z, u, hxyz, htr, hfx, by rw [hfy, hcoe], ?_, huP.1, hzu⟩
    rw [hfz]
    conv_lhs => rw [show d / 2 = (d / 2 - 1) + 1 by omega, Multiset.replicate_succ]

/-- Helper `lift_other_w1_y4`: lifts a non-glued `y₀ → y₀ + 1` (`3 ≤ y₀`) while preserving a
    marked edge `(1, v₁)` (`2 ≤ v₁`), 100% unconditionally via 2 `lift_opB` steps! -/
private lemma lift_other_w1_y4 {d₁ v₁ y₀ s₁ : ℕ} {B₁' C₁'' : Multiset ℕ}
    (hv1 : 2 ≤ v₁) (hy0 : 3 ≤ y₀) (hs1 : 1 ≤ s₁)
    (hB_pos : ∀ x ∈ B₁', 0 < x) (hC_ge2 : ∀ y ∈ C₁'', 2 ≤ y)
    (hB_sum : 1 + B₁'.sum = d₁) (hC_sum : v₁ + y₀ + C₁''.sum = d₁)
    (hs1_eq : d₁ - (B₁'.card + C₁''.card + 2) = s₁)
    (hd_ge : B₁'.card + C₁''.card + 3 ≤ d₁)
    (h1B : 1 ∈ B₁') :
    HasEdgeAt (d₁ + 1)
      ((B₁'.card + C₁''.card + 2) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1)
      (1 ::ₘ 1 ::ₘ B₁') (v₁ ::ₘ (y₀ + 1) ::ₘ C₁'') 1 v₁ := by
  have hB1_ne : B₁' ≠ 0 := fun h0 => by rw [h0] at h1B; simp at h1B
  have hB1_card : 1 ≤ B₁'.card := Multiset.card_pos.mpr hB1_ne
  have hC_pos : ∀ y ∈ C₁'', 0 < y := fun y hy => by have := hC_ge2 y hy; omega
  have hdig : HasMultiTreeDigonAt (d₁ - 1) (y₀ ::ₘ (v₁ - 1) ::ₘ C₁'') B₁' y₀ := by
    have hgcd1 : ((y₀ ::ₘ (v₁ - 1) ::ₘ C₁'') + B₁').gcd = 1 :=
      multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inr h1B))
    exact universal_multiTree_digonAt (((v₁ - 1) ::ₘ C₁'').card + 1 + B₁'.card) rfl hB1_ne
      (by omega)
      (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (hC_pos y))
      hB_pos (by simp only [Multiset.sum_cons]; omega) (by omega)
      (by simp; omega) (by rw [hgcd1]; simp; omega) (Or.inl hy0)
  rcases hdig with ⟨x₀, y₀p, z₀, g₀, u₀, hxyz₀, htr₀, _, hfx₀, hfy₀, hfz₀, hyu₀, hxu₀, _, _⟩
  have hxyz : x₀⁻¹ * z₀⁻¹ * y₀p⁻¹ = 1 := by
    calc x₀⁻¹ * z₀⁻¹ * y₀p⁻¹ = (y₀p * z₀ * x₀)⁻¹ := by group
      _ = (x₀⁻¹ * (x₀ * y₀p * z₀) * x₀)⁻¹ := by group
      _ = 1 := by rw [hxyz₀]; group
  have htr : Transitive x₀⁻¹ z₀⁻¹ y₀p⁻¹ := by
    have hsub : Subgroup.closure ({x₀, y₀p, z₀} : Set (Perm (Fin (d₁ - 1)))) ≤
        Subgroup.closure ({x₀⁻¹, z₀⁻¹, y₀p⁻¹} : Set (Perm (Fin (d₁ - 1)))) := by
      rw [Subgroup.closure_le]; intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({g⁻¹, z₀⁻¹, y₀p⁻¹} : Set _)))
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x₀⁻¹, z₀⁻¹, g⁻¹} : Set _)))
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x₀⁻¹, g⁻¹, y₀p⁻¹} : Set _)))
    intro i j; rcases htr₀ i j with ⟨g, hg, hij⟩; exact ⟨g, hsub hg, hij⟩
  let x := x₀⁻¹; let y := z₀⁻¹; let z := y₀p⁻¹
  set f0 := B₁'.card + C₁''.card + 1
  have hf0_eq : (y₀ ::ₘ (v₁ - 1) ::ₘ C₁'').card + B₁'.card - 1 = f0 := by simp [f0]; omega
  have hs0_eq : d₁ - 1 - f0 = s₁ := by omega
  have hfx : fullCycleType x = f0 ::ₘ Multiset.replicate s₁ 1 := by
    rw [show x = x₀⁻¹ from rfl, fullCycleType_inv, hfx₀, hf0_eq, hs0_eq]
  have hfy : fullCycleType y = B₁' := by rw [show y = z₀⁻¹ from rfl, fullCycleType_inv, hfz₀]
  have hfz : fullCycleType z = y₀ ::ₘ (v₁ - 1) ::ₘ C₁'' := by
    rw [show z = y₀p⁻¹ from rfl, fullCycleType_inv, hfy₀]
  have hzu : oL z u₀ = y₀ := by rw [show z = y₀p⁻¹ from rfl, oL_inv, hyu₀]
  have hxu : oL x (y u₀) = 1 := by
    have hsc : x.SameCycle (y u₀) (x (y u₀)) := sameCycle_of_nat_pow (k := 1) (by simp)
    have h1 : x (y u₀) = z⁻¹ u₀ := by
      have hxy : x * y = z⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
      rw [← hxy, Perm.mul_apply]
    have h2 : z⁻¹ u₀ = y₀p u₀ := inv_inv y₀p ▸ rfl
    rw [oL_of_sameCycle hsc, h1, h2, show x = x₀⁻¹ from rfl, oL_inv, hxu₀]
  have hfz_cons : fullCycleType z = oL z u₀ ::ₘ (v₁ - 1) ::ₘ C₁'' := by rw [hfz, hzu]
  rcases exists_other_elem_of_fullCycleType z u₀ hfz_cons with ⟨a0, hna0, ha0⟩
  have hfx₀' : fullCycleType x₀ = f0 ::ₘ Multiset.replicate s₁ 1 := by rw [hfx₀, hf0_eq, hs0_eq]
  have hny0 : ¬ y₀p.SameCycle a0 u₀ := fun h => hna0 ((sameCycle_inv_iff y₀p a0 u₀).mpr h).symm
  rcases exists_large_face_corner_of_multiTree hxyz₀ htr₀ hfx₀' (by omega) a0 ⟨u₀, hny0⟩ with
    ⟨a, hza_sc0, hxa_f0⟩
  have hza_sc : z.SameCycle a0 a := (sameCycle_inv_iff y₀p a0 a).mpr hza_sc0
  have hza : oL z a = v₁ - 1 := by rw [← oL_of_sameCycle hza_sc, ha0]
  have hna_u : ¬ z.SameCycle u₀ a := fun h => hna0 (h.trans hza_sc.symm)
  have hxa_f0' : oL x (y a) = f0 := by
    have hsc : x.SameCycle (y a) (x (y a)) := sameCycle_of_nat_pow (k := 1) (by simp)
    have h1 : x (y a) = z⁻¹ a := by
      have hxy : x * y = z⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
      rw [← hxy, Perm.mul_apply]
    have h2 : z⁻¹ a = y₀p a := inv_inv y₀p ▸ rfl
    rw [oL_of_sameCycle hsc, h1, h2, show x = x₀⁻¹ from rfl, oL_inv, hxa_f0]
  rcases lift_opB hxyz htr u₀ with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, _, _, hz_ne, _⟩
  let x1 := ext0 x * swap (y u₀).succ (0 : Fin ((d₁ - 1) + 1))
  let y1 := ext0 y
  let z1 := swap u₀.succ (0 : Fin ((d₁ - 1) + 1)) * ext0 z
  have hfx1' : fullCycleType x1 = f0 ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1 := by
    rw [hxu, hfx] at hfx1
    have h2 : fullCycleType x1 + {1} = (f0 ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1) + {1} := by
      rw [hfx1]
      conv_lhs => rw [show s₁ = (s₁ - 1) + 1 by omega, Multiset.replicate_succ]
      simp only [← Multiset.singleton_add]; ac_rfl
    exact add_right_cancel h2
  have hfy1' : fullCycleType y1 = 1 ::ₘ B₁' := by
    rw [hfy1, hfy]; simp only [← Multiset.singleton_add]; abel
  have hfz1' : fullCycleType z1 = (y₀ + 1) ::ₘ (v₁ - 1) ::ₘ C₁'' := by
    rw [hzu, hfz] at hfz1
    have h2 : fullCycleType z1 + {y₀} = ((y₀ + 1) ::ₘ (v₁ - 1) ::ₘ C₁'') + {y₀} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hz1_a : oL z1 a.succ = v₁ - 1 := by rw [(hz_ne a hna_u).1, hza]
  have hx1_a : oL x1 (y1 a.succ) = f0 := by
    have hya' : y1 a.succ = (y a).succ := by simp [y1, ext0_succ]
    rw [hya']
    have hne1 : ¬ (ext0 x).SameCycle (y u₀).succ (y a).succ := fun hsc => by
      have := oL_of_sameCycle ((ext0_sameCycle_succ x (y u₀) (y a)).mp hsc); omega
    have hne2 : ¬ (ext0 x).SameCycle 0 (y a).succ := fun hsc =>
      ext0_not_sameCycle_zero x (y a) hsc.symm
    rw [show x1 = ext0 x * swap (y u₀).succ 0 from rfl,
      oL_mul_swap_other (ext0 x) hne1 hne2, ext0_oL_succ, hxa_f0']
  rcases lift_opB hxyz1 htr1 a.succ with ⟨hxyz2, htr2, hfx2, hfy2, hfz2, hy20, hz20, _, _, _⟩
  let x2 := ext0 x1 * swap (y1 a.succ).succ (0 : Fin ((d₁ - 1) + 1 + 1))
  let y2 := ext0 y1
  let z2 := swap a.succ.succ (0 : Fin ((d₁ - 1) + 1 + 1)) * ext0 z1
  have hfx2' : fullCycleType x2 = (B₁'.card + C₁''.card + 2) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1 := by
    rw [hx1_a, hfx1'] at hfx2
    have h2 : fullCycleType x2 + {f0} =
        ((f0 + 1) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1) + {f0} := by
      rw [hfx2]; simp only [← Multiset.singleton_add]; abel
    have h3 := add_right_cancel h2
    rwa [show f0 + 1 = B₁'.card + C₁''.card + 2 by omega] at h3
  have hfy2' : fullCycleType y2 = 1 ::ₘ 1 ::ₘ B₁' := by
    rw [hfy2, hfy1']; simp only [← Multiset.singleton_add]; abel
  have hfz2' : fullCycleType z2 = v₁ ::ₘ (y₀ + 1) ::ₘ C₁'' := by
    rw [hz1_a, hfz1'] at hfz2
    have h2 : fullCycleType z2 + {v₁ - 1} = (v₁ ::ₘ (y₀ + 1) ::ₘ C₁'') + {v₁ - 1} := by
      rw [hfz2, show v₁ - 1 + 1 = v₁ by omega]
      simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hres : HasEdgeAt ((d₁ - 1) + 1 + 1)
      ((B₁'.card + C₁''.card + 2) ::ₘ 2 ::ₘ Multiset.replicate (s₁ - 1) 1)
      (1 ::ₘ 1 ::ₘ B₁') (v₁ ::ₘ (y₀ + 1) ::ₘ C₁'') 1 v₁ :=
    ⟨x2, y2, z2, 0, hxyz2, htr2, hfx2', hfy2', hfz2', hy20, by rw [hz20, hz1_a]; omega⟩
  exact hasEdgeAt_cast (by omega) hres

/-- Exact `s₁` selector for upgraded `E1` (`3 ≤ w, 4 ≤ v, 8 ≤ w + v, 1 ≤ s`, `vp = v - 1`, `sp = s + 1`):
    guarantees `1 ≤ w₁ < w`, `1 ≤ v₁ < vp`, `3 ≤ w₁ + v₁`, `w₁ + v₁ + 3 ≤ w + vp`, AND
    `(1 ≤ s₁ ∧ 2 ≤ v₁) ∨ (1 ≤ sp - s₁ ∧ 2 ≤ vp - v₁)`! -/
private lemma choose_s1_valid_E1 {f_a s w v sc sb : ℕ}
    (hfa : 2 ≤ f_a) (hs : 1 ≤ s) (hw : 3 ≤ w) (hv : 4 ≤ v) (hwv : 8 ≤ w + v)
    (hsc_lo : f_a + 3 ≤ sc + v) (hsc_hi : sc + 1 ≤ f_a + s)
    (hsb_lo : f_a + (sc + 1 - f_a) ≤ sb + w)
    (hsb_hi : sb + 2 ≤ f_a + min (s + 1) (sc + v - 2 - f_a)) :
    ∃ s1 ≤ s + 1,
      let w₁ := f_a + s1 - 1 - sb
      let v₁ := f_a + s1 - sc
      1 ≤ w₁ ∧ w₁ < w ∧ 1 ≤ v₁ ∧ v₁ < v - 1 ∧
      3 ≤ w₁ + v₁ ∧ w₁ + v₁ + 3 ≤ w + (v - 1) ∧
      sb + w₁ + 1 = f_a + s1 ∧ sc + v₁ = f_a + s1 ∧
      ((1 ≤ s1 ∧ 2 ≤ v₁) ∨ (1 ≤ s + 1 - s1 ∧ 2 ≤ v - 1 - v₁)) := by
  have _ : 2 ≤ f_a := hfa
  obtain ⟨s1_lo, hs1_lo⟩ : ∃ x, x = sc + 1 - f_a := ⟨_, rfl⟩
  obtain ⟨s1_hi, hs1_hi⟩ : ∃ x, x = min (s + 1) (sc + v - 2 - f_a) := ⟨_, rfl⟩
  have hlo_lt_hi : s1_lo + 1 ≤ s1_hi := by
    have : s1_lo ≤ sc + 1 - f_a ∧ sc + 1 - f_a ≤ s1_lo := ⟨hs1_lo.le, hs1_lo.ge⟩
    have : s1_hi ≤ s + 1 ∧ s1_hi ≤ sc + v - 2 - f_a ∧ (s + 1 ≤ sc + v - 2 - f_a → s1_hi = s + 1) ∧
      (sc + v - 2 - f_a ≤ s + 1 → s1_hi = sc + v - 2 - f_a) := by
      refine ⟨hs1_hi ▸ min_le_left _ _, hs1_hi ▸ min_le_right _ _,
        fun h => hs1_hi ▸ min_eq_left h, fun h => hs1_hi ▸ min_eq_right h⟩
    omega
  obtain ⟨lo, hlo⟩ : ∃ x, x = max s1_lo (sb + 2 - f_a) := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ x, x = min s1_hi (sb + w - f_a) := ⟨_, rfl⟩
  have hlo_le_hi : lo ≤ hi := by
    have h1 : lo = s1_lo ∨ lo = sb + 2 - f_a := by rw [hlo]; exact max_choice _ _
    have h2 : hi = s1_hi ∨ hi = sb + w - f_a := by rw [hhi]; exact min_choice _ _
    have hs1_le : s1_lo ≤ sc + 1 - f_a := hs1_lo.le
    have hs2_ge : min (s + 1) (sc + v - 2 - f_a) ≤ s1_hi := hs1_hi.ge
    omega
  have hcheck : ∀ s1, s1_lo ≤ s1 → s1 ≤ s1_hi →
      (1 ≤ s1 ∧ 2 ≤ f_a + s1 - sc) ∨ (1 ≤ s + 1 - s1 ∧ 2 ≤ v - 1 - (f_a + s1 - sc)) := by
    intro s1 h1 h2
    have : s1_hi ≤ s + 1 := hs1_hi ▸ min_le_left _ _
    have : s1_hi ≤ sc + v - 2 - f_a := hs1_hi ▸ min_le_right _ _
    omega
  have hlo_props : s1_lo ≤ lo ∧ sb + 2 - f_a ≤ lo ∧ (lo = s1_lo ∨ lo = sb + 2 - f_a) :=
    ⟨hlo ▸ le_max_left _ _, hlo ▸ le_max_right _ _, by rw [hlo]; exact max_choice _ _⟩
  have hhi_props : hi ≤ s1_hi ∧ hi ≤ sb + w - f_a :=
    ⟨hhi ▸ min_le_left _ _, hhi ▸ min_le_right _ _⟩
  have hs1hi_le1 : s1_hi ≤ s + 1 := hs1_hi ▸ min_le_left _ _
  have hs1hi_le2 : s1_hi ≤ sc + v - 2 - f_a := hs1_hi ▸ min_le_right _ _
  by_cases hbad : f_a + lo - 1 - sb = 1 ∧ f_a + lo - sc = 1
  · refine ⟨lo + 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, hcheck (lo + 1) (by omega) (by omega)⟩
  · refine ⟨lo, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, hcheck lo (by omega) (by omega)⟩

/-- Helper for `realizable_E1_of_6ineq`: T1-lifted gluing branch. -/
private lemma realizable_E1_glue_T1 {d f_a f_b s w v s1 w₁ v₁ kb kc : ℕ}
    {b c Sb1 Sb2 Sc1 Sc2 : Multiset ℕ} {Lb Lc : List ℕ}
    (hd : d = f_a + f_b + 2 + s) (hfa : 3 ≤ f_a) (hfb : 3 ≤ f_b)
    (hs1_le : s1 ≤ s + 1) (hs1_1 : 1 ≤ s1)
    (hw1_1 : 1 ≤ w₁) (hw1_lt : w₁ < w) (hv1_2 : 2 ≤ v₁) (hv1_lt : v₁ < v - 1)
    (hwv1 : 3 ≤ w₁ + v₁) (hwv2 : w₁ + v₁ + 3 ≤ w + (v - 1))
    (hsb_eq : Sb1.sum + w₁ + 1 = f_a + s1) (hsc_eq : Sc1.sum + v₁ = f_a + s1)
    (hcard : b.card + c.card = f_a + f_b + 1) (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hK : kb + kc = f_a - 2)
    (hLb_sp : (Lb : Multiset ℕ) = Sb1 + Sb2) (hSb1_card : Sb1.card = kb)
    (hLc_sp : (Lc : Multiset ℕ) = Sc1 + Sc2) (hSc1_card : Sc1.card = kc)
    (hSb1_pos : ∀ x ∈ Sb1, 0 < x) (hSb2_pos : ∀ x ∈ Sb2, 0 < x)
    (hSc1_ge2 : ∀ y ∈ Sc1, 2 ≤ y) (hSc2_ge2 : ∀ y ∈ Sc2, 2 ≤ y) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_card_eq : Lb.length + 4 = b.card := by
    have := congrArg Multiset.card hb_eq; simp at this; omega
  have hc_card_eq : Lc.length + 1 = c.card := by
    have := congrArg Multiset.card hc_eq; simp at this; omega
  have hSb2_card : Sb2.card + kb = Lb.length := by
    have := congrArg Multiset.card hLb_sp; simp [hSb1_card] at this; omega
  have hSc2_card : Sc2.card + kc = Lc.length := by
    have := congrArg Multiset.card hLc_sp; simp [hSc1_card] at this; omega
  have hSb2_sum : Sb1.sum + Sb2.sum + w + 3 = d := by
    have h1 := congrArg Multiset.sum hb_eq; have h2 := congrArg Multiset.sum hLb_sp
    simp at h1 h2; omega
  have hSc2_sum : Sc1.sum + Sc2.sum + v = d := by
    have h1 := congrArg Multiset.sum hc_eq; have h2 := congrArg Multiset.sum hLc_sp
    simp at h1 h2; omega
  have hT1 := multiTree_edgeAt_lift_p2 (d₁ := f_a + s1) (w₁ := w₁) (v₁ := v₁)
    (B₁' := 1 ::ₘ Sb1) (C₁' := Sc1)
    (by simp [hSb1_card, hSc1_card]; omega) hw1_1 hv1_2 hwv1
    (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ Nat.one_pos) (hSb1_pos x))
    hSc1_ge2
    (by simp only [Multiset.sum_cons]; omega) (by omega)
    (by simp only [Multiset.card_cons, hSb1_card, hSc1_card]; omega)
    (Multiset.mem_cons_self 1 _)
  have hT2 : HasMultiTreeEdgeAt (f_b + (s + 1 - s1)) ((w - w₁) ::ₘ 1 ::ₘ Sb2) ((v - 1 - v₁) ::ₘ Sc2)
      (w - w₁) (v - 1 - v₁) :=
    universal_multiTree_edgeAt (f_b + (s + 1 - s1)) (by simp; omega) (by omega) (by omega) (by omega)
      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ Nat.one_pos) (hSb2_pos x))
      (fun y hy => by have := hSc2_ge2 y hy; omega)
      (by simp only [Multiset.sum_cons]; omega) (by omega)
      (by simp only [Multiset.card_cons]; omega) (Or.inl (Multiset.mem_cons_self 1 _))
  rcases glue_2edge_gen hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hdim : f_a + s1 + 1 + (f_b + (s + 1 - s1)) = d := by omega
  subst hdim
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have hf1_eq : (1 ::ₘ Sb1).card + Sc1.card + 1 = f_a := by simp [hSb1_card, hSc1_card]; omega
    have hf2_eq : (1 ::ₘ Sb2).card + Sc2.card + 1 = f_b := by simp; omega
    rw [hf1_eq, hf2_eq, show f_a + s1 - f_a - 1 = s1 - 1 by omega,
        show f_b + (s + 1 - s1) - f_b = s + 1 - s1 by omega]
    have hrep : Multiset.replicate (s1 - 1) 1 + Multiset.replicate (s + 1 - s1) 1 = Multiset.replicate s 1 := by
      rw [← Multiset.replicate_add, show (s1 - 1) + (s + 1 - s1) = s by omega]
    calc (f_a ::ₘ 2 ::ₘ Multiset.replicate (s1 - 1) 1) + (f_b ::ₘ Multiset.replicate (s + 1 - s1) 1)
        = f_a ::ₘ f_b ::ₘ 2 ::ₘ (Multiset.replicate (s1 - 1) 1 + Multiset.replicate (s + 1 - s1) 1) := by
            simp only [← Multiset.singleton_add]; abel
      _ = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 := by rw [hrep]
  · rw [hfy, hb_eq, hLb_sp, show w₁ + (w - w₁) = w by omega]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, hc_eq, hLc_sp, show v₁ + 1 + (v - 1 - v₁) = v by omega]

/-- Helper for `realizable_E1_of_6ineq`: T2-lifted gluing branch. -/
private lemma realizable_E1_glue_T2 {d f_a f_b s w v s1 w₁ v₁ kb kc : ℕ}
    {b c Sb1 Sb2 Sc1 Sc2 : Multiset ℕ} {Lb Lc : List ℕ}
    (hd : d = f_a + f_b + 2 + s) (hfa : 3 ≤ f_a) (hfb : 3 ≤ f_b)
    (hs1_le : s1 ≤ s + 1) (hs2_1 : 1 ≤ s + 1 - s1)
    (hw1_1 : 1 ≤ w₁) (hw1_lt : w₁ < w) (hv1_1 : 1 ≤ v₁) (hv2_2 : 2 ≤ v - 1 - v₁)
    (hwv1 : 3 ≤ w₁ + v₁)
    (hsb_eq : Sb1.sum + w₁ + 1 = f_a + s1) (hsc_eq : Sc1.sum + v₁ = f_a + s1)
    (hcard : b.card + c.card = f_a + f_b + 1) (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hK : kb + kc = f_a - 2)
    (hLb_sp : (Lb : Multiset ℕ) = Sb1 + Sb2) (hSb1_card : Sb1.card = kb)
    (hLc_sp : (Lc : Multiset ℕ) = Sc1 + Sc2) (hSc1_card : Sc1.card = kc)
    (hSb1_pos : ∀ x ∈ Sb1, 0 < x) (hSb2_pos : ∀ x ∈ Sb2, 0 < x)
    (hSc1_ge2 : ∀ y ∈ Sc1, 2 ≤ y) (hSc2_ge2 : ∀ y ∈ Sc2, 2 ≤ y) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_card_eq : Lb.length + 4 = b.card := by
    have := congrArg Multiset.card hb_eq; simp at this; omega
  have hc_card_eq : Lc.length + 1 = c.card := by
    have := congrArg Multiset.card hc_eq; simp at this; omega
  have hSb2_card : Sb2.card + kb = Lb.length := by
    have := congrArg Multiset.card hLb_sp; simp [hSb1_card] at this; omega
  have hSc2_card : Sc2.card + kc = Lc.length := by
    have := congrArg Multiset.card hLc_sp; simp [hSc1_card] at this; omega
  have hSb2_sum : Sb1.sum + Sb2.sum + w + 3 = d := by
    have h1 := congrArg Multiset.sum hb_eq; have h2 := congrArg Multiset.sum hLb_sp
    simp at h1 h2; omega
  have hSc2_sum : Sc1.sum + Sc2.sum + v = d := by
    have h1 := congrArg Multiset.sum hc_eq; have h2 := congrArg Multiset.sum hLc_sp
    simp at h1 h2; omega
  have hT2 := multiTree_edgeAt_lift_p2 (d₁ := f_b + (s + 1 - s1)) (w₁ := w - w₁) (v₁ := v - 1 - v₁)
    (B₁' := 1 ::ₘ Sb2) (C₁' := Sc2)
    (by simp; omega) (by omega) hv2_2 (by omega)
    (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ Nat.one_pos) (hSb2_pos x))
    hSc2_ge2
    (by simp only [Multiset.sum_cons]; omega) (by omega)
    (by simp only [Multiset.card_cons]; omega)
    (Multiset.mem_cons_self 1 _)
  have hT1 : HasMultiTreeEdgeAt (f_a + s1) (w₁ ::ₘ 1 ::ₘ Sb1) (v₁ ::ₘ Sc1) w₁ v₁ :=
    universal_multiTree_edgeAt (f_a + s1) (by simp [hSb1_card, hSc1_card]; omega) hw1_1 hv1_1 hwv1
      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ Nat.one_pos) (hSb1_pos x))
      (fun y hy => by have := hSc1_ge2 y hy; omega)
      (by simp only [Multiset.sum_cons]; omega) (by omega)
      (by simp only [Multiset.card_cons, hSb1_card, hSc1_card]; omega)
      (Or.inl (Multiset.mem_cons_self 1 _))
  rcases glue_2edge_gen hT2 hT1 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hdim : f_b + (s + 1 - s1) + 1 + (f_a + s1) = d := by omega
  subst hdim
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have hf2_eq : (1 ::ₘ Sb2).card + Sc2.card + 1 = f_b := by simp; omega
    have hf1_eq : (1 ::ₘ Sb1).card + Sc1.card + 1 = f_a := by simp [hSb1_card, hSc1_card]; omega
    rw [hf2_eq, hf1_eq, show f_b + (s + 1 - s1) - f_b - 1 = s - s1 by omega,
        show f_a + s1 - f_a = s1 by omega]
    have hrep : Multiset.replicate (s - s1) 1 + Multiset.replicate s1 1 = Multiset.replicate s 1 := by
      rw [← Multiset.replicate_add, show (s - s1) + s1 = s by omega]
    calc (f_b ::ₘ 2 ::ₘ Multiset.replicate (s - s1) 1) + (f_a ::ₘ Multiset.replicate s1 1)
        = f_a ::ₘ f_b ::ₘ 2 ::ₘ (Multiset.replicate (s - s1) 1 + Multiset.replicate s1 1) := by
            simp only [← Multiset.singleton_add]; abel
      _ = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 := by rw [hrep]
  · rw [hfy, hb_eq, hLb_sp, show (w - w₁) + w₁ = w by omega]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, hc_eq, hLc_sp, show (v - 1 - v₁) + 1 + v₁ = v by omega]; simp only [← Multiset.singleton_add]; abel

/-- Upgraded `E1` 6-inequality Helly driver (`3 ≤ w, 4 ≤ v, 8 ≤ w + v, 1 ≤ s, 3 ≤ f_a, 3 ≤ f_b`):
    requires ZERO gap restriction on `Lb` (only `maxGapOk (w - 1) Lb`, automatic for every `b`!). -/
private lemma realizable_E1_of_6ineq {d f_a f_b s w v kb kc : ℕ}
    {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hd : d = f_a + f_b + 2 + s) (hfa : 3 ≤ f_a) (hfb : 3 ≤ f_b) (hs : 1 ≤ s)
    (hw : 3 ≤ w) (hv : 4 ≤ v) (hwv : 8 ≤ w + v)
    (hcard : b.card + c.card = f_a + f_b + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_pos : ∀ x ∈ b, 0 < x) (hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hkb_le : kb ≤ Lb.length) (hkc_le : kc ≤ Lc.length) (hK : kb + kc = f_a - 2)
    (h1 : f_a + 1 ≤ maxSum Lb kb + w)
    (h2 : minSum Lc kc + 1 ≤ f_a + s)
    (h3 : minSum Lc kc + 1 ≤ maxSum Lb kb + w)
    (h4 : minSum Lb kb + 2 ≤ f_a + s)
    (h5 : f_a + 3 ≤ maxSum Lc kc + v)
    (h6 : minSum Lb kb + 4 ≤ maxSum Lc kc + v) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLb_pos : ∀ x ∈ Lb, 1 ≤ x := fun x hx =>
    hb_pos x (hb_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)))))
  have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
    hc_ge2 y (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy))
  have hgapB : maxGapOk (w - 1) Lb := maxGapOk_of_pos_le hLb_pos hLb_le
  have hgapC : maxGapOk (v - 2) Lc :=
    maxGapOk_of_ge2_le (by omega) (fun y hy => ⟨hLc_ge2 y hy, hLc_le y hy⟩)
  have hmb_le_Mb : minSum Lb kb ≤ maxSum Lb kb := minSum_le_maxSum hLb_sort hkb_le
  obtain ⟨L_sc, hL_sc⟩ : ∃ x, x = max (f_a + 3 - v) (minSum Lb kb + 4 - v) := ⟨_, rfl⟩
  obtain ⟨R_sc, hR_sc⟩ : ∃ x, x = min (f_a + s - 1) (maxSum Lb kb + w - 1) := ⟨_, rfl⟩
  have hL_le_R : L_sc ≤ R_sc := by
    rw [hL_sc, hR_sc, max_le_iff, le_min_iff, le_min_iff]; omega
  have hmc_le_R : minSum Lc kc ≤ R_sc := by rw [hR_sc, le_min_iff]; omega
  have hL_le_Mc : L_sc ≤ maxSum Lc kc := by rw [hL_sc, max_le_iff]; omega
  have hC_step : L_sc ≤ minSum Lc kc ∨ maxSum Lc kc ≤ R_sc ∨ v - 2 ≤ R_sc - L_sc + 1 := by
    by_cases h0 : L_sc = 0
    · left; rw [h0]; exact Nat.zero_le _
    · right; right
      have hL_ch : L_sc = f_a + 3 - v ∨ L_sc = minSum Lb kb + 4 - v := by rw [hL_sc]; exact max_choice _ _
      have hR_ch : R_sc = f_a + s - 1 ∨ R_sc = maxSum Lb kb + w - 1 := by rw [hR_sc]; exact min_choice _ _
      omega
  rcases discrete_ivt_sorted hLc_sort hgapC hkc_le hL_le_R hmc_le_R hL_le_Mc hC_step with
    ⟨Sc1, Sc2, hLc_sp, hSc1_card, hsc_lo, hsc_hi⟩
  have hsc_lo1 : f_a + 3 ≤ Sc1.sum + v := by rw [hL_sc, max_le_iff] at hsc_lo; omega
  have hsc_lo2 : minSum Lb kb + 4 ≤ Sc1.sum + v := by rw [hL_sc, max_le_iff] at hsc_lo; omega
  have hsc_hi1 : Sc1.sum + 1 ≤ f_a + s := by rw [hR_sc, le_min_iff] at hsc_hi; omega
  have hsc_hi2 : Sc1.sum + 1 ≤ maxSum Lb kb + w := by rw [hR_sc, le_min_iff] at hsc_hi; omega
  obtain ⟨s1_lo, hs1_lo⟩ : ∃ x, x = Sc1.sum + 1 - f_a := ⟨_, rfl⟩
  obtain ⟨s1_hi, hs1_hi⟩ : ∃ x, x = min (s + 1) (Sc1.sum + v - 2 - f_a) := ⟨_, rfl⟩
  have hslo_lt : s1_lo + 1 ≤ s1_hi := by rw [hs1_lo, hs1_hi, le_min_iff]; omega
  obtain ⟨L_sb, hL_sb⟩ : ∃ x, x = f_a + s1_lo - w := ⟨_, rfl⟩
  obtain ⟨R_sb, hR_sb⟩ : ∃ x, x = f_a + s1_hi - 2 := ⟨_, rfl⟩
  have hB_step : L_sb ≤ minSum Lb kb ∨ maxSum Lb kb ≤ R_sb ∨ w - 1 ≤ R_sb - L_sb + 1 := by
    by_cases h0 : L_sb = 0
    · left; rw [h0]; exact Nat.zero_le _
    · right; right; omega
  have hB_ivt := discrete_ivt_sorted hLb_sort hgapB hkb_le (A := L_sb) (B := R_sb)
    (by omega)
    (by rw [hR_sb, hs1_hi]; have : min (s + 1) (Sc1.sum + v - 2 - f_a) = s + 1 ∨
        min (s + 1) (Sc1.sum + v - 2 - f_a) = Sc1.sum + v - 2 - f_a := min_choice _ _; omega)
    (by rw [hL_sb, hs1_lo]; omega) hB_step
  rcases hB_ivt with ⟨Sb1, Sb2, hLb_sp, hSb1_card, hsb_lo, hsb_hi⟩
  rcases choose_s1_valid_E1 (sb := Sb1.sum) (by omega) hs hw hv hwv hsc_lo1 hsc_hi1
    (by rw [hL_sb, hs1_lo] at hsb_lo; omega)
    (by rw [hR_sb, hs1_hi] at hsb_hi; omega) with
    ⟨s1, hs1_le, hw1_1, hw1_lt, hv1_1, hv1_lt, hwv1, hwv2, hsb_eq, hsc_eq, hlift_side⟩
  have hSb1_pos : ∀ x ∈ Sb1, 0 < x := fun x hx =>
    hLb_pos x (Multiset.mem_coe.mp (hLb_sp ▸ Multiset.mem_add.mpr (Or.inl hx)))
  have hSb2_pos : ∀ x ∈ Sb2, 0 < x := fun x hx =>
    hLb_pos x (Multiset.mem_coe.mp (hLb_sp ▸ Multiset.mem_add.mpr (Or.inr hx)))
  have hSc1_ge2 : ∀ y ∈ Sc1, 2 ≤ y := fun y hy =>
    hLc_ge2 y (Multiset.mem_coe.mp (hLc_sp ▸ Multiset.mem_add.mpr (Or.inl hy)))
  have hSc2_ge2 : ∀ y ∈ Sc2, 2 ≤ y := fun y hy =>
    hLc_ge2 y (Multiset.mem_coe.mp (hLc_sp ▸ Multiset.mem_add.mpr (Or.inr hy)))
  rcases hlift_side with ⟨hs1_1, hv1_2⟩ | ⟨hs2_1, hv2_2⟩
  · exact realizable_E1_glue_T1 hd hfa hfb hs1_le hs1_1 hw1_1 hw1_lt hv1_2 hv1_lt hwv1 hwv2
      hsb_eq hsc_eq hcard hb_sum hc_sum hb_eq hc_eq hK hLb_sp hSb1_card hLc_sp hSc1_card
      hSb1_pos hSb2_pos hSc1_ge2 hSc2_ge2
  · exact realizable_E1_glue_T2 hd hfa hfb hs1_le hs2_1 hw1_1 hw1_lt hv1_1 hv2_2 hwv1
      hsb_eq hsc_eq hcard hb_sum hc_sum hb_eq hc_eq hK hLb_sp hSb1_card hLc_sp hSc1_card
      hSb1_pos hSb2_pos hSc1_ge2 hSc2_ge2

/-- Exact `s₁' = 0` driver for `res2_C1` (primarily for `C = 3^k` with `f_a ≡ 0 mod 3, s = 1`):
    sets `v₁ = v - 1`, `v₂ = 1`, `sc = f_a - v`, `w₁ = f_a - sb ∈ [1 .. w - 2]`. -/
private lemma realizable_res2_C1_s0 {d f_a f_b s w v kb kc : ℕ}
    {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hd : d = f_a + f_b + 2 + s) (hfa : 4 ≤ f_a) (hfb : 3 ≤ f_b) (hs : 1 ≤ s)
    (hw : 3 ≤ w) (hv : 3 ≤ v)
    (hcard : b.card + c.card = f_a + f_b + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_pos : ∀ x ∈ b, 0 < x) (hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (hK : kb + kc = f_a - 3)
    (Sc1 Sc2 Sb1 Sb2 : Multiset ℕ)
    (hLc_sp : (Lc : Multiset ℕ) = Sc1 + Sc2) (hSc1_card : Sc1.card = kc) (hSc1_sum : Sc1.sum + v = f_a)
    (hLb_sp : (Lb : Multiset ℕ) = Sb1 + Sb2) (hSb1_card : Sb1.card = kb)
    (hsb_lo : f_a + 2 ≤ Sb1.sum + w) (hsb_hi : Sb1.sum + 1 ≤ f_a) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ : 3 ≤ w := hw
  have hLb_pos : ∀ x ∈ Lb, 1 ≤ x := fun x hx =>
    hb_pos x (hb_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)))))
  have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
    hc_ge2 y (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)))
  have hSb1_pos : ∀ x ∈ Sb1, 0 < x := fun x hx =>
    hLb_pos x (Multiset.mem_coe.mp (hLb_sp ▸ Multiset.mem_add.mpr (Or.inl hx)))
  have hSb2_pos : ∀ x ∈ Sb2, 0 < x := fun x hx =>
    hLb_pos x (Multiset.mem_coe.mp (hLb_sp ▸ Multiset.mem_add.mpr (Or.inr hx)))
  have hSc1_ge2 : ∀ y ∈ Sc1, 2 ≤ y := fun y hy =>
    hLc_ge2 y (Multiset.mem_coe.mp (hLc_sp ▸ Multiset.mem_add.mpr (Or.inl hy)))
  have hSc2_pos : ∀ y ∈ Sc2, 0 < y := fun y hy => by
    have := hLc_ge2 y (Multiset.mem_coe.mp (hLc_sp ▸ Multiset.mem_add.mpr (Or.inr hy))); omega
  set w₁ := f_a - Sb1.sum
  set d₁_in := f_a + 1
  set d₂ := f_b + s
  have hT1 := multiTree_edgeAt_lift_other_p2_y3 (s₁ := 1) le_rfl
    (d₁ := d₁_in) (w₁ := w₁) (v₁ := v - 1) (B₁' := 1 ::ₘ Sb1) (C₁'' := Sc1)
    (by omega) (by omega) (by omega)
    (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ Nat.one_pos) (hSb1_pos x))
    hSc1_ge2
    (by simp only [Multiset.sum_cons, d₁_in]; omega)
    (by simp only [d₁_in]; omega)
    (by simp only [Multiset.card_cons, hSb1_card, hSc1_card, d₁_in]; omega)
    (by simp only [Multiset.card_cons, hSb1_card, hSc1_card, d₁_in]; omega)
    (Multiset.mem_cons_self 1 _)
  have hb_card_eq : Lb.length + 4 = b.card := by
    have := congrArg Multiset.card hb_eq; simp at this; omega
  have hc_card_eq : Lc.length + 2 = c.card := by
    have := congrArg Multiset.card hc_eq; simp at this; omega
  have hSb2_card : Sb2.card + kb = Lb.length := by
    have := congrArg Multiset.card hLb_sp; simp [hSb1_card] at this; omega
  have hSc2_card : Sc2.card + kc = Lc.length := by
    have := congrArg Multiset.card hLc_sp; simp [hSc1_card] at this; omega
  have hSb2_sum : Sb1.sum + Sb2.sum + w + 3 = d := by
    have h1 := congrArg Multiset.sum hb_eq; have h2 := congrArg Multiset.sum hLb_sp
    simp at h1 h2; omega
  have hSc2_sum : Sc1.sum + Sc2.sum + v + 3 = d := by
    have h1 := congrArg Multiset.sum hc_eq; have h2 := congrArg Multiset.sum hLc_sp
    simp at h1 h2; omega
  have hT2 : HasMultiTreeEdgeAt d₂ ((w - w₁) ::ₘ 1 ::ₘ Sb2) (1 ::ₘ Sc2) (w - w₁) 1 :=
    universal_multiTree_edgeAt d₂ (by simp; omega) (by omega) (by omega) (by omega)
      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ Nat.one_pos) (hSb2_pos x))
      hSc2_pos
      (by simp only [Multiset.sum_cons, d₂]; omega) (by simp only [d₂]; omega)
      (by simp only [Multiset.card_cons, d₂]; omega) (Or.inl (Multiset.mem_cons_self 1 _))
  rcases glue_2edge_gen hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hdim : d₁_in + 1 + d₂ = d := by simp only [d₁_in, d₂]; omega
  subst hdim
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have hf1_eq : (1 ::ₘ Sb1).card + Sc1.card + 2 = f_a := by simp [hSb1_card, hSc1_card]; omega
    have hf2_eq : (1 ::ₘ Sb2).card + Sc2.card + 1 = f_b := by simp; omega
    have hs2_eq : d₂ - f_b = s := by simp [d₂]
    rw [hf1_eq, hf2_eq, hs2_eq, show 1 - 1 = 0 by rfl, Multiset.replicate_zero]
    simp only [← Multiset.singleton_add]; abel
  · rw [hfy, hb_eq, hLb_sp, show w₁ + (w - w₁) = w by omega]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, hc_eq, hLc_sp, show (v - 1) + 1 = v by omega]; simp only [← Multiset.singleton_add]; abel

/-- Direct driver for `w₁ = 1, v₁ ∈ [2 .. v - 1]`, lifting `y_lift ∈ c.erase v` (`y_lift ≥ 4`)
    via `lift_other_w1_y4` + `glue_2edge_gen`. -/
private lemma realizable_w1eq1_y4 {d f_a f_b s w v y_lift kb kc : ℕ}
    {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hd : d = f_a + f_b + 2 + s) (hfa : 4 ≤ f_a) (hfb : 3 ≤ f_b) (hs : 1 ≤ s)
    (hw : 3 ≤ w) (hv : 4 ≤ v) (hyl : 4 ≤ y_lift)
    (hcard : b.card + c.card = f_a + f_b + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_pos : ∀ x ∈ b, 0 < x) (hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ y_lift ::ₘ (Lc : Multiset ℕ))
    (hK : kb + kc = f_a - 3)
    (Sc1 Sc2 Sb1 Sb2 : Multiset ℕ)
    (hLc_sp : (Lc : Multiset ℕ) = Sc1 + Sc2) (hSc1_card : Sc1.card = kc)
    (hLb_sp : (Lb : Multiset ℕ) = Sb1 + Sb2) (hSb1_card : Sb1.card = kb)
    (hsb_lo : f_a ≤ Sb1.sum + 1) (hsb_hi : Sb1.sum + 1 ≤ f_a + s)
    (hv1_lo : Sc1.sum + y_lift ≤ Sb1.sum + 1) (hv1_hi : Sb1.sum + 4 ≤ Sc1.sum + y_lift + v) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ : 4 ≤ v := hv
  have hLb_pos : ∀ x ∈ Lb, 1 ≤ x := fun x hx =>
    hb_pos x (hb_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)))))
  have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
    hc_ge2 y (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)))
  have hSb1_pos : ∀ x ∈ Sb1, 0 < x := fun x hx =>
    hLb_pos x (Multiset.mem_coe.mp (hLb_sp ▸ Multiset.mem_add.mpr (Or.inl hx)))
  have hSb2_pos : ∀ x ∈ Sb2, 0 < x := fun x hx =>
    hLb_pos x (Multiset.mem_coe.mp (hLb_sp ▸ Multiset.mem_add.mpr (Or.inr hx)))
  have hSc1_ge2 : ∀ y ∈ Sc1, 2 ≤ y := fun y hy =>
    hLc_ge2 y (Multiset.mem_coe.mp (hLc_sp ▸ Multiset.mem_add.mpr (Or.inl hy)))
  have hSc2_pos : ∀ y ∈ Sc2, 0 < y := fun y hy => by
    have := hLc_ge2 y (Multiset.mem_coe.mp (hLc_sp ▸ Multiset.mem_add.mpr (Or.inr hy))); omega
  set d₁_in := 2 + Sb1.sum
  set v₁ := 3 + Sb1.sum - y_lift - Sc1.sum
  set s1 := d₁_in - f_a
  set d₂ := f_b + (s + 1 - s1)
  have hT1 := lift_other_w1_y4 (d₁ := d₁_in) (v₁ := v₁) (y₀ := y_lift - 1) (s₁ := s1)
    (B₁' := 1 ::ₘ Sb1) (C₁'' := Sc1)
    (by omega) (by omega) (by omega)
    (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ Nat.one_pos) (hSb1_pos x))
    hSc1_ge2
    (by simp only [Multiset.sum_cons, d₁_in]; omega)
    (by simp only [d₁_in, v₁]; omega)
    (by simp only [Multiset.card_cons, hSb1_card, hSc1_card, s1]; omega)
    (by simp only [Multiset.card_cons, hSb1_card, hSc1_card, d₁_in]; omega)
    (Multiset.mem_cons_self 1 _)
  rw [show (1 ::ₘ Sb1).card + Sc1.card + 2 = f_a by simp [hSb1_card, hSc1_card]; omega,
      show y_lift - 1 + 1 = y_lift by omega] at hT1
  have hb_card_eq : Lb.length + 4 = b.card := by
    have := congrArg Multiset.card hb_eq; simp at this; omega
  have hc_card_eq : Lc.length + 2 = c.card := by
    have := congrArg Multiset.card hc_eq; simp at this; omega
  have hSb2_card : Sb2.card + kb = Lb.length := by
    have := congrArg Multiset.card hLb_sp; simp [hSb1_card] at this; omega
  have hSc2_card : Sc2.card + kc = Lc.length := by
    have := congrArg Multiset.card hLc_sp; simp [hSc1_card] at this; omega
  have hSb2_sum : Sb1.sum + Sb2.sum + w + 3 = d := by
    have h1 := congrArg Multiset.sum hb_eq; have h2 := congrArg Multiset.sum hLb_sp
    simp at h1 h2; omega
  have hSc2_sum : Sc1.sum + Sc2.sum + v + y_lift = d := by
    have h1 := congrArg Multiset.sum hc_eq; have h2 := congrArg Multiset.sum hLc_sp
    simp at h1 h2; omega
  have hT2 : HasMultiTreeEdgeAt d₂ ((w - 1) ::ₘ 1 ::ₘ Sb2) ((v - v₁) ::ₘ Sc2) (w - 1) (v - v₁) :=
    universal_multiTree_edgeAt d₂ (by simp; omega) (by omega) (by omega) (by omega)
      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ Nat.one_pos) (hSb2_pos x))
      hSc2_pos
      (by simp only [Multiset.sum_cons, d₂, d₁_in, s1]; omega)
      (by simp only [d₂, d₁_in, v₁, s1]; omega)
      (by simp only [Multiset.card_cons, d₂]; omega) (Or.inl (Multiset.mem_cons_self 1 _))
  rcases glue_2edge_gen hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hdim : d₁_in + 1 + d₂ = d := by simp only [d₁_in, d₂, s1]; omega
  subst hdim
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have hf2_eq : (1 ::ₘ Sb2).card + Sc2.card + 1 = f_b := by simp; omega
    have hs2_eq : d₂ - f_b = s + 1 - s1 := by simp [d₂]
    rw [hf2_eq, hs2_eq]
    have hrep : Multiset.replicate (s1 - 1) 1 + Multiset.replicate (s + 1 - s1) 1 = Multiset.replicate s 1 := by
      rw [← Multiset.replicate_add, show (s1 - 1) + (s + 1 - s1) = s by simp [s1, d₁_in]; omega]
    calc (f_a ::ₘ 2 ::ₘ Multiset.replicate (s1 - 1) 1) + (f_b ::ₘ Multiset.replicate (s + 1 - s1) 1)
        = f_a ::ₘ f_b ::ₘ 2 ::ₘ (Multiset.replicate (s1 - 1) 1 + Multiset.replicate (s + 1 - s1) 1) := by
            simp only [← Multiset.singleton_add]; abel
      _ = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 := by rw [hrep]
  · rw [hfy, hb_eq, hLb_sp, show 1 + (w - 1) = w by omega]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, hc_eq, hLc_sp, show v₁ + (v - v₁) = v by omega]; simp only [← Multiset.singleton_add]; abel

private lemma maxSum_replicate_eq {L : List ℕ} {x k : ℕ}
    (hrep : L = List.replicate L.length x) (hk : k ≤ L.length) :
    maxSum L k = k * x := by
  unfold maxSum
  conv_lhs => rw [hrep]
  rw [List.length_replicate, List.drop_replicate, List.sum_replicate, smul_eq_mul,
    show L.length - (L.length - k) = k by omega]

private lemma minSum_replicate_eq {L : List ℕ} {x k : ℕ}
    (hrep : L = List.replicate L.length x) (hk : k ≤ L.length) :
    minSum L k = k * x := by
  unfold minSum
  conv_lhs => rw [hrep]
  rw [List.take_replicate, min_eq_left hk, List.sum_replicate, smul_eq_mul]

private lemma sum_replicate_eq {L : List ℕ} {x : ℕ}
    (hrep : L = List.replicate L.length x) :
    L.sum = L.length * x := by
  conv_lhs => rw [hrep]
  rw [List.sum_replicate, smul_eq_mul]

private lemma count_eq_length_of_all {L : List ℕ} {x : ℕ}
    (hall : ∀ y ∈ L, y = x) : L.count x = L.length := by
  have hrep : L = List.replicate L.length x := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
  conv_lhs => rw [hrep]
  exact List.count_replicate_self

private lemma take_succ_eq_cons_tail {L : List ℕ} {k : ℕ} (hpos : 0 < L.length) :
    L.take (k + 1) = L[0]'hpos :: (L.take (k + 1)).tail := by
  cases L with
  | nil => simp at hpos
  | cons u r => simp

private lemma getElem_tail_take {L : List ℕ} {k i : ℕ} (hi : i < (L.take (k + 1)).tail.length) :
    ((L.take (k + 1)).tail)[i]'hi = L[i + 1]'(by simp at hi; omega) := by
  cases L with
  | nil => simp at hi
  | cons u r => simp

/-- Close ALL `B = (3^{2m}, 1^3)` with `q = 5 * r₁ + 6`, `t = 5 * r₂ + 6` (`r₁ + r₂ + 2 = m`),
    for any `c = v ::ₘ (Multiset.replicate (3 * r₂ + 3) 2 + C₂')` with `4 ≤ v`, `∀ y ∈ C₂', 2 ≤ y`,
    via `HasC2List (6 * r₂ + 8) t 2 r₂` + `universal_multiTree_edgeAt (6 * r₁ + 7)`. -/
private lemma realizable_b3a_c_split {d q t s m r₁ r₂ v : ℕ} {c C₂' : Multiset ℕ}
    (hm : m = r₁ + r₂ + 2) (hd : d = 6 * m + 3)
    (hq : q = 5 * r₁ + 6) (ht : t = 5 * r₂ + 6) (hs : s = m - 1) (hv : 4 ≤ v)
    (hc_eq : c = v ::ₘ (Multiset.replicate (3 * r₂ + 3) 2 + C₂'))
    (hC2_ge2 : ∀ y ∈ C₂', 2 ≤ y) (hC2_card : C₂'.card = 3 * r₁ + 2)
    (hC2_sum : (v - 2) + C₂'.sum = 6 * r₁ + 7) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate (2 * m) 3 + Multiset.replicate 3 1 ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
  let C1 : List ℕ := [3, 3]
  let P1' : List ℕ := 1 :: List.replicate (2 * r₂) 3
  let P1 : List ℕ := 1 :: P1'
  have hP1_ev : (P1.filter (fun x => decide (Even x))).length = 0 := by
    have h3f : decide (Even (3 : ℕ)) = false := by decide
    have hrep : ∀ k : ℕ, (List.replicate k 3).filter (fun x => decide (Even x)) = [] := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, h3f, ih]
    simp [P1, P1', hrep]
  have hC1_odd : (C1.filter (fun x => decide (Odd x))).length = 2 := by decide
  have hc2 : HasC2List (t + 2 + r₂) t 2 r₂ C1 (1 :: P1') [] :=
    hasC2_of_CPQ (p := t) (q := 2) (s := r₂) (lp := r₂) (lq := 0) (dpP := 2 * r₂) (dpQ := 0)
      (C := C1) (P := P1) (Q := [])
      (by simp [C1])
      (fun x hx => by simp [C1] at hx; omega)
      (fun x hx => by
        simp only [P1, P1', List.mem_cons, List.mem_replicate] at hx
        rcases hx with rfl | rfl | ⟨_, rfl⟩ <;> omega)
      (fun _ hx => by simp at hx)
      (by omega) (by simp [C1, P1, P1']; omega) (by simp [C1])
      (fun h => by simp [P1] at h) (fun _ => by simp [P1, P1'])
      (fun _ => rfl) (fun h => absurd rfl h)
      (by rw [hP1_ev]; omega)
      (by simp [P1, P1', List.sum_replicate, smul_eq_mul]; omega)
      (by
        rw [show P1.sum - P1.length - 2 * r₂ = 2 * r₂ by
          simp [P1, P1', List.sum_replicate, smul_eq_mul]; omega]
        exact ⟨r₂, by omega⟩)
      (by simp [P1, P1', List.sum_replicate, smul_eq_mul]; omega)
      (by simp) (by simp) (by simp) (by simp)
      (by rw [hC1_odd]; simp [P1, P1']; omega)
      (by simp [C1, P1, P1', List.sum_replicate, smul_eq_mul]; omega)
  have hT1 := hc2.toEdgeAt_q2_P
  have hcoe_rep : ∀ k a : ℕ, ((List.replicate k a : List ℕ) : Multiset ℕ) = Multiset.replicate k a := by
    intro k a; induction k with
    | zero => rfl
    | succ k ih => simp only [List.replicate_succ, multiset_coe_cons_eq, Multiset.replicate_succ, ih]
  have hB1_eq : ((C1 ++ P1' ++ [] : List ℕ) : Multiset ℕ) = 1 ::ₘ Multiset.replicate (2 * r₂ + 2) 3 := by
    have h3 : 3 ::ₘ 3 ::ₘ Multiset.replicate (2 * r₂) 3 = Multiset.replicate (2 * r₂ + 2) 3 := by
      conv_rhs => rw [show 2 * r₂ + 2 = 2 * r₂ + 1 + 1 by omega, Multiset.replicate_succ, Multiset.replicate_succ]
    simp only [C1, P1', List.append_nil, ← Multiset.coe_add, hcoe_rep, multiset_coe_cons_eq, Multiset.coe_nil]
    rw [← h3]; simp only [← Multiset.singleton_add]; abel
  rw [hB1_eq, show (t + 2 + r₂) / 2 - 1 = 3 * r₂ + 3 by omega] at hT1
  let b₂' : Multiset ℕ := 1 ::ₘ 1 ::ₘ Multiset.replicate (2 * r₁ + 1) 3
  have hT2 : HasMultiTreeEdgeAt (6 * r₁ + 7) (2 ::ₘ b₂') ((v - 2) ::ₘ C₂') 2 (v - 2) :=
    universal_multiTree_edgeAt (6 * r₁ + 7) (by simp [b₂', hC2_card]; omega)
      (by omega) (by omega) (by omega)
      (fun x hx => by
        simp only [b₂', Multiset.mem_cons, Multiset.mem_replicate] at hx
        rcases hx with rfl | rfl | ⟨_, rfl⟩ <;> omega)
      (fun y hy => by have := hC2_ge2 y hy; omega)
      (by simp [b₂', Multiset.sum_replicate, smul_eq_mul]; omega) hC2_sum
      (by simp [b₂', hC2_card]; omega) (Or.inl (Multiset.mem_cons_self 1 _))
  rcases glue_2edge_gen hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hdim : t + 2 + r₂ + (6 * r₁ + 7) = d := by omega
  subst hdim
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have hf2 : b₂'.card + C₂'.card + 1 = q := by simp [b₂', hC2_card]; omega
    have hs2 : 6 * r₁ + 7 - (b₂'.card + C₂'.card + 1) = r₁ + 1 := by simp [b₂', hC2_card]; omega
    rw [hs2, hf2]
    have hrep : Multiset.replicate r₂ 1 + Multiset.replicate (r₁ + 1) 1 = Multiset.replicate s 1 := by
      rw [← Multiset.replicate_add, show r₂ + (r₁ + 1) = s by omega]
    calc (t ::ₘ 2 ::ₘ Multiset.replicate r₂ 1) + (q ::ₘ Multiset.replicate (r₁ + 1) 1)
        = t ::ₘ q ::ₘ 2 ::ₘ (Multiset.replicate r₂ 1 + Multiset.replicate (r₁ + 1) 1) := by
            simp only [← Multiset.singleton_add]; abel
      _ = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 := by rw [hrep]
  · rw [hfy]
    have h3 : 3 ::ₘ (Multiset.replicate (2 * r₂ + 2) 3 + Multiset.replicate (2 * r₁ + 1) 3) =
        Multiset.replicate (2 * m) 3 := by
      rw [← Multiset.replicate_add]
      conv_rhs => rw [show 2 * m = (2 * r₂ + 2 + (2 * r₁ + 1)) + 1 by omega, Multiset.replicate_succ]
    have h1 : 1 ::ₘ 1 ::ₘ ({1} : Multiset ℕ) = Multiset.replicate 3 1 := by decide
    calc (1 + 2) ::ₘ ((1 ::ₘ Multiset.replicate (2 * r₂ + 2) 3) + b₂')
        = (3 ::ₘ (Multiset.replicate (2 * r₂ + 2) 3 + Multiset.replicate (2 * r₁ + 1) 3)) +
            (1 ::ₘ 1 ::ₘ ({1} : Multiset ℕ)) := by
            simp only [b₂', ← Multiset.singleton_add]; abel
      _ = Multiset.replicate (2 * m) 3 + Multiset.replicate 3 1 := by rw [h3, h1]
  · rw [hfz, hc_eq, show 2 + (v - 2) = v by omega]

/-- Close ALL `B = (4^a, 1^3)` with `q = 3 * n + 4`, `v_glue = 2` (`w₁ = w₂ = 2, v₁ = v₂ = 1`),
    lifting `y_lift ∈ {3, 4}` in `T₁` via `lift_opW_faceAtGen_edge (multiTree_lift_p2_at_w)`:
    handles `C = (4, 3, 2^{2a - 2})`, `C = (3, 3, 3, 2^{2a - 3})`, and `C = (3^5, 2^{2a - 6})`! -/
private lemma realizable_b4a_vglue2 {d q t s a n y_lift : ℕ} {c C₁' C₂' : Multiset ℕ}
    (ha : n + 2 ≤ a) (hd : d = 4 * a + 3) (hq : q = 3 * n + 4) (hyl : 3 ≤ y_lift)
    (hs_ge : n + 1 ≤ s) (hqt_sum : t + s = 4 * a - 3 * n - 3)
    (hc_eq : c = 2 ::ₘ y_lift ::ₘ (C₁' + C₂'))
    (hC1_ge2 : ∀ y ∈ C₁', 2 ≤ y) (hC2_ge2 : ∀ y ∈ C₂', 2 ≤ y)
    (hC1_card : C₁'.card = 2 * n + 1) (hC1_sum : (y_lift - 1) + C₁'.sum = 4 * n + 5)
    (hC2_card : C₂'.card = t - (a - n) - 1) (hC2_sum : 1 + C₂'.sum = 4 * (a - n) - 4) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate a 4 + Multiset.replicate 3 1 ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
  have hC2_card_pos : 1 ≤ C₂'.card := by
    by_contra h0
    have hzero : C₂' = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [hzero, Multiset.sum_zero] at hC2_sum; omega
  have ht_ge : a - n + 2 ≤ t := by omega
  have hface := multiTree_lift_p2_at_w (d₁ := 4 * n + 5) (w₁ := 1) (y₀ := y_lift - 1)
    (B₁' := Multiset.replicate (n + 1) 4) (C₁' := C₁')
    le_rfl (by omega) (Multiset.card_pos.mp (by simp))
    (fun x hx => by rw [Multiset.mem_replicate] at hx; omega) hC1_ge2
    (by simp [Multiset.sum_replicate, smul_eq_mul]; omega) hC1_sum
    (by simp [hC1_card]; omega) (Multiset.mem_cons_self 1 _)
    (Or.inr (Or.inl ⟨4, Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩), by omega⟩))
  have hT1 := lift_opW_faceAtGen_edge hface
  rw [show (Multiset.replicate (n + 1) 4).card + C₁'.card + 1 + 1 = q by simp [hC1_card]; omega,
      show 4 * n + 5 - ((Multiset.replicate (n + 1) 4).card + C₁'.card + 1) - 1 = n + 1 by
        simp [hC1_card]; omega,
      show y_lift - 1 + 1 = y_lift by omega] at hT1
  let b₂' : Multiset ℕ := 1 ::ₘ 1 ::ₘ Multiset.replicate (a - n - 2) 4
  have hT2 : HasMultiTreeEdgeAt (4 * (a - n) - 4) (2 ::ₘ b₂') (1 ::ₘ C₂') 2 1 :=
    universal_multiTree_edgeAt (4 * (a - n) - 4) (by simp [b₂', hC2_card]; omega)
      (by omega) le_rfl (by omega)
      (fun x hx => by
        simp only [b₂', Multiset.mem_cons, Multiset.mem_replicate] at hx
        rcases hx with rfl | rfl | ⟨_, rfl⟩ <;> omega)
      (fun y hy => by have := hC2_ge2 y hy; omega)
      (by simp [b₂', Multiset.sum_replicate, smul_eq_mul]; omega) hC2_sum
      (by simp [b₂', hC2_card]; omega) (Or.inl (Multiset.mem_cons_self 1 _))
  rcases glue_2edge_gen hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hdim : 4 * n + 5 + 1 + 1 + (4 * (a - n) - 4) = d := by omega
  subst hdim
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have hf2 : b₂'.card + C₂'.card + 1 = t := by simp [b₂', hC2_card]; omega
    have hs2 : 4 * (a - n) - 4 - (b₂'.card + C₂'.card + 1) = s - (n + 1) := by
      simp [b₂', hC2_card]; omega
    rw [hs2, hf2]
    have hrep : Multiset.replicate (n + 1) 1 + Multiset.replicate (s - (n + 1)) 1 =
        Multiset.replicate s 1 := by
      rw [← Multiset.replicate_add, show n + 1 + (s - (n + 1)) = s by omega]
    calc (q ::ₘ 2 ::ₘ Multiset.replicate (n + 1) 1) + (t ::ₘ Multiset.replicate (s - (n + 1)) 1)
        = t ::ₘ q ::ₘ 2 ::ₘ (Multiset.replicate (n + 1) 1 + Multiset.replicate (s - (n + 1)) 1) := by
            simp only [← Multiset.singleton_add]; abel
      _ = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 := by rw [hrep]
  · rw [hfy]
    have h4 : 4 ::ₘ (Multiset.replicate (n + 1) 4 + Multiset.replicate (a - n - 2) 4) =
        Multiset.replicate a 4 := by
      rw [← Multiset.replicate_add]
      conv_rhs => rw [show a = (n + 1 + (a - n - 2)) + 1 by omega, Multiset.replicate_succ]
    have h1 : 1 ::ₘ 1 ::ₘ ({1} : Multiset ℕ) = Multiset.replicate 3 1 := by decide
    calc (1 + 1 + 2) ::ₘ ((1 ::ₘ Multiset.replicate (n + 1) 4) + b₂')
        = (4 ::ₘ (Multiset.replicate (n + 1) 4 + Multiset.replicate (a - n - 2) 4)) +
            (1 ::ₘ 1 ::ₘ ({1} : Multiset ℕ)) := by
            simp only [b₂', ← Multiset.singleton_add]; abel
      _ = Multiset.replicate a 4 + Multiset.replicate 3 1 := by rw [h4, h1]
  · rw [hfz, hc_eq, show 1 + 1 = 2 by rfl, Multiset.cons_add]

/-- Helper: if `minSum L (k + 1) = maxSum L k + w` for a sorted list `L` bounded by `w` (`k < L.length`),
    then EVERY element of `L` equals `w`! -/
private lemma list_all_eq_of_minSum_succ_eq_maxSum_add {L : List ℕ} {k w : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hk : k < L.length) (hle : ∀ x ∈ L, x ≤ w)
    (heq : minSum L (k + 1) = maxSum L k + w) : ∀ x ∈ L, x = w := by
  have hhead := head_golden_crossing hsort hk
  have h0_le : L[0]'(by omega) ≤ w := hle _ (List.getElem_mem (by omega))
  have h0_eq : L[0]'(by omega) = w := by omega
  intro x hx
  rw [List.mem_iff_getElem] at hx
  rcases hx with ⟨i, hi, rfl⟩
  have hge : L[0]'(by omega) ≤ L[i]'hi := list_getElem_mono_of_pairwise hsort (Nat.zero_le i) hi
  have hle_i : L[i]'hi ≤ w := hle _ (List.getElem_mem hi)
  omega

/-- Helper: for sorted `L` (`1 ≤ x ≤ w`) and `k < L.length`, if `maxSum L k = 2 * k` and `1 ≤ k`
    and `minSum L (L.length - k) > L.length - k`, then `∀ x ∈ L, x ≤ 2`. -/
private lemma list_all_le2_of_maxSum_eq_two_mul {L : List ℕ} {k : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ L, 1 ≤ x)
    (hk1 : 1 ≤ k) (hk : k ≤ L.length)
    (hno1 : L.length - k < minSum L (L.length - k))
    (heq : maxSum L k = 2 * k) : ∀ x ∈ L, x ≤ 2 := by
  have htop_ge2 : ∀ i (hi : i < L.length), L.length - k ≤ i → 2 ≤ L[i]'hi := by
    intro i hi hge
    by_contra hlt
    have hi1 : L[i]'hi = 1 := by have := hpos _ (List.getElem_mem hi); omega
    have htake_le : ∀ x ∈ L.take (L.length - k), x ≤ 1 := by
      intro x hx
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨j, hj, rfl⟩
      rw [List.getElem_take]
      have hjL : j < L.length := by simp at hj; omega
      have hji : j ≤ i := by simp at hj; omega
      have := list_getElem_mono_of_pairwise hsort hji hi
      omega
    have hsum_le : (L.take (L.length - k)).sum ≤ L.length - k := by
      have h1 : ∀ l : List ℕ, (∀ x ∈ l, x ≤ 1) → l.sum ≤ l.length := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a t ih =>
          intro h; simp only [List.sum_cons, List.length_cons]
          have := h a (List.mem_cons_self ..)
          have := ih (fun x hx => h x (List.mem_cons_of_mem a hx)); omega
      have := h1 _ htake_le
      rwa [List.length_take_of_le (by omega)] at this
    exact absurd hsum_le (by unfold minSum at hno1; omega)
  have hlast_le2 : L[L.length - 1]'(by omega) ≤ 2 := by
    by_contra hgt
    have hdrop_len : (L.drop (L.length - k)).length = k := by simp; omega
    have hsum_ge : (L.drop (L.length - k)).sum ≥ 2 * k + 1 := by
      have h1 : ∀ (l : List ℕ) (hl : l ≠ []), (∀ x ∈ l, 2 ≤ x) → 3 ≤ l.getLast hl → 2 * l.length + 1 ≤ l.sum := by
        intro l; induction l with
        | nil => intro h; exact absurd rfl h
        | cons a t ih =>
          intro _ hall hlast
          cases t with
          | nil => simp at hlast ⊢; omega
          | cons b t' =>
            have ha2 := hall a (List.mem_cons_self ..)
            have ht := ih (List.cons_ne_nil b t') (fun x hx => hall x (List.mem_cons_of_mem a hx))
              (by simpa using hlast)
            simp at ht ⊢; omega
      have hne : L.drop (L.length - k) ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hall : ∀ x ∈ L.drop (L.length - k), 2 ≤ x := by
        intro x hx; rw [List.mem_iff_getElem] at hx
        rcases hx with ⟨j, hj, rfl⟩
        rw [List.getElem_drop]
        exact htop_ge2 _ (by simp at hj; omega) (by omega)
      have hlast : 3 ≤ (L.drop (L.length - k)).getLast hne := by
        rw [List.getLast_eq_getElem]
        simp only [List.getElem_drop, hdrop_len]
        have heq_idx : L.length - k + (k - 1) = L.length - 1 := by omega
        simp only [heq_idx]; omega
      have := h1 _ hne hall hlast
      rwa [hdrop_len] at this
    unfold maxSum at heq; omega
  intro x hx
  rw [List.mem_iff_getElem] at hx
  rcases hx with ⟨i, hi, rfl⟩
  have := list_getElem_mono_of_pairwise hsort (show i ≤ L.length - 1 by omega) (by omega)
  omega

/-- If a sorted ascending list `L` (`1 ≤ k`, `k + 1 < L.length`) satisfies
    `minSum L (k + 1) = maxSum L k + L[0]`, then all elements `L[i]` for `1 ≤ i` are equal to `L[1]`. -/
private lemma sorted_tail_const_of_head_golden_eq {L : List ℕ} {k : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hk1 : 1 ≤ k) (hk : k + 1 < L.length)
    (heq : minSum L (k + 1) = maxSum L k + L[0]'(by omega)) :
    ∀ i (hi : i < L.length), 1 ≤ i → L[i]'hi = L[1]'(by omega) := by
  let A := (L.take (k + 1)).tail
  let B := L.drop (L.length - k)
  have hA_len : A.length = k := by simp [A]; omega
  have hB_len : B.length = k := by simp [B]; omega
  have htake_eq : L.take (k + 1) = L[0]'(by omega) :: A := take_succ_eq_cons_tail (by omega)
  have hA_sum : A.sum = B.sum := by
    have h1 : minSum L (k + 1) = L[0]'(by omega) + A.sum := by unfold minSum; rw [htake_eq, List.sum_cons]
    have h2 : maxSum L k = B.sum := rfl
    omega
  have hAi : ∀ i (hi : i < A.length), A[i]'hi = L[i + 1]'(by omega) := fun i hi => getElem_tail_take hi
  have hAB_le : ∀ i (hi : i < A.length), A[i]'hi ≤ B[i]'(by omega) := by
    intro i hi
    rw [hAi i hi, show B[i]'(by omega) = L[L.length - k + i]'(by omega) by simp [B]]
    exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)
  have hAB_eq := list_getElem_eq_of_sum_eq_le (by omega) hA_sum hAB_le
  have hshift : ∀ i (hi : i < k), L[i + 1]'(by omega) = L[L.length - k + i]'(by omega) := by
    intro i hi
    have h1 := hAB_eq i (by omega)
    rw [hAi i (by omega), show B[i]'(by omega) = L[L.length - k + i]'(by omega) by simp [B]] at h1
    exact h1
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj hj1
    by_cases hle : j ≤ L.length - k
    · have h1 := list_getElem_mono_of_pairwise hsort hj1 hj
      have h2 := list_getElem_mono_of_pairwise hsort hle (by omega : L.length - k < L.length)
      have h0 := hshift 0 (by omega)
      simp only [Nat.zero_add, Nat.add_zero] at h0
      omega
    · have hi_lt : j - (L.length - k) < k := by omega
      have h1 := hshift (j - (L.length - k)) hi_lt
      have hidx : L.length - k + (j - (L.length - k)) = j := by omega
      have h2 : L[j - (L.length - k) + 1]'(by omega) = L[j]'hj := by
        simpa only [hidx] using h1
      rw [← h2]
      exact ih (j - (L.length - k) + 1) (by omega) (by omega) (by omega)

/-- Helper: if a sorted ascending list `L` (`1 ≤ k`, `k + 1 < L.length`) supported on `{a, b}` (`a < b`)
    satisfies `minSum L (k + 1) = maxSum L k + a` and `L[0] = a`, then `∀ x ∈ L, x = a` or `L.count a = 1`. -/
private lemma sorted_two_val_of_head_golden_eq {L : List ℕ} {a b k : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hab : a < b) (h2val : ∀ x ∈ L, x = a ∨ x = b)
    (hk1 : 1 ≤ k) (hk : k + 1 < L.length) (h0 : L[0]'(by omega) = a)
    (heq : minSum L (k + 1) = maxSum L k + a) :
    (∀ x ∈ L, x = a) ∨ L.count a = 1 := by
  have htail := sorted_tail_const_of_head_golden_eq hsort hk1 hk (by rwa [h0])
  rcases h2val (L[1]'(by omega)) (List.getElem_mem (by omega)) with h1a | h1b
  · left; intro x hx
    rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
    by_cases hi0 : i = 0
    · subst hi0; exact h0
    · rw [htail i hi (by omega), h1a]
  · right
    cases hL : L with
    | nil => simp [hL] at hk
    | cons u rest =>
      have hu : u = a := by simpa [hL] using h0
      have h1b' : rest[0]'(by simp [hL] at hk; omega) = b := by simpa [hL] using h1b
      have hrest_b : ∀ x ∈ rest, x = b := by
        intro x hx; rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
        have h1 := htail (i + 1) (by simp [hL]; omega) (by omega)
        simp only [hL, List.getElem_cons_succ] at h1
        rw [h1]; exact h1b'
      have hcnt0 : rest.count a = 0 := List.count_eq_zero.mpr (fun hm => by
        have := hrest_b a hm; omega)
      rw [hu, List.count_cons_self, hcnt0]

/-- Exact `e2` excess identity for genus-0 `a = (t, q, 2, 1^s)` and one-sided leaves (`1 ∉ c`). -/
private lemma excess_sum_eq_p2 {d q t s : ℕ} {b c : Multiset ℕ}
    (hd : d = t + q + 2 + s) (hcard : b.card + c.card = t + q + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_pos : ∀ x ∈ b, 0 < x) (hc_ge2 : ∀ y ∈ c, 2 ≤ y) :
    e2 b + e2 c = b.count 1 + 2 * s + 2 := by
  have hb := e2_add_two_card hb_pos
  have hc := e2_add_two_card (fun y hy => by have := hc_ge2 y hy; omega)
  have hc1 : c.count 1 = 0 := Multiset.count_eq_zero.mpr (fun hm => by have := hc_ge2 1 hm; omega)
  omega

/-- Single-face `res2_C1` Helly lemma (`3 ∈ c.erase v`, `c = v ::ₘ 3 ::ₘ Lc`):
    proves all 6 endpoints and rules out all 3 `¬ Q₁` crossings, returning either realizability
    or one of 3 crisp structural crossing cases `(D1 ∨ D2 ∨ D3)`! -/
private lemma realizable_res2_C1_at {d f_a f_b s w v : ℕ}
    {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hd : d = f_a + f_b + 2 + s) (hfa : 4 ≤ f_a) (hfb : 4 ≤ f_b) (hs : 1 ≤ s)
    (hw : 3 ≤ w) (hv : 3 ≤ v) (hwv : 7 ≤ w + v)
    (hcard : b.card + c.card = f_a + f_b + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_pos : ∀ x ∈ b, 0 < x) (hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hrb2 : 2 ≤ (b.filter (2 ≤ ·)).card)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ 3 ::ₘ (Lc : Multiset ℕ)) :
    (∃ x y z : Perm (Fin d),
      fullCycleType x = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) ∨
    (∃ k, max 0 ((f_a - 3) - Lc.length) ≤ k ∧ k < min Lb.length (f_a - 3) ∧
      let kc := f_a - 3 - k
      -- D1: ¬P₁(k) ∧ ¬Q₂(k+1)
      (maxSum Lb k + w ≤ f_a ∧ maxSum Lc (kc - 1) + v ≤ f_a ∧ 2 * k ≤ maxSum Lb k ∧
        Lb.length - k < minSum Lb (Lb.length - k)) ∨
      -- D2: P₁(k) ∧ Q₁(k+1) ∧ (v - 1 ≤ Lc[0] ∧ minSum Lc kc + 1 ≥ maxSum Lc (kc - 1) + v)
      (f_a + 1 ≤ maxSum Lb k + w ∧ minSum Lb (k + 1) + 1 ≤ f_a + s ∧
        maxSum Lc (kc - 1) + v ≤ minSum Lc kc + 1 ∧
        ((f_a + s ≤ minSum Lc kc + 2 ∧ maxSum Lc (kc - 1) + v ≤ f_a) ∨
         (f_a + s ≤ minSum Lc kc + 2 ∧ maxSum Lc (kc - 1) + v ≤ minSum Lb (k + 1)) ∨
         (maxSum Lb k + w ≤ minSum Lc kc + 2 ∧ maxSum Lc (kc - 1) + v ≤ f_a) ∨
         (maxSum Lb k + w ≤ minSum Lc kc + 2 ∧ maxSum Lc (kc - 1) + v ≤ minSum Lb (k + 1)))) ∨
      -- D3: P₁(k) ∧ Q₁(k+1) ∧ ¬P₃(k) ∧ ¬Q₃(k+1) ∧ (∀ x ∈ Lb, x = w)
      (f_a + 1 ≤ maxSum Lb k + w ∧ minSum Lb (k + 1) + 1 ≤ f_a + s ∧
        maxSum Lb k + w ≤ minSum Lc kc + 2 ∧ maxSum Lc (kc - 1) + v ≤ minSum Lb (k + 1) ∧
        (∀ x ∈ Lb, x = w))) := by
  have hLb_pos : ∀ x ∈ Lb, 1 ≤ x := fun x hx =>
    hb_pos x (hb_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)))))
  have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
    hc_ge2 y (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)))
  have hLb_len : Lb.length + 4 = b.card := by
    have := congrArg Multiset.card hb_eq; simp at this; omega
  have hLc_len : Lc.length + 2 = c.card := by
    have := congrArg Multiset.card hc_eq; simp at this; omega
  have hLb_sum : Lb.sum + w + 3 = d := by
    have := congrArg Multiset.sum hb_eq; simp at this; omega
  have hLc_sum : Lc.sum + v + 3 = d := by
    have := congrArg Multiset.sum hc_eq; simp at this; omega
  have hLb_gt : Lb.length < Lb.sum := by
    have h1 := card_filter_ge2_add_count1 hb_pos
    have hcnt : b.count 1 = 3 + Lb.count 1 := by
      have := congrArg (Multiset.count 1) hb_eq
      simp only [Multiset.count_cons_of_ne (by omega : 1 ≠ w), Multiset.count_cons_self,
        Multiset.coe_count] at this; omega
    have hne : Lb.count 1 < Lb.length := by omega
    by_contra hle
    have hall1 : ∀ x ∈ Lb, x = 1 := by
      intro x hx; by_contra hne1
      have hx2 : 2 ≤ x := by have := hLb_pos x hx; omega
      rcases list_perm_cons_of_mem hx with ⟨Lt, hLt⟩
      have hs1 := hLt.sum_eq; have hl1 := hLt.length_eq
      have ht_ge := list_sum_ge_len_of_pos (L := Lt)
        (fun y hy => hLb_pos y (hLt.mem_iff.mpr (List.mem_cons_of_mem x hy)))
      simp at hs1 hl1; omega
    have hcnt_all : Lb.count 1 = Lb.length := count_eq_length_of_all hall1
    omega
  set lo := max 0 ((f_a - 3) - Lc.length)
  set hi := min Lb.length (f_a - 3)
  have hlohi : lo ≤ hi := by omega
  let P₁ : ℕ → Prop := fun k => f_a + 1 ≤ maxSum Lb k + w
  let P₂ : ℕ → Prop := fun k => minSum Lc (f_a - 3 - k) + 3 ≤ f_a + s
  let P₃ : ℕ → Prop := fun k => minSum Lc (f_a - 3 - k) + 3 ≤ maxSum Lb k + w
  let Q₁ : ℕ → Prop := fun k => minSum Lb k + 1 ≤ f_a + s
  let Q₂ : ℕ → Prop := fun k => f_a + 1 ≤ maxSum Lc (f_a - 3 - k) + v
  let Q₃ : ℕ → Prop := fun k => minSum Lb k + 1 ≤ maxSum Lc (f_a - 3 - k) + v
  have hP_hi : P₁ hi ∧ P₂ hi ∧ P₃ hi := by
    by_cases hle : Lb.length ≤ f_a - 3
    · have hhi : hi = Lb.length := min_eq_left hle
      have hMb : maxSum Lb Lb.length = Lb.sum := by unfold maxSum; simp
      have hkc_le : f_a - 3 - Lb.length ≤ Lc.length := by omega
      have hcomp := minSum_add_maxSum_compl Lc hkc_le
      have htail := maxSum_ge_two_mul hLc_ge2 (k := Lc.length - (f_a - 3 - Lb.length)) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · simp only [P₁, hhi, hMb]; omega
      · simp only [P₂, hhi]; omega
      · simp only [P₃, hhi, hMb]; omega
    · have hhi : hi = f_a - 3 := min_eq_right (by omega)
      have hMb := maxSum_ge_add_one hLb_sort hLb_pos hLb_gt (k := f_a - 3) (by omega) (by omega)
      have hmc0 : minSum Lc 0 = 0 := by unfold minSum; simp
      refine ⟨?_, ?_, ?_⟩
      · simp only [P₁, hhi]; omega
      · simp only [P₂, hhi, Nat.sub_self, hmc0]; omega
      · simp only [P₃, hhi, Nat.sub_self, hmc0]; omega
  have hQ_lo : Q₁ lo ∧ Q₂ lo ∧ Q₃ lo := by
    by_cases hle : f_a - 3 ≤ Lc.length
    · have hlo : lo = 0 := by omega
      have hmb0 : minSum Lb 0 = 0 := by unfold minSum; simp
      have hMc := maxSum_ge_two_mul hLc_ge2 (k := f_a - 3) hle
      refine ⟨?_, ?_, ?_⟩
      · simp only [Q₁, hlo, hmb0]; omega
      · simp only [Q₂, hlo, Nat.sub_zero]; omega
      · simp only [Q₃, hlo, hmb0, Nat.sub_zero]; omega
    · have hlo : lo = f_a - 3 - Lc.length := by omega
      have hMc : maxSum Lc Lc.length = Lc.sum := by unfold maxSum; simp
      have hup := minSum_upper_weak hLb_sort hLb_pos (r := lo) (by omega)
      have hmb_le : minSum Lb lo + 1 ≤ f_a + s := by rcases hup with h1 | h2 <;> omega
      refine ⟨hmb_le, ?_, ?_⟩
      · simp only [Q₂, show f_a - 3 - lo = Lc.length by omega, hMc]; omega
      · simp only [Q₃, show f_a - 3 - lo = Lc.length by omega, hMc]; omega
  by_cases hcross : ∃ k, lo ≤ k ∧ k < hi ∧
      ¬ ((¬ P₁ k → Q₁ (k + 1) ∧ Q₂ (k + 1) ∧ Q₃ (k + 1)) ∧
         (¬ P₂ k → Q₁ (k + 1) ∧ Q₂ (k + 1) ∧ Q₃ (k + 1)) ∧
         (¬ P₃ k → Q₁ (k + 1) ∧ Q₂ (k + 1) ∧ Q₃ (k + 1)))
  · right
    rcases hcross with ⟨k, hk_lo, hk_hi, hbad⟩
    set kc := f_a - 3 - k
    have hkc_def : f_a - 3 - k = kc := rfl
    have hkc_eq : f_a - 3 - (k + 1) = kc - 1 := by omega
    have hkc_pos : 1 ≤ kc := by omega
    have hkc_le : kc ≤ Lc.length := by omega
    have hk_lt : k < Lb.length := by omega
    have hmb1_le_Mb : minSum Lb (k + 1) ≤ maxSum Lb k + w :=
      minSum_succ_le_maxSum_add_max hLb_sort hk_lt hLb_le
    have hcompl_k := minSum_add_maxSum_compl Lb (k := Lb.length - k) (by omega)
    rw [show Lb.length - (Lb.length - k) = k by omega] at hcompl_k
    have hup_compl := minSum_upper_weak hLb_sort hLb_pos (r := Lb.length - k) (by omega)
    have hup_k1 := minSum_upper_weak hLb_sort hLb_pos (r := k + 1) (by omega)
    have hcomp_c := minSum_add_maxSum_compl Lc hkc_le
    have htail_c := maxSum_ge_two_mul hLc_ge2 (k := Lc.length - kc) (by omega)
    -- Rule out ¬Q₁ (k + 1) against ALL three ¬P₁, ¬P₂, ¬P₃!
    have hQ1_of_nP : (¬ P₁ k ∨ ¬ P₂ k ∨ ¬ P₃ k) → Q₁ (k + 1) := by
      intro hnP
      by_contra hnQ1
      simp only [Q₁, not_le] at hnQ1
      rcases hnP with hn1 | hn2 | hn3
      · simp only [P₁, not_le] at hn1; omega
      · simp only [P₂, hkc_def, not_le] at hn2
        rcases hup_k1 with h1 | h2 <;> omega
      · simp only [P₃, hkc_def, not_le] at hn3
        rcases hup_k1 with h1 | h2 <;> omega
    refine ⟨k, hk_lo, hk_hi, ?_⟩
    dsimp only; rw [hkc_def]
    by_cases hnP1 : ¬ P₁ k
    · left
      have hQ1 : Q₁ (k + 1) := hQ1_of_nP (Or.inl hnP1)
      have h2k : 2 * k ≤ maxSum Lb k ∧ Lb.length - k < minSum Lb (Lb.length - k) := by
        simp only [P₁, not_le] at hnP1
        rcases hup_compl with h1 | h2
        · exfalso; omega
        · exact ⟨by omega, by by_contra hle; omega⟩
      simp only [P₁, not_le] at hnP1
      by_cases hnQ2 : ¬ Q₂ (k + 1)
      · simp only [Q₂, hkc_eq, not_le] at hnQ2
        exact ⟨by omega, by omega, h2k.1, h2k.2⟩
      · have hQ2 : Q₂ (k + 1) := not_not.mp hnQ2
        by_cases hnQ3 : ¬ Q₃ (k + 1)
        · simp only [Q₃, hkc_eq, not_le] at hnQ3
          exact ⟨by omega, by omega, h2k.1, h2k.2⟩
        · exfalso
          have hQ3 : Q₃ (k + 1) := not_not.mp hnQ3
          exact hbad ⟨fun _ => ⟨hQ1, hQ2, hQ3⟩, fun _ => ⟨hQ1, hQ2, hQ3⟩, fun _ => ⟨hQ1, hQ2, hQ3⟩⟩
    · have hP1 : P₁ k := not_not.mp hnP1
      have hQ1 : Q₁ (k + 1) := by
        by_cases h23 : ¬ P₂ k ∨ ¬ P₃ k
        · exact hQ1_of_nP (Or.inr h23)
        · push Not at h23; exfalso
          exact hbad ⟨fun h => absurd hP1 h, fun h => absurd h23.1 h, fun h => absurd h23.2 h⟩
      by_cases hnP2 : ¬ P₂ k
      · right; left
        simp only [P₂, hkc_def, not_le] at hnP2
        by_cases hnQ2 : ¬ Q₂ (k + 1)
        · simp only [Q₂, hkc_eq, not_le] at hnQ2
          exact ⟨hP1, hQ1, by omega, Or.inl ⟨by omega, by omega⟩⟩
        · have hQ2 : Q₂ (k + 1) := not_not.mp hnQ2
          have hnQ3 : ¬ Q₃ (k + 1) := by
            by_contra hQ3
            exact hbad ⟨fun h => absurd hP1 h, fun _ => ⟨hQ1, hQ2, hQ3⟩, fun _ => ⟨hQ1, hQ2, hQ3⟩⟩
          simp only [Q₃, hkc_eq, not_le] at hnQ3
          simp only [Q₁] at hQ1
          exact ⟨hP1, hQ1, by omega, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
      · have hP2 : P₂ k := not_not.mp hnP2
        have hnP3 : ¬ P₃ k := by
          by_contra hP3
          exact hbad ⟨fun h => absurd hP1 h, fun h => absurd hP2 h, fun h => absurd hP3 h⟩
        simp only [P₃, hkc_def, not_le] at hnP3
        by_cases hnQ2 : ¬ Q₂ (k + 1)
        · right; left
          simp only [Q₂, hkc_eq, not_le] at hnQ2
          simp only [P₁] at hP1
          exact ⟨hP1, hQ1, by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
        · have hQ2 : Q₂ (k + 1) := not_not.mp hnQ2
          have hnQ3 : ¬ Q₃ (k + 1) := by
            by_contra hQ3
            exact hbad ⟨fun h => absurd hP1 h, fun h => absurd hP2 h, fun _ => ⟨hQ1, hQ2, hQ3⟩⟩
          simp only [Q₃, hkc_eq, not_le] at hnQ3
          by_cases hD2 : maxSum Lc (kc - 1) + v ≤ minSum Lc kc + 1
          · right; left
            exact ⟨hP1, hQ1, hD2, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩
          · right; right
            have hmb1_eq : minSum Lb (k + 1) = maxSum Lb k + w := by omega
            have hall_w := list_all_eq_of_minSum_succ_eq_maxSum_add hLb_sort hk_lt hLb_le hmb1_eq
            exact ⟨hP1, hQ1, by omega, by omega, hall_w⟩
  · left
    push Not at hcross
    rcases helly_1d_3x3 hlohi P₁ P₂ P₃ Q₁ Q₂ Q₃ hP_hi hQ_lo hcross with
      ⟨k, hk_lo, hk_hi, hp1, hp2, hp3, hq1, hq2, hq3⟩
    exact realizable_res2_C1_of_6ineq hd (by omega) (by omega) hs hw hv hwv
      hcard hb_sum hc_sum hb_pos hc_ge2 hLb_sort hLc_sort hLb_le hLc_le hb_eq hc_eq
      (by omega) (by omega) (by omega) hp1 hp2 hp3 hq1 hq2 hq3

/-- Helper for `res2_tight_s2_face`: Branch 4 (`¬P₃ ∧ ¬Q₃`) forces `w = 3, v = 4, Lb[0] = 2`. -/
private lemma res2_tight_s2_face_Q3_forces_34 {d f_a f_b s w v k : ℕ}
    {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hfa : 4 ≤ f_a) (hfb : 4 ≤ f_b) (hs2 : 2 ≤ s) (hd' : d = f_a + f_b + 2 + s)
    (hw : 3 ≤ w) (hv : 4 ≤ v) (_hwv : 7 ≤ w + v)
    (hcard' : b.card + c.card = f_a + f_b + 1)
    (hab_c : s + 3 ≤ b.card) (hac_c : s + 3 ≤ c.card)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLc_tight : ∀ y ∈ Lc, v - 1 ≤ y)
    (hLb_len : Lb.length + 4 = b.card) (hLc_len : Lc.length + 2 = c.card)
    (hLb_sum : Lb.sum + w + 3 = d) (hLc_sum : Lc.sum + v + 3 = d)
    (hkc_le : f_a - 3 - k ≤ Lc.length) (hk_b : k < Lb.length) (hk_a : k < f_a - 3)
    (hP1 : f_a + 1 ≤ maxSum Lb k + w) (hQ1 : minSum Lb (k + 1) + 1 ≤ f_a + s)
    (hP3 : maxSum Lb k + w ≤ minSum Lc (f_a - 3 - k) + 2)
    (hQ3 : maxSum Lc (f_a - 3 - k - 1) + v ≤ minSum Lb (k + 1)) :
    w = 3 ∧ v = 4 ∧ Lb[0]'(by omega) = 2 := by
  set kc := f_a - 3 - k
  have hkc1 : 1 ≤ kc := by clear * - hk_a; omega
  have hkc_add : kc - 1 + 1 = kc := Nat.sub_add_cancel hkc1
  have hLc_pos : 0 < Lc.length := by clear * - hkc1 hkc_le; omega
  have hLb_pos_len : 0 < Lb.length := by clear * - hk_b; omega
  have hmc_le := head_golden_crossing hLc_sort (k := kc - 1) (by clear * - hkc1 hkc_le; omega)
  rw [hkc_add] at hmc_le
  have h0c_le : Lc[0]'hLc_pos ≤ v := hLc_le _ (List.getElem_mem hLc_pos)
  have hmb_le := head_golden_crossing hLb_sort (k := k) hk_b
  have h0b_le : Lb[0]'hLb_pos_len ≤ w := hLb_le _ (List.getElem_mem hLb_pos_len)
  have hdb_dc : (w - Lb[0]'hLb_pos_len) + (v - Lc[0]'hLc_pos) ≤ 2 := by
    clear * - hmc_le h0c_le hmb_le h0b_le hP3 hQ3; omega
  by_cases hLb0_ge3 : 3 ≤ Lb[0]'hLb_pos_len
  · exfalso
    have hLb_ge3 : ∀ x ∈ Lb, 3 ≤ x := fun x hx => by
      rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
      have := list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le i) hi; omega
    have hLb_s : 3 * Lb.length ≤ Lb.sum := by
      have h1 : ∀ l : List ℕ, (∀ x ∈ l, 3 ≤ x) → 3 * l.length ≤ l.sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a r ih =>
          intro h; simp only [List.sum_cons, List.length_cons]
          have := h a (List.mem_cons_self ..); have := ih (fun y hy => h y (List.mem_cons_of_mem a hy)); omega
      exact h1 Lb hLb_ge3
    have hLc_ge3 : ∀ y ∈ Lc, 3 ≤ y := fun y hy => by have := hLc_tight y hy; omega
    have hLc_s : 3 * Lc.length ≤ Lc.sum := by
      have h1 : ∀ l : List ℕ, (∀ x ∈ l, 3 ≤ x) → 3 * l.length ≤ l.sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a r ih =>
          intro h; simp only [List.sum_cons, List.length_cons]
          have := h a (List.mem_cons_self ..); have := ih (fun y hy => h y (List.mem_cons_of_mem a hy)); omega
      exact h1 Lc hLc_ge3
    have hw4 : w = 4 := by clear * - hLb_s hLc_s hLb_sum hLc_sum hLb_len hLc_len hcard' hd' hw hv hs2 hab_c hac_c; omega
    have hv4 : v = 4 := by clear * - hLb_s hLc_s hLb_sum hLc_sum hLb_len hLc_len hcard' hd' hw hv hs2 hab_c hac_c; omega
    have hLb_all3 : ∀ x ∈ Lb, x = 3 := by
      intro x hx; by_contra hne
      have hx4 : 4 ≤ x := by have := hLb_ge3 x hx; clear * - hne this; omega
      rcases list_perm_cons_of_mem hx with ⟨Lt, hLt⟩
      have hs1 := hLt.sum_eq; have hl1 := hLt.length_eq
      have h1 : ∀ l : List ℕ, (∀ y ∈ l, 3 ≤ y) → 3 * l.length ≤ l.sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a r ih =>
          intro h; simp only [List.sum_cons, List.length_cons]
          have := h a (List.mem_cons_self ..); have := ih (fun y hy => h y (List.mem_cons_of_mem a hy)); omega
      have ht := h1 Lt (fun y hy => hLb_ge3 y (hLt.mem_iff.mpr (List.mem_cons_of_mem x hy)))
      simp at hs1 hl1; clear * - hx4 hs1 hl1 ht hLc_s hLb_sum hLc_sum hLb_len hLc_len hcard' hd' hw4 hv4 hs2 hab_c hac_c; omega
    have hLc_all3 : ∀ y ∈ Lc, y = 3 := by
      intro y hy; by_contra hne
      have hy4 : 4 ≤ y := by have := hLc_ge3 y hy; clear * - hne this; omega
      rcases list_perm_cons_of_mem hy with ⟨Lt, hLt⟩
      have hs1 := hLt.sum_eq; have hl1 := hLt.length_eq
      have h1 : ∀ l : List ℕ, (∀ z ∈ l, 3 ≤ z) → 3 * l.length ≤ l.sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a r ih =>
          intro h; simp only [List.sum_cons, List.length_cons]
          have := h a (List.mem_cons_self ..); have := ih (fun z hz => h z (List.mem_cons_of_mem a hz)); omega
      have ht := h1 Lt (fun z hz => hLc_ge3 z (hLt.mem_iff.mpr (List.mem_cons_of_mem y hz)))
      simp at hs1 hl1; clear * - hy4 hs1 hl1 ht hLb_s hLb_sum hLc_sum hLb_len hLc_len hcard' hd' hw4 hv4 hs2 hab_c hac_c; omega
    have hMb3 : maxSum Lb k = 3 * k := by
      have hrep : Lb = List.replicate Lb.length 3 := List.eq_replicate_iff.mpr ⟨rfl, hLb_all3⟩
      rw [maxSum_replicate_eq hrep (by clear * - hk_b; omega), mul_comm]
    have hmb3 : minSum Lb (k + 1) = 3 * (k + 1) := by
      have hrep : Lb = List.replicate Lb.length 3 := List.eq_replicate_iff.mpr ⟨rfl, hLb_all3⟩
      rw [minSum_replicate_eq hrep (by clear * - hk_b; omega), mul_comm]
    have hmc3 : minSum Lc kc = 3 * kc := by
      have hrep : Lc = List.replicate Lc.length 3 := List.eq_replicate_iff.mpr ⟨rfl, hLc_all3⟩
      rw [minSum_replicate_eq hrep hkc_le, mul_comm]
    have hMc3 : maxSum Lc (kc - 1) = 3 * (kc - 1) := by
      have hrep : Lc = List.replicate Lc.length 3 := List.eq_replicate_iff.mpr ⟨rfl, hLc_all3⟩
      rw [maxSum_replicate_eq hrep (by clear * - hkc_le; omega), mul_comm]
    clear * - hMb3 hmb3 hmc3 hMc3 hP3 hQ3 hw4 hv4 hkc1; omega
  · by_cases hLb0_1 : Lb[0]'hLb_pos_len = 1
    · exfalso
      have hw3 : w = 3 := by clear * - hw hdb_dc hLb0_1 h0c_le; omega
      have h0c_v : Lc[0]'hLc_pos = v := by clear * - hw3 hdb_dc hLb0_1 h0c_le; omega
      have hall_v : ∀ y ∈ Lc, y = v := fun y hy => by
        rw [List.mem_iff_getElem] at hy; rcases hy with ⟨i, hi, rfl⟩
        have hm1 := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le i) hi
        have hm2 := hLc_le _ (List.getElem_mem hi); clear * - h0c_v hm1 hm2; omega
      have hLc_s : Lc.sum = v * Lc.length := by
        have hrep : Lc = List.replicate Lc.length v := List.eq_replicate_iff.mpr ⟨rfl, hall_v⟩
        rw [sum_replicate_eq hrep, mul_comm]
      have h4c : 4 * c.card ≤ d + 1 := by
        have h1 : 4 * Lc.length ≤ v * Lc.length := Nat.mul_le_mul_right _ hv
        clear * - h1 hLc_s hLc_sum hLc_len hv; omega
      have hmb_eq : minSum Lb (k + 1) = maxSum Lb k + 1 := by
        clear * - hmb_le hLb0_1 hmc_le h0c_v hP3 hQ3 hw3; omega
      have hk1 : 1 ≤ k := by
        by_contra h0; have hk0 : k = 0 := by clear * - h0; omega
        subst hk0
        have hM0 : maxSum Lb 0 = 0 := by unfold maxSum; simp
        simp only [Nat.zero_add] at hmb_eq hQ3
        clear * - hM0 hmb_eq hP1 hw3 hfa; omega
      have hk_lt2 : k + 1 < Lb.length := by
        by_contra hge
        have hkeq : k + 1 = Lb.length := by clear * - hge hk_b; omega
        have hmb_full : minSum Lb (k + 1) = Lb.sum := by unfold minSum; rw [hkeq, List.take_length]
        clear * - hfb hQ1 hmb_full hLb_sum hw3 hd'; omega
      have htail := sorted_tail_const_of_head_golden_eq hLb_sort hk1 hk_lt2 (by rwa [hLb0_1])
      set u1 := Lb[1]'(by clear * - hk_lt2; omega)
      have hu1_pos : 1 ≤ u1 := hLb_pos _ (List.getElem_mem (by clear * - hk_lt2; omega))
      have hu1_le3 : u1 ≤ 3 := by
        have := hLb_le u1 (List.getElem_mem (by clear * - hk_lt2; omega)); clear * - hw3 this; omega
      by_cases hu1_1 : u1 = 1
      · have hall1 : ∀ x ∈ Lb, x = 1 := fun x hx => by
          rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
          by_cases hi0 : i = 0
          · subst hi0; exact hLb0_1
          · rw [htail i hi (by omega)]; exact hu1_1
        have hM_k : maxSum Lb k = k := by
          have hrep : Lb = List.replicate Lb.length 1 := List.eq_replicate_iff.mpr ⟨rfl, hall1⟩
          rw [maxSum_replicate_eq hrep (by clear * - hk_b; omega), mul_one]
        clear * - hM_k hP1 hw3 hk_a; omega
      · by_cases hu1_2 : u1 = 2
        · have hLb_s : Lb.sum = 2 * Lb.length - 1 := by
            have hrep : Lb = 1 :: List.replicate (Lb.length - 1) 2 := by
              apply List.ext_getElem (by simp; clear * - hLb_pos_len; omega)
              intro i hi1 hi2
              cases i with
              | zero => simpa using hLb0_1
              | succ j => simp [htail (j + 1) hi1 (by omega), show Lb[1]'(by clear * - hk_lt2; omega) = 2 from hu1_2]
            conv_lhs => rw [hrep]
            rw [List.sum_cons, List.sum_replicate, smul_eq_mul]; clear * - hLb_pos_len; omega
          have hMb_val : maxSum Lb k = 2 * k := by
            have hrep : Lb.drop (Lb.length - k) = List.replicate k 2 :=
              List.eq_replicate_iff.mpr ⟨by simp; clear * - hk_b; omega, fun x hx => by
                rw [List.mem_iff_getElem] at hx; rcases hx with ⟨j, hj, rfl⟩
                rw [List.getElem_drop, htail _ (by simp at hj; clear * - hj hk_b; omega) (by clear * - hk_b; omega)]; exact hu1_2⟩
            unfold maxSum; rw [hrep, List.sum_replicate, smul_eq_mul]; omega
          have hMc_val : maxSum Lc (kc - 1) = (kc - 1) * v := by
            have hrep : Lc = List.replicate Lc.length v := List.eq_replicate_iff.mpr ⟨rfl, hall_v⟩
            exact maxSum_replicate_eq hrep (by clear * - hkc_le; omega)
          have hmc_val : minSum Lc kc = kc * v := by
            have hrep : Lc = List.replicate Lc.length v := List.eq_replicate_iff.mpr ⟨rfl, hall_v⟩
            exact minSum_replicate_eq hrep hkc_le
          have hv4 : v = 4 := by
            have hno5 : 5 * Lc.length ≤ v * Lc.length → False := fun h => by
              clear * - h hLc_s hLb_s hLb_sum hLc_sum hLb_len hLc_len hcard' hd' hw3 hs2 hab_c hac_c hv; omega
            by_contra hne; exact hno5 (Nat.mul_le_mul_right _ (by clear * - hv hne; omega))
          rw [hv4] at hMc_val hmc_val hQ3
          clear * - hMb_val hMc_val hmc_val hmb_eq hQ3 hP3 hw3 hkc1; omega
        · have hu1_3 : u1 = 3 := by clear * - hu1_pos hu1_le3 hu1_1 hu1_2; omega
          have hLb_s : Lb.sum = 3 * Lb.length - 2 := by
            have hrep : Lb = 1 :: List.replicate (Lb.length - 1) 3 := by
              apply List.ext_getElem (by simp; clear * - hLb_pos_len; omega)
              intro i hi1 hi2
              cases i with
              | zero => simpa using hLb0_1
              | succ j => simp [htail (j + 1) hi1 (by omega), show Lb[1]'(by clear * - hk_lt2; omega) = 3 from hu1_3]
            conv_lhs => rw [hrep]
            rw [List.sum_cons, List.sum_replicate, smul_eq_mul]; clear * - hLb_pos_len; omega
          clear * - hLb_s h4c hLb_sum hLb_len hLc_len hcard' hd' hw3 hs2 hab_c hac_c; omega
    · have hLb0_2 : Lb[0]'hLb_pos_len = 2 := by
        have := hLb_pos (Lb[0]'hLb_pos_len) (List.getElem_mem hLb_pos_len); clear * - this hLb0_ge3 hLb0_1; omega
      have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx => by
        rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
        have := list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le i) hi; clear * - this hLb0_2; omega
      by_cases hw4 : w = 4
      · exfalso
        have h0c_v : Lc[0]'hLc_pos = v := by clear * - hdb_dc hw4 hLb0_2 h0c_le; omega
        have hall_v : ∀ y ∈ Lc, y = v := fun y hy => by
          rw [List.mem_iff_getElem] at hy; rcases hy with ⟨i, hi, rfl⟩
          have hm1 := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le i) hi
          have hm2 := hLc_le _ (List.getElem_mem hi); clear * - h0c_v hm1 hm2; omega
        have hrep_c : Lc = List.replicate Lc.length v := List.eq_replicate_iff.mpr ⟨rfl, hall_v⟩
        have hLc_s : Lc.sum = v * Lc.length := by rw [sum_replicate_eq hrep_c, mul_comm]
        have h4c : 4 * c.card ≤ d + 1 := by
          have h1 : 4 * Lc.length ≤ v * Lc.length := Nat.mul_le_mul_right _ hv
          clear * - h1 hLc_s hLc_sum hLc_len hv; omega
        have hmb_eq : minSum Lb (k + 1) = maxSum Lb k + 2 := by
          clear * - hmb_le hLb0_2 hmc_le h0c_v hP3 hQ3 hw4; omega
        have hk1 : 1 ≤ k := by
          by_contra h0; have hk0 : k = 0 := by clear * - h0; omega
          subst hk0
          have hM0 : maxSum Lb 0 = 0 := by unfold maxSum; simp
          simp only [Nat.zero_add] at hmb_eq hQ3
          clear * - hM0 hmb_eq hP1 hw4 hfa; omega
        have hk_lt2 : k + 1 < Lb.length := by
          by_contra hge
          have hkeq : k + 1 = Lb.length := by clear * - hge hk_b; omega
          have hmb_full : minSum Lb (k + 1) = Lb.sum := by unfold minSum; rw [hkeq, List.take_length]
          have hfb4 : f_b = 4 := by clear * - hfb hQ1 hmb_full hLb_sum hw4 hd'; omega
          have hLc_kc1 : Lc.length = kc + 1 := by
            clear * - hkeq hLb_len hLc_len hcard' hfb4 hk_a; omega
          have hmc_v : minSum Lc kc = kc * v := minSum_replicate_eq hrep_c hkc_le
          have hMc_v : maxSum Lc (kc - 1) = (kc - 1) * v :=
            maxSum_replicate_eq hrep_c (by clear * - hkc_le; omega)
          have hLc_s2 : Lc.sum = kc * v + v := by
            rw [sum_replicate_eq hrep_c, hLc_kc1, add_mul, one_mul]
          have hMc_add : (kc - 1) * v + v = kc * v := by
            conv_rhs => rw [show kc = (kc - 1) + 1 by exact hkc_add.symm, add_mul, one_mul]
          clear * - hfb4 hQ1 hmb_full hLb_sum hLc_sum hLc_s2 hP3 hQ3 hmb_eq hmc_v hMc_v hMc_add hw4 hv hd'; omega
        have htail := sorted_tail_const_of_head_golden_eq hLb_sort hk1 hk_lt2 (by rwa [hLb0_2])
        by_cases hA0_ge3 : 3 ≤ Lb[1]'(by clear * - hk_lt2; omega)
        · have hLb_s : 3 * Lb.length - 1 ≤ Lb.sum := by
            have h1 : ∀ l : List ℕ, (∀ x ∈ l, 3 ≤ x) → 3 * l.length ≤ l.sum := by
              intro l; induction l with
              | nil => intro _; simp
              | cons a r ih =>
                intro h; simp only [List.sum_cons, List.length_cons]
                have := h a (List.mem_cons_self ..); have := ih (fun y hy => h y (List.mem_cons_of_mem a hy)); omega
            cases hL : Lb with
            | nil => simp [hL] at hk_lt2
            | cons a r =>
              have hr3 := h1 r (fun x hx => by
                rw [List.mem_iff_getElem] at hx; rcases hx with ⟨j, hj, rfl⟩
                have htj := htail (j + 1) (by simp [hL]; omega) (by omega)
                have hge : 3 ≤ Lb[j + 1]'(by simp [hL]; omega) := by clear * - htj hA0_ge3; omega
                simpa [hL] using hge)
              have ha2 : 2 ≤ a := hLb_ge2 a (hL ▸ List.mem_cons_self ..)
              simp; omega
          clear * - hLb_s hLb_sum hLb_len hLc_len hcard' h4c hd' hw4 hs2 hab_c hac_c; omega
        · have hL1_2 : Lb[1]'(by clear * - hk_lt2; omega) = 2 := by
            have := hLb_ge2 (Lb[1]'(by clear * - hk_lt2; omega)) (List.getElem_mem (by clear * - hk_lt2; omega))
            clear * - hA0_ge3 this; omega
          have hall2 : ∀ x ∈ Lb, x = 2 := fun x hx => by
            rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
            by_cases hi0 : i = 0
            · subst hi0; exact hLb0_2
            · rw [htail i hi (by omega), hL1_2]
          have hLb_s : Lb.sum = 2 * Lb.length := by
            have hrep : Lb = List.replicate Lb.length 2 := List.eq_replicate_iff.mpr ⟨rfl, hall2⟩
            rw [sum_replicate_eq hrep, mul_comm]
          clear * - hLb_s hLb_sum hLb_len hLc_len hcard' h4c hd' hw4 hs2 hab_c hac_c; omega
      · have hw3 : w = 3 := by clear * - hw hw4 hdb_dc hLb0_2 h0c_le; omega
        by_cases hv5 : 5 ≤ v
        · exfalso
          have hLc_ge4 : ∀ y ∈ Lc, 4 ≤ y := fun y hy => by
            have := hLc_tight y hy; clear * - this hv5; omega
          have hLc_s : 4 * Lc.length ≤ Lc.sum := by
            have h1 : ∀ l : List ℕ, (∀ y ∈ l, 4 ≤ y) → 4 * l.length ≤ l.sum := by
              intro l; induction l with
              | nil => intro _; simp
              | cons a r ih =>
                intro h; simp only [List.sum_cons, List.length_cons]
                have := h a (List.mem_cons_self ..); have := ih (fun y hy => h y (List.mem_cons_of_mem a hy)); omega
            exact h1 Lc hLc_ge4
          have hLb_s : 2 * Lb.length ≤ Lb.sum := by
            have h1 : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ x) → 2 * l.length ≤ l.sum := by
              intro l; induction l with
              | nil => intro _; simp
              | cons a r ih =>
                intro h; simp only [List.sum_cons, List.length_cons]
                have := h a (List.mem_cons_self ..); have := ih (fun y hy => h y (List.mem_cons_of_mem a hy)); omega
            exact h1 Lb hLb_ge2
          clear * - hLc_s hLb_s hLb_sum hLc_sum hLb_len hLc_len hcard' hd' hw3 hv5 hs2 hab_c hac_c; omega
        · exact ⟨hw3, by clear * - hv hv5; omega, hLb0_2⟩

/-- Helper for `res2_tight_s2_face`: solves Branch 4 (`¬P₃ ∧ ¬Q₃`). -/
private lemma res2_tight_s2_face_Q3 {d f_a f_b s w v k : ℕ}
    {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hfa : 4 ≤ f_a) (hfb : 4 ≤ f_b) (hs2 : 2 ≤ s) (hd' : d = f_a + f_b + 2 + s)
    (hw : 3 ≤ w) (hv : 4 ≤ v) (hwv : 7 ≤ w + v)
    (hcard' : b.card + c.card = f_a + f_b + 1)
    (hab_c : s + 3 ≤ b.card) (hac_c : s + 3 ≤ c.card)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLc_tight : ∀ y ∈ Lc, v - 1 ≤ y)
    (hLb_len : Lb.length + 4 = b.card) (hLc_len : Lc.length + 2 = c.card)
    (hLb_sum : Lb.sum + w + 3 = d) (hLc_sum : Lc.sum + v + 3 = d)
    (hkc_le : f_a - 3 - k ≤ Lc.length) (hk_b : k < Lb.length) (hk_a : k < f_a - 3)
    (hP1 : f_a + 1 ≤ maxSum Lb k + w) (hQ1 : minSum Lb (k + 1) + 1 ≤ f_a + s)
    (hP3 : maxSum Lb k + w ≤ minSum Lc (f_a - 3 - k) + 2)
    (hQ3 : maxSum Lc (f_a - 3 - k - 1) + v ≤ minSum Lb (k + 1)) :
    (maxSum Lc (f_a - 3 - k - 1) + v = f_a ∧ minSum Lb (k + 1) + 1 ≤ f_a) ∨
    (w = 3 ∧ v = 4 ∧ (∀ x ∈ Lb, x = 2 ∨ x = 3) ∧
      (((∀ x ∈ Lb, x = 2) ∧ (∀ y ∈ Lc, y = 3) ∧ f_a % 5 = 0) ∨
       ((∀ x ∈ Lb, x = 2) ∧ Lc.count 3 = 1 ∧ f_a % 3 = 2))) := by
  rcases res2_tight_s2_face_Q3_forces_34 hfa hfb hs2 hd' hw hv hwv hcard' hab_c hac_c
    hb_sum hc_sum hLb_pos hLb_sort hLc_sort hLb_le hLc_le hLc_tight hLb_len hLc_len
    hLb_sum hLc_sum hkc_le hk_b hk_a hP1 hQ1 hP3 hQ3 with ⟨hw3, hv4, hLb0_2⟩
  set kc := f_a - 3 - k
  have hkc1 : 1 ≤ kc := by clear * - hk_a; omega
  have hkc_add : kc - 1 + 1 = kc := Nat.sub_add_cancel hkc1
  have hLc_pos : 0 < Lc.length := by clear * - hkc1 hkc_le; omega
  have hLb_pos_len : 0 < Lb.length := by clear * - hk_b; omega
  have hmc_le := head_golden_crossing hLc_sort (k := kc - 1) (by clear * - hkc1 hkc_le; omega)
  rw [hkc_add] at hmc_le
  have hmb_le := head_golden_crossing hLb_sort (k := k) hk_b
  have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx => by
    rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
    have := list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le i) hi; clear * - this hLb0_2; omega
  have hLb23 : ∀ x ∈ Lb, x = 2 ∨ x = 3 := fun x hx => by
    have hm1 := hLb_ge2 x hx; have hm2 := hLb_le x hx; clear * - hw3 hm1 hm2; omega
  have hLc34 : ∀ y ∈ Lc, y = 3 ∨ y = 4 := fun y hy => by
    have hm1 := hLc_tight y hy; have hm2 := hLc_le y hy; clear * - hv4 hm1 hm2; omega
  by_cases h0c4 : Lc[0]'hLc_pos = 4
  · exfalso
    have hall4 : ∀ y ∈ Lc, y = 4 := fun y hy => by
      rw [List.mem_iff_getElem] at hy; rcases hy with ⟨i, hi, rfl⟩
      have hm1 := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le i) hi
      have hm2 := hLc_le _ (List.getElem_mem hi); clear * - h0c4 hv4 hm1 hm2; omega
    have hLc_s : Lc.sum = 4 * Lc.length := by
      have hrep : Lc = List.replicate Lc.length 4 := List.eq_replicate_iff.mpr ⟨rfl, hall4⟩
      rw [sum_replicate_eq hrep, mul_comm]
    have hLb_s : 2 * Lb.length ≤ Lb.sum := by
      have h1 : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ x) → 2 * l.length ≤ l.sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a r ih =>
          intro h; simp only [List.sum_cons, List.length_cons]
          have := h a (List.mem_cons_self ..); have := ih (fun y hy => h y (List.mem_cons_of_mem a hy)); omega
      exact h1 Lb hLb_ge2
    clear * - hLc_s hLb_s hLb_sum hLc_sum hLb_len hLc_len hcard' hd' hw3 hv4 hs2 hab_c hac_c; omega
  · have h0c3 : Lc[0]'hLc_pos = 3 := by
      have := hLc34 (Lc[0]'hLc_pos) (List.getElem_mem hLc_pos); clear * - this h0c4; omega
    have hmb_eq : minSum Lb (k + 1) = maxSum Lb k + 2 := by
      clear * - hmb_le hLb0_2 hmc_le h0c3 hP3 hQ3 hw3 hv4; omega
    have hmc_eq : minSum Lc kc = maxSum Lc (kc - 1) + 3 := by
      clear * - hmb_le hLb0_2 hmc_le h0c3 hP3 hQ3 hw3 hv4; omega
    have hmb_Mc : minSum Lb (k + 1) = maxSum Lc (kc - 1) + 4 := by
      clear * - hmb_le hLb0_2 hmc_le h0c3 hP3 hQ3 hw3 hv4; omega
    have hk1 : 1 ≤ k := by
      by_contra h0; have hk0 : k = 0 := by clear * - h0; omega
      subst hk0
      have hM0 : maxSum Lb 0 = 0 := by unfold maxSum; simp
      simp only [Nat.zero_add] at hmb_eq hmb_Mc
      clear * - hM0 hmb_eq hP1 hw3 hfa; omega
    have hk_lt2 : k + 1 < Lb.length := by
      by_contra hge
      have hkeq : k + 1 = Lb.length := by clear * - hge hk_b; omega
      have hmb_full : minSum Lb (k + 1) = Lb.sum := by unfold minSum; rw [hkeq, List.take_length]
      clear * - hfb hQ1 hmb_full hLb_sum hw3 hd'; omega
    have hkc_lt : kc < Lc.length := by
      by_contra hge
      have hkce : kc = Lc.length := by clear * - hge hkc_le; omega
      have hmc_full : minSum Lc kc = Lc.sum := by unfold minSum; rw [hkce, List.take_length]
      clear * - hfb hQ1 hmc_full hLc_sum hv4 hd' hmb_Mc hmc_eq; omega
    have hLb_dich := sorted_two_val_of_head_golden_eq hLb_sort (by decide) hLb23 hk1 hk_lt2 hLb0_2 hmb_eq
    have hLc_dich : (∀ y ∈ Lc, y = 3) ∨ Lc.count 3 = 1 := by
      by_cases hkc2 : 2 ≤ kc
      · exact sorted_two_val_of_head_golden_eq hLc_sort (by decide) hLc34 (k := kc - 1)
          (by clear * - hkc2; omega) (by clear * - hkc_lt hkc1; omega) h0c3 (by simpa [hkc_add] using hmc_eq)
      · exfalso
        have hkc_eq1 : kc = 1 := by clear * - hkc2 hkc1; omega
        have hM0 : maxSum Lc 0 = 0 := by unfold maxSum; simp
        rw [show kc - 1 = 0 by clear * - hkc_eq1; omega, hM0] at hmb_Mc
        have hmb_ge : 2 * (k + 1) ≤ minSum Lb (k + 1) := minSum_ge_two_mul hLb_ge2 (by clear * - hk_b; omega)
        clear * - hk1 hmb_ge hmb_Mc hmb_eq hP1 hw3 hkc_eq1 hk_a; omega
    rcases hLb_dich with hLb_all2 | hLb_cnt1
    · right
      have hmb2 : minSum Lb (k + 1) = 2 * (k + 1) := by
        have hrep : Lb = List.replicate Lb.length 2 := List.eq_replicate_iff.mpr ⟨rfl, hLb_all2⟩
        rw [minSum_replicate_eq hrep (by clear * - hk_b; omega), mul_comm]
      rcases hLc_dich with hLc_all3 | hLc_cnt1
      · have hMc3 : maxSum Lc (kc - 1) = 3 * (kc - 1) := by
          have hrep : Lc = List.replicate Lc.length 3 := List.eq_replicate_iff.mpr ⟨rfl, hLc_all3⟩
          rw [maxSum_replicate_eq hrep (by clear * - hkc_le; omega), mul_comm]
        exact ⟨hw3, hv4, hLb23, Or.inl ⟨hLb_all2, hLc_all3, by clear * - hmb2 hMc3 hmb_Mc hk_a hkc1; omega⟩⟩
      · have hMc4 : maxSum Lc (kc - 1) = 4 * (kc - 1) := by
          have htail4 : ∀ i (hi : i < Lc.length), 1 ≤ i → Lc[i]'hi = 4 := by
            intro i hi hi1; by_contra hne
            have h3 : Lc[i]'hi = 3 := (hLc34 _ (List.getElem_mem hi)).elim id (fun h => absurd h hne)
            have h2c : 2 ≤ Lc.count 3 := by
              cases hL : Lc with
              | nil => simp [hL] at hi
              | cons a r =>
                simp only [hL, List.getElem_cons_zero] at h0c3; subst h0c3
                have hmem : 3 ∈ r := by
                  have : r[i - 1]'(by simp [hL] at hi; omega) = 3 := by
                    cases i with
                    | zero => omega
                    | succ j => simpa [hL] using h3
                  exact this ▸ List.getElem_mem (by simp [hL] at hi; omega)
                have := List.count_pos_iff.mpr hmem; simp [List.count_cons_self]; omega
            clear * - h2c hLc_cnt1; omega
          have hrep : Lc.drop (Lc.length - (kc - 1)) = List.replicate (kc - 1) 4 :=
            List.eq_replicate_iff.mpr ⟨by simp; clear * - hkc_le; omega, fun y hy => by
              rw [List.mem_iff_getElem] at hy; rcases hy with ⟨j, hj, rfl⟩
              rw [List.getElem_drop]; exact htail4 _ (by simp at hj; clear * - hj hkc_le; omega) (by clear * - hkc_lt hkc1; omega)⟩
          unfold maxSum; rw [hrep, List.sum_replicate, smul_eq_mul]; omega
        exact ⟨hw3, hv4, hLb23, Or.inr ⟨hLb_all2, hLc_cnt1, by clear * - hmb2 hMc4 hmb_Mc hk_a hkc1; omega⟩⟩
    · exfalso
      have hLb_tail3 : ∀ i (hi : i < Lb.length), 1 ≤ i → Lb[i]'hi = 3 := by
        intro i hi hi1; by_contra hne
        have h2 : Lb[i]'hi = 2 := (hLb23 _ (List.getElem_mem hi)).elim id (fun h => absurd h hne)
        have h2c : 2 ≤ Lb.count 2 := by
          cases hL : Lb with
          | nil => simp [hL] at hi
          | cons a r =>
            simp only [hL, List.getElem_cons_zero] at hLb0_2; subst hLb0_2
            have hmem : 2 ∈ r := by
              have : r[i - 1]'(by simp [hL] at hi; omega) = 2 := by
                cases i with
                | zero => omega
                | succ j => simpa [hL] using h2
              exact this ▸ List.getElem_mem (by simp [hL] at hi; omega)
            have := List.count_pos_iff.mpr hmem; simp [List.count_cons_self]; omega
        clear * - h2c hLb_cnt1; omega
      have hLb_rep : Lb = 2 :: List.replicate (Lb.length - 1) 3 := by
        apply List.ext_getElem (by simp; clear * - hLb_pos_len; omega)
        intro i hi1 hi2
        cases i with
        | zero => simpa using hLb0_2
        | succ j => simp [hLb_tail3 (j + 1) hi1 (by omega)]
      have hmb3 : minSum Lb (k + 1) = 3 * k + 2 := by
        unfold minSum; conv_lhs => rw [hLb_rep]
        rw [List.take_succ_cons, List.take_replicate, min_eq_left (by clear * - hk_b; omega),
          List.sum_cons, List.sum_replicate, smul_eq_mul]; omega
      have hLb_s : Lb.sum = 3 * Lb.length - 1 := by
        conv_lhs => rw [hLb_rep]
        rw [List.sum_cons, List.sum_replicate, smul_eq_mul]; clear * - hLb_pos_len; omega
      rcases hLc_dich with hLc_all3 | hLc_cnt1
      · have hMc3 : maxSum Lc (kc - 1) = 3 * (kc - 1) := by
          have hrep : Lc = List.replicate Lc.length 3 := List.eq_replicate_iff.mpr ⟨rfl, hLc_all3⟩
          rw [maxSum_replicate_eq hrep (by clear * - hkc_le; omega), mul_comm]
        clear * - hmb3 hMc3 hmb_Mc hkc1; omega
      · have hLc_tail4 : ∀ i (hi : i < Lc.length), 1 ≤ i → Lc[i]'hi = 4 := by
          intro i hi hi1; by_contra hne
          have h3 : Lc[i]'hi = 3 := (hLc34 _ (List.getElem_mem hi)).elim id (fun h => absurd h hne)
          have h2c : 2 ≤ Lc.count 3 := by
            cases hL : Lc with
            | nil => simp [hL] at hi
            | cons a r =>
              simp only [hL, List.getElem_cons_zero] at h0c3; subst h0c3
              have hmem : 3 ∈ r := by
                have : r[i - 1]'(by simp [hL] at hi; omega) = 3 := by
                  cases i with
                  | zero => omega
                  | succ j => simpa [hL] using h3
                exact this ▸ List.getElem_mem (by simp [hL] at hi; omega)
              have := List.count_pos_iff.mpr hmem; simp [List.count_cons_self]; omega
          clear * - h2c hLc_cnt1; omega
        have hLc_s : Lc.sum = 4 * Lc.length - 1 := by
          have hrep : Lc = 3 :: List.replicate (Lc.length - 1) 4 := by
            apply List.ext_getElem (by simp; clear * - hLc_pos; omega)
            intro i hi1 hi2
            cases i with
            | zero => simpa using h0c3
            | succ j => simp [hLc_tail4 (j + 1) hi1 (by omega)]
          conv_lhs => rw [hrep]
          rw [List.sum_cons, List.sum_replicate, smul_eq_mul]; clear * - hLc_pos; omega
        clear * - hLb_s hLc_s hLb_sum hLc_sum hLb_len hLc_len hcard' hd' hw3 hv4 hs2 hab_c hac_c; omega

/-- Single-face `s ≥ 2` analyzer for `C = (v^a, (v - 1)^b, 3)` (`4 ≤ v`):
    classifies any crossing at `(f_a, f_b, k)` into an exact `s0` match,
    a rigid `(w = 3, v = 4, Lb = 2^a)` modular obstruction, or `f_a = kc * v + 1 < f_b`. -/
private lemma res2_tight_s2_face {d f_a f_b s w v k : ℕ}
    {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hfa : 4 ≤ f_a) (hfb : 4 ≤ f_b) (hs2 : 2 ≤ s) (hd' : d = f_a + f_b + 2 + s)
    (hw : 3 ≤ w) (hv : 4 ≤ v) (hwv : 7 ≤ w + v) (hv_fb : f_b = 4 → v ≤ max 4 w)
    (hcard' : b.card + c.card = f_a + f_b + 1)
    (hab_c : s + 3 ≤ b.card) (hac_c : s + 3 ≤ c.card)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_pos : ∀ x ∈ b, 0 < x) (_hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLc_tight : ∀ y ∈ Lc, v - 1 ≤ y)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (hk_lo : max 0 ((f_a - 3) - Lc.length) ≤ k) (hk_hi : k < min Lb.length (f_a - 3))
    (hP1 : f_a + 1 ≤ maxSum Lb k + w) (hQ1 : minSum Lb (k + 1) + 1 ≤ f_a + s)
    (hcr :
      (f_a + s ≤ minSum Lc (f_a - 3 - k) + 2 ∧ maxSum Lc (f_a - 3 - k - 1) + v ≤ f_a) ∨
      (f_a + s ≤ minSum Lc (f_a - 3 - k) + 2 ∧ maxSum Lc (f_a - 3 - k - 1) + v ≤ minSum Lb (k + 1)) ∨
      (maxSum Lb k + w ≤ minSum Lc (f_a - 3 - k) + 2 ∧ maxSum Lc (f_a - 3 - k - 1) + v ≤ f_a) ∨
      (maxSum Lb k + w ≤ minSum Lc (f_a - 3 - k) + 2 ∧ maxSum Lc (f_a - 3 - k - 1) + v ≤ minSum Lb (k + 1))) :
    (maxSum Lc (f_a - 3 - k - 1) + v = f_a ∧ minSum Lb (k + 1) + 1 ≤ f_a) ∨
    (w = 3 ∧ v = 4 ∧ (∀ x ∈ Lb, x = 2 ∨ x = 3) ∧
      (((∀ x ∈ Lb, x = 2) ∧ (∀ y ∈ Lc, y = 3) ∧ f_a % 5 = 0) ∨
       ((∀ x ∈ Lb, x = 2) ∧ Lc.count 3 = 1 ∧ f_a % 3 = 2))) ∨
    ((∀ y ∈ Lc, y = v) ∧ f_a = (f_a - 3 - k) * v + 1 ∧ f_a < f_b) := by
  have hLb_pos : ∀ x ∈ Lb, 1 ≤ x := fun x hx =>
    hb_pos x (hb_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)))))
  have hLb_len : Lb.length + 4 = b.card := by
    have := congrArg Multiset.card hb_eq; simp at this; omega
  have hLc_len : Lc.length + 2 = c.card := by
    have := congrArg Multiset.card hc_eq; simp at this; omega
  have hLb_sum : Lb.sum + w + 3 = d := by
    have := congrArg Multiset.sum hb_eq; simp at this; omega
  have hLc_sum : Lc.sum + v + 3 = d := by
    have := congrArg Multiset.sum hc_eq; simp at this; omega
  set kc := f_a - 3 - k
  have hkc_le : kc ≤ Lc.length := by clear * - hk_lo; omega
  have hk_b : k < Lb.length := by clear * - hk_hi; omega
  have hk_a : k < f_a - 3 := by clear * - hk_hi; omega
  clear hk_lo hk_hi
  have hkc1 : 1 ≤ kc := by clear * - hk_a; omega
  have hkc_add : kc - 1 + 1 = kc := Nat.sub_add_cancel hkc1
  have hLc_pos : 0 < Lc.length := by clear * - hkc1 hkc_le; omega
  have hmc_le := head_golden_crossing hLc_sort (k := kc - 1) (by clear * - hkc1 hkc_le; omega)
  rw [hkc_add] at hmc_le
  have h0c_le : Lc[0]'hLc_pos ≤ v := hLc_le _ (List.getElem_mem hLc_pos)
  rcases hcr with ⟨hP2, hQ2⟩ | ⟨hP2, hQ3⟩ | ⟨hP3, hQ2⟩ | ⟨hP3, hQ3⟩
  · left
    have hs_eq2 : s = 2 := by clear * - hs2 hP2 hQ2 hmc_le h0c_le; omega
    have hMc_eq : maxSum Lc (kc - 1) + v = f_a := by clear * - hs2 hP2 hQ2 hmc_le h0c_le; omega
    have hmc_eq : minSum Lc kc = maxSum Lc (kc - 1) + v := by clear * - hs2 hP2 hQ2 hmc_le h0c_le; omega
    have hall_v : ∀ y ∈ Lc, y = v :=
      list_all_eq_of_minSum_succ_eq_maxSum_add hLc_sort (k := kc - 1) (by clear * - hkc1 hkc_le; omega) hLc_le
        (by simpa [hkc_add] using hmc_eq)
    have hmb1_lt : minSum Lb (k + 1) + 1 ≤ f_a := by
      have hup_k1 := minSum_upper_weak hLb_sort hLb_pos (r := k + 1) (by clear * - hk_b; omega)
      rcases hup_k1 with h1 | h2
      · clear * - h1 hk_a; omega
      · have hcomp_c := minSum_add_maxSum_compl Lc (k := kc) hkc_le
        have hrep_c : Lc = List.replicate Lc.length v := List.eq_replicate_iff.mpr ⟨rfl, hall_v⟩
        have htail_v : maxSum Lc (Lc.length - kc) = v * (Lc.length - kc) := by
          rw [maxSum_replicate_eq hrep_c (Nat.sub_le _ _), mul_comm]
        have h4t : 4 * (Lc.length - kc) ≤ v * (Lc.length - kc) := Nat.mul_le_mul_right _ hv
        by_cases hkc_full : kc = Lc.length
        · have hmc_full : minSum Lc kc = Lc.sum := by unfold minSum; rw [hkc_full, List.take_length]
          by_cases hfb4 : f_b = 4
          · have hv4w := hv_fb hfb4
            clear * - h2 hmc_full hLc_sum hLb_sum hLb_len hLc_len hcard' hd' hfb hfb4 hv4w hs_eq2 hw hv hwv hP2 hQ2 hMc_eq hmc_eq hk_a hk_b hkc_full; omega
          · clear * - h2 hmc_full hLc_sum hLb_sum hLb_len hLc_len hcard' hd' hfb hfb4 hs_eq2 hw hv hwv hP2 hQ2 hMc_eq hmc_eq hk_a hk_b hkc_full; omega
        · clear * - h2 hcomp_c htail_v h4t hLc_sum hLb_sum hLb_len hLc_len hcard' hd' hfb hs_eq2 hw hv hwv hP2 hQ2 hMc_eq hmc_eq hk_a hk_b hkc_le hkc_full; omega
    exact ⟨hMc_eq, hmb1_lt⟩
  · by_cases hQ2 : maxSum Lc (kc - 1) + v ≤ f_a
    · left
      have hs_eq2 : s = 2 := by clear * - hs2 hP2 hQ2 hmc_le h0c_le; omega
      have hMc_eq : maxSum Lc (kc - 1) + v = f_a := by clear * - hs2 hP2 hQ2 hmc_le h0c_le; omega
      have hmc_eq : minSum Lc kc = maxSum Lc (kc - 1) + v := by clear * - hs2 hP2 hQ2 hmc_le h0c_le; omega
      have hall_v : ∀ y ∈ Lc, y = v :=
        list_all_eq_of_minSum_succ_eq_maxSum_add hLc_sort (k := kc - 1) (by clear * - hkc1 hkc_le; omega) hLc_le
          (by simpa [hkc_add] using hmc_eq)
      have hmb1_lt : minSum Lb (k + 1) + 1 ≤ f_a := by
        have hup_k1 := minSum_upper_weak hLb_sort hLb_pos (r := k + 1) (by clear * - hk_b; omega)
        rcases hup_k1 with h1 | h2
        · clear * - h1 hk_a; omega
        · have hcomp_c := minSum_add_maxSum_compl Lc (k := kc) hkc_le
          have hrep_c : Lc = List.replicate Lc.length v := List.eq_replicate_iff.mpr ⟨rfl, hall_v⟩
          have htail_v : maxSum Lc (Lc.length - kc) = v * (Lc.length - kc) := by
            rw [maxSum_replicate_eq hrep_c (Nat.sub_le _ _), mul_comm]
          have h4t : 4 * (Lc.length - kc) ≤ v * (Lc.length - kc) := Nat.mul_le_mul_right _ hv
          by_cases hkc_full : kc = Lc.length
          · have hmc_full : minSum Lc kc = Lc.sum := by unfold minSum; rw [hkc_full, List.take_length]
            by_cases hfb4 : f_b = 4
            · have hv4w := hv_fb hfb4
              clear * - h2 hmc_full hLc_sum hLb_sum hLb_len hLc_len hcard' hd' hfb hfb4 hv4w hs_eq2 hw hv hwv hP2 hQ2 hMc_eq hmc_eq hk_a hk_b hkc_full; omega
            · clear * - h2 hmc_full hLc_sum hLb_sum hLb_len hLc_len hcard' hd' hfb hfb4 hs_eq2 hw hv hwv hP2 hQ2 hMc_eq hmc_eq hk_a hk_b hkc_full; omega
          · clear * - h2 hcomp_c htail_v h4t hLc_sum hLb_sum hLb_len hLc_len hcard' hd' hfb hs_eq2 hw hv hwv hP2 hQ2 hMc_eq hmc_eq hk_a hk_b hkc_le hkc_full; omega
      exact ⟨hMc_eq, hmb1_lt⟩
    · exfalso
      have hup_k1 := minSum_upper_weak hLb_sort hLb_pos (r := k + 1) (by clear * - hk_b; omega)
      rcases hup_k1 with h1 | h2
      · clear * - h1 hQ2 hQ3 hk_a; omega
      · have hcomp_c := minSum_add_maxSum_compl Lc (k := kc) hkc_le
        have htail_c : (v - 1) * (Lc.length - kc) ≤ maxSum Lc (Lc.length - kc) := by
          have h1 : ∀ l : List ℕ, (∀ y ∈ l, v - 1 ≤ y) → (v - 1) * l.length ≤ l.sum := by
            intro l; induction l with
            | nil => intro _; simp
            | cons a r ih =>
              intro h; simp only [List.sum_cons, List.length_cons, mul_add, mul_one]
              have := h a (List.mem_cons_self ..); have := ih (fun y hy => h y (List.mem_cons_of_mem a hy)); omega
          have hdrop := h1 (Lc.drop kc) (fun y hy => hLc_tight y (List.mem_of_mem_drop hy))
          unfold maxSum; rw [show Lc.length - (Lc.length - kc) = kc by clear * - hkc_le; omega]
          simpa [List.length_drop] using hdrop
        have h3_tail : 3 * (Lc.length - kc) ≤ (v - 1) * (Lc.length - kc) := Nat.mul_le_mul_right _ (by clear * - hv; omega)
        by_cases h0c_v : Lc[0]'hLc_pos = v
        · have hall_v : ∀ y ∈ Lc, y = v := fun y hy => by
            rw [List.mem_iff_getElem] at hy; rcases hy with ⟨i, hi, rfl⟩
            have hm1 := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le i) hi
            have hm2 := hLc_le _ (List.getElem_mem hi); clear * - h0c_v hm1 hm2; omega
          have hrep_c : Lc = List.replicate Lc.length v := List.eq_replicate_iff.mpr ⟨rfl, hall_v⟩
          have htail_v : maxSum Lc (Lc.length - kc) = v * (Lc.length - kc) := by
            rw [maxSum_replicate_eq hrep_c (Nat.sub_le _ _), mul_comm]
          have h4t : 4 * (Lc.length - kc) ≤ v * (Lc.length - kc) := Nat.mul_le_mul_right _ hv
          by_cases hkc_full : kc = Lc.length
          · have hmc_full : minSum Lc kc = Lc.sum := by unfold minSum; rw [hkc_full, List.take_length]
            by_cases hfb4 : f_b = 4
            · have hv4w := hv_fb hfb4
              clear * - h2 hmc_full hLc_sum hLb_sum hLb_len hLc_len hcard' hd' hfb hfb4 hv4w hs2 hw hv hwv hP2 hQ1 hQ2 hQ3 hmc_le h0c_v hk_a hk_b hkc_full; omega
            · clear * - h2 hmc_full hLc_sum hLb_sum hLb_len hLc_len hcard' hd' hfb hfb4 hs2 hw hv hwv hP2 hQ1 hQ2 hQ3 hmc_le h0c_v hk_a hk_b hkc_full; omega
          · clear * - h2 hcomp_c htail_v h4t hLc_sum hLb_sum hLb_len hLc_len hcard' hd' hfb hs2 hw hv hwv hP2 hQ1 hQ2 hQ3 hmc_le h0c_v hk_a hk_b hkc_le hkc_full; omega
        · have h0c_vm1 : Lc[0]'hLc_pos ≤ v - 1 := by clear * - h0c_le h0c_v; omega
          by_cases hkc_full : kc = Lc.length
          · have hmc_full : minSum Lc kc = Lc.sum := by unfold minSum; rw [hkc_full, List.take_length]
            clear * - h2 hmc_full hLc_sum hLb_sum hLb_len hLc_len hcard' hd' hfb hs2 hw hv hwv hP2 hQ1 hQ2 hQ3 hmc_le h0c_vm1 hk_a hk_b hkc_full; omega
          · clear * - h2 hcomp_c htail_c h3_tail hLc_sum hLb_sum hLb_len hLc_len hcard' hd' hfb hs2 hw hv hwv hP2 hQ1 hQ2 hQ3 hmc_le h0c_vm1 hk_a hk_b hkc_le hkc_full; omega
  · by_cases hQ3 : maxSum Lc (kc - 1) + v ≤ minSum Lb (k + 1)
    · exact (res2_tight_s2_face_Q3 hfa hfb hs2 hd' hw hv hwv hcard' hab_c hac_c hb_sum hc_sum
        hLb_pos hLb_sort hLc_sort hLb_le hLc_le hLc_tight hLb_len hLc_len hLb_sum hLc_sum
        hkc_le hk_b hk_a hP1 hQ1 hP3 hQ3).elim Or.inl (fun h => Or.inr (Or.inl h))
    · have hmb1_lt : minSum Lb (k + 1) + 1 ≤ f_a := by clear * - hQ2 hQ3; omega
      by_cases hMc_eq : maxSum Lc (kc - 1) + v = f_a
      · exact Or.inl ⟨hMc_eq, hmb1_lt⟩
      · have hmc_eq : minSum Lc kc = maxSum Lc (kc - 1) + v := by
          clear * - hP1 hP3 hQ2 hMc_eq hmc_le h0c_le; omega
        have hall_v : ∀ y ∈ Lc, y = v :=
          list_all_eq_of_minSum_succ_eq_maxSum_add hLc_sort (k := kc - 1) (by clear * - hkc1 hkc_le; omega) hLc_le
            (by simpa [hkc_add] using hmc_eq)
        have hrep_c : Lc = List.replicate Lc.length v := List.eq_replicate_iff.mpr ⟨rfl, hall_v⟩
        have hMc_val : maxSum Lc (kc - 1) = (kc - 1) * v :=
          maxSum_replicate_eq hrep_c (by clear * - hkc_le; omega)
        have hmc_val : minSum Lc kc = kc * v := minSum_replicate_eq hrep_c hkc_le
        have hfa_val : f_a = kc * v + 1 := by
          have hkv : (kc - 1) * v + v = kc * v := by
            conv_rhs => rw [show kc = (kc - 1) + 1 by exact hkc_add.symm, add_mul, one_mul]
          clear * - hP1 hP3 hQ2 hMc_eq hmc_eq hMc_val hkv; omega
        have hcompl_k := minSum_add_maxSum_compl Lb (k := Lb.length - k) (Nat.sub_le _ _)
        rw [show Lb.length - (Lb.length - k) = k by clear * - hk_b; omega] at hcompl_k
        have hup_compl := minSum_upper_weak hLb_sort hLb_pos (r := Lb.length - k) (Nat.sub_le _ _)
        have h2k : 2 * k ≤ maxSum Lb k := by
          rcases hup_compl with h1 | h2
          · exfalso; clear * - h1 hcompl_k hLb_sum hLb_len hLc_len hcard' hd' hs2 hP1 hP3 hmc_val hfa_val hk_a hk_b hkc_le; omega
          · clear * - h2 hcompl_k hk_b; omega
        have hkc_v2 : kc * (v - 2) + w ≤ 6 := by
          have hkv2 : kc * (v - 2) + 2 * kc = kc * v := by
            rw [mul_comm, ← add_mul, show v - 2 + 2 = v by clear * - hv; omega, mul_comm]
          clear * - hkv2 hfa_val hP3 h2k hmc_val hk_a hkc1 hw hv; omega
        have hkc1_eq : kc = 1 := by
          by_contra hne
          have hmul : 2 * (v - 2) ≤ kc * (v - 2) := Nat.mul_le_mul_right _ (by clear * - hne hkc1; omega)
          clear * - hmul hkc_v2 hw hv; omega
        have hLc_s : Lc.sum = Lc.length * v := sum_replicate_eq hrep_c
        have hd_ge : (s + 2) * v + 3 ≤ d := by
          have h1 : (s + 1) * v ≤ Lc.length * v := Nat.mul_le_mul_right _ (by clear * - hac_c hLc_len; omega)
          have h2 : (s + 1) * v + v = (s + 2) * v := by ring
          clear * - h1 h2 hLc_s hLc_sum; omega
        have hfb_gt : f_a < f_b := by
          by_contra hle
          have hsv : (s + 2) * v = s * v + 2 * v := add_mul s 2 v
          have h4sv : 4 * s ≤ s * v := by rw [mul_comm]; exact Nat.mul_le_mul_left s hv
          have hfa_v : f_a = v + 1 := by rw [hkc1_eq, one_mul] at hfa_val; exact hfa_val
          clear * - hle hsv h4sv hd_ge hd' hfa_v hs2 hv; omega
        exact Or.inr (Or.inr ⟨hall_v, hfa_val, hfb_gt⟩)
  · exact (res2_tight_s2_face_Q3 hfa hfb hs2 hd' hw hv hwv hcard' hab_c hac_c hb_sum hc_sum
      hLb_pos hLb_sort hLc_sort hLb_le hLc_le hLc_tight hLb_len hLc_len hLb_sum hLc_sum
      hkc_le hk_b hk_a hP1 hQ1 hP3 hQ3).elim Or.inl (fun h => Or.inr (Or.inl h))

/-- For `s ≥ 2` and `Lb` supported on `{1, w}`, Branch 3 (`Mb(k) + w ≤ mc(kc) + 2`) with
    `Mc(kc - 1) + v = t`, `mb(k + 1) + 1 ≤ t`, and `q ≤ t` is impossible. -/
private lemma res2_tight_s2_branch3_1w_absurd {d q t s w v k : ℕ}
    {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqt : q ≤ t) (hs2 : 2 ≤ s) (hd : d = t + q + 2 + s)
    (hw : 3 ≤ w) (hv : 4 ≤ v)
    (hcard : b.card + c.card = t + q + 1) (hac_c : s + 3 ≤ c.card)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLc_le : ∀ y ∈ Lc, y ≤ v) (hLc_tight : ∀ y ∈ Lc, v - 1 ≤ y)
    (h1w : ∀ x ∈ Lb, x = 1 ∨ x = w)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (hk_lo : max 0 ((t - 3) - Lc.length) ≤ k) (hk_hi : k < min Lb.length (t - 3))
    (hMct : maxSum Lc (t - 3 - k - 1) + v = t)
    (hmbt : minSum Lb (k + 1) + 1 ≤ t)
    (hP3 : maxSum Lb k + w ≤ minSum Lc (t - 3 - k) + 2) : False := by
  have hLb_len : Lb.length + 4 = b.card := by have := congrArg Multiset.card hb_eq; simp at this; omega
  have hLc_len : Lc.length + 2 = c.card := by have := congrArg Multiset.card hc_eq; simp at this; omega
  have hLb_sum : Lb.sum + w + 3 = d := by have := congrArg Multiset.sum hb_eq; simp at this; omega
  have hLc_sum : Lc.sum + v + 3 = d := by have := congrArg Multiset.sum hc_eq; simp at this; omega
  set kc := t - 3 - k
  have hkc_le : kc ≤ Lc.length := by clear * - hk_lo; omega
  have hk_b : k < Lb.length := by clear * - hk_hi; omega
  have hk_a : k < t - 3 := by clear * - hk_hi; omega
  clear hk_lo hk_hi
  have hkc1 : 1 ≤ kc := by clear * - hk_a; omega
  have hkc_add : kc - 1 + 1 = kc := Nat.sub_add_cancel hkc1
  have hLc_pos : 0 < Lc.length := by clear * - hkc1 hkc_le; omega
  have hmc_le_t : minSum Lc kc ≤ t := by
    have h1 := head_golden_crossing hLc_sort (k := kc - 1) (by clear * - hkc1 hkc_le; omega)
    rw [hkc_add] at h1
    have h0 := hLc_le (Lc[0]'hLc_pos) (List.getElem_mem hLc_pos)
    clear * - h1 h0 hMct; omega
  have hMb_le : maxSum Lb k + w ≤ t + 2 := by omega
  have hLb_cnt : Lb.count 1 + Lb.count w = Lb.length := by
    have h1 : ∀ l : List ℕ, (∀ x ∈ l, x = 1 ∨ x = w) → l.count 1 + l.count w = l.length := by
      intro l; induction l with
      | nil => intro _; simp
      | cons u r ih =>
        intro h; have hu := h u (List.mem_cons_self ..)
        have hr := ih (fun x hx => h x (List.mem_cons_of_mem u hx))
        rcases hu with hu1 | huw
        · rw [hu1, List.count_cons_self, List.count_cons_of_ne (by omega), List.length_cons]; omega
        · rw [huw, List.count_cons_self, List.count_cons_of_ne (by omega), List.length_cons]; omega
    exact h1 Lb h1w
  have hLb_rep : Lb = List.replicate (Lb.count 1) 1 ++ List.replicate (Lb.count w) w := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    by_cases hic : i < Lb.count 1
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      by_contra hne
      have hiw : Lb[i]'hi1 = w := (h1w _ (List.getElem_mem hi1)).elim (fun h => absurd h hne) id
      have hdrop0 : (Lb.drop i).count 1 = 0 := List.count_eq_zero.mpr (fun hm => by
        rw [List.mem_iff_getElem] at hm; rcases hm with ⟨j, hj, heq1⟩
        rw [List.getElem_drop] at heq1
        have := list_getElem_mono_of_pairwise hLb_sort (show i ≤ i + j by omega) (by simp at hj; omega); omega)
      have htake_le : (Lb.take i).count 1 ≤ i := List.count_le_length.trans (by simp)
      have hsp : Lb.count 1 = (Lb.take i).count 1 + (Lb.drop i).count 1 := by
        rw [← List.count_append, List.take_append_drop]
      omega
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      by_contra hne
      have hi1' : Lb[i]'hi1 = 1 := (h1w _ (List.getElem_mem hi1)).elim id (fun h => absurd h hne)
      have htake_cnt : (Lb.take (i + 1)).count 1 = i + 1 := by
        have hall1 : Lb.take (i + 1) = List.replicate (i + 1) 1 :=
          List.eq_replicate_iff.mpr ⟨List.length_take_of_le (by omega), fun x hx => by
            rw [List.mem_iff_getElem] at hx; rcases hx with ⟨j, hj, rfl⟩
            rw [List.getElem_take]
            have := list_getElem_mono_of_pairwise hLb_sort (show j ≤ i by simp at hj; omega) hi1
            rcases h1w (Lb[j]'(by simp at hj; omega)) (List.getElem_mem (by simp at hj; omega)) with h | h <;> omega⟩
        rw [hall1, List.count_replicate_self]
      have hsp : Lb.count 1 = (Lb.take (i + 1)).count 1 + (Lb.drop (i + 1)).count 1 := by
        rw [← List.count_append, List.take_append_drop]
      omega
  by_cases hnw : Lb.count w ≤ k
  · have hcompl := minSum_add_maxSum_compl Lb (k := Lb.length - k) (by omega)
    rw [show Lb.length - (Lb.length - k) = k by omega] at hcompl
    have hmin_eq : minSum Lb (Lb.length - k) = Lb.length - k := by
      unfold minSum
      have hsub : Lb.take (Lb.length - k) =
          (List.replicate (Lb.count 1) 1 ++ List.replicate (Lb.count w) w).take (Lb.length - k) := by
        rw [← hLb_rep]
      rw [hsub, List.take_append_of_le_length (by simp; omega), List.take_replicate,
        min_eq_left (by omega), List.sum_replicate, smul_eq_mul]; omega
    omega
  · have hnw_ge : k + 1 ≤ Lb.count w := by omega
    have hMb_val : maxSum Lb k = k * w := by
      unfold maxSum
      have hdrop : Lb.drop (Lb.length - k) =
          (List.replicate (Lb.count 1) 1 ++ List.replicate (Lb.count w) w).drop (Lb.count 1 + (Lb.count w - k)) := by
        rw [show Lb.length - k = Lb.count 1 + (Lb.count w - k) by clear * - hLb_cnt hnw_ge; omega]
        exact congrArg (List.drop _) hLb_rep
      rw [hdrop, List.drop_append, List.length_replicate, List.drop_replicate, List.drop_replicate,
        show Lb.count 1 - (Lb.count 1 + (Lb.count w - k)) = 0 by omega, List.replicate_zero, List.nil_append,
        show Lb.count 1 + (Lb.count w - k) - Lb.count 1 = Lb.count w - k by omega,
        List.sum_replicate, smul_eq_mul, show Lb.count w - (Lb.count w - k) = k by clear * - hnw_ge; omega]
    have hMc_ge : 3 * (kc - 1) ≤ maxSum Lc (kc - 1) := by
      have h1 : ∀ l : List ℕ, (∀ y ∈ l, 3 ≤ y) → 3 * l.length ≤ l.sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons u r ih =>
          intro h; simp only [List.sum_cons, List.length_cons]
          have := h u (List.mem_cons_self ..); have := ih (fun y hy => h y (List.mem_cons_of_mem u hy)); omega
      have hdrop := h1 (Lc.drop (Lc.length - (kc - 1))) (fun y hy => by
        have := hLc_tight y (List.mem_of_mem_drop hy); omega)
      unfold maxSum; rwa [List.length_drop, show Lc.length - (Lc.length - (kc - 1)) = kc - 1 by omega] at hdrop
    have hLc_s_ge : 3 * Lc.length ≤ Lc.sum := by
      have h1 : ∀ l : List ℕ, (∀ y ∈ l, 3 ≤ y) → 3 * l.length ≤ l.sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons u r ih =>
          intro h; simp only [List.sum_cons, List.length_cons]
          have := h u (List.mem_cons_self ..); have := ih (fun y hy => h y (List.mem_cons_of_mem u hy)); omega
      exact h1 Lc (fun y hy => by have := hLc_tight y hy; omega)
    have h3k : 3 * k ≤ k * w := by rw [mul_comm]; exact Nat.mul_le_mul_left k hw
    have ht_le7 : t ≤ 7 := by omega
    have hLb_s_eq : Lb.sum = Lb.count 1 + Lb.count w * w := by
      conv_lhs => rw [hLb_rep]
      rw [List.sum_append, List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul]; omega
    have hw3 : w = 3 := by
      by_contra hne
      have h4k : 4 * k ≤ k * w := by rw [mul_comm]; exact Nat.mul_le_mul_left k (by omega)
      omega
    subst hw3
    have hkc2 : kc = 2 := by
      by_contra hne
      by_cases hkc1 : kc = 1
      · have hM0 : maxSum Lc 0 = 0 := by unfold maxSum; simp
        rw [show kc - 1 = 0 by omega, hM0] at hMct
        omega
      · omega
    have ht7 : t = 7 := by
      by_contra hne
      have ht6 : t = 6 := by omega
      have hq6 : q = 6 := by omega
      have hs2_eq : s = 2 := by omega
      have hv4 : v = 4 := by omega
      have hLc_len3 : Lc.length = 3 := by omega
      have hLc_all3 : ∀ y ∈ Lc, y = 3 := by
        intro y hy; by_contra hne3
        have hy4 : 4 ≤ y := by have := hLc_tight y hy; omega
        rcases list_perm_cons_of_mem hy with ⟨Lt, hLt⟩
        have hs1 := hLt.sum_eq; have hl1 := hLt.length_eq
        have h1 : ∀ l : List ℕ, (∀ z ∈ l, 3 ≤ z) → 3 * l.length ≤ l.sum := by
          intro l; induction l with
          | nil => intro _; simp
          | cons u r ih =>
            intro h; simp only [List.sum_cons, List.length_cons]
            have := h u (List.mem_cons_self ..); have := ih (fun z hz => h z (List.mem_cons_of_mem u hz)); omega
        have ht := h1 Lt (fun z hz => by have := hLc_tight z (hLt.mem_iff.mpr (List.mem_cons_of_mem y hz)); omega)
        simp at hs1 hl1; omega
      have hM1_3 : maxSum Lc 1 = 3 := by
        have hrep : Lc = List.replicate Lc.length 3 := List.eq_replicate_iff.mpr ⟨rfl, hLc_all3⟩
        rw [maxSum_replicate_eq hrep (by clear * - hLc_len3; omega)]
      rw [show kc - 1 = 1 by clear * - hkc2; omega, hM1_3] at hMct; clear * - hMct ht6 hv4; omega
    have hk2 : k = 2 := by omega
    have hv4 : v = 4 := by omega
    have hM1_3 : maxSum Lc 1 = 3 := by rw [show kc - 1 = 1 by omega] at hMct; omega
    have hLc_all3 : ∀ y ∈ Lc, y = 3 := by
      have hlast3 : Lc[Lc.length - 1]'(by omega) = 3 := by
        unfold maxSum at hM1_3
        have h1 : Lc.drop (Lc.length - 1) = [Lc[Lc.length - 1]'(by omega)] := by
          apply List.ext_getElem (by simp; omega); intro i hi1 hi2
          have hi0 : i = 0 := by simp at hi2; omega
          subst hi0; simp
        rw [h1, List.sum_singleton] at hM1_3; exact hM1_3
      intro y hy; rw [List.mem_iff_getElem] at hy; rcases hy with ⟨i, hi, rfl⟩
      have := list_getElem_mono_of_pairwise hLc_sort (show i ≤ Lc.length - 1 by omega) (by omega)
      have := hLc_tight _ (List.getElem_mem hi); omega
    have hLc_s3 : Lc.sum = 3 * Lc.length := by
      have hrep : Lc = List.replicate Lc.length 3 := List.eq_replicate_iff.mpr ⟨rfl, hLc_all3⟩
      rw [sum_replicate_eq hrep, mul_comm]
    have hc1_le1 : Lb.count 1 ≤ 1 := by omega
    have hmb3 : 7 ≤ minSum Lb (k + 1) := by
      unfold minSum; conv_rhs => rw [hLb_rep]
      rw [List.take_append, List.sum_append, List.length_replicate, List.take_replicate, List.take_replicate,
        List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul]; omega
    omega

private lemma res2_tight_try_s0_exact {d f_a f_b s w v k : ℕ}
    {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hfa : 4 ≤ f_a) (hfb : 4 ≤ f_b) (hs1 : 1 ≤ s) (hd' : d = f_a + f_b + 2 + s)
    (hw : 3 ≤ w) (hv : 4 ≤ v) (hcard' : b.card + c.card = f_a + f_b + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_pos : ∀ x ∈ b, 0 < x) (hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (hk_lo : max 0 ((f_a - 3) - Lc.length) ≤ k) (hk_hi : k < min Lb.length (f_a - 3))
    (hMc_eq : maxSum Lc (f_a - 3 - k - 1) + v = f_a)
    (hSb : ∃ Sb1 Sb2 : Multiset ℕ, (Lb : Multiset ℕ) = Sb1 + Sb2 ∧
      Sb1.card = k + 1 ∧ f_a + 2 ≤ Sb1.sum + w ∧ Sb1.sum + 1 ≤ f_a) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases hSb with ⟨Sb1, Sb2, hLb_sp, hSb1_c, hlo, hhi⟩
  set kc' := f_a - 3 - k - 1
  let Sc1 : Multiset ℕ := (Lc.drop (Lc.length - kc') : List ℕ)
  let Sc2 : Multiset ℕ := (Lc.take (Lc.length - kc') : List ℕ)
  have hLc_sp : (Lc : Multiset ℕ) = Sc1 + Sc2 := by
    simp only [Sc1, Sc2]
    exact Multiset.coe_eq_coe.mpr
      ((List.Perm.of_eq (List.take_append_drop (Lc.length - kc') Lc).symm).trans List.perm_append_comm)
  have hSc1_c : Sc1.card = kc' := by simp [Sc1]; omega
  have hSc1_s : Sc1.sum + v = f_a := by
    have : Sc1.sum = maxSum Lc kc' := by simp [Sc1, maxSum]
    omega
  exact realizable_res2_C1_s0 hd' hfa (by omega) hs1 hw (by omega) hcard' hb_sum hc_sum hb_pos hc_ge2
    hb_eq hc_eq (by omega) Sc1 Sc2 Sb1 Sb2 hLc_sp hSc1_c hSc1_s hLb_sp hSb1_c hlo hhi

private lemma res2_tight_sb_of_gap {Lb : List ℕ} {f_a w k : ℕ}
    (hw : 3 ≤ w) (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLb_pos : ∀ x ∈ Lb, 1 ≤ x)
    (hgap : maxGapOk (w - 2) Lb) (hk_lt : k < Lb.length)
    (hP1 : f_a + 1 ≤ maxSum Lb k + w) (hmb_le : minSum Lb (k + 1) + 1 ≤ f_a) :
    ∃ Sb1 Sb2 : Multiset ℕ, (Lb : Multiset ℕ) = Sb1 + Sb2 ∧
      Sb1.card = k + 1 ∧ f_a + 2 ≤ Sb1.sum + w ∧ Sb1.sum + 1 ≤ f_a := by
  by_cases hfw : f_a + 2 ≤ w
  · refine ⟨(Lb.take (k + 1) : List ℕ), (Lb.drop (k + 1) : List ℕ), ?_, by simp; omega, by omega, ?_⟩
    · exact Multiset.coe_eq_coe.mpr (List.Perm.of_eq (List.take_append_drop (k + 1) Lb).symm)
    · have : ((Lb.take (k + 1) : List ℕ) : Multiset ℕ).sum = minSum Lb (k + 1) := by simp [minSum]
      omega
  · have hMb_1 : f_a + 2 ≤ maxSum Lb (k + 1) + w := by
      have := maxSum_succ_ge_add_one hLb_pos hk_lt; omega
    rcases discrete_ivt_sorted hLb_sort hgap (k := k + 1) (by omega) (A := f_a + 2 - w) (B := f_a - 1)
      (by omega) (by omega) (by omega) (Or.inr (Or.inr (by omega))) with
      ⟨Sb1, Sb2, hLb_sp, hSb1_c, hlo, hhi⟩
    exact ⟨Sb1, Sb2, hLb_sp, hSb1_c, by omega, by omega⟩

private lemma res2_tight_sb_of_1w {Lb : List ℕ} {f_a w k : ℕ}
    (hw : 3 ≤ w) (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLb_pos : ∀ x ∈ Lb, 1 ≤ x)
    (h1w : ∀ x ∈ Lb, x = 1 ∨ x = w) (hk_lt : k < Lb.length)
    (hP1 : f_a + 1 ≤ maxSum Lb k + w) (hmb_le : minSum Lb (k + 1) + 1 ≤ f_a)
    (hmod : (f_a - minSum Lb (k + 1)) % (w - 1) ≠ 0) :
    ∃ Sb1 Sb2 : Multiset ℕ, (Lb : Multiset ℕ) = Sb1 + Sb2 ∧
      Sb1.card = k + 1 ∧ f_a + 2 ≤ Sb1.sum + w ∧ Sb1.sum + 1 ≤ f_a := by
  by_cases hfw : f_a + 2 ≤ w
  · refine ⟨(Lb.take (k + 1) : List ℕ), (Lb.drop (k + 1) : List ℕ), ?_, by simp; omega, by omega, ?_⟩
    · exact Multiset.coe_eq_coe.mpr (List.Perm.of_eq (List.take_append_drop (k + 1) Lb).symm)
    · have : ((Lb.take (k + 1) : List ℕ) : Multiset ℕ).sum = minSum Lb (k + 1) := by simp [minSum]
      omega
  · have hMb_1 : f_a + 2 ≤ maxSum Lb (k + 1) + w := by
      have := maxSum_succ_ge_add_one hLb_pos hk_lt; omega
    rcases sorted_1w_split_in_range hLb_sort hw h1w (k := k + 1) (by omega) (A := f_a + 2 - w) (B := f_a - 1)
      (by omega) (by omega) (by omega) (by simpa [show f_a - 1 + 1 = f_a by omega] using hmod) with
      ⟨Sb1, Sb2, hLb_sp, hSb1_c, hlo, hhi⟩
    exact ⟨Sb1, Sb2, hLb_sp, hSb1_c, by omega, by omega⟩

private lemma res2_tight_s1_check_face {d f_a f_b w v k : ℕ}
    {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (_hfa : 4 ≤ f_a) (hfb : 4 ≤ f_b) (hd' : d = f_a + f_b + 3)
    (hw : 3 ≤ w) (hv : 4 ≤ v) (hcard' : b.card + c.card = f_a + f_b + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_pos : ∀ x ∈ b, 0 < x)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLc_le : ∀ y ∈ Lc, y ≤ v) (hLc_tight : ∀ y ∈ Lc, v - 1 ≤ y)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (hk_lo : max 0 ((f_a - 3) - Lc.length) ≤ k) (hk_hi : k < min Lb.length (f_a - 3))
    (hP1 : f_a + 1 ≤ maxSum Lb k + w) (hQ1 : minSum Lb (k + 1) ≤ f_a)
    (hP23 : f_a + 1 ≤ minSum Lc (f_a - 3 - k) + 2 ∨ maxSum Lb k + w ≤ minSum Lc (f_a - 3 - k) + 2)
    (hQ2 : maxSum Lc (f_a - 3 - k - 1) + v ≤ f_a) :
    (maxSum Lc (f_a - 3 - k - 1) + v = f_a ∧ minSum Lb (k + 1) + 1 ≤ f_a) ∨
    ((∀ y ∈ Lc, y = v) ∧ f_a = (f_a - 3 - k) * v + 1) := by
  have hLb_pos : ∀ x ∈ Lb, 1 ≤ x := fun x hx =>
    hb_pos x (hb_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)))))
  have hLb_len : Lb.length + 4 = b.card := by have := congrArg Multiset.card hb_eq; simp at this; omega
  have hLc_len : Lc.length + 2 = c.card := by have := congrArg Multiset.card hc_eq; simp at this; omega
  have hLb_sum : Lb.sum + w + 3 = d := by have := congrArg Multiset.sum hb_eq; simp at this; omega
  have hLc_sum : Lc.sum + v + 3 = d := by have := congrArg Multiset.sum hc_eq; simp at this; omega
  have hLc_ge3 : ∀ y ∈ Lc, 3 ≤ y := fun y hy => by have := hLc_tight y hy; omega
  set kc := f_a - 3 - k
  have hkc_le : kc ≤ Lc.length := by clear * - hk_lo; omega
  have hk_b : k < Lb.length := by clear * - hk_hi; omega
  have hk_a : k < f_a - 3 := by clear * - hk_hi; omega
  clear hk_lo hk_hi
  have hkc1 : 1 ≤ kc := by clear * - hk_a; omega
  have hkc_add : kc - 1 + 1 = kc := Nat.sub_add_cancel hkc1
  have hLc_pos : 0 < Lc.length := by clear * - hkc1 hkc_le; omega
  have hmc_le := head_golden_crossing hLc_sort (k := kc - 1) (by clear * - hkc1 hkc_le; omega)
  rw [hkc_add] at hmc_le
  have h0_le : Lc[0]'hLc_pos ≤ v := hLc_le (Lc[0]'hLc_pos) (List.getElem_mem hLc_pos)
  have hmb1_lt : minSum Lb (k + 1) + 1 ≤ f_a := by
    have hup_k1 := minSum_upper_weak hLb_sort hLb_pos (r := k + 1) (by clear * - hk_b; omega)
    rcases hup_k1 with h1 | h2
    · clear * - h1 hk_a; omega
    · have hcomp_c := minSum_add_maxSum_compl Lc (k := kc) hkc_le
      have htail_c : 3 * (Lc.length - kc) ≤ maxSum Lc (Lc.length - kc) := by
        have h1 : ∀ l : List ℕ, (∀ y ∈ l, 3 ≤ y) → 3 * l.length ≤ l.sum := by
          intro l; induction l with
          | nil => intro _; simp
          | cons a r ih =>
            intro h; simp only [List.sum_cons, List.length_cons]
            have := h a (List.mem_cons_self ..)
            have := ih (fun y hy => h y (List.mem_cons_of_mem a hy)); omega
        have hdrop := h1 (Lc.drop kc) (fun y hy => hLc_ge3 y (List.mem_of_mem_drop hy))
        unfold maxSum; rw [show Lc.length - (Lc.length - kc) = kc by clear * - hkc_le; omega]
        simpa [List.length_drop] using hdrop
      by_cases hkc_full : kc = Lc.length
      · have hmc_full : minSum Lc kc = Lc.sum := by unfold minSum; rw [hkc_full, List.take_length]
        rcases hP23 with h2' | h3'
        · clear * - h2 h2' hmc_full hLc_sum hLb_sum hLb_len hLc_len hcard' hd' hfb hw hv hQ1 hP1 hk_a hkc_full; omega
        · clear * - h2 h3' hmc_full hLc_sum hLb_sum hLb_len hLc_len hcard' hd' hfb hw hv hQ1 hP1 hk_a hkc_full; omega
      · rcases hP23 with h2' | h3'
        · clear * - h2 h2' hcomp_c htail_c hLc_sum hLb_sum hLb_len hLc_len hcard' hd' hfb hw hv hQ1 hP1 hk_a hkc_le hkc_full; omega
        · clear * - h2 h3' hcomp_c htail_c hLc_sum hLb_sum hLb_len hLc_len hcard' hd' hfb hw hv hQ1 hP1 hk_a hkc_le hkc_full; omega
  by_cases hMc_eq : maxSum Lc (kc - 1) + v = f_a
  · exact Or.inl ⟨hMc_eq, hmb1_lt⟩
  · right
    have hmc_eq : minSum Lc kc = maxSum Lc (kc - 1) + v := by
      rcases hP23 with h2 | h3
      · clear * - h2 hQ2 hMc_eq hmc_le h0_le; omega
      · clear * - h3 hP1 hQ2 hMc_eq hmc_le h0_le; omega
    have hall_v : ∀ y ∈ Lc, y = v :=
      list_all_eq_of_minSum_succ_eq_maxSum_add hLc_sort (k := kc - 1) (by clear * - hkc1 hkc_le; omega) hLc_le
        (by simpa [hkc_add] using hmc_eq)
    have hrep : Lc = List.replicate Lc.length v := List.eq_replicate_iff.mpr ⟨rfl, hall_v⟩
    have hMc_val : maxSum Lc (kc - 1) = (kc - 1) * v := maxSum_replicate_eq hrep (by clear * - hkc_le; omega)
    have hfa_val : f_a = kc * v + 1 := by
      have hkv : (kc - 1) * v + v = kc * v := by
        conv_rhs => rw [show kc = (kc - 1) + 1 by exact hkc_add.symm, add_mul, one_mul]
      rcases hP23 with h2 | h3
      · clear * - h2 hQ2 hMc_eq hmc_eq hMc_val hkv; omega
      · clear * - h3 hP1 hQ2 hMc_eq hmc_eq hMc_val hkv; omega
    exact ⟨hall_v, hfa_val⟩

private lemma res2_tight_s1_1w_absurd {d q t w v kt kq : ℕ}
    {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (_hq4 : 4 ≤ q) (hqt : q ≤ t) (hd : d = t + q + 3)
    (hw : 3 ≤ w) (hv : 4 ≤ v)
    (hcard : b.card + c.card = t + q + 1) (hac_c : 4 ≤ c.card)
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (h1w : ∀ x ∈ Lb, x = 1 ∨ x = w)
    (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLc_le : ∀ y ∈ Lc, y ≤ v) (hLc_tight : ∀ y ∈ Lc, v - 1 ≤ y)
    (hLb_len : Lb.length + 4 = b.card) (hLc_len : Lc.length + 2 = c.card)
    (hLb_sum : Lb.sum + w + 3 = d) (hLc_sum : Lc.sum + v + 3 = d)
    (hkct_le : t - 3 - kt ≤ Lc.length) (hkt_b : kt < Lb.length) (hkt_a : kt < t - 3)
    (hkcq_le : q - 3 - kq ≤ Lc.length) (hkq_b : kq < Lb.length) (hkq_a : kq < q - 3)
    (hPt1 : t + 1 ≤ maxSum Lb kt + w)
    (hP23t : t + 1 ≤ minSum Lc (t - 3 - kt) + 2 ∨ maxSum Lb kt + w ≤ minSum Lc (t - 3 - kt) + 2)
    (hMct : maxSum Lc (t - 3 - kt - 1) + v = t) (hmbt : minSum Lb (kt + 1) + 1 ≤ t)
    (hMcq : maxSum Lc (q - 3 - kq - 1) + v = q) (hmbq : minSum Lb (kq + 1) + 1 ≤ q)
    (hmt0 : (t - minSum Lb (kt + 1)) % (w - 1) = 0)
    (hmq0 : (q - minSum Lb (kq + 1)) % (w - 1) = 0) : False := by
  have hm1 := mod_eq_of_sub_mod_zero (by clear * - hmbt; omega) hmt0
  have hm2 := mod_eq_of_sub_mod_zero (by clear * - hmbq; omega) hmq0
  rw [minSum_mod_of_1w hw h1w (by clear * - hkt_b; omega)] at hm1
  rw [minSum_mod_of_1w hw h1w (by clear * - hkq_b; omega)] at hm2
  have hd1 := dvd_sub_of_mod_eq (show kt + 1 ≤ t by clear * - hkt_a; omega) hm1
  have hd2 := dvd_sub_of_mod_eq (show kq + 1 ≤ q by clear * - hkq_a; omega) hm2
  have hd_sum : (w - 1) ∣ ((t - (kt + 1)) + (q - (kq + 1))) := Nat.dvd_add hd1 hd2
  have hd_b : (w - 1) ∣ (Lc.length + 4) := by
    have hdiv : ∀ l : List ℕ, (∀ x ∈ l, x = 1 ∨ x = w) → (w - 1) ∣ (l.sum - l.length) := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a rest ih =>
        intro h; have ha := h a (List.mem_cons_self ..)
        have hr := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
        have hrl := list_sum_ge_len_of_pos (L := rest) (fun x hx => by
          rcases h x (List.mem_cons_of_mem a hx) with h1 | hw' <;> omega)
        rcases ha with h1 | hw_a
        · rw [h1]
          have hsub : (1 + rest.sum) - (rest.length + 1) = rest.sum - rest.length := by omega
          simpa [List.sum_cons, List.length_cons, hsub] using hr
        · rw [hw_a]
          have hsub : (w + rest.sum) - (rest.length + 1) = (w - 1) + (rest.sum - rest.length) := by omega
          simpa [List.sum_cons, List.length_cons, hsub] using Nat.dvd_add dvd_rfl hr
    have hLb_div := hdiv Lb h1w
    have hLb_ge := list_sum_ge_len_of_pos hLb_pos
    have h1 : (w - 1) ∣ ((w - 1) + (Lb.sum - Lb.length)) := Nat.dvd_add dvd_rfl hLb_div
    rwa [show (w - 1) + (Lb.sum - Lb.length) = Lc.length + 4 by
      clear * - hLb_sum hLb_len hLc_len hcard hd hLb_ge hw; omega] at h1
  set kct := t - 3 - kt
  set kcq := q - 3 - kq
  have hkct1 : 1 ≤ kct := by clear * - hkt_a; omega
  have hkcq1 : 1 ≤ kcq := by clear * - hkq_a; omega
  have hkct_add : kct - 1 + 1 = kct := Nat.sub_add_cancel hkct1
  have hLc_pos : 0 < Lc.length := by clear * - hkct1 hkct_le; omega
  have hkc_sum_eq : kct + kcq = Lc.length + 1 := by
    have hMc_sum : maxSum Lc (kct - 1) + maxSum Lc (kcq - 1) + v = Lc.sum := by
      clear * - hMct hMcq hLc_sum hd; omega
    by_cases hall_v : ∀ y ∈ Lc, y = v
    · have hrep : Lc = List.replicate Lc.length v := List.eq_replicate_iff.mpr ⟨rfl, hall_v⟩
      have h1 : maxSum Lc (kct - 1) = (kct - 1) * v := maxSum_replicate_eq hrep (by clear * - hkct_le; omega)
      have h2 : maxSum Lc (kcq - 1) = (kcq - 1) * v := maxSum_replicate_eq hrep (by clear * - hkcq_le; omega)
      have h3 : Lc.sum = Lc.length * v := sum_replicate_eq hrep
      have h4 : (kct - 1 + (kcq - 1) + 1) * v = Lc.length * v := by
        rw [add_mul, add_mul, one_mul]; clear * - h1 h2 h3 hMc_sum; omega
      have h5 := Nat.eq_of_mul_eq_mul_right (by clear * - hv; omega : 0 < v) h4
      clear * - h5 hkct1 hkcq1; omega
    · have h0_eq : Lc[0]'hLc_pos = v - 1 := by
        push Not at hall_v; rcases hall_v with ⟨y, hy, hne⟩
        have hy_eq : y = v - 1 := by have hm1 := hLc_tight y hy; have hm2 := hLc_le y hy; clear * - hm1 hm2 hne; omega
        rw [List.mem_iff_getElem] at hy; rcases hy with ⟨i, hi, rfl⟩
        have hle0 := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le i) hi
        have hge0 := hLc_tight (Lc[0]'hLc_pos) (List.getElem_mem hLc_pos); clear * - hy_eq hle0 hge0; omega
      have h2val : ∀ y ∈ Lc, y = v - 1 ∨ y = v := fun y hy => by
        have hm1 := hLc_tight y hy; have hm2 := hLc_le y hy; clear * - hm1 hm2; omega
      have hhead_t := head_golden_crossing hLc_sort (k := kct - 1) (by clear * - hkct1 hkct_le; omega)
      rw [hkct_add, h0_eq] at hhead_t
      have hmct_eq : minSum Lc kct = maxSum Lc (kct - 1) + (v - 1) := by
        rcases hP23t with h2 | h3
        · clear * - h2 hMct hhead_t hv; omega
        · clear * - h3 hPt1 hMct hhead_t hv; omega
      have hkct2 : 2 ≤ kct := by
        by_contra hlt; have h1 : kct = 1 := by clear * - hlt hkct1; omega
        have hM0 : maxSum Lc 0 = 0 := by unfold maxSum; simp
        have ht_v : t = v := by rw [show kct - 1 = 0 by clear * - h1; omega, hM0] at hMct; clear * - hMct; omega
        have hL_ge : (v - 1) * Lc.length ≤ Lc.sum := by
          have hsub : ∀ l : List ℕ, (∀ y ∈ l, v - 1 ≤ y) → (v - 1) * l.length ≤ l.sum := by
            intro l; induction l with
            | nil => intro _; simp
            | cons a r ih =>
              intro h; simp only [List.sum_cons, List.length_cons, mul_add, mul_one]
              have := h a (List.mem_cons_self ..)
              have := ih (fun y hy => h y (List.mem_cons_of_mem a hy)); omega
          exact hsub Lc hLc_tight
        have h2v : (v - 1) * 2 ≤ (v - 1) * Lc.length := Nat.mul_le_mul_left _ (by clear * - hac_c hLc_len; omega)
        clear * - hL_ge h2v ht_v hLc_sum hd hqt _hq4 hv; omega
      have hkct_lt : kct < Lc.length := by
        by_contra hge; have heq : kct = Lc.length := by clear * - hge hkct_le; omega
        have hmc_f : minSum Lc kct = Lc.sum := by unfold minSum; rw [heq, List.take_length]
        clear * - hmc_f hmct_eq hMct hMcq hLc_sum hd _hq4 hv; omega
      rcases sorted_two_val_of_head_golden_eq hLc_sort (by clear * - hv; omega) h2val (k := kct - 1)
        (by clear * - hkct2; omega) (by clear * - hkct_lt hkct1; omega) h0_eq (by simpa [hkct_add] using hmct_eq) with
        hall_vm1 | hcnt1
      · have hrep : Lc = List.replicate Lc.length (v - 1) := List.eq_replicate_iff.mpr ⟨rfl, hall_vm1⟩
        have h1 : maxSum Lc (kct - 1) = (kct - 1) * (v - 1) := maxSum_replicate_eq hrep (by clear * - hkct_le; omega)
        have h2 : maxSum Lc (kcq - 1) = (kcq - 1) * (v - 1) := maxSum_replicate_eq hrep (by clear * - hkcq_le; omega)
        have h3 : Lc.sum = Lc.length * (v - 1) := sum_replicate_eq hrep
        have h4 : (kct - 1 + (kcq - 1) + 1) * (v - 1) + 1 = Lc.length * (v - 1) := by
          rw [add_mul, add_mul, one_mul]; clear * - h1 h2 h3 hMc_sum hv; omega
        have hdvd1 : (v - 1) ∣ 1 :=
          (Nat.dvd_add_right (dvd_mul_left (v - 1) _)).mp (h4 ▸ dvd_mul_left (v - 1) Lc.length)
        have := Nat.le_of_dvd Nat.one_pos hdvd1; clear * - this hv; omega
      · have hLc_tail_v : ∀ i (hi : i < Lc.length), 1 ≤ i → Lc[i]'hi = v := by
          intro i hi hi1; by_contra hne
          have hi_vm1 : Lc[i]'hi = v - 1 := (h2val _ (List.getElem_mem hi)).elim id (fun h => absurd h hne)
          have h2cnt : 2 ≤ Lc.count (v - 1) := by
            cases hL : Lc with
            | nil => simp [hL] at hi
            | cons a r =>
              simp only [hL, List.getElem_cons_zero] at h0_eq; subst h0_eq
              have hmem : v - 1 ∈ r := by
                have : r[i - 1]'(by simp [hL] at hi; omega) = v - 1 := by
                  cases i with
                  | zero => omega
                  | succ j => simpa [hL] using hi_vm1
                exact this ▸ List.getElem_mem (by simp [hL] at hi; omega)
              have := List.count_pos_iff.mpr hmem; simp [List.count_cons_self]; omega
          clear * - h2cnt hcnt1; omega
        have hdrop_v : ∀ r ≤ Lc.length - 1, maxSum Lc r = r * v := by
          intro r hr
          have hrep : Lc.drop (Lc.length - r) = List.replicate r v :=
            List.eq_replicate_iff.mpr ⟨by simp; clear * - hr hLc_pos; omega, fun y hy => by
              rw [List.mem_iff_getElem] at hy; rcases hy with ⟨j, hj, rfl⟩
              rw [List.getElem_drop]; exact hLc_tail_v _ (by simp at hj; clear * - hj hr hLc_pos; omega) (by clear * - hr hLc_pos; omega)⟩
          unfold maxSum; rw [hrep, List.sum_replicate, smul_eq_mul]
        have h1 := hdrop_v (kct - 1) (by clear * - hkct_le; omega)
        have h2 := hdrop_v (kcq - 1) (by clear * - hkcq_le; omega)
        have hLc_s : Lc.sum = Lc.length * v - 1 := by
          have hrep : Lc = (v - 1) :: List.replicate (Lc.length - 1) v := by
            apply List.ext_getElem (by simp; clear * - hLc_pos; omega)
            intro i hi1 hi2
            cases i with
            | zero => simpa using h0_eq
            | succ j => simp [hLc_tail_v (j + 1) hi1 (by omega)]
          conv_lhs => rw [hrep]
          rw [List.sum_cons, List.sum_replicate, smul_eq_mul]
          have hmul : (Lc.length - 1) * v + v = Lc.length * v := by
            conv_rhs => rw [show Lc.length = (Lc.length - 1) + 1 by clear * - hLc_pos; omega, add_mul, one_mul]
          clear * - hmul hv; omega
        have h4 : (kct - 1 + (kcq - 1) + 1) * v + 1 = Lc.length * v := by
          rw [add_mul, add_mul, one_mul]; clear * - h1 h2 hLc_s hMc_sum hv hLc_pos; omega
        have hdvd1 : v ∣ 1 :=
          (Nat.dvd_add_right (dvd_mul_left v _)).mp (h4 ▸ dvd_mul_left v Lc.length)
        have := Nat.le_of_dvd Nat.one_pos hdvd1; clear * - this hv; omega
  have hd_one : (w - 1) ∣ 1 := by
    have hsum_eq : (t - (kt + 1)) + (q - (kq + 1)) = (Lc.length + 4) + 1 := by
      clear * - hkc_sum_eq hkt_a hkq_a; omega
    exact (Nat.dvd_add_right hd_b).mp (hsum_eq ▸ hd_sum)
  have := Nat.le_of_dvd Nat.one_pos hd_one; clear * - this hw; omega

private lemma realizable_res2_tight_vge4_s1 {d q t w v : ℕ}
    {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqt : q ≤ t) (hd : d = t + q + 3)
    (hw : 3 ≤ w) (hv : 4 ≤ v)
    (hcard : b.card + c.card = t + q + 1)
    (_hab_c : 4 ≤ b.card) (hac_c : 4 ≤ c.card)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_pos : ∀ x ∈ b, 0 < x) (hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLc_tight : ∀ y ∈ Lc, v - 1 ≤ y)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (kt kq : ℕ)
    (hkt_lo : max 0 ((t - 3) - Lc.length) ≤ kt) (hkt_hi : kt < min Lb.length (t - 3))
    (hkq_lo : max 0 ((q - 3) - Lc.length) ≤ kq) (hkq_hi : kq < min Lb.length (q - 3))
    (hPt1 : t + 1 ≤ maxSum Lb kt + w) (hQt1 : minSum Lb (kt + 1) + 1 ≤ t + 1)
    (hPq1 : q + 1 ≤ maxSum Lb kq + w) (hQq1 : minSum Lb (kq + 1) + 1 ≤ q + 1)
    (ht_cross :
      (t + 1 ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ t) ∨
      (t + 1 ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ minSum Lb (kt + 1)) ∨
      (maxSum Lb kt + w ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ t) ∨
      (maxSum Lb kt + w ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ minSum Lb (kt + 1)))
    (hq_cross :
      (q + 1 ≤ minSum Lc (q - 3 - kq) + 2 ∧ maxSum Lc (q - 3 - kq - 1) + v ≤ q) ∨
      (q + 1 ≤ minSum Lc (q - 3 - kq) + 2 ∧ maxSum Lc (q - 3 - kq - 1) + v ≤ minSum Lb (kq + 1)) ∨
      (maxSum Lb kq + w ≤ minSum Lc (q - 3 - kq) + 2 ∧ maxSum Lc (q - 3 - kq - 1) + v ≤ q) ∨
      (maxSum Lb kq + w ≤ minSum Lc (q - 3 - kq) + 2 ∧ maxSum Lc (q - 3 - kq - 1) + v ≤ minSum Lb (kq + 1))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLb_pos : ∀ x ∈ Lb, 1 ≤ x := fun x hx =>
    hb_pos x (hb_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)))))
  have hLb_len : Lb.length + 4 = b.card := by have := congrArg Multiset.card hb_eq; simp at this; omega
  have hLc_len : Lc.length + 2 = c.card := by have := congrArg Multiset.card hc_eq; simp at this; omega
  have hLb_sum : Lb.sum + w + 3 = d := by have := congrArg Multiset.sum hb_eq; simp at this; omega
  have hLc_sum : Lc.sum + v + 3 = d := by have := congrArg Multiset.sum hc_eq; simp at this; omega
  have hkct_le : t - 3 - kt ≤ Lc.length := by clear * - hkt_lo; omega
  have hkt_b : kt < Lb.length := by clear * - hkt_hi; omega
  have hkt_a : kt < t - 3 := by clear * - hkt_hi; omega
  have hkcq_le : q - 3 - kq ≤ Lc.length := by clear * - hkq_lo; omega
  have hkq_b : kq < Lb.length := by clear * - hkq_hi; omega
  have hkq_a : kq < q - 3 := by clear * - hkq_hi; omega
  have hQt_le : minSum Lb (kt + 1) ≤ t := by clear * - hQt1; omega
  have hQq_le : minSum Lb (kq + 1) ≤ q := by clear * - hQq1; omega
  have hQ2t : maxSum Lc (t - 3 - kt - 1) + v ≤ t := by
    rcases ht_cross with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> clear * - h hQt_le <;> omega
  have hQ2q : maxSum Lc (q - 3 - kq - 1) + v ≤ q := by
    rcases hq_cross with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> clear * - h hQq_le <;> omega
  have hP23t : t + 1 ≤ minSum Lc (t - 3 - kt) + 2 ∨ maxSum Lb kt + w ≤ minSum Lc (t - 3 - kt) + 2 := by
    rcases ht_cross with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr h
  have hP23q : q + 1 ≤ minSum Lc (q - 3 - kq) + 2 ∨ maxSum Lb kq + w ≤ minSum Lc (q - 3 - kq) + 2 := by
    rcases hq_cross with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr h
  clear ht_cross hq_cross hQt1 hQq1
  rcases res2_tight_s1_check_face (by clear * - hq4 hqt; omega) hq4 hd hw hv hcard hb_sum hc_sum hb_pos
    hLb_sort hLc_sort hLc_le hLc_tight hb_eq hc_eq hkt_lo hkt_hi hPt1 hQt_le hP23t hQ2t with
    ⟨hMct, hmbt⟩ | ⟨hall_v, ht_mod1⟩
  · rcases maxGapOk_w_sub2_or_1w hLb_sort hw hLb_pos hLb_le with hgap | h1w
    · exact res2_tight_try_s0_exact (by clear * - hq4 hqt; omega) hq4 le_rfl (by clear * - hd; omega) hw hv hcard hb_sum hc_sum hb_pos hc_ge2
        hb_eq hc_eq hkt_lo hkt_hi hMct (res2_tight_sb_of_gap hw hLb_sort hLb_pos hgap hkt_b hPt1 hmbt)
    · by_cases hmt : (t - minSum Lb (kt + 1)) % (w - 1) ≠ 0
      · exact res2_tight_try_s0_exact (by clear * - hq4 hqt; omega) hq4 le_rfl (by clear * - hd; omega) hw hv hcard hb_sum hc_sum hb_pos hc_ge2
          hb_eq hc_eq hkt_lo hkt_hi hMct (res2_tight_sb_of_1w hw hLb_sort hLb_pos h1w hkt_b hPt1 hmbt hmt)
      · rcases res2_tight_s1_check_face (f_a := q) (f_b := t) hq4 (by clear * - hq4 hqt; omega) (by clear * - hd; omega) hw hv
          (by clear * - hcard; omega) hb_sum hc_sum hb_pos hLb_sort hLc_sort hLc_le hLc_tight hb_eq hc_eq
          hkq_lo hkq_hi hPq1 hQq_le hP23q hQ2q with ⟨hMcq, hmbq⟩ | ⟨hall_v, hq_mod1⟩
        · by_cases hmq : (q - minSum Lb (kq + 1)) % (w - 1) ≠ 0
          · rcases res2_tight_try_s0_exact (f_a := q) (f_b := t) hq4 (by clear * - hq4 hqt; omega) le_rfl (by clear * - hd; omega) hw hv
              (by clear * - hcard; omega) hb_sum hc_sum hb_pos hc_ge2 hb_eq hc_eq hkq_lo hkq_hi hMcq
              (res2_tight_sb_of_1w hw hLb_sort hLb_pos h1w hkq_b hPq1 hmbq hmq) with
              ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
            refine ⟨x, y, z, ?_, hfy, hfz, hxyz, htr⟩
            rw [hfx]; simp only [← Multiset.singleton_add]; abel
          · exact False.elim (res2_tight_s1_1w_absurd hq4 hqt hd hw hv hcard hac_c hLb_pos h1w hLc_sort
              hLc_le hLc_tight hLb_len hLc_len hLb_sum hLc_sum hkct_le hkt_b hkt_a hkcq_le hkq_b hkq_a
              hPt1 hP23t hMct hmbt hMcq hmbq (not_not.mp hmt) (not_not.mp hmq))
        · exfalso
          have hrep : Lc = List.replicate Lc.length v := List.eq_replicate_iff.mpr ⟨rfl, hall_v⟩
          have hMct_val : maxSum Lc (t - 3 - kt - 1) = (t - 3 - kt - 1) * v :=
            maxSum_replicate_eq hrep (by clear * - hkct_le; omega)
          have hLc_s : Lc.sum = Lc.length * v := sum_replicate_eq hrep
          have hsum_v : ((t - 3 - kt) + (q - 3 - kq)) * v + 1 = (Lc.length + 1) * v := by
            have h1 : (t - 3 - kt - 1) * v + v = (t - 3 - kt) * v := by
              conv_rhs => rw [show t - 3 - kt = (t - 3 - kt - 1) + 1 by clear * - hkt_a; omega, add_mul, one_mul]
            rw [add_mul, add_mul, one_mul]; clear * - h1 hMct hMct_val hq_mod1 hLc_s hLc_sum hd; omega
          have hdvd1 : v ∣ 1 :=
            (Nat.dvd_add_right (dvd_mul_left v _)).mp (hsum_v ▸ dvd_mul_left v (Lc.length + 1))
          have := Nat.le_of_dvd Nat.one_pos hdvd1; clear * - this hv; omega
  · exfalso
    have hrep : Lc = List.replicate Lc.length v := List.eq_replicate_iff.mpr ⟨rfl, hall_v⟩
    have hLc_s : Lc.sum = Lc.length * v := sum_replicate_eq hrep
    rcases res2_tight_s1_check_face (f_a := q) (f_b := t) hq4 (by clear * - hq4 hqt; omega) (by clear * - hd; omega) hw hv
      (by clear * - hcard; omega) hb_sum hc_sum hb_pos hLb_sort hLc_sort hLc_le hLc_tight hb_eq hc_eq
      hkq_lo hkq_hi hPq1 hQq_le hP23q hQ2q with ⟨hMcq, _⟩ | ⟨_, hq_mod1⟩
    · have hMcq_val : maxSum Lc (q - 3 - kq - 1) = (q - 3 - kq - 1) * v :=
        maxSum_replicate_eq hrep (by clear * - hkcq_le; omega)
      have hsum_v : ((t - 3 - kt) + (q - 3 - kq)) * v + 1 = (Lc.length + 1) * v := by
        have h1 : (q - 3 - kq - 1) * v + v = (q - 3 - kq) * v := by
          conv_rhs => rw [show q - 3 - kq = (q - 3 - kq - 1) + 1 by clear * - hkq_a; omega, add_mul, one_mul]
        rw [add_mul, add_mul, one_mul]; clear * - h1 hMcq hMcq_val ht_mod1 hLc_s hLc_sum hd; omega
      have hdvd1 : v ∣ 1 :=
        (Nat.dvd_add_right (dvd_mul_left v _)).mp (hsum_v ▸ dvd_mul_left v (Lc.length + 1))
      have := Nat.le_of_dvd Nat.one_pos hdvd1; clear * - this hv; omega
    · have hsum_v : ((t - 3 - kt) + (q - 3 - kq)) * v + 2 = (Lc.length + 1) * v := by
        rw [add_mul, add_mul, one_mul]; clear * - ht_mod1 hq_mod1 hLc_s hLc_sum hd; omega
      have hdvd2 : v ∣ 2 :=
        (Nat.dvd_add_right (dvd_mul_left v _)).mp (hsum_v ▸ dvd_mul_left v (Lc.length + 1))
      have := Nat.le_of_dvd (by decide) hdvd2; clear * - this hv; omega

private lemma realizable_res2_tight_vge4_s2 {d q t s w v : ℕ}
    {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqt : q ≤ t) (hs2 : 2 ≤ s) (hd : d = t + q + 2 + s)
    (hw : 3 ≤ w) (hv : 4 ≤ v) (hwv : 7 ≤ w + v)
    (hcard : b.card + c.card = t + q + 1)
    (hab_c : s + 3 ≤ b.card) (hac_c : s + 3 ≤ c.card)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_pos : ∀ x ∈ b, 0 < x) (hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLc_tight : ∀ y ∈ Lc, v - 1 ≤ y)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (kt kq : ℕ)
    (hkt_lo : max 0 ((t - 3) - Lc.length) ≤ kt) (hkt_hi : kt < min Lb.length (t - 3))
    (hkq_lo : max 0 ((q - 3) - Lc.length) ≤ kq) (hkq_hi : kq < min Lb.length (q - 3))
    (hPt1 : t + 1 ≤ maxSum Lb kt + w) (hQt1 : minSum Lb (kt + 1) + 1 ≤ t + s)
    (hPq1 : q + 1 ≤ maxSum Lb kq + w) (hQq1 : minSum Lb (kq + 1) + 1 ≤ q + s)
    (ht_cross :
      (t + s ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ t) ∨
      (t + s ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ minSum Lb (kt + 1)) ∨
      (maxSum Lb kt + w ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ t) ∨
      (maxSum Lb kt + w ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ minSum Lb (kt + 1)))
    (hq_cross :
      (q + s ≤ minSum Lc (q - 3 - kq) + 2 ∧ maxSum Lc (q - 3 - kq - 1) + v ≤ q) ∨
      (q + s ≤ minSum Lc (q - 3 - kq) + 2 ∧ maxSum Lc (q - 3 - kq - 1) + v ≤ minSum Lb (kq + 1)) ∨
      (maxSum Lb kq + w ≤ minSum Lc (q - 3 - kq) + 2 ∧ maxSum Lc (q - 3 - kq - 1) + v ≤ q) ∨
      (maxSum Lb kq + w ≤ minSum Lc (q - 3 - kq) + 2 ∧ maxSum Lc (q - 3 - kq - 1) + v ≤ minSum Lb (kq + 1))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLb_pos : ∀ x ∈ Lb, 1 ≤ x := fun x hx =>
    hb_pos x (hb_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)))))
  have hLb_len : Lb.length + 4 = b.card := by have := congrArg Multiset.card hb_eq; simp at this; omega
  have hLc_len : Lc.length + 2 = c.card := by have := congrArg Multiset.card hc_eq; simp at this; omega
  have hLb_sum : Lb.sum + w + 3 = d := by have := congrArg Multiset.sum hb_eq; simp at this; omega
  have hLc_sum : Lc.sum + v + 3 = d := by have := congrArg Multiset.sum hc_eq; simp at this; omega
  have hkct_le : t - 3 - kt ≤ Lc.length := by clear * - hkt_lo; omega
  have hkt_b : kt < Lb.length := by clear * - hkt_hi; omega
  have hkt_a : kt < t - 3 := by clear * - hkt_hi; omega
  have hkcq_le : q - 3 - kq ≤ Lc.length := by clear * - hkq_lo; omega
  have hkq_b : kq < Lb.length := by clear * - hkq_hi; omega
  have hkq_a : kq < q - 3 := by clear * - hkq_hi; omega
  have hv_q4 : q = 4 → v ≤ max 4 w := fun hq4_eq => by
    have hkq0 : kq = 0 := by clear * - hq4_eq hkq_a; omega
    have hmb1 : minSum Lb (kq + 1) ≤ w := by
      have h1 : Lb.take 1 = [Lb[0]'(by clear * - hkq_b; omega)] := by
        cases Lb with
        | nil => exact absurd (by clear * - hkq_b; omega : 0 < ([] : List ℕ).length) (by simp)
        | cons u r => simp
      unfold minSum; rw [hkq0, Nat.zero_add, h1, List.sum_singleton]
      exact hLb_le _ (List.getElem_mem (by clear * - hkq_b; omega))
    rcases hq_cross with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> clear * - h hq4_eq hmb1 <;> omega
  have hv_t4 : t = 4 → v ≤ max 4 w := fun ht4_eq => by
    have hkt0 : kt = 0 := by clear * - ht4_eq hkt_a; omega
    have hmb1 : minSum Lb (kt + 1) ≤ w := by
      have h1 : Lb.take 1 = [Lb[0]'(by clear * - hkt_b; omega)] := by
        cases Lb with
        | nil => exact absurd (by clear * - hkt_b; omega : 0 < ([] : List ℕ).length) (by simp)
        | cons u r => simp
      unfold minSum; rw [hkt0, Nat.zero_add, h1, List.sum_singleton]
      exact hLb_le _ (List.getElem_mem (by clear * - hkt_b; omega))
    rcases ht_cross with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> clear * - h ht4_eq hmb1 <;> omega
  have ht_res := res2_tight_s2_face (by clear * - hq4 hqt; omega) hq4 hs2 hd hw hv hwv hv_q4 hcard hab_c hac_c
    hb_sum hc_sum hb_pos hc_ge2 hLb_sort hLc_sort hLb_le hLc_le hLc_tight hb_eq hc_eq
    hkt_lo hkt_hi hPt1 hQt1 ht_cross
  rcases ht_res with ⟨hMct, hmbt⟩ | ⟨hw3, hv4, _, ht_mod⟩ | ⟨_, _, hlt⟩
  · rcases maxGapOk_w_sub2_or_1w hLb_sort hw hLb_pos hLb_le with hgap | h1w
    · exact res2_tight_try_s0_exact (by clear * - hq4 hqt; omega) hq4 (by clear * - hs2; omega) hd hw hv hcard
        hb_sum hc_sum hb_pos hc_ge2 hb_eq hc_eq hkt_lo hkt_hi hMct
        (res2_tight_sb_of_gap hw hLb_sort hLb_pos hgap hkt_b hPt1 hmbt)
    · by_cases hmt : (t - minSum Lb (kt + 1)) % (w - 1) ≠ 0
      · exact res2_tight_try_s0_exact (by clear * - hq4 hqt; omega) hq4 (by clear * - hs2; omega) hd hw hv hcard
          hb_sum hc_sum hb_pos hc_ge2 hb_eq hc_eq hkt_lo hkt_hi hMct
          (res2_tight_sb_of_1w hw hLb_sort hLb_pos h1w hkt_b hPt1 hmbt hmt)
      · exfalso
        rcases ht_cross with ⟨hP2, _⟩ | ⟨_, hQ3⟩ | ⟨hP3, _⟩ | ⟨_, hQ3⟩
        · set kct := t - 3 - kt
          have hkct1 : 1 ≤ kct := by clear * - hkt_a; omega
          have hkct_add : kct - 1 + 1 = kct := Nat.sub_add_cancel hkct1
          have hLc_pos : 0 < Lc.length := by clear * - hkct1 hkct_le; omega
          have hmc_le := head_golden_crossing hLc_sort (k := kct - 1) (by clear * - hkct1 hkct_le; omega)
          rw [hkct_add] at hmc_le
          have h0_le : Lc[0]'hLc_pos ≤ v := hLc_le (Lc[0]'hLc_pos) (List.getElem_mem hLc_pos)
          have hs_eq2 : s = 2 := by clear * - hs2 hP2 hMct hmc_le h0_le; omega
          have hmc_eq : minSum Lc kct = maxSum Lc (kct - 1) + v := by clear * - hs2 hP2 hMct hmc_le h0_le; omega
          have hall_v : ∀ y ∈ Lc, y = v :=
            list_all_eq_of_minSum_succ_eq_maxSum_add hLc_sort (k := kct - 1) (by clear * - hkct1 hkct_le; omega) hLc_le
              (by simpa [hkct_add] using hmc_eq)
          have hrep_c : Lc = List.replicate Lc.length v := List.eq_replicate_iff.mpr ⟨rfl, hall_v⟩
          have hLc_s : Lc.sum = Lc.length * v := sum_replicate_eq hrep_c
          have hMct_v : maxSum Lc (kct - 1) = (kct - 1) * v := maxSum_replicate_eq hrep_c (by clear * - hkct_le; omega)
          have ht_v : t = kct * v := by
            have h1 : (kct - 1) * v + v = kct * v := by
              conv_rhs => rw [show kct = (kct - 1) + 1 by exact hkct_add.symm, add_mul, one_mul]
            clear * - h1 hMct hMct_v; omega
          have hq_res := res2_tight_s2_face (f_a := q) (f_b := t) hq4 (by clear * - hq4 hqt; omega) hs2 (by clear * - hd; omega) hw hv hwv hv_t4
            (by clear * - hcard; omega) hab_c hac_c hb_sum hc_sum hb_pos hc_ge2 hLb_sort hLc_sort hLb_le hLc_le
            hLc_tight hb_eq hc_eq hkq_lo hkq_hi hPq1 hQq1 hq_cross
          rcases hq_res with ⟨hMcq, _⟩ | ⟨_, _, _, hq_mod⟩ | ⟨_, hq_mod1, _⟩
          · set kcq := q - 3 - kq
            have hkcq1 : 1 ≤ kcq := by clear * - hkq_a; omega
            have hMcq_v : maxSum Lc (kcq - 1) = (kcq - 1) * v := maxSum_replicate_eq hrep_c (by clear * - hkcq_le; omega)
            have hq_v : q = kcq * v := by
              have h1 : (kcq - 1) * v + v = kcq * v := by
                conv_rhs => rw [show kcq = (kcq - 1) + 1 by clear * - hkcq1; omega, add_mul, one_mul]
              clear * - h1 hMcq hMcq_v; omega
            have hsum_v : (kct + kcq) * v + 1 = (Lc.length + 1) * v := by
              rw [add_mul, add_mul, one_mul]; clear * - ht_v hq_v hLc_s hLc_sum hd hs_eq2; omega
            have hdvd1 : v ∣ 1 :=
              (Nat.dvd_add_right (dvd_mul_left v (kct + kcq))).mp (hsum_v ▸ dvd_mul_left v (Lc.length + 1))
            have := Nat.le_of_dvd Nat.one_pos hdvd1; clear * - this hv; omega
          · have hall2 : ∀ x ∈ Lb, x = 2 := hq_mod.elim (fun h => h.1) (fun h => h.1)
            have h0 := hall2 (Lb[0]'(by clear * - hkt_b; omega)) (List.getElem_mem (by clear * - hkt_b; omega))
            rcases h1w (Lb[0]'(by clear * - hkt_b; omega)) (List.getElem_mem (by clear * - hkt_b; omega)) with h | h <;>
              clear * - h h0 hw <;> omega
          · set kcq := q - 3 - kq
            have hsum_v : (kct + kcq) * v + 2 = (Lc.length + 1) * v := by
              rw [add_mul, add_mul, one_mul]; clear * - ht_v hq_mod1 hLc_s hLc_sum hd hs_eq2; omega
            have hdvd2 : v ∣ 2 :=
              (Nat.dvd_add_right (dvd_mul_left v (kct + kcq))).mp (hsum_v ▸ dvd_mul_left v (Lc.length + 1))
            have := Nat.le_of_dvd (by decide) hdvd2; clear * - this hv; omega
        · clear * - hMct hmbt hQ3; omega
        · exact res2_tight_s2_branch3_1w_absurd hq4 hqt hs2 hd hw hv hcard hac_c hb_sum hc_sum
            hLb_sort hLc_sort hLc_le hLc_tight h1w hb_eq hc_eq hkt_lo hkt_hi hMct hmbt hP3
        · clear * - hMct hmbt hQ3; omega
  · exfalso
    clear hkt_lo hkt_hi hkq_lo hkq_hi
    have hLc_pos : 0 < Lc.length := by clear * - hkq_a hkcq_le; omega
    rcases ht_mod with ⟨hLb2, hLc3, ht5⟩ | ⟨hLb2, hLc_c3, ht3⟩
    · have hLb_rep : Lb = List.replicate Lb.length 2 := List.eq_replicate_iff.mpr ⟨rfl, hLb2⟩
      have hLc_rep : Lc = List.replicate Lc.length 3 := List.eq_replicate_iff.mpr ⟨rfl, hLc3⟩
      have hLb_s : Lb.sum = 2 * Lb.length := by rw [sum_replicate_eq hLb_rep, mul_comm]
      have hLc_s : Lc.sum = 3 * Lc.length := by rw [sum_replicate_eq hLc_rep, mul_comm]
      have hMbq : maxSum Lb kq = 2 * kq := by rw [maxSum_replicate_eq hLb_rep (by clear * - hkq_b; omega), mul_comm]
      have hmbq : minSum Lb (kq + 1) = 2 * (kq + 1) := by rw [minSum_replicate_eq hLb_rep (by clear * - hkq_b; omega), mul_comm]
      have hmcq : minSum Lc (q - 3 - kq) = 3 * (q - 3 - kq) := by rw [minSum_replicate_eq hLc_rep hkcq_le, mul_comm]
      have hMcq : maxSum Lc (q - 3 - kq - 1) = 3 * (q - 3 - kq - 1) := by rw [maxSum_replicate_eq hLc_rep (by clear * - hkcq_le; omega), mul_comm]
      rw [hMbq] at hPq1; rw [hmbq] at hQq1
      rw [hMbq, hmbq, hmcq, hMcq] at hq_cross
      rcases hq_cross with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        clear * - h1 h2 hPq1 hQq1 hLb_s hLc_s hLb_sum hLc_sum hLb_len hLc_len hcard hd hw3 hv4 hs2 ht5 hkq_a <;> omega
    · have hLb_rep : Lb = List.replicate Lb.length 2 := List.eq_replicate_iff.mpr ⟨rfl, hLb2⟩
      have hLb_s : Lb.sum = 2 * Lb.length := by rw [sum_replicate_eq hLb_rep, mul_comm]
      have hLc34 : ∀ y ∈ Lc, y = 3 ∨ y = 4 := fun y hy => by
        have hm1 := hLc_tight y hy; have hm2 := hLc_le y hy; clear * - hv4 hm1 hm2; omega
      have h0c3 : Lc[0]'hLc_pos = 3 := by
        have h3in : 3 ∈ Lc := List.count_pos_iff.mp (by clear * - hLc_c3; omega)
        rw [List.mem_iff_getElem] at h3in; rcases h3in with ⟨i, hi, hi3⟩
        have hm1 := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le i) hi
        have hm2 := hLc_tight (Lc[0]'hLc_pos) (List.getElem_mem hLc_pos); clear * - hi3 hm1 hm2 hv4; omega
      have hLc_tail4 : ∀ i (hi : i < Lc.length), 1 ≤ i → Lc[i]'hi = 4 := by
        intro i hi hi1; by_contra hne
        have h3 : Lc[i]'hi = 3 := (hLc34 _ (List.getElem_mem hi)).elim id (fun h => absurd h hne)
        have h2c : 2 ≤ Lc.count 3 := by
          cases hL : Lc with
          | nil => simp [hL] at hi
          | cons a r =>
            simp only [hL, List.getElem_cons_zero] at h0c3; subst h0c3
            have hmem : 3 ∈ r := by
              have : r[i - 1]'(by simp [hL] at hi; omega) = 3 := by
                cases i with
                | zero => omega
                | succ j => simpa [hL] using h3
              exact this ▸ List.getElem_mem (by simp [hL] at hi; omega)
            have := List.count_pos_iff.mpr hmem; simp [List.count_cons_self]; omega
        clear * - h2c hLc_c3; omega
      have hLc_rep : Lc = 3 :: List.replicate (Lc.length - 1) 4 := by
        apply List.ext_getElem (by simp; clear * - hLc_pos; omega)
        intro i hi1 hi2
        cases i with
        | zero => simpa using h0c3
        | succ j => simp [hLc_tail4 (j + 1) hi1 (by omega)]
      have hLc_s : Lc.sum = 4 * Lc.length - 1 := by
        conv_lhs => rw [hLc_rep]
        rw [List.sum_cons, List.sum_replicate, smul_eq_mul]; clear * - hLc_pos; omega
      have hMbq : maxSum Lb kq = 2 * kq := by rw [maxSum_replicate_eq hLb_rep (by clear * - hkq_b; omega), mul_comm]
      have hmbq : minSum Lb (kq + 1) = 2 * (kq + 1) := by rw [minSum_replicate_eq hLb_rep (by clear * - hkq_b; omega), mul_comm]
      have hmcq : minSum Lc (q - 3 - kq) = 4 * (q - 3 - kq) - 1 := by
        unfold minSum; conv_lhs => rw [hLc_rep]
        rw [show q - 3 - kq = (q - 3 - kq - 1) + 1 by clear * - hkq_a; omega, List.take_succ_cons,
          List.take_replicate, min_eq_left (by clear * - hkcq_le; omega), List.sum_cons, List.sum_replicate, smul_eq_mul]
        clear * - hkq_a; omega
      have hMcq : maxSum Lc (q - 3 - kq - 1) = 4 * (q - 3 - kq - 1) := by
        unfold maxSum
        have hdrop : Lc.drop (Lc.length - (q - 3 - kq - 1)) =
            (3 :: List.replicate (Lc.length - 1) 4).drop ((Lc.length - (q - 3 - kq)) + 1) := by
          rw [show Lc.length - (q - 3 - kq - 1) = (Lc.length - (q - 3 - kq)) + 1 by clear * - hkq_a hkcq_le; omega]
          exact congrArg (List.drop _) hLc_rep
        rw [hdrop, List.drop_succ_cons, List.drop_replicate, List.sum_replicate, smul_eq_mul, mul_comm]
        congr 1; clear * - hkq_a hkcq_le; omega
      rw [hMbq] at hPq1; rw [hmbq] at hQq1
      rw [hMbq, hmbq, hmcq, hMcq] at hq_cross
      rcases hq_cross with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        clear * - h1 h2 hPq1 hQq1 hLb_s hLc_s hLb_sum hLc_sum hLb_len hLc_len hcard hd hw3 hv4 hs2 ht3 hkq_a <;> omega
  · clear * - hlt hqt; omega

private lemma realizable_res2_tight_vge4 {d q t s w v : ℕ}
    {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s) (hd : d = t + q + 2 + s)
    (hw : 3 ≤ w) (hv : 4 ≤ v) (hwv : 7 ≤ w + v)
    (hcard : b.card + c.card = t + q + 1)
    (hab_c : s + 3 ≤ b.card) (hac_c : s + 3 ≤ c.card)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_pos : ∀ x ∈ b, 0 < x) (hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hLc_tight : ∀ y ∈ Lc, v - 1 ≤ y)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (kt kq : ℕ)
    (hkt_lo : max 0 ((t - 3) - Lc.length) ≤ kt) (hkt_hi : kt < min Lb.length (t - 3))
    (hkq_lo : max 0 ((q - 3) - Lc.length) ≤ kq) (hkq_hi : kq < min Lb.length (q - 3))
    (hPt1 : t + 1 ≤ maxSum Lb kt + w) (hQt1 : minSum Lb (kt + 1) + 1 ≤ t + s)
    (hPq1 : q + 1 ≤ maxSum Lb kq + w) (hQq1 : minSum Lb (kq + 1) + 1 ≤ q + s)
    (ht_cross :
      (t + s ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ t) ∨
      (t + s ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ minSum Lb (kt + 1)) ∨
      (maxSum Lb kt + w ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ t) ∨
      (maxSum Lb kt + w ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ minSum Lb (kt + 1)))
    (hq_cross :
      (q + s ≤ minSum Lc (q - 3 - kq) + 2 ∧ maxSum Lc (q - 3 - kq - 1) + v ≤ q) ∨
      (q + s ≤ minSum Lc (q - 3 - kq) + 2 ∧ maxSum Lc (q - 3 - kq - 1) + v ≤ minSum Lb (kq + 1)) ∨
      (maxSum Lb kq + w ≤ minSum Lc (q - 3 - kq) + 2 ∧ maxSum Lc (q - 3 - kq - 1) + v ≤ q) ∨
      (maxSum Lb kq + w ≤ minSum Lc (q - 3 - kq) + 2 ∧ maxSum Lc (q - 3 - kq - 1) + v ≤ minSum Lb (kq + 1))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hs_eq1 : s = 1
  · subst hs_eq1
    exact realizable_res2_tight_vge4_s1 hq4 hqt (by omega) hw hv hcard hab_c hac_c
      hb_sum hc_sum hb_pos hc_ge2 hLb_sort hLc_sort hLb_le hLc_le hLc_tight hb_eq hc_eq
      kt kq hkt_lo hkt_hi hkq_lo hkq_hi hPt1 hQt1 hPq1 hQq1 ht_cross hq_cross
  · exact realizable_res2_tight_vge4_s2 hq4 hqt (by omega) hd hw hv hwv hcard hab_c hac_c
      hb_sum hc_sum hb_pos hc_ge2 hLb_sort hLc_sort hLb_le hLc_le hLc_tight hb_eq hc_eq
      kt kq hkt_lo hkt_hi hkq_lo hkq_hi hPt1 hQt1 hPq1 hQq1 ht_cross hq_cross

private lemma res2_C1_helly_Bwa_w3 {d q t s v kt kq : ℕ} {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s) (hd : d = t + q + 2 + s)
    (hv4_ge : 4 ≤ v) (_hv_max : ∀ y ∈ c, y ≤ v) (hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (_hab_c : s + 3 ≤ b.card) (hac_c : s + 3 ≤ c.card) (hcard : b.card + c.card = t + q + 1)
    (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hb_eq : b = 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (hall_w : ∀ x ∈ Lb, x = 3)
    (hkt_lo : max 0 ((t - 3) - Lc.length) ≤ kt) (hkt_hi : kt < min Lb.length (t - 3))
    (hkq_lo : max 0 ((q - 3) - Lc.length) ≤ kq) (hkq_hi : kq < min Lb.length (q - 3))
    (hct : maxSum Lb kt + 3 ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ minSum Lb (kt + 1) ∨
      maxSum Lb kt + 3 ≤ t ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ t)
    (hcq : maxSum Lb kq + 3 ≤ minSum Lc (q - 3 - kq) + 2 ∧ maxSum Lc (q - 3 - kq - 1) + v ≤ minSum Lb (kq + 1) ∨
      maxSum Lb kq + 3 ≤ q ∧ maxSum Lc (q - 3 - kq - 1) + v ≤ q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
    hc_ge2 y (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)))
  have hLb_len : Lb.length + 4 = b.card := by have := congrArg Multiset.card hb_eq; simp at this; omega
  have hLc_len : Lc.length + 2 = c.card := by have := congrArg Multiset.card hc_eq; simp at this; omega
  have hLb_sum : Lb.sum + 3 + 3 = d := by have := congrArg Multiset.sum hb_eq; simp at this; omega
  have hLc_sum : Lc.sum + v + 3 = d := by have := congrArg Multiset.sum hc_eq; simp at this; omega
  have hkct_le : t - 3 - kt ≤ Lc.length := by clear * - hkt_lo; omega
  have hkt_b : kt < Lb.length := by clear * - hkt_hi; omega
  have hkt_a : kt < t - 3 := by clear * - hkt_hi; omega
  have hkcq_le : q - 3 - kq ≤ Lc.length := by clear * - hkq_lo; omega
  have hkq_b : kq < Lb.length := by clear * - hkq_hi; omega
  have hkq_a : kq < q - 3 := by clear * - hkq_hi; omega
  clear hkt_lo hkt_hi hkq_lo hkq_hi
  set kct := t - 3 - kt
  set kcq := q - 3 - kq
  have hkct1 : 1 ≤ kct := by clear * - hkt_a; omega
  have hkcq1 : 1 ≤ kcq := by clear * - hkq_a; omega
  have hkct_add : kct - 1 + 1 = kct := Nat.sub_add_cancel hkct1
  have hLc_pos : 0 < Lc.length := by clear * - hkct1 hkct_le; omega
  have hcoe_rep : ∀ m u : ℕ, ((List.replicate m u : List ℕ) : Multiset ℕ) = Multiset.replicate m u := by
    intro m u; induction m with
    | zero => rfl
    | succ m ih => simp only [List.replicate_succ, multiset_coe_cons_eq, Multiset.replicate_succ, ih]
  set a := Lb.length + 1
  have hLb_rep0 : Lb = List.replicate Lb.length 3 := List.eq_replicate_iff.mpr ⟨rfl, hall_w⟩
  have hLb_s : Lb.sum = Lb.length * 3 := sum_replicate_eq hLb_rep0
  have hb_rep : b = Multiset.replicate a 3 + Multiset.replicate 3 1 := by
    rw [hb_eq, hLb_rep0, hcoe_rep]
    have hw_r : 3 ::ₘ Multiset.replicate Lb.length 3 = Multiset.replicate a 3 := by
      conv_rhs => rw [show a = Lb.length + 1 by rfl, Multiset.replicate_succ]
    have h1_r : 1 ::ₘ 1 ::ₘ ({1} : Multiset ℕ) = Multiset.replicate 3 1 := by decide
    rw [← hw_r, ← h1_r]; simp only [← Multiset.singleton_add]; abel
  have hMb_w : ∀ r ≤ Lb.length, maxSum Lb r = r * 3 := fun r hr => maxSum_replicate_eq hLb_rep0 hr
  have hmb_w : ∀ r ≤ Lb.length, minSum Lb r = r * 3 := fun r hr => minSum_replicate_eq hLb_rep0 hr
  have h0c2 : Lc[0]'hLc_pos = 2 := by
    by_contra hne2
    have hLc3 : ∀ y ∈ Lc, 3 ≤ y := fun y hy => by
      rw [List.mem_iff_getElem] at hy; rcases hy with ⟨i, hi, rfl⟩
      have hm1 := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le i) hi
      have hm2 := hLc_ge2 (Lc[0]'hLc_pos) (List.getElem_mem hLc_pos); clear * - hne2 hm1 hm2; omega
    have hLc3s : 3 * Lc.length ≤ Lc.sum := by
      have h1 : ∀ l : List ℕ, (∀ y ∈ l, 3 ≤ y) → 3 * l.length ≤ l.sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons u r ih =>
          intro h; simp only [List.sum_cons, List.length_cons]
          have := h u (List.mem_cons_self ..); have := ih (fun y hy => h y (List.mem_cons_of_mem u hy)); omega
      exact h1 Lc hLc3
    clear * - hLc3s hLb_s hLb_sum hLc_sum hLb_len hLc_len hcard hd hv4_ge hs1 hac_c; omega
  have hv4_eq : v = 4 := by
    rcases hct with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hh := head_golden_crossing hLc_sort (k := kct - 1) (by clear * - hkct1 hkct_le; omega)
      rw [hkct_add, h0c2] at hh
      rw [hMb_w kt (by clear * - hkt_b; omega)] at h1; rw [hmb_w (kt + 1) (by clear * - hkt_b; omega)] at h2
      clear * - hh h1 h2 hv4_ge; omega
    · have hMc2 := maxSum_ge_two_mul hLc_ge2 (k := kct - 1) (by clear * - hkct_le; omega)
      rw [hMb_w kt (by clear * - hkt_b; omega)] at h1
      clear * - h1 h2 hMc2 hv4_ge hkt_a; omega
  subst hv4_eq
  have hLc_all2 : ∀ y ∈ Lc, y = 2 := by
    have hstep_t : minSum Lc kct = maxSum Lc (kct - 1) + 2 ∨ kct = 1 := by
      rcases hct with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        have hh := head_golden_crossing hLc_sort (k := kct - 1) (by clear * - hkct1 hkct_le; omega)
        rw [hkct_add, h0c2] at hh
        rw [hMb_w kt (by clear * - hkt_b; omega)] at h1; rw [hmb_w (kt + 1) (by clear * - hkt_b; omega)] at h2
        clear * - hh h1 h2; omega
      · rw [hMb_w kt (by clear * - hkt_b; omega)] at h1
        have hMc2 := maxSum_ge_two_mul hLc_ge2 (k := kct - 1) (by clear * - hkct_le; omega)
        by_cases hkct1_eq : kct = 1
        · exact Or.inr hkct1_eq
        · have hMc_eq2 : maxSum Lc (kct - 1) = 2 * (kct - 1) := by clear * - h1 h2 hMc2 hkt_a; omega
          have hmc_ge2 := minSum_ge_two_mul hLc_ge2 hkct_le
          have hh := head_golden_crossing hLc_sort (k := kct - 1) (by clear * - hkct1 hkct_le; omega)
          rw [hkct_add, h0c2] at hh
          exact Or.inl (by clear * - hh hMc_eq2 hmc_ge2 hkct1; omega)
    rcases hstep_t with hmc_eq | hkct1_eq
    · by_cases hkct1_eq : kct = 1
      · rcases hct with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [hMb_w kt (by clear * - hkt_b; omega)] at h1
          have hmc1 : minSum Lc 1 = 2 := by
            unfold minSum; cases hL : Lc with
            | nil => simp [hL] at hLc_pos
            | cons u r => simp only [hL, List.getElem_cons_zero] at h0c2; subst h0c2; simp
          rw [hkct1_eq, hmc1] at h1; clear * - h1 hkct1_eq hkt_a hq4 hqt hLb_s hLb_sum hLb_len hcard hd hs1 hac_c; omega
        · rw [hMb_w kt (by clear * - hkt_b; omega)] at h1; clear * - h1 hkct1_eq hkt_a hq4 hqt hLb_s hLb_sum hLb_len hcard hd hs1 hac_c; omega
      · by_contra hnot2
        have hLc_tail3 : ∀ i (hi : i < Lc.length), 1 ≤ i → 3 ≤ Lc[i]'hi := by
          have hkc_lt : kct < Lc.length := by
            by_contra hge; have hkce : kct = Lc.length := by clear * - hge hkct_le; omega
            have hmc_f : minSum Lc kct = Lc.sum := by unfold minSum; rw [hkce, List.take_length]
            rcases hct with ⟨_, h2⟩ | ⟨_, h2⟩
            · rw [hmb_w (kt + 1) (by clear * - hkt_b; omega)] at h2
              clear * - h2 hmc_f hmc_eq hLc_sum hLb_s hLb_sum hd hq4 hqt hkt_b; omega
            · clear * - h2 hmc_f hmc_eq hLc_sum hd hq4 hs1; omega
          have htail := sorted_tail_const_of_head_golden_eq hLc_sort (k := kct - 1)
            (by clear * - hkct1 hkct1_eq; omega) (by clear * - hkc_lt hkct1; omega)
            (by simpa [hkct_add, h0c2] using hmc_eq)
          have hlast_ge3 : 3 ≤ Lc[Lc.length - 1]'(by clear * - hLc_pos; omega) := by
            by_contra hle2; apply hnot2; intro y hy
            rw [List.mem_iff_getElem] at hy; rcases hy with ⟨i, hi, rfl⟩
            have hm1 := list_getElem_mono_of_pairwise hLc_sort (show i ≤ Lc.length - 1 by omega) (by clear * - hLc_pos; omega)
            have hm2 := hLc_ge2 (Lc[i]'hi) (List.getElem_mem hi); clear * - hle2 hm1 hm2; omega
          intro i hi hi1
          have hi_eq := htail i hi hi1
          have hlast_eq := htail (Lc.length - 1) (by clear * - hLc_pos; omega) (by clear * - hkc_lt hkct1; omega)
          clear * - hi_eq hlast_eq hlast_ge3; omega
        have hLc_s : 3 * Lc.length - 1 ≤ Lc.sum := by
          have h1 : ∀ l : List ℕ, (∀ y ∈ l, 3 ≤ y) → 3 * l.length ≤ l.sum := by
            intro l; induction l with
            | nil => intro _; simp
            | cons u r ih =>
              intro h; simp only [List.sum_cons, List.length_cons]
              have := h u (List.mem_cons_self ..); have := ih (fun y hy => h y (List.mem_cons_of_mem u hy)); omega
          cases hL : Lc with
          | nil => simp [hL] at hLc_pos
          | cons u r =>
            have hr3 := h1 r (fun y hy => by
              rw [List.mem_iff_getElem] at hy; rcases hy with ⟨j, hj, rfl⟩
              have := hLc_tail3 (j + 1) (by simp [hL]; omega) (by omega)
              simpa [hL] using this)
            have hu2 : 2 ≤ u := hLc_ge2 u (hL ▸ List.mem_cons_self ..)
            simp; omega
        have hLc_eq_sum : Lc.sum = 3 * Lc.length - 1 := by
          clear * - hLc_s hLb_s hLb_sum hLc_sum hLb_len hLc_len hcard hd hs1 hac_c; omega
        have hLc_tail_eq3 : ∀ i (hi : i < Lc.length), 1 ≤ i → Lc[i]'hi = 3 := by
          intro i hi hi1; by_contra hne
          have hge4 : 4 ≤ Lc[i]'hi := by have := hLc_tail3 i hi hi1; clear * - hne this; omega
          have hsum_ge : 3 * Lc.length ≤ Lc.sum := by
            cases hL : Lc with
            | nil => simp [hL] at hi
            | cons u r =>
              have hi_r : i - 1 < r.length := by simp [hL] at hi; omega
              have hmem : Lc[i]'hi ∈ r := by
                have : r[i - 1]'hi_r = Lc[i]'hi := by cases i with | zero => omega | succ j => simp [hL]
                exact this ▸ List.getElem_mem hi_r
              rcases list_perm_cons_of_mem hmem with ⟨rt, hrt⟩
              have h1 : ∀ l : List ℕ, (∀ y ∈ l, 3 ≤ y) → 3 * l.length ≤ l.sum := by
                intro l; induction l with
                | nil => intro _; simp
                | cons a s ih =>
                  intro h; simp only [List.sum_cons, List.length_cons]
                  have := h a (List.mem_cons_self ..); have := ih (fun y hy => h y (List.mem_cons_of_mem a hy)); omega
              have hrt3 := h1 rt (fun y hy => by
                have hy_r : y ∈ r := hrt.mem_iff.mpr (List.mem_cons_of_mem _ hy)
                rw [List.mem_iff_getElem] at hy_r; rcases hy_r with ⟨j, hj, rfl⟩
                have := hLc_tail3 (j + 1) (by simp [hL]; omega) (by omega); simpa [hL] using this)
              have hs_r := hrt.sum_eq; have hl_r := hrt.length_eq
              simp only [List.sum_cons, List.length_cons] at hs_r hl_r
              have hu2 : 2 ≤ u := hLc_ge2 u (hL ▸ List.mem_cons_self ..)
              simp; omega
          clear * - hsum_ge hLc_eq_sum hLc_pos; omega
        have hMc_val : maxSum Lc (kct - 1) = 3 * (kct - 1) := by
          have hrep : Lc.drop (Lc.length - (kct - 1)) = List.replicate (kct - 1) 3 :=
            List.eq_replicate_iff.mpr ⟨by simp; clear * - hkct_le; omega, fun y hy => by
              rw [List.mem_iff_getElem] at hy; rcases hy with ⟨j, hj, rfl⟩
              rw [List.getElem_drop]; exact hLc_tail_eq3 _ (by simp at hj; clear * - hj hkct_le; omega) (by clear * - hkct_le hLc_pos hkct1; omega)⟩
          unfold maxSum; rw [hrep, List.sum_replicate, smul_eq_mul]; omega
        rcases hct with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hMb_w kt (by clear * - hkt_b; omega)] at h1
          rw [hmb_w (kt + 1) (by clear * - hkt_b; omega), hMc_val] at h2
          clear * - h1 h2 hmc_eq hMc_val hkct1; omega
        · rw [hMb_w kt (by clear * - hkt_b; omega)] at h1
          rw [hMc_val] at h2
          clear * - h1 h2 hLc_eq_sum hLb_s hLb_sum hLc_sum hLb_len hLc_len hcard hd hs1 hac_c hq4 hqt hkt_a hkct1 hkct1_eq hkct_le; omega
    · exfalso
      rcases hct with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [hMb_w kt (by clear * - hkt_b; omega)] at h1
        have hmc1 : minSum Lc 1 = 2 := by
          unfold minSum; cases hL : Lc with
          | nil => simp [hL] at hLc_pos
          | cons u r => simp only [hL, List.getElem_cons_zero] at h0c2; subst h0c2; simp
        rw [hkct1_eq, hmc1] at h1; clear * - h1 hkct1_eq hkt_a hq4 hqt hLb_s hLb_sum hLb_len hcard hd hs1 hac_c; omega
      · rw [hMb_w kt (by clear * - hkt_b; omega)] at h1; clear * - h1 hkct1_eq hkt_a hq4 hqt hLb_s hLb_sum hLb_len hcard hd hs1 hac_c; omega
  have hLc_rep : Lc = List.replicate Lc.length 2 := List.eq_replicate_iff.mpr ⟨rfl, hLc_all2⟩
  have hLc_s : Lc.sum = 2 * Lc.length := by rw [sum_replicate_eq hLc_rep, mul_comm]
  have ha_ev : Even a := ⟨a / 2, by clear * - hLb_s hLc_s hLb_sum hLc_sum; omega⟩
  rcases ha_ev with ⟨m, hm⟩
  have hmc2 : ∀ r ≤ Lc.length, minSum Lc r = 2 * r := fun r hr => by rw [minSum_replicate_eq hLc_rep hr, mul_comm]
  have hMc2 : ∀ r ≤ Lc.length, maxSum Lc r = 2 * r := fun r hr => by rw [maxSum_replicate_eq hLc_rep hr, mul_comm]
  have ht_mod : 2 * t = 5 * kt + 7 := by
    rcases hct with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hMb_w kt (by clear * - hkt_b; omega), hmc2 kct hkct_le] at h1
      rw [hmb_w (kt + 1) (by clear * - hkt_b; omega), hMc2 (kct - 1) (by clear * - hkct_le; omega)] at h2
      clear * - h1 h2 hkt_a; omega
    · rw [hMb_w kt (by clear * - hkt_b; omega)] at h1
      rw [hMc2 (kct - 1) (by clear * - hkct_le; omega)] at h2
      clear * - h1 h2 hkt_a hq4 hqt hLb_s hLb_sum hLb_len hcard hd hs1 hac_c; omega
  have hq_mod : 2 * q = 5 * kq + 7 := by
    rcases hcq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hMb_w kq (by clear * - hkq_b; omega), hmc2 kcq hkcq_le] at h1
      rw [hmb_w (kq + 1) (by clear * - hkq_b; omega), hMc2 (kcq - 1) (by clear * - hkcq_le; omega)] at h2
      clear * - h1 h2 hkq_a; omega
    · rw [hMb_w kq (by clear * - hkq_b; omega)] at h1
      rw [hMc2 (kcq - 1) (by clear * - hkcq_le; omega)] at h2
      clear * - h1 h2 hkq_a ht_mod hm hLb_s hLc_s hLb_sum hLc_sum hLb_len hLc_len hcard hd hq4; omega
  rcases (⟨(kt - 1) / 2, by clear * - ht_mod hq4 hqt; omega⟩ : Odd kt) with ⟨r₂, hr₂⟩
  rcases (⟨(kq - 1) / 2, by clear * - hq_mod hq4; omega⟩ : Odd kq) with ⟨r₁, hr₁⟩
  have hres := realizable_b3a_c_split (d := d) (q := q) (t := t) (s := s) (c := c)
    (m := m) (r₁ := r₁) (r₂ := r₂) (v := 4)
    (C₂' := 3 ::ₘ Multiset.replicate (3 * r₁ + 1) 2)
    (by clear * - hm hLb_s hLb_sum hLc_s hLc_sum hLb_len hLc_len hcard hd hs1 ht_mod hq_mod hr₁ hr₂; omega)
    (by clear * - hm hLb_s hLb_sum; omega)
    (by clear * - hq_mod hr₁; omega) (by clear * - ht_mod hr₂; omega)
    (by clear * - hm hLb_s hLb_sum hLc_s hLc_sum hLb_len hLc_len hcard hd hs1 ht_mod hq_mod hr₁ hr₂; omega) le_rfl
    (by
      rw [hc_eq, hLc_rep, hcoe_rep]
      have h2r : Multiset.replicate (3 * r₂ + 3) 2 + Multiset.replicate (3 * r₁ + 1) 2 =
          Multiset.replicate Lc.length 2 := by
        rw [← Multiset.replicate_add]; congr 1
        clear * - hLb_s hLc_s hLb_sum hLc_sum hLb_len hLc_len hcard hd ht_mod hq_mod hr₁ hr₂; omega
      rw [← h2r]; simp only [← Multiset.singleton_add]; abel)
    (fun y hy => by
      rw [Multiset.mem_cons, Multiset.mem_replicate] at hy
      rcases hy with rfl | ⟨_, rfl⟩ <;> omega)
    (by simp) (by simp [Multiset.sum_replicate, smul_eq_mul]; clear * - hq_mod hr₁; omega)
  rwa [show 2 * m = a by clear * - hm; omega, ← hb_rep] at hres

private lemma res2_C1_helly_Bwa_w4_v4 {d q t s kt kq : ℕ} {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s) (hd : d = t + q + 2 + s)
    (hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hab_c : s + 3 ≤ b.card) (hac_c : s + 3 ≤ c.card) (hcard : b.card + c.card = t + q + 1)
    (hLb_len : Lb.length + 4 = b.card) (hLc_len : Lc.length + 2 = c.card)
    (hLb_sum : Lb.sum + 4 + 3 = d) (hLc_sum : Lc.sum + 4 + 3 = d)
    (hLb_s : Lb.sum = Lb.length * 4)
    (hb_rep : b = Multiset.replicate (Lb.length + 1) 4 + Multiset.replicate 3 1)
    (hc_eq : c = 4 ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (hMb_w : ∀ r ≤ Lb.length, maxSum Lb r = r * 4)
    (hmb_w : ∀ r ≤ Lb.length, minSum Lb r = r * 4)
    (hkct_le : t - 3 - kt ≤ Lc.length) (hkt_b : kt < Lb.length) (hkt_a : kt < t - 3)
    (hkcq_le : q - 3 - kq ≤ Lc.length) (hkq_b : kq < Lb.length) (_hkq_a : kq < q - 3)
    (h0c2 : Lc[0]'(by clear * - hkt_a hkct_le; omega) = 2)
    (hct : maxSum Lb kt + 4 ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + 4 ≤ minSum Lb (kt + 1) ∨
      maxSum Lb kt + 4 ≤ t ∧ maxSum Lc (t - 3 - kt - 1) + 4 ≤ t)
    (hcq : maxSum Lb kq + 4 ≤ minSum Lc (q - 3 - kq) + 2 ∧ maxSum Lc (q - 3 - kq - 1) + 4 ≤ minSum Lb (kq + 1) ∨
      maxSum Lb kq + 4 ≤ q ∧ maxSum Lc (q - 3 - kq - 1) + 4 ≤ q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcoe_rep : ∀ m u : ℕ, ((List.replicate m u : List ℕ) : Multiset ℕ) = Multiset.replicate m u := by
    intro m u; induction m with
    | zero => rfl
    | succ m ih => simp only [List.replicate_succ, multiset_coe_cons_eq, Multiset.replicate_succ, ih]
  set a := Lb.length + 1
  set kct := t - 3 - kt
  set kcq := q - 3 - kq
  have hkct1 : 1 ≤ kct := by clear * - hkt_a; omega
  have hkct_add : kct - 1 + 1 = kct := Nat.sub_add_cancel hkct1
  have hLc_pos : 0 < Lc.length := by clear * - hkct1 hkct_le; omega
  have hd_aw : d = 4 * a + 3 := by clear * - hLb_s hLb_sum; omega
  have hLc_all2 : ∀ y ∈ Lc, y = 2 := by
    by_cases hkct1_eq : kct = 1
    · have ht4 : t = 4 := by
        rcases hct with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [hMb_w kt (by clear * - hkt_b; omega)] at h1
          have hmc1 : minSum Lc 1 = 2 := by
            unfold minSum; cases hL : Lc with
            | nil => simp [hL] at hLc_pos
            | cons u r => simp only [hL, List.getElem_cons_zero] at h0c2; subst h0c2; simp
          rw [hkct1_eq, hmc1] at h1; clear * - h1 hkct1_eq hkt_a hq4 hqt hLb_s hLb_sum hLb_len hcard hd hs1 hac_c; omega
        · rw [hMb_w kt (by clear * - hkt_b; omega)] at h1; clear * - h1 hkct1_eq hkt_a hq4 hqt hLb_s hLb_sum hLb_len hcard hd hs1 hac_c; omega
      have hLc_s4 : Lc.sum = 2 * Lc.length := by
        clear * - ht4 hq4 hqt hs1 hd hLb_s hLb_sum hLc_sum hLb_len hLc_len hcard hab_c hac_c; omega
      intro y hy; by_contra hne
      have hy3 : 3 ≤ y := by have := hLc_ge2 y hy; clear * - hne this; omega
      rcases list_perm_cons_of_mem hy with ⟨Lt, hLt⟩
      have hs1' := hLt.sum_eq; have hl1 := hLt.length_eq
      have h1 : ∀ l : List ℕ, (∀ z ∈ l, 2 ≤ z) → 2 * l.length ≤ l.sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons u r ih =>
          intro h; simp only [List.sum_cons, List.length_cons]
          have := h u (List.mem_cons_self ..); have := ih (fun z hz => h z (List.mem_cons_of_mem u hz)); omega
      have ht := h1 Lt (fun z hz => hLc_ge2 z (hLt.mem_iff.mpr (List.mem_cons_of_mem y hz)))
      simp at hs1' hl1; clear * - hy3 hs1' hl1 ht hLc_s4; omega
    · have hmc_eq : minSum Lc kct = maxSum Lc (kct - 1) + 2 := by
        have hh := head_golden_crossing hLc_sort (k := kct - 1) (by clear * - hkct1 hkct_le; omega)
        rw [hkct_add, h0c2] at hh
        rcases hct with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hMb_w kt (by clear * - hkt_b; omega)] at h1; rw [hmb_w (kt + 1) (by clear * - hkt_b; omega)] at h2
          clear * - hh h1 h2; omega
        · rw [hMb_w kt (by clear * - hkt_b; omega)] at h1
          have hMc2 := maxSum_ge_two_mul hLc_ge2 (k := kct - 1) (by clear * - hkct_le; omega)
          have hmc2 := minSum_ge_two_mul hLc_ge2 hkct_le
          clear * - hh h1 h2 hMc2 hmc2 hkt_a; omega
      by_contra hnot2
      have hkc_lt : kct < Lc.length := by
        by_contra hge; have hkce : kct = Lc.length := by clear * - hge hkct_le; omega
        have hmc_f : minSum Lc kct = Lc.sum := by unfold minSum; rw [hkce, List.take_length]
        rcases hct with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [hmb_w (kt + 1) (by clear * - hkt_b; omega)] at h2
          clear * - h2 hmc_f hmc_eq hLc_sum hLb_s hLb_sum hd hq4 hqt hkt_b; omega
        · clear * - h2 hmc_f hmc_eq hLc_sum hd hq4 hs1; omega
      have htail := sorted_tail_const_of_head_golden_eq hLc_sort (k := kct - 1)
        (by clear * - hkct1 hkct1_eq; omega) (by clear * - hkc_lt hkct1; omega)
        (by simpa [hkct_add, h0c2] using hmc_eq)
      have hlast_ge3 : 3 ≤ Lc[Lc.length - 1]'(by clear * - hLc_pos; omega) := by
        by_contra hle2; apply hnot2; intro y hy
        rw [List.mem_iff_getElem] at hy; rcases hy with ⟨i, hi, rfl⟩
        have hm1 := list_getElem_mono_of_pairwise hLc_sort (show i ≤ Lc.length - 1 by omega) (by clear * - hLc_pos; omega)
        have hm2 := hLc_ge2 (Lc[i]'hi) (List.getElem_mem hi); clear * - hle2 hm1 hm2; omega
      have hL1_ge3 : 3 ≤ Lc[1]'(by clear * - hkc_lt hkct1; omega) := by
        have := htail (Lc.length - 1) (by clear * - hLc_pos; omega) (by clear * - hkc_lt hkct1; omega)
        clear * - this hlast_ge3; omega
      have hLc_s : 3 * Lc.length - 1 ≤ Lc.sum := by
        have h1 : ∀ l : List ℕ, (∀ y ∈ l, 3 ≤ y) → 3 * l.length ≤ l.sum := by
          intro l; induction l with
          | nil => intro _; simp
          | cons u r ih =>
            intro h; simp only [List.sum_cons, List.length_cons]
            have := h u (List.mem_cons_self ..); have := ih (fun y hy => h y (List.mem_cons_of_mem u hy)); omega
        cases hL : Lc with
        | nil => simp [hL] at hLc_pos
        | cons u r =>
          have hr3 := h1 r (fun y hy => by
            rw [List.mem_iff_getElem] at hy; rcases hy with ⟨j, hj, rfl⟩
            have := list_getElem_mono_of_pairwise hLc_sort (show 1 ≤ j + 1 by omega) (by simp [hL]; omega)
            simpa [hL] using (show 3 ≤ Lc[j + 1]'(by simp [hL]; omega) by clear * - this hL1_ge3; omega))
          have hu2 : 2 ≤ u := hLc_ge2 u (hL ▸ List.mem_cons_self ..)
          simp; omega
      clear * - hLc_s hLb_s hLb_sum hLc_sum hLb_len hLc_len hcard hd hs1 hab_c hac_c; omega
  have hLc_rep : Lc = List.replicate Lc.length 2 := List.eq_replicate_iff.mpr ⟨rfl, hLc_all2⟩
  have hLc_s : Lc.sum = 2 * Lc.length := by rw [sum_replicate_eq hLc_rep, mul_comm]
  have hmc2 : ∀ r ≤ Lc.length, minSum Lc r = 2 * r := fun r hr => by rw [minSum_replicate_eq hLc_rep hr, mul_comm]
  have hMc2 : ∀ r ≤ Lc.length, maxSum Lc r = 2 * r := fun r hr => by rw [maxSum_replicate_eq hLc_rep hr, mul_comm]
  have hq_eq : q = 3 * kq + 4 := by
    rcases hcq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hMb_w kq (by clear * - hkq_b; omega), hmc2 kcq hkcq_le] at h1
      rw [hmb_w (kq + 1) (by clear * - hkq_b; omega), hMc2 (kcq - 1) (by clear * - hkcq_le; omega)] at h2
      clear * - h1 h2 _hkq_a; omega
    · rw [hMb_w kq (by clear * - hkq_b; omega)] at h1
      rw [hMc2 (kcq - 1) (by clear * - hkcq_le; omega)] at h2
      clear * - h1 h2 _hkq_a; omega
  have hres := realizable_b4a_vglue2 (d := d) (q := q) (t := t) (s := s) (c := c)
    (a := a) (n := kq) (y_lift := 4)
    (C₁' := Multiset.replicate (2 * kq + 1) 2) (C₂' := 3 ::ₘ Multiset.replicate (2 * (a - kq - 2)) 2)
    (by clear * - hLb_s hLc_s hLb_sum hLc_sum hLb_len hLc_len hcard hd hq_eq hqt hq4 hkq_b; omega)
    hd_aw hq_eq (by decide)
    (by clear * - hLb_s hLc_s hLb_sum hLc_sum hLb_len hLc_len hcard hd hs1 hkq_b; omega)
    (by clear * - hd_aw hd hq_eq hkq_b; omega)
    (by
      rw [hc_eq, hLc_rep, hcoe_rep]
      have h2r : 2 ::ₘ (Multiset.replicate (2 * kq + 1) 2 + Multiset.replicate (2 * (a - kq - 2)) 2) =
          Multiset.replicate Lc.length 2 := by
        rw [← Multiset.replicate_add]
        conv_rhs => rw [show Lc.length = (2 * kq + 1 + 2 * (a - kq - 2)) + 1 by
          clear * - hLb_s hLc_s hLb_sum hLc_sum hLb_len hLc_len hcard hd hkq_b; omega, Multiset.replicate_succ]
      rw [← h2r]; simp only [← Multiset.singleton_add]; abel)
    (fun y hy => by rw [Multiset.mem_replicate] at hy; omega)
    (fun y hy => by
      rw [Multiset.mem_cons, Multiset.mem_replicate] at hy
      rcases hy with rfl | ⟨_, rfl⟩ <;> omega)
    (by simp) (by simp [Multiset.sum_replicate, smul_eq_mul]; omega)
    (by simp; clear * - hLb_s hLc_s hLb_sum hLc_sum hLb_len hLc_len hcard hd hq_eq hkq_b; omega)
    (by simp [Multiset.sum_replicate, smul_eq_mul]; clear * - hLb_s hLc_s hLb_sum hLc_sum hLb_len hLc_len hcard hd hkq_b; omega)
  rwa [← hb_rep] at hres

private lemma res2_C1_helly_Bwa_w4_v3 {d q t s kq : ℕ} {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s) (hd : d = t + q + 2 + s)
    (hv_max : ∀ y ∈ c, y ≤ 3) (hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hc_sum : c.sum = d) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hab_c : s + 3 ≤ b.card) (hac_c : s + 3 ≤ c.card) (hcard : b.card + c.card = t + q + 1)
    (hLb_len : Lb.length + 4 = b.card) (hLc_len : Lc.length + 2 = c.card)
    (hLb_sum : Lb.sum + 4 + 3 = d) (hLc_sum : Lc.sum + 3 + 3 = d)
    (hLb_s : Lb.sum = Lb.length * 4)
    (hb_rep : b = Multiset.replicate (Lb.length + 1) 4 + Multiset.replicate 3 1)
    (hc_eq : c = 3 ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (hc33_2 : ¬ (3 = 3 ∧ ∀ y ∈ Lc, y = 2))
    (hMb_w : ∀ r ≤ Lb.length, maxSum Lb r = r * 4)
    (hmb_w : ∀ r ≤ Lb.length, minSum Lb r = r * 4)
    (hkcq_le : q - 3 - kq ≤ Lc.length) (hkq_b : kq < Lb.length) (_hkq_a : kq < q - 3)
    (hcq : maxSum Lb kq + 4 ≤ minSum Lc (q - 3 - kq) + 2 ∧ maxSum Lc (q - 3 - kq - 1) + 3 ≤ minSum Lb (kq + 1) ∨
      maxSum Lb kq + 4 ≤ q ∧ maxSum Lc (q - 3 - kq - 1) + 3 ≤ q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcoe_rep : ∀ m u : ℕ, ((List.replicate m u : List ℕ) : Multiset ℕ) = Multiset.replicate m u := by
    intro m u; induction m with
    | zero => rfl
    | succ m ih => simp only [List.replicate_succ, multiset_coe_cons_eq, Multiset.replicate_succ, ih]
  have hLc_le : ∀ y ∈ Lc, y ≤ 3 := fun y hy =>
    hv_max y (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)))
  have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
    hc_ge2 y (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)))
  set a := Lb.length + 1
  set kcq := q - 3 - kq
  have hd_aw : d = 4 * a + 3 := by clear * - hLb_s hLb_sum; omega
  have hcs_c := multiset_card_sum_234 hc_ge2 (fun y hy => by have := hv_max y hy; omega)
  have hc4_0 : c.count 4 = 0 := Multiset.count_eq_zero.mpr (fun hm => by have := hv_max 4 hm; omega)
  set c3 := c.count 3
  set c2 := c.count 2
  have hc3_ge3 : 3 ≤ c3 := by
    by_contra hlt
    have hc3_eq2 : c3 = 2 := by
      have h1 := congrArg (Multiset.count 3) hc_eq
      simp only [Multiset.count_cons_self] at h1; clear * - hlt h1; omega
    have hLc2 : ∀ y ∈ Lc, y = 2 := fun y hy => by
      have h1 := congrArg (Multiset.count 3) hc_eq
      simp only [Multiset.count_cons_self, Multiset.coe_count] at h1
      have h30 : Lc.count 3 = 0 := by clear * - hc3_eq2 h1; omega
      have hne3 : y ≠ 3 := fun h => by rw [h] at hy; exact absurd (List.count_pos_iff.mpr hy) (by omega)
      have := hLc_ge2 y hy; have := hLc_le y hy; omega
    exact hc33_2 ⟨rfl, hLc2⟩
  have hc3_le5 : c3 ≤ 5 := by
    clear * - hcs_c hc4_0 hc_sum hd_aw hLb_len hLc_len hcard hd hs1 hab_c hac_c; omega
  have hc3_odd : Odd c3 := ⟨(c3 - 1) / 2, by clear * - hcs_c hc4_0 hc_sum hd_aw hc3_ge3; omega⟩
  have hLc_c2 : Lc.count 2 = c2 := by
    have := congrArg (Multiset.count 2) hc_eq
    simp only [Multiset.count_cons_of_ne (by decide : 2 ≠ 3), Multiset.coe_count] at this; exact this.symm
  have hLc_c3 : Lc.count 3 = c3 - 2 := by
    have := congrArg (Multiset.count 3) hc_eq
    simp only [Multiset.count_cons_self, Multiset.coe_count] at this; omega
  have hLc_eq : Lc = List.replicate c2 2 ++ List.replicate (c3 - 2) 3 := by
    have hLc_23 : ∀ y ∈ Lc, y = 2 ∨ y = 3 := fun y hy => by
      have := hLc_ge2 y hy; have := hLc_le y hy; omega
    apply List.ext_getElem (by simp; clear * - hcs_c hc4_0 hLc_len hc3_ge3; omega)
    intro i hi1 hi2
    by_cases hic : i < c2
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      by_contra hne
      have hi3 : Lc[i]'hi1 = 3 := (hLc_23 _ (List.getElem_mem hi1)).elim (fun h => absurd h hne) id
      have hdrop_cnt : (Lc.drop i).count 2 = 0 := List.count_eq_zero.mpr (fun hm => by
        rw [List.mem_iff_getElem] at hm; rcases hm with ⟨j, hj, heq2⟩
        rw [List.getElem_drop] at heq2
        have := list_getElem_mono_of_pairwise hLc_sort (show i ≤ i + j by omega) (by simp at hj; omega); omega)
      have htake_le : (Lc.take i).count 2 ≤ i := List.count_le_length.trans (by simp)
      have hsp : Lc.count 2 = (Lc.take i).count 2 + (Lc.drop i).count 2 := by
        rw [← List.count_append, List.take_append_drop]
      clear * - hLc_c2 hsp htake_le hdrop_cnt hic; omega
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      by_contra hne
      have hi2' : Lc[i]'hi1 = 2 := (hLc_23 _ (List.getElem_mem hi1)).elim id (fun h => absurd h hne)
      have htake_cnt : (Lc.take (i + 1)).count 2 = i + 1 := by
        have hall2 : Lc.take (i + 1) = List.replicate (i + 1) 2 :=
          List.eq_replicate_iff.mpr ⟨List.length_take_of_le (by omega), fun y hy => by
            rw [List.mem_iff_getElem] at hy; rcases hy with ⟨j, hj, rfl⟩
            rw [List.getElem_take]
            have := list_getElem_mono_of_pairwise hLc_sort (show j ≤ i by simp at hj; omega) hi1
            have := hLc_ge2 (Lc[j]'(by simp at hj; omega)) (List.getElem_mem (by simp at hj; omega)); omega⟩
        rw [hall2, List.count_replicate_self]
      have hsp : Lc.count 2 = (Lc.take (i + 1)).count 2 + (Lc.drop (i + 1)).count 2 := by
        rw [← List.count_append, List.take_append_drop]
      clear * - hLc_c2 hsp htake_cnt hic; omega
  have hmc_23 : ∀ r ≤ Lc.length, minSum Lc r = 2 * r + (r - c2) := fun r hr => by
    unfold minSum; conv_lhs => rw [hLc_eq]
    rw [List.take_append, List.sum_append, List.length_replicate, List.take_replicate, List.take_replicate,
      List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul]
    clear * - hr hcs_c hc4_0 hLc_len hc3_ge3; omega
  have hMc_23 : ∀ r ≤ Lc.length, maxSum Lc r = 2 * r + min r (c3 - 2) := fun r hr => by
    unfold maxSum
    have hsub : Lc.length - r = (c2 + (c3 - 2)) - r := by clear * - hcs_c hc4_0 hLc_len hc3_ge3; omega
    rw [hsub]; conv_lhs => rw [hLc_eq]
    rw [List.drop_append, List.sum_append, List.length_replicate, List.drop_replicate, List.drop_replicate,
      List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul]
    clear * - hr hcs_c hc4_0 hLc_len hc3_ge3; omega
  by_cases hc3_3 : c3 = 3
  · have hq_eq : q = 3 * kq + 4 := by
      rcases hcq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hMb_w kq (by clear * - hkq_b; omega), hmc_23 kcq hkcq_le] at h1
        rw [hmb_w (kq + 1) (by clear * - hkq_b; omega), hMc_23 (kcq - 1) (by clear * - hkcq_le; omega)] at h2
        clear * - h1 h2 hc3_3 _hkq_a hcs_c hc4_0 hc_sum hd_aw hLc_len hLb_len hcard hd hq4 hqt; omega
      · rw [hMb_w kq (by clear * - hkq_b; omega)] at h1
        rw [hMc_23 (kcq - 1) (by clear * - hkcq_le; omega)] at h2
        clear * - h1 h2 hc3_3 _hkq_a; omega
    have hres := realizable_b4a_vglue2 (d := d) (q := q) (t := t) (s := s) (c := c)
      (a := a) (n := kq) (y_lift := 3)
      (C₁' := 3 ::ₘ Multiset.replicate (2 * kq) 2)
      (C₂' := 3 ::ₘ Multiset.replicate (2 * (a - kq - 2)) 2)
      (by clear * - hcs_c hc4_0 hc_sum hc3_3 hd_aw hLb_len hLc_len hcard hd hq_eq hqt hq4 hkq_b; omega)
      hd_aw hq_eq le_rfl (by clear * - hcs_c hc4_0 hc_sum hc3_3 hd_aw hLb_len hLc_len hcard hd hs1 hkq_b; omega)
      (by clear * - hd_aw hd hq_eq hkq_b; omega)
      (by
        rw [hc_eq, hLc_eq, ← Multiset.coe_add, hcoe_rep, hcoe_rep, show c3 - 2 = 1 by omega]
        have h2r : 2 ::ₘ (Multiset.replicate (2 * kq) 2 + Multiset.replicate (2 * (a - kq - 2)) 2) =
            Multiset.replicate c2 2 := by
          rw [← Multiset.replicate_add]
          conv_rhs => rw [show c2 = (2 * kq + 2 * (a - kq - 2)) + 1 by
            clear * - hcs_c hc4_0 hc_sum hc3_3 hd_aw hkq_b; omega, Multiset.replicate_succ]
        rw [← h2r, Multiset.replicate_one]; simp only [← Multiset.singleton_add]; abel)
      (fun y hy => by
        rw [Multiset.mem_cons, Multiset.mem_replicate] at hy
        rcases hy with rfl | ⟨_, rfl⟩ <;> omega)
      (fun y hy => by
        rw [Multiset.mem_cons, Multiset.mem_replicate] at hy
        rcases hy with rfl | ⟨_, rfl⟩ <;> omega)
      (by simp) (by simp [Multiset.sum_replicate, smul_eq_mul]; omega)
      (by simp; clear * - hcs_c hc4_0 hc_sum hc3_3 hd_aw hLb_len hLc_len hcard hd hq_eq hkq_b; omega)
      (by simp [Multiset.sum_replicate, smul_eq_mul]; clear * - hcs_c hc4_0 hc_sum hc3_3 hd_aw hkq_b; omega)
    rwa [← hb_rep] at hres
  · have hc3_5 : c3 = 5 := by rcases hc3_odd with ⟨r, hr⟩; clear * - hc3_ge3 hc3_le5 hc3_3 hr; omega
    have hq4_eq : q = 4 := by
      rcases hcq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hMb_w kq (by clear * - hkq_b; omega), hmc_23 kcq hkcq_le] at h1
        rw [hmb_w (kq + 1) (by clear * - hkq_b; omega), hMc_23 (kcq - 1) (by clear * - hkcq_le; omega)] at h2
        clear * - h1 h2 hc3_5 _hkq_a hkq_b hkcq_le hcs_c hc4_0 hc_sum hd_aw hLb_len hLc_len hcard hd hq4 hqt hs1 hab_c hac_c; omega
      · rw [hMb_w kq (by clear * - hkq_b; omega)] at h1
        rw [hMc_23 (kcq - 1) (by clear * - hkcq_le; omega)] at h2
        clear * - h1 h2 hc3_5 _hkq_a hkq_b hkcq_le hcs_c hc4_0 hc_sum hd_aw hLb_len hLc_len hcard hd hq4 hqt hs1 hab_c hac_c; omega
    have hres := realizable_b4a_vglue2 (d := d) (q := q) (t := t) (s := s) (c := c)
      (a := a) (n := 0) (y_lift := 3)
      (C₁' := ({3} : Multiset ℕ))
      (C₂' := Multiset.replicate 3 3 + Multiset.replicate (c2 - 1) 2)
      (by clear * - hcs_c hc4_0 hc_sum hc3_5 hd_aw hLb_len hLc_len hcard hd hq4_eq hqt hs1 hab_c hac_c; omega)
      hd_aw (by clear * - hq4_eq; omega) le_rfl
      (by clear * - hs1; omega)
      (by clear * - hd_aw hd hq4_eq; omega)
      (by
        rw [hc_eq, hLc_eq, ← Multiset.coe_add, hcoe_rep, hcoe_rep, show c3 - 2 = 3 by omega]
        have h2r : 2 ::ₘ Multiset.replicate (c2 - 1) 2 = Multiset.replicate c2 2 := by
          conv_rhs => rw [show c2 = (c2 - 1) + 1 by clear * - hcs_c hc4_0 hc_sum hc3_5 hd_aw hab_c hac_c hLb_len hLc_len hcard hd hs1; omega, Multiset.replicate_succ]
        rw [← h2r]; simp only [← Multiset.singleton_add]; abel)
      (fun y hy => by rw [Multiset.mem_singleton] at hy; omega)
      (fun y hy => by
        rw [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_replicate] at hy
        rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega)
      (by simp) (by simp) (by simp; clear * - hcs_c hc4_0 hc_sum hc3_5 hd_aw hab_c hac_c hLb_len hLc_len hcard hd hs1 hq4_eq; omega)
      (by simp [Multiset.sum_replicate, smul_eq_mul]; clear * - hcs_c hc4_0 hc_sum hc3_5 hd_aw hab_c hac_c hLb_len hLc_len hcard hd hs1; omega)
    rwa [← hb_rep] at hres

private lemma res2_C1_helly_Bwa_w4 {d q t s v kt kq : ℕ} {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s) (hd : d = t + q + 2 + s)
    (hv3 : 3 ≤ v) (hv_max : ∀ y ∈ c, y ≤ v) (hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hab_c : s + 3 ≤ b.card) (hac_c : s + 3 ≤ c.card) (hcard : b.card + c.card = t + q + 1)
    (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hb_eq : b = 4 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (hc33_2 : ¬ (v = 3 ∧ ∀ y ∈ Lc, y = 2))
    (hall_w : ∀ x ∈ Lb, x = 4)
    (hkt_lo : max 0 ((t - 3) - Lc.length) ≤ kt) (hkt_hi : kt < min Lb.length (t - 3))
    (hkq_lo : max 0 ((q - 3) - Lc.length) ≤ kq) (hkq_hi : kq < min Lb.length (q - 3))
    (hct : maxSum Lb kt + 4 ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ minSum Lb (kt + 1) ∨
      maxSum Lb kt + 4 ≤ t ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ t)
    (hcq : maxSum Lb kq + 4 ≤ minSum Lc (q - 3 - kq) + 2 ∧ maxSum Lc (q - 3 - kq - 1) + v ≤ minSum Lb (kq + 1) ∨
      maxSum Lb kq + 4 ≤ q ∧ maxSum Lc (q - 3 - kq - 1) + v ≤ q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
    hc_ge2 y (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)))
  have hLb_len : Lb.length + 4 = b.card := by have := congrArg Multiset.card hb_eq; simp at this; omega
  have hLc_len : Lc.length + 2 = c.card := by have := congrArg Multiset.card hc_eq; simp at this; omega
  have hLb_sum : Lb.sum + 4 + 3 = d := by have := congrArg Multiset.sum hb_eq; simp at this; omega
  have hLc_sum : Lc.sum + v + 3 = d := by have := congrArg Multiset.sum hc_eq; simp at this; omega
  have hkct_le : t - 3 - kt ≤ Lc.length := by clear * - hkt_lo; omega
  have hkt_b : kt < Lb.length := by clear * - hkt_hi; omega
  have hkt_a : kt < t - 3 := by clear * - hkt_hi; omega
  have hkcq_le : q - 3 - kq ≤ Lc.length := by clear * - hkq_lo; omega
  have hkq_b : kq < Lb.length := by clear * - hkq_hi; omega
  have hkq_a : kq < q - 3 := by clear * - hkq_hi; omega
  clear hkt_lo hkt_hi hkq_lo hkq_hi
  have hLc_pos : 0 < Lc.length := by clear * - hkt_a hkct_le; omega
  have hcoe_rep : ∀ m u : ℕ, ((List.replicate m u : List ℕ) : Multiset ℕ) = Multiset.replicate m u := by
    intro m u; induction m with
    | zero => rfl
    | succ m ih => simp only [List.replicate_succ, multiset_coe_cons_eq, Multiset.replicate_succ, ih]
  have hLb_rep0 : Lb = List.replicate Lb.length 4 := List.eq_replicate_iff.mpr ⟨rfl, hall_w⟩
  have hLb_s : Lb.sum = Lb.length * 4 := sum_replicate_eq hLb_rep0
  have hb_rep : b = Multiset.replicate (Lb.length + 1) 4 + Multiset.replicate 3 1 := by
    conv_lhs => rw [hb_eq, hLb_rep0, hcoe_rep]
    have hw_r : 4 ::ₘ Multiset.replicate Lb.length 4 = Multiset.replicate (Lb.length + 1) 4 := by
      rw [Multiset.replicate_succ]
    have h1_r : 1 ::ₘ 1 ::ₘ ({1} : Multiset ℕ) = Multiset.replicate 3 1 := by decide
    rw [← hw_r, ← h1_r]; simp only [← Multiset.singleton_add]; abel
  have hMb_w : ∀ r ≤ Lb.length, maxSum Lb r = r * 4 := fun r hr => maxSum_replicate_eq hLb_rep0 hr
  have hmb_w : ∀ r ≤ Lb.length, minSum Lb r = r * 4 := fun r hr => minSum_replicate_eq hLb_rep0 hr
  have h0c2 : Lc[0]'hLc_pos = 2 := by
    by_contra hne2
    have hLc3 : ∀ y ∈ Lc, 3 ≤ y := fun y hy => by
      rw [List.mem_iff_getElem] at hy; rcases hy with ⟨i, hi, rfl⟩
      have hm1 := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le i) hi
      have hm2 := hLc_ge2 (Lc[0]'hLc_pos) (List.getElem_mem hLc_pos); clear * - hne2 hm1 hm2; omega
    have hLc3s : 3 * Lc.length ≤ Lc.sum := by
      have h1 : ∀ l : List ℕ, (∀ y ∈ l, 3 ≤ y) → 3 * l.length ≤ l.sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons u r ih =>
          intro h; simp only [List.sum_cons, List.length_cons]
          have := h u (List.mem_cons_self ..); have := ih (fun y hy => h y (List.mem_cons_of_mem u hy)); omega
      exact h1 Lc hLc3
    clear * - hLc3s hLb_s hLb_sum hLc_sum hLb_len hLc_len hcard hd hv3 hs1 hab_c hac_c; omega
  have hv_le4 : v ≤ 4 := by
    rcases hct with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hh := head_golden_crossing hLc_sort (k := t - 3 - kt - 1) (by clear * - hkt_a hkct_le; omega)
      rw [show t - 3 - kt - 1 + 1 = t - 3 - kt by clear * - hkt_a; omega, h0c2] at hh
      rw [hMb_w kt (by clear * - hkt_b; omega)] at h1; rw [hmb_w (kt + 1) (by clear * - hkt_b; omega)] at h2
      clear * - hh h1 h2; omega
    · have hMc2 := maxSum_ge_two_mul hLc_ge2 (k := t - 3 - kt - 1) (by clear * - hkct_le; omega)
      rw [hMb_w kt (by clear * - hkt_b; omega)] at h1; clear * - h1 h2 hMc2 hkt_a; omega
  by_cases hv4_eq : v = 4
  · subst hv4_eq
    exact res2_C1_helly_Bwa_w4_v4 hq4 hqt hs1 hd hLc_ge2 hLc_sort hab_c hac_c hcard
      hLb_len hLc_len hLb_sum hLc_sum hLb_s hb_rep hc_eq hMb_w hmb_w
      hkct_le hkt_b hkt_a hkcq_le hkq_b hkq_a h0c2 hct hcq
  · have hv3_eq : v = 3 := by clear * - hv3 hv_le4 hv4_eq; omega
    subst hv3_eq
    exact res2_C1_helly_Bwa_w4_v3 hq4 hqt hs1 hd hv_max hc_ge2 hc_sum hLc_sort hab_c hac_c hcard
      hLb_len hLc_len hLb_sum hLc_sum hLb_s hb_rep hc_eq hc33_2 hMb_w hmb_w
      hkcq_le hkq_b hkq_a hcq

/-- Helper for `realizable_res2_C1_helly`: solves `B = (w^a, 1^3)` when `res2_C1` fails at `t` and `q`. -/
private lemma res2_C1_helly_Bwa {d q t s w v kt kq : ℕ} {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s) (hd : d = t + q + 2 + s)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hw_max : ∀ x ∈ b, x ≤ w) (hv_max : ∀ y ∈ c, y ≤ v)
    (_hb_pos : ∀ x ∈ b, 0 < x) (hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hab_c : s + 3 ≤ b.card) (hac_c : s + 3 ≤ c.card)
    (hcard : b.card + c.card = t + q + 1)
    (_hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (hc33_2 : ¬ (v = 3 ∧ ∀ y ∈ Lc, y = 2))
    (hall_w : ∀ x ∈ Lb, x = w)
    (hkt_lo : max 0 ((t - 3) - Lc.length) ≤ kt) (hkt_hi : kt < min Lb.length (t - 3))
    (hkq_lo : max 0 ((q - 3) - Lc.length) ≤ kq) (hkq_hi : kq < min Lb.length (q - 3))
    (hct : maxSum Lb kt + w ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ minSum Lb (kt + 1) ∨
      maxSum Lb kt + w ≤ t ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ t)
    (hcq : maxSum Lb kq + w ≤ minSum Lc (q - 3 - kq) + 2 ∧ maxSum Lc (q - 3 - kq - 1) + v ≤ minSum Lb (kq + 1) ∨
      maxSum Lb kq + w ≤ q ∧ maxSum Lc (q - 3 - kq - 1) + v ≤ q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hw3_eq : w = 3
  · subst hw3_eq
    exact res2_C1_helly_Bwa_w3 hq4 hqt hs1 hd (by omega) hv_max hc_ge2 hb_sum hc_sum hab_c hac_c hcard
      hLc_sort hb_eq hc_eq hall_w hkt_lo hkt_hi hkq_lo hkq_hi hct hcq
  · by_cases hw4_eq : w = 4
    · subst hw4_eq
      exact res2_C1_helly_Bwa_w4 hq4 hqt hs1 hd hv3 hv_max hc_ge2 hb_sum hc_sum hab_c hac_c hcard
        hLc_sort hb_eq hc_eq hc33_2 hall_w hkt_lo hkt_hi hkq_lo hkq_hi hct hcq
    · exfalso
      have hkct_le : t - 3 - kt ≤ Lc.length := by clear * - hkt_lo; omega
      have hkt_b : kt < Lb.length := by clear * - hkt_hi; omega
      have hkt_a : kt < t - 3 := by clear * - hkt_hi; omega
      clear hkt_lo hkt_hi hkq_lo hkq_hi
      have hw5 : 5 ≤ w := by clear * - hw3 hw3_eq hw4_eq; omega
      have hLc_le : ∀ y ∈ Lc, y ≤ v := fun y hy =>
        hv_max y (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)))
      have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
        hc_ge2 y (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)))
      have hLb_len : Lb.length + 4 = b.card := by have := congrArg Multiset.card hb_eq; simp at this; omega
      have hLc_len : Lc.length + 2 = c.card := by have := congrArg Multiset.card hc_eq; simp at this; omega
      have hLb_sum : Lb.sum + w + 3 = d := by have := congrArg Multiset.sum hb_eq; simp at this; omega
      have hLc_sum : Lc.sum + v + 3 = d := by have := congrArg Multiset.sum hc_eq; simp at this; omega
      have hcoe_rep : ∀ m u : ℕ, ((List.replicate m u : List ℕ) : Multiset ℕ) = Multiset.replicate m u := by
        intro m u; induction m with
        | zero => rfl
        | succ m ih => simp only [List.replicate_succ, multiset_coe_cons_eq, Multiset.replicate_succ, ih]
      set a := Lb.length + 1
      have ha2 : 2 ≤ a := by clear * - hkt_b; omega
      have hLb_rep0 : Lb = List.replicate Lb.length w := List.eq_replicate_iff.mpr ⟨rfl, hall_w⟩
      have hLb_s : Lb.sum = Lb.length * w := sum_replicate_eq hLb_rep0
      have hd_aw : d = a * w + 3 := by
        have : Lb.length * w + w = a * w := by conv_rhs => rw [show a = Lb.length + 1 by rfl, add_mul, one_mul]
        clear * - this hLb_s hLb_sum; omega
      have hmb_w : ∀ r ≤ Lb.length, minSum Lb r = r * w := fun r hr => minSum_replicate_eq hLb_rep0 hr
      have he2c : 2 ≤ e2 c := by
        have : e2 c = (v - 2) + 1 + e2 (Lc : Multiset ℕ) := by rw [hc_eq, e2_cons, e2_cons]; omega
        clear * - this hv3; omega
      have he2c_eq : e2 c + 2 * c.card = d := by
        have := e2_add_two_card (fun y hy => by have := hc_ge2 y hy; omega)
        have hc1 : c.count 1 = 0 := Multiset.count_eq_zero.mpr (fun hm => by have := hc_ge2 1 hm; omega)
        clear * - this hc1 hc_sum; omega
      have h5eq : a * (w - 4) + 2 * (a - s) + e2 c = 5 := by
        have h1 : a * (w - 4) + 4 * a = a * w := by rw [mul_comm, ← add_mul, show w - 4 + 4 = w by clear * - hw5; omega, mul_comm]
        clear * - h1 hd_aw he2c_eq hLb_len hcard hd hab_c hw5; omega
      have hw5_eq : w = 5 := by
        by_contra hne
        have : 2 * 2 ≤ a * (w - 4) := Nat.mul_le_mul ha2 (by clear * - hw5 hne; omega)
        clear * - this h5eq he2c; omega
      subst hw5_eq
      by_cases ha3 : a = 3
      · have he2_2 : e2 c = 2 := by clear * - ha3 h5eq he2c hab_c hLb_len hs1; omega
        have hv3_eq : v = 3 := by
          have : e2 c = (v - 2) + 1 + e2 (Lc : Multiset ℕ) := by rw [hc_eq, e2_cons, e2_cons]; omega
          clear * - this he2_2 hv3; omega
        have hLc2 : ∀ y ∈ Lc, y = 2 := fun y hy => by
          have h1 : e2 c = (v - 2) + 1 + e2 (Lc : Multiset ℕ) := by rw [hc_eq, e2_cons, e2_cons]; omega
          have he0 : e2 (Lc : Multiset ℕ) = 0 := by clear * - h1 he2_2 hv3_eq; omega
          have hle2 : y ≤ 2 := by
            by_contra hgt
            rcases list_perm_cons_of_mem hy with ⟨Lt, hLt⟩
            have heq_m : (Lc : Multiset ℕ) = y ::ₘ (Lt : Multiset ℕ) := by
              rw [← multiset_coe_cons_eq]; exact Multiset.coe_eq_coe.mpr hLt
            rw [heq_m, e2_cons] at he0; omega
          have := hLc_ge2 y hy; omega
        exact hc33_2 ⟨hv3_eq, hLc2⟩
      · have ha2_eq : a = 2 := by clear * - ha2 ha3 h5eq he2c hab_c hLb_len hs1; omega
        have ht5_eq : t = 5 := by clear * - ha2_eq h5eq he2c hab_c hLb_len hd_aw hd hq4 hqt hs1; omega
        have hkt0 : kt = 0 := by clear * - ha2_eq hkt_b; omega
        have hMc1 : maxSum Lc 1 + v = 6 := by
          have he2_3 : e2 c = 3 := by clear * - ha2_eq h5eq he2c hab_c hLb_len hs1; omega
          have h1 : e2 c = (v - 2) + 1 + e2 (Lc : Multiset ℕ) := by rw [hc_eq, e2_cons, e2_cons]; omega
          by_cases hv4_c : v = 4
          · have he0 : e2 (Lc : Multiset ℕ) = 0 := by clear * - h1 he2_3 hv4_c; omega
            have hLc2 : ∀ y ∈ Lc, y = 2 := fun y hy => by
              have hle2 : y ≤ 2 := by
                by_contra hgt; rcases list_perm_cons_of_mem hy with ⟨Lt, hLt⟩
                have heq_m : (Lc : Multiset ℕ) = y ::ₘ (Lt : Multiset ℕ) := by
                  rw [← multiset_coe_cons_eq]; exact Multiset.coe_eq_coe.mpr hLt
                rw [heq_m, e2_cons] at he0; omega
              have := hLc_ge2 y hy; omega
            have hM1 : maxSum Lc 1 = 2 := by
              have hrep := List.eq_replicate_iff.mpr ⟨rfl, hLc2⟩
              rw [maxSum_replicate_eq hrep (by clear * - hkt_a hkct_le; omega)]
            clear * - hM1 hv4_c; omega
          · have hv3_c : v = 3 := by clear * - h1 he2_3 hv3 hv4_c; omega
            have he1 : e2 (Lc : Multiset ℕ) = 1 := by clear * - h1 he2_3 hv3_c; omega
            have h3in : 3 ∈ Lc := by
              by_contra hno3
              have hLc2 : ∀ y ∈ Lc, y = 2 := fun y hy => by
                have hge := hLc_ge2 y hy; have hle := hLc_le y hy
                have : y ≠ 3 := fun h => hno3 (h ▸ hy); clear * - hge hle this hv3_c; omega
              have hrep : (Lc : Multiset ℕ) = Multiset.replicate Lc.length 2 := by
                conv_lhs => rw [List.eq_replicate_iff.mpr ⟨rfl, hLc2⟩]
                exact hcoe_rep _ _
              rw [hrep] at he1; unfold e2 at he1; simp at he1
            have hlast3 : Lc[Lc.length - 1]'(by clear * - hkt_a hkct_le; omega) = 3 := by
              rw [List.mem_iff_getElem] at h3in; rcases h3in with ⟨i, hi, hi3⟩
              have hm1 := list_getElem_mono_of_pairwise hLc_sort (show i ≤ Lc.length - 1 by omega) (by clear * - hkt_a hkct_le; omega)
              have hm2 := hLc_le (Lc[Lc.length - 1]'(by clear * - hkt_a hkct_le; omega)) (List.getElem_mem (by clear * - hkt_a hkct_le; omega))
              clear * - hi3 hm1 hm2 hv3_c; omega
            have hM1 : maxSum Lc 1 = 3 := by
              unfold maxSum
              have h1' : Lc.drop (Lc.length - 1) = [Lc[Lc.length - 1]'(by clear * - hkt_a hkct_le; omega)] := by
                apply List.ext_getElem (by simp; clear * - hkt_a hkct_le; omega)
                intro i hi1 hi2
                have hi0 : i = 0 := by simp at hi2; omega
                subst hi0; simp
              rw [h1', hlast3]; simp
            clear * - hM1 hv3_c; omega
        rcases hct with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [hmb_w (kt + 1) (by clear * - hkt_b; omega), show t - 3 - kt - 1 = 1 by clear * - ht5_eq hkt0; omega] at h2
          clear * - h2 hMc1 hkt0; omega
        · rw [show t - 3 - kt - 1 = 1 by clear * - ht5_eq hkt0; omega] at h2
          clear * - h2 hMc1 ht5_eq; omega

/-- Helper for `res2_C1_helly_D1t`: solves `w + v = 7`, `Mc(kct - 1) = 2 * (kct - 1)`, `Mb(kt) = 2 * kt + 1`. -/
private lemma res2_C1_helly_D1t_Mc2 {d q t s w v kt : ℕ} {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s) (hd : d = t + q + 2 + s)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7_eq : w + v = 7)
    (hw_max : ∀ x ∈ b, x ≤ w) (hb_pos : ∀ x ∈ b, 0 < x) (hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb1 : 3 ≤ b.count 1) (hcard : b.card + c.card = t + q + 1)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y)
    (_hLb_len : Lb.length + 4 = b.card) (hLc_len : Lc.length + 2 = c.card)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (hc33_2 : ¬ (v = 3 ∧ ∀ y ∈ Lc, y = 2))
    (hkt1_ge : 1 ≤ kt) (hkct2_ge : 2 ≤ t - 3 - kt)
    (hkct_le : t - 3 - kt ≤ Lc.length) (hkt_b : kt < Lb.length) (_hkt_a : kt < t - 3)
    (hMbt_le : maxSum Lb kt + w ≤ t) (hMct_le : maxSum Lc (t - 3 - kt - 1) + v ≤ t)
    (hno1_t : Lb.length - kt < minSum Lb (Lb.length - kt))
    (hMc2' : maxSum Lc (t - 3 - kt - 1) = 2 * (t - 3 - kt - 1))
    (hMb21 : maxSum Lb kt = 2 * kt + 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcoe_rep : ∀ m u : ℕ, ((List.replicate m u : List ℕ) : Multiset ℕ) = Multiset.replicate m u := by
    intro m u; induction m with
    | zero => rfl
    | succ m ih => simp only [List.replicate_succ, multiset_coe_cons_eq, Multiset.replicate_succ, ih]
  set kct := t - 3 - kt
  have hLc_pos : 0 < Lc.length := by clear * - hkct2_ge hkct_le; omega
  have hsum_e2 := excess_sum_eq_p2 hd hcard hb_sum hc_sum hb_pos hc_ge2
  have hLc_all2 : ∀ y ∈ Lc, y = 2 := by
    have hlast2 : Lc[Lc.length - 1]'(by clear * - hLc_pos; omega) ≤ 2 := by
      by_contra hgt
      have hdrop_ge : 2 * (kct - 1) + 1 ≤ maxSum Lc (kct - 1) := by
        have h1 : ∀ (l : List ℕ) (hl : l ≠ []), (∀ y ∈ l, 2 ≤ y) → 3 ≤ l.getLast hl → 2 * l.length + 1 ≤ l.sum := by
          intro l; induction l with
          | nil => intro h; exact absurd rfl h
          | cons u r ih =>
            intro _ hall hlast; cases r with
            | nil => simp at hlast ⊢; omega
            | cons u2 r' =>
              have hu := hall u (List.mem_cons_self ..)
              have hr := ih (List.cons_ne_nil u2 r') (fun y hy => hall y (List.mem_cons_of_mem u hy)) (by simpa using hlast)
              simp at hr ⊢; omega
        have hne : Lc.drop (Lc.length - (kct - 1)) ≠ [] := List.ne_nil_of_length_pos (by simp; clear * - hkct2_ge hkct_le; omega)
        have hlast : 3 ≤ (Lc.drop (Lc.length - (kct - 1))).getLast hne := by
          rw [List.getLast_eq_getElem]; simp only [List.getElem_drop, List.length_drop]
          have heq_idx : Lc.length - (kct - 1) + (Lc.length - (Lc.length - (kct - 1)) - 1) = Lc.length - 1 := by
            clear * - hkct2_ge hkct_le; omega
          simp only [heq_idx]; clear * - hgt; omega
        have := h1 _ hne (fun y hy => hLc_ge2 y (List.mem_of_mem_drop hy)) hlast
        unfold maxSum; simpa [List.length_drop, show Lc.length - (Lc.length - (kct - 1)) = kct - 1 by clear * - hkct_le; omega] using this
      clear * - hdrop_ge hMc2'; omega
    intro y hy; rw [List.mem_iff_getElem] at hy; rcases hy with ⟨i, hi, rfl⟩
    have hm1 := list_getElem_mono_of_pairwise hLc_sort (show i ≤ Lc.length - 1 by omega) (by clear * - hLc_pos; omega)
    have hm2 := hLc_ge2 _ (List.getElem_mem hi); clear * - hlast2 hm1 hm2; omega
  by_cases hv3_c : v = 3
  · exact absurd ⟨hv3_c, hLc_all2⟩ hc33_2
  · have hv4_c : v = 4 := by clear * - hw3 hv3 hwv7_eq hv3_c; omega
    have hw3_c : w = 3 := by clear * - hwv7_eq hv4_c; omega
    have he2c : e2 c = 3 := by
      have h0 : e2 (Lc : Multiset ℕ) = 0 := by
        unfold e2; apply Multiset.sum_eq_zero; intro z hz
        rw [Multiset.mem_map] at hz; rcases hz with ⟨y, hy, rfl⟩
        have := hLc_all2 y (Multiset.mem_coe.mp hy); omega
      rw [hc_eq, hv4_c, e2_cons, e2_cons, h0]
    by_cases hkt2 : 2 ≤ kt
    · exfalso
      have htop_ge2 : ∀ i (hi : i < Lb.length), Lb.length - kt ≤ i → 2 ≤ Lb[i]'hi := by
        intro i hi hge; by_contra hlt
        have hi1 : Lb[i]'hi = 1 := by have := hLb_pos _ (List.getElem_mem hi); clear * - hlt this; omega
        have hsum_le : (Lb.take (Lb.length - kt)).sum ≤ Lb.length - kt := by
          have h1 : ∀ l : List ℕ, (∀ x ∈ l, x ≤ 1) → l.sum ≤ l.length := by
            intro l; induction l with
            | nil => intro _; simp
            | cons u r ih =>
              intro h; simp only [List.sum_cons, List.length_cons]
              have := h u (List.mem_cons_self ..); have := ih (fun z hz => h z (List.mem_cons_of_mem u hz)); omega
          have := h1 (Lb.take (Lb.length - kt)) (fun x hx => by
            rw [List.mem_iff_getElem] at hx; rcases hx with ⟨j, hj, rfl⟩
            rw [List.getElem_take]
            have := list_getElem_mono_of_pairwise hLb_sort (show j ≤ i by simp at hj; clear * - hj hge; omega) hi
            clear * - this hi1; omega)
          rwa [List.length_take_of_le (Nat.sub_le _ _)] at this
        unfold minSum at hno1_t; clear * - hsum_le hno1_t; omega
      have hpen2 : Lb[Lb.length - 2]'(by clear * - hkt2 hkt_b; omega) ≤ 2 := by
        by_contra hgt
        have hdrop_ge : 2 * kt + 2 ≤ maxSum Lb kt := by
          have htail : ∀ (l : List ℕ) (_hlen : 2 ≤ l.length), (∀ x ∈ l, 2 ≤ x) →
              3 ≤ l[l.length - 2]'(by omega) → 3 ≤ l[l.length - 1]'(by omega) →
              2 * l.length + 2 ≤ l.sum := by
            intro l; induction l with
            | nil => intro h; simp at h
            | cons u r ih =>
              intro hlen hall h1 h2; cases r with
              | nil => simp at hlen
              | cons u2 r' =>
                cases r' with
                | nil => simp at h1 h2 ⊢; omega
                | cons u3 r'' =>
                  have hu := hall u (List.mem_cons_self ..)
                  have hr := ih (by simp) (fun y hy => hall y (List.mem_cons_of_mem u hy))
                    (by simpa [List.length_cons] using h1) (by simpa [List.length_cons] using h2)
                  simp at hr ⊢; omega
          have hlen_d : (Lb.drop (Lb.length - kt)).length = kt := by simp; clear * - hkt_b; omega
          have hlast_ge3 : 3 ≤ Lb[Lb.length - 1]'(by clear * - hkt2 hkt_b; omega) := by
            have := list_getElem_mono_of_pairwise hLb_sort (show Lb.length - 2 ≤ Lb.length - 1 by clear * - hkt2 hkt_b; omega) (by clear * - hkt2 hkt_b; omega)
            clear * - this hgt; omega
          have h1' : 3 ≤ (Lb.drop (Lb.length - kt))[(Lb.drop (Lb.length - kt)).length - 2]'(by rw [hlen_d]; clear * - hkt2; omega) := by
            rw [List.getElem_drop]; simp only [hlen_d]
            have hi : Lb.length - kt + (kt - 2) = Lb.length - 2 := by clear * - hkt2 hkt_b; omega
            simp only [hi]; clear * - hgt; omega
          have h2' : 3 ≤ (Lb.drop (Lb.length - kt))[(Lb.drop (Lb.length - kt)).length - 1]'(by rw [hlen_d]; clear * - hkt2; omega) := by
            rw [List.getElem_drop]; simp only [hlen_d]
            have hi : Lb.length - kt + (kt - 1) = Lb.length - 1 := by clear * - hkt2 hkt_b; omega
            simp only [hi]; exact hlast_ge3
          have := htail _ (by rw [hlen_d]; exact hkt2) (fun x hx => by
            rw [List.mem_iff_getElem] at hx; rcases hx with ⟨j, hj, rfl⟩
            rw [List.getElem_drop]; exact htop_ge2 _ (by simp at hj; clear * - hj hkt_b; omega) (by omega)) h1' h2'
          unfold maxSum; rwa [hlen_d] at this
        clear * - hdrop_ge hMb21; omega
      have he2_Lb : e2 (Lb : Multiset ℕ) ≤ 1 := by
        have h1 := e2_eq_count3 (m := (Lb : Multiset ℕ)) (fun x hx => by have := hLb_le x (Multiset.mem_coe.mp hx); clear * - this hw3_c; omega)
        rw [h1, Multiset.coe_count]
        have hsp : Lb = Lb.take (Lb.length - 1) ++ [Lb[Lb.length - 1]'(by clear * - hkt2 hkt_b; omega)] := by
          apply List.ext_getElem (by simp; clear * - hkt2 hkt_b; omega); intro i hi1 hi2
          by_cases hilt : i < Lb.length - 1
          · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
          · have hieq : i = Lb.length - 1 := by omega
            rw [List.getElem_append_right (by simp; omega)]; simp [hieq]
        have htake0 : (Lb.take (Lb.length - 1)).count 3 = 0 := List.count_eq_zero.mpr (fun hm => by
          rw [List.mem_iff_getElem] at hm; rcases hm with ⟨j, hj, hj3⟩
          rw [List.getElem_take] at hj3
          have := list_getElem_mono_of_pairwise hLb_sort (show j ≤ Lb.length - 2 by simp at hj; clear * - hj hkt2 hkt_b; omega) (by clear * - hkt2 hkt_b; omega)
          clear * - this hj3 hpen2; omega)
        conv_lhs => rw [hsp]
        rw [List.count_append, htake0, zero_add]; exact List.count_le_length
      have he2b : e2 b = 1 + e2 (Lb : Multiset ℕ) := by
        rw [hb_eq, hw3_c, e2_cons, e2_cons, e2_cons, e2_cons]; simp
      clear * - he2_Lb he2b he2c hsum_e2 hb1 hs1; omega
    · have hkt1 : kt = 1 := by clear * - hkt1_ge hkt2; omega
      have ht6 : t = 6 := by clear * - hkt1 hMbt_le hMb21 hMct_le hMc2' hw3_c hv4_c hkct2_ge _hkt_a; omega
      have h2cc : 2 * c.card = d - 3 := by
        have := e2_add_two_card (fun y hy => by have := hc_ge2 y hy; omega)
        have hc1 : c.count 1 = 0 := Multiset.count_eq_zero.mpr (fun hm => by have := hc_ge2 1 hm; omega)
        clear * - this hc1 hc_sum he2c; omega
      have hcs_b := multiset_card_sum_123 hb_pos (fun x hx => by have := hw_max x hx; clear * - this hw3_c; omega)
      have he2b_eq : e2 b = b.count 3 := e2_eq_count3 (fun x hx => by have := hw_max x hx; clear * - this hw3_c; omega)
      have hq6 : q = 6 := by clear * - hq4 hqt ht6 hs1 hd hcard h2cc hcs_b he2b_eq he2c hsum_e2 hb1 hb_sum; omega
      have hs1_eq : s = 1 := by clear * - hq6 ht6 hs1 hd hcard h2cc hcs_b he2b_eq he2c hsum_e2 hb1 hb_sum; omega
      have hb1_3 : b.count 1 = 3 := by clear * - hq6 ht6 hs1_eq hd hcard h2cc hcs_b he2b_eq he2c hsum_e2 hb1 hb_sum; omega
      have hb2_0 : b.count 2 = 0 := by clear * - hq6 ht6 hs1_eq hd hcard h2cc hcs_b he2b_eq he2c hsum_e2 hb1_3 hb_sum; omega
      have hb3_4 : b.count 3 = 4 := by clear * - hq6 ht6 hs1_eq hd hcard h2cc hcs_b he2b_eq he2c hsum_e2 hb1_3 hb2_0 hb_sum; omega
      have hb_rep : b = Multiset.replicate 4 3 + Multiset.replicate 3 1 := by
        rw [multiset_eq_123 hb_pos (fun x hx => by have := hw_max x hx; clear * - this hw3_c; omega), hb1_3, hb2_0, hb3_4]
        simp only [Multiset.replicate_zero, add_zero, add_comm]
      have hLc_rep : Lc = List.replicate 4 2 := List.eq_replicate_iff.mpr ⟨by clear * - hLc_len h2cc hd ht6 hq6 hs1_eq; omega, hLc_all2⟩
      have hres := realizable_b3a_c_split (d := d) (q := q) (t := t) (s := s) (c := c)
        (m := 2) (r₁ := 0) (r₂ := 0) (v := 4)
        (C₂' := 3 ::ₘ Multiset.replicate 1 2)
        rfl (by clear * - hd ht6 hq6 hs1_eq; omega) hq6 ht6 (by clear * - hs1_eq; omega) le_rfl
        (by rw [hc_eq, hv4_c, hLc_rep, hcoe_rep]; decide)
        (fun y hy => by simp only [Multiset.mem_cons, Multiset.mem_replicate] at hy; rcases hy with rfl | ⟨_, rfl⟩ <;> omega)
        (by decide) (by decide)
      rwa [← hb_rep] at hres

/-- Helper for `realizable_res2_C1_helly`: solves the `D1 at t` crossing branch. -/
private lemma res2_C1_helly_D1t {d q t s w v kt : ℕ} {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s) (hd : d = t + q + 2 + s)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hw_max : ∀ x ∈ b, x ≤ w) (_hv_max : ∀ y ∈ c, y ≤ v)
    (hb_pos : ∀ x ∈ b, 0 < x) (hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb1 : 3 ≤ b.count 1) (hab_c : s + 3 ≤ b.card) (hac_c : s + 3 ≤ c.card)
    (hcard : b.card + c.card = t + q + 1)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (hc33_2 : ¬ (v = 3 ∧ ∀ y ∈ Lc, y = 2)) (hc_all3 : ¬ (v = 3 ∧ ∀ y ∈ Lc, y = 3))
    (hkt_lo : max 0 ((t - 3) - Lc.length) ≤ kt) (hkt_hi : kt < min Lb.length (t - 3))
    (hMbt_le : maxSum Lb kt + w ≤ t) (hMct_le : maxSum Lc (t - 3 - kt - 1) + v ≤ t)
    (h2kt : 2 * kt ≤ maxSum Lb kt) (hno1_t : Lb.length - kt < minSum Lb (Lb.length - kt)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLb_le : ∀ x ∈ Lb, x ≤ w := fun x hx =>
    hw_max x (hb_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)))))
  have hLb_pos : ∀ x ∈ Lb, 1 ≤ x := fun x hx =>
    hb_pos x (hb_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)))))
  have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
    hc_ge2 y (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)))
  have hLb_len : Lb.length + 4 = b.card := by have := congrArg Multiset.card hb_eq; simp at this; omega
  have hLc_len : Lc.length + 2 = c.card := by have := congrArg Multiset.card hc_eq; simp at this; omega
  have hLb_sum : Lb.sum + w + 3 = d := by have := congrArg Multiset.sum hb_eq; simp at this; omega
  have hLc_sum : Lc.sum + v + 3 = d := by have := congrArg Multiset.sum hc_eq; simp at this; omega
  set kct := t - 3 - kt
  have hkct_le : kct ≤ Lc.length := by clear * - hkt_lo; omega
  have hkt_b : kt < Lb.length := by clear * - hkt_hi; omega
  have hkt_a : kt < t - 3 := by clear * - hkt_hi; omega
  clear hkt_lo hkt_hi
  have hkct1_ge : 1 ≤ kct := by clear * - hkt_a; omega
  have hLc_pos : 0 < Lc.length := by clear * - hkct1_ge hkct_le; omega
  have hMc2 := maxSum_ge_two_mul hLc_ge2 (k := kct - 1) (by clear * - hkct_le; omega)
  have hwv_le8 : w + v ≤ 8 := by clear * - hMbt_le hMct_le h2kt hMc2 hkt_a; omega
  have hsum_e2 := excess_sum_eq_p2 hd hcard hb_sum hc_sum hb_pos hc_ge2
  by_cases hkt0 : kt = 0
  · by_cases ht4 : t = 4
    · have hq4_eq : q = 4 := by clear * - hq4 hqt ht4; omega
      have hs1_eq : s = 1 := by clear * - hs1 hq4_eq ht4 hcard hab_c hac_c; omega
      have hd11 : d = 11 := by clear * - hd ht4 hq4_eq hs1_eq; omega
      have hM0 : maxSum Lb 0 = 0 := by unfold maxSum; simp
      rw [hkt0, hM0] at hMbt_le
      have hbc5 : b.card = 5 := by clear * - hq4_eq ht4 hs1_eq hcard hab_c hac_c hkt_b hLb_len; omega
      have hcc4 : c.card = 4 := by clear * - hq4_eq ht4 hs1_eq hcard hab_c hac_c hkt_b hLb_len; omega
      have hLb_len1 : Lb.length = 1 := by clear * - hLb_len hbc5; omega
      have hLb_sum_le : Lb.sum ≤ w := by
        cases hL : Lb with
        | nil => simp [hL] at hLb_len1
        | cons u r =>
          have hr0 : r = [] := by simpa [hL] using hLb_len1
          subst hr0; simpa [hL] using hLb_le u (hL ▸ List.mem_cons_self ..)
      have hw4 : w = 4 := by clear * - hMbt_le ht4 hLb_sum hLb_sum_le hd11; omega
      have hLb_s4 : Lb.sum = 4 := by clear * - hLb_sum hw4 hd11; omega
      have hLb_eq4 : Lb = [4] := by
        cases hL : Lb with
        | nil => simp [hL] at hLb_len1
        | cons u r =>
          have hr0 : r = [] := by simpa [hL] using hLb_len1
          subst hr0; simp [hL] at hLb_s4; subst hLb_s4; rfl
      have hb_44 : b = Multiset.replicate 2 4 + Multiset.replicate 3 1 := by
        rw [hb_eq, hLb_eq4, hw4]; decide
      have hLc_len2 : Lc.length = 2 := by clear * - hLc_len hcc4; omega
      by_cases hv4_c : v = 4
      · have hLc_22 : Lc = [2, 2] := by
          cases hL : Lc with
          | nil => simp [hL] at hLc_len2
          | cons u r =>
            cases r with
            | nil => simp [hL] at hLc_len2
            | cons u2 r2 =>
              have hr2 : r2 = [] := by simpa [hL] using hLc_len2
              subst hr2
              have hu1 := hLc_ge2 u (hL ▸ List.mem_cons_self ..)
              have hu2' := hLc_ge2 u2 (hL ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
              simp [hL] at hLc_sum
              have hu_eq : u = 2 := by clear * - hu1 hu2' hLc_sum hv4_c hd11; omega
              have hu2_eq : u2 = 2 := by clear * - hu1 hu2' hLc_sum hv4_c hd11; omega
              subst hu_eq; subst hu2_eq; rfl
        have hres := realizable_b4a_vglue2 (d := d) (q := q) (t := t) (s := s) (c := c)
          (a := 2) (n := 0) (y_lift := 4)
          (C₁' := ({2} : Multiset ℕ)) (C₂' := ({3} : Multiset ℕ))
          le_rfl (by clear * - hd11; omega) (by clear * - hq4_eq; omega) (by decide)
          (by clear * - hs1_eq; omega) (by clear * - ht4 hs1_eq; omega)
          (by rw [hc_eq, hv4_c, hLc_22]; decide)
          (fun y hy => by rw [Multiset.mem_singleton] at hy; omega)
          (fun y hy => by rw [Multiset.mem_singleton] at hy; omega)
          (by simp) (by simp) (by simp; omega) (by simp)
        rwa [← hb_44] at hres
      · have hv3_c : v = 3 := by clear * - hv3 hw4 hwv_le8 hv4_c; omega
        have hLc_23 : Lc = [2, 3] := by
          cases hL : Lc with
          | nil => simp [hL] at hLc_len2
          | cons u r =>
            cases r with
            | nil => simp [hL] at hLc_len2
            | cons u2 r2 =>
              have hr2 : r2 = [] := by simpa [hL] using hLc_len2
              subst hr2
              have hu1 := hLc_ge2 u (hL ▸ List.mem_cons_self ..)
              have hu2' := hLc_ge2 u2 (hL ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have hsort12 : u ≤ u2 := by
                have := List.pairwise_cons.mp (hL ▸ hLc_sort); exact this.1 u2 (List.mem_cons_self ..)
              simp [hL] at hLc_sum
              have hu_eq : u = 2 := by clear * - hu1 hu2' hsort12 hLc_sum hv3_c hd11; omega
              have hu2_eq : u2 = 3 := by clear * - hu1 hu2' hsort12 hLc_sum hv3_c hd11; omega
              subst hu_eq; subst hu2_eq; rfl
        have hres := realizable_b4a_vglue2 (d := d) (q := q) (t := t) (s := s) (c := c)
          (a := 2) (n := 0) (y_lift := 3)
          (C₁' := ({3} : Multiset ℕ)) (C₂' := ({3} : Multiset ℕ))
          le_rfl (by clear * - hd11; omega) (by clear * - hq4_eq; omega) le_rfl
          (by clear * - hs1_eq; omega) (by clear * - ht4 hs1_eq; omega)
          (by rw [hc_eq, hv3_c, hLc_23]; decide)
          (fun y hy => by rw [Multiset.mem_singleton] at hy; omega)
          (fun y hy => by rw [Multiset.mem_singleton] at hy; omega)
          (by simp) (by simp) (by simp; omega) (by simp)
        rwa [← hb_44] at hres
    · exfalso
      have ht5 : t = 5 := by clear * - hq4 hqt ht4 hkt0 hMct_le hMc2 hv3; omega
      have hv3_c : v = 3 := by clear * - ht5 hkt0 hMct_le hMc2 hv3; omega
      have hM1_2 : maxSum Lc 1 = 2 := by
        rw [show kct - 1 = 1 by clear * - ht5 hkt0; omega] at hMct_le hMc2
        clear * - hMct_le hMc2 ht5 hv3_c; omega
      have hlast2 : Lc[Lc.length - 1]'(by clear * - hLc_pos; omega) = 2 := by
        unfold maxSum at hM1_2
        have h1 : Lc.drop (Lc.length - 1) = [Lc[Lc.length - 1]'(by clear * - hLc_pos; omega)] := by
          apply List.ext_getElem (by simp; clear * - hLc_pos; omega); intro i hi1 hi2
          have hi0 : i = 0 := by simp at hi2; omega
          subst hi0; simp
        rw [h1] at hM1_2; simp at hM1_2; exact hM1_2
      have hall2 : ∀ y ∈ Lc, y = 2 := fun y hy => by
        rw [List.mem_iff_getElem] at hy; rcases hy with ⟨i, hi, rfl⟩
        have hm1 := list_getElem_mono_of_pairwise hLc_sort (show i ≤ Lc.length - 1 by omega) (by clear * - hLc_pos; omega)
        have hm2 := hLc_ge2 _ (List.getElem_mem hi); clear * - hlast2 hm1 hm2; omega
      exact hc33_2 ⟨hv3_c, hall2⟩
  · by_cases hkct1 : kct = 1
    · exfalso
      have ht5 : t = 5 := by clear * - hkt0 hkct1 hMbt_le h2kt hw3 hkt_a; omega
      have hw3_c : w = 3 := by clear * - ht5 hkt0 hkct1 hMbt_le h2kt hw3; omega
      have hkt1 : kt = 1 := by clear * - ht5 hkct1 hkt0; omega
      have hMb2 : maxSum Lb 1 = 2 := by rw [hkt1] at hMbt_le h2kt; clear * - hMbt_le h2kt ht5 hw3_c; omega
      have hall_le2 := list_all_le2_of_maxSum_eq_two_mul hLb_sort hLb_pos (k := 1) le_rfl (by clear * - hkt1 hkt_b; omega) (by simpa [hkt1] using hno1_t) hMb2
      have he2b : e2 b = 1 := by
        have h0 : e2 (Lb : Multiset ℕ) = 0 := by
          unfold e2; apply Multiset.sum_eq_zero; intro z hz
          rw [Multiset.mem_map] at hz; rcases hz with ⟨x, hx, rfl⟩
          have := hall_le2 x (Multiset.mem_coe.mp hx); omega
        rw [hb_eq, e2_cons, e2_cons, e2_cons, e2_cons, h0, hw3_c]
      have h2bc : 2 * b.card = d + b.count 1 - 1 := by have := e2_add_two_card hb_pos; clear * - this hb_sum he2b; omega
      clear * - ht5 hq4 hqt hs1 hd hcard hab_c hac_c h2bc hb1; omega
    · by_cases hwv8 : w + v = 8
      · exfalso
        have hMb2 : maxSum Lb kt = 2 * kt := by clear * - hwv8 hMbt_le hMct_le h2kt hMc2 hkt_a; omega
        have hMc2' : maxSum Lc (kct - 1) = 2 * (kct - 1) := by clear * - hwv8 hMbt_le hMct_le h2kt hMc2 hkt_a; omega
        have hLb_le2 := list_all_le2_of_maxSum_eq_two_mul hLb_sort hLb_pos (by clear * - hkt0; omega) (by clear * - hkt_b; omega) hno1_t hMb2
        have hLc_le2 : ∀ y ∈ Lc, y ≤ 2 := by
          have hlast2 : Lc[Lc.length - 1]'(by clear * - hLc_pos; omega) ≤ 2 := by
            by_contra hgt
            have hdrop_ge : 2 * (kct - 1) + 1 ≤ maxSum Lc (kct - 1) := by
              have h1 : ∀ (l : List ℕ) (hl : l ≠ []), (∀ y ∈ l, 2 ≤ y) → 3 ≤ l.getLast hl → 2 * l.length + 1 ≤ l.sum := by
                intro l; induction l with
                | nil => intro h; exact absurd rfl h
                | cons u r ih =>
                  intro _ hall hlast; cases r with
                  | nil => simp at hlast ⊢; omega
                  | cons u2 r' =>
                    have hu := hall u (List.mem_cons_self ..)
                    have hr := ih (List.cons_ne_nil u2 r') (fun y hy => hall y (List.mem_cons_of_mem u hy)) (by simpa using hlast)
                    simp at hr ⊢; omega
              have hne : Lc.drop (Lc.length - (kct - 1)) ≠ [] := List.ne_nil_of_length_pos (by simp; clear * - hkct1 hkct1_ge hkct_le; omega)
              have hlast : 3 ≤ (Lc.drop (Lc.length - (kct - 1))).getLast hne := by
                rw [List.getLast_eq_getElem]; simp only [List.getElem_drop, List.length_drop]
                have heq_idx : Lc.length - (kct - 1) + (Lc.length - (Lc.length - (kct - 1)) - 1) = Lc.length - 1 := by
                  clear * - hkct1 hkct1_ge hkct_le; omega
                simp only [heq_idx]; clear * - hgt; omega
              have := h1 _ hne (fun y hy => hLc_ge2 y (List.mem_of_mem_drop hy)) hlast
              unfold maxSum; simpa [List.length_drop, show Lc.length - (Lc.length - (kct - 1)) = kct - 1 by clear * - hkct_le; omega] using this
            clear * - hdrop_ge hMc2'; omega
          intro y hy; rw [List.mem_iff_getElem] at hy; rcases hy with ⟨i, hi, rfl⟩
          have := list_getElem_mono_of_pairwise hLc_sort (show i ≤ Lc.length - 1 by omega) (by clear * - hLc_pos; omega)
          clear * - hlast2 this; omega
        have he2b : e2 b = w - 2 := by
          have h0 : e2 (Lb : Multiset ℕ) = 0 := by
            unfold e2; apply Multiset.sum_eq_zero; intro z hz
            rw [Multiset.mem_map] at hz; rcases hz with ⟨x, hx, rfl⟩
            have := hLb_le2 x (Multiset.mem_coe.mp hx); omega
          rw [hb_eq, e2_cons, e2_cons, e2_cons, e2_cons, h0]; simp
        have he2c : e2 c = v - 1 := by
          have h0 : e2 (Lc : Multiset ℕ) = 0 := by
            unfold e2; apply Multiset.sum_eq_zero; intro z hz
            rw [Multiset.mem_map] at hz; rcases hz with ⟨y, hy, rfl⟩
            have := hLc_le2 y (Multiset.mem_coe.mp hy); omega
          rw [hc_eq, e2_cons, e2_cons, h0]; clear * - hv3; omega
        clear * - he2b he2c hwv8 hw3 hv3 hsum_e2 hb1 hs1; omega
      · have hwv7_eq : w + v = 7 := by clear * - hwv7 hwv_le8 hwv8; omega
        by_cases hMb2 : maxSum Lb kt = 2 * kt
        · have hLb_le2 := list_all_le2_of_maxSum_eq_two_mul hLb_sort hLb_pos (by clear * - hkt0; omega) (by clear * - hkt_b; omega) hno1_t hMb2
          have he2b : e2 b = w - 2 := by
            have h0 : e2 (Lb : Multiset ℕ) = 0 := by
              unfold e2; apply Multiset.sum_eq_zero; intro z hz
              rw [Multiset.mem_map] at hz; rcases hz with ⟨x, hx, rfl⟩
              have := hLb_le2 x (Multiset.mem_coe.mp hx); omega
            rw [hb_eq, e2_cons, e2_cons, e2_cons, e2_cons, h0]; simp
          have hMc_le21 : maxSum Lc (kct - 1) ≤ 2 * (kct - 1) + 1 := by
            clear * - hMb2 hMbt_le hMct_le hwv7_eq hkt_a; omega
          by_cases hkct3 : 3 ≤ kct
          · exfalso
            have he2_Lc : e2 (Lc : Multiset ℕ) ≤ 1 := by
              have hpen2 : Lc[Lc.length - 2]'(by clear * - hkct3 hkct_le; omega) ≤ 2 := by
                by_contra hgt
                have hdrop_ge : 2 * (kct - 1) + 2 ≤ maxSum Lc (kct - 1) := by
                  have htail : ∀ (l : List ℕ) (_hlen : 2 ≤ l.length), (∀ y ∈ l, 2 ≤ y) →
                      3 ≤ l[l.length - 2]'(by omega) → 3 ≤ l[l.length - 1]'(by omega) →
                      2 * l.length + 2 ≤ l.sum := by
                    intro l; induction l with
                    | nil => intro h; simp at h
                    | cons u r ih =>
                      intro hlen hall h1 h2; cases r with
                      | nil => simp at hlen
                      | cons u2 r' =>
                        cases r' with
                        | nil => simp at h1 h2 ⊢; omega
                        | cons u3 r'' =>
                          have hu := hall u (List.mem_cons_self ..)
                          have hr := ih (by simp) (fun y hy => hall y (List.mem_cons_of_mem u hy))
                            (by simpa [List.length_cons] using h1) (by simpa [List.length_cons] using h2)
                          simp at hr ⊢; omega
                  have hlen_d : (Lc.drop (Lc.length - (kct - 1))).length = kct - 1 := by simp; clear * - hkct_le; omega
                  have hlast_ge3 : 3 ≤ Lc[Lc.length - 1]'(by clear * - hkct3 hkct_le; omega) := by
                    have := list_getElem_mono_of_pairwise hLc_sort (show Lc.length - 2 ≤ Lc.length - 1 by clear * - hkct3 hkct_le; omega) (by clear * - hkct3 hkct_le; omega)
                    clear * - this hgt; omega
                  have h1' : 3 ≤ (Lc.drop (Lc.length - (kct - 1)))[(Lc.drop (Lc.length - (kct - 1))).length - 2]'(by rw [hlen_d]; clear * - hkct3; omega) := by
                    rw [List.getElem_drop]; simp only [hlen_d]
                    have hi : Lc.length - (kct - 1) + (kct - 1 - 2) = Lc.length - 2 := by clear * - hkct3 hkct_le; omega
                    simp only [hi]; clear * - hgt; omega
                  have h2' : 3 ≤ (Lc.drop (Lc.length - (kct - 1)))[(Lc.drop (Lc.length - (kct - 1))).length - 1]'(by rw [hlen_d]; clear * - hkct3; omega) := by
                    rw [List.getElem_drop]; simp only [hlen_d]
                    have hi : Lc.length - (kct - 1) + (kct - 1 - 1) = Lc.length - 1 := by clear * - hkct3 hkct_le; omega
                    simp only [hi]; exact hlast_ge3
                  have := htail _ (by rw [hlen_d]; clear * - hkct3; omega) (fun y hy => hLc_ge2 y (List.mem_of_mem_drop hy)) h1' h2'
                  unfold maxSum; rwa [hlen_d] at this
                clear * - hdrop_ge hMc_le21; omega
              have hlast3 : Lc[Lc.length - 1]'(by clear * - hLc_pos; omega) ≤ 3 := by
                by_contra hgt
                have hdrop_ge : 2 * (kct - 1) + 2 ≤ maxSum Lc (kct - 1) := by
                  have htail : ∀ (l : List ℕ) (_hlen : 1 ≤ l.length), (∀ y ∈ l, 2 ≤ y) →
                      4 ≤ l[l.length - 1]'(by omega) → 2 * l.length + 2 ≤ l.sum := by
                    intro l; induction l with
                    | nil => intro h; simp at h
                    | cons u r ih =>
                      intro _ hall hlast; cases r with
                      | nil => simp at hlast ⊢; omega
                      | cons u2 r' =>
                        have hu := hall u (List.mem_cons_self ..)
                        have hr := ih (by simp) (fun y hy => hall y (List.mem_cons_of_mem u hy))
                          (by simpa [List.length_cons] using hlast)
                        simp at hr ⊢; omega
                  have hlen_d : (Lc.drop (Lc.length - (kct - 1))).length = kct - 1 := by simp; clear * - hkct_le; omega
                  have h2' : 4 ≤ (Lc.drop (Lc.length - (kct - 1)))[(Lc.drop (Lc.length - (kct - 1))).length - 1]'(by rw [hlen_d]; clear * - hkct3; omega) := by
                    rw [List.getElem_drop]; simp only [hlen_d]
                    have hi : Lc.length - (kct - 1) + (kct - 1 - 1) = Lc.length - 1 := by clear * - hkct3 hkct_le; omega
                    simp only [hi]; clear * - hgt; omega
                  have := htail _ (by rw [hlen_d]; clear * - hkct3; omega) (fun y hy => hLc_ge2 y (List.mem_of_mem_drop hy)) h2'
                  unfold maxSum; rwa [hlen_d] at this
                clear * - hdrop_ge hMc_le21; omega
              have hLc_s : Lc.sum ≤ 2 * Lc.length + 1 := by
                have hsp : Lc = Lc.take (Lc.length - 1) ++ [Lc[Lc.length - 1]'(by clear * - hLc_pos; omega)] := by
                  apply List.ext_getElem (by simp; clear * - hLc_pos; omega)
                  intro i hi1 hi2
                  by_cases hilt : i < Lc.length - 1
                  · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
                  · have hieq : i = Lc.length - 1 := by omega
                    rw [List.getElem_append_right (by simp; omega)]
                    simp [hieq]
                have htake2 : (Lc.take (Lc.length - 1)).sum ≤ 2 * (Lc.length - 1) := by
                  have h1 : ∀ l : List ℕ, (∀ y ∈ l, y ≤ 2) → l.sum ≤ 2 * l.length := by
                    intro l; induction l with
                    | nil => intro _; simp
                    | cons u r ih =>
                      intro h; simp only [List.sum_cons, List.length_cons]
                      have := h u (List.mem_cons_self ..); have := ih (fun y hy => h y (List.mem_cons_of_mem u hy)); omega
                  have := h1 (Lc.take (Lc.length - 1)) (fun y hy => by
                    rw [List.mem_iff_getElem] at hy; rcases hy with ⟨j, hj, rfl⟩
                    rw [List.getElem_take]
                    have := list_getElem_mono_of_pairwise hLc_sort (show j ≤ Lc.length - 2 by simp at hj; clear * - hj hkct3 hkct_le; omega) (by clear * - hkct3 hkct_le; omega)
                    clear * - this hpen2; omega)
                  rwa [List.length_take_of_le (Nat.sub_le _ _)] at this
                conv_lhs => rw [hsp]
                rw [List.sum_append, List.sum_singleton]; clear * - htake2 hlast3 hLc_pos; omega
              have he := e2_add_two_card (m := (Lc : Multiset ℕ)) (fun y hy => by have := hLc_ge2 y (Multiset.mem_coe.mp hy); omega)
              have h10 : (Lc : Multiset ℕ).count 1 = 0 := Multiset.count_eq_zero.mpr (fun hm => by have := hLc_ge2 1 (Multiset.mem_coe.mp hm); omega)
              simp only [Multiset.coe_card, Multiset.sum_coe, h10] at he; clear * - he hLc_s; omega
            have he2c : e2 c = (v - 2) + 1 + e2 (Lc : Multiset ℕ) := by rw [hc_eq, e2_cons, e2_cons]; clear * - hv3; omega
            clear * - he2_Lc he2b he2c hwv7_eq hw3 hv3 hsum_e2 hb1 hs1; omega
          · have hkct2 : kct = 2 := by clear * - hkct1 hkct1_ge hkct3; omega
            have hLc_le3 : ∀ y ∈ Lc, y ≤ 3 := by
              have hlast3 : Lc[Lc.length - 1]'(by clear * - hLc_pos; omega) ≤ 3 := by
                have hM1 : maxSum Lc 1 = Lc[Lc.length - 1]'(by clear * - hLc_pos; omega) := by
                  unfold maxSum
                  have h1 : Lc.drop (Lc.length - 1) = [Lc[Lc.length - 1]'(by clear * - hLc_pos; omega)] := by
                    apply List.ext_getElem (by simp; clear * - hLc_pos; omega); intro i hi1 hi2
                    have hi0 : i = 0 := by simp at hi2; omega
                    subst hi0; simp
                  rw [h1]; simp
                rw [show kct - 1 = 1 by clear * - hkct2; omega, hM1] at hMc_le21; exact hMc_le21
              intro y hy; rw [List.mem_iff_getElem] at hy; rcases hy with ⟨i, hi, rfl⟩
              have := list_getElem_mono_of_pairwise hLc_sort (show i ≤ Lc.length - 1 by omega) (by clear * - hLc_pos; omega)
              clear * - hlast3 this; omega
            have h2bc : 2 * b.card = d + b.count 1 - (w - 2) := by
              have := e2_add_two_card hb_pos; clear * - this hb_sum he2b; omega
            by_cases hw4_c : w = 4
            · exfalso
              have hv3_c : v = 3 := by clear * - hwv7_eq hw4_c; omega
              have hLc_c3 : Lc.length = e2 (Lc : Multiset ℕ) := by
                have he2c : e2 c = 2 + e2 (Lc : Multiset ℕ) := by rw [hc_eq, hv3_c, e2_cons, e2_cons]; omega
                have hle : e2 (Lc : Multiset ℕ) ≤ Lc.length := by
                  have h1 := e2_eq_count3 (m := (Lc : Multiset ℕ)) (fun y hy => hLc_le3 y (Multiset.mem_coe.mp hy))
                  rw [h1, Multiset.coe_count]; exact List.count_le_length
                clear * - he2c he2b hsum_e2 hle h2bc hcard hd hqt hq4 hs1 hb1 hw4_c hv3_c hLc_len hMbt_le hMb2 hkct2 hkt_a; omega
              have hall3 : ∀ y ∈ Lc, y = 3 := by
                have h1 := e2_eq_count3 (m := (Lc : Multiset ℕ)) (fun y hy => hLc_le3 y (Multiset.mem_coe.mp hy))
                rw [Multiset.coe_count] at h1
                have hcnt3 : Lc.count 3 = Lc.length := by clear * - h1 hLc_c3; omega
                intro y hy; by_contra hne
                rcases list_perm_cons_of_mem hy with ⟨Lt, hLt⟩
                have hc1 := hLt.count_eq 3; have hl1 := hLt.length_eq
                have hle_t : Lt.count 3 ≤ Lt.length := List.count_le_length
                rw [List.count_cons_of_ne (by clear * - hne; omega)] at hc1; simp at hl1; omega
              exact hc_all3 ⟨hv3_c, hall3⟩
            · have hw3_c : w = 3 := by clear * - hw3 hv3 hwv7_eq hw4_c; omega
              have hv4_c : v = 4 := by clear * - hwv7_eq hw3_c; omega
              have hLc_c3 : Lc.length = e2 (Lc : Multiset ℕ) := by
                have he2c0 : e2 c = 3 + e2 (Lc : Multiset ℕ) := by rw [hc_eq, hv4_c, e2_cons, e2_cons]; omega
                have hle : e2 (Lc : Multiset ℕ) ≤ Lc.length := by
                  have h1 := e2_eq_count3 (m := (Lc : Multiset ℕ)) (fun y hy => hLc_le3 y (Multiset.mem_coe.mp hy))
                  rw [h1, Multiset.coe_count]; exact List.count_le_length
                clear * - he2c0 he2b hsum_e2 hle h2bc hcard hd hqt hq4 hs1 hb1 hw3_c hv4_c hLc_len hMbt_le hMb2 hkct2 hkt_a; omega
              have hall3 : ∀ y ∈ Lc, y = 3 := by
                have h1 := e2_eq_count3 (m := (Lc : Multiset ℕ)) (fun y hy => hLc_le3 y (Multiset.mem_coe.mp hy))
                rw [Multiset.coe_count] at h1
                have hcnt3 : Lc.count 3 = Lc.length := by clear * - h1 hLc_c3; omega
                intro y hy; by_contra hne
                rcases list_perm_cons_of_mem hy with ⟨Lt, hLt⟩
                have hc1 := hLt.count_eq 3; have hl1 := hLt.length_eq
                have hle_t : Lt.count 3 ≤ Lt.length := List.count_le_length
                rw [List.count_cons_of_ne (by clear * - hne; omega)] at hc1; simp at hl1; omega
              have hLc_rep : Lc = List.replicate Lc.length 3 := List.eq_replicate_iff.mpr ⟨rfl, hall3⟩
              have hLc_s3 : Lc.sum = 3 * Lc.length := by rw [sum_replicate_eq hLc_rep, mul_comm]
              have hM1_3 : maxSum Lc 1 = 3 := by rw [maxSum_replicate_eq hLc_rep (by clear * - hLc_pos; omega), one_mul]
              have he2c : e2 c = 3 + Lc.length := by rw [hc_eq, hv4_c, e2_cons, e2_cons, ← hLc_c3]; omega
              rw [show kct - 1 = 1 by clear * - hkct2; omega, hM1_3, hv4_c] at hMct_le
              have ht7 : t = 7 := by clear * - hMct_le hMbt_le hMb2 hw3_c hkct2 hkt_a; omega
              have hs1_eq : s = 1 := by
                clear * - ht7 hqt hq4 hs1 hd hcard he2b he2c hsum_e2 hb1 hLc_len hLc_sum hLc_s3 hw3_c hv4_c; omega
              have hq6 : q = 6 := by
                clear * - ht7 hs1_eq hqt hq4 hd hcard he2b he2c hsum_e2 hb1 hLc_len hLc_sum hLc_s3 hw3_c hv4_c; omega
              have hLc_333 : Lc = List.replicate 3 3 :=
                List.eq_replicate_iff.mpr ⟨by clear * - hLc_s3 hLc_sum hv4_c hd ht7 hq6 hs1_eq; omega, hall3⟩
              have hLb_2s : ∀ x ∈ Lb, x = 2 := by
                have hLb_sum_eq : Lb.sum = 2 * Lb.length := by
                  clear * - hLb_sum hLb_len hLc_len hLc_s3 hLc_sum hw3_c hv4_c hcard hd ht7 hq6 hs1_eq; omega
                intro x hx; by_contra hne
                have hx1 : x = 1 := by have hm1 := hLb_pos x hx; have hm2 := hLb_le2 x hx; clear * - hne hm1 hm2; omega
                rcases list_perm_cons_of_mem hx with ⟨Lt, hLt⟩
                have hs_l := hLt.sum_eq; have hl_l := hLt.length_eq
                have h1 : ∀ l : List ℕ, (∀ u ∈ l, u ≤ 2) → l.sum ≤ 2 * l.length := by
                  intro l; induction l with
                  | nil => intro _; simp
                  | cons u r ih =>
                    intro h; simp only [List.sum_cons, List.length_cons]
                    have := h u (List.mem_cons_self ..); have := ih (fun z hz => h z (List.mem_cons_of_mem u hz)); omega
                have ht := h1 Lt (fun z hz => hLb_le2 z (hLt.mem_iff.mpr (List.mem_cons_of_mem x hz)))
                simp [hx1] at hs_l hl_l; clear * - hs_l hl_l ht hLb_sum_eq; omega
              have hLb_22222 : Lb = List.replicate 5 2 :=
                List.eq_replicate_iff.mpr ⟨by clear * - hLb_len hLc_len hLc_s3 hLc_sum hv4_c hcard hd ht7 hq6 hs1_eq; omega, hLb_2s⟩
              exact realizable_res2_C1_s0 (f_a := t) (f_b := q) (kb := 3) (kc := 1)
                hd (by clear * - ht7; omega) (by clear * - hq6; omega) hs1 hw3 hv3 hcard hb_sum hc_sum hb_pos hc_ge2
                hb_eq hc_eq (by clear * - ht7; omega)
                ({3} : Multiset ℕ) (3 ::ₘ ({3} : Multiset ℕ))
                (2 ::ₘ 2 ::ₘ ({2} : Multiset ℕ)) (2 ::ₘ ({2} : Multiset ℕ))
                (by rw [hLc_333]; decide) (by decide) (by simp [hv4_c, ht7])
                (by rw [hLb_22222]; decide) (by decide) (by simp [ht7, hw3_c]) (by simp [ht7])
        · have hMc2' : maxSum Lc (kct - 1) = 2 * (kct - 1) := by
            clear * - hMb2 hMbt_le hMct_le h2kt hMc2 hwv7_eq hkt_a; omega
          have hMb21 : maxSum Lb kt = 2 * kt + 1 := by
            clear * - hMb2 hMbt_le hMct_le h2kt hMc2 hwv7_eq hkt_a; omega
          exact res2_C1_helly_D1t_Mc2 hq4 hqt hs1 hd hw3 hv3 hwv7_eq hw_max hb_pos hc_ge2
            hb_sum hc_sum hb1 hcard hLb_sort hLc_sort hLb_le hLb_pos hLc_ge2 hLb_len hLc_len
            hb_eq hc_eq hc33_2 (by clear * - hkt0; omega) (by clear * - hkct1 hkct1_ge; omega)
            hkct_le hkt_b hkt_a hMbt_le hMct_le hno1_t hMc2' hMb21

/-- Helper for `res2_C1_helly_D2t_qD1`: solves the `1 ≤ kq` case. -/
private lemma res2_C1_helly_D2t_qD1_kqpos {d q t s w v kt kq : ℕ} {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s) (hd : d = t + q + 2 + s)
    (hw3 : 3 ≤ w) (hv4_ge : 4 ≤ v) (hwv7 : 7 ≤ w + v)
    (hb_pos : ∀ x ∈ b, 0 < x) (hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hrb2 : 2 ≤ (b.filter (2 ≤ ·)).card)
    (hab_c : s + 3 ≤ b.card) (hac_c : s + 3 ≤ c.card)
    (hcard : b.card + c.card = t + q + 1)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLb_pos : ∀ x ∈ Lb, 1 ≤ x)
    (hLc_le : ∀ y ∈ Lc, y ≤ v) (hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y) (hLc_tight : ∀ y ∈ Lc, v - 1 ≤ y)
    (hLc_ge3 : ∀ y ∈ Lc, 3 ≤ y)
    (hLb_len : Lb.length + 4 = b.card) (hLc_len : Lc.length + 2 = c.card)
    (hLb_sum : Lb.sum + w + 3 = d) (hLc_sum : Lc.sum + v + 3 = d)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (hkt_lo : max 0 ((t - 3) - Lc.length) ≤ kt) (hkt_hi : kt < min Lb.length (t - 3))
    (hkcq_le : q - 3 - kq ≤ Lc.length) (hkq_b : kq < Lb.length) (hkq_a : kq < q - 3) (hkq0 : kq ≠ 0)
    (hPt1 : t + 1 ≤ maxSum Lb kt + w) (hQt1 : minSum Lb (kt + 1) + 1 ≤ t + s)
    (ht_cr :
      (t + s ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ t) ∨
      (t + s ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ minSum Lb (kt + 1)) ∨
      (maxSum Lb kt + w ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ t) ∨
      (maxSum Lb kt + w ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ minSum Lb (kt + 1)))
    (hMbq_le : maxSum Lb kq + w ≤ q) (hMcq_le : maxSum Lc (q - 3 - kq - 1) + v ≤ q)
    (h2kq : 2 * kq ≤ maxSum Lb kq) (hno1_q : Lb.length - kq < minSum Lb (Lb.length - kq))
    (hMcq_ge3 : 3 * (q - 3 - kq - 1) ≤ maxSum Lc (q - 3 - kq - 1))
    (hkcq_le2 : q - 3 - kq + w + v ≤ 9)
    (hs0_t_of_gap : maxGapOk (w - 2) Lb →
      maxSum Lc (t - 3 - kt - 1) + v = t → minSum Lb (kt + 1) + 1 ≤ t →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z)
    (hs1_t_face : s = 1 →
      (maxSum Lc (t - 3 - kt - 1) + v = t ∧ minSum Lb (kt + 1) + 1 ≤ t) ∨
      ((∀ y ∈ Lc, y = v) ∧ t = (t - 3 - kt) * v + 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set kcq := q - 3 - kq
  have hLc_pos : 0 < Lc.length := by clear * - hkq_a hkcq_le; omega
  have hLb_pos_len : 0 < Lb.length := by clear * - hkq_b; omega
  have hgap : maxGapOk (w - 2) Lb := by
    rcases maxGapOk_w_sub2_or_1w hLb_sort hw3 hLb_pos hLb_le with hg | h1w
    · exact hg
    · exfalso
      have hLb_ge2_ex : ∃ x ∈ Lb, 2 ≤ x := by
        have h1 := card_filter_ge2_add_count1 hb_pos
        have hcnt : b.count 1 = 3 + Lb.count 1 := by
          have := congrArg (Multiset.count 1) hb_eq
          simp only [Multiset.count_cons_of_ne (by clear * - hw3; omega : 1 ≠ w), Multiset.count_cons_self,
            Multiset.coe_count] at this; clear * - this; omega
        by_contra hno; push Not at hno
        have hall1 : ∀ x ∈ Lb, x = 1 := fun x hx => by
          have ha := hLb_pos x hx; have hb' := hno x hx; clear * - ha hb'; omega
        have hcnt_all : Lb.count 1 = Lb.length := count_eq_length_of_all hall1
        clear * - h1 hcnt hcnt_all hrb2 hLb_len; omega
      rcases hLb_ge2_ex with ⟨xw, hxw_in, hxw2⟩
      have hxw_w : xw = w := (h1w xw hxw_in).elim (fun h => by clear * - h hxw2; omega) id
      have hlast_w : Lb[Lb.length - 1]'(by clear * - hLb_pos_len; omega) = w := by
        rw [List.mem_iff_getElem] at hxw_in; rcases hxw_in with ⟨i, hi, rfl⟩
        have hm1 := list_getElem_mono_of_pairwise hLb_sort (show i ≤ Lb.length - 1 by omega) (by clear * - hLb_pos_len; omega)
        have hm2 := hLb_le (Lb[Lb.length - 1]'(by clear * - hLb_pos_len; omega)) (List.getElem_mem (by clear * - hLb_pos_len; omega))
        clear * - hm1 hm2 hxw_w; omega
      have hMbq_ge_w : w ≤ maxSum Lb kq := by
        have hmem : w ∈ Lb.drop (Lb.length - kq) := by
          rw [← hlast_w, List.mem_iff_getElem]
          refine ⟨kq - 1, by simp; clear * - hkq0 hkq_b; omega, ?_⟩
          rw [List.getElem_drop]; congr 1; clear * - hkq0 hkq_b; omega
        exact List.le_sum_of_mem hmem
      by_cases hkcq1 : kcq = 1
      · clear * - hkcq1 hMbq_le hMbq_ge_w h2kq hkq_a hw3 hkq0; omega
      · have hkcq2 : kcq = 2 := by clear * - hkcq1 hkcq_le2 hwv7 hkq_a; omega
        have hMbq_eq : maxSum Lb kq = 2 * kq := by
          clear * - hkq0 hkcq2 hMbq_le hMcq_le h2kq hMcq_ge3 hw3 hv4_ge hkq_a; omega
        have hLb_le2 := list_all_le2_of_maxSum_eq_two_mul hLb_sort hLb_pos (by clear * - hkq0; omega)
          (by clear * - hkq_b; omega) hno1_q hMbq_eq
        have hx2 := hLb_le2 xw hxw_in; clear * - hx2 hxw_w hw3; omega
  by_cases hs1_eq : s = 1
  · rcases hs1_t_face hs1_eq with ⟨hMct, hmbt⟩ | ⟨hall_v, ht_mod1⟩
    · exact hs0_t_of_gap hgap hMct hmbt
    · exfalso
      have hLc_rep : Lc = List.replicate Lc.length v := List.eq_replicate_iff.mpr ⟨rfl, hall_v⟩
      have hLc_s : Lc.sum = Lc.length * v := sum_replicate_eq hLc_rep
      by_cases hkcq1 : kcq = 1
      · have hq5 : q = 5 := by clear * - hkcq1 hMbq_le h2kq hw3 hkq0 hkq_a; omega
        have hv_le5 : v ≤ 5 := by clear * - hq5 hMcq_le; omega
        have hsum_v : (t - 3 - kt) * v + 6 = (Lc.length + 1) * v := by
          rw [add_mul, one_mul]; clear * - hLc_s hLc_sum hq5 hs1_eq hd ht_mod1; omega
        have hdvd6 : v ∣ 6 :=
          (Nat.dvd_add_right (dvd_mul_left v _)).mp (hsum_v ▸ dvd_mul_left v (Lc.length + 1))
        by_cases hv4' : v = 4
        · rw [hv4'] at hdvd6; exact absurd hdvd6 (by decide)
        · have hv5 : v = 5 := by clear * - hv4_ge hv_le5 hv4'; omega
          rw [hv5] at hdvd6; exact absurd hdvd6 (by decide)
      · have hkcq2 : kcq = 2 := by clear * - hkcq1 hkcq_le2 hwv7 hkq_a; omega
        have hM1 : maxSum Lc 1 = v := by rw [maxSum_replicate_eq hLc_rep (by clear * - hLc_pos; omega), one_mul]
        rw [show kcq - 1 = 1 by clear * - hkcq2; omega, hM1] at hMcq_le
        clear * - hMcq_le hMbq_le h2kq hw3 hv4_ge hkcq2 hkq_a; omega
  · have hs2 : 2 ≤ s := by clear * - hs1 hs1_eq; omega
    rcases res2_tight_s2_face (by clear * - hq4 hqt; omega) hq4 hs2 hd hw3 hv4_ge hwv7
      (fun h => by clear * - h hkq0 hkq_a; omega) hcard hab_c hac_c
      hb_sum hc_sum hb_pos hc_ge2 hLb_sort hLc_sort hLb_le hLc_le hLc_tight hb_eq hc_eq
      hkt_lo hkt_hi hPt1 hQt1 ht_cr with ⟨hMct, hmbt⟩ | ⟨hw3_eq, hv4_eq, _, ht_mod⟩ | ⟨_, _, hlt⟩
    · exact hs0_t_of_gap hgap hMct hmbt
    · exfalso
      rcases ht_mod with ⟨hLb2, hLc3, ht5⟩ | ⟨hLb2, hLc_c3, ht3⟩
      · have hLb_s : Lb.sum = 2 * Lb.length := by
          rw [sum_replicate_eq (List.eq_replicate_iff.mpr ⟨rfl, hLb2⟩), mul_comm]
        have hLc_s : Lc.sum = 3 * Lc.length := by
          rw [sum_replicate_eq (List.eq_replicate_iff.mpr ⟨rfl, hLc3⟩), mul_comm]
        by_cases hkcq1 : kcq = 1
        · clear * - hkcq1 hMbq_le h2kq hw3_eq hkq0 hkq_a hLb_s hLc_s hLb_sum hLc_sum hLb_len hLc_len hcard hd hv4_eq ht5; omega
        · have hkcq2 : kcq = 2 := by clear * - hkcq1 hkcq_le2 hwv7 hkq_a; omega
          clear * - hkcq2 hMbq_le hMcq_le h2kq hMcq_ge3 hw3_eq hv4_eq hkq0 hkq_a hLb_s hLc_s hLb_sum hLc_sum hLb_len hLc_len hcard hd ht5; omega
      · have hLb_s : Lb.sum = 2 * Lb.length := by
          rw [sum_replicate_eq (List.eq_replicate_iff.mpr ⟨rfl, hLb2⟩), mul_comm]
        have hLc_s : Lc.sum = 4 * Lc.length - 1 := by
          have h1 := multiset_card_sum_234 (m := (Lc : Multiset ℕ))
            (fun y hy => hLc_ge2 y (Multiset.mem_coe.mp hy))
            (fun y hy => by have := hLc_le y (Multiset.mem_coe.mp hy); clear * - this hv4_eq; omega)
          have h20 : (Lc : Multiset ℕ).count 2 = 0 := Multiset.count_eq_zero.mpr (fun hm => by
            have := hLc_ge3 2 (Multiset.mem_coe.mp hm); omega)
          simp only [Multiset.coe_card, Multiset.sum_coe, Multiset.coe_count, h20] at h1
          clear * - h1 hLc_c3 hLc_pos; omega
        by_cases hkcq1 : kcq = 1
        · clear * - hkcq1 hMbq_le h2kq hw3_eq hkq0 hkq_a hLb_s hLc_s hLb_sum hLc_sum hLb_len hLc_len hcard hd hv4_eq ht3; omega
        · have hkcq2 : kcq = 2 := by clear * - hkcq1 hkcq_le2 hwv7 hkq_a; omega
          have hlast4 : Lc[Lc.length - 1]'(by clear * - hLc_pos; omega) = 4 := by
            by_contra hne
            have hle3 : Lc[Lc.length - 1]'(by clear * - hLc_pos; omega) ≤ 3 := by
              have := hLc_le (Lc[Lc.length - 1]'(by clear * - hLc_pos; omega)) (List.getElem_mem (by clear * - hLc_pos; omega))
              clear * - this hne hv4_eq; omega
            have hall3 : ∀ y ∈ Lc, y = 3 := fun y hy => by
              rw [List.mem_iff_getElem] at hy; rcases hy with ⟨i, hi, rfl⟩
              have hm1 := list_getElem_mono_of_pairwise hLc_sort (show i ≤ Lc.length - 1 by omega) (by clear * - hLc_pos; omega)
              have hm2 := hLc_ge3 _ (List.getElem_mem hi); clear * - hm1 hm2 hle3; omega
            have hc3_all : Lc.count 3 = Lc.length := count_eq_length_of_all hall3
            clear * - hc3_all hLc_c3 hLc_len hac_c hs2; omega
          have hM1 : maxSum Lc 1 = 4 := by
            unfold maxSum
            have h1 : Lc.drop (Lc.length - 1) = [Lc[Lc.length - 1]'(by clear * - hLc_pos; omega)] := by
              apply List.ext_getElem (by simp; clear * - hLc_pos; omega); intro i hi1 hi2
              have hi0 : i = 0 := by simp at hi2; omega
              subst hi0; simp
            rw [h1, List.sum_singleton, hlast4]
          rw [show kcq - 1 = 1 by clear * - hkcq2; omega, hM1] at hMcq_le
          clear * - hMcq_le hMbq_le h2kq hw3_eq hv4_eq hkcq2 hkq_a; omega
    · clear * - hlt hqt; omega

/-- Helper for `realizable_res2_C1_helly`: solves `D2 at t (4 ≤ v)` combined with `D1 at q`. -/
private lemma res2_C1_helly_D2t_qD1 {d q t s w v kt kq : ℕ} {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s) (hd : d = t + q + 2 + s)
    (hw3 : 3 ≤ w) (_hv3 : 3 ≤ v) (hv4_ge : 4 ≤ v) (hwv7 : 7 ≤ w + v)
    (hw_max : ∀ x ∈ b, x ≤ w) (hv_max : ∀ y ∈ c, y ≤ v)
    (hb_pos : ∀ x ∈ b, 0 < x) (hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (_hb1 : 3 ≤ b.count 1) (hrb2 : 2 ≤ (b.filter (2 ≤ ·)).card)
    (hab_c : s + 3 ≤ b.card) (hac_c : s + 3 ≤ c.card)
    (hcard : b.card + c.card = t + q + 1)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLc_tight : ∀ y ∈ Lc, v - 1 ≤ y)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (hkt_lo : max 0 ((t - 3) - Lc.length) ≤ kt) (hkt_hi : kt < min Lb.length (t - 3))
    (hkq_lo : max 0 ((q - 3) - Lc.length) ≤ kq) (hkq_hi : kq < min Lb.length (q - 3))
    (hPt1 : t + 1 ≤ maxSum Lb kt + w) (hQt1 : minSum Lb (kt + 1) + 1 ≤ t + s)
    (ht_cr :
      (t + s ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ t) ∨
      (t + s ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ minSum Lb (kt + 1)) ∨
      (maxSum Lb kt + w ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ t) ∨
      (maxSum Lb kt + w ≤ minSum Lc (t - 3 - kt) + 2 ∧ maxSum Lc (t - 3 - kt - 1) + v ≤ minSum Lb (kt + 1)))
    (hMbq_le : maxSum Lb kq + w ≤ q) (hMcq_le : maxSum Lc (q - 3 - kq - 1) + v ≤ q)
    (h2kq : 2 * kq ≤ maxSum Lb kq) (hno1_q : Lb.length - kq < minSum Lb (Lb.length - kq)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLb_le : ∀ x ∈ Lb, x ≤ w := fun x hx =>
    hw_max x (hb_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)))))
  have hLb_pos : ∀ x ∈ Lb, 1 ≤ x := fun x hx =>
    hb_pos x (hb_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)))))
  have hLc_le : ∀ y ∈ Lc, y ≤ v := fun y hy =>
    hv_max y (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)))
  have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
    hc_ge2 y (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)))
  have hLb_len : Lb.length + 4 = b.card := by have := congrArg Multiset.card hb_eq; simp at this; omega
  have hLc_len : Lc.length + 2 = c.card := by have := congrArg Multiset.card hc_eq; simp at this; omega
  have hLb_sum : Lb.sum + w + 3 = d := by have := congrArg Multiset.sum hb_eq; simp at this; omega
  have hLc_sum : Lc.sum + v + 3 = d := by have := congrArg Multiset.sum hc_eq; simp at this; omega
  have hcoe_rep : ∀ m u : ℕ, ((List.replicate m u : List ℕ) : Multiset ℕ) = Multiset.replicate m u := by
    intro m u; induction m with
    | zero => rfl
    | succ m ih => simp only [List.replicate_succ, multiset_coe_cons_eq, Multiset.replicate_succ, ih]
  have hkct_le : t - 3 - kt ≤ Lc.length := by clear * - hkt_lo; omega
  have hkt_b : kt < Lb.length := by clear * - hkt_hi; omega
  have hkt_a : kt < t - 3 := by clear * - hkt_hi; omega
  have hkcq_le : q - 3 - kq ≤ Lc.length := by clear * - hkq_lo; omega
  have hkq_b : kq < Lb.length := by clear * - hkq_hi; omega
  have hkq_a : kq < q - 3 := by clear * - hkq_hi; omega
  set kcq := q - 3 - kq
  have hLc_pos : 0 < Lc.length := by clear * - hkt_a hkct_le; omega
  have hLb_pos_len : 0 < Lb.length := by clear * - hkt_b; omega
  have hLc_ge3 : ∀ y ∈ Lc, 3 ≤ y := fun y hy => by have := hLc_tight y hy; clear * - this hv4_ge; omega
  have hMcq_ge3 : 3 * (kcq - 1) ≤ maxSum Lc (kcq - 1) := by
    have h1 : ∀ l : List ℕ, (∀ y ∈ l, 3 ≤ y) → 3 * l.length ≤ l.sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons u r ih =>
        intro h; simp only [List.sum_cons, List.length_cons]
        have := h u (List.mem_cons_self ..); have := ih (fun y hy => h y (List.mem_cons_of_mem u hy)); omega
    have hdrop := h1 (Lc.drop (Lc.length - (kcq - 1))) (fun y hy => hLc_ge3 y (List.mem_of_mem_drop hy))
    unfold maxSum; rwa [List.length_drop, show Lc.length - (Lc.length - (kcq - 1)) = kcq - 1 by clear * - hkcq_le; omega] at hdrop
  have hkcq_le2 : kcq + w + v ≤ 9 := by clear * - hMbq_le hMcq_le h2kq hMcq_ge3 hkq_a; omega
  have hs0_t_of_gap : maxGapOk (w - 2) Lb →
      maxSum Lc (t - 3 - kt - 1) + v = t → minSum Lb (kt + 1) + 1 ≤ t →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro hgap hMct hmbt
    exact res2_tight_try_s0_exact (by clear * - hq4 hqt; omega) hq4 hs1 hd hw3 hv4_ge hcard hb_sum hc_sum hb_pos hc_ge2
      hb_eq hc_eq hkt_lo hkt_hi hMct
      (res2_tight_sb_of_gap hw3 hLb_sort hLb_pos hgap hkt_b hPt1 hmbt)
  have hs1_t_face : s = 1 →
      (maxSum Lc (t - 3 - kt - 1) + v = t ∧ minSum Lb (kt + 1) + 1 ≤ t) ∨
      ((∀ y ∈ Lc, y = v) ∧ t = (t - 3 - kt) * v + 1) := by
    intro hs1_eq
    have hQt_le : minSum Lb (kt + 1) ≤ t := by clear * - hQt1 hs1_eq; omega
    have hQ2t : maxSum Lc (t - 3 - kt - 1) + v ≤ t := by
      rcases ht_cr with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> clear * - h hQt_le <;> omega
    have hP23t : t + 1 ≤ minSum Lc (t - 3 - kt) + 2 ∨ maxSum Lb kt + w ≤ minSum Lc (t - 3 - kt) + 2 := by
      rcases ht_cr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl (by clear * - h hs1_eq; omega)
      · exact Or.inl (by clear * - h hs1_eq; omega)
      · exact Or.inr h
      · exact Or.inr h
    exact res2_tight_s1_check_face (by clear * - hq4 hqt; omega) hq4 (by clear * - hd hs1_eq; omega) hw3 hv4_ge
      hcard hb_sum hc_sum hb_pos hLb_sort hLc_sort hLc_le hLc_tight hb_eq hc_eq hkt_lo hkt_hi hPt1 hQt_le hP23t hQ2t
  by_cases hkq0 : kq = 0
  · have hq4_eq : q = 4 := by clear * - hq4 hkq0 hkcq_le2 hwv7 hkq_a hMcq_le hMcq_ge3 hv4_ge; omega
    have hv4_eq : v = 4 := by clear * - hv4_ge hMcq_le hq4_eq; omega
    by_cases hw4_eq : w = 4
    · let Lc_E1 : List ℕ := 3 :: Lc
      have hLc_E1_sort : Lc_E1.Pairwise (· ≤ ·) :=
        List.pairwise_cons.mpr ⟨fun y hy => hLc_ge3 y hy, hLc_sort⟩
      have hLc_E1_le : ∀ y ∈ Lc_E1, y ≤ 4 := fun y hy => by
        rcases List.mem_cons.mp hy with rfl | h; · omega
        · have := hLc_le y h; clear * - this hv4_eq; omega
      have hLb0_le3 : Lb[0]'hLb_pos_len ≤ 3 := by
        by_contra hgt
        have hall4 : ∀ x ∈ Lb, x = 4 := fun x hx => by
          rw [List.mem_iff_getElem] at hx; rcases hx with ⟨i, hi, rfl⟩
          have hm1 := list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le i) hi
          have hm2 := hLb_le _ (List.getElem_mem hi); clear * - hgt hw4_eq hm1 hm2; omega
        have hLb_s4 : Lb.sum = 4 * Lb.length := by
          rw [sum_replicate_eq (List.eq_replicate_iff.mpr ⟨rfl, hall4⟩), mul_comm]
        have hLc_s3 : 3 * Lc.length ≤ Lc.sum := by
          have h1 : ∀ l : List ℕ, (∀ y ∈ l, 3 ≤ y) → 3 * l.length ≤ l.sum := by
            intro l; induction l with
            | nil => intro _; simp
            | cons u r ih =>
              intro h; simp only [List.sum_cons, List.length_cons]
              have := h u (List.mem_cons_self ..); have := ih (fun y hy => h y (List.mem_cons_of_mem u hy)); omega
          exact h1 Lc hLc_ge3
        clear * - hLb_s4 hLc_s3 hLb_sum hLc_sum hLb_len hLc_len hcard hd hw4_eq hv4_eq hs1 hab_c hac_c; omega
      have hmb1 : minSum Lb 1 = Lb[0]'hLb_pos_len := by
        have h1 : Lb.take 1 = [Lb[0]'hLb_pos_len] := by
          cases Lb with
          | nil => exact absurd hLb_pos_len (by simp)
          | cons u r => simp
        unfold minSum; rw [h1, List.sum_singleton]
      have hMb1 : 1 ≤ maxSum Lb 1 := by
        unfold maxSum
        have h1 : Lb.drop (Lb.length - 1) = [Lb[Lb.length - 1]'(by clear * - hLb_pos_len; omega)] := by
          apply List.ext_getElem (by simp; clear * - hLb_pos_len; omega); intro i hi1 hi2
          have hi0 : i = 0 := by simp at hi2; omega
          subst hi0; simp
        rw [h1, List.sum_singleton]; exact hLb_pos (Lb[Lb.length - 1]'(by clear * - hLb_pos_len; omega)) (List.getElem_mem (by clear * - hLb_pos_len; omega))
      have hmc1 : minSum Lc_E1 1 = 3 := by unfold minSum; simp [Lc_E1]
      have hMc1 : 3 ≤ maxSum Lc_E1 1 := by
        unfold maxSum
        have h1 : Lc_E1.drop (Lc_E1.length - 1) = [Lc_E1[Lc_E1.length - 1]'(by simp [Lc_E1])] := by
          apply List.ext_getElem (by simp [Lc_E1]); intro i hi1 hi2
          have hi0 : i = 0 := by simp at hi2; omega
          subst hi0; simp [Lc_E1]
        rw [h1, List.sum_singleton]
        have hmem : Lc_E1[Lc_E1.length - 1]'(by simp [Lc_E1]) ∈ Lc_E1 := List.getElem_mem _
        rcases List.mem_cons.mp hmem with h3 | h
        · omega
        · exact hLc_ge3 _ h
      have hsol := realizable_E1_of_6ineq (f_a := q) (f_b := t) (w := 4) (v := 4) (kb := 1) (kc := 1)
        (Lb := Lb) (Lc := Lc_E1)
        (by clear * - hd; omega) (by clear * - hq4; omega) (by clear * - hq4 hqt; omega) hs1 (by decide) le_rfl (by decide)
        (by clear * - hcard; omega) hb_sum hc_sum hb_pos hc_ge2 hLb_sort hLc_E1_sort
        (fun x hx => by have := hLb_le x hx; clear * - this hw4_eq; omega) hLc_E1_le
        (by rw [hw4_eq] at hb_eq; exact hb_eq)
        (by rw [hc_eq, hv4_eq]; exact congrArg (4 ::ₘ ·) (multiset_coe_cons_eq 3 Lc).symm)
        (by clear * - hLb_pos_len; omega) (by simp [Lc_E1]) (by clear * - hq4_eq; omega)
        (by clear * - hMb1 hq4_eq; omega) (by clear * - hmc1 hq4_eq hs1; omega)
        (by clear * - hmc1 hMb1; omega) (by clear * - hmb1 hLb0_le3 hq4_eq hs1; omega)
        (by clear * - hMc1 hq4_eq; omega) (by clear * - hmb1 hLb0_le3 hMc1; omega)
      rcases hsol with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      refine ⟨x, y, z, ?_, hfy, hfz, hxyz, htr⟩
      rw [hfx]; simp only [← Multiset.singleton_add]; abel
    · have hw3_eq : w = 3 := by clear * - hw3 hw4_eq hkq0 hkcq_le2 hq4_eq hv4_eq; omega
      by_cases h4in : 4 ∈ Lc
      · by_cases h3in : 3 ∈ Lb
        · rcases list_perm_cons_of_mem h3in with ⟨Lb_r, hLb_p⟩
          rcases list_perm_cons_of_mem h4in with ⟨Lc_r, hLc_p⟩
          have hsol := realizable_w1eq1_y4 (f_a := q) (f_b := t) (w := 3) (v := 4) (y_lift := 4)
            (kb := 1) (kc := 0) (Lb := Lb) (Lc := 3 :: Lc_r)
            (by clear * - hd; omega) hq4 (by clear * - hq4 hqt; omega) hs1 le_rfl le_rfl le_rfl
            (by clear * - hcard; omega) hb_sum hc_sum hb_pos hc_ge2
            (by rw [hw3_eq] at hb_eq; exact hb_eq)
            (by
              rw [hv4_eq] at hc_eq
              have hLc_m : (Lc : Multiset ℕ) = 4 ::ₘ (Lc_r : Multiset ℕ) := by
                rw [← multiset_coe_cons_eq]; exact Multiset.coe_eq_coe.mpr hLc_p
              rw [hc_eq, hLc_m, multiset_coe_cons_eq]; simp only [← Multiset.singleton_add]; abel)
            (by clear * - hq4_eq; omega) 0 (3 ::ₘ (Lc_r : Multiset ℕ)) ({3} : Multiset ℕ) (Lb_r : Multiset ℕ)
            (by rw [zero_add, multiset_coe_cons_eq]) (by simp)
            (by rw [Multiset.singleton_add, ← multiset_coe_cons_eq]; exact Multiset.coe_eq_coe.mpr hLb_p)
            (by simp) (by simp [hq4_eq]) (by simp [hq4_eq]) (by simp) (by simp)
          rcases hsol with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
          refine ⟨x, y, z, ?_, hfy, hfz, hxyz, htr⟩
          rw [hfx]; simp only [← Multiset.singleton_add]; abel
        · have hLb_le2 : ∀ x ∈ Lb, x ≤ 2 := fun x hx => by
            have hle := hLb_le x hx; have hne : x ≠ 3 := fun h => h3in (h ▸ hx); clear * - hle hne hw3_eq; omega
          have hgap1 : maxGapOk (w - 2) Lb := by
            rw [show w - 2 = 1 by clear * - hw3_eq; omega]
            exact maxGapOk_of_pos_le hLb_pos hLb_le2
          by_cases hs1_eq : s = 1
          · rcases hs1_t_face hs1_eq with ⟨hMct, hmbt⟩ | ⟨hall4, ht_mod1⟩
            · exact hs0_t_of_gap hgap1 hMct hmbt
            · exfalso
              have hLc_s4 : Lc.sum = 4 * Lc.length := by
                rw [sum_replicate_eq (List.eq_replicate_iff.mpr ⟨rfl, hall4⟩), hv4_eq, mul_comm]
              rw [hv4_eq] at ht_mod1
              clear * - hLc_s4 hLc_sum hv4_eq hd hq4_eq hs1_eq ht_mod1; omega
          · have hs2 : 2 ≤ s := by clear * - hs1 hs1_eq; omega
            rcases res2_tight_s2_face (by clear * - hq4 hqt; omega) hq4 hs2 hd hw3 hv4_ge hwv7
              (fun _ => by clear * - hv4_eq; omega) hcard hab_c hac_c
              hb_sum hc_sum hb_pos hc_ge2 hLb_sort hLc_sort hLb_le hLc_le hLc_tight hb_eq hc_eq
              hkt_lo hkt_hi hPt1 hQt1 ht_cr with ⟨hMct, hmbt⟩ | ⟨_, _, _, ht_mod⟩ | ⟨_, _, hlt⟩
            · exact hs0_t_of_gap hgap1 hMct hmbt
            · exfalso
              rcases ht_mod with ⟨_, hLc3, _⟩ | ⟨hLb2, hLc_c3, ht3⟩
              · have := hLc3 4 h4in; omega
              · have hLb_s : Lb.sum = 2 * Lb.length := by
                  rw [sum_replicate_eq (List.eq_replicate_iff.mpr ⟨rfl, hLb2⟩), mul_comm]
                have hLc34 : ∀ y ∈ Lc, y = 3 ∨ y = 4 := fun y hy => by
                  have hm1 := hLc_tight y hy; have hm2 := hLc_le y hy; clear * - hm1 hm2 hv4_eq; omega
                have hLc_c4 : Lc.count 3 + Lc.count 4 = Lc.length := by
                  have h1 : ∀ l : List ℕ, (∀ y ∈ l, y = 3 ∨ y = 4) → l.count 3 + l.count 4 = l.length := by
                    intro l; induction l with
                    | nil => intro _; simp
                    | cons u r ih =>
                      intro h; have hu := h u (List.mem_cons_self ..)
                      have hr := ih (fun y hy => h y (List.mem_cons_of_mem u hy))
                      rcases hu with rfl | rfl
                      · simp; omega
                      · simp; omega
                  exact h1 Lc hLc34
                have hLc_s : Lc.sum = 4 * Lc.length - 1 := by
                  have h1 := multiset_card_sum_234 (m := (Lc : Multiset ℕ))
                    (fun y hy => hLc_ge2 y (Multiset.mem_coe.mp hy))
                    (fun y hy => by have := hLc_le y (Multiset.mem_coe.mp hy); clear * - this hv4_eq; omega)
                  have h20 : (Lc : Multiset ℕ).count 2 = 0 := Multiset.count_eq_zero.mpr (fun hm => by
                    have := hLc_ge3 2 (Multiset.mem_coe.mp hm); omega)
                  simp only [Multiset.coe_card, Multiset.sum_coe, Multiset.coe_count, h20] at h1
                  clear * - h1 hLc_c3 hLc_pos; omega
                clear * - hLb_s hLc_s hLb_sum hLc_sum hLb_len hLc_len hcard hd hw3_eq hv4_eq hq4_eq ht3; omega
            · clear * - hlt hqt; omega
      · have hLc_all3 : ∀ y ∈ Lc, y = 3 := fun y hy => by
          have hm1 := hLc_ge3 y hy; have hm2 := hLc_le y hy
          have hne : y ≠ 4 := fun h => h4in (h ▸ hy); clear * - hm1 hm2 hne hv4_eq; omega
        have hLc_rep : Lc = List.replicate Lc.length 3 := List.eq_replicate_iff.mpr ⟨rfl, hLc_all3⟩
        have hLc_s3 : Lc.sum = 3 * Lc.length := by rw [sum_replicate_eq hLc_rep, mul_comm]
        by_cases hs1_eq : s = 1
        · exfalso
          rcases hs1_t_face hs1_eq with ⟨hMct, _⟩ | ⟨hall4, _⟩
          · have hMct_v : maxSum Lc (t - 3 - kt - 1) = 3 * (t - 3 - kt - 1) := by
              rw [maxSum_replicate_eq hLc_rep (by clear * - hkct_le; omega), mul_comm]
            clear * - hMct hMct_v hv4_eq hLc_s3 hLc_sum hd hq4_eq hs1_eq hkt_a; omega
          · have hm1 := hall4 (Lc[0]'hLc_pos) (List.getElem_mem hLc_pos)
            have hm2 := hLc_all3 (Lc[0]'hLc_pos) (List.getElem_mem hLc_pos); clear * - hm1 hm2 hv4_eq; omega
        · have hs2 : 2 ≤ s := by clear * - hs1 hs1_eq; omega
          rcases res2_tight_s2_face (by clear * - hq4 hqt; omega) hq4 hs2 hd hw3 hv4_ge hwv7
            (fun _ => by clear * - hv4_eq; omega) hcard hab_c hac_c
            hb_sum hc_sum hb_pos hc_ge2 hLb_sort hLc_sort hLb_le hLc_le hLc_tight hb_eq hc_eq
            hkt_lo hkt_hi hPt1 hQt1 ht_cr with ⟨hMct, hmbt⟩ | ⟨_, _, _, ht_mod⟩ | ⟨_, _, hlt⟩
          · rcases maxGapOk_w_sub2_or_1w hLb_sort hw3 hLb_pos hLb_le with hgap | h1w
            · exact hs0_t_of_gap hgap hMct hmbt
            · exfalso
              have hmc3 : minSum Lc (t - 3 - kt) = 3 * (t - 3 - kt) := by
                rw [minSum_replicate_eq hLc_rep hkct_le, mul_comm]
              have hMc3 : maxSum Lc (t - 3 - kt - 1) = 3 * (t - 3 - kt - 1) := by
                rw [maxSum_replicate_eq hLc_rep (by clear * - hkct_le; omega), mul_comm]
              rcases ht_cr with ⟨hP2, _⟩ | ⟨_, hQ3⟩ | ⟨hP3, _⟩ | ⟨_, hQ3⟩
              · clear * - hP2 hMct hmc3 hMc3 hv4_eq hs2 hkt_a; omega
              · clear * - hQ3 hMct hmbt; omega
              · exact res2_tight_s2_branch3_1w_absurd hq4 hqt hs2 hd hw3 hv4_ge hcard hac_c hb_sum hc_sum
                  hLb_sort hLc_sort hLc_le hLc_tight h1w hb_eq hc_eq hkt_lo hkt_hi hMct hmbt hP3
              · clear * - hQ3 hMct hmbt; omega
          · exfalso
            rcases ht_mod with ⟨hLb2, _, ht5⟩ | ⟨_, hLc_c3, _⟩
            · have hLb_s : Lb.sum = 2 * Lb.length := by
                rw [sum_replicate_eq (List.eq_replicate_iff.mpr ⟨rfl, hLb2⟩), mul_comm]
              clear * - hLb_s hLc_s3 hLb_sum hLc_sum hLb_len hLc_len hcard hd hw3_eq hv4_eq hq4_eq ht5; omega
            · have hc3_all : Lc.count 3 = Lc.length := count_eq_length_of_all hLc_all3
              clear * - hc3_all hLc_c3 hLc_len hac_c hs2; omega
          · clear * - hlt hqt; omega
  · exact res2_C1_helly_D2t_qD1_kqpos hq4 hqt hs1 hd hw3 hv4_ge hwv7 hb_pos hc_ge2 hb_sum hc_sum
      hrb2 hab_c hac_c hcard hLb_sort hLc_sort hLb_le hLb_pos hLc_le hLc_ge2 hLc_tight hLc_ge3
      hLb_len hLc_len hLb_sum hLc_sum hb_eq hc_eq hkt_lo hkt_hi hkcq_le hkq_b hkq_a hkq0
      hPt1 hQt1 ht_cr hMbq_le hMcq_le h2kq hno1_q hMcq_ge3 hkcq_le2 hs0_t_of_gap hs1_t_face

/-- Complete Case 2 solver (`3 ∈ c.erase v`, `c = v ::ₘ 3 ::ₘ Lc`) for ALL `d ≥ 10`! -/
private lemma realizable_res2_C1_helly_vge4 {d q t s w v : ℕ} {b c : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s) (hd : d = t + q + 2 + s)
    (hw3 : 3 ≤ w) (hv4_ge : 4 ≤ v) (hwv7 : 7 ≤ w + v)
    (hw_in : w ∈ b) (hw_max : ∀ x ∈ b, x ≤ w)
    (hv_in : v ∈ c) (hv_max : ∀ y ∈ c, y ≤ v)
    (h3_er : 3 ∈ c.erase v)
    (hb_pos : ∀ x ∈ b, 0 < x) (hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb1 : 3 ≤ b.count 1) (hrb2 : 2 ≤ (b.filter (2 ≤ ·)).card)
    (hab_c : s + 3 ≤ b.card) (hac_c : s + 3 ≤ c.card)
    (hcard : b.card + c.card = t + q + 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hv3 : 3 ≤ v := by omega
  have h1_er1 : 1 ∈ b.erase w := (Multiset.mem_erase_of_ne (by omega)).mpr (Multiset.count_pos.mp (by omega))
  have h1_er2 : 1 ∈ (b.erase w).erase 1 := by
    have hc : (b.erase w).count 1 = b.count 1 := Multiset.count_erase_of_ne (by omega) b
    exact Multiset.count_pos.mp (by rw [Multiset.count_erase_self]; omega)
  have h1_er3 : 1 ∈ ((b.erase w).erase 1).erase 1 := by
    have hc : (b.erase w).count 1 = b.count 1 := Multiset.count_erase_of_ne (by omega) b
    exact Multiset.count_pos.mp (by rw [Multiset.count_erase_self, Multiset.count_erase_self]; omega)
  let B_rest := (((b.erase w).erase 1).erase 1).erase 1
  let Lb := B_rest.sort (· ≤ ·)
  have hLb_coe : (Lb : Multiset ℕ) = B_rest := Multiset.sort_eq B_rest (· ≤ ·)
  have hLb_sort : Lb.Pairwise (· ≤ ·) := Multiset.pairwise_sort B_rest (· ≤ ·)
  have hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ) := by
    rw [hLb_coe, Multiset.cons_erase h1_er3, Multiset.cons_erase h1_er2,
      Multiset.cons_erase h1_er1, Multiset.cons_erase hw_in]
  have hLb_le : ∀ x ∈ Lb, x ≤ w := fun x hx =>
    hw_max x (hb_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)))))
  have hLb_pos : ∀ x ∈ Lb, 1 ≤ x := fun x hx =>
    hb_pos x (hb_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)))))
  let C_rest := (c.erase v).erase 3
  let Lc := C_rest.sort (· ≤ ·)
  have hLc_coe : (Lc : Multiset ℕ) = C_rest := Multiset.sort_eq C_rest (· ≤ ·)
  have hLc_sort : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort C_rest (· ≤ ·)
  have hc_eq : c = v ::ₘ 3 ::ₘ (Lc : Multiset ℕ) := by
    rw [hLc_coe, Multiset.cons_erase h3_er, Multiset.cons_erase hv_in]
  have hLc_le : ∀ y ∈ Lc, y ≤ v := fun y hy =>
    hv_max y (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)))
  have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
    hc_ge2 y (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)))
  have hLb_len : Lb.length + 4 = b.card := by have := congrArg Multiset.card hb_eq; simp at this; omega
  have hLc_len : Lc.length + 2 = c.card := by have := congrArg Multiset.card hc_eq; simp at this; omega
  have hLb_sum : Lb.sum + w + 3 = d := by have := congrArg Multiset.sum hb_eq; simp at this; omega
  have hLc_sum : Lc.sum + v + 3 = d := by have := congrArg Multiset.sum hc_eq; simp at this; omega
  have hcoe_rep : ∀ m u : ℕ, ((List.replicate m u : List ℕ) : Multiset ℕ) = Multiset.replicate m u := by
    intro m u; induction m with
    | zero => rfl
    | succ m ih => simp only [List.replicate_succ, multiset_coe_cons_eq, Multiset.replicate_succ, ih]
  have hc33_2 : ¬ (v = 3 ∧ ∀ y ∈ Lc, y = 2) := fun h => by omega
  have hc_all3 : ¬ (v = 3 ∧ ∀ y ∈ Lc, y = 3) := fun h => by omega
  rcases realizable_res2_C1_at (f_a := t) (f_b := q) hd (by clear * - hq4 hqt; omega) hq4 hs1 hw3 hv3 hwv7
    hcard hb_sum hc_sum hb_pos hc_ge2 hrb2 hLb_sort hLc_sort hLb_le hLc_le hb_eq hc_eq with
    hsol | ⟨kt, hkt_lo, hkt_hi, hdt⟩
  · exact hsol
  rcases realizable_res2_C1_at (f_a := q) (f_b := t) (by clear * - hd; omega) hq4 (by clear * - hq4 hqt; omega) hs1 hw3 hv3 hwv7
    (by clear * - hcard; omega) hb_sum hc_sum hb_pos hc_ge2 hrb2 hLb_sort hLc_sort hLb_le hLc_le hb_eq hc_eq with
    hsol | ⟨kq, hkq_lo, hkq_hi, hdq⟩
  · rcases hsol with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, hfy, hfz, hxyz, htr⟩
    rw [hfx]; simp only [← Multiset.singleton_add]; abel
  rcases hdt with ⟨hMbt_le, hMct_le, h2kt, hno1_t⟩ | ⟨hPt1, hQt1, hgap_ct, ht_cr⟩ | ⟨hPt1, hQt1, hPt3, hQt3, hall_w⟩
  · exact res2_C1_helly_D1t hq4 hqt hs1 hd hw3 hv3 hwv7 hw_max hv_max hb_pos hc_ge2
      hb_sum hc_sum hb1 hab_c hac_c hcard hLb_sort hLc_sort hb_eq hc_eq hc33_2 hc_all3
      hkt_lo hkt_hi hMbt_le hMct_le h2kt hno1_t
  · have hkct_le : t - 3 - kt ≤ Lc.length := by clear * - hkt_lo; omega
    have hkt_a : kt < t - 3 := by clear * - hkt_hi; omega
    have hLc_pos : 0 < Lc.length := by clear * - hkt_a hkct_le; omega
    have hLc0_ge : v - 1 ≤ Lc[0]'hLc_pos := by
      have hh := head_golden_crossing hLc_sort (k := t - 3 - kt - 1) (by clear * - hkt_a hkct_le; omega)
      rw [show t - 3 - kt - 1 + 1 = t - 3 - kt by clear * - hkt_a; omega] at hh
      clear * - hh hgap_ct; omega
    have hLc_tight : ∀ y ∈ Lc, v - 1 ≤ y := fun y hy => by
      rw [List.mem_iff_getElem] at hy; rcases hy with ⟨i, hi, rfl⟩
      have := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le i) hi; clear * - this hLc0_ge; omega
    rcases hdq with ⟨hMbq_le, hMcq_le, h2kq, hno1_q⟩ | ⟨hPq1, hQq1, _, hq_cr⟩ | ⟨hPq1, hQq1, hPq3, hQq3, hall_w⟩
    · exact res2_C1_helly_D2t_qD1 hq4 hqt hs1 hd hw3 hv3 hv4_ge hwv7 hw_max hv_max hb_pos hc_ge2
        hb_sum hc_sum hb1 hrb2 hab_c hac_c hcard hLb_sort hLc_sort hLc_tight hb_eq hc_eq
        hkt_lo hkt_hi hkq_lo hkq_hi hPt1 hQt1 ht_cr hMbq_le hMcq_le h2kq hno1_q
    · exact realizable_res2_tight_vge4 hq4 hqt hs1 hd hw3 hv4_ge hwv7 hcard hab_c hac_c
        hb_sum hc_sum hb_pos hc_ge2 hLb_sort hLc_sort hLb_le hLc_le hLc_tight hb_eq hc_eq
        kt kq hkt_lo hkt_hi hkq_lo hkq_hi hPt1 hQt1 hPq1 hQq1 ht_cr hq_cr
    · have hLb_rep : Lb = List.replicate Lb.length w := List.eq_replicate_iff.mpr ⟨rfl, hall_w⟩
      have hMb_eq_mb : minSum Lb (kt + 1) = maxSum Lb kt + w := by
        rw [minSum_replicate_eq hLb_rep (by clear * - hkt_hi; omega),
          maxSum_replicate_eq hLb_rep (by clear * - hkt_hi; omega), add_mul, one_mul]
      exact res2_C1_helly_Bwa hq4 hqt hs1 hd hw3 hv3 hwv7 hw_max hv_max hb_pos hc_ge2
        hb_sum hc_sum hab_c hac_c hcard hLb_sort hLc_sort hb_eq hc_eq hc33_2 hall_w
        hkt_lo hkt_hi hkq_lo hkq_hi
        (Or.inl (by
          rcases ht_cr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by clear * - h1 hPt1 hQt1 hMb_eq_mb; omega, by clear * - h2 hPt1 hQt1 hMb_eq_mb; omega⟩
          · exact ⟨by clear * - h1 hPt1 hQt1 hMb_eq_mb; omega, h2⟩
          · exact ⟨h1, by clear * - h2 hPt1 hQt1 hMb_eq_mb; omega⟩
          · exact ⟨h1, h2⟩))
        (Or.inl ⟨hPq3, hQq3⟩)
  · rcases hdq with ⟨hMbq_le, hMcq_le, _, _⟩ | ⟨hPq1, hQq1, _, hq_cr⟩ | ⟨hPq1, hQq1, hPq3, hQq3, _⟩
    · exact res2_C1_helly_Bwa hq4 hqt hs1 hd hw3 hv3 hwv7 hw_max hv_max hb_pos hc_ge2
        hb_sum hc_sum hab_c hac_c hcard hLb_sort hLc_sort hb_eq hc_eq hc33_2 hall_w
        hkt_lo hkt_hi hkq_lo hkq_hi (Or.inl ⟨hPt3, hQt3⟩) (Or.inr ⟨hMbq_le, hMcq_le⟩)
    · have hLb_rep : Lb = List.replicate Lb.length w := List.eq_replicate_iff.mpr ⟨rfl, hall_w⟩
      have hMb_eq_mb : minSum Lb (kq + 1) = maxSum Lb kq + w := by
        rw [minSum_replicate_eq hLb_rep (by clear * - hkq_hi; omega),
          maxSum_replicate_eq hLb_rep (by clear * - hkq_hi; omega), add_mul, one_mul]
      exact res2_C1_helly_Bwa hq4 hqt hs1 hd hw3 hv3 hwv7 hw_max hv_max hb_pos hc_ge2
        hb_sum hc_sum hab_c hac_c hcard hLb_sort hLc_sort hb_eq hc_eq hc33_2 hall_w
        hkt_lo hkt_hi hkq_lo hkq_hi (Or.inl ⟨hPt3, hQt3⟩)
        (Or.inl (by
          rcases hq_cr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by clear * - h1 hPq1 hQq1 hMb_eq_mb; omega, by clear * - h2 hPq1 hQq1 hMb_eq_mb; omega⟩
          · exact ⟨by clear * - h1 hPq1 hQq1 hMb_eq_mb; omega, h2⟩
          · exact ⟨h1, by clear * - h2 hPq1 hQq1 hMb_eq_mb; omega⟩
          · exact ⟨h1, h2⟩))
    · exact res2_C1_helly_Bwa hq4 hqt hs1 hd hw3 hv3 hwv7 hw_max hv_max hb_pos hc_ge2
        hb_sum hc_sum hab_c hac_c hcard hLb_sort hLc_sort hb_eq hc_eq hc33_2 hall_w
        hkt_lo hkt_hi hkq_lo hkq_hi (Or.inl ⟨hPt3, hQt3⟩) (Or.inl ⟨hPq3, hQq3⟩)

/-- Top-level proof of `H3.R1.H2.R1.H3` (`4 ≤ max(c), 3 ∈ c.erase (max c)`). -/
private theorem solution_impl :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 h3a hone hlarge hb1 _ hcase3 _ _ _ _
  rcases a_split_p2_ge4 ha ha4 hr3 ha2 h3a with ⟨q, t, s, hq4, hqt, hs1, ha_eq, hd_eq, ha_card⟩
  have hb_pos : ∀ x ∈ b, 0 < x := hb.1
  have hc_ge2 : ∀ y ∈ c, 2 ≤ y := fun y hy => by
    have hp := hc.1 y hy
    have hne1 : y ≠ 1 := fun h => hone.2 (h ▸ hy)
    omega
  have hb_ne : b.toFinset.Nonempty := Multiset.toFinset_nonempty.mpr (Multiset.card_pos.mp (by omega))
  let w := b.toFinset.max' hb_ne
  have hw_in : w ∈ b := Multiset.mem_toFinset.mp (Finset.max'_mem _ hb_ne)
  have hw_max : ∀ x ∈ b, x ≤ w := fun x hx => Finset.le_max' _ x (Multiset.mem_toFinset.mpr hx)
  rcases hcase3 with ⟨v, hv_in, hv_max, hv4, h3_er⟩
  rcases hlarge with ⟨w0, hw0_in, v0, hv0_in, hw0_3, _, hwv0_7⟩
  have hw3 : 3 ≤ w := le_trans hw0_3 (hw_max w0 hw0_in)
  have hwv7 : 7 ≤ w + v := by have := hw_max w0 hw0_in; have := hv_max v0 hv0_in; omega
  have hcard : b.card + c.card = t + q + 1 := by omega
  have hab_c : s + 3 ≤ b.card := by omega
  have hac_c : s + 3 ≤ c.card := by omega
  rw [ha_eq]
  exact realizable_res2_C1_helly_vge4 hq4 hqt hs1 hd_eq.symm hw3 hv4 hwv7 hw_in hw_max hv_in hv_max
    h3_er hb_pos hc_ge2 hb.2.1 hc.2.1 hb1 hrb2 hab_c hac_c hcard

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3.solution_impl
