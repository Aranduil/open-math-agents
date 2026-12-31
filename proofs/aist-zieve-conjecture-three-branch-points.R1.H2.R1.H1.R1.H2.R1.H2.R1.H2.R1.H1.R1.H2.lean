import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Proof of H1.R1.H2 (HasC2Theta b <= 2 and opA-lifted b3 <= s < c3) for genus-0 r(a) = 3 one-sided-leaf covers
-- Credit: @pokemonlover1234
--
-- Complete proof of H1.R1.H2: pure HasC2Theta branch of b <= 2 or (b <= 3, c <= 3, b3 <= s < c3).
-- 1. Builds 3-face HasC2Theta maps with triangle-flow packing, closed-move {2, 3} covers, and forest-theta growth.
-- 2. Handles the single forest-theta boundary exception (d = 17, a = (5, 5, 5, 1, 1), b = (2^8, 1), c = (5, 3^4)) directly.
-- 3. Lifts 1 <= b3 <= s < c3 from pure {2, 3} b' <= 2 via disjoint (2, 2) matching and iterated lift_opA.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private lemma multiset_count_map_eq_card_filter {α β : Type*} [DecidableEq β]
    (s : Multiset α) (f : α → β) (k : β) :
    (s.map f).count k = (s.filter (fun a => f a = k)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    by_cases h : f a = k
    · simp [h, ih]
    · simp [h, Ne.symm h, ih]

private lemma multiset_coe_cons_eq {α : Type*} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = a ::ₘ (l : Multiset α) := rfl

/-- Parity of a multiset sum equals parity of its odd-element count. -/
private lemma multiset_sum_mod2_eq_odd_card (M : Multiset ℕ) :
    M.sum % 2 = (M.filter Odd).card % 2 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.sum_cons, Multiset.filter_cons]
    by_cases ha : Odd a
    · simp only [ha, ite_true, Multiset.card_add, Multiset.card_singleton]
      rcases ha with ⟨k, rfl⟩; omega
    · simp only [ha, ite_false, zero_add]
      have hev : a % 2 = 0 := by
        rcases Nat.even_or_odd a with ⟨k, hk⟩ | ho
        · omega
        · exact absurd ho ha
      omega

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

private lemma list_length_mul_le_sum {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, a ≤ x) :
    L.length * a ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [Nat.succ_mul]; omega

private lemma forall₂_append {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : List.Forall₂ R l₁ m₁) (h₂ : List.Forall₂ R l₂ m₂) :
    List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hr _ ih => exact List.Forall₂.cons hr ih

private lemma list_sum_ge_len_of_pos {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) : L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons]
    have ha := hpos a (by simp)
    have ht := ih (fun x hx => hpos x (by simp [hx]))
    omega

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

/-- Loop weight `wt x = (x - 1) / 2` satisfies `2 * ∑ wt(L) + L.length + #even(L) = L.sum`
    for every list `L` of positive integers. -/
private lemma list_wt_identity {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) :
    2 * (L.map (fun x => (x - 1) / 2)).sum + L.length +
      (L.filter (fun x => decide (Even x))).length = L.sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha : 1 ≤ a := hpos a (by simp)
    have iht := ih (fun x hx => hpos x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
    by_cases he : Even a
    · simp only [decide_eq_true he, ↓reduceIte, List.length_cons]
      rcases he with ⟨k, rfl⟩; omega
    · simp only [decide_eq_false he, Bool.false_eq_true, ↓reduceIte]
      have ho : Odd a := Nat.not_even_iff_odd.mp he
      rcases ho with ⟨k, rfl⟩; omega

private lemma list_filter_odd_add_even (L : List ℕ) :
    (L.filter (fun x => decide (Odd x))).length +
      (L.filter (fun x => decide (Even x))).length = L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons]
    by_cases he : Even a
    · have hno : ¬ Odd a := Nat.not_odd_iff_even.mpr he
      simp only [decide_eq_true he, decide_eq_false hno, ↓reduceIte, Bool.false_eq_true, List.length_cons]
      omega
    · have ho : Odd a := Nat.not_even_iff_odd.mp he
      simp only [decide_eq_false he, decide_eq_true ho, ↓reduceIte, Bool.false_eq_true, List.length_cons]
      omega

/-- Loop-weight wrapper around `hasC2_of_CPQ`. -/
private lemma hasC2_of_CPQ_wt {p q s : ℕ} {C P Q : List ℕ}
    (hCne : C ≠ []) (hC2 : ∀ x ∈ C, 2 ≤ x)
    (hP1 : ∀ x ∈ P, 1 ≤ x) (hQ1 : ∀ x ∈ Q, 1 ≤ x)
    (hP_odd : P ≠ [] → ∃ x ∈ P, Odd x) (hQ_odd : Q ≠ [] → ∃ x ∈ Q, Odd x)
    (hP_wt : (P.map (fun x => (x - 1) / 2)).sum + C.length + 2 * P.length ≤ p)
    (hQ_wt : (Q.map (fun x => (x - 1) / 2)).sum + C.length + 2 * Q.length ≤ q)
    (hC_odd : (C.filter (fun x => decide (Odd x))).length ≤
      (P.filter (fun x => decide (Odd x))).length + (Q.filter (fun x => decide (Odd x))).length)
    (hcard_eq : 2 * (C.length + P.length + Q.length) + s = p + q)
    (hsum_eq : C.sum + P.sum + Q.sum = p + q + s) :
    HasC2List (p + q + s) p q s C P Q := by
  set lp := p - C.length - 2 * P.length
  set lq := q - C.length - 2 * Q.length
  set dpP := (P.filter (fun x => decide (Even x))).length
  set dpQ := (Q.filter (fun x => decide (Even x))).length
  have hP_id := list_wt_identity hP1
  have hQ_id := list_wt_identity hQ1
  have hP_oe := list_filter_odd_add_even P
  have hQ_oe := list_filter_odd_add_even Q
  have hP_lt : P ≠ [] → dpP < P.length := by
    intro hne
    rcases hP_odd hne with ⟨x, hx, hxo⟩
    have hpos : 0 < (P.filter (fun a => decide (Odd a))).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, decide_eq_true hxo⟩)
    omega
  have hQ_lt : Q ≠ [] → dpQ < Q.length := by
    intro hne
    rcases hQ_odd hne with ⟨x, hx, hxo⟩
    have hpos : 0 < (Q.filter (fun a => decide (Odd a))).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, decide_eq_true hxo⟩)
    omega
  exact hasC2_of_CPQ (lp := lp) (lq := lq) (dpP := dpP) (dpQ := dpQ)
    hCne hC2 hP1 hQ1 (by omega) (by omega) (by omega)
    (fun h => by simp [dpP, h]) hP_lt (fun h => by simp [dpQ, h]) hQ_lt
    le_rfl (by omega) ⟨(P.map (fun x => (x - 1) / 2)).sum, by omega⟩ (by omega)
    le_rfl (by omega) ⟨(Q.map (fun x => (x - 1) / 2)).sum, by omega⟩ (by omega)
    (by omega) hsum_eq

private lemma list_perm_partition_odd_even (L : List ℕ) :
    L.Perm (L.filter (fun x => decide (Odd x)) ++ L.filter (fun x => decide (Even x))) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    by_cases he : Even a
    · have hno : ¬ Odd a := Nat.not_odd_iff_even.mpr he
      simp only [decide_eq_true he, decide_eq_false hno, ↓reduceIte, Bool.false_eq_true]
      exact (ih.cons a).trans List.perm_middle.symm
    · have ho : Odd a := Nat.not_even_iff_odd.mp he
      simp only [decide_eq_false he, decide_eq_true ho, ↓reduceIte, Bool.false_eq_true, List.cons_append]
      exact ih.cons a

/-- Helper: `sum(L) - L.length - |L_even|` is always even for positive lists `L`. -/
private lemma list_sum_sub_len_sub_even_is_even {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) :
    (L.filter (fun x => decide (Even x))).length ≤ L.sum - L.length ∧
    Even (L.sum - L.length - (L.filter (fun x => decide (Even x))).length) := by
  have hid := list_wt_identity hpos
  have hle : L.length ≤ L.sum := by
    have := list_length_mul_le_sum (L := L) (a := 1) hpos
    omega
  refine ⟨by omega, ?_⟩
  refine ⟨(L.map (fun x => (x - 1) / 2)).sum, ?_⟩
  omega

/-- Helper: for `C` with all elements `≥ 2`, `|C_odd| ≤ C.sum - 2 * C.length`. -/
private lemma list_odd_le_sum_sub_two_len {C : List ℕ} (hC2 : ∀ x ∈ C, 2 ≤ x) :
    (C.filter (fun x => decide (Odd x))).length ≤ C.sum - 2 * C.length ∧
    2 * C.length ≤ C.sum := by
  induction C with
  | nil => simp
  | cons a t ih =>
    have ha := hC2 a (List.mem_cons_self)
    have ⟨ho, hs⟩ := ih (fun x hx => hC2 x (List.mem_cons_of_mem _ hx))
    by_cases hao : Odd a
    · have ha3 : 3 ≤ a := by rcases hao with ⟨k, rfl⟩; omega
      simp [hao]; omega
    · simp [hao]; omega

/-- Universal sorting-free Case A theorem for `HasC2List` (`P = []`, `|C| = p`, `lp = 0, lq = s`):
    succeeds whenever `C` has length `p`, all `≥ 2`, some element `≥ 3`, `|C_odd| ≤ |Q_odd|`, and `|Q_odd| ≥ 1`. -/
private lemma hasC2_caseA_exact {p q s : ℕ} {C Q : List ℕ}
    (hp1 : 1 ≤ p) (hClen : C.length = p) (hC2 : ∀ x ∈ C, 2 ≤ x)
    (hCge3 : ∃ x ∈ C, 3 ≤ x) (hQ1 : ∀ x ∈ Q, 1 ≤ x)
    (hQodd_pos : 1 ≤ (Q.filter (fun x => decide (Odd x))).length)
    (hCodd_le : (C.filter (fun x => decide (Odd x))).length ≤
      (Q.filter (fun x => decide (Odd x))).length)
    (hcard : 2 * (C.length + Q.length) + s = p + q)
    (hsum : C.sum + Q.sum = p + q + s) :
    HasC2List (p + q + s) p q s C [] Q := by
  have hCne : C ≠ [] := by intro h0; rw [h0] at hClen; simp at hClen; omega
  have hQne : Q ≠ [] := by intro h0; rw [h0] at hQodd_pos; simp at hQodd_pos
  have ⟨hCodd_le_ex, hC2len⟩ := list_odd_le_sum_sub_two_len hC2
  have hCex_pos : 1 ≤ C.sum - 2 * C.length := by
    rcases hCge3 with ⟨x, hxC, hx3⟩
    rcases List.append_of_mem hxC with ⟨l1, l2, rfl⟩
    have h1 := (list_odd_le_sum_sub_two_len (C := l1) (fun y hy => hC2 y (by simp [hy]))).2
    have h2 := (list_odd_le_sum_sub_two_len (C := l2) (fun y hy => hC2 y (by simp [hy]))).2
    simp only [List.sum_append, List.sum_cons, List.length_append, List.length_cons] at *
    omega
  have ⟨hfeQ_le, hfeQ_ev⟩ := list_sum_sub_len_sub_even_is_even hQ1
  have hfoeQ := list_filter_odd_add_even Q
  have hQlen_le_sum : Q.length ≤ Q.sum := by
    have := list_length_mul_le_sum (L := Q) (a := 1) hQ1
    omega
  set feQ := (Q.filter (fun x => decide (Even x))).length
  set T := Q.sum - Q.length
  by_cases hcase : T ≤ feQ + 2 * s
  · refine hasC2_of_CPQ (lp := 0) (lq := s) (dpP := 0) (dpQ := feQ) hCne hC2
      (fun _ h => absurd h (List.not_mem_nil)) hQ1 (zero_add s) (by simp [hClen])
      (by simp [hClen]; omega) (fun _ => rfl) (fun h => absurd rfl h)
      (fun h => absurd h hQne) (fun _ => by omega) (by simp) (by simp) (by simp) (by simp)
      le_rfl hfeQ_le hfeQ_ev (by omega) (by simp; omega) (by simp; exact hsum)
  · refine hasC2_of_CPQ (lp := 0) (lq := s) (dpP := 0) (dpQ := T - 2 * s) hCne hC2
      (fun _ h => absurd h (List.not_mem_nil)) hQ1 (zero_add s) (by simp [hClen])
      (by simp [hClen]; omega) (fun _ => rfl) (fun h => absurd rfl h)
      (fun h => absurd h hQne) (fun _ => by omega) (by simp) (by simp) (by simp) (by simp)
      (by omega) (by omega)
      (by refine ⟨s, ?_⟩; omega) (by omega)
      (by simp; omega) (by simp; exact hsum)

/-- A genus-0 `r = 2` map with `z`-cycle type `{2^((d-r)/2), 1^r}`, tracking white-vertex
    buckets `bC` (touching both `fp` and `fq`), `bP` (touching `fp`), and `bQ` (touching `fq`). -/
private def HasC2Leaves (d p q s r : ℕ) (bC bP bQ : List ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (fp fq : Fin d) (uC uP uQ : List (Fin d)),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = ((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ) ∧
    fullCycleType z = Multiset.replicate ((d - r) / 2) 2 + Multiset.replicate r 1 ∧
    2 * ((d - r) / 2) + r = d ∧
    oL x fp = p ∧ oL x fq = q ∧ ¬ x.SameCycle fp fq ∧
    uC.map (oL y) = bC ∧ uP.map (oL y) = bP ∧ uQ.map (oL y) = bQ ∧
    (uC ++ uP ++ uQ).Pairwise (fun a b => ¬ y.SameCycle a b) ∧
    (∀ u ∈ uC, (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fp) ∧
               (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fq)) ∧
    (∀ u ∈ uP, ∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fp) ∧
    (∀ u ∈ uQ, ∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fq)

private lemma HasC2List.toLeaves {d p q s : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2List d p q s bC bP bQ) : HasC2Leaves d p q s 0 bC bP bQ := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩
  exact ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, by simpa using hfz, by omega,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩

private lemma HasC2Leaves.swap_pq {d p q s r : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2Leaves d p q s r bC bP bQ) : HasC2Leaves d q p s r bC bQ bP := by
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

private lemma HasC2Leaves.perm {d p q s r : ℕ} {bC bC' bP bP' bQ bQ' : List ℕ}
    (hC : bC.Perm bC') (hP : bP.Perm bP') (hQ : bQ.Perm bQ')
    (h : HasC2Leaves d p q s r bC bP bQ) : HasC2Leaves d p q s r bC' bP' bQ' := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩
  have liftPerm : ∀ {b b' : List ℕ}, b.Perm b' →
      ∀ {u : List (Fin d)}, u.map (oL y) = b → ∃ u' : List (Fin d), u.Perm u' ∧ u'.map (oL y) = b' := by
    intro b b' hp
    induction hp with
    | nil => intro u hm; exact ⟨[], by cases u <;> simp_all, by simp⟩
    | cons a _ ih =>
      intro u hm
      cases u with
      | nil => simp at hm
      | cons u0 us =>
        simp only [List.map_cons, List.cons.injEq] at hm
        rcases ih hm.2 with ⟨us', hus', hmap⟩
        exact ⟨u0 :: us', hus'.cons u0, by simp [hm.1, hmap]⟩
    | swap a b l =>
      intro u hm
      cases u with
      | nil => simp at hm
      | cons u0 us =>
        cases us with
        | nil => simp at hm
        | cons u1 us' =>
          simp only [List.map_cons, List.cons.injEq] at hm
          exact ⟨u1 :: u0 :: us', List.Perm.swap u1 u0 us', by simp [hm.1, hm.2.1, hm.2.2]⟩
    | trans _ _ ih1 ih2 =>
      intro u hm
      rcases ih1 hm with ⟨u1, hu1, hm1⟩
      rcases ih2 hm1 with ⟨u2, hu2, hm2⟩
      exact ⟨u2, hu1.trans hu2, hm2⟩
  rcases liftPerm hC hmC with ⟨uC', huC', hmC'⟩
  rcases liftPerm hP hmP with ⟨uP', huP', hmP'⟩
  rcases liftPerm hQ hmQ with ⟨uQ', huQ', hmQ'⟩
  refine ⟨x, y, z, fp, fq, uC', uP', uQ', hxyz, htr, hfx, ?_, hfz, hd2, hfp, hfq, hne,
    hmC', hmP', hmQ', ?_, fun u hu => hiC u (huC'.symm.subset hu),
    fun u hu => hiP u (huP'.symm.subset hu), fun u hu => hiQ u (huQ'.symm.subset hu)⟩
  · rw [hfy]; exact Multiset.coe_eq_coe.mpr ((hC.append hP).append hQ)
  · exact (((huC'.append huP').append huQ').pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw

/-- Core 1-black-leaf lift via `lift_opW` at dart `a` touching `fp`: increments `oL y a`, `p`, `r`,
    and preserves all `y`-orbit separation and `fp`/`fq` incidences of every vertex. -/
private lemma lift_leaf_at_core {d p q s r : ℕ} {x y z : Perm (Fin d)} {fp fq a : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hfz : fullCycleType z = Multiset.replicate ((d - r) / 2) 2 + Multiset.replicate r 1)
    (hd2 : 2 * ((d - r) / 2) + r = d)
    (hfp : oL x fp = p) (hfq : oL x fq = q) (hne : ¬ x.SameCycle fp fq)
    (hxa : x.SameCycle (y a) fp) :
    ∃ (x1 y1 z1 : Perm (Fin (d + 1))),
      x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
      fullCycleType x1 = (p + 1) ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y1 + {oL y a} = fullCycleType y + {oL y a + 1} ∧
      fullCycleType z1 = Multiset.replicate (((d + 1) - (r + 1)) / 2) 2 + Multiset.replicate (r + 1) 1 ∧
      oL x1 fp.succ = p + 1 ∧ oL x1 fq.succ = q ∧ ¬ x1.SameCycle fp.succ fq.succ ∧
      (∀ e : Fin d, oL y1 e.succ = if y.SameCycle a e then oL y e + 1 else oL y e) ∧
      (∀ e1 e2 : Fin d, y1.SameCycle e1.succ e2.succ ↔ y.SameCycle e1 e2) ∧
      (∀ e : Fin d, x.SameCycle (y e) fp → x1.SameCycle (y1 e.succ) fp.succ) ∧
      (∀ e : Fin d, x.SameCycle (y e) fq → x1.SameCycle (y1 e.succ) fq.succ) := by
  rcases lift_opW hxyz htr a with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy1_0, _, _, hy1_other, hy1_same, _⟩
  let x1 := ext0 x * swap (y a).succ (0 : Fin (d + 1))
  let y1 := ext0 y * swap a.succ (0 : Fin (d + 1))
  let z1 := ext0 z
  have hx1_sc : ∀ i j : Fin d, x1.SameCycle i.succ j.succ ↔ x.SameCycle i j :=
    fun i j => sameCycle_mul_swap_zero_iff x (y a) i j
  have hy1_sc : ∀ i j : Fin d, y1.SameCycle i.succ j.succ ↔ y.SameCycle i j :=
    fun i j => sameCycle_mul_swap_zero_iff y a i j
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
  have hfz1' : fullCycleType z1 =
      Multiset.replicate (((d + 1) - (r + 1)) / 2) 2 + Multiset.replicate (r + 1) 1 := by
    rw [show (d + 1) - (r + 1) = d - r by omega, hfz1, hfz, Multiset.replicate_succ]
    simp only [← Multiset.singleton_add]; abel
  have hy1_oL : ∀ e : Fin d, oL y1 e.succ = if y.SameCycle a e then oL y e + 1 else oL y e := by
    intro e
    by_cases hsc : y.SameCycle a e
    · simp only [hsc, ↓reduceIte]
      have hsc1 : y1.SameCycle a.succ e.succ := (hy1_sc a e).mpr hsc
      have hsc0 : y1.SameCycle a.succ 0 :=
        (sameCycle_mul_swap (ext0 y) (ext0_not_sameCycle_zero y a) 0).mpr (Or.inr (SameCycle.refl _ 0))
      rw [← oL_of_sameCycle hsc1, oL_of_sameCycle hsc0, hy1_0, oL_of_sameCycle hsc]
    · simp only [hsc, ↓reduceIte]; exact (hy1_other e hsc).1
  have hinc_p : ∀ e : Fin d, x.SameCycle (y e) fp → x1.SameCycle (y1 e.succ) fp.succ := by
    intro e hxe
    by_cases hea : e = a
    · subst hea
      have hy1_a : y1 e.succ = 0 := by
        change ext0 y (swap e.succ (0 : Fin (d + 1)) e.succ) = 0
        rw [swap_apply_left, ext0_zero]
      rw [hy1_a]; exact hx1_0_fp
    · have hy1_e : y1 e.succ = (y e).succ := by
        change ext0 y (swap a.succ (0 : Fin (d + 1)) e.succ) = (y e).succ
        rw [swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero _), ext0_succ]
      rw [hy1_e]; exact (hx1_sc (y e) fp).mpr hxe
  have hinc_q : ∀ e : Fin d, x.SameCycle (y e) fq → x1.SameCycle (y1 e.succ) fq.succ := by
    intro e hxe
    have hea : e ≠ a := fun h => hne (hxa.symm.trans (h ▸ hxe))
    have hy1_e : y1 e.succ = (y e).succ := by
      change ext0 y (swap a.succ (0 : Fin (d + 1)) e.succ) = (y e).succ
      rw [swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero _), ext0_succ]
    rw [hy1_e]; exact (hx1_sc (y e) fq).mpr hxe
  exact ⟨x1, y1, z1, hxyz1, htr1, hfx1', hfy1, hfz1', hx1_fp, hx1_fq,
    fun hc => hne ((hx1_sc fp fq).mp hc), hy1_oL, hy1_sc, hinc_p, hinc_q⟩

/-- Attach 1 black leaf onto `w :: bC` on the `p`-face. -/
private lemma HasC2Leaves.add_leaf_C_p {d p q s r w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2Leaves d p q s r (w :: bC) bP bQ) :
    HasC2Leaves (d + 1) (p + 1) q s (r + 1) ((w + 1) :: bC) bP bQ := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩
  cases uC with
  | nil => simp at hmC
  | cons u0 us =>
    simp only [List.map_cons, List.cons.injEq] at hmC
    rcases (hiC u0 (List.mem_cons_self)).1 with ⟨a, hya, hxa⟩
    rcases lift_leaf_at_core hxyz htr hfx hfz hd2 hfp hfq hne hxa with
      ⟨x1, y1, z1, hxyz1, htr1, hfx1, hfy1, hfz1, hfp1, hfq1, hne1, hy1_oL, hy1_sc, hinc_p, hinc_q⟩
    have hoLa : oL y a = w := by rw [← oL_of_sameCycle hya, hmC.1]
    have hfy1' : fullCycleType y1 = ((((w + 1) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ) := by
      rw [hoLa, hfy] at hfy1
      have h2 : fullCycleType y1 + {w} = ((((w + 1) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ) + {w} := by
        rw [hfy1]; simp only [List.cons_append, multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
      exact add_right_cancel h2
    have hpw_head : ∀ v ∈ us ++ uP ++ uQ, ¬ y.SameCycle a v := fun v hv hsc => by
      have hpw' : (u0 :: (us ++ uP ++ uQ)).Pairwise (fun a b => ¬ y.SameCycle a b) := by
        simpa [List.cons_append] using hpw
      have h0 : ¬ y.SameCycle u0 v := (List.pairwise_cons.mp hpw').1 v hv
      exact h0 (hya.trans hsc)
    have hmap_us : (us.map Fin.succ).map (oL y1) = bC := by
      rw [← hmC.2, List.map_map]; refine List.map_congr_left (fun v hv => ?_)
      simp only [Function.comp_def, hy1_oL v,
        hpw_head v (List.mem_append_left uQ (List.mem_append_left uP hv)), ↓reduceIte]
    have hmap_P : (uP.map Fin.succ).map (oL y1) = bP := by
      rw [← hmP, List.map_map]; refine List.map_congr_left (fun v hv => ?_)
      simp only [Function.comp_def, hy1_oL v,
        hpw_head v (List.mem_append_left uQ (List.mem_append_right us hv)), ↓reduceIte]
    have hmap_Q : (uQ.map Fin.succ).map (oL y1) = bQ := by
      rw [← hmQ, List.map_map]; refine List.map_congr_left (fun v hv => ?_)
      simp only [Function.comp_def, hy1_oL v, hpw_head v (List.mem_append_right (us ++ uP) hv), ↓reduceIte]
    refine ⟨x1, y1, z1, fp.succ, fq.succ, u0.succ :: us.map Fin.succ, uP.map Fin.succ, uQ.map Fin.succ,
      hxyz1, htr1, hfx1, hfy1', hfz1, by omega, hfp1, hfq1, hne1, ?_, hmap_P, hmap_Q, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, hy1_oL u0, hya.symm, ↓reduceIte, hmC.1, hmap_us]
    · have hmap_all : (u0.succ :: us.map Fin.succ) ++ uP.map Fin.succ ++ uQ.map Fin.succ =
          ((u0 :: us) ++ uP ++ uQ).map Fin.succ := by simp [List.map_append]
      rw [hmap_all, List.pairwise_map]
      exact hpw.imp (fun {e1 e2} hne_sc hsc => hne_sc ((hy1_sc e1 e2).mp hsc))
    · intro u hu
      have hu_mem : ∃ e ∈ (u0 :: us), e.succ = u := by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact ⟨u0, List.mem_cons_self, rfl⟩
        · rcases List.mem_map.mp hu' with ⟨e, he, rfl⟩; exact ⟨e, List.mem_cons_of_mem _ he, rfl⟩
      rcases hu_mem with ⟨e, he, rfl⟩
      rcases (hiC e he).1 with ⟨c1, hyc1, hxc1⟩
      rcases (hiC e he).2 with ⟨c2, hyc2, hxc2⟩
      exact ⟨⟨c1.succ, (hy1_sc e c1).mpr hyc1, hinc_p c1 hxc1⟩,
             ⟨c2.succ, (hy1_sc e c2).mpr hyc2, hinc_q c2 hxc2⟩⟩
    · intro u hu; rcases List.mem_map.mp hu with ⟨e, he, rfl⟩
      rcases hiP e he with ⟨c1, hyc1, hxc1⟩
      exact ⟨c1.succ, (hy1_sc e c1).mpr hyc1, hinc_p c1 hxc1⟩
    · intro u hu; rcases List.mem_map.mp hu with ⟨e, he, rfl⟩
      rcases hiQ e he with ⟨c1, hyc1, hxc1⟩
      exact ⟨c1.succ, (hy1_sc e c1).mpr hyc1, hinc_q c1 hxc1⟩

/-- Attach 1 black leaf onto `w :: bP` on the `p`-face. -/
private lemma HasC2Leaves.add_leaf_P {d p q s r w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2Leaves d p q s r bC (w :: bP) bQ) :
    HasC2Leaves (d + 1) (p + 1) q s (r + 1) bC ((w + 1) :: bP) bQ := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, hfq, hne, hmC, hmP, hmQ, hpw, hiC, hiP, hiQ⟩
  cases uP with
  | nil => simp at hmP
  | cons u0 us =>
    simp only [List.map_cons, List.cons.injEq] at hmP
    rcases hiP u0 (List.mem_cons_self) with ⟨a, hya, hxa⟩
    rcases lift_leaf_at_core hxyz htr hfx hfz hd2 hfp hfq hne hxa with
      ⟨x1, y1, z1, hxyz1, htr1, hfx1, hfy1, hfz1, hfp1, hfq1, hne1, hy1_oL, hy1_sc, hinc_p, hinc_q⟩
    have hoLa : oL y a = w := by rw [← oL_of_sameCycle hya, hmP.1]
    have hfy1' : fullCycleType y1 = ((bC ++ ((w + 1) :: bP) ++ bQ : List ℕ) : Multiset ℕ) := by
      rw [hoLa, hfy] at hfy1
      have h2 : fullCycleType y1 + {w} = ((bC ++ ((w + 1) :: bP) ++ bQ : List ℕ) : Multiset ℕ) + {w} := by
        rw [hfy1]; simp only [← Multiset.coe_add, multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
      exact add_right_cancel h2
    have hpw_rot : (u0 :: (uC ++ us ++ uQ)).Pairwise (fun e1 e2 => ¬ y.SameCycle e1 e2) := by
      have hperm : (uC ++ (u0 :: us) ++ uQ).Perm (u0 :: (uC ++ us ++ uQ)) := by
        rw [List.append_assoc]
        have h1 : (uC ++ u0 :: (us ++ uQ)).Perm (u0 :: (uC ++ (us ++ uQ))) := List.perm_middle
        simp only [List.append_assoc] at h1 ⊢; exact h1
      exact (hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw
    have hpw_head : ∀ v ∈ uC ++ us ++ uQ, ¬ y.SameCycle a v := fun v hv hsc =>
      (List.pairwise_cons.mp hpw_rot).1 v hv (hya.trans hsc)
    have hmap_C : (uC.map Fin.succ).map (oL y1) = bC := by
      rw [← hmC, List.map_map]; refine List.map_congr_left (fun v hv => ?_)
      simp only [Function.comp_def, hy1_oL v,
        hpw_head v (List.mem_append_left uQ (List.mem_append_left us hv)), ↓reduceIte]
    have hmap_us : (us.map Fin.succ).map (oL y1) = bP := by
      rw [← hmP.2, List.map_map]; refine List.map_congr_left (fun v hv => ?_)
      simp only [Function.comp_def, hy1_oL v,
        hpw_head v (List.mem_append_left uQ (List.mem_append_right uC hv)), ↓reduceIte]
    have hmap_Q : (uQ.map Fin.succ).map (oL y1) = bQ := by
      rw [← hmQ, List.map_map]; refine List.map_congr_left (fun v hv => ?_)
      simp only [Function.comp_def, hy1_oL v, hpw_head v (List.mem_append_right (uC ++ us) hv), ↓reduceIte]
    refine ⟨x1, y1, z1, fp.succ, fq.succ, uC.map Fin.succ, u0.succ :: us.map Fin.succ, uQ.map Fin.succ,
      hxyz1, htr1, hfx1, hfy1', hfz1, by omega, hfp1, hfq1, hne1, hmap_C, ?_, hmap_Q, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, hy1_oL u0, hya.symm, ↓reduceIte, hmP.1, hmap_us]
    · have hmap_all : uC.map Fin.succ ++ (u0.succ :: us.map Fin.succ) ++ uQ.map Fin.succ =
          (uC ++ (u0 :: us) ++ uQ).map Fin.succ := by simp [List.map_append]
      rw [hmap_all, List.pairwise_map]
      exact hpw.imp (fun {e1 e2} hne_sc hsc => hne_sc ((hy1_sc e1 e2).mp hsc))
    · intro u hu; rcases List.mem_map.mp hu with ⟨e, he, rfl⟩
      rcases (hiC e he).1 with ⟨c1, hyc1, hxc1⟩
      rcases (hiC e he).2 with ⟨c2, hyc2, hxc2⟩
      exact ⟨⟨c1.succ, (hy1_sc e c1).mpr hyc1, hinc_p c1 hxc1⟩,
             ⟨c2.succ, (hy1_sc e c2).mpr hyc2, hinc_q c2 hxc2⟩⟩
    · intro u hu
      have hu_mem : ∃ e ∈ (u0 :: us), e.succ = u := by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact ⟨u0, List.mem_cons_self, rfl⟩
        · rcases List.mem_map.mp hu' with ⟨e, he, rfl⟩; exact ⟨e, List.mem_cons_of_mem _ he, rfl⟩
      rcases hu_mem with ⟨e, he, rfl⟩
      rcases hiP e he with ⟨c1, hyc1, hxc1⟩
      exact ⟨c1.succ, (hy1_sc e c1).mpr hyc1, hinc_p c1 hxc1⟩
    · intro u hu; rcases List.mem_map.mp hu with ⟨e, he, rfl⟩
      rcases hiQ e he with ⟨c1, hyc1, hxc1⟩
      exact ⟨c1.succ, (hy1_sc e c1).mpr hyc1, hinc_q c1 hxc1⟩

/-- Iterated black-leaf attachment on `bC` along the `p`-face for any `bC ≤ bC'`. -/
private lemma HasC2Leaves.inc_C_p (k : ℕ) :
    ∀ {d p q s r : ℕ} {bC bC' bP bQ : List ℕ},
    List.Forall₂ (· ≤ ·) bC bC' → bC'.sum - bC.sum = k →
    HasC2Leaves d p q s r bC bP bQ →
    HasC2Leaves (d + k) (p + k) q s (r + k) bC' bP bQ := by
  induction k with
  | zero =>
    intro d p q s r bC bC' bP bQ hle hk h
    have heq : bC = bC' := forall₂_le_eq_of_sum_le hle (by omega)
    subst heq; simpa using h
  | succ k ih =>
    intro d p q s r bC bC' bP bQ hle hk h
    have hsum_le := forall₂_le_sum_le hle
    rcases forall₂_le_dec_one hle (by omega) with ⟨bMid, rest, w, hle_mid, hsum_mid, hp_mid, hp_end⟩
    have h1 := ih hle_mid (by omega) h
    have h2 := (h1.perm hp_mid (List.Perm.refl _) (List.Perm.refl _)).add_leaf_C_p
    exact (h2.perm hp_end.symm (List.Perm.refl _) (List.Perm.refl _))

/-- Iterated black-leaf attachment on `bC` along the `q`-face for any `bC ≤ bC'`. -/
private lemma HasC2Leaves.inc_C_q {d p q s r k : ℕ} {bC bC' bP bQ : List ℕ}
    (hle : List.Forall₂ (· ≤ ·) bC bC') (hk : bC'.sum - bC.sum = k)
    (h : HasC2Leaves d p q s r bC bP bQ) :
    HasC2Leaves (d + k) p (q + k) s (r + k) bC' bP bQ :=
  (h.swap_pq.inc_C_p k hle hk).swap_pq

/-- Iterated black-leaf attachment on `bP` along the `p`-face for any `bP ≤ bP'`. -/
private lemma HasC2Leaves.inc_P (k : ℕ) :
    ∀ {d p q s r : ℕ} {bC bP bP' bQ : List ℕ},
    List.Forall₂ (· ≤ ·) bP bP' → bP'.sum - bP.sum = k →
    HasC2Leaves d p q s r bC bP bQ →
    HasC2Leaves (d + k) (p + k) q s (r + k) bC bP' bQ := by
  induction k with
  | zero =>
    intro d p q s r bC bP bP' bQ hle hk h
    have heq : bP = bP' := forall₂_le_eq_of_sum_le hle (by omega)
    subst heq; simpa using h
  | succ k ih =>
    intro d p q s r bC bP bP' bQ hle hk h
    have hsum_le := forall₂_le_sum_le hle
    rcases forall₂_le_dec_one hle (by omega) with ⟨bMid, rest, w, hle_mid, hsum_mid, hp_mid, hp_end⟩
    have h1 := ih hle_mid (by omega) h
    have h2 := (h1.perm (List.Perm.refl _) hp_mid (List.Perm.refl _)).add_leaf_P
    exact (h2.perm (List.Perm.refl _) hp_end.symm (List.Perm.refl _))

/-- Iterated black-leaf attachment on `bQ` along the `q`-face for any `bQ ≤ bQ'`. -/
private lemma HasC2Leaves.inc_Q {d p q s r k : ℕ} {bC bP bQ bQ' : List ℕ}
    (hle : List.Forall₂ (· ≤ ·) bQ bQ') (hk : bQ'.sum - bQ.sum = k)
    (h : HasC2Leaves d p q s r bC bP bQ) :
    HasC2Leaves (d + k) p (q + k) s (r + k) bC bP bQ' :=
  (h.swap_pq.inc_P k hle hk).swap_pq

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

-- Write your proof section here (keep 'end <namespace>' at the bottom).

/-! ### Section 1C: 3-Face `HasC2Theta` Forward-Growth Engine -/

/-- General edge subdivision: subdivides a `2`-cycle `(u, v = z u)` of `z` separating two
    distinct faces `fp` (`x.SameCycle v fp`) and `fq` (`x.SameCycle u fq`), adding a degree-`2`
    white vertex `{0, 1}` touching `fp'` and `fq'` while preserving every other face `f`. -/
private lemma subdiv_edge_gen {d p q : ℕ} {a_rem : Multiset ℕ}
    {x y z : Perm (Fin d)} {fp fq u : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = p ::ₘ q ::ₘ a_rem)
    (hfz : fullCycleType z = Multiset.replicate (d / 2) 2)
    (hfp : oL x fp = p) (hfq : oL x fq = q) (hne : ¬ x.SameCycle fp fq)
    (hxu_fq : x.SameCycle u fq) (hxv_fp : x.SameCycle (z u) fp) :
    ∃ (x' y' z' : Perm (Fin (d + 2))),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = (p + 1) ::ₘ (q + 1) ::ₘ a_rem ∧
      fullCycleType y' = 2 ::ₘ fullCycleType y ∧
      fullCycleType z' = Multiset.replicate ((d + 2) / 2) 2 ∧
      oL x' fp.succ.succ = p + 1 ∧ oL x' fq.succ.succ = q + 1 ∧
      (∀ f : Fin d, ¬ x.SameCycle fp f → ¬ x.SameCycle fq f → oL x' f.succ.succ = oL x f) ∧
      (∀ i j : Fin d, x'.SameCycle i.succ.succ j.succ.succ ↔ x.SameCycle i j) ∧
      (∀ i j : Fin d, y'.SameCycle i.succ.succ j.succ.succ ↔ y.SameCycle i j) ∧
      (∀ i : Fin d, oL y' i.succ.succ = oL y i) ∧
      (∀ i : Fin d, ¬ y'.SameCycle 0 i.succ.succ) ∧
      oL y' 0 = 2 ∧
      (∃ a, y'.SameCycle 0 a ∧ x'.SameCycle (y' a) fp.succ.succ) ∧
      (∃ a, y'.SameCycle 0 a ∧ x'.SameCycle (y' a) fq.succ.succ) ∧
      (∀ i : Fin d, y' i.succ.succ = (y i).succ.succ) ∧
      (∀ i : Fin d, ¬ z.SameCycle u i → z' i.succ.succ = (z i).succ.succ) ∧
      x'.SameCycle u.succ.succ fq.succ.succ ∧ x'.SameCycle (z' u.succ.succ) fp.succ.succ := by
  have hzu_2 : oL z u = 2 := by
    have hm := oL_mem_fullCycleType z u
    rw [hfz, Multiset.mem_replicate] at hm; exact hm.2
  rcases perm_apply_apply_of_oL_two hzu_2 with ⟨hzzu, huv_ne⟩
  let v : Fin d := z u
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
      · rw [hiu]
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
        rw [hiu]; simp only [Perm.mul_apply, hzu', hy10, hz0v]; rfl
      · by_cases hiv : i = v
        · refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hz' hy') hz', ?_⟩
          have hzv' : z' (s2 v) = 0 := by
            simp only [z', t, Perm.mul_apply]
            rw [swap_apply_of_ne_of_ne (hs2_ne1 v) huv_s,
              swap_apply_of_ne_of_ne (hs2_ne0 v) huv_s, hz0_s, hzzu, swap_apply_right]
          rw [hiv]; simp only [Perm.mul_apply, hzv', hy01, hz1u]; exact congrArg s2 hzzu.symm
        · have hzi_ne_u : z i ≠ u := fun h => hiv (z.injective (by rw [h]; exact hzzu.symm))
          refine ⟨z', hz', ?_⟩
          simp only [z', t, Perm.mul_apply]
          rw [swap_apply_of_ne_of_ne (hs2_ne1 i) (fun h => hiu (hs2_inj h)),
            swap_apply_of_ne_of_ne (hs2_ne0 i) (fun h => hiu (hs2_inj h)),
            hz0_s, swap_apply_of_ne_of_ne (hs2_ne0 (z i)) (fun h => hzi_ne_u (hs2_inj h))]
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
  have hx0_sc : ∀ i j : Fin d, x0.SameCycle (s2 i) (s2 j) ↔ x.SameCycle i j := fun i j => by
    simp only [x0, s2, ext0_sameCycle_succ]
  have hx0_n0 : ∀ i : Fin d, ¬ x0.SameCycle (s2 i) 0 := fun i => ext0_not_sameCycle_zero (ext0 x) i.succ
  have hx0_n1 : ∀ i : Fin d, ¬ x0.SameCycle (s2 i) 1 := fun i h => by
    rw [h1_eq] at h; exact ext0_not_sameCycle_zero x i ((ext0_sameCycle_succ (ext0 x) i.succ 0).mp h)
  have hx0_n01 : ¬ x0.SameCycle 0 1 := fun h => by
    rw [h1_eq] at h; exact ext0_not_sameCycle_zero (ext0 x) 0 h.symm
  have hx0_oL : ∀ i : Fin d, oL x0 (s2 i) = oL x i := fun i => by simp only [x0, s2, ext0_oL_succ]
  have hx0_oL0 : oL x0 0 = 1 := ext0_oL_zero _
  have hx0_oL1 : oL x0 1 = 1 := by rw [h1_eq]; simp only [x0, ext0_oL_succ, ext0_oL_zero]
  have hnuv : ¬ x0.SameCycle (s2 u) (s2 v) := fun hc =>
    hne (hxv_fp.symm.trans (((hx0_sc u v).mp hc).symm.trans hxu_fq))
  have hn0v : ¬ x0.SameCycle 0 (s2 v) := fun hc => hx0_n0 v hc.symm
  let x1 : Perm (Fin (d + 2)) := swap (s2 u) 0 * x0
  have hx1_n1 : ¬ x1.SameCycle (s2 v) 1 := fun hsc =>
    hx0_n1 v ((sameCycle_swap_mul_other x0 hnuv hn0v (y := 1)).mp hsc)
  have hfx1_eq : fullCycleType x1 = p ::ₘ (q + 1) ::ₘ (a_rem + {1}) := by
    have h := fullCycleType_swap_mul x0 (hx0_n0 u)
    have hct0 : fullCycleType x0 = fullCycleType x + {1} + {1} := by simp only [x0, ext0_fullCycleType]
    rw [hct0, hfx, hx0_oL, hx0_oL0, oL_of_sameCycle hxu_fq, hfq] at h
    have hpair : ({q, 1} : Multiset ℕ) = {q} + {1} := rfl
    rw [hpair] at h
    have hadd : fullCycleType x1 + ({q} + {1}) = (p ::ₘ (q + 1) ::ₘ (a_rem + {1})) + ({q} + {1}) := by
      rw [h]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hadd
  have hx'_eq : x' = swap (s2 v) 1 * x1 := mul_assoc _ _ _
  have hfx' : fullCycleType x' = (p + 1) ::ₘ (q + 1) ::ₘ a_rem := by
    have h := fullCycleType_swap_mul x1 hx1_n1
    have hoLv : oL x1 (s2 v) = p := by
      rw [oL_swap_mul_other x0 hnuv hn0v, hx0_oL, oL_of_sameCycle hxv_fp, hfp]
    have hoL1 : oL x1 1 = 1 := by
      rw [oL_swap_mul_other x0 (hx0_n1 u) hx0_n01, hx0_oL1]
    rw [hoLv, hoL1, hfx1_eq] at h
    have hpair : ({p, 1} : Multiset ℕ) = {p} + {1} := rfl
    rw [hpair] at h
    have hadd : fullCycleType x' + ({p} + {1}) = ((p + 1) ::ₘ (q + 1) ::ₘ a_rem) + ({p} + {1}) := by
      rw [hx'_eq, h]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hadd
  have hny01 : ¬ y0.SameCycle 0 1 := fun h => by
    rw [h1_eq] at h; exact ext0_not_sameCycle_zero (ext0 y) 0 h.symm
  have hy0_oL1 : oL y0 1 = 1 := by rw [h1_eq]; simp only [y0, ext0_oL_succ, ext0_oL_zero]
  have hfy' : fullCycleType y' = 2 ::ₘ fullCycleType y := by
    have h := fullCycleType_mul_swap y0 hny01
    have hct0 : fullCycleType y0 = fullCycleType y + {1} + {1} := by simp only [y0, ext0_fullCycleType]
    rw [hct0, ext0_oL_zero, hy0_oL1] at h
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at h
    have hadd : fullCycleType y' + ({1} + {1}) = (2 ::ₘ fullCycleType y) + ({1} + {1}) := by
      rw [h]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hadd
  have hfz' : fullCycleType z' = Multiset.replicate ((d + 2) / 2) 2 := by
    let z1 : Perm (Fin (d + 2)) := t * z0 * t
    have hct1 : fullCycleType z1 = fullCycleType z + {1} + {1} := by
      have : z1 = t * z0 * t⁻¹ := by simp [z1, t]
      rw [this, fullCycleType_conj]; simp only [z0, ext0_fullCycleType]
    have hz1_1 : z1 1 = 1 := by
      simp only [z1, t, Perm.mul_apply, swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm, hz0_1]
    have hz1_u : z1 (s2 u) = s2 u := by
      simp only [z1, t, Perm.mul_apply, swap_apply_right, hz0_0, swap_apply_left]
    have hz1_n1u : ¬ z1.SameCycle 1 (s2 u) := by
      intro hsc; exact (hs2_ne1 u).symm (hsc.eq_of_left hz1_1)
    have h := fullCycleType_mul_swap z1 hz1_n1u
    rw [hct1, hfz, (oL_eq_one_iff z1 1).mpr hz1_1, (oL_eq_one_iff z1 (s2 u)).mpr hz1_u] at h
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at h
    have hadd : fullCycleType z' + ({1} + {1}) = (2 ::ₘ Multiset.replicate (d / 2) 2) + ({1} + {1}) := by
      have hz'_eq : z' = z1 * swap 1 (s2 u) := rfl
      rw [hz'_eq, h]; simp only [← Multiset.singleton_add]; abel
    have h3 := add_right_cancel hadd
    have hdiv : (d + 2) / 2 = d / 2 + 1 := by omega
    rw [hdiv, Multiset.replicate_succ]; exact h3
  have hy'_sc_s : ∀ i j : Fin d, y'.SameCycle (s2 i) (s2 j) ↔ y.SameCycle i j := by
    intro i j
    have hni0 : ¬ y0.SameCycle 0 (s2 i) := fun h => ext0_not_sameCycle_zero (ext0 y) i.succ h.symm
    have hni1 : ¬ y0.SameCycle 1 (s2 i) := fun h => by
      rw [h1_eq] at h; exact ext0_not_sameCycle_zero y i ((ext0_sameCycle_succ (ext0 y) 0 i.succ).mp h).symm
    rw [sameCycle_mul_swap_other y0 hni0 hni1]; simp only [y0, s2, ext0_sameCycle_succ]
  have hy'_n0_s : ∀ i : Fin d, ¬ y'.SameCycle 0 (s2 i) := by
    intro i hsc
    rcases (sameCycle_mul_swap y0 hny01 (s2 i)).mp hsc with h0 | h1
    · exact ext0_not_sameCycle_zero (ext0 y) i.succ h0.symm
    · rw [h1_eq] at h1; exact ext0_not_sameCycle_zero y i ((ext0_sameCycle_succ (ext0 y) 0 i.succ).mp h1).symm
  have hy'_oL_0 : oL y' 0 = 2 := by rw [oL_mul_swap_left y0 hny01, ext0_oL_zero, hy0_oL1]
  have hy'_oL_s : ∀ i : Fin d, oL y' (s2 i) = oL y i := by
    intro i
    have hni0 : ¬ y0.SameCycle 0 (s2 i) := fun h => ext0_not_sameCycle_zero (ext0 y) i.succ h.symm
    have hni1 : ¬ y0.SameCycle 1 (s2 i) := fun h => by
      rw [h1_eq] at h; exact ext0_not_sameCycle_zero y i ((ext0_sameCycle_succ (ext0 y) 0 i.succ).mp h).symm
    rw [oL_mul_swap_other y0 hni0 hni1]; simp only [y0, s2, ext0_oL_succ]
  have hx1_ni1 : ∀ i : Fin d, ¬ x1.SameCycle 1 (s2 i) := fun i hc =>
    hx0_n1 i ((sameCycle_swap_mul_other x0 (hx0_n1 u) hx0_n01 (y := s2 i)).mp hc).symm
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
        exact ⟨fun hj => hj.elim (fun h => hsc.symm.trans h) (fun h => absurd h (hx1_ni1 j)),
               fun hij => Or.inl (hsc.trans hij)⟩
      · exact sameCycle_swap_mul_other x1 hsc (hx1_ni1 i) (y := s2 j)
    exact h2.trans h1
  have hx'_fp : oL x' (s2 fp) = p + 1 := by
    have hsc : x'.SameCycle (s2 v) (s2 fp) := (hx'_sc_s v fp).mpr hxv_fp
    rw [← oL_of_sameCycle hsc, hx'_eq, oL_swap_mul_left x1 hx1_n1]
    have hoLv : oL x1 (s2 v) = p := by
      rw [oL_swap_mul_other x0 hnuv hn0v, hx0_oL, oL_of_sameCycle hxv_fp, hfp]
    have hoL1 : oL x1 1 = 1 := by rw [oL_swap_mul_other x0 (hx0_n1 u) hx0_n01, hx0_oL1]
    omega
  have hx'_fq : oL x' (s2 fq) = q + 1 := by
    have hsc1 : x1.SameCycle (s2 u) (s2 fq) := by
      simp only [x1, x0, s2, sameCycle_swap_zero_mul_iff, ext0_sameCycle_succ]; exact hxu_fq
    have hne_vq : ¬ x1.SameCycle (s2 v) (s2 fq) := fun hc => by
      have : x.SameCycle v fq := by
        simpa [x1, x0, s2, sameCycle_swap_zero_mul_iff, ext0_sameCycle_succ] using hc
      exact hne (hxv_fp.symm.trans this)
    rw [hx'_eq, oL_swap_mul_other x1 hne_vq (hx1_ni1 fq), ← oL_of_sameCycle hsc1,
      oL_swap_mul_left x0 (hx0_n0 u), hx0_oL, hx0_oL0, oL_of_sameCycle hxu_fq, hfq]
  have hx'_other : ∀ f : Fin d, ¬ x.SameCycle fp f → ¬ x.SameCycle fq f → oL x' (s2 f) = oL x f := by
    intro f hnf_p hnf_q
    have hne_vf : ¬ x1.SameCycle (s2 v) (s2 f) := fun hc => by
      have : x.SameCycle v f := by
        simpa [x1, x0, s2, sameCycle_swap_zero_mul_iff, ext0_sameCycle_succ] using hc
      exact hnf_p (hxv_fp.symm.trans this)
    have hne_uf : ¬ x0.SameCycle (s2 u) (s2 f) := fun hc =>
      hnf_q (hxu_fq.symm.trans ((hx0_sc u f).mp hc))
    rw [hx'_eq, oL_swap_mul_other x1 hne_vf (hx1_ni1 f),
      oL_swap_mul_other x0 hne_uf (fun hc => hx0_n0 f hc.symm), hx0_oL]
  have hx'_1_fp : x'.SameCycle 1 (s2 fp) := by
    have h1 : x'.SameCycle (s2 v) 1 := (sameCycle_swap_mul x1 hx1_n1 1).mpr (Or.inr (SameCycle.refl _ 1))
    exact h1.symm.trans ((hx'_sc_s v fp).mpr hxv_fp)
  have hx'_0_fq : x'.SameCycle 0 (s2 fq) := by
    have h0u : x1.SameCycle (s2 u) 0 := (sameCycle_swap_mul x0 (hx0_n0 u) 0).mpr (Or.inr (SameCycle.refl _ 0))
    have h0q : x1.SameCycle 0 (s2 fq) := h0u.symm.trans (by
      simp only [x1, x0, s2, sameCycle_swap_zero_mul_iff, ext0_sameCycle_succ]; exact hxu_fq)
    have hne_v0 : ¬ x1.SameCycle (s2 v) 0 := fun hc => by
      have : x.SameCycle v u := by
        simpa [x1, x0, s2, sameCycle_swap_zero_mul_iff, ext0_sameCycle_succ] using (hc.trans h0u.symm)
      exact hne (hxv_fp.symm.trans (this.trans hxu_fq))
    exact (sameCycle_swap_mul_other x1 hne_v0 (fun hc => hx1_ni1 u (hc.trans h0u.symm)) (y := s2 fq)).mpr h0q
  have hzu' : z' (s2 u) = 1 := by
    simp only [z', t, Perm.mul_apply]
    rw [swap_apply_right, swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm, hz0_1,
      swap_apply_of_ne_of_ne h10 (hs2_ne1 u).symm]
  refine ⟨x', y', z', hmul, htr', hfx', hfy', hfz', hx'_fp, hx'_fq, hx'_other,
    hx'_sc_s, hy'_sc_s, hy'_oL_s, hy'_n0_s, hy'_oL_0,
    ⟨0, SameCycle.refl _ 0, by simpa [y', hy0_1] using hx'_1_fp⟩,
    ⟨1, ⟨1, by simp only [zpow_one, y', Perm.mul_apply, swap_apply_left, hy0_1]⟩,
     by simpa [y', hy0_0] using hx'_0_fq⟩,
    fun i => by
      change y' (s2 i) = s2 (y i)
      simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne (hs2_ne0 i) (hs2_ne1 i), hy0_s],
    ?_, (hx'_sc_s u fq).mpr hxu_fq, by rw [hzu']; exact hx'_1_fp⟩
  · intro i hni
    have hiu : i ≠ u := fun h => hni (h ▸ SameCycle.refl z u)
    have hiv : i ≠ v := fun h => hni (h ▸ ⟨1, by simp [v]⟩)
    have hzi_ne_u : z i ≠ u := fun h => hiv (z.injective (by rw [h]; exact hzzu.symm))
    simp only [z', t, Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne (hs2_ne1 i) (fun h => hiu (hs2_inj h)),
      swap_apply_of_ne_of_ne (hs2_ne0 i) (fun h => hiu (hs2_inj h)),
      hz0_s, swap_apply_of_ne_of_ne (hs2_ne0 (z i)) (fun h => hzi_ne_u (hs2_inj h))]

/-- General loop lift (`lift_opA 0 ∘ lift_opW a`) for arbitrary face remainder `a_rem`. -/
private lemma lift_loop_gen {d p : ℕ} {a_rem : Multiset ℕ} {x y z : Perm (Fin d)} {fp a : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = p ::ₘ a_rem)
    (hfz : fullCycleType z = Multiset.replicate (d / 2) 2)
    (hfp : oL x fp = p) (hxa : x.SameCycle (y a) fp) :
    ∃ (x2 y2 z2 : Perm (Fin (d + 2))),
      x2 * y2 * z2 = 1 ∧ Transitive x2 y2 z2 ∧
      fullCycleType x2 = (p + 1) ::ₘ (a_rem + {1}) ∧
      fullCycleType y2 + {oL y a} = fullCycleType y + {oL y a + 2} ∧
      fullCycleType z2 = Multiset.replicate ((d + 2) / 2) 2 ∧
      oL x2 fp.succ.succ = p + 1 ∧
      (∀ f : Fin d, ¬ x.SameCycle fp f → oL x2 f.succ.succ = oL x f) ∧
      (∀ i j : Fin d, x2.SameCycle i.succ.succ j.succ.succ ↔ x.SameCycle i j) ∧
      (∀ e : Fin d, oL y2 e.succ.succ = if y.SameCycle a e then oL y e + 2 else oL y e) ∧
      (∀ e1 e2 : Fin d, y2.SameCycle e1.succ.succ e2.succ.succ ↔ y.SameCycle e1 e2) ∧
      (∀ e : Fin d, x.SameCycle (y e) fp → x2.SameCycle (y2 e.succ.succ) fp.succ.succ) ∧
      (∀ f : Fin d, ¬ x.SameCycle fp f → ∀ e : Fin d, x.SameCycle (y e) f →
        x2.SameCycle (y2 e.succ.succ) f.succ.succ) := by
  rcases lift_opW hxyz htr a with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy1_0, hz1_0, hy1_a0,
    hy1_other, hy1_same, _⟩
  let x1 := ext0 x * swap (y a).succ (0 : Fin (d + 1))
  let y1 := ext0 y * swap a.succ (0 : Fin (d + 1))
  let z1 := ext0 z
  have hx1_sc : ∀ i j : Fin d, x1.SameCycle i.succ j.succ ↔ x.SameCycle i j :=
    fun i j => sameCycle_mul_swap_zero_iff x (y a) i j
  have hx1_0_fp : x1.SameCycle 0 fp.succ :=
    ((sameCycle_mul_swap (ext0 x) (ext0_not_sameCycle_zero x (y a)) 0).mpr
      (Or.inr (SameCycle.refl _ 0))).symm.trans ((hx1_sc (y a) fp).mpr hxa)
  have hx1_fp : oL x1 fp.succ = p + 1 := by
    have hsc : x1.SameCycle (y a).succ fp.succ := (hx1_sc (y a) fp).mpr hxa
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y a)),
      ext0_oL_succ, ext0_oL_zero, oL_of_sameCycle hxa, hfp]
  have hx1_other : ∀ f : Fin d, ¬ x.SameCycle fp f → oL x1 f.succ = oL x f := by
    intro f hnf
    have hn : ¬ (ext0 x).SameCycle (y a).succ f.succ := fun hc =>
      hnf (hxa.symm.trans ((ext0_sameCycle_succ x (y a) f).mp hc))
    rw [oL_mul_swap_other (ext0 x) hn (fun hc => ext0_not_sameCycle_zero x f hc.symm), ext0_oL_succ]
  have hfx1' : fullCycleType x1 = (p + 1) ::ₘ a_rem := by
    have h1 := hfx1; rw [oL_of_sameCycle hxa, hfp, hfx] at h1
    have h2 : fullCycleType x1 + {p} = ((p + 1) ::ₘ a_rem) + {p} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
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
    exact ⟨fun ⟨k, hk⟩ => ⟨k, by rw [conj_zpow] at hk; have := congrArg (fun w => t2⁻¹ w) hk; simpa [Perm.mul_apply] using this⟩,
           fun ⟨k, hk⟩ => ⟨k, by rw [conj_zpow]; simp [Perm.mul_apply, hk]⟩⟩
  have hx2_sc_s : ∀ i j : Fin d, x2.SameCycle i.succ.succ j.succ.succ ↔ x.SameCycle i j := fun i j => by
    rw [← ht2_s i, ← ht2_s j, hx2_conj, ext0_sameCycle_succ, hx1_sc]
  have hx2_oL_s : ∀ i : Fin d, oL x2 i.succ.succ = oL x1 i.succ := by
    intro i
    have hcard : (orbSet x2 i.succ.succ).card = (orbSet (ext0 x1) i.succ.succ).card := by
      refine Finset.card_bij (fun w _ => t2 w) (fun w hw => ?_) (fun _ _ _ _ h => t2.injective h)
        (fun w hw => ⟨t2 w, ?_, by simp [t2]⟩)
      · rw [mem_orbSet] at hw ⊢; rw [← ht2_s i] at hw; exact (hx2_conj _ _).mp (by simpa [t2] using hw)
      · rw [mem_orbSet] at hw ⊢; rw [← ht2_s i]; exact (hx2_conj _ _).mpr hw
    change (orbSet x2 i.succ.succ).card = oL x1 i.succ
    rw [hcard]; exact ext0_oL_succ x1 i.succ
  have hfx2' : fullCycleType x2 = (p + 1) ::ₘ (a_rem + {1}) := by
    rw [hfx2, hfx1']; simp only [← Multiset.singleton_add]; abel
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
    by rw [hx2_oL_s, hx1_fp], fun f hnf => by rw [hx2_oL_s, hx1_other f hnf],
    hx2_sc_s, ?_, ?_, ?_, ?_⟩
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
      have hy2e : y2 e.succ.succ = (y e).succ.succ := by simp [y2, ext0_succ, hy1e, ht2_s]
      rw [hy2e]; exact (hx2_sc_s (y e) fp).mpr hxe
  · intro f hnf e hxe
    have hea : e ≠ a := fun h => hnf (hxa.symm.trans (h ▸ hxe))
    have hy1e : y1 e.succ = (y e).succ := by
      simp [y1, ext0_succ, swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
    have hy2e : y2 e.succ.succ = (y e).succ.succ := by simp [y2, ext0_succ, hy1e, ht2_s]
    rw [hy2e]; exact (hx2_sc_s (y e) f).mpr hxe

/-- General pendant lift (`lift_opB 0 ∘ lift_opW a`) for arbitrary face remainder `a_rem`. -/
private lemma lift_pendant_gen {d p : ℕ} {a_rem : Multiset ℕ} {x y z : Perm (Fin d)} {fp a : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = p ::ₘ a_rem)
    (hfz : fullCycleType z = Multiset.replicate (d / 2) 2)
    (hfp : oL x fp = p) (hxa : x.SameCycle (y a) fp) :
    ∃ (x2 y2 z2 : Perm (Fin (d + 2))),
      x2 * y2 * z2 = 1 ∧ Transitive x2 y2 z2 ∧
      fullCycleType x2 = (p + 2) ::ₘ a_rem ∧
      fullCycleType y2 + {oL y a} = fullCycleType y + {oL y a + 1} + {1} ∧
      fullCycleType z2 = Multiset.replicate ((d + 2) / 2) 2 ∧
      oL x2 fp.succ.succ = p + 2 ∧
      (∀ f : Fin d, ¬ x.SameCycle fp f → oL x2 f.succ.succ = oL x f) ∧
      (∀ i j : Fin d, x2.SameCycle i.succ.succ j.succ.succ ↔ x.SameCycle i j) ∧
      oL y2 0 = 1 ∧ x2.SameCycle (y2 0) fp.succ.succ ∧
      (∀ e : Fin d, ¬ y2.SameCycle 0 e.succ.succ) ∧
      (∀ e : Fin d, oL y2 e.succ.succ = if y.SameCycle a e then oL y e + 1 else oL y e) ∧
      (∀ e1 e2 : Fin d, y2.SameCycle e1.succ.succ e2.succ.succ ↔ y.SameCycle e1 e2) ∧
      (∀ e : Fin d, x.SameCycle (y e) fp → x2.SameCycle (y2 e.succ.succ) fp.succ.succ) ∧
      (∀ f : Fin d, ¬ x.SameCycle fp f → ∀ e : Fin d, x.SameCycle (y e) f →
        x2.SameCycle (y2 e.succ.succ) f.succ.succ) := by
  rcases lift_opW hxyz htr a with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy1_0, hz1_0, hy1_a0,
    hy1_other, hy1_same, _⟩
  let x1 := ext0 x * swap (y a).succ (0 : Fin (d + 1))
  let y1 := ext0 y * swap a.succ (0 : Fin (d + 1))
  let z1 := ext0 z
  have hx1_sc : ∀ i j : Fin d, x1.SameCycle i.succ j.succ ↔ x.SameCycle i j :=
    fun i j => sameCycle_mul_swap_zero_iff x (y a) i j
  have hx1_0_fp : x1.SameCycle 0 fp.succ :=
    ((sameCycle_mul_swap (ext0 x) (ext0_not_sameCycle_zero x (y a)) 0).mpr
      (Or.inr (SameCycle.refl _ 0))).symm.trans ((hx1_sc (y a) fp).mpr hxa)
  have hx1_fp : oL x1 fp.succ = p + 1 := by
    have hsc : x1.SameCycle (y a).succ fp.succ := (hx1_sc (y a) fp).mpr hxa
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y a)),
      ext0_oL_succ, ext0_oL_zero, oL_of_sameCycle hxa, hfp]
  have hx1_other : ∀ f : Fin d, ¬ x.SameCycle fp f → oL x1 f.succ = oL x f := by
    intro f hnf
    have hn : ¬ (ext0 x).SameCycle (y a).succ f.succ := fun hc =>
      hnf (hxa.symm.trans ((ext0_sameCycle_succ x (y a) f).mp hc))
    rw [oL_mul_swap_other (ext0 x) hn (fun hc => ext0_not_sameCycle_zero x f hc.symm), ext0_oL_succ]
  have hfx1' : fullCycleType x1 = (p + 1) ::ₘ a_rem := by
    have h1 := hfx1; rw [oL_of_sameCycle hxa, hfp, hfx] at h1
    have h2 : fullCycleType x1 + {p} = ((p + 1) ::ₘ a_rem) + {p} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hy1_0_eq : y1 0 = (y a).succ := by
    simp only [y1, Perm.mul_apply, swap_apply_right, ext0_succ]
  have hx1_y10_fp : x1.SameCycle (y1 0) fp.succ := by
    rw [hy1_0_eq]; exact (hx1_sc (y a) fp).mpr hxa
  rcases lift_opB hxyz1 htr1 (0 : Fin (d + 1)) with ⟨hxyz2, htr2, hfx2, hfy2, hfz2,
    hy2_0, _, _, _, _, hy2_succ⟩
  let x2 := ext0 x1 * swap (y1 0).succ (0 : Fin (d + 2))
  let y2 := ext0 y1
  let z2 := swap (0 : Fin (d + 1)).succ (0 : Fin (d + 2)) * ext0 z1
  have hx2_sc1 : ∀ i j : Fin (d + 1), x2.SameCycle i.succ j.succ ↔ x1.SameCycle i j :=
    fun i j => sameCycle_mul_swap_zero_iff x1 (y1 0) i j
  have hx2_sc_s : ∀ i j : Fin d, x2.SameCycle i.succ.succ j.succ.succ ↔ x.SameCycle i j :=
    fun i j => (hx2_sc1 i.succ j.succ).trans (hx1_sc i j)
  have hx2_fp : oL x2 fp.succ.succ = p + 2 := by
    have hsc : x2.SameCycle (y1 0).succ fp.succ.succ := (hx2_sc1 (y1 0) fp.succ).mpr hx1_y10_fp
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 x1) (ext0_not_sameCycle_zero x1 (y1 0)),
      ext0_oL_succ, ext0_oL_zero, oL_of_sameCycle hx1_y10_fp, hx1_fp]
  have hx2_other : ∀ f : Fin d, ¬ x.SameCycle fp f → oL x2 f.succ.succ = oL x f := by
    intro f hnf
    have hn : ¬ (ext0 x1).SameCycle (y1 0).succ f.succ.succ := fun hc => by
      have : x1.SameCycle (y1 0) f.succ := (ext0_sameCycle_succ x1 (y1 0) f.succ).mp hc
      exact hnf ((hx1_sc fp f).mp (hx1_y10_fp.symm.trans this))
    rw [oL_mul_swap_other (ext0 x1) hn (fun hc => ext0_not_sameCycle_zero x1 f.succ hc.symm),
      ext0_oL_succ, hx1_other f hnf]
  have hfx2' : fullCycleType x2 = (p + 2) ::ₘ a_rem := by
    have h2 := hfx2; rw [oL_of_sameCycle hx1_y10_fp, hx1_fp, hfx1'] at h2
    have h3 : fullCycleType x2 + {p + 1} = ((p + 2) ::ₘ a_rem) + {p + 1} := by
      rw [h2]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h3
  have hfy2' : fullCycleType y2 + {oL y a} = fullCycleType y + {oL y a + 1} + {1} := by
    rw [hfy2]; calc (fullCycleType y1 + {1}) + {oL y a}
      _ = (fullCycleType y1 + {oL y a}) + {1} := by abel
      _ = fullCycleType y + {oL y a + 1} + {1} := by rw [hfy1]
  have hfz2' : fullCycleType z2 = Multiset.replicate ((d + 2) / 2) 2 := by
    have h2 := hfz2; rw [hz1_0, hfz1, hfz] at h2
    have h3 : fullCycleType z2 + {1} = (2 ::ₘ Multiset.replicate (d / 2) 2) + {1} := by
      rw [h2]; simp only [← Multiset.singleton_add]; abel
    have h4 := add_right_cancel h3
    have hdiv : (d + 2) / 2 = d / 2 + 1 := by omega
    rw [hdiv, Multiset.replicate_succ]; exact h4
  refine ⟨x2, y2, z2, hxyz2, htr2, hfx2', hfy2', hfz2', hx2_fp, hx2_other, hx2_sc_s,
    hy2_0, ?_, fun e hc => ext0_not_sameCycle_zero y1 e.succ hc.symm, ?_, ?_, ?_, ?_⟩
  · have hy20 : y2 0 = 0 := ext0_zero y1
    rw [hy20]
    have h0 : x2.SameCycle (y1 0).succ 0 :=
      (sameCycle_mul_swap (ext0 x1) (ext0_not_sameCycle_zero x1 (y1 0)) 0).mpr (Or.inr (SameCycle.refl _ 0))
    exact h0.symm.trans ((hx2_sc1 (y1 0) fp.succ).mpr hx1_y10_fp)
  · intro e
    rw [(hy2_succ e.succ).1]
    by_cases hsc : y.SameCycle a e
    · simp only [hsc, ↓reduceIte]; exact (hy1_same e hsc).1
    · simp only [hsc, ↓reduceIte]; exact (hy1_other e hsc).1
  · intro e1 e2
    rw [(hy2_succ e1.succ).2 e2.succ]
    exact sameCycle_mul_swap_zero_iff y a e1 e2
  · intro e hxe
    by_cases hea : e = a
    · subst hea
      have hy2e : y2 e.succ.succ = (0 : Fin (d + 1)).succ := by
        simp only [y2, y1, ext0_succ, Perm.mul_apply, swap_apply_left, ext0_zero]
      rw [hy2e]; exact (hx2_sc1 0 fp.succ).mpr hx1_0_fp
    · have hy1e : y1 e.succ = (y e).succ := by
        simp [y1, ext0_succ, swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
      have hy2e : y2 e.succ.succ = (y e).succ.succ := by simp [y2, ext0_succ, hy1e]
      rw [hy2e]; exact (hx2_sc_s (y e) fp).mpr hxe
  · intro f hnf e hxe
    have hea : e ≠ a := fun h => hnf (hxa.symm.trans (h ▸ hxe))
    have hy1e : y1 e.succ = (y e).succ := by
      simp [y1, ext0_succ, swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
    have hy2e : y2 e.succ.succ = (y e).succ.succ := by simp [y2, ext0_succ, hy1e]
    rw [hy2e]; exact (hx2_sc_s (y e) f).mpr hxe

/-- General black-leaf lift (`lift_opW a`) for arbitrary face remainder `a_rem`. -/
private lemma lift_leaf_gen {d p r : ℕ} {a_rem : Multiset ℕ} {x y z : Perm (Fin d)} {fp a : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = p ::ₘ a_rem)
    (hfz : fullCycleType z = Multiset.replicate ((d - r) / 2) 2 + Multiset.replicate r 1)
    (hd2 : 2 * ((d - r) / 2) + r = d)
    (hfp : oL x fp = p) (hxa : x.SameCycle (y a) fp) :
    ∃ (x1 y1 z1 : Perm (Fin (d + 1))),
      x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
      fullCycleType x1 = (p + 1) ::ₘ a_rem ∧
      fullCycleType y1 + {oL y a} = fullCycleType y + {oL y a + 1} ∧
      fullCycleType z1 = Multiset.replicate (((d + 1) - (r + 1)) / 2) 2 + Multiset.replicate (r + 1) 1 ∧
      oL x1 fp.succ = p + 1 ∧
      (∀ f : Fin d, ¬ x.SameCycle fp f → oL x1 f.succ = oL x f) ∧
      (∀ i j : Fin d, x1.SameCycle i.succ j.succ ↔ x.SameCycle i j) ∧
      (∀ e : Fin d, oL y1 e.succ = if y.SameCycle a e then oL y e + 1 else oL y e) ∧
      (∀ e1 e2 : Fin d, y1.SameCycle e1.succ e2.succ ↔ y.SameCycle e1 e2) ∧
      (∀ e : Fin d, x.SameCycle (y e) fp → x1.SameCycle (y1 e.succ) fp.succ) ∧
      (∀ f : Fin d, ¬ x.SameCycle fp f → ∀ e : Fin d, x.SameCycle (y e) f →
        x1.SameCycle (y1 e.succ) f.succ) := by
  rcases lift_opW hxyz htr a with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, _, _, hy1_other, hy1_same, _⟩
  let x1 := ext0 x * swap (y a).succ (0 : Fin (d + 1))
  let y1 := ext0 y * swap a.succ (0 : Fin (d + 1))
  let z1 := ext0 z
  have hx1_sc : ∀ i j : Fin d, x1.SameCycle i.succ j.succ ↔ x.SameCycle i j :=
    fun i j => sameCycle_mul_swap_zero_iff x (y a) i j
  have hx1_0_fp : x1.SameCycle 0 fp.succ :=
    ((sameCycle_mul_swap (ext0 x) (ext0_not_sameCycle_zero x (y a)) 0).mpr
      (Or.inr (SameCycle.refl _ 0))).symm.trans ((hx1_sc (y a) fp).mpr hxa)
  have hx1_fp : oL x1 fp.succ = p + 1 := by
    have hsc : x1.SameCycle (y a).succ fp.succ := (hx1_sc (y a) fp).mpr hxa
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y a)),
      ext0_oL_succ, ext0_oL_zero, oL_of_sameCycle hxa, hfp]
  have hx1_other : ∀ f : Fin d, ¬ x.SameCycle fp f → oL x1 f.succ = oL x f := by
    intro f hnf
    have hn : ¬ (ext0 x).SameCycle (y a).succ f.succ := fun hc =>
      hnf (hxa.symm.trans ((ext0_sameCycle_succ x (y a) f).mp hc))
    rw [oL_mul_swap_other (ext0 x) hn (fun hc => ext0_not_sameCycle_zero x f hc.symm), ext0_oL_succ]
  have hfx1' : fullCycleType x1 = (p + 1) ::ₘ a_rem := by
    have h1 := hfx1; rw [oL_of_sameCycle hxa, hfp, hfx] at h1
    have h2 : fullCycleType x1 + {p} = ((p + 1) ::ₘ a_rem) + {p} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz1' : fullCycleType z1 =
      Multiset.replicate (((d + 1) - (r + 1)) / 2) 2 + Multiset.replicate (r + 1) 1 := by
    rw [hfz1, hfz]
    have hsub : (d + 1) - (r + 1) = d - r := by omega
    rw [hsub, Multiset.replicate_succ]
    simp only [← Multiset.singleton_add]; abel
  refine ⟨x1, y1, z1, hxyz1, htr1, hfx1', hfy1, hfz1', hx1_fp, hx1_other, hx1_sc, ?_, ?_, ?_, ?_⟩
  · intro e
    by_cases hsc : y.SameCycle a e
    · simp only [hsc, ↓reduceIte]; exact (hy1_same e hsc).1
    · simp only [hsc, ↓reduceIte]; exact (hy1_other e hsc).1
  · intro e1 e2; exact sameCycle_mul_swap_zero_iff y a e1 e2
  · intro e hxe
    by_cases hea : e = a
    · subst hea
      have hy1e : y1 e.succ = 0 := by
        simp only [y1, Perm.mul_apply, swap_apply_left, ext0_zero]
      rw [hy1e]; exact hx1_0_fp
    · have hy1e : y1 e.succ = (y e).succ := by
        simp [y1, ext0_succ, swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
      rw [hy1e]; exact (hx1_sc (y e) fp).mpr hxe
  · intro f hnf e hxe
    have hea : e ≠ a := fun h => hnf (hxa.symm.trans (h ▸ hxe))
    have hy1e : y1 e.succ = (y e).succ := by
      simp [y1, ext0_succ, swap_apply_of_ne_of_ne (fun h => hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
    rw [hy1e]; exact (hx1_sc (y e) f).mpr hxe

/-- A genus-0 `r = 3` Theta-core map tracking two hubs `h1, h2` (each touching all three faces),
    three path buckets `bA` (`fp, ft`), `bB` (`fp, fq`), `bC` (`fq, ft`), and three face-forest
    buckets `bP` (`fp`), `bQ` (`fq`), `bT` (`ft`), with `z = {2^((d-r)/2), 1^r}`. -/
private def HasC2Theta (d p q t s r h1 h2 : ℕ) (bA bB bC bP bQ bT : List ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (fp fq ft uh1 uh2 : Fin d)
      (uA uB uC uP uQ uT : List (Fin d)),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = h1 ::ₘ h2 ::ₘ ((bA ++ bB ++ bC ++ bP ++ bQ ++ bT : List ℕ) : Multiset ℕ) ∧
    fullCycleType z = Multiset.replicate ((d - r) / 2) 2 + Multiset.replicate r 1 ∧
    2 * ((d - r) / 2) + r = d ∧
    oL x fp = p ∧ oL x fq = q ∧ oL x ft = t ∧
    ¬ x.SameCycle fp fq ∧ ¬ x.SameCycle fp ft ∧ ¬ x.SameCycle fq ft ∧
    oL y uh1 = h1 ∧ oL y uh2 = h2 ∧
    uA.map (oL y) = bA ∧ uB.map (oL y) = bB ∧ uC.map (oL y) = bC ∧
    uP.map (oL y) = bP ∧ uQ.map (oL y) = bQ ∧ uT.map (oL y) = bT ∧
    ([uh1, uh2] ++ uA ++ uB ++ uC ++ uP ++ uQ ++ uT).Pairwise (fun a b => ¬ y.SameCycle a b) ∧
    (∀ u ∈ ([uh1, uh2] : List (Fin d)),
      (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fp) ∧
      (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fq) ∧
      (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) ft)) ∧
    (∀ u ∈ uA, (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fp) ∧
               (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) ft)) ∧
    (∀ u ∈ uB, (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fp) ∧
               (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fq)) ∧
    (∀ u ∈ uC, (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fq) ∧
               (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) ft)) ∧
    (∀ u ∈ uP, ∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fp) ∧
    (∀ u ∈ uQ, ∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fq) ∧
    (∀ u ∈ uT, ∃ a, y.SameCycle u a ∧ x.SameCycle (y a) ft)

/-- Pure Theta core with three tracked subdividable edges `eA` (`fp, ft`), `eB` (`fp, fq`), `eC` (`fq, ft`). -/
private def HasC2ThetaBase (d p q t : ℕ) (bA bB bC : List ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (fp fq ft uh1 uh2 eA eB eC : Fin d)
      (uA uB uC : List (Fin d)),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate 0 1 ∧
    fullCycleType y = 3 ::ₘ 3 ::ₘ ((bA ++ bB ++ bC : List ℕ) : Multiset ℕ) ∧
    fullCycleType z = Multiset.replicate (d / 2) 2 ∧
    2 * (d / 2) = d ∧
    oL x fp = p ∧ oL x fq = q ∧ oL x ft = t ∧
    ¬ x.SameCycle fp fq ∧ ¬ x.SameCycle fp ft ∧ ¬ x.SameCycle fq ft ∧
    oL y uh1 = 3 ∧ oL y uh2 = 3 ∧
    uA.map (oL y) = bA ∧ uB.map (oL y) = bB ∧ uC.map (oL y) = bC ∧
    ([uh1, uh2] ++ uA ++ uB ++ uC).Pairwise (fun a b => ¬ y.SameCycle a b) ∧
    (∀ u ∈ ([uh1, uh2] : List (Fin d)),
      (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fp) ∧
      (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fq) ∧
      (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) ft)) ∧
    (∀ u ∈ uA, (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fp) ∧
               (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) ft)) ∧
    (∀ u ∈ uB, (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fp) ∧
               (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fq)) ∧
    (∀ u ∈ uC, (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) fq) ∧
               (∃ a, y.SameCycle u a ∧ x.SameCycle (y a) ft)) ∧
    x.SameCycle eA ft ∧ x.SameCycle (z eA) fp ∧
    x.SameCycle eB fq ∧ x.SameCycle (z eB) fp ∧
    x.SameCycle eC ft ∧ x.SameCycle (z eC) fq ∧
    ¬ z.SameCycle eA eB ∧ ¬ z.SameCycle eA eC ∧ ¬ z.SameCycle eB eC

private lemma HasC2ThetaBase.toTheta {d p q t : ℕ} {bA bB bC : List ℕ}
    (h : HasC2ThetaBase d p q t bA bB bC) :
    HasC2Theta d p q t 0 0 3 3 bA bB bC [] [] [] := by
  rcases h with ⟨x, y, z, fp, fq, ft, uh1, uh2, _, _, _, uA, uB, uC,
    hxyz, htr, hfx, hfy, hfz, hd2, hfp, hfq, hft, hne1, hne2, hne3,
    hh1, hh2, hmA, hmB, hmC, hpw, hiH, hiA, hiB, hiC, _⟩
  exact ⟨x, y, z, fp, fq, ft, uh1, uh2, uA, uB, uC, [], [], [],
    hxyz, htr, hfx, by simpa using hfy, by simpa using hfz, by omega,
    hfp, hfq, hft, hne1, hne2, hne3, hh1, hh2, hmA, hmB, hmC, rfl, rfl, rfl,
    by simpa using hpw, hiH, hiA, hiB, hiC, by simp, by simp, by simp⟩

/-- Base Theta(1, 1, 1) on `Fin 6`: `a = (2, 2, 2)`, `b = (3, 3)`, `c = (2, 2, 2)`. -/
private lemma hasC2_theta_base_111 : HasC2ThetaBase 6 2 2 2 [] [] [] := by
  let x : Perm (Fin 6) := swap 0 4 * swap 1 3 * swap 2 5
  let y : Perm (Fin 6) := [0, 1, 2].formPerm * [3, 4, 5].formPerm
  let z : Perm (Fin 6) := swap 0 3 * swap 1 5 * swap 2 4
  have hxyz : x * y * z = 1 := by decide
  have htr : Transitive x y z := by
    rw [transitive_iff_yz hxyz]
    let G := Subgroup.closure ({y, z} : Set (Perm (Fin 6)))
    have hy : y ∈ G := Subgroup.subset_closure (by simp)
    have hz : z ∈ G := Subgroup.subset_closure (by simp)
    have hreach : ∀ w : Fin 6, ∃ g ∈ G, g 0 = w := by
      intro w
      fin_cases w
      · exact ⟨1, G.one_mem, by decide⟩
      · exact ⟨y, hy, by decide⟩
      · exact ⟨y * y, G.mul_mem hy hy, by decide⟩
      · exact ⟨z, hz, by decide⟩
      · exact ⟨y * z, G.mul_mem hy hz, by decide⟩
      · exact ⟨y * y * z, G.mul_mem (G.mul_mem hy hy) hz, by decide⟩
    intro a b
    rcases hreach a with ⟨ga, hga, ha⟩
    rcases hreach b with ⟨gb, hgb, hb⟩
    exact ⟨gb * ga⁻¹, G.mul_mem hgb (G.inv_mem hga), by simp [← ha, hb]⟩
  have hfx_ct : x.cycleType = {2, 2, 2} := by
    have h1 : (swap (0 : Fin 6) 4).cycleType = {2} := isSwap_iff_cycleType.mp ⟨0, 4, by decide, rfl⟩
    have h2 : (swap (1 : Fin 6) 3).cycleType = {2} := isSwap_iff_cycleType.mp ⟨1, 3, by decide, rfl⟩
    have h3 : (swap (2 : Fin 6) 5).cycleType = {2} := isSwap_iff_cycleType.mp ⟨2, 5, by decide, rfl⟩
    have hd12 : (swap (0 : Fin 6) 4).Disjoint (swap 1 3) := by
      intro i; fin_cases i <;> decide
    have hd13 : (swap (0 : Fin 6) 4 * swap 1 3).Disjoint (swap 2 5) := by
      intro i; fin_cases i <;> decide
    rw [show x = (swap 0 4 * swap 1 3) * swap 2 5 from rfl,
      hd13.cycleType_mul, hd12.cycleType_mul, h1, h2, h3]
    decide
  have hfy_ct : y.cycleType = {3, 3} := by
    have h1 : ([0, 1, 2] : List (Fin 6)).formPerm.cycleType = {3} := by
      rw [(List.isCycle_formPerm (by decide) (by decide)).cycleType,
        List.support_formPerm_of_nodup _ (by decide)
          (by intro a ha; have := congrArg List.length ha; simp at this),
        List.toFinset_card_of_nodup (by decide)]
      rfl
    have h2 : ([3, 4, 5] : List (Fin 6)).formPerm.cycleType = {3} := by
      rw [(List.isCycle_formPerm (by decide) (by decide)).cycleType,
        List.support_formPerm_of_nodup _ (by decide)
          (by intro a ha; have := congrArg List.length ha; simp at this),
        List.toFinset_card_of_nodup (by decide)]
      rfl
    have hd12 : ([0, 1, 2] : List (Fin 6)).formPerm.Disjoint ([3, 4, 5] : List (Fin 6)).formPerm := by
      intro i; fin_cases i <;> decide
    rw [show y = [0, 1, 2].formPerm * [3, 4, 5].formPerm from rfl,
      hd12.cycleType_mul, h1, h2]
    decide
  have hfz_ct : z.cycleType = {2, 2, 2} := by
    have h1 : (swap (0 : Fin 6) 3).cycleType = {2} := isSwap_iff_cycleType.mp ⟨0, 3, by decide, rfl⟩
    have h2 : (swap (1 : Fin 6) 5).cycleType = {2} := isSwap_iff_cycleType.mp ⟨1, 5, by decide, rfl⟩
    have h3 : (swap (2 : Fin 6) 4).cycleType = {2} := isSwap_iff_cycleType.mp ⟨2, 4, by decide, rfl⟩
    have hd12 : (swap (0 : Fin 6) 3).Disjoint (swap 1 5) := by
      intro i; fin_cases i <;> decide
    have hd13 : (swap (0 : Fin 6) 3 * swap 1 5).Disjoint (swap 2 4) := by
      intro i; fin_cases i <;> decide
    rw [show z = (swap 0 3 * swap 1 5) * swap 2 4 from rfl,
      hd13.cycleType_mul, hd12.cycleType_mul, h1, h2, h3]
    decide
  have hfx : fullCycleType x = 2 ::ₘ 2 ::ₘ 2 ::ₘ Multiset.replicate 0 1 := by
    simp [fullCycleType, hfx_ct]
  have hfy : fullCycleType y = 3 ::ₘ 3 ::ₘ (([] ++ [] ++ [] : List ℕ) : Multiset ℕ) := by
    simp [fullCycleType, hfy_ct]
  have hfz : fullCycleType z = Multiset.replicate (6 / 2) 2 := by
    simp [fullCycleType, hfz_ct]
  have hox : ∀ u : Fin 6, oL x u = 2 := fun u => by
    have hm := oL_mem_fullCycleType x u; rw [hfx] at hm
    simp at hm; exact hm
  have hoy : ∀ u : Fin 6, oL y u = 3 := fun u => by
    have hm := oL_mem_fullCycleType y u; rw [hfy] at hm
    simp at hm; exact hm
  have hnx : ∀ u v : Fin 6, x u ≠ v → u ≠ v → ¬ x.SameCycle u v := by
    intro u v h1 h2 hsc
    rcases sameCycle_eq_or_apply_of_oL_two (hox u) hsc with h | h
    · exact h2 h.symm
    · exact h1 h.symm
  have hnz : ∀ u v : Fin 6, z u ≠ v → u ≠ v → ¬ z.SameCycle u v := by
    intro u v h1 h2 hsc
    have hoz : oL z u = 2 := by
      have hm := oL_mem_fullCycleType z u; rw [hfz, Multiset.mem_replicate] at hm; exact hm.2
    rcases sameCycle_eq_or_apply_of_oL_two hoz hsc with h | h
    · exact h2 h.symm
    · exact h1 h.symm
  have hny03 : ¬ y.SameCycle 0 3 := by
    rintro ⟨k, hk⟩
    have hpow : ∀ n : ℕ, (y ^ n) 0 ∈ ({0, 1, 2} : Finset (Fin 6)) := by
      intro n; induction n with
      | zero => decide
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases Finset.mem_insert.mp ih with h | h
        · rw [h]; decide
        · rcases Finset.mem_insert.mp h with h | h
          · rw [h]; decide
          · rw [Finset.mem_singleton.mp h]; decide
    have hpow_inv : ∀ n : ℕ, (y⁻¹ ^ n) 0 ∈ ({0, 1, 2} : Finset (Fin 6)) := by
      intro n; induction n with
      | zero => decide
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases Finset.mem_insert.mp ih with h | h
        · rw [h]; decide
        · rcases Finset.mem_insert.mp h with h | h
          · rw [h]; decide
          · rw [Finset.mem_singleton.mp h]; decide
    have hm3 : (3 : Fin 6) ∈ ({0, 1, 2} : Finset (Fin 6)) := by
      cases k with
      | ofNat n => rw [← hk]; simpa using hpow n
      | negSucc n => rw [← hk]; simpa [zpow_negSucc, inv_pow] using hpow_inv (n + 1)
    revert hm3; decide
  -- Faces: fp = 0 ({0, 4}), fq = 1 ({1, 3}), ft = 2 ({2, 5})
  -- Hubs: uh1 = 0 ({0, 1, 2}), uh2 = 3 ({3, 4, 5})
  -- Edges: eA = 2 (z 2 = 4, 2 ∈ ft, 4 ∈ fp), eB = 3 (z 3 = 0, 3 ∈ fq, 0 ∈ fp), eC = 5 (z 5 = 1, 5 ∈ ft, 1 ∈ fq)
  refine ⟨x, y, z, 0, 1, 2, 0, 3, 2, 3, 5, [], [], [],
    hxyz, htr, hfx, hfy, hfz, by decide, hox 0, hox 1, hox 2,
    hnx 0 1 (by decide) (by decide), hnx 0 2 (by decide) (by decide), hnx 1 2 (by decide) (by decide),
    hoy 0, hoy 3, rfl, rfl, rfl, by simp [hny03], ?_, by simp, by simp, by simp,
    SameCycle.refl x 2, ⟨1, by decide⟩,
    ⟨1, by decide⟩, ⟨0, by decide⟩,
    ⟨1, by decide⟩, ⟨0, by decide⟩,
    hnz 2 3 (by decide) (by decide), hnz 2 5 (by decide) (by decide), hnz 3 5 (by decide) (by decide)⟩
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact ⟨⟨2, ⟨2, by decide⟩, ⟨0, by decide⟩⟩,
             ⟨0, ⟨0, by decide⟩, ⟨0, by decide⟩⟩,
             ⟨1, ⟨1, by decide⟩, ⟨0, by decide⟩⟩⟩
    · exact ⟨⟨3, ⟨0, by decide⟩, ⟨1, by decide⟩⟩,
             ⟨5, ⟨2, by decide⟩, ⟨1, by decide⟩⟩,
             ⟨4, ⟨1, by decide⟩, ⟨1, by decide⟩⟩⟩

/-- Rotate `(p, q, t) ↦ (q, t, p)` on `HasC2ThetaBase`. -/
private lemma HasC2ThetaBase.rot {d p q t : ℕ} {bA bB bC : List ℕ}
    (h : HasC2ThetaBase d p q t bA bB bC) :
    HasC2ThetaBase d q t p bB bC bA := by
  rcases h with ⟨x, y, z, fp, fq, ft, uh1, uh2, eA, eB, eC, uA, uB, uC,
    hxyz, htr, hfx, hfy, hfz, hd2, hfp, hfq, hft, hne1, hne2, hne3,
    hh1, hh2, hmA, hmB, hmC, hpw, hiH, hiA, hiB, hiC,
    heA1, heA2, heB1, heB2, heC1, heC2, hnzAB, hnzAC, hnzBC⟩
  have hz_inv : ∀ u : Fin d, z (z u) = u := fun u => by
    have ho : oL z u = 2 := by
      have hm := oL_mem_fullCycleType z u; rw [hfz, Multiset.mem_replicate] at hm; exact hm.2
    exact (perm_apply_apply_of_oL_two ho).1
  have hz_sc : ∀ u : Fin d, z.SameCycle u (z u) := fun u => ⟨1, by simp⟩
  refine ⟨x, y, z, fq, ft, fp, uh1, uh2, z eB, eC, z eA, uB, uC, uA,
    hxyz, htr, ?_, ?_, hfz, hd2, hfq, hft, hfp, hne3, fun h => hne1 h.symm, fun h => hne2 h.symm,
    hh1, hh2, hmB, hmC, hmA, ?_,
    fun u hu => ⟨(hiH u hu).2.1, (hiH u hu).2.2, (hiH u hu).1⟩,
    fun u hu => ⟨(hiB u hu).2, (hiB u hu).1⟩,
    hiC,
    fun u hu => ⟨(hiA u hu).2, (hiA u hu).1⟩,
    heB2, by rw [hz_inv]; exact heB1,
    heC1, heC2,
    heA2, by rw [hz_inv]; exact heA1,
    fun hc => hnzBC ((hz_sc eB).trans hc),
    fun hc => hnzAB ((hz_sc eA).trans (hc.symm.trans (hz_sc eB).symm)),
    fun hc => hnzAC ((hz_sc eA).trans hc.symm)⟩
  · rw [hfx]; simp only [← Multiset.singleton_add]; abel
  · rw [hfy]
    have hp : (bA ++ bB ++ bC).Perm (bB ++ bC ++ bA) := by
      rw [List.append_assoc]; exact List.perm_append_comm.trans (by simp [List.append_assoc])
    rw [Multiset.coe_eq_coe.mpr hp]
  · have hp : ([uh1, uh2] ++ uA ++ uB ++ uC).Perm ([uh1, uh2] ++ uB ++ uC ++ uA) := by
      simp only [List.append_assoc]
      exact List.Perm.append_left [uh1, uh2] (List.perm_append_comm.trans (by simp [List.append_assoc]))
    exact (hp.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw

/-- Subdivide edge `eA` (between `fp` and `ft`) on `HasC2ThetaBase`, incrementing `p` and `t`. -/
private lemma HasC2ThetaBase.subdiv_A {d p q t : ℕ} {bA bB bC : List ℕ}
    (h : HasC2ThetaBase d p q t bA bB bC) :
    HasC2ThetaBase (d + 2) (p + 1) q (t + 1) (2 :: bA) bB bC := by
  rcases h with ⟨x, y, z, fp, fq, ft, uh1, uh2, eA, eB, eC, uA, uB, uC,
    hxyz, htr, hfx, hfy, hfz, hd2, hfp, hfq, hft, hne1, hne2, hne3,
    hh1, hh2, hmA, hmB, hmC, hpw, hiH, hiA, hiB, hiC,
    heA1, heA2, heB1, heB2, heC1, heC2, hnzAB, hnzAC, hnzBC⟩
  have hfx_pt : fullCycleType x = p ::ₘ t ::ₘ (q ::ₘ Multiset.replicate 0 1) := by
    rw [hfx]; simp only [← Multiset.singleton_add]; abel
  rcases subdiv_edge_gen hxyz htr hfx_pt hfz hfp hft hne2 heA1 heA2 with
    ⟨x', y', z', hxyz', htr', hfx', hfy', hfz', hfp', hft', hfq_o, hx_sc, hy_sc, hy_oL,
     hy_n0, hy_0, hi0_p, hi0_t, hy_app, hz_app, heA1', heA2'⟩
  let s2 : Fin d → Fin (d + 2) := fun i => i.succ.succ
  have hfq' : oL x' (s2 fq) = q := by
    rw [hfq_o fq hne1 (fun h => hne3 h.symm), hfq]
  have hnz_eA_B : ¬ z'.SameCycle (s2 eA) (s2 eB) := by
    intro hsc
    have ho : oL z' (s2 eB) = 2 := by
      have hm := oL_mem_fullCycleType z' (s2 eB); rw [hfz', Multiset.mem_replicate] at hm; exact hm.2
    rcases sameCycle_eq_or_apply_of_oL_two ho hsc.symm with h0 | h0
    · exact hnzAB ((Fin.succ_injective _ (Fin.succ_injective _ h0)) ▸ SameCycle.refl z eA)
    · rw [hz_app eB hnzAB] at h0
      exact hnzAB ((Fin.succ_injective _ (Fin.succ_injective _ h0)) ▸ ⟨-1, by simp⟩)
  have hnz_eA_C : ¬ z'.SameCycle (s2 eA) (s2 eC) := by
    intro hsc
    have ho : oL z' (s2 eC) = 2 := by
      have hm := oL_mem_fullCycleType z' (s2 eC); rw [hfz', Multiset.mem_replicate] at hm; exact hm.2
    rcases sameCycle_eq_or_apply_of_oL_two ho hsc.symm with h0 | h0
    · exact hnzAC ((Fin.succ_injective _ (Fin.succ_injective _ h0)) ▸ SameCycle.refl z eA)
    · rw [hz_app eC hnzAC] at h0
      exact hnzAC ((Fin.succ_injective _ (Fin.succ_injective _ h0)) ▸ ⟨-1, by simp⟩)
  have hnz_eB_C : ¬ z'.SameCycle (s2 eB) (s2 eC) := by
    intro hsc
    have ho : oL z' (s2 eB) = 2 := by
      have hm := oL_mem_fullCycleType z' (s2 eB); rw [hfz', Multiset.mem_replicate] at hm; exact hm.2
    rcases sameCycle_eq_or_apply_of_oL_two ho hsc with h0 | h0
    · exact hnzBC ((Fin.succ_injective _ (Fin.succ_injective _ h0)) ▸ SameCycle.refl z eB)
    · rw [hz_app eB hnzAB] at h0
      exact hnzBC ((Fin.succ_injective _ (Fin.succ_injective _ h0)) ▸ ⟨1, by simp⟩)
  refine ⟨x', y', z', s2 fp, s2 fq, s2 ft, s2 uh1, s2 uh2, s2 eA, s2 eB, s2 eC,
    0 :: uA.map s2, uB.map s2, uC.map s2,
    hxyz', htr', ?_, ?_, hfz', by omega, hfp', hfq', hft',
    fun hc => hne1 ((hx_sc fp fq).mp hc), fun hc => hne2 ((hx_sc fp ft).mp hc),
    fun hc => hne3 ((hx_sc fq ft).mp hc),
    by rw [hy_oL, hh1], by rw [hy_oL, hh2],
    by simp only [List.map_cons, List.map_map, hy_0]; congr 1; simpa [Function.comp_def, s2, hy_oL] using hmA,
    by simp only [List.map_map]; simpa [Function.comp_def, s2, hy_oL] using hmB,
    by simp only [List.map_map]; simpa [Function.comp_def, s2, hy_oL] using hmC,
    ?_, ?_, ?_, ?_, ?_, heA1', heA2',
    (hx_sc eB fq).mpr heB1, by rw [hz_app eB hnzAB]; exact (hx_sc (z eB) fp).mpr heB2,
    (hx_sc eC ft).mpr heC1, by rw [hz_app eC hnzAC]; exact (hx_sc (z eC) fq).mpr heC2,
    hnz_eA_B, hnz_eA_C, hnz_eB_C⟩
  · rw [hfx']; simp only [← Multiset.singleton_add]; abel
  · rw [hfy', hfy]; simp only [List.cons_append, multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
  · have hperm : ([s2 uh1, s2 uh2] ++ (0 :: uA.map s2) ++ uB.map s2 ++ uC.map s2).Perm
        (0 :: ([uh1, uh2] ++ uA ++ uB ++ uC).map s2) := by
      simp only [List.append_assoc, List.map_append, List.map_cons, List.map_nil]
      exact List.perm_middle
    rw [hperm.pairwise_iff (fun {_ _} h h' => h h'.symm), List.pairwise_cons]
    refine ⟨fun w hw => ?_, ?_⟩
    · rcases List.mem_map.mp hw with ⟨i, _, rfl⟩; exact hy_n0 i
    · rw [List.pairwise_map]
      exact hpw.imp (fun {a b} hab hsc => hab ((hy_sc a b).mp hsc))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · rcases hiH uh1 (by simp) with ⟨⟨a1, hya1, hxa1⟩, ⟨a2, hya2, hxa2⟩, ⟨a3, hya3, hxa3⟩⟩
      exact ⟨⟨s2 a1, (hy_sc uh1 a1).mpr hya1, by rw [hy_app]; exact (hx_sc (y a1) fp).mpr hxa1⟩,
             ⟨s2 a2, (hy_sc uh1 a2).mpr hya2, by rw [hy_app]; exact (hx_sc (y a2) fq).mpr hxa2⟩,
             ⟨s2 a3, (hy_sc uh1 a3).mpr hya3, by rw [hy_app]; exact (hx_sc (y a3) ft).mpr hxa3⟩⟩
    · rcases hiH uh2 (by simp) with ⟨⟨a1, hya1, hxa1⟩, ⟨a2, hya2, hxa2⟩, ⟨a3, hya3, hxa3⟩⟩
      exact ⟨⟨s2 a1, (hy_sc uh2 a1).mpr hya1, by rw [hy_app]; exact (hx_sc (y a1) fp).mpr hxa1⟩,
             ⟨s2 a2, (hy_sc uh2 a2).mpr hya2, by rw [hy_app]; exact (hx_sc (y a2) fq).mpr hxa2⟩,
             ⟨s2 a3, (hy_sc uh2 a3).mpr hya3, by rw [hy_app]; exact (hx_sc (y a3) ft).mpr hxa3⟩⟩
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact ⟨hi0_p, hi0_t⟩
    · rcases List.mem_map.mp hw' with ⟨i, hi, rfl⟩
      rcases hiA i hi with ⟨⟨a1, hya1, hxa1⟩, ⟨a2, hya2, hxa2⟩⟩
      exact ⟨⟨s2 a1, (hy_sc i a1).mpr hya1, by rw [hy_app]; exact (hx_sc (y a1) fp).mpr hxa1⟩,
             ⟨s2 a2, (hy_sc i a2).mpr hya2, by rw [hy_app]; exact (hx_sc (y a2) ft).mpr hxa2⟩⟩
  · intro w hw
    rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
    rcases hiB i hi with ⟨⟨a1, hya1, hxa1⟩, ⟨a2, hya2, hxa2⟩⟩
    exact ⟨⟨s2 a1, (hy_sc i a1).mpr hya1, by rw [hy_app]; exact (hx_sc (y a1) fp).mpr hxa1⟩,
           ⟨s2 a2, (hy_sc i a2).mpr hya2, by rw [hy_app]; exact (hx_sc (y a2) fq).mpr hxa2⟩⟩
  · intro w hw
    rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
    rcases hiC i hi with ⟨⟨a1, hya1, hxa1⟩, ⟨a2, hya2, hxa2⟩⟩
    exact ⟨⟨s2 a1, (hy_sc i a1).mpr hya1, by rw [hy_app]; exact (hx_sc (y a1) fq).mpr hxa1⟩,
           ⟨s2 a2, (hy_sc i a2).mpr hya2, by rw [hy_app]; exact (hx_sc (y a2) ft).mpr hxa2⟩⟩

/-- Iterated `HasC2ThetaBase` subdivision: builds the pure Theta core with paths `(a, b, c)`. -/
private lemma hasC2_theta_core (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    HasC2Theta (2 * (a + b + c)) (a + b) (b + c) (c + a) 0 0 3 3
      (List.replicate (a - 1) 2) (List.replicate (b - 1) 2) (List.replicate (c - 1) 2) [] [] [] := by
  have hsub_A : ∀ (k : ℕ) {d p q t : ℕ} {bA bB bC : List ℕ},
      HasC2ThetaBase d p q t bA bB bC →
      HasC2ThetaBase (d + 2 * k) (p + k) q (t + k) (List.replicate k 2 ++ bA) bB bC := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _ _ h; simpa using h
    | succ k ih =>
      intro d p q t bA bB bC h
      have h1 := (ih h).subdiv_A
      have hd_e : d + 2 * k + 2 = d + 2 * (k + 1) := by omega
      have hp_e : p + k + 1 = p + (k + 1) := by omega
      have ht_e : t + k + 1 = t + (k + 1) := by omega
      have hr_e : 2 :: (List.replicate k 2 ++ bA) = List.replicate (k + 1) 2 ++ bA := by
        rw [List.replicate_succ]; rfl
      rwa [hd_e, hp_e, ht_e, hr_e] at h1
  have h0 := hasC2_theta_base_111
  have h1 := hsub_A (a - 1) h0
  have h2 := hsub_A (b - 1) h1.rot
  have h3 := hsub_A (c - 1) h2.rot
  have h4 := h3.rot.toTheta
  have hd_e : 6 + 2 * (a - 1) + 2 * (b - 1) + 2 * (c - 1) = 2 * (a + b + c) := by omega
  have hp_e : 2 + (a - 1) + (b - 1) = a + b := by omega
  have hq_e : 2 + (b - 1) + (c - 1) = b + c := by omega
  have ht_e : 2 + (a - 1) + (c - 1) = c + a := by omega
  simp only [List.append_nil] at h4
  rwa [hd_e, hp_e, hq_e, ht_e] at h4

/-- Rotate faces `(p, q, t) ↦ (q, t, p)` on `HasC2Theta`. -/
private lemma HasC2Theta.rot {d p q t s r h1 h2 : ℕ} {bA bB bC bP bQ bT : List ℕ}
    (h : HasC2Theta d p q t s r h1 h2 bA bB bC bP bQ bT) :
    HasC2Theta d q t p s r h1 h2 bB bC bA bQ bT bP := by
  rcases h with ⟨x, y, z, fp, fq, ft, uh1, uh2, uA, uB, uC, uP, uQ, uT,
    hxyz, htr, hfx, hfy, hfz, hd2, hfp, hfq, hft, hne1, hne2, hne3,
    hh1, hh2, hmA, hmB, hmC, hmP, hmQ, hmT, hpw, hiH, hiA, hiB, hiC, hiP, hiQ, hiT⟩
  refine ⟨x, y, z, fq, ft, fp, uh1, uh2, uB, uC, uA, uQ, uT, uP,
    hxyz, htr, ?_, ?_, hfz, hd2, hfq, hft, hfp, hne3, fun hc => hne1 hc.symm, fun hc => hne2 hc.symm,
    hh1, hh2, hmB, hmC, hmA, hmQ, hmT, hmP, ?_,
    fun u hu => ⟨(hiH u hu).2.1, (hiH u hu).2.2, (hiH u hu).1⟩,
    fun u hu => ⟨(hiB u hu).2, (hiB u hu).1⟩,
    hiC,
    fun u hu => ⟨(hiA u hu).2, (hiA u hu).1⟩,
    hiQ, hiT, hiP⟩
  · rw [hfx]; simp only [← Multiset.singleton_add]; abel
  · rw [hfy]
    have h1 : (bA ++ bB ++ bC).Perm (bB ++ bC ++ bA) := by
      rw [List.append_assoc]; exact List.perm_append_comm.trans (by simp [List.append_assoc])
    have h2 : (bP ++ bQ ++ bT).Perm (bQ ++ bT ++ bP) := by
      rw [List.append_assoc]; exact List.perm_append_comm.trans (by simp [List.append_assoc])
    have hp : (bA ++ bB ++ bC ++ bP ++ bQ ++ bT).Perm (bB ++ bC ++ bA ++ bQ ++ bT ++ bP) := by
      simpa only [List.append_assoc] using h1.append h2
    rw [Multiset.coe_eq_coe.mpr hp]
  · have h1 : (uA ++ uB ++ uC).Perm (uB ++ uC ++ uA) := by
      rw [List.append_assoc]; exact List.perm_append_comm.trans (by simp [List.append_assoc])
    have h2 : (uP ++ uQ ++ uT).Perm (uQ ++ uT ++ uP) := by
      rw [List.append_assoc]; exact List.perm_append_comm.trans (by simp [List.append_assoc])
    have hp : ([uh1, uh2] ++ uA ++ uB ++ uC ++ uP ++ uQ ++ uT).Perm
        ([uh1, uh2] ++ uB ++ uC ++ uA ++ uQ ++ uT ++ uP) := by
      simpa only [List.append_assoc] using List.Perm.append_left [uh1, uh2] (h1.append h2)
    exact (hp.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw

/-- Swap the two hubs `h1 ↔ h2` on `HasC2Theta`. -/
private lemma HasC2Theta.swap_hubs {d p q t s r h1 h2 : ℕ} {bA bB bC bP bQ bT : List ℕ}
    (h : HasC2Theta d p q t s r h1 h2 bA bB bC bP bQ bT) :
    HasC2Theta d p q t s r h2 h1 bA bB bC bP bQ bT := by
  rcases h with ⟨x, y, z, fp, fq, ft, uh1, uh2, uA, uB, uC, uP, uQ, uT,
    hxyz, htr, hfx, hfy, hfz, hd2, hfp, hfq, hft, hne1, hne2, hne3,
    hh1, hh2, hmA, hmB, hmC, hmP, hmQ, hmT, hpw, hiH, hiA, hiB, hiC, hiP, hiQ, hiT⟩
  refine ⟨x, y, z, fp, fq, ft, uh2, uh1, uA, uB, uC, uP, uQ, uT,
    hxyz, htr, hfx, by rw [hfy, Multiset.cons_swap], hfz, hd2, hfp, hfq, hft, hne1, hne2, hne3,
    hh2, hh1, hmA, hmB, hmC, hmP, hmQ, hmT, ?_, ?_, hiA, hiB, hiC, hiP, hiQ, hiT⟩
  · have hp : ([uh1, uh2] ++ uA ++ uB ++ uC ++ uP ++ uQ ++ uT).Perm
        ([uh2, uh1] ++ uA ++ uB ++ uC ++ uP ++ uQ ++ uT) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact List.Perm.swap uh2 uh1 _
    exact (hp.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> exact hiH u (by simp)

/-- Permute any of the six vertex buckets on `HasC2Theta`. -/
private lemma HasC2Theta.perm {d p q t s r h1 h2 : ℕ}
    {bA bA' bB bB' bC bC' bP bP' bQ bQ' bT bT' : List ℕ}
    (hA : bA.Perm bA') (hB : bB.Perm bB') (hC : bC.Perm bC')
    (hP : bP.Perm bP') (hQ : bQ.Perm bQ') (hT : bT.Perm bT')
    (h : HasC2Theta d p q t s r h1 h2 bA bB bC bP bQ bT) :
    HasC2Theta d p q t s r h1 h2 bA' bB' bC' bP' bQ' bT' := by
  rcases h with ⟨x, y, z, fp, fq, ft, uh1, uh2, uA, uB, uC, uP, uQ, uT,
    hxyz, htr, hfx, hfy, hfz, hd2, hfp, hfq, hft, hne1, hne2, hne3,
    hh1, hh2, hmA, hmB, hmC, hmP, hmQ, hmT, hpw, hiH, hiA, hiB, hiC, hiP, hiQ, hiT⟩
  have liftPerm : ∀ {b b' : List ℕ}, b.Perm b' →
      ∀ {u : List (Fin d)}, u.map (oL y) = b → ∃ u' : List (Fin d), u.Perm u' ∧ u'.map (oL y) = b' := by
    intro b b' hp
    induction hp with
    | nil => intro u hm; exact ⟨[], by cases u <;> simp_all, by simp⟩
    | cons a _ ih =>
      intro u hm; cases u with
      | nil => simp at hm
      | cons u0 us =>
        simp only [List.map_cons, List.cons.injEq] at hm
        rcases ih hm.2 with ⟨us', hus', hmap⟩
        exact ⟨u0 :: us', hus'.cons u0, by simp [hm.1, hmap]⟩
    | swap a b l =>
      intro u hm; cases u with
      | nil => simp at hm
      | cons u0 us => cases us with
        | nil => simp at hm
        | cons u1 us' =>
          simp only [List.map_cons, List.cons.injEq] at hm
          exact ⟨u1 :: u0 :: us', List.Perm.swap u1 u0 us', by simp [hm.1, hm.2.1, hm.2.2]⟩
    | trans _ _ ih1 ih2 =>
      intro u hm; rcases ih1 hm with ⟨u1, hu1, hm1⟩; rcases ih2 hm1 with ⟨u2, hu2, hm2⟩
      exact ⟨u2, hu1.trans hu2, hm2⟩
  rcases liftPerm hA hmA with ⟨uA', huA, hmA'⟩
  rcases liftPerm hB hmB with ⟨uB', huB, hmB'⟩
  rcases liftPerm hC hmC with ⟨uC', huC, hmC'⟩
  rcases liftPerm hP hmP with ⟨uP', huP, hmP'⟩
  rcases liftPerm hQ hmQ with ⟨uQ', huQ, hmQ'⟩
  rcases liftPerm hT hmT with ⟨uT', huT, hmT'⟩
  refine ⟨x, y, z, fp, fq, ft, uh1, uh2, uA', uB', uC', uP', uQ', uT',
    hxyz, htr, hfx, ?_, hfz, hd2, hfp, hfq, hft, hne1, hne2, hne3,
    hh1, hh2, hmA', hmB', hmC', hmP', hmQ', hmT', ?_, hiH,
    fun u hu => hiA u (huA.symm.subset hu),
    fun u hu => hiB u (huB.symm.subset hu),
    fun u hu => hiC u (huC.symm.subset hu),
    fun u hu => hiP u (huP.symm.subset hu),
    fun u hu => hiQ u (huQ.symm.subset hu),
    fun u hu => hiT u (huT.symm.subset hu)⟩
  · rw [hfy]
    have hpb : (bA ++ bB ++ bC ++ bP ++ bQ ++ bT).Perm (bA' ++ bB' ++ bC' ++ bP' ++ bQ' ++ bT') :=
      ((((hA.append hB).append hC).append hP).append hQ).append hT
    rw [Multiset.coe_eq_coe.mpr hpb]
  · have hpu : ([uh1, uh2] ++ uA ++ uB ++ uC ++ uP ++ uQ ++ uT).Perm
        ([uh1, uh2] ++ uA' ++ uB' ++ uC' ++ uP' ++ uQ' ++ uT') :=
      (((((List.Perm.refl [uh1, uh2]).append huA).append huB).append huC).append huP).append huQ |>.append huT
    exact (hpu.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw

/-- Extract realizability (swapped `y = b, z = c` via `realizable_swap_bc`) from `HasC2Theta`. -/
private lemma HasC2Theta.toRealizable_swap {d p q t s r h1 h2 : ℕ}
    {bA bB bC bP bQ bT : List ℕ} {b c : Multiset ℕ}
    (hb : Multiset.replicate ((d - r) / 2) 2 + Multiset.replicate r 1 = b)
    (hc : h1 ::ₘ h2 ::ₘ ((bA ++ bB ++ bC ++ bP ++ bQ ++ bT : List ℕ) : Multiset ℕ) = c)
    (h : HasC2Theta d p q t s r h1 h2 bA bB bC bP bQ bT) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, _, _, _, _, _, _, _, _, _, _, hxyz, htr, hfx, hfy, hfz, _⟩
  exact realizable_swap_bc ⟨x, y, z, hfx, by rw [hfy, hc], by rw [hfz, hb], hxyz, htr⟩

/-- Helper: map `Fin.succ` or `Fin.succ ∘ Fin.succ` across `HasC2Theta` pairwise/incidence preservation. -/
private lemma HasC2Theta.add_loop_h1 {d p q t s h1 h2 : ℕ} {bA bB bC bP bQ bT : List ℕ}
    (h : HasC2Theta d p q t s 0 h1 h2 bA bB bC bP bQ bT) :
    HasC2Theta (d + 2) (p + 1) q t (s + 1) 0 (h1 + 2) h2 bA bB bC bP bQ bT := by
  rcases h with ⟨x, y, z, fp, fq, ft, uh1, uh2, uA, uB, uC, uP, uQ, uT,
    hxyz, htr, hfx, hfy, hfz, hd2, hfp, hfq, hft, hne1, hne2, hne3,
    hh1, hh2, hmA, hmB, hmC, hmP, hmQ, hmT, hpw, hiH, hiA, hiB, hiC, hiP, hiQ, hiT⟩
  rcases (hiH uh1 (by simp)).1 with ⟨a, hya, hxa⟩
  have hfz0 : fullCycleType z = Multiset.replicate (d / 2) 2 := by simpa using hfz
  rcases lift_loop_gen hxyz htr hfx hfz0 hfp hxa with
    ⟨x2, y2, z2, hxyz2, htr2, hfx2, hfy2, hfz2, hfp2, hoth2, hx2_sc, hy2_oL, hy2_sc, hinc_p, hinc_oth⟩
  let s2 : Fin d → Fin (d + 2) := fun i => i.succ.succ
  have hya_oL : oL y a = h1 := by rw [← oL_of_sameCycle hya, hh1]
  have hnot_rest : ∀ u ∈ ([uh2] ++ uA ++ uB ++ uC ++ uP ++ uQ ++ uT), ¬ y.SameCycle a u := by
    intro u hu hsc
    have hpw0 : ∀ v ∈ ([uh2] ++ uA ++ uB ++ uC ++ uP ++ uQ ++ uT), ¬ y.SameCycle uh1 v := by
      have := (List.pairwise_cons.mp (by simpa only [List.cons_append, List.nil_append] using hpw)).1
      simpa only [List.cons_append, List.nil_append] using this
    exact hpw0 u hu (hya.trans hsc)
  have hmap_eq : ∀ (L : List (Fin d)), (∀ u ∈ L, ¬ y.SameCycle a u) →
      (L.map s2).map (oL y2) = L.map (oL y) := by
    intro L hL
    rw [List.map_map]; apply List.map_congr_left
    intro u hu; simp only [Function.comp_def, s2, hy2_oL, if_neg (hL u hu)]
  refine ⟨x2, y2, z2, s2 fp, s2 fq, s2 ft, s2 uh1, s2 uh2,
    uA.map s2, uB.map s2, uC.map s2, uP.map s2, uQ.map s2, uT.map s2,
    hxyz2, htr2, ?_, ?_, by simpa using hfz2, by omega,
    hfp2, by rw [hoth2 fq hne1, hfq], by rw [hoth2 ft hne2, hft],
    fun hc => hne1 ((hx2_sc fp fq).mp hc), fun hc => hne2 ((hx2_sc fp ft).mp hc),
    fun hc => hne3 ((hx2_sc fq ft).mp hc),
    by simp only [s2, hy2_oL, if_pos hya.symm, hh1],
    by simp only [s2, hy2_oL, if_neg (hnot_rest uh2 (by simp)), hh2],
    hmap_eq uA (fun u hu => hnot_rest u (by simp [hu])) |>.trans hmA,
    hmap_eq uB (fun u hu => hnot_rest u (by simp [hu])) |>.trans hmB,
    hmap_eq uC (fun u hu => hnot_rest u (by simp [hu])) |>.trans hmC,
    hmap_eq uP (fun u hu => hnot_rest u (by simp [hu])) |>.trans hmP,
    hmap_eq uQ (fun u hu => hnot_rest u (by simp [hu])) |>.trans hmQ,
    hmap_eq uT (fun u hu => hnot_rest u (by simp [hu])) |>.trans hmT,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfx2, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
  · have h1 : fullCycleType y2 + {h1} =
        ((h1 + 2) ::ₘ h2 ::ₘ ((bA ++ bB ++ bC ++ bP ++ bQ ++ bT : List ℕ) : Multiset ℕ)) + {h1} := by
      rw [← hya_oL, hfy2, hfy, hya_oL]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  · have hmap_all : ([s2 uh1, s2 uh2] ++ uA.map s2 ++ uB.map s2 ++ uC.map s2 ++ uP.map s2 ++ uQ.map s2 ++ uT.map s2) =
        ([uh1, uh2] ++ uA ++ uB ++ uC ++ uP ++ uQ ++ uT).map s2 := by simp [List.map_append]
    rw [hmap_all, List.pairwise_map]
    exact hpw.imp (fun {u v} huv hsc => huv ((hy2_sc u v).mp hsc))
  · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · rcases hiH uh1 (by simp) with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩, ⟨e3, he3, hx3⟩⟩
      exact ⟨⟨s2 e1, (hy2_sc uh1 e1).mpr he1, hinc_p e1 hx1⟩,
             ⟨s2 e2, (hy2_sc uh1 e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩,
             ⟨s2 e3, (hy2_sc uh1 e3).mpr he3, hinc_oth ft hne2 e3 hx3⟩⟩
    · rcases hiH uh2 (by simp) with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩, ⟨e3, he3, hx3⟩⟩
      exact ⟨⟨s2 e1, (hy2_sc uh2 e1).mpr he1, hinc_p e1 hx1⟩,
             ⟨s2 e2, (hy2_sc uh2 e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩,
             ⟨s2 e3, (hy2_sc uh2 e3).mpr he3, hinc_oth ft hne2 e3 hx3⟩⟩
  · intro w hw; rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
    rcases hiA u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_p e1 hx1⟩,
           ⟨s2 e2, (hy2_sc u e2).mpr he2, hinc_oth ft hne2 e2 hx2⟩⟩
  · intro w hw; rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
    rcases hiB u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_p e1 hx1⟩,
           ⟨s2 e2, (hy2_sc u e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩⟩
  · intro w hw; rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
    rcases hiC u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_oth fq hne1 e1 hx1⟩,
           ⟨s2 e2, (hy2_sc u e2).mpr he2, hinc_oth ft hne2 e2 hx2⟩⟩
  · intro w hw; rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
    rcases hiP u hu with ⟨e1, he1, hx1⟩
    exact ⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_p e1 hx1⟩
  · intro w hw; rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
    rcases hiQ u hu with ⟨e1, he1, hx1⟩
    exact ⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_oth fq hne1 e1 hx1⟩
  · intro w hw; rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
    rcases hiT u hu with ⟨e1, he1, hx1⟩
    exact ⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_oth ft hne2 e1 hx1⟩

/-- Add 1 loop on `fp` onto the head of `bA`. -/
private lemma HasC2Theta.add_loop_A_p {d p q t s h1 h2 w : ℕ} {bA bB bC bP bQ bT : List ℕ}
    (h : HasC2Theta d p q t s 0 h1 h2 (w :: bA) bB bC bP bQ bT) :
    HasC2Theta (d + 2) (p + 1) q t (s + 1) 0 h1 h2 ((w + 2) :: bA) bB bC bP bQ bT := by
  rcases h with ⟨x, y, z, fp, fq, ft, uh1, uh2, uA, uB, uC, uP, uQ, uT,
    hxyz, htr, hfx, hfy, hfz, hd2, hfp, hfq, hft, hne1, hne2, hne3,
    hh1, hh2, hmA, hmB, hmC, hmP, hmQ, hmT, hpw, hiH, hiA, hiB, hiC, hiP, hiQ, hiT⟩
  rcases uA with _ | ⟨u0, uAs⟩
  · simp at hmA
  simp only [List.map_cons, List.cons.injEq] at hmA
  rcases (hiA u0 (by simp)).1 with ⟨a, hya, hxa⟩
  have hfz0 : fullCycleType z = Multiset.replicate (d / 2) 2 := by simpa using hfz
  rcases lift_loop_gen hxyz htr hfx hfz0 hfp hxa with
    ⟨x2, y2, z2, hxyz2, htr2, hfx2, hfy2, hfz2, hfp2, hoth2, hx2_sc, hy2_oL, hy2_sc, hinc_p, hinc_oth⟩
  let s2 : Fin d → Fin (d + 2) := fun i => i.succ.succ
  have hya_oL : oL y a = w := by rw [← oL_of_sameCycle hya, hmA.1]
  have hnot_rest : ∀ u ∈ ([uh1, uh2] ++ uAs ++ uB ++ uC ++ uP ++ uQ ++ uT), ¬ y.SameCycle a u := by
    intro u hu hsc
    have hperm : ([uh1, uh2] ++ (u0 :: uAs) ++ uB ++ uC ++ uP ++ uQ ++ uT).Perm
        (u0 :: ([uh1, uh2] ++ uAs ++ uB ++ uC ++ uP ++ uQ ++ uT)) := by
      simp only [List.append_assoc]; exact List.perm_middle
    have hpw0 := (List.pairwise_cons.mp ((hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw)).1
    exact hpw0 u hu (hya.trans hsc)
  have hmap_eq : ∀ (L : List (Fin d)), (∀ u ∈ L, ¬ y.SameCycle a u) →
      (L.map s2).map (oL y2) = L.map (oL y) := by
    intro L hL; rw [List.map_map]; apply List.map_congr_left
    intro u hu; simp only [Function.comp_def, s2, hy2_oL, if_neg (hL u hu)]
  refine ⟨x2, y2, z2, s2 fp, s2 fq, s2 ft, s2 uh1, s2 uh2,
    s2 u0 :: uAs.map s2, uB.map s2, uC.map s2, uP.map s2, uQ.map s2, uT.map s2,
    hxyz2, htr2, ?_, ?_, by simpa using hfz2, by omega,
    hfp2, by rw [hoth2 fq hne1, hfq], by rw [hoth2 ft hne2, hft],
    fun hc => hne1 ((hx2_sc fp fq).mp hc), fun hc => hne2 ((hx2_sc fp ft).mp hc),
    fun hc => hne3 ((hx2_sc fq ft).mp hc),
    by simp only [s2, hy2_oL, if_neg (hnot_rest uh1 (by simp)), hh1],
    by simp only [s2, hy2_oL, if_neg (hnot_rest uh2 (by simp)), hh2],
    by simp only [List.map_cons, s2, hy2_oL, if_pos hya.symm, hmA.1]; congr 1
       exact (hmap_eq uAs (fun u hu => hnot_rest u (by simp [hu]))).trans hmA.2,
    (hmap_eq uB (fun u hu => hnot_rest u (by simp [hu]))).trans hmB,
    (hmap_eq uC (fun u hu => hnot_rest u (by simp [hu]))).trans hmC,
    (hmap_eq uP (fun u hu => hnot_rest u (by simp [hu]))).trans hmP,
    (hmap_eq uQ (fun u hu => hnot_rest u (by simp [hu]))).trans hmQ,
    (hmap_eq uT (fun u hu => hnot_rest u (by simp [hu]))).trans hmT,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfx2, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
  · have h1 : fullCycleType y2 + {w} =
        (h1 ::ₘ h2 ::ₘ (((w + 2) :: bA) ++ bB ++ bC ++ bP ++ bQ ++ bT : List ℕ)) + {w} := by
      rw [← hya_oL, hfy2, hfy, hya_oL]
      simp only [List.cons_append, multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  · have hmap_all : ([s2 uh1, s2 uh2] ++ (s2 u0 :: uAs.map s2) ++ uB.map s2 ++ uC.map s2 ++
        uP.map s2 ++ uQ.map s2 ++ uT.map s2) =
        ([uh1, uh2] ++ (u0 :: uAs) ++ uB ++ uC ++ uP ++ uQ ++ uT).map s2 := by simp [List.map_append]
    rw [hmap_all, List.pairwise_map]
    exact hpw.imp (fun {u v} huv hsc => huv ((hy2_sc u v).mp hsc))
  · intro u' hu'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
    rcases hu' with rfl | rfl
    · rcases hiH uh1 (by simp) with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩, ⟨e3, he3, hx3⟩⟩
      exact ⟨⟨s2 e1, (hy2_sc uh1 e1).mpr he1, hinc_p e1 hx1⟩,
             ⟨s2 e2, (hy2_sc uh1 e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩,
             ⟨s2 e3, (hy2_sc uh1 e3).mpr he3, hinc_oth ft hne2 e3 hx3⟩⟩
    · rcases hiH uh2 (by simp) with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩, ⟨e3, he3, hx3⟩⟩
      exact ⟨⟨s2 e1, (hy2_sc uh2 e1).mpr he1, hinc_p e1 hx1⟩,
             ⟨s2 e2, (hy2_sc uh2 e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩,
             ⟨s2 e3, (hy2_sc uh2 e3).mpr he3, hinc_oth ft hne2 e3 hx3⟩⟩
  · intro u' hu'
    have hu_in : ∃ u ∈ u0 :: uAs, s2 u = u' := by
      rcases List.mem_cons.mp hu' with rfl | hm
      · exact ⟨u0, by simp, rfl⟩
      · rcases List.mem_map.mp hm with ⟨u, hu, rfl⟩; exact ⟨u, by simp [hu], rfl⟩
    rcases hu_in with ⟨u, hu, rfl⟩
    rcases hiA u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_p e1 hx1⟩,
           ⟨s2 e2, (hy2_sc u e2).mpr he2, hinc_oth ft hne2 e2 hx2⟩⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiB u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_p e1 hx1⟩,
           ⟨s2 e2, (hy2_sc u e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiC u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_oth fq hne1 e1 hx1⟩,
           ⟨s2 e2, (hy2_sc u e2).mpr he2, hinc_oth ft hne2 e2 hx2⟩⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiP u hu with ⟨e1, he1, hx1⟩
    exact ⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_p e1 hx1⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiQ u hu with ⟨e1, he1, hx1⟩
    exact ⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_oth fq hne1 e1 hx1⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiT u hu with ⟨e1, he1, hx1⟩
    exact ⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_oth ft hne2 e1 hx1⟩

/-- Add 1 loop on `fp` onto the head of `bP`. -/
private lemma HasC2Theta.add_loop_P {d p q t s h1 h2 w : ℕ} {bA bB bC bP bQ bT : List ℕ}
    (h : HasC2Theta d p q t s 0 h1 h2 bA bB bC (w :: bP) bQ bT) :
    HasC2Theta (d + 2) (p + 1) q t (s + 1) 0 h1 h2 bA bB bC ((w + 2) :: bP) bQ bT := by
  rcases h with ⟨x, y, z, fp, fq, ft, uh1, uh2, uA, uB, uC, uP, uQ, uT,
    hxyz, htr, hfx, hfy, hfz, hd2, hfp, hfq, hft, hne1, hne2, hne3,
    hh1, hh2, hmA, hmB, hmC, hmP, hmQ, hmT, hpw, hiH, hiA, hiB, hiC, hiP, hiQ, hiT⟩
  rcases uP with _ | ⟨u0, uPs⟩
  · simp at hmP
  simp only [List.map_cons, List.cons.injEq] at hmP
  rcases hiP u0 (by simp) with ⟨a, hya, hxa⟩
  have hfz0 : fullCycleType z = Multiset.replicate (d / 2) 2 := by simpa using hfz
  rcases lift_loop_gen hxyz htr hfx hfz0 hfp hxa with
    ⟨x2, y2, z2, hxyz2, htr2, hfx2, hfy2, hfz2, hfp2, hoth2, hx2_sc, hy2_oL, hy2_sc, hinc_p, hinc_oth⟩
  let s2 : Fin d → Fin (d + 2) := fun i => i.succ.succ
  have hya_oL : oL y a = w := by rw [← oL_of_sameCycle hya, hmP.1]
  have hnot_rest : ∀ u ∈ ([uh1, uh2] ++ uA ++ uB ++ uC ++ uPs ++ uQ ++ uT), ¬ y.SameCycle a u := by
    intro u hu hsc
    have hperm : ([uh1, uh2] ++ uA ++ uB ++ uC ++ (u0 :: uPs) ++ uQ ++ uT).Perm
        (u0 :: ([uh1, uh2] ++ uA ++ uB ++ uC ++ uPs ++ uQ ++ uT)) := by
      have : [uh1, uh2] ++ uA ++ uB ++ uC ++ (u0 :: uPs) ++ uQ ++ uT =
          ([uh1, uh2] ++ uA ++ uB ++ uC) ++ (u0 :: (uPs ++ uQ ++ uT)) := by simp [List.append_assoc]
      rw [this]; exact List.perm_middle.trans (by simp [List.append_assoc])
    have hpw0 := (List.pairwise_cons.mp ((hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw)).1
    exact hpw0 u hu (hya.trans hsc)
  have hmap_eq : ∀ (L : List (Fin d)), (∀ u ∈ L, ¬ y.SameCycle a u) →
      (L.map s2).map (oL y2) = L.map (oL y) := by
    intro L hL; rw [List.map_map]; apply List.map_congr_left
    intro u hu; simp only [Function.comp_def, s2, hy2_oL, if_neg (hL u hu)]
  refine ⟨x2, y2, z2, s2 fp, s2 fq, s2 ft, s2 uh1, s2 uh2,
    uA.map s2, uB.map s2, uC.map s2, s2 u0 :: uPs.map s2, uQ.map s2, uT.map s2,
    hxyz2, htr2, ?_, ?_, by simpa using hfz2, by omega,
    hfp2, by rw [hoth2 fq hne1, hfq], by rw [hoth2 ft hne2, hft],
    fun hc => hne1 ((hx2_sc fp fq).mp hc), fun hc => hne2 ((hx2_sc fp ft).mp hc),
    fun hc => hne3 ((hx2_sc fq ft).mp hc),
    by simp only [s2, hy2_oL, if_neg (hnot_rest uh1 (by simp)), hh1],
    by simp only [s2, hy2_oL, if_neg (hnot_rest uh2 (by simp)), hh2],
    (hmap_eq uA (fun u hu => hnot_rest u (by simp [hu]))).trans hmA,
    (hmap_eq uB (fun u hu => hnot_rest u (by simp [hu]))).trans hmB,
    (hmap_eq uC (fun u hu => hnot_rest u (by simp [hu]))).trans hmC,
    by simp only [List.map_cons, s2, hy2_oL, if_pos hya.symm, hmP.1]; congr 1
       exact (hmap_eq uPs (fun u hu => hnot_rest u (by simp [hu]))).trans hmP.2,
    (hmap_eq uQ (fun u hu => hnot_rest u (by simp [hu]))).trans hmQ,
    (hmap_eq uT (fun u hu => hnot_rest u (by simp [hu]))).trans hmT,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfx2, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
  · have hperm1 : (bA ++ bB ++ bC ++ (w :: bP) ++ bQ ++ bT).Perm
        (w :: (bA ++ bB ++ bC ++ bP ++ bQ ++ bT)) := by
      have : bA ++ bB ++ bC ++ (w :: bP) ++ bQ ++ bT =
          (bA ++ bB ++ bC) ++ (w :: (bP ++ bQ ++ bT)) := by simp [List.append_assoc]
      rw [this]; exact List.perm_middle.trans (by simp [List.append_assoc])
    have hperm2 : (bA ++ bB ++ bC ++ ((w + 2) :: bP) ++ bQ ++ bT).Perm
        ((w + 2) :: (bA ++ bB ++ bC ++ bP ++ bQ ++ bT)) := by
      have : bA ++ bB ++ bC ++ ((w + 2) :: bP) ++ bQ ++ bT =
          (bA ++ bB ++ bC) ++ ((w + 2) :: (bP ++ bQ ++ bT)) := by simp [List.append_assoc]
      rw [this]; exact List.perm_middle.trans (by simp [List.append_assoc])
    have h1 : fullCycleType y2 + {w} =
        (h1 ::ₘ h2 ::ₘ (bA ++ bB ++ bC ++ ((w + 2) :: bP) ++ bQ ++ bT : List ℕ)) + {w} := by
      rw [← hya_oL, hfy2, hfy, hya_oL, Multiset.coe_eq_coe.mpr hperm1, Multiset.coe_eq_coe.mpr hperm2]
      simp only [multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  · have hmap_all : ([s2 uh1, s2 uh2] ++ uA.map s2 ++ uB.map s2 ++ uC.map s2 ++
        (s2 u0 :: uPs.map s2) ++ uQ.map s2 ++ uT.map s2) =
        ([uh1, uh2] ++ uA ++ uB ++ uC ++ (u0 :: uPs) ++ uQ ++ uT).map s2 := by simp [List.map_append]
    rw [hmap_all, List.pairwise_map]
    exact hpw.imp (fun {u v} huv hsc => huv ((hy2_sc u v).mp hsc))
  · intro u' hu'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
    rcases hu' with rfl | rfl
    · rcases hiH uh1 (by simp) with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩, ⟨e3, he3, hx3⟩⟩
      exact ⟨⟨s2 e1, (hy2_sc uh1 e1).mpr he1, hinc_p e1 hx1⟩,
             ⟨s2 e2, (hy2_sc uh1 e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩,
             ⟨s2 e3, (hy2_sc uh1 e3).mpr he3, hinc_oth ft hne2 e3 hx3⟩⟩
    · rcases hiH uh2 (by simp) with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩, ⟨e3, he3, hx3⟩⟩
      exact ⟨⟨s2 e1, (hy2_sc uh2 e1).mpr he1, hinc_p e1 hx1⟩,
             ⟨s2 e2, (hy2_sc uh2 e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩,
             ⟨s2 e3, (hy2_sc uh2 e3).mpr he3, hinc_oth ft hne2 e3 hx3⟩⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiA u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_p e1 hx1⟩,
           ⟨s2 e2, (hy2_sc u e2).mpr he2, hinc_oth ft hne2 e2 hx2⟩⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiB u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_p e1 hx1⟩,
           ⟨s2 e2, (hy2_sc u e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiC u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_oth fq hne1 e1 hx1⟩,
           ⟨s2 e2, (hy2_sc u e2).mpr he2, hinc_oth ft hne2 e2 hx2⟩⟩
  · intro u' hu'
    have hu_in : ∃ u ∈ u0 :: uPs, s2 u = u' := by
      rcases List.mem_cons.mp hu' with rfl | hm
      · exact ⟨u0, by simp, rfl⟩
      · rcases List.mem_map.mp hm with ⟨u, hu, rfl⟩; exact ⟨u, by simp [hu], rfl⟩
    rcases hu_in with ⟨u, hu, rfl⟩
    rcases hiP u hu with ⟨e1, he1, hx1⟩
    exact ⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_p e1 hx1⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiQ u hu with ⟨e1, he1, hx1⟩
    exact ⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_oth fq hne1 e1 hx1⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiT u hu with ⟨e1, he1, hx1⟩
    exact ⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_oth ft hne2 e1 hx1⟩

/-- Swap `fp ↔ fq` on `HasC2Theta` (swapping `bA ↔ bC` and `bP ↔ bQ`, leaving `bB` and `bT` fixed). -/
private lemma HasC2Theta.swap_pq {d p q t s r h1 h2 : ℕ} {bA bB bC bP bQ bT : List ℕ}
    (h : HasC2Theta d p q t s r h1 h2 bA bB bC bP bQ bT) :
    HasC2Theta d q p t s r h1 h2 bC bB bA bQ bP bT := by
  rcases h with ⟨x, y, z, fp, fq, ft, uh1, uh2, uA, uB, uC, uP, uQ, uT,
    hxyz, htr, hfx, hfy, hfz, hd2, hfp, hfq, hft, hne1, hne2, hne3,
    hh1, hh2, hmA, hmB, hmC, hmP, hmQ, hmT, hpw, hiH, hiA, hiB, hiC, hiP, hiQ, hiT⟩
  refine ⟨x, y, z, fq, fp, ft, uh1, uh2, uC, uB, uA, uQ, uP, uT,
    hxyz, htr, by rw [hfx, Multiset.cons_swap], ?_, hfz, hd2, hfq, hfp, hft,
    fun hc => hne1 hc.symm, hne3, hne2,
    hh1, hh2, hmC, hmB, hmA, hmQ, hmP, hmT, ?_,
    fun u hu => ⟨(hiH u hu).2.1, (hiH u hu).1, (hiH u hu).2.2⟩,
    hiC, fun u hu => ⟨(hiB u hu).2, (hiB u hu).1⟩, hiA, hiQ, hiP, hiT⟩
  · rw [hfy]
    have h1 : (bA ++ bB ++ bC).Perm (bC ++ bB ++ bA) :=
      List.perm_append_comm.trans (by
        simp only [List.append_assoc]; exact List.Perm.append_left bC List.perm_append_comm)
    have h2 : (bP ++ bQ ++ bT).Perm (bQ ++ bP ++ bT) :=
      List.perm_append_comm.append (List.Perm.refl bT)
    have hp : (bA ++ bB ++ bC ++ bP ++ bQ ++ bT).Perm (bC ++ bB ++ bA ++ bQ ++ bP ++ bT) := by
      simpa only [List.append_assoc] using h1.append h2
    rw [Multiset.coe_eq_coe.mpr hp]
  · have h1 : (uA ++ uB ++ uC).Perm (uC ++ uB ++ uA) :=
      List.perm_append_comm.trans (by
        simp only [List.append_assoc]; exact List.Perm.append_left uC List.perm_append_comm)
    have h2 : (uP ++ uQ ++ uT).Perm (uQ ++ uP ++ uT) :=
      List.perm_append_comm.append (List.Perm.refl uT)
    have hp : ([uh1, uh2] ++ uA ++ uB ++ uC ++ uP ++ uQ ++ uT).Perm
        ([uh1, uh2] ++ uC ++ uB ++ uA ++ uQ ++ uP ++ uT) := by
      simpa only [List.append_assoc] using List.Perm.append_left [uh1, uh2] (h1.append h2)
    exact (hp.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw

/-- Attach 1 pendant edge on `fp` onto the head of `bA`, adding `1` to `bP`. -/
private lemma HasC2Theta.add_pendant_A_p {d p q t s h1 h2 w : ℕ} {bA bB bC bP bQ bT : List ℕ}
    (h : HasC2Theta d p q t s 0 h1 h2 (w :: bA) bB bC bP bQ bT) :
    HasC2Theta (d + 2) (p + 2) q t s 0 h1 h2 ((w + 1) :: bA) bB bC (1 :: bP) bQ bT := by
  rcases h with ⟨x, y, z, fp, fq, ft, uh1, uh2, uA, uB, uC, uP, uQ, uT,
    hxyz, htr, hfx, hfy, hfz, hd2, hfp, hfq, hft, hne1, hne2, hne3,
    hh1, hh2, hmA, hmB, hmC, hmP, hmQ, hmT, hpw, hiH, hiA, hiB, hiC, hiP, hiQ, hiT⟩
  rcases uA with _ | ⟨u0, uAs⟩
  · simp at hmA
  simp only [List.map_cons, List.cons.injEq] at hmA
  rcases (hiA u0 (by simp)).1 with ⟨a, hya, hxa⟩
  have hfz0 : fullCycleType z = Multiset.replicate (d / 2) 2 := by simpa using hfz
  rcases lift_pendant_gen hxyz htr hfx hfz0 hfp hxa with
    ⟨x2, y2, z2, hxyz2, htr2, hfx2, hfy2, hfz2, hfp2, hoth2, hx2_sc, hy2_0, hx2_0, hy2_n0,
     hy2_oL, hy2_sc, hinc_p, hinc_oth⟩
  let s2 : Fin d → Fin (d + 2) := fun i => i.succ.succ
  have hya_oL : oL y a = w := by rw [← oL_of_sameCycle hya, hmA.1]
  have hnot_rest : ∀ u ∈ ([uh1, uh2] ++ uAs ++ uB ++ uC ++ uP ++ uQ ++ uT), ¬ y.SameCycle a u := by
    intro u hu hsc
    have hperm : ([uh1, uh2] ++ (u0 :: uAs) ++ uB ++ uC ++ uP ++ uQ ++ uT).Perm
        (u0 :: ([uh1, uh2] ++ uAs ++ uB ++ uC ++ uP ++ uQ ++ uT)) := by
      simp only [List.append_assoc]; exact List.perm_middle
    have hpw0 := (List.pairwise_cons.mp ((hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw)).1
    exact hpw0 u hu (hya.trans hsc)
  have hmap_eq : ∀ (L : List (Fin d)), (∀ u ∈ L, ¬ y.SameCycle a u) →
      (L.map s2).map (oL y2) = L.map (oL y) := by
    intro L hL; rw [List.map_map]; apply List.map_congr_left
    intro u hu; simp only [Function.comp_def, s2, hy2_oL, if_neg (hL u hu)]
  refine ⟨x2, y2, z2, s2 fp, s2 fq, s2 ft, s2 uh1, s2 uh2,
    s2 u0 :: uAs.map s2, uB.map s2, uC.map s2, 0 :: uP.map s2, uQ.map s2, uT.map s2,
    hxyz2, htr2, hfx2, ?_, by simpa using hfz2, by omega,
    hfp2, by rw [hoth2 fq hne1, hfq], by rw [hoth2 ft hne2, hft],
    fun hc => hne1 ((hx2_sc fp fq).mp hc), fun hc => hne2 ((hx2_sc fp ft).mp hc),
    fun hc => hne3 ((hx2_sc fq ft).mp hc),
    by simp only [s2, hy2_oL, if_neg (hnot_rest uh1 (by simp)), hh1],
    by simp only [s2, hy2_oL, if_neg (hnot_rest uh2 (by simp)), hh2],
    by simp only [List.map_cons, s2, hy2_oL, if_pos hya.symm, hmA.1]; congr 1
       exact (hmap_eq uAs (fun u hu => hnot_rest u (by simp [hu]))).trans hmA.2,
    (hmap_eq uB (fun u hu => hnot_rest u (by simp [hu]))).trans hmB,
    (hmap_eq uC (fun u hu => hnot_rest u (by simp [hu]))).trans hmC,
    by simp only [List.map_cons, hy2_0]; congr 1
       exact (hmap_eq uP (fun u hu => hnot_rest u (by simp [hu]))).trans hmP,
    (hmap_eq uQ (fun u hu => hnot_rest u (by simp [hu]))).trans hmQ,
    (hmap_eq uT (fun u hu => hnot_rest u (by simp [hu]))).trans hmT,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hperm : (((w + 1) :: bA) ++ bB ++ bC ++ (1 :: bP) ++ bQ ++ bT).Perm
        (1 :: (w + 1) :: (bA ++ bB ++ bC ++ bP ++ bQ ++ bT)) := by
      have : ((w + 1) :: bA) ++ bB ++ bC ++ (1 :: bP) ++ bQ ++ bT =
          ((w + 1) :: (bA ++ bB ++ bC)) ++ (1 :: (bP ++ bQ ++ bT)) := by simp [List.append_assoc]
      rw [this]; exact List.perm_middle.trans (by simp [List.append_assoc])
    have h1 : fullCycleType y2 + {w} =
        (h1 ::ₘ h2 ::ₘ (((w + 1) :: bA) ++ bB ++ bC ++ (1 :: bP) ++ bQ ++ bT : List ℕ)) + {w} := by
      rw [← hya_oL, hfy2, hfy, hya_oL, Multiset.coe_eq_coe.mpr hperm]
      simp only [List.cons_append, multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  · have hperm : ([s2 uh1, s2 uh2] ++ (s2 u0 :: uAs.map s2) ++ uB.map s2 ++ uC.map s2 ++
        (0 :: uP.map s2) ++ uQ.map s2 ++ uT.map s2).Perm
        (0 :: ([uh1, uh2] ++ (u0 :: uAs) ++ uB ++ uC ++ uP ++ uQ ++ uT).map s2) := by
      have : [s2 uh1, s2 uh2] ++ (s2 u0 :: uAs.map s2) ++ uB.map s2 ++ uC.map s2 ++
          (0 :: uP.map s2) ++ uQ.map s2 ++ uT.map s2 =
          ([s2 uh1, s2 uh2] ++ (s2 u0 :: uAs.map s2) ++ uB.map s2 ++ uC.map s2) ++
          (0 :: (uP.map s2 ++ uQ.map s2 ++ uT.map s2)) := by simp [List.append_assoc]
      rw [this]
      exact List.perm_middle.trans (by simp [List.append_assoc, List.map_append])
    rw [hperm.pairwise_iff (fun {_ _} h h' => h h'.symm), List.pairwise_cons]
    refine ⟨fun u' hu' => ?_, ?_⟩
    · rcases List.mem_map.mp hu' with ⟨u, _, rfl⟩; exact hy2_n0 u
    · rw [List.pairwise_map]; exact hpw.imp (fun {u v} huv hsc => huv ((hy2_sc u v).mp hsc))
  · intro u' hu'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
    rcases hu' with rfl | rfl
    · rcases hiH uh1 (by simp) with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩, ⟨e3, he3, hx3⟩⟩
      exact ⟨⟨s2 e1, (hy2_sc uh1 e1).mpr he1, hinc_p e1 hx1⟩,
             ⟨s2 e2, (hy2_sc uh1 e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩,
             ⟨s2 e3, (hy2_sc uh1 e3).mpr he3, hinc_oth ft hne2 e3 hx3⟩⟩
    · rcases hiH uh2 (by simp) with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩, ⟨e3, he3, hx3⟩⟩
      exact ⟨⟨s2 e1, (hy2_sc uh2 e1).mpr he1, hinc_p e1 hx1⟩,
             ⟨s2 e2, (hy2_sc uh2 e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩,
             ⟨s2 e3, (hy2_sc uh2 e3).mpr he3, hinc_oth ft hne2 e3 hx3⟩⟩
  · intro u' hu'
    have hu_in : ∃ u ∈ u0 :: uAs, s2 u = u' := by
      rcases List.mem_cons.mp hu' with rfl | hm
      · exact ⟨u0, by simp, rfl⟩
      · rcases List.mem_map.mp hm with ⟨u, hu, rfl⟩; exact ⟨u, by simp [hu], rfl⟩
    rcases hu_in with ⟨u, hu, rfl⟩
    rcases hiA u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_p e1 hx1⟩,
           ⟨s2 e2, (hy2_sc u e2).mpr he2, hinc_oth ft hne2 e2 hx2⟩⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiB u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_p e1 hx1⟩,
           ⟨s2 e2, (hy2_sc u e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiC u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_oth fq hne1 e1 hx1⟩,
           ⟨s2 e2, (hy2_sc u e2).mpr he2, hinc_oth ft hne2 e2 hx2⟩⟩
  · intro u' hu'
    rcases List.mem_cons.mp hu' with rfl | hm
    · exact ⟨0, SameCycle.refl _ 0, hx2_0⟩
    · rcases List.mem_map.mp hm with ⟨u, hu, rfl⟩
      rcases hiP u hu with ⟨e1, he1, hx1⟩
      exact ⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_p e1 hx1⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiQ u hu with ⟨e1, he1, hx1⟩
    exact ⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_oth fq hne1 e1 hx1⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiT u hu with ⟨e1, he1, hx1⟩
    exact ⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_oth ft hne2 e1 hx1⟩

/-- Attach 1 pendant edge on `fp` onto the head of `bB`, adding `1` to `bP`. -/
private lemma HasC2Theta.add_pendant_B_p {d p q t s h1 h2 w : ℕ} {bA bB bC bP bQ bT : List ℕ}
    (h : HasC2Theta d p q t s 0 h1 h2 bA (w :: bB) bC bP bQ bT) :
    HasC2Theta (d + 2) (p + 2) q t s 0 h1 h2 bA ((w + 1) :: bB) bC (1 :: bP) bQ bT :=
  h.rot.rot.swap_pq.add_pendant_A_p.swap_pq.rot

/-- Attach 1 pendant edge on `fp` onto the head of `bP`, turning `w :: bP` into `1 :: (w + 1) :: bP`. -/
private lemma HasC2Theta.add_pendant_P {d p q t s h1 h2 w : ℕ} {bA bB bC bP bQ bT : List ℕ}
    (h : HasC2Theta d p q t s 0 h1 h2 bA bB bC (w :: bP) bQ bT) :
    HasC2Theta (d + 2) (p + 2) q t s 0 h1 h2 bA bB bC (1 :: (w + 1) :: bP) bQ bT := by
  rcases h with ⟨x, y, z, fp, fq, ft, uh1, uh2, uA, uB, uC, uP, uQ, uT,
    hxyz, htr, hfx, hfy, hfz, hd2, hfp, hfq, hft, hne1, hne2, hne3,
    hh1, hh2, hmA, hmB, hmC, hmP, hmQ, hmT, hpw, hiH, hiA, hiB, hiC, hiP, hiQ, hiT⟩
  rcases uP with _ | ⟨u0, uPs⟩
  · simp at hmP
  simp only [List.map_cons, List.cons.injEq] at hmP
  rcases hiP u0 (by simp) with ⟨a, hya, hxa⟩
  have hfz0 : fullCycleType z = Multiset.replicate (d / 2) 2 := by simpa using hfz
  rcases lift_pendant_gen hxyz htr hfx hfz0 hfp hxa with
    ⟨x2, y2, z2, hxyz2, htr2, hfx2, hfy2, hfz2, hfp2, hoth2, hx2_sc, hy2_0, hx2_0, hy2_n0,
     hy2_oL, hy2_sc, hinc_p, hinc_oth⟩
  let s2 : Fin d → Fin (d + 2) := fun i => i.succ.succ
  have hya_oL : oL y a = w := by rw [← oL_of_sameCycle hya, hmP.1]
  have hnot_rest : ∀ u ∈ ([uh1, uh2] ++ uA ++ uB ++ uC ++ uPs ++ uQ ++ uT), ¬ y.SameCycle a u := by
    intro u hu hsc
    have hperm : ([uh1, uh2] ++ uA ++ uB ++ uC ++ (u0 :: uPs) ++ uQ ++ uT).Perm
        (u0 :: ([uh1, uh2] ++ uA ++ uB ++ uC ++ uPs ++ uQ ++ uT)) := by
      have : [uh1, uh2] ++ uA ++ uB ++ uC ++ (u0 :: uPs) ++ uQ ++ uT =
          ([uh1, uh2] ++ uA ++ uB ++ uC) ++ (u0 :: (uPs ++ uQ ++ uT)) := by simp [List.append_assoc]
      rw [this]; exact List.perm_middle.trans (by simp [List.append_assoc])
    have hpw0 := (List.pairwise_cons.mp ((hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw)).1
    exact hpw0 u hu (hya.trans hsc)
  have hmap_eq : ∀ (L : List (Fin d)), (∀ u ∈ L, ¬ y.SameCycle a u) →
      (L.map s2).map (oL y2) = L.map (oL y) := by
    intro L hL; rw [List.map_map]; apply List.map_congr_left
    intro u hu; simp only [Function.comp_def, s2, hy2_oL, if_neg (hL u hu)]
  refine ⟨x2, y2, z2, s2 fp, s2 fq, s2 ft, s2 uh1, s2 uh2,
    uA.map s2, uB.map s2, uC.map s2, 0 :: s2 u0 :: uPs.map s2, uQ.map s2, uT.map s2,
    hxyz2, htr2, hfx2, ?_, by simpa using hfz2, by omega,
    hfp2, by rw [hoth2 fq hne1, hfq], by rw [hoth2 ft hne2, hft],
    fun hc => hne1 ((hx2_sc fp fq).mp hc), fun hc => hne2 ((hx2_sc fp ft).mp hc),
    fun hc => hne3 ((hx2_sc fq ft).mp hc),
    by simp only [s2, hy2_oL, if_neg (hnot_rest uh1 (by simp)), hh1],
    by simp only [s2, hy2_oL, if_neg (hnot_rest uh2 (by simp)), hh2],
    (hmap_eq uA (fun u hu => hnot_rest u (by simp [hu]))).trans hmA,
    (hmap_eq uB (fun u hu => hnot_rest u (by simp [hu]))).trans hmB,
    (hmap_eq uC (fun u hu => hnot_rest u (by simp [hu]))).trans hmC,
    by simp only [List.map_cons, hy2_0, s2, hy2_oL, if_pos hya.symm, hmP.1]; congr 2
       exact (hmap_eq uPs (fun u hu => hnot_rest u (by simp [hu]))).trans hmP.2,
    (hmap_eq uQ (fun u hu => hnot_rest u (by simp [hu]))).trans hmQ,
    (hmap_eq uT (fun u hu => hnot_rest u (by simp [hu]))).trans hmT,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hperm1 : (bA ++ bB ++ bC ++ (w :: bP) ++ bQ ++ bT).Perm
        (w :: (bA ++ bB ++ bC ++ bP ++ bQ ++ bT)) := by
      have : bA ++ bB ++ bC ++ (w :: bP) ++ bQ ++ bT =
          (bA ++ bB ++ bC) ++ (w :: (bP ++ bQ ++ bT)) := by simp [List.append_assoc]
      rw [this]; exact List.perm_middle.trans (by simp [List.append_assoc])
    have hperm2 : (bA ++ bB ++ bC ++ (1 :: (w + 1) :: bP) ++ bQ ++ bT).Perm
        (1 :: (w + 1) :: (bA ++ bB ++ bC ++ bP ++ bQ ++ bT)) := by
      have : bA ++ bB ++ bC ++ (1 :: (w + 1) :: bP) ++ bQ ++ bT =
          (bA ++ bB ++ bC) ++ (1 :: (w + 1) :: (bP ++ bQ ++ bT)) := by simp [List.append_assoc]
      rw [this]
      exact List.perm_middle.trans ((List.Perm.cons 1 List.perm_middle).trans
        (by simp [List.append_assoc]))
    have h1 : fullCycleType y2 + {w} =
        (h1 ::ₘ h2 ::ₘ (bA ++ bB ++ bC ++ (1 :: (w + 1) :: bP) ++ bQ ++ bT : List ℕ)) + {w} := by
      rw [← hya_oL, hfy2, hfy, hya_oL, Multiset.coe_eq_coe.mpr hperm1, Multiset.coe_eq_coe.mpr hperm2]
      simp only [multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  · have hperm : ([s2 uh1, s2 uh2] ++ uA.map s2 ++ uB.map s2 ++ uC.map s2 ++
        (0 :: s2 u0 :: uPs.map s2) ++ uQ.map s2 ++ uT.map s2).Perm
        (0 :: ([uh1, uh2] ++ uA ++ uB ++ uC ++ (u0 :: uPs) ++ uQ ++ uT).map s2) := by
      have : [s2 uh1, s2 uh2] ++ uA.map s2 ++ uB.map s2 ++ uC.map s2 ++
          (0 :: s2 u0 :: uPs.map s2) ++ uQ.map s2 ++ uT.map s2 =
          ([s2 uh1, s2 uh2] ++ uA.map s2 ++ uB.map s2 ++ uC.map s2) ++
          (0 :: (s2 u0 :: uPs.map s2 ++ uQ.map s2 ++ uT.map s2)) := by simp [List.append_assoc]
      rw [this]
      exact List.perm_middle.trans (by simp [List.append_assoc, List.map_append])
    rw [hperm.pairwise_iff (fun {_ _} h h' => h h'.symm), List.pairwise_cons]
    refine ⟨fun u' hu' => ?_, ?_⟩
    · rcases List.mem_map.mp hu' with ⟨u, _, rfl⟩; exact hy2_n0 u
    · rw [List.pairwise_map]; exact hpw.imp (fun {u v} huv hsc => huv ((hy2_sc u v).mp hsc))
  · intro u' hu'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
    rcases hu' with rfl | rfl
    · rcases hiH uh1 (by simp) with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩, ⟨e3, he3, hx3⟩⟩
      exact ⟨⟨s2 e1, (hy2_sc uh1 e1).mpr he1, hinc_p e1 hx1⟩,
             ⟨s2 e2, (hy2_sc uh1 e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩,
             ⟨s2 e3, (hy2_sc uh1 e3).mpr he3, hinc_oth ft hne2 e3 hx3⟩⟩
    · rcases hiH uh2 (by simp) with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩, ⟨e3, he3, hx3⟩⟩
      exact ⟨⟨s2 e1, (hy2_sc uh2 e1).mpr he1, hinc_p e1 hx1⟩,
             ⟨s2 e2, (hy2_sc uh2 e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩,
             ⟨s2 e3, (hy2_sc uh2 e3).mpr he3, hinc_oth ft hne2 e3 hx3⟩⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiA u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_p e1 hx1⟩,
           ⟨s2 e2, (hy2_sc u e2).mpr he2, hinc_oth ft hne2 e2 hx2⟩⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiB u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_p e1 hx1⟩,
           ⟨s2 e2, (hy2_sc u e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiC u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_oth fq hne1 e1 hx1⟩,
           ⟨s2 e2, (hy2_sc u e2).mpr he2, hinc_oth ft hne2 e2 hx2⟩⟩
  · intro u' hu'
    rcases List.mem_cons.mp hu' with rfl | hm
    · exact ⟨0, SameCycle.refl _ 0, hx2_0⟩
    · have hu_in : ∃ u ∈ u0 :: uPs, s2 u = u' := by
        rcases List.mem_cons.mp hm with rfl | hm2
        · exact ⟨u0, by simp, rfl⟩
        · rcases List.mem_map.mp hm2 with ⟨u, hu, rfl⟩; exact ⟨u, by simp [hu], rfl⟩
      rcases hu_in with ⟨u, hu, rfl⟩
      rcases hiP u hu with ⟨e1, he1, hx1⟩
      exact ⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_p e1 hx1⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiQ u hu with ⟨e1, he1, hx1⟩
    exact ⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_oth fq hne1 e1 hx1⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiT u hu with ⟨e1, he1, hx1⟩
    exact ⟨s2 e1, (hy2_sc u e1).mpr he1, hinc_oth ft hne2 e1 hx1⟩

/-- Attach 1 black leaf (`lift_opW`) on `fp` onto hub `h1`. -/
private lemma HasC2Theta.add_leaf_h1 {d p q t s r h1 h2 : ℕ} {bA bB bC bP bQ bT : List ℕ}
    (h : HasC2Theta d p q t s r h1 h2 bA bB bC bP bQ bT) :
    HasC2Theta (d + 1) (p + 1) q t s (r + 1) (h1 + 1) h2 bA bB bC bP bQ bT := by
  rcases h with ⟨x, y, z, fp, fq, ft, uh1, uh2, uA, uB, uC, uP, uQ, uT,
    hxyz, htr, hfx, hfy, hfz, hd2, hfp, hfq, hft, hne1, hne2, hne3,
    hh1, hh2, hmA, hmB, hmC, hmP, hmQ, hmT, hpw, hiH, hiA, hiB, hiC, hiP, hiQ, hiT⟩
  rcases (hiH uh1 (by simp)).1 with ⟨a, hya, hxa⟩
  rcases lift_leaf_gen hxyz htr hfx hfz hd2 hfp hxa with
    ⟨x1, y1, z1, hxyz1, htr1, hfx1, hfy1, hfz1, hfp1, hoth1, hx1_sc, hy1_oL, hy1_sc, hinc_p, hinc_oth⟩
  have hya_oL : oL y a = h1 := by rw [← oL_of_sameCycle hya, hh1]
  have hnot_rest : ∀ u ∈ ([uh2] ++ uA ++ uB ++ uC ++ uP ++ uQ ++ uT), ¬ y.SameCycle a u := by
    intro u hu hsc
    have hpw0 : ∀ v ∈ ([uh2] ++ uA ++ uB ++ uC ++ uP ++ uQ ++ uT), ¬ y.SameCycle uh1 v := by
      have := (List.pairwise_cons.mp (by simpa only [List.cons_append, List.nil_append] using hpw)).1
      simpa only [List.cons_append, List.nil_append] using this
    exact hpw0 u hu (hya.trans hsc)
  have hmap_eq : ∀ (L : List (Fin d)), (∀ u ∈ L, ¬ y.SameCycle a u) →
      (L.map Fin.succ).map (oL y1) = L.map (oL y) := by
    intro L hL; rw [List.map_map]; apply List.map_congr_left
    intro u hu; simp only [Function.comp_def, hy1_oL, if_neg (hL u hu)]
  refine ⟨x1, y1, z1, fp.succ, fq.succ, ft.succ, uh1.succ, uh2.succ,
    uA.map Fin.succ, uB.map Fin.succ, uC.map Fin.succ,
    uP.map Fin.succ, uQ.map Fin.succ, uT.map Fin.succ,
    hxyz1, htr1, hfx1, ?_, hfz1, by omega,
    hfp1, by rw [hoth1 fq hne1, hfq], by rw [hoth1 ft hne2, hft],
    fun hc => hne1 ((hx1_sc fp fq).mp hc), fun hc => hne2 ((hx1_sc fp ft).mp hc),
    fun hc => hne3 ((hx1_sc fq ft).mp hc),
    by simp only [hy1_oL, if_pos hya.symm, hh1],
    by simp only [hy1_oL, if_neg (hnot_rest uh2 (by simp)), hh2],
    (hmap_eq uA (fun u hu => hnot_rest u (by simp [hu]))).trans hmA,
    (hmap_eq uB (fun u hu => hnot_rest u (by simp [hu]))).trans hmB,
    (hmap_eq uC (fun u hu => hnot_rest u (by simp [hu]))).trans hmC,
    (hmap_eq uP (fun u hu => hnot_rest u (by simp [hu]))).trans hmP,
    (hmap_eq uQ (fun u hu => hnot_rest u (by simp [hu]))).trans hmQ,
    (hmap_eq uT (fun u hu => hnot_rest u (by simp [hu]))).trans hmT,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : fullCycleType y1 + {h1} =
        ((h1 + 1) ::ₘ h2 ::ₘ ((bA ++ bB ++ bC ++ bP ++ bQ ++ bT : List ℕ) : Multiset ℕ)) + {h1} := by
      rw [← hya_oL, hfy1, hfy, hya_oL]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  · have hmap_all : ([uh1.succ, uh2.succ] ++ uA.map Fin.succ ++ uB.map Fin.succ ++ uC.map Fin.succ ++
        uP.map Fin.succ ++ uQ.map Fin.succ ++ uT.map Fin.succ) =
        ([uh1, uh2] ++ uA ++ uB ++ uC ++ uP ++ uQ ++ uT).map Fin.succ := by simp [List.map_append]
    rw [hmap_all, List.pairwise_map]
    exact hpw.imp (fun {u v} huv hsc => huv ((hy1_sc u v).mp hsc))
  · intro u' hu'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
    rcases hu' with rfl | rfl
    · rcases hiH uh1 (by simp) with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩, ⟨e3, he3, hx3⟩⟩
      exact ⟨⟨e1.succ, (hy1_sc uh1 e1).mpr he1, hinc_p e1 hx1⟩,
             ⟨e2.succ, (hy1_sc uh1 e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩,
             ⟨e3.succ, (hy1_sc uh1 e3).mpr he3, hinc_oth ft hne2 e3 hx3⟩⟩
    · rcases hiH uh2 (by simp) with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩, ⟨e3, he3, hx3⟩⟩
      exact ⟨⟨e1.succ, (hy1_sc uh2 e1).mpr he1, hinc_p e1 hx1⟩,
             ⟨e2.succ, (hy1_sc uh2 e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩,
             ⟨e3.succ, (hy1_sc uh2 e3).mpr he3, hinc_oth ft hne2 e3 hx3⟩⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiA u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨e1.succ, (hy1_sc u e1).mpr he1, hinc_p e1 hx1⟩,
           ⟨e2.succ, (hy1_sc u e2).mpr he2, hinc_oth ft hne2 e2 hx2⟩⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiB u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨e1.succ, (hy1_sc u e1).mpr he1, hinc_p e1 hx1⟩,
           ⟨e2.succ, (hy1_sc u e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiC u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨e1.succ, (hy1_sc u e1).mpr he1, hinc_oth fq hne1 e1 hx1⟩,
           ⟨e2.succ, (hy1_sc u e2).mpr he2, hinc_oth ft hne2 e2 hx2⟩⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiP u hu with ⟨e1, he1, hx1⟩
    exact ⟨e1.succ, (hy1_sc u e1).mpr he1, hinc_p e1 hx1⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiQ u hu with ⟨e1, he1, hx1⟩
    exact ⟨e1.succ, (hy1_sc u e1).mpr he1, hinc_oth fq hne1 e1 hx1⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiT u hu with ⟨e1, he1, hx1⟩
    exact ⟨e1.succ, (hy1_sc u e1).mpr he1, hinc_oth ft hne2 e1 hx1⟩

/-- Attach 1 black leaf (`lift_opW`) on `fp` onto the head of `bA`. -/
private lemma HasC2Theta.add_leaf_A_p {d p q t s r h1 h2 w : ℕ} {bA bB bC bP bQ bT : List ℕ}
    (h : HasC2Theta d p q t s r h1 h2 (w :: bA) bB bC bP bQ bT) :
    HasC2Theta (d + 1) (p + 1) q t s (r + 1) h1 h2 ((w + 1) :: bA) bB bC bP bQ bT := by
  rcases h with ⟨x, y, z, fp, fq, ft, uh1, uh2, uA, uB, uC, uP, uQ, uT,
    hxyz, htr, hfx, hfy, hfz, hd2, hfp, hfq, hft, hne1, hne2, hne3,
    hh1, hh2, hmA, hmB, hmC, hmP, hmQ, hmT, hpw, hiH, hiA, hiB, hiC, hiP, hiQ, hiT⟩
  rcases uA with _ | ⟨u0, uAs⟩
  · simp at hmA
  simp only [List.map_cons, List.cons.injEq] at hmA
  rcases (hiA u0 (by simp)).1 with ⟨a, hya, hxa⟩
  rcases lift_leaf_gen hxyz htr hfx hfz hd2 hfp hxa with
    ⟨x1, y1, z1, hxyz1, htr1, hfx1, hfy1, hfz1, hfp1, hoth1, hx1_sc, hy1_oL, hy1_sc, hinc_p, hinc_oth⟩
  have hya_oL : oL y a = w := by rw [← oL_of_sameCycle hya, hmA.1]
  have hnot_rest : ∀ u ∈ ([uh1, uh2] ++ uAs ++ uB ++ uC ++ uP ++ uQ ++ uT), ¬ y.SameCycle a u := by
    intro u hu hsc
    have hperm : ([uh1, uh2] ++ (u0 :: uAs) ++ uB ++ uC ++ uP ++ uQ ++ uT).Perm
        (u0 :: ([uh1, uh2] ++ uAs ++ uB ++ uC ++ uP ++ uQ ++ uT)) := by
      simp only [List.append_assoc]; exact List.perm_middle
    have hpw0 := (List.pairwise_cons.mp ((hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw)).1
    exact hpw0 u hu (hya.trans hsc)
  have hmap_eq : ∀ (L : List (Fin d)), (∀ u ∈ L, ¬ y.SameCycle a u) →
      (L.map Fin.succ).map (oL y1) = L.map (oL y) := by
    intro L hL; rw [List.map_map]; apply List.map_congr_left
    intro u hu; simp only [Function.comp_def, hy1_oL, if_neg (hL u hu)]
  refine ⟨x1, y1, z1, fp.succ, fq.succ, ft.succ, uh1.succ, uh2.succ,
    u0.succ :: uAs.map Fin.succ, uB.map Fin.succ, uC.map Fin.succ,
    uP.map Fin.succ, uQ.map Fin.succ, uT.map Fin.succ,
    hxyz1, htr1, hfx1, ?_, hfz1, by omega,
    hfp1, by rw [hoth1 fq hne1, hfq], by rw [hoth1 ft hne2, hft],
    fun hc => hne1 ((hx1_sc fp fq).mp hc), fun hc => hne2 ((hx1_sc fp ft).mp hc),
    fun hc => hne3 ((hx1_sc fq ft).mp hc),
    by simp only [hy1_oL, if_neg (hnot_rest uh1 (by simp)), hh1],
    by simp only [hy1_oL, if_neg (hnot_rest uh2 (by simp)), hh2],
    by simp only [List.map_cons, hy1_oL, if_pos hya.symm, hmA.1]; congr 1
       exact (hmap_eq uAs (fun u hu => hnot_rest u (by simp [hu]))).trans hmA.2,
    (hmap_eq uB (fun u hu => hnot_rest u (by simp [hu]))).trans hmB,
    (hmap_eq uC (fun u hu => hnot_rest u (by simp [hu]))).trans hmC,
    (hmap_eq uP (fun u hu => hnot_rest u (by simp [hu]))).trans hmP,
    (hmap_eq uQ (fun u hu => hnot_rest u (by simp [hu]))).trans hmQ,
    (hmap_eq uT (fun u hu => hnot_rest u (by simp [hu]))).trans hmT,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : fullCycleType y1 + {w} =
        (h1 ::ₘ h2 ::ₘ (((w + 1) :: bA) ++ bB ++ bC ++ bP ++ bQ ++ bT : List ℕ)) + {w} := by
      rw [← hya_oL, hfy1, hfy, hya_oL]
      simp only [List.cons_append, multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  · have hmap_all : ([uh1.succ, uh2.succ] ++ (u0.succ :: uAs.map Fin.succ) ++ uB.map Fin.succ ++
        uC.map Fin.succ ++ uP.map Fin.succ ++ uQ.map Fin.succ ++ uT.map Fin.succ) =
        ([uh1, uh2] ++ (u0 :: uAs) ++ uB ++ uC ++ uP ++ uQ ++ uT).map Fin.succ := by simp [List.map_append]
    rw [hmap_all, List.pairwise_map]
    exact hpw.imp (fun {u v} huv hsc => huv ((hy1_sc u v).mp hsc))
  · intro u' hu'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
    rcases hu' with rfl | rfl
    · rcases hiH uh1 (by simp) with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩, ⟨e3, he3, hx3⟩⟩
      exact ⟨⟨e1.succ, (hy1_sc uh1 e1).mpr he1, hinc_p e1 hx1⟩,
             ⟨e2.succ, (hy1_sc uh1 e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩,
             ⟨e3.succ, (hy1_sc uh1 e3).mpr he3, hinc_oth ft hne2 e3 hx3⟩⟩
    · rcases hiH uh2 (by simp) with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩, ⟨e3, he3, hx3⟩⟩
      exact ⟨⟨e1.succ, (hy1_sc uh2 e1).mpr he1, hinc_p e1 hx1⟩,
             ⟨e2.succ, (hy1_sc uh2 e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩,
             ⟨e3.succ, (hy1_sc uh2 e3).mpr he3, hinc_oth ft hne2 e3 hx3⟩⟩
  · intro u' hu'
    have hu_in : ∃ u ∈ u0 :: uAs, u.succ = u' := by
      rcases List.mem_cons.mp hu' with rfl | hm
      · exact ⟨u0, by simp, rfl⟩
      · rcases List.mem_map.mp hm with ⟨u, hu, rfl⟩; exact ⟨u, by simp [hu], rfl⟩
    rcases hu_in with ⟨u, hu, rfl⟩
    rcases hiA u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨e1.succ, (hy1_sc u e1).mpr he1, hinc_p e1 hx1⟩,
           ⟨e2.succ, (hy1_sc u e2).mpr he2, hinc_oth ft hne2 e2 hx2⟩⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiB u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨e1.succ, (hy1_sc u e1).mpr he1, hinc_p e1 hx1⟩,
           ⟨e2.succ, (hy1_sc u e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiC u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨e1.succ, (hy1_sc u e1).mpr he1, hinc_oth fq hne1 e1 hx1⟩,
           ⟨e2.succ, (hy1_sc u e2).mpr he2, hinc_oth ft hne2 e2 hx2⟩⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiP u hu with ⟨e1, he1, hx1⟩
    exact ⟨e1.succ, (hy1_sc u e1).mpr he1, hinc_p e1 hx1⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiQ u hu with ⟨e1, he1, hx1⟩
    exact ⟨e1.succ, (hy1_sc u e1).mpr he1, hinc_oth fq hne1 e1 hx1⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiT u hu with ⟨e1, he1, hx1⟩
    exact ⟨e1.succ, (hy1_sc u e1).mpr he1, hinc_oth ft hne2 e1 hx1⟩

/-- Attach 1 black leaf (`lift_opW`) on `fp` onto the head of `bP`. -/
private lemma HasC2Theta.add_leaf_P {d p q t s r h1 h2 w : ℕ} {bA bB bC bP bQ bT : List ℕ}
    (h : HasC2Theta d p q t s r h1 h2 bA bB bC (w :: bP) bQ bT) :
    HasC2Theta (d + 1) (p + 1) q t s (r + 1) h1 h2 bA bB bC ((w + 1) :: bP) bQ bT := by
  rcases h with ⟨x, y, z, fp, fq, ft, uh1, uh2, uA, uB, uC, uP, uQ, uT,
    hxyz, htr, hfx, hfy, hfz, hd2, hfp, hfq, hft, hne1, hne2, hne3,
    hh1, hh2, hmA, hmB, hmC, hmP, hmQ, hmT, hpw, hiH, hiA, hiB, hiC, hiP, hiQ, hiT⟩
  rcases uP with _ | ⟨u0, uPs⟩
  · simp at hmP
  simp only [List.map_cons, List.cons.injEq] at hmP
  rcases hiP u0 (by simp) with ⟨a, hya, hxa⟩
  rcases lift_leaf_gen hxyz htr hfx hfz hd2 hfp hxa with
    ⟨x1, y1, z1, hxyz1, htr1, hfx1, hfy1, hfz1, hfp1, hoth1, hx1_sc, hy1_oL, hy1_sc, hinc_p, hinc_oth⟩
  have hya_oL : oL y a = w := by rw [← oL_of_sameCycle hya, hmP.1]
  have hnot_rest : ∀ u ∈ ([uh1, uh2] ++ uA ++ uB ++ uC ++ uPs ++ uQ ++ uT), ¬ y.SameCycle a u := by
    intro u hu hsc
    have hperm : ([uh1, uh2] ++ uA ++ uB ++ uC ++ (u0 :: uPs) ++ uQ ++ uT).Perm
        (u0 :: ([uh1, uh2] ++ uA ++ uB ++ uC ++ uPs ++ uQ ++ uT)) := by
      have : [uh1, uh2] ++ uA ++ uB ++ uC ++ (u0 :: uPs) ++ uQ ++ uT =
          ([uh1, uh2] ++ uA ++ uB ++ uC) ++ (u0 :: (uPs ++ uQ ++ uT)) := by simp [List.append_assoc]
      rw [this]; exact List.perm_middle.trans (by simp [List.append_assoc])
    have hpw0 := (List.pairwise_cons.mp ((hperm.pairwise_iff (fun {_ _} h h' => h h'.symm)).mp hpw)).1
    exact hpw0 u hu (hya.trans hsc)
  have hmap_eq : ∀ (L : List (Fin d)), (∀ u ∈ L, ¬ y.SameCycle a u) →
      (L.map Fin.succ).map (oL y1) = L.map (oL y) := by
    intro L hL; rw [List.map_map]; apply List.map_congr_left
    intro u hu; simp only [Function.comp_def, hy1_oL, if_neg (hL u hu)]
  refine ⟨x1, y1, z1, fp.succ, fq.succ, ft.succ, uh1.succ, uh2.succ,
    uA.map Fin.succ, uB.map Fin.succ, uC.map Fin.succ,
    u0.succ :: uPs.map Fin.succ, uQ.map Fin.succ, uT.map Fin.succ,
    hxyz1, htr1, hfx1, ?_, hfz1, by omega,
    hfp1, by rw [hoth1 fq hne1, hfq], by rw [hoth1 ft hne2, hft],
    fun hc => hne1 ((hx1_sc fp fq).mp hc), fun hc => hne2 ((hx1_sc fp ft).mp hc),
    fun hc => hne3 ((hx1_sc fq ft).mp hc),
    by simp only [hy1_oL, if_neg (hnot_rest uh1 (by simp)), hh1],
    by simp only [hy1_oL, if_neg (hnot_rest uh2 (by simp)), hh2],
    (hmap_eq uA (fun u hu => hnot_rest u (by simp [hu]))).trans hmA,
    (hmap_eq uB (fun u hu => hnot_rest u (by simp [hu]))).trans hmB,
    (hmap_eq uC (fun u hu => hnot_rest u (by simp [hu]))).trans hmC,
    by simp only [List.map_cons, hy1_oL, if_pos hya.symm, hmP.1]; congr 1
       exact (hmap_eq uPs (fun u hu => hnot_rest u (by simp [hu]))).trans hmP.2,
    (hmap_eq uQ (fun u hu => hnot_rest u (by simp [hu]))).trans hmQ,
    (hmap_eq uT (fun u hu => hnot_rest u (by simp [hu]))).trans hmT,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hperm1 : (bA ++ bB ++ bC ++ (w :: bP) ++ bQ ++ bT).Perm
        (w :: (bA ++ bB ++ bC ++ bP ++ bQ ++ bT)) := by
      have : bA ++ bB ++ bC ++ (w :: bP) ++ bQ ++ bT =
          (bA ++ bB ++ bC) ++ (w :: (bP ++ bQ ++ bT)) := by simp [List.append_assoc]
      rw [this]; exact List.perm_middle.trans (by simp [List.append_assoc])
    have hperm2 : (bA ++ bB ++ bC ++ ((w + 1) :: bP) ++ bQ ++ bT).Perm
        ((w + 1) :: (bA ++ bB ++ bC ++ bP ++ bQ ++ bT)) := by
      have : bA ++ bB ++ bC ++ ((w + 1) :: bP) ++ bQ ++ bT =
          (bA ++ bB ++ bC) ++ ((w + 1) :: (bP ++ bQ ++ bT)) := by simp [List.append_assoc]
      rw [this]; exact List.perm_middle.trans (by simp [List.append_assoc])
    have h1 : fullCycleType y1 + {w} =
        (h1 ::ₘ h2 ::ₘ (bA ++ bB ++ bC ++ ((w + 1) :: bP) ++ bQ ++ bT : List ℕ)) + {w} := by
      rw [← hya_oL, hfy1, hfy, hya_oL, Multiset.coe_eq_coe.mpr hperm1, Multiset.coe_eq_coe.mpr hperm2]
      simp only [multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  · have hmap_all : ([uh1.succ, uh2.succ] ++ uA.map Fin.succ ++ uB.map Fin.succ ++ uC.map Fin.succ ++
        (u0.succ :: uPs.map Fin.succ) ++ uQ.map Fin.succ ++ uT.map Fin.succ) =
        ([uh1, uh2] ++ uA ++ uB ++ uC ++ (u0 :: uPs) ++ uQ ++ uT).map Fin.succ := by simp [List.map_append]
    rw [hmap_all, List.pairwise_map]
    exact hpw.imp (fun {u v} huv hsc => huv ((hy1_sc u v).mp hsc))
  · intro u' hu'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
    rcases hu' with rfl | rfl
    · rcases hiH uh1 (by simp) with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩, ⟨e3, he3, hx3⟩⟩
      exact ⟨⟨e1.succ, (hy1_sc uh1 e1).mpr he1, hinc_p e1 hx1⟩,
             ⟨e2.succ, (hy1_sc uh1 e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩,
             ⟨e3.succ, (hy1_sc uh1 e3).mpr he3, hinc_oth ft hne2 e3 hx3⟩⟩
    · rcases hiH uh2 (by simp) with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩, ⟨e3, he3, hx3⟩⟩
      exact ⟨⟨e1.succ, (hy1_sc uh2 e1).mpr he1, hinc_p e1 hx1⟩,
             ⟨e2.succ, (hy1_sc uh2 e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩,
             ⟨e3.succ, (hy1_sc uh2 e3).mpr he3, hinc_oth ft hne2 e3 hx3⟩⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiA u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨e1.succ, (hy1_sc u e1).mpr he1, hinc_p e1 hx1⟩,
           ⟨e2.succ, (hy1_sc u e2).mpr he2, hinc_oth ft hne2 e2 hx2⟩⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiB u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨e1.succ, (hy1_sc u e1).mpr he1, hinc_p e1 hx1⟩,
           ⟨e2.succ, (hy1_sc u e2).mpr he2, hinc_oth fq hne1 e2 hx2⟩⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiC u hu with ⟨⟨e1, he1, hx1⟩, ⟨e2, he2, hx2⟩⟩
    exact ⟨⟨e1.succ, (hy1_sc u e1).mpr he1, hinc_oth fq hne1 e1 hx1⟩,
           ⟨e2.succ, (hy1_sc u e2).mpr he2, hinc_oth ft hne2 e2 hx2⟩⟩
  · intro u' hu'
    have hu_in : ∃ u ∈ u0 :: uPs, u.succ = u' := by
      rcases List.mem_cons.mp hu' with rfl | hm
      · exact ⟨u0, by simp, rfl⟩
      · rcases List.mem_map.mp hm with ⟨u, hu, rfl⟩; exact ⟨u, by simp [hu], rfl⟩
    rcases hu_in with ⟨u, hu, rfl⟩
    rcases hiP u hu with ⟨e1, he1, hx1⟩
    exact ⟨e1.succ, (hy1_sc u e1).mpr he1, hinc_p e1 hx1⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiQ u hu with ⟨e1, he1, hx1⟩
    exact ⟨e1.succ, (hy1_sc u e1).mpr he1, hinc_oth fq hne1 e1 hx1⟩
  · intro u' hu'; rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases hiT u hu with ⟨e1, he1, hx1⟩
    exact ⟨e1.succ, (hy1_sc u e1).mpr he1, hinc_oth ft hne2 e1 hx1⟩

/-! ### Iterated Loops, Forests, Leaves, and Triangle Flow on `HasC2Theta` -/

private lemma HasC2Theta.add_loops_h1 (m : ℕ) {d p q t s h1 h2 : ℕ} {bA bB bC bP bQ bT : List ℕ}
    (h : HasC2Theta d p q t s 0 h1 h2 bA bB bC bP bQ bT) :
    HasC2Theta (d + 2 * m) (p + m) q t (s + m) 0 (h1 + 2 * m) h2 bA bB bC bP bQ bT := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have hstep := ih.add_loop_h1
    have hd : d + 2 * m + 2 = d + 2 * (m + 1) := by omega
    have hp : p + m + 1 = p + (m + 1) := by omega
    have hs : s + m + 1 = s + (m + 1) := by omega
    have hh : h1 + 2 * m + 2 = h1 + 2 * (m + 1) := by omega
    rwa [hd, hp, hs, hh] at hstep

private lemma HasC2Theta.add_loops_P_head (m : ℕ) {d p q t s h1 h2 w : ℕ}
    {bA bB bC bP bQ bT : List ℕ}
    (h : HasC2Theta d p q t s 0 h1 h2 bA bB bC (w :: bP) bQ bT) :
    HasC2Theta (d + 2 * m) (p + m) q t (s + m) 0 h1 h2 bA bB bC ((w + 2 * m) :: bP) bQ bT := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have h1 := ih.add_loop_P
    have hd : d + 2 * m + 2 = d + 2 * (m + 1) := by omega
    have hp : p + m + 1 = p + (m + 1) := by omega
    have hs : s + m + 1 = s + (m + 1) := by omega
    have hw : w + 2 * m + 2 = w + 2 * (m + 1) := by omega
    rwa [hd, hp, hs, hw] at h1

private lemma HasC2Theta.add_loops_A_head (m : ℕ) {d p q t s h1 h2 w : ℕ}
    {bA bB bC bP bQ bT : List ℕ}
    (h : HasC2Theta d p q t s 0 h1 h2 (w :: bA) bB bC bP bQ bT) :
    HasC2Theta (d + 2 * m) (p + m) q t (s + m) 0 h1 h2 ((w + 2 * m) :: bA) bB bC bP bQ bT := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have h1 := ih.add_loop_A_p
    have hd : d + 2 * m + 2 = d + 2 * (m + 1) := by omega
    have hp : p + m + 1 = p + (m + 1) := by omega
    have hs : s + m + 1 = s + (m + 1) := by omega
    have hw : w + 2 * m + 2 = w + 2 * (m + 1) := by omega
    rwa [hd, hp, hs, hw] at h1

private lemma HasC2Theta.add_loops_A_aux : ∀ {bA0 bA : List ℕ} (pre : List ℕ)
    {d p q t s h1 h2 m : ℕ} {bB bC bP bQ bT : List ℕ},
    List.Forall₂ (fun x y => x ≤ y ∧ Even (y - x)) bA0 bA →
    bA.sum - bA0.sum = 2 * m →
    HasC2Theta d p q t s 0 h1 h2 (pre ++ bA0) bB bC bP bQ bT →
    HasC2Theta (d + 2 * m) (p + m) q t (s + m) 0 h1 h2 (pre ++ bA) bB bC bP bQ bT := by
  intro bA0 bA
  induction bA0 generalizing bA with
  | nil =>
    intro pre d p q t s h1 h2 m bB bC bP bQ bT hle hm h
    cases hle
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0; simpa using h
  | cons a as ih =>
    intro pre d p q t s h1 h2 m bB bC bP bQ bT hle hm h
    cases hle with
    | cons h1 hrest =>
      rename_i b bs
      rcases h1.2 with ⟨k, hk⟩
      have hle_s := forall₂_le_sum_le (hrest.imp fun _ _ h => h.1)
      simp only [List.sum_cons] at hm
      have hm_rest : bs.sum - as.sum = 2 * (m - k) := by omega
      have hstep0 := h.perm List.perm_middle (List.Perm.refl _) (List.Perm.refl _)
        (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
      have hstep1 := hstep0.add_loops_A_head k
      have hb_eq : a + 2 * k = b := by omega
      rw [hb_eq] at hstep1
      have hperm2 : (b :: (pre ++ as)).Perm ((pre ++ [b]) ++ as) :=
        List.perm_middle.symm.trans (by simp [List.append_assoc])
      have hstep2 := hstep1.perm hperm2 (List.Perm.refl _) (List.Perm.refl _)
        (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
      have hstep3 := ih (pre ++ [b]) hrest hm_rest hstep2
      have hd : d + 2 * k + 2 * (m - k) = d + 2 * m := by omega
      have hp : p + k + (m - k) = p + m := by omega
      have hs : s + k + (m - k) = s + m := by omega
      have hlist : (pre ++ [b]) ++ bs = pre ++ (b :: bs) := by simp [List.append_assoc]
      rwa [hd, hp, hs, hlist] at hstep3

private lemma HasC2Theta.add_loops_A_p {d p q t s h1 h2 m : ℕ}
    {bA0 bA bB bC bP bQ bT : List ℕ}
    (hle : List.Forall₂ (fun x y => x ≤ y ∧ Even (y - x)) bA0 bA)
    (hm : bA.sum - bA0.sum = 2 * m)
    (h : HasC2Theta d p q t s 0 h1 h2 bA0 bB bC bP bQ bT) :
    HasC2Theta (d + 2 * m) (p + m) q t (s + m) 0 h1 h2 bA bB bC bP bQ bT := by
  simpa using HasC2Theta.add_loops_A_aux [] hle hm (by simpa using h)

private lemma HasC2Theta.add_loops_A_t {d p q t s h1 h2 m : ℕ}
    {bA0 bA bB bC bP bQ bT : List ℕ}
    (hle : List.Forall₂ (fun x y => x ≤ y ∧ Even (y - x)) bA0 bA)
    (hm : bA.sum - bA0.sum = 2 * m)
    (h : HasC2Theta d p q t s 0 h1 h2 bA0 bB bC bP bQ bT) :
    HasC2Theta (d + 2 * m) p q (t + m) (s + m) 0 h1 h2 bA bB bC bP bQ bT :=
  (h.rot.rot.swap_pq.rot.add_loops_A_p hle hm).rot.rot.swap_pq.rot

private lemma HasC2Theta.add_loops_B_p {d p q t s h1 h2 m : ℕ}
    {bA bB0 bB bC bP bQ bT : List ℕ}
    (hle : List.Forall₂ (fun x y => x ≤ y ∧ Even (y - x)) bB0 bB)
    (hm : bB.sum - bB0.sum = 2 * m)
    (h : HasC2Theta d p q t s 0 h1 h2 bA bB0 bC bP bQ bT) :
    HasC2Theta (d + 2 * m) (p + m) q t (s + m) 0 h1 h2 bA bB bC bP bQ bT :=
  (h.rot.rot.swap_pq.add_loops_A_p hle hm).swap_pq.rot

private lemma HasC2Theta.add_loops_B_q {d p q t s h1 h2 m : ℕ}
    {bA bB0 bB bC bP bQ bT : List ℕ}
    (hle : List.Forall₂ (fun x y => x ≤ y ∧ Even (y - x)) bB0 bB)
    (hm : bB.sum - bB0.sum = 2 * m)
    (h : HasC2Theta d p q t s 0 h1 h2 bA bB0 bC bP bQ bT) :
    HasC2Theta (d + 2 * m) p (q + m) t (s + m) 0 h1 h2 bA bB bC bP bQ bT :=
  (h.rot.add_loops_A_p hle hm).rot.rot

private lemma HasC2Theta.add_loops_C_q {d p q t s h1 h2 m : ℕ}
    {bA bB bC0 bC bP bQ bT : List ℕ}
    (hle : List.Forall₂ (fun x y => x ≤ y ∧ Even (y - x)) bC0 bC)
    (hm : bC.sum - bC0.sum = 2 * m)
    (h : HasC2Theta d p q t s 0 h1 h2 bA bB bC0 bP bQ bT) :
    HasC2Theta (d + 2 * m) p (q + m) t (s + m) 0 h1 h2 bA bB bC bP bQ bT :=
  (h.swap_pq.add_loops_A_p hle hm).swap_pq

private lemma HasC2Theta.add_loops_C_t {d p q t s h1 h2 m : ℕ}
    {bA bB bC0 bC bP bQ bT : List ℕ}
    (hle : List.Forall₂ (fun x y => x ≤ y ∧ Even (y - x)) bC0 bC)
    (hm : bC.sum - bC0.sum = 2 * m)
    (h : HasC2Theta d p q t s 0 h1 h2 bA bB bC0 bP bQ bT) :
    HasC2Theta (d + 2 * m) p q (t + m) (s + m) 0 h1 h2 bA bB bC bP bQ bT :=
  (h.rot.rot.add_loops_A_p hle hm).rot

private lemma HasC2Theta.add_loops_P_aux : ∀ {bP0 bP : List ℕ} (pre : List ℕ)
    {d p q t s h1 h2 m : ℕ} {bA bB bC bQ bT : List ℕ},
    List.Forall₂ (fun x y => x ≤ y ∧ Even (y - x)) bP0 bP →
    bP.sum - bP0.sum = 2 * m →
    HasC2Theta d p q t s 0 h1 h2 bA bB bC (pre ++ bP0) bQ bT →
    HasC2Theta (d + 2 * m) (p + m) q t (s + m) 0 h1 h2 bA bB bC (pre ++ bP) bQ bT := by
  intro bP0 bP
  induction bP0 generalizing bP with
  | nil =>
    intro pre d p q t s h1 h2 m bA bB bC bQ bT hle hm h
    cases hle
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0; simpa using h
  | cons a as ih =>
    intro pre d p q t s h1 h2 m bA bB bC bQ bT hle hm h
    cases hle with
    | cons h1 hrest =>
      rename_i b bs
      rcases h1.2 with ⟨k, hk⟩
      have hle_s := forall₂_le_sum_le (hrest.imp fun _ _ h => h.1)
      simp only [List.sum_cons] at hm
      have hm_rest : bs.sum - as.sum = 2 * (m - k) := by omega
      have hstep0 := h.perm (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
        List.perm_middle (List.Perm.refl _) (List.Perm.refl _)
      have hstep1 := hstep0.add_loops_P_head k
      have hb_eq : a + 2 * k = b := by omega
      rw [hb_eq] at hstep1
      have hperm2 : (b :: (pre ++ as)).Perm ((pre ++ [b]) ++ as) :=
        List.perm_middle.symm.trans (by simp [List.append_assoc])
      have hstep2 := hstep1.perm (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
        hperm2 (List.Perm.refl _) (List.Perm.refl _)
      have hstep3 := ih (pre ++ [b]) hrest hm_rest hstep2
      have hd : d + 2 * k + 2 * (m - k) = d + 2 * m := by omega
      have hp : p + k + (m - k) = p + m := by omega
      have hs : s + k + (m - k) = s + m := by omega
      have hlist : (pre ++ [b]) ++ bs = pre ++ (b :: bs) := by simp [List.append_assoc]
      rwa [hd, hp, hs, hlist] at hstep3

private lemma HasC2Theta.add_loops_P {d p q t s h1 h2 m : ℕ}
    {bA bB bC bP0 bP bQ bT : List ℕ}
    (hle : List.Forall₂ (fun x y => x ≤ y ∧ Even (y - x)) bP0 bP)
    (hm : bP.sum - bP0.sum = 2 * m)
    (h : HasC2Theta d p q t s 0 h1 h2 bA bB bC bP0 bQ bT) :
    HasC2Theta (d + 2 * m) (p + m) q t (s + m) 0 h1 h2 bA bB bC bP bQ bT := by
  simpa using HasC2Theta.add_loops_P_aux [] hle hm (by simpa using h)

/-- Grow a forest `P` (all `≥ 1`, nonempty implies `≥ 1` odd) on face `fp`, flipping `rA` twos
    of `bA` and `rB` twos of `bB` into `3`s (`rA + rB = #odd(P)`). -/
private lemma HasC2Theta.grow_forest_P {d p q t s h1 h2 rA rB : ℕ}
    {bA_rem bB_rem bC bQ bT P : List ℕ}
    (hP1 : ∀ x ∈ P, 1 ≤ x)
    (hP_odd : P ≠ [] → ∃ x ∈ P, Odd x)
    (hr : rA + rB = (P.filter (fun x => decide (Odd x))).length)
    (h : HasC2Theta d p q t s 0 h1 h2
      (List.replicate rA 2 ++ bA_rem) (List.replicate rB 2 ++ bB_rem) bC [] bQ bT) :
    HasC2Theta (d + 2 * P.length + 2 * (P.map (fun x => (x - 1) / 2)).sum)
      (p + 2 * P.length + (P.map (fun x => (x - 1) / 2)).sum) q t
      (s + (P.map (fun x => (x - 1) / 2)).sum) 0 h1 h2
      (List.replicate rA 3 ++ bA_rem) (List.replicate rB 3 ++ bB_rem) bC P bQ bT := by
  by_cases hPnil : P = []
  · subst hPnil
    simp only [List.filter_nil, List.length_nil] at hr
    have hrA : rA = 0 := by omega
    have hrB : rB = 0 := by omega
    subst hrA; subst hrB; simpa using h
  · have hstepA : ∀ (k : ℕ) {d0 p0 : ℕ} {bA_r bB0 bP0 : List ℕ},
        HasC2Theta d0 p0 q t s 0 h1 h2 (List.replicate k 2 ++ bA_r) bB0 bC bP0 bQ bT →
        HasC2Theta (d0 + 2 * k) (p0 + 2 * k) q t s 0 h1 h2
          (List.replicate k 3 ++ bA_r) bB0 bC (List.replicate k 1 ++ bP0) bQ bT := by
      intro k
      induction k with
      | zero => intro _ _ _ _ _ h0; simpa using h0
      | succ k ih =>
        intro d0 p0 bA_r bB0 bP0 h0
        have h1' : HasC2Theta d0 p0 q t s 0 h1 h2
            (2 :: (List.replicate k 2 ++ bA_r)) bB0 bC bP0 bQ bT := by
          simpa [List.replicate_succ] using h0
        have h2' := h1'.add_pendant_A_p
        have h3' := h2'.perm List.perm_middle.symm (List.Perm.refl _) (List.Perm.refl _)
          (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
        have h4' := ih h3'
        have h5' := h4'.perm List.perm_middle (List.Perm.refl _) (List.Perm.refl _)
          List.perm_middle (List.Perm.refl _) (List.Perm.refl _)
        have hd : d0 + 2 + 2 * k = d0 + 2 * (k + 1) := by omega
        have hp : p0 + 2 + 2 * k = p0 + 2 * (k + 1) := by omega
        have hA_eq : 3 :: (List.replicate k 3 ++ bA_r) = List.replicate (k + 1) 3 ++ bA_r := by
          rw [List.replicate_succ]; rfl
        have hP_eq : 1 :: (List.replicate k 1 ++ bP0) = List.replicate (k + 1) 1 ++ bP0 := by
          rw [List.replicate_succ]; rfl
        rwa [hd, hp, hA_eq, hP_eq] at h5'
    have hstepB : ∀ (k : ℕ) {d0 p0 : ℕ} {bA0 bB_r bP0 : List ℕ},
        HasC2Theta d0 p0 q t s 0 h1 h2 bA0 (List.replicate k 2 ++ bB_r) bC bP0 bQ bT →
        HasC2Theta (d0 + 2 * k) (p0 + 2 * k) q t s 0 h1 h2
          bA0 (List.replicate k 3 ++ bB_r) bC (List.replicate k 1 ++ bP0) bQ bT := by
      intro k
      induction k with
      | zero => intro _ _ _ _ _ h0; simpa using h0
      | succ k ih =>
        intro d0 p0 bA0 bB_r bP0 h0
        have h1' : HasC2Theta d0 p0 q t s 0 h1 h2
            bA0 (2 :: (List.replicate k 2 ++ bB_r)) bC bP0 bQ bT := by
          simpa [List.replicate_succ] using h0
        have h2' := h1'.add_pendant_B_p
        have h3' := h2'.perm (List.Perm.refl _) List.perm_middle.symm (List.Perm.refl _)
          (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
        have h4' := ih h3'
        have h5' := h4'.perm (List.Perm.refl _) List.perm_middle (List.Perm.refl _)
          List.perm_middle (List.Perm.refl _) (List.Perm.refl _)
        have hd : d0 + 2 + 2 * k = d0 + 2 * (k + 1) := by omega
        have hp : p0 + 2 + 2 * k = p0 + 2 * (k + 1) := by omega
        have hB_eq : 3 :: (List.replicate k 3 ++ bB_r) = List.replicate (k + 1) 3 ++ bB_r := by
          rw [List.replicate_succ]; rfl
        have hP_eq : 1 :: (List.replicate k 1 ++ bP0) = List.replicate (k + 1) 1 ++ bP0 := by
          rw [List.replicate_succ]; rfl
        rwa [hd, hp, hB_eq, hP_eq] at h5'
    have hAB := hstepB rB (hstepA rA h)
    have hP_repl : List.replicate rB 1 ++ (List.replicate rA 1 ++ []) = List.replicate (rA + rB) 1 := by
      simp only [List.append_nil, ← List.replicate_add, add_comm rB rA]
    rw [hP_repl] at hAB
    set O := P.filter (fun x => decide (Odd x))
    set E := P.filter (fun x => decide (Even x))
    have hO_pos : 1 ≤ O.length := by
      rcases hP_odd hPnil with ⟨x, hxP, hxodd⟩
      have hxO : x ∈ O := List.mem_filter.mpr ⟨hxP, decide_eq_true hxodd⟩
      exact List.length_pos_of_mem hxO
    have hO_odd : ∀ x ∈ O, Odd x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
    have hE_ev : ∀ x ∈ E, Even x ∧ 2 ≤ x := fun x hx => by
      have hm := List.mem_filter.mp hx
      have hev : Even x := of_decide_eq_true hm.2
      have h1 := hP1 x hm.1
      rcases hev with ⟨k, hk⟩
      exact ⟨⟨k, hk⟩, by omega⟩
    have hadd_ev : ∀ (L : List ℕ), (∀ x ∈ L, Even x ∧ 2 ≤ x) →
        ∀ {d0 p0 s0 : ℕ} {bA0 bB0 bP_r : List ℕ},
        HasC2Theta d0 p0 q t s0 0 h1 h2 bA0 bB0 bC (1 :: bP_r) bQ bT →
        HasC2Theta (d0 + 2 * L.length + 2 * (L.map (fun x => (x - 1) / 2)).sum)
          (p0 + 2 * L.length + (L.map (fun x => (x - 1) / 2)).sum) q t
          (s0 + (L.map (fun x => (x - 1) / 2)).sum) 0 h1 h2 bA0 bB0 bC (1 :: (L ++ bP_r)) bQ bT := by
      intro L
      induction L with
      | nil => intro _ _ _ _ _ _ _ h0; simpa using h0
      | cons e es ih =>
        intro hL d0 p0 s0 bA0 bB0 bP_r h0
        have he := hL e (by simp)
        have hstep1 := h0.add_pendant_P
        have hstep2 := hstep1.perm (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
          (List.Perm.swap 2 1 bP_r) (List.Perm.refl _) (List.Perm.refl _)
        have hstep3 := hstep2.add_loops_P_head ((e - 1) / 2)
        have he_eq : 2 + 2 * ((e - 1) / 2) = e := by rcases he.1 with ⟨k, hk⟩; omega
        rw [he_eq] at hstep3
        have hstep4 := hstep3.perm (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
          (List.Perm.swap 1 e bP_r) (List.Perm.refl _) (List.Perm.refl _)
        have hstep5 := ih (fun x hx => hL x (by simp [hx])) hstep4
        have hstep6 := hstep5.perm (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
          (List.Perm.cons 1 List.perm_middle) (List.Perm.refl _) (List.Perm.refl _)
        have hd : d0 + 2 + 2 * ((e - 1) / 2) + 2 * es.length + 2 * (es.map (fun x => (x - 1) / 2)).sum =
            d0 + 2 * (e :: es).length + 2 * ((e :: es).map (fun x => (x - 1) / 2)).sum := by
          simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
        have hp : p0 + 2 + (e - 1) / 2 + 2 * es.length + (es.map (fun x => (x - 1) / 2)).sum =
            p0 + 2 * (e :: es).length + ((e :: es).map (fun x => (x - 1) / 2)).sum := by
          simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
        have hs : s0 + (e - 1) / 2 + (es.map (fun x => (x - 1) / 2)).sum =
            s0 + ((e :: es).map (fun x => (x - 1) / 2)).sum := by
          simp only [List.map_cons, List.sum_cons]; omega
        have hP_e : 1 :: e :: (es ++ bP_r) = 1 :: ((e :: es) ++ bP_r) := rfl
        rwa [hd, hp, hs, hP_e] at hstep6
    have hAB1 : HasC2Theta (d + 2 * rA + 2 * rB) (p + 2 * rA + 2 * rB) q t s 0 h1 h2
        (List.replicate rA 3 ++ bA_rem) (List.replicate rB 3 ++ bB_rem) bC
        (1 :: List.replicate (O.length - 1) 1) bQ bT := by
      have : rA + rB = (O.length - 1) + 1 := by omega
      rwa [this, List.replicate_succ] at hAB
    have hEv := hadd_ev E hE_ev hAB1
    have hperm_OE : (1 :: (E ++ List.replicate (O.length - 1) 1)).Perm (List.replicate O.length 1 ++ E) := by
      have h1 : (1 :: (E ++ List.replicate (O.length - 1) 1)).Perm
          (1 :: (List.replicate (O.length - 1) 1 ++ E)) :=
        List.Perm.cons 1 List.perm_append_comm
      have h2 : (1 :: (List.replicate (O.length - 1) 1 ++ E)) = List.replicate O.length 1 ++ E := by
        have : O.length = (O.length - 1) + 1 := by omega
        conv_rhs => rw [this, List.replicate_succ]
        rfl
      rw [← h2]; exact h1
    have hEv' := hEv.perm (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
      hperm_OE (List.Perm.refl _) (List.Perm.refl _)
    have hF2 : List.Forall₂ (fun x y => x ≤ y ∧ Even (y - x))
        (List.replicate O.length 1 ++ E) (O ++ E) := by
      apply forall₂_append
      · suffices ∀ L : List ℕ, (∀ x ∈ L, Odd x) →
            List.Forall₂ (fun x y => x ≤ y ∧ Even (y - x)) (List.replicate L.length 1) L from
          this O hO_odd
        intro L
        induction L with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hL
          rw [List.length_cons, List.replicate_succ]
          apply List.Forall₂.cons
          · rcases hL x (by simp) with ⟨k, hk⟩
            exact ⟨by omega, ⟨k, by omega⟩⟩
          · exact ih (fun y hy => hL y (by simp [hy]))
      · suffices ∀ L : List ℕ, List.Forall₂ (fun x y => x ≤ y ∧ Even (y - x)) L L from this E
        intro L
        induction L with
        | nil => exact List.Forall₂.nil
        | cons _ _ ih => exact List.Forall₂.cons ⟨le_refl _, by simp⟩ ih
    have hO_sum : O.sum = O.length + 2 * (O.map (fun x => (x - 1) / 2)).sum := by
      suffices ∀ L : List ℕ, (∀ x ∈ L, Odd x) →
          L.sum = L.length + 2 * (L.map (fun x => (x - 1) / 2)).sum from this O hO_odd
      intro L
      induction L with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hL
        simp only [List.sum_cons, List.length_cons, List.map_cons]
        rcases hL x (by simp) with ⟨k, hk⟩
        have hih := ih (fun y hy => hL y (by simp [hy]))
        omega
    have hdiff : (O ++ E).sum - (List.replicate O.length 1 ++ E).sum =
        2 * (O.map (fun x => (x - 1) / 2)).sum := by
      simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]; omega
    have hFin := hEv'.add_loops_P hF2 hdiff
    have hP_perm : (O ++ E).Perm P := (list_perm_partition_odd_even P).symm
    have hFin' := hFin.perm (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
      hP_perm (List.Perm.refl _) (List.Perm.refl _)
    have hlen_P : O.length + E.length = P.length := list_filter_odd_add_even P
    have hwt_P : (O.map (fun x => (x - 1) / 2)).sum + (E.map (fun x => (x - 1) / 2)).sum =
        (P.map (fun x => (x - 1) / 2)).sum := by
      have hm := (hP_perm.map (fun x => (x - 1) / 2)).sum_eq
      simpa only [List.map_append, List.sum_append] using hm
    have hd_f : d + 2 * rA + 2 * rB + 2 * E.length + 2 * (E.map (fun x => (x - 1) / 2)).sum +
        2 * (O.map (fun x => (x - 1) / 2)).sum =
        d + 2 * P.length + 2 * (P.map (fun x => (x - 1) / 2)).sum := by omega
    have hp_f : p + 2 * rA + 2 * rB + 2 * E.length + (E.map (fun x => (x - 1) / 2)).sum +
        (O.map (fun x => (x - 1) / 2)).sum =
        p + 2 * P.length + (P.map (fun x => (x - 1) / 2)).sum := by omega
    have hs_f : s + (E.map (fun x => (x - 1) / 2)).sum + (O.map (fun x => (x - 1) / 2)).sum =
        s + (P.map (fun x => (x - 1) / 2)).sum := by omega
    rwa [hd_f, hp_f, hs_f] at hFin'

/-- Iterated black leaves on hub `h1` along face `fp`. -/
private lemma HasC2Theta.inc_h1 (k : ℕ) {d p q t s r h1 h2 : ℕ} {bA bB bC bP bQ bT : List ℕ}
    (h : HasC2Theta d p q t s r h1 h2 bA bB bC bP bQ bT) :
    HasC2Theta (d + k) (p + k) q t s (r + k) (h1 + k) h2 bA bB bC bP bQ bT := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hstep := ih.add_leaf_h1
    have hd : d + k + 1 = d + (k + 1) := by omega
    have hp : p + k + 1 = p + (k + 1) := by omega
    have hr : r + k + 1 = r + (k + 1) := by omega
    have hh : h1 + k + 1 = h1 + (k + 1) := by omega
    rwa [hd, hp, hr, hh] at hstep

private lemma HasC2Theta.inc_A_head (k : ℕ) {d p q t s r h1 h2 w : ℕ}
    {bA bB bC bP bQ bT : List ℕ}
    (h : HasC2Theta d p q t s r h1 h2 (w :: bA) bB bC bP bQ bT) :
    HasC2Theta (d + k) (p + k) q t s (r + k) h1 h2 ((w + k) :: bA) bB bC bP bQ bT := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have h1 := ih.add_leaf_A_p
    have hd : d + k + 1 = d + (k + 1) := by omega
    have hp : p + k + 1 = p + (k + 1) := by omega
    have hr : r + k + 1 = r + (k + 1) := by omega
    have hw : w + k + 1 = w + (k + 1) := by omega
    rwa [hd, hp, hr, hw] at h1

private lemma HasC2Theta.inc_P_head (k : ℕ) {d p q t s r h1 h2 w : ℕ}
    {bA bB bC bP bQ bT : List ℕ}
    (h : HasC2Theta d p q t s r h1 h2 bA bB bC (w :: bP) bQ bT) :
    HasC2Theta (d + k) (p + k) q t s (r + k) h1 h2 bA bB bC ((w + k) :: bP) bQ bT := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have h1 := ih.add_leaf_P
    have hd : d + k + 1 = d + (k + 1) := by omega
    have hp : p + k + 1 = p + (k + 1) := by omega
    have hr : r + k + 1 = r + (k + 1) := by omega
    have hw : w + k + 1 = w + (k + 1) := by omega
    rwa [hd, hp, hr, hw] at h1

private lemma HasC2Theta.inc_A_aux : ∀ {bA0 bA : List ℕ} (pre : List ℕ)
    {d p q t s r h1 h2 k : ℕ} {bB bC bP bQ bT : List ℕ},
    List.Forall₂ (· ≤ ·) bA0 bA → bA.sum - bA0.sum = k →
    HasC2Theta d p q t s r h1 h2 (pre ++ bA0) bB bC bP bQ bT →
    HasC2Theta (d + k) (p + k) q t s (r + k) h1 h2 (pre ++ bA) bB bC bP bQ bT := by
  intro bA0 bA
  induction bA0 generalizing bA with
  | nil =>
    intro pre d p q t s r h1 h2 k bB bC bP bQ bT hle hk h
    cases hle; have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simpa using h
  | cons a as ih =>
    intro pre d p q t s r h1 h2 k bB bC bP bQ bT hle hk h
    cases hle with
    | cons h1 hrest =>
      rename_i b bs
      have hle_s := forall₂_le_sum_le hrest
      simp only [List.sum_cons] at hk
      have hk_rest : bs.sum - as.sum = k - (b - a) := by omega
      have hstep0 := h.perm List.perm_middle (List.Perm.refl _) (List.Perm.refl _)
        (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
      have hstep1 := hstep0.inc_A_head (b - a)
      have hb_eq : a + (b - a) = b := by omega
      rw [hb_eq] at hstep1
      have hperm2 : (b :: (pre ++ as)).Perm ((pre ++ [b]) ++ as) :=
        List.perm_middle.symm.trans (by simp [List.append_assoc])
      have hstep2 := hstep1.perm hperm2 (List.Perm.refl _) (List.Perm.refl _)
        (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
      have hstep3 := ih (pre ++ [b]) hrest hk_rest hstep2
      have hd : d + (b - a) + (k - (b - a)) = d + k := by omega
      have hp : p + (b - a) + (k - (b - a)) = p + k := by omega
      have hr : r + (b - a) + (k - (b - a)) = r + k := by omega
      have hlist : (pre ++ [b]) ++ bs = pre ++ (b :: bs) := by simp [List.append_assoc]
      rwa [hd, hp, hr, hlist] at hstep3

private lemma HasC2Theta.inc_A_p {d p q t s r h1 h2 k : ℕ} {bA0 bA bB bC bP bQ bT : List ℕ}
    (hle : List.Forall₂ (· ≤ ·) bA0 bA) (hk : bA.sum - bA0.sum = k)
    (h : HasC2Theta d p q t s r h1 h2 bA0 bB bC bP bQ bT) :
    HasC2Theta (d + k) (p + k) q t s (r + k) h1 h2 bA bB bC bP bQ bT := by
  simpa using HasC2Theta.inc_A_aux [] hle hk (by simpa using h)

private lemma HasC2Theta.inc_P_aux : ∀ {bP0 bP : List ℕ} (pre : List ℕ)
    {d p q t s r h1 h2 k : ℕ} {bA bB bC bQ bT : List ℕ},
    List.Forall₂ (· ≤ ·) bP0 bP → bP.sum - bP0.sum = k →
    HasC2Theta d p q t s r h1 h2 bA bB bC (pre ++ bP0) bQ bT →
    HasC2Theta (d + k) (p + k) q t s (r + k) h1 h2 bA bB bC (pre ++ bP) bQ bT := by
  intro bP0 bP
  induction bP0 generalizing bP with
  | nil =>
    intro pre d p q t s r h1 h2 k bA bB bC bQ bT hle hk h
    cases hle; have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simpa using h
  | cons a as ih =>
    intro pre d p q t s r h1 h2 k bA bB bC bQ bT hle hk h
    cases hle with
    | cons h1 hrest =>
      rename_i b bs
      have hle_s := forall₂_le_sum_le hrest
      simp only [List.sum_cons] at hk
      have hk_rest : bs.sum - as.sum = k - (b - a) := by omega
      have hstep0 := h.perm (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
        List.perm_middle (List.Perm.refl _) (List.Perm.refl _)
      have hstep1 := hstep0.inc_P_head (b - a)
      have hb_eq : a + (b - a) = b := by omega
      rw [hb_eq] at hstep1
      have hperm2 : (b :: (pre ++ as)).Perm ((pre ++ [b]) ++ as) :=
        List.perm_middle.symm.trans (by simp [List.append_assoc])
      have hstep2 := hstep1.perm (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
        hperm2 (List.Perm.refl _) (List.Perm.refl _)
      have hstep3 := ih (pre ++ [b]) hrest hk_rest hstep2
      have hd : d + (b - a) + (k - (b - a)) = d + k := by omega
      have hp : p + (b - a) + (k - (b - a)) = p + k := by omega
      have hr : r + (b - a) + (k - (b - a)) = r + k := by omega
      have hlist : (pre ++ [b]) ++ bs = pre ++ (b :: bs) := by simp [List.append_assoc]
      rwa [hd, hp, hr, hlist] at hstep3

private lemma HasC2Theta.inc_P {d p q t s r h1 h2 k : ℕ} {bA bB bC bP0 bP bQ bT : List ℕ}
    (hle : List.Forall₂ (· ≤ ·) bP0 bP) (hk : bP.sum - bP0.sum = k)
    (h : HasC2Theta d p q t s r h1 h2 bA bB bC bP0 bQ bT) :
    HasC2Theta (d + k) (p + k) q t s (r + k) h1 h2 bA bB bC bP bQ bT := by
  simpa using HasC2Theta.inc_P_aux [] hle hk (by simpa using h)

/-- Exact 3-way triangle flow split: given `dA ≤ kp + kt`, `dB ≤ kp + kq`, `dC ≤ kq + kt`
    and `dA + dB + dC ≤ kp + kq + kt`, decomposes `dA = dAp + dAt`, `dB = dBp + dBq`,
    `dC = dCq + dCt` with `dAp + dBp ≤ kp`, `dBq + dCq ≤ kq`, `dAt + dCt ≤ kt`. -/
private lemma triangle_flow_split {kp kq kt dA dB dC : ℕ}
    (hA : dA ≤ kp + kt) (hB : dB ≤ kp + kq) (hC : dC ≤ kq + kt)
    (htot : dA + dB + dC ≤ kp + kq + kt) :
    ∃ dAp dAt dBp dBq dCq dCt : ℕ,
      dAp + dAt = dA ∧ dBp + dBq = dB ∧ dCq + dCt = dC ∧
      dAp + dBp ≤ kp ∧ dBq + dCq ≤ kq ∧ dAt + dCt ≤ kt := by
  refine ⟨min dA (min kp (kp + kq - dB)), dA - min dA (min kp (kp + kq - dB)),
    min dB (kp - min dA (min kp (kp + kq - dB))),
    dB - min dB (kp - min dA (min kp (kp + kq - dB))),
    min dC (kq - (dB - min dB (kp - min dA (min kp (kp + kq - dB))))),
    dC - min dC (kq - (dB - min dB (kp - min dA (min kp (kp + kq - dB))))),
    by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma HasC2Theta.inc_A_t {d p q t s r h1 h2 k : ℕ} {bA0 bA bB bC bP bQ bT : List ℕ}
    (hle : List.Forall₂ (· ≤ ·) bA0 bA) (hk : bA.sum - bA0.sum = k)
    (h : HasC2Theta d p q t s r h1 h2 bA0 bB bC bP bQ bT) :
    HasC2Theta (d + k) p q (t + k) s (r + k) h1 h2 bA bB bC bP bQ bT :=
  (h.rot.rot.swap_pq.rot.inc_A_p hle hk).rot.rot.swap_pq.rot

private lemma HasC2Theta.inc_B_p {d p q t s r h1 h2 k : ℕ} {bA bB0 bB bC bP bQ bT : List ℕ}
    (hle : List.Forall₂ (· ≤ ·) bB0 bB) (hk : bB.sum - bB0.sum = k)
    (h : HasC2Theta d p q t s r h1 h2 bA bB0 bC bP bQ bT) :
    HasC2Theta (d + k) (p + k) q t s (r + k) h1 h2 bA bB bC bP bQ bT :=
  (h.rot.rot.swap_pq.inc_A_p hle hk).swap_pq.rot

private lemma HasC2Theta.inc_B_q {d p q t s r h1 h2 k : ℕ} {bA bB0 bB bC bP bQ bT : List ℕ}
    (hle : List.Forall₂ (· ≤ ·) bB0 bB) (hk : bB.sum - bB0.sum = k)
    (h : HasC2Theta d p q t s r h1 h2 bA bB0 bC bP bQ bT) :
    HasC2Theta (d + k) p (q + k) t s (r + k) h1 h2 bA bB bC bP bQ bT :=
  (h.rot.inc_A_p hle hk).rot.rot

private lemma HasC2Theta.inc_C_q {d p q t s r h1 h2 k : ℕ} {bA bB bC0 bC bP bQ bT : List ℕ}
    (hle : List.Forall₂ (· ≤ ·) bC0 bC) (hk : bC.sum - bC0.sum = k)
    (h : HasC2Theta d p q t s r h1 h2 bA bB bC0 bP bQ bT) :
    HasC2Theta (d + k) p (q + k) t s (r + k) h1 h2 bA bB bC bP bQ bT :=
  (h.swap_pq.inc_A_p hle hk).swap_pq

private lemma HasC2Theta.inc_C_t {d p q t s r h1 h2 k : ℕ} {bA bB bC0 bC bP bQ bT : List ℕ}
    (hle : List.Forall₂ (· ≤ ·) bC0 bC) (hk : bC.sum - bC0.sum = k)
    (h : HasC2Theta d p q t s r h1 h2 bA bB bC0 bP bQ bT) :
    HasC2Theta (d + k) p q (t + k) s (r + k) h1 h2 bA bB bC bP bQ bT :=
  (h.rot.rot.inc_A_p hle hk).rot

private lemma HasC2Theta.inc_Q {d p q t s r h1 h2 k : ℕ} {bA bB bC bP bQ0 bQ bT : List ℕ}
    (hle : List.Forall₂ (· ≤ ·) bQ0 bQ) (hk : bQ.sum - bQ0.sum = k)
    (h : HasC2Theta d p q t s r h1 h2 bA bB bC bP bQ0 bT) :
    HasC2Theta (d + k) p (q + k) t s (r + k) h1 h2 bA bB bC bP bQ bT :=
  (h.rot.inc_P hle hk).rot.rot

private lemma HasC2Theta.inc_T {d p q t s r h1 h2 k : ℕ} {bA bB bC bP bQ bT0 bT : List ℕ}
    (hle : List.Forall₂ (· ≤ ·) bT0 bT) (hk : bT.sum - bT0.sum = k)
    (h : HasC2Theta d p q t s r h1 h2 bA bB bC bP bQ bT0) :
    HasC2Theta (d + k) p q (t + k) s (r + k) h1 h2 bA bB bC bP bQ bT :=
  (h.rot.rot.inc_P hle hk).rot

/-- Distribute `mp, mq, mt` loops freely onto hubs `(h1, h2)` (`wh1 + wh2 = mp + mq + mt`). -/
private lemma HasC2Theta.add_loops_hubs {d p q t s h1 h2 mp mq mt wh1 wh2 : ℕ}
    {bA bB bC bP bQ bT : List ℕ}
    (hsum : wh1 + wh2 = mp + mq + mt)
    (h : HasC2Theta d p q t s 0 h1 h2 bA bB bC bP bQ bT) :
    HasC2Theta (d + 2 * (mp + mq + mt)) (p + mp) (q + mq) (t + mt) (s + (mp + mq + mt)) 0
      (h1 + 2 * wh1) (h2 + 2 * wh2) bA bB bC bP bQ bT := by
  let a1 := min wh1 mp
  let b1 := min (wh1 - a1) mq
  let c1 := wh1 - a1 - b1
  let a2 := mp - a1
  let b2 := mq - b1
  let c2 := mt - c1
  have s1 := h.add_loops_h1 a1
  have s2 := (s1.rot.add_loops_h1 b1).rot.rot
  have s3 := (s2.rot.rot.add_loops_h1 c1).rot
  have s4 := s3.swap_hubs.add_loops_h1 a2
  have s5 := (s4.rot.add_loops_h1 b2).rot.rot
  have s6 := (s5.rot.rot.add_loops_h1 c2).rot.swap_hubs
  have hd : d + 2 * a1 + 2 * b1 + 2 * c1 + 2 * a2 + 2 * b2 + 2 * c2 = d + 2 * (mp + mq + mt) := by omega
  have hp : p + a1 + a2 = p + mp := by omega
  have hq : q + b1 + b2 = q + mq := by omega
  have ht : t + c1 + c2 = t + mt := by omega
  have hs : s + a1 + b1 + c1 + a2 + b2 + c2 = s + (mp + mq + mt) := by omega
  have hh1 : h1 + 2 * a1 + 2 * b1 + 2 * c1 = h1 + 2 * wh1 := by omega
  have hh2 : h2 + 2 * a2 + 2 * b2 + 2 * c2 = h2 + 2 * wh2 := by omega
  rwa [hd, hp, hq, ht, hs, hh1, hh2] at s6

/-- Distribute `kp, kq, kt` black leaves freely onto hubs `(h1, h2)` (`dh1 + dh2 = kp + kq + kt`). -/
private lemma HasC2Theta.inc_hubs {d p q t s r h1 h2 kp kq kt dh1 dh2 : ℕ}
    {bA bB bC bP bQ bT : List ℕ}
    (hsum : dh1 + dh2 = kp + kq + kt)
    (h : HasC2Theta d p q t s r h1 h2 bA bB bC bP bQ bT) :
    HasC2Theta (d + (kp + kq + kt)) (p + kp) (q + kq) (t + kt) s (r + (kp + kq + kt))
      (h1 + dh1) (h2 + dh2) bA bB bC bP bQ bT := by
  let a1 := min dh1 kp
  let b1 := min (dh1 - a1) kq
  let c1 := dh1 - a1 - b1
  let a2 := kp - a1
  let b2 := kq - b1
  let c2 := kt - c1
  have s1 := h.inc_h1 a1
  have s2 := (s1.rot.inc_h1 b1).rot.rot
  have s3 := (s2.rot.rot.inc_h1 c1).rot
  have s4 := s3.swap_hubs.inc_h1 a2
  have s5 := (s4.rot.inc_h1 b2).rot.rot
  have s6 := (s5.rot.rot.inc_h1 c2).rot.swap_hubs
  have hd : d + a1 + b1 + c1 + a2 + b2 + c2 = d + (kp + kq + kt) := by omega
  have hp : p + a1 + a2 = p + kp := by omega
  have hq : q + b1 + b2 = q + kq := by omega
  have ht : t + c1 + c2 = t + kt := by omega
  have hr : r + a1 + b1 + c1 + a2 + b2 + c2 = r + (kp + kq + kt) := by omega
  have hh1 : h1 + a1 + b1 + c1 = h1 + dh1 := by omega
  have hh2 : h2 + a2 + b2 + c2 = h2 + dh2 := by omega
  rwa [hd, hp, hq, ht, hr, hh1, hh2] at s6

private lemma HasC2Theta.cast_params {d d' p p' q q' t t' s s' r r' h1 h1' h2 h2' : ℕ}
    {bA bB bC bP bQ bT : List ℕ}
    (hd : d = d') (hp : p = p') (hq : q = q') (ht : t = t') (hs : s = s') (hr : r = r')
    (hh1 : h1 = h1') (hh2 : h2 = h2')
    (h : HasC2Theta d p q t s r h1 h2 bA bB bC bP bQ bT) :
    HasC2Theta d' p' q' t' s' r' h1' h2' bA bB bC bP bQ bT := by
  subst hd; subst hp; subst hq; subst ht; subst hs; subst hr; subst hh1; subst hh2; exact h

/-- Add core loops onto `(bA, bB, bC, h1, h2)` via `triangle_flow_split` and `forall₂_even_split`. -/
private lemma HasC2Theta.add_loops_core_split {d p q t s h1 h2 wh1 wh2 lp lq lt wA wB wC : ℕ}
    {bA0 bA bB0 bB bC0 bC bP bQ bT : List ℕ}
    (hA_rel : List.Forall₂ (fun a b => ∃ k, b = a + 2 * k) bA0 bA)
    (hB_rel : List.Forall₂ (fun a b => ∃ k, b = a + 2 * k) bB0 bB)
    (hC_rel : List.Forall₂ (fun a b => ∃ k, b = a + 2 * k) bC0 bC)
    (hAs : bA.sum = bA0.sum + 2 * wA) (hBs : bB.sum = bB0.sum + 2 * wB)
    (hCs : bC.sum = bC0.sum + 2 * wC)
    (hwA : wA ≤ lp + lt) (hwB : wB ≤ lp + lq) (hwC : wC ≤ lq + lt)
    (htot : wA + wB + wC + wh1 + wh2 = lp + lq + lt)
    (h : HasC2Theta d p q t s 0 h1 h2 bA0 bB0 bC0 bP bQ bT) :
    HasC2Theta (d + 2 * (lp + lq + lt)) (p + lp) (q + lq) (t + lt) (s + (lp + lq + lt)) 0
      (h1 + 2 * wh1) (h2 + 2 * wh2) bA bB bC bP bQ bT := by
  rcases triangle_flow_split hwA hwB hwC (by omega) with
    ⟨wAp, wAt, wBp, wBq, wCq, wCt, hA_eq, hB_eq, hC_eq, hfp, hfq, hft⟩
  rcases forall₂_even_split hA_rel (by omega : bA.sum = bA0.sum + 2 * (wAp + wAt)) with
    ⟨MA, hAM1, hAM2, hMAs1, hMAs2⟩
  rcases forall₂_even_split hB_rel (by omega : bB.sum = bB0.sum + 2 * (wBp + wBq)) with
    ⟨MB, hBM1, hBM2, hMBs1, hMBs2⟩
  rcases forall₂_even_split hC_rel (by omega : bC.sum = bC0.sum + 2 * (wCq + wCt)) with
    ⟨MC, hCM1, hCM2, hMCs1, hMCs2⟩
  have toEv : ∀ {X Y : List ℕ}, List.Forall₂ (fun a b => ∃ k, b = a + 2 * k) X Y →
      List.Forall₂ (fun x y => x ≤ y ∧ Even (y - x)) X Y :=
    fun hrel => hrel.imp fun _ _ ⟨k, hk⟩ => ⟨by omega, ⟨k, by omega⟩⟩
  have hmA1 : MA.sum - bA0.sum = 2 * wAp := by clear * - hMAs1; omega
  have hmA2 : bA.sum - MA.sum = 2 * wAt := by clear * - hMAs2; omega
  have hmB1 : MB.sum - bB0.sum = 2 * wBp := by clear * - hMBs1; omega
  have hmB2 : bB.sum - MB.sum = 2 * wBq := by clear * - hMBs2; omega
  have hmC1 : MC.sum - bC0.sum = 2 * wCq := by clear * - hMCs1; omega
  have hmC2 : bC.sum - MC.sum = 2 * wCt := by clear * - hMCs2; omega
  have hhub : wh1 + wh2 = (lp - wAp - wBp) + (lq - wBq - wCq) + (lt - wAt - wCt) := by
    clear * - hA_eq hB_eq hC_eq htot hfp hfq hft; omega
  have hd : d + 2 * wAp + 2 * wAt + 2 * wBp + 2 * wBq + 2 * wCq + 2 * wCt +
      2 * (lp - wAp - wBp + (lq - wBq - wCq) + (lt - wAt - wCt)) = d + 2 * (lp + lq + lt) := by
    clear * - hfp hfq hft; omega
  have hp : p + wAp + wBp + (lp - wAp - wBp) = p + lp := by clear * - hfp; omega
  have hq : q + wBq + wCq + (lq - wBq - wCq) = q + lq := by clear * - hfq; omega
  have ht : t + wAt + wCt + (lt - wAt - wCt) = t + lt := by clear * - hft; omega
  have hs : s + wAp + wAt + wBp + wBq + wCq + wCt +
      (lp - wAp - wBp + (lq - wBq - wCq) + (lt - wAt - wCt)) = s + (lp + lq + lt) := by
    clear * - hfp hfq hft; omega
  have s1 := h.add_loops_A_p (m := wAp) (toEv hAM1) hmA1
  have s2 := s1.add_loops_A_t (m := wAt) (toEv hAM2) hmA2
  have s3 := s2.add_loops_B_p (m := wBp) (toEv hBM1) hmB1
  have s4 := s3.add_loops_B_q (m := wBq) (toEv hBM2) hmB2
  have s5 := s4.add_loops_C_q (m := wCq) (toEv hCM1) hmC1
  have s6 := s5.add_loops_C_t (m := wCt) (toEv hCM2) hmC2
  have s7 := s6.add_loops_hubs (mp := lp - wAp - wBp) (mq := lq - wBq - wCq)
    (mt := lt - wAt - wCt) (wh1 := wh1) (wh2 := wh2) hhub
  exact s7.cast_params hd hp hq ht hs rfl rfl rfl

/-- Attach black leaves onto all eight buckets `(h1, h2, bA, bB, bC, bP, bQ, bT)` via `triangle_flow_split`. -/
private lemma HasC2Theta.inc_leaves_all_split
    {d p q t s r h1_s h1 h2_s h2 kp kq kt : ℕ}
    {bA_s bA bB_s bB bC_s bC bP_s bP bQ_s bQ bT_s bT : List ℕ}
    (hh1 : h1_s ≤ h1) (hh2 : h2_s ≤ h2)
    (hA : List.Forall₂ (· ≤ ·) bA_s bA) (hB : List.Forall₂ (· ≤ ·) bB_s bB)
    (hC : List.Forall₂ (· ≤ ·) bC_s bC) (hP : List.Forall₂ (· ≤ ·) bP_s bP)
    (hQ : List.Forall₂ (· ≤ ·) bQ_s bQ) (hT : List.Forall₂ (· ≤ ·) bT_s bT)
    (hdA : bA.sum - bA_s.sum ≤ kp + kt) (hdB : bB.sum - bB_s.sum ≤ kp + kq)
    (hdC : bC.sum - bC_s.sum ≤ kq + kt)
    (htot : (bA.sum - bA_s.sum) + (bB.sum - bB_s.sum) + (bC.sum - bC_s.sum) +
      (h1 - h1_s) + (h2 - h2_s) = kp + kq + kt)
    (h : HasC2Theta d p q t s r h1_s h2_s bA_s bB_s bC_s bP_s bQ_s bT_s) :
    HasC2Theta (d + (bP.sum - bP_s.sum) + (bQ.sum - bQ_s.sum) + (bT.sum - bT_s.sum) + (kp + kq + kt))
      (p + (bP.sum - bP_s.sum) + kp) (q + (bQ.sum - bQ_s.sum) + kq)
      (t + (bT.sum - bT_s.sum) + kt) s
      (r + (bP.sum - bP_s.sum) + (bQ.sum - bQ_s.sum) + (bT.sum - bT_s.sum) + (kp + kq + kt))
      h1 h2 bA bB bC bP bQ bT := by
  set dA := bA.sum - bA_s.sum
  set dB := bB.sum - bB_s.sum
  set dC := bC.sum - bC_s.sum
  set dP := bP.sum - bP_s.sum
  set dQ := bQ.sum - bQ_s.sum
  set dT := bT.sum - bT_s.sum
  rcases triangle_flow_split hdA hdB hdC (by clear * - htot; omega) with
    ⟨dAp, dAt, dBp, dBq, dCq, dCt, hA_eq, hB_eq, hC_eq, hfp, hfq, hft⟩
  rcases forall₂_le_split hA hA_eq.symm with ⟨MA, hAM1, hAM2, hMAs1, hMAs2⟩
  rcases forall₂_le_split hB hB_eq.symm with ⟨MB, hBM1, hBM2, hMBs1, hMBs2⟩
  rcases forall₂_le_split hC hC_eq.symm with ⟨MC, hCM1, hCM2, hMCs1, hMCs2⟩
  have hhub : (h1 - h1_s) + (h2 - h2_s) =
      (kp - dAp - dBp) + (kq - dBq - dCq) + (kt - dAt - dCt) := by
    clear * - hA_eq hB_eq hC_eq htot hfp hfq hft; omega
  have hd : d + dP + dQ + dT + dAp + dAt + dBp + dBq + dCq + dCt +
      (kp - dAp - dBp + (kq - dBq - dCq) + (kt - dAt - dCt)) =
      d + dP + dQ + dT + (kp + kq + kt) := by clear * - hfp hfq hft; omega
  have hp : p + dP + dAp + dBp + (kp - dAp - dBp) = p + dP + kp := by clear * - hfp; omega
  have hq : q + dQ + dBq + dCq + (kq - dBq - dCq) = q + dQ + kq := by clear * - hfq; omega
  have ht : t + dT + dAt + dCt + (kt - dAt - dCt) = t + dT + kt := by clear * - hft; omega
  have hr : r + dP + dQ + dT + dAp + dAt + dBp + dBq + dCq + dCt +
      (kp - dAp - dBp + (kq - dBq - dCq) + (kt - dAt - dCt)) =
      r + dP + dQ + dT + (kp + kq + kt) := by clear * - hfp hfq hft; omega
  have hh1' : h1_s + (h1 - h1_s) = h1 := Nat.add_sub_of_le hh1
  have hh2' : h2_s + (h2 - h2_s) = h2 := Nat.add_sub_of_le hh2
  have s1 := h.inc_P (k := dP) hP rfl
  have s2 := s1.inc_Q (k := dQ) hQ rfl
  have s3 := s2.inc_T (k := dT) hT rfl
  have s4 := s3.inc_A_p hAM1 hMAs1
  have s5 := s4.inc_A_t hAM2 hMAs2
  have s6 := s5.inc_B_p hBM1 hMBs1
  have s7 := s6.inc_B_q hBM2 hMBs2
  have s8 := s7.inc_C_q hCM1 hMCs1
  have s9 := s8.inc_C_t hCM2 hMCs2
  have s10 := s9.inc_hubs (kp := kp - dAp - dBp) (kq := kq - dBq - dCq) (kt := kt - dAt - dCt)
    (dh1 := h1 - h1_s) (dh2 := h2 - h2_s) hhub
  exact s10.cast_params hd hp hq ht rfl hr hh1' hh2'

/-- Helper: every list `L` of naturals `≥ 2` has a permutation `L'` such that
    `List.replicate o 3 ++ List.replicate (L.length - o) 2 ≤_even L'` where `o = #odd(L)`. -/
private lemma list_ge2_even_from_23 (L : List ℕ) (h2 : ∀ x ∈ L, 2 ≤ x) :
    let o := (L.filter (fun x => decide (Odd x))).length
    ∃ L' : List ℕ, L'.Perm L ∧
      List.Forall₂ (fun a b => ∃ k, b = a + 2 * k)
        (List.replicate o 3 ++ List.replicate (L.length - o) 2) L' ∧
      L'.sum = (List.replicate o 3 ++ List.replicate (L.length - o) 2).sum +
        2 * (L.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum := by
  set O := L.filter (fun x => decide (Odd x))
  set E := L.filter (fun x => decide (Even x))
  have hlen : O.length + E.length = L.length := list_filter_odd_add_even L
  have hperm : (O ++ E).Perm L := (list_perm_partition_odd_even L).symm
  have hE_len : L.length - O.length = E.length := by omega
  have hO : ∀ x ∈ O, Odd x ∧ 3 ≤ x := fun x hx => by
    have hm := List.mem_filter.mp hx
    have ho : Odd x := of_decide_eq_true hm.2
    have hge := h2 x hm.1
    rcases ho with ⟨k, hk⟩; exact ⟨⟨k, hk⟩, by omega⟩
  have hE : ∀ x ∈ E, Even x ∧ 2 ≤ x := fun x hx => by
    have hm := List.mem_filter.mp hx
    exact ⟨of_decide_eq_true hm.2, h2 x hm.1⟩
  refine ⟨O ++ E, hperm, ?_, ?_⟩
  · rw [hE_len]
    apply forall₂_append
    · suffices ∀ M : List ℕ, (∀ x ∈ M, Odd x ∧ 3 ≤ x) →
          List.Forall₂ (fun a b => ∃ k, b = a + 2 * k) (List.replicate M.length 3) M from
        this O hO
      intro M
      induction M with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hM
        rw [List.length_cons, List.replicate_succ]
        apply List.Forall₂.cons
        · rcases hM x (by simp) with ⟨⟨k, hk⟩, h3⟩; exact ⟨k - 1, by omega⟩
        · exact ih (fun y hy => hM y (by simp [hy]))
    · suffices ∀ M : List ℕ, (∀ x ∈ M, Even x ∧ 2 ≤ x) →
          List.Forall₂ (fun a b => ∃ k, b = a + 2 * k) (List.replicate M.length 2) M from
        this E hE
      intro M
      induction M with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hM
        rw [List.length_cons, List.replicate_succ]
        apply List.Forall₂.cons
        · rcases hM x (by simp) with ⟨⟨k, hk⟩, hge⟩; exact ⟨k - 1, by omega⟩
        · exact ih (fun y hy => hM y (by simp [hy]))
  · rw [hE_len]
    have hO_sum : O.sum = 3 * O.length + 2 * (O.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum := by
      suffices ∀ M : List ℕ, (∀ x ∈ M, Odd x ∧ 3 ≤ x) →
          M.sum = 3 * M.length + 2 * (M.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum from
        this O hO
      intro M
      induction M with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hM
        simp only [List.sum_cons, List.length_cons, List.map_cons]
        have hx := hM x (by simp)
        have hih := ih (fun y hy => hM y (by simp [hy]))
        rw [if_pos hx.1]
        rcases hx.1 with ⟨k, hk⟩; omega
    have hE_sum : E.sum = 2 * E.length + 2 * (E.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum := by
      suffices ∀ M : List ℕ, (∀ x ∈ M, Even x ∧ 2 ≤ x) →
          M.sum = 2 * M.length + 2 * (M.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum from
        this E hE
      intro M
      induction M with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hM
        simp only [List.sum_cons, List.length_cons, List.map_cons]
        have hx := hM x (by simp)
        have hih := ih (fun y hy => hM y (by simp [hy]))
        have hno : ¬ Odd x := Nat.not_odd_iff_even.mpr hx.1
        rw [if_neg hno]
        rcases hx.1 with ⟨k, hk⟩; omega
    have hwt : (O.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum +
        (E.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum =
        (L.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum := by
      have hm := (hperm.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum_eq
      simpa only [List.map_append, List.sum_append] using hm
    simp only [List.sum_append, List.sum_replicate, smul_eq_mul]
    omega

private lemma nat_theta_d_eq (a b c lP lQ lT wP wQ wT lp lq lt dP dQ dT kp kq kt : ℕ) :
    2 * (a + b + c) + 2 * lP + 2 * wP + 2 * lQ + 2 * wQ + 2 * lT + 2 * wT +
      2 * (lp + lq + lt) + dP + dQ + dT + (kp + kq + kt) =
    ((a + b) + 2 * lP + wP + lp + dP + kp) +
    ((b + c) + 2 * lQ + wQ + lq + dQ + kq) +
    ((c + a) + 2 * lT + wT + lt + dT + kt) +
    (wP + wQ + wT + lp + lq + lt) := by omega

private lemma nat_zero_add_assoc6 (x1 x2 x3 y1 y2 y3 : ℕ) :
    0 + x1 + x2 + x3 + (y1 + y2 + y3) = x1 + x2 + x3 + y1 + y2 + y3 := by omega

private lemma hasC2Theta_forests {a b c oA oB oC : ℕ} {bP_s bQ_s bT_s : List ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hoA_le : oA ≤ a - 1) (hoB_le : oB ≤ b - 1) (hoC_le : oC ≤ c - 1)
    (hP1 : ∀ x ∈ bP_s, 1 ≤ x) (hQ1 : ∀ x ∈ bQ_s, 1 ≤ x) (hT1 : ∀ x ∈ bT_s, 1 ≤ x)
    (hP_odd : bP_s ≠ [] → ∃ x ∈ bP_s, Odd x)
    (hQ_odd : bQ_s ≠ [] → ∃ x ∈ bQ_s, Odd x)
    (hT_odd : bT_s ≠ [] → ∃ x ∈ bT_s, Odd x)
    (hoA : oA ≤ (bP_s.filter (fun x => decide (Odd x))).length +
      (bT_s.filter (fun x => decide (Odd x))).length)
    (hoB : oB ≤ (bP_s.filter (fun x => decide (Odd x))).length +
      (bQ_s.filter (fun x => decide (Odd x))).length)
    (hoC : oC ≤ (bQ_s.filter (fun x => decide (Odd x))).length +
      (bT_s.filter (fun x => decide (Odd x))).length)
    (ho_eq : oA + oB + oC =
      (bP_s.filter (fun x => decide (Odd x))).length +
      (bQ_s.filter (fun x => decide (Odd x))).length +
      (bT_s.filter (fun x => decide (Odd x))).length) :
    let wtP := (bP_s.map (fun x => (x - 1) / 2)).sum
    let wtQ := (bQ_s.map (fun x => (x - 1) / 2)).sum
    let wtT := (bT_s.map (fun x => (x - 1) / 2)).sum
    HasC2Theta
      (2 * (a + b + c) + 2 * bP_s.length + 2 * wtP + 2 * bQ_s.length + 2 * wtQ +
        2 * bT_s.length + 2 * wtT)
      (a + b + 2 * bP_s.length + wtP)
      (b + c + 2 * bQ_s.length + wtQ)
      (c + a + 2 * bT_s.length + wtT)
      (0 + wtP + wtQ + wtT) 0 3 3
      (List.replicate oA 3 ++ List.replicate (a - 1 - oA) 2)
      (List.replicate oB 3 ++ List.replicate (b - 1 - oB) 2)
      (List.replicate oC 3 ++ List.replicate (c - 1 - oC) 2)
      bP_s bQ_s bT_s := by
  rcases triangle_flow_split hoA hoB hoC (Nat.le_of_eq ho_eq) with
    ⟨oAp, oAt, oBp, oBq, oCq, oCt, hA_o, hB_o, hC_o, hPo, hQo, hTo⟩
  have hPo_eq : oAp + oBp = (bP_s.filter (fun x => decide (Odd x))).length := by
    clear * - hA_o hB_o hC_o ho_eq hPo hQo hTo; omega
  have hQo_eq : oBq + oCq = (bQ_s.filter (fun x => decide (Odd x))).length := by
    clear * - hA_o hB_o hC_o ho_eq hPo hQo hTo; omega
  have hTo_eq : oCt + oAt = (bT_s.filter (fun x => decide (Odd x))).length := by
    clear * - hA_o hB_o hC_o ho_eq hPo hQo hTo; omega
  have hA_o' : oAt + oAp = oA := by rw [add_comm]; exact hA_o
  have hB_o' : oBq + oBp = oB := by rw [add_comm]; exact hB_o
  have hC_o' : oCt + oCq = oC := by rw [add_comm]; exact hC_o
  have hA_spl : List.replicate (a - 1) 2 =
      List.replicate oAp 2 ++ (List.replicate oAt 2 ++ List.replicate (a - 1 - oA) 2) := by
    simp only [← List.replicate_add]; congr 1; clear * - hA_o hoA_le; omega
  have hB_spl : List.replicate (b - 1) 2 =
      List.replicate oBp 2 ++ (List.replicate oBq 2 ++ List.replicate (b - 1 - oB) 2) := by
    simp only [← List.replicate_add]; congr 1; clear * - hB_o hoB_le; omega
  have hC_spl : List.replicate (c - 1) 2 =
      List.replicate oCq 2 ++ (List.replicate oCt 2 ++ List.replicate (c - 1 - oC) 2) := by
    simp only [← List.replicate_add]; congr 1; clear * - hC_o hoC_le; omega
  have hperm_rot3 : ∀ {x y z : ℕ},
      (List.replicate x 3 ++ (List.replicate y 2 ++ List.replicate z 2)).Perm
        (List.replicate y 2 ++ (List.replicate z 2 ++ List.replicate x 3)) := by
    intro x y z
    exact List.perm_append_comm.trans (by rw [List.append_assoc])
  have hperm_23 : ∀ {x y z : ℕ},
      (List.replicate x 3 ++ (List.replicate z 2 ++ List.replicate y 3)).Perm
        (List.replicate (x + y) 3 ++ List.replicate z 2) := by
    intro x y z
    exact (List.Perm.append_left _ List.perm_append_comm).trans
      (List.Perm.of_eq (by rw [List.replicate_add, List.append_assoc]))
  have h0 := hasC2_theta_core a b c ha hb hc
  rw [hA_spl, hB_spl, hC_spl] at h0
  have h1_p := h0.grow_forest_P hP1 hP_odd hPo_eq
  have h1_q0 := h1_p.rot.perm hperm_rot3
    (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
  have h1_q := h1_q0.grow_forest_P hQ1 hQ_odd hQo_eq
  have h1_t0 := h1_q.rot.perm hperm_rot3 hperm_rot3
    (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
  have h1_t := h1_t0.grow_forest_P hT1 hT_odd hTo_eq
  exact h1_t.rot.perm
    (by simpa only [hA_o'] using (hperm_23 (x := oAt) (y := oAp) (z := a - 1 - oA)))
    (by simpa only [hB_o'] using (hperm_23 (x := oBq) (y := oBp) (z := b - 1 - oB)))
    (by simpa only [hC_o'] using (hperm_23 (x := oCt) (y := oCq) (z := c - 1 - oC)))
    (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)

/-- Master 3-Face `HasC2Theta` builder (the exact `r = 3` analogue of `hasC2_of_CPQ_wt` + leaves):
    combines `hasC2_theta_core`, three `grow_forest_P` calls, `add_loops_core_split`, and
    `inc_leaves_all_split` using three independent triangle flows (`o`, `w`, `d`). -/
private lemma hasC2Theta_of_split
    {a b c h1_s h1 h2_s h2 lp_c lq_c lt_c kp_c kq_c kt_c : ℕ}
    {bA_s bA bB_s bB bC_s bC bP_s bP bQ_s bQ bT_s bT : List ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hAlen : bA_s.length = a - 1) (hBlen : bB_s.length = b - 1) (hClen : bC_s.length = c - 1)
    (hh1_odd : Odd h1_s ∧ 3 ≤ h1_s) (hh2_odd : Odd h2_s ∧ 3 ≤ h2_s)
    (hh1_le : h1_s ≤ h1) (hh2_le : h2_s ≤ h2)
    (hA2 : ∀ x ∈ bA_s, 2 ≤ x) (hB2 : ∀ x ∈ bB_s, 2 ≤ x) (hC2 : ∀ x ∈ bC_s, 2 ≤ x)
    (hP1 : ∀ x ∈ bP_s, 1 ≤ x) (hQ1 : ∀ x ∈ bQ_s, 1 ≤ x) (hT1 : ∀ x ∈ bT_s, 1 ≤ x)
    (hP_odd : bP_s ≠ [] → ∃ x ∈ bP_s, Odd x)
    (hQ_odd : bQ_s ≠ [] → ∃ x ∈ bQ_s, Odd x)
    (hT_odd : bT_s ≠ [] → ∃ x ∈ bT_s, Odd x)
    (hA_le : List.Forall₂ (· ≤ ·) bA_s bA) (hB_le : List.Forall₂ (· ≤ ·) bB_s bB)
    (hC_le : List.Forall₂ (· ≤ ·) bC_s bC) (hP_le : List.Forall₂ (· ≤ ·) bP_s bP)
    (hQ_le : List.Forall₂ (· ≤ ·) bQ_s bQ) (hT_le : List.Forall₂ (· ≤ ·) bT_s bT)
    (hoA : (bA_s.filter (fun x => decide (Odd x))).length ≤
      (bP_s.filter (fun x => decide (Odd x))).length + (bT_s.filter (fun x => decide (Odd x))).length)
    (hoB : (bB_s.filter (fun x => decide (Odd x))).length ≤
      (bP_s.filter (fun x => decide (Odd x))).length + (bQ_s.filter (fun x => decide (Odd x))).length)
    (hoC : (bC_s.filter (fun x => decide (Odd x))).length ≤
      (bQ_s.filter (fun x => decide (Odd x))).length + (bT_s.filter (fun x => decide (Odd x))).length)
    (ho_eq : (bA_s.filter (fun x => decide (Odd x))).length +
      (bB_s.filter (fun x => decide (Odd x))).length +
      (bC_s.filter (fun x => decide (Odd x))).length =
      (bP_s.filter (fun x => decide (Odd x))).length +
      (bQ_s.filter (fun x => decide (Odd x))).length +
      (bT_s.filter (fun x => decide (Odd x))).length)
    (hwA : (bA_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum ≤ lp_c + lt_c)
    (hwB : (bB_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum ≤ lp_c + lq_c)
    (hwC : (bC_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum ≤ lq_c + lt_c)
    (hw_eq : (bA_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum +
      (bB_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum +
      (bC_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum +
      (h1_s - 3) / 2 + (h2_s - 3) / 2 = lp_c + lq_c + lt_c)
    (hdA : bA.sum - bA_s.sum ≤ kp_c + kt_c)
    (hdB : bB.sum - bB_s.sum ≤ kp_c + kq_c)
    (hdC : bC.sum - bC_s.sum ≤ kq_c + kt_c)
    (hd_eq : (bA.sum - bA_s.sum) + (bB.sum - bB_s.sum) + (bC.sum - bC_s.sum) +
      (h1 - h1_s) + (h2 - h2_s) = kp_c + kq_c + kt_c) :
    let wtP := (bP_s.map (fun x => (x - 1) / 2)).sum
    let wtQ := (bQ_s.map (fun x => (x - 1) / 2)).sum
    let wtT := (bT_s.map (fun x => (x - 1) / 2)).sum
    let dP := bP.sum - bP_s.sum
    let dQ := bQ.sum - bQ_s.sum
    let dT := bT.sum - bT_s.sum
    let p := (a + b) + 2 * bP_s.length + wtP + lp_c + dP + kp_c
    let q := (b + c) + 2 * bQ_s.length + wtQ + lq_c + dQ + kq_c
    let t := (c + a) + 2 * bT_s.length + wtT + lt_c + dT + kt_c
    let s := wtP + wtQ + wtT + lp_c + lq_c + lt_c
    let r := dP + dQ + dT + kp_c + kq_c + kt_c
    HasC2Theta (p + q + t + s) p q t s r h1 h2 bA bB bC bP bQ bT := by
  intro wtP wtQ wtT dP dQ dT p q t s r
  have hoA_le : (bA_s.filter (fun x => decide (Odd x))).length ≤ a - 1 :=
    hAlen ▸ List.length_filter_le _ _
  have hoB_le : (bB_s.filter (fun x => decide (Odd x))).length ≤ b - 1 :=
    hBlen ▸ List.length_filter_le _ _
  have hoC_le : (bC_s.filter (fun x => decide (Odd x))).length ≤ c - 1 :=
    hClen ▸ List.length_filter_le _ _
  have hh1_e : 3 + 2 * ((h1_s - 3) / 2) = h1_s := by
    clear * - hh1_odd; rcases hh1_odd with ⟨⟨k, hk⟩, h3⟩; omega
  have hh2_e : 3 + 2 * ((h2_s - 3) / 2) = h2_s := by
    clear * - hh2_odd; rcases hh2_odd with ⟨⟨k, hk⟩, h3⟩; omega
  have h2_back := hasC2Theta_forests ha hb hc hoA_le hoB_le hoC_le
    hP1 hQ1 hT1 hP_odd hQ_odd hT_odd hoA hoB hoC ho_eq
  rcases list_ge2_even_from_23 bA_s hA2 with ⟨bA_s', hAp_s, hA_ev, hAs_sum⟩
  rcases list_ge2_even_from_23 bB_s hB2 with ⟨bB_s', hBp_s, hB_ev, hBs_sum⟩
  rcases list_ge2_even_from_23 bC_s hC2 with ⟨bC_s', hCp_s, hC_ev, hCs_sum⟩
  rw [hAlen] at hA_ev hAs_sum
  rw [hBlen] at hB_ev hBs_sum
  rw [hClen] at hC_ev hCs_sum
  have h3_loops := h2_back.add_loops_core_split hA_ev hB_ev hC_ev hAs_sum hBs_sum hCs_sum
    hwA hwB hwC hw_eq
  have h3_hubs := h3_loops.cast_params rfl rfl rfl rfl rfl rfl hh1_e hh2_e
  have h3_perm := h3_hubs.perm hAp_s hBp_s hCp_s (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
  have h4 := h3_perm.inc_leaves_all_split hh1_le hh2_le hA_le hB_le hC_le hP_le hQ_le hT_le
    hdA hdB hdC hd_eq
  exact h4.cast_params
    (nat_theta_d_eq a b c bP_s.length bQ_s.length bT_s.length wtP wtQ wtT lp_c lq_c lt_c dP dQ dT kp_c kq_c kt_c)
    rfl rfl rfl
    (nat_zero_add_assoc6 wtP wtQ wtT lp_c lq_c lt_c)
    (nat_zero_add_assoc6 dP dQ dT kp_c kq_c kt_c)
    rfl rfl

/-! ### Section 2A (Theta Core): Box-Flow Collapse, Unsorted 3-Bin Packing, and Pure-Theta Driver -/

/-- Collapse the two independent triangle flows (`w`-loops and `d`-leaves) on `HasC2Theta`
    into three combined box inequalities `wA + dA ≤ Rp + Rt`, `wB + dB ≤ Rp + Rq`, `wC + dC ≤ Rq + Rt`. -/
private lemma exists_lp_lq_lt_box {wA wB wC wh W dA dB dC dh K Rp Rq Rt : ℕ}
    (hW : wA + wB + wC + wh = W) (hK : dA + dB + dC + dh = K)
    (hR : Rp + Rq + Rt = W + K)
    (hA : wA + dA ≤ Rp + Rt) (hB : wB + dB ≤ Rp + Rq) (hC : wC + dC ≤ Rq + Rt) :
    ∃ lp lq lt kp kq kt,
      lp + kp = Rp ∧ lq + kq = Rq ∧ lt + kt = Rt ∧
      lp + lq + lt = W ∧ kp + kq + kt = K ∧
      wA ≤ lp + lt ∧ wB ≤ lp + lq ∧ wC ≤ lq + lt ∧
      dA ≤ kp + kt ∧ dB ≤ kp + kq ∧ dC ≤ kq + kt := by
  obtain ⟨lo_p, hlo_p⟩ : ∃ x, x = W + dC - (Rq + Rt) := ⟨_, rfl⟩
  obtain ⟨hi_p, hhi_p⟩ : ∃ x, x = min Rp (W - wC) := ⟨_, rfl⟩
  obtain ⟨lo_q, hlo_q⟩ : ∃ x, x = W + dA - (Rp + Rt) := ⟨_, rfl⟩
  obtain ⟨hi_q, hhi_q⟩ : ∃ x, x = min Rq (W - wA) := ⟨_, rfl⟩
  obtain ⟨lo_t, hlo_t⟩ : ∃ x, x = W + dB - (Rp + Rq) := ⟨_, rfl⟩
  obtain ⟨hi_t, hhi_t⟩ : ∃ x, x = min Rt (W - wB) := ⟨_, rfl⟩
  have h1 : lo_p ≤ hi_p := by rw [hlo_p, hhi_p]; omega
  have h2 : lo_q ≤ hi_q := by rw [hlo_q, hhi_q]; omega
  have h3 : lo_t ≤ hi_t := by rw [hlo_t, hhi_t]; omega
  have hlo : lo_p + lo_q + lo_t ≤ W := by rw [hlo_p, hlo_q, hlo_t]; omega
  have hhi : W ≤ hi_p + hi_q + hi_t := by rw [hhi_p, hhi_q, hhi_t]; omega
  obtain ⟨lp, hlp⟩ : ∃ x, x = lo_p + min (hi_p - lo_p) (W - lo_p - lo_q - lo_t) := ⟨_, rfl⟩
  obtain ⟨lq, hlq⟩ : ∃ x, x = lo_q + min (hi_q - lo_q) (W - lp - lo_q - lo_t) := ⟨_, rfl⟩
  obtain ⟨lt, hlt⟩ : ∃ x, x = W - lp - lq := ⟨_, rfl⟩
  have hlp_b : lo_p ≤ lp ∧ lp ≤ hi_p := by clear * - h1 h2 h3 hlo hhi hlp; omega
  have hlq_b : lo_q ≤ lq ∧ lq ≤ hi_q := by clear * - h1 h2 h3 hlo hhi hlp hlq; omega
  have hlt_b : lo_t ≤ lt ∧ lt ≤ hi_t := by clear * - h1 h2 h3 hlo hhi hlp hlq hlt; omega
  have hsum_l : lp + lq + lt = W := by clear * - h1 h2 h3 hlo hhi hlp hlq hlt; omega
  have hlp_hi : lp ≤ Rp ∧ lp + wC ≤ W := by clear * - hW hlp_b hhi_p; omega
  have hlq_hi : lq ≤ Rq ∧ lq + wA ≤ W := by clear * - hW hlq_b hhi_q; omega
  have hlt_hi : lt ≤ Rt ∧ lt + wB ≤ W := by clear * - hW hlt_b hhi_t; omega
  have hlp_lo : W + dC ≤ lp + (Rq + Rt) := by clear * - hlp_b hlo_p; omega
  have hlq_lo : W + dA ≤ lq + (Rp + Rt) := by clear * - hlq_b hlo_q; omega
  have hlt_lo : W + dB ≤ lt + (Rp + Rq) := by clear * - hlt_b hlo_t; omega
  refine ⟨lp, lq, lt, Rp - lp, Rq - lq, Rt - lt, ?_, ?_, ?_, hsum_l, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (clear * - hW hK hR hA hB hC hsum_l hlp_hi hlq_hi hlt_hi hlp_lo hlq_lo hlt_lo; omega)

/-- Box-flow wrapper around `hasC2Theta_of_split`: accepts combined face budgets `(Rp, Rq, Rt)`
    and three combined inequalities `wA + dA ≤ Rp + Rt`, `wB + dB ≤ Rp + Rq`, `wC + dC ≤ Rq + Rt`. -/
private lemma hasC2Theta_of_box
    {a b c h1_s h1 h2_s h2 Rp Rq Rt : ℕ}
    {bA_s bA bB_s bB bC_s bC bP_s bP bQ_s bQ bT_s bT : List ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hAlen : bA_s.length = a - 1) (hBlen : bB_s.length = b - 1) (hClen : bC_s.length = c - 1)
    (hh1_odd : Odd h1_s ∧ 3 ≤ h1_s) (hh2_odd : Odd h2_s ∧ 3 ≤ h2_s)
    (hh1_le : h1_s ≤ h1) (hh2_le : h2_s ≤ h2)
    (hA2 : ∀ x ∈ bA_s, 2 ≤ x) (hB2 : ∀ x ∈ bB_s, 2 ≤ x) (hC2 : ∀ x ∈ bC_s, 2 ≤ x)
    (hP1 : ∀ x ∈ bP_s, 1 ≤ x) (hQ1 : ∀ x ∈ bQ_s, 1 ≤ x) (hT1 : ∀ x ∈ bT_s, 1 ≤ x)
    (hP_odd : bP_s ≠ [] → ∃ x ∈ bP_s, Odd x)
    (hQ_odd : bQ_s ≠ [] → ∃ x ∈ bQ_s, Odd x)
    (hT_odd : bT_s ≠ [] → ∃ x ∈ bT_s, Odd x)
    (hA_le : List.Forall₂ (· ≤ ·) bA_s bA) (hB_le : List.Forall₂ (· ≤ ·) bB_s bB)
    (hC_le : List.Forall₂ (· ≤ ·) bC_s bC) (hP_le : List.Forall₂ (· ≤ ·) bP_s bP)
    (hQ_le : List.Forall₂ (· ≤ ·) bQ_s bQ) (hT_le : List.Forall₂ (· ≤ ·) bT_s bT)
    (hoA : (bA_s.filter (fun x => decide (Odd x))).length ≤
      (bP_s.filter (fun x => decide (Odd x))).length + (bT_s.filter (fun x => decide (Odd x))).length)
    (hoB : (bB_s.filter (fun x => decide (Odd x))).length ≤
      (bP_s.filter (fun x => decide (Odd x))).length + (bQ_s.filter (fun x => decide (Odd x))).length)
    (hoC : (bC_s.filter (fun x => decide (Odd x))).length ≤
      (bQ_s.filter (fun x => decide (Odd x))).length + (bT_s.filter (fun x => decide (Odd x))).length)
    (ho_eq : (bA_s.filter (fun x => decide (Odd x))).length +
      (bB_s.filter (fun x => decide (Odd x))).length +
      (bC_s.filter (fun x => decide (Odd x))).length =
      (bP_s.filter (fun x => decide (Odd x))).length +
      (bQ_s.filter (fun x => decide (Odd x))).length +
      (bT_s.filter (fun x => decide (Odd x))).length)
    (huA : (bA_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum + (bA.sum - bA_s.sum) ≤ Rp + Rt)
    (huB : (bB_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum + (bB.sum - bB_s.sum) ≤ Rp + Rq)
    (huC : (bC_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum + (bC.sum - bC_s.sum) ≤ Rq + Rt)
    (hR_eq : Rp + Rq + Rt =
      ((bA_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum +
       (bB_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum +
       (bC_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum +
       (h1_s - 3) / 2 + (h2_s - 3) / 2) +
      ((bA.sum - bA_s.sum) + (bB.sum - bB_s.sum) + (bC.sum - bC_s.sum) +
       (h1 - h1_s) + (h2 - h2_s))) :
    let wtP := (bP_s.map (fun x => (x - 1) / 2)).sum
    let wtQ := (bQ_s.map (fun x => (x - 1) / 2)).sum
    let wtT := (bT_s.map (fun x => (x - 1) / 2)).sum
    let dP := bP.sum - bP_s.sum
    let dQ := bQ.sum - bQ_s.sum
    let dT := bT.sum - bT_s.sum
    let W := (bA_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum +
      (bB_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum +
      (bC_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum +
      (h1_s - 3) / 2 + (h2_s - 3) / 2
    let K := (bA.sum - bA_s.sum) + (bB.sum - bB_s.sum) + (bC.sum - bC_s.sum) +
      (h1 - h1_s) + (h2 - h2_s)
    let p := (a + b) + 2 * bP_s.length + wtP + dP + Rp
    let q := (b + c) + 2 * bQ_s.length + wtQ + dQ + Rq
    let t := (c + a) + 2 * bT_s.length + wtT + dT + Rt
    let s := wtP + wtQ + wtT + W
    let r := dP + dQ + dT + K
    HasC2Theta (p + q + t + s) p q t s r h1 h2 bA bB bC bP bQ bT := by
  intro wtP wtQ wtT dP dQ dT W K p q t s r
  rcases exists_lp_lq_lt_box (wA := (bA_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum)
    (wB := (bB_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum)
    (wC := (bC_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum)
    (wh := (h1_s - 3) / 2 + (h2_s - 3) / 2) (W := W)
    (dA := bA.sum - bA_s.sum) (dB := bB.sum - bB_s.sum) (dC := bC.sum - bC_s.sum)
    (dh := (h1 - h1_s) + (h2 - h2_s)) (K := K) (Rp := Rp) (Rq := Rq) (Rt := Rt)
    (by dsimp only [W]; omega) (by dsimp only [K]; omega) hR_eq huA huB huC with
    ⟨lp, lq, lt, kp, kq, kt, hRp, hRq, hRt, hW_eq, hK_eq, hwA, hwB, hwC, hdA, hdB, hdC⟩
  have hbase := hasC2Theta_of_split ha hb hc hAlen hBlen hClen hh1_odd hh2_odd hh1_le hh2_le
    hA2 hB2 hC2 hP1 hQ1 hT1 hP_odd hQ_odd hT_odd hA_le hB_le hC_le hP_le hQ_le hT_le
    hoA hoB hoC ho_eq hwA hwB hwC (by dsimp only [W] at hW_eq; omega)
    hdA hdB hdC (by dsimp only [K] at hK_eq; omega)
  have hp_eq : (a + b) + 2 * bP_s.length + wtP + lp + dP + kp = p := by
    dsimp only [p]; clear * - hRp; omega
  have hq_eq : (b + c) + 2 * bQ_s.length + wtQ + lq + dQ + kq = q := by
    dsimp only [q]; clear * - hRq; omega
  have ht_eq : (c + a) + 2 * bT_s.length + wtT + lt + dT + kt = t := by
    dsimp only [t]; clear * - hRt; omega
  have hs_eq : wtP + wtQ + wtT + lp + lq + lt = s := by
    dsimp only [s]; clear * - hW_eq; omega
  have hr_eq : dP + dQ + dT + kp + kq + kt = r := by
    dsimp only [r]; clear * - hK_eq; omega
  have hd_eq : ((a + b) + 2 * bP_s.length + wtP + lp + dP + kp) +
      ((b + c) + 2 * bQ_s.length + wtQ + lq + dQ + kq) +
      ((c + a) + 2 * bT_s.length + wtT + lt + dT + kt) +
      (wtP + wtQ + wtT + lp + lq + lt) = p + q + t + s := by
    rw [hp_eq, hq_eq, ht_eq, hs_eq]
  exact hbase.cast_params hd_eq hp_eq hq_eq ht_eq hs_eq hr_eq rfl rfl

/-- Generic max-slack greedy packing loop into three bins `(MA, MB, MC)` with item size `u x + 1`. -/
private lemma pack3_greedy_loop {α : Type*} (u : α → ℕ) {MA MB MC n U uH : ℕ}
    (hMsum : MA + MB + MC = n + 2 * U + 2 * uH) :
    ∀ (rem A B C : List α),
      rem.length + A.length + B.length + C.length = n →
      (rem.map u).sum + (A.map u).sum + (B.map u).sum + (C.map u).sum = U →
      (∀ x ∈ rem, 2 * u x ≤ U + 2 * uH) →
      (A.map u).sum + A.length ≤ MA →
      (B.map u).sum + B.length ≤ MB →
      (C.map u).sum + C.length ≤ MC →
      ∃ A' B' C' : List α,
        (A' ++ B' ++ C').Perm (rem ++ A ++ B ++ C) ∧
        A.length ≤ A'.length ∧ B.length ≤ B'.length ∧ C.length ≤ C'.length ∧
        (A'.map u).sum + A'.length ≤ MA ∧
        (B'.map u).sum + B'.length ≤ MB ∧
        (C'.map u).sum + C'.length ≤ MC := by
  intro rem
  induction rem with
  | nil =>
    intro A B C _ _ _ hA hB hC
    exact ⟨A, B, C, by simp, le_rfl, le_rfl, le_rfl, hA, hB, hC⟩
  | cons x xs ih =>
    intro A B C hlen hsum h2u hA hB hC
    have hx2 : 2 * u x ≤ U + 2 * uH := h2u x (by simp)
    have hlen' : 1 + xs.length + A.length + B.length + C.length = n := by
      simp only [List.length_cons] at hlen; omega
    have hsum' : u x + (xs.map u).sum + (A.map u).sum + (B.map u).sum + (C.map u).sum = U := by
      simp only [List.map_cons, List.sum_cons] at hsum; omega
    have hfit : ((A.map u).sum + A.length) + (u x + 1) ≤ MA ∨
        ((B.map u).sum + B.length) + (u x + 1) ≤ MB ∨
        ((C.map u).sum + C.length) + (u x + 1) ≤ MC := by
      clear * - hMsum hlen' hsum' hx2 hA hB hC; omega
    have hxs2 : ∀ y ∈ xs, 2 * u y ≤ U + 2 * uH := fun y hy => h2u y (by simp [hy])
    rcases hfit with hfA | hfB | hfC
    · rcases ih (x :: A) B C (by simp; omega) (by simp; omega) hxs2
          (by simp; omega) hB hC with ⟨A', B', C', hP, hlA, hlB, hlC, hA', hB', hC'⟩
      refine ⟨A', B', C', hP.trans ?_, by simp at hlA; omega, hlB, hlC, hA', hB', hC'⟩
      have h1 : (xs ++ (x :: A)) ++ B ++ C = xs ++ x :: (A ++ B ++ C) := by simp [List.append_assoc]
      have h2 : (x :: xs) ++ A ++ B ++ C = x :: (xs ++ (A ++ B ++ C)) := by simp [List.append_assoc]
      rw [h1, h2]; exact List.perm_middle
    · rcases ih A (x :: B) C (by simp; omega) (by simp; omega) hxs2
          hA (by simp; omega) hC with ⟨A', B', C', hP, hlA, hlB, hlC, hA', hB', hC'⟩
      refine ⟨A', B', C', hP.trans ?_, hlA, by simp at hlB; omega, hlC, hA', hB', hC'⟩
      have h1 : xs ++ A ++ (x :: B) ++ C = (xs ++ A) ++ x :: (B ++ C) := by simp [List.append_assoc]
      have h2 : (x :: xs) ++ A ++ B ++ C = x :: ((xs ++ A) ++ (B ++ C)) := by simp [List.append_assoc]
      rw [h1, h2]; exact List.perm_middle
    · rcases ih A B (x :: C) (by simp; omega) (by simp; omega) hxs2
          hA hB (by simp; omega) with ⟨A', B', C', hP, hlA, hlB, hlC, hA', hB', hC'⟩
      refine ⟨A', B', C', hP.trans ?_, hlA, hlB, by simp at hlC; omega, hA', hB', hC'⟩
      have h1 : xs ++ A ++ B ++ (x :: C) = (xs ++ A ++ B) ++ x :: C := by simp [List.append_assoc]
      have h2 : (x :: xs) ++ A ++ B ++ C = x :: ((xs ++ A ++ B) ++ C) := by simp [List.append_assoc]
      rw [h1, h2]; exact List.perm_middle

/-- Variable-`(a, b, c)` unsorted 3-bin packing for `HasC2Theta`:
    places the maximum-weight item `a` first into `argmax(MA, MB, MC)`, pre-fills remaining
    minimum counts `(a_min, b_min, c_min)`, and runs `pack3_greedy_loop` on the rest. -/
private lemma hasC2Theta_pack3_max1 {α : Type*} [DecidableEq α] (u : α → ℕ)
    (items : List α) {uH pe qe te : ℕ}
    (hpe : 2 ≤ pe) (hqe : 2 ≤ qe) (hte : 2 ≤ te)
    (hpq : items.length + 4 ≤ pe + qe) (hpt : items.length + 4 ≤ pe + te)
    (hqt : items.length + 4 ≤ qe + te)
    (htot : pe + qe + te = 2 * items.length + 6 + (items.map u).sum + uH)
    (hmax : items = [] ∨ ∃ a ∈ items, (∀ x ∈ items, u x ≤ u a) ∧
      3 * u a + 1 ≤ items.length + 2 * (items.map u).sum + 2 * uH) :
    ∃ A B C : List α,
      (A ++ B ++ C).Perm items ∧
      items.length + 2 ≤ qe + A.length ∧
      items.length + 2 ≤ te + B.length ∧
      items.length + 2 ≤ pe + C.length ∧
      (A.map u).sum + A.length ≤ pe + te - (items.length + 4) ∧
      (B.map u).sum + B.length ≤ pe + qe - (items.length + 4) ∧
      (C.map u).sum + C.length ≤ qe + te - (items.length + 4) := by
  set n := items.length
  set U := (items.map u).sum
  set MA := pe + te - (n + 4)
  set MB := pe + qe - (n + 4)
  set MC := qe + te - (n + 4)
  have hMsum : MA + MB + MC = n + 2 * U + 2 * uH := by
    dsimp only [MA, MB, MC]; clear * - hpq hpt hqt htot; omega
  rcases hmax with hnil | ⟨a, ha_in, ha_max, ha_bound⟩
  · subst hnil
    exact ⟨[], [], [], List.Perm.refl _, by simp at *; omega, by simp at *; omega, by simp at *; omega,
      by simp, by simp, by simp⟩
  · set tail := items.erase a
    have hperm_a : (a :: tail).Perm items := (List.perm_cons_erase ha_in).symm
    have htail_len : tail.length + 1 = n := by
      have := hperm_a.length_eq; simp at this; omega
    have htail_sum : u a + (tail.map u).sum = U := by
      have := (hperm_a.map u).sum_eq; simp at this; exact this
    have htail_2u : ∀ x ∈ tail, 2 * u x ≤ U + 2 * uH := fun x hx => by
      have hx_in : x ∈ items := hperm_a.mem_iff.mp (List.mem_cons_of_mem _ hx)
      have h1 : u x ≤ u a := ha_max x hx_in
      have h2 : u x ≤ (tail.map u).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩)
      omega
    have hstep1 : ∃ A0 B0 C0 : List α,
        (A0 ++ B0 ++ C0).Perm [a] ∧
        ((n + 2 - qe) - A0.length) + ((n + 2 - te) - B0.length) + ((n + 2 - pe) - C0.length) ≤ tail.length ∧
        (A0.map u).sum + A0.length ≤ MA ∧
        (B0.map u).sum + B0.length ≤ MB ∧
        (C0.map u).sum + C0.length ≤ MC := by
      by_cases hA_top : MB ≤ MA ∧ MC ≤ MA
      · refine ⟨[a], [], [], by simp, ?_, ?_, by simp, by simp⟩
        · dsimp only [MA, MB, MC] at hA_top; simp only [List.length_cons, List.length_nil]
          clear * - hpe hqe hte hpq hpt hqt htot htail_len hA_top; omega
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil]
          clear * - hMsum ha_bound hA_top; omega
      · by_cases hB_top : MA ≤ MB ∧ MC ≤ MB
        · refine ⟨[], [a], [], by simp, ?_, by simp, ?_, by simp⟩
          · dsimp only [MA, MB, MC] at hB_top; simp only [List.length_cons, List.length_nil]
            clear * - hpe hqe hte hpq hpt hqt htot htail_len hB_top; omega
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil]
            clear * - hMsum ha_bound hB_top; omega
        · have hC_top : MA ≤ MC ∧ MB ≤ MC := by omega
          refine ⟨[], [], [a], by simp, ?_, by simp, by simp, ?_⟩
          · dsimp only [MA, MB, MC] at hC_top; simp only [List.length_cons, List.length_nil]
            clear * - hpe hqe hte hpq hpt hqt htot htail_len hC_top; omega
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil]
            clear * - hMsum ha_bound hC_top; omega
    rcases hstep1 with ⟨A0, B0, C0, hP0, hd_le, hA0, hB0, hC0⟩
    set da := (n + 2 - qe) - A0.length
    set db := (n + 2 - te) - B0.length
    set dc := (n + 2 - pe) - C0.length
    set ta := tail.take da
    set t1 := tail.drop da
    set tb := t1.take db
    set t2 := t1.drop db
    set tc := t2.take dc
    set rem := t2.drop dc
    have hsplit : ta ++ tb ++ tc ++ rem = tail := by
      simp only [ta, tb, tc, rem, t2, t1, List.append_assoc, List.take_append_drop]
    have hta_len : ta.length = da := by simp only [ta, List.length_take]; omega
    have htb_len : tb.length = db := by simp only [tb, t1, List.length_take, List.length_drop]; omega
    have htc_len : tc.length = dc := by simp only [tc, t2, t1, List.length_take, List.length_drop]; omega
    have hlen_tot : rem.length + (ta ++ A0).length + (tb ++ B0).length + (tc ++ C0).length = n := by
      have h1 := congrArg List.length hsplit
      have h2 := hP0.length_eq
      simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2 ⊢
      omega
    have hsum_tot : (rem.map u).sum + ((ta ++ A0).map u).sum + ((tb ++ B0).map u).sum +
        ((tc ++ C0).map u).sum = U := by
      have h1 := congrArg (fun L => (L.map u).sum) hsplit
      have h2 := (hP0.map u).sum_eq
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1 h2 ⊢
      omega
    have hsum_A0 : (A0.map u).sum ≤ u a := by
      have h2 := (hP0.map u).sum_eq
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
      omega
    have hsum_B0 : (B0.map u).sum ≤ u a := by
      have h2 := (hP0.map u).sum_eq
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
      omega
    have hsum_C0 : (C0.map u).sum ≤ u a := by
      have h2 := (hP0.map u).sum_eq
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
      omega
    have hta_sum : (ta.map u).sum ≤ (tail.map u).sum := by
      have h1 := congrArg (fun L => (L.map u).sum) hsplit
      simp only [List.map_append, List.sum_append] at h1; omega
    have htb_sum : (tb.map u).sum ≤ (tail.map u).sum := by
      have h1 := congrArg (fun L => (L.map u).sum) hsplit
      simp only [List.map_append, List.sum_append] at h1; omega
    have htc_sum : (tc.map u).sum ≤ (tail.map u).sum := by
      have h1 := congrArg (fun L => (L.map u).sum) hsplit
      simp only [List.map_append, List.sum_append] at h1; omega
    have hA1 : ((ta ++ A0).map u).sum + (ta ++ A0).length ≤ MA := by
      by_cases hda0 : da = 0
      · have hta_nil : ta = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hta_nil, List.nil_append]; exact hA0
      · have hlen_a : (ta ++ A0).length = n + 2 - qe := by simp only [List.length_append, hta_len]; omega
        simp only [List.map_append, List.sum_append, hlen_a]
        dsimp only [MA]; clear * - hda0 hpt htot htail_sum hsum_A0 hta_sum; omega
    have hB1 : ((tb ++ B0).map u).sum + (tb ++ B0).length ≤ MB := by
      by_cases hdb0 : db = 0
      · have htb_nil : tb = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [htb_nil, List.nil_append]; exact hB0
      · have hlen_b : (tb ++ B0).length = n + 2 - te := by simp only [List.length_append, htb_len]; omega
        simp only [List.map_append, List.sum_append, hlen_b]
        dsimp only [MB]; clear * - hdb0 hpq htot htail_sum hsum_B0 htb_sum; omega
    have hC1 : ((tc ++ C0).map u).sum + (tc ++ C0).length ≤ MC := by
      by_cases hdc0 : dc = 0
      · have htc_nil : tc = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [htc_nil, List.nil_append]; exact hC0
      · have hlen_c : (tc ++ C0).length = n + 2 - pe := by simp only [List.length_append, htc_len]; omega
        simp only [List.map_append, List.sum_append, hlen_c]
        dsimp only [MC]; clear * - hdc0 hqt htot htail_sum hsum_C0 htc_sum; omega
    have hrem_2u : ∀ x ∈ rem, 2 * u x ≤ U + 2 * uH := fun x hx =>
      htail_2u x (hsplit ▸ List.mem_append.mpr (Or.inr hx))
    rcases pack3_greedy_loop u hMsum rem (ta ++ A0) (tb ++ B0) (tc ++ C0)
        hlen_tot hsum_tot hrem_2u hA1 hB1 hC1 with
      ⟨A', B', C', hP', hlA', hlB', hlC', hA', hB', hC'⟩
    have hperm_final : (A' ++ B' ++ C').Perm items := by
      refine hP'.trans ?_
      have h1 : (rem ++ (ta ++ A0) ++ (tb ++ B0) ++ (tc ++ C0)).Perm
          ((ta ++ tb ++ tc ++ rem) ++ (A0 ++ B0 ++ C0)) := by
        apply Multiset.coe_eq_coe.mp
        simp only [← Multiset.coe_add]
        ac_rfl
      rw [hsplit] at h1
      refine h1.trans ?_
      exact ((List.Perm.append_left tail hP0).trans List.perm_append_comm).trans hperm_a
    refine ⟨A', B', C', hperm_final, ?_, ?_, ?_, hA', hB', hC'⟩
    · simp only [List.length_append, hta_len] at hlA'; omega
    · simp only [List.length_append, htb_len] at hlB'; omega
    · simp only [List.length_append, htc_len] at hlC'; omega

/-- Pure-Theta (`bP = bQ = bT = []`) builder directly from shrunk hub pairs `(h1_s, h1), (h2_s, h2)`
    and shrunk even core pairs `items : List (ℕ × ℕ)`. -/
private lemma hasC2Theta_pure_of_shrink {p q t s r h1_s h1 h2_s h2 : ℕ}
    (items : List (ℕ × ℕ))
    (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (ht2 : 2 ≤ t)
    (hpq : items.length + 4 ≤ p + q) (hpt : items.length + 4 ≤ p + t) (hqt : items.length + 4 ≤ q + t)
    (hh1_odd : Odd h1_s ∧ 3 ≤ h1_s) (hh2_odd : Odd h2_s ∧ 3 ≤ h2_s)
    (hh1_le : h1_s ≤ h1) (hh2_le : h2_s ≤ h2)
    (hitems : ∀ pr ∈ items, Even pr.1 ∧ 2 ≤ pr.1 ∧ pr.1 ≤ pr.2)
    (hs_eq : (items.map (fun pr => (pr.1 - 2) / 2)).sum + (h1_s - 3) / 2 + (h2_s - 3) / 2 = s)
    (hr_eq : (items.map (fun pr => pr.2 - pr.1)).sum + (h1 - h1_s) + (h2 - h2_s) = r)
    (hsum_f : p + q + t = 2 * items.length + 6 + s + r)
    (hmax : items = [] ∨ ∃ a ∈ items,
      (∀ x ∈ items, (x.1 - 2) / 2 + (x.2 - x.1) ≤ (a.1 - 2) / 2 + (a.2 - a.1)) ∧
      3 * ((a.1 - 2) / 2 + (a.2 - a.1)) + 1 ≤
        items.length + 2 * (items.map (fun pr => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum +
          2 * ((h1_s - 3) / 2 + (h2_s - 3) / 2 + (h1 - h1_s) + (h2 - h2_s))) :
    ∃ bA bB bC : List ℕ,
      (bA ++ bB ++ bC).Perm (items.map Prod.snd) ∧
      HasC2Theta (p + q + t + s) p q t s r h1 h2 bA bB bC [] [] [] := by
  let u : ℕ × ℕ → ℕ := fun pr => (pr.1 - 2) / 2 + (pr.2 - pr.1)
  set uH := (h1_s - 3) / 2 + (h2_s - 3) / 2 + (h1 - h1_s) + (h2 - h2_s)
  have hu_sum : ∀ L : List (ℕ × ℕ),
      (L.map u).sum = (L.map (fun pr => (pr.1 - 2) / 2)).sum + (L.map (fun pr => pr.2 - pr.1)).sum := by
    intro L; induction L with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, u, ih]; omega
  have htot_u : p + q + t = 2 * items.length + 6 + (items.map u).sum + uH := by
    rw [hu_sum]; dsimp only [uH]; omega
  rcases hasC2Theta_pack3_max1 u items hp2 hq2 ht2 hpq hpt hqt htot_u hmax with
    ⟨A, B, C, hP, hAl, hBl, hCl, hAu, hBu, hCu⟩
  set n := items.length
  set a := A.length + 1
  set b := B.length + 1
  set c := C.length + 1
  have hlen_ABC : A.length + B.length + C.length = n := by
    have := hP.length_eq; simp only [List.length_append] at this; exact this
  set Rp := p - (a + b)
  set Rq := q - (b + c)
  set Rt := t - (c + a)
  have hab_le : a + b ≤ p := by dsimp only [a, b]; omega
  have hbc_le : b + c ≤ q := by dsimp only [b, c]; omega
  have hca_le : c + a ≤ t := by dsimp only [c, a]; omega
  have hsum_A : ∀ L : List (ℕ × ℕ), (∀ pr ∈ L, Even pr.1 ∧ 2 ≤ pr.1 ∧ pr.1 ≤ pr.2) →
      ((L.map Prod.fst).map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum =
        (L.map (fun pr => (pr.1 - 2) / 2)).sum ∧
      (L.map Prod.snd).sum - (L.map Prod.fst).sum = (L.map (fun pr => pr.2 - pr.1)).sum ∧
      ((L.map Prod.fst).filter (fun x => decide (Odd x))).length = 0 ∧
      List.Forall₂ (· ≤ ·) (L.map Prod.fst) (L.map Prod.snd) := by
    intro L hL
    induction L with
    | nil => simp
    | cons pr prs ih =>
      have hpr := hL pr (by simp)
      have hno : ¬ Odd pr.1 := Nat.not_odd_iff_even.mpr hpr.1
      have hdec : decide (Odd pr.1) = false := decide_eq_false hno
      rcases ih (fun q hq => hL q (by simp [hq])) with ⟨h1, h2, h3, h4⟩
      have hsle : (prs.map Prod.fst).sum ≤ (prs.map Prod.snd).sum := forall₂_le_sum_le h4
      refine ⟨?_, ?_, ?_, List.Forall₂.cons hpr.2.2 h4⟩
      · simp only [List.map_cons, List.sum_cons, if_neg hno, h1]
      · simp only [List.map_cons, List.sum_cons]; omega
      · simp only [List.map_cons, List.filter_cons, hdec, Bool.false_eq_true, ↓reduceIte, h3]
  have hA_in : ∀ pr ∈ A, Even pr.1 ∧ 2 ≤ pr.1 ∧ pr.1 ≤ pr.2 := fun pr hpr =>
    hitems pr (hP.mem_iff.mp (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hpr)))))
  have hB_in : ∀ pr ∈ B, Even pr.1 ∧ 2 ≤ pr.1 ∧ pr.1 ≤ pr.2 := fun pr hpr =>
    hitems pr (hP.mem_iff.mp (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hpr)))))
  have hC_in : ∀ pr ∈ C, Even pr.1 ∧ 2 ≤ pr.1 ∧ pr.1 ≤ pr.2 := fun pr hpr =>
    hitems pr (hP.mem_iff.mp (List.mem_append.mpr (Or.inr hpr)))
  rcases hsum_A A hA_in with ⟨hAw, hAd, hAo, hAle⟩
  rcases hsum_A B hB_in with ⟨hBw, hBd, hBo, hBle⟩
  rcases hsum_A C hC_in with ⟨hCw, hCd, hCo, hCle⟩
  have hW_eq : (A.map (fun pr => (pr.1 - 2) / 2)).sum + (B.map (fun pr => (pr.1 - 2) / 2)).sum +
      (C.map (fun pr => (pr.1 - 2) / 2)).sum + (h1_s - 3) / 2 + (h2_s - 3) / 2 = s := by
    have hp := (hP.map (fun pr => (pr.1 - 2) / 2)).sum_eq
    simp only [List.map_append, List.sum_append] at hp; omega
  have hK_eq : (A.map (fun pr => pr.2 - pr.1)).sum + (B.map (fun pr => pr.2 - pr.1)).sum +
      (C.map (fun pr => pr.2 - pr.1)).sum + (h1 - h1_s) + (h2 - h2_s) = r := by
    have hp := (hP.map (fun pr => pr.2 - pr.1)).sum_eq
    simp only [List.map_append, List.sum_append] at hp; omega
  have hR_sum : Rp + Rq + Rt = s + r := by
    dsimp only [Rp, Rq, Rt, a, b, c]; clear * - hab_le hbc_le hca_le hlen_ABC hsum_f; omega
  have htheta := hasC2Theta_of_box (a := a) (b := b) (c := c) (Rp := Rp) (Rq := Rq) (Rt := Rt)
    (bA_s := A.map Prod.fst) (bA := A.map Prod.snd)
    (bB_s := B.map Prod.fst) (bB := B.map Prod.snd)
    (bC_s := C.map Prod.fst) (bC := C.map Prod.snd)
    (bP_s := []) (bP := []) (bQ_s := []) (bQ := []) (bT_s := []) (bT := [])
    (by omega) (by omega) (by omega)
    (by simp [a]) (by simp [b]) (by simp [c])
    hh1_odd hh2_odd hh1_le hh2_le
    (fun x hx => by rcases List.mem_map.mp hx with ⟨pr, hpr, rfl⟩; exact (hA_in pr hpr).2.1)
    (fun x hx => by rcases List.mem_map.mp hx with ⟨pr, hpr, rfl⟩; exact (hB_in pr hpr).2.1)
    (fun x hx => by rcases List.mem_map.mp hx with ⟨pr, hpr, rfl⟩; exact (hC_in pr hpr).2.1)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    hAle hBle hCle List.Forall₂.nil List.Forall₂.nil List.Forall₂.nil
    (by simp [hAo]) (by simp [hBo]) (by simp [hCo]) (by simp [hAo, hBo, hCo])
    (by rw [hAw, hAd, ← hu_sum]; dsimp only [Rp, Rt, a, b, c]; clear * - hab_le hca_le hlen_ABC hpt hAu; omega)
    (by rw [hBw, hBd, ← hu_sum]; dsimp only [Rp, Rq, a, b, c]; clear * - hab_le hbc_le hlen_ABC hpq hBu; omega)
    (by rw [hCw, hCd, ← hu_sum]; dsimp only [Rq, Rt, a, b, c]; clear * - hbc_le hca_le hlen_ABC hqt hCu; omega)
    (by rw [hAw, hBw, hCw, hAd, hBd, hCd, hW_eq, hK_eq]; exact hR_sum)
  have hperm_snd : (A.map Prod.snd ++ B.map Prod.snd ++ C.map Prod.snd).Perm (items.map Prod.snd) := by
    simpa only [List.map_append] using hP.map Prod.snd
  refine ⟨A.map Prod.snd, B.map Prod.snd, C.map Prod.snd, hperm_snd, ?_⟩
  have hp_eq : a + b + 2 * 0 + 0 + 0 + Rp = p := by dsimp only [Rp]; omega
  have hq_eq : b + c + 2 * 0 + 0 + 0 + Rq = q := by dsimp only [Rq]; omega
  have ht_eq : c + a + 2 * 0 + 0 + 0 + Rt = t := by dsimp only [Rt]; omega
  have hs_eq' : 0 + 0 + 0 +
      (((A.map Prod.fst).map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum +
       ((B.map Prod.fst).map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum +
       ((C.map Prod.fst).map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum +
       (h1_s - 3) / 2 + (h2_s - 3) / 2) = s := by rw [hAw, hBw, hCw]; omega
  have hr_eq' : 0 + 0 + 0 +
      (((A.map Prod.snd).sum - (A.map Prod.fst).sum) +
       ((B.map Prod.snd).sum - (B.map Prod.fst).sum) +
       ((C.map Prod.snd).sum - (C.map Prod.fst).sum) +
       (h1 - h1_s) + (h2 - h2_s)) = r := by rw [hAd, hBd, hCd]; omega
  simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.sub_self] at htheta
  exact htheta.cast_params
    (congr (congrArg (· + ·) (congr (congrArg (· + ·) (congr (congrArg (· + ·) hp_eq) hq_eq)) ht_eq)) hs_eq')
    hp_eq hq_eq ht_eq hs_eq' hr_eq' rfl rfl

/-- Helper: every nonempty list `items : List α` has a maximum element under `u : α → ℕ`. -/
private lemma list_exists_max_by {α : Type*} (u : α → ℕ) :
    ∀ L : List α, L ≠ [] → ∃ a ∈ L, ∀ x ∈ L, u x ≤ u a := by
  intro L
  induction L with
  | nil => intro h; exact (h rfl).elim
  | cons x xs ih =>
    intro _
    by_cases hxs : xs = []
    · subst hxs; exact ⟨x, by simp, fun y hy => by simp at hy; subst hy; exact le_rfl⟩
    · rcases ih hxs with ⟨a, ha, hmax⟩
      by_cases hle : u x ≤ u a
      · exact ⟨a, by simp [ha], fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hm
          · exact hle
          · exact hmax y hm⟩
      · exact ⟨x, by simp, fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hm
          · exact le_rfl
          · have := hmax y hm; omega⟩

/-- Shrink a list of pairs `(x_0, x)` (`Even x_0`, `2 ≤ x_0 ≤ x`) further by an even total amount `rem`
    (dropping `x_0` in steps of `2`, keeping `x` unchanged). -/
private lemma list_shrink_even_pairs :
    ∀ (P0 : List (ℕ × ℕ)) (rem : ℕ),
      (∀ pr ∈ P0, Even pr.1 ∧ 2 ≤ pr.1 ∧ pr.1 ≤ pr.2) →
      Even rem → rem ≤ (P0.map Prod.fst).sum - 2 * P0.length →
      ∃ P : List (ℕ × ℕ),
        P.map Prod.snd = P0.map Prod.snd ∧
        (∀ pr ∈ P, Even pr.1 ∧ 2 ≤ pr.1 ∧ pr.1 ≤ pr.2) ∧
        (∀ pr ∈ P, ∃ pr0 ∈ P0, pr.2 = pr0.2 ∧ pr.1 ≤ pr0.1) ∧
        (P.map (fun pr => pr.2 - pr.1)).sum = (P0.map (fun pr => pr.2 - pr.1)).sum + rem := by
  intro P0
  induction P0 with
  | nil =>
    intro rem _ _ hle
    exact ⟨[], rfl, by simp, by simp, by simp at hle ⊢; omega⟩
  | cons pr prs ih =>
    intro rem hP0 hev hle
    have hpr := hP0 pr (by simp)
    have hprs : ∀ q ∈ prs, Even q.1 ∧ 2 ≤ q.1 ∧ q.1 ≤ q.2 := fun q hq => hP0 q (by simp [hq])
    have hprs_ge : 2 * prs.length ≤ (prs.map Prod.fst).sum := by
      have h1 := list_length_mul_le_sum (L := prs.map Prod.fst) (a := 2) (fun y hy => by
        rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩; exact (hprs q hq).2.1)
      rw [List.length_map, Nat.mul_comm] at h1; exact h1
    let d := min rem (pr.1 - 2)
    have hd_ev : Even d := by
      dsimp only [d]; rcases hev with ⟨a, ha⟩; rcases hpr.1 with ⟨b, hb⟩
      by_cases h : rem ≤ pr.1 - 2
      · rw [min_eq_left h]; exact ⟨a, ha⟩
      · rw [min_eq_right (by omega)]; exact ⟨b - 1, by omega⟩
    have hrem'_ev : Even (rem - d) := by
      rcases hev with ⟨a, ha⟩; rcases hd_ev with ⟨c, hc⟩; exact ⟨a - c, by omega⟩
    have hrem'_le : rem - d ≤ (prs.map Prod.fst).sum - 2 * prs.length := by
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hle; dsimp only [d]; omega
    rcases ih (rem - d) hprs hrem'_ev hrem'_le with ⟨Ps, hPs_snd, hPs_ok, hPs_from, hPs_drop⟩
    refine ⟨(pr.1 - d, pr.2) :: Ps, by simp [hPs_snd], ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hm
      · refine ⟨?_, by dsimp only [d]; omega, by omega⟩
        rcases hpr.1 with ⟨b, hb⟩; rcases hd_ev with ⟨c, hc⟩; exact ⟨b - c, by omega⟩
      · exact hPs_ok q hm
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hm
      · exact ⟨pr, by simp, rfl, by omega⟩
      · rcases hPs_from q hm with ⟨q0, hq0, heq2, hle1⟩
        exact ⟨q0, by simp [hq0], heq2, hle1⟩
    · simp only [List.map_cons, List.sum_cons, hPs_drop]; dsimp only [d]; omega

/-- Helper: given shrunk hubs `(h1_s, h1), (h2_s, h2)` and shrunk core `items`,
    compute the exact `s` and `r` identities from `h1 + h2 + items.snd.sum = d` and `2*(n+2+s)+r+2 = d`. -/
private lemma pure_theta_realize_of_pairs {d p q t s r h1_s h1 h2_s h2 : ℕ}
    {c : Multiset ℕ} (items : List (ℕ × ℕ))
    (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (ht2 : 2 ≤ t)
    (hpq : items.length + 4 ≤ p + q) (hpt : items.length + 4 ≤ p + t) (hqt : items.length + 4 ≤ q + t)
    (hh1_odd : Odd h1_s ∧ 3 ≤ h1_s) (hh2_odd : Odd h2_s ∧ 3 ≤ h2_s)
    (hh1_le : h1_s ≤ h1) (hh2_le : h2_s ≤ h2)
    (hitems : ∀ pr ∈ items, Even pr.1 ∧ 2 ≤ pr.1 ∧ pr.1 ≤ pr.2)
    (hperm_c : h1 ::ₘ h2 ::ₘ ((items.map Prod.snd : List ℕ) : Multiset ℕ) = c)
    (hd_eq : p + q + t + s = d) (hsum : c.sum = d)
    (hcard_d : 2 * (items.length + 2 + s) + r + 2 = d)
    (hr_eq : (items.map (fun pr => pr.2 - pr.1)).sum + (h1 - h1_s) + (h2 - h2_s) = r)
    (hmax : items = [] ∨ ∃ a ∈ items,
      (∀ x ∈ items, (x.1 - 2) / 2 + (x.2 - x.1) ≤ (a.1 - 2) / 2 + (a.2 - a.1)) ∧
      3 * ((a.1 - 2) / 2 + (a.2 - a.1)) + 1 ≤
        items.length + 2 * (items.map (fun pr => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum +
          2 * ((h1_s - 3) / 2 + (h2_s - 3) / 2 + (h1 - h1_s) + (h2 - h2_s))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate ((d - r) / 2) 2 + Multiset.replicate r 1 ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
  have hsum_items : (items.map Prod.fst).sum =
      2 * items.length + 2 * (items.map (fun pr => (pr.1 - 2) / 2)).sum := by
    suffices ∀ L : List (ℕ × ℕ), (∀ pr ∈ L, Even pr.1 ∧ 2 ≤ pr.1) →
        (L.map Prod.fst).sum = 2 * L.length + 2 * (L.map (fun pr => (pr.1 - 2) / 2)).sum from
      this items (fun pr hpr => ⟨(hitems pr hpr).1, (hitems pr hpr).2.1⟩)
    intro L
    induction L with
    | nil => intro _; simp
    | cons pr prs ih =>
      intro hL
      have h1 := hL pr (by simp)
      have h2 := ih (fun q hq => hL q (by simp [hq]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rcases h1.1 with ⟨k, hk⟩; omega
  have hsum_diff : (items.map Prod.snd).sum =
      (items.map Prod.fst).sum + (items.map (fun pr => pr.2 - pr.1)).sum := by
    suffices ∀ L : List (ℕ × ℕ), (∀ pr ∈ L, pr.1 ≤ pr.2) →
        (L.map Prod.snd).sum = (L.map Prod.fst).sum + (L.map (fun pr => pr.2 - pr.1)).sum from
      this items (fun pr hpr => (hitems pr hpr).2.2)
    intro L
    induction L with
    | nil => intro _; simp
    | cons pr prs ih =>
      intro hL
      have h1 := hL pr (by simp)
      have h2 := ih (fun q hq => hL q (by simp [hq]))
      simp only [List.map_cons, List.sum_cons]; omega
  have hc_sum : h1 + h2 + (items.map Prod.snd).sum = d := by
    rw [← hsum, ← hperm_c]; simp [add_assoc]
  have hs_eq : (items.map (fun pr => (pr.1 - 2) / 2)).sum + (h1_s - 3) / 2 + (h2_s - 3) / 2 = s := by
    rcases hh1_odd.1 with ⟨k1, hk1⟩; rcases hh2_odd.1 with ⟨k2, hk2⟩; omega
  have hsum_f : p + q + t = 2 * items.length + 6 + s + r := by omega
  rcases hasC2Theta_pure_of_shrink items hp2 hq2 ht2 hpq hpt hqt hh1_odd hh2_odd hh1_le hh2_le
      hitems hs_eq hr_eq hsum_f hmax with ⟨bA, bB, bC, hP, hTh⟩
  have hTh' := hTh.cast_params hd_eq rfl rfl rfl rfl rfl rfl rfl
  have hc_eq : h1 ::ₘ h2 ::ₘ ((bA ++ bB ++ bC ++ [] ++ [] ++ [] : List ℕ) : Multiset ℕ) = c := by
    rw [← hperm_c]; congr 1; congr 1
    simpa only [List.append_nil] using Multiset.coe_eq_coe.mpr hP
  exact hTh'.toRealizable_swap rfl hc_eq

/-- Hub-first + core-second even drop builder from initial parity-adjusted hubs `(h1_0, h1), (h2_0, h2)`
    and initial even core pairs `P0`. -/
private lemma pure_theta_apply_rem {h1_0 h1 h2_0 h2 rem : ℕ} {P0 : List (ℕ × ℕ)}
    (hh1_odd : Odd h1_0 ∧ 3 ≤ h1_0) (hh2_odd : Odd h2_0 ∧ 3 ≤ h2_0)
    (hh1_le : h1_0 ≤ h1) (hh2_le : h2_0 ≤ h2)
    (hP0 : ∀ pr ∈ P0, Even pr.1 ∧ 2 ≤ pr.1 ∧ pr.1 ≤ pr.2)
    (hrem_ev : Even rem)
    (hrem_le : rem ≤ (h1_0 - 3) + (h2_0 - 3) + ((P0.map Prod.fst).sum - 2 * P0.length)) :
    ∃ (h1_s h2_s : ℕ) (P : List (ℕ × ℕ)),
      Odd h1_s ∧ 3 ≤ h1_s ∧ h1_s ≤ h1_0 ∧
      Odd h2_s ∧ 3 ≤ h2_s ∧ h2_s ≤ h2_0 ∧
      P.map Prod.snd = P0.map Prod.snd ∧
      (∀ pr ∈ P, Even pr.1 ∧ 2 ≤ pr.1 ∧ pr.1 ≤ pr.2) ∧
      (∀ pr ∈ P, ∃ pr0 ∈ P0, pr.2 = pr0.2 ∧ pr.1 ≤ pr0.1) ∧
      (P.map (fun pr => pr.2 - pr.1)).sum + (h1 - h1_s) + (h2 - h2_s) =
        (P0.map (fun pr => pr.2 - pr.1)).sum + (h1 - h1_0) + (h2 - h2_0) + rem := by
  let d1 := min rem (h1_0 - 3)
  have hd1_ev : Even d1 := by
    dsimp only [d1]; rcases hrem_ev with ⟨a, ha⟩; rcases hh1_odd.1 with ⟨b, hb⟩
    by_cases h : rem ≤ h1_0 - 3
    · rw [min_eq_left h]; exact ⟨a, ha⟩
    · rw [min_eq_right (by omega)]; exact ⟨b - 1, by omega⟩
  let rem1 := rem - d1
  have hrem1_ev : Even rem1 := by
    rcases hrem_ev with ⟨a, ha⟩; rcases hd1_ev with ⟨c, hc⟩; exact ⟨a - c, by omega⟩
  let d2 := min rem1 (h2_0 - 3)
  have hd2_ev : Even d2 := by
    dsimp only [d2]; rcases hrem1_ev with ⟨a, ha⟩; rcases hh2_odd.1 with ⟨b, hb⟩
    by_cases h : rem1 ≤ h2_0 - 3
    · rw [min_eq_left h]; exact ⟨a, ha⟩
    · rw [min_eq_right (by omega)]; exact ⟨b - 1, by omega⟩
  let rem2 := rem1 - d2
  have hrem2_ev : Even rem2 := by
    rcases hrem1_ev with ⟨a, ha⟩; rcases hd2_ev with ⟨c, hc⟩; exact ⟨a - c, by omega⟩
  have hrem2_le : rem2 ≤ (P0.map Prod.fst).sum - 2 * P0.length := by
    dsimp only [rem2, d2, rem1, d1]; omega
  rcases list_shrink_even_pairs P0 rem2 hP0 hrem2_ev hrem2_le with ⟨P, hPsnd, hPok, hPfrom, hPdrop⟩
  refine ⟨h1_0 - d1, h2_0 - d2, P, ?_, by dsimp only [d1]; omega, by omega,
    ?_, by dsimp only [d2]; omega, by omega, hPsnd, hPok, hPfrom, ?_⟩
  · rcases hh1_odd.1 with ⟨b, hb⟩; rcases hd1_ev with ⟨c, hc⟩
    exact ⟨b - c, by dsimp only [d1] at *; omega⟩
  · rcases hh2_odd.1 with ⟨b, hb⟩; rcases hd2_ev with ⟨c, hc⟩
    exact ⟨b - c, by dsimp only [d2] at *; omega⟩
  · dsimp only [rem2, rem1, d2, d1] at hPdrop ⊢; omega

/-- Helper: universal `2 * u_a ≤ 2 * uH` check for `hasC2Theta_pack3_max1` when
    either `a.2 ≤ h1 ∧ a.2 ≤ h2`, OR `Even h1 ∧ a.2 ≤ h1`, OR `a.2 ≤ 3`. -/
private lemma pure_theta_u_bound {h1_s h1 h2_s h2 : ℕ} {items : List (ℕ × ℕ)} {a : ℕ × ℕ}
    (ha_in : a ∈ items) (ha_ok : Even a.1 ∧ 2 ≤ a.1 ∧ a.1 ≤ a.2)
    (hh1_odd : Odd h1_s ∧ 3 ≤ h1_s) (hh2_odd : Odd h2_s ∧ 3 ≤ h2_s)
    (hh1_le : h1_s ≤ h1) (hh2_le : h2_s ≤ h2)
    (hge4_sum : 4 ≤ items.length + 2 * ((items.map (fun pr => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum +
      ((h1_s - 3) / 2 + (h2_s - 3) / 2 + (h1 - h1_s) + (h2 - h2_s))))
    (hdom : (a.2 ≤ h1 ∧ a.2 ≤ h2) ∨ (Even h1 ∧ a.2 ≤ h1) ∨ (Even h2 ∧ a.2 ≤ h2)) :
    3 * ((a.1 - 2) / 2 + (a.2 - a.1)) + 1 ≤
      items.length + 2 * (items.map (fun pr => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum +
        2 * ((h1_s - 3) / 2 + (h2_s - 3) / 2 + (h1 - h1_s) + (h2 - h2_s)) := by
  set ua := (a.1 - 2) / 2 + (a.2 - a.1)
  set U := (items.map (fun pr => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum
  set uH := (h1_s - 3) / 2 + (h2_s - 3) / 2 + (h1 - h1_s) + (h2 - h2_s)
  have hua_le_U : ua ≤ U := List.le_sum_of_mem (List.mem_map.mpr ⟨a, ha_in, rfl⟩)
  have hua_le_sub2 : ua ≤ a.2 - 2 := by dsimp only [ua]; rcases ha_ok.1 with ⟨k, hk⟩; omega
  have h1_2u : h1 - 3 ≤ 2 * ((h1_s - 3) / 2 + (h1 - h1_s)) := by
    rcases hh1_odd.1 with ⟨k, hk⟩; omega
  have h2_2u : h2 - 3 ≤ 2 * ((h2_s - 3) / 2 + (h2 - h2_s)) := by
    rcases hh2_odd.1 with ⟨k, hk⟩; omega
  have h1_ev : Even h1 → h1 - 2 ≤ 2 * ((h1_s - 3) / 2 + (h1 - h1_s)) := fun hev => by
    rcases hh1_odd.1 with ⟨k, hk⟩; rcases hev with ⟨m, hm⟩; omega
  have h2_ev : Even h2 → h2 - 2 ≤ 2 * ((h2_s - 3) / 2 + (h2 - h2_s)) := fun hev => by
    rcases hh2_odd.1 with ⟨k, hk⟩; rcases hev with ⟨m, hm⟩; omega
  have hn1 : 1 ≤ items.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem ha_in)
  by_cases ha3 : a.2 ≤ 3
  · have hua1 : ua ≤ 1 := by omega
    omega
  · have ha4 : 4 ≤ a.2 := by omega
    rcases hdom with ⟨h1l, h2l⟩ | ⟨he1, h1l⟩ | ⟨he2, h2l⟩
    · have : ua ≤ 2 * uH := by dsimp only [uH]; omega
      omega
    · have := h1_ev he1
      have : ua ≤ 2 * uH := by dsimp only [uH]; omega
      omega
    · have := h2_ev he2
      have : ua ≤ 2 * uH := by dsimp only [uH]; omega
      omega

/-- Shared driver for `realizable_h1_b_le2_pure_theta` when hubs `(h1, h2)` dominate every `pr ∈ P0`. -/
private lemma pure_theta_run_dom {d p q t s b1 h1 h2 h1_0 h2_0 : ℕ} {c : Multiset ℕ}
    (P0 : List (ℕ × ℕ))
    (hp2 : 2 ≤ p) (hpq_le : p ≤ q) (hqt_le : q ≤ t)
    (hc_card_ge3 : 3 ≤ c.card)
    (hge4_tot : 4 ≤ (c.card - 2) + 2 * (s + b1))
    (hd_eq : p + q + t + s = d) (hsum : c.sum = d)
    (hcard_d : 2 * (c.card + s) + b1 + 2 = d)
    (hpq_big : c.card + 2 ≤ p + q)
    (hh1 : Odd h1_0 ∧ 3 ≤ h1_0 ∧ h1_0 ≤ h1)
    (hh2 : Odd h2_0 ∧ 3 ≤ h2_0 ∧ h2_0 ≤ h2)
    (hP0 : ∀ pr ∈ P0, Even pr.1 ∧ 2 ≤ pr.1 ∧ pr.1 ≤ pr.2)
    (hperm_c : h1 ::ₘ h2 ::ₘ ((P0.map Prod.snd : List ℕ) : Multiset ℕ) = c)
    (hd0_le : (P0.map (fun pr => pr.2 - pr.1)).sum + (h1 - h1_0) + (h2 - h2_0) ≤ b1)
    (hrem_ev : Even (b1 - ((P0.map (fun pr => pr.2 - pr.1)).sum + (h1 - h1_0) + (h2 - h2_0))))
    (hdom_all : ∀ pr ∈ P0, (pr.2 ≤ h1 ∧ pr.2 ≤ h2) ∨ (Even h1 ∧ pr.2 ≤ h1) ∨ (Even h2 ∧ pr.2 ≤ h2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
  have hP0_len : P0.length = c.card - 2 := by
    have := congrArg Multiset.card hperm_c
    simp only [Multiset.card_cons, Multiset.coe_card, List.length_map] at this; omega
  have hsum_P0_snd : (P0.map Prod.snd).sum =
      (P0.map Prod.fst).sum + (P0.map (fun pr => pr.2 - pr.1)).sum := by
    suffices ∀ M : List (ℕ × ℕ), (∀ pr ∈ M, pr.1 ≤ pr.2) →
        (M.map Prod.snd).sum = (M.map Prod.fst).sum + (M.map (fun pr => pr.2 - pr.1)).sum from
      this P0 (fun pr hpr => (hP0 pr hpr).2.2)
    intro M; induction M with
    | nil => intro _; simp
    | cons pr prs ih =>
      intro hM; have h1 := hM pr (by simp); have h2 := ih (fun q hq => hM q (by simp [hq]))
      simp only [List.map_cons, List.sum_cons]; omega
  have hc_sum_eq : h1 + h2 + (P0.map Prod.snd).sum = d := by
    rw [← hsum, ← hperm_c]; simp [add_assoc]
  have hP0_ge : 2 * P0.length ≤ (P0.map Prod.fst).sum := by
    have h1 := list_length_mul_le_sum (L := P0.map Prod.fst) (a := 2) (fun y hy => by
      rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩; exact (hP0 q hq).2.1)
    rw [List.length_map, Nat.mul_comm] at h1; exact h1
  set rem := b1 - ((P0.map (fun pr => pr.2 - pr.1)).sum + (h1 - h1_0) + (h2 - h2_0))
  have hrem_le : rem ≤ (h1_0 - 3) + (h2_0 - 3) + ((P0.map Prod.fst).sum - 2 * P0.length) := by
    dsimp only [rem]; omega
  rcases pure_theta_apply_rem ⟨hh1.1, hh1.2.1⟩ ⟨hh2.1, hh2.2.1⟩ hh1.2.2 hh2.2.2 hP0 hrem_ev hrem_le with
    ⟨h1_s, h2_s, P, ho1, h31, hle1, ho2, h32, hle2, hPsnd, hPok, hPfrom, hPdrop⟩
  have hP_len : P.length = c.card - 2 := by
    have := congrArg List.length hPsnd; simp only [List.length_map] at this; omega
  have hperm_P : h1 ::ₘ h2 ::ₘ ((P.map Prod.snd : List ℕ) : Multiset ℕ) = c := by
    rw [hPsnd]; exact hperm_c
  have hr_eq : (P.map (fun pr => pr.2 - pr.1)).sum + (h1 - h1_s) + (h2 - h2_s) = b1 := by
    dsimp only [rem] at hPdrop; omega
  have hsum_P_fst : (P.map Prod.fst).sum =
      2 * P.length + 2 * (P.map (fun pr => (pr.1 - 2) / 2)).sum := by
    suffices ∀ M : List (ℕ × ℕ), (∀ pr ∈ M, Even pr.1 ∧ 2 ≤ pr.1) →
        (M.map Prod.fst).sum = 2 * M.length + 2 * (M.map (fun pr => (pr.1 - 2) / 2)).sum from
      this P (fun pr hpr => ⟨(hPok pr hpr).1, (hPok pr hpr).2.1⟩)
    intro M; induction M with
    | nil => intro _; simp
    | cons pr prs ih =>
      intro hM; have h1 := hM pr (by simp); have h2 := ih (fun q hq => hM q (by simp [hq]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rcases h1.1 with ⟨k, hk⟩; omega
  have hsum_P_snd : (P.map Prod.snd).sum =
      (P.map Prod.fst).sum + (P.map (fun pr => pr.2 - pr.1)).sum := by
    suffices ∀ M : List (ℕ × ℕ), (∀ pr ∈ M, pr.1 ≤ pr.2) →
        (M.map Prod.snd).sum = (M.map Prod.fst).sum + (M.map (fun pr => pr.2 - pr.1)).sum from
      this P (fun pr hpr => (hPok pr hpr).2.2)
    intro M; induction M with
    | nil => intro _; simp
    | cons pr prs ih =>
      intro hM; have h1 := hM pr (by simp); have h2 := ih (fun q hq => hM q (by simp [hq]))
      simp only [List.map_cons, List.sum_cons]; omega
  have hsum_P_c : h1 + h2 + (P.map Prod.snd).sum = d := by rw [hPsnd]; exact hc_sum_eq
  have hs_eq_P : (P.map (fun pr => (pr.1 - 2) / 2)).sum + (h1_s - 3) / 2 + (h2_s - 3) / 2 = s := by
    rcases ho1 with ⟨k1, hk1⟩; rcases ho2 with ⟨k2, hk2⟩; omega
  have hu_tot : (P.map (fun pr => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum +
      ((h1_s - 3) / 2 + (h2_s - 3) / 2 + (h1 - h1_s) + (h2 - h2_s)) = s + b1 := by
    have hu_s : ∀ M : List (ℕ × ℕ),
        (M.map (fun pr => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum =
          (M.map (fun pr => (pr.1 - 2) / 2)).sum + (M.map (fun pr => pr.2 - pr.1)).sum := by
      intro M; induction M with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    rw [hu_s]; omega
  have hmax : P = [] ∨ ∃ a ∈ P,
      (∀ x ∈ P, (x.1 - 2) / 2 + (x.2 - x.1) ≤ (a.1 - 2) / 2 + (a.2 - a.1)) ∧
      3 * ((a.1 - 2) / 2 + (a.2 - a.1)) + 1 ≤
        P.length + 2 * (P.map (fun pr => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum +
          2 * ((h1_s - 3) / 2 + (h2_s - 3) / 2 + (h1 - h1_s) + (h2 - h2_s)) := by
    by_cases hPnil : P = []
    · exact Or.inl hPnil
    · right
      rcases list_exists_max_by (fun pr : ℕ × ℕ => (pr.1 - 2) / 2 + (pr.2 - pr.1)) P hPnil with
        ⟨a, ha_in, ha_max⟩
      rcases hPfrom a ha_in with ⟨a0, ha0_in, ha_eq2, _⟩
      have hdom_a : (a.2 ≤ h1 ∧ a.2 ≤ h2) ∨ (Even h1 ∧ a.2 ≤ h1) ∨ (Even h2 ∧ a.2 ≤ h2) := by
        rw [ha_eq2]; exact hdom_all a0 ha0_in
      refine ⟨a, ha_in, ha_max, pure_theta_u_bound ha_in (hPok a ha_in) ⟨ho1, h31⟩ ⟨ho2, h32⟩
        (hle1.trans hh1.2.2) (hle2.trans hh2.2.2) (by rw [hu_tot, hP_len]; exact hge4_tot) hdom_a⟩
  exact pure_theta_realize_of_pairs P hp2 (by omega) (by omega)
    (by omega) (by omega) (by omega) ⟨ho1, h31⟩ ⟨ho2, h32⟩
    (hle1.trans hh1.2.2) (hle2.trans hh2.2.2) hPok hperm_P hd_eq hsum
    (by omega) hr_eq hmax

/-- Branch `4 ≤ b1 + 2 - O.length` (`k_cap ≥ 2`): take the two largest elements of sorted `L` as hubs. -/
private lemma pure_theta_cap2 {d p q t s b1 : ℕ} {c : Multiset ℕ} {L : List ℕ}
    (hp2 : 2 ≤ p) (hpq_le : p ≤ q) (hqt_le : q ≤ t)
    (hL_perm : (L : Multiset ℕ) = c) (hL_sort : L.Pairwise (· ≤ ·))
    (hL2 : ∀ x ∈ L, 2 ≤ x)
    (hc_card_ge3 : 3 ≤ c.card) (hge4_tot : 4 ≤ (c.card - 2) + 2 * (s + b1))
    (hge3_2 : 2 ≤ (c.filter (3 ≤ ·)).card)
    (hd_eq : p + q + t + s = d) (hsum : c.sum = d) (hcard_d : 2 * (c.card + s) + b1 + 2 = d)
    (hpq_big : c.card + 2 ≤ p + q)
    (hO_par : Even (b1 + 2 - (L.filter (fun x => decide (Odd x))).length))
    (hcap2 : 4 ≤ b1 + 2 - (L.filter (fun x => decide (Odd x))).length) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
  have hL_len : L.length = c.card := by rw [← hL_perm, Multiset.coe_card]
  set O := L.filter (fun x => decide (Odd x))
  set pref := L.take (L.length - 2)
  set suf := L.drop (L.length - 2)
  have hsuf_len : suf.length = 2 := by simp only [suf, List.length_drop]; omega
  cases hsuf_eq : suf with
  | nil => rw [hsuf_eq] at hsuf_len; simp at hsuf_len
  | cons h1 t1 =>
    cases t1 with
    | nil => rw [hsuf_eq] at hsuf_len; simp at hsuf_len
    | cons h2 t2 =>
      cases t2 with
      | cons _ _ => rw [hsuf_eq] at hsuf_len; simp at hsuf_len
      | nil =>
        have hL_eq : pref ++ [h1, h2] = L := by rw [← hsuf_eq]; exact List.take_append_drop _ _
        have hpw : (pref ++ [h1, h2]).Pairwise (· ≤ ·) := hL_eq.symm ▸ hL_sort
        have hdom_pref : ∀ x ∈ pref, x ≤ h1 ∧ x ≤ h2 := fun x hx =>
          ⟨(List.pairwise_append.mp hpw).2.2 x hx h1 (by simp),
           (List.pairwise_append.mp hpw).2.2 x hx h2 (by simp)⟩
        have h12 : h1 ≤ h2 := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 h2 (by simp)
        have hh1_ge3 : 3 ≤ h1 := by
          by_contra hlt
          have hall_pref : ∀ x ∈ pref, x ≤ 2 := fun x hx => (hdom_pref x hx).1.trans (by omega)
          have hflt : (L.filter (fun x => decide (3 ≤ x))).length ≤ 1 := by
            rw [← hL_eq, List.filter_append, List.length_append]
            have hp0 : pref.filter (fun x => decide (3 ≤ x)) = [] :=
              List.filter_eq_nil_iff.mpr fun x hx => by
                have := hall_pref x hx; simp only [decide_eq_true_eq]; omega
            rw [hp0, List.length_nil, zero_add]
            simp only [List.filter_cons, List.filter_nil, decide_eq_false (by omega : ¬ 3 ≤ h1),
              Bool.false_eq_true, ↓reduceIte]
            split <;> simp
          have h3eq : (c.filter (3 ≤ ·)).card = (L.filter (fun x => decide (3 ≤ x))).length := by
            rw [← hL_perm, Multiset.filter_coe, Multiset.coe_card]
          omega
        have hh2_ge3 : 3 ≤ h2 := by omega
        let h1_0 := if Even h1 then h1 - 1 else h1
        let h2_0 := if Even h2 then h2 - 1 else h2
        let P0 := pref.map (fun x => (if Odd x then x - 1 else x, x))
        have hP0_snd : P0.map Prod.snd = pref := by simp [P0, Function.comp_def]
        have hP0_ok : ∀ pr ∈ P0, Even pr.1 ∧ 2 ≤ pr.1 ∧ pr.1 ≤ pr.2 := by
          intro pr hpr; rcases List.mem_map.mp hpr with ⟨x, hx, rfl⟩
          have hx2 : 2 ≤ x := hL2 x (hL_eq ▸ List.mem_append.mpr (Or.inl hx))
          by_cases ho : Odd x
          · rcases ho with ⟨k, hk⟩; rw [if_pos ⟨k, hk⟩]; exact ⟨⟨k, by omega⟩, by omega, by omega⟩
          · rw [if_neg ho]; exact ⟨Nat.not_odd_iff_even.mp ho, hx2, le_rfl⟩
        have hh1_ok : Odd h1_0 ∧ 3 ≤ h1_0 ∧ h1_0 ≤ h1 := by
          dsimp only [h1_0]; by_cases he : Even h1
          · rw [if_pos he]; rcases he with ⟨k, hk⟩; exact ⟨⟨k - 1, by omega⟩, by omega, by omega⟩
          · rw [if_neg he]; exact ⟨Nat.not_even_iff_odd.mp he, hh1_ge3, le_rfl⟩
        have hh2_ok : Odd h2_0 ∧ 3 ≤ h2_0 ∧ h2_0 ≤ h2 := by
          dsimp only [h2_0]; by_cases he : Even h2
          · rw [if_pos he]; rcases he with ⟨k, hk⟩; exact ⟨⟨k - 1, by omega⟩, by omega, by omega⟩
          · rw [if_neg he]; exact ⟨Nat.not_even_iff_odd.mp he, hh2_ge3, le_rfl⟩
        have hperm_c : h1 ::ₘ h2 ::ₘ ((P0.map Prod.snd : List ℕ) : Multiset ℕ) = c := by
          rw [hP0_snd, ← hL_perm, ← hL_eq]
          exact Multiset.coe_eq_coe.mpr (List.perm_append_comm (l₁ := [h1, h2]) (l₂ := pref))
        have hdrop_P0 : (P0.map (fun pr => pr.2 - pr.1)).sum =
            (pref.filter (fun x => decide (Odd x))).length := by
          suffices ∀ M : List ℕ, (∀ x ∈ M, 2 ≤ x) →
              ((M.map (fun x => (if Odd x then x - 1 else x, x))).map (fun pr => pr.2 - pr.1)).sum =
                (M.filter (fun x => decide (Odd x))).length from
            this pref (fun x hx => hL2 x (hL_eq ▸ List.mem_append.mpr (Or.inl hx)))
          intro M; induction M with
          | nil => intro _; simp
          | cons x xs ih =>
            intro hM; have hx2 := hM x (by simp); have hih := ih (fun y hy => hM y (by simp [hy]))
            simp only [List.map_cons, List.sum_cons, List.filter_cons, hih]
            by_cases ho : Odd x
            · simp [ho]; omega
            · simp [ho]
        have hO_split : (pref.filter (fun x => decide (Odd x))).length +
            (if Odd h1 then 1 else 0) + (if Odd h2 then 1 else 0) = O.length := by
          have h1' : O.length = ((pref ++ [h1, h2]).filter (fun x => decide (Odd x))).length := by rw [hL_eq]
          rw [h1', List.filter_append, List.length_append]
          simp only [List.filter_cons, List.filter_nil]
          by_cases ho1 : Odd h1 <;> by_cases ho2 : Odd h2 <;> simp [ho1, ho2]
        have hd12 : (h1 - h1_0) + (h2 - h2_0) =
            (if Even h1 then 1 else 0) + (if Even h2 then 1 else 0) := by
          dsimp only [h1_0, h2_0]; by_cases he1 : Even h1 <;> by_cases he2 : Even h2 <;> simp [he1, he2] <;> omega
        have hd0_eq : (P0.map (fun pr => pr.2 - pr.1)).sum + (h1 - h1_0) + (h2 - h2_0) =
            O.length + 2 * ((if Even h1 then 1 else 0) + (if Even h2 then 1 else 0)) - 2 := by
          rw [hdrop_P0]
          by_cases he1 : Even h1 <;> by_cases he2 : Even h2
          · have hno1 := Nat.not_odd_iff_even.mpr he1; have hno2 := Nat.not_odd_iff_even.mpr he2
            simp [he1, he2, hno1, hno2] at hO_split hd12 ⊢; omega
          · have hno1 := Nat.not_odd_iff_even.mpr he1; have ho2 := Nat.not_even_iff_odd.mp he2
            simp [he1, he2, hno1, ho2] at hO_split hd12 ⊢; omega
          · have ho1 := Nat.not_even_iff_odd.mp he1; have hno2 := Nat.not_odd_iff_even.mpr he2
            simp [he1, he2, ho1, hno2] at hO_split hd12 ⊢; omega
          · have ho1 := Nat.not_even_iff_odd.mp he1; have ho2 := Nat.not_even_iff_odd.mp he2
            simp [he1, he2, ho1, ho2] at hO_split hd12 ⊢; omega
        have hd0_le : (P0.map (fun pr => pr.2 - pr.1)).sum + (h1 - h1_0) + (h2 - h2_0) ≤ b1 := by
          rw [hd0_eq]; by_cases he1 : Even h1 <;> by_cases he2 : Even h2 <;> simp [he1, he2] <;> omega
        have hrem_ev : Even (b1 - ((P0.map (fun pr => pr.2 - pr.1)).sum + (h1 - h1_0) + (h2 - h2_0))) := by
          rw [hd0_eq, Nat.even_iff]; rcases hO_par with ⟨m, hm⟩
          by_cases he1 : Even h1 <;> by_cases he2 : Even h2
          · simp [he1, he2]; omega
          · simp [he1, he2]; omega
          · simp [he1, he2]; omega
          · have ho1 := Nat.not_even_iff_odd.mp he1; have ho2 := Nat.not_even_iff_odd.mp he2
            simp [ho1, ho2] at hO_split; simp [he1, he2]; omega
        exact pure_theta_run_dom P0 hp2 hpq_le hqt_le hc_card_ge3 hge4_tot hd_eq hsum hcard_d hpq_big
          hh1_ok hh2_ok hP0_ok hperm_c hd0_le hrem_ev
          (fun pr hpr => by rcases List.mem_map.mp hpr with ⟨x, hx, rfl⟩; exact Or.inl (hdom_pref x hx))

/-- Branch `b1 + 2 - O.length = 2` (`k_cap = 1`, `O.length = b1 ≥ 1`): pick `{max(E4), max(O)}` or top 2 of `O`. -/
private lemma pure_theta_cap1 {d p q t s b1 : ℕ} {c : Multiset ℕ} {L O E E2 E4 : List ℕ}
    (hp2 : 2 ≤ p) (hpq_le : p ≤ q) (hqt_le : q ≤ t) (hb1 : 1 ≤ b1)
    (hL_perm : (L : Multiset ℕ) = c)
    (hOE_p : (O ++ E).Perm L) (hE_split : (E2 ++ E4).Perm E)
    (hO_sort : O.Pairwise (· ≤ ·)) (hE4_sort : E4.Pairwise (· ≤ ·))
    (hO_mem : ∀ x ∈ O, Odd x ∧ 3 ≤ x) (hE_mem : ∀ x ∈ E, Even x ∧ 2 ≤ x)
    (hE4_mem : ∀ x ∈ E4, Even x ∧ 4 ≤ x) (hE2_mem : ∀ x ∈ E2, x = 2)
    (hO_plus_E4 : 2 ≤ O.length + E4.length)
    (hc_card_ge3 : 3 ≤ c.card) (hge4_tot : 4 ≤ (c.card - 2) + 2 * (s + b1))
    (hd_eq : p + q + t + s = d) (hsum : c.sum = d) (hcard_d : 2 * (c.card + s) + b1 + 2 = d)
    (hpq_big : c.card + 2 ≤ p + q) (hcap1 : b1 + 2 - O.length = 2) (hOle : O.length ≤ b1 + 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
  have hO_eq_b1 : O.length = b1 := by omega
  have hO_ne : O ≠ [] := List.ne_nil_of_length_pos (by omega)
  set o1 := O.getLast hO_ne
  set O_init := O.dropLast
  have hO_eq : O_init ++ [o1] = O := List.dropLast_append_getLast hO_ne
  have ho1_ok : Odd o1 ∧ 3 ≤ o1 := hO_mem o1 (hO_eq ▸ List.mem_append.mpr (Or.inr (by simp)))
  have hO_init_le : ∀ x ∈ O_init, x ≤ o1 := fun x hx =>
    (List.pairwise_append.mp (hO_eq.symm ▸ hO_sort)).2.2 x hx o1 (by simp)
  by_cases huse_e : ∃ h : E4 ≠ [], ∀ x ∈ O_init, x ≤ E4.getLast h
  · rcases huse_e with ⟨hE4_ne, hOinit_le_e⟩
    set e1 := E4.getLast hE4_ne
    set E4_init := E4.dropLast
    have hE4_eq : E4_init ++ [e1] = E4 := List.dropLast_append_getLast hE4_ne
    have he1_ok : Even e1 ∧ 4 ≤ e1 := hE4_mem e1 (hE4_eq ▸ List.mem_append.mpr (Or.inr (by simp)))
    have hE4_init_le : ∀ x ∈ E4_init, x ≤ e1 := fun x hx =>
      (List.pairwise_append.mp (hE4_eq.symm ▸ hE4_sort)).2.2 x hx e1 (by simp)
    let P0 := O_init.map (fun x => (x - 1, x)) ++ (E2 ++ E4_init).map (fun x => (x, x))
    have hP0_snd : P0.map Prod.snd = O_init ++ (E2 ++ E4_init) := by simp [P0, Function.comp_def]
    have hP0_ok : ∀ pr ∈ P0, Even pr.1 ∧ 2 ≤ pr.1 ∧ pr.1 ≤ pr.2 := by
      intro pr hpr
      rcases List.mem_append.mp hpr with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩
        have hxo := hO_mem x (hO_eq ▸ List.mem_append.mpr (Or.inl hx))
        rcases hxo.1 with ⟨k, hk⟩; exact ⟨⟨k, by omega⟩, by omega, by omega⟩
      · rcases List.mem_map.mp h2 with ⟨x, hx, rfl⟩
        rcases List.mem_append.mp hx with h2a | h2b
        · rw [hE2_mem x h2a]; exact ⟨⟨1, by omega⟩, le_rfl, le_rfl⟩
        · have hxe := hE4_mem x (hE4_eq ▸ List.mem_append.mpr (Or.inl h2b))
          exact ⟨hxe.1, by omega, le_rfl⟩
    have hperm_c : e1 ::ₘ o1 ::ₘ ((P0.map Prod.snd : List ℕ) : Multiset ℕ) = c := by
      rw [hP0_snd, ← hL_perm]; apply Multiset.coe_eq_coe.mpr
      have h1 : (e1 :: o1 :: (O_init ++ (E2 ++ E4_init))).Perm ((O_init ++ [o1]) ++ (E2 ++ (E4_init ++ [e1]))) := by
        have ha : (o1 :: O_init).Perm (O_init ++ [o1]) := List.perm_append_comm (l₁ := [o1]) (l₂ := O_init)
        have hb : (e1 :: (E2 ++ E4_init)).Perm (E2 ++ (E4_init ++ [e1])) := by
          have : (e1 :: (E2 ++ E4_init)).Perm ((E2 ++ E4_init) ++ [e1]) :=
            List.perm_append_comm (l₁ := [e1]) (l₂ := E2 ++ E4_init)
          simpa [List.append_assoc] using this
        refine (List.Perm.swap o1 e1 _).trans ?_
        have hsp : (o1 :: e1 :: (O_init ++ (E2 ++ E4_init))).Perm ((o1 :: O_init) ++ (e1 :: (E2 ++ E4_init))) := by
          rw [List.cons_append]; apply List.Perm.cons; exact List.perm_middle.symm
        exact hsp.trans (ha.append hb)
      rw [hO_eq, hE4_eq] at h1
      exact h1.trans ((List.Perm.append_left O hE_split).trans hOE_p)
    have hdrop_P0 : (P0.map (fun pr => pr.2 - pr.1)).sum = O_init.length := by
      have h1 : ((O_init.map (fun x => (x - 1, x))).map (fun pr => pr.2 - pr.1)).sum = O_init.length := by
        suffices ∀ M : List ℕ, (∀ x ∈ M, 1 ≤ x) →
            ((M.map (fun x => (x - 1, x))).map (fun pr => pr.2 - pr.1)).sum = M.length from
          this O_init (fun x hx => by have := (hO_mem x (hO_eq ▸ List.mem_append.mpr (Or.inl hx))).2; omega)
        intro M; induction M with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hM; have hx1 := hM x (by simp); have hih := ih (fun y hy => hM y (by simp [hy]))
          simp only [List.map_cons, List.sum_cons, List.length_cons, hih]; omega
      have h2 : (((E2 ++ E4_init).map (fun x => (x, x))).map (fun pr => pr.2 - pr.1)).sum = 0 :=
        List.sum_eq_zero fun y hy => by
          rcases List.mem_map.mp hy with ⟨pr, hpr, rfl⟩
          rcases List.mem_map.mp hpr with ⟨x, _, rfl⟩
          exact Nat.sub_self x
      dsimp only [P0]
      rw [List.map_append (f := fun pr : ℕ × ℕ => pr.2 - pr.1), List.sum_append, h1, h2, add_zero]
    have hOinit_len : O_init.length = O.length - 1 := List.length_dropLast
    have he1_0 : Odd (e1 - 1) ∧ 3 ≤ e1 - 1 ∧ e1 - 1 ≤ e1 := by
      rcases he1_ok.1 with ⟨k, hk⟩; exact ⟨⟨k - 1, by omega⟩, by omega, by omega⟩
    exact pure_theta_run_dom P0 hp2 hpq_le hqt_le hc_card_ge3 hge4_tot hd_eq hsum hcard_d hpq_big
      he1_0 ⟨ho1_ok.1, ho1_ok.2, le_rfl⟩ hP0_ok hperm_c
      (by rw [hdrop_P0, hOinit_len]; omega) (by rw [hdrop_P0, hOinit_len]; exact ⟨0, by omega⟩)
      (fun pr hpr => by
        rcases List.mem_append.mp hpr with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩
          exact Or.inl ⟨hOinit_le_e x hx, hO_init_le x hx⟩
        · rcases List.mem_map.mp h2 with ⟨x, hx, rfl⟩
          rcases List.mem_append.mp hx with h2a | h2b
          · exact Or.inr (Or.inl ⟨he1_ok.1, by rw [hE2_mem x h2a]; omega⟩)
          · exact Or.inr (Or.inl ⟨he1_ok.1, hE4_init_le x h2b⟩))
  · have hO2 : 2 ≤ O.length := by
      by_contra hlt
      have hE4_ne : E4 ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hOi_nil : O_init = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_dropLast]; omega)
      exact huse_e ⟨hE4_ne, fun x hx => by rw [hOi_nil] at hx; simp at hx⟩
    have hOinit_ne : O_init ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_dropLast]; omega)
    set o2 := O_init.getLast hOinit_ne
    set O_rest := O_init.dropLast
    have hOi_eq : O_rest ++ [o2] = O_init := List.dropLast_append_getLast hOinit_ne
    have ho2_ok : Odd o2 ∧ 3 ≤ o2 := hO_mem o2 (hO_eq ▸ List.mem_append.mpr (Or.inl (hOi_eq ▸ List.mem_append.mpr (Or.inr (by simp)))))
    have ho2_le_o1 : o2 ≤ o1 := hO_init_le o2 (hOi_eq ▸ List.mem_append.mpr (Or.inr (by simp)))
    have hOrest_le : ∀ x ∈ O_rest, x ≤ o2 := fun x hx =>
      (List.pairwise_append.mp (hOi_eq.symm ▸ (List.pairwise_append.mp (hO_eq.symm ▸ hO_sort)).1)).2.2 x hx o2 (by simp)
    have hE4_le_o2 : ∀ x ∈ E4, x ≤ o2 := by
      intro x hx
      have hE4_ne : E4 ≠ [] := List.ne_nil_of_mem hx
      have hx_le_last : x ≤ E4.getLast hE4_ne := by
        have hspl := List.dropLast_append_getLast hE4_ne
        rcases List.mem_append.mp (hspl.symm ▸ hx) with h1 | h2
        · exact (List.pairwise_append.mp (hspl.symm ▸ hE4_sort)).2.2 x h1 _ (by simp)
        · simp at h2; subst h2; exact le_rfl
      have hnot_all : ¬ ∀ y ∈ O_init, y ≤ E4.getLast hE4_ne := fun h => huse_e ⟨hE4_ne, h⟩
      push Not at hnot_all
      rcases hnot_all with ⟨y, hy_in, hy_gt⟩
      have hy_le_o2 : y ≤ o2 := by
        rcases List.mem_append.mp (hOi_eq.symm ▸ hy_in) with h1 | h2
        · exact hOrest_le y h1
        · simp at h2; subst h2; exact le_rfl
      omega
    let P0 := O_rest.map (fun x => (x - 1, x)) ++ E.map (fun x => (x, x))
    have hP0_snd : P0.map Prod.snd = O_rest ++ E := by simp [P0, Function.comp_def]
    have hP0_ok : ∀ pr ∈ P0, Even pr.1 ∧ 2 ≤ pr.1 ∧ pr.1 ≤ pr.2 := by
      intro pr hpr
      rcases List.mem_append.mp hpr with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩
        have hxo := hO_mem x (hO_eq ▸ List.mem_append.mpr (Or.inl (hOi_eq ▸ List.mem_append.mpr (Or.inl hx))))
        rcases hxo.1 with ⟨k, hk⟩; exact ⟨⟨k, by omega⟩, by omega, by omega⟩
      · rcases List.mem_map.mp h2 with ⟨x, hx, rfl⟩
        have hxe := hE_mem x hx; exact ⟨hxe.1, hxe.2, le_rfl⟩
    have hperm_c : o2 ::ₘ o1 ::ₘ ((P0.map Prod.snd : List ℕ) : Multiset ℕ) = c := by
      rw [hP0_snd, ← hL_perm]; apply Multiset.coe_eq_coe.mpr
      have h1 : (o2 :: o1 :: (O_rest ++ E)).Perm ((O_rest ++ [o2] ++ [o1]) ++ E) := by
        have h2 : (o2 :: o1 :: O_rest).Perm (O_rest ++ [o2] ++ [o1]) := by
          have ha : (o2 :: O_rest).Perm (O_rest ++ [o2]) := List.perm_append_comm (l₁ := [o2]) (l₂ := O_rest)
          have hb : (o1 :: (O_rest ++ [o2])).Perm ((O_rest ++ [o2]) ++ [o1]) :=
            List.perm_append_comm (l₁ := [o1]) (l₂ := O_rest ++ [o2])
          exact (List.Perm.swap o1 o2 O_rest).trans ((ha.cons o1).trans hb)
        simpa only [List.cons_append] using h2.append_right E
      rw [hOi_eq, hO_eq] at h1; exact h1.trans hOE_p
    have hdrop_P0 : (P0.map (fun pr => pr.2 - pr.1)).sum = O_rest.length := by
      have h1 : ((O_rest.map (fun x => (x - 1, x))).map (fun pr => pr.2 - pr.1)).sum = O_rest.length := by
        suffices ∀ M : List ℕ, (∀ x ∈ M, 1 ≤ x) →
            ((M.map (fun x => (x - 1, x))).map (fun pr => pr.2 - pr.1)).sum = M.length from
          this O_rest (fun x hx => by
            have := (hO_mem x (hO_eq ▸ List.mem_append.mpr (Or.inl (hOi_eq ▸ List.mem_append.mpr (Or.inl hx))))).2
            omega)
        intro M; induction M with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hM; have hx1 := hM x (by simp); have hih := ih (fun y hy => hM y (by simp [hy]))
          simp only [List.map_cons, List.sum_cons, List.length_cons, hih]; omega
      have h2 : ((E.map (fun x => (x, x))).map (fun pr => pr.2 - pr.1)).sum = 0 :=
        List.sum_eq_zero fun y hy => by
          rcases List.mem_map.mp hy with ⟨pr, hpr, rfl⟩
          rcases List.mem_map.mp hpr with ⟨x, _, rfl⟩
          exact Nat.sub_self x
      dsimp only [P0]
      rw [List.map_append (f := fun pr : ℕ × ℕ => pr.2 - pr.1), List.sum_append, h1, h2, add_zero]
    have hOrest_len : O_rest.length = O.length - 2 := by
      simp only [O_rest, O_init, List.length_dropLast]; omega
    exact pure_theta_run_dom P0 hp2 hpq_le hqt_le hc_card_ge3 hge4_tot hd_eq hsum hcard_d hpq_big
      ⟨ho2_ok.1, ho2_ok.2, le_rfl⟩ ⟨ho1_ok.1, ho1_ok.2, le_rfl⟩ hP0_ok hperm_c
      (by rw [hdrop_P0, hOrest_len]; omega) (by rw [hdrop_P0, hOrest_len]; exact ⟨1, by omega⟩)
      (fun pr hpr => by
        rcases List.mem_append.mp hpr with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩
          exact Or.inl ⟨hOrest_le x hx, (hOrest_le x hx).trans ho2_le_o1⟩
        · rcases List.mem_map.mp h2 with ⟨x, hx, rfl⟩
          have hxE := hE_split.mem_iff.mpr hx
          rcases List.mem_append.mp hxE with h2a | h2b
          · rw [hE2_mem x h2a]; exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inl ⟨hE4_le_o2 x h2b, (hE4_le_o2 x h2b).trans ho2_le_o1⟩)

/-- Branch `O.length = b1 + 2` (`k_cap = 0`, `rem = 0`): uses `s + 3 ≤ c.card` to guarantee `hpack`! -/
private lemma pure_theta_cap0 {d p q t s b1 : ℕ} {c : Multiset ℕ} {L O E : List ℕ}
    (hp2 : 2 ≤ p) (hpq_le : p ≤ q) (hqt_le : q ≤ t) (hb1 : 1 ≤ b1)
    (hL_perm : (L : Multiset ℕ) = c) (hOE_p : (O ++ E).Perm L) (hO_sort : O.Pairwise (· ≤ ·))
    (hO_mem : ∀ x ∈ O, Odd x ∧ 3 ≤ x) (hE_mem : ∀ x ∈ E, Even x ∧ 2 ≤ x)
    (hs_card : s + 3 ≤ c.card) (hge4_tot : 4 ≤ (c.card - 2) + 2 * (s + b1))
    (hd_eq : p + q + t + s = d) (hsum : c.sum = d) (hcard_d : 2 * (c.card + s) + b1 + 2 = d)
    (hpq_big : c.card + 2 ≤ p + q) (hO_eq_b1 : O.length = b1 + 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
  have hO_ne : O ≠ [] := List.ne_nil_of_length_pos (by omega)
  set o1 := O.getLast hO_ne
  set O_init := O.dropLast
  have hO_eq : O_init ++ [o1] = O := List.dropLast_append_getLast hO_ne
  have hOinit_ne : O_init ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_dropLast]; omega)
  set o2 := O_init.getLast hOinit_ne
  set O_rest := O_init.dropLast
  have hOi_eq : O_rest ++ [o2] = O_init := List.dropLast_append_getLast hOinit_ne
  have ho1_ok : Odd o1 ∧ 3 ≤ o1 := hO_mem o1 (hO_eq ▸ List.mem_append.mpr (Or.inr (by simp)))
  have ho2_ok : Odd o2 ∧ 3 ≤ o2 := hO_mem o2 (hO_eq ▸ List.mem_append.mpr (Or.inl (hOi_eq ▸ List.mem_append.mpr (Or.inr (by simp)))))
  have ho2_le_o1 : o2 ≤ o1 :=
    (List.pairwise_append.mp (hO_eq.symm ▸ hO_sort)).2.2 o2 (hOi_eq ▸ List.mem_append.mpr (Or.inr (by simp))) o1 (by simp)
  have hOrest_le : ∀ x ∈ O_rest, x ≤ o2 := fun x hx =>
    (List.pairwise_append.mp (hOi_eq.symm ▸ (List.pairwise_append.mp (hO_eq.symm ▸ hO_sort)).1)).2.2 x hx o2 (by simp)
  let P0 := O_rest.map (fun x => (x - 1, x)) ++ E.map (fun x => (x, x))
  have hP0_snd : P0.map Prod.snd = O_rest ++ E := by simp [P0, Function.comp_def]
  have hP0_ok : ∀ pr ∈ P0, Even pr.1 ∧ 2 ≤ pr.1 ∧ pr.1 ≤ pr.2 := by
    intro pr hpr
    rcases List.mem_append.mp hpr with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩
      have hxo := hO_mem x (hO_eq ▸ List.mem_append.mpr (Or.inl (hOi_eq ▸ List.mem_append.mpr (Or.inl hx))))
      rcases hxo.1 with ⟨k, hk⟩; exact ⟨⟨k, by omega⟩, by omega, by omega⟩
    · rcases List.mem_map.mp h2 with ⟨x, hx, rfl⟩
      have hxe := hE_mem x hx; exact ⟨hxe.1, hxe.2, le_rfl⟩
  have hperm_c : o2 ::ₘ o1 ::ₘ ((P0.map Prod.snd : List ℕ) : Multiset ℕ) = c := by
    rw [hP0_snd, ← hL_perm]; apply Multiset.coe_eq_coe.mpr
    have h1 : (o2 :: o1 :: (O_rest ++ E)).Perm ((O_rest ++ [o2] ++ [o1]) ++ E) := by
      have h2 : (o2 :: o1 :: O_rest).Perm (O_rest ++ [o2] ++ [o1]) := by
        have ha : (o2 :: O_rest).Perm (O_rest ++ [o2]) := List.perm_append_comm (l₁ := [o2]) (l₂ := O_rest)
        have hb : (o1 :: (O_rest ++ [o2])).Perm ((O_rest ++ [o2]) ++ [o1]) :=
          List.perm_append_comm (l₁ := [o1]) (l₂ := O_rest ++ [o2])
        exact (List.Perm.swap o1 o2 O_rest).trans ((ha.cons o1).trans hb)
      simpa only [List.cons_append] using h2.append_right E
    rw [hOi_eq, hO_eq] at h1; exact h1.trans hOE_p
  have hP0_len : P0.length = c.card - 2 := by
    have := congrArg Multiset.card hperm_c
    simp only [Multiset.card_cons, Multiset.coe_card, List.length_map] at this; omega
  have hP0_ne : P0 ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hdrop_P0 : (P0.map (fun pr => pr.2 - pr.1)).sum = b1 := by
    have h1 : ((O_rest.map (fun x => (x - 1, x))).map (fun pr => pr.2 - pr.1)).sum = O_rest.length := by
      suffices ∀ M : List ℕ, (∀ x ∈ M, 1 ≤ x) →
          ((M.map (fun x => (x - 1, x))).map (fun pr => pr.2 - pr.1)).sum = M.length from
        this O_rest (fun x hx => by
          have := (hO_mem x (hO_eq ▸ List.mem_append.mpr (Or.inl (hOi_eq ▸ List.mem_append.mpr (Or.inl hx))))).2
          omega)
      intro M; induction M with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hM; have hx1 := hM x (by simp); have hih := ih (fun y hy => hM y (by simp [hy]))
        simp only [List.map_cons, List.sum_cons, List.length_cons, hih]; omega
    have h2 : ((E.map (fun x => (x, x))).map (fun pr => pr.2 - pr.1)).sum = 0 :=
      List.sum_eq_zero fun y hy => by
        rcases List.mem_map.mp hy with ⟨pr, hpr, rfl⟩
        rcases List.mem_map.mp hpr with ⟨x, _, rfl⟩
        exact Nat.sub_self x
    have hOr : O_rest.length = b1 := by simp only [O_rest, O_init, List.length_dropLast]; omega
    simp only [P0, List.map_append, List.sum_append, h1, h2, add_zero, hOr]
  rcases list_exists_max_by (fun pr : ℕ × ℕ => (pr.1 - 2) / 2 + (pr.2 - pr.1)) P0 hP0_ne with
    ⟨a, ha_in, ha_max⟩
  set U := (P0.map (fun pr => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum
  set uH := (o2 - 3) / 2 + (o1 - 3) / 2 + (o2 - o2) + (o1 - o1)
  have hU_tot : U + uH = s + b1 := by
    have hu_s : ∀ M : List (ℕ × ℕ),
        (M.map (fun pr => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum =
          (M.map (fun pr => (pr.1 - 2) / 2)).sum + (M.map (fun pr => pr.2 - pr.1)).sum := by
      intro M; induction M with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    have hfst_s : (P0.map Prod.fst).sum =
        2 * P0.length + 2 * (P0.map (fun pr => (pr.1 - 2) / 2)).sum := by
      suffices ∀ M : List (ℕ × ℕ), (∀ pr ∈ M, Even pr.1 ∧ 2 ≤ pr.1) →
          (M.map Prod.fst).sum = 2 * M.length + 2 * (M.map (fun pr => (pr.1 - 2) / 2)).sum from
        this P0 (fun pr hpr => ⟨(hP0_ok pr hpr).1, (hP0_ok pr hpr).2.1⟩)
      intro M; induction M with
      | nil => intro _; simp
      | cons pr prs ih =>
        intro hM; have h1 := hM pr (by simp); have h2 := ih (fun q hq => hM q (by simp [hq]))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rcases h1.1 with ⟨k, hk⟩; omega
    have hsnd_s : (P0.map Prod.snd).sum =
        (P0.map Prod.fst).sum + (P0.map (fun pr => pr.2 - pr.1)).sum := by
      suffices ∀ M : List (ℕ × ℕ), (∀ pr ∈ M, pr.1 ≤ pr.2) →
          (M.map Prod.snd).sum = (M.map Prod.fst).sum + (M.map (fun pr => pr.2 - pr.1)).sum from
        this P0 (fun pr hpr => (hP0_ok pr hpr).2.2)
      intro M; induction M with
      | nil => intro _; simp
      | cons pr prs ih =>
        intro hM; have h1 := hM pr (by simp); have h2 := ih (fun q hq => hM q (by simp [hq]))
        simp only [List.map_cons, List.sum_cons]; omega
    have hc_s : o2 + o1 + (P0.map Prod.snd).sum = d := by
      rw [← hsum, ← hperm_c]; simp [add_assoc]
    dsimp only [U, uH]; rw [hu_s]; rcases ho1_ok.1 with ⟨k1, hk1⟩; rcases ho2_ok.1 with ⟨k2, hk2⟩; omega
  have hpack : 3 * ((a.1 - 2) / 2 + (a.2 - a.1)) + 1 ≤ P0.length + 2 * U + 2 * uH := by
    rcases List.mem_append.mp ha_in with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩
      exact pure_theta_u_bound ha_in (hP0_ok _ ha_in) ho2_ok ho1_ok le_rfl le_rfl
        (by rw [hU_tot, hP0_len]; exact hge4_tot)
        (Or.inl ⟨hOrest_le x hx, (hOrest_le x hx).trans ho2_le_o1⟩)
    · rcases List.mem_map.mp h2 with ⟨v, hvE, rfl⟩
      set w0 := (v - 2) / 2
      have hua_eq : ((v, v).1 - 2) / 2 + ((v, v).2 - (v, v).1) = w0 := by simp [w0]
      rw [hua_eq]
      have hU_ge : w0 + b1 ≤ U := by
        have h1 : (P0.map (fun pr => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum =
            ((O_rest.map (fun x => (x - 1, x))).map (fun pr => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum +
            ((E.map (fun x => (x, x))).map (fun pr => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum := by
          simp only [P0, List.map_append, List.sum_append]
        have h2' : w0 ≤ ((E.map (fun x => (x, x))).map (fun pr => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨(v, v), h2, by simp [w0]⟩)
        have h3 : b1 ≤ ((O_rest.map (fun x => (x - 1, x))).map (fun pr => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum := by
          have hOr : O_rest.length = b1 := by simp only [O_rest, O_init, List.length_dropLast]; omega
          rw [← hOr]
          suffices ∀ M : List ℕ, (∀ x ∈ M, 3 ≤ x) →
              M.length ≤ ((M.map (fun x => (x - 1, x))).map (fun pr => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum from
            this O_rest (fun x hx => (hO_mem x (hO_eq ▸ List.mem_append.mpr (Or.inl (hOi_eq ▸ List.mem_append.mpr (Or.inl hx))))).2)
          intro M; induction M with
          | nil => intro _; simp
          | cons x xs ih =>
            intro hM; have hx3 := hM x (by simp); have hih := ih (fun y hy => hM y (by simp [hy]))
            simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
        dsimp only [U]; omega
      omega
  exact pure_theta_realize_of_pairs P0 hp2 (by omega) (by omega)
    (by omega) (by omega) (by omega) ho2_ok ho1_ok le_rfl le_rfl hP0_ok hperm_c
    hd_eq hsum (by omega) (by omega) (Or.inr ⟨a, ha_in, ha_max, hpack⟩)

/-- Complete unconditional Pure-Theta realization for `o ≤ b1 + 2`, `p + q ≥ c.card + 2`,
    `s + 3 ≤ c.card`, `2 ≤ (c.filter (3 ≤ ·)).card` (covers ALL `s ≥ 0, b1 ≥ 1`). -/
private lemma realizable_h1_b_le2_pure_theta {d p q t s b1 : ℕ} {c : Multiset ℕ}
    (hp2 : 2 ≤ p) (hpq_le : p ≤ q) (hqt_le : q ≤ t)
    (hb1 : 1 ≤ b1)
    (hc2 : ∀ x ∈ c, 2 ≤ x)
    (hs_card : s + 3 ≤ c.card)
    (hge4_tot : 4 ≤ (c.card - 2) + 2 * (s + b1))
    (hge3_2 : 2 ≤ (c.filter (3 ≤ ·)).card)
    (hd_eq : p + q + t + s = d) (hsum : c.sum = d)
    (hcard_d : 2 * (c.card + s) + b1 + 2 = d)
    (hpq_big : c.card + 2 ≤ p + q)
    (ho_le : (c.filter Odd).card ≤ b1 + 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
  have hc_card_ge3 : 3 ≤ c.card := by omega
  set L := c.sort (· ≤ ·)
  have hL_perm : (L : Multiset ℕ) = c := Multiset.sort_eq c (· ≤ ·)
  have hL_sort : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort c (· ≤ ·)
  have hL2 : ∀ x ∈ L, 2 ≤ x := fun x hx => hc2 x (hL_perm ▸ Multiset.mem_coe.mpr hx)
  set O := L.filter (fun x => decide (Odd x))
  set E := L.filter (fun x => decide (Even x))
  set E2 := E.filter (fun x => decide (x = 2))
  set E4 := E.filter (fun x => decide (4 ≤ x))
  have hOE_p : (O ++ E).Perm L := (list_perm_partition_odd_even L).symm
  have hO_sort : O.Pairwise (· ≤ ·) := hL_sort.filter _
  have hE4_sort : E4.Pairwise (· ≤ ·) := (hL_sort.filter _).filter _
  have hE_split : (E2 ++ E4).Perm E := by
    suffices ∀ M : List ℕ, (∀ x ∈ M, Even x ∧ 2 ≤ x) →
        (M.filter (fun x => decide (x = 2)) ++ M.filter (fun x => decide (4 ≤ x))).Perm M from
      this E (fun x hx => by have hm := List.mem_filter.mp hx; exact ⟨of_decide_eq_true hm.2, hL2 x hm.1⟩)
    intro M; induction M with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hM
      have hx := hM x (by simp)
      have hih := ih (fun y hy => hM y (by simp [hy]))
      rcases hx.1 with ⟨k, hk⟩
      by_cases hx2 : x = 2
      · subst hx2; simp only [List.filter_cons, decide_true, ↓reduceIte,
          show decide (4 ≤ 2) = false from rfl, Bool.false_eq_true, List.cons_append]
        exact hih.cons 2
      · have hx4 : 4 ≤ x := by omega
        simp only [List.filter_cons, decide_eq_false hx2, Bool.false_eq_true, ↓reduceIte,
          decide_eq_true hx4]
        exact List.perm_middle.trans (hih.cons x)
  have hO_len : O.length = (c.filter Odd).card := by
    dsimp only [O]; rw [← hL_perm, Multiset.filter_coe, Multiset.coe_card]
  have hO_par : Even (b1 + 2 - O.length) := by
    have hmod := multiset_sum_mod2_eq_odd_card c
    rw [hsum, ← hO_len] at hmod; exact Nat.even_iff.mpr (by omega)
  have hO_mem : ∀ x ∈ O, Odd x ∧ 3 ≤ x := fun x hx => by
    have hm := List.mem_filter.mp hx
    have ho : Odd x := of_decide_eq_true hm.2; have h2 := hL2 x hm.1
    rcases ho with ⟨k, hk⟩; exact ⟨⟨k, hk⟩, by omega⟩
  have hE_mem : ∀ x ∈ E, Even x ∧ 2 ≤ x := fun x hx => by
    have hm := List.mem_filter.mp hx; exact ⟨of_decide_eq_true hm.2, hL2 x hm.1⟩
  have hE4_mem : ∀ x ∈ E4, Even x ∧ 4 ≤ x := fun x hx => by
    have hm := List.mem_filter.mp hx; exact ⟨(hE_mem x hm.1).1, of_decide_eq_true hm.2⟩
  have hE2_mem : ∀ x ∈ E2, x = 2 := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hO_plus_E4 : 2 ≤ O.length + E4.length := by
    have h1 : (c.filter (3 ≤ ·)).card = (L.filter (fun x => decide (3 ≤ x))).length := by
      rw [← hL_perm, Multiset.filter_coe, Multiset.coe_card]
    have h2 : (L.filter (fun x => decide (3 ≤ x))).length = O.length + E4.length := by
      have hOEE : (O ++ E2 ++ E4).Perm L := by
        rw [List.append_assoc]
        exact (List.Perm.append_left O hE_split).trans hOE_p
      have hp1 : ((O ++ E2 ++ E4).filter (fun x => decide (3 ≤ x))).length =
          (L.filter (fun x => decide (3 ≤ x))).length :=
        (hOEE.filter _).length_eq
      rw [← hp1, List.filter_append, List.filter_append, List.length_append, List.length_append]
      have hOf : O.filter (fun x => decide (3 ≤ x)) = O :=
        List.filter_eq_self.mpr fun x hx => decide_eq_true (hO_mem x hx).2
      have hE2f : E2.filter (fun x => decide (3 ≤ x)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx => by rw [hE2_mem x hx]; decide
      have hE4f : E4.filter (fun x => decide (3 ≤ x)) = E4 :=
        List.filter_eq_self.mpr fun x hx => decide_eq_true (by have := (hE4_mem x hx).2; omega)
      rw [hOf, hE2f, hE4f]; simp
    omega
  by_cases hcap2 : 4 ≤ b1 + 2 - O.length
  · exact pure_theta_cap2 hp2 hpq_le hqt_le hL_perm hL_sort hL2 hc_card_ge3 hge4_tot hge3_2
      hd_eq hsum hcard_d hpq_big hO_par hcap2
  · by_cases hcap1 : b1 + 2 - O.length = 2
    · exact pure_theta_cap1 hp2 hpq_le hqt_le hb1 hL_perm hOE_p hE_split hO_sort hE4_sort
        hO_mem hE_mem hE4_mem hE2_mem hO_plus_E4 hc_card_ge3 hge4_tot hd_eq hsum hcard_d hpq_big
        hcap1 (by omega)
    · exact pure_theta_cap0 hp2 hpq_le hqt_le hb1 hL_perm hOE_p hO_sort hO_mem hE_mem
        hs_card hge4_tot hd_eq hsum hcard_d hpq_big (by rcases hO_par with ⟨m, hm⟩; omega)

/-! ### Section 2C (Forest-Theta): 3-Bin Odd+Even Packing and Unified `o > b1 + 2` Driver -/

/-- Greedy even-packing loop into residual capacities `(MA', MB', MC')` after fixed odd items
    have been placed (`MA' + MB' + MC' = ne + Ue + U + 2 * uH`). -/
private lemma pack3_even_loop {α : Type*} (u : α → ℕ) {MA' MB' MC' ne Ue U uH : ℕ}
    (hMsum : MA' + MB' + MC' = ne + Ue + U + 2 * uH) :
    ∀ (rem A B C : List α),
      rem.length + A.length + B.length + C.length = ne →
      (rem.map u).sum + (A.map u).sum + (B.map u).sum + (C.map u).sum = Ue →
      (∀ x ∈ rem, 2 * u x ≤ U + 2 * uH) →
      (A.map u).sum + A.length ≤ MA' →
      (B.map u).sum + B.length ≤ MB' →
      (C.map u).sum + C.length ≤ MC' →
      ∃ A' B' C' : List α,
        (A' ++ B' ++ C').Perm (rem ++ A ++ B ++ C) ∧
        A.length ≤ A'.length ∧ B.length ≤ B'.length ∧ C.length ≤ C'.length ∧
        (A'.map u).sum + A'.length ≤ MA' ∧
        (B'.map u).sum + B'.length ≤ MB' ∧
        (C'.map u).sum + C'.length ≤ MC' := by
  intro rem
  induction rem with
  | nil =>
    intro A B C _ _ _ hA hB hC
    exact ⟨A, B, C, by simp, le_rfl, le_rfl, le_rfl, hA, hB, hC⟩
  | cons x xs ih =>
    intro A B C hlen hsum h2u hA hB hC
    have hx2 : 2 * u x ≤ U + 2 * uH := h2u x (by simp)
    have hlen' : 1 + xs.length + A.length + B.length + C.length = ne := by
      simp only [List.length_cons] at hlen; omega
    have hsum' : u x + (xs.map u).sum + (A.map u).sum + (B.map u).sum + (C.map u).sum = Ue := by
      simp only [List.map_cons, List.sum_cons] at hsum; omega
    have hfit : ((A.map u).sum + A.length) + (u x + 1) ≤ MA' ∨
        ((B.map u).sum + B.length) + (u x + 1) ≤ MB' ∨
        ((C.map u).sum + C.length) + (u x + 1) ≤ MC' := by
      clear * - hMsum hlen' hsum' hx2 hA hB hC; omega
    have hxs2 : ∀ y ∈ xs, 2 * u y ≤ U + 2 * uH := fun y hy => h2u y (by simp [hy])
    rcases hfit with hfA | hfB | hfC
    · rcases ih (x :: A) B C (by simp; omega) (by simp; omega) hxs2
          (by simp; omega) hB hC with ⟨A', B', C', hP, hlA, hlB, hlC, hA', hB', hC'⟩
      refine ⟨A', B', C', hP.trans ?_, by simp at hlA; omega, hlB, hlC, hA', hB', hC'⟩
      have h1 : (xs ++ (x :: A)) ++ B ++ C = xs ++ x :: (A ++ B ++ C) := by simp [List.append_assoc]
      have h2 : (x :: xs) ++ A ++ B ++ C = x :: (xs ++ (A ++ B ++ C)) := by simp [List.append_assoc]
      rw [h1, h2]; exact List.perm_middle
    · rcases ih A (x :: B) C (by simp; omega) (by simp; omega) hxs2
          hA (by simp; omega) hC with ⟨A', B', C', hP, hlA, hlB, hlC, hA', hB', hC'⟩
      refine ⟨A', B', C', hP.trans ?_, hlA, by simp at hlB; omega, hlC, hA', hB', hC'⟩
      have h1 : xs ++ A ++ (x :: B) ++ C = (xs ++ A) ++ x :: (B ++ C) := by simp [List.append_assoc]
      have h2 : (x :: xs) ++ A ++ B ++ C = x :: ((xs ++ A) ++ (B ++ C)) := by simp [List.append_assoc]
      rw [h1, h2]; exact List.perm_middle
    · rcases ih A B (x :: C) (by simp; omega) (by simp; omega) hxs2
          hA hB (by simp; omega) with ⟨A', B', C', hP, hlA, hlB, hlC, hA', hB', hC'⟩
      refine ⟨A', B', C', hP.trans ?_, hlA, hlB, by simp at hlC; omega, hA', hB', hC'⟩
      have h1 : xs ++ A ++ B ++ (x :: C) = (xs ++ A ++ B) ++ x :: C := by simp [List.append_assoc]
      have h2 : (x :: xs) ++ A ++ B ++ C = x :: ((xs ++ A ++ B) ++ C) := by simp [List.append_assoc]
      rw [h1, h2]; exact List.perm_middle

/-- Greedy odd-packing loop for `HasC2Theta` with three forests (`oP + oQ + oT = m`):
    given fixed pre-filled even lists `(Ae, Be, Ce)` satisfying `lBe + lCe ≤ qe - 2 - oQ`,
    `lAe + lCe ≤ te - 2 - oT`, `lAe + lBe ≤ pe - 2 - oP`, packs `rem_o` (with `2 * u x ≤ uH`)
    respecting BOTH `(MA, MB, MC)` AND `(oP + oT, oP + oQ, oQ + oT)`. -/
private lemma pack3_odd_loop {α : Type*} (u : α → ℕ)
    {pe qe te oP oQ oT n m U uH : ℕ}
    {Ae Be Ce : List α}
    (hm_eq : oP + oQ + oT = m)
    (hm_le : m ≤ n)
    (hpe : oP + 2 ≤ pe) (hqe : oQ + 2 ≤ qe) (hte : oT + 2 ≤ te)
    (hpq : n + 4 ≤ pe + qe) (hpt : n + 4 ≤ pe + te) (hqt : n + 4 ≤ qe + te)
    (htot : pe + qe + te = 2 * n + 6 + U + uH)
    (he_tot : Ae.length + Be.length + Ce.length ≤ n - m)
    (he_BC : Be.length + Ce.length ≤ qe - 2 - oQ)
    (he_AC : Ae.length + Ce.length ≤ te - 2 - oT)
    (he_AB : Ae.length + Be.length ≤ pe - 2 - oP) :
    ∀ (rem_o Ao Bo Co : List α),
      rem_o.length + Ao.length + Bo.length + Co.length = m →
      (∀ x ∈ rem_o, 2 * u x ≤ uH) →
      Ao.length ≤ oP + oT → Bo.length ≤ oP + oQ → Co.length ≤ oQ + oT →
      (rem_o.map u).sum + (Ao.map u).sum + (Bo.map u).sum + (Co.map u).sum +
        (Ae.map u).sum + (Be.map u).sum + (Ce.map u).sum ≤ U →
      (Ae.map u).sum + (Ao.map u).sum + Ae.length + Ao.length ≤ pe + te - (n + 4) →
      (Be.map u).sum + (Bo.map u).sum + Be.length + Bo.length ≤ pe + qe - (n + 4) →
      (Ce.map u).sum + (Co.map u).sum + Ce.length + Co.length ≤ qe + te - (n + 4) →
      ∃ Ao' Bo' Co' : List α,
        (Ao' ++ Bo' ++ Co').Perm (rem_o ++ Ao ++ Bo ++ Co) ∧
        Ao.length ≤ Ao'.length ∧ Bo.length ≤ Bo'.length ∧ Co.length ≤ Co'.length ∧
        Ao'.length ≤ oP + oT ∧ Bo'.length ≤ oP + oQ ∧ Co'.length ≤ oQ + oT ∧
        (Ae.map u).sum + (Ao'.map u).sum + Ae.length + Ao'.length ≤ pe + te - (n + 4) ∧
        (Be.map u).sum + (Bo'.map u).sum + Be.length + Bo'.length ≤ pe + qe - (n + 4) ∧
        (Ce.map u).sum + (Co'.map u).sum + Ce.length + Co'.length ≤ qe + te - (n + 4) := by
  intro rem_o
  induction rem_o with
  | nil =>
    intro Ao Bo Co _ _ hoA hoB hoC _ hA hB hC
    exact ⟨Ao, Bo, Co, by simp, le_rfl, le_rfl, le_rfl, hoA, hoB, hoC, hA, hB, hC⟩
  | cons x xs ih =>
    intro Ao Bo Co hlen h2u hoA hoB hoC husum hA hB hC
    have hx2 : 2 * u x ≤ uH := h2u x (by simp)
    have hxs2 : ∀ y ∈ xs, 2 * u y ≤ uH := fun y hy => h2u y (by simp [hy])
    have hlen' : 1 + xs.length + Ao.length + Bo.length + Co.length = m := by
      simp only [List.length_cons] at hlen; omega
    have husum' : u x + (xs.map u).sum + (Ao.map u).sum + (Bo.map u).sum + (Co.map u).sum +
        (Ae.map u).sum + (Be.map u).sum + (Ce.map u).sum ≤ U := by
      simp only [List.map_cons, List.sum_cons] at husum; omega
    set MA := pe + te - (n + 4)
    set MB := pe + qe - (n + 4)
    set MC := qe + te - (n + 4)
    have hMsum : MA + MB + MC = n + 2 * U + 2 * uH := by
      dsimp only [MA, MB, MC]; clear * - hpq hpt hqt htot; omega
    have hMBC : MB + MC = U + uH + qe - 2 := by
      dsimp only [MB, MC]; clear * - hqe hpq hqt htot; omega
    have hMAC : MA + MC = U + uH + te - 2 := by
      dsimp only [MA, MC]; clear * - hte hpt hqt htot; omega
    have hMAB : MA + MB = U + uH + pe - 2 := by
      dsimp only [MA, MB]; clear * - hpe hpq hpt htot; omega
    have hstep :
        (Ao.length < oP + oT ∧ (Ae.map u).sum + (Ao.map u).sum + Ae.length + Ao.length + (u x + 1) ≤ MA) ∨
        (Bo.length < oP + oQ ∧ (Be.map u).sum + (Bo.map u).sum + Be.length + Bo.length + (u x + 1) ≤ MB) ∨
        (Co.length < oQ + oT ∧ (Ce.map u).sum + (Co.map u).sum + Ce.length + Co.length + (u x + 1) ≤ MC) := by
      by_cases hAf : Ao.length = oP + oT
      · have hBo_lt : Bo.length < oP + oQ := by clear * - hm_eq hlen' hAf; omega
        have hCo_lt : Co.length < oQ + oT := by clear * - hm_eq hlen' hAf; omega
        have hfit : (Be.map u).sum + (Bo.map u).sum + Be.length + Bo.length + (u x + 1) ≤ MB ∨
            (Ce.map u).sum + (Co.map u).sum + Ce.length + Co.length + (u x + 1) ≤ MC := by
          clear * - hm_eq hqe hMBC he_BC hlen' hAf hx2 husum' hB hC; omega
        rcases hfit with h1 | h2
        · exact Or.inr (Or.inl ⟨hBo_lt, h1⟩)
        · exact Or.inr (Or.inr ⟨hCo_lt, h2⟩)
      · by_cases hBf : Bo.length = oP + oQ
        · have hAo_lt : Ao.length < oP + oT := by clear * - hm_eq hlen' hBf; omega
          have hCo_lt : Co.length < oQ + oT := by clear * - hm_eq hlen' hBf; omega
          have hfit : (Ae.map u).sum + (Ao.map u).sum + Ae.length + Ao.length + (u x + 1) ≤ MA ∨
              (Ce.map u).sum + (Co.map u).sum + Ce.length + Co.length + (u x + 1) ≤ MC := by
            clear * - hm_eq hte hMAC he_AC hlen' hBf hx2 husum' hA hC; omega
          rcases hfit with h1 | h2
          · exact Or.inl ⟨hAo_lt, h1⟩
          · exact Or.inr (Or.inr ⟨hCo_lt, h2⟩)
        · by_cases hCf : Co.length = oQ + oT
          · have hAo_lt : Ao.length < oP + oT := by clear * - hm_eq hlen' hCf; omega
            have hBo_lt : Bo.length < oP + oQ := by clear * - hm_eq hlen' hCf; omega
            have hfit : (Ae.map u).sum + (Ao.map u).sum + Ae.length + Ao.length + (u x + 1) ≤ MA ∨
                (Be.map u).sum + (Bo.map u).sum + Be.length + Bo.length + (u x + 1) ≤ MB := by
              clear * - hm_eq hpe hMAB he_AB hlen' hCf hx2 husum' hA hB; omega
            rcases hfit with h1 | h2
            · exact Or.inl ⟨hAo_lt, h1⟩
            · exact Or.inr (Or.inl ⟨hBo_lt, h2⟩)
          · have hAo_lt : Ao.length < oP + oT := by omega
            have hBo_lt : Bo.length < oP + oQ := by omega
            have hCo_lt : Co.length < oQ + oT := by omega
            have hfit : (Ae.map u).sum + (Ao.map u).sum + Ae.length + Ao.length + (u x + 1) ≤ MA ∨
                (Be.map u).sum + (Bo.map u).sum + Be.length + Bo.length + (u x + 1) ≤ MB ∨
                (Ce.map u).sum + (Co.map u).sum + Ce.length + Co.length + (u x + 1) ≤ MC := by
              clear * - hm_le he_tot hMsum hlen' hx2 husum' hA hB hC; omega
            rcases hfit with h1 | h2 | h3
            · exact Or.inl ⟨hAo_lt, h1⟩
            · exact Or.inr (Or.inl ⟨hBo_lt, h2⟩)
            · exact Or.inr (Or.inr ⟨hCo_lt, h3⟩)
    rcases hstep with ⟨hAo_lt, hfA⟩ | ⟨hBo_lt, hfB⟩ | ⟨hCo_lt, hfC⟩
    · rcases ih (x :: Ao) Bo Co (by simp; omega) hxs2 (by simp; omega) hoB hoC
          (by simp; omega) (by simp; omega) hB hC with
        ⟨Ao', Bo', Co', hP, hlA, hlB, hlC, hOA', hOB', hOC', hA', hB', hC'⟩
      refine ⟨Ao', Bo', Co', hP.trans ?_, by simp at hlA; omega, hlB, hlC, hOA', hOB', hOC', hA', hB', hC'⟩
      have h1 : (xs ++ (x :: Ao)) ++ Bo ++ Co = xs ++ x :: (Ao ++ Bo ++ Co) := by simp [List.append_assoc]
      have h2 : (x :: xs) ++ Ao ++ Bo ++ Co = x :: (xs ++ (Ao ++ Bo ++ Co)) := by simp [List.append_assoc]
      rw [h1, h2]; exact List.perm_middle
    · rcases ih Ao (x :: Bo) Co (by simp; omega) hxs2 hoA (by simp; omega) hoC
          (by simp; omega) hA (by simp; omega) hC with
        ⟨Ao', Bo', Co', hP, hlA, hlB, hlC, hOA', hOB', hOC', hA', hB', hC'⟩
      refine ⟨Ao', Bo', Co', hP.trans ?_, hlA, by simp at hlB; omega, hlC, hOA', hOB', hOC', hA', hB', hC'⟩
      have h1 : xs ++ Ao ++ (x :: Bo) ++ Co = (xs ++ Ao) ++ x :: (Bo ++ Co) := by simp [List.append_assoc]
      have h2 : (x :: xs) ++ Ao ++ Bo ++ Co = x :: ((xs ++ Ao) ++ (Bo ++ Co)) := by simp [List.append_assoc]
      rw [h1, h2]; exact List.perm_middle
    · rcases ih Ao Bo (x :: Co) (by simp; omega) hxs2 hoA hoB (by simp; omega)
          (by simp; omega) hA hB (by simp; omega) with
        ⟨Ao', Bo', Co', hP, hlA, hlB, hlC, hOA', hOB', hOC', hA', hB', hC'⟩
      refine ⟨Ao', Bo', Co', hP.trans ?_, hlA, hlB, by simp at hlC; omega, hOA', hOB', hOC', hA', hB', hC'⟩
      have h1 : xs ++ Ao ++ Bo ++ (x :: Co) = (xs ++ Ao ++ Bo) ++ x :: Co := by simp [List.append_assoc]
      have h2 : (x :: xs) ++ Ao ++ Bo ++ Co = x :: ((xs ++ Ao ++ Bo) ++ Co) := by simp [List.append_assoc]
      rw [h1, h2]; exact List.perm_middle

/-- Pure 3-bin water-filling existence for `pack3_forest_prefill_counts`. -/
private lemma pack3_waterfill_sum {am bm cm ea_m eb_m ec_m ne : ℕ}
    (ha : ea_m ≤ am) (hb : eb_m ≤ bm) (hc : ec_m ≤ cm)
    (hsum : ea_m + eb_m + ec_m ≤ ne) :
    ∃ ea0 eb0 ec0 : ℕ,
      ea_m ≤ ea0 ∧ ea0 ≤ am ∧ eb_m ≤ eb0 ∧ eb0 ≤ bm ∧ ec_m ≤ ec0 ∧ ec0 ≤ cm ∧
      ea0 + eb0 + ec0 = min (am + bm + cm) ne := by
  obtain ⟨rem_e, hrem⟩ : ∃ x, x = ne - (ea_m + eb_m + ec_m) := ⟨_, rfl⟩
  obtain ⟨add_a, haa⟩ : ∃ x, x = min (am - ea_m) rem_e := ⟨_, rfl⟩
  obtain ⟨add_b, hab⟩ : ∃ x, x = min (bm - eb_m) (rem_e - add_a) := ⟨_, rfl⟩
  obtain ⟨add_c, hac⟩ : ∃ x, x = min (cm - ec_m) (rem_e - add_a - add_b) := ⟨_, rfl⟩
  have hle_a : add_a ≤ am - ea_m := haa ▸ Nat.min_le_left _ _
  have hle_b : add_b ≤ bm - eb_m := hab ▸ Nat.min_le_left _ _
  have hle_c : add_c ≤ cm - ec_m := hac ▸ Nat.min_le_left _ _
  refine ⟨ea_m + add_a, eb_m + add_b, ec_m + add_c,
    Nat.le_add_right _ _, by omega, Nat.le_add_right _ _, by omega, Nat.le_add_right _ _, by omega, ?_⟩
  by_cases h1 : rem_e ≤ am - ea_m
  · have ha' : add_a = rem_e := haa.trans (min_eq_right h1)
    have hb' : add_b = 0 := by rw [hab, ha', Nat.sub_self]; exact min_eq_right (Nat.zero_le _)
    have hc' : add_c = 0 := by rw [hac, ha', hb', Nat.sub_self, Nat.sub_zero]; exact min_eq_right (Nat.zero_le _)
    clear * - ha hb hc hsum hrem h1 ha' hb' hc'; omega
  · have ha' : add_a = am - ea_m := haa.trans (min_eq_left (by omega))
    by_cases h2 : rem_e - add_a ≤ bm - eb_m
    · have hb' : add_b = rem_e - add_a := hab.trans (min_eq_right h2)
      have hc' : add_c = 0 := by rw [hac, hb', Nat.sub_self]; exact min_eq_right (Nat.zero_le _)
      clear * - ha hb hc hsum hrem h1 h2 ha' hb' hc'; omega
    · have hb' : add_b = bm - eb_m := hab.trans (min_eq_left (by omega))
      by_cases h3 : rem_e - add_a - add_b ≤ cm - ec_m
      · have hc' : add_c = rem_e - add_a - add_b := hac.trans (min_eq_right h3)
        clear * - ha hb hc hsum hrem h1 h2 h3 ha' hb' hc'; omega
      · have hc' : add_c = cm - ec_m := hac.trans (min_eq_left (by omega))
        clear * - ha hb hc hsum hrem h1 h2 h3 ha' hb' hc'; omega

/-- Exact pre-fill count computation for `hasC2Theta_pack3_forest`. -/
private lemma pack3_forest_prefill_counts {pe qe te oP oQ oT n m ne : ℕ}
    (hm_eq : oP + oQ + oT = m) (hn_eq : m + ne = n)
    (hpe : oP + 2 ≤ pe) (hqe : oQ + 2 ≤ qe) (hte : oT + 2 ≤ te)
    (hpq : n + 4 ≤ pe + qe) (hpt : n + 4 ≤ pe + te) (hqt : n + 4 ≤ qe + te)
    (htot_ge : 2 * n + 6 ≤ pe + qe + te) :
    ∃ ea0 eb0 ec0 oa0 ob0 oc0 : ℕ,
      ea0 + oa0 = n + 2 - qe ∧ eb0 + ob0 = n + 2 - te ∧ ec0 + oc0 = n + 2 - pe ∧
      oa0 ≤ oP + oT ∧ ob0 ≤ oP + oQ ∧ oc0 ≤ oQ + oT ∧
      ea0 + eb0 + ec0 ≤ ne ∧ oa0 + ob0 + oc0 ≤ m ∧
      eb0 + ec0 ≤ qe - 2 - oQ ∧ ea0 + ec0 ≤ te - 2 - oT ∧ ea0 + eb0 ≤ pe - 2 - oP ∧
      (1 ≤ (n + 2 - qe) + (n + 2 - te) + (n + 2 - pe) → 1 ≤ ne → 1 ≤ ea0 + eb0 + ec0) := by
  obtain ⟨am, ham⟩ : ∃ x, x = n + 2 - qe := ⟨_, rfl⟩
  obtain ⟨bm, hbm⟩ : ∃ x, x = n + 2 - te := ⟨_, rfl⟩
  obtain ⟨cm, hcm⟩ : ∃ x, x = n + 2 - pe := ⟨_, rfl⟩
  obtain ⟨ea_m, hea_m⟩ : ∃ x, x = am - (oP + oT) := ⟨_, rfl⟩
  obtain ⟨eb_m, heb_m⟩ : ∃ x, x = bm - (oP + oQ) := ⟨_, rfl⟩
  obtain ⟨ec_m, hec_m⟩ : ∃ x, x = cm - (oQ + oT) := ⟨_, rfl⟩
  have hsum_min : am + bm + cm ≤ n := by
    clear * - hpe hqe hte hpq hpt hqt htot_ge ham hbm hcm; omega
  have hAB : am + bm ≤ n := by clear * - hqe hte hqt ham hbm; omega
  have hAC : am + cm ≤ n := by clear * - hpe hqe hpq ham hcm; omega
  have hBC : bm + cm ≤ n := by clear * - hpe hte hpt hbm hcm; omega
  have hA_ne : am ≤ ne + (oP + oT) := by clear * - hm_eq hn_eq hqe ham; omega
  have hB_ne : bm ≤ ne + (oP + oQ) := by clear * - hm_eq hn_eq hte hbm; omega
  have hC_ne : cm ≤ ne + (oQ + oT) := by clear * - hm_eq hn_eq hpe hcm; omega
  have he_sum_le : ea_m + eb_m + ec_m ≤ ne := by
    clear * - hm_eq hn_eq hsum_min hAB hAC hBC hA_ne hB_ne hC_ne hea_m heb_m hec_m; omega
  have hea_sub : ea_m ≤ am := by rw [hea_m]; exact Nat.sub_le _ _
  have heb_sub : eb_m ≤ bm := by rw [heb_m]; exact Nat.sub_le _ _
  have hec_sub : ec_m ≤ cm := by rw [hec_m]; exact Nat.sub_le _ _
  rcases pack3_waterfill_sum hea_sub heb_sub hec_sub he_sum_le with
    ⟨ea0, eb0, ec0, hea_ge, hea_le, heb_ge, heb_le, hec_ge, hec_le, htot_e⟩
  have he_le : ea0 + eb0 + ec0 ≤ ne := htot_e.trans_le (Nat.min_le_right _ _)
  refine ⟨ea0, eb0, ec0, am - ea0, bm - eb0, cm - ec0, ?_, ?_, ?_, ?_, ?_, ?_, he_le, ?_, ?_, ?_, ?_, ?_⟩
  · clear * - ham hea_le; omega
  · clear * - hbm heb_le; omega
  · clear * - hcm hec_le; omega
  · clear * - hea_m hea_ge; omega
  · clear * - heb_m heb_ge; omega
  · clear * - hec_m hec_ge; omega
  · clear * - hsum_min hn_eq hea_le heb_le hec_le htot_e; omega
  · clear * - hm_eq hn_eq hqe ham hea_m hea_ge he_le; omega
  · clear * - hm_eq hn_eq hte hbm heb_m heb_ge he_le; omega
  · clear * - hm_eq hn_eq hpe hcm hec_m hec_ge he_le; omega
  · intro h1 h2; clear * - ham hbm hcm htot_e h1 h2; omega

private lemma list_slice4_eq {α : Type*} (L : List α) (a b c : ℕ) :
    L.take a ++ (L.drop a).take b ++ ((L.drop a).drop b).take c ++ ((L.drop a).drop b).drop c = L := by
  simp only [List.append_assoc, List.take_append_drop]

/-- Pre-fill step for `hasC2Theta_pack3_forest` when at least one face minimum is positive. -/
private lemma pack3_forest_step1_pos {α : Type*} (u : α → ℕ)
    (core_o ce : List α) {oP oQ oT uH pe qe te : ℕ}
    (hm_eq : oP + oQ + oT = core_o.length)
    (hpe : oP + 2 ≤ pe) (hqe : oQ + 2 ≤ qe) (hte : oT + 2 ≤ te)
    (hpq : core_o.length + ce.length + 4 ≤ pe + qe)
    (hpt : core_o.length + ce.length + 4 ≤ pe + te)
    (hqt : core_o.length + ce.length + 4 ≤ qe + te)
    (htot : pe + qe + te = 2 * (core_o.length + ce.length) + 6 +
      ((core_o.map u).sum + (ce.map u).sum) + uH)
    (hce_drop2u : ∀ x ∈ ce.drop 1, 2 * u x ≤ (core_o.map u).sum + (ce.map u).sum + 2 * uH)
    (hmins_pos : 1 ≤ (core_o.length + ce.length + 2 - qe) +
      (core_o.length + ce.length + 2 - te) + (core_o.length + ce.length + 2 - pe)) :
    ∃ (Ae0 Be0 Ce0 rem_e Ao0 Bo0 Co0 rem_o : List α),
      (Ae0 ++ Be0 ++ Ce0 ++ rem_e).Perm ce ∧
      (Ao0 ++ Bo0 ++ Co0 ++ rem_o).Perm core_o ∧
      (∀ x ∈ rem_e, 2 * u x ≤ (core_o.map u).sum + (ce.map u).sum + 2 * uH) ∧
      Ao0.length ≤ oP + oT ∧ Bo0.length ≤ oP + oQ ∧ Co0.length ≤ oQ + oT ∧
      core_o.length + ce.length + 2 ≤ qe + (Ao0.length + Ae0.length) ∧
      core_o.length + ce.length + 2 ≤ te + (Bo0.length + Be0.length) ∧
      core_o.length + ce.length + 2 ≤ pe + (Co0.length + Ce0.length) ∧
      Be0.length + Ce0.length ≤ qe - 2 - oQ ∧
      Ae0.length + Ce0.length ≤ te - 2 - oT ∧
      Ae0.length + Be0.length ≤ pe - 2 - oP ∧
      (Ae0.map u).sum + (Ao0.map u).sum + Ae0.length + Ao0.length ≤
        pe + te - (core_o.length + ce.length + 4) ∧
      (Be0.map u).sum + (Bo0.map u).sum + Be0.length + Bo0.length ≤
        pe + qe - (core_o.length + ce.length + 4) ∧
      (Ce0.map u).sum + (Co0.map u).sum + Ce0.length + Co0.length ≤
        qe + te - (core_o.length + ce.length + 4) := by
  have htot_ge : 2 * (core_o.length + ce.length) + 6 ≤ pe + qe + te := by clear * - htot; omega
  rcases pack3_forest_prefill_counts hm_eq rfl hpe hqe hte hpq hpt hqt htot_ge with
    ⟨ea0, eb0, ec0, oa0, ob0, oc0, hA_m, hB_m, hC_m, hoA, hoB, hoC, he_le, ho_le, heBC, heAC, heAB, he_pos⟩
  set Ae0 := ce.take ea0
  set Be0 := (ce.drop ea0).take eb0
  set Ce0 := ((ce.drop ea0).drop eb0).take ec0
  set rem_e := ((ce.drop ea0).drop eb0).drop ec0
  set Ao0 := core_o.take oa0
  set Bo0 := (core_o.drop oa0).take ob0
  set Co0 := ((core_o.drop oa0).drop ob0).take oc0
  set rem_o := ((core_o.drop oa0).drop ob0).drop oc0
  have hce_spl : Ae0 ++ Be0 ++ Ce0 ++ rem_e = ce := list_slice4_eq ce ea0 eb0 ec0
  have hco_spl : Ao0 ++ Bo0 ++ Co0 ++ rem_o = core_o := list_slice4_eq core_o oa0 ob0 oc0
  have hlAe : Ae0.length = ea0 := by
    simp only [Ae0, List.length_take]; clear * - he_le; omega
  have hlBe : Be0.length = eb0 := by
    simp only [Be0, List.length_take, List.length_drop]; clear * - he_le; omega
  have hlCe : Ce0.length = ec0 := by
    simp only [Ce0, List.length_take, List.length_drop]; clear * - he_le; omega
  have hlAo : Ao0.length = oa0 := by
    simp only [Ao0, List.length_take]; clear * - ho_le; omega
  have hlBo : Bo0.length = ob0 := by
    simp only [Bo0, List.length_take, List.length_drop]; clear * - ho_le; omega
  have hlCo : Co0.length = oc0 := by
    simp only [Co0, List.length_take, List.length_drop]; clear * - ho_le; omega
  have hrem_e_2u : ∀ x ∈ rem_e, 2 * u x ≤ (core_o.map u).sum + (ce.map u).sum + 2 * uH := by
    intro x hx
    have hne1 : 1 ≤ ce.length := by
      have hpos : 0 < rem_e.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem hx)
      have hlen_s := congrArg List.length hce_spl
      simp only [List.length_append] at hlen_s; clear * - hpos hlen_s; omega
    have hge1 : 1 ≤ ea0 + eb0 + ec0 := he_pos hmins_pos hne1
    have hrem_eq : rem_e = ce.drop (ea0 + eb0 + ec0) := by simp [rem_e, List.drop_drop, add_assoc]
    have hx_drop1 : x ∈ ce.drop 1 := by
      rw [hrem_eq] at hx
      have hsp : ce.drop 1 = (ce.drop 1).take (ea0 + eb0 + ec0 - 1) ++ ce.drop (ea0 + eb0 + ec0) := by
        have htd := (List.take_append_drop (ea0 + eb0 + ec0 - 1) (ce.drop 1)).symm
        rw [List.drop_drop, show 1 + (ea0 + eb0 + ec0 - 1) = ea0 + eb0 + ec0 by clear * - hge1; omega] at htd
        exact htd
      rw [hsp]; exact List.mem_append.mpr (Or.inr hx)
    exact hce_drop2u x hx_drop1
  have hce_u_le : (Ae0.map u).sum + (Be0.map u).sum + (Ce0.map u).sum ≤ (ce.map u).sum := by
    have hs := congrArg (fun L => (L.map u).sum) hce_spl
    simp only [List.map_append, List.sum_append] at hs; clear * - hs; omega
  have hco_u_le : (Ao0.map u).sum + (Bo0.map u).sum + (Co0.map u).sum ≤ (core_o.map u).sum := by
    have hs := congrArg (fun L => (L.map u).sum) hco_spl
    simp only [List.map_append, List.sum_append] at hs; clear * - hs; omega
  have hA_fit : (Ae0.map u).sum + (Ao0.map u).sum + Ae0.length + Ao0.length ≤
      pe + te - (core_o.length + ce.length + 4) := by
    by_cases h0 : core_o.length + ce.length + 2 - qe = 0
    · have h1 : Ae0 = [] := List.eq_nil_of_length_eq_zero (by clear * - hlAe hA_m h0; omega)
      have h2 : Ao0 = [] := List.eq_nil_of_length_eq_zero (by clear * - hlAo hA_m h0; omega)
      rw [h1, h2]; simp
    · clear * - h0 hpt htot hce_u_le hco_u_le hlAe hlAo hA_m; omega
  have hB_fit : (Be0.map u).sum + (Bo0.map u).sum + Be0.length + Bo0.length ≤
      pe + qe - (core_o.length + ce.length + 4) := by
    by_cases h0 : core_o.length + ce.length + 2 - te = 0
    · have h1 : Be0 = [] := List.eq_nil_of_length_eq_zero (by clear * - hlBe hB_m h0; omega)
      have h2 : Bo0 = [] := List.eq_nil_of_length_eq_zero (by clear * - hlBo hB_m h0; omega)
      rw [h1, h2]; simp
    · clear * - h0 hpq htot hce_u_le hco_u_le hlBe hlBo hB_m; omega
  have hC_fit : (Ce0.map u).sum + (Co0.map u).sum + Ce0.length + Co0.length ≤
      qe + te - (core_o.length + ce.length + 4) := by
    by_cases h0 : core_o.length + ce.length + 2 - pe = 0
    · have h1 : Ce0 = [] := List.eq_nil_of_length_eq_zero (by clear * - hlCe hC_m h0; omega)
      have h2 : Co0 = [] := List.eq_nil_of_length_eq_zero (by clear * - hlCo hC_m h0; omega)
      rw [h1, h2]; simp
    · clear * - h0 hqt htot hce_u_le hco_u_le hlCe hlCo hC_m; omega
  exact ⟨Ae0, Be0, Ce0, rem_e, Ao0, Bo0, Co0, rem_o,
    List.Perm.of_eq hce_spl, List.Perm.of_eq hco_spl, hrem_e_2u,
    hlAo.symm ▸ hoA, hlBo.symm ▸ hoB, hlCo.symm ▸ hoC,
    by clear * - hlAo hlAe hA_m; omega,
    by clear * - hlBo hlBe hB_m; omega,
    by clear * - hlCo hlCe hC_m; omega,
    by clear * - hlBe hlCe heBC; omega,
    by clear * - hlAe hlCe heAC; omega,
    by clear * - hlAe hlBe heAB; omega,
    hA_fit, hB_fit, hC_fit⟩

/-- Pre-fill step for `hasC2Theta_pack3_forest` when all face minimums are zero. -/
private lemma pack3_forest_step1_zero {α : Type*} (u : α → ℕ)
    (core_o ce : List α) {oP oQ oT uH pe qe te : ℕ}
    (hm_eq : oP + oQ + oT = core_o.length)
    (hpq : core_o.length + ce.length + 4 ≤ pe + qe)
    (hpt : core_o.length + ce.length + 4 ≤ pe + te)
    (hqt : core_o.length + ce.length + 4 ≤ qe + te)
    (htot : pe + qe + te = 2 * (core_o.length + ce.length) + 6 +
      ((core_o.map u).sum + (ce.map u).sum) + uH)
    (hce_drop2u : ∀ x ∈ ce.drop 1, 2 * u x ≤ (core_o.map u).sum + (ce.map u).sum + 2 * uH)
    (hce_head : ce = [] ∨ ∃ a t, ce = a :: t ∧
      (2 * u a ≤ (core_o.map u).sum + (ce.map u).sum + 2 * uH ∨
       3 * u a + 1 ≤ (core_o.length + ce.length) +
         2 * ((core_o.map u).sum + (ce.map u).sum) + 2 * uH))
    (hpe_n2 : core_o.length + ce.length + 2 ≤ pe)
    (hqe_n2 : core_o.length + ce.length + 2 ≤ qe)
    (hte_n2 : core_o.length + ce.length + 2 ≤ te) :
    ∃ (Ae0 Be0 Ce0 rem_e Ao0 Bo0 Co0 rem_o : List α),
      (Ae0 ++ Be0 ++ Ce0 ++ rem_e).Perm ce ∧
      (Ao0 ++ Bo0 ++ Co0 ++ rem_o).Perm core_o ∧
      (∀ x ∈ rem_e, 2 * u x ≤ (core_o.map u).sum + (ce.map u).sum + 2 * uH) ∧
      Ao0.length ≤ oP + oT ∧ Bo0.length ≤ oP + oQ ∧ Co0.length ≤ oQ + oT ∧
      core_o.length + ce.length + 2 ≤ qe + (Ao0.length + Ae0.length) ∧
      core_o.length + ce.length + 2 ≤ te + (Bo0.length + Be0.length) ∧
      core_o.length + ce.length + 2 ≤ pe + (Co0.length + Ce0.length) ∧
      Be0.length + Ce0.length ≤ qe - 2 - oQ ∧
      Ae0.length + Ce0.length ≤ te - 2 - oT ∧
      Ae0.length + Be0.length ≤ pe - 2 - oP ∧
      (Ae0.map u).sum + (Ao0.map u).sum + Ae0.length + Ao0.length ≤
        pe + te - (core_o.length + ce.length + 4) ∧
      (Be0.map u).sum + (Bo0.map u).sum + Be0.length + Bo0.length ≤
        pe + qe - (core_o.length + ce.length + 4) ∧
      (Ce0.map u).sum + (Co0.map u).sum + Ce0.length + Co0.length ≤
        qe + te - (core_o.length + ce.length + 4) := by
  rcases hce_head with hnil | ⟨a, t_e, hce_eq, ha_ok⟩
  · refine ⟨[], [], [], [], [], [], [], core_o, by simp [hnil], by simp, by simp,
      by simp, by simp, by simp, by clear * - hqe_n2; omega, by clear * - hte_n2; omega,
      by clear * - hpe_n2; omega, by simp, by simp, by simp, by simp, by simp, by simp⟩
  · by_cases ha_sm : 2 * u a ≤ (core_o.map u).sum + (ce.map u).sum + 2 * uH
    · refine ⟨[], [], [], ce, [], [], [], core_o, by simp, by simp, ?_,
        by simp, by simp, by simp, by clear * - hqe_n2; omega, by clear * - hte_n2; omega,
        by clear * - hpe_n2; omega, by simp, by simp, by simp, by simp, by simp, by simp⟩
      intro x hx; rw [hce_eq] at hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact ha_sm
      · exact hce_drop2u x (by rw [hce_eq]; simpa using hm)
    · have ha_3 : 3 * u a + 1 ≤ (core_o.length + ce.length) +
          2 * ((core_o.map u).sum + (ce.map u).sum) + 2 * uH := ha_ok.resolve_left ha_sm
      have hne_ge1 : 1 ≤ ce.length := by rw [hce_eq]; simp
      have hpe3 : 1 ≤ pe - 2 - oP := by clear * - hm_eq hne_ge1 hpe_n2; omega
      have hqe3 : 1 ≤ qe - 2 - oQ := by clear * - hm_eq hne_ge1 hqe_n2; omega
      have hte3 : 1 ≤ te - 2 - oT := by clear * - hm_eq hne_ge1 hte_n2; omega
      have hfit : u a + 1 ≤ pe + te - (core_o.length + ce.length + 4) ∨
          u a + 1 ≤ pe + qe - (core_o.length + ce.length + 4) ∨
          u a + 1 ≤ qe + te - (core_o.length + ce.length + 4) := by
        clear * - hpq hpt hqt htot ha_3; omega
      have ht_2u : ∀ x ∈ t_e, 2 * u x ≤ (core_o.map u).sum + (ce.map u).sum + 2 * uH := fun x hx =>
        hce_drop2u x (by rw [hce_eq]; simpa using hx)
      rcases hfit with hfA | hfB | hfC
      · exact ⟨[a], [], [], t_e, [], [], [], core_o, by simp [hce_eq], by simp, ht_2u,
          by simp, by simp, by simp, by clear * - hqe_n2; omega, by clear * - hte_n2; omega,
          by clear * - hpe_n2; omega, by simp, by simp [hte3], by simp [hpe3],
          by simpa using hfA, by simp, by simp⟩
      · exact ⟨[], [a], [], t_e, [], [], [], core_o, by simp [hce_eq], by simp, ht_2u,
          by simp, by simp, by simp, by clear * - hqe_n2; omega, by clear * - hte_n2; omega,
          by clear * - hpe_n2; omega, by simp [hqe3], by simp, by simp [hpe3],
          by simp, by simpa using hfB, by simp⟩
      · exact ⟨[], [], [a], t_e, [], [], [], core_o, by simp [hce_eq], by simp, ht_2u,
          by simp, by simp, by simp, by clear * - hqe_n2; omega, by clear * - hte_n2; omega,
          by clear * - hpe_n2; omega, by simp [hqe3], by simp [hte3], by simp,
          by simp, by simp, by simpa using hfC⟩

/-- Complete 3-bin Forest-Theta packing theorem (`hasC2Theta_pack3_forest`). -/
private lemma hasC2Theta_pack3_forest {α : Type*} [DecidableEq α] (u : α → ℕ)
    (core_o core_e : List α) {oP oQ oT uH pe qe te : ℕ}
    (hm_eq : oP + oQ + oT = core_o.length)
    (hpe : oP + 2 ≤ pe) (hqe : oQ + 2 ≤ qe) (hte : oT + 2 ≤ te)
    (hpq : core_o.length + core_e.length + 4 ≤ pe + qe)
    (hpt : core_o.length + core_e.length + 4 ≤ pe + te)
    (hqt : core_o.length + core_e.length + 4 ≤ qe + te)
    (htot : pe + qe + te = 2 * (core_o.length + core_e.length) + 6 +
      ((core_o.map u).sum + (core_e.map u).sum) + uH)
    (ho_2u : ∀ x ∈ core_o, 2 * u x ≤ uH)
    (he_max : core_e = [] ∨ ∃ a ∈ core_e, (∀ x ∈ core_e, u x ≤ u a) ∧
      (2 * u a ≤ (core_o.map u).sum + (core_e.map u).sum + 2 * uH ∨
       3 * u a + 1 ≤ (core_o.length + core_e.length) +
         2 * ((core_o.map u).sum + (core_e.map u).sum) + 2 * uH)) :
    ∃ Ao Bo Co Ae Be Ce : List α,
      (Ao ++ Bo ++ Co).Perm core_o ∧ (Ae ++ Be ++ Ce).Perm core_e ∧
      Ao.length ≤ oP + oT ∧ Bo.length ≤ oP + oQ ∧ Co.length ≤ oQ + oT ∧
      core_o.length + core_e.length + 2 ≤ qe + (Ao.length + Ae.length) ∧
      core_o.length + core_e.length + 2 ≤ te + (Bo.length + Be.length) ∧
      core_o.length + core_e.length + 2 ≤ pe + (Co.length + Ce.length) ∧
      ((Ao ++ Ae).map u).sum + (Ao.length + Ae.length) ≤ pe + te - (core_o.length + core_e.length + 4) ∧
      ((Bo ++ Be).map u).sum + (Bo.length + Be.length) ≤ pe + qe - (core_o.length + core_e.length + 4) ∧
      ((Co ++ Ce).map u).sum + (Co.length + Ce.length) ≤ qe + te - (core_o.length + core_e.length + 4) := by
  have hex_e' : ∃ ce : List α, ce.Perm core_e ∧
      (∀ x ∈ ce.drop 1, 2 * u x ≤ (core_o.map u).sum + (ce.map u).sum + 2 * uH) ∧
      (ce = [] ∨ ∃ a t, ce = a :: t ∧
        (2 * u a ≤ (core_o.map u).sum + (ce.map u).sum + 2 * uH ∨
         3 * u a + 1 ≤ (core_o.length + ce.length) +
           2 * ((core_o.map u).sum + (ce.map u).sum) + 2 * uH)) := by
    rcases he_max with rfl | ⟨a, ha_in, ha_max, ha_bd⟩
    · exact ⟨[], List.Perm.refl _, by simp, Or.inl rfl⟩
    · have hp_a : (a :: core_e.erase a).Perm core_e := (List.perm_cons_erase ha_in).symm
      have hlen_a : (a :: core_e.erase a).length = core_e.length := hp_a.length_eq
      have hsum_a : ((a :: core_e.erase a).map u).sum = (core_e.map u).sum := (hp_a.map u).sum_eq
      refine ⟨a :: core_e.erase a, hp_a, ?_, Or.inr ⟨a, core_e.erase a, rfl, ?_⟩⟩
      · intro x hx
        simp only [List.drop_succ_cons, List.drop_zero] at hx
        have h1 : u x ≤ u a := ha_max x (List.mem_of_mem_erase hx)
        have hle : u x ≤ ((core_e.erase a).map u).sum := List.le_sum_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩)
        simp only [List.map_cons, List.sum_cons] at hsum_a ⊢; clear * - h1 hle; omega
      · rw [hlen_a, hsum_a]; exact ha_bd
  rcases hex_e' with ⟨ce, hce_perm, hce_drop2u, hce_head⟩
  have hce_len : ce.length = core_e.length := hce_perm.length_eq
  have hce_sum : (ce.map u).sum = (core_e.map u).sum := (hce_perm.map u).sum_eq
  have hpq' : core_o.length + ce.length + 4 ≤ pe + qe := hce_len.symm ▸ hpq
  have hpt' : core_o.length + ce.length + 4 ≤ pe + te := hce_len.symm ▸ hpt
  have hqt' : core_o.length + ce.length + 4 ≤ qe + te := hce_len.symm ▸ hqt
  have htot' : pe + qe + te = 2 * (core_o.length + ce.length) + 6 +
      ((core_o.map u).sum + (ce.map u).sum) + uH := by rw [hce_len, hce_sum]; exact htot
  have hstep1 :=
    if hmins_pos : 1 ≤ (core_o.length + ce.length + 2 - qe) +
        (core_o.length + ce.length + 2 - te) + (core_o.length + ce.length + 2 - pe) then
      pack3_forest_step1_pos u core_o ce hm_eq hpe hqe hte hpq' hpt' hqt' htot' hce_drop2u hmins_pos
    else
      pack3_forest_step1_zero u core_o ce hm_eq hpq' hpt' hqt' htot' hce_drop2u hce_head
        (by clear * - hmins_pos; omega) (by clear * - hmins_pos; omega) (by clear * - hmins_pos; omega)
  rcases hstep1 with ⟨Ae0, Be0, Ce0, rem_e, Ao0, Bo0, Co0, rem_o, hPe0, hPo0, hrem_e_2u,
    hoA0, hoB0, hoC0, hminA, hminB, hminC, heBC, heAC, heAB, hA0, hB0, hC0⟩
  have hlen_e0 : rem_e.length + Ae0.length + Be0.length + Ce0.length = ce.length := by
    have hl := hPe0.length_eq; simp only [List.length_append] at hl; clear * - hl; omega
  have hlen_o0 : rem_o.length + Ao0.length + Bo0.length + Co0.length = core_o.length := by
    have hl := hPo0.length_eq; simp only [List.length_append] at hl; clear * - hl; omega
  have hsum_e0 : (rem_e.map u).sum + (Ae0.map u).sum + (Be0.map u).sum + (Ce0.map u).sum = (ce.map u).sum := by
    have hs := (hPe0.map u).sum_eq; simp only [List.map_append, List.sum_append] at hs; clear * - hs; omega
  have hsum_o0 : (rem_o.map u).sum + (Ao0.map u).sum + (Bo0.map u).sum + (Co0.map u).sum = (core_o.map u).sum := by
    have hs := (hPo0.map u).sum_eq; simp only [List.map_append, List.sum_append] at hs; clear * - hs; omega
  have hrem_o_2u : ∀ x ∈ rem_o, 2 * u x ≤ uH := fun x hx =>
    ho_2u x (hPo0.mem_iff.mp (List.mem_append.mpr (Or.inr hx)))
  rcases pack3_odd_loop u hm_eq (Nat.le_add_right _ _) hpe hqe hte hpq' hpt' hqt' htot'
      (by clear * - hlen_e0; omega) heBC heAC heAB rem_o Ao0 Bo0 Co0 hlen_o0 hrem_o_2u hoA0 hoB0 hoC0
      (by clear * - hsum_e0 hsum_o0; omega) hA0 hB0 hC0 with
    ⟨Ao, Bo, Co, hPo1, hlAo, hlBo, hlCo, hOA, hOB, hOC, hA1, hB1, hC1⟩
  have hPo_final : (Ao ++ Bo ++ Co).Perm core_o := by
    refine hPo1.trans ?_
    have hrot : (rem_o ++ Ao0 ++ Bo0 ++ Co0).Perm (Ao0 ++ Bo0 ++ Co0 ++ rem_o) := by
      apply Multiset.coe_eq_coe.mp; simp only [← Multiset.coe_add]; ac_rfl
    exact hrot.trans hPo0
  have hlen_o1 : Ao.length + Bo.length + Co.length = core_o.length := by
    have hl := hPo_final.length_eq; simp only [List.length_append] at hl; exact hl
  have hsum_o1 : (Ao.map u).sum + (Bo.map u).sum + (Co.map u).sum = (core_o.map u).sum := by
    have hs := (hPo_final.map u).sum_eq; simp only [List.map_append, List.sum_append] at hs; exact hs
  have hMsum' : (pe + te - (core_o.length + ce.length + 4) - ((Ao.map u).sum + Ao.length)) +
      (pe + qe - (core_o.length + ce.length + 4) - ((Bo.map u).sum + Bo.length)) +
      (qe + te - (core_o.length + ce.length + 4) - ((Co.map u).sum + Co.length)) =
      ce.length + (ce.map u).sum + ((core_o.map u).sum + (ce.map u).sum) + 2 * uH := by
    clear * - hpq' hpt' hqt' htot' hlen_o1 hsum_o1 hA1 hB1 hC1; omega
  rcases pack3_even_loop u hMsum' rem_e Ae0 Be0 Ce0 hlen_e0 hsum_e0 hrem_e_2u
      (by clear * - hA1; omega) (by clear * - hB1; omega) (by clear * - hC1; omega) with
    ⟨Ae, Be, Ce, hPe1, hlAe, hlBe, hlCe, hAe1, hBe1, hCe1⟩
  have hPe_final : (Ae ++ Be ++ Ce).Perm core_e := by
    refine hPe1.trans ?_
    have hrot : (rem_e ++ Ae0 ++ Be0 ++ Ce0).Perm (Ae0 ++ Be0 ++ Ce0 ++ rem_e) := by
      apply Multiset.coe_eq_coe.mp; simp only [← Multiset.coe_add]; ac_rfl
    exact (hrot.trans hPe0).trans hce_perm
  refine ⟨Ao, Bo, Co, Ae, Be, Ce, hPo_final, hPe_final, hOA, hOB, hOC,
    by clear * - hce_len hminA hlAo hlAe; omega,
    by clear * - hce_len hminB hlBo hlBe; omega,
    by clear * - hce_len hminC hlCo hlCe; omega, ?_, ?_, ?_⟩
  · simp only [List.map_append, List.sum_append]; clear * - hce_len hA1 hAe1; omega
  · simp only [List.map_append, List.sum_append]; clear * - hce_len hB1 hBe1; omega
  · simp only [List.map_append, List.sum_append]; clear * - hce_len hC1 hCe1; omega

private lemma pair_list_forest_ids (L : List (ℕ × ℕ)) (hL : ∀ pr ∈ L, 1 ≤ pr.1 ∧ pr.1 ≤ pr.2) :
    (L.map Prod.fst).sum + ((L.map Prod.fst).filter (fun x => decide (Odd x))).length =
      2 * L.length + 2 * (L.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum ∧
    (L.map Prod.snd).sum = (L.map Prod.fst).sum + (L.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum ∧
    List.Forall₂ (· ≤ ·) (L.map Prod.fst) (L.map Prod.snd) ∧
    ((L.map Prod.fst).map (fun x => (x - 1) / 2)).sum = (L.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum := by
  refine ⟨?_, ?_, ?_, by simp [List.map_map, Function.comp_def]⟩
  · induction L with
    | nil => simp
    | cons pr prs ih =>
      have h1 := hL pr (by simp); have h2 := ih (fun q hq => hL q (by simp [hq]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
      by_cases ho : Odd pr.1
      · simp only [decide_eq_true ho, ↓reduceIte, List.length_cons]
        rcases ho with ⟨k, hk⟩; omega
      · simp only [decide_eq_false ho, Bool.false_eq_true, ↓reduceIte]
        rcases Nat.not_odd_iff_even.mp ho with ⟨k, hk⟩; omega
  · induction L with
    | nil => simp
    | cons pr prs ih =>
      have h1 := hL pr (by simp); have h2 := ih (fun q hq => hL q (by simp [hq]))
      simp only [List.map_cons, List.sum_cons]; omega
  · induction L with
    | nil => simp
    | cons pr prs ih => exact List.Forall₂.cons (hL pr (by simp)).2 (ih (fun q hq => hL q (by simp [hq])))

private lemma pair_list_core_odd_ids (L : List (ℕ × ℕ)) (hL : ∀ pr ∈ L, Odd pr.1 ∧ 3 ≤ pr.1 ∧ pr.1 ≤ pr.2) :
    (L.map Prod.fst).sum = 3 * L.length + 2 * (L.map (fun pr : ℕ × ℕ => (pr.1 - 3) / 2)).sum ∧
    (L.map Prod.snd).sum = (L.map Prod.fst).sum + (L.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum ∧
    (L.map (fun pr : ℕ × ℕ => (pr.1 - 3) / 2 + (pr.2 - pr.1))).sum =
      (L.map (fun pr : ℕ × ℕ => (pr.1 - 3) / 2)).sum + (L.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum := by
  induction L with
  | nil => simp
  | cons pr prs ih =>
    have h1 := hL pr (by simp); have h2 := ih (fun q hq => hL q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rcases h1.1 with ⟨k, hk⟩; refine ⟨by omega, by omega, by omega⟩

private lemma pair_list_core_even_ids (L : List (ℕ × ℕ)) (hL : ∀ pr ∈ L, Even pr.1 ∧ 2 ≤ pr.1 ∧ pr.1 ≤ pr.2) :
    (L.map Prod.fst).sum = 2 * L.length + 2 * (L.map (fun pr : ℕ × ℕ => (pr.1 - 2) / 2)).sum ∧
    (L.map Prod.snd).sum = (L.map Prod.fst).sum + (L.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum ∧
    (L.map (fun pr : ℕ × ℕ => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum =
      (L.map (fun pr : ℕ × ℕ => (pr.1 - 2) / 2)).sum + (L.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum := by
  induction L with
  | nil => simp
  | cons pr prs ih =>
    have h1 := hL pr (by simp); have h2 := ih (fun q hq => hL q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rcases h1.1 with ⟨k, hk⟩; refine ⟨by omega, by omega, by omega⟩

private def pairWeightTheta (pr : ℕ × ℕ) : ℕ :=
  (pr.1 - (if Odd pr.1 then 3 else 2)) / 2 + (pr.2 - pr.1)

private lemma pair_list_core_split_props (Lo Le : List (ℕ × ℕ))
    (hLo : ∀ pr ∈ Lo, Odd pr.1 ∧ 3 ≤ pr.1 ∧ pr.1 ≤ pr.2)
    (hLe : ∀ pr ∈ Le, Even pr.1 ∧ 2 ≤ pr.1 ∧ pr.1 ≤ pr.2) :
    (((Lo ++ Le).map Prod.fst).map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum +
      (((Lo ++ Le).map Prod.snd).sum - ((Lo ++ Le).map Prod.fst).sum) =
      ((Lo ++ Le).map pairWeightTheta).sum ∧
    (((Lo ++ Le).map Prod.fst).filter (fun x => decide (Odd x))).length = Lo.length ∧
    List.Forall₂ (· ≤ ·) ((Lo ++ Le).map Prod.fst) ((Lo ++ Le).map Prod.snd) ∧
    (∀ x ∈ (Lo ++ Le).map Prod.fst, 2 ≤ x) ∧
    ((Lo ++ Le).map Prod.snd).sum - ((Lo ++ Le).map Prod.fst).sum =
      ((Lo ++ Le).map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum := by
  have hpair : ∀ M : List (ℕ × ℕ), (∀ pr ∈ M, 2 ≤ pr.1 ∧ pr.1 ≤ pr.2) →
      ((M.map Prod.fst).map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum +
        ((M.map Prod.snd).sum - (M.map Prod.fst).sum) =
        (M.map pairWeightTheta).sum ∧
      List.Forall₂ (· ≤ ·) (M.map Prod.fst) (M.map Prod.snd) ∧
      (M.map Prod.snd).sum - (M.map Prod.fst).sum = (M.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum := by
    intro M hM; induction M with
    | nil => simp
    | cons pr prs ih =>
      have h1 := hM pr (by simp); have h2 := ih (fun q hq => hM q (by simp [hq]))
      have hsle := forall₂_le_sum_le h2.2.1
      refine ⟨?_, List.Forall₂.cons h1.2 h2.2.1, ?_⟩
      · simp only [List.map_cons, List.sum_cons, pairWeightTheta]; omega
      · simp only [List.map_cons, List.sum_cons]; omega
  have h1 := hpair (Lo ++ Le) (fun pr hpr => by
    rcases List.mem_append.mp hpr with h | h
    · exact ⟨by have := (hLo pr h).2.1; omega, (hLo pr h).2.2⟩
    · exact ⟨(hLe pr h).2.1, (hLe pr h).2.2⟩)
  have h2 : (((Lo ++ Le).map Prod.fst).filter (fun x => decide (Odd x))).length = Lo.length := by
    rw [List.map_append, List.filter_append, List.length_append]
    have hf1 : (Lo.map Prod.fst).filter (fun x => decide (Odd x)) = Lo.map Prod.fst :=
      List.filter_eq_self.mpr fun x hx => by
        rcases List.mem_map.mp hx with ⟨pr, hpr, rfl⟩; exact decide_eq_true (hLo pr hpr).1
    have hf2 : (Le.map Prod.fst).filter (fun x => decide (Odd x)) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx => by
        rcases List.mem_map.mp hx with ⟨pr, hpr, rfl⟩
        simp [Nat.not_odd_iff_even.mpr (hLe pr hpr).1]
    rw [hf1, hf2]; simp
  refine ⟨h1.1, h2, h1.2.1, fun x hx => ?_, h1.2.2⟩
  rcases List.mem_map.mp hx with ⟨pr, hpr, rfl⟩
  rcases List.mem_append.mp hpr with h | h
  · have := (hLo pr h).2.1; omega
  · exact (hLe pr h).2.1

/-- Pure `ℕ` arithmetic helper for `hasC2Theta_forest_of_shrink`: derives `hs_eq` and `htot_pe`. -/
private lemma forest_of_shrink_arith
    {d p q t s r h1_s h1 h2_s h2 card_c lco lce lP lQ lT oP oQ oT
     wco wce wP wQ wT dco dce dP dQ dT
     sP1 sQ1 sT1 sco1 sce1 sP2 sQ2 sT2 sco2 sce2 : ℕ}
    (hh1_odd : Odd h1_s ∧ 3 ≤ h1_s) (hh2_odd : Odd h2_s ∧ 3 ≤ h2_s)
    (hh1_le : h1_s ≤ h1) (hh2_le : h2_s ≤ h2)
    (hP1 : sP1 + oP = 2 * lP + 2 * wP) (hP2 : sP2 = sP1 + dP)
    (hQ1 : sQ1 + oQ = 2 * lQ + 2 * wQ) (hQ2 : sQ2 = sQ1 + dQ)
    (hT1 : sT1 + oT = 2 * lT + 2 * wT) (hT2 : sT2 = sT1 + dT)
    (hco1 : sco1 = 3 * lco + 2 * wco) (hco2 : sco2 = sco1 + dco)
    (hce1 : sce1 = 2 * lce + 2 * wce) (hce2 : sce2 = sce1 + dce)
    (ho_eq : oP + oQ + oT = lco)
    (hcard : card_c = 2 + lco + lce + lP + lQ + lT)
    (hsum : d = h1 + h2 + sco2 + sce2 + sP2 + sQ2 + sT2)
    (hd_eq : p + q + t + s = d) (hcard_d : 2 * (card_c + s) + r + 2 = d)
    (hr_eq : dco + dce + dP + dQ + dT + (h1 - h1_s) + (h2 - h2_s) = r)
    (hpe_ge : 2 * lP + wP + dP ≤ p) (hqe_ge : 2 * lQ + wQ + dQ ≤ q) (hte_ge : 2 * lT + wT + dT ≤ t) :
    wco + wce + wP + wQ + wT + (h1_s - 3) / 2 + (h2_s - 3) / 2 = s ∧
    (p - (2 * lP + wP + dP)) + (q - (2 * lQ + wQ + dQ)) + (t - (2 * lT + wT + dT)) =
      2 * (lco + lce) + 6 + ((wco + dco) + (wce + dce)) +
      ((h1_s - 3) / 2 + (h2_s - 3) / 2 + (h1 - h1_s) + (h2 - h2_s)) := by
  have hh1_e : h1 = 3 + 2 * ((h1_s - 3) / 2) + (h1 - h1_s) := by
    rcases hh1_odd.1 with ⟨k, hk⟩; have h3 := hh1_odd.2; clear * - hk h3 hh1_le; omega
  have hh2_e : h2 = 3 + 2 * ((h2_s - 3) / 2) + (h2 - h2_s) := by
    rcases hh2_odd.1 with ⟨k, hk⟩; have h3 := hh2_odd.2; clear * - hk h3 hh2_le; omega
  have hfst_sum : sP2 + sQ2 + sT2 + sco2 + sce2 =
      2 * (lP + lQ + lT + lco + lce) + 2 * (wP + wQ + wT + wco + wce) + (dP + dQ + dT + dco + dce) := by
    clear * - hP1 hP2 hQ1 hQ2 hT1 hT2 hco1 hco2 hce1 hce2 ho_eq; omega
  have hs_eq : wco + wce + wP + wQ + wT + (h1_s - 3) / 2 + (h2_s - 3) / 2 = s := by
    clear * - hh1_e hh2_e hfst_sum hcard hsum hcard_d hr_eq; omega
  refine ⟨hs_eq, ?_⟩
  clear * - hd_eq hcard hcard_d hr_eq hs_eq hpe_ge hqe_ge hte_ge; omega

/-- Thin `HasC2Theta.cast_params` wrapper around `hasC2Theta_of_box` on abstract parameters. -/
private lemma hasC2Theta_of_box_cast
    {d p q t s r a b c h1_s h1 h2_s h2 Rp Rq Rt : ℕ}
    {bA_s bA bB_s bB bC_s bC bP_s bP bQ_s bQ bT_s bT : List ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hAlen : bA_s.length = a - 1) (hBlen : bB_s.length = b - 1) (hClen : bC_s.length = c - 1)
    (hh1_odd : Odd h1_s ∧ 3 ≤ h1_s) (hh2_odd : Odd h2_s ∧ 3 ≤ h2_s)
    (hh1_le : h1_s ≤ h1) (hh2_le : h2_s ≤ h2)
    (hA2 : ∀ x ∈ bA_s, 2 ≤ x) (hB2 : ∀ x ∈ bB_s, 2 ≤ x) (hC2 : ∀ x ∈ bC_s, 2 ≤ x)
    (hP1 : ∀ x ∈ bP_s, 1 ≤ x) (hQ1 : ∀ x ∈ bQ_s, 1 ≤ x) (hT1 : ∀ x ∈ bT_s, 1 ≤ x)
    (hP_odd : bP_s ≠ [] → ∃ x ∈ bP_s, Odd x)
    (hQ_odd : bQ_s ≠ [] → ∃ x ∈ bQ_s, Odd x)
    (hT_odd : bT_s ≠ [] → ∃ x ∈ bT_s, Odd x)
    (hA_le : List.Forall₂ (· ≤ ·) bA_s bA) (hB_le : List.Forall₂ (· ≤ ·) bB_s bB)
    (hC_le : List.Forall₂ (· ≤ ·) bC_s bC) (hP_le : List.Forall₂ (· ≤ ·) bP_s bP)
    (hQ_le : List.Forall₂ (· ≤ ·) bQ_s bQ) (hT_le : List.Forall₂ (· ≤ ·) bT_s bT)
    (hoA : (bA_s.filter (fun x => decide (Odd x))).length ≤
      (bP_s.filter (fun x => decide (Odd x))).length + (bT_s.filter (fun x => decide (Odd x))).length)
    (hoB : (bB_s.filter (fun x => decide (Odd x))).length ≤
      (bP_s.filter (fun x => decide (Odd x))).length + (bQ_s.filter (fun x => decide (Odd x))).length)
    (hoC : (bC_s.filter (fun x => decide (Odd x))).length ≤
      (bQ_s.filter (fun x => decide (Odd x))).length + (bT_s.filter (fun x => decide (Odd x))).length)
    (ho_eq : (bA_s.filter (fun x => decide (Odd x))).length +
      (bB_s.filter (fun x => decide (Odd x))).length +
      (bC_s.filter (fun x => decide (Odd x))).length =
      (bP_s.filter (fun x => decide (Odd x))).length +
      (bQ_s.filter (fun x => decide (Odd x))).length +
      (bT_s.filter (fun x => decide (Odd x))).length)
    (huA : (bA_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum + (bA.sum - bA_s.sum) ≤ Rp + Rt)
    (huB : (bB_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum + (bB.sum - bB_s.sum) ≤ Rp + Rq)
    (huC : (bC_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum + (bC.sum - bC_s.sum) ≤ Rq + Rt)
    (hR_eq : Rp + Rq + Rt =
      ((bA_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum +
       (bB_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum +
       (bC_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum +
       (h1_s - 3) / 2 + (h2_s - 3) / 2) +
      ((bA.sum - bA_s.sum) + (bB.sum - bB_s.sum) + (bC.sum - bC_s.sum) +
       (h1 - h1_s) + (h2 - h2_s)))
    (hp_f : (a + b) + 2 * bP_s.length + (bP_s.map (fun x => (x - 1) / 2)).sum + (bP.sum - bP_s.sum) + Rp = p)
    (hq_f : (b + c) + 2 * bQ_s.length + (bQ_s.map (fun x => (x - 1) / 2)).sum + (bQ.sum - bQ_s.sum) + Rq = q)
    (ht_f : (c + a) + 2 * bT_s.length + (bT_s.map (fun x => (x - 1) / 2)).sum + (bT.sum - bT_s.sum) + Rt = t)
    (hs_f : (bP_s.map (fun x => (x - 1) / 2)).sum + (bQ_s.map (fun x => (x - 1) / 2)).sum +
      (bT_s.map (fun x => (x - 1) / 2)).sum +
      ((bA_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum +
       (bB_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum +
       (bC_s.map (fun x => (x - (if Odd x then 3 else 2)) / 2)).sum +
       (h1_s - 3) / 2 + (h2_s - 3) / 2) = s)
    (hr_f : (bP.sum - bP_s.sum) + (bQ.sum - bQ_s.sum) + (bT.sum - bT_s.sum) +
      ((bA.sum - bA_s.sum) + (bB.sum - bB_s.sum) + (bC.sum - bC_s.sum) +
       (h1 - h1_s) + (h2 - h2_s)) = r)
    (hd_eq : p + q + t + s = d) :
    HasC2Theta d p q t s r h1 h2 bA bB bC bP bQ bT := by
  have htheta := hasC2Theta_of_box ha hb hc hAlen hBlen hClen hh1_odd hh2_odd hh1_le hh2_le
    hA2 hB2 hC2 hP1 hQ1 hT1 hP_odd hQ_odd hT_odd hA_le hB_le hC_le hP_le hQ_le hT_le
    hoA hoB hoC ho_eq huA huB huC hR_eq
  dsimp only at htheta
  exact htheta.cast_params
    ((congr (congrArg (· + ·) (congr (congrArg (· + ·) (congr (congrArg (· + ·) hp_f) hq_f)) ht_f)) hs_f).trans hd_eq)
    hp_f hq_f ht_f hs_f hr_f rfl rfl

/-- Pure `ℕ` arithmetic step for `forest_of_shrink_step2`: computes `(Rp, Rq, Rt)` and all 9 box-cast equations. -/
private lemma forest_of_shrink_box_arith
    {p q t s r pe qe te cP cQ cT
     lA lB lC lco lce lP lQ lT
     wA wB wC dA dB dC uA uB uC uco uce wco wce dco dce
     wP wQ wT dP dQ dT wh1 wh2 dh1 dh2 : ℕ}
    (hlen : lA + lB + lC = lco + lce)
    (hcP : cP = 2 * lP + wP + dP) (hcQ : cQ = 2 * lQ + wQ + dQ) (hcT : cT = 2 * lT + wT + dT)
    (hpe : pe + cP = p) (hqe : qe + cQ = q) (hte : te + cT = t)
    (hpq : lco + lce + 4 ≤ pe + qe) (hpt : lco + lce + 4 ≤ pe + te) (hqt : lco + lce + 4 ≤ qe + te)
    (htot : pe + qe + te = 2 * (lco + lce) + 6 + (uco + uce) + (wh1 + wh2 + dh1 + dh2))
    (hAl : lco + lce + 2 ≤ qe + lA) (hBl : lco + lce + 2 ≤ te + lB) (hCl : lco + lce + 2 ≤ pe + lC)
    (hAu : uA + lA ≤ pe + te - (lco + lce + 4))
    (hBu : uB + lB ≤ pe + qe - (lco + lce + 4))
    (hCu : uC + lC ≤ qe + te - (lco + lce + 4))
    (hAu_eq : wA + dA = uA) (hBu_eq : wB + dB = uB) (hCu_eq : wC + dC = uC)
    (hsum_u : uA + uB + uC = uco + uce) (hsum_d : dA + dB + dC = dco + dce)
    (huco : uco = wco + dco) (huce : uce = wce + dce)
    (hs_eq : wco + wce + wP + wQ + wT + wh1 + wh2 = s)
    (hr_eq : dco + dce + dP + dQ + dT + dh1 + dh2 = r) :
    ∃ Rp Rq Rt : ℕ,
      wA + dA ≤ Rp + Rt ∧ wB + dB ≤ Rp + Rq ∧ wC + dC ≤ Rq + Rt ∧
      Rp + Rq + Rt = (wA + wB + wC + wh1 + wh2) + (dA + dB + dC + dh1 + dh2) ∧
      ((lA + 1) + (lB + 1)) + 2 * lP + wP + dP + Rp = p ∧
      ((lB + 1) + (lC + 1)) + 2 * lQ + wQ + dQ + Rq = q ∧
      ((lC + 1) + (lA + 1)) + 2 * lT + wT + dT + Rt = t ∧
      wP + wQ + wT + (wA + wB + wC + wh1 + wh2) = s ∧
      dP + dQ + dT + (dA + dB + dC + dh1 + dh2) = r := by
  have hab : (lA + 1) + (lB + 1) ≤ pe := by clear * - hlen hCl; omega
  have hbc : (lB + 1) + (lC + 1) ≤ qe := by clear * - hlen hAl; omega
  have hca : (lC + 1) + (lA + 1) ≤ te := by clear * - hlen hBl; omega
  refine ⟨pe - ((lA + 1) + (lB + 1)), qe - ((lB + 1) + (lC + 1)), te - ((lC + 1) + (lA + 1)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear * - hlen hab hca hpt hAu hAu_eq; omega
  · clear * - hlen hab hbc hpq hBu hBu_eq; omega
  · clear * - hlen hbc hca hqt hCu hCu_eq; omega
  · clear * - hlen hab hbc hca htot hAu_eq hBu_eq hCu_eq hsum_u; omega
  · clear * - hab hcP hpe; omega
  · clear * - hbc hcQ hqe; omega
  · clear * - hca hcT hte; omega
  · clear * - hAu_eq hBu_eq hCu_eq hsum_u hsum_d huco huce hs_eq; omega
  · clear * - hsum_d hr_eq; omega

private lemma pair_list_fst_ge1 (L : List (ℕ × ℕ)) (hL : ∀ pr ∈ L, 1 ≤ pr.1 ∧ pr.1 ≤ pr.2) :
    ∀ x ∈ L.map Prod.fst, 1 ≤ x := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨pr, hpr, rfl⟩
  exact (hL pr hpr).1

private lemma pair_list_fst_odd_of_ne (L : List (ℕ × ℕ)) (hL : L ≠ [] → ∃ pr ∈ L, Odd pr.1) :
    L.map Prod.fst ≠ [] → ∃ x ∈ L.map Prod.fst, Odd x := by
  intro hne
  have hLne : L ≠ [] := fun h0 => hne (by rw [h0]; rfl)
  rcases hL hLne with ⟨pr, hpr, ho⟩
  exact ⟨pr.1, List.mem_map.mpr ⟨pr, hpr, rfl⟩, ho⟩

private lemma list_perm_merge3_snd {α β : Type*} (f : α → β)
    {Ao Bo Co Ae Be Ce core_o core_e fP fQ fT : List α}
    (hPo : (Ao ++ Bo ++ Co).Perm core_o) (hPe : (Ae ++ Be ++ Ce).Perm core_e) :
    ((Ao ++ Ae).map f ++ (Bo ++ Be).map f ++ (Co ++ Ce).map f ++
      fP.map f ++ fQ.map f ++ fT.map f).Perm
    ((core_o ++ core_e ++ fP ++ fQ ++ fT).map f) := by
  have h1' : ((Ao ++ Ae) ++ (Bo ++ Be)).Perm ((Ao ++ Bo) ++ (Ae ++ Be)) := by
    simp only [List.append_assoc]
    exact List.Perm.append_left Ao (by
      simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := Ae) (l₂ := Bo)).append_right Be)
  have h2' : (((Ao ++ Bo) ++ (Ae ++ Be)) ++ (Co ++ Ce)).Perm ((Ao ++ Bo ++ Co) ++ (Ae ++ Be ++ Ce)) := by
    simp only [List.append_assoc]
    exact List.Perm.append_left Ao (List.Perm.append_left Bo (by
      simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := Ae ++ Be) (l₂ := Co)).append_right Ce))
  have hABC_p : ((Ao ++ Ae) ++ (Bo ++ Be) ++ (Co ++ Ce)).Perm (core_o ++ core_e) :=
    ((h1'.append_right (Co ++ Ce)).trans h2').trans (hPo.append hPe)
  have hall_p : ((Ao ++ Ae) ++ (Bo ++ Be) ++ (Co ++ Ce) ++ fP ++ fQ ++ fT).Perm
      (core_o ++ core_e ++ fP ++ fQ ++ fT) :=
    (((hABC_p.append_right fP).append_right fQ).append_right fT)
  simpa only [List.map_append] using hall_p.map f

/-- Second half of `hasC2Theta_forest_of_shrink`: assemble `HasC2Theta` from packed `(Ao..Ce)`. -/
private lemma forest_of_shrink_step2
    {d p q t s r h1_s h1 h2_s h2 pe qe te cP cQ cT uH : ℕ}
    (core_o core_e fP fQ fT Ao Bo Co Ae Be Ce : List (ℕ × ℕ))
    (hh1_odd : Odd h1_s ∧ 3 ≤ h1_s) (hh2_odd : Odd h2_s ∧ 3 ≤ h2_s)
    (hh1_le : h1_s ≤ h1) (hh2_le : h2_s ≤ h2)
    (hco : ∀ pr ∈ core_o, Odd pr.1 ∧ 3 ≤ pr.1 ∧ pr.1 ≤ pr.2)
    (hce : ∀ pr ∈ core_e, Even pr.1 ∧ 2 ≤ pr.1 ∧ pr.1 ≤ pr.2)
    (hfP : ∀ pr ∈ fP, 1 ≤ pr.1 ∧ pr.1 ≤ pr.2)
    (hfQ : ∀ pr ∈ fQ, 1 ≤ pr.1 ∧ pr.1 ≤ pr.2)
    (hfT : ∀ pr ∈ fT, 1 ≤ pr.1 ∧ pr.1 ≤ pr.2)
    (hP_odd : fP ≠ [] → ∃ pr ∈ fP, Odd pr.1)
    (hQ_odd : fQ ≠ [] → ∃ pr ∈ fQ, Odd pr.1)
    (hT_odd : fT ≠ [] → ∃ pr ∈ fT, Odd pr.1)
    (ho_eq : ((fP.map Prod.fst).filter (fun x => decide (Odd x))).length +
      ((fQ.map Prod.fst).filter (fun x => decide (Odd x))).length +
      ((fT.map Prod.fst).filter (fun x => decide (Odd x))).length = core_o.length)
    (hd_eq : p + q + t + s = d)
    (hP_f2 : (fP.map Prod.snd).sum = (fP.map Prod.fst).sum + (fP.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum)
    (hP_le : List.Forall₂ (· ≤ ·) (fP.map Prod.fst) (fP.map Prod.snd))
    (hP_wt : ((fP.map Prod.fst).map (fun x => (x - 1) / 2)).sum = (fP.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum)
    (hQ_f2 : (fQ.map Prod.snd).sum = (fQ.map Prod.fst).sum + (fQ.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum)
    (hQ_le : List.Forall₂ (· ≤ ·) (fQ.map Prod.fst) (fQ.map Prod.snd))
    (hQ_wt : ((fQ.map Prod.fst).map (fun x => (x - 1) / 2)).sum = (fQ.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum)
    (hT_f2 : (fT.map Prod.snd).sum = (fT.map Prod.fst).sum + (fT.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum)
    (hT_le : List.Forall₂ (· ≤ ·) (fT.map Prod.fst) (fT.map Prod.snd))
    (hT_wt : ((fT.map Prod.fst).map (fun x => (x - 1) / 2)).sum = (fT.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum)
    (hu_co_s : (core_o.map pairWeightTheta).sum =
      (core_o.map (fun pr : ℕ × ℕ => (pr.1 - 3) / 2)).sum + (core_o.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum)
    (hu_ce_s : (core_e.map pairWeightTheta).sum =
      (core_e.map (fun pr : ℕ × ℕ => (pr.1 - 2) / 2)).sum + (core_e.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum)
    (hs_eq : (core_o.map (fun pr : ℕ × ℕ => (pr.1 - 3) / 2)).sum + (core_e.map (fun pr : ℕ × ℕ => (pr.1 - 2) / 2)).sum +
      (fP.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum + (fQ.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum +
      (fT.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum + (h1_s - 3) / 2 + (h2_s - 3) / 2 = s)
    (hr_eq : (core_o.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum + (core_e.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum +
      (fP.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum + (fQ.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum +
      (fT.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum + (h1 - h1_s) + (h2 - h2_s) = r)
    (hcP : cP = 2 * fP.length + (fP.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum + (fP.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum)
    (hcQ : cQ = 2 * fQ.length + (fQ.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum + (fQ.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum)
    (hcT : cT = 2 * fT.length + (fT.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum + (fT.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum)
    (hpe_add : pe + cP = p) (hqe_add : qe + cQ = q) (hte_add : te + cT = t)
    (huH_def : uH = (h1_s - 3) / 2 + (h2_s - 3) / 2 + (h1 - h1_s) + (h2 - h2_s))
    (hpq_ge' : core_o.length + core_e.length + 4 ≤ pe + qe)
    (hpt_ge' : core_o.length + core_e.length + 4 ≤ pe + te)
    (hqt_ge' : core_o.length + core_e.length + 4 ≤ qe + te)
    (htot_pe : pe + qe + te = 2 * (core_o.length + core_e.length) + 6 +
      ((core_o.map pairWeightTheta).sum + (core_e.map pairWeightTheta).sum) + uH)
    (hPo : (Ao ++ Bo ++ Co).Perm core_o) (hPe : (Ae ++ Be ++ Ce).Perm core_e)
    (hOA : Ao.length ≤ ((fP.map Prod.fst).filter (fun x => decide (Odd x))).length +
      ((fT.map Prod.fst).filter (fun x => decide (Odd x))).length)
    (hOB : Bo.length ≤ ((fP.map Prod.fst).filter (fun x => decide (Odd x))).length +
      ((fQ.map Prod.fst).filter (fun x => decide (Odd x))).length)
    (hOC : Co.length ≤ ((fQ.map Prod.fst).filter (fun x => decide (Odd x))).length +
      ((fT.map Prod.fst).filter (fun x => decide (Odd x))).length)
    (hAl : core_o.length + core_e.length + 2 ≤ qe + (Ao.length + Ae.length))
    (hBl : core_o.length + core_e.length + 2 ≤ te + (Bo.length + Be.length))
    (hCl : core_o.length + core_e.length + 2 ≤ pe + (Co.length + Ce.length))
    (hAu : ((Ao ++ Ae).map pairWeightTheta).sum + (Ao.length + Ae.length) ≤
      pe + te - (core_o.length + core_e.length + 4))
    (hBu : ((Bo ++ Be).map pairWeightTheta).sum + (Bo.length + Be.length) ≤
      pe + qe - (core_o.length + core_e.length + 4))
    (hCu : ((Co ++ Ce).map pairWeightTheta).sum + (Co.length + Ce.length) ≤
      qe + te - (core_o.length + core_e.length + 4)) :
    HasC2Theta d p q t s r h1 h2
      ((Ao ++ Ae).map Prod.snd) ((Bo ++ Be).map Prod.snd) ((Co ++ Ce).map Prod.snd)
      (fP.map Prod.snd) (fQ.map Prod.snd) (fT.map Prod.snd) := by
  have hAo_ok : ∀ pr ∈ Ao, Odd pr.1 ∧ 3 ≤ pr.1 ∧ pr.1 ≤ pr.2 := fun pr hpr =>
    hco pr (hPo.mem_iff.mp (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hpr)))))
  have hBo_ok : ∀ pr ∈ Bo, Odd pr.1 ∧ 3 ≤ pr.1 ∧ pr.1 ≤ pr.2 := fun pr hpr =>
    hco pr (hPo.mem_iff.mp (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hpr)))))
  have hCo_ok : ∀ pr ∈ Co, Odd pr.1 ∧ 3 ≤ pr.1 ∧ pr.1 ≤ pr.2 := fun pr hpr =>
    hco pr (hPo.mem_iff.mp (List.mem_append.mpr (Or.inr hpr)))
  have hAe_ok : ∀ pr ∈ Ae, Even pr.1 ∧ 2 ≤ pr.1 ∧ pr.1 ≤ pr.2 := fun pr hpr =>
    hce pr (hPe.mem_iff.mp (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hpr)))))
  have hBe_ok : ∀ pr ∈ Be, Even pr.1 ∧ 2 ≤ pr.1 ∧ pr.1 ≤ pr.2 := fun pr hpr =>
    hce pr (hPe.mem_iff.mp (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hpr)))))
  have hCe_ok : ∀ pr ∈ Ce, Even pr.1 ∧ 2 ≤ pr.1 ∧ pr.1 ≤ pr.2 := fun pr hpr =>
    hce pr (hPe.mem_iff.mp (List.mem_append.mpr (Or.inr hpr)))
  rcases pair_list_core_split_props Ao Ae hAo_ok hAe_ok with ⟨hAu_eq, hAo_f, hAle, hA2, hA_d⟩
  rcases pair_list_core_split_props Bo Be hBo_ok hBe_ok with ⟨hBu_eq, hBo_f, hBle, hB2, hB_d⟩
  rcases pair_list_core_split_props Co Ce hCo_ok hCe_ok with ⟨hCu_eq, hCo_f, hCle, hC2, hC_d⟩
  have hP_d : (fP.map Prod.snd).sum - (fP.map Prod.fst).sum = (fP.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum := by
    rw [hP_f2, Nat.add_sub_cancel_left]
  have hQ_d : (fQ.map Prod.snd).sum - (fQ.map Prod.fst).sum = (fQ.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum := by
    rw [hQ_f2, Nat.add_sub_cancel_left]
  have hT_d : (fT.map Prod.snd).sum - (fT.map Prod.fst).sum = (fT.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum := by
    rw [hT_f2, Nat.add_sub_cancel_left]
  have hlen_ABC : (Ao ++ Ae).length + (Bo ++ Be).length + (Co ++ Ce).length = core_o.length + core_e.length := by
    have h1' := hPo.length_eq; have h2' := hPe.length_eq
    simp only [List.length_append] at h1' h2' ⊢; clear * - h1' h2'; omega
  have hsum_A_u : ((Ao ++ Ae).map pairWeightTheta).sum + ((Bo ++ Be).map pairWeightTheta).sum +
      ((Co ++ Ce).map pairWeightTheta).sum =
      (core_o.map pairWeightTheta).sum + (core_e.map pairWeightTheta).sum := by
    have h1' := (hPo.map pairWeightTheta).sum_eq; have h2' := (hPe.map pairWeightTheta).sum_eq
    simp only [List.map_append, List.sum_append] at h1' h2' ⊢; clear * - h1' h2'; omega
  have hsum_A_d : (((Ao ++ Ae).map Prod.snd).sum - ((Ao ++ Ae).map Prod.fst).sum) +
      (((Bo ++ Be).map Prod.snd).sum - ((Bo ++ Be).map Prod.fst).sum) +
      (((Co ++ Ce).map Prod.snd).sum - ((Co ++ Ce).map Prod.fst).sum) =
      (core_o.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum + (core_e.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum := by
    rw [hA_d, hB_d, hC_d]
    have h1' := (hPo.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum_eq
    have h2' := (hPe.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum_eq
    simp only [List.map_append, List.sum_append] at h1' h2' ⊢; clear * - h1' h2'; omega
  have hcP' : cP = 2 * (fP.map Prod.fst).length + ((fP.map Prod.fst).map (fun x => (x - 1) / 2)).sum +
      ((fP.map Prod.snd).sum - (fP.map Prod.fst).sum) := by rw [List.length_map, hP_wt, hP_d]; exact hcP
  have hcQ' : cQ = 2 * (fQ.map Prod.fst).length + ((fQ.map Prod.fst).map (fun x => (x - 1) / 2)).sum +
      ((fQ.map Prod.snd).sum - (fQ.map Prod.fst).sum) := by rw [List.length_map, hQ_wt, hQ_d]; exact hcQ
  have hcT' : cT = 2 * (fT.map Prod.fst).length + ((fT.map Prod.fst).map (fun x => (x - 1) / 2)).sum +
      ((fT.map Prod.snd).sum - (fT.map Prod.fst).sum) := by rw [List.length_map, hT_wt, hT_d]; exact hcT
  have htot_pe' : pe + qe + te = 2 * (core_o.length + core_e.length) + 6 +
      ((core_o.map pairWeightTheta).sum + (core_e.map pairWeightTheta).sum) +
      ((h1_s - 3) / 2 + (h2_s - 3) / 2 + (h1 - h1_s) + (h2 - h2_s)) := by rw [← huH_def]; exact htot_pe
  have hAl' : core_o.length + core_e.length + 2 ≤ qe + (Ao ++ Ae).length := by rw [List.length_append]; exact hAl
  have hBl' : core_o.length + core_e.length + 2 ≤ te + (Bo ++ Be).length := by rw [List.length_append]; exact hBl
  have hCl' : core_o.length + core_e.length + 2 ≤ pe + (Co ++ Ce).length := by rw [List.length_append]; exact hCl
  have hAu' : ((Ao ++ Ae).map pairWeightTheta).sum + (Ao ++ Ae).length ≤
      pe + te - (core_o.length + core_e.length + 4) := by rw [List.length_append]; exact hAu
  have hBu' : ((Bo ++ Be).map pairWeightTheta).sum + (Bo ++ Be).length ≤
      pe + qe - (core_o.length + core_e.length + 4) := by rw [List.length_append]; exact hBu
  have hCu' : ((Co ++ Ce).map pairWeightTheta).sum + (Co ++ Ce).length ≤
      qe + te - (core_o.length + core_e.length + 4) := by rw [List.length_append]; exact hCu
  have hs_eq' : (core_o.map (fun pr : ℕ × ℕ => (pr.1 - 3) / 2)).sum + (core_e.map (fun pr : ℕ × ℕ => (pr.1 - 2) / 2)).sum +
      ((fP.map Prod.fst).map (fun x => (x - 1) / 2)).sum +
      ((fQ.map Prod.fst).map (fun x => (x - 1) / 2)).sum +
      ((fT.map Prod.fst).map (fun x => (x - 1) / 2)).sum + (h1_s - 3) / 2 + (h2_s - 3) / 2 = s := by
    rw [hP_wt, hQ_wt, hT_wt]; exact hs_eq
  have hr_eq' : (core_o.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum + (core_e.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum +
      ((fP.map Prod.snd).sum - (fP.map Prod.fst).sum) +
      ((fQ.map Prod.snd).sum - (fQ.map Prod.fst).sum) +
      ((fT.map Prod.snd).sum - (fT.map Prod.fst).sum) + (h1 - h1_s) + (h2 - h2_s) = r := by
    rw [hP_d, hQ_d, hT_d]; exact hr_eq
  rcases forest_of_shrink_box_arith hlen_ABC hcP' hcQ' hcT' hpe_add hqe_add hte_add
      hpq_ge' hpt_ge' hqt_ge' htot_pe' hAl' hBl' hCl' hAu' hBu' hCu'
      hAu_eq hBu_eq hCu_eq hsum_A_u hsum_A_d hu_co_s hu_ce_s hs_eq' hr_eq' with
    ⟨Rp, Rq, Rt, huA, huB, huC, hR_eq, hp_f, hq_f, ht_f, hs_f, hr_f⟩
  have ho_eq' : (((Ao ++ Ae).map Prod.fst).filter (fun x => decide (Odd x))).length +
      (((Bo ++ Be).map Prod.fst).filter (fun x => decide (Odd x))).length +
      (((Co ++ Ce).map Prod.fst).filter (fun x => decide (Odd x))).length =
      ((fP.map Prod.fst).filter (fun x => decide (Odd x))).length +
      ((fQ.map Prod.fst).filter (fun x => decide (Odd x))).length +
      ((fT.map Prod.fst).filter (fun x => decide (Odd x))).length := by
    rw [hAo_f, hBo_f, hCo_f, ho_eq]
    simpa only [List.length_append] using hPo.length_eq
  exact hasC2Theta_of_box_cast (d := d) (p := p) (q := q) (t := t) (s := s) (r := r)
    (a := (Ao ++ Ae).length + 1) (b := (Bo ++ Be).length + 1) (c := (Co ++ Ce).length + 1)
    (h1_s := h1_s) (h1 := h1) (h2_s := h2_s) (h2 := h2) (Rp := Rp) (Rq := Rq) (Rt := Rt)
    (bA_s := (Ao ++ Ae).map Prod.fst) (bA := (Ao ++ Ae).map Prod.snd)
    (bB_s := (Bo ++ Be).map Prod.fst) (bB := (Bo ++ Be).map Prod.snd)
    (bC_s := (Co ++ Ce).map Prod.fst) (bC := (Co ++ Ce).map Prod.snd)
    (bP_s := fP.map Prod.fst) (bP := fP.map Prod.snd)
    (bQ_s := fQ.map Prod.fst) (bQ := fQ.map Prod.snd)
    (bT_s := fT.map Prod.fst) (bT := fT.map Prod.snd)
    (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)
    ((List.length_map Prod.fst).trans (Nat.add_sub_cancel _ 1).symm)
    ((List.length_map Prod.fst).trans (Nat.add_sub_cancel _ 1).symm)
    ((List.length_map Prod.fst).trans (Nat.add_sub_cancel _ 1).symm)
    hh1_odd hh2_odd hh1_le hh2_le hA2 hB2 hC2
    (pair_list_fst_ge1 fP hfP) (pair_list_fst_ge1 fQ hfQ) (pair_list_fst_ge1 fT hfT)
    (pair_list_fst_odd_of_ne fP hP_odd) (pair_list_fst_odd_of_ne fQ hQ_odd) (pair_list_fst_odd_of_ne fT hT_odd)
    hAle hBle hCle hP_le hQ_le hT_le
    (hAo_f.symm ▸ hOA) (hBo_f.symm ▸ hOB) (hCo_f.symm ▸ hOC) ho_eq'
    huA huB huC hR_eq hp_f hq_f ht_f hs_f hr_f hd_eq

/-- Master Forest-Theta builder from shrunk hubs `(h1_s, h1), (h2_s, h2)`, shrunk core odds `core_o`,
    shrunk core evens `core_e`, and shrunk forests `fP, fQ, fT : List (ℕ × ℕ)`. -/
private lemma hasC2Theta_forest_of_shrink {d p q t s r h1_s h1 h2_s h2 : ℕ}
    {c : Multiset ℕ} (core_o core_e fP fQ fT : List (ℕ × ℕ))
    (hh1_odd : Odd h1_s ∧ 3 ≤ h1_s) (hh2_odd : Odd h2_s ∧ 3 ≤ h2_s)
    (hh1_le : h1_s ≤ h1) (hh2_le : h2_s ≤ h2)
    (hco : ∀ pr ∈ core_o, Odd pr.1 ∧ 3 ≤ pr.1 ∧ pr.1 ≤ pr.2)
    (hce : ∀ pr ∈ core_e, Even pr.1 ∧ 2 ≤ pr.1 ∧ pr.1 ≤ pr.2)
    (hfP : ∀ pr ∈ fP, 1 ≤ pr.1 ∧ pr.1 ≤ pr.2)
    (hfQ : ∀ pr ∈ fQ, 1 ≤ pr.1 ∧ pr.1 ≤ pr.2)
    (hfT : ∀ pr ∈ fT, 1 ≤ pr.1 ∧ pr.1 ≤ pr.2)
    (hP_odd : fP ≠ [] → ∃ pr ∈ fP, Odd pr.1)
    (hQ_odd : fQ ≠ [] → ∃ pr ∈ fQ, Odd pr.1)
    (hT_odd : fT ≠ [] → ∃ pr ∈ fT, Odd pr.1)
    (ho_eq : ((fP.map Prod.fst).filter (fun x => decide (Odd x))).length +
      ((fQ.map Prod.fst).filter (fun x => decide (Odd x))).length +
      ((fT.map Prod.fst).filter (fun x => decide (Odd x))).length = core_o.length)
    (hperm_c : h1 ::ₘ h2 ::ₘ (((core_o ++ core_e ++ fP ++ fQ ++ fT).map Prod.snd : List ℕ) : Multiset ℕ) = c)
    (hd_eq : p + q + t + s = d) (hsum : c.sum = d)
    (hcard_d : 2 * (c.card + s) + r + 2 = d)
    (hr_eq : ((core_o ++ core_e ++ fP ++ fQ ++ fT).map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum +
      (h1 - h1_s) + (h2 - h2_s) = r)
    (hpe_ge : 2 * fP.length + (fP.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum + (fP.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum +
      ((fP.map Prod.fst).filter (fun x => decide (Odd x))).length + 2 ≤ p)
    (hqe_ge : 2 * fQ.length + (fQ.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum + (fQ.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum +
      ((fQ.map Prod.fst).filter (fun x => decide (Odd x))).length + 2 ≤ q)
    (hte_ge : 2 * fT.length + (fT.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum + (fT.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum +
      ((fT.map Prod.fst).filter (fun x => decide (Odd x))).length + 2 ≤ t)
    (hpq_ge : core_o.length + core_e.length + 4 ≤
      (p - (2 * fP.length + (fP.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum + (fP.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum)) +
      (q - (2 * fQ.length + (fQ.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum + (fQ.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum)))
    (hpt_ge : core_o.length + core_e.length + 4 ≤
      (p - (2 * fP.length + (fP.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum + (fP.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum)) +
      (t - (2 * fT.length + (fT.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum + (fT.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum)))
    (hqt_ge : core_o.length + core_e.length + 4 ≤
      (q - (2 * fQ.length + (fQ.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum + (fQ.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum)) +
      (t - (2 * fT.length + (fT.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum + (fT.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum)))
    (ho_2u : ∀ pr ∈ core_o, 2 * ((pr.1 - 3) / 2 + (pr.2 - pr.1)) ≤
      (h1_s - 3) / 2 + (h2_s - 3) / 2 + (h1 - h1_s) + (h2 - h2_s))
    (he_max : core_e = [] ∨ ∃ a ∈ core_e,
      (∀ x ∈ core_e, (x.1 - 2) / 2 + (x.2 - x.1) ≤ (a.1 - 2) / 2 + (a.2 - a.1)) ∧
      (2 * ((a.1 - 2) / 2 + (a.2 - a.1)) ≤
          (core_o.map (fun pr : ℕ × ℕ => (pr.1 - 3) / 2 + (pr.2 - pr.1))).sum +
          (core_e.map (fun pr : ℕ × ℕ => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum +
          2 * ((h1_s - 3) / 2 + (h2_s - 3) / 2 + (h1 - h1_s) + (h2 - h2_s)) ∨
       3 * ((a.1 - 2) / 2 + (a.2 - a.1)) + 1 ≤
          (core_o.length + core_e.length) +
          2 * ((core_o.map (fun pr : ℕ × ℕ => (pr.1 - 3) / 2 + (pr.2 - pr.1))).sum +
               (core_e.map (fun pr : ℕ × ℕ => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum) +
          2 * ((h1_s - 3) / 2 + (h2_s - 3) / 2 + (h1 - h1_s) + (h2 - h2_s)))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate ((d - r) / 2) 2 + Multiset.replicate r 1 ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
  have hu_co : core_o.map pairWeightTheta = core_o.map (fun pr : ℕ × ℕ => (pr.1 - 3) / 2 + (pr.2 - pr.1)) :=
    List.map_congr_left fun pr hpr => by simp only [pairWeightTheta, if_pos (hco pr hpr).1]
  have hu_ce : core_e.map pairWeightTheta = core_e.map (fun pr : ℕ × ℕ => (pr.1 - 2) / 2 + (pr.2 - pr.1)) :=
    List.map_congr_left fun pr hpr => by simp only [pairWeightTheta, if_neg (Nat.not_odd_iff_even.mpr (hce pr hpr).1)]
  rcases pair_list_forest_ids fP hfP with ⟨hP_f1, hP_f2, hP_le, hP_wt⟩
  rcases pair_list_forest_ids fQ hfQ with ⟨hQ_f1, hQ_f2, hQ_le, hQ_wt⟩
  rcases pair_list_forest_ids fT hfT with ⟨hT_f1, hT_f2, hT_le, hT_wt⟩
  rcases pair_list_core_odd_ids core_o hco with ⟨hco_1, hco_2, hco_3⟩
  rcases pair_list_core_even_ids core_e hce with ⟨hce_1, hce_2, hce_3⟩
  have hu_co_s : (core_o.map pairWeightTheta).sum =
      (core_o.map (fun pr : ℕ × ℕ => (pr.1 - 3) / 2)).sum + (core_o.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum := by
    rw [hu_co]; exact hco_3
  have hu_ce_s : (core_e.map pairWeightTheta).sum =
      (core_e.map (fun pr : ℕ × ℕ => (pr.1 - 2) / 2)).sum + (core_e.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum := by
    rw [hu_ce]; exact hce_3
  have hc_card_eq : c.card = 2 + core_o.length + core_e.length + fP.length + fQ.length + fT.length := by
    rw [← hperm_c]
    simp only [Multiset.card_cons, Multiset.coe_card, List.length_map, List.length_append]
    clear * -; omega
  have hc_sum_eq : d = h1 + h2 + (core_o.map Prod.snd).sum + (core_e.map Prod.snd).sum +
      (fP.map Prod.snd).sum + (fQ.map Prod.snd).sum + (fT.map Prod.snd).sum := by
    rw [← hsum, ← hperm_c]
    simp only [Multiset.sum_cons, Multiset.sum_coe, List.map_append, List.sum_append]
    clear * -; omega
  simp only [List.map_append, List.sum_append] at hr_eq
  have hP_le_p : 2 * fP.length + (fP.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum +
      (fP.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum ≤ p :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hpe_ge)
  have hQ_le_q : 2 * fQ.length + (fQ.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum +
      (fQ.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum ≤ q :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hqe_ge)
  have hT_le_t : 2 * fT.length + (fT.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum +
      (fT.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum ≤ t :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hte_ge)
  rcases forest_of_shrink_arith hh1_odd hh2_odd hh1_le hh2_le
      hP_f1 hP_f2 hQ_f1 hQ_f2 hT_f1 hT_f2 hco_1 hco_2 hce_1 hce_2 ho_eq
      hc_card_eq hc_sum_eq hd_eq hcard_d hr_eq hP_le_p hQ_le_q hT_le_t with
    ⟨hs_eq, htot_pe0⟩
  obtain ⟨cP, hcP⟩ : ∃ x, x = 2 * fP.length + (fP.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum +
      (fP.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum := ⟨_, rfl⟩
  obtain ⟨cQ, hcQ⟩ : ∃ x, x = 2 * fQ.length + (fQ.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum +
      (fQ.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum := ⟨_, rfl⟩
  obtain ⟨cT, hcT⟩ : ∃ x, x = 2 * fT.length + (fT.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum +
      (fT.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum := ⟨_, rfl⟩
  obtain ⟨pe, hpe_def⟩ : ∃ x, x = p - cP := ⟨_, rfl⟩
  obtain ⟨qe, hqe_def⟩ : ∃ x, x = q - cQ := ⟨_, rfl⟩
  obtain ⟨te, hte_def⟩ : ∃ x, x = t - cT := ⟨_, rfl⟩
  obtain ⟨uH, huH_def⟩ : ∃ x, x = (h1_s - 3) / 2 + (h2_s - 3) / 2 + (h1 - h1_s) + (h2 - h2_s) := ⟨_, rfl⟩
  have hpe_add : pe + cP = p := by rw [hpe_def]; exact Nat.sub_add_cancel (hcP.symm ▸ hP_le_p)
  have hqe_add : qe + cQ = q := by rw [hqe_def]; exact Nat.sub_add_cancel (hcQ.symm ▸ hQ_le_q)
  have hte_add : te + cT = t := by rw [hte_def]; exact Nat.sub_add_cancel (hcT.symm ▸ hT_le_t)
  have hpq_ge' : core_o.length + core_e.length + 4 ≤ pe + qe := by rwa [← hcP, ← hcQ, ← hpe_def, ← hqe_def] at hpq_ge
  have hpt_ge' : core_o.length + core_e.length + 4 ≤ pe + te := by rwa [← hcP, ← hcT, ← hpe_def, ← hte_def] at hpt_ge
  have hqt_ge' : core_o.length + core_e.length + 4 ≤ qe + te := by rwa [← hcQ, ← hcT, ← hqe_def, ← hte_def] at hqt_ge
  have htot_pe : pe + qe + te = 2 * (core_o.length + core_e.length) + 6 +
      ((core_o.map pairWeightTheta).sum + (core_e.map pairWeightTheta).sum) + uH := by
    rw [hpe_def, hqe_def, hte_def, hcP, hcQ, hcT, huH_def, hu_co_s, hu_ce_s]; exact htot_pe0
  have ho_2u' : ∀ pr ∈ core_o, 2 * pairWeightTheta pr ≤ uH := fun pr hpr => by
    rw [huH_def]; simp only [pairWeightTheta, if_pos (hco pr hpr).1]; exact ho_2u pr hpr
  have he_max' : core_e = [] ∨ ∃ a ∈ core_e, (∀ x ∈ core_e, pairWeightTheta x ≤ pairWeightTheta a) ∧
      (2 * pairWeightTheta a ≤ (core_o.map pairWeightTheta).sum + (core_e.map pairWeightTheta).sum + 2 * uH ∨
       3 * pairWeightTheta a + 1 ≤ (core_o.length + core_e.length) +
         2 * ((core_o.map pairWeightTheta).sum + (core_e.map pairWeightTheta).sum) + 2 * uH) := by
    rcases he_max with hnil | ⟨a, ha_in, ha_max, ha_bd⟩
    · exact Or.inl hnil
    · right
      refine ⟨a, ha_in, fun x hx => by
        simp only [pairWeightTheta, if_neg (Nat.not_odd_iff_even.mpr (hce x hx).1),
          if_neg (Nat.not_odd_iff_even.mpr (hce a ha_in).1)]
        exact ha_max x hx, ?_⟩
      simp only [pairWeightTheta, if_neg (Nat.not_odd_iff_even.mpr (hce a ha_in).1)]
      rw [hu_co, hu_ce, huH_def]; exact ha_bd
  have hpe_o : ((fP.map Prod.fst).filter (fun x => decide (Odd x))).length + 2 ≤ pe := by
    rw [← hcP] at hpe_ge; clear * - hpe_add hpe_ge; omega
  have hqe_o : ((fQ.map Prod.fst).filter (fun x => decide (Odd x))).length + 2 ≤ qe := by
    rw [← hcQ] at hqe_ge; clear * - hqe_add hqe_ge; omega
  have hte_o : ((fT.map Prod.fst).filter (fun x => decide (Odd x))).length + 2 ≤ te := by
    rw [← hcT] at hte_ge; clear * - hte_add hte_ge; omega
  rcases hasC2Theta_pack3_forest pairWeightTheta core_o core_e ho_eq hpe_o hqe_o hte_o
      hpq_ge' hpt_ge' hqt_ge' htot_pe ho_2u' he_max' with
    ⟨Ao, Bo, Co, Ae, Be, Ce, hPo, hPe, hOA, hOB, hOC, hAl, hBl, hCl, hAu, hBu, hCu⟩
  have hTh' := forest_of_shrink_step2 core_o core_e fP fQ fT Ao Bo Co Ae Be Ce
    hh1_odd hh2_odd hh1_le hh2_le hco hce hfP hfQ hfT hP_odd hQ_odd hT_odd ho_eq hd_eq
    hP_f2 hP_le hP_wt hQ_f2 hQ_le hQ_wt hT_f2 hT_le hT_wt hu_co_s hu_ce_s hs_eq hr_eq
    hcP hcQ hcT hpe_add hqe_add hte_add huH_def hpq_ge' hpt_ge' hqt_ge' htot_pe
    hPo hPe hOA hOB hOC hAl hBl hCl hAu hBu hCu
  have hc_perm_fin : h1 ::ₘ h2 ::ₘ
      (((Ao ++ Ae).map Prod.snd ++ (Bo ++ Be).map Prod.snd ++ (Co ++ Ce).map Prod.snd ++
        fP.map Prod.snd ++ fQ.map Prod.snd ++ fT.map Prod.snd : List ℕ) : Multiset ℕ) = c := by
    rw [← hperm_c]; congr 1; congr 1
    exact Multiset.coe_eq_coe.mpr (list_perm_merge3_snd Prod.snd hPo hPe)
  exact hTh'.toRealizable_swap rfl hc_perm_fin

/-- Closed-form Pure `{2, 3}` Forest-Theta for `s ≥ 1, 3 ≤ p ≤ q ≤ t, s + 4 ≤ p + q < s + e + b1 + 4`:
    places all `s` forest `3`s plus `move_tot = (s + e + b1) - (p + q - 4)` evens on face `t`. -/
private lemma realizable_h1_b_le2_23_closed_move {d p q t s b1 o e : ℕ}
    (hp3 : 3 ≤ p) (hpq_le : p ≤ q) (_hqt_le : q ≤ t)
    (hs1 : 1 ≤ s) (hb1 : 1 ≤ b1) (he1 : 1 ≤ e)
    (ho_eq : o = 2 * s + b1 + 2)
    (hd_eq : p + q + t + s = d) (hsum : 3 * o + 2 * e = d)
    (hpq_lo : s + 4 ≤ p + q) (hpq_hi : p + q < s + e + b1 + 4) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate o 3 + Multiset.replicate e 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hd2 : decide (Odd 2) = false := by decide
  have hd3 : decide (Odd 3) = true := by decide
  set mtot := (s + e + b1) - (p + q - 4)
  set ke := min e mtot
  set kd := mtot - ke
  have hke_le : ke ≤ e := Nat.min_le_left _ _
  have hkd_le : kd ≤ b1 := by dsimp only [kd, ke, mtot]; omega
  set core_o := List.replicate s (3, 3)
  set core_e := List.replicate (e - ke) (2, 2) ++ List.replicate (b1 - kd) (2, 3)
  set fT := List.replicate s (3, 3) ++ List.replicate ke (2, 2) ++ List.replicate kd (2, 3)
  have hT_odd_len : ((fT.map Prod.fst).filter (fun x => decide (Odd x))).length = s := by
    simp [fT, List.map_append, List.filter_append, hd2, hd3]
  have hT_wt : (fT.map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum = s := by
    simp [fT, List.map_append, List.sum_append]
  have hT_d : (fT.map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum = kd := by
    simp [fT, List.map_append, List.sum_append]
  have hco_u : (core_o.map (fun pr : ℕ × ℕ => (pr.1 - 3) / 2 + (pr.2 - pr.1))).sum = 0 := by simp [core_o]
  have hce_u : (core_e.map (fun pr : ℕ × ℕ => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum = b1 - kd := by
    simp [core_e, List.map_append, List.sum_append]
  have hperm_c : (3 : ℕ) ::ₘ (3 : ℕ) ::ₘ
      (((core_o ++ core_e ++ [] ++ [] ++ fT).map Prod.snd : List ℕ) : Multiset ℕ) =
      Multiset.replicate o 3 + Multiset.replicate e 2 := by
    simp only [core_o, core_e, fT, List.append_nil, List.map_append, List.map_replicate]
    calc (3 : ℕ) ::ₘ (3 : ℕ) ::ₘ (Multiset.replicate s 3 + (Multiset.replicate (e - ke) 2 +
            Multiset.replicate (b1 - kd) 3) + (Multiset.replicate s 3 + Multiset.replicate ke 2 +
            Multiset.replicate kd 3))
        = (Multiset.replicate 1 3 + Multiset.replicate 1 3 + Multiset.replicate s 3 +
            Multiset.replicate (b1 - kd) 3 + Multiset.replicate s 3 + Multiset.replicate kd 3) +
          (Multiset.replicate (e - ke) 2 + Multiset.replicate ke 2) := by
            simp only [Multiset.replicate_one, ← Multiset.singleton_add]; abel
      _ = Multiset.replicate o 3 + Multiset.replicate e 2 := by
            simp only [← Multiset.replicate_add]
            congr 1; · congr 1; omega
            · congr 1; omega
  exact hasC2Theta_forest_of_shrink (d := d) (p := p) (q := q) (t := t) (s := s) (r := b1)
    (h1_s := 3) (h1 := 3) (h2_s := 3) (h2 := 3) core_o core_e [] [] fT
    ⟨⟨1, rfl⟩, le_rfl⟩ ⟨⟨1, rfl⟩, le_rfl⟩ le_rfl le_rfl
    (fun pr hpr => by rw [(List.mem_replicate.mp hpr).2]; exact ⟨⟨1, rfl⟩, le_rfl, le_rfl⟩)
    (fun pr hpr => by
      rcases List.mem_append.mp hpr with h | h
      · rw [(List.mem_replicate.mp h).2]; exact ⟨⟨1, rfl⟩, le_rfl, le_rfl⟩
      · rw [(List.mem_replicate.mp h).2]; exact ⟨⟨1, rfl⟩, le_rfl, by omega⟩)
    (by simp) (by simp)
    (fun pr hpr => by
      rcases List.mem_append.mp hpr with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b
        · rw [(List.mem_replicate.mp h1a).2]; exact ⟨by omega, le_rfl⟩
        · rw [(List.mem_replicate.mp h1b).2]; exact ⟨by omega, le_rfl⟩
      · rw [(List.mem_replicate.mp h2).2]; exact ⟨by omega, by omega⟩)
    (by simp) (by simp)
    (fun _ => ⟨(3, 3), List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_replicate.mpr ⟨by omega, rfl⟩)))), ⟨1, rfl⟩⟩)
    (by simp [hT_odd_len, core_o]) hperm_c hd_eq (by simp; omega)
    (by simp; omega)
    (by simp [core_o, core_e, fT, List.map_append, List.sum_append]; omega)
    (by simp; omega) (by simp; omega)
    (by simp only [hT_wt, hT_d, hT_odd_len, fT, List.length_append, List.length_replicate]; dsimp only [kd, ke, mtot]; omega)
    (by simp only [core_o, core_e, List.length_append, List.length_replicate, List.length_nil, List.map_nil, List.sum_nil]; dsimp only [kd, ke, mtot]; omega)
    (by simp only [hT_wt, hT_d, core_o, core_e, fT, List.length_append, List.length_replicate, List.length_nil, List.map_nil, List.sum_nil]; dsimp only [kd, ke, mtot]; omega)
    (by simp only [hT_wt, hT_d, core_o, core_e, fT, List.length_append, List.length_replicate, List.length_nil, List.map_nil, List.sum_nil]; dsimp only [kd, ke, mtot]; omega)
    (fun pr hpr => by rw [(List.mem_replicate.mp hpr).2]; simp)
    (by
      by_cases hce_nil : core_e = []
      · exact Or.inl hce_nil
      · right
        rcases list_exists_max_by (fun pr : ℕ × ℕ => (pr.1 - 2) / 2 + (pr.2 - pr.1)) core_e hce_nil with ⟨a, ha_in, ha_max⟩
        have hua_le1 : (a.1 - 2) / 2 + (a.2 - a.1) ≤ 1 := by
          rcases List.mem_append.mp ha_in with h | h
          · rw [(List.mem_replicate.mp h).2]; simp
          · rw [(List.mem_replicate.mp h).2]; simp
        have hce_len_ge : core_o.length + core_e.length = p + q - 4 := by
          simp only [core_o, core_e, List.length_append, List.length_replicate]; dsimp only [kd, ke, mtot]; omega
        refine ⟨a, ha_in, ha_max, ?_⟩
        by_cases ha0 : (a.1 - 2) / 2 + (a.2 - a.1) = 0
        · left; omega
        · right
          have h1 : 1 ≤ b1 - kd := by
            by_contra h0
            have : b1 - kd = 0 := by omega
            have ha_in2 : a ∈ List.replicate (e - ke) (2, 2) := by
              rcases List.mem_append.mp ha_in with h | h
              · exact h
              · rw [this] at h; simp at h
            rw [(List.mem_replicate.mp ha_in2).2] at ha0; simp at ha0
          rw [hco_u, hce_u, hce_len_ge]; omega)

/-- Arithmetic candidate-existence helper for `forest_place_odds_loop`. -/
private lemma forest_place_odds_cand {n0 U uH m b1 e rp rq rt wx cx lxs lP lQ lT sxs : ℕ}
    (hb1 : 1 ≤ b1) (hn0 : n0 = m + e + b1) (heu : 1 ≤ e ∨ 1 ≤ uH)
    (hcx : cx = wx + 3) (hU_bd : m * wx + b1 * (wx + 1) ≤ U) (huH_bd : 2 * wx ≤ uH)
    (hsxs : 3 * lxs ≤ sxs) (hlen : 1 + lxs + lP + lQ + lT = m)
    (hsum : rp + rq + rt = 2 * n0 + 6 + U + uH + cx + sxs)
    (hnot_exc : m = 1 → b1 = 1 → e = 0 → U = 1 → uH = 1 → 6 ≤ rp ∨ 6 ≤ rq ∨ 6 ≤ rt) :
    cx + lP + 3 ≤ rp ∨ cx + lQ + 3 ≤ rq ∨ cx + lT + 3 ≤ rt := by
  by_cases hm1 : m = 1
  · have hP0 : lP = 0 := by omega
    have hQ0 : lQ = 0 := by omega
    have hT0 : lT = 0 := by omega
    by_cases hwx0 : wx = 0
    · have hU_b1 : b1 ≤ U := by rw [hm1, hwx0] at hU_bd; simpa using hU_bd
      by_cases hexc : b1 = 1 ∧ e = 0 ∧ U = 1 ∧ uH = 1
      · rcases hnot_exc hm1 hexc.1 hexc.2.1 hexc.2.2.1 hexc.2.2.2 with h1 | h2 | h3 <;> omega
      · clear * - hm1 hb1 hn0 heu hwx0 hcx hU_b1 huH_bd hsum hP0 hQ0 hT0 hexc; omega
    · have hmb : 2 * wx ≤ m * wx + b1 * wx := by
        have h1 : 1 * wx ≤ m * wx := Nat.mul_le_mul_right wx (by omega)
        have h2 : 1 * wx ≤ b1 * wx := Nat.mul_le_mul_right wx hb1
        omega
      have hmul : m * wx + b1 * (wx + 1) = m * wx + b1 * wx + b1 := by ring
      clear * - hm1 hb1 hn0 hwx0 hcx hU_bd huH_bd hmb hmul hsum hP0 hQ0 hT0; omega
  · have hm2 : 2 ≤ m := by omega
    have hmul_b : b1 * (wx + 1) = b1 * wx + b1 := by ring
    have hwx_bd : 3 * wx ≤ m * wx + b1 * wx ∨ wx = 0 := by
      by_cases h0 : wx = 0
      · exact Or.inr h0
      · left
        have h1 : 3 * wx ≤ (m + b1) * wx := Nat.mul_le_mul_right wx (by omega)
        rw [Nat.add_mul] at h1; exact h1
    clear * - hm2 hb1 hn0 heu hcx hU_bd huH_bd hsxs hlen hsum hmul_b hwx_bd; omega

/-- Balanced-safe greedy placement of unshrunk odd forest elements `for_o` (`cost x = 2 + (x - 1) / 2`)
    into three faces `(p, q, t)`: maintains BOTH `f_i.length + 2 ≤ rem_i` AND `n0 + 4 ≤ rem_i + rem_j`,
    failing ONLY on the unique boundary point `m = 1, b1 = 1, e = 0, U = 1, uH = 1, p ≤ 5, q ≤ 5, t ≤ 5`. -/
private lemma forest_place_odds_loop {n0 U uH m b1 e : ℕ}
    (hb1 : 1 ≤ b1) (hn0 : n0 = m + e + b1) (heu : 1 ≤ e ∨ 1 ≤ uH) :
    ∀ (rem_for fP fQ fT : List ℕ) (rp rq rt : ℕ),
      rem_for.length + fP.length + fQ.length + fT.length = m →
      3 ≤ rp → 3 ≤ rq → 3 ≤ rt →
      fP.length + 2 ≤ rp → fQ.length + 2 ≤ rq → fT.length + 2 ≤ rt →
      n0 + 4 ≤ rp + rq → n0 + 4 ≤ rp + rt → n0 + 4 ≤ rq + rt →
      rp + rq + rt = 2 * n0 + 6 + U + uH + (rem_for.map (fun x => 2 + (x - 1) / 2)).sum →
      (∀ x ∈ rem_for, Odd x ∧ 3 ≤ x ∧ m * ((x - 3) / 2) + b1 * ((x - 1) / 2) ≤ U ∧ 2 * ((x - 3) / 2) ≤ uH) →
      (rem_for ≠ [] → m = 1 → b1 = 1 → e = 0 → U = 1 → uH = 1 → 6 ≤ rp ∨ 6 ≤ rq ∨ 6 ≤ rt) →
      ∃ fP' fQ' fT' : List ℕ,
        (fP' ++ fQ' ++ fT').Perm (rem_for ++ fP ++ fQ ++ fT) ∧
        (fP'.map (fun x => 2 + (x - 1) / 2)).sum + fP'.length + 2 ≤
          rp + (fP.map (fun x => 2 + (x - 1) / 2)).sum ∧
        (fQ'.map (fun x => 2 + (x - 1) / 2)).sum + fQ'.length + 2 ≤
          rq + (fQ.map (fun x => 2 + (x - 1) / 2)).sum ∧
        (fT'.map (fun x => 2 + (x - 1) / 2)).sum + fT'.length + 2 ≤
          rt + (fT.map (fun x => 2 + (x - 1) / 2)).sum ∧
        n0 + 4 + (fP'.map (fun x => 2 + (x - 1) / 2)).sum + (fQ'.map (fun x => 2 + (x - 1) / 2)).sum ≤
          rp + rq + (fP.map (fun x => 2 + (x - 1) / 2)).sum + (fQ.map (fun x => 2 + (x - 1) / 2)).sum ∧
        n0 + 4 + (fP'.map (fun x => 2 + (x - 1) / 2)).sum + (fT'.map (fun x => 2 + (x - 1) / 2)).sum ≤
          rp + rt + (fP.map (fun x => 2 + (x - 1) / 2)).sum + (fT.map (fun x => 2 + (x - 1) / 2)).sum ∧
        n0 + 4 + (fQ'.map (fun x => 2 + (x - 1) / 2)).sum + (fT'.map (fun x => 2 + (x - 1) / 2)).sum ≤
          rq + rt + (fQ.map (fun x => 2 + (x - 1) / 2)).sum + (fT.map (fun x => 2 + (x - 1) / 2)).sum := by
  intro rem_for
  induction rem_for with
  | nil =>
    intro fP fQ fT rp rq rt _ _ _ _ hP hQ hT hPQ hPT hQT _ _ _
    exact ⟨fP, fQ, fT, by simp, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | cons x xs ih =>
    intro fP fQ fT rp rq rt hlen hrp3 hrq3 hrt3 hP hQ hT hPQ hPT hQT hsum hall hnot_exc
    have hx := hall x (by simp)
    have hxs : ∀ y ∈ xs, Odd y ∧ 3 ≤ y ∧ m * ((y - 3) / 2) + b1 * ((y - 1) / 2) ≤ U ∧ 2 * ((y - 3) / 2) ≤ uH :=
      fun y hy => hall y (by simp [hy])
    set cost := fun y : ℕ => 2 + (y - 1) / 2
    set wx := (x - 3) / 2
    have hcx : cost x = wx + 3 := by dsimp only [cost, wx]; rcases hx.1 with ⟨k, hk⟩; omega
    have hU_bd : m * wx + b1 * (wx + 1) ≤ U := by
      have h1 : (x - 1) / 2 = wx + 1 := by dsimp only [wx]; rcases hx.1 with ⟨k, hk⟩; omega
      rw [h1] at hx; exact hx.2.2.1
    have huH_bd : 2 * wx ≤ uH := hx.2.2.2
    have hU_1 : wx + 1 ≤ U := by
      have hmul : 1 * (wx + 1) ≤ b1 * (wx + 1) := Nat.mul_le_mul_right _ hb1
      clear * - hU_bd hmul; omega
    have hxs_sum : 3 * xs.length ≤ (xs.map cost).sum := by
      clear * - hxs
      induction xs with
      | nil => simp
      | cons y ys ihy =>
        have hy := hxs y (by simp)
        have hiy := ihy (fun z hz => hxs z (by simp [hz]))
        have hcy : 3 ≤ cost y := by dsimp only [cost]; clear * - hy; omega
        simp only [List.length_cons, List.map_cons, List.sum_cons]; clear * - hcy hiy; omega
    have hlen' : 1 + xs.length + fP.length + fQ.length + fT.length = m := by
      simp only [List.length_cons] at hlen; clear * - hlen; omega
    have hsum' : rp + rq + rt = 2 * n0 + 6 + U + uH + cost x + (xs.map cost).sum := by
      simp only [List.map_cons, List.sum_cons] at hsum; clear * - hsum; omega
    have hcand : cost x + fP.length + 3 ≤ rp ∨ cost x + fQ.length + 3 ≤ rq ∨ cost x + fT.length + 3 ≤ rt :=
      forest_place_odds_cand hb1 hn0 heu hcx hU_bd huH_bd hxs_sum hlen' hsum' (hnot_exc (List.cons_ne_nil x xs))
    have hpick :
        (cost x + fP.length + 3 ≤ rp ∧ (cost x + fQ.length + 3 ≤ rq → rq ≤ rp) ∧ (cost x + fT.length + 3 ≤ rt → rt ≤ rp)) ∨
        (cost x + fQ.length + 3 ≤ rq ∧ (cost x + fP.length + 3 ≤ rp → rp ≤ rq) ∧ (cost x + fT.length + 3 ≤ rt → rt ≤ rq)) ∨
        (cost x + fT.length + 3 ≤ rt ∧ (cost x + fP.length + 3 ≤ rp → rp ≤ rt) ∧ (cost x + fQ.length + 3 ≤ rq → rq ≤ rt)) := by
      clear * - hcand
      by_cases h0 : cost x + fP.length + 3 ≤ rp <;>
      by_cases h1 : cost x + fQ.length + 3 ≤ rq <;>
      by_cases h2 : cost x + fT.length + 3 ≤ rt <;> omega
    have hxs_exc : ∀ (rp' rq' rt' : ℕ),
        xs ≠ [] → m = 1 → b1 = 1 → e = 0 → U = 1 → uH = 1 → 6 ≤ rp' ∨ 6 ≤ rq' ∨ 6 ≤ rt' := by
      intro _ _ _ hne hm1 _ _ _ _
      have hpos := List.length_pos_of_ne_nil hne
      exfalso; clear * - hlen' hpos hm1; omega
    rcases hpick with ⟨hcP, hQP, hTP⟩ | ⟨hcQ, hPQ_m, hTQ⟩ | ⟨hcT, hPT_m, hQT_m⟩
    · have hPQ' : n0 + 4 ≤ (rp - cost x) + rq := by
        by_cases hcT : cost x + fT.length + 3 ≤ rt
        · have hle := hTP hcT; clear * - hle hrq3 hcx hU_1 huH_bd hsum' hcP; omega
        · clear * - hcT hn0 hb1 hcx hU_1 huH_bd hxs_sum hlen' hsum' hcP; omega
      have hPT' : n0 + 4 ≤ (rp - cost x) + rt := by
        by_cases hcQ : cost x + fQ.length + 3 ≤ rq
        · have hle := hQP hcQ; clear * - hle hrt3 hcx hU_1 huH_bd hsum' hcP; omega
        · clear * - hcQ hn0 hb1 hcx hU_1 huH_bd hxs_sum hlen' hsum' hcP; omega
      rcases ih (x :: fP) fQ fT (rp - cost x) rq rt (by simp; clear * - hlen'; omega)
          (by clear * - hcP; omega) hrq3 hrt3 (by simp; clear * - hcP; omega) hQ hT hPQ' hPT' hQT
          (by clear * - hsum' hcP; omega) hxs (hxs_exc _ _ _) with
        ⟨fP', fQ', fT', hPerm, hbP, hbQ, hbT, hbPQ, hbPT, hbQT⟩
      refine ⟨fP', fQ', fT', hPerm.trans ?_, ?_, hbQ, hbT, ?_, ?_, hbQT⟩
      · apply Multiset.coe_eq_coe.mp
        simp only [← Multiset.coe_add, multiset_coe_cons_eq, ← Multiset.singleton_add]; ac_rfl
      · simp only [List.map_cons, List.sum_cons] at hbP; clear * - hbP hcP; omega
      · simp only [List.map_cons, List.sum_cons] at hbPQ; clear * - hbPQ hcP; omega
      · simp only [List.map_cons, List.sum_cons] at hbPT; clear * - hbPT hcP; omega
    · have hPQ' : n0 + 4 ≤ rp + (rq - cost x) := by
        by_cases hcT : cost x + fT.length + 3 ≤ rt
        · have hle := hTQ hcT; clear * - hle hrp3 hcx hU_1 huH_bd hsum' hcQ; omega
        · clear * - hcT hn0 hb1 hcx hU_1 huH_bd hxs_sum hlen' hsum' hcQ; omega
      have hQT' : n0 + 4 ≤ (rq - cost x) + rt := by
        by_cases hcP : cost x + fP.length + 3 ≤ rp
        · have hle := hPQ_m hcP; clear * - hle hrt3 hcx hU_1 huH_bd hsum' hcQ; omega
        · clear * - hcP hn0 hb1 hcx hU_1 huH_bd hxs_sum hlen' hsum' hcQ; omega
      rcases ih fP (x :: fQ) fT rp (rq - cost x) rt (by simp; clear * - hlen'; omega)
          hrp3 (by clear * - hcQ; omega) hrt3 hP (by simp; clear * - hcQ; omega) hT hPQ' hPT hQT'
          (by clear * - hsum' hcQ; omega) hxs (hxs_exc _ _ _) with
        ⟨fP', fQ', fT', hPerm, hbP, hbQ, hbT, hbPQ, hbPT, hbQT⟩
      refine ⟨fP', fQ', fT', hPerm.trans ?_, hbP, ?_, hbT, ?_, hbPT, ?_⟩
      · apply Multiset.coe_eq_coe.mp
        simp only [← Multiset.coe_add, multiset_coe_cons_eq, ← Multiset.singleton_add]; ac_rfl
      · simp only [List.map_cons, List.sum_cons] at hbQ; clear * - hbQ hcQ; omega
      · simp only [List.map_cons, List.sum_cons] at hbPQ; clear * - hbPQ hcQ; omega
      · simp only [List.map_cons, List.sum_cons] at hbQT; clear * - hbQT hcQ; omega
    · have hPT' : n0 + 4 ≤ rp + (rt - cost x) := by
        by_cases hcQ : cost x + fQ.length + 3 ≤ rq
        · have hle := hQT_m hcQ; clear * - hle hrp3 hcx hU_1 huH_bd hsum' hcT; omega
        · clear * - hcQ hn0 hb1 hcx hU_1 huH_bd hxs_sum hlen' hsum' hcT; omega
      have hQT' : n0 + 4 ≤ rq + (rt - cost x) := by
        by_cases hcP : cost x + fP.length + 3 ≤ rp
        · have hle := hPT_m hcP; clear * - hle hrq3 hcx hU_1 huH_bd hsum' hcT; omega
        · clear * - hcP hn0 hb1 hcx hU_1 huH_bd hxs_sum hlen' hsum' hcT; omega
      rcases ih fP fQ (x :: fT) rp rq (rt - cost x) (by simp; clear * - hlen'; omega)
          hrp3 hrq3 (by clear * - hcT; omega) hP hQ (by simp; clear * - hcT; omega) hPQ hPT' hQT'
          (by clear * - hsum' hcT; omega) hxs (hxs_exc _ _ _) with
        ⟨fP', fQ', fT', hPerm, hbP, hbQ, hbT, hbPQ, hbPT, hbQT⟩
      refine ⟨fP', fQ', fT', hPerm.trans ?_, hbP, hbQ, ?_, hbPQ, ?_, ?_⟩
      · apply Multiset.coe_eq_coe.mp
        simp only [← Multiset.coe_add, multiset_coe_cons_eq, ← Multiset.singleton_add]; ac_rfl
      · simp only [List.map_cons, List.sum_cons] at hbT; clear * - hbT hcT; omega
      · simp only [List.map_cons, List.sum_cons] at hbPT; clear * - hbPT hcT; omega
      · simp only [List.map_cons, List.sum_cons] at hbQT; clear * - hbQT hcT; omega

/-- Helper: boundary exception check for `realizable_h1_b_le2_forest_theta`. -/
private lemma forest_theta_not_exc {d p q t s b1 m h1 h2 : ℕ} {c : Multiset ℕ}
    {L O E for_raw shr_raw co_raw : List ℕ}
    (hd_eq : p + q + t + s = d) (hsum : c.sum = d)
    (hL_perm : (L : Multiset ℕ) = c) (hOE_p : (O ++ E).Perm L)
    (hO_spl : for_raw ++ shr_raw ++ co_raw ++ [h2, h1] = O)
    (hl_for : for_raw.length = m) (hl_shr : shr_raw.length = b1) (hl_co : co_raw.length = m)
    (h_for_mem : ∀ x ∈ for_raw, Odd x ∧ 3 ≤ x)
    (h_shr_mem : ∀ x ∈ shr_raw, Odd x ∧ 3 ≤ x)
    (h_co_mem : ∀ x ∈ co_raw, Odd x ∧ 3 ≤ x)
    (hh2_mem : Odd h2 ∧ 3 ≤ h2) (hh1_mem : Odd h1 ∧ 3 ≤ h1) (hh2_le_h1 : h2 ≤ h1)
    (hpqt_sum : p + q + t = 2 * (m + E.length + b1) + 6 +
      ((co_raw.map (fun x => (x - 3) / 2)).sum +
       ((E.map (fun x => (x - 2) / 2)).sum + (shr_raw.map (fun x => (x - 1) / 2)).sum)) +
      ((h1 - 3) / 2 + (h2 - 3) / 2) + (for_raw.map (fun x => 2 + (x - 1) / 2)).sum)
    (hnot_exc : ¬ (d = 17 ∧ p = 5 ∧ q = 5 ∧ t = 5 ∧ s = 2 ∧ b1 = 1 ∧ c = 5 ::ₘ Multiset.replicate 4 3)) :
    m = 1 → b1 = 1 → E.length = 0 →
      (co_raw.map (fun x => (x - 3) / 2)).sum +
        ((E.map (fun x => (x - 2) / 2)).sum + (shr_raw.map (fun x => (x - 1) / 2)).sum) = 1 →
      (h1 - 3) / 2 + (h2 - 3) / 2 = 1 →
      6 ≤ p ∨ 6 ≤ q ∨ 6 ≤ t := by
  intro hm1 hb1_1 hE0 hU1 huH1
  by_contra hle5; push Not at hle5
  have hE_nil : E = [] := List.eq_nil_of_length_eq_zero hE0
  rcases List.length_eq_one_iff.mp (hl_for.trans hm1) with ⟨xf, hfor_eq⟩
  rcases List.length_eq_one_iff.mp (hl_shr.trans hb1_1) with ⟨xs_v, hshr_eq⟩
  rcases List.length_eq_one_iff.mp (hl_co.trans hm1) with ⟨xc, hco_eq⟩
  have hxf_ok := h_for_mem xf (by rw [hfor_eq]; simp)
  have hxs_ok := h_shr_mem xs_v (by rw [hshr_eq]; simp)
  have hxc_ok := h_co_mem xc (by rw [hco_eq]; simp)
  have hfc_ge : 3 ≤ (for_raw.map (fun x => 2 + (x - 1) / 2)).sum := by
    rw [hfor_eq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h3 := hxf_ok.2; clear * - h3; omega
  have hp5 : p = 5 ∧ q = 5 ∧ t = 5 := by
    clear * - hle5 hm1 hb1_1 hE0 hU1 huH1 hfc_ge hpqt_sum; omega
  have hxf_eq : xf = 3 := by
    have h1' : (for_raw.map (fun x => 2 + (x - 1) / 2)).sum = 3 := by
      clear * - hp5 hm1 hb1_1 hE0 hU1 huH1 hpqt_sum; omega
    rw [hfor_eq] at h1'
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1'
    rcases hxf_ok.1 with ⟨k, hk⟩; have h3 := hxf_ok.2; clear * - h1' hk h3; omega
  have hxs_xc : xs_v = 3 ∧ xc = 3 := by
    rw [hE_nil, hshr_eq, hco_eq] at hU1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero] at hU1
    rcases hxs_ok.1 with ⟨k1, hk1⟩; rcases hxc_ok.1 with ⟨k2, hk2⟩
    have h31 := hxs_ok.2; have h32 := hxc_ok.2; clear * - hU1 hk1 hk2 h31 h32; omega
  have hh2_h1 : h2 = 3 ∧ h1 = 5 := by
    rcases hh1_mem.1 with ⟨k1, hk1⟩; rcases hh2_mem.1 with ⟨k2, hk2⟩
    have h31 := hh1_mem.2; have h32 := hh2_mem.2; clear * - huH1 hk1 hk2 h31 h32 hh2_le_h1; omega
  have hc_eq : c = 5 ::ₘ Multiset.replicate 4 3 := by
    have hO_val : O = [3, 3, 3, 3, 5] := by
      rw [← hO_spl, hfor_eq, hshr_eq, hco_eq, hxf_eq, hxs_xc.1, hxs_xc.2, hh2_h1.1, hh2_h1.2]; rfl
    have hL_p : (L : Multiset ℕ) = ([3, 3, 3, 3, 5] : List ℕ) := by
      apply Multiset.coe_eq_coe.mpr; refine hOE_p.symm.trans ?_; rw [hO_val, hE_nil]; simp
    rw [← hL_perm, hL_p]; decide
  have hd17 : d = 17 := by rw [← hsum, hc_eq]; decide
  have hs2 : s = 2 := by clear * - hd_eq hp5 hd17; omega
  exact hnot_exc ⟨hd17, hp5.1, hp5.2.1, hp5.2.2, hs2, hb1_1, hc_eq⟩

/-- Helper: properties of a forest sublist `M` drawn from `for_raw` (all odd `≥ 3`). -/
private lemma forest_theta_for_sub_props (M : List ℕ) (hM_odd : ∀ x ∈ M, Odd x ∧ 3 ≤ x) :
    (∀ pr ∈ M.map (fun x => (x, x)), 1 ≤ pr.1 ∧ pr.1 ≤ pr.2) ∧
    (M.map (fun x => (x, x)) ≠ [] → ∃ pr ∈ M.map (fun x => (x, x)), Odd pr.1) ∧
    (((M.map (fun x => (x, x))).map Prod.fst).filter (fun x => decide (Odd x))).length = M.length ∧
    2 * (M.map (fun x => (x, x))).length + ((M.map (fun x => (x, x))).map (fun pr : ℕ × ℕ => (pr.1 - 1) / 2)).sum +
      ((M.map (fun x => (x, x))).map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum =
      (M.map (fun x => 2 + (x - 1) / 2)).sum := by
  refine ⟨fun pr hpr => by
      rcases List.mem_map.mp hpr with ⟨x, hx, rfl⟩
      exact ⟨by have := (hM_odd x hx).2; omega, le_rfl⟩,
    fun hne => by
      have hMne : M ≠ [] := by intro h0; subst h0; simp at hne
      rcases List.exists_mem_of_ne_nil M hMne with ⟨x, hx⟩
      exact ⟨(x, x), List.mem_map.mpr ⟨x, hx, rfl⟩, (hM_odd x hx).1⟩,
    ?_, ?_⟩
  · rw [List.map_map]
    have hmf : M.map (Prod.fst ∘ fun x => (x, x)) = M := by simp [Function.comp_def]
    rw [hmf, List.filter_eq_self.mpr (fun x hx => decide_eq_true (hM_odd x hx).1)]
  · rw [List.length_map, List.map_map, List.map_map]
    have h0 : (M.map ((fun pr : ℕ × ℕ => pr.2 - pr.1) ∘ fun x => (x, x))).sum = 0 :=
      List.sum_eq_zero fun y hy => by rcases List.mem_map.mp hy with ⟨x, _, rfl⟩; simp
    rw [h0, add_zero]
    clear * -; induction M with
    | nil => simp
    | cons a as ih => simp only [List.length_cons, List.map_cons, List.sum_cons, Function.comp_def] at ih ⊢; omega

/-- Complete unconditional Forest-Theta theorem for `o > b1 + 2`, `3 ≤ p ≤ q ≤ t`, `s + 3 ≤ c.card`,
    and `p + q ≥ n0 + 4` (covers ALL `p + q ≥ c.card + 2` AND all pure `{2, 3}` with `p + q ≥ s + e + b1 + 4`),
    with the single explicit exception `(17, 5, 5, 5, 2, 1, {5, 3, 3, 3, 3})`. -/
private lemma realizable_h1_b_le2_forest_theta {d p q t s b1 : ℕ} {c : Multiset ℕ}
    (hp3 : 3 ≤ p) (hpq_le : p ≤ q) (hqt_le : q ≤ t)
    (_hs1 : 1 ≤ s) (hb1 : 1 ≤ b1)
    (hc2 : ∀ x ∈ c, 2 ≤ x) (hgcd1 : c.gcd = 1)
    (hs_card : s + 3 ≤ c.card)
    (hd_eq : p + q + t + s = d) (hsum : c.sum = d)
    (hcard_d : 2 * (c.card + s) + b1 + 2 = d)
    (ho_gt : b1 + 2 < (c.filter Odd).card)
    (hpq_n0 : c.card + 2 - ((c.filter Odd).card - b1 - 2) / 2 ≤ p + q)
    (hnot_exc : ¬ (d = 17 ∧ p = 5 ∧ q = 5 ∧ t = 5 ∧ s = 2 ∧ b1 = 1 ∧ c = 5 ::ₘ Multiset.replicate 4 3)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
  set L := c.sort (· ≤ ·)
  have hL_perm : (L : Multiset ℕ) = c := Multiset.sort_eq c (· ≤ ·)
  have hL_sort : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort c (· ≤ ·)
  have hL2 : ∀ x ∈ L, 2 ≤ x := fun x hx => hc2 x (hL_perm ▸ Multiset.mem_coe.mpr hx)
  set O := L.filter (fun x => decide (Odd x))
  set E := L.filter (fun x => decide (Even x))
  have hOE_p : (O ++ E).Perm L := (list_perm_partition_odd_even L).symm
  have hO_sort : O.Pairwise (· ≤ ·) := hL_sort.filter _
  have hO_len : O.length = (c.filter Odd).card := by
    dsimp only [O]; rw [← hL_perm, Multiset.filter_coe, Multiset.coe_card]
  have hO_par : Even (O.length - (b1 + 2)) := by
    have hmod := multiset_sum_mod2_eq_odd_card c
    rw [hsum, ← hO_len] at hmod; exact Nat.even_iff.mpr (by clear * - hcard_d hmod ho_gt hO_len; omega)
  set m := (O.length - (b1 + 2)) / 2
  have hm_ge1 : 1 ≤ m := by dsimp only [m]; rcases hO_par with ⟨k, hk⟩; clear * - ho_gt hO_len hk; omega
  have hO_eq_len : O.length = m + b1 + m + 2 := by
    dsimp only [m]; rcases hO_par with ⟨k, hk⟩; clear * - ho_gt hO_len hk; omega
  have hO_mem : ∀ x ∈ O, Odd x ∧ 3 ≤ x := fun x hx => by
    have hm := List.mem_filter.mp hx
    have ho : Odd x := of_decide_eq_true hm.2; have h2 := hL2 x hm.1
    rcases ho with ⟨k, hk⟩; exact ⟨⟨k, hk⟩, by omega⟩
  have hE_mem : ∀ x ∈ E, Even x ∧ 2 ≤ x := fun x hx => by
    have hm := List.mem_filter.mp hx; exact ⟨of_decide_eq_true hm.2, hL2 x hm.1⟩
  set for_raw := O.take m
  set shr_raw := (O.drop m).take b1
  set co_raw := ((O.drop m).drop b1).take m
  set hub_raw := ((O.drop m).drop b1).drop m
  have hO_spl : for_raw ++ shr_raw ++ co_raw ++ hub_raw = O := list_slice4_eq O m b1 m
  have hl_for : for_raw.length = m := by simp only [for_raw, List.length_take]; clear * - hO_eq_len; omega
  have hl_shr : shr_raw.length = b1 := by
    simp only [shr_raw, List.length_take, List.length_drop]; clear * - hO_eq_len; omega
  have hl_co : co_raw.length = m := by
    simp only [co_raw, List.length_take, List.length_drop]; clear * - hO_eq_len; omega
  have hl_hub : hub_raw.length = 2 := by
    simp only [hub_raw, List.length_drop]; clear * - hO_eq_len; omega
  obtain ⟨h2, h1, hhub_eq⟩ : ∃ h2 h1, hub_raw = [h2, h1] := by
    rcases hub_raw with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hl_hub
    exact ⟨a, b, rfl⟩
  rw [hhub_eq] at hO_spl
  have hO_pw : (for_raw ++ shr_raw ++ co_raw ++ [h2, h1]).Pairwise (· ≤ ·) := hO_spl ▸ hO_sort
  have h_for_mem : ∀ x ∈ for_raw, Odd x ∧ 3 ≤ x := fun x hx =>
    hO_mem x (hO_spl ▸ List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hx))))))
  have h_shr_mem : ∀ x ∈ shr_raw, Odd x ∧ 3 ≤ x := fun x hx =>
    hO_mem x (hO_spl ▸ List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hx))))))
  have h_co_mem : ∀ x ∈ co_raw, Odd x ∧ 3 ≤ x := fun x hx =>
    hO_mem x (hO_spl ▸ List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hx))))
  have hh2_mem : Odd h2 ∧ 3 ≤ h2 := hO_mem h2 (hO_spl ▸ List.mem_append.mpr (Or.inr (by simp)))
  have hh1_mem : Odd h1 ∧ 3 ≤ h1 := hO_mem h1 (hO_spl ▸ List.mem_append.mpr (Or.inr (by simp)))
  have hh2_le_h1 : h2 ≤ h1 :=
    (List.pairwise_cons.mp (List.pairwise_append.mp hO_pw).2.1).1 h1 (by simp)
  have hfor_le_shr : ∀ x ∈ for_raw, ∀ y ∈ shr_raw, x ≤ y := fun x hx y hy =>
    (List.pairwise_append.mp ((List.pairwise_append.mp ((List.pairwise_append.mp hO_pw).1)).1)).2.2 x hx y hy
  have hfor_le_co : ∀ x ∈ for_raw, ∀ y ∈ co_raw, x ≤ y := fun x hx y hy =>
    (List.pairwise_append.mp ((List.pairwise_append.mp hO_pw).1)).2.2 x (List.mem_append.mpr (Or.inl hx)) y hy
  have hco_le_h2 : ∀ y ∈ co_raw, y ≤ h2 := fun y hy =>
    (List.pairwise_append.mp hO_pw).2.2 y (List.mem_append.mpr (Or.inr hy)) h2 (by simp)
  have hshr_le_h2 : ∀ y ∈ shr_raw, y ≤ h2 := fun y hy =>
    (List.pairwise_append.mp hO_pw).2.2 y (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hy)))) h2 (by simp)
  have hfor_le_h2 : ∀ y ∈ for_raw, y ≤ h2 := fun y hy =>
    (List.pairwise_append.mp hO_pw).2.2 y (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hy)))) h2 (by simp)
  set core_o := co_raw.map (fun x => (x, x))
  set core_e := E.map (fun x => (x, x)) ++ shr_raw.map (fun x => (x - 1, x))
  set n0 := m + E.length + b1
  set uH := (h1 - 3) / 2 + (h2 - 3) / 2
  set U := (core_o.map (fun pr : ℕ × ℕ => (pr.1 - 3) / 2 + (pr.2 - pr.1))).sum +
      (core_e.map (fun pr : ℕ × ℕ => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum
  have hco_u_eq : (core_o.map (fun pr : ℕ × ℕ => (pr.1 - 3) / 2 + (pr.2 - pr.1))).sum =
      (co_raw.map (fun x => (x - 3) / 2)).sum := by
    simp [core_o, List.map_map, Function.comp_def]
  have hce_u_eq : (core_e.map (fun pr : ℕ × ℕ => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum =
      (E.map (fun x => (x - 2) / 2)).sum + (shr_raw.map (fun x => (x - 1) / 2)).sum := by
    have hshr_u : ((shr_raw.map (fun x => (x - 1, x))).map (fun pr : ℕ × ℕ => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum =
        (shr_raw.map (fun x => (x - 1) / 2)).sum := by
      rw [List.map_map]; apply congrArg List.sum; apply List.map_congr_left
      intro x hx; have := (h_shr_mem x hx).2; dsimp only [Function.comp_def]; omega
    dsimp only [core_e]
    rw [List.map_append, List.sum_append, hshr_u]
    congr 1; simp [List.map_map, Function.comp_def]
  have hU_val : U = (co_raw.map (fun x => (x - 3) / 2)).sum +
      ((E.map (fun x => (x - 2) / 2)).sum + (shr_raw.map (fun x => (x - 1) / 2)).sum) := by
    dsimp only [U]; rw [hco_u_eq, hce_u_eq]
  have heu : 1 ≤ E.length ∨ 1 ≤ uH := by
    by_contra hneg; push Not at hneg
    have hE0 : E = [] := List.eq_nil_of_length_eq_zero (by clear * - hneg; omega)
    have hh1_3 : h1 = 3 := by
      dsimp only [uH] at hneg; rcases hh1_mem.1 with ⟨k, hk⟩; have h3 := hh1_mem.2
      clear * - hneg hk h3; omega
    have hall3 : ∀ x ∈ c, 3 ∣ x := by
      intro x hx
      have hxL : x ∈ L := Multiset.mem_coe.mp (hL_perm.symm ▸ hx)
      have hxO : x ∈ O := by
        have hm := hOE_p.symm.mem_iff.mp hxL; rw [hE0, List.append_nil] at hm; exact hm
      have hge3 := (hO_mem x hxO).2
      have hle3 : x ≤ 3 := by
        rw [← hh1_3]; rw [← hO_spl] at hxO
        rcases List.mem_append.mp hxO with hL1 | hR1
        · exact (List.pairwise_append.mp hO_pw).2.2 x hL1 h1 (by simp)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR1
          rcases hR1 with rfl | rfl
          · exact hh2_le_h1
          · exact le_rfl
      have hxeq : x = 3 := by clear * - hge3 hle3; omega
      rw [hxeq]
    have hdvd : 3 ∣ c.gcd := Multiset.dvd_gcd.mpr hall3
    rw [hgcd1] at hdvd; omega
  have hsum_odd_id : ∀ M : List ℕ, (∀ x ∈ M, Odd x ∧ 3 ≤ x) →
      M.sum = 3 * M.length + 2 * (M.map (fun x => (x - 3) / 2)).sum := by
    intro M hM; induction M with
    | nil => simp
    | cons x xs ih =>
      have h1' := hM x (by simp); have h2' := ih (fun y hy => hM y (by simp [hy]))
      rcases h1'.1 with ⟨k, hk⟩; simp only [List.sum_cons, List.length_cons, List.map_cons]; omega
  have hsum_shr_id : ∀ M : List ℕ, (∀ x ∈ M, Odd x ∧ 3 ≤ x) →
      M.sum = M.length + 2 * (M.map (fun x => (x - 1) / 2)).sum := by
    intro M hM; induction M with
    | nil => simp
    | cons x xs ih =>
      have h1' := hM x (by simp); have h2' := ih (fun y hy => hM y (by simp [hy]))
      rcases h1'.1 with ⟨k, hk⟩; simp only [List.sum_cons, List.length_cons, List.map_cons]; omega
  have hsum_ev_id : ∀ M : List ℕ, (∀ x ∈ M, Even x ∧ 2 ≤ x) →
      M.sum = 2 * M.length + 2 * (M.map (fun x => (x - 2) / 2)).sum := by
    intro M hM; induction M with
    | nil => simp
    | cons x xs ih =>
      have h1' := hM x (by simp); have h2' := ih (fun y hy => hM y (by simp [hy]))
      rcases h1'.1 with ⟨k, hk⟩; simp only [List.sum_cons, List.length_cons, List.map_cons]; omega
  have hc_card_eq : c.card = 2 + m + n0 := by
    have h1' := hOE_p.length_eq
    rw [List.length_append] at h1'
    rw [← hL_perm, Multiset.coe_card]
    dsimp only [n0]; clear * - h1' hO_eq_len; omega
  have hd_split : d = for_raw.sum + shr_raw.sum + co_raw.sum + h2 + h1 + E.sum := by
    have h1' := hOE_p.sum_eq
    rw [List.sum_append] at h1'
    have hLsum : L.sum = d := by rw [← hsum, ← hL_perm, Multiset.sum_coe]
    have h2' := congrArg List.sum hO_spl
    simp only [List.sum_append, List.sum_cons, List.sum_nil] at h2'
    clear * - h1' hLsum h2'; omega
  have hshr_ge : b1 ≤ (shr_raw.map (fun x => (x - 1) / 2)).sum := by
    have h1' := list_length_mul_le_sum (L := shr_raw.map (fun x => (x - 1) / 2)) (a := 1)
      (fun y hy => by rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩; have := (h_shr_mem z hz).2; omega)
    rw [List.length_map, hl_shr, mul_one] at h1'; exact h1'
  have hs_id : s = (for_raw.map (fun x => (x - 1) / 2)).sum + (co_raw.map (fun x => (x - 3) / 2)).sum +
      (shr_raw.map (fun x => (x - 1) / 2)).sum - b1 + (E.map (fun x => (x - 2) / 2)).sum + uH := by
    have h1' := hsum_shr_id for_raw h_for_mem
    have h2' := hsum_shr_id shr_raw h_shr_mem
    have h3' := hsum_odd_id co_raw h_co_mem
    have h4' := hsum_ev_id E hE_mem
    rcases hh1_mem.1 with ⟨k1, hk1⟩; rcases hh2_mem.1 with ⟨k2, hk2⟩
    have h1_3 := hh1_mem.2; have h2_3 := hh2_mem.2
    dsimp only [uH, n0] at *
    clear * - h1' h2' h3' h4' hl_for hl_shr hl_co hc_card_eq hd_split hcard_d hshr_ge hk1 hk2 h1_3 h2_3; omega
  have hfor_cost_sum : (for_raw.map (fun x => 2 + (x - 1) / 2)).sum =
      2 * m + (for_raw.map (fun x => (x - 1) / 2)).sum := by
    have hf : ∀ M : List ℕ, (M.map (fun x => 2 + (x - 1) / 2)).sum =
        2 * M.length + (M.map (fun x => (x - 1) / 2)).sum := by
      intro M; induction M with | nil => simp | cons a as iha => simp only [List.map_cons, List.sum_cons, List.length_cons, iha]; omega
    rw [hf, hl_for]
  have hpqt_sum : p + q + t = 2 * n0 + 6 + U + uH + (for_raw.map (fun x => 2 + (x - 1) / 2)).sum := by
    rw [hU_val, hfor_cost_sum]
    clear * - hd_eq hcard_d hc_card_eq hs_id hshr_ge; omega
  have hfor_all : ∀ x ∈ for_raw, Odd x ∧ 3 ≤ x ∧
      m * ((x - 3) / 2) + b1 * ((x - 1) / 2) ≤ U ∧ 2 * ((x - 3) / 2) ≤ uH := by
    intro x hx
    refine ⟨(h_for_mem x hx).1, (h_for_mem x hx).2, ?_, ?_⟩
    · have h1' : m * ((x - 3) / 2) ≤ (co_raw.map (fun y => (y - 3) / 2)).sum := by
        have hl := list_length_mul_le_sum (L := co_raw.map (fun y => (y - 3) / 2)) (a := (x - 3) / 2)
          (fun z hz => by rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩; have := hfor_le_co x hx y hy; omega)
        rw [List.length_map, hl_co] at hl; exact hl
      have h2' : b1 * ((x - 1) / 2) ≤ (shr_raw.map (fun y => (y - 1) / 2)).sum := by
        have hl := list_length_mul_le_sum (L := shr_raw.map (fun y => (y - 1) / 2)) (a := (x - 1) / 2)
          (fun z hz => by rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩; have := hfor_le_shr x hx y hy; omega)
        rw [List.length_map, hl_shr] at hl; exact hl
      rw [hU_val]; clear * - h1' h2'; omega
    · have hle := hfor_le_h2 x hx; dsimp only [uH]; clear * - hle hh2_le_h1; omega
  have hnot_exc' : m = 1 → b1 = 1 → E.length = 0 → U = 1 → uH = 1 → 6 ≤ p ∨ 6 ≤ q ∨ 6 ≤ t := by
    rw [hU_val]; dsimp only [uH]
    exact forest_theta_not_exc hd_eq hsum hL_perm hOE_p hO_spl hl_for hl_shr hl_co
      h_for_mem h_shr_mem h_co_mem hh2_mem hh1_mem hh2_le_h1 (by rwa [hU_val] at hpqt_sum) hnot_exc
  have hpq_n0' : n0 + 4 ≤ p + q := by
    have hm_eq_c : ((c.filter Odd).card - b1 - 2) / 2 = m := by
      dsimp only [m]; rw [← hO_len, Nat.sub_sub]
    rw [hm_eq_c] at hpq_n0; clear * - hpq_n0 hc_card_eq; omega
  rcases forest_place_odds_loop hb1 rfl heu for_raw [] [] [] p q t
      (by simp [hl_for]) hp3 (by clear * - hp3 hpq_le; omega) (by clear * - hp3 hpq_le hqt_le; omega)
      (by simp; clear * - hp3; omega) (by simp; clear * - hp3 hpq_le; omega)
      (by simp; clear * - hp3 hpq_le hqt_le; omega)
      hpq_n0' (by clear * - hpq_n0' hqt_le; omega) (by clear * - hpq_n0' hpq_le hqt_le; omega)
      hpqt_sum hfor_all (fun _ => hnot_exc') with
    ⟨fP_r, fQ_r, fT_r, hfor_perm, hbP, hbQ, hbT, hbPQ, hbPT, hbQT⟩
  simp only [List.append_nil, List.map_nil, List.sum_nil, add_zero] at hfor_perm hbP hbQ hbT hbPQ hbPT hbQT
  set fP := fP_r.map (fun x => (x, x))
  set fQ := fQ_r.map (fun x => (x, x))
  set fT := fT_r.map (fun x => (x, x))
  have hP_odd_m : ∀ x ∈ fP_r, Odd x ∧ 3 ≤ x := fun x hx =>
    h_for_mem x (hfor_perm.mem_iff.mp (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hx)))))
  have hQ_odd_m : ∀ x ∈ fQ_r, Odd x ∧ 3 ≤ x := fun x hx =>
    h_for_mem x (hfor_perm.mem_iff.mp (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hx)))))
  have hT_odd_m : ∀ x ∈ fT_r, Odd x ∧ 3 ≤ x := fun x hx =>
    h_for_mem x (hfor_perm.mem_iff.mp (List.mem_append.mpr (Or.inr hx)))
  rcases forest_theta_for_sub_props fP_r hP_odd_m with ⟨hfP_ok, hfP_odd, hfP_olen, hfP_cost⟩
  rcases forest_theta_for_sub_props fQ_r hQ_odd_m with ⟨hfQ_ok, hfQ_odd, hfQ_olen, hfQ_cost⟩
  rcases forest_theta_for_sub_props fT_r hT_odd_m with ⟨hfT_ok, hfT_odd, hfT_olen, hfT_cost⟩
  have hperm_c : h1 ::ₘ h2 ::ₘ (((core_o ++ core_e ++ fP ++ fQ ++ fT).map Prod.snd : List ℕ) : Multiset ℕ) = c := by
    rw [← hL_perm]; apply Multiset.coe_eq_coe.mpr
    have hmap_snd : (core_o ++ core_e ++ fP ++ fQ ++ fT).map Prod.snd =
        co_raw ++ E ++ shr_raw ++ fP_r ++ fQ_r ++ fT_r := by
      simp [core_o, core_e, fP, fQ, fT, List.map_append, List.map_map, Function.comp_def, List.append_assoc]
    rw [hmap_snd]
    have hp1 : (h1 :: h2 :: (co_raw ++ E ++ shr_raw ++ fP_r ++ fQ_r ++ fT_r)).Perm
        ((fP_r ++ fQ_r ++ fT_r) ++ shr_raw ++ co_raw ++ [h2, h1] ++ E) := by
      apply Multiset.coe_eq_coe.mp
      simp only [← Multiset.coe_add, multiset_coe_cons_eq, Multiset.coe_nil,
        ← Multiset.singleton_add, add_zero]
      ac_rfl
    have hp2 : ((fP_r ++ fQ_r ++ fT_r) ++ shr_raw ++ co_raw ++ [h2, h1] ++ E).Perm (O ++ E) := by
      rw [← hO_spl]
      exact ((((hfor_perm.append_right shr_raw).append_right co_raw).append_right [h2, h1]).append_right E)
    exact (hp1.trans hp2).trans hOE_p
  have hr_eq : ((core_o ++ core_e ++ fP ++ fQ ++ fT).map (fun pr : ℕ × ℕ => pr.2 - pr.1)).sum +
      (h1 - h1) + (h2 - h2) = b1 := by
    simp only [core_o, core_e, fP, fQ, fT, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      Nat.sub_self, add_zero]
    have h0 : ∀ M : List ℕ, (M.map (fun _ : ℕ => (0 : ℕ))).sum = 0 := fun M =>
      List.sum_eq_zero fun y hy => by rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; rfl
    have h1' : (shr_raw.map (fun x => x - (x - 1))).sum = b1 := by
      have hrep : shr_raw.map (fun x => x - (x - 1)) = List.replicate shr_raw.length 1 := by
        apply List.eq_replicate_iff.mpr; refine ⟨by simp, fun y hy => ?_⟩
        rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩; have := (h_shr_mem z hz).2; omega
      rw [hrep, List.sum_replicate, smul_eq_mul, mul_one, hl_shr]
    simp only [h0, h1', zero_add, add_zero]
  have hco_len_ce : core_o.length + core_e.length = n0 := by
    simp only [core_o, core_e, List.length_append, List.length_map, hl_co, hl_shr]; dsimp only [n0]; omega
  have he_max : core_e = [] ∨ ∃ a ∈ core_e,
      (∀ x ∈ core_e, (x.1 - 2) / 2 + (x.2 - x.1) ≤ (a.1 - 2) / 2 + (a.2 - a.1)) ∧
      (2 * ((a.1 - 2) / 2 + (a.2 - a.1)) ≤ U + 2 * uH ∨
       3 * ((a.1 - 2) / 2 + (a.2 - a.1)) + 1 ≤ (core_o.length + core_e.length) + 2 * U + 2 * uH) := by
    by_cases hnil : core_e = []
    · exact Or.inl hnil
    · right
      rcases list_exists_max_by (fun pr : ℕ × ℕ => (pr.1 - 2) / 2 + (pr.2 - pr.1)) core_e hnil with ⟨a, ha_in, ha_max⟩
      refine ⟨a, ha_in, ha_max, ?_⟩
      have hua_le_U : (a.1 - 2) / 2 + (a.2 - a.1) ≤ U := by
        have hle : (a.1 - 2) / 2 + (a.2 - a.1) ≤
            (core_e.map (fun pr : ℕ × ℕ => (pr.1 - 2) / 2 + (pr.2 - pr.1))).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨a, ha_in, rfl⟩)
        dsimp only [U]; clear * - hle; omega
      rcases List.mem_append.mp ha_in with haE | haS
      · right
        rcases List.mem_map.mp haE with ⟨v, hvE, rfl⟩
        have hv_le_E : (v - 2) / 2 ≤ (E.map (fun x => (x - 2) / 2)).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨v, hvE, rfl⟩)
        have hfor_ge_m : m ≤ (for_raw.map (fun x => (x - 1) / 2)).sum := by
          have hl := list_length_mul_le_sum (L := for_raw.map (fun x => (x - 1) / 2)) (a := 1)
            (fun y hy => by rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩; have := (h_for_mem z hz).2; omega)
          rw [List.length_map, hl_for, mul_one] at hl; exact hl
        have hn0_ge : (v - 2) / 2 + 1 ≤ n0 := by
          clear * - hs_card hc_card_eq hs_id hv_le_E hfor_ge_m hshr_ge; omega
        simp only [Nat.sub_self, add_zero] at hua_le_U ⊢
        rw [hco_len_ce]; clear * - hua_le_U hn0_ge; omega
      · rcases List.mem_map.mp haS with ⟨v, hvS, rfl⟩
        have hv_mem := h_shr_mem v hvS
        have hv_le_h2 : v ≤ h2 := hshr_le_h2 v hvS
        have huv : (v - 1 - 2) / 2 + (v - (v - 1)) = (v - 1) / 2 := by have := hv_mem.2; omega
        rw [huv] at hua_le_U ⊢
        by_cases hv3 : v = 3
        · right; rw [hco_len_ce]; dsimp only [n0]; clear * - hv3 hm_ge1 hb1 hua_le_U; omega
        · left
          rcases hv_mem.1 with ⟨k, hk⟩; have h3 := hv_mem.2
          have huH_ge : v - 3 ≤ uH := by
            dsimp only [uH]; clear * - hv_le_h2 hh2_le_h1 hk h3; omega
          clear * - hv3 hk h3 huH_ge hua_le_U; omega
  exact hasC2Theta_forest_of_shrink (d := d) (p := p) (q := q) (t := t) (s := s) (r := b1)
    (h1_s := h1) (h1 := h1) (h2_s := h2) (h2 := h2) core_o core_e fP fQ fT
    hh1_mem hh2_mem le_rfl le_rfl
    (fun pr hpr => by rcases List.mem_map.mp hpr with ⟨x, hx, rfl⟩; exact ⟨(h_co_mem x hx).1, (h_co_mem x hx).2, le_rfl⟩)
    (fun pr hpr => by
      rcases List.mem_append.mp hpr with h | h
      · rcases List.mem_map.mp h with ⟨x, hx, rfl⟩; exact ⟨(hE_mem x hx).1, (hE_mem x hx).2, le_rfl⟩
      · rcases List.mem_map.mp h with ⟨x, hx, rfl⟩
        rcases (h_shr_mem x hx).1 with ⟨k, hk⟩; have h3 := (h_shr_mem x hx).2
        exact ⟨⟨k, by omega⟩, by omega, by omega⟩)
    hfP_ok hfQ_ok hfT_ok hfP_odd hfQ_odd hfT_odd
    (by rw [hfP_olen, hfQ_olen, hfT_olen]; have hl := hfor_perm.length_eq; simp only [List.length_append, core_o, List.length_map, hl_co, hl_for] at hl ⊢; exact hl)
    hperm_c hd_eq hsum hcard_d hr_eq
    (by rw [hfP_cost, hfP_olen]; exact hbP)
    (by rw [hfQ_cost, hfQ_olen]; exact hbQ)
    (by rw [hfT_cost, hfT_olen]; exact hbT)
    (by rw [hfP_cost, hfQ_cost, hco_len_ce]; clear * - hbP hbQ hbPQ; omega)
    (by rw [hfP_cost, hfT_cost, hco_len_ce]; clear * - hbP hbT hbPT; omega)
    (by rw [hfQ_cost, hfT_cost, hco_len_ce]; clear * - hbQ hbT hbQT; omega)
    (fun pr hpr => by
      rcases List.mem_map.mp hpr with ⟨x, hx, rfl⟩
      have hle := hco_le_h2 x hx; simp only [Nat.sub_self, add_zero]
      dsimp only [uH] at *; clear * - hle hh2_le_h1; omega)
    (by simpa only [U, uH, Nat.sub_self, add_zero] using he_max)

private lemma fullCycleType_of_formPermProd {d : ℕ} (p : Perm (Fin d))
    (L : List (List (Fin d))) (hp : p = formPermProd L)
    (hnodup : ∀ l ∈ L, l.Nodup) (hlen : ∀ l ∈ L, 2 ≤ l.length)
    (hdisj : L.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2)) :
    fullCycleType p = (L.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (L.map List.length).sum) 1 := by
  subst hp
  simp only [fullCycleType, cycleType_formPermProd L hnodup hlen hdisj, Multiset.sum_coe]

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
    have hx_inv : x = (y * z)⁻¹ := eq_inv_of_mul_eq_one_right hmul_yzx
    rw [hx_inv, mul_assoc, inv_mul_cancel]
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

/-- Concrete d = 17 map realizable_17_5552_33335: a = [5, 5, 5, 1, 1], b = [2, 2, 2, 2, 2, 2, 2, 2, 1], c = [5, 3, 3, 3, 3]. -/
private def realizable_17_5552_33335X : Perm (Fin 17) := formPermProd [[0, 12, 16, 14, 11], [1, 13, 4, 8, 10], [2, 9, 3, 5, 6]]

private def realizable_17_5552_33335Y : Perm (Fin 17) := formPermProd [[0, 13], [1, 11], [2, 10], [3, 6], [4, 9], [5, 7], [12, 14], [15, 16]]

private def realizable_17_5552_33335Z : Perm (Fin 17) := formPermProd [[0, 1, 2, 3, 4], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16]]

private def realizable_17_5552_33335X_fn (v : Fin 17) : Fin 17 :=
  match v.val with
  | 0 => 12 | 12 => 16 | 16 => 14 | 14 => 11 | 11 => 0
  | 1 => 13 | 13 => 4 | 4 => 8 | 8 => 10 | 10 => 1
  | 2 => 9 | 9 => 3 | 3 => 5 | 5 => 6 | 6 => 2
  | 7 => 7 | 15 => 15 | _ => 0

private def realizable_17_5552_33335Y_fn (v : Fin 17) : Fin 17 :=
  match v.val with
  | 0 => 13 | 13 => 0
  | 1 => 11 | 11 => 1
  | 2 => 10 | 10 => 2
  | 3 => 6 | 6 => 3
  | 4 => 9 | 9 => 4
  | 5 => 7 | 7 => 5
  | 12 => 14 | 14 => 12
  | 15 => 16 | 16 => 15
  | 8 => 8 | _ => 0

private def realizable_17_5552_33335Z_fn (v : Fin 17) : Fin 17 :=
  match v.val with
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0
  | 5 => 6 | 6 => 7 | 7 => 5
  | 8 => 9 | 9 => 10 | 10 => 8
  | 11 => 12 | 12 => 13 | 13 => 11
  | 14 => 15 | 15 => 16 | 16 => 14 | _ => 0

private def realizable_17_5552_33335Path (v : Fin 17) : List Bool :=
  match v.val with
  | 0 => []
  | 1 => [true]
  | 2 => [true, true]
  | 3 => [true, true, true]
  | 4 => [true, true, true, true]
  | 5 => [false, true, false, true, true, true]
  | 6 => [false, true, true, true]
  | 7 => [true, false, true, true, true]
  | 8 => [true, false, true, true]
  | 9 => [true, true, false, true, true]
  | 10 => [false, true, true]
  | 11 => [true, false]
  | 12 => [true, true, false]
  | 13 => [false]
  | 14 => [false, true, true, false]
  | 15 => [true, false, true, true, false]
  | 16 => [false, true, false, true, true, false]
  | _ => []

private lemma realizable_17_5552_33335 :
    ∃ x y z : Perm (Fin 17),
      fullCycleType x = 1 ::ₘ 1 ::ₘ Multiset.replicate 3 5 ∧
      fullCycleType y = 1 ::ₘ Multiset.replicate 8 2 ∧
      fullCycleType z = 5 ::ₘ Multiset.replicate 4 3 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hfx : ∀ v : Fin 17, realizable_17_5552_33335X v = realizable_17_5552_33335X_fn v := fun v => by fin_cases v <;> decide
  have hfy : ∀ v : Fin 17, realizable_17_5552_33335Y v = realizable_17_5552_33335Y_fn v := fun v => by fin_cases v <;> decide
  have hfz : ∀ v : Fin 17, realizable_17_5552_33335Z v = realizable_17_5552_33335Z_fn v := fun v => by fin_cases v <;> decide
  have ⟨hxyz, htr⟩ := mkBaseTrans (by omega : 0 < 17) realizable_17_5552_33335X realizable_17_5552_33335Y realizable_17_5552_33335Z realizable_17_5552_33335Y_fn realizable_17_5552_33335Z_fn realizable_17_5552_33335X_fn realizable_17_5552_33335Path
    hfy hfz hfx (by decide) (by decide)
  have hrealizable_17_5552_33335X : fullCycleType realizable_17_5552_33335X = 1 ::ₘ 1 ::ₘ Multiset.replicate 3 5 := by
    rw [fullCycleType_of_formPermProd realizable_17_5552_33335X [[0, 12, 16, 14, 11], [1, 13, 4, 8, 10], [2, 9, 3, 5, 6]] rfl
      (by decide) (by decide) (by decide)]
    decide
  have hrealizable_17_5552_33335Y : fullCycleType realizable_17_5552_33335Y = 1 ::ₘ Multiset.replicate 8 2 := by
    rw [fullCycleType_of_formPermProd realizable_17_5552_33335Y [[0, 13], [1, 11], [2, 10], [3, 6], [4, 9], [5, 7], [12, 14], [15, 16]] rfl
      (by decide) (by decide) (by decide)]
    decide
  have hrealizable_17_5552_33335Z : fullCycleType realizable_17_5552_33335Z = 5 ::ₘ Multiset.replicate 4 3 := by
    rw [fullCycleType_of_formPermProd realizable_17_5552_33335Z [[0, 1, 2, 3, 4], [5, 6, 7], [8, 9, 10], [11, 12, 13], [14, 15, 16]] rfl
      (by decide) (by decide) (by decide)]
    decide
  exact ⟨realizable_17_5552_33335X, realizable_17_5552_33335Y, realizable_17_5552_33335Z, hrealizable_17_5552_33335X, hrealizable_17_5552_33335Y, hrealizable_17_5552_33335Z, hxyz, htr⟩

private lemma realizable_17_5552_33335_h2 :
    ∃ x y z : Perm (Fin 17),
      fullCycleType x = 5 ::ₘ 5 ::ₘ 5 ::ₘ Multiset.replicate 2 1 ∧
      fullCycleType y = Multiset.replicate 8 2 + Multiset.replicate 1 1 ∧
      fullCycleType z = 5 ::ₘ Multiset.replicate 4 3 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases realizable_17_5552_33335 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, hfz, hxyz, htr⟩
  · rw [hfx]; decide
  · rw [hfy]; decide

/-- Iterate `lift_opA` along a list `L` of pairwise `y`-disjoint and `z`-disjoint `(2, 2)` darts. -/
private lemma lift_opA_list {k : ℕ} :
    ∀ {d : ℕ} {a b_rem c_rem : Multiset ℕ} (x y z : Perm (Fin d)) (L : List (Fin d)),
      L.length = k →
      x * y * z = 1 → Transitive x y z →
      fullCycleType x = a →
      fullCycleType y = Multiset.replicate k 2 + b_rem →
      fullCycleType z = Multiset.replicate k 2 + c_rem →
      (∀ u ∈ L, oL y u = 2 ∧ oL z u = 2) →
      L.Pairwise (fun u v => ¬ y.SameCycle u v ∧ ¬ z.SameCycle u v) →
      ∃ x' y' z' : Perm (Fin (d + k)),
        fullCycleType x' = a + Multiset.replicate k 1 ∧
        fullCycleType y' = Multiset.replicate k 3 + b_rem ∧
        fullCycleType z' = Multiset.replicate k 3 + c_rem ∧
        x' * y' * z' = 1 ∧ Transitive x' y' z' := by
  induction k with
  | zero =>
    intro d a b_rem c_rem x y z _ _ hxyz htr hfx hfy hfz _ _
    exact ⟨x, y, z, by simpa using hfx, by simpa using hfy, by simpa using hfz, hxyz, htr⟩
  | succ m ih =>
    intro d a b_rem c_rem x y z L hlen hxyz htr hfx hfy hfz h22 hpw
    rcases L with _ | ⟨u, rest⟩
    · simp at hlen
    · have hu22 := h22 u (by simp)
      have hpw_cons := List.pairwise_cons.mp hpw
      obtain ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy_ne, _, hz_ne, _⟩ := lift_opA hxyz htr u
      set x1 := swap u.succ 0 * ext0 x * swap u.succ 0
      set y1 := swap u.succ 0 * ext0 y
      set z1 := ext0 z * swap u.succ 0
      have hfy1' : fullCycleType y1 = Multiset.replicate m 2 + (3 ::ₘ b_rem) := by
        rw [hfy, hu22.1, Multiset.replicate_succ] at hfy1
        have hc : fullCycleType y1 + {2} = (Multiset.replicate m 2 + (3 ::ₘ b_rem)) + {2} := by
          rw [hfy1]; simp only [← Multiset.singleton_add]; abel
        exact add_right_cancel hc
      have hfz1' : fullCycleType z1 = Multiset.replicate m 2 + (3 ::ₘ c_rem) := by
        rw [hfz, hu22.2, Multiset.replicate_succ] at hfz1
        have hc : fullCycleType z1 + {2} = (Multiset.replicate m 2 + (3 ::ₘ c_rem)) + {2} := by
          rw [hfz1]; simp only [← Multiset.singleton_add]; abel
        exact add_right_cancel hc
      have hrest_22 : ∀ v ∈ rest.map Fin.succ, oL y1 v = 2 ∧ oL z1 v = 2 := by
        intro v hv; rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
        have hnw := hpw_cons.1 w hw
        have hw22 := h22 w (by simp [hw])
        exact ⟨by rw [(hy_ne w hnw.1).1, hw22.1], by rw [(hz_ne w hnw.2).1, hw22.2]⟩
      have hrest_pw : (rest.map Fin.succ).Pairwise (fun a b => ¬ y1.SameCycle a b ∧ ¬ z1.SameCycle a b) := by
        rw [List.pairwise_map]
        exact hpw_cons.2.imp fun {w1 w2} hne =>
          ⟨fun h => hne.1 ((sameCycle_swap_zero_mul_iff y u w1 w2).mp h),
           fun h => hne.2 ((sameCycle_mul_swap_zero_iff z u w1 w2).mp h)⟩
      rcases ih x1 y1 z1 (rest.map Fin.succ) (by simp at hlen ⊢; exact hlen) hxyz1 htr1
          (by rw [hfx1, hfx]) hfy1' hfz1' hrest_22 hrest_pw with
        ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩
      have hd_eq : (d + 1) + m = d + (m + 1) := by omega
      refine realizable_cast hd_eq ⟨x', y', z', ?_, ?_, ?_, hxyz', htr'⟩
      · rw [hfx', Multiset.replicate_succ]
        simp only [← Multiset.singleton_add]; abel
      · rw [hfy', Multiset.replicate_succ]
        simp only [← Multiset.singleton_add]; abel
      · rw [hfz', Multiset.replicate_succ]
        simp only [← Multiset.singleton_add]; abel

/-- Disjoint `(2, 2)` matching when `y` is supported on `{1, 2}` (`∀ v, oL y v ≤ 2`) and
    `S ⊆ {v : oL z v = 2}` is `z`-invariant and proper (`S ≠ univ`):
    every `2`-cycle of `z` in `S` matches to a distinct `2`-cycle of `y`! -/
private lemma exists_disjoint_22_matching_b_le2 {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hy_le2 : ∀ v : Fin d, oL y v ≤ 2) :
    ∀ (k : ℕ) (S : Finset (Fin d)),
      S.card = 2 * k → S ≠ Finset.univ →
      (∀ v ∈ S, oL z v = 2 ∧ z v ∈ S) →
      ∃ L : List (Fin d), L.length = k ∧ (∀ u ∈ L, u ∈ S ∧ oL y u = 2) ∧
        L.Pairwise (fun u v => ¬ y.SameCycle u v ∧ ¬ z.SameCycle u v) := by
  intro k
  induction k with
  | zero =>
    intro S _ _ _
    exact ⟨[], rfl, by simp, List.Pairwise.nil⟩
  | succ k ih =>
    intro S hcard hne hS
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hnot_inv : ¬ ∀ a ∈ S, y a ∈ S := by
      intro hinv
      have hex_out : ∃ w : Fin d, w ∉ S := by
        by_contra hall; push Not at hall
        exact hne (Finset.eq_univ_iff_forall.mpr hall)
      rcases hS_ne with ⟨u0, hu0⟩
      rcases hex_out with ⟨w0, hw0⟩
      rcases (transitive_iff_yz hxyz).mp htr u0 w0 with ⟨g, hg, hguw⟩
      have hstab : ∀ f ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))), ∀ u ∈ S, f u ∈ S := by
        intro f hf
        induction hf using Subgroup.closure_induction with
        | mem s hs =>
          rcases hs with rfl | rfl
          · exact hinv
          · exact fun u hu => (hS u hu).2
        | one => exact fun u hu => hu
        | mul f1 f2 _ _ ih1 ih2 => exact fun u hu => ih1 (f2 u) (ih2 u hu)
        | inv f _ ihf =>
          -- `f` maps `S` injectively into `S` (`Finset`), hence bijectively on `S`, so `f⁻¹` maps `S` into `S`!
          have himg : S.image f = S :=
            Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr ihf)
              (by rw [Finset.card_image_of_injective S f.injective])
          intro u hu
          have hm : u ∈ S.image f := himg.symm ▸ hu
          rcases Finset.mem_image.mp hm with ⟨v, hvS, hfv⟩
          have hinv_eq : f⁻¹ u = v := by rw [← hfv, perm_inv_apply]
          rw [hinv_eq]; exact hvS
      exact hw0 (hguw ▸ hstab g hg u0 hu0)
    push Not at hnot_inv
    rcases hnot_inv with ⟨a, haS, hya_not⟩
    have hya_ne : y a ≠ a := fun h => hya_not (h.symm ▸ haS)
    have hoya : oL y a = 2 := by
      have h1 : oL y a ≠ 1 := fun h => hya_ne ((oL_eq_one_iff y a).mp h)
      have hpos := oL_pos y a
      have hle := hy_le2 a
      omega
    have hza_mem : z a ∈ S := (hS a haS).2
    have ⟨hzza, hza_ne⟩ := perm_apply_apply_of_oL_two (hS a haS).1
    set S' := (S.erase a).erase (z a)
    have hS'_sub : S' ⊆ S := fun v hv => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)
    have hS'_card : S'.card = 2 * k := by
      have h1 : z a ∈ S.erase a := Finset.mem_erase.mpr ⟨hza_ne, hza_mem⟩
      rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem haS]; omega
    have hS'_ne_univ : S' ≠ Finset.univ := fun hu =>
      hne (Finset.eq_univ_iff_forall.mpr fun v => hS'_sub (hu ▸ Finset.mem_univ v))
    have hS'_inv : ∀ v ∈ S', oL z v = 2 ∧ z v ∈ S' := by
      intro v hv
      have hvS : v ∈ S := hS'_sub hv
      have hv_ne_za : v ≠ z a := (Finset.mem_erase.mp hv).1
      have hv_ne_a : v ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1
      refine ⟨(hS v hvS).1, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, (hS v hvS).2⟩⟩⟩
      · intro h0; exact hv_ne_a (z.injective h0)
      · intro h0; exact hv_ne_za (z.injective (by rw [h0, hzza]))
    rcases ih S' hS'_card hS'_ne_univ hS'_inv with ⟨L', hL'_len, hL'_mem, hL'_pw⟩
    refine ⟨a :: L', by simp [hL'_len], ?_, ?_⟩
    · intro u hu; rcases List.mem_cons.mp hu with rfl | hmem
      · exact ⟨haS, hoya⟩
      · exact ⟨hS'_sub (hL'_mem u hmem).1, (hL'_mem u hmem).2⟩
    · refine List.pairwise_cons.mpr ⟨?_, hL'_pw⟩
      intro v hv
      have hvS' := (hL'_mem v hv).1
      have hvS := hS'_sub hvS'
      have hv_ne_za : v ≠ z a := (Finset.mem_erase.mp hvS').1
      have hv_ne_a : v ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hvS')).1
      constructor
      · intro hsc
        rcases sameCycle_eq_or_apply_of_oL_two hoya hsc with rfl | rfl
        · exact hv_ne_a rfl
        · exact hya_not hvS
      · intro hsc
        rcases sameCycle_eq_or_apply_of_oL_two (hS a haS).1 hsc with rfl | rfl
        · exact hv_ne_a rfl
        · exact hv_ne_za rfl

/-- Complete `b3 ≤ s` (`c3 ≥ s + 1`) reduction: lifts ANY `b' ≤ 2` pure `{2, 3}` realization
    (`b' = (2^(b2 + k), 1^b1)`, `c' = (3^c3', 2^(c2 + k))` with `c3' ≥ 1`) by `k` disjoint `lift_opA` steps
    into `(3^k, 2^b2, 1^b1)` and `(3^(c3' + k), 2^c2)`! -/
private lemma lift_opA_from_b_le2_23 {d' k b2 b1 c3' c2 : ℕ} {a : Multiset ℕ}
    (hc3' : 1 ≤ c3')
    (hreal : ∃ x y z : Perm (Fin d'),
      fullCycleType x = a ∧
      fullCycleType y = Multiset.replicate (b2 + k) 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3' 3 + Multiset.replicate (c2 + k) 2 ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin (d' + k)),
      fullCycleType x = a + Multiset.replicate k 1 ∧
      fullCycleType y = Multiset.replicate k 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate (c3' + k) 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases hreal with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hy_le2 : ∀ v : Fin d', oL y v ≤ 2 := by
    intro v; have hm : oL y v ∈ fullCycleType y := oL_mem_fullCycleType y v
    rw [hfy] at hm; rcases Multiset.mem_add.mp hm with h1 | h2
    · rw [(Multiset.mem_replicate.mp h1).2]
    · rw [(Multiset.mem_replicate.mp h2).2]; omega
  set S : Finset (Fin d') := Finset.univ.filter (fun v => oL z v = 2)
  have hS_inv : ∀ v ∈ S, oL z v = 2 ∧ z v ∈ S := by
    intro v hv; have hv2 : oL z v = 2 := (Finset.mem_filter.mp hv).2
    refine ⟨hv2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [← oL_of_sameCycle (⟨1, by rw [zpow_one]⟩ : z.SameCycle v (z v))]; exact hv2
  have hS_ne_univ : S ≠ Finset.univ := by
    have h3_in : 3 ∈ fullCycleType z := by
      rw [hfz]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    rcases exists_mem_oL_of_mem_fullCycleType h3_in with ⟨w, hw⟩
    intro hu; have hwS : w ∈ S := by rw [hu]; exact Finset.mem_univ w
    have := (Finset.mem_filter.mp hwS).2; omega
  have hS_card : S.card = 2 * (c2 + k) := by
    have hc := (mul_count_fullCycleType z 2).symm
    rw [hfz] at hc
    have hcnt : (Multiset.replicate c3' 3 + Multiset.replicate (c2 + k) 2).count 2 = c2 + k := by
      simp [Multiset.count_replicate]
    rw [hcnt] at hc; exact hc
  rcases exists_disjoint_22_matching_b_le2 hxyz htr hy_le2 (c2 + k) S hS_card hS_ne_univ hS_inv with
    ⟨L, hL_len, hL_mem, hL_pw⟩
  set L0 := L.take k
  have hL0_len : L0.length = k := by simp only [L0, List.length_take]; omega
  have hL0_22 : ∀ u ∈ L0, oL y u = 2 ∧ oL z u = 2 := by
    intro u hu
    have huL : u ∈ L := List.mem_of_mem_take hu
    exact ⟨(hL_mem u huL).2, (Finset.mem_filter.mp (hL_mem u huL).1).2⟩
  have hL0_pw : L0.Pairwise (fun u v => ¬ y.SameCycle u v ∧ ¬ z.SameCycle u v) := hL_pw.take
  have hfy_rep : fullCycleType y = Multiset.replicate k 2 +
      (Multiset.replicate b2 2 + Multiset.replicate b1 1) := by
    rw [hfy, show b2 + k = k + b2 by omega, Multiset.replicate_add]; abel
  have hfz_rep : fullCycleType z = Multiset.replicate k 2 +
      (Multiset.replicate c3' 3 + Multiset.replicate c2 2) := by
    rw [hfz, show c2 + k = k + c2 by omega, Multiset.replicate_add]; abel
  rcases lift_opA_list x y z L0 hL0_len hxyz htr hfx hfy_rep hfz_rep hL0_22 hL0_pw with
    ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩
  refine ⟨x', y', z', hfx', ?_, ?_, hxyz', htr'⟩
  · rw [hfy']; abel
  · rw [hfz', Multiset.replicate_add]; abel

/-- Genus-0 `r = 2` map with a `1`-cycle of `y` incident to the `f`-face of `x`. -/
private def HasY1Corner (d f p s k : ℕ) (c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = f ::ₘ p ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = Multiset.replicate ((d - k) / 2) 2 + Multiset.replicate k 1 ∧
    fullCycleType z = c ∧
    oL y u = 1 ∧ oL x (y u) = f

private lemma hasY1Corner_cast {d d' f p s k : ℕ} {c : Multiset ℕ} (h : d = d')
    (hm : HasY1Corner d f p s k c) : HasY1Corner d' f p s k c := by
  subst h; exact hm

/-- Build a `HasY1Corner` via one `lift_opW` step and swapping `(y, z)`. -/
private lemma hasY1Corner_of_lift_opW {d f p s r w : ℕ} {b_rem : Multiset ℕ}
    {x y z : Perm (Fin d)} (a : Fin d)
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = f ::ₘ p ::ₘ Multiset.replicate s 1)
    (hfy : fullCycleType y = w ::ₘ b_rem)
    (hfz : fullCycleType z = Multiset.replicate ((d - r) / 2) 2 + Multiset.replicate r 1)
    (hxa : oL x (y a) = f) (hya : oL y a = w) :
    HasY1Corner (d + 1) (f + 1) p s (r + 1) ((w + 1) ::ₘ b_rem) := by
  obtain ⟨hxyz', htr', hfx', hfy', hfz', _, _, _, _, _, _⟩ := lift_opW hxyz htr a
  set x' := ext0 x * swap (y a).succ 0
  set y' := ext0 y * swap a.succ 0
  set z' := ext0 z
  have hfx1 : fullCycleType x' = (f + 1) ::ₘ p ::ₘ Multiset.replicate s 1 := by
    rw [hxa, hfx] at hfx'
    have hc : fullCycleType x' + {f} = ((f + 1) ::ₘ p ::ₘ Multiset.replicate s 1) + {f} := by
      rw [hfx']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfy1 : fullCycleType y' = (w + 1) ::ₘ b_rem := by
    rw [hya, hfy] at hfy'
    have hc : fullCycleType y' + {w} = ((w + 1) ::ₘ b_rem) + {w} := by
      rw [hfy']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfz1 : fullCycleType z' =
      Multiset.replicate (((d + 1) - (r + 1)) / 2) 2 + Multiset.replicate (r + 1) 1 := by
    rw [hfz', hfz, show (d + 1 - (r + 1)) / 2 = (d - r) / 2 by omega, Multiset.replicate_succ]
    simp only [← Multiset.singleton_add]; abel
  have hx'ya : oL x' (y a).succ = f + 1 := by
    dsimp only [x']
    rw [oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y a)), ext0_oL_succ, ext0_oL_zero, hxa]
  have hsc0 : x'.SameCycle (y a).succ 0 :=
    (sameCycle_mul_swap (ext0 x) (ext0_not_sameCycle_zero x (y a)) 0).mpr (Or.inr Perm.SameCycle.rfl)
  have hx'0 : oL x' 0 = f + 1 := by rw [← oL_of_sameCycle hsc0, hx'ya]
  set x2 := x'⁻¹
  set y2 := x' * z'⁻¹ * x'⁻¹
  set z2 := x' * y'⁻¹ * x'⁻¹
  have hxyz2 : x2 * y2 * z2 = 1 := by
    have hinv : z'⁻¹ * y'⁻¹ * x'⁻¹ = 1 := by
      have h0 : (x' * y' * z')⁻¹ = 1 := by rw [hxyz', inv_one]
      simpa only [mul_inv_rev, mul_assoc] using h0
    dsimp only [x2, y2, z2]
    calc x'⁻¹ * (x' * z'⁻¹ * x'⁻¹) * (x' * y'⁻¹ * x'⁻¹)
        = z'⁻¹ * y'⁻¹ * x'⁻¹ := by group
      _ = 1 := hinv
  have htr2 : Transitive x2 y2 z2 := by
    rw [transitive_iff_yz hxyz2]
    have hconj : ∀ f ∈ Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 1)))),
        x' * f * x'⁻¹ ∈ Subgroup.closure ({y2, z2} : Set (Perm (Fin (d + 1)))) := by
      intro f hf
      induction hf using Subgroup.closure_induction with
      | mem s hs =>
        rcases hs with rfl | rfl
        · have hz2 : x' * y' * x'⁻¹ = z2⁻¹ := by dsimp only [z2]; group
          rw [hz2]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
        · have hy2 : x' * z' * x'⁻¹ = y2⁻¹ := by dsimp only [y2]; group
          rw [hy2]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      | one => simp
      | mul g1 g2 _ _ ih1 ih2 =>
        have hm : x' * (g1 * g2) * x'⁻¹ = (x' * g1 * x'⁻¹) * (x' * g2 * x'⁻¹) := by group
        rw [hm]; exact Subgroup.mul_mem _ ih1 ih2
      | inv g1 _ ih1 =>
        have hi : x' * g1⁻¹ * x'⁻¹ = (x' * g1 * x'⁻¹)⁻¹ := by group
        rw [hi]; exact Subgroup.inv_mem _ ih1
    intro i j
    rcases (transitive_iff_yz hxyz').mp htr' (x'⁻¹ i) (x'⁻¹ j) with ⟨g, hg, hgj⟩
    refine ⟨x' * g * x'⁻¹, hconj g hg, ?_⟩
    simp only [Perm.mul_apply, hgj, perm_apply_inv]
  have hy2u : y2 (x' 0) = x' 0 := by
    have hz0 : z' 0 = 0 := ext0_zero z
    have hz0i : z'⁻¹ 0 = 0 := (z'.symm_apply_eq).mpr hz0.symm
    dsimp only [y2]; simp only [Perm.mul_apply, perm_inv_apply, hz0i]
  refine ⟨x2, y2, z2, x' 0, hxyz2, htr2, ?_, ?_, ?_, (oL_eq_one_iff y2 (x' 0)).mpr hy2u, ?_⟩
  · rw [fullCycleType_inv, hfx1]
  · rw [fullCycleType_conj, fullCycleType_inv, hfz1]
  · rw [fullCycleType_conj, fullCycleType_inv, hfy1]
  · rw [hy2u, oL_inv, ← oL_of_sameCycle (⟨1, by rw [zpow_one]⟩ : x'.SameCycle 0 (x' 0)), hx'0]

private lemma HasC2Leaves.toY1Corner_C_p {d f p s r w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2Leaves d f p s r (w :: bC) bP bQ) :
    HasY1Corner (d + 1) (f + 1) p s (r + 1) (((w + 1) :: bC ++ bP ++ bQ : List ℕ) : Multiset ℕ) := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, _, hfp, _, _, huC, _, _, _, hCinc, _, _⟩
  cases uC with
  | nil => simp at huC
  | cons u0 uCr =>
    simp only [List.map_cons, List.cons.injEq] at huC
    rcases (hCinc u0 (by simp)).1 with ⟨a, hya, hxa⟩
    have hfy' : fullCycleType y = w ::ₘ ((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ) := by
      simpa only [List.cons_append, multiset_coe_cons_eq] using hfy
    have hres := hasY1Corner_of_lift_opW a hxyz htr hfx hfy' hfz
      (by rw [oL_of_sameCycle hxa, hfp]) (by rw [← oL_of_sameCycle hya, huC.1])
    simpa only [List.cons_append, multiset_coe_cons_eq] using hres

private lemma HasC2Leaves.toY1Corner_P {d f p s r w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2Leaves d f p s r bC (w :: bP) bQ) :
    HasY1Corner (d + 1) (f + 1) p s (r + 1) ((bC ++ (w + 1) :: bP ++ bQ : List ℕ) : Multiset ℕ) := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, _, hfp, _, _, _, huP, _, _, _, hPinc, _⟩
  cases uP with
  | nil => simp at huP
  | cons u0 uPr =>
    simp only [List.map_cons, List.cons.injEq] at huP
    rcases hPinc u0 (by simp) with ⟨a, hya, hxa⟩
    have hfy' : fullCycleType y = w ::ₘ ((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ) := by
      rw [hfy]; apply Multiset.coe_eq_coe.mpr
      have h1 : (bC ++ w :: bP).Perm (w :: (bC ++ bP)) := List.perm_middle
      exact h1.append_right bQ
    have hres := hasY1Corner_of_lift_opW a hxyz htr hfx hfy' hfz
      (by rw [oL_of_sameCycle hxa, hfp]) (by rw [← oL_of_sameCycle hya, huP.1])
    have hc_eq : ((w + 1) ::ₘ ((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ)) =
        ((bC ++ (w + 1) :: bP ++ bQ : List ℕ) : Multiset ℕ) := by
      change (((w + 1) :: (bC ++ bP ++ bQ) : List ℕ) : Multiset ℕ) = _
      apply Multiset.coe_eq_coe.mpr
      exact (List.perm_middle.symm).append_right bQ
    rwa [hc_eq] at hres

/-- Glue two `HasY1Corner` maps along `(f1, 1 ∈ y1)` and `(f2, 1 ∈ y2)` (`f1 + f2 = t`, `1 + 1 = 2 ∈ y`). -/
private lemma glue_HasY1Corner {d d1 d2 p q t s b1 f1 f2 s1 s2 k1 k2 : ℕ} {c1 c2 c : Multiset ℕ}
    (hd_tot : d1 + d2 = d) (hf_eq : f1 + f2 = t) (hs_eq : s1 + s2 = s)
    (hk_eq : k1 + k2 = b1 + 2) (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2)
    (hpar1 : 2 * ((d1 - k1) / 2) + k1 = d1) (hpar2 : 2 * ((d2 - k2) / 2) + k2 = d2)
    (hc_eq : c1 + c2 = c)
    (h1 : HasY1Corner d1 f1 p s1 k1 c1) (h2 : HasY1Corner d2 f2 q s2 k2 c2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
  rcases h1 with ⟨x1, y1, z1, u1, hxyz1, htr1, hfx1, hfy1, hfz1, hyu1, hxu1⟩
  rcases h2 with ⟨x2, y2, z2, u2, hxyz2, htr2, hfx2, hfy2, hfz2, hyu2, hxu2⟩
  let i1 : Fin (d1 + d2) := finSumFinEquiv (Sum.inl u1)
  let i2 : Fin (d1 + d2) := finSumFinEquiv (Sum.inr u2)
  let j1 : Fin (d1 + d2) := finSumFinEquiv (Sum.inl (y1 u1))
  let j2 : Fin (d1 + d2) := finSumFinEquiv (Sum.inr (y2 u2))
  refine realizable_cast hd_tot ⟨permSum x1 x2 * swap j1 j2, permSum y1 y2 * swap i1 i2, permSum z1 z2,
    ?_, ?_, ?_, permSum_glue_alg hxyz1 hxyz2 u1 u2, permSum_glue_transitive hxyz1 hxyz2 htr1 htr2 u1 u2⟩
  · have hct := fullCycleType_mul_swap (permSum x1 x2) (permSum_not_sameCycle_lr x1 x2 (y1 u1) (y2 u2))
    rw [permSum_oL_inl, permSum_oL_inr, hxu1, hxu2, permSum_fullCycleType, hfx1, hfx2] at hct
    have hc : fullCycleType (permSum x1 x2 * swap j1 j2) + {f1, f2} =
        (p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) + {f1, f2} := by
      rw [hct, hf_eq, show s = s1 + s2 from hs_eq.symm, Multiset.replicate_add]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  · have hct := fullCycleType_mul_swap (permSum y1 y2) (permSum_not_sameCycle_lr y1 y2 u1 u2)
    rw [permSum_oL_inl, permSum_oL_inr, hyu1, hyu2, permSum_fullCycleType, hfy1, hfy2] at hct
    have hr : 1 + (d1 - k1) / 2 + (d2 - k2) / 2 = (d - b1) / 2 := by omega
    have hk : (k1 - 1) + (k2 - 1) = b1 := by omega
    have hrep1 : Multiset.replicate k1 1 = 1 ::ₘ Multiset.replicate (k1 - 1) 1 := by
      conv_lhs => rw [show k1 = (k1 - 1) + 1 by omega, Multiset.replicate_succ]
    have hrep2 : Multiset.replicate k2 1 = 1 ::ₘ Multiset.replicate (k2 - 1) 1 := by
      conv_lhs => rw [show k2 = (k2 - 1) + 1 by omega, Multiset.replicate_succ]
    have hc : fullCycleType (permSum y1 y2 * swap i1 i2) + {1, 1} =
        (Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1) + {1, 1} := by
      rw [hct, hrep1, hrep2, show (d - b1) / 2 = 1 + (d1 - k1) / 2 + (d2 - k2) / 2 from hr.symm,
          show b1 = (k1 - 1) + (k2 - 1) from hk.symm]
      simp only [Multiset.replicate_add, Multiset.replicate_one, Multiset.insert_eq_cons, ← Multiset.singleton_add]
      abel
    exact add_right_cancel hc
  · rw [permSum_fullCycleType, hfz1, hfz2, hc_eq]

/-- Helper for `realizable_23_small_pq`: build the `M1` half (`k1 = 2`, `o1 = 2 * s1 + 2`, `e1 ≤ 1`). -/
private lemma hasY1Corner_23_M1 {s1 e1 : ℕ} :
    HasY1Corner (3 * (2 * s1 + 2) + 2 * e1) (3 * s1 + 3 + e1) (2 * s1 + 3 + e1) s1 2
      (Multiset.replicate (2 * s1 + 2) 3 + Multiset.replicate e1 2) := by
  have hd2 : decide (Odd 2) = false := by decide
  have hd3 : decide (Odd 3) = true := by decide
  set f1 := 3 * s1 + 3 + e1
  set p := 2 * s1 + 3 + e1
  set d1 := 3 * (2 * s1 + 2) + 2 * e1
  set u := s1 / 3
  have hrem : s1 = 3 * u ∨ s1 = 3 * u + 1 ∨ s1 = 3 * u + 2 := by dsimp only [u]; omega
  rcases hrem with h0 | h1 | h2
  · set bC0 := 2 :: 2 :: (List.replicate (3 * u) 3 ++ List.replicate e1 2)
    set bP0 := List.replicate (2 * u) 3
    set bQ0 := List.replicate u 3
    have hC2 := hasC2_of_CPQ_wt (p := f1 - 1) (q := p - 1) (s := s1) (C := bC0) (P := bP0) (Q := bQ0)
      (by simp [bC0])
      (fun x hx => by
        simp only [bC0, List.mem_cons, List.mem_append, List.mem_replicate] at hx
        rcases hx with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega)
      (fun x hx => by rw [(List.mem_replicate.mp hx).2]; omega)
      (fun x hx => by rw [(List.mem_replicate.mp hx).2]; omega)
      (fun hne => by
        rcases List.exists_mem_of_ne_nil bP0 hne with ⟨x, hx⟩
        exact ⟨x, hx, by rw [(List.mem_replicate.mp hx).2]; exact ⟨1, rfl⟩⟩)
      (fun hne => by
        rcases List.exists_mem_of_ne_nil bQ0 hne with ⟨x, hx⟩
        exact ⟨x, hx, by rw [(List.mem_replicate.mp hx).2]; exact ⟨1, rfl⟩⟩)
      (by simp [bC0, bP0]; dsimp only [f1]; omega) (by simp [bC0, bQ0]; dsimp only [p]; omega)
      (by simp [bC0, bP0, bQ0, List.filter_append, hd2, hd3]; omega)
      (by simp [bC0, bP0, bQ0]; dsimp only [f1, p]; omega)
      (by simp [bC0, bP0, bQ0]; dsimp only [f1, p]; omega)
    have hL1 := hC2.toLeaves.swap_pq.add_leaf_C_p.swap_pq
    have hL2 := hL1.perm (List.Perm.swap 2 3 _) (List.Perm.refl bP0) (List.Perm.refl bQ0)
    have hY := hL2.toY1Corner_C_p
    have hY' := hasY1Corner_cast (show (f1 - 1 + (p - 1) + s1) + 1 + 1 = d1 by dsimp only [f1, p, d1]; omega) hY
    rw [show f1 - 1 + 1 = f1 by dsimp only [f1]; omega, show p - 1 + 1 = p by dsimp only [p]; omega] at hY'
    change HasY1Corner d1 f1 p s1 2
      (((3 : ℕ) :: 3 :: (List.replicate (3 * u) 3 ++ List.replicate e1 2) ++ bP0 ++ bQ0 : List ℕ) : Multiset ℕ) at hY'
    have hc1 : (((3 : ℕ) :: 3 :: (List.replicate (3 * u) 3 ++ List.replicate e1 2) ++ bP0 ++ bQ0 : List ℕ) : Multiset ℕ) =
        Multiset.replicate (2 * s1 + 2) 3 + Multiset.replicate e1 2 := by
      simp only [bP0, bQ0, List.cons_append, multiset_coe_cons_eq, ← Multiset.coe_add, Multiset.coe_replicate]
      calc (3 : ℕ) ::ₘ (3 : ℕ) ::ₘ (Multiset.replicate (3 * u) 3 + Multiset.replicate e1 2 +
              Multiset.replicate (2 * u) 3 + Multiset.replicate u 3)
          = (Multiset.replicate 1 3 + Multiset.replicate 1 3 + Multiset.replicate (3 * u) 3 +
              Multiset.replicate (2 * u) 3 + Multiset.replicate u 3) + Multiset.replicate e1 2 := by
            simp only [Multiset.replicate_one, ← Multiset.singleton_add]; abel
        _ = Multiset.replicate (2 * s1 + 2) 3 + Multiset.replicate e1 2 := by
            simp only [← Multiset.replicate_add]; congr 2; omega
    rwa [hc1] at hY'
  · set bC0 := List.replicate (3 * u + 2) 3 ++ List.replicate e1 2
    set bP0 := 1 :: List.replicate (2 * u) 3
    set bQ0 := List.replicate (u + 1) 3
    have hC2 := hasC2_of_CPQ_wt (p := f1 - 2) (q := p) (s := s1) (C := bC0) (P := bP0) (Q := bQ0)
      (by intro h; have := congrArg List.length h; simp [bC0] at this)
      (fun x hx => by
        simp only [bC0, List.mem_append, List.mem_replicate] at hx
        rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega)
      (fun x hx => by
        simp only [bP0, List.mem_cons, List.mem_replicate] at hx
        rcases hx with rfl | ⟨_, rfl⟩ <;> omega)
      (fun x hx => by rw [(List.mem_replicate.mp hx).2]; omega)
      (fun _ => ⟨1, by simp [bP0], ⟨0, rfl⟩⟩)
      (fun _ => ⟨3, List.mem_replicate.mpr ⟨by omega, rfl⟩, ⟨1, rfl⟩⟩)
      (by simp [bC0, bP0]; dsimp only [f1]; omega) (by simp [bC0, bQ0]; dsimp only [p]; omega)
      (by simp [bC0, bP0, bQ0, List.filter_append, hd2, hd3]; omega)
      (by simp [bC0, bP0, bQ0]; dsimp only [f1, p]; omega)
      (by simp [bC0, bP0, bQ0]; dsimp only [f1, p]; omega)
    have hY := hC2.toLeaves.add_leaf_P.toY1Corner_P
    have hY' := hasY1Corner_cast (show (f1 - 2 + p + s1) + 1 + 1 = d1 by dsimp only [f1, p, d1]; omega) hY
    rw [show f1 - 2 + 1 + 1 = f1 by dsimp only [f1]; omega] at hY'
    change HasY1Corner d1 f1 p s1 2
      ((bC0 ++ (3 : ℕ) :: List.replicate (2 * u) 3 ++ bQ0 : List ℕ) : Multiset ℕ) at hY'
    have hc1 : ((bC0 ++ (3 : ℕ) :: List.replicate (2 * u) 3 ++ bQ0 : List ℕ) : Multiset ℕ) =
        Multiset.replicate (2 * s1 + 2) 3 + Multiset.replicate e1 2 := by
      simp only [bC0, bQ0, ← Multiset.coe_add, multiset_coe_cons_eq, Multiset.coe_replicate]
      calc Multiset.replicate (3 * u + 2) 3 + Multiset.replicate e1 2 +
              ((3 : ℕ) ::ₘ Multiset.replicate (2 * u) 3) + Multiset.replicate (u + 1) 3
          = (Multiset.replicate (3 * u + 2) 3 + Multiset.replicate 1 3 +
              Multiset.replicate (2 * u) 3 + Multiset.replicate (u + 1) 3) + Multiset.replicate e1 2 := by
            simp only [Multiset.replicate_one, ← Multiset.singleton_add]; abel
        _ = Multiset.replicate (2 * s1 + 2) 3 + Multiset.replicate e1 2 := by
            simp only [← Multiset.replicate_add]; congr 2; omega
    rwa [hc1] at hY'
  · set bC0 := 2 :: 2 :: (List.replicate (3 * u + 2) 3 ++ List.replicate e1 2)
    set bP0 := List.replicate (2 * u + 1) 3
    set bQ0 := List.replicate (u + 1) 3
    have hC2 := hasC2_of_CPQ_wt (p := f1 - 2) (q := p) (s := s1) (C := bC0) (P := bP0) (Q := bQ0)
      (by simp [bC0])
      (fun x hx => by
        simp only [bC0, List.mem_cons, List.mem_append, List.mem_replicate] at hx
        rcases hx with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega)
      (fun x hx => by rw [(List.mem_replicate.mp hx).2]; omega)
      (fun x hx => by rw [(List.mem_replicate.mp hx).2]; omega)
      (fun _ => ⟨3, List.mem_replicate.mpr ⟨by omega, rfl⟩, ⟨1, rfl⟩⟩)
      (fun _ => ⟨3, List.mem_replicate.mpr ⟨by omega, rfl⟩, ⟨1, rfl⟩⟩)
      (by simp [bC0, bP0]; dsimp only [f1]; omega) (by simp [bC0, bQ0]; dsimp only [p]; omega)
      (by simp [bC0, bP0, bQ0, List.filter_append, hd2, hd3]; omega)
      (by simp [bC0, bP0, bQ0]; dsimp only [f1, p]; omega)
      (by simp [bC0, bP0, bQ0]; dsimp only [f1, p]; omega)
    have hL1 := hC2.toLeaves.add_leaf_C_p
    have hL2 := hL1.perm (List.Perm.swap 2 3 _) (List.Perm.refl bP0) (List.Perm.refl bQ0)
    have hY := hL2.toY1Corner_C_p
    have hY' := hasY1Corner_cast (show (f1 - 2 + p + s1) + 1 + 1 = d1 by dsimp only [f1, p, d1]; omega) hY
    rw [show f1 - 2 + 1 + 1 = f1 by dsimp only [f1]; omega] at hY'
    change HasY1Corner d1 f1 p s1 2
      (((3 : ℕ) :: 3 :: (List.replicate (3 * u + 2) 3 ++ List.replicate e1 2) ++ bP0 ++ bQ0 : List ℕ) : Multiset ℕ) at hY'
    have hc1 : (((3 : ℕ) :: 3 :: (List.replicate (3 * u + 2) 3 ++ List.replicate e1 2) ++ bP0 ++ bQ0 : List ℕ) : Multiset ℕ) =
        Multiset.replicate (2 * s1 + 2) 3 + Multiset.replicate e1 2 := by
      simp only [bP0, bQ0, List.cons_append, multiset_coe_cons_eq, ← Multiset.coe_add, Multiset.coe_replicate]
      calc (3 : ℕ) ::ₘ (3 : ℕ) ::ₘ (Multiset.replicate (3 * u + 2) 3 + Multiset.replicate e1 2 +
              Multiset.replicate (2 * u + 1) 3 + Multiset.replicate (u + 1) 3)
          = (Multiset.replicate 1 3 + Multiset.replicate 1 3 + Multiset.replicate (3 * u + 2) 3 +
              Multiset.replicate (2 * u + 1) 3 + Multiset.replicate (u + 1) 3) + Multiset.replicate e1 2 := by
            simp only [Multiset.replicate_one, ← Multiset.singleton_add]; abel
        _ = Multiset.replicate (2 * s1 + 2) 3 + Multiset.replicate e1 2 := by
            simp only [← Multiset.replicate_add]; congr 2; omega
    rwa [hc1] at hY'

/-- Direct `HasC2Leaves` + `glue_HasY1Corner` builder for pure `{2, 3}` when `3 ≤ p ≤ q ≤ t`, `1 ≤ s`,
    and `p + q ≤ s + 3`. -/
private lemma realizable_23_small_pq {d p q t s b1 o e : ℕ}
    (hp3 : 3 ≤ p) (hpq_le : p ≤ q) (hqt_le : q ≤ t)
    (hs1 : 1 ≤ s) (hb1 : 1 ≤ b1) (he1 : 1 ≤ e)
    (ho_eq : o = 2 * s + b1 + 2)
    (hd_eq : p + q + t + s = d) (hsum : 3 * o + 2 * e = d)
    (hpq_le_s3 : p + q ≤ s + 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate o 3 + Multiset.replicate e 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hd2 : decide (Odd 2) = false := by decide
  have hd3 : decide (Odd 3) = true := by decide
  let o1 := if Odd p then p - 1 else p - 2
  let e1 := if Odd p then 0 else 1
  have ho1_ev : Even o1 ∧ 2 ≤ o1 ∧ o1 ≤ p - 1 := by
    dsimp only [o1]; by_cases ho : Odd p
    · rw [if_pos ho]; rcases ho with ⟨k, hk⟩; exact ⟨⟨k, by omega⟩, by omega, le_rfl⟩
    · rw [if_neg ho]; rcases Nat.not_odd_iff_even.mp ho with ⟨k, hk⟩; exact ⟨⟨k - 1, by omega⟩, by omega, by omega⟩
  have he1_b : e1 ≤ 1 ∧ o1 + e1 = p - 1 := by dsimp only [o1, e1]; split_ifs <;> omega
  set s1 := (o1 - 2) / 2
  have ho1_s1 : o1 = 2 * s1 + 2 := by dsimp only [s1]; rcases ho1_ev.1 with ⟨k, hk⟩; omega
  have hp_s1 : p = 2 * s1 + 3 + e1 := by omega
  set f1 := 3 * s1 + 3 + e1
  set d1 := 3 * o1 + 2 * e1
  set o2 := o - o1
  set e2 := e - e1
  set s2 := s - s1
  set f2 := t - f1
  set d2 := 3 * o2 + 2 * e2
  have hq_le_s2 : q ≤ s2 := by dsimp only [s2]; omega
  have hs1_le_s : s1 ≤ s := by omega
  have hf1_le_t : f1 ≤ t := by dsimp only [f1]; omega
  have hM1 : HasY1Corner d1 f1 p s1 2 (Multiset.replicate o1 3 + Multiset.replicate e1 2) := by
    have h0 := hasY1Corner_23_M1 (s1 := s1) (e1 := e1)
    rwa [← ho1_s1, ← hp_s1] at h0
  have hM2 : HasY1Corner d2 f2 q s2 b1 (Multiset.replicate o2 3 + Multiset.replicate e2 2) := by
    set bC := (2 : ℕ) :: List.replicate (q - 1) 3
    set bQ := List.replicate (2 * s2 - (q - 1)) 3 ++ List.replicate (b1 - 1) 2 ++ List.replicate e2 2
    set bQ' := List.replicate (2 * s2 - (q - 1)) 3 ++ List.replicate (b1 - 1) 3 ++ List.replicate e2 2
    have hrefl : ∀ l : List ℕ, List.Forall₂ (· ≤ ·) l l := fun l => by
      induction l with
      | nil => exact List.Forall₂.nil
      | cons a as ih => exact List.Forall₂.cons le_rfl ih
    have hrep23 : ∀ m : ℕ, List.Forall₂ (· ≤ ·) (List.replicate m 2) (List.replicate m 3) := by
      intro m; induction m with
      | zero => exact List.Forall₂.nil
      | succ m ih => exact List.Forall₂.cons (by omega) ih
    have happ : ∀ {l1 l2 r1 r2 : List ℕ}, List.Forall₂ (· ≤ ·) l1 r1 → List.Forall₂ (· ≤ ·) l2 r2 →
        List.Forall₂ (· ≤ ·) (l1 ++ l2) (r1 ++ r2) := by
      intro l1 l2 r1 r2 h1 h2; induction h1 with
      | nil => exact h2
      | cons ha _ ih => exact List.Forall₂.cons ha ih
    have hleQ : List.Forall₂ (· ≤ ·) bQ bQ' :=
      happ (happ (hrefl _) (hrep23 (b1 - 1))) (hrefl _)
    have hC2 := hasC2_caseA_exact (p := q) (q := f2 - b1) (s := s2) (C := bC) (Q := bQ)
      (by omega) (by simp [bC]; omega)
      (fun x hx => by
        simp only [bC, List.mem_cons, List.mem_replicate] at hx
        rcases hx with rfl | ⟨_, rfl⟩ <;> omega)
      ⟨3, List.mem_cons_of_mem 2 (List.mem_replicate.mpr ⟨by omega, rfl⟩), le_rfl⟩
      (fun x hx => by
        simp only [bQ, List.mem_append, List.mem_replicate] at hx
        rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega)
      (by simp [bQ, List.filter_append, hd2, hd3]; omega)
      (by simp [bC, bQ, List.filter_append, hd2, hd3]; omega)
      (by simp [bC, bQ]; dsimp only [f2, f1, o2, e2, s2]; omega)
      (by simp [bC, bQ]; dsimp only [f2, f1, o2, e2, s2]; omega)
    have hL1 := hC2.swap_pq.toLeaves.inc_P (b1 - 1) hleQ (by simp [bQ, bQ']; omega)
    have hY := hL1.toY1Corner_C_p
    have hY' := hasY1Corner_cast
      (show q + (f2 - b1) + s2 + (b1 - 1) + 1 = d2 by dsimp only [d2, f2, f1, o2, e2, s2]; omega) hY
    rw [show f2 - b1 + (b1 - 1) + 1 = f2 by dsimp only [f2, f1, o2, e2, s2]; omega,
        show 0 + (b1 - 1) + 1 = b1 by omega] at hY'
    change HasY1Corner d2 f2 q s2 b1
      (((3 : ℕ) :: List.replicate (q - 1) 3 ++ bQ' ++ [] : List ℕ) : Multiset ℕ) at hY'
    have hc2 : (((3 : ℕ) :: List.replicate (q - 1) 3 ++ bQ' ++ [] : List ℕ) : Multiset ℕ) =
        Multiset.replicate o2 3 + Multiset.replicate e2 2 := by
      simp only [bQ', List.append_nil, List.cons_append, multiset_coe_cons_eq, ← Multiset.coe_add, Multiset.coe_replicate]
      calc (3 : ℕ) ::ₘ (Multiset.replicate (q - 1) 3 +
              (Multiset.replicate (2 * s2 - (q - 1)) 3 + Multiset.replicate (b1 - 1) 3 + Multiset.replicate e2 2))
          = (Multiset.replicate 1 3 + Multiset.replicate (q - 1) 3 +
              Multiset.replicate (2 * s2 - (q - 1)) 3 + Multiset.replicate (b1 - 1) 3) + Multiset.replicate e2 2 := by
            simp only [Multiset.replicate_one, ← Multiset.singleton_add]; abel
        _ = Multiset.replicate o2 3 + Multiset.replicate e2 2 := by
            simp only [← Multiset.replicate_add]; congr 2; dsimp only [o2, s2]; omega
    rwa [hc2] at hY'
  have hc_sum : (Multiset.replicate o1 3 + Multiset.replicate e1 2) +
      (Multiset.replicate o2 3 + Multiset.replicate e2 2) =
      Multiset.replicate o 3 + Multiset.replicate e 2 := by
    calc (Multiset.replicate o1 3 + Multiset.replicate e1 2) +
            (Multiset.replicate o2 3 + Multiset.replicate e2 2)
        = (Multiset.replicate o1 3 + Multiset.replicate o2 3) +
            (Multiset.replicate e1 2 + Multiset.replicate e2 2) := by abel
      _ = Multiset.replicate o 3 + Multiset.replicate e 2 := by
          rw [← Multiset.replicate_add, ← Multiset.replicate_add,
            show o1 + o2 = o by dsimp only [o2]; omega, show e1 + e2 = e by dsimp only [e2]; omega]
  exact glue_HasY1Corner (by dsimp only [d1, d2, o2, e2]; omega)
    (by dsimp only [f2]; omega) (by dsimp only [s2]; omega) (by omega)
    (by omega) hb1 (by dsimp only [d1]; omega) (by dsimp only [d2, o2, s2]; omega)
    hc_sum hM1 hM2

/-- Unpack `a` with `r(a) = 3`, `4 ≤ a.card`, `a.count 2 ≤ 1` into `p ≤ q ≤ t` (`2 ≤ p`, `3 ≤ q`)
    and `s = a.count 1 ≥ 1`. -/
private lemma unpack_r3_a {d : ℕ} {a : Multiset ℕ}
    (ha : Branch d a) (ha4 : 4 ≤ a.card)
    (hr3 : (a.filter (2 ≤ ·)).card = 3) (ha2 : a.count 2 ≤ 1) :
    ∃ p q t : ℕ, 2 ≤ p ∧ p ≤ q ∧ q ≤ t ∧ 3 ≤ q ∧ 1 ≤ a.count 1 ∧
      a.card = a.count 1 + 3 ∧
      a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate (a.count 1) 1 ∧
      p + q + t + a.count 1 = d ∧
      (∀ m ∈ a, m ≤ t) ∧ t ∈ a := by
  have hsp := (Multiset.filter_add_not (2 ≤ ·) a).symm
  have h1_filt : a.filter (fun x => ¬ 2 ≤ x) = Multiset.replicate (a.count 1) 1 := by
    have heq : a.filter (fun x => ¬ 2 ≤ x) = a.filter (1 = ·) := by
      apply Multiset.filter_congr; intro x hx; have := ha.1 x hx; omega
    rw [heq]
    exact Multiset.eq_replicate.mpr ⟨(Multiset.count_eq_card_filter_eq a 1).symm,
      fun x hx => (Multiset.mem_filter.mp hx).2.symm⟩
  have hcard : a.card = a.count 1 + 3 := by
    have hc := congrArg Multiset.card hsp
    rw [Multiset.card_add, hr3, h1_filt, Multiset.card_replicate] at hc; omega
  have hs1 : 1 ≤ a.count 1 := by omega
  set L := (a.filter (2 ≤ ·)).sort (· ≤ ·)
  have hL_perm : (L : Multiset ℕ) = a.filter (2 ≤ ·) := Multiset.sort_eq _ _
  have hL_sort : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hL_len : L.length = 3 := by
    have := congrArg Multiset.card hL_perm; rw [Multiset.coe_card, hr3] at this; exact this
  obtain ⟨p, q, t, hL_eq⟩ : ∃ p q t, L = [p, q, t] := by
    rcases L with _ | ⟨p, _ | ⟨q, _ | ⟨t, _ | _⟩⟩⟩ <;> simp at hL_len
    exact ⟨p, q, t, rfl⟩
  rw [hL_eq] at hL_perm hL_sort
  have hpq : p ≤ q := (List.pairwise_cons.mp hL_sort).1 q (by simp)
  have hqt : q ≤ t := (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sort).2).1 t (by simp)
  have ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate (a.count 1) 1 :=
    hsp.trans (by
      rw [h1_filt, ← hL_perm]
      simp only [multiset_coe_cons_eq, Multiset.coe_nil, Multiset.cons_add, zero_add])
  have hp2 : 2 ≤ p := by
    have hp_in : p ∈ a.filter (2 ≤ ·) := hL_perm ▸ Multiset.mem_coe.mpr (by simp)
    exact (Multiset.mem_filter.mp hp_in).2
  have hq3 : 3 ≤ q := by
    by_contra hlt
    have hp_2 : p = 2 := by omega
    have hq_2 : q = 2 := by omega
    have hcnt : 2 ≤ a.count 2 := by
      rw [ha_eq, hp_2, hq_2, Multiset.count_cons_self, Multiset.count_cons_self]; omega
    omega
  have hsum : p + q + t + a.count 1 = d := by
    have hs := ha.2.1; rw [ha_eq] at hs; simp at hs; omega
  have hle_t : ∀ m ∈ a, m ≤ t := by
    intro m hm; rw [ha_eq] at hm
    simp only [Multiset.mem_cons, Multiset.mem_replicate] at hm
    rcases hm with rfl | rfl | rfl | ⟨_, rfl⟩ <;> omega
  have ht_in : t ∈ a := by rw [ha_eq]; simp
  exact ⟨p, q, t, hp2, hpq, hqt, hq3, hs1, hcard, ha_eq, hsum, hle_t, ht_in⟩

/-- Decompose `b` supported on `{1, 2}` and `c` with `1 ∉ c` under genus-0 Euler equality. -/
private lemma unpack_b_le2 {d s : ℕ} {b c : Multiset ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (h1b : 1 ∈ b) (h1nc : 1 ∉ c) (hb2 : ∀ x ∈ b, x ≤ 2)
    (hsum_card : (s + 3) + b.card + c.card = d + 2) :
    1 ≤ b.count 1 ∧
    b = Multiset.replicate ((d - b.count 1) / 2) 2 + Multiset.replicate (b.count 1) 1 ∧
    (∀ y ∈ c, 2 ≤ y) ∧
    2 * (c.card + s) + b.count 1 + 2 = d := by
  have hb1 : 1 ≤ b.count 1 := Multiset.count_pos.mpr h1b
  have hcs := multiset_card_sum_12 hb.1 hb2
  rw [hb.2.1] at hcs
  have hb_eq : b = Multiset.replicate (b.count 2) 2 + Multiset.replicate (b.count 1) 1 := by
    have hsp := (Multiset.filter_add_not (2 = ·) b).symm
    have h2 : b.filter (2 = ·) = Multiset.replicate (b.count 2) 2 :=
      Multiset.eq_replicate.mpr ⟨(Multiset.count_eq_card_filter_eq b 2).symm,
        fun x hx => (Multiset.mem_filter.mp hx).2.symm⟩
    have h1 : b.filter (fun x => ¬ 2 = x) = Multiset.replicate (b.count 1) 1 := by
      have heq : b.filter (fun x => ¬ 2 = x) = b.filter (1 = ·) := by
        apply Multiset.filter_congr; intro x hx; have := hb.1 x hx; have := hb2 x hx; omega
      rw [heq]
      exact Multiset.eq_replicate.mpr ⟨(Multiset.count_eq_card_filter_eq b 1).symm,
        fun x hx => (Multiset.mem_filter.mp hx).2.symm⟩
    exact hsp.trans (by rw [h2, h1])
  have hb2_eq : b.count 2 = (d - b.count 1) / 2 := by omega
  have hc2 : ∀ y ∈ c, 2 ≤ y := fun y hy => by
    have hpos := hc.1 y hy; have hne : y ≠ 1 := fun h => h1nc (h ▸ hy); omega
  exact ⟨hb1, hb2_eq ▸ hb_eq, hc2, by omega⟩

/-- Decompose pure `{1, 2, 3}` white side `b` and pure `{2, 3}` black side `c` for `b3 ≤ s < c3`. -/
private lemma unpack_23_lift {d s : ℕ} {b c : Multiset ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (h1b : 1 ∈ b) (h1nc : 1 ∉ c)
    (hb3 : ∀ x ∈ b, x ≤ 3) (hc3 : ∀ y ∈ c, y ≤ 3)
    (hsum_card : (s + 3) + b.card + c.card = d + 2)
    (hb3_le : b.count 3 ≤ s) (hs_lt : s < c.count 3) :
    1 ≤ b.count 1 ∧ 1 ≤ c.count 2 ∧
    b = Multiset.replicate (b.count 3) 3 + Multiset.replicate (b.count 2) 2 + Multiset.replicate (b.count 1) 1 ∧
    c = Multiset.replicate (c.count 3) 3 + Multiset.replicate (c.count 2) 2 ∧
    c.count 3 + b.count 3 = 2 * s + b.count 1 + 2 ∧
    3 * (c.count 3 - b.count 3) + 2 * (c.count 2 + b.count 3) = d - b.count 3 ∧
    (d - b.count 3 - b.count 1) / 2 = b.count 2 + b.count 3 ∧
    (c.count 3 - b.count 3) + (c.count 2 + b.count 3) = c.card := by
  have _ := hs_lt
  have hb1 : 1 ≤ b.count 1 := Multiset.count_pos.mpr h1b
  have hcs_b := multiset_card_sum_123 hb.1 hb3
  have hcs_c := multiset_card_sum_123 hc.1 hc3
  rw [hb.2.1] at hcs_b; rw [hc.2.1] at hcs_c
  have hc1_0 : c.count 1 = 0 := Multiset.count_eq_zero.mpr h1nc
  have hc2_pos : 1 ≤ c.count 2 := by
    by_contra h0
    have h2dvd : 3 ∣ c.gcd := Multiset.dvd_gcd.mpr fun y hy => by
      have hpos := hc.1 y hy; have hle := hc3 y hy
      have hne1 : y ≠ 1 := fun h => h1nc (h ▸ hy)
      have hne2 : y ≠ 2 := fun h => by
        have := Multiset.count_pos.mpr (h ▸ hy); omega
      have hy3 : y = 3 := by omega
      rw [hy3]
    rw [hc.2.2.2] at h2dvd; omega
  have hb_eq : b = Multiset.replicate (b.count 3) 3 + Multiset.replicate (b.count 2) 2 +
      Multiset.replicate (b.count 1) 1 := by
    have hsp1 := (Multiset.filter_add_not (3 = ·) b).symm
    have h3 : b.filter (3 = ·) = Multiset.replicate (b.count 3) 3 :=
      Multiset.eq_replicate.mpr ⟨(Multiset.count_eq_card_filter_eq b 3).symm,
        fun x hx => (Multiset.mem_filter.mp hx).2.symm⟩
    have hsp2 := (Multiset.filter_add_not (2 = ·) (b.filter (fun x => ¬ 3 = x))).symm
    have h2 : (b.filter (fun x => ¬ 3 = x)).filter (2 = ·) = Multiset.replicate (b.count 2) 2 := by
      have hf : (b.filter (fun x => ¬ 3 = x)).filter (2 = ·) = b.filter (2 = ·) := by
        rw [Multiset.filter_filter]; apply Multiset.filter_congr; intro x _; omega
      rw [hf]; exact Multiset.eq_replicate.mpr ⟨(Multiset.count_eq_card_filter_eq b 2).symm,
        fun x hx => (Multiset.mem_filter.mp hx).2.symm⟩
    have h1 : (b.filter (fun x => ¬ 3 = x)).filter (fun x => ¬ 2 = x) = Multiset.replicate (b.count 1) 1 := by
      have hf : (b.filter (fun x => ¬ 3 = x)).filter (fun x => ¬ 2 = x) = b.filter (1 = ·) := by
        rw [Multiset.filter_filter]; apply Multiset.filter_congr; intro x hx
        have := hb.1 x hx; have := hb3 x hx; omega
      rw [hf]; exact Multiset.eq_replicate.mpr ⟨(Multiset.count_eq_card_filter_eq b 1).symm,
        fun x hx => (Multiset.mem_filter.mp hx).2.symm⟩
    exact hsp1.trans (by rw [h3, hsp2, h2, h1, add_assoc])
  have hc_eq : c = Multiset.replicate (c.count 3) 3 + Multiset.replicate (c.count 2) 2 := by
    have hsp := (Multiset.filter_add_not (3 = ·) c).symm
    have h3 : c.filter (3 = ·) = Multiset.replicate (c.count 3) 3 :=
      Multiset.eq_replicate.mpr ⟨(Multiset.count_eq_card_filter_eq c 3).symm,
        fun x hx => (Multiset.mem_filter.mp hx).2.symm⟩
    have h2 : c.filter (fun x => ¬ 3 = x) = Multiset.replicate (c.count 2) 2 := by
      have hf : c.filter (fun x => ¬ 3 = x) = c.filter (2 = ·) := by
        apply Multiset.filter_congr; intro y hy
        have := hc.1 y hy; have := hc3 y hy; have hne1 : y ≠ 1 := fun h => h1nc (h ▸ hy); omega
      rw [hf]; exact Multiset.eq_replicate.mpr ⟨(Multiset.count_eq_card_filter_eq c 2).symm,
        fun x hx => (Multiset.mem_filter.mp hx).2.symm⟩
    exact hsp.trans (by rw [h3, h2])
  refine ⟨hb1, hc2_pos, hb_eq, hc_eq, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem solution_impl : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hbase hbranch hal hbl hcl hlcm
  rcases unpack_r3_a ha ha4 hr3 ha2 with ⟨p, q, t, hp2, hpq_le, hqt_le, hq3, hs1, ha_card, ha_eq, hd_eq, hle_t, ht_in⟩
  set s := a.count 1
  have hsum_card : (s + 3) + b.card + c.card = d + 2 := by rw [← ha_card]; exact hsum
  rcases hbranch with ⟨hb2, ⟨y4, hy4_in, hy4_ge4⟩, hge3_2, hpq_gt, hodd_or⟩ | ⟨hc3, h2na, h23_cond⟩
  · rcases unpack_b_le2 hb hc hone.1 hone.2 hb2 hsum_card with ⟨hb1, hb_eq, hc2, hcard_d⟩
    have hpq_ge : c.card + 2 ≤ p + q := by
      have hlt := hpq_gt t ht_in; omega
    rw [ha_eq, hb_eq]
    by_cases hodd_le : (c.filter Odd).card ≤ b.count 1 + 2
    · exact realizable_h1_b_le2_pure_theta hp2 hpq_le hqt_le hb1 hc2 (by omega) (by omega)
        hge3_2 hd_eq hc.2.1 hcard_d hpq_ge hodd_le
    · have hp3 : 3 ≤ p := by
        rcases hodd_or with hle | h2na
        · exfalso; exact hodd_le hle
        · have hp_ne2 : p ≠ 2 := fun h => h2na (by rw [ha_eq, h]; simp)
          omega
      by_cases hexc : d = 17 ∧ p = 5 ∧ q = 5 ∧ t = 5 ∧ s = 2 ∧ b.count 1 = 1 ∧
          c = 5 ::ₘ Multiset.replicate 4 3
      · rcases hexc with ⟨rfl, rfl, rfl, rfl, hs_2, hb1_1, rfl⟩
        rw [hs_2, hb1_1]
        simpa only [show (17 - 1) / 2 = 8 from rfl] using realizable_17_5552_33335_h2
      · exact realizable_h1_b_le2_forest_theta hp3 hpq_le hqt_le hs1 hb1 hc2 hc.2.2.2 (by omega)
          hd_eq hc.2.1 hcard_d (by omega) (by omega) hexc
  · have hb3 : ∀ x ∈ b, x ≤ 3 := by
      rcases hbase with hb2 | ⟨hb3, _, _, _⟩
      · exact fun x hx => le_trans (hb2 x hx) (by omega)
      · exact hb3
    have hb3_le : b.count 3 ≤ s := by
      rcases hbase with hb2 | ⟨_, _, hle, _⟩
      · have h0 : b.count 3 = 0 := Multiset.count_eq_zero.mpr fun h => by have := hb2 3 h; omega
        omega
      · exact hle
    have hs_lt : s < c.count 3 := by
      rcases hbase with hb2 | ⟨_, _, _, hlt⟩
      · rcases unpack_b_le2 hb hc hone.1 hone.2 hb2 hsum_card with ⟨hb1, _, _, hcard_d⟩
        have hcs_c := multiset_card_sum_123 hc.1 hc3
        rw [hc.2.1] at hcs_c
        have hc1_0 : c.count 1 = 0 := Multiset.count_eq_zero.mpr hone.2
        omega
      · exact hlt
    have hp3 : 3 ≤ p := by
      have hp_ne2 : p ≠ 2 := fun h => h2na (by rw [ha_eq, h]; simp)
      omega
    rcases unpack_23_lift hb hc hone.1 hone.2 hb3 hc3 hsum_card hb3_le hs_lt with
      ⟨hb1, hc2_pos, hb_eq, hc_eq, hcb3, hd'_sum, hb2_eq, hc_card_eq⟩
    set k := b.count 3
    set s' := s - k
    set o' := c.count 3 - k
    set e' := c.count 2 + k
    set d' := d - k
    set c' := Multiset.replicate o' 3 + Multiset.replicate e' 2
    have hc'_card : c'.card = o' + e' := by simp [c']
    have hc'_sum : c'.sum = d' := by simp [c']; omega
    have hc'2 : ∀ x ∈ c', 2 ≤ x := fun x hx => by
      rcases Multiset.mem_add.mp hx with h1 | h2
      · rw [(Multiset.mem_replicate.mp h1).2]; omega
      · rw [(Multiset.mem_replicate.mp h2).2]
    have hc'_odd : (c'.filter Odd).card = o' := by
      simp only [c', Multiset.filter_add]
      have h1 : (Multiset.replicate o' 3).filter Odd = Multiset.replicate o' 3 :=
        Multiset.filter_eq_self.mpr fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; exact ⟨1, rfl⟩
      have h2 : (Multiset.replicate e' 2).filter Odd = 0 :=
        Multiset.filter_eq_nil.mpr fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; decide
      rw [h1, h2, add_zero, Multiset.card_replicate]
    have hc'_ge3 : (c'.filter (3 ≤ ·)).card = o' := by
      simp only [c', Multiset.filter_add]
      have h1 : (Multiset.replicate o' 3).filter (3 ≤ ·) = Multiset.replicate o' 3 :=
        Multiset.filter_eq_self.mpr fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]
      have h2 : (Multiset.replicate e' 2).filter (3 ≤ ·) = 0 :=
        Multiset.filter_eq_nil.mpr fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; omega
      rw [h1, h2, add_zero, Multiset.card_replicate]
    have hc'_gcd : c'.gcd = 1 := by
      have h3 : 3 ∈ c' := Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
      have h2 : 2 ∈ c' := Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
      have hd1 : c'.gcd ∣ Nat.gcd 3 2 := Nat.dvd_gcd (Multiset.gcd_dvd h3) (Multiset.gcd_dvd h2)
      exact Nat.dvd_one.mp (by simpa using hd1)
    have ho'_eq : o' = 2 * s' + b.count 1 + 2 := by dsimp only [o', s', k]; omega
    have hd'_eq : p + q + t + s' = d' := by dsimp only [s', d', k]; omega
    have hsum'_eq : 3 * o' + 2 * e' = d' := by dsimp only [o', e', d', k]; omega
    have he'_pos : 1 ≤ e' := by dsimp only [e']; omega
    have hcard'_eq : 2 * (c'.card + s') + b.count 1 + 2 = d' := by rw [hc'_card]; omega
    have hreal' : ∃ x y z : Perm (Fin d'),
        fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s' 1 ∧
        fullCycleType y = Multiset.replicate ((d' - b.count 1) / 2) 2 + Multiset.replicate (b.count 1) 1 ∧
        fullCycleType z = c' ∧
        x * y * z = 1 ∧ Transitive x y z := by
      rcases h23_cond with ⟨hlt, _⟩ | ⟨heq, hpq_gt⟩
      · by_cases hpq_lo : s' + 4 ≤ p + q
        · by_cases hpq_mid : p + q < s' + e' + b.count 1 + 4
          · exact realizable_h1_b_le2_23_closed_move hp3 hpq_le hqt_le (by dsimp only [s', k]; omega)
              hb1 he'_pos ho'_eq hd'_eq hsum'_eq hpq_lo hpq_mid
          · exact realizable_h1_b_le2_forest_theta hp3 hpq_le hqt_le (by dsimp only [s', k]; omega)
              hb1 hc'2 hc'_gcd (by rw [hc'_card]; omega) hd'_eq hc'_sum hcard'_eq
              (by rw [hc'_odd]; omega) (by rw [hc'_card, hc'_odd]; omega)
              (by
                rintro ⟨_, _, _, _, _, _, hc_eq⟩
                have h5 : 5 ∈ c' := by rw [hc_eq]; exact Multiset.mem_cons_self _ _
                rcases Multiset.mem_add.mp h5 with h1 | h2
                · have := (Multiset.mem_replicate.mp h1).2; omega
                · have := (Multiset.mem_replicate.mp h2).2; omega)
        · exact realizable_23_small_pq hp3 hpq_le hqt_le (by dsimp only [s', k]; omega)
            hb1 he'_pos ho'_eq hd'_eq hsum'_eq (by omega)
      · have hs'0 : s' = 0 := by dsimp only [s', k]; omega
        have hpq_ge : c'.card + 2 ≤ p + q := by have := hpq_gt t ht_in; rw [hc'_card]; dsimp only [o', e', k]; omega
        exact realizable_h1_b_le2_pure_theta hp2 hpq_le hqt_le hb1 hc'2 (by rw [hc'_card]; omega)
          (by rw [hc'_card]; omega) (by rw [hc'_ge3]; omega) hd'_eq hc'_sum hcard'_eq hpq_ge
          (by rw [hc'_odd]; omega)
    dsimp only [c'] at hreal'
    rw [hb2_eq] at hreal'
    have hlifted := lift_opA_from_b_le2_23 (d' := d') (k := k) (b2 := b.count 2) (b1 := b.count 1)
      (c3' := o') (c2 := c.count 2) (a := p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s' 1)
      (by omega) hreal'
    have hd_back : d' + k = d := by dsimp only [d', k]; omega
    refine realizable_cast hd_back ?_
    rcases hlifted with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx, ha_eq]
      simp only [Multiset.cons_add, ← Multiset.replicate_add]
      rw [show s' + k = s by dsimp only [s', k]; omega]
    · exact hfy.trans hb_eq.symm
    · rw [hfz, show o' + k = c.count 3 by dsimp only [o', k]; omega]
      exact hc_eq.symm

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.solution_impl
