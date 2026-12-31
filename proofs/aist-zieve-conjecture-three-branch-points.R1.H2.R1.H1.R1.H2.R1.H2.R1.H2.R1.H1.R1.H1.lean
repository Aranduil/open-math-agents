import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Proof of H1.R1.H1 (non-theta b <= 2 and opA-lifted b3 <= s < c3) for genus-0 r(a) = 3 one-sided-leaf covers
-- Credit: @pokemonlover1234
--
-- Complete proof of H1.R1.H1: non-theta branch of b <= 2 or (b <= 3, c <= 3, b3 <= s < c3).
-- 1. Covers pure flowers via strict HasC2Leaves / universal_multiTree_digonAt.
-- 2. Covers small p + q and p = 2 (with c <= 3 or odd count > b1 + 2) via 2B gluing.
-- 3. Lifts 1 <= b3 <= s < c3 from pure {2, 3} b' <= 2 via disjoint (2, 2) matching and iterated lift_opA.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1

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

private lemma multiset_add_singleton (s : Multiset ℕ) (a : ℕ) : s + {a} = a ::ₘ s := by
  rw [add_comm]; rfl

private lemma erase_mem_swap {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
    a ∈ s.erase b := by
  by_cases hab : a = b
  · subst hab; exact hb
  · exact (Multiset.mem_erase_of_ne hab).mpr ha

private lemma dvd_le_of_pos {g x : ℕ} (hx : 0 < x) (hdvd : g ∣ x) : g ≤ x :=
  Nat.le_of_dvd hx hdvd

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

private lemma list_sum_le_length_mul {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, x ≤ a) :
    L.sum ≤ L.length * a := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [Nat.succ_mul]; omega

private lemma forall₂_le_refl (L : List ℕ) : List.Forall₂ (· ≤ ·) L L := by
  induction L with
  | nil => exact List.Forall₂.nil
  | cons _ _ ih => exact List.Forall₂.cons le_rfl ih

private lemma forall₂_le_map_sub_one (L : List ℕ) :
    List.Forall₂ (· ≤ ·) (L.map (fun x => x - 1)) L := by
  induction L with
  | nil => exact List.Forall₂.nil
  | cons x _ ih => exact List.Forall₂.cons (Nat.sub_le x 1) ih

private lemma forall₂_append {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : List.Forall₂ R l₁ m₁) (h₂ : List.Forall₂ R l₂ m₂) :
    List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hr _ ih => exact List.Forall₂.cons hr ih

private lemma forall₂_le_trans {A B C : List ℕ}
    (h1 : List.Forall₂ (· ≤ ·) A B) (h2 : List.Forall₂ (· ≤ ·) B C) :
    List.Forall₂ (· ≤ ·) A C := by
  induction h1 generalizing C with
  | nil => cases h2; exact List.Forall₂.nil
  | cons hab _ ih =>
    cases h2 with
    | cons hbc h2p => exact List.Forall₂.cons (le_trans hab hbc) (ih h2p)

private lemma forall₂_take {α β : Type*} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) (n : ℕ) : List.Forall₂ R (l.take n) (m.take n) := by
  induction h generalizing n with
  | nil => simp
  | cons hr _ ih =>
    cases n with
    | zero => simp
    | succ n => exact List.Forall₂.cons hr (ih n)

private lemma forall₂_drop {α β : Type*} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) (n : ℕ) : List.Forall₂ R (l.drop n) (m.drop n) := by
  induction h generalizing n with
  | nil => simp
  | cons hr hp ih =>
    cases n with
    | zero => exact List.Forall₂.cons hr hp
    | succ n => exact ih n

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

private lemma list_map_wt_sum_ge {L : List ℕ} {m : ℕ} (h : ∀ x ∈ L, m ≤ (x - 1) / 2) :
    L.length * m ≤ (L.map (fun x => (x - 1) / 2)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha := h a (by simp)
    have iht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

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

/-- Helper: move a target element `t ∈ L` to the head of `L`. -/
private lemma list_perm_cons_of_mem {α : Type*} [DecidableEq α] {t : α} {L : List α} (ht : t ∈ L) :
    ∃ L', L.Perm (t :: L') :=
  ⟨L.erase t, List.perm_cons_erase ht⟩

private lemma hasC2_caseB_split {p₂ q₂ s ep : ℕ} {O E : List ℕ}
    (hO_odd : ∀ x ∈ O, Odd x) (hO_ge3 : ∀ x ∈ O, 3 ≤ x)
    (hO_even : Even O.length) (hO_pos : 2 ≤ O.length)
    (hE_ev : ∀ x ∈ E, Even x ∧ 2 ≤ x)
    (hep : ep ≤ O.length / 2)
    (hcard : 2 * (O.length + E.length) + s = p₂ + q₂)
    (hsum : O.sum + E.sum = p₂ + q₂ + s)
    (hP_wt : (((O.take (O.length / 2)).take ep).map (fun x => (x - 1) / 2)).sum +
      (O.length / 2 + E.length) + 2 * ep ≤ p₂)
    (hQ_wt : (((O.take (O.length / 2)).drop ep).map (fun x => (x - 1) / 2)).sum +
      (O.length / 2 + E.length) + 2 * (O.length / 2 - ep) ≤ q₂) :
    HasC2List (p₂ + q₂ + s) p₂ q₂ s (O.drop (O.length / 2) ++ E)
      ((O.take (O.length / 2)).take ep) ((O.take (O.length / 2)).drop ep) := by
  set h := O.length / 2
  have hO_div : 2 * h = O.length := by rcases hO_even with ⟨m, hm⟩; omega
  set O_small := O.take h
  set O_big := O.drop h
  set C := O_big ++ E
  set P := O_small.take ep
  set Q := O_small.drop ep
  have hOs_len : O_small.length = h := by simp [O_small]; omega
  have hOb_len : O_big.length = h := by simp [O_big]; omega
  have hC_len : C.length = h + E.length := by simp [C, hOb_len]
  have hP_len : P.length = ep := by simp [P, hOs_len]; omega
  have hQ_len : Q.length = h - ep := by simp [Q, hOs_len]
  have hO_eq : O_small ++ O_big = O := List.take_append_drop h O
  have hperm : (C ++ P ++ Q).Perm (O ++ E) := by
    have h1 : C ++ P ++ Q = (O_big ++ E) ++ O_small := by
      simp only [C, P, Q, List.append_assoc, List.take_append_drop]
    rw [h1]
    have p1 : ((O_big ++ E) ++ O_small).Perm ((O_big ++ O_small) ++ E) := by
      simp only [List.append_assoc]; exact List.Perm.append_left O_big List.perm_append_comm
    have p2 : ((O_big ++ O_small) ++ E).Perm ((O_small ++ O_big) ++ E) :=
      List.Perm.append_right E List.perm_append_comm
    rw [hO_eq] at p2
    exact p1.trans p2
  have hC_odd : (C.filter (fun x => decide (Odd x))).length = h := by
    have h1 : (O_big.filter (fun x => decide (Odd x))).length = h := by
      rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (hO_odd x (List.mem_of_mem_drop hx))), hOb_len]
    have h2 : (E.filter (fun x => decide (Odd x))).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx; simp [Nat.not_odd_iff_even.mpr (hE_ev x hx).1]
    simp [C, List.filter_append, h1, h2]
  have hPo : (P.filter (fun x => decide (Odd x))).length = ep := by
    rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (hO_odd x (List.mem_of_mem_take (List.mem_of_mem_take hx)))), hP_len]
  have hQo : (Q.filter (fun x => decide (Odd x))).length = h - ep := by
    rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (hO_odd x (List.mem_of_mem_take (List.mem_of_mem_drop hx)))), hQ_len]
  exact hasC2_of_CPQ_wt (by intro hc; rw [hc] at hC_len; simp at hC_len; omega)
    (fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · have := hO_ge3 x (List.mem_of_mem_drop h1); omega
      · exact (hE_ev x h2).2)
    (fun x hx => by have := hO_ge3 x (List.mem_of_mem_take (List.mem_of_mem_take hx)); omega)
    (fun x hx => by have := hO_ge3 x (List.mem_of_mem_take (List.mem_of_mem_drop hx)); omega)
    (fun hne => by
      rcases List.exists_cons_of_ne_nil hne with ⟨x, xs, hxeq⟩
      have hx : x ∈ P := by simp [hxeq]
      exact ⟨x, hx, hO_odd x (List.mem_of_mem_take (List.mem_of_mem_take hx))⟩)
    (fun hne => by
      rcases List.exists_cons_of_ne_nil hne with ⟨x, xs, hxeq⟩
      have hx : x ∈ Q := by simp [hxeq]
      exact ⟨x, hx, hO_odd x (List.mem_of_mem_take (List.mem_of_mem_drop hx))⟩)
    (by rw [hC_len, hP_len]; exact hP_wt)
    (by rw [hC_len, hQ_len]; exact hQ_wt)
    (by omega)
    (by rw [hC_len, hP_len, hQ_len]; omega)
    (by have := hperm.sum_eq; simp only [List.sum_append] at this ⊢; omega)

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

/-- Helper: greedily pick prefix length `ep ≤ L.length` maximizing `base + sum (2 + (x - 1)/2) ≤ p`. -/
private lemma prefix_wt_greedy (L : List ℕ) (base p : ℕ) (h0 : base ≤ p) :
    ∃ ep ≤ L.length,
      base + ((L.take ep).map (fun x => (x - 1) / 2)).sum + 2 * ep ≤ p ∧
      (ep = L.length ∨
        p < base + ((L.take (ep + 1)).map (fun x => (x - 1) / 2)).sum + 2 * (ep + 1)) := by
  induction L generalizing base with
  | nil => exact ⟨0, le_rfl, by simpa using h0, Or.inl rfl⟩
  | cons a t ih =>
    by_cases h1 : base + (a - 1) / 2 + 2 ≤ p
    · rcases ih (base + (a - 1) / 2 + 2) h1 with ⟨ep, hep, hle, hmax⟩
      refine ⟨ep + 1, by simp; omega, by simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega, ?_⟩
      rcases hmax with rfl | hgt
      · exact Or.inl (by simp)
      · exact Or.inr (by simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega)
    · exact ⟨0, by simp, by simpa using h0, Or.inr (by simp [List.take_succ_cons]; omega)⟩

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

/-- Shrink an even list `L` (all even `≥ 2`) by an even amount `rem` while keeping every element even `≥ 2`. -/
private lemma list_shrink_even (L : List ℕ) (hev : ∀ x ∈ L, Even x ∧ 2 ≤ x) :
    ∀ (rem : ℕ), Even rem → rem ≤ L.sum - 2 * L.length →
    ∃ L' : List ℕ, List.Forall₂ (· ≤ ·) L' L ∧ (∀ x ∈ L', Even x ∧ 2 ≤ x) ∧
      L.sum - L'.sum = rem ∧ L'.length = L.length := by
  induction L with
  | nil =>
    intro rem _ hrem; simp at hrem; subst hrem
    exact ⟨[], List.Forall₂.nil, by simp, rfl, rfl⟩
  | cons a t ih =>
    intro rem hrem_ev hrem
    have ha := hev a (List.mem_cons_self)
    have ht_ev : ∀ x ∈ t, Even x ∧ 2 ≤ x := fun x hx => hev x (List.mem_cons_of_mem _ hx)
    have ht_sum_ge : 2 * t.length ≤ t.sum := by
      have := list_length_mul_le_sum (L := t) (a := 2) (fun x hx => (ht_ev x hx).2)
      omega
    set dec := min rem (a - 2)
    have hdec_ev : Even dec := by
      by_cases h : rem ≤ a - 2
      · simpa [dec, Nat.min_eq_left h] using hrem_ev
      · rw [show dec = a - 2 by omega]
        rcases ha.1 with ⟨k, rfl⟩; refine ⟨k - 1, ?_⟩; omega
    have hrem'_ev : Even (rem - dec) := by
      rcases hrem_ev with ⟨r1, hr1⟩; rcases hdec_ev with ⟨r2, hr2⟩
      refine ⟨r1 - r2, ?_⟩; omega
    have hrem' : rem - dec ≤ t.sum - 2 * t.length := by
      simp only [List.sum_cons, List.length_cons, Nat.mul_succ] at hrem; omega
    rcases ih ht_ev (rem - dec) hrem'_ev hrem' with ⟨t', hle', hge', hsub', hlen'⟩
    have ht'_le : t'.sum ≤ t.sum := forall₂_le_sum_le hle'
    refine ⟨(a - dec) :: t', List.Forall₂.cons (by omega) hle', ?_, ?_, by simp [hlen']⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · rcases ha.1 with ⟨r1, hr1⟩; rcases hdec_ev with ⟨r2, hr2⟩
        exact ⟨⟨r1 - r2, by omega⟩, by omega⟩
      · exact hge' x hx'
    · simp only [List.sum_cons]; omega

/-- Make every odd element of `C` even by subtracting `1` from each odd entry (`≥ 2`). -/
private lemma list_make_even (C : List ℕ) (hge2 : ∀ x ∈ C, 2 ≤ x) :
    ∃ C' : List ℕ, List.Forall₂ (· ≤ ·) C' C ∧ (∀ x ∈ C', Even x ∧ 2 ≤ x) ∧
      C.sum - C'.sum = (C.filter (fun x => decide (Odd x))).length ∧ C'.length = C.length := by
  induction C with
  | nil => exact ⟨[], List.Forall₂.nil, by simp, rfl, rfl⟩
  | cons a t ih =>
    have ha := hge2 a (List.mem_cons_self)
    rcases ih (fun x hx => hge2 x (List.mem_cons_of_mem _ hx)) with ⟨t', hle', hev', hsub', hlen'⟩
    have ht'_le : t'.sum ≤ t.sum := forall₂_le_sum_le hle'
    by_cases hao : Odd a
    · rcases hao with ⟨k, rfl⟩
      refine ⟨(2 * k) :: t', List.Forall₂.cons (by omega) hle', ?_, ?_, by simp [hlen']⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨⟨k, by omega⟩, by omega⟩
        · exact hev' x hx'
      · simp [show Odd (2 * k + 1) from ⟨k, rfl⟩]; omega
    · have haev : Even a := Nat.not_odd_iff_even.mp hao
      refine ⟨a :: t', List.Forall₂.cons le_rfl hle', ?_, ?_, by simp [hlen']⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨haev, ha⟩
        · exact hev' x hx'
      · simp [hao]; omega

/-- Interpolate `A ≤ M ≤ B` with `M.sum - A.sum = t` for any `t ≤ B.sum - A.sum`. -/
private lemma list_interp_le {A B : List ℕ} (h : List.Forall₂ (· ≤ ·) A B) :
    ∀ t : ℕ, t ≤ B.sum - A.sum →
    ∃ M : List ℕ, List.Forall₂ (· ≤ ·) A M ∧ List.Forall₂ (· ≤ ·) M B ∧
      M.sum - A.sum = t ∧ A.sum ≤ M.sum ∧ M.sum ≤ B.sum := by
  induction h with
  | nil =>
    intro t ht
    exact ⟨[], List.Forall₂.nil, List.Forall₂.nil, by simp at ht ⊢; omega, le_rfl, le_rfl⟩
  | @cons a b as bs hab htl ih =>
    intro t ht
    have hsum_le : as.sum ≤ bs.sum := by
      clear * - htl
      induction htl with
      | nil => exact le_rfl
      | cons h1 _ ih2 => simp only [List.sum_cons]; omega
    simp only [List.sum_cons] at ht
    set d0 := min t (b - a)
    rcases ih (t - d0) (by simp only [d0]; omega) with
      ⟨ms, h1, h2, h3, h4, h5⟩
    refine ⟨(a + d0) :: ms, List.Forall₂.cons (by omega) h1,
      List.Forall₂.cons (by simp only [d0]; omega) h2, ?_, ?_, ?_⟩
    · simp only [List.sum_cons, d0]; omega
    · simp only [List.sum_cons]; omega
    · simp only [List.sum_cons, d0]; omega

/-- Split a `HasC2Leaves` increment `C_shr ≤ C_orig` across `p`-face (`kCp`) and `q`-face (`kC - kCp`). -/
private lemma hasC2Leaves_inc_C_split {d p q s r kC kCp : ℕ} {C_shr C_orig bP bQ : List ℕ}
    (hle : List.Forall₂ (· ≤ ·) C_shr C_orig) (hkC : C_orig.sum - C_shr.sum = kC)
    (hkCp : kCp ≤ kC) (h : HasC2Leaves d p q s r C_shr bP bQ) :
    HasC2Leaves (d + kC) (p + kCp) (q + (kC - kCp)) s (r + kC) C_orig bP bQ := by
  rcases list_interp_le hle kCp (by omega) with ⟨C_mid, h1, h2, h3, h4, h5⟩
  have hp1 := h.inc_C_p kCp h1 h3
  have hq1 := hp1.inc_C_q (k := kC - kCp) h2 (by omega)
  have hdim : d + kCp + (kC - kCp) = d + kC := by omega
  have hr_eq : r + kCp + (kC - kCp) = r + kC := by omega
  rwa [hdim, hr_eq] at hq1

/-- Helper: `L.sum = 2 * L.length + 2 * (L.map wt).sum` for lists of even numbers `≥ 2`. -/
private lemma list_sum_eq_wt_even {L : List ℕ} (h : ∀ x ∈ L, Even x ∧ 2 ≤ x) :
    L.sum = 2 * L.length + 2 * (L.map (fun x => (x - 1) / 2)).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha := h a List.mem_cons_self
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases ha with ⟨⟨t, rfl⟩, h2⟩
    simp only [List.sum_cons, List.length_cons, List.map_cons]
    omega

/-- Helper: `L.sum = L.length + 2 * (L.map wt).sum` for lists of odd numbers. -/
private lemma list_sum_eq_wt_odd {L : List ℕ} (h : ∀ x ∈ L, Odd x) :
    L.sum = L.length + 2 * (L.map (fun x => (x - 1) / 2)).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha := h a List.mem_cons_self
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases ha with ⟨t, rfl⟩
    simp only [List.sum_cons, List.length_cons, List.map_cons]
    omega

/-- Helper: `List.Forall₂ (· ≤ ·)` preserves `sum` monotonicity. -/
private lemma forall₂_sum_le {A B : List ℕ} (h : List.Forall₂ (· ≤ ·) A B) : A.sum ≤ B.sum := by
  induction h with
  | nil => exact le_rfl
  | cons h1 _ ih => simp only [List.sum_cons]; omega

/-- Helper: subtracting `1` from every element `≥ 1` drops the list sum by `L.length`. -/
private lemma list_map_sub_one_sum {L : List ℕ} (h : ∀ x ∈ L, 1 ≤ x) :
    (L.map (fun x => x - 1)).sum + L.length = L.sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha := h a List.mem_cons_self
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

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

/-- A genus-0 map on `Fin d` with arbitrary face profile `a` and a tracked `(f0, w0)` corner. -/
private def HasFaceAtGen (d f₀ w₀ : ℕ) (a b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w₀ ∧ oL x (y u) = f₀

private lemma hasFaceAtGen_cast {d d' f₀ w₀ : ℕ} (h : d = d') {a b c : Multiset ℕ}
    (ht : HasFaceAtGen d f₀ w₀ a b c) : HasFaceAtGen d' f₀ w₀ a b c := by
  subst h; exact ht

private lemma hasFaceAtGen_to_realizable {d f₀ w₀ : ℕ} {a b c : Multiset ℕ}
    (ht : HasFaceAtGen d f₀ w₀ a b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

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

/-- Excess above 2: `e2 m = ∑ (x - 2)` over `x ∈ m`. -/
private def e2 (m : Multiset ℕ) : ℕ := (m.map (fun x => x - 2)).sum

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

/-- Convert `HasC2List d p q s (w :: bC) bP bQ` into a `HasFaceAtGen d p w` corner on the `p`-face. -/
private lemma HasC2List.toFaceAtGen_p {d p q s w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2List d p q s (w :: bC) bP bQ) :
    HasFaceAtGen d p w (p ::ₘ q ::ₘ Multiset.replicate s 1)
      (w ::ₘ ((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ)) (Multiset.replicate (d / 2) 2) := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, _, hfp, _, _, huC, _, _, _, hC_touch, _, _⟩
  cases uC with
  | nil => simp at huC
  | cons u uC' =>
    simp only [List.map_cons, List.cons.injEq] at huC
    rcases (hC_touch u (List.mem_cons_self ..)).1 with ⟨a, hya, hxa⟩
    refine ⟨x, y, z, a, hxyz, htr, hfx, ?_, hfz,
      by rw [← oL_of_sameCycle hya, huC.1], by rw [oL_of_sameCycle hxa, hfp]⟩
    simpa [List.cons_append] using hfy

/-- Sum of entries in `fullCycleType p` equals `d`. -/
private lemma fullCycleType_sum_eq {d : ℕ} (p : Perm (Fin d)) :
    (fullCycleType p).sum = d := by
  have hle := cycleType_sum_le p
  simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
  omega

-- Write your proof section here (keep 'end <namespace>' at the bottom).

/-! ### Section 1A: Trivial `c ≤ 2`, `a` splitting, and strict `HasC2Leaves` corner extractors -/

/-- Convert `HasMultiTreeDigonAt d b c w` directly to `HasFaceAtGen d 1 w`. -/
private lemma HasMultiTreeDigonAt.toFaceAtGen {d w : ℕ} {b c : Multiset ℕ}
    (h : HasMultiTreeDigonAt d b c w) (hd_ge : b.card + c.card ≤ d) :
    HasFaceAtGen d 1 w
      (1 ::ₘ (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card)) 1) b c := by
  rcases h with ⟨x, y, z, g, u, hxyz, htr, _, hfx, hfy, hfz, hyu, hxu, _, _⟩
  refine ⟨x, y, z, u, hxyz, htr, ?_, hfy, hfz, hyu, hxu⟩
  have hsub : d - (b.card + c.card - 1) = (d - (b.card + c.card)) + 1 := by
    have hc_pos : 1 ≤ b.card + c.card := by
      by_contra h0
      have hb0 : b.card = 0 := by omega
      have hbd := fullCycleType_sum_eq y
      rw [hfy, Multiset.card_eq_zero.mp hb0] at hbd
      simp at hbd
      have : u.val < d := u.isLt; omega
    omega
  rw [hfx, hsub, Multiset.replicate_succ, Multiset.cons_swap]

/-- Convert `HasC2Leaves` with `w` at the head of `bC` into `HasFaceAtGen d p w`. -/
private lemma HasC2Leaves.toFaceAtGen_C_p {d p q s r w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2Leaves d p q s r (w :: bC) bP bQ) :
    HasFaceAtGen d p w (p ::ₘ q ::ₘ Multiset.replicate s 1)
      (w ::ₘ ((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ))
      (Multiset.replicate ((d - r) / 2) 2 + Multiset.replicate r 1) := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, _, hfp, _, _,
    hmC, _, _, _, hiC, _, _⟩
  rcases uC with _ | ⟨u0, uCs⟩
  · simp at hmC
  simp only [List.map_cons, List.cons.injEq] at hmC
  rcases (hiC u0 (by simp)).1 with ⟨a, hya, hxa⟩
  refine ⟨x, y, z, a, hxyz, htr, hfx, ?_, hfz, ?_, ?_⟩
  · rw [hfy]; simp only [List.cons_append]; rw [multiset_coe_cons_eq]
  · rw [← oL_of_sameCycle hya, hmC.1]
  · rw [oL_of_sameCycle hxa, hfp]

/-- Convert `HasC2Leaves` with `w` at the head of `bP` into `HasFaceAtGen d p w`. -/
private lemma HasC2Leaves.toFaceAtGen_P_p {d p q s r w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2Leaves d p q s r bC (w :: bP) bQ) :
    HasFaceAtGen d p w (p ::ₘ q ::ₘ Multiset.replicate s 1)
      (w ::ₘ ((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ))
      (Multiset.replicate ((d - r) / 2) 2 + Multiset.replicate r 1) := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, _, hfp, _, _,
    _, hmP, _, _, _, hiP, _⟩
  rcases uP with _ | ⟨u0, uPs⟩
  · simp at hmP
  simp only [List.map_cons, List.cons.injEq] at hmP
  rcases hiP u0 (by simp) with ⟨a, hya, hxa⟩
  refine ⟨x, y, z, a, hxyz, htr, hfx, ?_, hfz, ?_, ?_⟩
  · rw [hfy]
    have hperm : (bC ++ (w :: bP) ++ bQ).Perm (w :: (bC ++ bP ++ bQ)) := by
      simp only [List.append_assoc, List.cons_append]
      exact List.perm_middle
    rw [← multiset_coe_cons_eq]
    exact Multiset.coe_eq_coe.mpr hperm
  · rw [← oL_of_sameCycle hya, hmP.1]
  · rw [oL_of_sameCycle hxa, hfp]

/-- Attach 1 black leaf (`lift_opW`) onto a dart `a` touching `fp` and immediately extract
    a swapped `HasFaceAtGen (d + 1) (p + 1) 1` corner `(p + 1, 1 ∈ z)`. -/
private lemma lift_opW_toFaceAtGen_z1 {d p q s r : ℕ} {x y z : Perm (Fin d)} {fp a : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hfz : fullCycleType z = Multiset.replicate ((d - r) / 2) 2 + Multiset.replicate r 1)
    (_hd2 : 2 * ((d - r) / 2) + r = d)
    (hfp : oL x fp = p) (hxa : x.SameCycle (y a) fp) :
    HasFaceAtGen (d + 1) (p + 1) 1
      ((p + 1) ::ₘ q ::ₘ Multiset.replicate s 1)
      (1 ::ₘ (Multiset.replicate ((d - r) / 2) 2 + Multiset.replicate r 1))
      (fullCycleType (ext0 y * swap a.succ (0 : Fin (d + 1)))) := by
  have hlw := lift_opW hxyz htr a
  set t := swap a.succ (0 : Fin (d + 1))
  set ty := swap (y a).succ (0 : Fin (d + 1))
  set x' := ext0 x * ty
  set y' := ext0 y * t
  set z' := ext0 z
  rcases hlw with ⟨hxyz', htr', hfx', _, hfz', _, hz0, _, _, _, _⟩
  have hox_ya : oL x (y a) = p := by rw [oL_of_sameCycle hxa, hfp]
  have hfx_eq : fullCycleType x' = (p + 1) ::ₘ q ::ₘ Multiset.replicate s 1 := by
    have h1 : fullCycleType x' + {p} = ((p + 1) ::ₘ q ::ₘ Multiset.replicate s 1) + {p} := by
      rw [← hox_ya, hfx', hfx, hox_ya]
      simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hfz_eq : fullCycleType z' = 1 ::ₘ (Multiset.replicate ((d - r) / 2) 2 + Multiset.replicate r 1) := by
    rw [hfz', hfz, multiset_add_singleton]
  have hox0 : oL x' 0 = p + 1 := by
    have hnot : ¬ (ext0 x)⁻¹.SameCycle (y a).succ 0 := by
      rw [sameCycle_inv_iff]; exact ext0_not_sameCycle_zero x (y a)
    have hsc : x'.SameCycle (y a).succ 0 := by
      refine ⟨1, ?_⟩
      simp only [zpow_one, x', ty, Perm.mul_apply, swap_apply_left, ext0_zero]
    have hinv_eq : x'⁻¹ = ty * (ext0 x)⁻¹ := by
      simp only [x', ty, mul_inv_rev, swap_inv]
    have ho : oL x' (y a).succ = oL (ext0 x) (y a).succ + oL (ext0 x) 0 := by
      rw [← oL_inv x', hinv_eq, oL_swap_mul_left (ext0 x)⁻¹ hnot, oL_inv, oL_inv]
    rw [← oL_of_sameCycle hsc, ho, ext0_oL_succ, ext0_oL_zero, hox_ya]
  have hxyz_s : x'⁻¹ * z'⁻¹ * y'⁻¹ = 1 := by
    calc x'⁻¹ * z'⁻¹ * y'⁻¹ = (y' * z' * x')⁻¹ := by group
      _ = (x'⁻¹ * (x' * y' * z') * x')⁻¹ := by group
      _ = 1 := by rw [hxyz']; group
  have htr_s : Transitive x'⁻¹ z'⁻¹ y'⁻¹ := by
    rw [transitive_iff_yz hxyz_s]
    have htr_yz := (transitive_iff_yz hxyz').mp htr'
    have hsub : Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 1)))) ≤
        Subgroup.closure ({z'⁻¹, y'⁻¹} : Set (Perm (Fin (d + 1)))) := by
      rw [Subgroup.closure_le]
      intro g hg
      rcases hg with rfl | rfl
      · rw [show y' = (y'⁻¹)⁻¹ from (inv_inv y').symm]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · rw [show z' = (z'⁻¹)⁻¹ from (inv_inv z').symm]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro u v
    rcases htr_yz u v with ⟨g, hg, hguv⟩
    exact ⟨g, hsub hg, hguv⟩
  refine ⟨x'⁻¹, z'⁻¹, y'⁻¹, 0, hxyz_s, htr_s, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fullCycleType_inv, hfx_eq]
  · rw [fullCycleType_inv, hfz_eq]
  · rw [fullCycleType_inv]
  · rw [oL_inv, hz0]
  · have hz'0 : z'⁻¹ 0 = 0 := by rw [inv_eq_iff_eq]; exact (ext0_zero z).symm
    rw [hz'0, oL_inv, hox0]

/-- Attach 1 black leaf onto `w :: bC` on `fp` and extract corner `(p + 1, 1 ∈ z)`. -/
private lemma HasC2Leaves.add_leaf_C_p_faceAtGen_z1 {d p q s r w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2Leaves d p q s r (w :: bC) bP bQ) :
    HasFaceAtGen (d + 1) (p + 1) 1
      ((p + 1) ::ₘ q ::ₘ Multiset.replicate s 1)
      (1 ::ₘ (Multiset.replicate ((d - r) / 2) 2 + Multiset.replicate r 1))
      ((((w + 1) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ) := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, _, _, hmC, _, _, _, hiC, _, _⟩
  rcases uC with _ | ⟨u0, uCs⟩
  · simp at hmC
  simp only [List.map_cons, List.cons.injEq] at hmC
  rcases (hiC u0 (by simp)).1 with ⟨a, hya, hxa⟩
  have hya_oL : oL y a = w := by rw [← oL_of_sameCycle hya, hmC.1]
  have hf := lift_opW_toFaceAtGen_z1 hxyz htr hfx hfz hd2 hfp hxa
  have hlw := lift_opW hxyz htr a
  have hfy' : fullCycleType (ext0 y * swap a.succ (0 : Fin (d + 1))) =
      ((((w + 1) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ) := by
    have h1 : fullCycleType (ext0 y * swap a.succ (0 : Fin (d + 1))) + {w} =
        ((((w + 1) :: bC) ++ bP ++ bQ : List ℕ) : Multiset ℕ) + {w} := by
      rw [← hya_oL, hlw.2.2.2.1, hfy, hya_oL]
      simp only [List.cons_append, multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  rwa [hfy'] at hf

/-- Attach 1 black leaf onto `w :: bP` on `fp` and extract corner `(p + 1, 1 ∈ z)`. -/
private lemma HasC2Leaves.add_leaf_P_faceAtGen_z1 {d p q s r w : ℕ} {bC bP bQ : List ℕ}
    (h : HasC2Leaves d p q s r bC (w :: bP) bQ) :
    HasFaceAtGen (d + 1) (p + 1) 1
      ((p + 1) ::ₘ q ::ₘ Multiset.replicate s 1)
      (1 ::ₘ (Multiset.replicate ((d - r) / 2) 2 + Multiset.replicate r 1))
      ((bC ++ ((w + 1) :: bP) ++ bQ : List ℕ) : Multiset ℕ) := by
  rcases h with ⟨x, y, z, fp, fq, uC, uP, uQ, hxyz, htr, hfx, hfy, hfz, hd2,
    hfp, _, _, _, hmP, _, _, _, hiP, _⟩
  rcases uP with _ | ⟨u0, uPs⟩
  · simp at hmP
  simp only [List.map_cons, List.cons.injEq] at hmP
  rcases hiP u0 (by simp) with ⟨a, hya, hxa⟩
  have hya_oL : oL y a = w := by rw [← oL_of_sameCycle hya, hmP.1]
  have hf := lift_opW_toFaceAtGen_z1 hxyz htr hfx hfz hd2 hfp hxa
  have hlw := lift_opW hxyz htr a
  have hfy' : fullCycleType (ext0 y * swap a.succ (0 : Fin (d + 1))) =
      ((bC ++ ((w + 1) :: bP) ++ bQ : List ℕ) : Multiset ℕ) := by
    have hperm1 : (bC ++ (w :: bP) ++ bQ).Perm (w :: (bC ++ bP ++ bQ)) := by
      simp only [List.append_assoc, List.cons_append]; exact List.perm_middle
    have hperm2 : (bC ++ ((w + 1) :: bP) ++ bQ).Perm ((w + 1) :: (bC ++ bP ++ bQ)) := by
      simp only [List.append_assoc, List.cons_append]; exact List.perm_middle
    have h1 : fullCycleType (ext0 y * swap a.succ (0 : Fin (d + 1))) + {w} =
        ((bC ++ ((w + 1) :: bP) ++ bQ : List ℕ) : Multiset ℕ) + {w} := by
      rw [← hya_oL, hlw.2.2.2.1, hfy, hya_oL,
        Multiset.coe_eq_coe.mpr hperm1, Multiset.coe_eq_coe.mpr hperm2]
      simp only [multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  rwa [hfy'] at hf

/-- Helper: decrement one strictly-larger entry in `A ≤ B` (`A.sum < B.sum`) to obtain an
    intermediate list `M` (`A ≤ M ≤ B`, `M.sum + 1 = B.sum`) and the incremented entry `w`. -/
private lemma forall₂_step_last {A B : List ℕ} (hle : List.Forall₂ (· ≤ ·) A B)
    (hlt : A.sum < B.sum) :
    ∃ (w : ℕ) (M_rem : List ℕ),
      ∃ M : List ℕ, List.Forall₂ (· ≤ ·) A M ∧ M.Perm (w :: M_rem) ∧
        B.Perm ((w + 1) :: M_rem) ∧ M.sum + 1 = B.sum := by
  induction hle with
  | nil => simp at hlt
  | @cons a b as bs hab hrest ih =>
    simp only [List.sum_cons] at hlt
    by_cases hlt_ab : a < b
    · refine ⟨b - 1, bs, (b - 1) :: bs, List.Forall₂.cons (by omega) hrest,
        List.Perm.refl _, ?_, ?_⟩
      · have : b - 1 + 1 = b := by omega
        rw [this]
      · simp only [List.sum_cons]; omega
    · have heq : a = b := by omega
      have hrest_lt : as.sum < bs.sum := by omega
      rcases ih hrest_lt with ⟨w, M_rem, M, hAM, hMP, hBP, hMsum⟩
      refine ⟨w, b :: M_rem, b :: M, List.Forall₂.cons hab hAM,
        (hMP.cons b).trans (List.Perm.swap w b M_rem),
        (hBP.cons b).trans (List.Perm.swap (w + 1) b M_rem), ?_⟩
      simp only [List.sum_cons]; omega

/-- Strict `HasC2Leaves` increment producing a swapped `HasFaceAtGen` corner `(p + kp, 1 ∈ z)`
    whenever `1 ≤ kp`, `dP ≤ kp`, `dQ ≤ kq`, and `kp + kq = dC + dP + dQ`. -/
private lemma HasC2Leaves.inc_all_toFaceAtGen_z1
    {d p q s r kp kq : ℕ} {bC bC' bP bP' bQ bQ' : List ℕ}
    (hC : List.Forall₂ (· ≤ ·) bC bC') (hP : List.Forall₂ (· ≤ ·) bP bP')
    (hQ : List.Forall₂ (· ≤ ·) bQ bQ')
    (hkp1 : 1 ≤ kp)
    (hdP : bP'.sum - bP.sum ≤ kp) (hdQ : bQ'.sum - bQ.sum ≤ kq)
    (htot : (bC'.sum - bC.sum) + (bP'.sum - bP.sum) + (bQ'.sum - bQ.sum) = kp + kq)
    (h : HasC2Leaves d p q s r bC bP bQ) :
    HasFaceAtGen (d + (kp + kq)) (p + kp) 1
      ((p + kp) ::ₘ (q + kq) ::ₘ Multiset.replicate s 1)
      (1 ::ₘ (Multiset.replicate ((d - r) / 2) 2 + Multiset.replicate (r + (kp + kq - 1)) 1))
      ((bC' ++ bP' ++ bQ' : List ℕ) : Multiset ℕ) := by
  have hCs := forall₂_sum_le hC
  have hPs := forall₂_sum_le hP
  have hQs := forall₂_sum_le hQ
  set dC := bC'.sum - bC.sum
  set dP := bP'.sum - bP.sum
  set dQ := bQ'.sum - bQ.sum
  set kCp := kp - dP
  have hkCp_le : kCp ≤ dC := by omega
  have hQ_step := h.inc_Q hQ rfl
  by_cases hkCp_pos : 1 ≤ kCp
  · have hP_step := hQ_step.inc_P dP hP rfl
    rcases list_interp_le hC (kCp - 1) (by omega) with ⟨M1, hCM1, hM1C', hM1sum, hCM1s, hM1C's⟩
    rcases list_interp_le hM1C' (dC - kCp) (by omega) with ⟨M2, hM1M2, hM2C', hM2sum, hM1M2s, hM2C's⟩
    have hC_p0 := hP_step.inc_C_p (kCp - 1) hCM1 hM1sum
    have hC_q0 := hC_p0.inc_C_q hM1M2 hM2sum
    have hM2_lt : M2.sum < bC'.sum := by omega
    rcases forall₂_step_last hM2C' hM2_lt with ⟨w, M_rem, M3, hM2M3, hM3P, hC'P, hM3sum⟩
    have hM3_eq : M3.sum = M2.sum := by
      have := forall₂_sum_le hM2M3; omega
    have hM2_eq : M2 = M3 := forall₂_le_eq_of_sum_le hM2M3 (by omega)
    rw [← hM2_eq] at hM3P
    have hperm := hC_q0.perm hM3P (List.Perm.refl _) (List.Perm.refl _)
    have hlast := hperm.add_leaf_C_p_faceAtGen_z1
    have hC'_perm : ((((w + 1) :: M_rem) ++ bP' ++ bQ' : List ℕ) : Multiset ℕ) =
        ((bC' ++ bP' ++ bQ' : List ℕ) : Multiset ℕ) :=
      Multiset.coe_eq_coe.mpr ((hC'P.symm.append (List.Perm.refl _)).append (List.Perm.refl _))
    rw [hC'_perm] at hlast
    have hd_eq : d + dQ + dP + (kCp - 1) + (dC - kCp) + 1 = d + (kp + kq) := by omega
    have hp_eq : p + dP + (kCp - 1) + 1 = p + kp := by omega
    have hq_eq : q + dQ + (dC - kCp) = q + kq := by omega
    have hr_eq : r + dQ + dP + (kCp - 1) + (dC - kCp) = r + (kp + kq - 1) := by omega
    have hdiv_eq : (d + dQ + dP + (kCp - 1) + (dC - kCp) - (r + dQ + dP + (kCp - 1) + (dC - kCp))) / 2 =
        (d - r) / 2 := by
      congr 1; omega
    rw [hp_eq, hq_eq, hdiv_eq, hr_eq] at hlast
    exact hasFaceAtGen_cast hd_eq hlast
  · -- kCp = 0, so dP = kp ≥ 1! Grow bC on q (dC), bP -> M3 on p (dP - 1), then M3 -> bP' on p (1 last leaf)!
    have hC_q0 := hQ_step.inc_C_q hC rfl
    have hP_lt : bP.sum < bP'.sum := by omega
    rcases forall₂_step_last hP hP_lt with ⟨w, M_rem, M3, hPM3, hM3P, hP'P, hM3sum⟩
    have hM3_s := forall₂_sum_le hPM3
    have hP_p0 := hC_q0.inc_P (dP - 1) hPM3 (by omega)
    have hperm := hP_p0.perm (List.Perm.refl _) hM3P (List.Perm.refl _)
    have hlast := hperm.add_leaf_P_faceAtGen_z1
    have hP'_perm : ((bC' ++ ((w + 1) :: M_rem) ++ bQ' : List ℕ) : Multiset ℕ) =
        ((bC' ++ bP' ++ bQ' : List ℕ) : Multiset ℕ) :=
      Multiset.coe_eq_coe.mpr (((List.Perm.refl _).append hP'P.symm).append (List.Perm.refl _))
    rw [hP'_perm] at hlast
    have hd_eq : d + dQ + dC + (dP - 1) + 1 = d + (kp + kq) := by omega
    have hp_eq : p + (dP - 1) + 1 = p + kp := by omega
    have hq_eq : q + dQ + dC = q + kq := by omega
    have hr_eq : r + dQ + dC + (dP - 1) = r + (kp + kq - 1) := by omega
    have hdiv_eq : (d + dQ + dC + (dP - 1) - (r + dQ + dC + (dP - 1))) / 2 = (d - r) / 2 := by
      congr 1; omega
    rw [hp_eq, hq_eq, hdiv_eq, hr_eq] at hlast
    exact hasFaceAtGen_cast hd_eq hlast

private lemma decide_odd_2 : decide (Odd (2 : ℕ)) = false := by decide

private lemma decide_odd_3 : decide (Odd (3 : ℕ)) = true := by decide

private lemma decide_even_3 : decide (Even (3 : ℕ)) = false := by decide

private lemma perm_caseB_rearrange (O E : List ℕ) (k ep : ℕ) :
    (O ++ E).Perm ((O.drop k ++ E) ++ (O.take k).take ep ++ (O.take k).drop ep) := by
  have h1 : O ++ E = O.take k ++ (O.drop k ++ E) := by rw [← List.append_assoc, List.take_append_drop]
  have h2 : (O.drop k ++ E) ++ (O.take k).take ep ++ (O.take k).drop ep = (O.drop k ++ E) ++ O.take k := by
    rw [List.append_assoc, List.take_append_drop]
  rw [h1, h2]; exact List.perm_append_comm

private lemma forall₂_replicate {n a b : ℕ} (h : a ≤ b) :
    List.Forall₂ (· ≤ ·) (List.replicate n a) (List.replicate n b) := by
  induction n with
  | zero => exact List.Forall₂.nil
  | succ n ih => exact List.Forall₂.cons h ih

private lemma forall₂_mem_left_exists {A B : List ℕ} {a : ℕ}
    (hle : List.Forall₂ (· ≤ ·) A B) (ha : a ∈ A) : ∃ b ∈ B, a ≤ b := by
  induction hle with
  | nil => simp at ha
  | @cons x y xs ys hxy _ ih =>
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact ⟨y, by simp, hxy⟩
    · rcases ih hmem with ⟨b, hb, hab⟩; exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

private lemma hasC2List_two_odd_caseA {p q s : ℕ} {C Q : List ℕ}
    (hp1 : 1 ≤ p) (hClen : C.length = p) (hC2 : ∀ x ∈ C, 2 ≤ x)
    (hCodd : (C.filter (fun x => decide (Odd x))).length = 1)
    (hQ1 : ∀ x ∈ Q, 1 ≤ x)
    (hQodd : (Q.filter (fun x => decide (Odd x))).length = 1)
    (hcard : 2 * (C.length + Q.length) + s = p + q)
    (hsum : C.sum + Q.sum = p + q + s) :
    HasC2List (p + q + s) p q s C [] Q := by
  have hCge3 : ∃ x ∈ C, 3 ≤ x := by
    have hne : C.filter (fun x => decide (Odd x)) ≠ [] := by
      intro h0; rw [h0] at hCodd; simp at hCodd
    rcases List.exists_mem_of_ne_nil _ hne with ⟨x, hx⟩
    have hm := List.mem_filter.mp hx
    have h2 := hC2 x hm.1
    rcases of_decide_eq_true hm.2 with ⟨m, hm'⟩
    exact ⟨x, hm.1, by omega⟩
  exact hasC2_caseA_exact hp1 hClen hC2 hCge3 hQ1 (by omega) (by omega) hcard hsum

/-- Helper: shrink a list `L` (all `≥ 2`, `sum = 2 * L.length + 2 * s + k`) with `#odd(L) ≤ k`
    down to an all-even list `L_s` (`all even ≥ 2`, `L.sum - L_s.sum = k`). -/
private lemma list_shrink_to_all_even {L : List ℕ} {s k : ℕ}
    (h2 : ∀ x ∈ L, 2 ≤ x)
    (hsum : L.sum = 2 * L.length + 2 * s + k)
    (ho : (L.filter (fun x => decide (Odd x))).length ≤ k) :
    ∃ L_s : List ℕ, List.Forall₂ (· ≤ ·) L_s L ∧ (∀ x ∈ L_s, Even x ∧ 2 ≤ x) ∧
      L.sum - L_s.sum = k ∧ L_s.length = L.length := by
  rcases list_make_even L h2 with ⟨L1, h1L, h1ev, h1diff, h1len⟩
  have h1sum_le := forall₂_sum_le h1L
  have hL1_ev : Even L1.sum := by
    clear * - h1ev
    induction L1 with
    | nil => exact ⟨0, by simp⟩
    | cons a as ih =>
      rcases (h1ev a (by simp)).1 with ⟨m, hm⟩
      rcases ih (fun x hx => h1ev x (by simp [hx])) with ⟨n, hn⟩
      exact ⟨m + n, by simp only [List.sum_cons]; omega⟩
  have hrem_ev : Even (k - (L.filter (fun x => decide (Odd x))).length) := by
    rcases hL1_ev with ⟨m, hm⟩
    exact ⟨m - (L.length + s), by omega⟩
  have hrem_le : k - (L.filter (fun x => decide (Odd x))).length ≤ L1.sum - 2 * L1.length := by omega
  rcases list_shrink_even L1 h1ev _ hrem_ev hrem_le with ⟨L_s, hs1, hsev, hsdiff, hslen⟩
  have hs1_le := forall₂_sum_le hs1
  exact ⟨L_s, forall₂_le_trans hs1 h1L, hsev, by omega, by omega⟩

/-- Helper: extract one strictly-decreased entry (`a < b`) from `Forall₂ (· ≤ ·)` with `A.sum < B.sum`,
    returning the paired original and shrunk elements alongside the remaining paired lists. -/
private lemma forall₂_exists_lt_split {A B : List ℕ} (hle : List.Forall₂ (· ≤ ·) A B)
    (hlt : A.sum < B.sum) :
    ∃ (a b : ℕ) (Ar Br : List ℕ),
      a < b ∧ A.Perm (a :: Ar) ∧ B.Perm (b :: Br) ∧ List.Forall₂ (· ≤ ·) Ar Br := by
  induction hle with
  | nil => simp at hlt
  | @cons a b as bs hab hrest ih =>
    simp only [List.sum_cons] at hlt
    by_cases hlt_ab : a < b
    · exact ⟨a, b, as, bs, hlt_ab, List.Perm.refl _, List.Perm.refl _, hrest⟩
    · rcases ih (by omega) with ⟨a', b', ar', br', hlt', hAp, hBp, hF⟩
      exact ⟨a', b', a :: ar', b :: br', hlt',
        (hAp.cons a).trans (List.Perm.swap a' a ar'),
        (hBp.cons b).trans (List.Perm.swap b' b br'),
        List.Forall₂.cons hab hF⟩

/-- Helper: given `L = v0 :: Lr` (`all ≥ 2`, `2 ≤ Lr.length`, `1 ≤ k`, `sum = 2 * L + 2 * s + k`,
    `#odd(L) ≤ k`), shrink `L` by `k` to paired `(bC_s ≤ bC, bQ_s ≤ bQ)` with `v0` in `bC`,
    `bC_s.length = f1` (`2 ≤ f1 < L`), `1` odd `≥ 3` in `bC_s`, `1` odd `≥ 1` in `bQ_s`! -/
private lemma hasC2Leaves_olek_lt_len_any_c {d f p s k v0 : ℕ} {Cr : List ℕ}
    (hf2 : 2 ≤ f) (_hp2 : 2 ≤ p) (hk1 : 1 ≤ k)
    (hv0 : 2 ≤ v0) (hCr : ∀ x ∈ Cr, 2 ≤ x)
    (hd_eq : f + p + s = d) (hsum : (v0 :: Cr).sum = d)
    (hcard : 2 * ((v0 :: Cr).length + s) + k = d)
    (hflt : f < (v0 :: Cr).length)
    (ho : ((v0 :: Cr).filter (fun x => decide (Odd x))).length ≤ k) :
    HasFaceAtGen d f v0 (f ::ₘ p ::ₘ Multiset.replicate s 1)
      (v0 ::ₘ (Cr : Multiset ℕ))
      (Multiset.replicate ((d - k) / 2) 2 + Multiset.replicate k 1) := by
  have hL2 : ∀ x ∈ v0 :: Cr, 2 ≤ x := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | h; exact hv0; exact hCr x h
  rcases list_shrink_to_all_even (s := s) hL2 (by omega) ho with ⟨L_ev, hEv_le, hEv_ev, hEv_diff, hEv_len⟩
  have hEv_sum : L_ev.sum = 2 * (v0 :: Cr).length + 2 * s := by
    have := forall₂_sum_le hEv_le; omega
  cases L_ev with
  | nil => simp at hEv_len
  | cons a0 as0 =>
    cases hEv_le with
    | cons ha0 has0 =>
      have ha0_ev := hEv_ev a0 (by simp)
      have has0_ev : ∀ x ∈ as0, Even x ∧ 2 ≤ x := fun x hx => hEv_ev x (by simp [hx])
      -- Build paired `(bC_s ≤ bC, bQ_s ≤ bQ)` with `v0 ∈ bC`, `bC.length = f`, 1 odd ≥ 3 in `bC_s`, 1 odd ≥ 1 in `bQ_s`!
      have hpair : ∃ (bC_s bC bQ_s bQ : List ℕ),
          (v0 :: Cr).Perm (bC ++ bQ) ∧ v0 ∈ bC ∧
          List.Forall₂ (· ≤ ·) bC_s bC ∧ List.Forall₂ (· ≤ ·) bQ_s bQ ∧
          bC_s.length = f ∧ (∀ x ∈ bC_s, 2 ≤ x) ∧
          (bC_s.filter (fun x => decide (Odd x))).length = 1 ∧
          (∀ x ∈ bQ_s, 1 ≤ x) ∧
          (bQ_s.filter (fun x => decide (Odd x))).length = 1 ∧
          bC_s.sum + bQ_s.sum = 2 * (v0 :: Cr).length + 2 * s := by
        have hflt_ev : ∀ (L : List ℕ), (∀ x ∈ L, Even x ∧ 2 ≤ x) →
            (L.filter (fun x => decide (Odd x))).length = 0 := by
          intro L hL
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro x hx; simp only [decide_eq_true_eq, Nat.not_odd_iff_even]; exact (hL x hx).1
        by_cases ha0_lt : a0 < v0
        · -- `v0` itself strictly dropped: set `a0 + 1` (odd ≥ 3) at head of `bC_s`, and `y_s - 1` (odd ≥ 1) at head of `bQ_s`!
          cases as0 with
          | nil => simp only [List.length_cons, List.length_nil] at hEv_len hflt; omega
          | cons y_s as_r =>
            cases has0 with
            | cons hy has_r =>
              rename_i y Cr_r
              have hy_ev := has0_ev y_s (by simp)
              have hasr_ev : ∀ x ∈ as_r, Even x ∧ 2 ≤ x := fun x hx => has0_ev x (by simp [hx])
              refine ⟨(a0 + 1) :: as_r.take (f - 1), v0 :: Cr_r.take (f - 1),
                (y_s - 1) :: as_r.drop (f - 1), y :: Cr_r.drop (f - 1), ?_, by simp,
                List.Forall₂.cons (by omega) (forall₂_take has_r (f - 1)),
                List.Forall₂.cons (by omega) (forall₂_drop has_r (f - 1)),
                ?_, ?_, ?_, ?_, ?_, ?_⟩
              · have h1 : (Cr_r.take (f - 1) ++ (y :: Cr_r.drop (f - 1))).Perm (y :: Cr_r) :=
                  List.perm_middle.trans (by rw [List.take_append_drop])
                have h2 : (v0 :: Cr_r.take (f - 1)) ++ (y :: Cr_r.drop (f - 1)) =
                    v0 :: (Cr_r.take (f - 1) ++ (y :: Cr_r.drop (f - 1))) := rfl
                rw [h2]; exact (h1.cons v0).symm
              · simp only [List.length_cons, List.length_take]
                simp only [List.length_cons] at hEv_len hflt; omega
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | h
                · omega
                · exact (hasr_ev x (List.mem_of_mem_take h)).2
              · have ho1 : decide (Odd (a0 + 1)) = true := by
                  simp only [decide_eq_true_eq]; rcases ha0_ev.1 with ⟨m, hm⟩; exact ⟨m, by omega⟩
                have h0 := hflt_ev (as_r.take (f - 1)) (fun x hx => hasr_ev x (List.mem_of_mem_take hx))
                simp only [List.filter_cons, ho1, ↓reduceIte, List.length_cons, h0]
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | h
                · omega
                · have := (hasr_ev x (List.mem_of_mem_drop h)).2; omega
              · have ho1 : decide (Odd (y_s - 1)) = true := by
                  simp only [decide_eq_true_eq]; rcases hy_ev.1 with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
                have h0 := hflt_ev (as_r.drop (f - 1)) (fun x hx => hasr_ev x (List.mem_of_mem_drop hx))
                simp only [List.filter_cons, ho1, ↓reduceIte, List.length_cons, h0]
              · have htd := congrArg List.sum (List.take_append_drop (f - 1) as_r)
                rw [List.sum_append] at htd
                simp only [List.sum_cons] at hEv_sum ⊢; omega
        · -- `a0 = v0`, so `as0.sum < Cr.sum`; extract `u_s < u` in `as0` and a distinct `y_s` in `as_r`!
          have has_lt : as0.sum < Cr.sum := by simp only [List.sum_cons] at hEv_diff; omega
          rcases forall₂_exists_lt_split has0 has_lt with ⟨u_s, u, as1, Cr1, hu_lt, has1_p, hCr1_p, has1_le⟩
          have hu_ev : Even u_s ∧ 2 ≤ u_s := has0_ev u_s (has1_p.mem_iff.mpr (by simp))
          cases as1 with
          | nil =>
            have hlen1 := has1_p.length_eq
            simp only [List.length_cons, List.length_nil] at hlen1 hEv_len hflt; omega
          | cons y_s as2 =>
            cases has1_le with
            | cons hy has2_le =>
              rename_i y Cr2
              have hy_ev : Even y_s ∧ 2 ≤ y_s := has0_ev y_s (has1_p.mem_iff.mpr (by simp))
              have has2_ev : ∀ x ∈ as2, Even x ∧ 2 ≤ x := fun x hx =>
                has0_ev x (has1_p.mem_iff.mpr (by simp [hx]))
              refine ⟨a0 :: (u_s + 1) :: as2.take (f - 2), v0 :: u :: Cr2.take (f - 2),
                (y_s - 1) :: as2.drop (f - 2), y :: Cr2.drop (f - 2), ?_, by simp,
                List.Forall₂.cons ha0 (List.Forall₂.cons (by omega) (forall₂_take has2_le (f - 2))),
                List.Forall₂.cons (by omega) (forall₂_drop has2_le (f - 2)),
                ?_, ?_, ?_, ?_, ?_, ?_⟩
              · have h1 : (Cr2.take (f - 2) ++ (y :: Cr2.drop (f - 2))).Perm (y :: Cr2) :=
                  List.perm_middle.trans (by rw [List.take_append_drop])
                have h2 : (v0 :: u :: Cr2.take (f - 2)) ++ (y :: Cr2.drop (f - 2)) =
                    v0 :: u :: (Cr2.take (f - 2) ++ (y :: Cr2.drop (f - 2))) := rfl
                rw [h2]
                exact (hCr1_p.cons v0).trans ((h1.symm.cons u).cons v0)
              · simp only [List.length_cons, List.length_take]
                have hlen1 := has1_p.length_eq
                simp only [List.length_cons] at hlen1 hEv_len hflt; omega
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | h1
                · exact ha0_ev.2
                · rcases List.mem_cons.mp h1 with rfl | h2
                  · omega
                  · exact (has2_ev x (List.mem_of_mem_take h2)).2
              · have ho0 : decide (Odd a0) = false := by
                  simp only [decide_eq_false_iff_not, Nat.not_odd_iff_even]; exact ha0_ev.1
                have ho1 : decide (Odd (u_s + 1)) = true := by
                  simp only [decide_eq_true_eq]; rcases hu_ev.1 with ⟨m, hm⟩; exact ⟨m, by omega⟩
                have h0 := hflt_ev (as2.take (f - 2)) (fun x hx => has2_ev x (List.mem_of_mem_take hx))
                simp only [List.filter_cons, ho0, ho1, ↓reduceIte, Bool.false_eq_true, List.length_cons, h0]
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | h
                · omega
                · have := (has2_ev x (List.mem_of_mem_drop h)).2; omega
              · have ho1 : decide (Odd (y_s - 1)) = true := by
                  simp only [decide_eq_true_eq]; rcases hy_ev.1 with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
                have h0 := hflt_ev (as2.drop (f - 2)) (fun x hx => has2_ev x (List.mem_of_mem_drop hx))
                simp only [List.filter_cons, ho1, ↓reduceIte, List.length_cons, h0]
              · have htd := congrArg List.sum (List.take_append_drop (f - 2) as2)
                rw [List.sum_append] at htd
                have hs1 := has1_p.sum_eq
                simp only [List.sum_cons] at hs1 hEv_sum ⊢; omega
      rcases hpair with ⟨bC_s, bC, bQ_s, bQ, hperm, hv0_C, hC_le, hQ_le, hClen, hC2, hC_odd, hQ1, hQ_odd, hsum_s⟩
      have hlen_sum : bC_s.length + bQ_s.length = (v0 :: Cr).length := by
        rw [hC_le.length_eq, hQ_le.length_eq, ← List.length_append, ← hperm.length_eq]
      have hC0 : HasC2List (f + (p - k) + s) f (p - k) s bC_s [] bQ_s :=
        hasC2List_two_odd_caseA (by omega) hClen hC2 hC_odd hQ1 hQ_odd (by omega) (by omega)
      have hsum_orig : bC.sum + bQ.sum = d := by
        rw [← List.sum_append, ← hperm.sum_eq]; exact hsum
      have hC_sle := forall₂_sum_le hC_le
      have hQ_sle := forall₂_sum_le hQ_le
      have hL1 := hC0.toLeaves.inc_C_q hC_le rfl
      have hL2 := hL1.inc_Q hQ_le rfl
      rcases list_perm_cons_of_mem hv0_C with ⟨bC_r, hC_p⟩
      have hL3 := hL2.perm hC_p (List.Perm.refl _) (List.Perm.refl _)
      have hfg := hL3.toFaceAtGen_C_p
      have hd1 : f + (p - k) + s + (bC.sum - bC_s.sum) + (bQ.sum - bQ_s.sum) = d := by omega
      have hp1 : p - k + (bC.sum - bC_s.sum) + (bQ.sum - bQ_s.sum) = p := by omega
      have hk1 : 0 + (bC.sum - bC_s.sum) + (bQ.sum - bQ_s.sum) = k := by omega
      have hdiv1 : (f + (p - k) + s + (bC.sum - bC_s.sum) + (bQ.sum - bQ_s.sum) -
          (0 + (bC.sum - bC_s.sum) + (bQ.sum - bQ_s.sum))) / 2 = (d - k) / 2 := by
        congr 1; omega
      have hCr_m : ((bC_r ++ [] ++ bQ : List ℕ) : Multiset ℕ) = (Cr : Multiset ℕ) := by
        have h1 : (v0 :: (bC_r ++ bQ)).Perm (v0 :: Cr) :=
          ((hC_p.symm.append (List.Perm.refl bQ)).trans hperm.symm)
        have h2 : (bC_r ++ bQ).Perm Cr := (List.perm_cons v0).mp h1
        simpa only [List.append_nil] using Multiset.coe_eq_coe.mpr h2
      rw [hdiv1, hp1, hk1, hCr_m] at hfg
      exact hasFaceAtGen_cast hd1 hfg

/-- Swapped `b1_k2` helper for `#odd(C) ≤ k`, `2 ≤ f1 < C.length`, `1 ≤ kp`, `1 ≤ kq`, `kp + kq = k`
    (specifically `kp = 1, kq = k - 1`): builds `HasFaceAtGen d f 1` on the swapped `(z, y)` side! -/
private lemma hasC2Leaves_olek_lt_len_b1 {d f p s k : ℕ} {C : List ℕ}
    (hf3 : 3 ≤ f) (_hp2 : 2 ≤ p) (hk2 : 2 ≤ k)
    (hC2 : ∀ x ∈ C, 2 ≤ x)
    (hd_eq : f + p + s = d) (hsum : C.sum = d)
    (hcard : 2 * (C.length + s) + k = d)
    (hflt : f - 1 < C.length)
    (ho : (C.filter (fun x => decide (Odd x))).length ≤ k) :
    HasFaceAtGen d f 1 (f ::ₘ p ::ₘ Multiset.replicate s 1)
      (1 ::ₘ (Multiset.replicate ((d - k) / 2) 2 + Multiset.replicate (k - 1) 1))
      (C : Multiset ℕ) := by
  rcases list_shrink_to_all_even (s := s) hC2 (by omega) ho with ⟨L_ev, hEv_le, hEv_ev, hEv_diff, hEv_len⟩
  have hEv_sum : L_ev.sum = 2 * C.length + 2 * s := by
    have := forall₂_sum_le hEv_le; omega
  have hflt_ev : ∀ (L : List ℕ), (∀ x ∈ L, Even x ∧ 2 ≤ x) →
      (L.filter (fun x => decide (Odd x))).length = 0 := by
    intro L hL
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx; simp only [decide_eq_true_eq, Nat.not_odd_iff_even]; exact (hL x hx).1
  -- Extract `u_s < u` (`L_ev.sum < C.sum`). If `u_s + 2 ≤ u`, `u_s + 1` STILL drops by ≥ 1 in `bC`;
  -- else `u = u_s + 1`, so `Ar.sum < Br.sum` (since `k ≥ 2`) gives a 2nd dropped element `v_s < v` in `bC`!
  rcases forall₂_exists_lt_split hEv_le (by omega) with ⟨u_s, u, Ar, Br, hu_lt, hAp, hBp, hF⟩
  have hu_ev : Even u_s ∧ 2 ≤ u_s := hEv_ev u_s (hAp.mem_iff.mpr (by simp))
  have hAr_ev : ∀ x ∈ Ar, Even x ∧ 2 ≤ x := fun x hx => hEv_ev x (hAp.mem_iff.mpr (by simp [hx]))
  have hpair : ∃ (bC_s bC bQ_s bQ : List ℕ),
      C.Perm (bC ++ bQ) ∧
      List.Forall₂ (· ≤ ·) bC_s bC ∧ List.Forall₂ (· ≤ ·) bQ_s bQ ∧
      1 ≤ bC.sum - bC_s.sum ∧
      bC_s.length = f - 1 ∧ (∀ x ∈ bC_s, 2 ≤ x) ∧
      (bC_s.filter (fun x => decide (Odd x))).length = 1 ∧
      (∀ x ∈ bQ_s, 1 ≤ x) ∧
      (bQ_s.filter (fun x => decide (Odd x))).length = 1 ∧
      bC_s.sum + bQ_s.sum = 2 * C.length + 2 * s := by
    by_cases hu2 : u_s + 2 ≤ u
    · cases Ar with
      | nil => have := hAp.length_eq; simp at this; omega
      | cons y_s Ar1 =>
        cases hF with
        | cons hy hF1 =>
          rename_i y Br1
          have hy_ev := hAr_ev y_s (by simp)
          have hAr1_ev : ∀ x ∈ Ar1, Even x ∧ 2 ≤ x := fun x hx => hAr_ev x (by simp [hx])
          refine ⟨(u_s + 1) :: Ar1.take (f - 2), u :: Br1.take (f - 2),
            (y_s - 1) :: Ar1.drop (f - 2), y :: Br1.drop (f - 2), ?_,
            List.Forall₂.cons (by omega) (forall₂_take hF1 (f - 2)),
            List.Forall₂.cons (by omega) (forall₂_drop hF1 (f - 2)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have h1 : (Br1.take (f - 2) ++ (y :: Br1.drop (f - 2))).Perm (y :: Br1) :=
              List.perm_middle.trans (by rw [List.take_append_drop])
            exact hBp.trans (h1.symm.cons u)
          · have := forall₂_sum_le (forall₂_take hF1 (f - 2)); simp only [List.sum_cons]; omega
          · have hlen := hAp.length_eq; simp only [List.length_cons, List.length_take] at hlen ⊢; omega
          · intro x hx; rcases List.mem_cons.mp hx with rfl | h
            · omega
            · exact (hAr1_ev x (List.mem_of_mem_take h)).2
          · have ho1 : decide (Odd (u_s + 1)) = true := by
              simp only [decide_eq_true_eq]; rcases hu_ev.1 with ⟨m, hm⟩; exact ⟨m, by omega⟩
            have h0 := hflt_ev (Ar1.take (f - 2)) (fun x hx => hAr1_ev x (List.mem_of_mem_take hx))
            simp only [List.filter_cons, ho1, ↓reduceIte, List.length_cons, h0]
          · intro x hx; rcases List.mem_cons.mp hx with rfl | h
            · omega
            · have := (hAr1_ev x (List.mem_of_mem_drop h)).2; omega
          · have ho1 : decide (Odd (y_s - 1)) = true := by
              simp only [decide_eq_true_eq]; rcases hy_ev.1 with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
            have h0 := hflt_ev (Ar1.drop (f - 2)) (fun x hx => hAr1_ev x (List.mem_of_mem_drop hx))
            simp only [List.filter_cons, ho1, ↓reduceIte, List.length_cons, h0]
          · have htd := congrArg List.sum (List.take_append_drop (f - 2) Ar1)
            rw [List.sum_append] at htd
            have hs := hAp.sum_eq; simp only [List.sum_cons] at hs ⊢; omega
    · -- `u = u_s + 1`, so `Ar.sum < Br.sum` since `k ≥ 2`! Extract `v_s < v` in `Ar`, plus a 3rd entry `y_s`!
      have hAr_lt : Ar.sum < Br.sum := by
        have hs1 := hAp.sum_eq; have hs2 := hBp.sum_eq
        simp only [List.sum_cons] at hs1 hs2; omega
      rcases forall₂_exists_lt_split hF hAr_lt with ⟨v_s, v, Ar1, Br1, hv_lt, hAr1_p, hBr1_p, hF1⟩
      have hv_ev : Even v_s ∧ 2 ≤ v_s := hAr_ev v_s (hAr1_p.mem_iff.mpr (by simp))
      cases Ar1 with
      | nil =>
        have h1 := hAp.length_eq; have h2 := hAr1_p.length_eq
        simp only [List.length_cons, List.length_nil] at h1 h2; omega
      | cons y_s Ar2 =>
        cases hF1 with
        | cons hy hF2 =>
          rename_i y Br2
          have hy_ev : Even y_s ∧ 2 ≤ y_s := hAr_ev y_s (hAr1_p.mem_iff.mpr (by simp))
          have hAr2_ev : ∀ x ∈ Ar2, Even x ∧ 2 ≤ x := fun x hx =>
            hAr_ev x (hAr1_p.mem_iff.mpr (by simp [hx]))
          refine ⟨(u_s + 1) :: v_s :: Ar2.take (f - 3), u :: v :: Br2.take (f - 3),
            (y_s - 1) :: Ar2.drop (f - 3), y :: Br2.drop (f - 3), ?_,
            List.Forall₂.cons (by omega) (List.Forall₂.cons (by omega) (forall₂_take hF2 (f - 3))),
            List.Forall₂.cons (by omega) (forall₂_drop hF2 (f - 3)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have h1 : (Br2.take (f - 3) ++ (y :: Br2.drop (f - 3))).Perm (y :: Br2) :=
              List.perm_middle.trans (by rw [List.take_append_drop])
            exact hBp.trans ((hBr1_p.trans (h1.symm.cons v)).cons u)
          · have := forall₂_sum_le (forall₂_take hF2 (f - 3)); simp only [List.sum_cons]; omega
          · have h1 := hAp.length_eq; have h2 := hAr1_p.length_eq
            simp only [List.length_cons, List.length_take] at h1 h2 ⊢; omega
          · intro x hx; rcases List.mem_cons.mp hx with rfl | h1
            · omega
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact hv_ev.2
              · exact (hAr2_ev x (List.mem_of_mem_take h2)).2
          · have ho1 : decide (Odd (u_s + 1)) = true := by
              simp only [decide_eq_true_eq]; rcases hu_ev.1 with ⟨m, hm⟩; exact ⟨m, by omega⟩
            have ho2 : decide (Odd v_s) = false := by
              simp only [decide_eq_false_iff_not, Nat.not_odd_iff_even]; exact hv_ev.1
            have h0 := hflt_ev (Ar2.take (f - 3)) (fun x hx => hAr2_ev x (List.mem_of_mem_take hx))
            simp only [List.filter_cons, ho1, ho2, ↓reduceIte, Bool.false_eq_true, List.length_cons, h0]
          · intro x hx; rcases List.mem_cons.mp hx with rfl | h
            · omega
            · have := (hAr2_ev x (List.mem_of_mem_drop h)).2; omega
          · have ho1 : decide (Odd (y_s - 1)) = true := by
              simp only [decide_eq_true_eq]; rcases hy_ev.1 with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
            have h0 := hflt_ev (Ar2.drop (f - 3)) (fun x hx => hAr2_ev x (List.mem_of_mem_drop hx))
            simp only [List.filter_cons, ho1, ↓reduceIte, List.length_cons, h0]
          · have htd := congrArg List.sum (List.take_append_drop (f - 3) Ar2)
            rw [List.sum_append] at htd
            have h1 := hAp.sum_eq; have h2 := hAr1_p.sum_eq
            simp only [List.sum_cons] at h1 h2 ⊢; omega
  rcases hpair with ⟨bC_s, bC, bQ_s, bQ, hperm, hC_le, hQ_le, hdC1, hClen, hC2, hC_odd, hQ1, hQ_odd, hsum_s⟩
  have hlen_sum : bC_s.length + bQ_s.length = C.length := by
    rw [hC_le.length_eq, hQ_le.length_eq, ← List.length_append, ← hperm.length_eq]
  have hsum_orig : bC.sum + bQ.sum = d := by rw [← List.sum_append, ← hperm.sum_eq]; exact hsum
  have hC_sle := forall₂_sum_le hC_le
  have hQ_sle := forall₂_sum_le hQ_le
  have hC0 : HasC2List ((f - 1) + (p - (k - 1)) + s) (f - 1) (p - (k - 1)) s bC_s [] bQ_s :=
    hasC2List_two_odd_caseA (by omega) hClen hC2 hC_odd hQ1 hQ_odd (by omega) (by omega)
  have hfg := hC0.toLeaves.inc_all_toFaceAtGen_z1 (kp := 1) (kq := k - 1)
    hC_le List.Forall₂.nil hQ_le (by omega) (by simp) (by omega) (by simp; omega)
  have hd1 : (f - 1) + (p - (k - 1)) + s + (1 + (k - 1)) = d := by omega
  have hf1 : f - 1 + 1 = f := by omega
  have hp1 : p - (k - 1) + (k - 1) = p := by omega
  have hr1 : 0 + (1 + (k - 1) - 1) = k - 1 := by omega
  have hdiv1 : ((f - 1) + (p - (k - 1)) + s - 0) / 2 = (d - k) / 2 := by congr 1; omega
  have hC_m : ((bC ++ [] ++ bQ : List ℕ) : Multiset ℕ) = (C : Multiset ℕ) := by
    simpa only [List.append_nil] using Multiset.coe_eq_coe.mpr hperm.symm
  rw [hf1, hp1, hr1, hdiv1, hC_m] at hfg
  exact hasFaceAtGen_cast hd1 hfg

/-- Helper: drop `k` odd elements from `L` (where `k < #odd(L)`, all `≥ 2`), returning
    paired `(O_rem, E_orig, E_shr)` with `O_rem` all odd `≥ 3` of even length `o - k ≥ 2`,
    `E_shr ≤ E_orig` all even `≥ 2`, `E_orig.sum - E_shr.sum = k`, and `(O_rem ++ E_orig).Perm L`.
    When `drop_largest = true`, drops the `k` largest odd elements (so any odd `≥ 5` lands in `E_shr` as `≥ 4`). -/
private lemma list_drop_k_odds {L : List ℕ} {k : ℕ} (hk1 : 1 ≤ k) (h2 : ∀ x ∈ L, 2 ≤ x)
    (hk_lt : k < (L.filter (fun x => decide (Odd x))).length)
    (hpar : Even ((L.filter (fun x => decide (Odd x))).length - k))
    (drop_largest : Bool) :
    ∃ (O_rem E_orig E_shr : List ℕ),
      (O_rem ++ E_orig).Perm L ∧
      O_rem.Pairwise (· ≤ ·) ∧
      (∀ x ∈ O_rem, Odd x ∧ 3 ≤ x) ∧ Even O_rem.length ∧ 2 ≤ O_rem.length ∧
      List.Forall₂ (· ≤ ·) E_shr E_orig ∧
      (∀ x ∈ E_shr, Even x ∧ 2 ≤ x) ∧
      E_orig.sum - E_shr.sum = k ∧
      (∀ x ∈ L, Even x → x ∈ E_shr) ∧
      (drop_largest = true → (∃ x ∈ L, Odd x ∧ 5 ≤ x) → ∃ y ∈ E_shr, 4 ≤ y) := by
  set O := (L.filter (fun x => decide (Odd x))).mergeSort (· ≤ ·)
  set E := L.filter (fun x => decide (Even x))
  have hO_perm : O.Perm (L.filter (fun x => decide (Odd x))) := List.mergeSort_perm _ _
  have hO_sort : O.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) _
  have hO_odd : ∀ x ∈ O, Odd x ∧ 3 ≤ x := fun x hx => by
    have hm := List.mem_filter.mp (hO_perm.mem_iff.mp hx)
    have ho : Odd x := of_decide_eq_true hm.2
    have hge := h2 x hm.1
    rcases ho with ⟨m, hm'⟩; exact ⟨⟨m, hm'⟩, by omega⟩
  have hE_ev : ∀ x ∈ E, Even x ∧ 2 ≤ x := fun x hx => by
    have hm := List.mem_filter.mp hx
    exact ⟨of_decide_eq_true hm.2, h2 x hm.1⟩
  have hO_len : O.length = (L.filter (fun x => decide (Odd x))).length := hO_perm.length_eq
  have hOE_perm : (O ++ E).Perm L := (hO_perm.append (List.Perm.refl E)).trans (list_perm_partition_odd_even L).symm
  cases drop_largest with
  | false =>
    -- Drop `k` smallest odds (`O.take k`)!
    set D := O.take k
    set R := O.drop k
    have hD_len : D.length = k := by simp only [D, List.length_take]; omega
    have hD_odd : ∀ x ∈ D, Odd x ∧ 3 ≤ x := fun x hx => hO_odd x (List.mem_of_mem_take hx)
    have hD_sub : List.Forall₂ (· ≤ ·) (D.map (fun x => x - 1)) D := forall₂_le_map_sub_one D
    have hD_ev : ∀ x ∈ D.map (fun x => x - 1), Even x ∧ 2 ≤ x := by
      intro x hx; rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases hD_odd a ha with ⟨⟨m, hm⟩, h3⟩; exact ⟨⟨m, by omega⟩, by omega⟩
    have hD_diff : D.sum - (D.map (fun x => x - 1)).sum = k := by
      have := list_map_sub_one_sum (fun x hx => by have := (hD_odd x hx).2; omega)
      omega
    refine ⟨R, D ++ E, D.map (fun x => x - 1) ++ E, ?_, hO_sort.drop,
      fun x hx => hO_odd x (List.mem_of_mem_drop hx), ?_, ?_,
      forall₂_append hD_sub (forall₂_le_refl E), ?_, ?_,
      fun x hxL hxev => List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨hxL, decide_eq_true hxev⟩)),
      fun h => by simp at h⟩
    · have h1 : (R ++ (D ++ E)).Perm (O ++ E) := by
        have h_eq : R ++ (D ++ E) = (R ++ D) ++ E := by simp [List.append_assoc]
        rw [h_eq]
        exact (List.perm_append_comm.append (List.Perm.refl E)).trans (by rw [List.take_append_drop])
      exact h1.trans hOE_perm
    · simp only [R, List.length_drop, hO_len]; exact hpar
    · simp only [R, List.length_drop, hO_len]
      rcases hpar with ⟨m, hm⟩; omega
    · intro x hx; rcases List.mem_append.mp hx with h | h; exact hD_ev x h; exact hE_ev x h
    · simp only [List.sum_append]; have := forall₂_sum_le hD_sub; omega
  | true =>
    -- Drop `k` largest odds (`O.drop (O.length - k)`)!
    set R := O.take (O.length - k)
    set D := O.drop (O.length - k)
    have hD_len : D.length = k := by simp only [D, List.length_drop]; omega
    have hD_odd : ∀ x ∈ D, Odd x ∧ 3 ≤ x := fun x hx => hO_odd x (List.mem_of_mem_drop hx)
    have hD_sub : List.Forall₂ (· ≤ ·) (D.map (fun x => x - 1)) D := forall₂_le_map_sub_one D
    have hD_ev : ∀ x ∈ D.map (fun x => x - 1), Even x ∧ 2 ≤ x := by
      intro x hx; rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases hD_odd a ha with ⟨⟨m, hm⟩, h3⟩; exact ⟨⟨m, by omega⟩, by omega⟩
    have hD_diff : D.sum - (D.map (fun x => x - 1)).sum = k := by
      have := list_map_sub_one_sum (fun x hx => by have := (hD_odd x hx).2; omega)
      omega
    refine ⟨R, D ++ E, D.map (fun x => x - 1) ++ E, ?_, hO_sort.take,
      fun x hx => hO_odd x (List.mem_of_mem_take hx), ?_, ?_,
      forall₂_append hD_sub (forall₂_le_refl E), ?_, ?_,
      fun x hxL hxev => List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨hxL, decide_eq_true hxev⟩)), ?_⟩
    · have h1 : R ++ (D ++ E) = O ++ E := by rw [← List.append_assoc, List.take_append_drop]
      rw [h1]; exact hOE_perm
    · simp only [R, List.length_take, hO_len]; have : min (L.filter (fun x => decide (Odd x))).length
        ((L.filter (fun x => decide (Odd x))).length - k) = (L.filter (fun x => decide (Odd x))).length - k := by omega
      rwa [show min ((L.filter (fun x => decide (Odd x))).length - k)
        (L.filter (fun x => decide (Odd x))).length = (L.filter (fun x => decide (Odd x))).length - k by omega]
    · simp only [R, List.length_take, hO_len]; rcases hpar with ⟨m, hm⟩; omega
    · intro x hx; rcases List.mem_append.mp hx with h | h; exact hD_ev x h; exact hE_ev x h
    · simp only [List.sum_append]; have := forall₂_sum_le hD_sub; omega
    · intro _ ⟨x, hxL, hxodd, hx5⟩
      have hxO : x ∈ O := hO_perm.mem_iff.mpr (List.mem_filter.mpr ⟨hxL, decide_eq_true hxodd⟩)
      have hD_ne : D ≠ [] := by intro h0; rw [h0] at hD_len; simp at hD_len; omega
      have hlast_in : D.getLast hD_ne ∈ D := List.getLast_mem hD_ne
      have hO_ne : O ≠ [] := by intro h0; rw [h0] at hxO; simp at hxO
      have hlast_eq : D.getLast hD_ne = O.getLast hO_ne := by
        have haux : ∀ L (hL : L ≠ []), L = R ++ D → D.getLast hD_ne = L.getLast hL := by
          rintro _ _ rfl; simp [hD_ne]
        exact haux O hO_ne (List.take_append_drop _ _).symm
      have hle_last : x ≤ O.getLast hO_ne := by
        have hspl : O.dropLast ++ [O.getLast hO_ne] = O := List.dropLast_append_getLast hO_ne
        rw [← hspl] at hxO hO_sort
        rcases List.mem_append.mp hxO with hdl | hsg
        · have hpw := List.pairwise_append.mp hO_sort
          exact hpw.2.2 x hdl (O.getLast hO_ne) (by simp)
        · simp at hsg; omega
      refine ⟨D.getLast hD_ne - 1, List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_, hlast_in, rfl⟩)), ?_⟩
      omega

/-- Case A (`f1 ≤ O_rem.length / 2 + E_shr.length`) for `o > k`: given an explicit split
    `(C_o, C_e, Q_o, Q_e, C_eo, Q_eo)`, builds `HasC2List` directly via `hasC2_caseA_exact`! -/
private lemma hasC2Leaves_ogtk_caseA_build {f1 p1 s : ℕ} {O_rem E_orig E_shr C_o C_e Q_o Q_e C_eo Q_eo : List ℕ}
    (hf1 : 2 ≤ f1)
    (hO_odd : ∀ x ∈ O_rem, Odd x ∧ 3 ≤ x) (hO_ev : Even O_rem.length)
    (hE_ev : ∀ x ∈ E_shr, Even x ∧ 2 ≤ x)
    (hOp : O_rem.Perm (C_o ++ Q_o)) (hEp : E_shr.Perm (C_e ++ Q_e)) (hEop : E_orig.Perm (C_eo ++ Q_eo))
    (hClen : C_o.length + C_e.length = f1) (hCo1 : 1 ≤ C_o.length) (hCom : C_o.length ≤ O_rem.length / 2)
    (hcard : 2 * (O_rem.length + E_shr.length) + s = f1 + p1)
    (hsum : O_rem.sum + E_shr.sum = f1 + p1 + s) :
    (O_rem ++ E_orig).Perm ((C_o ++ C_eo) ++ (Q_o ++ Q_eo)) ∧
    HasC2List (f1 + p1 + s) f1 p1 s (C_o ++ C_e) [] (Q_o ++ Q_e) := by
  have hCo_odd : ∀ x ∈ C_o, Odd x ∧ 3 ≤ x := fun x hx => hO_odd x (hOp.mem_iff.mpr (by simp [hx]))
  have hQo_odd : ∀ x ∈ Q_o, Odd x ∧ 3 ≤ x := fun x hx => hO_odd x (hOp.mem_iff.mpr (by simp [hx]))
  have hCe_ev : ∀ x ∈ C_e, Even x ∧ 2 ≤ x := fun x hx => hE_ev x (hEp.mem_iff.mpr (by simp [hx]))
  have hQe_ev : ∀ x ∈ Q_e, Even x ∧ 2 ≤ x := fun x hx => hE_ev x (hEp.mem_iff.mpr (by simp [hx]))
  have hQo_len : O_rem.length / 2 ≤ Q_o.length := by
    have := hOp.length_eq; rw [List.length_append] at this; rcases hO_ev with ⟨m, hm⟩; omega
  have hC_ge3 : ∃ x ∈ C_o ++ C_e, 3 ≤ x := by
    cases C_o with
    | nil => simp at hCo1
    | cons a as => exact ⟨a, by simp, (hCo_odd a (by simp)).2⟩
  have hflt_o : ∀ (L : List ℕ), (∀ x ∈ L, Odd x ∧ 3 ≤ x) →
      (L.filter (fun x => decide (Odd x))).length = L.length := by
    intro L hL
    have : L.filter (fun x => decide (Odd x)) = L :=
      List.filter_eq_self.mpr (fun x hx => decide_eq_true (hL x hx).1)
    rw [this]
  have hflt_e : ∀ (L : List ℕ), (∀ x ∈ L, Even x ∧ 2 ≤ x) →
      (L.filter (fun x => decide (Odd x))).length = 0 := by
    intro L hL
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx; simp only [decide_eq_true_eq, Nat.not_odd_iff_even]; exact (hL x hx).1
  have hCodd : ((C_o ++ C_e).filter (fun x => decide (Odd x))).length = C_o.length := by
    rw [List.filter_append, List.length_append, hflt_o C_o hCo_odd, hflt_e C_e hCe_ev, add_zero]
  have hQodd : ((Q_o ++ Q_e).filter (fun x => decide (Odd x))).length = Q_o.length := by
    rw [List.filter_append, List.length_append, hflt_o Q_o hQo_odd, hflt_e Q_e hQe_ev, add_zero]
  have hlen_tot : (C_o ++ C_e).length + (Q_o ++ Q_e).length = O_rem.length + E_shr.length := by
    have h1 := hOp.length_eq; have h2 := hEp.length_eq
    simp only [List.length_append] at h1 h2 ⊢; omega
  have hsum_tot : (C_o ++ C_e).sum + (Q_o ++ Q_e).sum = O_rem.sum + E_shr.sum := by
    have h1 := hOp.sum_eq; have h2 := hEp.sum_eq
    simp only [List.sum_append] at h1 h2 ⊢; omega
  have hC2L : HasC2List (f1 + p1 + s) f1 p1 s (C_o ++ C_e) [] (Q_o ++ Q_e) :=
    hasC2_caseA_exact (by omega) (by rw [List.length_append]; exact hClen)
      (fun x hx => by
        rcases List.mem_append.mp hx with h | h
        · have := (hCo_odd x h).2; omega
        · exact (hCe_ev x h).2)
      hC_ge3
      (fun x hx => by
        rcases List.mem_append.mp hx with h | h
        · have := (hQo_odd x h).2; omega
        · have := (hQe_ev x h).2; omega)
      (by rw [hQodd]; omega) (by rw [hCodd, hQodd]; omega)
      (by omega) (by omega)
  refine ⟨?_, hC2L⟩
  have h1 : (O_rem ++ E_orig).Perm ((C_o ++ Q_o) ++ (C_eo ++ Q_eo)) := hOp.append hEop
  have h2 : ((C_o ++ Q_o) ++ (C_eo ++ Q_eo)).Perm ((C_o ++ C_eo) ++ (Q_o ++ Q_eo)) := by
    simp only [List.append_assoc]
    apply List.Perm.append_left C_o
    have h_eq : Q_o ++ (C_eo ++ Q_eo) = (Q_o ++ C_eo) ++ Q_eo := by simp [List.append_assoc]
    rw [h_eq]
    exact (List.perm_append_comm.append (List.Perm.refl Q_eo)).trans (by simp [List.append_assoc])
  exact h1.trans h2

/-- Case B (`Lc ≤ f1 ∧ Lc ≤ p1`) for `o > k` when `O_rem` is sorted ascending and
    `∃ y ∈ E_shr, 4 ≤ y`: succeeds at the SINGLE point `(f1, p1)` via either `c_o = m` or `c_o = m - 1`! -/
private lemma hasC2List_caseB_single {f1 p1 s : ℕ} {O_rem E_shr : List ℕ}
    (hO_sort : O_rem.Pairwise (· ≤ ·))
    (hO_odd : ∀ x ∈ O_rem, Odd x ∧ 3 ≤ x) (hO_ev : Even O_rem.length) (hO_pos : 2 ≤ O_rem.length)
    (hE_ev : ∀ x ∈ E_shr, Even x ∧ 2 ≤ x)
    (hge4 : ∃ y ∈ E_shr, 4 ≤ y)
    (hLc_f : O_rem.length / 2 + E_shr.length ≤ f1)
    (hLc_p : O_rem.length / 2 + E_shr.length ≤ p1)
    (hcard : 2 * (O_rem.length + E_shr.length) + s = f1 + p1)
    (hsum : O_rem.sum + E_shr.sum = f1 + p1 + s) :
    (∃ ep ≤ O_rem.length / 2,
      (∀ h0 : 0 < (O_rem.take (O_rem.length / 2)).length,
        (O_rem.take (O_rem.length / 2))[0]'h0 = 3 →
        O_rem.length / 2 + E_shr.length + 3 ≤ f1 → 1 ≤ ep) ∧
      HasC2List (f1 + p1 + s) f1 p1 s (O_rem.drop (O_rem.length / 2) ++ E_shr)
        ((O_rem.take (O_rem.length / 2)).take ep) ((O_rem.take (O_rem.length / 2)).drop ep)) ∨
    (∃ ep, ep < O_rem.length / 2 ∧
      HasC2List (f1 + p1 + s) f1 p1 s (O_rem.drop (O_rem.length / 2 + 1) ++ E_shr)
        ((O_rem.take (O_rem.length / 2 + 1)).take (ep + 1))
        ((O_rem.take (O_rem.length / 2 + 1)).drop (ep + 1))) := by
  set m := O_rem.length / 2
  set Lc := m + E_shr.length
  set Osm := O_rem.take m
  set Obg := O_rem.drop m
  have hm_pos : 1 ≤ m := by omega
  have hO_len : O_rem.length = 2 * m := by rcases hO_ev with ⟨r, hr⟩; omega
  have hOsm_len : Osm.length = m := by simp only [Osm, List.length_take]; omega
  have hObg_len : Obg.length = m := by simp only [Obg, List.length_drop]; omega
  have hOsm_odd : ∀ x ∈ Osm, Odd x := fun x hx => (hO_odd x (List.mem_of_mem_take hx)).1
  have hObg_odd : ∀ x ∈ Obg, Odd x := fun x hx => (hO_odd x (List.mem_of_mem_drop hx)).1
  have hOsm_sum := list_sum_eq_wt_odd hOsm_odd
  have hObg_sum := list_sum_eq_wt_odd hObg_odd
  have hE_sum := list_sum_eq_wt_even hE_ev
  have htd : Osm.sum + Obg.sum = O_rem.sum := by
    rw [← List.sum_append, List.take_append_drop]
  set wtSm := (Osm.map (fun x => (x - 1) / 2)).sum
  set wtBg := (Obg.map (fun x => (x - 1) / 2)).sum
  set wtE := (E_shr.map (fun x => (x - 1) / 2)).sum
  have hwt_id : wtSm + wtBg + wtE = m + s := by omega
  have hwtE1 : 1 ≤ wtE := by
    rcases hge4 with ⟨y, hyE, hy4⟩
    rcases list_perm_cons_of_mem hyE with ⟨Er, hEp⟩
    have hms := (hEp.map (fun z => (z - 1) / 2)).sum_eq
    simp only [List.map_cons, List.sum_cons] at hms; omega
  rcases prefix_wt_greedy Osm Lc f1 hLc_f with ⟨ep, hep_le, hP_le, hmax⟩
  have hwt_split : ((Osm.take ep).map (fun x => (x - 1) / 2)).sum +
      ((Osm.drop ep).map (fun x => (x - 1) / 2)).sum = wtSm := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  by_cases hQ_ok : ((Osm.drop ep).map (fun x => (x - 1) / 2)).sum + Lc + 2 * (m - ep) ≤ p1
  · left
    refine ⟨ep, by omega, ?_, hasC2_caseB_split (fun x hx => (hO_odd x hx).1)
      (fun x hx => (hO_odd x hx).2) hO_ev hO_pos hE_ev (by omega) hcard hsum
      (by dsimp only [Osm, Lc, m] at hP_le; omega) hQ_ok⟩
    intro h0 hhead hf3
    by_contra hep0
    have hep_eq : ep = 0 := by omega
    subst hep_eq
    rcases hmax with hlen | hgt
    · omega
    · have htake1 : Osm.take 1 = [Osm[0]'h0] := by
        simpa using List.take_succ_eq_append_getElem h0
      rw [htake1, hhead] at hgt; simp at hgt; omega
  · -- `c_o = m` missed `p1`: prove `f1 = P_wt(ep) + w + 1`, then `c_o = m - 1` at `ep + 1` hits `(f1, p1)`!
    have hep_ne : ep ≠ Osm.length := by
      intro hlen
      have : Osm.drop ep = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [this] at hQ_ok; simp at hQ_ok; omega
    have hep_lt : ep < Osm.length := by omega
    have hgt : f1 < Lc + ((Osm.take (ep + 1)).map (fun x => (x - 1) / 2)).sum + 2 * (ep + 1) :=
      hmax.resolve_left hep_ne
    set x := Osm[ep]'hep_lt
    have hx_take : Osm.take (ep + 1) = Osm.take ep ++ [x] := List.take_succ_eq_append_getElem hep_lt
    have hx_wt_eq : ((Osm.take (ep + 1)).map (fun z => (z - 1) / 2)).sum =
        ((Osm.take ep).map (fun z => (z - 1) / 2)).sum + (x - 1) / 2 := by
      rw [hx_take, List.map_append, List.sum_append]; simp
    have hx_le_bg : ∀ y ∈ Obg, x ≤ y := by
      intro y hy
      have hpw := List.pairwise_append.mp (by rwa [List.take_append_drop] : (Osm ++ Obg).Pairwise (· ≤ ·))
      exact hpw.2.2 x (List.getElem_mem hep_lt) y hy
    have hwtBg_ge : m * ((x - 1) / 2) ≤ wtBg := by
      have := list_map_wt_sum_ge (L := Obg) (m := (x - 1) / 2) (fun y hy => by
        have := hx_le_bg y hy; omega)
      rwa [hObg_len] at this
    have hx_ge3 : 3 ≤ x := (hO_odd x (List.mem_of_mem_take (List.getElem_mem hep_lt))).2
    have hslack : (x - 1) / 2 ≤ wtBg + wtE - m := by
      have hmw : m + (x - 1) / 2 ≤ m * ((x - 1) / 2) + 1 := by
        have hprod : 0 ≤ (m - 1) * ((x - 1) / 2 - 1) := Nat.zero_le _
        have hmul : (m - 1) * ((x - 1) / 2 - 1) + m + (x - 1) / 2 = m * ((x - 1) / 2) + 1 := by
          zify [hm_pos, show 1 ≤ (x - 1) / 2 by omega]; ring
        omega
      omega
    have hf1_eq : f1 = Lc + ((Osm.take ep).map (fun z => (z - 1) / 2)).sum + 2 * ep + (x - 1) / 2 + 1 := by
      rw [hx_wt_eq] at hgt; omega
    -- Build `c_o = m - 1` (`C' = O_rem.drop (m + 1) ++ E_shr`, `P' = (O_rem.take (m+1)).take (ep+1)`, `Q' = drop (ep+1)`)!
    right
    refine ⟨ep, by omega, ?_⟩
    have hm_lt : m < O_rem.length := by omega
    set y := O_rem[m]'hm_lt
    set C' := O_rem.drop (m + 1) ++ E_shr
    set P' := (O_rem.take (m + 1)).take (ep + 1)
    set Q' := (O_rem.take (m + 1)).drop (ep + 1)
    have htake_m1 : O_rem.take (m + 1) = Osm ++ [y] := List.take_succ_eq_append_getElem hm_lt
    have hP'_eq : P' = Osm.take (ep + 1) := by
      simp only [P', htake_m1]; exact List.take_append_of_le_length (by omega)
    have hQ'_eq : Q' = Osm.drop (ep + 1) ++ [y] := by
      simp only [Q', htake_m1]; exact List.drop_append_of_le_length (by omega)
    have hObg_cons : Obg = y :: O_rem.drop (m + 1) := by
      simpa only [Obg, y] using (List.cons_getElem_drop_succ (l := O_rem) (n := m) (h := hm_lt)).symm
    have hOsmd_cons : Osm.drop ep = x :: Osm.drop (ep + 1) := by
      simpa only [x] using (List.cons_getElem_drop_succ (l := Osm) (n := ep) (h := hep_lt)).symm
    have hC'_ne : C' ≠ [] := by
      rcases hge4 with ⟨z, hzE, _⟩
      intro h0
      have hzC : z ∈ C' := List.mem_append.mpr (Or.inr hzE)
      rw [h0] at hzC; simp at hzC
    have hC'_len : C'.length = Lc - 1 := by
      simp only [C', List.length_append, List.length_drop, Lc]; omega
    have hP'_len : P'.length = ep + 1 := by
      rw [hP'_eq, List.length_take]; omega
    have hQ'_len : Q'.length = m - ep := by
      rw [hQ'_eq, List.length_append, List.length_drop, List.length_singleton]; omega
    have hP'_odd : ∀ z ∈ P', Odd z ∧ 3 ≤ z := fun z hz => by
      rw [hP'_eq] at hz; exact hO_odd z (List.mem_of_mem_take (List.mem_of_mem_take hz))
    have hQ'_odd : ∀ z ∈ Q', Odd z ∧ 3 ≤ z := fun z hz =>
      hO_odd z (List.mem_of_mem_take (List.mem_of_mem_drop hz))
    have hflt_o : ∀ (L : List ℕ), (∀ z ∈ L, Odd z ∧ 3 ≤ z) →
        (L.filter (fun z => decide (Odd z))).length = L.length := by
      intro L hL
      have : L.filter (fun z => decide (Odd z)) = L :=
        List.filter_eq_self.mpr (fun z hz => decide_eq_true (hL z hz).1)
      rw [this]
    have hflt_e : ∀ (L : List ℕ), (∀ z ∈ L, Even z ∧ 2 ≤ z) →
        (L.filter (fun z => decide (Odd z))).length = 0 := by
      intro L hL
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro z hz; simp only [decide_eq_true_eq, Nat.not_odd_iff_even]; exact (hL z hz).1
    have hC'_odd_len : (C'.filter (fun z => decide (Odd z))).length = m - 1 := by
      simp only [C', List.filter_append, List.length_append]
      rw [hflt_o _ (fun z hz => hO_odd z (List.mem_of_mem_drop hz)), hflt_e _ hE_ev, List.length_drop]
      omega
    have hP'_odd_len : (P'.filter (fun z => decide (Odd z))).length = ep + 1 := by
      rw [hflt_o P' hP'_odd, hP'_len]
    have hQ'_odd_len : (Q'.filter (fun z => decide (Odd z))).length = m - ep := by
      rw [hflt_o Q' hQ'_odd, hQ'_len]
    have hP'_wt : (P'.map (fun z => (z - 1) / 2)).sum + C'.length + 2 * P'.length ≤ f1 := by
      rw [hC'_len, hP'_len, hP'_eq, hx_wt_eq]; omega
    have hwtBg_split : wtBg = (y - 1) / 2 + ((O_rem.drop (m + 1)).map (fun z => (z - 1) / 2)).sum := by
      have := congrArg (fun L => (L.map (fun z => (z - 1) / 2)).sum) hObg_cons
      simpa only [wtBg, List.map_cons, List.sum_cons] using this
    have hwtDr_ge : m - 1 ≤ ((O_rem.drop (m + 1)).map (fun z => (z - 1) / 2)).sum := by
      have := list_map_wt_sum_ge (L := O_rem.drop (m + 1)) (m := 1) (fun z hz => by
        have := (hO_odd z (List.mem_of_mem_drop hz)).2; omega)
      simp only [List.length_drop] at this; omega
    have hwtOsm_d : ((Osm.drop ep).map (fun z => (z - 1) / 2)).sum =
        (x - 1) / 2 + ((Osm.drop (ep + 1)).map (fun z => (z - 1) / 2)).sum := by
      have := congrArg (fun L => (L.map (fun z => (z - 1) / 2)).sum) hOsmd_cons
      simpa only [List.map_cons, List.sum_cons] using this
    have hQ'_wt : (Q'.map (fun z => (z - 1) / 2)).sum + C'.length + 2 * Q'.length ≤ p1 := by
      rw [hC'_len, hQ'_len, hQ'_eq, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      omega
    have hsum_eq' : C'.sum + P'.sum + Q'.sum = f1 + p1 + s := by
      have hPQ : P'.sum + Q'.sum = (O_rem.take (m + 1)).sum := by
        rw [← List.sum_append, List.take_append_drop]
      have hO' : (O_rem.take (m + 1)).sum + (O_rem.drop (m + 1)).sum = O_rem.sum := by
        rw [← List.sum_append, List.take_append_drop]
      simp only [C', List.sum_append]; omega
    exact hasC2_of_CPQ_wt hC'_ne
      (fun z hz => by
        rcases List.mem_append.mp hz with h | h
        · have := (hO_odd z (List.mem_of_mem_drop h)).2; omega
        · exact (hE_ev z h).2)
      (fun z hz => by have := (hP'_odd z hz).2; omega)
      (fun z hz => by have := (hQ'_odd z hz).2; omega)
      (fun _ => by
        have hne : P' ≠ [] := by intro h0; rw [h0] at hP'_len; simp at hP'_len
        rcases List.exists_mem_of_ne_nil P' hne with ⟨z, hz⟩
        exact ⟨z, hz, (hP'_odd z hz).1⟩)
      (fun _ => by
        have hne : Q' ≠ [] := by intro h0; rw [h0] at hQ'_len; simp at hQ'_len; omega
        rcases List.exists_mem_of_ne_nil Q' hne with ⟨z, hz⟩
        exact ⟨z, hz, (hQ'_odd z hz).1⟩)
      hP'_wt hQ'_wt (by rw [hC'_odd_len, hP'_odd_len, hQ'_odd_len]; omega)
      (by rw [hC'_len, hP'_len, hQ'_len]; omega) hsum_eq'

/-- Helper: when `#odd(C) ≤ k` and `C.length ≤ f1`, `C.length ≤ p1` (with `f1 + p1 = 2 * C.length + s`,
    `C.sum = f1 + p1 + s + k`), shrink `C` to all-even `L_ev` and place ALL of `L_ev` in `bC`! -/
private lemma hasC2Leaves_olek_ge_len {f1 p1 s k : ℕ} {C : List ℕ}
    (hCne : C ≠ []) (hC2 : ∀ x ∈ C, 2 ≤ x)
    (hf1 : C.length ≤ f1) (hp1 : C.length ≤ p1)
    (hcard : 2 * C.length + s = f1 + p1)
    (hsum : C.sum = f1 + p1 + s + k)
    (ho : (C.filter (fun x => decide (Odd x))).length ≤ k) :
    ∃ L_ev : List ℕ, List.Forall₂ (· ≤ ·) L_ev C ∧ C.sum - L_ev.sum = k ∧
      HasC2List (f1 + p1 + s) f1 p1 s L_ev [] [] := by
  rcases list_shrink_to_all_even (s := s) hC2 (by omega) ho with ⟨L_ev, hle, hev, hdiff, hlen⟩
  have hLne : L_ev ≠ [] := by intro h0; rw [h0] at hlen; exact hCne (List.length_eq_zero_iff.mp hlen.symm)
  have hLsum : L_ev.sum = f1 + p1 + s := by have := forall₂_sum_le hle; omega
  have hodd0 : (L_ev.filter (fun x => decide (Odd x))).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx; simp only [decide_eq_true_eq, Nat.not_odd_iff_even]; exact (hev x hx).1
  refine ⟨L_ev, hle, hdiff, hasC2_of_CPQ_wt hLne (fun x hx => (hev x hx).2)
    (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun h => (h rfl).elim) (fun h => (h rfl).elim)
    (by simp; omega) (by simp; omega) (by rw [hodd0]; simp) (by simp; omega) (by simp; omega)⟩

/-- Helper: drop `k` odd elements from `v0 :: Cr` (`o > k`) while controlling `v0 ∈ E_orig` and
    `∃ y ∈ E_shr, 4 ≤ y` whenever `¬ (v0 = 3 ∧ k = 1 ∧ (∀ x ∈ Cr, Even x → x = 2) ∧ (∃ x ∈ Cr, Odd x ∧ 5 ≤ x))`
    and `∃ x ∈ v0 :: Cr, 4 ≤ x`. -/
private lemma list_drop_k_odds_v0_ge4 {k v0 : ℕ} {Cr : List ℕ}
    (hk1 : 1 ≤ k) (hv0 : 2 ≤ v0) (hCr : ∀ x ∈ Cr, 2 ≤ x)
    (hk_lt : k < ((v0 :: Cr).filter (fun x => decide (Odd x))).length)
    (hpar : Even (((v0 :: Cr).filter (fun x => decide (Odd x))).length - k))
    (hge4 : ∃ x ∈ v0 :: Cr, 4 ≤ x)
    (hnot_s2 : ¬ (v0 = 3 ∧ k = 1 ∧ (∀ x ∈ Cr, Even x → x = 2) ∧ (∃ x ∈ Cr, Odd x ∧ 5 ≤ x))) :
    ∃ (O_rem E_orig E_shr : List ℕ),
      (O_rem ++ E_orig).Perm (v0 :: Cr) ∧
      v0 ∈ E_orig ∧
      O_rem.Pairwise (· ≤ ·) ∧
      (∀ x ∈ O_rem, Odd x ∧ 3 ≤ x) ∧ Even O_rem.length ∧ 2 ≤ O_rem.length ∧
      List.Forall₂ (· ≤ ·) E_shr E_orig ∧
      (∀ x ∈ E_shr, Even x ∧ 2 ≤ x) ∧
      E_orig.sum - E_shr.sum = k ∧
      (∃ y ∈ E_shr, 4 ≤ y) := by
  have hL2 : ∀ x ∈ v0 :: Cr, 2 ≤ x := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | h; exact hv0; exact hCr x h
  by_cases hv0_ev : Even v0
  · rcases list_drop_k_odds hk1 hL2 hk_lt hpar true with
      ⟨O_rem, E_orig, E_shr, hperm, hsort, hO_odd, hO_ev, hO_pos, hE_le, hE_ev, hE_diff, hev_in, hbig⟩
    have hv0_in_E : v0 ∈ E_orig := by
      have hm := hperm.mem_iff.mpr (by simp : v0 ∈ v0 :: Cr)
      rcases List.mem_append.mp hm with hO | hE
      · exact absurd (hO_odd v0 hO).1 (Nat.not_odd_iff_even.mpr hv0_ev)
      · exact hE
    have hE4 : ∃ y ∈ E_shr, 4 ≤ y := by
      rcases hge4 with ⟨x, hxL, hx4⟩
      by_cases hxev : Even x
      · exact ⟨x, hev_in x hxL hxev, hx4⟩
      · exact hbig rfl ⟨x, hxL, Nat.not_even_iff_odd.mp hxev, by
          rcases Nat.not_even_iff_odd.mp hxev with ⟨m, hm⟩; omega⟩
    exact ⟨O_rem, E_orig, E_shr, hperm, hv0_in_E, hsort, hO_odd, hO_ev, hO_pos, hE_le, hE_ev, hE_diff, hE4⟩
  · -- `v0` is odd (`v0 ≥ 3`): drop `v0 → v0 - 1` into `E_orig`, PLUS drop `k - 1` largest odds from `Cr`!
    have hv0_odd : Odd v0 := Nat.not_even_iff_odd.mp hv0_ev
    have hv0_ge3 : 3 ≤ v0 := by rcases hv0_odd with ⟨m, hm⟩; omega
    have hflt_cons : ((v0 :: Cr).filter (fun x => decide (Odd x))).length =
        (Cr.filter (fun x => decide (Odd x))).length + 1 := by
      simp only [List.filter_cons, decide_eq_true hv0_odd, ↓reduceIte, List.length_cons]
    by_cases hk_eq1 : k = 1
    · -- `k = 1`: drop ONLY `v0 → v0 - 1`, leaving all odds of `Cr` in `O_rem` and `v0 :: E_Cr` in `E_orig`!
      subst hk_eq1
      set O_rem := (Cr.filter (fun x => decide (Odd x))).mergeSort (· ≤ ·)
      set E_Cr := Cr.filter (fun x => decide (Even x))
      have hO_perm : O_rem.Perm (Cr.filter (fun x => decide (Odd x))) := List.mergeSort_perm _ _
      have hO_sort : O_rem.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) _
      have hO_odd : ∀ x ∈ O_rem, Odd x ∧ 3 ≤ x := fun x hx => by
        have hm := List.mem_filter.mp (hO_perm.mem_iff.mp hx)
        have ho : Odd x := of_decide_eq_true hm.2
        have h2 := hCr x hm.1; rcases ho with ⟨m, hm'⟩; exact ⟨⟨m, hm'⟩, by omega⟩
      have hE_ev : ∀ x ∈ E_Cr, Even x ∧ 2 ≤ x := fun x hx => by
        have hm := List.mem_filter.mp hx; exact ⟨of_decide_eq_true hm.2, hCr x hm.1⟩
      have hv0m_ev : Even (v0 - 1) ∧ 2 ≤ v0 - 1 := by
        rcases hv0_odd with ⟨m, hm⟩; exact ⟨⟨m, by omega⟩, by omega⟩
      have hE4 : ∃ y ∈ (v0 - 1) :: E_Cr, 4 ≤ y := by
        by_cases hv5 : 5 ≤ v0
        · exact ⟨v0 - 1, by simp, by omega⟩
        · have hv3 : v0 = 3 := by rcases hv0_odd with ⟨m, hm⟩; omega
          by_cases hE_Cr4 : ∃ x ∈ Cr, Even x ∧ 4 ≤ x
          · rcases hE_Cr4 with ⟨x, hxCr, hxev, hx4⟩
            exact ⟨x, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hxCr, decide_eq_true hxev⟩), hx4⟩
          · exfalso
            apply hnot_s2
            refine ⟨hv3, rfl, fun x hx hxev => ?_, ?_⟩
            · have h2 := hCr x hx; rcases hxev with ⟨m, hm⟩
              by_contra hne2; exact hE_Cr4 ⟨x, hx, ⟨m, hm⟩, by omega⟩
            · rcases hge4 with ⟨x, hxL, hx4⟩
              rcases List.mem_cons.mp hxL with rfl | hxCr
              · omega
              · by_cases hxev : Even x
                · exact (hE_Cr4 ⟨x, hxCr, hxev, hx4⟩).elim
                · have ho := Nat.not_even_iff_odd.mp hxev
                  rcases ho with ⟨m, hm⟩; exact ⟨x, hxCr, ⟨m, hm⟩, by omega⟩
      refine ⟨O_rem, v0 :: E_Cr, (v0 - 1) :: E_Cr, ?_, by simp, hO_sort, hO_odd, ?_, ?_,
        List.Forall₂.cons (by omega) (forall₂_le_refl E_Cr), ?_, ?_, hE4⟩
      · have h1 : (O_rem ++ (v0 :: E_Cr)).Perm (v0 :: (O_rem ++ E_Cr)) := List.perm_middle
        have h2 : (O_rem ++ E_Cr).Perm Cr :=
          (hO_perm.append (List.Perm.refl E_Cr)).trans (list_perm_partition_odd_even Cr).symm
        exact h1.trans (h2.cons v0)
      · rw [hO_perm.length_eq]; rw [hflt_cons] at hpar; simpa using hpar
      · rw [hO_perm.length_eq]; rw [hflt_cons] at hk_lt hpar; rcases hpar with ⟨m, hm⟩; omega
      · intro x hx; rcases List.mem_cons.mp hx with rfl | h; exact hv0m_ev; exact hE_ev x h
      · simp only [List.sum_cons]; omega
    · -- `k ≥ 2`: drop `v0 → v0 - 1` AND drop `k - 1 ≥ 1` largest odds from `Cr`!
      have hk1' : 1 ≤ k - 1 := by omega
      have hpar' : Even ((Cr.filter (fun x => decide (Odd x))).length - (k - 1)) := by
        rw [hflt_cons] at hpar
        rwa [show (Cr.filter (fun x => decide (Odd x))).length + 1 - k =
          (Cr.filter (fun x => decide (Odd x))).length - (k - 1) by omega] at hpar
      rcases list_drop_k_odds hk1' hCr (by omega) hpar' true with
        ⟨O_rem, E_orig', E_shr', hperm', hsort, hO_odd, hO_ev, hO_pos, hE_le', hE_ev', hE_diff', hev_in', hbig'⟩
      have hv0m_ev : Even (v0 - 1) ∧ 2 ≤ v0 - 1 := by
        rcases hv0_odd with ⟨m, hm⟩; exact ⟨⟨m, by omega⟩, by omega⟩
      have hE4 : ∃ y ∈ (v0 - 1) :: E_shr', 4 ≤ y := by
        by_cases hv5 : 5 ≤ v0
        · exact ⟨v0 - 1, by simp, by omega⟩
        · rcases hge4 with ⟨x, hxL, hx4⟩
          rcases List.mem_cons.mp hxL with rfl | hxCr
          · rcases hv0_odd with ⟨m, hm⟩; omega
          · by_cases hxev : Even x
            · exact ⟨x, List.mem_cons_of_mem _ (hev_in' x hxCr hxev), hx4⟩
            · have ho := Nat.not_even_iff_odd.mp hxev
              rcases ho with ⟨m, hm⟩
              rcases hbig' rfl ⟨x, hxCr, ⟨m, hm⟩, by omega⟩ with ⟨y, hy, hy4⟩
              exact ⟨y, List.mem_cons_of_mem _ hy, hy4⟩
      refine ⟨O_rem, v0 :: E_orig', (v0 - 1) :: E_shr', ?_, by simp, hsort, hO_odd, hO_ev, hO_pos,
        List.Forall₂.cons (by omega) hE_le', ?_, ?_, hE4⟩
      · exact List.perm_middle.trans (hperm'.cons v0)
      · intro x hx; rcases List.mem_cons.mp hx with rfl | h; exact hv0m_ev; exact hE_ev' x h
      · simp only [List.sum_cons]; have := forall₂_sum_le hE_le'; omega

/-- Helper: given paired `E_shr ≤ E_orig` and `O_rem` (even len `2m ≥ 2`), plus `2 ≤ f1 ≤ m + E_shr.length`,
    construct a valid Case-A split placing either a chosen `u ∈ O_rem` into `C_o`, OR a chosen paired
    `(a, b)` of `(E_shr, E_orig)` into `(C_e, C_eo)`. Also when `f1 = m + E_shr.length`, `Q_e = []`. -/
private lemma hasC2Leaves_caseA_split_O {f1 : ℕ} {O_rem E_orig E_shr : List ℕ} {u : ℕ}
    (hf1 : 2 ≤ f1) (hO_ev : Even O_rem.length) (hO_pos : 2 ≤ O_rem.length)
    (hE_le : List.Forall₂ (· ≤ ·) E_shr E_orig)
    (hf1_le : f1 ≤ O_rem.length / 2 + E_shr.length)
    (hu : u ∈ O_rem) :
    ∃ (C_o C_e Q_o Q_e C_eo Q_eo : List ℕ),
      O_rem.Perm (C_o ++ Q_o) ∧ E_shr.Perm (C_e ++ Q_e) ∧ E_orig.Perm (C_eo ++ Q_eo) ∧
      List.Forall₂ (· ≤ ·) C_e C_eo ∧ List.Forall₂ (· ≤ ·) Q_e Q_eo ∧
      u ∈ C_o ∧ C_o.length + C_e.length = f1 ∧ 1 ≤ C_o.length ∧ C_o.length ≤ O_rem.length / 2 ∧
      (f1 = O_rem.length / 2 + E_shr.length → Q_e = [] ∧ Q_eo = []) := by
  set m := O_rem.length / 2
  rcases list_perm_cons_of_mem hu with ⟨Or', hOp⟩
  set ke := min E_shr.length (f1 - 1)
  set ko := f1 - 1 - ke
  have hOlen : O_rem.length = 2 * m := by rcases hO_ev with ⟨r, hr⟩; omega
  have hOr_len : Or'.length = 2 * m - 1 := by
    have := hOp.length_eq; simp only [List.length_cons] at this; omega
  have hE_len : E_shr.length = E_orig.length := hE_le.length_eq
  refine ⟨u :: Or'.take ko, E_shr.take ke, Or'.drop ko, E_shr.drop ke, E_orig.take ke, E_orig.drop ke,
    ?_, (List.take_append_drop ke E_shr).symm ▸ List.Perm.refl _,
    (List.take_append_drop ke E_orig).symm ▸ List.Perm.refl _,
    forall₂_take hE_le ke, forall₂_drop hE_le ke, by simp, ?_, by simp, ?_, ?_⟩
  · exact hOp.trans (by rw [List.cons_append, List.take_append_drop])
  · simp only [List.length_cons, List.length_take]; omega
  · simp only [List.length_cons, List.length_take]; omega
  · intro heq
    have hke : ke = E_shr.length := by omega
    exact ⟨List.drop_eq_nil_iff.mpr (by omega), List.drop_eq_nil_iff.mpr (by omega)⟩

private lemma hasC2Leaves_caseA_split_E {f1 : ℕ} {O_rem E_orig E_shr : List ℕ} {a b : ℕ} {Er Er' : List ℕ}
    (hf1 : 2 ≤ f1) (hO_ev : Even O_rem.length) (hO_pos : 2 ≤ O_rem.length)
    (hEp : E_shr.Perm (a :: Er)) (hEop : E_orig.Perm (b :: Er'))
    (hab : a ≤ b) (hEr_le : List.Forall₂ (· ≤ ·) Er Er')
    (hf1_le : f1 ≤ O_rem.length / 2 + E_shr.length) :
    ∃ (C_o C_e Q_o Q_e C_eo Q_eo : List ℕ),
      O_rem.Perm (C_o ++ Q_o) ∧ E_shr.Perm (C_e ++ Q_e) ∧ E_orig.Perm (C_eo ++ Q_eo) ∧
      List.Forall₂ (· ≤ ·) C_e C_eo ∧ List.Forall₂ (· ≤ ·) Q_e Q_eo ∧
      a ∈ C_e ∧ b ∈ C_eo ∧ b - a ≤ C_eo.sum - C_e.sum ∧
      C_o.length + C_e.length = f1 ∧ 1 ≤ C_o.length ∧ C_o.length ≤ O_rem.length / 2 ∧
      (f1 = O_rem.length / 2 + E_shr.length → Q_e = [] ∧ Q_eo = []) := by
  set m := O_rem.length / 2
  have hOlen : O_rem.length = 2 * m := by rcases hO_ev with ⟨r, hr⟩; omega
  have hElen : E_shr.length = Er.length + 1 := by
    have := hEp.length_eq; simp only [List.length_cons] at this; exact this
  have hErlen : Er.length = Er'.length := hEr_le.length_eq
  set ke := min Er.length (f1 - 2)
  set ko := f1 - 1 - ke
  refine ⟨O_rem.take ko, a :: Er.take ke, O_rem.drop ko, Er.drop ke, b :: Er'.take ke, Er'.drop ke,
    (List.take_append_drop ko O_rem).symm ▸ List.Perm.refl _,
    hEp.trans (by rw [List.cons_append, List.take_append_drop]),
    hEop.trans (by rw [List.cons_append, List.take_append_drop]),
    List.Forall₂.cons hab (forall₂_take hEr_le ke), forall₂_drop hEr_le ke, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · have := forall₂_sum_le (forall₂_take hEr_le ke); simp only [List.sum_cons]; omega
  · simp only [List.length_cons, List.length_take]; omega
  · simp only [List.length_take]; omega
  · simp only [List.length_take]; omega
  · intro heq
    have hke : ke = Er.length := by omega
    exact ⟨List.drop_eq_nil_iff.mpr (by omega), List.drop_eq_nil_iff.mpr (by omega)⟩

/-- Helper: extract a paired element `(a, b)` matching a target `b ∈ B` from `List.Forall₂ (· ≤ ·) A B`. -/
private lemma forall₂_mem_right_split {A B : List ℕ} {b : ℕ}
    (hle : List.Forall₂ (· ≤ ·) A B) (hb : b ∈ B) :
    ∃ (a : ℕ) (Ar Br : List ℕ),
      a ≤ b ∧ A.Perm (a :: Ar) ∧ B.Perm (b :: Br) ∧ List.Forall₂ (· ≤ ·) Ar Br := by
  induction hle with
  | nil => simp at hb
  | @cons x y xs ys hxy hrest ih =>
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact ⟨x, xs, ys, hxy, List.Perm.refl _, List.Perm.refl _, hrest⟩
    · rcases ih hmem with ⟨a, ar, br, hab, hAp, hBp, hF⟩
      exact ⟨a, x :: ar, y :: br, hab,
        (hAp.cons x).trans (List.Perm.swap a x ar),
        (hBp.cons y).trans (List.Perm.swap b y br),
        List.Forall₂.cons hxy hF⟩

/-- Helper: finish `HasFaceAtGen d f v0` from `HasC2List (f1 + p1 + s) f1 p1 s bC_s bP_s bQ_s`
    with `bC_s ≤ bC`, `bP_s ≤ bP`, `bQ_s ≤ bQ`, `dP ≤ kp`, `dQ ≤ kq`, `dC + dP + dQ = kp + kq`,
    and `v0 ∈ bC ∨ v0 ∈ bP`. -/
private lemma hasC2List_inc_toFaceAtGen_v0 {d f p s k kp kq f1 p1 v0 : ℕ}
    {Cr bC_s bC bP_s bP bQ_s bQ : List ℕ}
    (hC_le : List.Forall₂ (· ≤ ·) bC_s bC) (hP_le : List.Forall₂ (· ≤ ·) bP_s bP)
    (hQ_le : List.Forall₂ (· ≤ ·) bQ_s bQ)
    (hperm : (v0 :: Cr).Perm (bC ++ bP ++ bQ))
    (hv0 : v0 ∈ bC ∨ v0 ∈ bP)
    (hdP : bP.sum - bP_s.sum ≤ kp) (hdQ : bQ.sum - bQ_s.sum ≤ kq)
    (hk_eq : kp + kq = k) (hf_eq : f1 + kp = f) (hp_eq : p1 + kq = p) (hd_eq : f + p + s = d)
    (hsum_d : (bC.sum - bC_s.sum) + (bP.sum - bP_s.sum) + (bQ.sum - bQ_s.sum) = k)
    (hC2 : HasC2List (f1 + p1 + s) f1 p1 s bC_s bP_s bQ_s) :
    HasFaceAtGen d f v0 (f ::ₘ p ::ₘ Multiset.replicate s 1)
      (v0 ::ₘ (Cr : Multiset ℕ))
      (Multiset.replicate ((d - k) / 2) 2 + Multiset.replicate k 1) := by
  have h1 := hasC2Leaves_inc_C_split hC_le rfl (kCp := kp - (bP.sum - bP_s.sum)) (by omega) hC2.toLeaves
  have h2 := h1.inc_P (bP.sum - bP_s.sum) hP_le rfl
  have h3 := h2.inc_Q hQ_le rfl
  have hd1 : f1 + p1 + s + (bC.sum - bC_s.sum) + (bP.sum - bP_s.sum) + (bQ.sum - bQ_s.sum) = d := by omega
  have hf1 : f1 + (kp - (bP.sum - bP_s.sum)) + (bP.sum - bP_s.sum) = f := by omega
  have hp1 : p1 + (bC.sum - bC_s.sum - (kp - (bP.sum - bP_s.sum))) + (bQ.sum - bQ_s.sum) = p := by omega
  have hr1 : 0 + (bC.sum - bC_s.sum) + (bP.sum - bP_s.sum) + (bQ.sum - bQ_s.sum) = k := by omega
  have hdiv : (f1 + p1 + s + (bC.sum - bC_s.sum) + (bP.sum - bP_s.sum) + (bQ.sum - bQ_s.sum) -
      (0 + (bC.sum - bC_s.sum) + (bP.sum - bP_s.sum) + (bQ.sum - bQ_s.sum))) / 2 = (d - k) / 2 := by
    congr 1; omega
  rcases hv0 with hvC | hvP
  · rcases list_perm_cons_of_mem hvC with ⟨bCr, hCp⟩
    have h4 := (h3.perm hCp (List.Perm.refl _) (List.Perm.refl _)).toFaceAtGen_C_p
    have hCr_m : ((bCr ++ bP ++ bQ : List ℕ) : Multiset ℕ) = (Cr : Multiset ℕ) := by
      have hp' : (v0 :: (bCr ++ bP ++ bQ)).Perm (v0 :: Cr) := by
        have : (bC ++ bP ++ bQ).Perm (v0 :: (bCr ++ bP ++ bQ)) := by
          simpa only [List.cons_append] using (hCp.append (List.Perm.refl bP)).append (List.Perm.refl bQ)
        exact this.symm.trans hperm.symm
      exact Multiset.coe_eq_coe.mpr ((List.perm_cons v0).mp hp')
    rw [hdiv, hf1, hp1, hr1, hCr_m] at h4
    exact hasFaceAtGen_cast hd1 h4
  · rcases list_perm_cons_of_mem hvP with ⟨bPr, hPp⟩
    have h4 := (h3.perm (List.Perm.refl _) hPp (List.Perm.refl _)).toFaceAtGen_P_p
    have hCr_m : ((bC ++ bPr ++ bQ : List ℕ) : Multiset ℕ) = (Cr : Multiset ℕ) := by
      have hp' : (v0 :: (bC ++ bPr ++ bQ)).Perm (v0 :: Cr) := by
        have h1' : (bC ++ (v0 :: bPr) ++ bQ).Perm (v0 :: (bC ++ bPr ++ bQ)) := by
          simp only [List.append_assoc, List.cons_append]; exact List.perm_middle
        have h2' : (bC ++ bP ++ bQ).Perm (bC ++ (v0 :: bPr) ++ bQ) :=
          ((List.Perm.refl bC).append hPp).append (List.Perm.refl bQ)
        exact (h2'.trans h1').symm.trans hperm.symm
      exact Multiset.coe_eq_coe.mpr ((List.perm_cons v0).mp hp')
    rw [hdiv, hf1, hp1, hr1, hCr_m] at h4
    exact hasFaceAtGen_cast hd1 h4

/-- Helper for `hasC2Leaves_all_le3_any_c_mod2` when `1 ≤ e`. -/
private lemma hasC2Leaves_all_le3_any_c_mod2_epos {d f p m e v0 : ℕ} {Cr : List ℕ}
    (hm1 : 1 ≤ m) (he1 : 1 ≤ e)
    (hL_perm_23 : (v0 :: Cr).Perm (List.replicate (2 * m + 1) 3 ++ List.replicate e 2))
    (h23 : ∀ x ∈ v0 :: Cr, x = 2 ∨ x = 3)
    (hd_eq : f + p + m = d) (hfp : f + p = 2 * (m + e + 1) + 3 * m + 1)
    (hfl : m + e + 1 < f) (hpl : m + e + 1 < p) (hmod2 : (f - (m + e + 1)) % 3 = 2) :
    HasFaceAtGen d f v0 (f ::ₘ p ::ₘ Multiset.replicate m 1)
      (v0 ::ₘ (Cr : Multiset ℕ))
      (Multiset.replicate ((d - 1) / 2) 2 + Multiset.replicate 1 1) := by
  set L := v0 :: Cr
  set Lc := m + e + 1
  set r := (f - Lc) / 3
  have hf_r : f = Lc + 3 * r + 2 := by omega
  have hp_r : p = Lc + 3 * (m - r) - 1 := by omega
  have hr_le : r ≤ m - 1 := by omega
  by_cases hv2_e1 : v0 = 2 ∧ e = 1
  · set C_s := List.replicate (m + 1) 3
    set P_s := 1 :: List.replicate r 3
    set P_o := 2 :: List.replicate r 3
    set Q_s := List.replicate (m - r) 3
    have hC2L : HasC2List ((f - 1) + p + m) (f - 1) p m C_s P_s Q_s :=
      hasC2_of_CPQ_wt (by intro h; have := congrArg List.length h; simp [C_s] at this)
        (fun x hx => by rw [(List.mem_replicate.mp hx).2]; omega)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h
          · omega
          · rw [(List.mem_replicate.mp h).2]; omega)
        (fun x hx => by rw [(List.mem_replicate.mp hx).2]; omega)
        (fun _ => ⟨1, by simp [P_s], ⟨0, by omega⟩⟩)
        (fun hne => by rcases List.exists_mem_of_ne_nil _ hne with ⟨x, hx⟩
                       exact ⟨x, hx, by rw [(List.mem_replicate.mp hx).2]; exact ⟨1, by omega⟩⟩)
        (by simp [C_s, P_s]; omega) (by simp [C_s, Q_s]; omega)
        (by simp [C_s, P_s, Q_s, decide_odd_3]; omega)
        (by simp [C_s, P_s, Q_s]; omega) (by simp [C_s, P_s, Q_s]; omega)
    have hperm : L.Perm (C_s ++ P_o ++ Q_s) := by
      refine hL_perm_23.trans ?_
      have he_eq : e = 1 := hv2_e1.2
      rw [he_eq]
      have h1 : (List.replicate (m + 1) 3 ++ (2 :: List.replicate r 3) ++ List.replicate (m - r) 3).Perm
          ((List.replicate (m + 1) 3 ++ List.replicate r 3 ++ List.replicate (m - r) 3) ++ [2]) := by
        simp only [List.append_assoc, List.cons_append]
        apply List.Perm.append_left
        rw [← List.append_assoc]
        exact List.perm_append_comm (l₁ := [2])
      refine List.Perm.trans ?_ h1.symm
      rw [List.replicate_one]; apply List.Perm.append_right
      rw [← List.replicate_add, ← List.replicate_add, show m + 1 + r + (m - r) = 2 * m + 1 by omega]
    exact hasC2List_inc_toFaceAtGen_v0 (kp := 1) (kq := 0) (forall₂_le_refl C_s)
      (List.Forall₂.cons (by omega) (forall₂_le_refl _)) (forall₂_le_refl Q_s)
      hperm (Or.inr (by simp [hv2_e1.1])) (by simp; omega) (by simp)
      (by omega) (by omega) (by omega) hd_eq (by simp [C_s, Q_s]; omega) hC2L
  · set C_s := List.replicate (m + 1) 3 ++ List.replicate (e - 1) 2
    set P_s := List.replicate (r + 1) 3
    set Q_s := 1 :: List.replicate (m - 1 - r) 3
    set Q_o := 2 :: List.replicate (m - 1 - r) 3
    have hv0_C : v0 ∈ C_s := by
      rcases h23 v0 (by simp [L]) with h2 | h3
      · have he2 : 2 ≤ e := by omega
        exact List.mem_append.mpr (Or.inr (List.mem_replicate.mpr ⟨by omega, h2⟩))
      · exact List.mem_append.mpr (Or.inl (List.mem_replicate.mpr ⟨by omega, h3⟩))
    have hC2L : HasC2List (f + (p - 1) + m) f (p - 1) m C_s P_s Q_s :=
      hasC2_of_CPQ_wt (by intro h; have := congrArg List.length h; simp [C_s] at this)
        (fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · rw [(List.mem_replicate.mp h).2]; omega
          · rw [(List.mem_replicate.mp h).2])
        (fun x hx => by rw [(List.mem_replicate.mp hx).2]; omega)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h
          · omega
          · rw [(List.mem_replicate.mp h).2]; omega)
        (fun hne => by rcases List.exists_mem_of_ne_nil _ hne with ⟨x, hx⟩
                       exact ⟨x, hx, by rw [(List.mem_replicate.mp hx).2]; exact ⟨1, by omega⟩⟩)
        (fun _ => ⟨1, by simp [Q_s], ⟨0, by omega⟩⟩)
        (by simp [C_s, P_s]; omega) (by simp [C_s, Q_s]; omega)
        (by simp [C_s, P_s, Q_s, List.filter_append, decide_odd_2, decide_odd_3]; omega)
        (by simp [C_s, P_s, Q_s]; omega) (by simp [C_s, P_s, Q_s]; omega)
    have hperm : L.Perm (C_s ++ P_s ++ Q_o) := by
      refine hL_perm_23.trans ?_
      have h1 : (List.replicate (m + 1) 3 ++ List.replicate (e - 1) 2 ++ List.replicate (r + 1) 3 ++
          (2 :: List.replicate (m - 1 - r) 3)).Perm
          ((List.replicate (m + 1) 3 ++ List.replicate (r + 1) 3 ++ List.replicate (m - 1 - r) 3) ++
            (2 :: List.replicate (e - 1) 2)) := by
        simp only [List.append_assoc]
        apply List.Perm.append_left
        have h2 : (List.replicate (e - 1) 2 ++ (List.replicate (r + 1) 3 ++ (2 :: List.replicate (m - 1 - r) 3))).Perm
            ((List.replicate (r + 1) 3 ++ (2 :: List.replicate (m - 1 - r) 3)) ++ List.replicate (e - 1) 2) :=
          List.perm_append_comm
        refine h2.trans ?_
        have h3 : (List.replicate (r + 1) 3 ++ (2 :: List.replicate (m - 1 - r) 3)).Perm
            (2 :: (List.replicate (r + 1) 3 ++ List.replicate (m - 1 - r) 3)) := List.perm_middle
        refine (h3.append_right _).trans ?_
        rw [List.cons_append, ← List.append_assoc]
        exact List.perm_middle.symm
      refine List.Perm.trans ?_ h1.symm
      have he_rep : List.replicate e 2 = 2 :: List.replicate (e - 1) 2 := by
        cases e with | zero => omega | succ n => rfl
      rw [he_rep]; apply List.Perm.append_right
      rw [← List.replicate_add, ← List.replicate_add, show m + 1 + (r + 1) + (m - 1 - r) = 2 * m + 1 by omega]
    exact hasC2List_inc_toFaceAtGen_v0 (kp := 0) (kq := 1) (forall₂_le_refl C_s) (forall₂_le_refl P_s)
      (List.Forall₂.cons (by omega) (forall₂_le_refl _))
      hperm (Or.inl hv0_C) (by simp) (by simp; omega)
      (by omega) (by omega) (by omega) hd_eq (by simp [C_s, P_s]; omega) hC2L

/-- Helper for `hasC2Leaves_all_le3_any_c_mod2` when `e = 0`. -/
private lemma hasC2Leaves_all_le3_any_c_mod2_e0 {d f p m v0 : ℕ} {Cr : List ℕ}
    (hm1 : 1 ≤ m)
    (hL_perm_23 : (v0 :: Cr).Perm (List.replicate (2 * m + 1) 3 ++ List.replicate 0 2))
    (hd_eq : f + p + m = d) (hfp : f + p = 2 * (m + 0 + 1) + 3 * m + 1)
    (hfl : m + 0 + 1 < f) (hpl : m + 0 + 1 < p) (hmod2 : (f - (m + 0 + 1)) % 3 = 2)
    (hnot_exc : ¬ (d = 9 ∧ f = 4 ∧ p = 4 ∧ m = 1 ∧ (1 : ℕ) = 1 ∧ ∀ x ∈ v0 :: Cr, x = 3)) :
    HasFaceAtGen d f v0 (f ::ₘ p ::ₘ Multiset.replicate m 1)
      (v0 ::ₘ (Cr : Multiset ℕ))
      (Multiset.replicate ((d - 1) / 2) 2 + Multiset.replicate 1 1) := by
  set L := v0 :: Cr
  set Lc := m + 0 + 1
  set r := (f - Lc) / 3
  have hf_r : f = Lc + 3 * r + 2 := by omega
  have hp_r : p = Lc + 3 * (m - r) - 1 := by omega
  have hr_le : r ≤ m - 1 := by omega
  have hall3 : ∀ x ∈ L, x = 3 := fun x hx => by
    have hm := hL_perm_23.mem_iff.mp hx
    rw [List.replicate_zero, List.append_nil] at hm
    exact (List.mem_replicate.mp hm).2
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1' : m = 1 := by omega
    apply hnot_exc
    refine ⟨by omega, by omega, by omega, by omega, rfl, hall3⟩
  have hv3 : v0 = 3 := hall3 v0 (by simp [L])
  by_cases hrm2 : r ≤ m - 2
  · set C_s := List.replicate m 3
    set P_s := List.replicate (r + 1) 3
    set Q_s := 2 :: List.replicate (m - 1 - r) 3
    set Q_o := 3 :: List.replicate (m - 1 - r) 3
    have hC2L : HasC2List (f + (p - 1) + m) f (p - 1) m C_s P_s Q_s :=
      hasC2_of_CPQ_wt (by intro h; have := congrArg List.length h; simp [C_s] at this; omega)
        (fun x hx => by rw [(List.mem_replicate.mp hx).2]; omega)
        (fun x hx => by rw [(List.mem_replicate.mp hx).2]; omega)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h
          · omega
          · rw [(List.mem_replicate.mp h).2]; omega)
        (fun hne => by rcases List.exists_mem_of_ne_nil _ hne with ⟨x, hx⟩
                       exact ⟨x, hx, by rw [(List.mem_replicate.mp hx).2]; exact ⟨1, by omega⟩⟩)
        (fun _ => ⟨3, List.mem_cons_of_mem _ (List.mem_replicate.mpr ⟨by omega, rfl⟩), ⟨1, by omega⟩⟩)
        (by simp [C_s, P_s]; omega) (by simp [C_s, Q_s]; omega)
        (by simp [C_s, P_s, Q_s, decide_odd_2, decide_odd_3]; omega)
        (by simp [C_s, P_s, Q_s]; omega) (by simp [C_s, P_s, Q_s]; omega)
    have hperm : L.Perm (C_s ++ P_s ++ Q_o) := by
      refine hL_perm_23.trans ?_
      rw [List.replicate_zero, List.append_nil]
      have : C_s ++ P_s ++ Q_o = List.replicate (2 * m + 1) 3 := by
        have hQ : Q_o = List.replicate (m - r) 3 := by
          rw [show m - r = (m - 1 - r) + 1 by omega, List.replicate_succ]
        rw [hQ]; simp only [C_s, P_s, ← List.replicate_add]; congr 1; omega
      rw [this]
    exact hasC2List_inc_toFaceAtGen_v0 (kp := 0) (kq := 1) (forall₂_le_refl C_s) (forall₂_le_refl P_s)
      (List.Forall₂.cons (by omega) (forall₂_le_refl _))
      hperm (Or.inl (List.mem_replicate.mpr ⟨by omega, hv3⟩)) (by simp) (by simp; omega)
      (by omega) (by omega) (by omega) hd_eq (by simp [C_s, P_s]; omega) hC2L
  · set C_s := List.replicate m 3
    set P_s := 2 :: List.replicate (m - 1) 3
    set P_o := 3 :: List.replicate (m - 1) 3
    set Q_s := [3]
    have hC2L : HasC2List ((f - 1) + p + m) (f - 1) p m C_s P_s Q_s :=
      hasC2_of_CPQ_wt (by intro h; have := congrArg List.length h; simp [C_s] at this; omega)
        (fun x hx => by rw [(List.mem_replicate.mp hx).2]; omega)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h
          · omega
          · rw [(List.mem_replicate.mp h).2]; omega)
        (fun x hx => by simp [Q_s] at hx; omega)
        (fun _ => ⟨3, List.mem_cons_of_mem _ (List.mem_replicate.mpr ⟨by omega, rfl⟩), ⟨1, by omega⟩⟩)
        (fun _ => ⟨3, by simp [Q_s], ⟨1, by omega⟩⟩)
        (by simp [C_s, P_s]; omega) (by simp [C_s, Q_s]; omega)
        (by simp [C_s, P_s, Q_s, decide_odd_2, decide_odd_3]; omega)
        (by simp [C_s, P_s, Q_s]; omega) (by simp [C_s, P_s, Q_s]; omega)
    have hperm : L.Perm (C_s ++ P_o ++ Q_s) := by
      refine hL_perm_23.trans ?_
      rw [List.replicate_zero, List.append_nil]
      have : C_s ++ P_o ++ Q_s = List.replicate (2 * m + 1) 3 := by
        have hP : P_o = List.replicate m 3 := by
          rw [show m = (m - 1) + 1 by omega, List.replicate_succ]
        rw [hP, show Q_s = List.replicate 1 3 from rfl, ← List.replicate_add, ← List.replicate_add]
        congr 1; omega
      rw [this]
    exact hasC2List_inc_toFaceAtGen_v0 (kp := 1) (kq := 0) (forall₂_le_refl C_s)
      (List.Forall₂.cons (by omega) (forall₂_le_refl _)) (forall₂_le_refl Q_s)
      hperm (Or.inl (List.mem_replicate.mpr ⟨by omega, hv3⟩)) (by simp; omega) (by simp)
      (by omega) (by omega) (by omega) hd_eq (by simp [C_s, Q_s]; omega) hC2L

/-- Helper for `all ≤ 3` in `any_c` when `k = 1`, `Lc < f`, `Lc < p`, and `(f - Lc) % 3 = 2`. -/
private lemma hasC2Leaves_all_le3_any_c_mod2 {d f p m e v0 : ℕ} {Cr : List ℕ}
    (hm1 : 1 ≤ m) (hL_perm_23 : (v0 :: Cr).Perm (List.replicate (2 * m + 1) 3 ++ List.replicate e 2))
    (h23 : ∀ x ∈ v0 :: Cr, x = 2 ∨ x = 3)
    (hd_eq : f + p + m = d) (hfp : f + p = 2 * (m + e + 1) + 3 * m + 1)
    (hfl : m + e + 1 < f) (hpl : m + e + 1 < p) (hmod2 : (f - (m + e + 1)) % 3 = 2)
    (hnot_exc : ¬ (d = 9 ∧ f = 4 ∧ p = 4 ∧ m = 1 ∧ (1 : ℕ) = 1 ∧ ∀ x ∈ v0 :: Cr, x = 3)) :
    HasFaceAtGen d f v0 (f ::ₘ p ::ₘ Multiset.replicate m 1)
      (v0 ::ₘ (Cr : Multiset ℕ))
      (Multiset.replicate ((d - 1) / 2) 2 + Multiset.replicate 1 1) := by
  by_cases he1 : 1 ≤ e
  · exact hasC2Leaves_all_le3_any_c_mod2_epos hm1 he1 hL_perm_23 h23 hd_eq hfp hfl hpl hmod2
  · have he0 : e = 0 := by omega
    subst he0
    exact hasC2Leaves_all_le3_any_c_mod2_e0 hm1 hL_perm_23 hd_eq hfp hfl hpl hmod2 hnot_exc

/-- Helper for Case B of `hasC2Leaves_ogtk_all_le3_any_c` (`Lc < f ∧ Lc < p`). -/
private lemma hasC2Leaves_ogtk_all_le3_any_c_caseB {d f p s k m e o v0 : ℕ} {Cr : List ℕ}
    (hk1 : 1 ≤ k) (hm1 : 1 ≤ m) (ho_eq : o = 2 * m + k) (hs_eq : s = m)
    (hL_perm_23 : (v0 :: Cr).Perm (List.replicate o 3 ++ List.replicate e 2))
    (h23 : ∀ x ∈ v0 :: Cr, x = 2 ∨ x = 3)
    (hd_eq : f + p + s = d) (hfp : f + p = 2 * (m + e + k) + 3 * m + k)
    (hfl : m + e + k < f) (hpl : m + e + k < p)
    (hnot_exc : ¬ (d = 9 ∧ f = 4 ∧ p = 4 ∧ s = 1 ∧ k = 1 ∧ ∀ x ∈ v0 :: Cr, x = 3)) :
    HasFaceAtGen d f v0 (f ::ₘ p ::ₘ Multiset.replicate s 1)
      (v0 ::ₘ (Cr : Multiset ℕ))
      (Multiset.replicate ((d - k) / 2) 2 + Multiset.replicate k 1) := by
  set L := v0 :: Cr
  set Lc := m + e + k
  by_cases hmod0 : ∃ kp ≤ k, Lc ≤ f - kp ∧ Lc ≤ p - (k - kp) ∧ (f - kp - Lc) % 3 = 0
  · rcases hmod0 with ⟨kp, hkp, hfl', hpl', hmod'⟩
    set f1 := f - kp; set p1 := p - (k - kp); set ep := (f1 - Lc) / 3
    set C_s := List.replicate m 3 ++ List.replicate (e + k) 2
    set C_o := List.replicate m 3 ++ List.replicate k 3 ++ List.replicate e 2
    set P_s := List.replicate ep 3
    set Q_s := List.replicate (m - ep) 3
    have hCle : List.Forall₂ (· ≤ ·) C_s C_o := by
      have h1 : List.replicate (e + k) 2 = List.replicate k 2 ++ List.replicate e 2 := by
        rw [Nat.add_comm, List.replicate_add]
      rw [show C_s = List.replicate m 3 ++ List.replicate k 2 ++ List.replicate e 2 by
        simp only [C_s, h1, List.append_assoc]]
      exact forall₂_append (forall₂_append (forall₂_le_refl _) (forall₂_replicate (by omega))) (forall₂_le_refl _)
    have hperm : L.Perm (C_o ++ P_s ++ Q_s) := by
      refine hL_perm_23.trans ?_
      have h1 : (List.replicate m 3 ++ List.replicate k 3 ++ List.replicate e 2 ++
          List.replicate ep 3 ++ List.replicate (m - ep) 3).Perm
          ((List.replicate m 3 ++ List.replicate k 3 ++ List.replicate ep 3 ++ List.replicate (m - ep) 3) ++
            List.replicate e 2) := by
        simp only [List.append_assoc]
        apply List.Perm.append_left; apply List.Perm.append_left
        rw [← List.append_assoc (List.replicate ep 3)]
        exact List.perm_append_comm
      refine List.Perm.trans ?_ h1.symm
      apply List.Perm.append_right
      rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add,
        show m + k + ep + (m - ep) = o by omega]
    have hv0_C : v0 ∈ C_o := by
      rcases h23 v0 (by simp [L]) with h2 | h3
      · have he1 : 1 ≤ e := by
          have hm := hL_perm_23.mem_iff.mp (by simp [L] : v0 ∈ L)
          rcases List.mem_append.mp hm with h | h
          · rw [(List.mem_replicate.mp h).2] at h2; omega
          · exact Nat.pos_of_ne_zero (List.mem_replicate.mp h).1
        exact List.mem_append.mpr (Or.inr (List.mem_replicate.mpr ⟨by omega, h2⟩))
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_replicate.mpr ⟨by omega, h3⟩))))
    have hC2L : HasC2List (f1 + p1 + s) f1 p1 s C_s P_s Q_s :=
      hasC2_of_CPQ_wt (by intro h; have := congrArg List.length h; simp [C_s] at this; omega)
        (fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · rw [(List.mem_replicate.mp h).2]; omega
          · rw [(List.mem_replicate.mp h).2])
        (fun x hx => by rw [(List.mem_replicate.mp hx).2]; omega)
        (fun x hx => by rw [(List.mem_replicate.mp hx).2]; omega)
        (fun hne => by rcases List.exists_mem_of_ne_nil _ hne with ⟨x, hx⟩
                       exact ⟨x, hx, by rw [(List.mem_replicate.mp hx).2]; exact ⟨1, by omega⟩⟩)
        (fun hne => by rcases List.exists_mem_of_ne_nil _ hne with ⟨x, hx⟩
                       exact ⟨x, hx, by rw [(List.mem_replicate.mp hx).2]; exact ⟨1, by omega⟩⟩)
        (by simp [C_s, P_s]; omega) (by simp [C_s, Q_s]; omega)
        (by simp [C_s, P_s, Q_s, List.filter_append, decide_odd_2, decide_odd_3]; omega)
        (by simp [C_s, P_s, Q_s]; omega) (by simp [C_s, P_s, Q_s]; omega)
    exact hasC2List_inc_toFaceAtGen_v0 (kp := kp) (kq := k - kp) hCle (forall₂_le_refl P_s) (forall₂_le_refl Q_s)
      hperm (Or.inl hv0_C) (by simp) (by simp) (by omega) (by omega) (by omega) hd_eq
      (by simp [C_s, C_o]; omega) hC2L
  · have hk1_eq : k = 1 := by
      by_contra hne
      have hk2 : 2 ≤ k := by omega
      by_cases hf2' : Lc + 2 ≤ f
      · by_cases hpk : Lc + k ≤ p
        · by_cases hm0 : (f - Lc) % 3 = 0
          · exact hmod0 ⟨0, by omega, by omega, by omega, by omega⟩
          · by_cases hm1' : (f - 1 - Lc) % 3 = 0
            · exact hmod0 ⟨1, by omega, by omega, by omega, by omega⟩
            · exact hmod0 ⟨2, by omega, by omega, by omega, by omega⟩
        · exact hmod0 ⟨k - (p - Lc), by omega, by omega, by omega, by omega⟩
      · exact hmod0 ⟨1, by omega, by omega, by omega, by omega⟩
    subst hk1_eq; subst hs_eq
    have hmod2 : (f - Lc) % 3 = 2 := by
      by_cases hm0 : (f - Lc) % 3 = 0
      · exact (hmod0 ⟨0, by omega, by omega, by omega, by omega⟩).elim
      · by_cases hm1' : (f - Lc) % 3 = 1
        · exact (hmod0 ⟨1, by omega, by omega, by omega, by omega⟩).elim
        · omega
    exact hasC2Leaves_all_le3_any_c_mod2 hm1 (by rwa [ho_eq] at hL_perm_23) h23 hd_eq
      (by omega) (by omega) (by omega) hmod2 hnot_exc

/-- Helper: `all ≤ 3` (`2`s and `3`s) for `o > k` in `any_c`,
    with ONLY `(9, 4, 4, 1, 1, [3, 3, 3])` excluded! -/
private lemma hasC2Leaves_ogtk_all_le3_any_c {d f p s k v0 : ℕ} {Cr : List ℕ}
    (hf2 : 2 ≤ f) (hp2 : 2 ≤ p) (hk1 : 1 ≤ k)
    (hv0 : 2 ≤ v0) (hCr : ∀ x ∈ Cr, 2 ≤ x)
    (hle3 : ∀ x ∈ v0 :: Cr, x ≤ 3)
    (hd_eq : f + p + s = d) (hsum : (v0 :: Cr).sum = d)
    (hcard : 2 * ((v0 :: Cr).length + s) + k = d)
    (hk_lt : k < ((v0 :: Cr).filter (fun x => decide (Odd x))).length)
    (hnot_exc : ¬ (d = 9 ∧ f = 4 ∧ p = 4 ∧ s = 1 ∧ k = 1 ∧ ∀ x ∈ v0 :: Cr, x = 3)) :
    HasFaceAtGen d f v0 (f ::ₘ p ::ₘ Multiset.replicate s 1)
      (v0 ::ₘ (Cr : Multiset ℕ))
      (Multiset.replicate ((d - k) / 2) 2 + Multiset.replicate k 1) := by
  set L := v0 :: Cr
  have h23 : ∀ x ∈ L, x = 2 ∨ x = 3 := fun x hx => by
    have hlo : 2 ≤ x := by rcases List.mem_cons.mp hx with rfl | h; exact hv0; exact hCr x h
    have hhi := hle3 x hx; omega
  set o := L.count 3
  set e := L.count 2
  have hL_perm_23 : L.Perm (List.replicate o 3 ++ List.replicate e 2) := by
    have h1 := list_perm_partition_odd_even L
    have ho_eq : L.filter (fun x => decide (Odd x)) = List.replicate o 3 := by
      have hlen : (L.filter (fun x => decide (Odd x))).length = o := by
        simp only [o, List.count_eq_length_filter]
        congr 1; apply List.filter_congr; intro x hx
        rcases h23 x hx with rfl | rfl <;> decide
      exact List.eq_replicate_iff.mpr ⟨hlen, fun x hx => by
        have hm := List.mem_filter.mp hx
        rcases h23 x hm.1 with rfl | rfl
        · simp [decide_odd_2] at hm
        · rfl⟩
    have he_eq : L.filter (fun x => decide (Even x)) = List.replicate e 2 := by
      have hlen : (L.filter (fun x => decide (Even x))).length = e := by
        simp only [e, List.count_eq_length_filter]
        congr 1; apply List.filter_congr; intro x hx
        rcases h23 x hx with rfl | rfl <;> decide
      exact List.eq_replicate_iff.mpr ⟨hlen, fun x hx => by
        have hm := List.mem_filter.mp hx
        rcases h23 x hm.1 with rfl | rfl
        · rfl
        · simp [decide_even_3] at hm⟩
    rwa [ho_eq, he_eq] at h1
  have hL_len : L.length = o + e := by
    have := hL_perm_23.length_eq; simp at this; exact this
  have hL_sum : L.sum = 3 * o + 2 * e := by
    have := hL_perm_23.sum_eq; simp at this; omega
  have ho_eq_flt : (L.filter (fun x => decide (Odd x))).length = o := by
    simp only [o, List.count_eq_length_filter]
    congr 1; apply List.filter_congr; intro x hx; rcases h23 x hx with rfl | rfl <;> decide
  set m := (o - k) / 2
  have ho_eq : o = 2 * m + k := by omega
  have hs_eq : s = m := by omega
  have hm1 : 1 ≤ m := by omega
  set Lc := m + e + k
  by_cases hfl : f ≤ Lc
  · -- Case A (`kp = 0, kq = k`, `bP = []`):
    set O_rem := List.replicate (2 * m) 3
    set E_orig := List.replicate k 3 ++ List.replicate e 2
    set E_shr := List.replicate k 2 ++ List.replicate e 2
    have hE_le : List.Forall₂ (· ≤ ·) E_shr E_orig :=
      forall₂_append (forall₂_replicate (by omega)) (forall₂_le_refl _)
    have hOE_p : (O_rem ++ E_orig).Perm L := by
      refine List.Perm.trans ?_ hL_perm_23.symm
      rw [show O_rem ++ E_orig = (List.replicate (2 * m) 3 ++ List.replicate k 3) ++ List.replicate e 2 from
        (List.append_assoc _ _ _).symm, ← List.replicate_add, show 2 * m + k = o by omega]
    have hO_odd : ∀ x ∈ O_rem, Odd x ∧ 3 ≤ x := fun x hx => by
      rw [(List.mem_replicate.mp hx).2]; exact ⟨⟨1, by omega⟩, by omega⟩
    have hE_ev : ∀ x ∈ E_shr, Even x ∧ 2 ≤ x := fun x hx => by
      rcases List.mem_append.mp hx with h | h <;> rw [(List.mem_replicate.mp h).2] <;>
        exact ⟨⟨1, by omega⟩, by omega⟩
    have hsplit : ∃ Co Ce Qo Qe Ceo Qeo : List ℕ,
        O_rem.Perm (Co ++ Qo) ∧ E_shr.Perm (Ce ++ Qe) ∧ E_orig.Perm (Ceo ++ Qeo) ∧
        List.Forall₂ (· ≤ ·) Ce Ceo ∧ List.Forall₂ (· ≤ ·) Qe Qeo ∧
        v0 ∈ Co ++ Ceo ∧ Co.length + Ce.length = f ∧ 1 ≤ Co.length ∧ Co.length ≤ O_rem.length / 2 := by
      rcases h23 v0 (by simp [L]) with hv2 | hv3
      · have hv_in_E : v0 ∈ E_orig := by
          have he1 : 1 ≤ e := List.count_pos_iff.mpr (hv2 ▸ by simp [L])
          exact List.mem_append.mpr (Or.inr (List.mem_replicate.mpr ⟨by omega, hv2⟩))
        rcases forall₂_mem_right_split hE_le hv_in_E with ⟨a, Er, Er', hab, hEp, hEop, hEr_le⟩
        rcases hasC2Leaves_caseA_split_E (O_rem := O_rem) hf2 (by simp [O_rem]) (by simp [O_rem]; omega)
          hEp hEop hab hEr_le (by simp [O_rem, E_shr]; omega) with
          ⟨Co, Ce, Qo, Qe, Ceo, Qeo, hOp, hEp', hEop', hCe_le, hQe_le, _, hbC, _, hlen, hCo1, hCom, _⟩
        exact ⟨Co, Ce, Qo, Qe, Ceo, Qeo, hOp, hEp', hEop', hCe_le, hQe_le,
          List.mem_append.mpr (Or.inr hbC), hlen, hCo1, hCom⟩
      · have hv_in_O : v0 ∈ O_rem := List.mem_replicate.mpr ⟨by omega, hv3⟩
        rcases hasC2Leaves_caseA_split_O hf2 (by simp [O_rem]) (by simp [O_rem]; omega)
          hE_le (by simp [O_rem, E_shr]; omega) hv_in_O with
          ⟨Co, Ce, Qo, Qe, Ceo, Qeo, hOp, hEp', hEop', hCe_le, hQe_le, hvO, hlen, hCo1, hCom, _⟩
        exact ⟨Co, Ce, Qo, Qe, Ceo, Qeo, hOp, hEp', hEop', hCe_le, hQe_le,
          List.mem_append.mpr (Or.inl hvO), hlen, hCo1, hCom⟩
    rcases hsplit with ⟨Co, Ce, Qo, Qe, Ceo, Qeo, hOp, hEp', hEop', hCe_le, hQe_le, hvC, hlen, hCo1, hCom⟩
    rcases hasC2Leaves_ogtk_caseA_build (p1 := p - k) (s := s) hf2 hO_odd (by simp [O_rem]) hE_ev hOp hEp' hEop'
      hlen hCo1 hCom (by simp [O_rem, E_shr]; omega) (by simp [O_rem, E_shr]; omega) with ⟨hperm, hC2L⟩
    have hsum_d : ((Co ++ Ceo).sum - (Co ++ Ce).sum) + ((Qo ++ Qeo).sum - (Qo ++ Qe).sum) = k := by
      have h1 := hEp'.sum_eq; have h2 := hEop'.sum_eq
      have h3 := forall₂_sum_le hCe_le; have h4 := forall₂_sum_le hQe_le
      simp only [List.sum_append, E_shr, E_orig, List.sum_replicate, smul_eq_mul] at h1 h2 ⊢; omega
    exact hasC2List_inc_toFaceAtGen_v0 (kp := 0) (kq := k) (forall₂_append (forall₂_le_refl _) hCe_le) List.Forall₂.nil
      (forall₂_append (forall₂_le_refl _) hQe_le) (hOE_p.symm.trans (by simpa using hperm)) (Or.inl hvC)
      (by simp) (by omega) (by omega) (by omega) (by omega) hd_eq (by simpa using hsum_d) hC2L
  · by_cases hpl : p ≤ Lc
    · -- Case A' (`kp = k, kq = 0`, `bQ = []`):
      set O_rem := List.replicate (2 * m) 3
      set E_orig := List.replicate k 3 ++ List.replicate e 2
      set E_shr := List.replicate k 2 ++ List.replicate e 2
      have hE_le : List.Forall₂ (· ≤ ·) E_shr E_orig :=
        forall₂_append (forall₂_replicate (by omega)) (forall₂_le_refl _)
      have hOE_p : (O_rem ++ E_orig).Perm L := by
        refine List.Perm.trans ?_ hL_perm_23.symm
        rw [show O_rem ++ E_orig = (List.replicate (2 * m) 3 ++ List.replicate k 3) ++ List.replicate e 2 from
          (List.append_assoc _ _ _).symm, ← List.replicate_add, show 2 * m + k = o by omega]
      have hO_odd : ∀ x ∈ O_rem, Odd x ∧ 3 ≤ x := fun x hx => by
        rw [(List.mem_replicate.mp hx).2]; exact ⟨⟨1, by omega⟩, by omega⟩
      have hE_ev : ∀ x ∈ E_shr, Even x ∧ 2 ≤ x := fun x hx => by
        rcases List.mem_append.mp hx with h | h <;> rw [(List.mem_replicate.mp h).2] <;>
          exact ⟨⟨1, by omega⟩, by omega⟩
      have hsplit : ∃ Co Ce Qo Qe Ceo Qeo : List ℕ,
          O_rem.Perm (Co ++ Qo) ∧ E_shr.Perm (Ce ++ Qe) ∧ E_orig.Perm (Ceo ++ Qeo) ∧
          List.Forall₂ (· ≤ ·) Ce Ceo ∧ List.Forall₂ (· ≤ ·) Qe Qeo ∧
          v0 ∈ Co ++ Ceo ∧ Co.length + Ce.length = p ∧ 1 ≤ Co.length ∧ Co.length ≤ O_rem.length / 2 := by
        rcases h23 v0 (by simp [L]) with hv2 | hv3
        · have hv_in_E : v0 ∈ E_orig := by
            have he1 : 1 ≤ e := List.count_pos_iff.mpr (hv2 ▸ by simp [L])
            exact List.mem_append.mpr (Or.inr (List.mem_replicate.mpr ⟨by omega, hv2⟩))
          rcases forall₂_mem_right_split hE_le hv_in_E with ⟨a, Er, Er', hab, hEp, hEop, hEr_le⟩
          rcases hasC2Leaves_caseA_split_E (O_rem := O_rem) hp2 (by simp [O_rem]) (by simp [O_rem]; omega)
            hEp hEop hab hEr_le (by simp [O_rem, E_shr]; omega) with
            ⟨Co, Ce, Qo, Qe, Ceo, Qeo, hOp, hEp', hEop', hCe_le, hQe_le, _, hbC, _, hlen, hCo1, hCom, _⟩
          exact ⟨Co, Ce, Qo, Qe, Ceo, Qeo, hOp, hEp', hEop', hCe_le, hQe_le,
            List.mem_append.mpr (Or.inr hbC), hlen, hCo1, hCom⟩
        · have hv_in_O : v0 ∈ O_rem := List.mem_replicate.mpr ⟨by omega, hv3⟩
          rcases hasC2Leaves_caseA_split_O hp2 (by simp [O_rem]) (by simp [O_rem]; omega)
            hE_le (by simp [O_rem, E_shr]; omega) hv_in_O with
            ⟨Co, Ce, Qo, Qe, Ceo, Qeo, hOp, hEp', hEop', hCe_le, hQe_le, hvO, hlen, hCo1, hCom, _⟩
          exact ⟨Co, Ce, Qo, Qe, Ceo, Qeo, hOp, hEp', hEop', hCe_le, hQe_le,
            List.mem_append.mpr (Or.inl hvO), hlen, hCo1, hCom⟩
      rcases hsplit with ⟨Co, Ce, Qo, Qe, Ceo, Qeo, hOp, hEp', hEop', hCe_le, hQe_le, hvC, hlen, hCo1, hCom⟩
      rcases hasC2Leaves_ogtk_caseA_build (p1 := f - k) (s := s) hp2 hO_odd (by simp [O_rem]) hE_ev hOp hEp' hEop'
        hlen hCo1 hCom (by simp [O_rem, E_shr]; omega) (by simp [O_rem, E_shr]; omega) with ⟨hperm, hC2L⟩
      have hC2L' : HasC2List ((f - k) + p + s) (f - k) p s (Co ++ Ce) (Qo ++ Qe) [] := by
        have hsw := hC2L.swap_pq
        rwa [show p + (f - k) + s = (f - k) + p + s by omega] at hsw
      have hsum_d : ((Co ++ Ceo).sum - (Co ++ Ce).sum) + ((Qo ++ Qeo).sum - (Qo ++ Qe).sum) = k := by
        have h1 := hEp'.sum_eq; have h2 := hEop'.sum_eq
        have h3 := forall₂_sum_le hCe_le; have h4 := forall₂_sum_le hQe_le
        simp only [List.sum_append, E_shr, E_orig, List.sum_replicate, smul_eq_mul] at h1 h2 ⊢; omega
      exact hasC2List_inc_toFaceAtGen_v0 (kp := k) (kq := 0) (forall₂_append (forall₂_le_refl _) hCe_le)
        (forall₂_append (forall₂_le_refl _) hQe_le) List.Forall₂.nil
        (hOE_p.symm.trans (by simpa using hperm)) (Or.inl hvC) (by omega) (by simp)
        (by omega) (by omega) (by omega) hd_eq (by simpa using hsum_d) hC2L'
    · exact hasC2Leaves_ogtk_all_le3_any_c_caseB hk1 hm1 ho_eq hs_eq hL_perm_23 h23 hd_eq
        (by omega) (by omega) (by omega) hnot_exc

/-- Helper: mirror of `hasC2Leaves_olek_lt_len_any_c` for `p < (v0 :: Cr).length` (`kp = k, kq = 0`). -/
private lemma hasC2Leaves_olek_p_lt_len_any_c {d f p s k v0 : ℕ} {Cr : List ℕ}
    (_hf2 : 2 ≤ f) (hp2 : 2 ≤ p) (hk1 : 1 ≤ k)
    (hv0 : 2 ≤ v0) (hCr : ∀ x ∈ Cr, 2 ≤ x)
    (hd_eq : f + p + s = d) (hsum : (v0 :: Cr).sum = d)
    (hcard : 2 * ((v0 :: Cr).length + s) + k = d)
    (hplt : p < (v0 :: Cr).length)
    (ho : ((v0 :: Cr).filter (fun x => decide (Odd x))).length ≤ k) :
    HasFaceAtGen d f v0 (f ::ₘ p ::ₘ Multiset.replicate s 1)
      (v0 ::ₘ (Cr : Multiset ℕ))
      (Multiset.replicate ((d - k) / 2) 2 + Multiset.replicate k 1) := by
  have hL2 : ∀ x ∈ v0 :: Cr, 2 ≤ x := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | h; exact hv0; exact hCr x h
  rcases list_shrink_to_all_even (s := s) hL2 (by omega) ho with ⟨L_ev, hEv_le, hEv_ev, hEv_diff, hEv_len⟩
  have hEv_sum : L_ev.sum = 2 * (v0 :: Cr).length + 2 * s := by
    have := forall₂_sum_le hEv_le; omega
  cases L_ev with
  | nil => simp at hEv_len
  | cons a0 as0 =>
    cases hEv_le with
    | cons ha0 has0 =>
      have ha0_ev := hEv_ev a0 (by simp)
      have has0_ev : ∀ x ∈ as0, Even x ∧ 2 ≤ x := fun x hx => hEv_ev x (by simp [hx])
      have hflt_ev : ∀ (L : List ℕ), (∀ x ∈ L, Even x ∧ 2 ≤ x) →
          (L.filter (fun x => decide (Odd x))).length = 0 := by
        intro L hL
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx; simp only [decide_eq_true_eq, Nat.not_odd_iff_even]; exact (hL x hx).1
      have hpair : ∃ (bC_s bC bP_s bP : List ℕ),
          (v0 :: Cr).Perm (bC ++ bP) ∧ v0 ∈ bC ∧
          List.Forall₂ (· ≤ ·) bC_s bC ∧ List.Forall₂ (· ≤ ·) bP_s bP ∧
          bC_s.length = p ∧ (∀ x ∈ bC_s, 2 ≤ x) ∧
          (bC_s.filter (fun x => decide (Odd x))).length = 1 ∧
          (∀ x ∈ bP_s, 1 ≤ x) ∧
          (bP_s.filter (fun x => decide (Odd x))).length = 1 ∧
          bC_s.sum + bP_s.sum = 2 * (v0 :: Cr).length + 2 * s := by
        by_cases ha0_lt : a0 < v0
        · cases as0 with
          | nil => simp only [List.length_cons, List.length_nil] at hEv_len hplt; omega
          | cons y_s as_r =>
            cases has0 with
            | cons hy has_r =>
              rename_i y Cr_r
              have hy_ev := has0_ev y_s (by simp)
              have hasr_ev : ∀ x ∈ as_r, Even x ∧ 2 ≤ x := fun x hx => has0_ev x (by simp [hx])
              refine ⟨(a0 + 1) :: as_r.take (p - 1), v0 :: Cr_r.take (p - 1),
                (y_s - 1) :: as_r.drop (p - 1), y :: Cr_r.drop (p - 1), ?_, by simp,
                List.Forall₂.cons (by omega) (forall₂_take has_r (p - 1)),
                List.Forall₂.cons (by omega) (forall₂_drop has_r (p - 1)),
                ?_, ?_, ?_, ?_, ?_, ?_⟩
              · have h1 : (Cr_r.take (p - 1) ++ (y :: Cr_r.drop (p - 1))).Perm (y :: Cr_r) :=
                  List.perm_middle.trans (by rw [List.take_append_drop])
                have h2 : (v0 :: Cr_r.take (p - 1)) ++ (y :: Cr_r.drop (p - 1)) =
                    v0 :: (Cr_r.take (p - 1) ++ (y :: Cr_r.drop (p - 1))) := rfl
                rw [h2]; exact (h1.cons v0).symm
              · simp only [List.length_cons, List.length_take]
                simp only [List.length_cons] at hEv_len hplt; omega
              · intro x hx; rcases List.mem_cons.mp hx with rfl | h
                · omega
                · exact (hasr_ev x (List.mem_of_mem_take h)).2
              · have ho1 : decide (Odd (a0 + 1)) = true := by
                  simp only [decide_eq_true_eq]; rcases ha0_ev.1 with ⟨m, hm⟩; exact ⟨m, by omega⟩
                have h0 := hflt_ev (as_r.take (p - 1)) (fun x hx => hasr_ev x (List.mem_of_mem_take hx))
                simp only [List.filter_cons, ho1, ↓reduceIte, List.length_cons, h0]
              · intro x hx; rcases List.mem_cons.mp hx with rfl | h
                · omega
                · have := (hasr_ev x (List.mem_of_mem_drop h)).2; omega
              · have ho1 : decide (Odd (y_s - 1)) = true := by
                  simp only [decide_eq_true_eq]; rcases hy_ev.1 with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
                have h0 := hflt_ev (as_r.drop (p - 1)) (fun x hx => hasr_ev x (List.mem_of_mem_drop hx))
                simp only [List.filter_cons, ho1, ↓reduceIte, List.length_cons, h0]
              · have htd := congrArg List.sum (List.take_append_drop (p - 1) as_r)
                rw [List.sum_append] at htd
                simp only [List.sum_cons] at hEv_sum ⊢; omega
        · have has_lt : as0.sum < Cr.sum := by simp only [List.sum_cons] at hEv_diff; omega
          rcases forall₂_exists_lt_split has0 has_lt with ⟨u_s, u, as1, Cr1, hu_lt, has1_p, hCr1_p, has1_le⟩
          have hu_ev : Even u_s ∧ 2 ≤ u_s := has0_ev u_s (has1_p.mem_iff.mpr (by simp))
          cases as1 with
          | nil =>
            have hlen1 := has1_p.length_eq
            simp only [List.length_cons, List.length_nil] at hlen1 hEv_len hplt; omega
          | cons y_s as2 =>
            cases has1_le with
            | cons hy has2_le =>
              rename_i y Cr2
              have hy_ev : Even y_s ∧ 2 ≤ y_s := has0_ev y_s (has1_p.mem_iff.mpr (by simp))
              have has2_ev : ∀ x ∈ as2, Even x ∧ 2 ≤ x := fun x hx =>
                has0_ev x (has1_p.mem_iff.mpr (by simp [hx]))
              refine ⟨a0 :: (u_s + 1) :: as2.take (p - 2), v0 :: u :: Cr2.take (p - 2),
                (y_s - 1) :: as2.drop (p - 2), y :: Cr2.drop (p - 2), ?_, by simp,
                List.Forall₂.cons ha0 (List.Forall₂.cons (by omega) (forall₂_take has2_le (p - 2))),
                List.Forall₂.cons (by omega) (forall₂_drop has2_le (p - 2)),
                ?_, ?_, ?_, ?_, ?_, ?_⟩
              · have h1 : (Cr2.take (p - 2) ++ (y :: Cr2.drop (p - 2))).Perm (y :: Cr2) :=
                  List.perm_middle.trans (by rw [List.take_append_drop])
                have h2 : (v0 :: u :: Cr2.take (p - 2)) ++ (y :: Cr2.drop (p - 2)) =
                    v0 :: u :: (Cr2.take (p - 2) ++ (y :: Cr2.drop (p - 2))) := rfl
                rw [h2]
                exact (hCr1_p.cons v0).trans ((h1.symm.cons u).cons v0)
              · simp only [List.length_cons, List.length_take]
                have hlen1 := has1_p.length_eq
                simp only [List.length_cons] at hlen1 hEv_len hplt; omega
              · intro x hx; rcases List.mem_cons.mp hx with rfl | h1
                · exact ha0_ev.2
                · rcases List.mem_cons.mp h1 with rfl | h2
                  · omega
                  · exact (has2_ev x (List.mem_of_mem_take h2)).2
              · have ho0 : decide (Odd a0) = false := by
                  simp only [decide_eq_false_iff_not, Nat.not_odd_iff_even]; exact ha0_ev.1
                have ho1 : decide (Odd (u_s + 1)) = true := by
                  simp only [decide_eq_true_eq]; rcases hu_ev.1 with ⟨m, hm⟩; exact ⟨m, by omega⟩
                have h0 := hflt_ev (as2.take (p - 2)) (fun x hx => has2_ev x (List.mem_of_mem_take hx))
                simp only [List.filter_cons, ho0, ho1, ↓reduceIte, Bool.false_eq_true, List.length_cons, h0]
              · intro x hx; rcases List.mem_cons.mp hx with rfl | h
                · omega
                · have := (has2_ev x (List.mem_of_mem_drop h)).2; omega
              · have ho1 : decide (Odd (y_s - 1)) = true := by
                  simp only [decide_eq_true_eq]; rcases hy_ev.1 with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
                have h0 := hflt_ev (as2.drop (p - 2)) (fun x hx => has2_ev x (List.mem_of_mem_drop hx))
                simp only [List.filter_cons, ho1, ↓reduceIte, List.length_cons, h0]
              · have htd := congrArg List.sum (List.take_append_drop (p - 2) as2)
                rw [List.sum_append] at htd
                have hs1 := has1_p.sum_eq
                simp only [List.sum_cons] at hs1 hEv_sum ⊢; omega
      rcases hpair with ⟨bC_s, bC, bP_s, bP, hperm, hv0_C, hC_le, hP_le, hClen, hC2, hC_odd, hP1, hP_odd, hsum_s⟩
      have hlen_sum : bC_s.length + bP_s.length = (v0 :: Cr).length := by
        rw [hC_le.length_eq, hP_le.length_eq, ← List.length_append, ← hperm.length_eq]
      have hC0 : HasC2List (p + (f - k) + s) p (f - k) s bC_s [] bP_s :=
        hasC2List_two_odd_caseA (by omega) hClen hC2 hC_odd hP1 hP_odd (by omega) (by omega)
      have hC0' : HasC2List ((f - k) + p + s) (f - k) p s bC_s bP_s [] := by
        have hsw := hC0.swap_pq
        rwa [show p + (f - k) + s = (f - k) + p + s by omega] at hsw
      have hsum_orig : bC.sum + bP.sum = d := by rw [← List.sum_append, ← hperm.sum_eq]; exact hsum
      have hC_sle := forall₂_sum_le hC_le
      have hP_sle := forall₂_sum_le hP_le
      exact hasC2List_inc_toFaceAtGen_v0 (kp := k) (kq := 0) hC_le hP_le List.Forall₂.nil
        (by simpa using hperm) (Or.inl hv0_C) (by omega) (by simp)
        (by omega) (by omega) (by omega) hd_eq (by simp; omega) hC0'

/-- Helper for Subcase 2 Case B of `universal_hasC2Leaves_any_c` (`v0 = 3, k = 1, Lc + 2 ≤ f, Lc + 2 ≤ p`). -/
private lemma universal_hasC2Leaves_any_c_s2_caseB {d f p s x5 : ℕ} {Cr O_rem E_orig E_shr : List ℕ}
    (hCr : ∀ x ∈ Cr, 2 ≤ x)
    (hCr_ev2 : ∀ x ∈ Cr, Even x → x = 2)
    (hx5_in : x5 ∈ Cr) (hx5_odd : Odd x5) (hx5_ge : 5 ≤ x5)
    (hd_eq : f + p + s = d) (hsum : (3 :: Cr).sum = d)
    (hcard : 2 * ((3 :: Cr).length + s) + 1 = d)
    (hOE_p : (O_rem ++ E_orig).Perm (3 :: Cr))
    (hO_sort : O_rem.Pairwise (· ≤ ·))
    (hO_odd : ∀ x ∈ O_rem, Odd x ∧ 3 ≤ x) (hO_ev : Even O_rem.length) (hO_pos : 2 ≤ O_rem.length)
    (hE_le : List.Forall₂ (· ≤ ·) E_shr E_orig) (hE_ev : ∀ x ∈ E_shr, Even x ∧ 2 ≤ x)
    (hE_diff : E_orig.sum - E_shr.sum = 1)
    (hE4 : ∃ y ∈ E_shr, 4 ≤ y)
    (hfl1 : ¬ f ≤ O_rem.length / 2 + E_shr.length + 1)
    (hpl1 : ¬ p ≤ O_rem.length / 2 + E_shr.length + 1) :
    HasFaceAtGen d f 3 (f ::ₘ p ::ₘ Multiset.replicate s 1)
      (3 ::ₘ (Cr : Multiset ℕ))
      (Multiset.replicate ((d - 1) / 2) 2 + Multiset.replicate 1 1) := by
  set L := (3 : ℕ) :: Cr
  set m := O_rem.length / 2
  set Lc := m + E_shr.length
  have hlen_tot : O_rem.length + E_shr.length = L.length := by
    rw [hE_le.length_eq, ← List.length_append, hOE_p.length_eq]
  have hsum_tot : O_rem.sum + E_shr.sum = d - 1 := by
    have h1 := hOE_p.sum_eq; rw [List.sum_append] at h1
    have h2 := forall₂_sum_le hE_le; omega
  by_cases hfl2 : f = Lc + 2
  · set O2 := (Cr.filter (fun x => decide (Odd x))).mergeSort (· ≤ ·)
    set E2 := Cr.filter (fun x => decide (Even x))
    have hO2_p : O2.Perm (Cr.filter (fun x => decide (Odd x))) := List.mergeSort_perm _ _
    have hO2_sort : O2.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) _
    have hO2_odd : ∀ x ∈ O2, Odd x ∧ 3 ≤ x := fun x hx => by
      have hm := List.mem_filter.mp (hO2_p.mem_iff.mp hx)
      have ho : Odd x := of_decide_eq_true hm.2
      have h2 := hCr x hm.1; rcases ho with ⟨t, ht⟩; exact ⟨⟨t, ht⟩, by omega⟩
    have hOE2_p : (O2 ++ (3 :: E2)).Perm L := by
      have h1 : (O2 ++ (3 :: E2)).Perm (3 :: (O2 ++ E2)) := List.perm_middle
      have h2 : (O2 ++ E2).Perm Cr :=
        (hO2_p.append (List.Perm.refl E2)).trans (list_perm_partition_odd_even Cr).symm
      exact h1.trans (h2.cons 3)
    have hO2_len : O2.length = O_rem.length := by
      have h1 := (hOE_p.filter (fun x => decide (Odd x))).length_eq
      have hO_all : O_rem.filter (fun x => decide (Odd x)) = O_rem :=
        List.filter_eq_self.mpr (fun x hx => decide_eq_true (hO_odd x hx).1)
      have hE_flt : (E_orig.filter (fun x => decide (Odd x))).length = 1 := by
        have h1' : (E_orig.filter (fun x => decide (Odd x))).length ≤ E_orig.sum - E_shr.sum := by
          clear * - hE_le hE_ev
          induction hE_le with
          | nil => simp
          | @cons a b as bs hab hrest ih =>
            have ha := hE_ev a (by simp)
            have ih' := ih (fun x hx => hE_ev x (by simp [hx]))
            have hle := forall₂_sum_le hrest
            simp only [List.filter_cons, List.sum_cons]
            split_ifs with ho
            · have : Odd b := of_decide_eq_true ho
              rcases ha.1 with ⟨m1, hm1⟩; rcases this with ⟨m2, hm2⟩
              simp only [List.length_cons]; omega
            · omega
        have hodd_par : (E_orig.filter (fun x => decide (Odd x))).length % 2 = 1 := by
          have hm1 := multiset_sum_mod2_eq_odd_card (E_orig : Multiset ℕ)
          have hm2 := multiset_sum_mod2_eq_odd_card (E_shr : Multiset ℕ)
          have h0 : ((E_shr : Multiset ℕ).filter Odd).card = 0 := by
            rw [Multiset.filter_coe, Multiset.coe_card, List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro x hx; simp only [decide_eq_true_eq, Nat.not_odd_iff_even]; exact (hE_ev x hx).1
          rw [Multiset.filter_coe, Multiset.coe_card, Multiset.sum_coe] at hm1
          rw [h0, Multiset.sum_coe] at hm2
          have hle := forall₂_sum_le hE_le; omega
        omega
      rw [List.filter_append, List.length_append, hO_all, hE_flt] at h1
      have h2 := hO2_p.length_eq
      simp only [L, List.filter_cons, decide_odd_3, ↓reduceIte, List.length_cons] at h1
      omega
    have hE2_len : (2 :: E2).length = E_shr.length := by
      have h1 := hOE2_p.length_eq; rw [List.length_append] at h1
      simp only [List.length_cons] at h1 ⊢; omega
    have hO2_ev : Even O2.length := hO2_len ▸ hO_ev
    have hO2_pos : 2 ≤ O2.length := hO2_len ▸ hO_pos
    set O2bg := O2.drop m
    set O2sm := O2.take m
    have hO2_len_2m : O2.length = 2 * m := by rcases hO2_ev with ⟨r, hr⟩; omega
    have hO2bg_ne : O2bg ≠ [] := by
      intro h0; have := congrArg List.length h0; simp only [O2bg, List.length_drop, List.length_nil] at this; omega
    have hx5_O2 : x5 ∈ O2 := hO2_p.mem_iff.mpr (List.mem_filter.mpr ⟨hx5_in, decide_eq_true hx5_odd⟩)
    have hlast_ge5 : 5 ≤ O2bg.getLast hO2bg_ne := by
      have hO2_ne : O2 ≠ [] := by intro h0; rw [h0] at hx5_O2; simp at hx5_O2
      have hleq : O2bg.getLast hO2bg_ne = O2.getLast hO2_ne := by
        have haux : ∀ L' (hL' : L' ≠ []), L' = O2sm ++ O2bg → O2bg.getLast hO2bg_ne = L'.getLast hL' := by
          rintro _ _ rfl; simp [hO2bg_ne]
        exact haux O2 hO2_ne (List.take_append_drop m O2).symm
      have hle : x5 ≤ O2.getLast hO2_ne := by
        have hspl : O2.dropLast ++ [O2.getLast hO2_ne] = O2 := List.dropLast_append_getLast hO2_ne
        rw [← hspl] at hx5_O2 hO2_sort
        rcases List.mem_append.mp hx5_O2 with hdl | hsg
        · exact (List.pairwise_append.mp hO2_sort).2.2 x5 hdl _ (by simp)
        · simp at hsg; omega
      omega
    have hwtBg_ge : m + 1 ≤ (O2bg.map (fun x => (x - 1) / 2)).sum := by
      rcases list_perm_cons_of_mem (List.getLast_mem hO2bg_ne) with ⟨Br, hBp⟩
      have hms := (hBp.map (fun z => (z - 1) / 2)).sum_eq
      have hBr_ge := list_map_wt_sum_ge (L := Br) (m := 1) (fun z hz => by
        have := (hO2_odd z (List.mem_of_mem_drop (hBp.mem_iff.mpr (by simp [hz])))).2; omega)
      have hbl := hBp.length_eq
      simp only [List.map_cons, List.sum_cons, List.length_cons, O2bg, List.length_drop] at hms hbl ⊢
      dsimp only [O2bg] at hlast_ge5
      omega
    have hE2_all2 : ∀ x ∈ 2 :: E2, x = 2 := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | h
      · rfl
      · have hm := List.mem_filter.mp h; exact hCr_ev2 x hm.1 (of_decide_eq_true hm.2)
    have hE2_wt0 : ((2 :: E2).map (fun x => (x - 1) / 2)).sum = 0 := by
      have h0 : ∀ L' : List ℕ, (∀ x ∈ L', x = 2) → (L'.map (fun x => (x - 1) / 2)).sum = 0 := by
        intro L'; induction L' with
        | nil => intro _; simp
        | cons a as ih => intro h; rw [h a (by simp)]; simp [ih (fun x hx => h x (by simp [hx]))]
      exact h0 _ hE2_all2
    have hO2sm_s := list_sum_eq_wt_odd (L := O2sm) (fun x hx => (hO2_odd x (List.mem_of_mem_take hx)).1)
    have hO2bg_s := list_sum_eq_wt_odd (L := O2bg) (fun x hx => (hO2_odd x (List.mem_of_mem_drop hx)).1)
    have hE2_s := list_sum_eq_wt_even (L := 2 :: E2) (fun x hx => by rw [hE2_all2 x hx]; exact ⟨⟨1, by omega⟩, by omega⟩)
    have hO2sm_len : O2sm.length = m := by simp only [O2sm, List.length_take]; omega
    have hO2bg_len : O2bg.length = m := by simp only [O2bg, List.length_drop]; omega
    have hO2_td : O2sm.sum + O2bg.sum = O2.sum := by rw [← List.sum_append, List.take_append_drop]
    have hO2_sum : O2.sum + (2 :: E2).sum = d - 1 := by
      have h1 := hOE2_p.sum_eq; simp only [List.sum_append, List.sum_cons] at h1 ⊢; omega
    have hC2L : HasC2List ((f - 1) + p + s) (f - 1) p s (O2bg ++ (2 :: E2)) [] O2sm := by
      have h := hasC2_caseB_split (p₂ := f - 1) (q₂ := p) (s := s) (ep := 0)
        (O := O2) (E := 2 :: E2)
        (fun x hx => (hO2_odd x hx).1) (fun x hx => (hO2_odd x hx).2)
        hO2_ev hO2_pos (fun x hx => by rw [hE2_all2 x hx]; exact ⟨⟨1, by omega⟩, by omega⟩)
        (Nat.zero_le _) (by omega) (by omega)
        (by simp [hO2_len, hE2_len]; omega)
        (by rw [hE2_wt0] at hE2_s
            simp only [List.drop_zero, Nat.sub_zero, hO2_len, hE2_len]
            change (O2sm.map (fun x => (x - 1) / 2)).sum + (m + E_shr.length) + 2 * m ≤ p
            omega)
      simpa only [O2bg, O2sm, hO2_len, List.take_zero, List.drop_zero] using h
    have hperm : L.Perm ((O2bg ++ (3 :: E2)) ++ [] ++ O2sm) := by
      refine hOE2_p.symm.trans ?_
      have h1 : (O2 ++ (3 :: E2)).Perm ((O2bg ++ (3 :: E2)) ++ O2sm) := by
        have htd : O2 = O2sm ++ O2bg := (List.take_append_drop m O2).symm
        rw [htd, List.append_assoc]
        exact List.perm_append_comm
      simpa only [List.append_nil] using h1
    exact hasC2List_inc_toFaceAtGen_v0 (kp := 1) (kq := 0)
      (forall₂_append (forall₂_le_refl O2bg) (List.Forall₂.cons (by omega) (forall₂_le_refl E2)))
      List.Forall₂.nil (forall₂_le_refl O2sm) hperm
      (Or.inl (List.mem_append.mpr (Or.inr (by simp))))
      (by simp) (by simp) (by omega) (by omega) (by omega) hd_eq
      (by simp [List.sum_append]; omega) hC2L
  · have h3_in_O : 3 ∈ O_rem := by
      by_contra h3n
      have hE_has3 : 3 ∈ E_orig := by
        rcases List.mem_append.mp (hOE_p.mem_iff.mpr (by simp [L] : 3 ∈ L)) with hO | hE
        · exact (h3n hO).elim
        · exact hE
      rcases hE4 with ⟨y, hyE, hy4⟩
      rcases forall₂_mem_right_split hE_le hE_has3 with ⟨a3, Er, Er', ha3, hEp, hEop, hEr_le⟩
      have ha3_ev : Even a3 ∧ 2 ≤ a3 := hE_ev a3 (hEp.mem_iff.mpr (by simp))
      have ha3_eq : a3 = 2 := by rcases ha3_ev.1 with ⟨t, ht⟩; omega
      have hy_in_Er : y ∈ Er := by
        rcases List.mem_cons.mp (hEp.mem_iff.mp hyE) with rfl | hmem
        · omega
        · exact hmem
      have hEr_eq_list : Er = Er' := by
        have h1 := hEp.sum_eq; have h2 := hEop.sum_eq
        have h3 := forall₂_sum_le hEr_le
        simp only [List.sum_cons] at h1 h2
        have hsum_eq : Er.sum = Er'.sum := by omega
        clear * - hEr_le hsum_eq
        induction hEr_le with
        | nil => rfl
        | @cons a b as bs hab hrest ih =>
          have := forall₂_sum_le hrest
          simp only [List.sum_cons] at hsum_eq
          have : a = b := by omega
          rw [this, ih (by omega)]
      have hy_in_L : y ∈ L := hOE_p.mem_iff.mp (List.mem_append.mpr (Or.inr
        (hEop.mem_iff.mpr (List.mem_cons_of_mem _ (hEr_eq_list ▸ hy_in_Er)))))
      rcases List.mem_cons.mp hy_in_L with rfl | hyCr
      · omega
      · have := hCr_ev2 y hyCr (hE_ev y hyE).1; omega
    have hO_head3 : ∀ h0 : 0 < (O_rem.take m).length, (O_rem.take m)[0]'h0 = 3 := by
      intro h0
      have hlt : 0 < O_rem.length := by omega
      have heq : (O_rem.take m)[0]'h0 = O_rem[0]'hlt := List.getElem_take
      rw [heq]
      have hge3 := (hO_odd (O_rem[0]'hlt) (List.getElem_mem hlt)).2
      have hle3 : O_rem[0]'hlt ≤ 3 := by
        clear * - h3_in_O hO_sort hlt
        cases O_rem with
        | nil => simp at hlt
        | cons a as =>
          rcases List.mem_cons.mp h3_in_O with rfl | hmem
          · simp
          · exact (List.pairwise_cons.mp hO_sort).1 3 hmem
      omega
    rcases hasC2List_caseB_single hO_sort hO_odd hO_ev hO_pos hE_ev hE4
        (f1 := f) (p1 := p - 1) (s := s) (by omega) (by omega) (by omega) (by omega) with
      ⟨ep, hep_le, hep_ge1, hC2L⟩ | ⟨ep, hep_lt, hC2L⟩
    · have h0 : 0 < (O_rem.take m).length := by simp only [List.length_take]; omega
      have hep1 : 1 ≤ ep := hep_ge1 h0 (hO_head3 h0) (by omega)
      have h3_in_P : 3 ∈ (O_rem.take m).take ep := by
        have hlt : 0 < ((O_rem.take m).take ep).length := by simp only [List.length_take]; omega
        have hmem := List.getElem_mem hlt
        have heq : ((O_rem.take m).take ep)[0]'hlt = (O_rem.take m)[0]'h0 := List.getElem_take
        rwa [heq, hO_head3 h0] at hmem
      exact hasC2List_inc_toFaceAtGen_v0 (kp := 0) (kq := 1)
        (forall₂_append (forall₂_le_refl _) hE_le) (forall₂_le_refl _) (forall₂_le_refl _)
        (hOE_p.symm.trans (perm_caseB_rearrange O_rem E_orig m ep))
        (Or.inr h3_in_P) (by simp) (by simp) (by omega) (by omega) (by omega) hd_eq
        (by simp [List.sum_append]; omega) hC2L
    · have h3_in_P : 3 ∈ (O_rem.take (m + 1)).take (ep + 1) := by
        have hlt : 0 < ((O_rem.take (m + 1)).take (ep + 1)).length := by simp only [List.length_take]; omega
        have hmem := List.getElem_mem hlt
        have h0 : 0 < (O_rem.take m).length := by simp only [List.length_take]; omega
        have heq : ((O_rem.take (m + 1)).take (ep + 1))[0]'hlt = (O_rem.take m)[0]'h0 := by
          rw [List.getElem_take, List.getElem_take, List.getElem_take]
        rwa [heq, hO_head3 h0] at hmem
      exact hasC2List_inc_toFaceAtGen_v0 (kp := 0) (kq := 1)
        (forall₂_append (forall₂_le_refl _) hE_le) (forall₂_le_refl _) (forall₂_le_refl _)
        (hOE_p.symm.trans (perm_caseB_rearrange O_rem E_orig (m + 1) (ep + 1)))
        (Or.inr h3_in_P) (by simp) (by simp) (by omega) (by omega) (by omega) hd_eq
        (by simp [List.sum_append]; omega) hC2L

/-- Universal `HasC2Leaves` with corner `(f, v0 ∈ c)` for `k ≥ 1`, excluding ONLY `(9, 4, 4, 1, 1, [3, 3, 3])`. -/
private lemma universal_hasC2Leaves_any_c {d f p s k v0 : ℕ} {Cr : List ℕ}
    (hf2 : 2 ≤ f) (hp2 : 2 ≤ p) (hk1 : 1 ≤ k)
    (hv0 : 2 ≤ v0) (hCr : ∀ x ∈ Cr, 2 ≤ x)
    (hd_eq : f + p + s = d) (hsum : (v0 :: Cr).sum = d)
    (hcard : 2 * ((v0 :: Cr).length + s) + k = d)
    (hnot_exc : ¬ (d = 9 ∧ f = 4 ∧ p = 4 ∧ s = 1 ∧ k = 1 ∧ ∀ x ∈ v0 :: Cr, x = 3)) :
    HasFaceAtGen d f v0 (f ::ₘ p ::ₘ Multiset.replicate s 1)
      (v0 ::ₘ (Cr : Multiset ℕ))
      (Multiset.replicate ((d - k) / 2) 2 + Multiset.replicate k 1) := by
  set L := v0 :: Cr
  have hL_pos : 1 ≤ L.length := by simp [L]
  have hL2 : ∀ x ∈ L, 2 ≤ x := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | h; exact hv0; exact hCr x h
  by_cases ho_le : (L.filter (fun x => decide (Odd x))).length ≤ k
  · -- `#odd(L) ≤ k`:
      · by_cases hfl : L.length ≤ f
        · by_cases hpl : L.length ≤ p
          · have hkp_ex : ∃ kp, kp ≤ k ∧ L.length ≤ f - kp ∧ L.length ≤ p - (k - kp) := by
              by_cases hkf : k ≤ f - L.length
              · exact ⟨k, le_rfl, by omega, by omega⟩
              · exact ⟨f - L.length, by omega, by omega, by omega⟩
            rcases hkp_ex with ⟨kp, hkp_le, hfl', hpl'⟩
            set kq := k - kp
            have hC0 : ∃ L_ev : List ℕ, List.Forall₂ (· ≤ ·) L_ev L ∧ L.sum - L_ev.sum = k ∧
                HasC2List ((f - kp) + (p - kq) + s) (f - kp) (p - kq) s L_ev [] [] :=
              hasC2Leaves_olek_ge_len (f1 := f - kp) (p1 := p - kq) (s := s) (by simp [L]) hL2 hfl' hpl'
                (by omega) (by omega) ho_le
            rcases hC0 with ⟨L_ev, hle, hdiff, hC2L⟩
            exact hasC2List_inc_toFaceAtGen_v0 (kp := kp) (kq := kq) hle List.Forall₂.nil List.Forall₂.nil
              (by simp [L]) (Or.inl (by simp [L])) (by simp) (by simp)
              (by omega) (by omega) (by omega) hd_eq (by simp; omega) hC2L
          · exact hasC2Leaves_olek_p_lt_len_any_c hf2 hp2 hk1 hv0 hCr hd_eq hsum hcard
              (by dsimp only [L] at hpl; omega) ho_le
        · exact hasC2Leaves_olek_lt_len_any_c hf2 hp2 hk1 hv0 hCr hd_eq hsum hcard
            (by dsimp only [L] at hfl; omega) ho_le
  · -- `#odd(L) > k`:
    have hk_lt : k < (L.filter (fun x => decide (Odd x))).length := by omega
    have hpar : Even ((L.filter (fun x => decide (Odd x))).length - k) := by
      have hmod := multiset_sum_mod2_eq_odd_card (L : Multiset ℕ)
      have hflt : ((L : Multiset ℕ).filter Odd).card = (L.filter (fun x => decide (Odd x))).length := by
        rw [Multiset.filter_coe, Multiset.coe_card]
      rw [Multiset.sum_coe, hsum, hflt] at hmod
      exact Nat.even_iff.mpr (by omega)
    by_cases hall3 : ∀ x ∈ L, x ≤ 3
    · exact hasC2Leaves_ogtk_all_le3_any_c hf2 hp2 hk1 hv0 hCr hall3 hd_eq hsum hcard hk_lt hnot_exc
    · have hge4 : ∃ x ∈ L, 4 ≤ x := by
        by_contra hno; apply hall3; intro x hx; by_contra hgt; exact hno ⟨x, hx, by omega⟩
      -- Helper to run Case A / Case A' on ANY `(O_rem, E_orig, E_shr)`:
      have hrun_caseA : ∀ (O_rem E_orig E_shr : List ℕ) (f1 p1 kp kq : ℕ),
          (O_rem ++ E_orig).Perm L →
          (∀ x ∈ O_rem, Odd x ∧ 3 ≤ x) → Even O_rem.length → 2 ≤ O_rem.length →
          List.Forall₂ (· ≤ ·) E_shr E_orig → (∀ x ∈ E_shr, Even x ∧ 2 ≤ x) →
          E_orig.sum - E_shr.sum = k →
          2 ≤ f1 → f1 ≤ O_rem.length / 2 + E_shr.length → kp + kq = k →
          (f1 + kp = f ∧ p1 + kq = p ∧ (f1 = O_rem.length / 2 + E_shr.length ∨ kq = k)) ∨
          (f1 + kq = p ∧ p1 + kp = f ∧ (f1 = O_rem.length / 2 + E_shr.length ∨ kp = k)) →
          HasFaceAtGen d f v0 (f ::ₘ p ::ₘ Multiset.replicate s 1)
            (v0 ::ₘ (Cr : Multiset ℕ))
            (Multiset.replicate ((d - k) / 2) 2 + Multiset.replicate k 1) := by
        intro O_rem E_orig E_shr f1 p1 kp kq hOE_p hO_odd hO_ev hO_pos hE_le hE_ev hE_diff hf1_ge2 hf1_le hkk hmode
        have hlen_tot : O_rem.length + E_shr.length = L.length := by
          rw [hE_le.length_eq, ← List.length_append, hOE_p.length_eq]
        have hsum_tot : O_rem.sum + E_shr.sum = d - k := by
          have h1 := hOE_p.sum_eq; rw [List.sum_append] at h1
          have h2 := forall₂_sum_le hE_le; omega
        have hv0_split : ∃ Co Ce Qo Qe Ceo Qeo : List ℕ,
            O_rem.Perm (Co ++ Qo) ∧ E_shr.Perm (Ce ++ Qe) ∧ E_orig.Perm (Ceo ++ Qeo) ∧
            List.Forall₂ (· ≤ ·) Ce Ceo ∧ List.Forall₂ (· ≤ ·) Qe Qeo ∧
            v0 ∈ Co ++ Ceo ∧ Co.length + Ce.length = f1 ∧ 1 ≤ Co.length ∧ Co.length ≤ O_rem.length / 2 ∧
            (f1 = O_rem.length / 2 + E_shr.length → Qe = [] ∧ Qeo = []) := by
          rcases List.mem_append.mp (hOE_p.mem_iff.mpr (by simp [L] : v0 ∈ L)) with hvO | hvE
          · rcases hasC2Leaves_caseA_split_O hf1_ge2 hO_ev hO_pos hE_le hf1_le hvO with
              ⟨Co, Ce, Qo, Qe, Ceo, Qeo, hOp, hEp', hEop', hCe_le, hQe_le, hvC, hlen, hCo1, hCom, hfull⟩
            exact ⟨Co, Ce, Qo, Qe, Ceo, Qeo, hOp, hEp', hEop', hCe_le, hQe_le,
              List.mem_append.mpr (Or.inl hvC), hlen, hCo1, hCom, hfull⟩
          · rcases forall₂_mem_right_split hE_le hvE with ⟨a, Er, Er', hab, hEp, hEop, hEr_le⟩
            rcases hasC2Leaves_caseA_split_E hf1_ge2 hO_ev hO_pos hEp hEop hab hEr_le hf1_le with
              ⟨Co, Ce, Qo, Qe, Ceo, Qeo, hOp, hEp', hEop', hCe_le, hQe_le, _, hbC, _, hlen, hCo1, hCom, hfull⟩
            exact ⟨Co, Ce, Qo, Qe, Ceo, Qeo, hOp, hEp', hEop', hCe_le, hQe_le,
              List.mem_append.mpr (Or.inr hbC), hlen, hCo1, hCom, hfull⟩
        rcases hv0_split with ⟨Co, Ce, Qo, Qe, Ceo, Qeo, hOp, hEp', hEop', hCe_le, hQe_le, hvC, hlen, hCo1, hCom, hfull⟩
        have hfp_sum : 2 * (O_rem.length + E_shr.length) + s = f1 + p1 := by
          rcases hmode with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
        rcases hasC2Leaves_ogtk_caseA_build hf1_ge2 hO_odd hO_ev hE_ev hOp hEp' hEop'
          hlen hCo1 hCom hfp_sum (by omega) with ⟨hperm, hC2L⟩
        have hC_le : List.Forall₂ (· ≤ ·) (Co ++ Ce) (Co ++ Ceo) := forall₂_append (forall₂_le_refl _) hCe_le
        have hQ_le : List.Forall₂ (· ≤ ·) (Qo ++ Qe) (Qo ++ Qeo) := forall₂_append (forall₂_le_refl _) hQe_le
        have hsum_d : ((Co ++ Ceo).sum - (Co ++ Ce).sum) + ((Qo ++ Qeo).sum - (Qo ++ Qe).sum) = k := by
          have h1 := hEp'.sum_eq; have h2 := hEop'.sum_eq
          have h3 := forall₂_sum_le hCe_le; have h4 := forall₂_sum_le hQe_le
          simp only [List.sum_append] at h1 h2 ⊢; omega
        rcases hmode with ⟨hf1_f, hp1_p, hq_ok⟩ | ⟨hf1_p, hp1_f, hp_ok⟩
        · have hdQ : (Qo ++ Qeo).sum - (Qo ++ Qe).sum ≤ kq := by
            rcases hq_ok with hfeq | rfl
            · rcases hfull hfeq with ⟨rfl, rfl⟩; simp
            · omega
          exact hasC2List_inc_toFaceAtGen_v0 (kp := kp) (kq := kq) hC_le List.Forall₂.nil hQ_le
            (hOE_p.symm.trans (by simpa using hperm)) (Or.inl hvC) (by simp) hdQ
            hkk hf1_f hp1_p hd_eq (by simpa using hsum_d) hC2L
        · have hdP : (Qo ++ Qeo).sum - (Qo ++ Qe).sum ≤ kp := by
            rcases hp_ok with hfeq | rfl
            · rcases hfull hfeq with ⟨rfl, rfl⟩; simp
            · omega
          have hC2L' : HasC2List (p1 + f1 + s) p1 f1 s (Co ++ Ce) (Qo ++ Qe) [] := by
            have hsw := hC2L.swap_pq
            rwa [show f1 + p1 + s = p1 + f1 + s by omega] at hsw
          exact hasC2List_inc_toFaceAtGen_v0 (kp := kp) (kq := kq) hC_le hQ_le List.Forall₂.nil
            (hOE_p.symm.trans (by simpa using hperm)) (Or.inl hvC) hdP (by simp)
            hkk hp1_f hf1_p hd_eq (by simpa using hsum_d) hC2L'
      by_cases hs2 : v0 = 3 ∧ k = 1 ∧ (∀ x ∈ Cr, Even x → x = 2) ∧ (∃ x ∈ Cr, Odd x ∧ 5 ≤ x)
      · -- Subcase 2: `v0 = 3, k = 1`, all evens in `Cr` are `= 2`, and `∃ odd ≥ 5` in `Cr`!
        rcases hs2 with ⟨hv3, hk1_eq, hCr_ev2, ⟨x5, hx5_in, hx5_odd, hx5_ge⟩⟩
        subst hv3; subst hk1_eq
        rcases list_drop_k_odds (k := 1) le_rfl hL2 hk_lt hpar true with
          ⟨O_rem, E_orig, E_shr, hOE_p, hO_sort, hO_odd, hO_ev, hO_pos, hE_le, hE_ev, hE_diff, _, hbig⟩
        set m := O_rem.length / 2
        set Lc := m + E_shr.length
        have hE_pos : 1 ≤ E_shr.length := by
          cases E_shr with
          | nil => cases hE_le; simp at hE_diff
          | cons _ _ => simp
        by_cases hfl1 : f ≤ Lc + 1
        · by_cases hfl : f ≤ Lc
          · exact hrun_caseA O_rem E_orig E_shr f (p - 1) 0 1 hOE_p hO_odd hO_ev hO_pos hE_le hE_ev hE_diff
              hf2 hfl (by omega) (Or.inl ⟨by omega, by omega, Or.inr rfl⟩)
          · exact hrun_caseA O_rem E_orig E_shr (f - 1) p 1 0 hOE_p hO_odd hO_ev hO_pos hE_le hE_ev hE_diff
              (by omega) (by omega) (by omega) (Or.inl ⟨by omega, by omega, Or.inl (by omega)⟩)
        · by_cases hpl1 : p ≤ Lc + 1
          · by_cases hpl : p ≤ Lc
            · exact hrun_caseA O_rem E_orig E_shr p (f - 1) 1 0 hOE_p hO_odd hO_ev hO_pos hE_le hE_ev hE_diff
                hp2 hpl (by omega) (Or.inr ⟨by omega, by omega, Or.inr rfl⟩)
            · exact hrun_caseA O_rem E_orig E_shr (p - 1) f 0 1 hOE_p hO_odd hO_ev hO_pos hE_le hE_ev hE_diff
                (by omega) (by omega) (by omega) (Or.inr ⟨by omega, by omega, Or.inl (by omega)⟩)
          · have hE4 : ∃ y ∈ E_shr, 4 ≤ y := hbig rfl ⟨x5, List.mem_cons_of_mem _ hx5_in, hx5_odd, hx5_ge⟩
            exact universal_hasC2Leaves_any_c_s2_caseB hCr hCr_ev2 hx5_in hx5_odd hx5_ge hd_eq hsum hcard
              hOE_p hO_sort hO_odd hO_ev hO_pos hE_le hE_ev hE_diff hE4 hfl1 hpl1
      · -- Subcase 1: `v0 ∈ E_orig` AND `∃ y ∈ E_shr, 4 ≤ y`!
        rcases list_drop_k_odds_v0_ge4 hk1 hv0 hCr hk_lt hpar hge4 hs2 with
          ⟨O_rem, E_orig, E_shr, hOE_p, hv0_E, hO_sort, hO_odd, hO_ev, hO_pos, hE_le, hE_ev, hE_diff, hE4⟩
        set m := O_rem.length / 2
        set Lc := m + E_shr.length
        have hlen_tot : O_rem.length + E_shr.length = L.length := by
          rw [hE_le.length_eq, ← List.length_append, hOE_p.length_eq]
        have hsum_tot : O_rem.sum + E_shr.sum = d - k := by
          have h1 := hOE_p.sum_eq; rw [List.sum_append] at h1
          have h2 := forall₂_sum_le hE_le; dsimp only [L] at hsum; omega
        by_cases hfl : f ≤ Lc
        · exact hrun_caseA O_rem E_orig E_shr f (p - k) 0 k hOE_p hO_odd hO_ev hO_pos hE_le hE_ev hE_diff
            hf2 hfl (by omega) (Or.inl ⟨by omega, by omega, Or.inr rfl⟩)
        · by_cases hpl : p ≤ Lc
          · exact hrun_caseA O_rem E_orig E_shr p (f - k) k 0 hOE_p hO_odd hO_ev hO_pos hE_le hE_ev hE_diff
              hp2 hpl (by omega) (Or.inr ⟨by omega, by omega, Or.inr rfl⟩)
          · -- Case B (`Lc < f ∧ Lc < p`): pick `kp ≤ k` so `Lc ≤ f - kp` AND `Lc ≤ p - (k - kp)`!
            have hkp_ex : ∃ kp, kp ≤ k ∧ Lc ≤ f - kp ∧ Lc ≤ p - (k - kp) := by
              by_cases hkf : k ≤ f - Lc
              · exact ⟨k, le_rfl, by omega, by omega⟩
              · exact ⟨f - Lc, by omega, by omega, by omega⟩
            rcases hkp_ex with ⟨kp, hkp_le, hfl', hpl'⟩
            set kq := k - kp
            rcases hasC2List_caseB_single hO_sort hO_odd hO_ev hO_pos hE_ev hE4
                (f1 := f - kp) (p1 := p - kq) (s := s) hfl' hpl' (by omega) (by omega) with
              ⟨ep, _, _, hC2L⟩ | ⟨ep, _, hC2L⟩
            · exact hasC2List_inc_toFaceAtGen_v0 (kp := kp) (kq := kq)
                (forall₂_append (forall₂_le_refl _) hE_le) (forall₂_le_refl _) (forall₂_le_refl _)
                (hOE_p.symm.trans (perm_caseB_rearrange O_rem E_orig m ep))
                (Or.inl (List.mem_append.mpr (Or.inr hv0_E))) (by simp) (by simp)
                (by omega) (by omega) (by omega) hd_eq (by simp [List.sum_append]; omega) hC2L
            · exact hasC2List_inc_toFaceAtGen_v0 (kp := kp) (kq := kq)
                (forall₂_append (forall₂_le_refl _) hE_le) (forall₂_le_refl _) (forall₂_le_refl _)
                (hOE_p.symm.trans (perm_caseB_rearrange O_rem E_orig (m + 1) (ep + 1)))
                (Or.inl (List.mem_append.mpr (Or.inr hv0_E))) (by simp) (by simp)
                (by omega) (by omega) (by omega) hd_eq (by simp [List.sum_append]; omega) hC2L

/-- Helper: finish swapped `HasFaceAtGen d f 1` from `HasC2List (f1 + p1 + s) f1 p1 s bC_s bP_s bQ_s`
    with `1 ≤ kp`, `dP ≤ kp`, `dQ ≤ kq`, `dC + dP + dQ = kp + kq = k`. -/
private lemma hasC2List_inc_toFaceAtGen_z1 {d f p s k kp kq f1 p1 : ℕ}
    {C bC_s bC bP_s bP bQ_s bQ : List ℕ}
    (hC_le : List.Forall₂ (· ≤ ·) bC_s bC) (hP_le : List.Forall₂ (· ≤ ·) bP_s bP)
    (hQ_le : List.Forall₂ (· ≤ ·) bQ_s bQ)
    (hperm : C.Perm (bC ++ bP ++ bQ))
    (hkp1 : 1 ≤ kp)
    (hdP : bP.sum - bP_s.sum ≤ kp) (hdQ : bQ.sum - bQ_s.sum ≤ kq)
    (hk_eq : kp + kq = k) (hf_eq : f1 + kp = f) (hp_eq : p1 + kq = p) (hd_eq : f + p + s = d)
    (hsum_d : (bC.sum - bC_s.sum) + (bP.sum - bP_s.sum) + (bQ.sum - bQ_s.sum) = k)
    (hC2 : HasC2List (f1 + p1 + s) f1 p1 s bC_s bP_s bQ_s) :
    HasFaceAtGen d f 1 (f ::ₘ p ::ₘ Multiset.replicate s 1)
      (1 ::ₘ (Multiset.replicate ((d - k) / 2) 2 + Multiset.replicate (k - 1) 1))
      (C : Multiset ℕ) := by
  have hfg := hC2.toLeaves.inc_all_toFaceAtGen_z1 hC_le hP_le hQ_le hkp1 hdP hdQ (by omega)
  have hd1 : f1 + p1 + s + (kp + kq) = d := by omega
  have hr1 : 0 + (kp + kq - 1) = k - 1 := by omega
  have hdiv : (f1 + p1 + s - 0) / 2 = (d - k) / 2 := by congr 1; omega
  have hCm : ((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ) = (C : Multiset ℕ) :=
    Multiset.coe_eq_coe.mpr hperm.symm
  rw [hf_eq, hp_eq, hr1, hdiv, hCm] at hfg
  exact hasFaceAtGen_cast hd1 hfg

/-- Helper: `#odd(C) ≤ k` with `p < C.length`, `1 ≤ k`, `3 ≤ f`: builds `HasFaceAtGen d f 1` (`kp = k, kq = 0`)! -/
private lemma hasC2Leaves_olek_p_lt_len_b1 {d f p s k : ℕ} {C : List ℕ}
    (_hf3 : 3 ≤ f) (hp2 : 2 ≤ p) (hk1 : 1 ≤ k)
    (hC2 : ∀ x ∈ C, 2 ≤ x)
    (hd_eq : f + p + s = d) (hsum : C.sum = d)
    (hcard : 2 * (C.length + s) + k = d)
    (hplt : p < C.length)
    (ho : (C.filter (fun x => decide (Odd x))).length ≤ k) :
    HasFaceAtGen d f 1 (f ::ₘ p ::ₘ Multiset.replicate s 1)
      (1 ::ₘ (Multiset.replicate ((d - k) / 2) 2 + Multiset.replicate (k - 1) 1))
      (C : Multiset ℕ) := by
  rcases list_shrink_to_all_even (s := s) hC2 (by omega) ho with ⟨L_ev, hEv_le, hEv_ev, hEv_diff, hEv_len⟩
  have hEv_sum : L_ev.sum = 2 * C.length + 2 * s := by have := forall₂_sum_le hEv_le; omega
  have hflt_ev : ∀ (L : List ℕ), (∀ x ∈ L, Even x ∧ 2 ≤ x) →
      (L.filter (fun x => decide (Odd x))).length = 0 := by
    intro L hL
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx; simp only [decide_eq_true_eq, Nat.not_odd_iff_even]; exact (hL x hx).1
  rcases forall₂_exists_lt_split hEv_le (by omega) with ⟨u_s, u, Ar, Br, hu_lt, hAp, hBp, hF⟩
  have hu_ev : Even u_s ∧ 2 ≤ u_s := hEv_ev u_s (hAp.mem_iff.mpr (by simp))
  have hAr_ev : ∀ x ∈ Ar, Even x ∧ 2 ≤ x := fun x hx => hEv_ev x (hAp.mem_iff.mpr (by simp [hx]))
  cases Ar with
  | nil => have := hAp.length_eq; simp at this; omega
  | cons y_s Ar1 =>
    cases hF with
    | cons hy hF1 =>
      rename_i y Br1
      have hy_ev := hAr_ev y_s (by simp)
      have hAr1_ev : ∀ x ∈ Ar1, Even x ∧ 2 ≤ x := fun x hx => hAr_ev x (by simp [hx])
      set bC_s := (u_s + 1) :: Ar1.take (p - 1)
      set bC := u :: Br1.take (p - 1)
      set bP_s := (y_s - 1) :: Ar1.drop (p - 1)
      set bP := y :: Br1.drop (p - 1)
      have hperm : C.Perm (bC ++ bP) := by
        have h1 : (Br1.take (p - 1) ++ (y :: Br1.drop (p - 1))).Perm (y :: Br1) :=
          List.perm_middle.trans (by rw [List.take_append_drop])
        exact hBp.trans (h1.symm.cons u)
      have hC_le : List.Forall₂ (· ≤ ·) bC_s bC := List.Forall₂.cons (by omega) (forall₂_take hF1 (p - 1))
      have hP_le : List.Forall₂ (· ≤ ·) bP_s bP := List.Forall₂.cons (by omega) (forall₂_drop hF1 (p - 1))
      have hlen1 := hAp.length_eq
      have hClen : bC_s.length = p := by simp only [bC_s, List.length_cons, List.length_take] at hlen1 ⊢; omega
      have hlen_sum : bC_s.length + bP_s.length = C.length := by
        rw [hC_le.length_eq, hP_le.length_eq, ← List.length_append, ← hperm.length_eq]
      have hsum_s : bC_s.sum + bP_s.sum = 2 * C.length + 2 * s := by
        have htd := congrArg List.sum (List.take_append_drop (p - 1) Ar1)
        rw [List.sum_append] at htd
        have hs := hAp.sum_eq; simp only [bC_s, bP_s, List.sum_cons] at hs ⊢; omega
      have hC0 : HasC2List (p + (f - k) + s) p (f - k) s bC_s [] bP_s :=
        hasC2List_two_odd_caseA (by omega) hClen
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | h
            · omega
            · exact (hAr1_ev x (List.mem_of_mem_take h)).2)
          (by
            have ho1 : decide (Odd (u_s + 1)) = true := by
              simp only [decide_eq_true_eq]; rcases hu_ev.1 with ⟨m, hm⟩; exact ⟨m, by omega⟩
            have h0 := hflt_ev (Ar1.take (p - 1)) (fun x hx => hAr1_ev x (List.mem_of_mem_take hx))
            simp only [bC_s, List.filter_cons, ho1, ↓reduceIte, List.length_cons, h0])
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | h
            · omega
            · have := (hAr1_ev x (List.mem_of_mem_drop h)).2; omega)
          (by
            have ho1 : decide (Odd (y_s - 1)) = true := by
              simp only [decide_eq_true_eq]; rcases hy_ev.1 with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
            have h0 := hflt_ev (Ar1.drop (p - 1)) (fun x hx => hAr1_ev x (List.mem_of_mem_drop hx))
            simp only [bP_s, List.filter_cons, ho1, ↓reduceIte, List.length_cons, h0])
          (by omega) (by omega)
      have hC0' : HasC2List ((f - k) + p + s) (f - k) p s bC_s bP_s [] := by
        have hsw := hC0.swap_pq
        rwa [show p + (f - k) + s = (f - k) + p + s by omega] at hsw
      have hsum_orig : bC.sum + bP.sum = d := by rw [← List.sum_append, ← hperm.sum_eq]; exact hsum
      have hC_sle := forall₂_sum_le hC_le; have hP_sle := forall₂_sum_le hP_le
      exact hasC2List_inc_toFaceAtGen_z1 (kp := k) (kq := 0) hC_le hP_le List.Forall₂.nil
        (by simpa using hperm) hk1 (by omega) (by simp)
        (by omega) (by omega) (by omega) hd_eq (by simp; omega) hC0'

/-- Helper: `all ≤ 3` Case B for `universal_hasC2Leaves_b1_k2` (`k ≥ 2`, `Lc + 2 ≤ f`, `Lc + 1 ≤ p`). -/
private lemma hasC2Leaves_b1_k2_all_le3_caseB {d f p s k : ℕ} {C : List ℕ}
    (hk2 : 2 ≤ k) (hC2 : ∀ x ∈ C, 2 ≤ x) (hle3 : ∀ x ∈ C, x ≤ 3)
    (hd_eq : f + p + s = d) (hsum : C.sum = d) (hcard : 2 * (C.length + s) + k = d)
    (hk_lt : k < (C.filter (fun x => decide (Odd x))).length)
    (hfl2 : (C.count 3 - k) / 2 + C.count 2 + k + 2 ≤ f)
    (hpl1 : (C.count 3 - k) / 2 + C.count 2 + k + 1 ≤ p) :
    HasFaceAtGen d f 1 (f ::ₘ p ::ₘ Multiset.replicate s 1)
      (1 ::ₘ (Multiset.replicate ((d - k) / 2) 2 + Multiset.replicate (k - 1) 1))
      (C : Multiset ℕ) := by
  have h23 : ∀ x ∈ C, x = 2 ∨ x = 3 := fun x hx => by have := hC2 x hx; have := hle3 x hx; omega
  set o := C.count 3
  set e := C.count 2
  have hC_perm_23 : C.Perm (List.replicate o 3 ++ List.replicate e 2) := by
    have h1 := list_perm_partition_odd_even C
    have ho_eq : C.filter (fun x => decide (Odd x)) = List.replicate o 3 := by
      have hlen : (C.filter (fun x => decide (Odd x))).length = o := by
        simp only [o, List.count_eq_length_filter]
        congr 1; apply List.filter_congr; intro x hx; rcases h23 x hx with rfl | rfl <;> decide
      exact List.eq_replicate_iff.mpr ⟨hlen, fun x hx => by
        have hm := List.mem_filter.mp hx
        rcases h23 x hm.1 with rfl | rfl
        · simp [decide_odd_2] at hm
        · rfl⟩
    have he_eq : C.filter (fun x => decide (Even x)) = List.replicate e 2 := by
      have hlen : (C.filter (fun x => decide (Even x))).length = e := by
        simp only [e, List.count_eq_length_filter]
        congr 1; apply List.filter_congr; intro x hx; rcases h23 x hx with rfl | rfl <;> decide
      exact List.eq_replicate_iff.mpr ⟨hlen, fun x hx => by
        have hm := List.mem_filter.mp hx
        rcases h23 x hm.1 with rfl | rfl
        · rfl
        · simp [decide_even_3] at hm⟩
    rwa [ho_eq, he_eq] at h1
  have hC_len : C.length = o + e := by have := hC_perm_23.length_eq; simp at this; exact this
  have hC_sum : C.sum = 3 * o + 2 * e := by have := hC_perm_23.sum_eq; simp at this; omega
  have ho_eq_flt : (C.filter (fun x => decide (Odd x))).length = o := by
    simp only [o, List.count_eq_length_filter]
    congr 1; apply List.filter_congr; intro x hx; rcases h23 x hx with rfl | rfl <;> decide
  set m := (o - k) / 2
  have ho_eq : o = 2 * m + k := by omega
  have hs_eq : s = m := by omega
  have hm1 : 1 ≤ m := by omega
  set Lc := m + e + k
  by_cases hmod0 : ∃ kp, 1 ≤ kp ∧ kp ≤ k ∧ Lc ≤ f - kp ∧ Lc ≤ p - (k - kp) ∧ (f - kp - Lc) % 3 = 0
  · rcases hmod0 with ⟨kp, hkp1, hkp_le, hfl', hpl', hmod'⟩
    set f1 := f - kp; set p1 := p - (k - kp); set ep := (f1 - Lc) / 3
    set C_s := List.replicate m 3 ++ List.replicate (e + k) 2
    set C_o := List.replicate m 3 ++ List.replicate k 3 ++ List.replicate e 2
    set P_s := List.replicate ep 3
    set Q_s := List.replicate (m - ep) 3
    have hCle : List.Forall₂ (· ≤ ·) C_s C_o := by
      have h1 : List.replicate (e + k) 2 = List.replicate k 2 ++ List.replicate e 2 := by
        rw [Nat.add_comm, List.replicate_add]
      rw [show C_s = List.replicate m 3 ++ List.replicate k 2 ++ List.replicate e 2 by
        simp only [C_s, h1, List.append_assoc]]
      exact forall₂_append (forall₂_append (forall₂_le_refl _) (forall₂_replicate (by omega))) (forall₂_le_refl _)
    have hperm : C.Perm (C_o ++ P_s ++ Q_s) := by
      refine hC_perm_23.trans ?_
      have h1 : (List.replicate m 3 ++ List.replicate k 3 ++ List.replicate e 2 ++
          List.replicate ep 3 ++ List.replicate (m - ep) 3).Perm
          ((List.replicate m 3 ++ List.replicate k 3 ++ List.replicate ep 3 ++ List.replicate (m - ep) 3) ++
            List.replicate e 2) := by
        simp only [List.append_assoc]
        apply List.Perm.append_left; apply List.Perm.append_left
        rw [← List.append_assoc (List.replicate ep 3)]
        exact List.perm_append_comm
      refine List.Perm.trans ?_ h1.symm
      apply List.Perm.append_right
      rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add,
        show m + k + ep + (m - ep) = o by omega]
    have hC2L : HasC2List (f1 + p1 + s) f1 p1 s C_s P_s Q_s :=
      hasC2_of_CPQ_wt (by intro h; have := congrArg List.length h; simp [C_s] at this; omega)
        (fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · rw [(List.mem_replicate.mp h).2]; omega
          · rw [(List.mem_replicate.mp h).2])
        (fun x hx => by rw [(List.mem_replicate.mp hx).2]; omega)
        (fun x hx => by rw [(List.mem_replicate.mp hx).2]; omega)
        (fun hne => by rcases List.exists_mem_of_ne_nil _ hne with ⟨x, hx⟩
                       exact ⟨x, hx, by rw [(List.mem_replicate.mp hx).2]; exact ⟨1, by omega⟩⟩)
        (fun hne => by rcases List.exists_mem_of_ne_nil _ hne with ⟨x, hx⟩
                       exact ⟨x, hx, by rw [(List.mem_replicate.mp hx).2]; exact ⟨1, by omega⟩⟩)
        (by simp [C_s, P_s]; omega) (by simp [C_s, Q_s]; omega)
        (by simp [C_s, P_s, Q_s, List.filter_append, decide_odd_2, decide_odd_3]; omega)
        (by simp [C_s, P_s, Q_s]; omega) (by simp [C_s, P_s, Q_s]; omega)
    exact hasC2List_inc_toFaceAtGen_z1 (kp := kp) (kq := k - kp) hCle (forall₂_le_refl P_s) (forall₂_le_refl Q_s)
      hperm hkp1 (by simp) (by simp) (by omega) (by omega) (by omega) hd_eq
      (by simp [C_s, C_o]; omega) hC2L
  · have hk_eq2 : k = 2 := by
      by_contra hne
      have hk3 : 3 ≤ k := by omega
      by_cases hf3' : Lc + 3 ≤ f
      · by_cases hp3' : Lc + k - 1 ≤ p
        · by_cases hm1' : (f - 1 - Lc) % 3 = 0
          · exact hmod0 ⟨1, by omega, by omega, by omega, by omega, hm1'⟩
          · by_cases hm2' : (f - 2 - Lc) % 3 = 0
            · exact hmod0 ⟨2, by omega, by omega, by omega, by omega, hm2'⟩
            · exact hmod0 ⟨3, by omega, by omega, by omega, by omega, by omega⟩
        · exact hmod0 ⟨k - (p - Lc), by omega, by omega, by omega, by omega, by omega⟩
      · exact hmod0 ⟨2, by omega, by omega, by omega, by omega, by omega⟩
    subst hk_eq2
    have hmod_f : (f - Lc) % 3 = 0 := by
      by_cases hm1' : (f - 1 - Lc) % 3 = 0
      · exact (hmod0 ⟨1, by omega, by omega, by omega, by omega, hm1'⟩).elim
      · by_cases hm2' : (f - 2 - Lc) % 3 = 0
        · exact (hmod0 ⟨2, by omega, by omega, by omega, by omega, hm2'⟩).elim
        · omega
    set r := (f - Lc) / 3
    set C_s := List.replicate (m + 1) 3 ++ List.replicate e 2
    set P_s := 1 :: List.replicate (r - 1) 3
    set P_o := 3 :: List.replicate (r - 1) 3
    set Q_s := List.replicate (m + 1 - r) 3
    have hC2L : HasC2List ((f - 2) + p + s) (f - 2) p s C_s P_s Q_s :=
      hasC2_of_CPQ_wt (by intro h; have := congrArg List.length h; simp [C_s] at this)
        (fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · rw [(List.mem_replicate.mp h).2]; omega
          · rw [(List.mem_replicate.mp h).2])
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h
          · omega
          · rw [(List.mem_replicate.mp h).2]; omega)
        (fun x hx => by rw [(List.mem_replicate.mp hx).2]; omega)
        (fun _ => ⟨1, by simp [P_s], ⟨0, by omega⟩⟩)
        (fun hne => by rcases List.exists_mem_of_ne_nil _ hne with ⟨x, hx⟩
                       exact ⟨x, hx, by rw [(List.mem_replicate.mp hx).2]; exact ⟨1, by omega⟩⟩)
        (by simp [C_s, P_s]; omega) (by simp [C_s, Q_s]; omega)
        (by simp [C_s, P_s, Q_s, List.filter_append, decide_odd_2, decide_odd_3]; omega)
        (by simp [C_s, P_s, Q_s]; omega) (by simp [C_s, P_s, Q_s]; omega)
    have hperm : C.Perm (C_s ++ P_o ++ Q_s) := by
      refine hC_perm_23.trans ?_
      have hP : P_o = List.replicate r 3 := by
        rw [show r = (r - 1) + 1 by omega, List.replicate_succ]
      rw [hP]
      have h1 : (List.replicate (m + 1) 3 ++ List.replicate e 2 ++ List.replicate r 3 ++
          List.replicate (m + 1 - r) 3).Perm
          ((List.replicate (m + 1) 3 ++ List.replicate r 3 ++ List.replicate (m + 1 - r) 3) ++
            List.replicate e 2) := by
        simp only [List.append_assoc]
        apply List.Perm.append_left
        rw [← List.append_assoc (List.replicate r 3)]
        exact List.perm_append_comm
      refine List.Perm.trans ?_ h1.symm
      apply List.Perm.append_right
      rw [← List.replicate_add, ← List.replicate_add, show m + 1 + r + (m + 1 - r) = o by omega]
    exact hasC2List_inc_toFaceAtGen_z1 (kp := 2) (kq := 0) (forall₂_le_refl C_s)
      (List.Forall₂.cons (by omega) (forall₂_le_refl _)) (forall₂_le_refl Q_s)
      hperm (by omega) (by simp; omega) (by simp)
      (by omega) (by omega) (by omega) hd_eq (by simp [C_s, Q_s]; omega) hC2L

/-- Universal swapped `HasC2Leaves` corner `(f, 1 ∈ z)` for `k ≥ 2`, `3 ≤ f`, `2 ≤ p`: ZERO exceptions! -/
private lemma universal_hasC2Leaves_b1_k2 {d f p s k : ℕ} {C : List ℕ}
    (hf3 : 3 ≤ f) (hp2 : 2 ≤ p) (hk2 : 2 ≤ k)
    (hCne : C ≠ []) (hC2 : ∀ x ∈ C, 2 ≤ x)
    (hd_eq : f + p + s = d) (hsum : C.sum = d)
    (hcard : 2 * (C.length + s) + k = d) :
    HasFaceAtGen d f 1 (f ::ₘ p ::ₘ Multiset.replicate s 1)
      (1 ::ₘ (Multiset.replicate ((d - k) / 2) 2 + Multiset.replicate (k - 1) 1))
      (C : Multiset ℕ) := by
  have hC_pos : 1 ≤ C.length := List.length_pos_of_ne_nil hCne
  by_cases ho_le : (C.filter (fun x => decide (Odd x))).length ≤ k
  · by_cases hfl : C.length ≤ f - 1
    · by_cases hpl : C.length ≤ p
      · have hkp_ex : ∃ kp, 1 ≤ kp ∧ kp ≤ k ∧ C.length ≤ f - kp ∧ C.length ≤ p - (k - kp) := by
          by_cases hkf : k ≤ f - C.length
          · exact ⟨k, by omega, le_rfl, by omega, by omega⟩
          · exact ⟨f - C.length, by omega, by omega, by omega, by omega⟩
        rcases hkp_ex with ⟨kp, hkp1, hkp_le, hfl', hpl'⟩
        set kq := k - kp
        rcases hasC2Leaves_olek_ge_len (f1 := f - kp) (p1 := p - kq) (s := s) hCne hC2 hfl' hpl'
            (by omega) (by omega) ho_le with
          ⟨L_ev, hle, hdiff, hC2L⟩
        exact hasC2List_inc_toFaceAtGen_z1 (kp := kp) (kq := kq) hle List.Forall₂.nil List.Forall₂.nil
          (by simp) hkp1 (by simp) (by simp)
          (by omega) (by omega) (by omega) hd_eq (by simp; omega) hC2L
      · exact hasC2Leaves_olek_p_lt_len_b1 hf3 hp2 (by omega) hC2 hd_eq hsum hcard (by omega) ho_le
    · exact hasC2Leaves_olek_lt_len_b1 hf3 hp2 hk2 hC2 hd_eq hsum hcard (by omega) ho_le
  · have hk_lt : k < (C.filter (fun x => decide (Odd x))).length := by omega
    have hpar : Even ((C.filter (fun x => decide (Odd x))).length - k) := by
      have hmod := multiset_sum_mod2_eq_odd_card (C : Multiset ℕ)
      have hflt : ((C : Multiset ℕ).filter Odd).card = (C.filter (fun x => decide (Odd x))).length := by
        rw [Multiset.filter_coe, Multiset.coe_card]
      rw [Multiset.sum_coe, hsum, hflt] at hmod
      exact Nat.even_iff.mpr (by omega)
    rcases list_drop_k_odds (by omega) hC2 hk_lt hpar true with
      ⟨O_rem, E_orig, E_shr, hOE_p, hO_sort, hO_odd, hO_ev, hO_pos, hE_le, hE_ev, hE_diff, hev_in, hbig⟩
    set m := O_rem.length / 2
    set Lc := m + E_shr.length
    have hlen_tot : O_rem.length + E_shr.length = C.length := by
      rw [hE_le.length_eq, ← List.length_append, hOE_p.length_eq]
    have hsum_tot : O_rem.sum + E_shr.sum = d - k := by
      have h1 := hOE_p.sum_eq; rw [List.sum_append] at h1
      have h2 := forall₂_sum_le hE_le; omega
    by_cases hfl1 : f - 1 ≤ Lc
    · have hE_lt : E_shr.sum < E_orig.sum := by have := forall₂_sum_le hE_le; omega
      rcases forall₂_exists_lt_split hE_le hE_lt with ⟨a, b, Er, Er', hab_lt, hEp, hEop, hEr_le⟩
      rcases hasC2Leaves_caseA_split_E (f1 := f - 1) (by omega) hO_ev hO_pos hEp hEop (by omega) hEr_le hfl1 with
        ⟨Co, Ce, Qo, Qe, Ceo, Qeo, hOp, hEp', hEop', hCe_le, hQe_le, _, _, hdC1, hlen, hCo1, hCom, _⟩
      rcases hasC2Leaves_ogtk_caseA_build (f1 := f - 1) (p1 := p - (k - 1)) (s := s) (by omega)
        hO_odd hO_ev hE_ev hOp hEp' hEop' hlen hCo1 hCom (by omega) (by omega) with ⟨hperm, hC2L⟩
      have hsum_d : ((Co ++ Ceo).sum - (Co ++ Ce).sum) + ((Qo ++ Qeo).sum - (Qo ++ Qe).sum) = k := by
        have h1 := hEp'.sum_eq; have h2 := hEop'.sum_eq
        have h3 := forall₂_sum_le hCe_le; have h4 := forall₂_sum_le hQe_le
        simp only [List.sum_append] at h1 h2 ⊢; omega
      have hdQ : (Qo ++ Qeo).sum - (Qo ++ Qe).sum ≤ k - 1 := by
        have h3 := forall₂_sum_le hCe_le; simp only [List.sum_append] at hsum_d ⊢; omega
      exact hasC2List_inc_toFaceAtGen_z1 (kp := 1) (kq := k - 1) (forall₂_append (forall₂_le_refl _) hCe_le)
        List.Forall₂.nil (forall₂_append (forall₂_le_refl _) hQe_le) (hOE_p.symm.trans (by simpa using hperm))
        le_rfl (by simp) hdQ (by omega) (by omega) (by omega) hd_eq (by simpa using hsum_d) hC2L
    · by_cases hpl : p ≤ Lc
      · have hO_ne : O_rem ≠ [] := by intro h0; rw [h0] at hO_pos; simp at hO_pos
        rcases List.exists_mem_of_ne_nil O_rem hO_ne with ⟨u, hu⟩
        rcases hasC2Leaves_caseA_split_O hp2 hO_ev hO_pos hE_le hpl hu with
          ⟨Co, Ce, Qo, Qe, Ceo, Qeo, hOp, hEp', hEop', hCe_le, hQe_le, _, hlen, hCo1, hCom, _⟩
        rcases hasC2Leaves_ogtk_caseA_build (p1 := f - k) (s := s) hp2 hO_odd hO_ev hE_ev hOp hEp' hEop' hlen hCo1 hCom
          (by omega) (by omega) with ⟨hperm, hC2L⟩
        have hC2L' : HasC2List ((f - k) + p + s) (f - k) p s (Co ++ Ce) (Qo ++ Qe) [] := by
          have hsw := hC2L.swap_pq
          rwa [show p + (f - k) + s = (f - k) + p + s by omega] at hsw
        have hsum_d : ((Co ++ Ceo).sum - (Co ++ Ce).sum) + ((Qo ++ Qeo).sum - (Qo ++ Qe).sum) = k := by
          have h1 := hEp'.sum_eq; have h2 := hEop'.sum_eq
          have h3 := forall₂_sum_le hCe_le; have h4 := forall₂_sum_le hQe_le
          simp only [List.sum_append] at h1 h2 ⊢; omega
        exact hasC2List_inc_toFaceAtGen_z1 (kp := k) (kq := 0) (forall₂_append (forall₂_le_refl _) hCe_le)
          (forall₂_append (forall₂_le_refl _) hQe_le) List.Forall₂.nil (hOE_p.symm.trans (by simpa using hperm))
          (by omega) (by omega) (by simp) (by omega) (by omega) (by omega) hd_eq (by simpa using hsum_d) hC2L'
      · by_cases hge4 : ∃ x ∈ C, 4 ≤ x
        · have hE4 : ∃ y ∈ E_shr, 4 ≤ y := by
            rcases hge4 with ⟨x, hxC, hx4⟩
            by_cases hxev : Even x
            · exact ⟨x, hev_in x hxC hxev, hx4⟩
            · exact hbig rfl ⟨x, hxC, Nat.not_even_iff_odd.mp hxev, by
                rcases Nat.not_even_iff_odd.mp hxev with ⟨t, ht⟩; omega⟩
          have hkp_ex : ∃ kp, 1 ≤ kp ∧ kp ≤ k ∧ Lc ≤ f - kp ∧ Lc ≤ p - (k - kp) := by
            by_cases hkf : k ≤ f - Lc
            · exact ⟨k, by omega, le_rfl, by omega, by omega⟩
            · exact ⟨f - Lc, by omega, by omega, by omega, by omega⟩
          rcases hkp_ex with ⟨kp, hkp1, hkp_le, hfl', hpl'⟩
          set kq := k - kp
          rcases hasC2List_caseB_single hO_sort hO_odd hO_ev hO_pos hE_ev hE4
              (f1 := f - kp) (p1 := p - kq) (s := s) hfl' hpl' (by omega) (by omega) with
            ⟨ep, _, _, hC2L⟩ | ⟨ep, _, hC2L⟩
          · exact hasC2List_inc_toFaceAtGen_z1 (kp := kp) (kq := kq)
              (forall₂_append (forall₂_le_refl _) hE_le) (forall₂_le_refl _) (forall₂_le_refl _)
              (hOE_p.symm.trans (perm_caseB_rearrange O_rem E_orig m ep))
              hkp1 (by simp) (by simp) (by omega) (by omega) (by omega) hd_eq
              (by simp [List.sum_append]; omega) hC2L
          · exact hasC2List_inc_toFaceAtGen_z1 (kp := kp) (kq := kq)
              (forall₂_append (forall₂_le_refl _) hE_le) (forall₂_le_refl _) (forall₂_le_refl _)
              (hOE_p.symm.trans (perm_caseB_rearrange O_rem E_orig (m + 1) (ep + 1)))
              hkp1 (by simp) (by simp) (by omega) (by omega) (by omega) hd_eq
              (by simp [List.sum_append]; omega) hC2L
        · have hle3 : ∀ x ∈ C, x ≤ 3 := fun x hx => by
            by_contra hgt; exact hge4 ⟨x, hx, by omega⟩
          have h23 : ∀ x ∈ C, x = 2 ∨ x = 3 := fun x hx => by have := hC2 x hx; have := hle3 x hx; omega
          have hO_all3 : ∀ x ∈ O_rem, x = 3 := fun x hx => by
            have h1 := hO_odd x hx
            have h2 := h23 x (hOE_p.mem_iff.mp (List.mem_append.mpr (Or.inl hx)))
            omega
          have hO_sum : O_rem.sum = 3 * O_rem.length := by
            have h1 := list_length_mul_le_sum (L := O_rem) (a := 3) (fun x hx => by rw [hO_all3 x hx])
            have h2 := list_sum_le_length_mul (L := O_rem) (a := 3) (fun x hx => by rw [hO_all3 x hx])
            omega
          have hE_all2 : ∀ x ∈ E_shr, x = 2 := fun x hx => by
            have h1 := hE_ev x hx; rcases h1.1 with ⟨t, ht⟩
            have : x ≤ 3 := by
              rcases forall₂_mem_left_exists hE_le hx with ⟨b, hbE, hxb⟩
              have hbC : b ∈ C := hOE_p.mem_iff.mp (List.mem_append.mpr (Or.inr hbE))
              rcases h23 b hbC with rfl | rfl <;> omega
            omega
          have hE_sum : E_shr.sum = 2 * E_shr.length := by
            have h1 := list_length_mul_le_sum (L := E_shr) (a := 2) (fun x hx => by rw [hE_all2 x hx])
            have h2 := list_sum_le_length_mul (L := E_shr) (a := 2) (fun x hx => by rw [hE_all2 x hx])
            omega
          have hLc_eq : (C.count 3 - k) / 2 + C.count 2 + k = Lc := by
            have hc3 : C.count 3 = (C.filter (fun x => decide (Odd x))).length := by
              simp only [List.count_eq_length_filter]
              congr 1; apply List.filter_congr; intro x hx; rcases h23 x hx with rfl | rfl <;> decide
            have hc2 : C.count 2 = (C.filter (fun x => decide (Even x))).length := by
              simp only [List.count_eq_length_filter]
              congr 1; apply List.filter_congr; intro x hx; rcases h23 x hx with rfl | rfl <;> decide
            have hpart := (list_perm_partition_odd_even C).length_eq
            rw [List.length_append] at hpart
            have hcsum := (list_perm_partition_odd_even C).sum_eq
            rw [List.sum_append] at hcsum
            have ho_s : (C.filter (fun x => decide (Odd x))).sum = 3 * C.count 3 := by
              have ha : ∀ x ∈ C.filter (fun x => decide (Odd x)), x = 3 := fun x hx => by
                have hm := List.mem_filter.mp hx
                rcases h23 x hm.1 with rfl | rfl
                · simp [decide_odd_2] at hm
                · rfl
              have h1 := list_length_mul_le_sum (L := C.filter (fun x => decide (Odd x))) (a := 3) (fun x hx => by rw [ha x hx])
              have h2 := list_sum_le_length_mul (L := C.filter (fun x => decide (Odd x))) (a := 3) (fun x hx => by rw [ha x hx])
              omega
            have he_s : (C.filter (fun x => decide (Even x))).sum = 2 * C.count 2 := by
              have ha : ∀ x ∈ C.filter (fun x => decide (Even x)), x = 2 := fun x hx => by
                have hm := List.mem_filter.mp hx
                rcases h23 x hm.1 with rfl | rfl
                · rfl
                · simp [decide_even_3] at hm
              have h1 := list_length_mul_le_sum (L := C.filter (fun x => decide (Even x))) (a := 2) (fun x hx => by rw [ha x hx])
              have h2 := list_sum_le_length_mul (L := C.filter (fun x => decide (Even x))) (a := 2) (fun x hx => by rw [ha x hx])
              omega
            rcases hO_ev with ⟨r, hr⟩; omega
          exact hasC2Leaves_b1_k2_all_le3_caseB hk2 hC2 hle3 hd_eq hsum hcard hk_lt
            (by omega) (by omega)

/-- Strengthened universal swapped `HasC2Leaves` corner `(f, 1 ∈ z)` for `k = 1`, `3 ≤ f`, `2 ≤ p`
    (no `p ≤ f` restriction!): works whenever `o ≤ 1 ∧ C.length ≤ f - 1`, OR `o ≥ 3` and
    `(∃ x ∈ C, 4 ≤ x) ∨ f - 1 ≤ Lc ∨ p ≤ Lc` where `Lc = C.length - o / 2`. -/
private lemma universal_hasC2Leaves_b1_k1 {d f p s : ℕ} {C : List ℕ}
    (hf3 : 3 ≤ f) (hp2 : 2 ≤ p)
    (hCne : C ≠ []) (hC2 : ∀ x ∈ C, 2 ≤ x)
    (hd_eq : f + p + s = d) (hsum : C.sum = d)
    (hcard : 2 * (C.length + s) + 1 = d)
    (hcond :
      ((C.filter (fun x => decide (Odd x))).length ≤ 1 ∧ C.length ≤ f - 1) ∨
      (1 < (C.filter (fun x => decide (Odd x))).length ∧
        ((∃ x ∈ C, 4 ≤ x) ∨
         f - 1 ≤ C.length - (C.filter (fun x => decide (Odd x))).length / 2 ∨
         p ≤ C.length - (C.filter (fun x => decide (Odd x))).length / 2))) :
    HasFaceAtGen d f 1 (f ::ₘ p ::ₘ Multiset.replicate s 1)
      (1 ::ₘ (Multiset.replicate ((d - 1) / 2) 2 + Multiset.replicate 0 1))
      (C : Multiset ℕ) := by
  have hC_pos : 1 ≤ C.length := List.length_pos_of_ne_nil hCne
  by_cases ho_le : (C.filter (fun x => decide (Odd x))).length ≤ 1
  · have hfl : C.length ≤ f - 1 := by
      rcases hcond with ⟨_, hf⟩ | ⟨hgt, _⟩
      · exact hf
      · omega
    by_cases hpl : C.length ≤ p
    · rcases hasC2Leaves_olek_ge_len (f1 := f - 1) (p1 := p) (s := s) hCne hC2 hfl hpl
          (by omega) (by omega) ho_le with
        ⟨L_ev, hle, hdiff, hC2L⟩
      exact hasC2List_inc_toFaceAtGen_z1 (k := 1) (kp := 1) (kq := 0) hle List.Forall₂.nil List.Forall₂.nil
        (by simp) le_rfl (by simp) (by simp)
        (by omega) (by omega) (by omega) hd_eq (by simp; omega) hC2L
    · exact hasC2Leaves_olek_p_lt_len_b1 hf3 hp2 le_rfl hC2 hd_eq hsum hcard (by omega) ho_le
  · have hk_lt : 1 < (C.filter (fun x => decide (Odd x))).length := by omega
    have hpar : Even ((C.filter (fun x => decide (Odd x))).length - 1) := by
      have hmod := multiset_sum_mod2_eq_odd_card (C : Multiset ℕ)
      have hflt : ((C : Multiset ℕ).filter Odd).card = (C.filter (fun x => decide (Odd x))).length := by
        rw [Multiset.filter_coe, Multiset.coe_card]
      rw [Multiset.sum_coe, hsum, hflt] at hmod
      exact Nat.even_iff.mpr (by omega)
    rcases list_drop_k_odds le_rfl hC2 hk_lt hpar true with
      ⟨O_rem, E_orig, E_shr, hOE_p, hO_sort, hO_odd, hO_ev, hO_pos, hE_le, hE_ev, hE_diff, hev_in, hbig⟩
    set m := O_rem.length / 2
    set Lc := m + E_shr.length
    have hlen_tot : O_rem.length + E_shr.length = C.length := by
      rw [hE_le.length_eq, ← List.length_append, hOE_p.length_eq]
    have hsum_tot : O_rem.sum + E_shr.sum = d - 1 := by
      have h1 := hOE_p.sum_eq; rw [List.sum_append] at h1
      have h2 := forall₂_sum_le hE_le; omega
    have hLc_eq : Lc = C.length - (C.filter (fun x => decide (Odd x))).length / 2 := by
      have hO_len : O_rem.length = (C.filter (fun x => decide (Odd x))).length - 1 := by
        have h1 : (O_rem ++ E_orig).filter (fun x => decide (Odd x)) = O_rem ++ E_orig.filter (fun x => decide (Odd x)) := by
          rw [List.filter_append, List.filter_eq_self.mpr (fun x hx => decide_eq_true (hO_odd x hx).1)]
        have h2 : (C.filter (fun x => decide (Odd x))).length = ((O_rem ++ E_orig).filter (fun x => decide (Odd x))).length :=
          (hOE_p.symm.filter _).length_eq
        rw [h1, List.length_append] at h2
        have hE_o : (E_orig.filter (fun x => decide (Odd x))).length = 1 := by
          have h3 : (E_orig.filter (fun x => decide (Odd x))).length ≤ E_orig.sum - E_shr.sum := by
            clear * - hE_le hE_ev
            induction hE_le with
            | nil => simp
            | @cons a b l₁ l₂ hab _ ih =>
              have ha := hE_ev a (by simp)
              have ih' := ih (fun y hy => hE_ev y (by simp [hy]))
              have hsle := forall₂_sum_le ‹List.Forall₂ (· ≤ ·) l₁ l₂›
              simp only [List.filter_cons, List.sum_cons]
              by_cases ho : Odd b
              · simp only [decide_eq_true ho, ↓reduceIte, List.length_cons]
                rcases ha.1 with ⟨u, hu⟩; rcases ho with ⟨v, hv⟩; omega
              · simp only [decide_eq_false ho, Bool.false_eq_true, ↓reduceIte]; omega
          have h4 : Odd (E_orig.sum - E_shr.sum) := ⟨0, by omega⟩
          have hmodE := multiset_sum_mod2_eq_odd_card (E_orig : Multiset ℕ)
          have hfltE : ((E_orig : Multiset ℕ).filter Odd).card = (E_orig.filter (fun x => decide (Odd x))).length := by
            rw [Multiset.filter_coe, Multiset.coe_card]
          have hEs_ev : Even E_shr.sum := by
            clear * - hE_ev
            induction E_shr with
            | nil => exact ⟨0, rfl⟩
            | cons x xs ih =>
              rcases (hE_ev x (by simp)).1 with ⟨u, hu⟩
              rcases ih (fun y hy => hE_ev y (by simp [hy])) with ⟨v, hv⟩
              exact ⟨u + v, by simp; omega⟩
          rw [Multiset.sum_coe, hfltE] at hmodE
          rcases hEs_ev with ⟨v, hv⟩
          have hle_s := forall₂_sum_le hE_le; omega
        omega
      rcases hO_ev with ⟨r, hr⟩; dsimp only [Lc, m]; omega
    by_cases hfl1 : f - 1 ≤ Lc
    · have hE_lt : E_shr.sum < E_orig.sum := by have := forall₂_sum_le hE_le; omega
      rcases forall₂_exists_lt_split hE_le hE_lt with ⟨a, b, Er, Er', hab_lt, hEp, hEop, hEr_le⟩
      rcases hasC2Leaves_caseA_split_E (f1 := f - 1) (by omega) hO_ev hO_pos hEp hEop (by omega) hEr_le hfl1 with
        ⟨Co, Ce, Qo, Qe, Ceo, Qeo, hOp, hEp', hEop', hCe_le, hQe_le, _, _, hdC1, hlen, hCo1, hCom, _⟩
      rcases hasC2Leaves_ogtk_caseA_build (f1 := f - 1) (p1 := p) (s := s) (by omega)
        hO_odd hO_ev hE_ev hOp hEp' hEop' hlen hCo1 hCom (by omega) (by omega) with ⟨hperm, hC2L⟩
      have hsum_d : ((Co ++ Ceo).sum - (Co ++ Ce).sum) + ((Qo ++ Qeo).sum - (Qo ++ Qe).sum) = 1 := by
        have h1 := hEp'.sum_eq; have h2 := hEop'.sum_eq
        have h3 := forall₂_sum_le hCe_le; have h4 := forall₂_sum_le hQe_le
        simp only [List.sum_append] at h1 h2 ⊢; omega
      have hdQ : (Qo ++ Qeo).sum - (Qo ++ Qe).sum ≤ 0 := by
        have h3 := forall₂_sum_le hCe_le; simp only [List.sum_append] at hsum_d ⊢; omega
      exact hasC2List_inc_toFaceAtGen_z1 (k := 1) (kp := 1) (kq := 0) (forall₂_append (forall₂_le_refl _) hCe_le)
        List.Forall₂.nil (forall₂_append (forall₂_le_refl _) hQe_le) (hOE_p.symm.trans (by simpa using hperm))
        le_rfl (by simp) hdQ (by omega) (by omega) (by omega) hd_eq (by simpa using hsum_d) hC2L
    · by_cases hpl : p ≤ Lc
      · have hO_ne : O_rem ≠ [] := by intro h0; rw [h0] at hO_pos; simp at hO_pos
        rcases List.exists_mem_of_ne_nil O_rem hO_ne with ⟨u, hu⟩
        rcases hasC2Leaves_caseA_split_O hp2 hO_ev hO_pos hE_le hpl hu with
          ⟨Co, Ce, Qo, Qe, Ceo, Qeo, hOp, hEp', hEop', hCe_le, hQe_le, _, hlen, hCo1, hCom, _⟩
        rcases hasC2Leaves_ogtk_caseA_build (p1 := f - 1) (s := s) hp2 hO_odd hO_ev hE_ev hOp hEp' hEop' hlen hCo1 hCom
          (by omega) (by omega) with ⟨hperm, hC2L⟩
        have hC2L' : HasC2List ((f - 1) + p + s) (f - 1) p s (Co ++ Ce) (Qo ++ Qe) [] := by
          have hsw := hC2L.swap_pq
          rwa [show p + (f - 1) + s = (f - 1) + p + s by omega] at hsw
        have hsum_d : ((Co ++ Ceo).sum - (Co ++ Ce).sum) + ((Qo ++ Qeo).sum - (Qo ++ Qe).sum) = 1 := by
          have h1 := hEp'.sum_eq; have h2 := hEop'.sum_eq
          have h3 := forall₂_sum_le hCe_le; have h4 := forall₂_sum_le hQe_le
          simp only [List.sum_append] at h1 h2 ⊢; omega
        exact hasC2List_inc_toFaceAtGen_z1 (k := 1) (kp := 1) (kq := 0) (forall₂_append (forall₂_le_refl _) hCe_le)
          (forall₂_append (forall₂_le_refl _) hQe_le) List.Forall₂.nil (hOE_p.symm.trans (by simpa using hperm))
          le_rfl (by omega) (by simp) (by omega) (by omega) (by omega) hd_eq (by simpa using hsum_d) hC2L'
      · have hge4 : ∃ x ∈ C, 4 ≤ x := by
          rcases hcond with ⟨hle1, _⟩ | ⟨_, h4 | hf' | hp'⟩
          · omega
          · exact h4
          · omega
          · omega
        have hE4 : ∃ y ∈ E_shr, 4 ≤ y := by
          rcases hge4 with ⟨x, hxC, hx4⟩
          by_cases hxev : Even x
          · exact ⟨x, hev_in x hxC hxev, hx4⟩
          · exact hbig rfl ⟨x, hxC, Nat.not_even_iff_odd.mp hxev, by
              rcases Nat.not_even_iff_odd.mp hxev with ⟨t, ht⟩; omega⟩
        rcases hasC2List_caseB_single hO_sort hO_odd hO_ev hO_pos hE_ev hE4
            (f1 := f - 1) (p1 := p) (s := s) (by omega) (by omega) (by omega) (by omega) with
          ⟨ep, _, _, hC2L⟩ | ⟨ep, _, hC2L⟩
        · exact hasC2List_inc_toFaceAtGen_z1 (k := 1) (kp := 1) (kq := 0)
            (forall₂_append (forall₂_le_refl _) hE_le) (forall₂_le_refl _) (forall₂_le_refl _)
            (hOE_p.symm.trans (perm_caseB_rearrange O_rem E_orig m ep))
            le_rfl (by simp) (by simp) (by omega) (by omega) (by omega) hd_eq
            (by simp [List.sum_append]; omega) hC2L
        · exact hasC2List_inc_toFaceAtGen_z1 (k := 1) (kp := 1) (kq := 0)
            (forall₂_append (forall₂_le_refl _) hE_le) (forall₂_le_refl _) (forall₂_le_refl _)
            (hOE_p.symm.trans (perm_caseB_rearrange O_rem E_orig (m + 1) (ep + 1)))
            le_rfl (by simp) (by simp) (by omega) (by omega) (by omega) hd_eq
            (by simp [List.sum_append]; omega) hC2L

/-! ### Section 2B (2-Face Gluing for `b ≤ 2`): Pure Flower (`2A-1`) and Prefix-Split (`2B`) -/

/-- Pure-flower `HasFaceAtGen` builder for `c = (v, 2^a)`, `b = (2^((d-k)/2), 1^k)`:
    covers `(f = 1, k ≥ 1, v ≥ 3)`, `(f ≥ 2, k ≥ 1)`, and `(f ≥ 1, k = 0, a + 1 ≤ f, a + 1 ≤ p)`. -/
private lemma hasFaceAtGen_pure_flower {d f p s k a v : ℕ}
    (hf1 : 1 ≤ f) (hp2 : 2 ≤ p) (hv : v = 2 + 2 * s + k)
    (hd_eq : f + p + s = d) (hsum : v + 2 * a = d)
    (hmode : (f = 1 ∧ 1 ≤ k) ∨ (2 ≤ f ∧ 1 ≤ k) ∨ (k = 0 ∧ a + 1 ≤ f ∧ a + 1 ≤ p)) :
    HasFaceAtGen d f v (f ::ₘ p ::ₘ Multiset.replicate s 1)
      (v ::ₘ Multiset.replicate a 2)
      (Multiset.replicate ((d - k) / 2) 2 + Multiset.replicate k 1) := by
  rcases hmode with ⟨rfl, hk1⟩ | ⟨hf2, hk1⟩ | ⟨rfl, haf, hap⟩
  · -- `f = 1, k ≥ 1`: `universal_multiTree_digonAt` (swapped: `b_rem = replicate a 2`, `c_m = 2^r + 1^k`)
    set r := (d - k) / 2
    have hdr : 2 * r + k = d := by dsimp only [r]; omega
    set b_rem := Multiset.replicate a 2
    set c_m := Multiset.replicate r 2 + Multiset.replicate k 1
    have hcard_n : b_rem.card + 1 + c_m.card = p + 1 := by
      simp only [b_rem, c_m, Multiset.card_add, Multiset.card_replicate]; omega
    have hc_ne : c_m ≠ 0 := by
      intro h0; have := congrArg Multiset.card h0
      simp only [c_m, Multiset.card_add, Multiset.card_replicate, Multiset.card_zero] at this; omega
    have hgcd1 : ((v ::ₘ b_rem) + c_m).gcd = 1 := by
      have h1in : 1 ∈ (v ::ₘ b_rem) + c_m :=
        Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
      exact Nat.dvd_one.mp (Multiset.gcd_dvd h1in)
    have hmt : HasMultiTreeDigonAt d (v ::ₘ b_rem) c_m v :=
      universal_multiTree_digonAt (p + 1) hcard_n hc_ne (by omega)
        (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; omega)
        (fun y hy => by
          rcases Multiset.mem_add.mp hy with h1 | h2
          · rw [(Multiset.mem_replicate.mp h1).2]; omega
          · rw [(Multiset.mem_replicate.mp h2).2]; omega)
        (by simp [b_rem]; omega)
        (by simp [c_m]; omega)
        (by omega)
        (by rw [hgcd1]; omega)
        (Or.inl (by omega))
    have hfg := hmt.toFaceAtGen (by
      simp only [Multiset.card_cons, b_rem, c_m, Multiset.card_add, Multiset.card_replicate]; omega)
    have hfc1 : (v ::ₘ b_rem).card + c_m.card - 1 = p := by
      simp only [Multiset.card_cons, b_rem, c_m, Multiset.card_add, Multiset.card_replicate]; omega
    have hfc2 : d - ((v ::ₘ b_rem).card + c_m.card) = s := by
      simp only [Multiset.card_cons, b_rem, c_m, Multiset.card_add, Multiset.card_replicate]; omega
    rwa [hfc1, hfc2] at hfg
  · -- `f ≥ 2, k ≥ 1`: `universal_hasC2Leaves_any_c` (never hits `(9, 4, 4, 1, 1, [3, 3, 3])`!)
    have hC2 := universal_hasC2Leaves_any_c (d := d) (f := f) (p := p) (s := s) (k := k)
      (v0 := v) (Cr := List.replicate a 2) hf2 hp2 hk1 (by omega)
      (fun x hx => by rw [(List.mem_replicate.mp hx).2]) hd_eq
      (by simp; omega) (by simp; omega)
      (by
        rintro ⟨hd9, hf4, hp4, hs1, hk_eq1, hall3⟩
        have hv3 : v = 3 := hall3 v (by simp)
        omega)
    simpa only [Multiset.coe_replicate] using hC2
  · -- `k = 0, a + 1 ≤ f, a + 1 ≤ p`: `hasC2_cycle (a + 1)` + `add_loops_C_head` on `p` and `q`!
    have hcyc := hasC2_cycle (a + 1) (by omega)
    have hrep : List.replicate (a + 1) 2 = 2 :: List.replicate a 2 := List.replicate_succ
    rw [hrep] at hcyc
    set mp := f - (a + 1)
    set mq := p - (a + 1)
    have h1 := hcyc.add_loops_C_head mp
    have h2 := h1.swap_pq.add_loops_C_head mq |>.swap_pq
    have hd' : 2 * (a + 1) + 2 * mp + 2 * mq = d := by dsimp only [mp, mq]; omega
    have hf' : a + 1 + mp = f := by dsimp only [mp]; omega
    have hp' : a + 1 + mq = p := by dsimp only [mq]; omega
    have hs' : 0 + mp + mq = s := by dsimp only [mp, mq]; omega
    have hv' : 2 + 2 * mp + 2 * mq = v := by dsimp only [mp, mq]; omega
    have hfg := h2.toFaceAtGen_p
    rw [hf', hp', hs', hv'] at hfg
    have hfg' := hasFaceAtGen_cast hd' hfg
    simpa only [hd', List.append_nil, Multiset.coe_replicate, Nat.sub_zero, Multiset.replicate_zero, add_zero] using hfg'

/-- Glue two pure-flower `HasFaceAtGen` realizations (`v1 + v2 = v`, `f1 + f2 = t`) into a full
    realization for `c = v ::ₘ replicate a 2` (`b = 2^r + 1^b1`). -/
private lemma glue_pure_flowers {d p q t s b1 a v f1 f2 s1 s2 k1 k2 a1 a2 v1 v2 : ℕ}
    (hf_eq : f1 + f2 = t) (hs_eq : s1 + s2 = s) (hk_eq : k1 + k2 = b1)
    (ha_eq : a1 + a2 = a) (hv_eq : v1 + v2 = v)
    (hd1_eq : f1 + p + s1 = v1 + 2 * a1) (hd2_eq : f2 + q + s2 = v2 + 2 * a2)
    (hd_eq : p + q + t + s = d) (hcard_d : 2 * (a + 1 + s) + b1 + 2 = d)
    (h1 : HasFaceAtGen (v1 + 2 * a1) f1 v1 (f1 ::ₘ p ::ₘ Multiset.replicate s1 1)
      (v1 ::ₘ Multiset.replicate a1 2)
      (Multiset.replicate (((v1 + 2 * a1) - k1) / 2) 2 + Multiset.replicate k1 1))
    (h2 : HasFaceAtGen (v2 + 2 * a2) f2 v2 (f2 ::ₘ q ::ₘ Multiset.replicate s2 1)
      (v2 ::ₘ Multiset.replicate a2 2)
      (Multiset.replicate (((v2 + 2 * a2) - k2) / 2) 2 + Multiset.replicate k2 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = v ::ₘ Multiset.replicate a 2 ∧ x * y * z = 1 ∧ Transitive x y z := by
  have hg := glue_faceAtGen_faceAtGen h1 h2
  have hd_tot : (v1 + 2 * a1) + (v2 + 2 * a2) = d := by omega
  have hg' := hasFaceAtGen_cast hd_tot hg
  rcases hasFaceAtGen_to_realizable hg' with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hax : (f1 + f2) ::ₘ ((p ::ₘ Multiset.replicate s1 1) + (q ::ₘ Multiset.replicate s2 1)) =
      p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 := by
    rw [hf_eq, show s = s1 + s2 from hs_eq.symm, Multiset.replicate_add]
    simp only [← Multiset.singleton_add]; abel
  have hcy : (v1 + v2) ::ₘ (Multiset.replicate a1 2 + Multiset.replicate a2 2) =
      v ::ₘ Multiset.replicate a 2 := by
    rw [hv_eq, ← Multiset.replicate_add, ha_eq]
  have hbz : (Multiset.replicate (((v1 + 2 * a1) - k1) / 2) 2 + Multiset.replicate k1 1) +
      (Multiset.replicate (((v2 + 2 * a2) - k2) / 2) 2 + Multiset.replicate k2 1) =
      Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 := by
    have hr1 : ((v1 + 2 * a1) - k1) / 2 + ((v2 + 2 * a2) - k2) / 2 = (d - b1) / 2 := by
      have hs1 : 2 * (((v1 + 2 * a1) - k1) / 2) + k1 = v1 + 2 * a1 := by
        have h : (Multiset.replicate (((v1 + 2 * a1) - k1) / 2) 2 + Multiset.replicate k1 1).sum = v1 + 2 * a1 := by
          rcases hasFaceAtGen_to_realizable h1 with ⟨_, _, z1, _, _, hfz1, _, _⟩
          have hs := fullCycleType_sum_eq z1; rw [hfz1] at hs; exact hs
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at h; omega
      have hs2 : 2 * (((v2 + 2 * a2) - k2) / 2) + k2 = v2 + 2 * a2 := by
        have h : (Multiset.replicate (((v2 + 2 * a2) - k2) / 2) 2 + Multiset.replicate k2 1).sum = v2 + 2 * a2 := by
          rcases hasFaceAtGen_to_realizable h2 with ⟨_, _, z2, _, _, hfz2, _, _⟩
          have hs := fullCycleType_sum_eq z2; rw [hfz2] at hs; exact hs
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at h; omega
      omega
    calc (Multiset.replicate (((v1 + 2 * a1) - k1) / 2) 2 + Multiset.replicate k1 1) +
            (Multiset.replicate (((v2 + 2 * a2) - k2) / 2) 2 + Multiset.replicate k2 1)
        = (Multiset.replicate (((v1 + 2 * a1) - k1) / 2) 2 + Multiset.replicate (((v2 + 2 * a2) - k2) / 2) 2) +
            (Multiset.replicate k1 1 + Multiset.replicate k2 1) := by abel
      _ = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 := by
          rw [← Multiset.replicate_add, ← Multiset.replicate_add, hr1, hk_eq]
  rw [hax] at hfx; rw [hcy] at hfy; rw [hbz] at hfz
  exact realizable_swap_bc ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

/-- Complete Case 0 (`c = v ::ₘ replicate a 2`, single element `≥ 3`) for `b ≤ 2`, `1 ≤ s`, `1 ≤ b1`. -/
private lemma realizable_h1_b_le2_flower {d p q t s b1 a v : ℕ}
    (hp2 : 2 ≤ p) (hpq_le : p ≤ q) (hqt_le : q ≤ t) (hq3 : 3 ≤ q)
    (hs1 : 1 ≤ s) (hb1 : 1 ≤ b1) (ha3 : 3 ≤ a)
    (hd_eq : p + q + t + s = d) (hsum : v + 2 * a = d)
    (hcard_d : 2 * (a + 1 + s) + b1 + 2 = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = v ::ₘ Multiset.replicate a 2 ∧ x * y * z = 1 ∧ Transitive x y z := by
  have _ := ha3
  have hv_eq : v = 4 + 2 * s + b1 := by omega
  by_cases hb1_2 : 2 ≤ b1
  · set target := p - 2
    set a1 := min a (target / 2)
    set rem := target - 2 * a1
    set s1 := min s rem
    set k1 := 1 + (rem - s1)
    have hrem_le : rem ≤ s + (b1 - 2) := by
      dsimp only [rem, a1, target]
      by_cases h : target / 2 ≤ a
      · rw [min_eq_right h]; omega
      · rw [min_eq_left (by omega)]; omega
    have hk1_b : 1 ≤ k1 ∧ k1 ≤ b1 - 1 := by dsimp only [k1, s1]; omega
    have ha1_le : a1 ≤ a := Nat.min_le_left _ _
    have hs1_le : s1 ≤ s := Nat.min_le_left _ _
    have hsum_t : 2 * a1 + s1 + (k1 - 1) = p - 2 := by dsimp only [k1, s1, rem, a1, target]; omega
    set v1 := 2 + 2 * s1 + k1
    set v2 := 2 + 2 * (s - s1) + (b1 - k1)
    have hM1 := hasFaceAtGen_pure_flower (d := v1 + 2 * a1) (f := 1) (p := p) (s := s1) (k := k1)
      (a := a1) (v := v1) le_rfl hp2 rfl (by dsimp only [v1]; omega) rfl (Or.inl ⟨rfl, by omega⟩)
    have hM2 := hasFaceAtGen_pure_flower (d := v2 + 2 * (a - a1)) (f := t - 1) (p := q)
      (s := s - s1) (k := b1 - k1) (a := a - a1) (v := v2) (by omega) (by omega) rfl
      (by dsimp only [v2]; omega) rfl (Or.inr (Or.inl ⟨by omega, by omega⟩))
    exact glue_pure_flowers (f1 := 1) (f2 := t - 1) (s1 := s1) (s2 := s - s1)
      (k1 := k1) (k2 := b1 - k1) (a1 := a1) (a2 := a - a1) (v1 := v1) (v2 := v2)
      (by omega) (by omega) (by omega) (by omega) (by dsimp only [v1, v2]; omega)
      (by dsimp only [v1]; omega) (by dsimp only [v2]; omega) hd_eq hcard_d hM1 hM2
  · have hb1_eq : b1 = 1 := by omega
    subst hb1_eq
    have hp_le_as : p ≤ a + s + 1 := by omega
    let a1 := if p - 1 ≤ a then (if p + 1 ≤ t then p - 1 else p - 2) else a
    let s1 := p - 1 - a1
    have ha1_le : a1 ≤ a := by dsimp only [a1]; split_ifs <;> omega
    have ha1_p : a1 + 1 ≤ p := by dsimp only [a1]; split_ifs <;> omega
    have hs1_le : s1 ≤ s := by dsimp only [s1, a1]; split_ifs <;> omega
    set f1 := a1 + 1
    have hf2_pos : 1 ≤ t - f1 := by dsimp only [f1, a1]; split_ifs <;> omega
    set v1 := 2 + 2 * s1
    set v2 := 3 + 2 * (s - s1)
    have hM1 := hasFaceAtGen_pure_flower (d := v1 + 2 * a1) (f := f1) (p := p) (s := s1) (k := 0)
      (a := a1) (v := v1) (by omega) hp2 (by dsimp only [v1]; omega)
      (by dsimp only [f1, v1, s1]; omega) rfl (Or.inr (Or.inr ⟨rfl, le_rfl, ha1_p⟩))
    have hM2 := hasFaceAtGen_pure_flower (d := v2 + 2 * (a - a1)) (f := t - f1) (p := q)
      (s := s - s1) (k := 1) (a := a - a1) (v := v2) hf2_pos (by omega) (by dsimp only [v2]; omega)
      (by dsimp only [f1, v2, s1]; omega) rfl
      (if h1 : t - f1 = 1 then Or.inl ⟨h1, le_rfl⟩ else Or.inr (Or.inl ⟨by omega, le_rfl⟩))
    exact glue_pure_flowers (f1 := f1) (f2 := t - f1) (s1 := s1) (s2 := s - s1)
      (k1 := 0) (k2 := 1) (a1 := a1) (a2 := a - a1) (v1 := v1) (v2 := v2)
      (by omega) (by omega) (by omega) (by omega) (by dsimp only [v1, v2]; omega)
      (by dsimp only [f1, v1, s1]; omega) (by dsimp only [f1, v2, s1]; omega) hd_eq hcard_d hM1 hM2

/-- Glue two swapped `HasC2Leaves` `(f_i, 1 ∈ b)` maps (`1 + 1 = 2 in b`, `f1 + f2 = t`, `k1 + k2 = b1 + 2`). -/
private lemma glue_2B_b1 {d p q t s b1 f1 f2 s1 s2 k1 k2 : ℕ} {C1 C2 : List ℕ} {c : Multiset ℕ}
    (hf_eq : f1 + f2 = t) (hs_eq : s1 + s2 = s) (hk_eq : k1 + k2 = b1 + 2)
    (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2)
    (hd1_eq : f1 + p + s1 = C1.sum) (hd2_eq : f2 + q + s2 = C2.sum)
    (hc1 : 2 * (C1.length + s1) + k1 = C1.sum) (hc2 : 2 * (C2.length + s2) + k2 = C2.sum)
    (hperm : ((C1 ++ C2 : List ℕ) : Multiset ℕ) = c)
    (hd_eq : p + q + t + s = d)
    (h1 : HasFaceAtGen C1.sum f1 1 (f1 ::ₘ p ::ₘ Multiset.replicate s1 1)
      (1 ::ₘ (Multiset.replicate ((C1.sum - k1) / 2) 2 + Multiset.replicate (k1 - 1) 1)) (C1 : Multiset ℕ))
    (h2 : HasFaceAtGen C2.sum f2 1 (f2 ::ₘ q ::ₘ Multiset.replicate s2 1)
      (1 ::ₘ (Multiset.replicate ((C2.sum - k2) / 2) 2 + Multiset.replicate (k2 - 1) 1)) (C2 : Multiset ℕ)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
  have hg := glue_faceAtGen_faceAtGen h1 h2
  have hd_tot : C1.sum + C2.sum = d := by omega
  have hg' := hasFaceAtGen_cast hd_tot hg
  rcases hasFaceAtGen_to_realizable hg' with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hax : (f1 + f2) ::ₘ ((p ::ₘ Multiset.replicate s1 1) + (q ::ₘ Multiset.replicate s2 1)) =
      p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 := by
    rw [hf_eq, show s = s1 + s2 from hs_eq.symm, Multiset.replicate_add]
    simp only [← Multiset.singleton_add]; abel
  have hby : (1 + 1) ::ₘ ((Multiset.replicate ((C1.sum - k1) / 2) 2 + Multiset.replicate (k1 - 1) 1) +
      (Multiset.replicate ((C2.sum - k2) / 2) 2 + Multiset.replicate (k2 - 1) 1)) =
      Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 := by
    have hr : 1 + (C1.sum - k1) / 2 + (C2.sum - k2) / 2 = (d - b1) / 2 := by omega
    have hk : (k1 - 1) + (k2 - 1) = b1 := by omega
    calc (2 : ℕ) ::ₘ ((Multiset.replicate ((C1.sum - k1) / 2) 2 + Multiset.replicate (k1 - 1) 1) +
            (Multiset.replicate ((C2.sum - k2) / 2) 2 + Multiset.replicate (k2 - 1) 1))
        = (Multiset.replicate 1 2 + Multiset.replicate ((C1.sum - k1) / 2) 2 +
            Multiset.replicate ((C2.sum - k2) / 2) 2) +
            (Multiset.replicate (k1 - 1) 1 + Multiset.replicate (k2 - 1) 1) := by
          simp only [Multiset.replicate_one, ← Multiset.singleton_add]; abel
      _ = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 := by
          rw [← Multiset.replicate_add, ← Multiset.replicate_add, ← Multiset.replicate_add, hr, hk]
  have hcz : (C1 : Multiset ℕ) + (C2 : Multiset ℕ) = c := by
    rw [Multiset.coe_add, hperm]
  rw [hax] at hfx; rw [hby] at hfy; rw [hcz] at hfz
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

/-- Helper for pure `{2, 3}` fast `2B` case (a): `p - 1 ≤ e ∧ p + 4 ≤ t` (`C1 = [3, 2^(p-1)]`). -/
private lemma realizable_2B_23_caseA {d p q t s b1 o e : ℕ}
    (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hb1 : 1 ≤ b1)
    (ho_eq : o = 2 * s + b1 + 2)
    (hd_eq : p + q + t + s = d) (hsum : 3 * o + 2 * e = d)
    (hep : p - 1 ≤ e) (hpt4 : p + 4 ≤ t) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate o 3 + Multiset.replicate e 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h23_mem : ∀ (a b : ℕ) (x : ℕ), x ∈ List.replicate a 3 ++ List.replicate b 2 → 2 ≤ x := fun a b x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · rw [(List.mem_replicate.mp h1).2]; omega
    · rw [(List.mem_replicate.mp h2).2]
  have h23_odd : ∀ (a b : ℕ), ((List.replicate a 3 ++ List.replicate b 2).filter (fun x => decide (Odd x))).length = a := by
    intro a b; simp [List.filter_append, decide_odd_2, decide_odd_3]
  set C1 := List.replicate 1 3 ++ List.replicate (p - 1) 2
  set C2 := List.replicate (o - 1) 3 ++ List.replicate (e - (p - 1)) 2
  have hperm : ((C1 ++ C2 : List ℕ) : Multiset ℕ) = Multiset.replicate o 3 + Multiset.replicate e 2 := by
    simp only [C1, C2, ← Multiset.coe_add, Multiset.coe_replicate]
    calc (Multiset.replicate 1 3 + Multiset.replicate (p - 1) 2) +
            (Multiset.replicate (o - 1) 3 + Multiset.replicate (e - (p - 1)) 2)
        = (Multiset.replicate 1 3 + Multiset.replicate (o - 1) 3) +
            (Multiset.replicate (p - 1) 2 + Multiset.replicate (e - (p - 1)) 2) := by abel
      _ = Multiset.replicate o 3 + Multiset.replicate e 2 := by
          rw [← Multiset.replicate_add, ← Multiset.replicate_add,
            show 1 + (o - 1) = o by omega, show (p - 1) + (e - (p - 1)) = e by omega]
  have hM1 := universal_hasC2Leaves_b1_k1 (d := C1.sum) (f := p + 1) (p := p) (s := 0) (C := C1)
    (by omega) hp2 (by intro h; have := congrArg List.length h; simp [C1] at this)
    (h23_mem 1 (p - 1)) (by simp [C1]; omega) rfl (by simp [C1]; omega)
    (Or.inl ⟨by rw [h23_odd], by simp [C1]; omega⟩)
  have hM2 := universal_hasC2Leaves_b1_k2 (d := C2.sum) (f := t - (p + 1)) (p := q) (s := s) (k := b1 + 1) (C := C2)
    (by omega) (by omega) (by omega) (by intro h; have := congrArg List.length h; simp [C2] at this; omega)
    (h23_mem (o - 1) (e - (p - 1))) (by simp [C2]; omega) rfl (by simp [C2]; omega)
  exact glue_2B_b1 (f1 := p + 1) (f2 := t - (p + 1)) (s1 := 0) (s2 := s) (k1 := 1) (k2 := b1 + 1)
    (by omega) (by omega) (by omega) le_rfl (by omega)
    (by simp [C1]; omega) (by simp [C2]; omega) (by simp [C1]; omega) (by simp [C2]; omega)
    hperm hd_eq hM1 hM2

/-- Pure `{2, 3}` fast `2B` cases (works for `s ≥ 0`!):
    (a) `e ≥ p - 1 ∧ p + 4 ≤ t` (`C1 = [3, 2^(p-1)]`),
    (b) `1 ≤ s ∧ p + q ≤ s + 3 ∧ 3 ≤ p` (`C1 = [3^(p-1)]` or `[3^(p-2), 2]`),
    (c) `s = 0 ∧ p + q ≤ o + e + 1` (for `b3 = 1` reduction). -/
private lemma realizable_h1_b_le2_2B_23_fast {d p q t s b1 o e : ℕ}
    (hp2 : 2 ≤ p) (hpq_le : p ≤ q) (hqt_le : q ≤ t) (hq3 : 3 ≤ q)
    (hb1 : 1 ≤ b1) (he1 : 1 ≤ e)
    (ho_eq : o = 2 * s + b1 + 2)
    (hd_eq : p + q + t + s = d) (hsum : 3 * o + 2 * e = d)
    (hfast : (p - 1 ≤ e ∧ p + 4 ≤ t) ∨ (1 ≤ s ∧ p + q ≤ s + 3) ∨ (s = 0 ∧ p + q ≤ o + e + 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate o 3 + Multiset.replicate e 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hrep_perm : ∀ o1 o2 e1 e2 : ℕ, o1 + o2 = o → e1 + e2 = e →
      (((List.replicate o1 3 ++ List.replicate e1 2) ++ (List.replicate o2 3 ++ List.replicate e2 2) : List ℕ) : Multiset ℕ) =
        Multiset.replicate o 3 + Multiset.replicate e 2 := by
    intro o1 o2 e1 e2 ho he
    simp only [← Multiset.coe_add, Multiset.coe_replicate]
    calc (Multiset.replicate o1 3 + Multiset.replicate e1 2) +
            (Multiset.replicate o2 3 + Multiset.replicate e2 2)
        = (Multiset.replicate o1 3 + Multiset.replicate o2 3) +
            (Multiset.replicate e1 2 + Multiset.replicate e2 2) := by abel
      _ = Multiset.replicate o 3 + Multiset.replicate e 2 := by
          rw [← Multiset.replicate_add, ← Multiset.replicate_add, ho, he]
  have h23_mem : ∀ (a b : ℕ) (x : ℕ), x ∈ List.replicate a 3 ++ List.replicate b 2 → 2 ≤ x := fun a b x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · rw [(List.mem_replicate.mp h1).2]; omega
    · rw [(List.mem_replicate.mp h2).2]
  have h23_odd : ∀ (a b : ℕ), ((List.replicate a 3 ++ List.replicate b 2).filter (fun x => decide (Odd x))).length = a := by
    intro a b; simp [List.filter_append, decide_odd_2, decide_odd_3]
  rcases hfast with ⟨hep, hpt4⟩ | ⟨hs1, hpqs⟩ | ⟨rfl, hpqL⟩
  · exact realizable_2B_23_caseA hp2 hq3 hb1 ho_eq hd_eq hsum hep hpt4
  · -- (b) `1 ≤ s, p + q ≤ s + 3`: if `p = 2` then `e ≥ 1 = p - 1` and `t ≥ p + 4`.
    by_cases hp2_eq : p = 2
    · exact realizable_2B_23_caseA hp2 hq3 hb1 ho_eq hd_eq hsum (by omega) (by omega)
    · have hp3 : 3 ≤ p := by omega
      let o1 := if Odd p then p - 1 else p - 2
      let e1 := if Odd p then 0 else 1
      have ho1_ev : Even o1 ∧ 2 ≤ o1 ∧ o1 ≤ p - 1 := by
        dsimp only [o1]; by_cases ho : Odd p
        · rw [if_pos ho]; rcases ho with ⟨k, hk⟩; exact ⟨⟨k, by omega⟩, by omega, le_rfl⟩
        · rw [if_neg ho]; rcases Nat.not_odd_iff_even.mp ho with ⟨k, hk⟩; exact ⟨⟨k - 1, by omega⟩, by omega, by omega⟩
      have he1_le : e1 ≤ e := by dsimp only [e1]; split_ifs <;> omega
      have ho1_e1 : o1 + e1 = p - 1 := by dsimp only [o1, e1]; split_ifs <;> omega
      set s1 := (o1 - 2) / 2
      have hs1_le : s1 ≤ s := by dsimp only [s1]; rcases ho1_ev.1 with ⟨k, hk⟩; omega
      set f1 := 3 * o1 + 2 * e1 - p - s1
      have hf1_ge3 : 3 ≤ f1 := by dsimp only [f1, s1]; rcases ho1_ev.1 with ⟨k, hk⟩; omega
      have hf2_ge3 : 3 ≤ t - f1 := by dsimp only [f1, s1]; rcases ho1_ev.1 with ⟨k, hk⟩; omega
      set C1 := List.replicate o1 3 ++ List.replicate e1 2
      set C2 := List.replicate (o - o1) 3 ++ List.replicate (e - e1) 2
      have hM1 := universal_hasC2Leaves_b1_k2 (d := C1.sum) (f := f1) (p := p) (s := s1) (k := 2) (C := C1)
        hf1_ge3 hp2 le_rfl (by intro h; have := congrArg List.length h; simp [C1] at this; omega)
        (h23_mem o1 e1) (by simp [C1]; dsimp only [f1, s1]; rcases ho1_ev.1 with ⟨k, hk⟩; omega) rfl
        (by simp [C1]; dsimp only [s1]; rcases ho1_ev.1 with ⟨k, hk⟩; omega)
      have hM2 : HasFaceAtGen C2.sum (t - f1) 1 ((t - f1) ::ₘ q ::ₘ Multiset.replicate (s - s1) 1)
          (1 ::ₘ (Multiset.replicate ((C2.sum - b1) / 2) 2 + Multiset.replicate (b1 - 1) 1)) (C2 : Multiset ℕ) := by
        by_cases hb1_2 : 2 ≤ b1
        · exact universal_hasC2Leaves_b1_k2 (d := C2.sum) (f := t - f1) (p := q) (s := s - s1) (k := b1) (C := C2)
            hf2_ge3 (by omega) hb1_2 (by intro h; have := congrArg List.length h; simp [C2] at this; omega)
            (h23_mem (o - o1) (e - e1))
            (by simp [C2]; dsimp only [f1, s1]; rcases ho1_ev.1 with ⟨k, hk⟩; omega) rfl
            (by simp [C2]; dsimp only [s1]; rcases ho1_ev.1 with ⟨k, hk⟩; omega)
        · have hb1_1 : b1 = 1 := by omega
          subst hb1_1
          exact universal_hasC2Leaves_b1_k1 (d := C2.sum) (f := t - f1) (p := q) (s := s - s1) (C := C2)
            hf2_ge3 (by omega) (by intro h; have := congrArg List.length h; simp [C2] at this; omega)
            (h23_mem (o - o1) (e - e1))
            (by simp [C2]; dsimp only [f1, s1]; rcases ho1_ev.1 with ⟨k, hk⟩; omega) rfl
            (by simp [C2]; dsimp only [s1]; rcases ho1_ev.1 with ⟨k, hk⟩; omega)
            (Or.inr ⟨by rw [h23_odd]; omega, Or.inr (Or.inr (by
              rw [h23_odd]; simp only [C2, List.length_append, List.length_replicate]
              rcases ho1_ev.1 with ⟨k, hk⟩; omega))⟩)
      exact glue_2B_b1 (f1 := f1) (f2 := t - f1) (s1 := s1) (s2 := s - s1) (k1 := 2) (k2 := b1)
        (by omega) (by omega) (by omega) (by omega) hb1
        (by simp; dsimp only [f1, s1]; rcases ho1_ev.1 with ⟨k, hk⟩; omega)
        (by simp; dsimp only [f1, s1]; rcases ho1_ev.1 with ⟨k, hk⟩; omega)
        (by simp; dsimp only [s1]; rcases ho1_ev.1 with ⟨k, hk⟩; omega)
        (by simp; dsimp only [s1]; rcases ho1_ev.1 with ⟨k, hk⟩; omega)
        (hrep_perm o1 (o - o1) e1 (e - e1) (by omega) (by omega)) hd_eq hM1 hM2
  · -- (c) `s = 0, p + q ≤ o + e + 1` (so `o = b1 + 2`, `t ≥ o + e + b1 + 1 ≥ p + 4`):
    by_cases hb1_1 : b1 = 1
    · exact realizable_2B_23_caseA hp2 hq3 hb1 ho_eq hd_eq hsum (by omega) (by omega)
    · -- `2 ≤ b1` (`o = b1 + 2 ≥ 4`): put `o1 = max 2 (p - e)`, `e1 = p - o1`.
      set o1 := max 2 (p - e)
      have ho1_b : 2 ≤ o1 ∧ o1 ≤ o - 2 ∧ o1 ≤ p := by dsimp only [o1]; omega
      set e1 := p - o1
      have he1_le : e1 ≤ e := by dsimp only [e1, o1]; omega
      set C1 := List.replicate o1 3 ++ List.replicate e1 2
      set C2 := List.replicate (o - o1) 3 ++ List.replicate (e - e1) 2
      have hM1 := universal_hasC2Leaves_b1_k2 (d := C1.sum) (f := p + o1) (p := p) (s := 0) (k := o1) (C := C1)
        (by omega) hp2 ho1_b.1 (by intro h; have := congrArg List.length h; simp [C1] at this; omega)
        (h23_mem o1 e1) (by simp [C1]; dsimp only [e1]; omega) rfl (by simp [C1]; dsimp only [e1]; omega)
      have hM2 := universal_hasC2Leaves_b1_k2 (d := C2.sum) (f := t - (p + o1)) (p := q) (s := 0) (k := o - o1) (C := C2)
        (by omega) (by omega) (by omega) (by intro h; have := congrArg List.length h; simp [C2] at this; omega)
        (h23_mem (o - o1) (e - e1)) (by simp [C2]; dsimp only [e1]; omega) rfl (by simp [C2]; dsimp only [e1]; omega)
      exact glue_2B_b1 (f1 := p + o1) (f2 := t - (p + o1)) (s1 := 0) (s2 := 0) (k1 := o1) (k2 := o - o1)
        (by omega) rfl (by omega) (by omega) (by omega)
        (by simp; dsimp only [e1]; omega) (by simp; dsimp only [e1]; omega)
        (by simp; dsimp only [e1]; omega) (by simp; dsimp only [e1]; omega)
        (hrep_perm o1 (o - o1) e1 (e - e1) (by omega) (by omega)) hd_eq hM1 hM2

/-- Case B (`Lc ≤ f1 ∧ Lc ≤ p1`) at a single point when `4 ≤ O_rem.length`, `E_shr ≠ []`,
    and `∃ v ∈ O_rem, 5 ≤ v` (no element `≥ 4` in `E_shr` needed). -/
private lemma hasC2List_caseB_single_odd5 {f1 p1 s : ℕ} {O_rem E_shr : List ℕ}
    (hO_sort : O_rem.Pairwise (· ≤ ·))
    (hO_odd : ∀ x ∈ O_rem, Odd x ∧ 3 ≤ x) (hO_ev : Even O_rem.length)
    (hO_ge4 : 4 ≤ O_rem.length)
    (hE_ev : ∀ x ∈ E_shr, Even x ∧ 2 ≤ x)
    (hE_ne : E_shr ≠ [])
    (hO_ge5 : ∃ v ∈ O_rem, 5 ≤ v)
    (hLc_f : O_rem.length / 2 + E_shr.length ≤ f1)
    (hLc_p : O_rem.length / 2 + E_shr.length ≤ p1)
    (hcard : 2 * (O_rem.length + E_shr.length) + s = f1 + p1)
    (hsum : O_rem.sum + E_shr.sum = f1 + p1 + s) :
    (∃ ep ≤ O_rem.length / 2,
      HasC2List (f1 + p1 + s) f1 p1 s (O_rem.drop (O_rem.length / 2) ++ E_shr)
        ((O_rem.take (O_rem.length / 2)).take ep) ((O_rem.take (O_rem.length / 2)).drop ep)) ∨
    (∃ ep, ep < O_rem.length / 2 ∧
      HasC2List (f1 + p1 + s) f1 p1 s (O_rem.drop (O_rem.length / 2 + 1) ++ E_shr)
        ((O_rem.take (O_rem.length / 2 + 1)).take (ep + 1))
        ((O_rem.take (O_rem.length / 2 + 1)).drop (ep + 1))) := by
  set m := O_rem.length / 2
  set Lc := m + E_shr.length
  set Osm := O_rem.take m
  set Obg := O_rem.drop m
  have hm_ge2 : 2 ≤ m := by omega
  have hO_len : O_rem.length = 2 * m := by rcases hO_ev with ⟨r, hr⟩; omega
  have hOsm_len : Osm.length = m := by simp only [Osm, List.length_take]; omega
  have hObg_len : Obg.length = m := by simp only [Obg, List.length_drop]; omega
  have hOsm_odd : ∀ x ∈ Osm, Odd x := fun x hx => (hO_odd x (List.mem_of_mem_take hx)).1
  have hObg_odd : ∀ x ∈ Obg, Odd x := fun x hx => (hO_odd x (List.mem_of_mem_drop hx)).1
  have hOsm_sum := list_sum_eq_wt_odd hOsm_odd
  have hObg_sum := list_sum_eq_wt_odd hObg_odd
  have hE_sum := list_sum_eq_wt_even hE_ev
  have htd : Osm.sum + Obg.sum = O_rem.sum := by rw [← List.sum_append, List.take_append_drop]
  set wtSm := (Osm.map (fun x => (x - 1) / 2)).sum
  set wtBg := (Obg.map (fun x => (x - 1) / 2)).sum
  set wtE := (E_shr.map (fun x => (x - 1) / 2)).sum
  have hwt_id : wtSm + wtBg + wtE = m + s := by omega
  have hm_lt : m < O_rem.length := by omega
  set y := O_rem[m]'hm_lt
  have hy_ge3 : 3 ≤ y := (hO_odd y (List.getElem_mem hm_lt)).2
  have hObg_cons : Obg = y :: O_rem.drop (m + 1) := by
    simpa only [Obg, y] using (List.cons_getElem_drop_succ (l := O_rem) (n := m) (h := hm_lt)).symm
  have hwtBg_split : wtBg = (y - 1) / 2 + ((O_rem.drop (m + 1)).map (fun z => (z - 1) / 2)).sum := by
    have := congrArg (fun L => (L.map (fun z => (z - 1) / 2)).sum) hObg_cons
    simpa only [wtBg, List.map_cons, List.sum_cons] using this
  have hwtDr_ge : m ≤ ((O_rem.drop (m + 1)).map (fun z => (z - 1) / 2)).sum := by
    have hlast_lt : O_rem.length - 1 < O_rem.length := by omega
    set zmax := O_rem[O_rem.length - 1]'hlast_lt
    have hzmax5 : 5 ≤ zmax := by
      rcases hO_ge5 with ⟨v, hv, hv5⟩
      rcases List.getElem_of_mem hv with ⟨i, hi, rfl⟩
      by_cases hieq : i = O_rem.length - 1
      · have hget : O_rem[i]'hi = zmax := by simp [zmax, hieq]
        omega
      · exact hv5.trans (List.pairwise_iff_getElem.mp hO_sort i (O_rem.length - 1) hi hlast_lt (by omega))
    have hj : m - 2 < (O_rem.drop (m + 1)).length := by simp only [List.length_drop]; omega
    have hzmax_mem : zmax ∈ O_rem.drop (m + 1) := by
      have hget : (O_rem.drop (m + 1))[m - 2]'hj = zmax := by rw [List.getElem_drop]; congr 1; omega
      rw [← hget]; exact List.getElem_mem hj
    rcases list_perm_cons_of_mem hzmax_mem with ⟨Dr, hDrp⟩
    have hDr_len : Dr.length = m - 2 := by
      have := hDrp.length_eq; simp only [List.length_drop, List.length_cons] at this; omega
    have hDr_ge : Dr.length * 1 ≤ (Dr.map (fun z => (z - 1) / 2)).sum :=
      list_map_wt_sum_ge (fun z hz => by
        have := (hO_odd z (List.mem_of_mem_drop (hDrp.mem_iff.mpr (by simp [hz])))).2; omega)
    have hms := (hDrp.map (fun z => (z - 1) / 2)).sum_eq
    simp only [List.map_cons, List.sum_cons] at hms; omega
  rcases prefix_wt_greedy Osm Lc f1 hLc_f with ⟨ep, hep_le, hP_le, hmax⟩
  have hwt_split : ((Osm.take ep).map (fun x => (x - 1) / 2)).sum +
      ((Osm.drop ep).map (fun x => (x - 1) / 2)).sum = wtSm := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  by_cases hQ_ok : ((Osm.drop ep).map (fun x => (x - 1) / 2)).sum + Lc + 2 * (m - ep) ≤ p1
  · left
    exact ⟨ep, by omega, hasC2_caseB_split (fun x hx => (hO_odd x hx).1)
      (fun x hx => (hO_odd x hx).2) hO_ev (by omega) hE_ev (by omega) hcard hsum
      (by dsimp only [Osm, Lc, m] at hP_le; omega) hQ_ok⟩
  · have hep_ne : ep ≠ Osm.length := by
      intro hlen
      have : Osm.drop ep = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [this] at hQ_ok; simp at hQ_ok; omega
    have hep_lt : ep < Osm.length := by omega
    have hgt : f1 < Lc + ((Osm.take (ep + 1)).map (fun x => (x - 1) / 2)).sum + 2 * (ep + 1) :=
      hmax.resolve_left hep_ne
    set x := Osm[ep]'hep_lt
    have hx_take : Osm.take (ep + 1) = Osm.take ep ++ [x] := List.take_succ_eq_append_getElem hep_lt
    have hx_wt_eq : ((Osm.take (ep + 1)).map (fun z => (z - 1) / 2)).sum =
        ((Osm.take ep).map (fun z => (z - 1) / 2)).sum + (x - 1) / 2 := by
      rw [hx_take, List.map_append, List.sum_append]; simp
    have hx_le_bg : ∀ z ∈ Obg, x ≤ z := fun z hz => by
      have hpw := List.pairwise_append.mp (by rwa [List.take_append_drop] : (Osm ++ Obg).Pairwise (· ≤ ·))
      exact hpw.2.2 x (List.getElem_mem hep_lt) z hz
    have hwtBg_ge : m * ((x - 1) / 2) ≤ wtBg := by
      have := list_map_wt_sum_ge (L := Obg) (m := (x - 1) / 2) (fun z hz => by
        have := hx_le_bg z hz; omega)
      rwa [hObg_len] at this
    have hx_odd_ge3 : Odd x ∧ 3 ≤ x := hO_odd x (List.mem_of_mem_take (List.getElem_mem hep_lt))
    have hslack : (x - 1) / 2 ≤ wtBg + wtE - m := by
      by_cases hx5 : 5 ≤ x
      · have hprod : 1 ≤ (m - 1) * ((x - 1) / 2 - 1) := Nat.mul_pos (by omega) (by omega)
        have hmul : (m - 1) * ((x - 1) / 2 - 1) + m + (x - 1) / 2 = m * ((x - 1) / 2) + 1 := by
          zify [show 1 ≤ m by omega, show 1 ≤ (x - 1) / 2 by omega]; ring
        omega
      · rcases hx_odd_ge3.1 with ⟨r, hr⟩; omega
    have hf1_eq : f1 = Lc + ((Osm.take ep).map (fun z => (z - 1) / 2)).sum + 2 * ep + (x - 1) / 2 + 1 := by
      rw [hx_wt_eq] at hgt; omega
    right
    refine ⟨ep, by omega, ?_⟩
    set C' := O_rem.drop (m + 1) ++ E_shr
    set P' := (O_rem.take (m + 1)).take (ep + 1)
    set Q' := (O_rem.take (m + 1)).drop (ep + 1)
    have htake_m1 : O_rem.take (m + 1) = Osm ++ [y] := List.take_succ_eq_append_getElem hm_lt
    have hP'_eq : P' = Osm.take (ep + 1) := by
      simp only [P', htake_m1]; exact List.take_append_of_le_length (by omega)
    have hQ'_eq : Q' = Osm.drop (ep + 1) ++ [y] := by
      simp only [Q', htake_m1]; exact List.drop_append_of_le_length (by omega)
    have hOsmd_cons : Osm.drop ep = x :: Osm.drop (ep + 1) := by
      simpa only [x] using (List.cons_getElem_drop_succ (l := Osm) (n := ep) (h := hep_lt)).symm
    have hC'_ne : C' ≠ [] := fun h0 => hE_ne (List.append_eq_nil_iff.mp h0).2
    have hC'_len : C'.length = Lc - 1 := by simp only [C', List.length_append, List.length_drop, Lc]; omega
    have hP'_len : P'.length = ep + 1 := by rw [hP'_eq, List.length_take]; omega
    have hQ'_len : Q'.length = m - ep := by
      rw [hQ'_eq, List.length_append, List.length_drop, List.length_singleton]; omega
    have hP'_odd : ∀ z ∈ P', Odd z ∧ 3 ≤ z := fun z hz => by
      rw [hP'_eq] at hz; exact hO_odd z (List.mem_of_mem_take (List.mem_of_mem_take hz))
    have hQ'_odd : ∀ z ∈ Q', Odd z ∧ 3 ≤ z := fun z hz =>
      hO_odd z (List.mem_of_mem_take (List.mem_of_mem_drop hz))
    have hflt_o : ∀ (L : List ℕ), (∀ z ∈ L, Odd z ∧ 3 ≤ z) →
        (L.filter (fun z => decide (Odd z))).length = L.length := by
      intro L hL
      rw [List.filter_eq_self.mpr (fun z hz => decide_eq_true (hL z hz).1)]
    have hflt_e : ∀ (L : List ℕ), (∀ z ∈ L, Even z ∧ 2 ≤ z) →
        (L.filter (fun z => decide (Odd z))).length = 0 := by
      intro L hL
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro z hz; simp only [decide_eq_true_eq, Nat.not_odd_iff_even]; exact (hL z hz).1
    have hC'_odd_len : (C'.filter (fun z => decide (Odd z))).length = m - 1 := by
      simp only [C', List.filter_append, List.length_append]
      rw [hflt_o _ (fun z hz => hO_odd z (List.mem_of_mem_drop hz)), hflt_e _ hE_ev, List.length_drop]; omega
    have hP'_odd_len : (P'.filter (fun z => decide (Odd z))).length = ep + 1 := by
      rw [hflt_o P' hP'_odd, hP'_len]
    have hQ'_odd_len : (Q'.filter (fun z => decide (Odd z))).length = m - ep := by
      rw [hflt_o Q' hQ'_odd, hQ'_len]
    have hP'_wt : (P'.map (fun z => (z - 1) / 2)).sum + C'.length + 2 * P'.length ≤ f1 := by
      rw [hC'_len, hP'_len, hP'_eq, hx_wt_eq]; omega
    have hwtOsm_d : ((Osm.drop ep).map (fun z => (z - 1) / 2)).sum =
        (x - 1) / 2 + ((Osm.drop (ep + 1)).map (fun z => (z - 1) / 2)).sum := by
      have := congrArg (fun L => (L.map (fun z => (z - 1) / 2)).sum) hOsmd_cons
      simpa only [List.map_cons, List.sum_cons] using this
    have hQ'_wt : (Q'.map (fun z => (z - 1) / 2)).sum + C'.length + 2 * Q'.length ≤ p1 := by
      rw [hC'_len, hQ'_len, hQ'_eq, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; omega
    have hsum_eq' : C'.sum + P'.sum + Q'.sum = f1 + p1 + s := by
      have hPQ : P'.sum + Q'.sum = (O_rem.take (m + 1)).sum := by
        rw [← List.sum_append, List.take_append_drop]
      have hO' : (O_rem.take (m + 1)).sum + (O_rem.drop (m + 1)).sum = O_rem.sum := by
        rw [← List.sum_append, List.take_append_drop]
      simp only [C', List.sum_append]; omega
    exact hasC2_of_CPQ_wt hC'_ne
      (fun z hz => by
        rcases List.mem_append.mp hz with h | h
        · have := (hO_odd z (List.mem_of_mem_drop h)).2; omega
        · exact (hE_ev z h).2)
      (fun z hz => by have := (hP'_odd z hz).2; omega)
      (fun z hz => by have := (hQ'_odd z hz).2; omega)
      (fun _ => by
        have hne : P' ≠ [] := by intro h0; rw [h0] at hP'_len; simp at hP'_len
        rcases List.exists_mem_of_ne_nil P' hne with ⟨z, hz⟩
        exact ⟨z, hz, (hP'_odd z hz).1⟩)
      (fun _ => by
        have hne : Q' ≠ [] := by intro h0; rw [h0] at hQ'_len; simp at hQ'_len; omega
        rcases List.exists_mem_of_ne_nil Q' hne with ⟨z, hz⟩
        exact ⟨z, hz, (hQ'_odd z hz).1⟩)
      hP'_wt hQ'_wt (by rw [hC'_odd_len, hP'_odd_len, hQ'_odd_len]; omega)
      (by rw [hC'_len, hP'_len, hQ'_len]; omega) hsum_eq'

/-- `k = 0` `HasFaceAtGen` builder on `(q + s2', 2)` when `C2.length = q - 1` and `∃ v ∈ C2, 4 ≤ v`. -/
private lemma hasFaceAtGen_k0_of_eq_len {q s2' : ℕ} {C2 : List ℕ}
    (hq3 : 3 ≤ q) (hs2' : 1 ≤ s2') (hC2_len : C2.length = q - 1)
    (hC2_2 : ∀ x ∈ C2, 2 ≤ x) (hC2_ge4 : ∃ v ∈ C2, 4 ≤ v)
    (hsum_eq : 2 * (C2.length + 1 + s2') = (2 :: C2).sum) :
    HasFaceAtGen (2 :: C2).sum (q + s2') 2
      ((q + s2') ::ₘ q ::ₘ Multiset.replicate s2' 1)
      (2 ::ₘ (C2 : Multiset ℕ))
      (Multiset.replicate ((2 :: C2).sum / 2) 2) := by
  set L := 2 :: C2
  have hL_len : L.length = q := by simp only [L, List.length_cons]; omega
  have hL_sum : L.sum = (q + s2') + q + s2' := by simp only [L] at hsum_eq ⊢; omega
  have hL2 : ∀ x ∈ L, 2 ≤ x := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_rfl
    · exact hC2_2 x h
  set O := (L.filter (fun x => decide (Odd x))).mergeSort (· ≤ ·)
  set E := L.filter (fun x => decide (Even x))
  have hO_perm : O.Perm (L.filter (fun x => decide (Odd x))) := List.mergeSort_perm _ _
  have hO_sort : O.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) _
  have hOE_perm : (O ++ E).Perm L := (hO_perm.append_right E).trans (list_perm_partition_odd_even L).symm
  have hO_odd : ∀ x ∈ O, Odd x ∧ 3 ≤ x := fun x hx => by
    have hm := List.mem_filter.mp (hO_perm.mem_iff.mp hx)
    have ho : Odd x := of_decide_eq_true hm.2
    have h2 := hL2 x hm.1
    rcases ho with ⟨k, hk⟩; exact ⟨⟨k, hk⟩, by omega⟩
  have hE_ev : ∀ x ∈ E, Even x ∧ 2 ≤ x := fun x hx => by
    have hm := List.mem_filter.mp hx
    exact ⟨of_decide_eq_true hm.2, hL2 x hm.1⟩
  have h2_in_E : 2 ∈ E := List.mem_filter.mpr ⟨by simp [L], decide_eq_true ⟨1, rfl⟩⟩
  have hO_ev : Even O.length := by
    have hmod := multiset_sum_mod2_eq_odd_card (L : Multiset ℕ)
    have hflt : ((L : Multiset ℕ).filter Odd).card = (L.filter (fun x => decide (Odd x))).length := by
      rw [Multiset.filter_coe, Multiset.coe_card]
    rw [Multiset.sum_coe, hflt, ← hO_perm.length_eq] at hmod
    exact Nat.even_iff.mpr (by omega)
  have hOE_len : O.length + E.length = q := by rw [← List.length_append, hOE_perm.length_eq, hL_len]
  have hOE_sum : O.sum + E.sum = (q + s2') + q + s2' := by rw [← List.sum_append, hOE_perm.sum_eq, hL_sum]
  have finish : ∀ {bC bP bQ : List ℕ},
      (bC ++ bP ++ bQ).Perm L → 2 ∈ bC →
      HasC2List ((q + s2') + q + s2') (q + s2') q s2' bC bP bQ →
      HasFaceAtGen L.sum (q + s2') 2 ((q + s2') ::ₘ q ::ₘ Multiset.replicate s2' 1)
        (2 ::ₘ (C2 : Multiset ℕ)) (Multiset.replicate (L.sum / 2) 2) := by
    intro bC bP bQ hp h2 hC2L
    rcases list_perm_cons_of_mem h2 with ⟨bCr, hbCp⟩
    have hC2L' := hC2L.perm hbCp (List.Perm.refl bP) (List.Perm.refl bQ)
    have hfg := hC2L'.toFaceAtGen_p
    have hfg' := hasFaceAtGen_cast hL_sum.symm hfg
    have hbc_eq : (2 ::ₘ ((bCr ++ bP ++ bQ : List ℕ) : Multiset ℕ)) = 2 ::ₘ (C2 : Multiset ℕ) := by
      change (((2 :: bCr) ++ bP ++ bQ : List ℕ) : Multiset ℕ) = (L : Multiset ℕ)
      exact Multiset.coe_eq_coe.mpr (((hbCp.symm.append_right bP).append_right bQ).trans hp)
    rw [hbc_eq, ← hL_sum] at hfg'
    exact hfg'
  by_cases hO0 : O.length = 0
  · refine finish (bC := L) (bP := []) (bQ := []) (by simp) (by simp [L]) ?_
    exact hasC2_of_CPQ_wt (by simp [L]) hL2 (fun _ h => by simp at h) (fun _ h => by simp at h)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      (by simp; omega) (by simp; omega) (by rw [← hO_perm.length_eq]; omega)
      (by simp; omega) (by simp; omega)
  · by_cases hO2 : O.length = 2
    · cases hOeq : O with
      | nil => rw [hOeq] at hO2; simp at hO2
      | cons x0 O1 =>
        cases O1 with
        | nil => rw [hOeq] at hO2; simp at hO2
        | cons y0 O2 =>
          cases O2 with
          | cons _ _ => rw [hOeq] at hO2; simp at hO2
          | nil =>
            rw [hOeq] at hO_sort hOE_perm hO_odd hO_ev hOE_len hOE_sum
            have hx0_le : x0 ≤ y0 := (List.pairwise_cons.mp hO_sort).1 y0 (by simp)
            have hx0_3 : Odd x0 ∧ 3 ≤ x0 := hO_odd x0 (by simp)
            have hy0_3 : Odd y0 ∧ 3 ≤ y0 := hO_odd y0 (by simp)
            have hE_ge := list_length_mul_le_sum (L := E) (a := 2) (fun z hz => (hE_ev z hz).2)
            have hP_ok : (x0 - 1) / 2 + (1 + E.length) + 2 ≤ q + s2' := by
              rcases hC2_ge4 with ⟨v, hv, hv4⟩
              have hvOE : v ∈ [x0, y0] ++ E := hOE_perm.mem_iff.mpr (by simp [L, hv])
              rcases List.mem_append.mp hvOE with hO_m | hE_m
              · rcases List.mem_cons.mp hO_m with rfl | h1
                · rcases hx0_3.1 with ⟨r, hr⟩; simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil] at hOE_len hOE_sum; omega
                · rcases List.mem_singleton.mp h1 with rfl
                  rcases hx0_3.1 with ⟨r1, hr1⟩; rcases hy0_3.1 with ⟨r2, hr2⟩
                  simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil] at hOE_len hOE_sum; omega
              · rcases list_perm_cons_of_mem hE_m with ⟨Er, hEp⟩
                have hEr_ge := list_length_mul_le_sum (L := Er) (a := 2)
                  (fun z hz => (hE_ev z (hEp.mem_iff.mpr (by simp [hz]))).2)
                have hlenE := hEp.length_eq; have hsumE := hEp.sum_eq
                simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil] at hOE_len hOE_sum hlenE hsumE
                omega
            have hC2L := hasC2_caseB_split (p₂ := q + s2') (q₂ := q) (s := s2') (ep := 1) (O := [x0, y0]) (E := E)
              (fun z hz => (hO_odd z hz).1) (fun z hz => (hO_odd z hz).2) hO_ev (by simp) hE_ev (by simp)
              (by simp at hOE_len ⊢; omega) (by simp at hOE_sum ⊢; omega)
              (by simp; omega) (by simp at hOE_len ⊢; omega)
            exact finish ((perm_caseB_rearrange [x0, y0] E 1 1).symm.trans hOE_perm)
              (List.mem_append.mpr (Or.inr h2_in_E)) (by simpa using hC2L)
    · have hO4 : 4 ≤ O.length := by rcases hO_ev with ⟨r, hr⟩; omega
      by_cases hE4 : ∃ y ∈ E, 4 ≤ y
      · rcases hasC2List_caseB_single (f1 := q + s2') (p1 := q) (s := s2') hO_sort hO_odd hO_ev (by omega) hE_ev hE4
            (by omega) (by omega) (by omega) (by omega) with
          ⟨ep, _, _, hC2L⟩ | ⟨ep, _, hC2L⟩
        · exact finish ((perm_caseB_rearrange O E (O.length / 2) ep).symm.trans hOE_perm)
            (List.mem_append.mpr (Or.inr h2_in_E)) hC2L
        · exact finish ((perm_caseB_rearrange O E (O.length / 2 + 1) (ep + 1)).symm.trans hOE_perm)
            (List.mem_append.mpr (Or.inr h2_in_E)) hC2L
      · have hO5 : ∃ v ∈ O, 5 ≤ v := by
          rcases hC2_ge4 with ⟨v, hv, hv4⟩
          have hvOE : v ∈ O ++ E := hOE_perm.mem_iff.mpr (by simp [L, hv])
          rcases List.mem_append.mp hvOE with hO_m | hE_m
          · rcases (hO_odd v hO_m).1 with ⟨r, hr⟩; exact ⟨v, hO_m, by omega⟩
          · exact (hE4 ⟨v, hE_m, hv4⟩).elim
        rcases hasC2List_caseB_single_odd5 (f1 := q + s2') (p1 := q) (s := s2') hO_sort hO_odd hO_ev hO4 hE_ev
            (List.ne_nil_of_mem h2_in_E) hO5 (by omega) (by omega) (by omega) (by omega) with
          ⟨ep, _, hC2L⟩ | ⟨ep, _, hC2L⟩
        · exact finish ((perm_caseB_rearrange O E (O.length / 2) ep).symm.trans hOE_perm)
            (List.mem_append.mpr (Or.inr h2_in_E)) hC2L
        · exact finish ((perm_caseB_rearrange O E (O.length / 2 + 1) (ep + 1)).symm.trans hOE_perm)
            (List.mem_append.mpr (Or.inr h2_in_E)) hC2L

/-- Helper for `realizable_2B_of_split`: `C2.length = q - 1` gluing (`k1' = 1` on `w - 2`, `k2' = 0` on `2`). -/
private lemma realizable_2B_of_split_k0_glue {d p q t s b1 s1 s2 f1 : ℕ} {C1 C2 : List ℕ} {c : Multiset ℕ}
    (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hb1_1 : b1 = 1) (hs1_1 : 1 ≤ s1) (hs_eq : s1 + s2 = s)
    (hf1_ge3 : 3 ≤ f1) (hf1_eq : f1 + p + s1 = C1.sum)
    (hc1 : 2 * (C1.length + s1) + 1 = C1.sum) (hc2 : 2 * (C2.length + s2) + 2 = C2.sum)
    (hC2_eq_q1 : C2.length = q - 1)
    (hC1_2 : ∀ x ∈ C1, 2 ≤ x) (hC2_2 : ∀ x ∈ C2, 2 ≤ x)
    (hperm : ((C1 ++ C2 : List ℕ) : Multiset ℕ) = c)
    (hd_eq : p + q + t + s = d) (hsum_tot : C1.sum + C2.sum = d)
    (ho1 : (C1.filter (fun x => decide (Odd x))).length ≤ 1)
    (hC1_ge4 : ∃ w ∈ C1, 4 ≤ w) (hC2_ge4 : ∃ v ∈ C2, 4 ≤ v) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
  rcases hC1_ge4 with ⟨w, hw_mem, hw4⟩
  rcases list_perm_cons_of_mem hw_mem with ⟨C1r, hC1p⟩
  have hC1r_len : C1r.length + 1 = C1.length := by
    have := hC1p.length_eq; simp only [List.length_cons] at this; omega
  have hC1r_sum : w + C1r.sum = C1.sum := by
    have := hC1p.sum_eq; simp only [List.sum_cons] at this; omega
  have hC1r_2 : ∀ z ∈ C1r, 2 ≤ z := fun z hz => hC1_2 z (hC1p.mem_iff.mpr (by simp [hz]))
  have hnot_exc : ¬ (C1.sum - 2 = 9 ∧ f1 - 1 = 4 ∧ p = 4 ∧ s1 - 1 = 1 ∧ 1 = 1 ∧
      ∀ z ∈ (w - 2) :: C1r, z = 3) := by
    rintro ⟨hd9, _, _, _, _, hall3⟩
    have hlen3 : ((w - 2) :: C1r).length = 3 := by
      have h1 := list_length_mul_le_sum (L := (w - 2) :: C1r) (a := 3) (fun z hz => by rw [hall3 z hz])
      have h2 := list_sum_le_length_mul (L := (w - 2) :: C1r) (a := 3) (fun z hz => by rw [hall3 z hz])
      simp only [List.sum_cons] at h1 h2; omega
    have hodd3 : (((w - 2) :: C1r).filter (fun z => decide (Odd z))).length = 3 := by
      have hself : ((w - 2) :: C1r).filter (fun z => decide (Odd z)) = (w - 2) :: C1r :=
        List.filter_eq_self.mpr (fun z hz => by rw [hall3 z hz]; exact decide_odd_3)
      rw [hself, hlen3]
    have hodd_eq : (((w - 2) :: C1r).filter (fun z => decide (Odd z))).length =
        (C1.filter (fun z => decide (Odd z))).length := by
      rw [(hC1p.filter _).length_eq]
      have hpar : decide (Odd (w - 2)) = decide (Odd w) := by
        by_cases ho : Odd w
        · rcases ho with ⟨r, hr⟩
          have ho2 : Odd (w - 2) := ⟨r - 1, by omega⟩
          have ho' : Odd w := ⟨r, hr⟩
          rw [decide_eq_true ho2, decide_eq_true ho']
        · have hev : Even w := Nat.not_odd_iff_even.mp ho
          rcases hev with ⟨r, hr⟩
          have hno : ¬ Odd (w - 2) := Nat.not_odd_iff_even.mpr ⟨r - 1, by omega⟩
          rw [decide_eq_false hno, decide_eq_false ho]
      simp only [List.filter_cons, hpar]
      split_ifs <;> simp
    omega
  have hM1 := universal_hasC2Leaves_any_c (d := C1.sum - 2) (f := f1 - 1) (p := p)
    (s := s1 - 1) (k := 1) (v0 := w - 2) (Cr := C1r)
    (by omega) hp2 le_rfl (by omega) hC1r_2
    (by omega) (by simp only [List.sum_cons]; omega)
    (by simp only [List.length_cons]; omega) hnot_exc
  have hM2 := hasFaceAtGen_k0_of_eq_len (q := q) (s2' := s2 + 1) (C2 := C2)
    hq3 (by omega) hC2_eq_q1 hC2_2 hC2_ge4
    (by simp only [List.sum_cons]; omega)
  have hg := glue_faceAtGen_faceAtGen hM1 hM2
  have hd_tot : (C1.sum - 2) + (2 :: C2).sum = d := by simp only [List.sum_cons]; omega
  have hg' := hasFaceAtGen_cast hd_tot hg
  rcases hasFaceAtGen_to_realizable hg' with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hax : ((f1 - 1) + (q + (s2 + 1))) ::ₘ ((p ::ₘ Multiset.replicate (s1 - 1) 1) +
      (q ::ₘ Multiset.replicate (s2 + 1) 1)) = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 := by
    have hft : (f1 - 1) + (q + (s2 + 1)) = t := by omega
    have hst : (s1 - 1) + (s2 + 1) = s := by omega
    rw [hft, show s = (s1 - 1) + (s2 + 1) from hst.symm]
    rw [Multiset.replicate_add (s1 - 1) (s2 + 1)]
    simp only [← Multiset.singleton_add]; abel
  have hcy : ((w - 2) + 2) ::ₘ ((C1r : Multiset ℕ) + (C2 : Multiset ℕ)) = c := by
    rw [show (w - 2) + 2 = w by omega, ← hperm, ← Multiset.coe_add]
    change (((w :: C1r) ++ C2 : List ℕ) : Multiset ℕ) = ((C1 ++ C2 : List ℕ) : Multiset ℕ)
    exact Multiset.coe_eq_coe.mpr (hC1p.symm.append_right C2)
  have hbz : (Multiset.replicate ((C1.sum - 2 - 1) / 2) 2 + Multiset.replicate 1 1) +
      Multiset.replicate ((2 :: C2).sum / 2) 2 =
      Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 := by
    have hr : (C1.sum - 2 - 1) / 2 + (2 :: C2).sum / 2 = (d - b1) / 2 := by
      simp only [List.sum_cons]; omega
    calc (Multiset.replicate ((C1.sum - 2 - 1) / 2) 2 + Multiset.replicate 1 1) +
            Multiset.replicate ((2 :: C2).sum / 2) 2
        = (Multiset.replicate ((C1.sum - 2 - 1) / 2) 2 + Multiset.replicate ((2 :: C2).sum / 2) 2) +
            Multiset.replicate 1 1 := by abel
      _ = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 := by
          rw [← Multiset.replicate_add, hr, hb1_1]
  rw [hax] at hfx; rw [hcy] at hfy; rw [hbz] at hfz
  exact realizable_swap_bc ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

/-- Helper for `realizable_2B_of_split`: direct `glue_2B_b1` when not in the bad `k1 = 1` branch. -/
private lemma realizable_2B_of_split_direct {d p q t s b1 s1 s2 k1 k2 f1 f2 : ℕ}
    {C1 C2 : List ℕ} {c : Multiset ℕ}
    (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hC1_ne : C1 ≠ []) (hC2_ne : C2 ≠ [])
    (hC1_2 : ∀ x ∈ C1, 2 ≤ x) (hC2_2 : ∀ x ∈ C2, 2 ≤ x)
    (hperm : ((C1 ++ C2 : List ℕ) : Multiset ℕ) = c)
    (hd_eq : p + q + t + s = d)
    (hf_eq : f1 + f2 = t) (hs_eq : s1 + s2 = s) (hk_eq : k1 + k2 = b1 + 2)
    (hk1_ge1 : 1 ≤ k1) (hk2_ge1 : 1 ≤ k2) (hf1_ge3 : 3 ≤ f1) (hf2_ge3 : 3 ≤ f2)
    (hd1_eq : f1 + p + s1 = C1.sum) (hd2_eq : f2 + q + s2 = C2.sum)
    (hc1 : 2 * (C1.length + s1) + k1 = C1.sum) (hc2 : 2 * (C2.length + s2) + k2 = C2.sum)
    (hlen2 : q - 1 ≤ C2.length) (he2_ge2 : 2 * C2.length + 2 ≤ C2.sum)
    (hC2_ge4 : ∃ x ∈ C2, 4 ≤ x)
    (hM1_k1_ok : k1 = 1 →
      ((C1.filter (fun x => decide (Odd x))).length ≤ 1 ∧ C1.length ≤ f1 - 1) ∨
      (1 < (C1.filter (fun x => decide (Odd x))).length ∧ ∃ x ∈ C1, 4 ≤ x)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
  have hM1 : HasFaceAtGen C1.sum f1 1 (f1 ::ₘ p ::ₘ Multiset.replicate s1 1)
      (1 ::ₘ (Multiset.replicate ((C1.sum - k1) / 2) 2 + Multiset.replicate (k1 - 1) 1)) (C1 : Multiset ℕ) := by
    by_cases hk1_2 : 2 ≤ k1
    · exact universal_hasC2Leaves_b1_k2 hf1_ge3 hp2 hk1_2 hC1_ne hC1_2 hd1_eq rfl hc1
    · have hk1_1 : k1 = 1 := by omega
      rw [hk1_1]
      exact universal_hasC2Leaves_b1_k1 hf1_ge3 hp2 hC1_ne hC1_2 hd1_eq rfl (by omega)
        (by
          rcases hM1_k1_ok hk1_1 with ⟨ho, hfl⟩ | ⟨hgt, h4⟩
          · exact Or.inl ⟨ho, hfl⟩
          · exact Or.inr ⟨hgt, Or.inl h4⟩)
  have hM2 : HasFaceAtGen C2.sum f2 1 (f2 ::ₘ q ::ₘ Multiset.replicate s2 1)
      (1 ::ₘ (Multiset.replicate ((C2.sum - k2) / 2) 2 + Multiset.replicate (k2 - 1) 1)) (C2 : Multiset ℕ) := by
    by_cases hk2_2 : 2 ≤ k2
    · exact universal_hasC2Leaves_b1_k2 hf2_ge3 (by omega) hk2_2 hC2_ne hC2_2 hd2_eq rfl hc2
    · have hk2_1 : k2 = 1 := by omega
      have hs2_1 : 1 ≤ s2 := by omega
      rw [hk2_1]
      exact universal_hasC2Leaves_b1_k1 hf2_ge3 (by omega) hC2_ne hC2_2 hd2_eq rfl (by omega)
        (by
          by_cases ho2 : (C2.filter (fun x => decide (Odd x))).length ≤ 1
          · exact Or.inl ⟨ho2, by omega⟩
          · exact Or.inr ⟨by omega, Or.inl hC2_ge4⟩)
  exact glue_2B_b1 hf_eq hs_eq hk_eq hk1_ge1 hk2_ge1 hd1_eq hd2_eq hc1 hc2 hperm hd_eq hM1 hM2

/-- Induction helper for `realizable_2B_of_split`, inducting on `C2.length`. -/
private lemma realizable_2B_of_split_aux (n : ℕ) :
    ∀ {d p q t s b1 : ℕ} {C1 C2 : List ℕ} {c : Multiset ℕ},
    C2.length = n →
    2 ≤ p → 3 ≤ q → 1 ≤ b1 →
    (∀ x ∈ C1, 2 ≤ x) → (∀ x ∈ C2, 2 ≤ x) →
    ((C1 ++ C2 : List ℕ) : Multiset ℕ) = c →
    p + q + t + s = d → c.sum = d →
    2 * (c.card + s) + b1 + 2 = d →
    2 * C1.length + 2 ≤ C1.sum → 2 * C2.length + 2 ≤ C2.sum →
    3 ≤ 2 * C1.length + 2 - p → q - 1 ≤ C2.length →
    (∃ x ∈ C2, 4 ≤ x) →
    (b1 = 1 → Odd (C1.sum - 2 * C1.length) →
      (∃ x ∈ C1, 4 ≤ x) ∨ ((C1.filter (fun x => decide (Odd x))).length ≤ 1 ∧ p ≤ C1.length)) →
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
  induction n with
  | zero =>
    intro d p q t s b1 C1 C2 c hn _ hq3 _ _ _ _ _ _ _ _ _ _ hlen2 _ _
    omega
  | succ n ih =>
    intro d p q t s b1 C1 C2 c hn hp2 hq3 hb1 hC1_2 hC2_2 hperm hd_eq hsum hcard_d
      he1_ge2 he2_ge2 hlen1 hlen2 hC2_ge4 hodd_ok
    have hsum_tot : C1.sum + C2.sum = d := by rw [← List.sum_append, ← Multiset.sum_coe, hperm, hsum]
    have hlen_tot : C1.length + C2.length = c.card := by rw [← List.length_append, ← Multiset.coe_card, hperm]
    set e1 := C1.sum - 2 * C1.length
    set e2 := C2.sum - 2 * C2.length
    have he_sum : e1 + e2 = 2 * s + b1 + 2 := by dsimp only [e1, e2]; omega
    have hC1_ne : C1 ≠ [] := by intro h0; subst h0; simp at he1_ge2
    have hC2_ne : C2 ≠ [] := by intro h0; subst h0; simp at he2_ge2
    obtain ⟨s2, hs2_le_s, hs2_le_e2, hs2_eq⟩ :
        ∃ s2, s2 ≤ s ∧ s2 ≤ (e2 - 1) / 2 ∧ (s2 = s ∨ s2 = (e2 - 1) / 2) :=
      ⟨min s ((e2 - 1) / 2), Nat.min_le_left _ _, Nat.min_le_right _ _, min_choice s ((e2 - 1) / 2)⟩
    set s1 := s - s2
    set k1 := e1 - 2 * s1
    set k2 := e2 - 2 * s2
    have hk2_ge1 : 1 ≤ k2 := by dsimp only [k2]; omega
    have hk1_ge1 : 1 ≤ k1 := by dsimp only [k1, s1]; rcases hs2_eq with rfl | rfl <;> omega
    have hk_sum : k1 + k2 = b1 + 2 := by dsimp only [k1, k2, s1]; omega
    have hf1_ge3 : 3 ≤ C1.sum - p - s1 := by omega
    have hf2_ge3 : 3 ≤ C2.sum - q - s2 := by omega
    set f1 := C1.sum - p - s1
    set f2 := C2.sum - q - s2
    by_cases hk1_1 : k1 = 1
    · have hb1_1 : b1 = 1 := by
        dsimp only [k1, k2, s1] at hk1_1 hk_sum
        rcases hs2_eq with rfl | rfl <;> omega
      have hk2_2 : k2 = 2 := by omega
      have hs1_1 : 1 ≤ s1 := by dsimp only [k1] at hk1_1; omega
      have he1_odd : Odd (C1.sum - 2 * C1.length) := ⟨s1, by dsimp only [k1, e1] at hk1_1; omega⟩
      by_cases ho1 : (C1.filter (fun x => decide (Odd x))).length ≤ 1
      · by_cases hfl : C1.length ≤ f1 - 1
        · exact realizable_2B_of_split_direct (s1 := s1) (s2 := s2) (k1 := k1) (k2 := k2) (f1 := f1) (f2 := f2)
            hp2 hq3 hC1_ne hC2_ne hC1_2 hC2_2 hperm hd_eq
            (by dsimp only [f1, f2]; omega) (by dsimp only [s1]; omega) hk_sum hk1_ge1 hk2_ge1
            hf1_ge3 hf2_ge3 (by dsimp only [f1]; omega) (by dsimp only [f2]; omega)
            (by dsimp only [k1, e1]; omega) (by dsimp only [k2, e2]; omega)
            hlen2 he2_ge2 hC2_ge4 (fun _ => Or.inl ⟨ho1, hfl⟩)
        · have hp_gt : C1.length < p := by dsimp only [f1] at hfl; omega
          have hC1_ge4 : ∃ w ∈ C1, 4 ≤ w := by
            rcases hodd_ok hb1_1 he1_odd with h4 | ⟨_, hple⟩
            · exact h4
            · omega
          by_cases hq_le : q ≤ C2.length
          · rcases hC2_ge4 with ⟨v, hv_mem, hv4⟩
            rcases list_perm_cons_of_mem hv_mem with ⟨C2r, hC2p⟩
            cases hC2r : C2r with
            | nil => have := hC2p.length_eq; rw [hC2r] at this; simp at this; omega
            | cons x C2r' =>
              rw [hC2r] at hC2p
              set C1' := x :: C1
              set C2' := v :: C2r'
              have hC2'_len : C2'.length = n := by
                have := hC2p.length_eq; simp only [C2', List.length_cons] at this ⊢; omega
              have hx2 : 2 ≤ x := hC2_2 x (hC2p.mem_iff.mpr (by simp))
              have hC1'_2 : ∀ z ∈ C1', 2 ≤ z := fun z hz => by
                rcases List.mem_cons.mp hz with rfl | hm
                · exact hx2
                · exact hC1_2 z hm
              have hC2'_2 : ∀ z ∈ C2', 2 ≤ z := fun z hz =>
                hC2_2 z (hC2p.mem_iff.mpr (by
                  rcases List.mem_cons.mp hz with rfl | hm
                  · simp
                  · simp [hm]))
              have hperm' : ((C1' ++ C2' : List ℕ) : Multiset ℕ) = c := by
                rw [← hperm]; apply Multiset.coe_eq_coe.mpr
                have h1 : (C1 ++ C2).Perm (C1 ++ v :: x :: C2r') := hC2p.append_left C1
                have h2 : (C1 ++ v :: x :: C2r').Perm (x :: (C1 ++ v :: C2r')) :=
                  ((List.Perm.swap x v C2r').append_left C1).trans List.perm_middle
                exact h2.symm.trans h1.symm
              have he2'_ge2 : 2 * C2'.length + 2 ≤ C2'.sum := by
                have hge := list_length_mul_le_sum (L := C2r') (a := 2) (fun z hz => hC2'_2 z (by simp [C2', hz]))
                simp only [C2', List.length_cons, List.sum_cons]; omega
              exact ih hC2'_len hp2 hq3 hb1 hC1'_2 hC2'_2 hperm' hd_eq hsum hcard_d
                (by simp only [C1', List.length_cons, List.sum_cons]; omega) he2'_ge2
                (by simp only [C1', List.length_cons]; omega) (by omega)
                ⟨v, by simp [C2'], hv4⟩
                (fun _ _ => Or.inl (by rcases hC1_ge4 with ⟨w, hw, hw4⟩; exact ⟨w, by simp [C1', hw], hw4⟩))
          · exact realizable_2B_of_split_k0_glue (s1 := s1) (s2 := s2) (f1 := f1)
              hp2 hq3 hb1_1 hs1_1 (by dsimp only [s1]; omega)
              hf1_ge3 (by dsimp only [f1]; omega) (by dsimp only [k1, e1] at hk1_1; omega)
              (by dsimp only [k2, e2] at hk2_2; omega) (by omega) hC1_2 hC2_2 hperm hd_eq hsum_tot
              ho1 hC1_ge4 hC2_ge4
      · have hC1_ge4 : ∃ w ∈ C1, 4 ≤ w := by
          rcases hodd_ok hb1_1 he1_odd with h4 | ⟨hle1, _⟩
          · exact h4
          · omega
        exact realizable_2B_of_split_direct (s1 := s1) (s2 := s2) (k1 := k1) (k2 := k2) (f1 := f1) (f2 := f2)
          hp2 hq3 hC1_ne hC2_ne hC1_2 hC2_2 hperm hd_eq
          (by dsimp only [f1, f2]; omega) (by dsimp only [s1]; omega) hk_sum hk1_ge1 hk2_ge1
          hf1_ge3 hf2_ge3 (by dsimp only [f1]; omega) (by dsimp only [f2]; omega)
          (by dsimp only [k1, e1]; omega) (by dsimp only [k2, e2]; omega)
          hlen2 he2_ge2 hC2_ge4 (fun _ => Or.inr ⟨by omega, hC1_ge4⟩)
    · exact realizable_2B_of_split_direct (s1 := s1) (s2 := s2) (k1 := k1) (k2 := k2) (f1 := f1) (f2 := f2)
        hp2 hq3 hC1_ne hC2_ne hC1_2 hC2_2 hperm hd_eq
        (by dsimp only [f1, f2]; omega) (by dsimp only [s1]; omega) hk_sum hk1_ge1 hk2_ge1
        hf1_ge3 hf2_ge3 (by dsimp only [f1]; omega) (by dsimp only [f2]; omega)
        (by dsimp only [k1, e1]; omega) (by dsimp only [k2, e2]; omega)
        hlen2 he2_ge2 hC2_ge4 (fun h => (hk1_1 h).elim)

/-- Helper: given any split `(C1, C2)` of `c` with `e1 ≥ 2, e2 ≥ 2`, `f1 ≥ 3, f2 ≥ 3`,
    and `b1 = 1 ⇒ (e2 odd ∧ ∃ x ∈ C2, 4 ≤ x) ∨ (e1 odd ∧ (∃ x ∈ C1, 4 ≤ x ∨ o1 ≤ 1))`,
    realize `(p, q, t, s, b1, c)` via `glue_2B_b1`! -/
private lemma realizable_2B_of_split {d p q t s b1 : ℕ} {C1 C2 : List ℕ} {c : Multiset ℕ}
    (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hb1 : 1 ≤ b1)
    (hC1_2 : ∀ x ∈ C1, 2 ≤ x) (hC2_2 : ∀ x ∈ C2, 2 ≤ x)
    (hperm : ((C1 ++ C2 : List ℕ) : Multiset ℕ) = c)
    (hd_eq : p + q + t + s = d) (hsum : c.sum = d)
    (hcard_d : 2 * (c.card + s) + b1 + 2 = d)
    (he1_ge2 : 2 * C1.length + 2 ≤ C1.sum) (he2_ge2 : 2 * C2.length + 2 ≤ C2.sum)
    (hlen1 : 3 ≤ 2 * C1.length + 2 - p) (hlen2 : q - 1 ≤ C2.length)
    (hC2_ge4 : ∃ x ∈ C2, 4 ≤ x)
    (hodd_ok : b1 = 1 → Odd (C1.sum - 2 * C1.length) →
      (∃ x ∈ C1, 4 ≤ x) ∨ ((C1.filter (fun x => decide (Odd x))).length ≤ 1 ∧ p ≤ C1.length)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z :=
  realizable_2B_of_split_aux C2.length rfl hp2 hq3 hb1 hC1_2 hC2_2 hperm hd_eq hsum hcard_d
    he1_ge2 he2_ge2 hlen1 hlen2 hC2_ge4 hodd_ok

/-- Helper for `realizable_h1_b_le2_2B_gen`, Case 2a (`b1 = 1`, `Odd vmax`, `vmax ≥ 5`):
    swap `3 ∈ C1_0` with `vmax ∈ C2_0` so `C1'` has odd excess with `vmax ≥ 5` and `C2'` has even excess (`k2 = 2`). -/
private lemma realizable_2B_gen_odd_vmax {d p q t s b1 vmax : ℕ} {C1_0 D0 : List ℕ} {c : Multiset ℕ}
    (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hb1_1 : b1 = 1) (hv_odd : Odd vmax) (hvmax4 : 4 ≤ vmax)
    (hC1_2 : ∀ x ∈ C1_0, 2 ≤ x) (hD0_2 : ∀ x ∈ D0, 2 ≤ x) (hD0_le3 : ∀ x ∈ D0, x ≤ 3)
    (hC1_len : C1_0.length = p) (hC1_e3 : 2 * C1_0.length + 3 ≤ C1_0.sum)
    (hC1_odd : Odd (C1_0.sum - 2 * C1_0.length)) (h3_in_C1 : 3 ∈ C1_0)
    (hperm0 : ((C1_0 ++ vmax :: D0 : List ℕ) : Multiset ℕ) = c)
    (hd_eq : p + q + t + s = d) (hsum_tot : vmax + C1_0.sum + D0.sum = d)
    (hlen_tot : C1_0.length + D0.length + 1 = c.card)
    (hcard_d : 2 * (c.card + s) + b1 + 2 = d) (hpq_le_L1 : p + q ≤ c.card + 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
  set C1' := vmax :: C1_0.erase 3
  set C2' := 3 :: D0
  have hv5 : 5 ≤ vmax := by rcases hv_odd with ⟨k, hk⟩; omega
  have h3_in_D0 : 3 ∈ D0 := by
    have hD0_ge := list_length_mul_le_sum (L := D0) (a := 2) hD0_2
    have hD0_gt : 2 * D0.length < D0.sum := by
      rcases hC1_odd with ⟨a, ha⟩; rcases hv_odd with ⟨b, hb⟩; omega
    by_contra hno3
    have hall2 : ∀ y ∈ D0, y ≤ 2 := fun y hy => by
      have h3 := hD0_le3 y hy
      have hne3 : y ≠ 3 := fun h => hno3 (h ▸ hy)
      omega
    have := list_sum_le_length_mul (L := D0) (a := 2) hall2; omega
  have hD0_e1 : 2 * D0.length + 1 ≤ D0.sum := by
    have hp3 := List.perm_cons_erase h3_in_D0
    have hlen3 := hp3.length_eq; have hsum3 := hp3.sum_eq
    have hge := list_length_mul_le_sum (L := D0.erase 3) (a := 2)
      (fun y hy => hD0_2 y (List.mem_of_mem_erase hy))
    simp only [List.length_cons, List.sum_cons] at hlen3 hsum3; omega
  have hperm' : ((C1' ++ C2' : List ℕ) : Multiset ℕ) = c := by
    rw [← hperm0]; apply Multiset.coe_eq_coe.mpr
    have hp1 : C1_0.Perm (3 :: C1_0.erase 3) := List.perm_cons_erase h3_in_C1
    have h1 : (C1' ++ C2').Perm (vmax :: 3 :: (C1_0.erase 3 ++ D0)) := by
      simp only [C1', C2', List.cons_append]
      exact List.Perm.cons vmax List.perm_middle
    have h2 : (C1_0 ++ vmax :: D0).Perm (3 :: vmax :: (C1_0.erase 3 ++ D0)) := by
      refine (hp1.append_right (vmax :: D0)).trans ?_
      simp only [List.cons_append]
      exact List.Perm.cons 3 List.perm_middle
    exact h1.trans ((List.Perm.swap 3 vmax _).trans h2.symm)
  have hC1'_len : C1'.length = p := by
    have := (List.perm_cons_erase h3_in_C1).length_eq
    simp only [C1', List.length_cons] at this ⊢; omega
  have hC1'_sum : C1'.sum + 3 = C1_0.sum + vmax := by
    have := (List.perm_cons_erase h3_in_C1).sum_eq
    simp only [C1', List.sum_cons] at this ⊢; omega
  have hC2'_len : C2'.length = D0.length + 1 := by simp [C2']
  have hC2'_sum : C2'.sum = 3 + D0.sum := by simp [C2']
  have he1' : Odd (C1'.sum - 2 * C1'.length) ∧ 5 ≤ C1'.sum - 2 * C1'.length := by
    rcases hC1_odd with ⟨a, ha⟩; rcases hv_odd with ⟨b, hb⟩; exact ⟨⟨a + b - 1, by omega⟩, by omega⟩
  have he2' : Even (C2'.sum - 2 * C2'.length) ∧ 2 ≤ C2'.sum - 2 * C2'.length := by
    rcases he1'.1 with ⟨a, ha⟩; exact ⟨⟨s + 1 - a, by omega⟩, by omega⟩
  set s2' := (C2'.sum - 2 * C2'.length - 2) / 2
  set s1' := s - s2'
  have hs2'_eq : 2 * (C2'.length + s2') + 2 = C2'.sum := by
    dsimp only [s2']; rcases he2'.1 with ⟨b, hb⟩; omega
  have hs_ok : s2' ≤ s ∧ C1'.sum - 2 * C1'.length = 2 * s1' + 1 := by
    dsimp only [s1']; omega
  set f1' := C1'.sum - p - s1'
  set f2' := C2'.sum - q - s2'
  have hC1'_2 : ∀ x ∈ C1', 2 ≤ x := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hm
    · omega
    · exact hC1_2 x (List.mem_of_mem_erase hm)
  have hC2'_2 : ∀ x ∈ C2', 2 ≤ x := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hm
    · omega
    · exact hD0_2 x hm
  have hM1' := universal_hasC2Leaves_b1_k1 (d := C1'.sum) (f := f1') (p := p) (s := s1') (C := C1')
    (by dsimp only [f1']; omega) hp2 (by simp [C1']) hC1'_2 (by dsimp only [f1']; omega) rfl (by omega)
    (by
      by_cases ho1 : (C1'.filter (fun x => decide (Odd x))).length ≤ 1
      · exact Or.inl ⟨ho1, by dsimp only [f1']; omega⟩
      · exact Or.inr ⟨by omega, Or.inl ⟨vmax, by simp [C1'], hvmax4⟩⟩)
  have hM2' := universal_hasC2Leaves_b1_k2 (d := C2'.sum) (f := f2') (p := q) (s := s2') (k := 2) (C := C2')
    (by dsimp only [f2']; omega) (by omega) le_rfl (by simp [C2']) hC2'_2
    (by dsimp only [f2']; omega) rfl hs2'_eq
  exact glue_2B_b1 (f1 := f1') (f2 := f2') (s1 := s1') (s2 := s2') (k1 := 1) (k2 := 2)
    (by dsimp only [f1', f2']; omega) (by dsimp only [s1']; omega) (by omega) le_rfl (by omega)
    (by dsimp only [f1']; omega) (by dsimp only [f2']; omega) (by omega) hs2'_eq
    hperm' hd_eq hM1' hM2'

/-- Complete Regime I (`p + q ≤ c.card + 1`) when `∃ x ∈ c, 4 ≤ x` and `2 ≤ (c.filter (3 ≤ ·)).card`! -/
private lemma realizable_h1_b_le2_2B_gen {d p q t s b1 : ℕ} {c : Multiset ℕ}
    (hp2 : 2 ≤ p) (hpq_le : p ≤ q) (hqt_le : q ≤ t) (hq3 : 3 ≤ q)
    (hb1 : 1 ≤ b1) (hc2 : ∀ x ∈ c, 2 ≤ x)
    (hge4 : ∃ x ∈ c, 4 ≤ x) (hge3_2 : 2 ≤ (c.filter (3 ≤ ·)).card)
    (hd_eq : p + q + t + s = d) (hsum : c.sum = d)
    (hcard_d : 2 * (c.card + s) + b1 + 2 = d)
    (hpq_le_L1 : p + q ≤ c.card + 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate ((d - b1) / 2) 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
  have _ := hqt_le
  set L := c.sort (· ≥ ·)
  have hL_perm : (L : Multiset ℕ) = c := Multiset.sort_eq c (· ≥ ·)
  have hL_sort : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort c (· ≥ ·)
  have hL_len : L.length = c.card := by rw [← hL_perm, Multiset.coe_card]
  have hL_sum : L.sum = d := by rw [← Multiset.sum_coe, hL_perm, hsum]
  have hL2 : ∀ x ∈ L, 2 ≤ x := fun x hx => hc2 x (hL_perm ▸ Multiset.mem_coe.mpr hx)
  cases hL_eq : L with
  | nil => rw [hL_eq] at hL_len; simp at hL_len; omega
  | cons vmax rest =>
    rw [hL_eq] at hL_perm hL_sort hL_len hL_sum hL2
    simp only [List.length_cons] at hL_len
    simp only [List.sum_cons] at hL_sum
    have hvmax_ge : ∀ x ∈ rest, x ≤ vmax := (List.pairwise_cons.mp hL_sort).1
    have hrest_sort : rest.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hL_sort).2
    have hrest2 : ∀ x ∈ rest, 2 ≤ x := fun x hx => hL2 x (by simp [hx])
    have hvmax4 : 4 ≤ vmax := by
      rcases hge4 with ⟨x, hx, hx4⟩
      have hxL : x ∈ vmax :: rest := Multiset.mem_coe.mp (hL_perm.symm ▸ hx)
      rcases List.mem_cons.mp hxL with rfl | hxr
      · exact hx4
      · exact hx4.trans (hvmax_ge x hxr)
    have hrest_sum_ge : 2 * rest.length + 1 ≤ rest.sum := by
      have h1 : 1 ≤ (rest.filter (fun x => decide (3 ≤ x))).length := by
        have htot : (c.filter (3 ≤ ·)).card = ((vmax :: rest).filter (fun x => decide (3 ≤ x))).length := by
          rw [← hL_perm, Multiset.filter_coe, Multiset.coe_card]
        simp only [List.filter_cons, decide_eq_true (by omega : 3 ≤ vmax), ↓reduceIte, List.length_cons] at htot
        omega
      have hne : rest.filter (fun x => decide (3 ≤ x)) ≠ [] := List.ne_nil_of_length_pos h1
      rcases List.exists_mem_of_ne_nil _ hne with ⟨u, hu⟩
      have hmu := List.mem_filter.mp hu
      have hu3 : 3 ≤ u := of_decide_eq_true hmu.2
      have hperm_u := List.perm_cons_erase hmu.1
      have hlen_u := hperm_u.length_eq; have hsum_u := hperm_u.sum_eq
      have hge_er := list_length_mul_le_sum (L := rest.erase u) (a := 2)
        (fun y hy => hrest2 y (List.mem_of_mem_erase hy))
      simp only [List.length_cons, List.sum_cons] at hlen_u hsum_u; omega
    -- Subcase 1: `rest.sum = 2 * rest.length + 1`, i.e., `rest = 3 :: replicate (rest.length - 1) 2`.
    by_cases hrest_e1 : rest.sum = 2 * rest.length + 1
    · have hp_le_rest : p ≤ rest.length := by omega
      set C1 := rest.take p
      set C2 := vmax :: rest.drop p
      have hsp : C1.sum + (rest.drop p).sum = rest.sum := by
        simpa only [C1, List.sum_append] using congrArg List.sum (List.take_append_drop p rest)
      have hlsp : C1.length + (rest.drop p).length = rest.length := by
        simpa only [C1, List.length_append] using congrArg List.length (List.take_append_drop p rest)
      have hC1_len : C1.length = p := by simp only [C1, List.length_take]; omega
      have hC1_ge : 2 * C1.length + 1 ≤ C1.sum := by
        have hne : rest ≠ [] := List.ne_nil_of_length_pos (by omega)
        cases hrc : rest with
        | nil => exact (hne hrc).elim
        | cons r0 rs =>
          rw [hrc] at hrest_sort hrest2 hrest_sum_ge
          have hr0_ge : ∀ x ∈ rs, x ≤ r0 := (List.pairwise_cons.mp hrest_sort).1
          have hr0_3 : 3 ≤ r0 := by
            by_contra hlt
            have hall2 : ∀ x ∈ r0 :: rs, x ≤ 2 := fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hm
              · omega
              · exact (hr0_ge x hm).trans (by omega)
            have hle := list_sum_le_length_mul (L := r0 :: rs) (a := 2) hall2
            omega
          have htake : C1 = r0 :: rs.take (p - 1) := by
            simp only [C1, hrc]; cases p with
            | zero => omega
            | succ p' => simp
          have hge_t := list_length_mul_le_sum (L := rs.take (p - 1)) (a := 2)
            (fun y hy => hrest2 y (List.mem_cons_of_mem r0 (List.mem_of_mem_take hy)))
          have hlt_len : (rs.take (p - 1)).length = p - 1 := by
            simp only [List.length_take]; rw [hrc] at hp_le_rest; simp at hp_le_rest; omega
          rw [htake]; simp only [List.length_cons, List.sum_cons, hlt_len]; omega
      have hdrop_ge := list_length_mul_le_sum (L := rest.drop p) (a := 2)
        (fun y hy => hrest2 y (List.mem_of_mem_drop hy))
      have hC1_sum : C1.sum = 2 * p + 1 := by omega
      have hC1_odd : (C1.filter (fun x => decide (Odd x))).length ≤ 1 := by
        have h1 := list_odd_le_sum_sub_two_len (C := C1) (fun x hx => hrest2 x (List.mem_of_mem_take hx))
        omega
      have hperm12 : ((C1 ++ C2 : List ℕ) : Multiset ℕ) = c := by
        rw [← hL_perm]
        apply Multiset.coe_eq_coe.mpr
        have h1 : (C1 ++ vmax :: rest.drop p).Perm (vmax :: (C1 ++ rest.drop p)) := List.perm_middle
        simpa only [C1, List.take_append_drop] using h1
      have hC2_len : C2.length = (rest.drop p).length + 1 := by simp [C2]
      have hC2_sum : C2.sum = vmax + (rest.drop p).sum := by simp [C2]
      have hf2_ge3 : 3 ≤ t - (p + 1) := by omega
      have hM1 := universal_hasC2Leaves_b1_k1 (d := C1.sum) (f := p + 1) (p := p) (s := 0) (C := C1)
        (by omega) hp2 (List.ne_nil_of_length_pos (by omega))
        (fun x hx => hrest2 x (List.mem_of_mem_take hx)) (by omega) rfl (by omega)
        (Or.inl ⟨hC1_odd, by omega⟩)
      have hM2 := universal_hasC2Leaves_b1_k2 (d := C2.sum) (f := t - (p + 1)) (p := q) (s := s) (k := b1 + 1) (C := C2)
        hf2_ge3 (by omega) (by omega) (by simp [C2])
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm
          · omega
          · exact hrest2 x (List.mem_of_mem_drop hm))
        (by omega) rfl (by omega)
      exact glue_2B_b1 (f1 := p + 1) (f2 := t - (p + 1)) (s1 := 0) (s2 := s) (k1 := 1) (k2 := b1 + 1)
        (by omega) (by omega) (by omega) le_rfl (by omega)
        (by omega) (by omega) (by omega) (by omega)
        hperm12 hd_eq hM1 hM2
    · -- Subcase 2: `2 * rest.length + 2 ≤ rest.sum`.
      have hrest_e2 : 2 * rest.length + 2 ≤ rest.sum := by omega
      have hp_le_rest : p ≤ rest.length := by omega
      set C1_0 := rest.take p
      set D0 := rest.drop p
      set C2_0 := vmax :: D0
      have hsp : C1_0.sum + D0.sum = rest.sum := by
        simpa only [C1_0, D0, List.sum_append] using congrArg List.sum (List.take_append_drop p rest)
      have hlsp : C1_0.length + D0.length = rest.length := by
        simpa only [C1_0, D0, List.length_append] using congrArg List.length (List.take_append_drop p rest)
      have hC1_len : C1_0.length = p := by simp only [C1_0, List.length_take]; omega
      have hD0_len : D0.length = rest.length - p := by simp only [D0, List.length_drop]
      have hC2_len : C2_0.length = rest.length - p + 1 := by simp only [C2_0, List.length_cons, hD0_len]
      have hC1_e2 : 2 * C1_0.length + 2 ≤ C1_0.sum := by
        by_contra hlt
        have h1 : C1_0.sum ≤ 2 * p + 1 := by omega
        have hC1_ge2 : ∀ x ∈ C1_0, 2 ≤ x := fun x hx => hrest2 x (List.mem_of_mem_take hx)
        have hC1_2_in : 2 ∈ C1_0 := by
          by_contra hno2
          have hall3 : ∀ x ∈ C1_0, 3 ≤ x := fun x hx => by
            have := hC1_ge2 x hx; have : x ≠ 2 := fun heq => hno2 (heq ▸ hx); omega
          have hge := list_length_mul_le_sum (L := C1_0) (a := 3) hall3
          omega
        have hD0_le2 : ∀ y ∈ D0, y ≤ 2 := fun y hy => by
          have hpw : (C1_0 ++ D0).Pairwise (· ≥ ·) := by
            rw [show C1_0 ++ D0 = rest from List.take_append_drop _ _]; exact hrest_sort
          exact (List.pairwise_append.mp hpw).2.2 2 hC1_2_in y hy
        have hD0_sum := list_sum_le_length_mul (L := D0) (a := 2) hD0_le2
        omega
      have hC2_e2 : 2 * C2_0.length + 2 ≤ C2_0.sum := by
        have hD0_ge := list_length_mul_le_sum (L := D0) (a := 2) (fun y hy => hrest2 y (List.mem_of_mem_drop hy))
        simp only [C2_0, List.length_cons, List.sum_cons]; omega
      have hperm0 : ((C1_0 ++ C2_0 : List ℕ) : Multiset ℕ) = c := by
        rw [← hL_perm]; apply Multiset.coe_eq_coe.mpr
        have h1 : (C1_0 ++ vmax :: D0).Perm (vmax :: (C1_0 ++ D0)) := List.perm_middle
        simpa only [C1_0, D0, List.take_append_drop] using h1
      have hC1_2 : ∀ x ∈ C1_0, 2 ≤ x := fun x hx => hrest2 x (List.mem_of_mem_take hx)
      have hC2_2 : ∀ x ∈ C2_0, 2 ≤ x := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm
        · omega
        · exact hrest2 x (List.mem_of_mem_drop hm)
      by_cases hgood0 : b1 = 1 → Odd (C1_0.sum - 2 * C1_0.length) →
          (∃ x ∈ C1_0, 4 ≤ x) ∨ ((C1_0.filter (fun x => decide (Odd x))).length ≤ 1 ∧ p ≤ C1_0.length)
      · exact realizable_2B_of_split hp2 hq3 hb1 hC1_2 hC2_2 hperm0 hd_eq hsum hcard_d
          hC1_e2 hC2_e2 (by omega) (by omega) ⟨vmax, by simp [C2_0], hvmax4⟩ hgood0
      · push Not at hgood0
        rcases hgood0 with ⟨hb1_1, hC1_odd, hC1_le3, hC1_o_ge2⟩
        have hC1_o2 : 2 ≤ (C1_0.filter (fun x => decide (Odd x))).length := by
          by_contra hle; have := hC1_o_ge2 (by omega); omega
        have hrest_le3 : ∀ x ∈ rest, x ≤ 3 := fun x hx => by
          rcases List.mem_append.mp ((List.take_append_drop p rest).symm ▸ hx) with h1 | h2
          · have := hC1_le3 x h1; omega
          · have hpw : (C1_0 ++ D0).Pairwise (· ≥ ·) := by
              rw [show C1_0 ++ D0 = rest from List.take_append_drop _ _]; exact hrest_sort
            have hC1_ne : C1_0 ≠ [] := List.ne_nil_of_length_pos (by omega)
            rcases List.exists_mem_of_ne_nil C1_0 hC1_ne with ⟨u, hu⟩
            have hu3 : u ≤ 3 := by have := hC1_le3 u hu; omega
            exact ((List.pairwise_append.mp hpw).2.2 u hu x h2).trans hu3
        have h3_in_C1 : 3 ∈ C1_0 := by
          have hne : C1_0.filter (fun x => decide (Odd x)) ≠ [] := List.ne_nil_of_length_pos (by omega)
          rcases List.exists_mem_of_ne_nil _ hne with ⟨u, hu⟩
          have hm := List.mem_filter.mp hu
          have ho : Odd u := of_decide_eq_true hm.2
          have h2 := hC1_2 u hm.1
          have h3 : u < 4 := hC1_le3 u hm.1
          rcases ho with ⟨k, hk⟩
          have hu_eq : u = 3 := by omega
          exact hu_eq ▸ hm.1
        have hC1_e3 : 2 * C1_0.length + 3 ≤ C1_0.sum := by
          rcases hC1_odd with ⟨k, hk⟩; omega
        -- Case 2a: `Odd vmax` (`vmax ≥ 5`): swap `3 ∈ C1_0` with `vmax ∈ C2_0`.
        by_cases hv_odd : Odd vmax
        · exact realizable_2B_gen_odd_vmax (D0 := D0) hp2 hq3 hb1_1 hv_odd hvmax4 hC1_2
            (fun y hy => hrest2 y (List.mem_of_mem_drop hy))
            (fun y hy => hrest_le3 y (List.mem_of_mem_drop hy))
            hC1_len hC1_e3 hC1_odd h3_in_C1 hperm0 hd_eq (by omega) (by omega) hcard_d hpq_le_L1
        · -- Case 2b: `Even vmax` (`vmax ≥ 4`).
          have hv_ev : Even vmax := Nat.not_odd_iff_even.mp hv_odd
          by_cases h2_in_D0 : 2 ∈ D0
          · -- Swap `3 ∈ C1_0` with `2 ∈ D0` so `C1'` has even excess `≥ 2` and `C2'` has `vmax ∈ C2'`.
            set C1' := 2 :: C1_0.erase 3
            set C2' := vmax :: 3 :: D0.erase 2
            have hC1'_len : C1'.length = p := by
              have := (List.perm_cons_erase h3_in_C1).length_eq
              simp only [C1', List.length_cons] at this ⊢; omega
            have hC1'_sum : C1'.sum + 1 = C1_0.sum := by
              have := (List.perm_cons_erase h3_in_C1).sum_eq
              simp only [C1', List.sum_cons] at this ⊢; omega
            have hC2'_len : C2'.length = C2_0.length := by
              have := (List.perm_cons_erase h2_in_D0).length_eq
              simp only [C2', C2_0, List.length_cons] at this ⊢; omega
            have hC2'_sum : C2'.sum = C2_0.sum + 1 := by
              have := (List.perm_cons_erase h2_in_D0).sum_eq
              simp only [C2', C2_0, List.sum_cons] at this ⊢; omega
            have hperm' : ((C1' ++ C2' : List ℕ) : Multiset ℕ) = c := by
              rw [← hperm0]; apply Multiset.coe_eq_coe.mpr
              have hp1 : C1_0.Perm (3 :: C1_0.erase 3) := List.perm_cons_erase h3_in_C1
              have hp2' : D0.Perm (2 :: D0.erase 2) := List.perm_cons_erase h2_in_D0
              have h1 : (C1' ++ C2').Perm (2 :: vmax :: 3 :: (C1_0.erase 3 ++ D0.erase 2)) := by
                simp only [C1', C2', List.cons_append]
                apply List.Perm.cons 2
                refine List.perm_middle.trans ?_
                apply List.Perm.cons vmax
                exact List.perm_middle
              have h2 : (C1_0 ++ C2_0).Perm (3 :: vmax :: 2 :: (C1_0.erase 3 ++ D0.erase 2)) := by
                refine (hp1.append (hp2'.cons vmax)).trans ?_
                simp only [List.cons_append]
                apply List.Perm.cons 3
                refine List.perm_middle.trans ?_
                apply List.Perm.cons vmax
                exact List.perm_middle
              have h3 : (2 :: vmax :: 3 :: (C1_0.erase 3 ++ D0.erase 2)).Perm
                  (3 :: vmax :: 2 :: (C1_0.erase 3 ++ D0.erase 2)) :=
                (List.Perm.swap vmax 2 _).trans ((List.Perm.cons vmax (List.Perm.swap 3 2 _)).trans (List.Perm.swap 3 vmax _))
              exact h1.trans (h3.trans h2.symm)
            have hC1'_2 : ∀ x ∈ C1', 2 ≤ x := fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hm
              · omega
              · exact hC1_2 x (List.mem_of_mem_erase hm)
            have hC2'_2 : ∀ x ∈ C2', 2 ≤ x := fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hm
              · omega
              · rcases List.mem_cons.mp hm with rfl | hm2
                · omega
                · exact hrest2 x (List.mem_of_mem_drop (List.mem_of_mem_erase hm2))
            exact realizable_2B_of_split hp2 hq3 hb1 hC1'_2 hC2'_2 hperm' hd_eq hsum hcard_d
              (by omega) (by omega) (by omega) (by omega)
              ⟨vmax, by simp [C2'], hvmax4⟩
              (fun _ hodd => by exfalso; rcases hC1_odd with ⟨a, ha⟩; rcases hodd with ⟨b, hb⟩; omega)
          · -- `2 ∉ D0`: `C1_0` is all `3`s (`p ≥ 3` odd); move one `3` from `C1_0` to `C2_0`.
            have hC1_all3 : ∀ x ∈ C1_0, x = 3 := by
              intro x hx
              have hlt4 : x < 4 := hC1_le3 x hx
              have hge2 : 2 ≤ x := hC1_2 x hx
              by_cases hD0_ne : D0 = []
              · simp only [D0, List.drop_eq_nil_iff] at hD0_ne; omega
              · rcases List.exists_mem_of_ne_nil D0 hD0_ne with ⟨y, hy⟩
                have hy3 : 3 ≤ y := by
                  have := hrest2 y (List.mem_of_mem_drop hy)
                  have hne2 : y ≠ 2 := fun h => h2_in_D0 (h ▸ hy)
                  omega
                have hpw : (C1_0 ++ D0).Pairwise (· ≥ ·) := by
                  rw [show C1_0 ++ D0 = rest from List.take_append_drop _ _]; exact hrest_sort
                have hxy : x ≥ y := (List.pairwise_append.mp hpw).2.2 x hx y hy
                omega
            have hC1_sum3 : C1_0.sum = 3 * p := by
              have h1 := list_length_mul_le_sum (L := C1_0) (a := 3) (fun x hx => by rw [hC1_all3 x hx])
              have h2 := list_sum_le_length_mul (L := C1_0) (a := 3) (fun x hx => by rw [hC1_all3 x hx])
              omega
            have hp_odd3 : Odd p ∧ 3 ≤ p := by rcases hC1_odd with ⟨a, ha⟩; exact ⟨⟨a, by omega⟩, by omega⟩
            set C1' := C1_0.erase 3
            set C2' := 3 :: C2_0
            have hC1'_len : C1'.length = p - 1 := by
              have := (List.perm_cons_erase h3_in_C1).length_eq
              simp only [List.length_cons] at this; dsimp only [C1']; omega
            have hC1'_sum : C1'.sum = 3 * (p - 1) := by
              have := (List.perm_cons_erase h3_in_C1).sum_eq
              simp only [List.sum_cons] at this; dsimp only [C1']; omega
            have hperm' : ((C1' ++ C2' : List ℕ) : Multiset ℕ) = c := by
              rw [← hperm0]; apply Multiset.coe_eq_coe.mpr
              have hp1 : C1_0.Perm (3 :: C1') := List.perm_cons_erase h3_in_C1
              exact List.perm_middle.trans (hp1.symm.append_right C2_0)
            have hC1'_2 : ∀ x ∈ C1', 2 ≤ x := fun x hx => hC1_2 x (List.mem_of_mem_erase hx)
            have hC2'_2 : ∀ x ∈ C2', 2 ≤ x := fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hm
              · omega
              · exact hC2_2 x hm
            exact realizable_2B_of_split hp2 hq3 hb1 hC1'_2 hC2'_2 hperm' hd_eq hsum hcard_d
              (by omega) (by simp [C2']; omega) (by omega) (by simp only [C2', List.length_cons]; omega)
              ⟨vmax, by simp [C2', C2_0], hvmax4⟩
              (fun _ hodd => by exfalso; rcases hp_odd3.1 with ⟨a, ha⟩; rcases hodd with ⟨b, hb⟩; omega)

/-- Complete `p = 2, 3 ≤ q ≤ t, o > b1 + 2, ∃ x ∈ c, 4 ≤ x` case via `glue_2B_b1`:
    peels the two smallest odd elements `u1 ≤ u2` of `c` into `C1 = [u1, u2]` (`k1 = 2, k2 = b1`). -/
private lemma realizable_h1_b_le2_p2_ogt {d q t s b1 : ℕ} {c : Multiset ℕ}
    (hq3 : 3 ≤ q) (hqt_le : q ≤ t) (hs1 : 1 ≤ s) (hb1 : 1 ≤ b1)
    (hc2 : ∀ x ∈ c, 2 ≤ x) (hge4 : ∃ x ∈ c, 4 ≤ x)
    (hd_eq : 2 + q + t + s = d) (hsum : c.sum = d)
    (hcard_d : 2 * (c.card + s) + b1 + 2 = d)
    (ho_gt : b1 + 2 < (c.filter Odd).card) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = 2 ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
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
    rw [hsum, ← hO_len] at hmod; exact Nat.even_iff.mpr (by omega)
  have hO_ge5 : b1 + 4 ≤ O.length := by rcases hO_par with ⟨k, hk⟩; omega
  have hO_mem : ∀ x ∈ O, Odd x ∧ 3 ≤ x := fun x hx => by
    have hm := List.mem_filter.mp hx
    have ho : Odd x := of_decide_eq_true hm.2; have h2 := hL2 x hm.1
    rcases ho with ⟨k, hk⟩; exact ⟨⟨k, hk⟩, by omega⟩
  have hE_mem : ∀ x ∈ E, Even x ∧ 2 ≤ x := fun x hx => by
    have hm := List.mem_filter.mp hx; exact ⟨of_decide_eq_true hm.2, hL2 x hm.1⟩
  rcases O with _ | ⟨u1, _ | ⟨u2, O_rest⟩⟩
  · simp at hO_ge5
  · simp at hO_ge5
  · simp only [List.length_cons] at hO_ge5
    have hu1_mem : Odd u1 ∧ 3 ≤ u1 := hO_mem u1 (by simp)
    have hu2_mem : Odd u2 ∧ 3 ≤ u2 := hO_mem u2 (by simp)
    have hOr_mem : ∀ x ∈ O_rest, Odd x ∧ 3 ≤ x := fun x hx => hO_mem x (by simp [hx])
    have hu1_le_u2 : u1 ≤ u2 := (List.pairwise_cons.mp hO_sort).1 u2 (by simp)
    have hu2_le_Or : ∀ x ∈ O_rest, u2 ≤ x := fun x hx =>
      (List.pairwise_cons.mp (List.pairwise_cons.mp hO_sort).2).1 x hx
    set C1 : List ℕ := [u1, u2]
    set C2 : List ℕ := O_rest ++ E
    have hperm : ((C1 ++ C2 : List ℕ) : Multiset ℕ) = c := by
      rw [← hL_perm]; apply Multiset.coe_eq_coe.mpr
      simpa only [C1, C2, List.cons_append, List.nil_append] using hOE_p
    have hsum_tot : C1.sum + C2.sum = d := by rw [← List.sum_append, ← Multiset.sum_coe, hperm, hsum]
    have hlen_tot : C1.length + C2.length = c.card := by rw [← List.length_append, ← Multiset.coe_card, hperm]
    have hC1_2 : ∀ x ∈ C1, 2 ≤ x := fun x hx => by
      simp only [C1, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    have hC2_2 : ∀ x ∈ C2, 2 ≤ x := fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · have := (hOr_mem x h).2; omega
      · exact (hE_mem x h).2
    have hC2_ge4 : ∃ x ∈ C2, 4 ≤ x := by
      by_cases hu2_4 : 4 ≤ u2
      · have hne : O_rest ≠ [] := by intro h0; rw [h0] at hO_ge5; simp at hO_ge5
        rcases List.exists_mem_of_ne_nil O_rest hne with ⟨x, hx⟩
        exact ⟨x, List.mem_append.mpr (Or.inl hx), le_trans hu2_4 (hu2_le_Or x hx)⟩
      · have hu1_3 : u1 = 3 := by omega
        have hu2_3 : u2 = 3 := by omega
        rcases hge4 with ⟨x, hxc, hx4⟩
        have hx12 : x ∈ C1 ++ C2 := Multiset.mem_coe.mp (hperm.symm ▸ hxc)
        rcases List.mem_append.mp hx12 with h1 | h2
        · simp only [C1, List.mem_cons, List.not_mem_nil, or_false] at h1; omega
        · exact ⟨x, h2, hx4⟩
    have hC2_odd_sum : O_rest.length * u2 ≤ O_rest.sum :=
      list_length_mul_le_sum (L := O_rest) (a := u2) hu2_le_Or
    have hE_sum_ge : E.length * 2 ≤ E.sum :=
      list_length_mul_le_sum (L := E) (a := 2) (fun x hx => (hE_mem x hx).2)
    have hC2_bd : u1 + u2 + 12 ≤ C2.sum + 2 * C2.length + b1 := by
      have hC2_s : C2.sum = O_rest.sum + E.sum := List.sum_append
      have hC2_l : C2.length = O_rest.length + E.length := List.length_append
      by_cases hu2_5 : 5 ≤ u2
      · have h3u2 : 3 * u2 ≤ O_rest.length * u2 := Nat.mul_le_mul_right u2 (by omega)
        omega
      · have hu2_3 : u2 = 3 := by rcases hu2_mem.1 with ⟨k, hk⟩; omega
        have hu1_3 : u1 = 3 := by omega
        by_cases hE_pos : 1 ≤ E.length
        · have h3u2 : 3 * u2 ≤ O_rest.length * u2 := Nat.mul_le_mul_right u2 (by omega)
          omega
        · have hE_nil : E = [] := List.eq_nil_of_length_eq_zero (by omega)
          rcases hC2_ge4 with ⟨x, hxC2, hx4⟩
          have hxOr : x ∈ O_rest := by simpa [C2, hE_nil] using hxC2
          have hx5 : 5 ≤ x := by rcases (hOr_mem x hxOr).1 with ⟨k, hk⟩; omega
          have hOr_sum : 2 * 3 + x ≤ O_rest.sum := by
            have hp := (List.perm_cons_erase hxOr).sum_eq
            have hle : (O_rest.erase x).length * 3 ≤ (O_rest.erase x).sum :=
              list_length_mul_le_sum (fun y hy => (hOr_mem y (List.mem_of_mem_erase hy)).2)
            have hlen_e := (List.perm_cons_erase hxOr).length_eq
            simp only [List.length_cons, List.sum_cons] at hlen_e hp; omega
          omega
    set s1 := (u1 + u2 - 6) / 2
    set f1 := (u1 + u2 + 2) / 2
    have hu_ev : Even (u1 + u2) := by rcases hu1_mem.1 with ⟨k1, hk1⟩; rcases hu2_mem.1 with ⟨k2, hk2⟩; exact ⟨k1 + k2 + 1, by omega⟩
    have hs1_le : s1 ≤ s := by
      have hC2_e : 2 * C2.length + b1 + 2 ≤ C2.sum := by
        have h1 : O_rest.length * 3 ≤ O_rest.sum :=
          list_length_mul_le_sum (fun x hx => (hOr_mem x hx).2)
        have hC2_s : C2.sum = O_rest.sum + E.sum := List.sum_append
        have hC2_l : C2.length = O_rest.length + E.length := List.length_append
        omega
      rcases hu_ev with ⟨k, hk⟩; simp only [C1, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hsum_tot hlen_tot
      dsimp only [s1]; omega
    have hf1_ge3 : 3 ≤ f1 := by rcases hu_ev with ⟨k, hk⟩; dsimp only [f1]; omega
    have hf2_ge3 : 3 ≤ t - f1 := by
      rcases hu_ev with ⟨k, hk⟩
      simp only [C1, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hsum_tot hlen_tot
      dsimp only [f1]; omega
    have hM1 := universal_hasC2Leaves_b1_k2 (d := C1.sum) (f := f1) (p := 2) (s := s1) (k := 2) (C := C1)
      hf1_ge3 le_rfl le_rfl (by simp [C1]) hC1_2
      (by simp [C1]; rcases hu_ev with ⟨k, hk⟩; dsimp only [f1, s1]; omega) rfl
      (by simp [C1]; rcases hu_ev with ⟨k, hk⟩; dsimp only [s1]; omega)
    have hC2_ne : C2 ≠ [] := by intro h0; rw [h0] at hC2_ge4; simp at hC2_ge4
    have hC2_f2 : (t - f1) + q + (s - s1) = C2.sum := by
      simp only [C1, List.sum_cons, List.sum_nil] at hsum_tot
      rcases hu_ev with ⟨k, hk⟩; dsimp only [f1, s1]; omega
    have hC2_card : 2 * (C2.length + (s - s1)) + b1 = C2.sum := by
      simp only [C1, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hsum_tot hlen_tot
      rcases hu_ev with ⟨k, hk⟩; dsimp only [s1]; omega
    have hM2 : HasFaceAtGen C2.sum (t - f1) 1 ((t - f1) ::ₘ q ::ₘ Multiset.replicate (s - s1) 1)
        (1 ::ₘ (Multiset.replicate ((C2.sum - b1) / 2) 2 + Multiset.replicate (b1 - 1) 1)) (C2 : Multiset ℕ) := by
      by_cases hb1_2 : 2 ≤ b1
      · exact universal_hasC2Leaves_b1_k2 (d := C2.sum) (f := t - f1) (p := q) (s := s - s1) (k := b1) (C := C2)
          hf2_ge3 (by omega) hb1_2 hC2_ne hC2_2 hC2_f2 rfl hC2_card
      · have hb1_1 : b1 = 1 := by omega
        subst hb1_1
        have hC2_o : 1 < (C2.filter (fun x => decide (Odd x))).length := by
          have h1 : C2.filter (fun x => decide (Odd x)) = O_rest := by
            simp only [C2, List.filter_append]
            rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (hOr_mem x hx).1),
                List.filter_eq_nil_iff.mpr (fun x hx => by simp [Nat.not_odd_iff_even.mpr (hE_mem x hx).1])]
            simp
          rw [h1]; omega
        exact universal_hasC2Leaves_b1_k1 (d := C2.sum) (f := t - f1) (p := q) (s := s - s1) (C := C2)
          hf2_ge3 (by omega) hC2_ne hC2_2 hC2_f2 rfl hC2_card (Or.inr ⟨hC2_o, Or.inl hC2_ge4⟩)
    exact glue_2B_b1 (f1 := f1) (f2 := t - f1) (s1 := s1) (s2 := s - s1) (k1 := 2) (k2 := b1)
      (by omega) (by omega) (by omega) (by omega) hb1
      (by simp [C1]; rcases hu_ev with ⟨k, hk⟩; dsimp only [f1, s1]; omega)
      hC2_f2
      (by simp [C1]; rcases hu_ev with ⟨k, hk⟩; dsimp only [s1]; omega)
      hC2_card hperm hd_eq hM1 hM2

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
  have ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate (a.count 1) 1 := by
    conv_lhs => rw [hsp, h1_filt, ← hL_perm]
    simp only [multiset_coe_cons_eq, Multiset.coe_nil, Multiset.cons_add, zero_add]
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
    conv_lhs => rw [hsp, h2, h1]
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
    (hb3_le : b.count 3 ≤ s) (_hs_lt : s < c.count 3) :
    1 ≤ b.count 1 ∧ 1 ≤ c.count 2 ∧
    b = Multiset.replicate (b.count 3) 3 + Multiset.replicate (b.count 2) 2 + Multiset.replicate (b.count 1) 1 ∧
    c = Multiset.replicate (c.count 3) 3 + Multiset.replicate (c.count 2) 2 ∧
    c.count 3 + b.count 3 = 2 * s + b.count 1 + 2 ∧
    3 * (c.count 3 - b.count 3) + 2 * (c.count 2 + b.count 3) = d - b.count 3 ∧
    (d - b.count 3 - b.count 1) / 2 = b.count 2 + b.count 3 ∧
    (c.count 3 - b.count 3) + (c.count 2 + b.count 3) = c.card := by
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
    conv_lhs => rw [hsp1, h3, hsp2, h2, h1, ← add_assoc]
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
    conv_lhs => rw [hsp, h3, h2]
  refine ⟨hb1, hc2_pos, hb_eq, hc_eq, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem solution_impl : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro d hd10 a b c ha hb hc ha4 hab hac hsum hb6 hc6 hr3 hrb2 hrc2 ha2 hone hbase hbranch hal hbl hcl hlcm
  rcases unpack_r3_a ha ha4 hr3 ha2 with ⟨p, q, t, hp2, hpq_le, hqt_le, hq3, hs1, ha_card, ha_eq, hd_eq, hle_t, ht_in⟩
  set s := a.count 1
  have hsum_card : (s + 3) + b.card + c.card = d + 2 := by rw [← ha_card]; exact hsum
  have h_23_fast_lift : (∀ x ∈ b, x ≤ 3) → (∀ y ∈ c, y ≤ 3) → b.count 3 ≤ s → s < c.count 3 →
      (p = 2 ∨ (b.count 3 < s ∧ p + q ≤ (s - b.count 3) + 3) ∨
        (b.count 3 = s ∧ p + q ≤ c.card + 1)) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro hb3 hc3 hb3_le hs_lt hcond
    rcases unpack_23_lift hb hc hone.1 hone.2 hb3 hc3 hsum_card hb3_le hs_lt with
      ⟨hb1, hc2_pos, hb_eq, hc_eq, hcb3, hd'_sum, hb2_eq, hc_card_eq⟩
    set k := b.count 3
    set s' := s - k
    set o' := c.count 3 - k
    set e' := c.count 2 + k
    set d' := d - k
    have hfast : (p - 1 ≤ e' ∧ p + 4 ≤ t) ∨ (1 ≤ s' ∧ p + q ≤ s' + 3) ∨ (s' = 0 ∧ p + q ≤ o' + e' + 1) := by
      rcases hcond with hp2_eq | ⟨hlt, hpq⟩ | ⟨heq, hpq⟩
      · left
        have ht6 : 6 ≤ t := by
          by_cases hk0 : k = 0
          · omega
          · omega
        omega
      · exact Or.inr (Or.inl ⟨by omega, hpq⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    have hreal' := realizable_h1_b_le2_2B_23_fast (d := d') (p := p) (q := q) (t := t)
      (s := s') (b1 := b.count 1) (o := o') (e := e')
      hp2 hpq_le hqt_le hq3 hb1 (by omega) (by omega) (by omega) (by omega) hfast
    rw [hb2_eq] at hreal'
    have hlifted := lift_opA_from_b_le2_23 (d' := d') (k := k) (b2 := b.count 2) (b1 := b.count 1)
      (c3' := o') (c2 := c.count 2) (a := p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s' 1)
      (by omega) hreal'
    have hd_back : d' + k = d := by omega
    refine realizable_cast hd_back ?_
    rcases hlifted with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx, ha_eq]
      simp only [Multiset.cons_add, ← Multiset.replicate_add]
      rw [show s' + k = s by omega]
    · exact hfy.trans hb_eq.symm
    · rw [hfz, show o' + k = c.count 3 by omega]; exact hc_eq.symm
  by_cases hc3 : ∀ y ∈ c, y ≤ 3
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
    rcases hbranch with ⟨hb2, hfl⟩ | ⟨ha2_eq, _⟩ | ⟨_, ⟨y4, hy4_in, hy4_ge4⟩, _⟩ | ⟨_, hlt, ⟨m, hm_in, hm_le⟩⟩ | ⟨_, heq, ⟨m, hm_in, hm_le⟩⟩
    · -- `(c.filter (3 ≤ ·)).card ≤ 1` with `c ≤ 3` contradicts `c.count 3 > s ≥ 1`
      exfalso
      have hcnt3 : (c.filter (3 ≤ ·)).card = c.count 3 := by
        have hf : c.filter (3 ≤ ·) = c.filter (3 = ·) := by
          apply Multiset.filter_congr; intro y hy; have := hc3 y hy; omega
        rw [hf, ← Multiset.count_eq_card_filter_eq]
      omega
    · have hp_2 : p = 2 := by
        have h2in : 2 ∈ a := Multiset.count_pos.mp (by omega)
        rw [ha_eq] at h2in
        simp only [Multiset.mem_cons, Multiset.mem_replicate] at h2in
        rcases h2in with h | h | h | ⟨_, h⟩ <;> omega
      exact h_23_fast_lift hb3 hc3 hb3_le hs_lt (Or.inl hp_2)
    · exfalso; have := hc3 y4 hy4_in; omega
    · have hm_t := hle_t m hm_in
      exact h_23_fast_lift hb3 hc3 hb3_le hs_lt (Or.inr (Or.inl ⟨hlt, by omega⟩))
    · have hm_t := hle_t m hm_in
      exact h_23_fast_lift hb3 hc3 hb3_le hs_lt (Or.inr (Or.inr ⟨heq, by omega⟩))
  · push Not at hc3
    rcases hc3 with ⟨y4, hy4_in, hy4_ge4⟩
    have hb2 : ∀ x ∈ b, x ≤ 2 := by
      rcases hbase with hb2 | ⟨_, hc3', _, _⟩
      · exact hb2
      · exfalso; have := hc3' y4 hy4_in; omega
    rcases unpack_b_le2 hb hc hone.1 hone.2 hb2 hsum_card with ⟨hb1, hb_eq, hc2, hcard_d⟩
    rw [ha_eq, hb_eq]
    by_cases hge3_2 : 2 ≤ (c.filter (3 ≤ ·)).card
    · rcases hbranch with ⟨_, hfl⟩ | ⟨ha2_eq, hor⟩ | ⟨_, _, ⟨m, hm_in, hm_le⟩⟩ | ⟨hc3', _, _⟩ | ⟨hc3', _, _⟩
      · omega
      · have hp_2 : p = 2 := by
          have h2in : 2 ∈ a := Multiset.count_pos.mp (by omega)
          rw [ha_eq] at h2in
          simp only [Multiset.mem_cons, Multiset.mem_replicate] at h2in
          rcases h2in with h | h | h | ⟨_, h⟩ <;> omega
        rcases hor with hc3' | hodd_gt
        · exfalso; have := hc3' y4 hy4_in; omega
        · rw [hp_2] at hd_eq ⊢
          exact realizable_h1_b_le2_p2_ogt hq3 hqt_le hs1 hb1 hc2 ⟨y4, hy4_in, hy4_ge4⟩
            hd_eq hc.2.1 hcard_d hodd_gt
      · have hm_t := hle_t m hm_in
        exact realizable_h1_b_le2_2B_gen hp2 hpq_le hqt_le hq3 hb1 hc2 ⟨y4, hy4_in, hy4_ge4⟩
          hge3_2 hd_eq hc.2.1 hcard_d (by omega)
      · exfalso; have := hc3' y4 hy4_in; omega
      · exfalso; have := hc3' y4 hy4_in; omega
    · -- Pure flower: `(c.filter (3 ≤ ·)).card = 1`
      have hge3_pos : 1 ≤ (c.filter (3 ≤ ·)).card :=
        Multiset.card_pos.mpr (fun h0 => by
          have hm : y4 ∈ c.filter (3 ≤ ·) := Multiset.mem_filter.mpr ⟨hy4_in, by omega⟩
          rw [h0] at hm; simp at hm)
      have hge3_eq1 : (c.filter (3 ≤ ·)).card = 1 := by omega
      rcases Multiset.card_eq_one.mp hge3_eq1 with ⟨v, hv_eq⟩
      have hsp := (Multiset.filter_add_not (3 ≤ ·) c).symm
      have h2_eq : c.filter (fun x => ¬ 3 ≤ x) = Multiset.replicate (c.card - 1) 2 := by
        have hlen : (c.filter (fun x => ¬ 3 ≤ x)).card = c.card - 1 := by
          have := congrArg Multiset.card hsp; rw [Multiset.card_add, hv_eq, Multiset.card_singleton] at this; omega
        rw [← hlen]
        exact Multiset.eq_replicate.mpr ⟨rfl, fun x hx => by
          rcases Multiset.mem_filter.mp hx with ⟨hxc, hlt⟩; have := hc2 x hxc; omega⟩
      have hc_fl : c = v ::ₘ Multiset.replicate (c.card - 1) 2 :=
        hsp.trans (by rw [hv_eq, h2_eq, Multiset.singleton_add])
      have hsum_fl : v + 2 * (c.card - 1) = d := by
        rw [← hc.2.1, hc_fl]; simp; omega
      rw [hc_fl]
      exact realizable_h1_b_le2_flower hp2 hpq_le hqt_le hq3 hs1 hb1 (by omega) hd_eq hsum_fl (by omega)

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1.solution_impl
