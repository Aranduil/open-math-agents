import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

-- Proof of H1.R1.H3.R1.H2 (bounded-3 s < min(b3, c3), b2 >= 2) for genus-0 r(a) = 3 one-sided-leaf covers
-- Credit: @pokemonlover1234
--
-- Proves the s < min(b3, c3) and 2 <= b2 branch of the bounded-3 residual (b <= 3, c <= 3,
-- 1 in b, 1 notin c, a.count 2 <= 1, r(a) = 3, h = 0).
-- 1. Decouples 3-chain gluing into three per-bin integer intervals [binL, binR] with discrete IVT.
-- 2. Closes s = 1 and s = 2 by four explicit {0, 1}-split witnesses plus finite Bool tables.
-- 3. Closes s >= 3 via: (a) finite Nat checker for s in {3, 4, 5}, d <= 30; (b) direct single-point
-- Mode 1 / Mode 3 formulas for (p, q) in {(2,3), (2,4), (3,3), (3,4), (4,4)} and for d - 3s <= 17;
-- and (c) Mode 1 two-stage water-fill (v0/vHi for FL, uHi / linear mod-3 R1 box for FR) + 3-bin IVT.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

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

/-- Symmetric lift of a multi-tree on `d - 1` darts to a marked `(w, 1)` edge on `d` darts. -/
private lemma multiTree_to_edge_w1 {d w : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw2 : 2 ≤ w) (hd1 : 1 ≤ d) (hle : b_rem.card + c_rem.card + 1 ≤ d)
    (hmt : HasMultiTree (d - 1) ((w - 1) ::ₘ b_rem) c_rem) :
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (1 ::ₘ c_rem) w 1 :=
  edgeAt_symm (multiTree_to_edge_1v hw2 hd1 (by omega) (multiTree_symm hmt))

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

-- Write your proof section here (keep 'end <namespace>' at the bottom).


-- =====================================================================
-- Section 3B: Geometric Gluers (3-chain & C4/C4_32 bridges)
-- =====================================================================

/-- A genus-0 multi-tree on `Fin d` with two vertex-disjoint marked edges `(w1, v1)` and `(w2, v2)`. -/
private def HasMultiTreeTwoEdges (d : ℕ) (b c : Multiset ℕ) (w1 v1 w2 v2 : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u1 u2 : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u1 = w1 ∧ oL z u1 = v1 ∧ oL y u2 = w2 ∧ oL z u2 = v2 ∧
    ¬ y.SameCycle u1 u2 ∧ ¬ z.SameCycle u1 u2

private lemma hasMultiTreeTwoEdges_cast {d d' w1 v1 w2 v2 : ℕ} (h : d = d') {b c : Multiset ℕ}
    (ht : HasMultiTreeTwoEdges d b c w1 v1 w2 v2) :
    HasMultiTreeTwoEdges d' b c w1 v1 w2 v2 := by
  subst h; exact ht

private lemma hasMultiTreeTwoEdges_symm {d w1 v1 w2 v2 : ℕ} {b c : Multiset ℕ}
    (ht : HasMultiTreeTwoEdges d b c w1 v1 w2 v2) :
    HasMultiTreeTwoEdges d c b v1 w1 v2 w2 := by
  rcases ht with ⟨x, y, z, u1, u2, hxyz, htr, hfx, hfy, hfz, hy1, hz1, hy2, hz2, hny, hnz⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]; intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({g⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x⁻¹, z⁻¹, g⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x⁻¹, g⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    intro i j; rcases htr i j with ⟨g, hg, hgi⟩; exact ⟨g, hsub hg, hgi⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, u1, u2, hxyz', htr', ?_, by rw [fullCycleType_inv, hfz], by rw [fullCycleType_inv, hfy],
    by rw [oL_inv, hz1], by rw [oL_inv, hy1], by rw [oL_inv, hz2], by rw [oL_inv, hy2],
    fun h => hnz ((sameCycle_inv_iff z u1 u2).mp h), fun h => hny ((sameCycle_inv_iff y u1 u2).mp h)⟩
  rw [fullCycleType_inv, hfx, Nat.add_comm b.card c.card]

/-- Base `d = 3` path with two disjoint edges `(1, 2)` and `(2, 1)`. -/
private lemma hasMultiTreeTwoEdges_base_d3 :
    HasMultiTreeTwoEdges 3 (1 ::ₘ ({2} : Multiset ℕ)) (2 ::ₘ ({1} : Multiset ℕ)) 1 2 2 1 := by
  let x : Perm (Fin 3) := formPermProd [[0, 1, 2]]
  let y : Perm (Fin 3) := formPermProd [[1, 2]]
  let z : Perm (Fin 3) := formPermProd [[0, 1]]
  let fx : Fin 3 → Fin 3 | 0 => 1 | 1 => 2 | 2 => 0
  let fy : Fin 3 → Fin 3 | 0 => 0 | 1 => 2 | 2 => 1
  let fz : Fin 3 → Fin 3 | 0 => 1 | 1 => 0 | 2 => 2
  let paths : Fin 3 → List Bool | 0 => [] | 1 => [true] | 2 => [false, true]
  have hfxv : ∀ v : Fin 3, x v = fx v := fun v => by fin_cases v <;> decide
  have hfyv : ∀ v : Fin 3, y v = fy v := fun v => by fin_cases v <;> decide
  have hfzv : ∀ v : Fin 3, z v = fz v := fun v => by fin_cases v <;> decide
  have ⟨hxyz, htr⟩ := mkBaseTrans (by omega : 0 < 3) x y z fy fz fx paths hfyv hfzv hfxv (by decide) (by decide)
  have hfx : fullCycleType x = ({3} : Multiset ℕ) :=
    fullCycleType_of_formPermProd x [[0, 1, 2]] rfl (by decide) (by decide) (by decide)
  have hfy : fullCycleType y = 1 ::ₘ ({2} : Multiset ℕ) := by
    have h := fullCycleType_of_formPermProd y [[1, 2]] rfl (by decide) (by decide) (by decide)
    rw [h]; change 2 ::ₘ {1} = 1 ::ₘ {2}; simp only [← Multiset.singleton_add]; abel
  have hfz : fullCycleType z = 2 ::ₘ ({1} : Multiset ℕ) :=
    fullCycleType_of_formPermProd z [[0, 1]] rfl (by decide) (by decide) (by decide)
  have hy0 : oL y 0 = 1 := (oL_eq_one_iff y 0).mpr (hfyv 0)
  have hz2 : oL z 2 = 1 := (oL_eq_one_iff z 2).mpr (hfzv 2)
  have hy2 : oL y 2 = 2 :=
    (mkBaseOrbit y fy hfyv 2 2 (by omega) (by decide) (by decide)).1
  have hz0 : oL z 0 = 2 :=
    (mkBaseOrbit z fz hfzv 0 2 (by omega) (by decide) (by decide)).1
  refine ⟨x, y, z, 0, 2, hxyz, htr, ?_, hfy, hfz, hy0, hz0, hy2, hz2,
    fun h => by have := oL_of_sameCycle h; omega, fun h => by have := oL_of_sameCycle h; omega⟩
  simpa using hfx

/-- Universal constructor for `HasMultiTreeTwoEdges` when the second edge is `(1, 2)` and
    `w1, v1 ≥ 1, w1 + v1 ≥ 3`: applies `lift_opB` to a `universal_multiTree_edgeAt` on `d - 1` darts. -/
private lemma hasMultiTreeTwoEdges_of_12 {d w1 v1 : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hwv1 : 3 ≤ w1 + v1)
    (hnonempty : 1 ≤ b_rem.card + c_rem.card)
    (hb_pos : ∀ x ∈ b_rem, 0 < x) (hc_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : w1 + 1 + b_rem.sum = d) (hcsum : v1 + 2 + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 3 ≤ d) :
    HasMultiTreeTwoEdges d (w1 ::ₘ 1 ::ₘ b_rem) (v1 ::ₘ 2 ::ₘ c_rem) w1 v1 1 2 := by
  have hd_ge4 : 4 ≤ d := by omega
  have ht' : HasMultiTreeEdgeAt (d - 1) (w1 ::ₘ b_rem) (v1 ::ₘ 1 ::ₘ c_rem) w1 v1 := by
    apply universal_multiTree_edgeAt (d - 1) (w := w1) (v := v1) (b_rem := b_rem) (c_rem := 1 ::ₘ c_rem)
    · simp; omega
    · exact hw1
    · exact hv1
    · exact hwv1
    · exact hb_pos
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | h; omega; exact hc_pos y h
    · omega
    · simp; omega
    · simp; omega
    · exact Or.inr (Multiset.mem_cons_self 1 c_rem)
  rcases ht' with ⟨x, y, z, u1, hxyz, htr, hfx, hfy, hfz, hyu1, hzu1⟩
  let f' := (w1 ::ₘ b_rem).card + (v1 ::ₘ 1 ::ₘ c_rem).card - 1
  have hf'_eq : f' = b_rem.card + c_rem.card + 2 := by simp [f']; omega
  -- Find a fixed point `u` of `z` disjoint from `u1`'s `z`-cycle:
  have hex_u : ∃ u : Fin (d - 1), oL z u = 1 ∧ ¬ z.SameCycle u u1 := by
    by_cases hv1_eq : v1 = 1
    · -- At least 2 fixed points of `z` exist since `1 ::ₘ 1 ::ₘ c_rem` has `count 1 ≥ 2`:
      have hcnt : 2 ≤ (Finset.univ.filter (fun v : Fin (d - 1) => oL z v = 1)).card := by
        have h1 := (mul_count_fullCycleType z 1).symm
        rw [hfz, hv1_eq] at h1
        have hc2 : 2 ≤ (1 ::ₘ 1 ::ₘ c_rem).count 1 := by simp
        omega
      have hlt : ({u1} : Finset (Fin (d - 1))).card < (Finset.univ.filter (fun v => oL z v = 1)).card := by
        simp; omega
      rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨u, hu_mem, hu_ne⟩
      have hozu : oL z u = 1 := (Finset.mem_filter.mp hu_mem).2
      have hzu_fix : z u = u := (oL_eq_one_iff z u).mp hozu
      refine ⟨u, hozu, fun hsc => ?_⟩
      have hm : u1 ∈ orbSet z u := mem_orbSet.mpr hsc
      rw [orbSet_eq_singleton hzu_fix, Finset.mem_singleton] at hm
      exact hu_ne (Finset.mem_singleton.mpr hm.symm)
    · have h1_in : 1 ∈ fullCycleType z := by rw [hfz]; simp
      rcases exists_mem_oL_of_mem_fullCycleType h1_in with ⟨u, hozu⟩
      refine ⟨u, hozu, fun hsc => ?_⟩
      have := oL_of_sameCycle hsc; omega
  rcases hex_u with ⟨u, hozu, hnz_uu1⟩
  -- Since `z u = u` and `d - 1 ≥ 3`, transitivity gives `y u ≠ u`, hence `x (y u) = u ≠ y u`, so `oL x (y u) = f'`!
  have hzu_fix : z u = u := (oL_eq_one_iff z u).mp hozu
  have hyu_ne : y u ≠ u := by
    intro hyu_eq
    have hex_w : ∃ w : Fin (d - 1), w ≠ u := by
      by_contra hall; push Not at hall
      have hc : Fintype.card (Fin (d - 1)) ≤ ({u} : Finset (Fin (d - 1))).card :=
        Finset.card_le_card fun v _ => Finset.mem_singleton.mpr (hall v)
      simp only [Fintype.card_fin, Finset.card_singleton] at hc; omega
    rcases hex_w with ⟨w, hwu⟩
    rcases (transitive_iff_yz hxyz).mp htr u w with ⟨g, hg, hguw⟩
    have hfix : ∀ f ∈ Subgroup.closure ({y, z} : Set (Perm (Fin (d - 1)))), f u = u := by
      intro f hf; induction hf using Subgroup.closure_induction with
      | mem s hs => rcases hs with rfl | rfl; exact hyu_eq; exact hzu_fix
      | one => rfl
      | mul f1 f2 _ _ ih1 ih2 => simp [ih2, ih1]
      | inv f _ ih => have h := perm_inv_apply f u; rwa [ih] at h
    exact hwu (hguw.symm.trans (hfix g hg))
  have hox_yu : oL x (y u) = f' := by
    have hxyu : x (y u) = u := by
      have h1 := congrArg (fun p : Perm (Fin (d - 1)) => p u) hxyz
      simp only [Perm.mul_apply, Perm.one_apply, hzu_fix] at h1; exact h1
    have hne1 : oL x (y u) ≠ 1 := fun h => hyu_ne (((oL_eq_one_iff x (y u)).mp h).symm.trans hxyu)
    have hmem : oL x (y u) ∈ fullCycleType x := oL_mem_fullCycleType x (y u)
    rw [hfx, Multiset.mem_cons] at hmem
    rcases hmem with heq | hrep
    · exact heq
    · exact absurd (Multiset.mem_replicate.mp hrep).2 hne1
  -- Apply `lift_opB` at `u`!
  obtain ⟨hxyz', htr', hfx', hfy', hfz', hoy0, hoz0, hsc_z0, hz_ne, _, hy_keep⟩ := lift_opB hxyz htr u
  let t := swap u.succ (0 : Fin ((d - 1) + 1))
  let ty := swap (y u).succ (0 : Fin ((d - 1) + 1))
  let x' := ext0 x * ty
  let y' := ext0 y
  let z' := t * ext0 z
  have hfx_f' : fullCycleType x = f' ::ₘ Multiset.replicate (d - 1 - f') 1 := hfx
  have hfx_eq : fullCycleType x' = (f' + 1) ::ₘ Multiset.replicate ((d - 1) - f') 1 := by
    rw [hfx_f', hox_yu] at hfx'
    have hc : fullCycleType x' + {f'} = ((f' + 1) ::ₘ Multiset.replicate ((d - 1) - f') 1) + {f'} := by
      rw [hfx']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfy_eq : fullCycleType y' = w1 ::ₘ 1 ::ₘ b_rem := by
    rw [hfy', hfy]; simp only [← Multiset.singleton_add]; abel
  have hfz_eq : fullCycleType z' = v1 ::ₘ 2 ::ₘ c_rem := by
    rw [hfz, hozu] at hfz'
    have hc : fullCycleType z' + {1} = (v1 ::ₘ 2 ::ₘ c_rem) + {1} := by
      rw [hfz']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hy'_u1 : oL y' u1.succ = w1 := by rw [(hy_keep u1).1, hyu1]
  have hz'_u1 : oL z' u1.succ = v1 := by rw [(hz_ne u1 hnz_uu1).1, hzu1]
  have hny' : ¬ y'.SameCycle u1.succ 0 := fun hsc => ext0_not_sameCycle_zero y u1 hsc
  have hnz' : ¬ z'.SameCycle u1.succ 0 := fun hsc => (hz_ne u1 hnz_uu1).2 (hsc_z0.trans hsc.symm)
  refine hasMultiTreeTwoEdges_cast (by omega : (d - 1) + 1 = d)
    ⟨x', y', z', u1.succ, 0, hxyz', htr', ?_, hfy_eq, hfz_eq,
      hy'_u1, hz'_u1, hoy0, by rw [hoz0, hozu], hny', hnz'⟩
  have hcard : (w1 ::ₘ 1 ::ₘ b_rem).card + (v1 ::ₘ 2 ::ₘ c_rem).card - 1 = f' + 1 := by
    simp [f']; omega
  have hsub : (d - 1) + 1 - (f' + 1) = (d - 1) - f' := by omega
  rw [hcard, hsub]; exact hfx_eq

private lemma hasMultiTreeTwoEdges_of_21 {d w1 v1 : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hwv1 : 3 ≤ w1 + v1)
    (hnonempty : 1 ≤ b_rem.card + c_rem.card)
    (hb_pos : ∀ x ∈ b_rem, 0 < x) (hc_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : w1 + 2 + b_rem.sum = d) (hcsum : v1 + 1 + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 3 ≤ d) :
    HasMultiTreeTwoEdges d (w1 ::ₘ 2 ::ₘ b_rem) (v1 ::ₘ 1 ::ₘ c_rem) w1 v1 2 1 :=
  hasMultiTreeTwoEdges_symm (hasMultiTreeTwoEdges_of_12 hv1 hw1 (by omega)
    (by omega) hc_pos hb_pos hcsum hbsum (by omega))

/-- 2-edge glue a `HasMultiTreeEdgeAt` onto the first marked edge `(w1, v1)` of a
    `HasMultiTreeTwoEdges`, leaving the second marked edge `(w2, v2)` untouched as `HasEdgeAt`. -/
private lemma glue_2edge_multiTreeTwoEdges {d1 d2 w1 v1 w1' v1' w2 v2 : ℕ}
    {b1' c1' b2'' c2'' : Multiset ℕ}
    (ht1 : HasMultiTreeEdgeAt d1 (w1 ::ₘ b1') (v1 ::ₘ c1') w1 v1)
    (ht2 : HasMultiTreeTwoEdges d2 (w1' ::ₘ w2 ::ₘ b2'') (v1' ::ₘ v2 ::ₘ c2'') w1' v1' w2 v2) :
    HasEdgeAt (d1 + d2)
      (((b1'.card + c1'.card + 1) ::ₘ Multiset.replicate (d1 - (b1'.card + c1'.card + 1)) 1) +
       ((b2''.card + c2''.card + 3) ::ₘ Multiset.replicate (d2 - (b2''.card + c2''.card + 3)) 1))
      ((w1 + w1') ::ₘ w2 ::ₘ (b1' + b2''))
      ((v1 + v1') ::ₘ v2 ::ₘ (c1' + c2'')) w2 v2 := by
  rcases ht1 with ⟨x1, y1, z1, u1, hxyz1, htr1, hfx1, hfy1, hfz1, hyu1, hzu1⟩
  rcases ht2 with ⟨x2, y2, z2, u2a, u2b, hxyz2, htr2, hfx2, hfy2, hfz2, hy2a, hz2a, hy2b, hz2b, hny2, hnz2⟩
  let e1 : Fin (d1 + d2) := finSumFinEquiv (Sum.inl u1)
  let e2 : Fin (d1 + d2) := finSumFinEquiv (Sum.inr u2a)
  let eb : Fin (d1 + d2) := finSumFinEquiv (Sum.inr u2b)
  let τ := swap e1 e2
  let x' := permSum x1 x2
  let y' := permSum y1 y2 * τ
  let z' := τ * permSum z1 z2
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x1 x2 * permSum y1 y2 * (τ * τ) * permSum z1 z2 := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x1 * y1 * z1) (x2 * y2 * z2) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz1, hxyz2, permSum_one]
  have htr' : Transitive x' y' z' := glue_2edge_transitive hxyz1 hxyz2 htr1 htr2 u1 u2a
  have hfx' : fullCycleType x' =
      ((b1'.card + c1'.card + 1) ::ₘ Multiset.replicate (d1 - (b1'.card + c1'.card + 1)) 1) +
      ((b2''.card + c2''.card + 3) ::ₘ Multiset.replicate (d2 - (b2''.card + c2''.card + 3)) 1) := by
    rw [show x' = permSum x1 x2 from rfl, permSum_fullCycleType, hfx1, hfx2]
    have h1 : (w1 ::ₘ b1').card + (v1 ::ₘ c1').card - 1 = b1'.card + c1'.card + 1 := by simp; omega
    have h2 : (w1' ::ₘ w2 ::ₘ b2'').card + (v1' ::ₘ v2 ::ₘ c2'').card - 1 = b2''.card + c2''.card + 3 := by simp; omega
    rw [h1, h2]
  have hny : ¬ (permSum y1 y2).SameCycle e1 e2 := permSum_not_sameCycle_lr y1 y2 u1 u2a
  have hnz : ¬ (permSum z1 z2).SameCycle e1 e2 := permSum_not_sameCycle_lr z1 z2 u1 u2a
  have hfy' : fullCycleType y' = (w1 + w1') ::ₘ w2 ::ₘ (b1' + b2'') := by
    have h := fullCycleType_mul_swap (permSum y1 y2) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy1, hfy2, hyu1, hy2a] at h
    have hc : fullCycleType y' + ({w1} + {w1'}) = ((w1 + w1') ::ₘ w2 ::ₘ (b1' + b2'')) + ({w1} + {w1'}) := by
      calc fullCycleType y' + ({w1} + {w1'}) = fullCycleType y' + {w1, w1'} := rfl
        _ = (w1 ::ₘ b1') + (w1' ::ₘ w2 ::ₘ b2'') + {w1 + w1'} := h
        _ = ((w1 + w1') ::ₘ w2 ::ₘ (b1' + b2'')) + ({w1} + {w1'}) := by simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfz' : fullCycleType z' = (v1 + v1') ::ₘ v2 ::ₘ (c1' + c2'') := by
    have h := fullCycleType_swap_mul (permSum z1 z2) hnz
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfz1, hfz2, hzu1, hz2a] at h
    have hc : fullCycleType z' + ({v1} + {v1'}) = ((v1 + v1') ::ₘ v2 ::ₘ (c1' + c2'')) + ({v1} + {v1'}) := by
      calc fullCycleType z' + ({v1} + {v1'}) = fullCycleType z' + {v1, v1'} := rfl
        _ = (v1 ::ₘ c1') + (v1' ::ₘ v2 ::ₘ c2'') + {v1 + v1'} := h
        _ = ((v1 + v1') ::ₘ v2 ::ₘ (c1' + c2'')) + ({v1} + {v1'}) := by simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hny_eb1 : ¬ (permSum y1 y2).SameCycle e1 eb := permSum_not_sameCycle_lr y1 y2 u1 u2b
  have hny_eb2 : ¬ (permSum y1 y2).SameCycle e2 eb := fun h => hny2 ((permSum_sameCycle_inr y1 y2 u2a u2b).mp h)
  have hnz_eb1 : ¬ (permSum z1 z2).SameCycle e1 eb := permSum_not_sameCycle_lr z1 z2 u1 u2b
  have hnz_eb2 : ¬ (permSum z1 z2).SameCycle e2 eb := fun h => hnz2 ((permSum_sameCycle_inr z1 z2 u2a u2b).mp h)
  have hy'_eb : oL y' eb = w2 := by
    rw [oL_mul_swap_other (permSum y1 y2) hny_eb1 hny_eb2, permSum_oL_inr, hy2b]
  have hz'_eb : oL z' eb = v2 := by
    rw [oL_swap_mul_other (permSum z1 z2) hnz_eb1 hnz_eb2, permSum_oL_inr, hz2b]
  exact ⟨x', y', z', eb, hxyz', htr', hfx', hfy', hfz', hy'_eb, hz'_eb⟩

/-- 3-multi-tree chain gluer: glues `T_1`, `T_2`, `T_3` across two `(3, 3)` hubs. -/
private lemma chain2hub_glue {d1 d2 d3 w1 v1 w2a v2a w2b v2b w3 v3 : ℕ}
    {b1' c1' b2'' c2'' b3' c3' : Multiset ℕ}
    (hw12 : w1 + w2a = 3) (hv12 : v1 + v2a = 3)
    (hw23 : w2b + w3 = 3) (hv23 : v2b + v3 = 3)
    (ht1 : HasMultiTreeEdgeAt d1 (w1 ::ₘ b1') (v1 ::ₘ c1') w1 v1)
    (ht2 : HasMultiTreeTwoEdges d2 (w2a ::ₘ w2b ::ₘ b2'') (v2a ::ₘ v2b ::ₘ c2'') w2a v2a w2b v2b)
    (ht3 : HasMultiTreeEdgeAt d3 (w3 ::ₘ b3') (v3 ::ₘ c3') w3 v3) :
    ∃ x y z : Perm (Fin (d1 + d2 + d3)),
      fullCycleType x =
        (b1'.card + c1'.card + 1) ::ₘ (b2''.card + c2''.card + 3) ::ₘ (b3'.card + c3'.card + 1) ::ₘ
        Multiset.replicate ((d1 - (b1'.card + c1'.card + 1)) +
                            (d2 - (b2''.card + c2''.card + 3)) +
                            (d3 - (b3'.card + c3'.card + 1))) 1 ∧
      fullCycleType y = 3 ::ₘ 3 ::ₘ (b1' + b2'' + b3') ∧
      fullCycleType z = 3 ::ₘ 3 ::ₘ (c1' + c2'' + c3') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h12 := glue_2edge_multiTreeTwoEdges ht1 ht2
  have h12' : HasEdgeAt (d1 + d2)
      (((b1'.card + c1'.card + 1) ::ₘ Multiset.replicate (d1 - (b1'.card + c1'.card + 1)) 1) +
       ((b2''.card + c2''.card + 3) ::ₘ Multiset.replicate (d2 - (b2''.card + c2''.card + 3)) 1))
      (w2b ::ₘ (3 ::ₘ (b1' + b2''))) (v2b ::ₘ (3 ::ₘ (c1' + c2''))) w2b v2b := by
    rw [hw12, hv12] at h12
    have hb : (3 ::ₘ w2b ::ₘ (b1' + b2'')) = w2b ::ₘ 3 ::ₘ (b1' + b2'') := by
      simp only [← Multiset.singleton_add]; abel
    have hc : (3 ::ₘ v2b ::ₘ (c1' + c2'')) = v2b ::ₘ 3 ::ₘ (c1' + c2'') := by
      simp only [← Multiset.singleton_add]; abel
    rw [hb, hc] at h12; exact h12
  rcases glue_2edge_gen h12' ht3 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, Multiset.replicate_add, Multiset.replicate_add]
    simp only [← Multiset.singleton_add]; abel
  · rw [hfy, hw23]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, hv23]; simp only [← Multiset.singleton_add]; abel

/-- 3-integer decoupling lemma: for `d1 + d2 + d3 = B3 - B1` (`B3, B1 : ℕ`),
    `max 0 d1 + max 0 d2 + max 0 d3 ≤ B3` iff `-B1 ≤ di ≤ B3` for every `i ∈ {1, 2, 3}`! -/
private lemma sum_pos_le_of_box3 {d1 d2 d3 : ℤ} {B3 B1 : ℕ}
    (hsum : d1 + d2 + d3 = (B3 : ℤ) - (B1 : ℤ))
    (h1 : -(B1 : ℤ) ≤ d1 ∧ d1 ≤ (B3 : ℤ))
    (h2 : -(B1 : ℤ) ≤ d2 ∧ d2 ≤ (B3 : ℤ))
    (h3 : -(B1 : ℤ) ≤ d3 ∧ d3 ≤ (B3 : ℤ)) :
    max 0 d1 + max 0 d2 + max 0 d3 ≤ (B3 : ℤ) ∧
    max 0 (-d1) + max 0 (-d2) + max 0 (-d3) ≤ (B1 : ℤ) := by
  omega

/-- Also handle `B1 = 0` for `HasMultiTreeEdgeAt d (w :: b_rem) (v :: c_rem) w v` when `(w, v) ∈ {(1, 2), (2, 1)}`:
    using `multiTree_to_edge_1v` / `multiTree_to_edge_w1` + `universal_multiTree`, NO leaf in `b_rem ∨ c_rem`
    is needed at all (because `v - 1 = 1` or `w - 1 = 1` supplies the `1` to `universal_multiTree`!!)! -/
private lemma multiTreeEdgeAt_321_uncond {d w v B3 B2 B1 C3 C2 : ℕ}
    (hwv : (w = 1 ∧ v = 2) ∨ (w = 2 ∧ v = 1))
    (hnonempty : 1 ≤ B3 + B2 + B1 + C3 + C2)
    (hbsum : w + 3 * B3 + 2 * B2 + B1 = d)
    (hcsum : v + 3 * C3 + 2 * C2 = d)
    (hle : B3 + B2 + B1 + C3 + C2 + 1 ≤ d) :
    HasMultiTreeEdgeAt d
      (w ::ₘ (Multiset.replicate B3 3 + Multiset.replicate B2 2 + Multiset.replicate B1 1))
      (v ::ₘ (Multiset.replicate C3 3 + Multiset.replicate C2 2)) w v := by
  let br : Multiset ℕ := Multiset.replicate B3 3 + Multiset.replicate B2 2 + Multiset.replicate B1 1
  let cr : Multiset ℕ := Multiset.replicate C3 3 + Multiset.replicate C2 2
  have hbr_card : br.card = B3 + B2 + B1 := by simp [br]
  have hcr_card : cr.card = C3 + C2 := by simp [cr]
  have hbr_sum : br.sum = 3 * B3 + 2 * B2 + B1 := by simp [br]; clear * -; omega
  have hcr_sum : cr.sum = 3 * C3 + 2 * C2 := by simp [cr]; clear * -; omega
  have hbr_pos : ∀ x ∈ br, 0 < x := fun x hx => by
    simp only [br, Multiset.mem_add, Multiset.mem_replicate] at hx
    rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> decide
  have hcr_pos : ∀ y ∈ cr, 0 < y := fun y hy => by
    simp only [cr, Multiset.mem_add, Multiset.mem_replicate] at hy
    rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  rcases hwv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hbr_ne : br ≠ 0 := by
      intro h0; have hs := congrArg Multiset.sum h0; simp [hbr_sum] at hs
      clear * - hbsum hcsum hnonempty hs; omega
    have hmt : HasMultiTree (d - 1) br (1 ::ₘ cr) :=
      universal_multiTree (br.card + (1 ::ₘ cr).card) rfl hbr_ne Multiset.cons_ne_zero
        hbr_pos (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => h ▸ Nat.zero_lt_one) (hcr_pos y))
        (by rw [hbr_sum]; clear * - hbsum; omega) (by simp [hcr_sum]; clear * - hcsum; omega)
        (by rw [multiset_gcd_eq_one_of_mem_one (by simp), one_mul, Multiset.card_cons, hbr_card, hcr_card]
            clear * - hle hbsum hcsum hnonempty; omega)
    exact multiTree_to_edge_1v (by decide) (by clear * - hbsum hcsum hnonempty; omega)
      (by rw [hbr_card, hcr_card]; clear * - hle; omega) hmt
  · have hcr_ne : cr ≠ 0 := by
      intro h0; have hs := congrArg Multiset.sum h0; simp [hcr_sum] at hs
      clear * - hbsum hcsum hnonempty hs; omega
    have hmt : HasMultiTree (d - 1) (1 ::ₘ br) cr :=
      universal_multiTree ((1 ::ₘ br).card + cr.card) rfl Multiset.cons_ne_zero hcr_ne
        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ Nat.zero_lt_one) (hbr_pos x)) hcr_pos
        (by simp [hbr_sum]; clear * - hbsum; omega) (by rw [hcr_sum]; clear * - hcsum; omega)
        (by rw [multiset_gcd_eq_one_of_mem_one (by simp), one_mul, Multiset.card_cons, hbr_card, hcr_card]
            clear * - hle hbsum hcsum hnonempty; omega)
    exact multiTree_to_edge_w1 (by decide) (by clear * - hbsum hcsum hnonempty; omega)
      (by rw [hbr_card, hcr_card]; clear * - hle; omega) hmt

private lemma split_cap3 {rem cap1 cap2 cap3 : ℕ} (hle : rem ≤ cap1 + cap2 + cap3) :
    ∃ k1 k2 k3 : ℕ, k1 ≤ cap1 ∧ k2 ≤ cap2 ∧ k3 ≤ cap3 ∧ k1 + k2 + k3 = rem := by
  refine ⟨min rem cap1, min (rem - min rem cap1) cap2, rem - min rem cap1 - min (rem - min rem cap1) cap2,
    ?_, ?_, ?_, ?_⟩ <;> omega

private lemma bin_B_counts {x k : ℕ} {dB : ℤ}
    (_habs : |dB| ≤ (x : ℤ)) (hk : (k : ℤ) ≤ ((x : ℤ) - |dB|) / 2) :
    ∃ B3 B2 B1 : ℕ,
      B3 + B2 + B1 = x ∧
      (B3 : ℤ) - (B1 : ℤ) = dB ∧
      (B3 : ℤ) = max 0 dB + k ∧
      (B1 : ℤ) = max 0 (-dB) + k := by
  rcases le_total 0 dB with h | h
  · rw [abs_of_nonneg h] at hk
    refine ⟨(max 0 dB).toNat + k, x - ((max 0 dB).toNat + k) - ((max 0 (-dB)).toNat + k),
      (max 0 (-dB)).toNat + k, ?_, ?_, ?_, ?_⟩ <;> omega
  · rw [abs_of_nonpos h] at hk
    refine ⟨(max 0 dB).toNat + k, x - ((max 0 dB).toNat + k) - ((max 0 (-dB)).toNat + k),
      (max 0 (-dB)).toNat + k, ?_, ?_, ?_, ?_⟩ <;> omega

private lemma bin_C_counts {y : ℕ} {c3z : ℤ} (h0 : 0 ≤ c3z) (hle : c3z ≤ y) :
    ∃ C3 C2 : ℕ, (C3 : ℤ) = c3z ∧ C3 + C2 = y :=
  ⟨c3z.toNat, y - c3z.toNat, by omega, by omega⟩

private lemma chain3_edge_assign {del1 del2 del3 : ℤ}
    (hdel1 : del1 = 1 ∨ del1 = -1) (hdel3 : del3 = 1 ∨ del3 = -1) (hdel2 : del1 + del2 + del3 = 0) :
    ∃ w1 v1 w2a v2a w3 v3 w2b v2b : ℕ,
      ((w1 = 1 ∧ v1 = 2) ∨ (w1 = 2 ∧ v1 = 1)) ∧
      ((w3 = 1 ∧ v3 = 2) ∨ (w3 = 2 ∧ v3 = 1)) ∧
      w1 + w2a = 3 ∧ v1 + v2a = 3 ∧ w2b + w3 = 3 ∧ v2b + v3 = 3 ∧
      (w1 : ℤ) = (if del1 = 1 then 1 else 2) ∧ (v1 : ℤ) = (if del1 = 1 then 2 else 1) ∧
      (w3 : ℤ) = (if del3 = 1 then 1 else 2) ∧ (v3 : ℤ) = (if del3 = 1 then 2 else 1) ∧
      (w2a + w2b : ℤ) = 3 - del2 / 2 ∧ (v2a + v2b : ℤ) = 3 + del2 / 2 := by
  rcases hdel1 with rfl | rfl <;> rcases hdel3 with rfl | rfl
  · have : del2 = -2 := by omega
    subst this; exact ⟨1, 2, 2, 1, 1, 2, 2, 1, by simp⟩
  · have : del2 = 0 := by omega
    subst this; exact ⟨1, 2, 2, 1, 2, 1, 1, 2, by simp⟩
  · have : del2 = 0 := by omega
    subst this; exact ⟨2, 1, 1, 2, 1, 2, 2, 1, by simp⟩
  · have : del2 = 2 := by omega
    subst this; exact ⟨2, 1, 1, 2, 2, 1, 1, 2, by simp⟩

private lemma chain3_bin_C_and_dB {f1 f2 f3 s B3 B2 B1 C3 C2 : ℕ}
    {del1 del2 del3 : ℤ} {s1 s2 s3 x1 x2 x3 : ℕ}
    (hdel1 : del1 = 1 ∨ del1 = -1) (hdel3 : del3 = 1 ∨ del3 = -1) (hdel2 : del1 + del2 + del3 = 0)
    (hf1 : 2 ≤ f1) (hf2 : 3 ≤ f2) (hf3 : 2 ≤ f3)
    (hs_sum : s1 + s2 + s3 = s) (hx_sum : x1 + x2 + x3 = B3 + B2 + B1)
    (hN_sum : (f1 - 1) + (f2 - 3) + (f3 - 1) = (B3 + B2 + B1) + (C3 + C2))
    (h2s : 2 * (s : ℤ) = (B3 : ℤ) - (B1 : ℤ) + (C3 : ℤ) + 2)
    (h2diff : 2 * ((B3 + B2 + B1 : ℤ) - (C3 + C2 : ℤ)) = (C3 : ℤ) - ((B3 : ℤ) - (B1 : ℤ)))
    (hx1_bounds :
      (if del1 = 1 then 1 else 0) ≤ x1 ∧ x1 ≤ (if del1 = 1 then f1 - 1 else f1 - 2) ∧
      ((f1 - 1 : ℤ) + (if del1 = 1 then 1 else 0) - s1) ≤ 2 * (x1 : ℤ) ∧
      3 * (x1 : ℤ) ≤ 2 * (f1 - 1 : ℤ) + (if del1 = 1 then 1 else 0) - s1 ∧
      (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) ≤ 3 * (x1 : ℤ) ∧
      (x1 : ℤ) ≤ (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) ∧
      (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) - (B3 : ℤ) ≤ 2 * (x1 : ℤ) ∧
      2 * (x1 : ℤ) ≤ (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) + (B1 : ℤ))
    (hx2_bounds :
      (if del2 = 2 then 1 else 0) ≤ x2 ∧ x2 ≤ (f2 - 3) - (if del2 = -2 then 1 else 0) ∧
      ((f2 - 3 : ℤ) + del2 / 2 - s2) ≤ 2 * (x2 : ℤ) ∧
      3 * (x2 : ℤ) ≤ 2 * (f2 - 3 : ℤ) + del2 / 2 - s2 ∧
      (f2 - 3 : ℤ) + s2 + del2 / 2 ≤ 3 * (x2 : ℤ) ∧
      (x2 : ℤ) ≤ (f2 - 3 : ℤ) + s2 + del2 / 2 ∧
      (f2 - 3 : ℤ) + s2 + del2 / 2 - (B3 : ℤ) ≤ 2 * (x2 : ℤ) ∧
      2 * (x2 : ℤ) ≤ (f2 - 3 : ℤ) + s2 + del2 / 2 + (B1 : ℤ))
    (hx3_bounds :
      (if del3 = 1 then 1 else 0) ≤ x3 ∧ x3 ≤ (if del3 = 1 then f3 - 1 else f3 - 2) ∧
      ((f3 - 1 : ℤ) + (if del3 = 1 then 1 else 0) - s3) ≤ 2 * (x3 : ℤ) ∧
      3 * (x3 : ℤ) ≤ 2 * (f3 - 1 : ℤ) + (if del3 = 1 then 1 else 0) - s3 ∧
      (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) ≤ 3 * (x3 : ℤ) ∧
      (x3 : ℤ) ≤ (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) ∧
      (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) - (B3 : ℤ) ≤ 2 * (x3 : ℤ) ∧
      2 * (x3 : ℤ) ≤ (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) + (B1 : ℤ))
    (hcap :
      let dB1 : ℤ := (s1 : ℤ) + ((f1 - 1 : ℤ) - x1) - x1 - (if del1 = 1 then 0 else 1)
      let dB2 : ℤ := (s2 : ℤ) + ((f2 - 3 : ℤ) - x2) - x2 + del2 / 2
      let dB3 : ℤ := (s3 : ℤ) + ((f3 - 1 : ℤ) - x3) - x3 - (if del3 = 1 then 0 else 1)
      (B3 : ℤ) - (max 0 dB1 + max 0 dB2 + max 0 dB3) ≤
        ((x1 : ℤ) - |dB1|) / 2 + ((x2 : ℤ) - |dB2|) / 2 + ((x3 : ℤ) - |dB3|) / 2) :
    ∃ (w1 v1 w2a v2a w3 v3 w2b v2b y1 y2 y3 C3_1 C2_1 C3_2 C2_2 C3_3 C2_3 : ℕ) (dB1 dB2 dB3 : ℤ),
      ((w1 = 1 ∧ v1 = 2) ∨ (w1 = 2 ∧ v1 = 1)) ∧
      ((w3 = 1 ∧ v3 = 2) ∨ (w3 = 2 ∧ v3 = 1)) ∧
      w1 + w2a = 3 ∧ v1 + v2a = 3 ∧ w2b + w3 = 3 ∧ v2b + v3 = 3 ∧
      x1 + y1 = f1 - 1 ∧ x2 + y2 = f2 - 3 ∧ x3 + y3 = f3 - 1 ∧
      C3_1 + C2_1 = y1 ∧ C3_2 + C2_2 = y2 ∧ C3_3 + C2_3 = y3 ∧
      v1 + 3 * C3_1 + 2 * C2_1 = f1 + s1 ∧
      v2a + v2b + 3 * C3_2 + 2 * C2_2 = f2 + s2 ∧
      v3 + 3 * C3_3 + 2 * C2_3 = f3 + s3 ∧
      C3_1 + C3_2 + C3_3 = C3 ∧ C2_1 + C2_2 + C2_3 = C2 ∧
      (w1 : ℤ) + 2 * x1 + dB1 = f1 + s1 ∧
      (w2a + w2b : ℤ) + 2 * x2 + dB2 = f2 + s2 ∧
      (w3 : ℤ) + 2 * x3 + dB3 = f3 + s3 ∧
      dB1 + dB2 + dB3 = (B3 : ℤ) - (B1 : ℤ) ∧
      max 0 dB1 + max 0 dB2 + max 0 dB3 ≤ (B3 : ℤ) ∧
      |dB1| ≤ (x1 : ℤ) ∧ |dB2| ≤ (x2 : ℤ) ∧ |dB3| ≤ (x3 : ℤ) ∧
      (B3 : ℤ) - (max 0 dB1 + max 0 dB2 + max 0 dB3) ≤
        ((x1 : ℤ) - |dB1|) / 2 + ((x2 : ℤ) - |dB2|) / 2 + ((x3 : ℤ) - |dB3|) / 2 := by
  rcases chain3_edge_assign hdel1 hdel3 hdel2 with
    ⟨w1, v1, w2a, v2a, w3, v3, w2b, v2b, hwv1, hwv3, hw12, hv12, hw23, hv23, hw1z, hv1z, hw3z, hv3z, hw2z, hv2z⟩
  obtain ⟨y1, hy1⟩ : ∃ y1 : ℕ, x1 + y1 = f1 - 1 := ⟨f1 - 1 - x1, by clear * - hf1 hx1_bounds; omega⟩
  obtain ⟨y2, hy2⟩ : ∃ y2 : ℕ, x2 + y2 = f2 - 3 := ⟨f2 - 3 - x2, by clear * - hf2 hx2_bounds; omega⟩
  obtain ⟨y3, hy3⟩ : ∃ y3 : ℕ, x3 + y3 = f3 - 1 := ⟨f3 - 1 - x3, by clear * - hf3 hx3_bounds; omega⟩
  rcases bin_C_counts (y := y1) (c3z := (s1 : ℤ) + x1 - y1 - (v1 - 1 : ℤ))
    (by clear * - hf1 hy1 hv1z hx1_bounds; omega) (by clear * - hf1 hy1 hv1z hx1_bounds; omega) with ⟨C3_1, C2_1, hC3_1, hC1_sum⟩
  rcases bin_C_counts (y := y2) (c3z := (s2 : ℤ) + x2 - y2 - del2 / 2)
    (by clear * - hf2 hy2 hx2_bounds; omega) (by clear * - hf2 hy2 hx2_bounds; omega) with ⟨C3_2, C2_2, hC3_2, hC2_sum⟩
  rcases bin_C_counts (y := y3) (c3z := (s3 : ℤ) + x3 - y3 - (v3 - 1 : ℤ))
    (by clear * - hf3 hy3 hv3z hx3_bounds; omega) (by clear * - hf3 hy3 hv3z hx3_bounds; omega) with ⟨C3_3, C2_3, hC3_3, hC3_sum⟩
  obtain ⟨dB1, hdB1⟩ : ∃ dB1 : ℤ, dB1 = (s1 : ℤ) + y1 - x1 - (w1 - 1 : ℤ) := ⟨_, rfl⟩
  obtain ⟨dB2, hdB2⟩ : ∃ dB2 : ℤ, dB2 = (s2 : ℤ) + y2 - x2 + del2 / 2 := ⟨_, rfl⟩
  obtain ⟨dB3, hdB3⟩ : ∃ dB3 : ℤ, dB3 = (s3 : ℤ) + y3 - x3 - (w3 - 1 : ℤ) := ⟨_, rfl⟩
  have hcw : (w1 : ℤ) - 1 + ((w3 : ℤ) - 1) - del2 / 2 = 1 := by clear * - hdel1 hdel3 hdel2 hw1z hw3z; omega
  have hcv : (v1 : ℤ) - 1 + ((v3 : ℤ) - 1) + del2 / 2 = 1 := by clear * - hdel1 hdel3 hdel2 hv1z hv3z; omega
  have hC3_tot : C3_1 + C3_2 + C3_3 = C3 := by
    clear * - hf1 hf2 hf3 hy1 hy2 hy3 hs_sum hx_sum hN_sum h2s h2diff hC3_1 hC3_2 hC3_3 hcv; omega
  have hC2_tot : C2_1 + C2_2 + C2_3 = C2 := by
    clear * - hf1 hf2 hf3 hy1 hy2 hy3 hC1_sum hC2_sum hC3_sum hx_sum hN_sum hC3_tot; omega
  have hdB_sum : dB1 + dB2 + dB3 = (B3 : ℤ) - (B1 : ℤ) := by
    clear * - hf1 hf2 hf3 hy1 hy2 hy3 hs_sum hx_sum hN_sum h2s h2diff hdB1 hdB2 hdB3 hcw; omega
  have hbox := sum_pos_le_of_box3 hdB_sum
    (by clear * - hf1 hy1 hw1z hdB1 hx1_bounds; omega)
    (by clear * - hf2 hy2 hdB2 hx2_bounds; omega)
    (by clear * - hf3 hy3 hw3z hdB3 hx3_bounds; omega)
  have hdB1_eq : (s1 : ℤ) + ((f1 - 1 : ℤ) - x1) - x1 - (if del1 = 1 then 0 else 1) = dB1 := by
    clear * - hf1 hy1 hw1z hdB1; omega
  have hdB2_eq : (s2 : ℤ) + ((f2 - 3 : ℤ) - x2) - x2 + del2 / 2 = dB2 := by
    clear * - hf2 hy2 hdB2; omega
  have hdB3_eq : (s3 : ℤ) + ((f3 - 1 : ℤ) - x3) - x3 - (if del3 = 1 then 0 else 1) = dB3 := by
    clear * - hf3 hy3 hw3z hdB3; omega
  dsimp only at hcap; rw [hdB1_eq, hdB2_eq, hdB3_eq] at hcap
  exact ⟨w1, v1, w2a, v2a, w3, v3, w2b, v2b, y1, y2, y3, C3_1, C2_1, C3_2, C2_2, C3_3, C2_3, dB1, dB2, dB3,
    hwv1, hwv3, hw12, hv12, hw23, hv23, hy1, hy2, hy3, hC1_sum, hC2_sum, hC3_sum,
    by clear * - hf1 hy1 hC3_1 hC1_sum; omega,
    by clear * - hf2 hy2 hv2z hC3_2 hC2_sum; omega,
    by clear * - hf3 hy3 hC3_3 hC3_sum; omega,
    hC3_tot, hC2_tot,
    by clear * - hf1 hy1 hdB1; omega,
    by clear * - hf2 hy2 hw2z hdB2; omega,
    by clear * - hf3 hy3 hdB3; omega,
    hdB_sum, hbox.1,
    by rw [abs_le]; clear * - hf1 hy1 hw1z hdB1 hx1_bounds; omega,
    by rw [abs_le]; clear * - hf2 hy2 hdB2 hx2_bounds; omega,
    by rw [abs_le]; clear * - hf3 hy3 hw3z hdB3 hx3_bounds; omega,
    hcap⟩

private lemma chain3_B_split {B3 B2 B1 x1 x2 x3 : ℕ} {dB1 dB2 dB3 : ℤ}
    (hx_sum : x1 + x2 + x3 = B3 + B2 + B1)
    (hdB_sum : dB1 + dB2 + dB3 = (B3 : ℤ) - (B1 : ℤ))
    (hbox : max 0 dB1 + max 0 dB2 + max 0 dB3 ≤ (B3 : ℤ))
    (habs1 : |dB1| ≤ (x1 : ℤ)) (habs2 : |dB2| ≤ (x2 : ℤ)) (habs3 : |dB3| ≤ (x3 : ℤ))
    (hcap : (B3 : ℤ) - (max 0 dB1 + max 0 dB2 + max 0 dB3) ≤
      ((x1 : ℤ) - |dB1|) / 2 + ((x2 : ℤ) - |dB2|) / 2 + ((x3 : ℤ) - |dB3|) / 2) :
    ∃ B3_1 B2_1 B1_1 B3_2 B2_2 B1_2 B3_3 B2_3 B1_3 : ℕ,
      B3_1 + B2_1 + B1_1 = x1 ∧ (B3_1 : ℤ) - B1_1 = dB1 ∧
      B3_2 + B2_2 + B1_2 = x2 ∧ (B3_2 : ℤ) - B1_2 = dB2 ∧
      B3_3 + B2_3 + B1_3 = x3 ∧ (B3_3 : ℤ) - B1_3 = dB3 ∧
      B3_1 + B3_2 + B3_3 = B3 ∧ B2_1 + B2_2 + B2_3 = B2 ∧ B1_1 + B1_2 + B1_3 = B1 := by
  obtain ⟨rem, hrem⟩ : ∃ rem : ℕ, (rem : ℤ) = (B3 : ℤ) - (max 0 dB1 + max 0 dB2 + max 0 dB3) :=
    ⟨((B3 : ℤ) - (max 0 dB1 + max 0 dB2 + max 0 dB3)).toNat, by clear * - hbox; omega⟩
  obtain ⟨cap1, hcap1⟩ : ∃ cap1 : ℕ, (cap1 : ℤ) = ((x1 : ℤ) - |dB1|) / 2 :=
    ⟨(((x1 : ℤ) - |dB1|) / 2).toNat, by clear * - habs1; omega⟩
  obtain ⟨cap2, hcap2⟩ : ∃ cap2 : ℕ, (cap2 : ℤ) = ((x2 : ℤ) - |dB2|) / 2 :=
    ⟨(((x2 : ℤ) - |dB2|) / 2).toNat, by clear * - habs2; omega⟩
  obtain ⟨cap3, hcap3⟩ : ∃ cap3 : ℕ, (cap3 : ℤ) = ((x3 : ℤ) - |dB3|) / 2 :=
    ⟨(((x3 : ℤ) - |dB3|) / 2).toNat, by clear * - habs3; omega⟩
  rcases split_cap3 (rem := rem) (cap1 := cap1) (cap2 := cap2) (cap3 := cap3)
    (by clear * - hcap hrem hcap1 hcap2 hcap3; omega) with ⟨k1, k2, k3, hk1, hk2, hk3, hksum⟩
  rcases bin_B_counts (k := k1) habs1 (by clear * - hk1 hcap1; omega) with ⟨B3_1, B2_1, B1_1, hB1f, hB1d, hB1_3, _⟩
  rcases bin_B_counts (k := k2) habs2 (by clear * - hk2 hcap2; omega) with ⟨B3_2, B2_2, B1_2, hB2f, hB2d, hB2_3, _⟩
  rcases bin_B_counts (k := k3) habs3 (by clear * - hk3 hcap3; omega) with ⟨B3_3, B2_3, B1_3, hB3f, hB3d, hB3_3, _⟩
  have hB3_tot : B3_1 + B3_2 + B3_3 = B3 := by clear * - hB1_3 hB2_3 hB3_3 hksum hrem; omega
  have hB1_tot : B1_1 + B1_2 + B1_3 = B1 := by clear * - hB1d hB2d hB3d hdB_sum hB3_tot; omega
  have hB2_tot : B2_1 + B2_2 + B2_3 = B2 := by clear * - hB1f hB2f hB3f hx_sum hB3_tot hB1_tot; omega
  exact ⟨B3_1, B2_1, B1_1, B3_2, B2_2, B1_2, B3_3, B2_3, B1_3,
    hB1f, hB1d, hB2f, hB2d, hB3f, hB3d, hB3_tot, hB2_tot, hB1_tot⟩

/-- Exact 3-bin decoupling driver for `3-chain`: given `(s1, s2, s3)` and `(x1, x2, x3)` satisfying
    the decoupled per-bin inequalities plus `B3 - sum_pos ≤ cap`, builds the `3-chain` realization! -/
private lemma chain3_of_3bin_witness {d f1 f2 f3 s B3 B2 B1 C3 C2 : ℕ}
    {del1 del2 del3 : ℤ} {s1 s2 s3 x1 x2 x3 : ℕ}
    (hdel1 : del1 = 1 ∨ del1 = -1)
    (hdel3 : del3 = 1 ∨ del3 = -1)
    (hdel2 : del1 + del2 + del3 = 0)
    (hf1 : 2 ≤ f1) (hf2 : 3 ≤ f2) (hf3 : 2 ≤ f3)
    (hd_eq : f1 + f2 + f3 + s = d)
    (hs_sum : s1 + s2 + s3 = s)
    (hx_sum : x1 + x2 + x3 = B3 + B2 + B1)
    (hN_sum : (f1 - 1) + (f2 - 3) + (f3 - 1) = (B3 + B2 + B1) + (C3 + C2))
    (h2s : 2 * (s : ℤ) = (B3 : ℤ) - (B1 : ℤ) + (C3 : ℤ) + 2)
    (h2diff : 2 * ((B3 + B2 + B1 : ℤ) - (C3 + C2 : ℤ)) = (C3 : ℤ) - ((B3 : ℤ) - (B1 : ℤ)))
    (hx1_bounds :
      (if del1 = 1 then 1 else 0) ≤ x1 ∧ x1 ≤ (if del1 = 1 then f1 - 1 else f1 - 2) ∧
      ((f1 - 1 : ℤ) + (if del1 = 1 then 1 else 0) - s1) ≤ 2 * (x1 : ℤ) ∧
      3 * (x1 : ℤ) ≤ 2 * (f1 - 1 : ℤ) + (if del1 = 1 then 1 else 0) - s1 ∧
      (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) ≤ 3 * (x1 : ℤ) ∧
      (x1 : ℤ) ≤ (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) ∧
      (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) - (B3 : ℤ) ≤ 2 * (x1 : ℤ) ∧
      2 * (x1 : ℤ) ≤ (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) + (B1 : ℤ))
    (hx2_bounds :
      (if del2 = 2 then 1 else 0) ≤ x2 ∧ x2 ≤ (f2 - 3) - (if del2 = -2 then 1 else 0) ∧
      ((f2 - 3 : ℤ) + del2 / 2 - s2) ≤ 2 * (x2 : ℤ) ∧
      3 * (x2 : ℤ) ≤ 2 * (f2 - 3 : ℤ) + del2 / 2 - s2 ∧
      (f2 - 3 : ℤ) + s2 + del2 / 2 ≤ 3 * (x2 : ℤ) ∧
      (x2 : ℤ) ≤ (f2 - 3 : ℤ) + s2 + del2 / 2 ∧
      (f2 - 3 : ℤ) + s2 + del2 / 2 - (B3 : ℤ) ≤ 2 * (x2 : ℤ) ∧
      2 * (x2 : ℤ) ≤ (f2 - 3 : ℤ) + s2 + del2 / 2 + (B1 : ℤ))
    (hx3_bounds :
      (if del3 = 1 then 1 else 0) ≤ x3 ∧ x3 ≤ (if del3 = 1 then f3 - 1 else f3 - 2) ∧
      ((f3 - 1 : ℤ) + (if del3 = 1 then 1 else 0) - s3) ≤ 2 * (x3 : ℤ) ∧
      3 * (x3 : ℤ) ≤ 2 * (f3 - 1 : ℤ) + (if del3 = 1 then 1 else 0) - s3 ∧
      (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) ≤ 3 * (x3 : ℤ) ∧
      (x3 : ℤ) ≤ (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) ∧
      (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) - (B3 : ℤ) ≤ 2 * (x3 : ℤ) ∧
      2 * (x3 : ℤ) ≤ (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) + (B1 : ℤ))
    (hcap :
      let dB1 : ℤ := (s1 : ℤ) + ((f1 - 1 : ℤ) - x1) - x1 - (if del1 = 1 then 0 else 1)
      let dB2 : ℤ := (s2 : ℤ) + ((f2 - 3 : ℤ) - x2) - x2 + del2 / 2
      let dB3 : ℤ := (s3 : ℤ) + ((f3 - 1 : ℤ) - x3) - x3 - (if del3 = 1 then 0 else 1)
      (B3 : ℤ) - (max 0 dB1 + max 0 dB2 + max 0 dB3) ≤
        ((x1 : ℤ) - |dB1|) / 2 + ((x2 : ℤ) - |dB2|) / 2 + ((x3 : ℤ) - |dB3|) / 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ f3 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate (B3 + 2) 3 + Multiset.replicate B2 2 + Multiset.replicate B1 1 ∧
      fullCycleType z = Multiset.replicate (C3 + 2) 3 + Multiset.replicate C2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases chain3_bin_C_and_dB hdel1 hdel3 hdel2 hf1 hf2 hf3 hs_sum hx_sum hN_sum h2s h2diff
      hx1_bounds hx2_bounds hx3_bounds hcap with
    ⟨w1, v1, w2a, v2a, w3, v3, w2b, v2b, y1, y2, y3, C3_1, C2_1, C3_2, C2_2, C3_3, C2_3, dB1, dB2, dB3,
      hwv1, hwv3, hw12, hv12, hw23, hv23, hy1, hy2, hy3, hC1_sum, hC2_sum, hC3_sum,
      hc1_d, hc2_d, hc3_d, hC3_tot, hC2_tot, hb1_z, hb2_z, hb3_z, hdB_sum, hbox, habs1, habs2, habs3, hcap'⟩
  rcases chain3_B_split hx_sum hdB_sum hbox habs1 habs2 habs3 hcap' with
    ⟨B3_1, B2_1, B1_1, B3_2, B2_2, B1_2, B3_3, B2_3, B1_3,
      hB1f, hB1d, hB2f, hB2d, hB3f, hB3d, hB3_tot, hB2_tot, hB1_tot⟩
  have hb1_d : w1 + 3 * B3_1 + 2 * B2_1 + B1_1 = f1 + s1 := by clear * - hb1_z hB1f hB1d; omega
  have hb2_d : w2a + w2b + 3 * B3_2 + 2 * B2_2 + B1_2 = f2 + s2 := by clear * - hb2_z hB2f hB2d; omega
  have hb3_d : w3 + 3 * B3_3 + 2 * B2_3 + B1_3 = f3 + s3 := by clear * - hb3_z hB3f hB3d; omega
  have h1_card : B3_1 + B2_1 + B1_1 + C3_1 + C2_1 + 1 = f1 := by clear * - hf1 hy1 hB1f hC1_sum; omega
  have h2_card : B3_2 + B2_2 + B1_2 + C3_2 + C2_2 + 3 = f2 := by clear * - hf2 hy2 hB2f hC2_sum; omega
  have h3_card : B3_3 + B2_3 + B1_3 + C3_3 + C2_3 + 1 = f3 := by clear * - hf3 hy3 hB3f hC3_sum; omega
  have ht1 : HasMultiTreeEdgeAt (f1 + s1)
      (w1 ::ₘ (Multiset.replicate B3_1 3 + Multiset.replicate B2_1 2 + Multiset.replicate B1_1 1))
      (v1 ::ₘ (Multiset.replicate C3_1 3 + Multiset.replicate C2_1 2)) w1 v1 :=
    multiTreeEdgeAt_321_uncond hwv1 (by clear * - hf1 h1_card; omega) hb1_d hc1_d (by clear * - h1_card; omega)
  have ht3 : HasMultiTreeEdgeAt (f3 + s3)
      (w3 ::ₘ (Multiset.replicate B3_3 3 + Multiset.replicate B2_3 2 + Multiset.replicate B1_3 1))
      (v3 ::ₘ (Multiset.replicate C3_3 3 + Multiset.replicate C2_3 2)) w3 v3 :=
    multiTreeEdgeAt_321_uncond hwv3 (by clear * - hf3 h3_card; omega) hb3_d hc3_d (by clear * - h3_card; omega)
  have ht2 : HasMultiTreeTwoEdges (f2 + s2)
      (w2a ::ₘ w2b ::ₘ (Multiset.replicate B3_2 3 + Multiset.replicate B2_2 2 + Multiset.replicate B1_2 1))
      (v2a ::ₘ v2b ::ₘ (Multiset.replicate C3_2 3 + Multiset.replicate C2_2 2)) w2a v2a w2b v2b := by
    by_cases h0 : B3_2 + B2_2 + B1_2 + C3_2 + C2_2 = 0
    · have hB0 : B3_2 = 0 ∧ B2_2 = 0 ∧ B1_2 = 0 ∧ C3_2 = 0 ∧ C2_2 = 0 := by clear * - h0; omega
      rcases hB0 with ⟨h30, h20, h10, hc30, hc20⟩
      rw [h30, h20, h10, hc30, hc20]
      simp only [Multiset.replicate_zero, zero_add]
      rcases hwv1 with ⟨hw1_1, hv1_2⟩ | ⟨hw1_2, hv1_1⟩ <;> rcases hwv3 with ⟨hw3_1, hv3_2⟩ | ⟨hw3_2, hv3_1⟩
      · exfalso; clear * - hw1_1 hv1_2 hw3_1 hv3_2 hw12 hv12 hw23 hv23 hb2_d hc2_d h30 h20 h10 hc30 hc20; omega
      · have he : w2a = 2 ∧ v2a = 1 ∧ w2b = 1 ∧ v2b = 2 ∧ 3 = f2 + s2 := by
          clear * - hw1_1 hv1_2 hw3_2 hv3_1 hw12 hv12 hw23 hv23 hb2_d hc2_d h30 h20 h10 hc30 hc20; omega
        rcases he with ⟨rfl, rfl, rfl, rfl, hd2_3⟩
        exact hasMultiTreeTwoEdges_cast hd2_3 (hasMultiTreeTwoEdges_symm hasMultiTreeTwoEdges_base_d3)
      · have he : w2a = 1 ∧ v2a = 2 ∧ w2b = 2 ∧ v2b = 1 ∧ 3 = f2 + s2 := by
          clear * - hw1_2 hv1_1 hw3_1 hv3_2 hw12 hv12 hw23 hv23 hb2_d hc2_d h30 h20 h10 hc30 hc20; omega
        rcases he with ⟨rfl, rfl, rfl, rfl, hd2_3⟩
        exact hasMultiTreeTwoEdges_cast hd2_3 hasMultiTreeTwoEdges_base_d3
      · exfalso; clear * - hw1_2 hv1_1 hw3_2 hv3_1 hw12 hv12 hw23 hv23 hb2_d hc2_d h30 h20 h10 hc30 hc20; omega
    · have hpos_b : ∀ x ∈ (Multiset.replicate B3_2 3 + Multiset.replicate B2_2 2 + Multiset.replicate B1_2 1), 0 < x := by
        intro x hx; simp only [Multiset.mem_add, Multiset.mem_replicate] at hx
        rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
      have hpos_c : ∀ y ∈ (Multiset.replicate C3_2 3 + Multiset.replicate C2_2 2), 0 < y := by
        intro y hy; simp only [Multiset.mem_add, Multiset.mem_replicate] at hy
        rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
      have hcard_pos : 1 ≤ (Multiset.replicate B3_2 3 + Multiset.replicate B2_2 2 + Multiset.replicate B1_2 1).card +
          (Multiset.replicate C3_2 3 + Multiset.replicate C2_2 2).card := by
        simp only [Multiset.card_add, Multiset.card_replicate]; clear * - h0; omega
      have hcard_le : (Multiset.replicate B3_2 3 + Multiset.replicate B2_2 2 + Multiset.replicate B1_2 1).card +
          (Multiset.replicate C3_2 3 + Multiset.replicate C2_2 2).card + 3 ≤ f2 + s2 := by
        simp only [Multiset.card_add, Multiset.card_replicate]; clear * - h2_card; omega
      have hw2a_1 : 1 ≤ w2a := by clear * - hwv1 hw12; omega
      have hv2a_1 : 1 ≤ v2a := by clear * - hwv1 hv12; omega
      have hwv2a : 3 ≤ w2a + v2a := by clear * - hwv1 hw12 hv12; omega
      rcases hwv3 with ⟨hw3_1, hv3_2⟩ | ⟨hw3_2, hv3_1⟩
      · have hw2b_eq : w2b = 2 := by clear * - hw3_1 hw23; omega
        have hv2b_eq : v2b = 1 := by clear * - hv3_2 hv23; omega
        rw [hw2b_eq, hv2b_eq]
        exact hasMultiTreeTwoEdges_of_21 hw2a_1 hv2a_1 hwv2a hcard_pos hpos_b hpos_c
          (by simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; clear * - hb2_d hw2b_eq; omega)
          (by simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; clear * - hc2_d hv2b_eq; omega)
          hcard_le
      · have hw2b_eq : w2b = 1 := by clear * - hw3_2 hw23; omega
        have hv2b_eq : v2b = 2 := by clear * - hv3_1 hv23; omega
        rw [hw2b_eq, hv2b_eq]
        exact hasMultiTreeTwoEdges_of_12 hw2a_1 hv2a_1 hwv2a hcard_pos hpos_b hpos_c
          (by simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; clear * - hb2_d hw2b_eq; omega)
          (by simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; clear * - hc2_d hv2b_eq; omega)
          hcard_le
  have hgl := chain2hub_glue hw12 hv12 hw23 hv23 ht1 ht2 ht3
  refine realizable_cast (by clear * - hd_eq hs_sum; omega : (f1 + s1) + (f2 + s2) + (f3 + s3) = d) ?_
  rcases hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have h1 : (Multiset.replicate B3_1 3 + Multiset.replicate B2_1 2 + Multiset.replicate B1_1 1).card +
        (Multiset.replicate C3_1 3 + Multiset.replicate C2_1 2).card + 1 = f1 := by
      simp only [Multiset.card_add, Multiset.card_replicate]; clear * - h1_card; omega
    have h2 : (Multiset.replicate B3_2 3 + Multiset.replicate B2_2 2 + Multiset.replicate B1_2 1).card +
        (Multiset.replicate C3_2 3 + Multiset.replicate C2_2 2).card + 3 = f2 := by
      simp only [Multiset.card_add, Multiset.card_replicate]; clear * - h2_card; omega
    have h3 : (Multiset.replicate B3_3 3 + Multiset.replicate B2_3 2 + Multiset.replicate B1_3 1).card +
        (Multiset.replicate C3_3 3 + Multiset.replicate C2_3 2).card + 1 = f3 := by
      simp only [Multiset.card_add, Multiset.card_replicate]; clear * - h3_card; omega
    rw [h1, h2, h3, show (f1 + s1 - f1) + (f2 + s2 - f2) + (f3 + s3 - f3) = s by clear * - hs_sum; omega]
  · rw [hfy]
    rw [show B3 + 2 = B3_1 + B3_2 + B3_3 + 2 by clear * - hB3_tot; omega,
      show B2 = B2_1 + B2_2 + B2_3 by clear * - hB2_tot; omega,
      show B1 = B1_1 + B1_2 + B1_3 by clear * - hB1_tot; omega]
    simp only [Multiset.replicate_succ, Multiset.replicate_add, ← Multiset.singleton_add]; abel
  · rw [hfz]
    rw [show C3 + 2 = C3_1 + C3_2 + C3_3 + 2 by clear * - hC3_tot; omega,
      show C2 = C2_1 + C2_2 + C2_3 by clear * - hC2_tot; omega]
    simp only [Multiset.replicate_succ, Multiset.replicate_add, ← Multiset.singleton_add]; abel



-- =====================================================================
-- Unconditional 3-Bin Discrete IVT + Interval Clamping + `s = 1, c3 = 2`
-- =====================================================================

private def binL (N A E mn B3 s : ℤ) : ℤ :=
  max (max mn ((N + A - s + 1) / 2)) (max ((N + s - E + 2) / 3) ((N + s - E - B3 + 1) / 2))

private def binR (N A E mx B1 s : ℤ) : ℤ :=
  min (min mx ((2 * N + A - s) / 3)) (min (N + s - E) ((N + s - E + B1) / 2))

private lemma max_le_max_add_one {a1 a2 b1 b2 : ℤ} (h1 : a1 ≤ b1 + 1) (h2 : a2 ≤ b2 + 1) :
    max a1 a2 ≤ max b1 b2 + 1 := by omega

private lemma min_le_min_add_one {a1 a2 b1 b2 : ℤ} (h1 : a1 ≤ b1 + 1) (h2 : a2 ≤ b2 + 1) :
    min a1 a2 ≤ min b1 b2 + 1 := by omega

private lemma binL_step_le_add_one (N A E mn B3 s : ℤ) :
    binL N A E mn B3 (s + 1) ≤ binL N A E mn B3 s + 1 :=
  max_le_max_add_one
    (max_le_max_add_one (by omega) (by omega))
    (max_le_max_add_one (by omega) (by omega))

private lemma binR_step_le_add_one (N A E mx B1 s : ℤ) :
    binR N A E mx B1 s ≤ binR N A E mx B1 (s + 1) + 1 :=
  min_le_min_add_one
    (min_le_min_add_one (by omega) (by omega))
    (min_le_min_add_one (by omega) (by omega))

/-- Convexity of `{s ≥ 0 : binL s ≤ binR s}` for `B3 + B1 ≥ 1`, `-1 ≤ A ≤ 1`, `E ≤ 1`. -/
private lemma binL_le_binR_convex {N A E mn mx B3 B1 s0 s1 s : ℤ}
    (_hB3 : 0 ≤ B3) (hB1 : 0 ≤ B1) (hB : 1 ≤ B3 + B1)
    (hs0 : 0 ≤ s0) (_hA1 : -1 ≤ A) (hA2 : A ≤ 1) (hE : E ≤ 1)
    (h0 : binL N A E mn B3 s0 ≤ binR N A E mx B1 s0)
    (h1 : binL N A E mn B3 s1 ≤ binR N A E mx B1 s1)
    (hle0 : s0 ≤ s) (hle1 : s ≤ s1) :
    binL N A E mn B3 s ≤ binR N A E mx B1 s := by
  simp only [binL, binR, max_le_iff] at h0 h1 ⊢
  simp only [le_min_iff] at h0 h1 ⊢
  rcases h0 with ⟨⟨⟨⟨h0_00, _⟩, ⟨h0_02, h0_03⟩⟩, ⟨⟨h0_10, h0_11⟩, ⟨h0_12, h0_13⟩⟩⟩,
    ⟨⟨⟨_, _⟩, ⟨h0_22, h0_23⟩⟩, ⟨⟨_, _⟩, ⟨h0_32, _⟩⟩⟩⟩
  rcases h1 with ⟨⟨⟨⟨_, h1_01⟩, ⟨_, _⟩⟩, ⟨⟨_, h1_11⟩, ⟨_, _⟩⟩⟩,
    ⟨⟨⟨h1_20, h1_21⟩, ⟨_, h1_23⟩⟩, ⟨⟨h1_30, h1_31⟩, ⟨_, _⟩⟩⟩⟩
  refine ⟨⟨⟨⟨h0_00, by clear * - h1_01 hle1; omega⟩,
      ⟨by clear * - h0_02 hle0; omega, by clear * - h0_03 hle0; omega⟩⟩,
    ⟨⟨by clear * - h0_10 hle0; omega,
      by
        by_cases hs0_eq : s = s0
        · rw [hs0_eq]; exact h0_11
        · by_cases hN2 : 2 ≤ N
          · clear * - hN2 hs0 hA2 hle0 hs0_eq; omega
          · by_cases hs1_eq : s = s1
            · rw [hs1_eq]; exact h1_11
            · clear * - hN2 hs0 hA2 hE hle0 hle1 hs0_eq hs1_eq h1_21; omega⟩,
     ⟨by clear * - h0_12 hle0; omega, by clear * - h0_13 hle0; omega⟩⟩⟩,
    ⟨⟨⟨by clear * - h1_20 hle1; omega, by clear * - h1_21 hle1; omega⟩,
      ⟨by clear * - h0_22 hle0; omega,
       by
         have hM0 : 0 ≤ N + s0 - E := by clear * - h0_22; omega
         by_cases hM2 : 2 ≤ N + s - E
         · clear * - hM2 hB1; omega
         · by_cases hs0_eq : s = s0
           · rw [hs0_eq]; exact h0_23
           · by_cases hs1_eq : s = s1
             · rw [hs1_eq]; exact h1_23
             · have hNA : N + A - s0 ≤ 0 := by clear * - h0_12 hM0 hM2 hle0 hs0_eq; omega
               have h2NA : 3 ≤ 2 * N + A - s1 := by clear * - h1_21 hM0 hM2 hle0 hle1 hs0_eq hs1_eq; omega
               clear * - hM0 hM2 hle0 hle1 hs0_eq hs1_eq hs0 hE hNA h2NA; omega⟩⟩,
     ⟨⟨by clear * - h1_30 hle1; omega, by clear * - h1_31 hle1; omega⟩,
      ⟨by clear * - h0_32 hle0; omega, by clear * - hB; omega⟩⟩⟩⟩

/-- Step inequalities for 3-bin discrete IVT:
    - For `B3 + B1 ≥ 2`: `binL(s + 1) ≤ binR(s)` and `binL(s) ≤ binR(s + 1) + 1`.
    - For `B3 + B1 = 1`: `binL(s + 1) ≤ binR(s) + 1` and `binL(s) ≤ binR(s + 1)`. -/
private lemma binL_step_ge2 {N A E mn mx B3 B1 s : ℤ}
    (hB3 : 0 ≤ B3) (hB1 : 0 ≤ B1) (h2 : 2 ≤ B3 + B1) (hs : 0 ≤ s) (hE : E ≤ 1)
    (h0 : binL N A E mn B3 s ≤ binR N A E mx B1 s)
    (h1 : binL N A E mn B3 (s + 1) ≤ binR N A E mx B1 (s + 1)) :
    binL N A E mn B3 (s + 1) ≤ binR N A E mx B1 s ∧
    binL N A E mn B3 s ≤ binR N A E mx B1 (s + 1) + 1 := by
  refine ⟨?_, le_trans h0 (binR_step_le_add_one N A E mx B1 s)⟩
  simp only [binL, binR, max_le_iff] at h0 h1 ⊢
  simp only [le_min_iff] at h0 h1 ⊢
  rcases h0 with ⟨⟨⟨⟨h0_00, h0_01⟩, ⟨h0_02, h0_03⟩⟩, ⟨⟨h0_10, h0_11⟩, ⟨h0_12, h0_13⟩⟩⟩,
    ⟨⟨⟨_, _⟩, ⟨h0_22, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩⟩
  rcases h1 with ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩,
    ⟨⟨⟨h1_20, h1_21⟩, ⟨_, _⟩⟩, ⟨⟨h1_30, h1_31⟩, ⟨_, _⟩⟩⟩⟩
  have hM0 : 0 ≤ N + s - E := by clear * - h0_22; omega
  have hM1 : 1 ≤ N + s - E := by
    by_cases hm : 1 ≤ N + s - E
    · exact hm
    · have hNA : N + A - s ≤ 0 := by clear * - h0_12 hM0 hm; omega
      have h2NA : 3 ≤ 2 * N + A - (s + 1) := by clear * - h1_21 hM0 hm; omega
      clear * - hM0 hm hs hE hNA h2NA; omega
  refine ⟨⟨⟨⟨h0_00, h0_01⟩, ⟨h0_02, h0_03⟩⟩,
      ⟨⟨by clear * - h0_10; omega, by clear * - h0_11; omega⟩,
       ⟨by clear * - h0_12; omega, by clear * - h0_13; omega⟩⟩⟩,
    ⟨⟨⟨h1_20, by clear * - h1_21; omega⟩,
      ⟨by clear * - hM1; omega,
       by
         by_cases hok : (N + (s + 1) - E + 2) / 3 ≤ (N + s - E + B1) / 2
         · exact hok
         · have hMs : (N + s - E = 1 ∨ N + s - E = 3) ∧ B1 = 0 := by clear * - hM1 hB1 hok; omega
           rcases hMs with ⟨hMeq | hMeq, hB1_0⟩
           · have hNA : N + A - s ≤ 0 := by clear * - h0_13 hMeq hB1_0; omega
             have h2NA : 3 ≤ 2 * N + A - (s + 1) := by clear * - h1_21 hMeq; omega
             clear * - hMeq hs hE hNA h2NA; omega
           · have hNA : N + A - s ≤ 2 := by clear * - h0_13 hMeq hB1_0; omega
             have h2NA : 6 ≤ 2 * N + A - (s + 1) := by clear * - h1_21 hMeq; omega
             clear * - hMeq hs hE hNA h2NA; omega⟩⟩,
     ⟨⟨h1_30, by clear * - h1_31; omega⟩,
      ⟨by clear * - hM1 hB3; omega,
       by clear * - h2; omega⟩⟩⟩⟩

private lemma binL_step_eq1 {N A E mn mx B3 B1 s : ℤ}
    (h1_eq : B3 + B1 = 1)
    (h0 : binL N A E mn B3 s ≤ binR N A E mx B1 s)
    (h1 : binL N A E mn B3 (s + 1) ≤ binR N A E mx B1 (s + 1)) :
    binL N A E mn B3 (s + 1) ≤ binR N A E mx B1 s + 1 ∧
    binL N A E mn B3 s ≤ binR N A E mx B1 (s + 1) := by
  refine ⟨le_trans (binL_step_le_add_one N A E mn B3 s) (by omega), ?_⟩
  have hR3 : binR N A E mx B1 s ≤ (N + s - E + B1) / 2 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hL3 : (N + (s + 1) - E - B3 + 1) / 2 ≤ binL N A E mn B3 (s + 1) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hmid : (N + s - E + B1) / 2 ≤ (N + (s + 1) - E - B3 + 1) / 2 := by
    clear * - h1_eq; omega
  exact le_trans h0 (le_trans hR3 (le_trans hmid (le_trans hL3 h1)))

private lemma ivt_pair_step {Ni Ai Ei mi Mi Nj Aj Ej mj Mj B3 B1 : ℤ} {pi qi pj qj : ℕ}
    (hB3 : 0 ≤ B3) (hB1 : 0 ≤ B1) (hB_pos : 1 ≤ B3 + B1)
    (hAEi : -1 ≤ Ai ∧ Ai ≤ 1 ∧ Ei ≤ 1) (hAEj : -1 ≤ Aj ∧ Aj ≤ 1 ∧ Ej ≤ 1)
    (hi_lt : pi < qi) (hj_gt : qj < pj)
    (hpi : binL Ni Ai Ei mi B3 pi ≤ binR Ni Ai Ei Mi B1 pi)
    (hqi : binL Ni Ai Ei mi B3 qi ≤ binR Ni Ai Ei Mi B1 qi)
    (hpj : binL Nj Aj Ej mj B3 pj ≤ binR Nj Aj Ej Mj B1 pj)
    (hqj : binL Nj Aj Ej mj B3 qj ≤ binR Nj Aj Ej Mj B1 qj) :
    binL Ni Ai Ei mi B3 ((pi + 1 : ℕ) : ℤ) ≤ binR Ni Ai Ei Mi B1 ((pi + 1 : ℕ) : ℤ) ∧
    binL Nj Aj Ej mj B3 ((pj - 1 : ℕ) : ℤ) ≤ binR Nj Aj Ej Mj B1 ((pj - 1 : ℕ) : ℤ) ∧
    binL Ni Ai Ei mi B3 ((pi + 1 : ℕ) : ℤ) + binL Nj Aj Ej mj B3 ((pj - 1 : ℕ) : ℤ) ≤
      binR Ni Ai Ei Mi B1 pi + binR Nj Aj Ej Mj B1 pj + 1 := by
  have hpi' : binL Ni Ai Ei mi B3 ((pi + 1 : ℕ) : ℤ) ≤ binR Ni Ai Ei Mi B1 ((pi + 1 : ℕ) : ℤ) :=
    binL_le_binR_convex hB3 hB1 hB_pos (Int.natCast_nonneg pi) hAEi.1 hAEi.2.1 hAEi.2.2 hpi hqi
      (by omega) (by omega)
  have hpj' : binL Nj Aj Ej mj B3 ((pj - 1 : ℕ) : ℤ) ≤ binR Nj Aj Ej Mj B1 ((pj - 1 : ℕ) : ℤ) :=
    binL_le_binR_convex hB3 hB1 hB_pos (Int.natCast_nonneg qj) hAEj.1 hAEj.2.1 hAEj.2.2 hqj hpj
      (by omega) (by omega)
  refine ⟨hpi', hpj', ?_⟩
  have hpi1 : binL Ni Ai Ei mi B3 ((pi : ℤ) + 1) ≤ binR Ni Ai Ei Mi B1 ((pi : ℤ) + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hpi'
  have hpj_eq : ((pj - 1 : ℕ) : ℤ) + 1 = (pj : ℤ) := by omega
  have hpj1 : binL Nj Aj Ej mj B3 (((pj - 1 : ℕ) : ℤ) + 1) ≤ binR Nj Aj Ej Mj B1 (((pj - 1 : ℕ) : ℤ) + 1) := by
    rwa [hpj_eq]
  rw [Nat.cast_add, Nat.cast_one]
  by_cases h2 : 2 ≤ B3 + B1
  · have hA := (binL_step_ge2 hB3 hB1 h2 (Int.natCast_nonneg pi) hAEi.2.2 hpi hpi1).1
    have hB := (binL_step_ge2 hB3 hB1 h2 (Int.natCast_nonneg (pj - 1)) hAEj.2.2 hpj' hpj1).2
    rw [hpj_eq] at hB; clear * - hA hB; omega
  · have h1 : B3 + B1 = 1 := by clear * - hB_pos h2; omega
    have hA := (binL_step_eq1 h1 hpi hpi1).1
    have hB := (binL_step_eq1 h1 hpj' hpj1).2
    rw [hpj_eq] at hB; clear * - hA hB; omega

/-- Unconditional 3-Bin Discrete Intermediate Value Theorem (`B3 + B1 ≥ 1`):
    given `p = (p1, p2, p3)` and `q = (q1, q2, q3)` summing to `s` in the valid box with
    `F_L(p) ≤ nB` and `nB ≤ F_R(q)`, there exists `u = (u1, u2, u3)` in the valid box with
    `F_L(u) ≤ nB ≤ F_R(u)`! -/
private lemma exists_3bin_ivt {N1 A1 E1 m1 M1 N2 A2 E2 m2 M2 N3 A3 E3 m3 M3 B3 B1 nB : ℤ}
    {s : ℕ} (hB3 : 0 ≤ B3) (hB1 : 0 ≤ B1) (hB_pos : 1 ≤ B3 + B1)
    (hAE1 : -1 ≤ A1 ∧ A1 ≤ 1 ∧ E1 ≤ 1)
    (hAE2 : -1 ≤ A2 ∧ A2 ≤ 1 ∧ E2 ≤ 1)
    (hAE3 : -1 ≤ A3 ∧ A3 ≤ 1 ∧ E3 ≤ 1) :
    ∀ (D : ℕ) (p1 p2 p3 q1 q2 q3 : ℕ),
      p1 + p2 + p3 = s → q1 + q2 + q3 = s →
      (p1 - q1 : ℤ).natAbs + (p2 - q2 : ℤ).natAbs + (p3 - q3 : ℤ).natAbs ≤ D →
      binL N1 A1 E1 m1 B3 p1 ≤ binR N1 A1 E1 M1 B1 p1 →
      binL N2 A2 E2 m2 B3 p2 ≤ binR N2 A2 E2 M2 B1 p2 →
      binL N3 A3 E3 m3 B3 p3 ≤ binR N3 A3 E3 M3 B1 p3 →
      binL N1 A1 E1 m1 B3 q1 ≤ binR N1 A1 E1 M1 B1 q1 →
      binL N2 A2 E2 m2 B3 q2 ≤ binR N2 A2 E2 M2 B1 q2 →
      binL N3 A3 E3 m3 B3 q3 ≤ binR N3 A3 E3 M3 B1 q3 →
      binL N1 A1 E1 m1 B3 p1 + binL N2 A2 E2 m2 B3 p2 + binL N3 A3 E3 m3 B3 p3 ≤ nB →
      nB ≤ binR N1 A1 E1 M1 B1 q1 + binR N2 A2 E2 M2 B1 q2 + binR N3 A3 E3 M3 B1 q3 →
      ∃ u1 u2 u3 : ℕ, u1 + u2 + u3 = s ∧
        binL N1 A1 E1 m1 B3 u1 ≤ binR N1 A1 E1 M1 B1 u1 ∧
        binL N2 A2 E2 m2 B3 u2 ≤ binR N2 A2 E2 M2 B1 u2 ∧
        binL N3 A3 E3 m3 B3 u3 ≤ binR N3 A3 E3 M3 B1 u3 ∧
        binL N1 A1 E1 m1 B3 u1 + binL N2 A2 E2 m2 B3 u2 + binL N3 A3 E3 m3 B3 u3 ≤ nB ∧
        nB ≤ binR N1 A1 E1 M1 B1 u1 + binR N2 A2 E2 M2 B1 u2 + binR N3 A3 E3 M3 B1 u3 := by
  intro D
  induction D with
  | zero =>
    intro p1 p2 p3 q1 q2 q3 hp _ hD hp1 hp2 hp3 _ _ _ hFL hFR
    have heq : p1 = q1 ∧ p2 = q2 ∧ p3 = q3 := by clear * - hD; omega
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact ⟨p1, p2, p3, hp, hp1, hp2, hp3, hFL, hFR⟩
  | succ D ih =>
    intro p1 p2 p3 q1 q2 q3 hp hq hD hp1 hp2 hp3 hq1 hq2 hq3 hFL hFR
    by_cases hdone : nB ≤ binR N1 A1 E1 M1 B1 p1 + binR N2 A2 E2 M2 B1 p2 + binR N3 A3 E3 M3 B1 p3
    · exact ⟨p1, p2, p3, hp, hp1, hp2, hp3, hFL, hdone⟩
    · have hlt : binR N1 A1 E1 M1 B1 p1 + binR N2 A2 E2 M2 B1 p2 + binR N3 A3 E3 M3 B1 p3 < nB := by
        clear * - hdone; omega
      have hne : ¬ (p1 = q1 ∧ p2 = q2 ∧ p3 = q3) := by
        rintro ⟨rfl, rfl, rfl⟩; clear * - hlt hFR; omega
      have hex_pair : (p1 < q1 ∧ q2 < p2) ∨ (p1 < q1 ∧ q3 < p3) ∨
          (p2 < q2 ∧ q1 < p1) ∨ (p2 < q2 ∧ q3 < p3) ∨
          (p3 < q3 ∧ q1 < p1) ∨ (p3 < q3 ∧ q2 < p2) := by
        clear * - hp hq hne; omega
      rcases hex_pair with ⟨h1l, h2g⟩ | ⟨h1l, h3g⟩ | ⟨h2l, h1g⟩ | ⟨h2l, h3g⟩ | ⟨h3l, h1g⟩ | ⟨h3l, h2g⟩
      · obtain ⟨hp1', hp2', hst⟩ := ivt_pair_step hB3 hB1 hB_pos hAE1 hAE2 h1l h2g hp1 hq1 hp2 hq2
        exact ih (p1 + 1) (p2 - 1) p3 q1 q2 q3 (by clear * - hp h2g; omega) hq (by clear * - hD h1l h2g; omega)
          hp1' hp2' hp3 hq1 hq2 hq3 (by clear * - hst hp3 hlt; omega) hFR
      · obtain ⟨hp1', hp3', hst⟩ := ivt_pair_step hB3 hB1 hB_pos hAE1 hAE3 h1l h3g hp1 hq1 hp3 hq3
        exact ih (p1 + 1) p2 (p3 - 1) q1 q2 q3 (by clear * - hp h3g; omega) hq (by clear * - hD h1l h3g; omega)
          hp1' hp2 hp3' hq1 hq2 hq3 (by clear * - hst hp2 hlt; omega) hFR
      · obtain ⟨hp2', hp1', hst⟩ := ivt_pair_step hB3 hB1 hB_pos hAE2 hAE1 h2l h1g hp2 hq2 hp1 hq1
        exact ih (p1 - 1) (p2 + 1) p3 q1 q2 q3 (by clear * - hp h1g; omega) hq (by clear * - hD h2l h1g; omega)
          hp1' hp2' hp3 hq1 hq2 hq3 (by clear * - hst hp3 hlt; omega) hFR
      · obtain ⟨hp2', hp3', hst⟩ := ivt_pair_step hB3 hB1 hB_pos hAE2 hAE3 h2l h3g hp2 hq2 hp3 hq3
        exact ih p1 (p2 + 1) (p3 - 1) q1 q2 q3 (by clear * - hp h3g; omega) hq (by clear * - hD h2l h3g; omega)
          hp1 hp2' hp3' hq1 hq2 hq3 (by clear * - hst hp1 hlt; omega) hFR
      · obtain ⟨hp3', hp1', hst⟩ := ivt_pair_step hB3 hB1 hB_pos hAE3 hAE1 h3l h1g hp3 hq3 hp1 hq1
        exact ih (p1 - 1) p2 (p3 + 1) q1 q2 q3 (by clear * - hp h1g; omega) hq (by clear * - hD h3l h1g; omega)
          hp1' hp2 hp3' hq1 hq2 hq3 (by clear * - hst hp2 hlt; omega) hFR
      · obtain ⟨hp3', hp2', hst⟩ := ivt_pair_step hB3 hB1 hB_pos hAE3 hAE2 h3l h2g hp3 hq3 hp2 hq2
        exact ih p1 (p2 - 1) (p3 + 1) q1 q2 q3 (by clear * - hp h2g; omega) hq (by clear * - hD h3l h2g; omega)
          hp1 hp2' hp3' hq1 hq2 hq3 (by clear * - hst hp1 hlt; omega) hFR

/-- Clamp 3 integers into `[L_i, R_i]` summing to `T`. -/
private lemma exists_sum3_in_box {L1 R1 L2 R2 L3 R3 T : ℤ}
    (h1 : L1 ≤ R1) (h2 : L2 ≤ R2) (h3 : L3 ≤ R3)
    (hL : L1 + L2 + L3 ≤ T) (hR : T ≤ R1 + R2 + R3) :
    ∃ x1 x2 x3 : ℤ, L1 ≤ x1 ∧ x1 ≤ R1 ∧ L2 ≤ x2 ∧ x2 ≤ R2 ∧ L3 ≤ x3 ∧ x3 ≤ R3 ∧ x1 + x2 + x3 = T := by
  obtain ⟨x1, hx1⟩ : ∃ x1 : ℤ, x1 = max L1 (min R1 (T - L2 - L3)) := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x2 : ℤ, x2 = max L2 (min R2 (T - x1 - L3)) := ⟨_, rfl⟩
  refine ⟨x1, x2, T - x1 - x2, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩ <;> omega

private lemma abs_eq_two_max_sub (z : ℤ) : |z| = 2 * max 0 z - z := by
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_nonpos h]; omega

/-- Automatic `hcap` lemma for `B2 ≥ 2`: for ANY 3 nonnegative integers `a, b, c` summing to `2 * rem + B2`
    with `B2 ≥ 2`, `a / 2 + b / 2 + c / 2 ≥ rem`! -/
private lemma div2_sum3_ge_of_b2_ge2 {a b c rem B2 : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hB2 : 2 ≤ B2)
    (hsum : a + b + c = 2 * rem + B2) :
    rem ≤ a / 2 + b / 2 + c / 2 := by
  have _ := And.intro ha (And.intro hb hc)
  omega

private lemma binL_binR_to_bounds {N A E mn mx B3 B1 s z : ℤ}
    (hl : binL N A E mn B3 s ≤ z) (hr : z ≤ binR N A E mx B1 s) :
    mn ≤ z ∧ z ≤ mx ∧
    N + A - s ≤ 2 * z ∧ 3 * z ≤ 2 * N + A - s ∧
    N + s - E ≤ 3 * z ∧ z ≤ N + s - E ∧
    N + s - E - B3 ≤ 2 * z ∧ 2 * z ≤ N + s - E + B1 := by
  simp only [binL, binR, max_le_iff, le_min_iff] at hl hr
  rcases hl with ⟨⟨hl0, hl1⟩, ⟨hl2, hl3⟩⟩
  rcases hr with ⟨⟨hr0, hr1⟩, ⟨hr2, hr3⟩⟩
  exact ⟨hl0, hr0, by clear * - hl1; omega, by clear * - hr1; omega,
    by clear * - hl2; omega, hr2, by clear * - hl3; omega, by clear * - hr3; omega⟩

/-- Automatic `3-chain` realization when `B2 ≥ 2` from ANY `(s1, s2, s3)` satisfying `binL ≤ binR`
    and `F_L ≤ nB ≤ F_R`. -/
private lemma chain3_of_3bin_bounds_b2_ge2 {d f1 f2 f3 s B3 B2 B1 C3 C2 s1 s2 s3 : ℕ}
    {del1 del2 del3 : ℤ}
    (hdel1 : del1 = 1 ∨ del1 = -1) (hdel3 : del3 = 1 ∨ del3 = -1) (hdel2 : del1 + del2 + del3 = 0)
    (hf1 : 2 ≤ f1) (hf2 : 3 ≤ f2) (hf3 : 2 ≤ f3) (hB2 : 2 ≤ B2)
    (hd_eq : f1 + f2 + f3 + s = d) (hs_sum : s1 + s2 + s3 = s)
    (hN_sum : (f1 - 1) + (f2 - 3) + (f3 - 1) = (B3 + B2 + B1) + (C3 + C2))
    (h2s : 2 * (s : ℤ) = (B3 : ℤ) - (B1 : ℤ) + (C3 : ℤ) + 2)
    (h2diff : 2 * ((B3 + B2 + B1 : ℤ) - (C3 + C2 : ℤ)) = (C3 : ℤ) - ((B3 : ℤ) - (B1 : ℤ)))
    (hL1 : binL (f1 - 1) (if del1 = 1 then 1 else 0) (if del1 = 1 then 0 else 1)
        (if del1 = 1 then 1 else 0) B3 s1 ≤
      binR (f1 - 1) (if del1 = 1 then 1 else 0) (if del1 = 1 then 0 else 1)
        (if del1 = 1 then f1 - 1 else f1 - 2) B1 s1)
    (hL2 : binL (f2 - 3) (del2 / 2) (-(del2 / 2)) (if del2 = 2 then 1 else 0) B3 s2 ≤
      binR (f2 - 3) (del2 / 2) (-(del2 / 2)) ((f2 - 3) - (if del2 = -2 then 1 else 0)) B1 s2)
    (hL3 : binL (f3 - 1) (if del3 = 1 then 1 else 0) (if del3 = 1 then 0 else 1)
        (if del3 = 1 then 1 else 0) B3 s3 ≤
      binR (f3 - 1) (if del3 = 1 then 1 else 0) (if del3 = 1 then 0 else 1)
        (if del3 = 1 then f3 - 1 else f3 - 2) B1 s3)
    (hFL : binL (f1 - 1) (if del1 = 1 then 1 else 0) (if del1 = 1 then 0 else 1)
        (if del1 = 1 then 1 else 0) B3 s1 +
      binL (f2 - 3) (del2 / 2) (-(del2 / 2)) (if del2 = 2 then 1 else 0) B3 s2 +
      binL (f3 - 1) (if del3 = 1 then 1 else 0) (if del3 = 1 then 0 else 1)
        (if del3 = 1 then 1 else 0) B3 s3 ≤ (B3 + B2 + B1 : ℤ))
    (hFR : (B3 + B2 + B1 : ℤ) ≤
      binR (f1 - 1) (if del1 = 1 then 1 else 0) (if del1 = 1 then 0 else 1)
        (if del1 = 1 then f1 - 1 else f1 - 2) B1 s1 +
      binR (f2 - 3) (del2 / 2) (-(del2 / 2)) ((f2 - 3) - (if del2 = -2 then 1 else 0)) B1 s2 +
      binR (f3 - 1) (if del3 = 1 then 1 else 0) (if del3 = 1 then 0 else 1)
        (if del3 = 1 then f3 - 1 else f3 - 2) B1 s3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ f3 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate (B3 + 2) 3 + Multiset.replicate B2 2 + Multiset.replicate B1 1 ∧
      fullCycleType z = Multiset.replicate (C3 + 2) 3 + Multiset.replicate C2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases exists_sum3_in_box hL1 hL2 hL3 hFL hFR with ⟨z1, z2, z3, h1l, h1r, h2l, h2r, h3l, h3r, hzs⟩
  have hb1 := binL_binR_to_bounds h1l h1r
  have hb2 := binL_binR_to_bounds h2l h2r
  have hb3 := binL_binR_to_bounds h3l h3r
  obtain ⟨x1, hx1⟩ : ∃ x1 : ℕ, (x1 : ℤ) = z1 := ⟨z1.toNat, by clear * - hb1; omega⟩
  obtain ⟨x2, hx2⟩ : ∃ x2 : ℕ, (x2 : ℤ) = z2 := ⟨z2.toNat, by clear * - hb2; omega⟩
  obtain ⟨x3, hx3⟩ : ∃ x3 : ℕ, (x3 : ℤ) = z3 := ⟨z3.toNat, by clear * - hb3; omega⟩
  have hx1_b : (if del1 = 1 then 1 else 0) ≤ x1 ∧ x1 ≤ (if del1 = 1 then f1 - 1 else f1 - 2) ∧
      ((f1 - 1 : ℤ) + (if del1 = 1 then 1 else 0) - s1) ≤ 2 * (x1 : ℤ) ∧
      3 * (x1 : ℤ) ≤ 2 * (f1 - 1 : ℤ) + (if del1 = 1 then 1 else 0) - s1 ∧
      (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) ≤ 3 * (x1 : ℤ) ∧
      (x1 : ℤ) ≤ (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) ∧
      (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) - (B3 : ℤ) ≤ 2 * (x1 : ℤ) ∧
      2 * (x1 : ℤ) ≤ (f1 - 1 : ℤ) + s1 - (if del1 = 1 then 0 else 1) + (B1 : ℤ) := by
    rw [← hx1] at hb1
    refine ⟨by clear * - hdel1 hb1; (rcases hdel1 with rfl | rfl <;> simp at hb1 ⊢); omega,
      by clear * - hdel1 hf1 hb1; rcases hdel1 with rfl | rfl <;> simp at hb1 ⊢ <;> omega,
      hb1.2.2.1, hb1.2.2.2.1, hb1.2.2.2.2.1, hb1.2.2.2.2.2.1, hb1.2.2.2.2.2.2.1, hb1.2.2.2.2.2.2.2⟩
  have hdel2_cases : del2 = -2 ∨ del2 = 0 ∨ del2 = 2 := by clear * - hdel1 hdel3 hdel2; omega
  have hx2_b : (if del2 = 2 then 1 else 0) ≤ x2 ∧ x2 ≤ (f2 - 3) - (if del2 = -2 then 1 else 0) ∧
      ((f2 - 3 : ℤ) + del2 / 2 - s2) ≤ 2 * (x2 : ℤ) ∧
      3 * (x2 : ℤ) ≤ 2 * (f2 - 3 : ℤ) + del2 / 2 - s2 ∧
      (f2 - 3 : ℤ) + s2 + del2 / 2 ≤ 3 * (x2 : ℤ) ∧
      (x2 : ℤ) ≤ (f2 - 3 : ℤ) + s2 + del2 / 2 ∧
      (f2 - 3 : ℤ) + s2 + del2 / 2 - (B3 : ℤ) ≤ 2 * (x2 : ℤ) ∧
      2 * (x2 : ℤ) ≤ (f2 - 3 : ℤ) + s2 + del2 / 2 + (B1 : ℤ) := by
    rw [← hx2] at hb2
    have hsub : ∀ a b : ℤ, a - -b = a + b := fun a b => sub_neg_eq_add a b
    simp only [hsub] at hb2
    refine ⟨by clear * - hdel2_cases hb2; (rcases hdel2_cases with rfl | rfl | rfl <;> simp at hb2 ⊢); omega,
      by clear * - hdel2_cases hf2 hb2; rcases hdel2_cases with rfl | rfl | rfl <;> simp at hb2 ⊢ <;> omega,
      hb2.2.2.1, hb2.2.2.2.1, hb2.2.2.2.2.1, hb2.2.2.2.2.2.1, hb2.2.2.2.2.2.2.1, hb2.2.2.2.2.2.2.2⟩
  have hx3_b : (if del3 = 1 then 1 else 0) ≤ x3 ∧ x3 ≤ (if del3 = 1 then f3 - 1 else f3 - 2) ∧
      ((f3 - 1 : ℤ) + (if del3 = 1 then 1 else 0) - s3) ≤ 2 * (x3 : ℤ) ∧
      3 * (x3 : ℤ) ≤ 2 * (f3 - 1 : ℤ) + (if del3 = 1 then 1 else 0) - s3 ∧
      (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) ≤ 3 * (x3 : ℤ) ∧
      (x3 : ℤ) ≤ (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) ∧
      (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) - (B3 : ℤ) ≤ 2 * (x3 : ℤ) ∧
      2 * (x3 : ℤ) ≤ (f3 - 1 : ℤ) + s3 - (if del3 = 1 then 0 else 1) + (B1 : ℤ) := by
    rw [← hx3] at hb3
    refine ⟨by clear * - hdel3 hb3; (rcases hdel3 with rfl | rfl <;> simp at hb3 ⊢); omega,
      by clear * - hdel3 hf3 hb3; rcases hdel3 with rfl | rfl <;> simp at hb3 ⊢ <;> omega,
      hb3.2.2.1, hb3.2.2.2.1, hb3.2.2.2.2.1, hb3.2.2.2.2.2.1, hb3.2.2.2.2.2.2.1, hb3.2.2.2.2.2.2.2⟩
  have hcap :
      let dB1 : ℤ := (s1 : ℤ) + ((f1 - 1 : ℤ) - x1) - x1 - (if del1 = 1 then 0 else 1)
      let dB2 : ℤ := (s2 : ℤ) + ((f2 - 3 : ℤ) - x2) - x2 + del2 / 2
      let dB3 : ℤ := (s3 : ℤ) + ((f3 - 1 : ℤ) - x3) - x3 - (if del3 = 1 then 0 else 1)
      (B3 : ℤ) - (max 0 dB1 + max 0 dB2 + max 0 dB3) ≤
        ((x1 : ℤ) - |dB1|) / 2 + ((x2 : ℤ) - |dB2|) / 2 + ((x3 : ℤ) - |dB3|) / 2 := by
    dsimp only
    obtain ⟨dB1, hd1⟩ : ∃ d : ℤ, d = (s1 : ℤ) + ((f1 - 1 : ℤ) - x1) - x1 - (if del1 = 1 then 0 else 1) := ⟨_, rfl⟩
    obtain ⟨dB2, hd2⟩ : ∃ d : ℤ, d = (s2 : ℤ) + ((f2 - 3 : ℤ) - x2) - x2 + del2 / 2 := ⟨_, rfl⟩
    obtain ⟨dB3, hd3⟩ : ∃ d : ℤ, d = (s3 : ℤ) + ((f3 - 1 : ℤ) - x3) - x3 - (if del3 = 1 then 0 else 1) := ⟨_, rfl⟩
    rw [← hd1, ← hd2, ← hd3]
    have hdsum : dB1 + dB2 + dB3 = (B3 : ℤ) - (B1 : ℤ) := by
      clear * - hdel1 hdel3 hdel2 hf1 hf2 hf3 hs_sum hN_sum h2s h2diff hzs hx1 hx2 hx3 hd1 hd2 hd3; omega
    have hsum_abs : ((x1 : ℤ) - |dB1|) + ((x2 : ℤ) - |dB2|) + ((x3 : ℤ) - |dB3|) =
        2 * ((B3 : ℤ) - (max 0 dB1 + max 0 dB2 + max 0 dB3)) + (B2 : ℤ) := by
      rw [abs_eq_two_max_sub dB1, abs_eq_two_max_sub dB2, abs_eq_two_max_sub dB3]
      clear * - hzs hx1 hx2 hx3 hdsum; omega
    exact div2_sum3_ge_of_b2_ge2
      (by rw [abs_eq_two_max_sub]; clear * - hx1_b hd1; omega)
      (by rw [abs_eq_two_max_sub]; clear * - hx2_b hd2; omega)
      (by rw [abs_eq_two_max_sub]; clear * - hx3_b hd3; omega)
      (by clear * - hB2; omega) hsum_abs
  exact chain3_of_3bin_witness hdel1 hdel3 hdel2 hf1 hf2 hf3 hd_eq hs_sum
    (by clear * - hzs hx1 hx2 hx3; omega) hN_sum h2s h2diff hx1_b hx2_b hx3_b hcap

/-- Exact closed-form theorem for `s = 1, c3 = 2, b2 ≥ 2` (`b3 = b1 + 2`):
    single 3-chain witness `(f1, f2, f3) = (p, t, q)`, `(s1, s2, s3) = (0, 0, 1)`. -/
private lemma realizable_h1_s1_c3_2_b2_ge2 {d p q t b1 b2 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hb1 : 1 ≤ b1) (hb2 : 2 ≤ b2)
    (hd_a : p + q + t + 1 = d)
    (hd_b : 3 * (b1 + 2) + 2 * b2 + b1 = d)
    (hd_c : 6 + 2 * c2 = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate (b1 + 2) 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate 2 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let del1 : ℤ := if p % 2 = 0 then 1 else -1
  let del3 : ℤ := if (q - 1) % 2 = 0 then 1 else -1
  let del2 : ℤ := -(del1 + del3)
  have hdel1 : del1 = 1 ∨ del1 = -1 := by dsimp only [del1]; split_ifs <;> simp
  have hdel3 : del3 = 1 ∨ del3 = -1 := by dsimp only [del3]; split_ifs <;> simp
  have hdel2 : del1 + del2 + del3 = 0 := by dsimp only [del2]; omega
  let A1 : ℕ := if del1 = 1 then 1 else 0
  let A3 : ℕ := if del3 = 1 then 1 else 0
  let x1 : ℕ := (p - 1 + A1) / 2
  let x3 : ℕ := (q - 2 + A3) / 2
  let x2 : ℕ := (b1 + b2 + b1) - x1 - x3
  have ht4 : 4 ≤ t := by clear * - hp2 hpq hqt hq3 hb1 hb2 hd_a hd_b; omega
  have hx1_2 : 2 * x1 = p - 1 + A1 := by
    by_cases hp : p % 2 = 0 <;> simp [x1, A1, del1, hp] <;> omega
  have hx3_2 : 2 * x3 = q - 2 + A3 := by
    by_cases hq : (q - 1) % 2 = 0 <;> simp [x3, A3, del3, hq] <;> omega
  have hsum_nb : 2 * (b1 + b2 + b1 : ℤ) = (p - 1 : ℤ) + (t - 3 : ℤ) + (q - 1 : ℤ) := by
    clear * - hp2 hq3 ht4 hd_a hd_b hd_c; omega
  have hA_eq : (A1 : ℤ) + (A3 : ℤ) + del2 / 2 = 1 := by
    dsimp only [A1, A3, del2]; rcases hdel1 with h1 | h1 <;> rcases hdel3 with h3 | h3 <;> simp [h1, h3]
  have h2x1 : 2 * (x1 : ℤ) = (p - 1 : ℤ) + (A1 : ℤ) := by clear * - hp2 hx1_2; omega
  have h2x3 : 2 * (x3 : ℤ) = (q - 2 : ℤ) + (A3 : ℤ) := by clear * - hq3 hx3_2; omega
  have hd2_ge : -1 ≤ del2 / 2 := by
    clear * - hdel1 hdel3 hdel2; rcases hdel1 with h1 | h1 <;> rcases hdel3 with h3 | h3 <;> omega
  have hx_le : x1 + x3 ≤ b1 + b2 + b1 := by clear * - ht4 h2x1 h2x3 hsum_nb hA_eq hd2_ge; omega
  have hx2_2 : 2 * (x2 : ℤ) = (t - 3 : ℤ) + del2 / 2 := by
    have hx2_eq : (x2 : ℤ) = (b1 + b2 + b1 : ℤ) - x1 - x3 := by dsimp only [x2]; clear * - hx_le; omega
    clear * - h2x1 h2x3 hsum_nb hA_eq hx2_eq; omega
  have hres := chain3_of_3bin_witness (d := d) (f1 := p) (f2 := t) (f3 := q) (s := 1)
    (B3 := b1) (B2 := b2) (B1 := b1) (C3 := 0) (C2 := c2)
    (del1 := del1) (del2 := del2) (del3 := del3) (s1 := 0) (s2 := 0) (s3 := 1) (x1 := x1) (x2 := x2) (x3 := x3)
    hdel1 hdel3 hdel2 hp2 (by omega) (by omega)
    (by clear * - hd_a; omega) rfl
    (by clear * - hx_le; omega)
    (by clear * - hp2 hq3 ht4 hd_a hd_b hd_c; omega)
    (by omega)
    (by clear * - hd_b hd_c; omega)
    (by dsimp only [A1] at hx1_2; clear * - hdel1 hp2 hb1 hx1_2; rcases hdel1 with h | h <;> simp [h] at hx1_2 ⊢ <;> omega)
    (by clear * - hdel1 hdel3 hdel2 ht4 hb1 hx2_2
        rcases hdel1 with h1 | h1 <;> rcases hdel3 with h3 | h3 <;>
        (have h2 : del2 = -(del1 + del3) := by omega
         rw [h1, h3] at h2; norm_num at h2
         rw [h2] at hx2_2 ⊢; norm_num at hx2_2 ⊢; omega))
    (by dsimp only [A3] at hx3_2; clear * - hdel3 hq3 hb1 hx3_2; rcases hdel3 with h | h <;> simp [h] at hx3_2 ⊢ <;> omega)
    (by
      dsimp only
      simp only [Nat.cast_zero, Nat.cast_one]
      obtain ⟨dB1, hd1⟩ : ∃ v : ℤ, v = (0 : ℤ) + ((p - 1 : ℤ) - x1) - x1 - (if del1 = 1 then 0 else 1) := ⟨_, rfl⟩
      obtain ⟨dB2, hd2⟩ : ∃ v : ℤ, v = (0 : ℤ) + ((t - 3 : ℤ) - x2) - x2 + del2 / 2 := ⟨_, rfl⟩
      obtain ⟨dB3, hd3⟩ : ∃ v : ℤ, v = (1 : ℤ) + ((q - 1 : ℤ) - x3) - x3 - (if del3 = 1 then 0 else 1) := ⟨_, rfl⟩
      rw [← hd1, ← hd2, ← hd3]
      have hd1_eq : dB1 = -1 := by
        dsimp only [A1] at hx1_2; clear * - hdel1 hp2 hx1_2 hd1; rcases hdel1 with h | h <;> simp [h] at hx1_2 hd1 <;> omega
      have hd2_eq : dB2 = 0 := by
        clear * - hdel1 hdel3 hdel2 ht4 hx2_2 hd2; omega
      have hd3_eq : dB3 = 1 := by
        dsimp only [A3] at hx3_2; clear * - hdel3 hq3 hx3_2 hd3; rcases hdel3 with h | h <;> simp [h] at hx3_2 hd3 <;> omega
      rw [hd1_eq, hd2_eq, hd3_eq]
      norm_num
      have hx1_ge : 1 ≤ x1 := by dsimp only [A1] at hx1_2; clear * - hdel1 hp2 hx1_2; rcases hdel1 with h | h <;> simp [h] at hx1_2 <;> omega
      have hx3_ge : 1 ≤ x3 := by dsimp only [A3] at hx3_2; clear * - hdel3 hq3 hx3_2; rcases hdel3 with h | h <;> simp [h] at hx3_2 <;> omega
      have hx_sum : x1 + x2 + x3 = b1 + b2 + b1 := by clear * - hx_le; omega
      clear * - hb1 hb2 hx1_ge hx3_ge hx_sum; omega)
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, hfy, hfz, hxyz, htr⟩
  rw [hfx]; simp only [← Multiset.singleton_add]; abel


-- =====================================================================
-- Exact 2-Stage Water-Fill (`waterfill3`) and Valid Endpoints (`binLo`/`binHi`)
-- =====================================================================

private def binLo (N A E mn mx B3 B1 : ℤ) : ℕ :=
  if binL N A E mn B3 0 ≤ binR N A E mx B1 0 then 0 else 1

private def binHiRaw (N A E mn mx B3 : ℤ) (smax : ℕ) : ℤ :=
  min (smax : ℤ) (min (2 * N + A - 3 * mn) (min (3 * mx + E - N)
    (min (2 * mx + E + B3 - N) (min ((N + A + E) / 2) ((N + 2 * A + 3 * E + 3 * B3) / 5)))))

private def binHi (N A E mn mx B3 B1 : ℤ) (smax : ℕ) : ℕ :=
  let h0 := binHiRaw N A E mn mx B3 smax
  if 0 ≤ h0 ∧ binL N A E mn B3 h0 ≤ binR N A E mx B1 h0 then h0.toNat
  else (h0 - 1).toNat

/-- 2-stage water-fill on 3 bins `[l1, h1] × [l2, h2] × [l3, h3]` with target `(t1, t2, t3)`. -/
private def waterfill3 (l1 h1 l2 h2 l3 h3 t1 t2 t3 s : ℕ) : ℕ × ℕ × ℕ :=
  let c1 := max l1 (min h1 t1)
  let c2 := max l2 (min h2 t2)
  let c3 := max l3 (min h3 t3)
  let r0 := s - (l1 + l2 + l3)
  let a2 := min r0 (c2 - l2)
  let r1 := r0 - a2
  let a3 := min r1 (c3 - l3)
  let r2 := r1 - a3
  let a1 := min r2 (c1 - l1)
  let r3 := r2 - a1
  let s1' := l1 + a1; let s2' := l2 + a2; let s3' := l3 + a3
  let b2 := min r3 (h2 - s2')
  let r4 := r3 - b2
  let b3 := min r4 (h3 - s3')
  let r5 := r4 - b3
  let b1 := min r5 (h1 - s1')
  (s1' + b1, s2' + b2, s3' + b3)

private lemma wf_pass (x1 y1 x2 y2 x3 y3 r : ℕ) :
    let a2 := min r (y2 - x2)
    let a3 := min (r - a2) (y3 - x3)
    let a1 := min (r - a2 - a3) (y1 - x1)
    let rem := r - a2 - a3 - a1
    a1 ≤ y1 - x1 ∧ a2 ≤ y2 - x2 ∧ a3 ≤ y3 - x3 ∧
    a1 + a2 + a3 + rem = r ∧
    (r ≤ (y1 - x1) + (y2 - x2) + (y3 - x3) → rem = 0) ∧
    ((y1 - x1) + (y2 - x2) + (y3 - x3) ≤ r → a1 = y1 - x1 ∧ a2 = y2 - x2 ∧ a3 = y3 - x3) := by
  dsimp only; omega

private lemma waterfill3_core {l1 h1 l2 h2 l3 h3 c1 c2 c3 s r0 a1 a2 a3 r3 b1 b2 b3 rem2 : ℕ}
    (hlo : l1 + l2 + l3 ≤ s) (hhi : s ≤ h1 + h2 + h3) (hr0 : r0 = s - (l1 + l2 + l3))
    (hc1 : l1 ≤ c1 ∧ c1 ≤ h1) (hc2 : l2 ≤ c2 ∧ c2 ≤ h2) (hc3 : l3 ≤ c3 ∧ c3 ≤ h3)
    (hp1 : a1 ≤ c1 - l1 ∧ a2 ≤ c2 - l2 ∧ a3 ≤ c3 - l3 ∧
      a1 + a2 + a3 + r3 = r0 ∧
      (r0 ≤ (c1 - l1) + (c2 - l2) + (c3 - l3) → r3 = 0) ∧
      ((c1 - l1) + (c2 - l2) + (c3 - l3) ≤ r0 → a1 = c1 - l1 ∧ a2 = c2 - l2 ∧ a3 = c3 - l3))
    (hp2 : b1 ≤ h1 - (l1 + a1) ∧ b2 ≤ h2 - (l2 + a2) ∧ b3 ≤ h3 - (l3 + a3) ∧
      b1 + b2 + b3 + rem2 = r3 ∧
      (r3 ≤ (h1 - (l1 + a1)) + (h2 - (l2 + a2)) + (h3 - (l3 + a3)) → rem2 = 0) ∧
      ((h1 - (l1 + a1)) + (h2 - (l2 + a2)) + (h3 - (l3 + a3)) ≤ r3 →
        b1 = h1 - (l1 + a1) ∧ b2 = h2 - (l2 + a2) ∧ b3 = h3 - (l3 + a3))) :
    (l1 + a1 + b1) + (l2 + a2 + b2) + (l3 + a3 + b3) = s ∧
    l1 ≤ l1 + a1 + b1 ∧ l1 + a1 + b1 ≤ h1 ∧
    l2 ≤ l2 + a2 + b2 ∧ l2 + a2 + b2 ≤ h2 ∧
    l3 ≤ l3 + a3 + b3 ∧ l3 + a3 + b3 ≤ h3 ∧
    ((l1 + a1 + b1 ≤ c1 ∧ l2 + a2 + b2 ≤ c2 ∧ l3 + a3 + b3 ≤ c3) ∨
     (c1 ≤ l1 + a1 + b1 ∧ c2 ≤ l2 + a2 + b2 ∧ c3 ≤ l3 + a3 + b3)) := by
  omega

private lemma waterfill3_spec {l1 h1 l2 h2 l3 h3 t1 t2 t3 s : ℕ}
    (hl1 : l1 ≤ h1) (hl2 : l2 ≤ h2) (hl3 : l3 ≤ h3)
    (hlo : l1 + l2 + l3 ≤ s) (hhi : s ≤ h1 + h2 + h3) :
    let w := waterfill3 l1 h1 l2 h2 l3 h3 t1 t2 t3 s
    let c1 := max l1 (min h1 t1)
    let c2 := max l2 (min h2 t2)
    let c3 := max l3 (min h3 t3)
    w.1 + w.2.1 + w.2.2 = s ∧
    l1 ≤ w.1 ∧ w.1 ≤ h1 ∧ l2 ≤ w.2.1 ∧ w.2.1 ≤ h2 ∧ l3 ≤ w.2.2 ∧ w.2.2 ≤ h3 ∧
    ((w.1 ≤ c1 ∧ w.2.1 ≤ c2 ∧ w.2.2 ≤ c3) ∨ (c1 ≤ w.1 ∧ c2 ≤ w.2.1 ∧ c3 ≤ w.2.2)) :=
  waterfill3_core hlo hhi rfl
    ⟨le_max_left _ _, max_le hl1 (min_le_left _ _)⟩
    ⟨le_max_left _ _, max_le hl2 (min_le_left _ _)⟩
    ⟨le_max_left _ _, max_le hl3 (min_le_left _ _)⟩
    (wf_pass l1 (max l1 (min h1 t1)) l2 (max l2 (min h2 t2)) l3 (max l3 (min h3 t3)) (s - (l1 + l2 + l3)))
    (wf_pass _ h1 _ h2 _ h3 _)

private lemma binL_le_binR_of_raw_succ {N A E mn mx B3 B1 s : ℤ}
    (hB3 : 1 ≤ B3) (hB1 : 1 ≤ B1) (hN : 1 ≤ N) (hs : 1 ≤ s)
    (hA1 : -1 ≤ A) (hA2 : A ≤ 1) (hE2 : E ≤ 1)
    (hmn1 : mn ≤ 1) (hmn_mx : mn ≤ mx) (hmx1 : N - 1 ≤ mx)
    (hb1 : s + 1 ≤ 2 * N + A - 3 * mn)
    (hb2 : s + 1 ≤ 3 * mx + E - N)
    (hb3 : s + 1 ≤ 2 * mx + E + B3 - N)
    (hb4 : 2 * (s + 1) ≤ N + A + E)
    (hb5 : 5 * (s + 1) ≤ N + 2 * A + 3 * E + 3 * B3) :
    binL N A E mn B3 s ≤ binR N A E mx B1 s := by
  simp only [binL, binR, max_le_iff]
  simp only [le_min_iff]
  refine ⟨⟨⟨⟨hmn_mx, by clear * - hb1; omega⟩,
      ⟨by clear * - hN hs hE2 hmn1; omega, by clear * - hN hs hE2 hB1 hmn1; omega⟩⟩,
    ⟨⟨by clear * - hs hA2 hE2 hmx1 hb4; omega, by clear * - hs hA1 hA2 hE2 hb4; omega⟩,
     ⟨by clear * - hs hA2 hE2 hb4; omega, by clear * - hs hA2 hE2 hB1; omega⟩⟩⟩,
    ⟨⟨⟨by clear * - hb2; omega, by clear * - hb4; omega⟩,
      ⟨by clear * - hN hs hE2; omega, by clear * - hN hs hE2 hB1 hb4; omega⟩⟩,
     ⟨⟨by clear * - hb3; omega, by clear * - hb5; omega⟩,
      ⟨by clear * - hN hs hE2 hB3; omega, by clear * - hB3 hB1; omega⟩⟩⟩⟩

/-- Generic `3-chain` single-bin validity at `binLo` and `binHi` for standard bin parameters. -/
private lemma binLo_binHi_valid {N A E mn mx B3 B1 : ℤ} {smax : ℕ}
    (hB3 : 1 ≤ B3) (hB1 : 1 ≤ B1) (hN : 1 ≤ N)
    (htype : (A = 1 ∧ E = 0 ∧ mn = 1 ∧ mx = N) ∨
      (A = 0 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1) ∨
      (A = 0 ∧ E = 0 ∧ mn = 0 ∧ mx = N) ∨
      (A = 1 ∧ E = -1 ∧ mn = 1 ∧ mx = N) ∨
      (A = -1 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1))
    (hmn_mx : mn ≤ mx)
    (hlo_le_hi : binLo N A E mn mx B3 B1 ≤ binHi N A E mn mx B3 B1 smax) :
    binHi N A E mn mx B3 B1 smax ≤ smax ∧
    binL N A E mn B3 (binLo N A E mn mx B3 B1) ≤ binR N A E mx B1 (binLo N A E mn mx B3 B1) ∧
    binL N A E mn B3 (binHi N A E mn mx B3 B1 smax) ≤ binR N A E mx B1 (binHi N A E mn mx B3 B1 smax) := by
  have hgen : -1 ≤ A ∧ A ≤ 1 ∧ -1 ≤ E ∧ E ≤ 1 ∧ 0 ≤ mn ∧ mn ≤ 1 ∧ N - 1 ≤ mx ∧ mx ≤ N ∧
      0 ≤ A + E ∧ -1 ≤ 2 * A + 3 * E := by
    rcases htype with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> omega
  have hhi_le : binHi N A E mn mx B3 B1 smax ≤ smax := by
    have hle : binHiRaw N A E mn mx B3 smax ≤ (smax : ℤ) := min_le_left _ _
    dsimp only [binHi]; split_ifs <;> omega
  have hhi_ok : binL N A E mn B3 (binHi N A E mn mx B3 B1 smax) ≤
      binR N A E mx B1 (binHi N A E mn mx B3 B1 smax) := by
    dsimp only [binHi] at hlo_le_hi ⊢
    split_ifs at hlo_le_hi ⊢ with hh0
    · have hcast : ((binHiRaw N A E mn mx B3 smax).toNat : ℤ) = binHiRaw N A E mn mx B3 smax := by omega
      rw [hcast]; exact hh0.2
    · set h0 := binHiRaw N A E mn mx B3 smax
      have hh0_pos : 1 ≤ h0 := by
        by_contra hlt
        have h0_le : h0 ≤ 0 := by omega
        have hto : (h0 - 1).toNat = 0 := by omega
        rw [hto] at hlo_le_hi
        have hlo0 : binLo N A E mn mx B3 B1 = 0 := by omega
        have h0v : binL N A E mn B3 0 ≤ binR N A E mx B1 0 := by
          dsimp only [binLo] at hlo0; by_contra hc; simp [hc] at hlo0
        by_cases heq0 : h0 = 0
        · exact hh0 ⟨by omega, by rw [heq0]; exact h0v⟩
        · -- `h0 < 0` impossible when `binL 0 ≤ binR 0`!
          have hm1 : mn ≤ (2 * N + A - 0) / 3 :=
            le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
              (le_trans h0v (le_trans (min_le_left _ _) (min_le_right _ _)))
          have hm2 : (N + 0 - E + 2) / 3 ≤ mx :=
            le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
              (le_trans h0v (le_trans (min_le_left _ _) (min_le_left _ _)))
          have hm3 : (N + 0 - E - B3 + 1) / 2 ≤ mx :=
            le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
              (le_trans h0v (le_trans (min_le_left _ _) (min_le_left _ _)))
          have h0_ge : 0 ≤ h0 := by
            dsimp only [h0, binHiRaw]
            refine le_min (Int.natCast_nonneg smax) (le_min (by clear * - hm1; omega)
              (le_min (by clear * - hm2; omega) (le_min (by clear * - hm3; omega)
                (le_min (by clear * - hN hgen; omega) (by clear * - hN hB3 hgen; omega)))))
          omega
      have hcast : ((h0 - 1).toNat : ℤ) = h0 - 1 := by omega
      rw [hcast]
      by_cases hh0_1 : h0 = 1
      · have hlo0 : binLo N A E mn mx B3 B1 = 0 := by omega
        have h0v : binL N A E mn B3 0 ≤ binR N A E mx B1 0 := by
          dsimp only [binLo] at hlo0; by_contra hc; simp [hc] at hlo0
        rw [hh0_1]; exact h0v
      · have hh0_ge2 : 2 ≤ h0 := by omega
        have hraw : h0 ≤ 2 * N + A - 3 * mn ∧ h0 ≤ 3 * mx + E - N ∧ h0 ≤ 2 * mx + E + B3 - N ∧
            2 * h0 ≤ N + A + E ∧ 5 * h0 ≤ N + 2 * A + 3 * E + 3 * B3 := by
          dsimp only [h0, binHiRaw]
          have hle1 : binHiRaw N A E mn mx B3 smax ≤ 2 * N + A - 3 * mn :=
            le_trans (min_le_right _ _) (min_le_left _ _)
          have hle2 : binHiRaw N A E mn mx B3 smax ≤ 3 * mx + E - N :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
          have hle3 : binHiRaw N A E mn mx B3 smax ≤ 2 * mx + E + B3 - N :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
          have hle4 : binHiRaw N A E mn mx B3 smax ≤ (N + A + E) / 2 :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
          have hle5 : binHiRaw N A E mn mx B3 smax ≤ (N + 2 * A + 3 * E + 3 * B3) / 5 :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
          exact ⟨hle1, hle2, hle3, by clear * - hle4; omega, by clear * - hle5; omega⟩
        exact binL_le_binR_of_raw_succ hB3 hB1 hN (by omega)
          hgen.1 hgen.2.1 hgen.2.2.2.1 hgen.2.2.2.2.2.1
          hmn_mx hgen.2.2.2.2.2.2.1
          (by omega) (by omega) (by omega) (by omega) (by omega)
  have hlo_ok : binL N A E mn B3 (binLo N A E mn mx B3 B1) ≤ binR N A E mx B1 (binLo N A E mn mx B3 B1) := by
    dsimp only [binLo] at hlo_le_hi ⊢
    split_ifs at hlo_le_hi ⊢ with h0
    · exact h0
    · by_cases hhi1 : binHi N A E mn mx B3 B1 smax = 1
      · rw [← hhi1]; exact hhi_ok
      · have hhi_ge2 : 2 ≤ binHi N A E mn mx B3 B1 smax := by omega
        have hh2 : 2 ≤ binHiRaw N A E mn mx B3 smax := by
          dsimp only [binHi] at hhi_ge2; split_ifs at hhi_ge2 <;> omega
        have hle1 : 2 ≤ 2 * N + A - 3 * mn :=
          le_trans hh2 (le_trans (min_le_right _ _) (min_le_left _ _))
        have hle2 : 2 ≤ 3 * mx + E - N :=
          le_trans hh2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
        have hle3 : 2 ≤ 2 * mx + E + B3 - N :=
          le_trans hh2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
        have hle4 : 2 ≤ (N + A + E) / 2 :=
          le_trans hh2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
        have hle5 : 2 ≤ (N + 2 * A + 3 * E + 3 * B3) / 5 :=
          le_trans hh2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))))
        exact binL_le_binR_of_raw_succ hB3 hB1 hN (le_refl 1)
          hgen.1 hgen.2.1 hgen.2.2.2.1 hgen.2.2.2.2.2.1
          hmn_mx hgen.2.2.2.2.2.2.1
          hle1 hle2 hle3 (by clear * - hle4; omega) (by clear * - hle5; omega)
  exact ⟨hhi_le, hlo_ok, hhi_ok⟩

private lemma bin_valid_of_lo_hi {N A E mn mx B3 B1 : ℤ} {smax u : ℕ}
    (hB3 : 1 ≤ B3) (hB1 : 1 ≤ B1) (hN : 1 ≤ N)
    (htype : (A = 1 ∧ E = 0 ∧ mn = 1 ∧ mx = N) ∨
      (A = 0 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1) ∨
      (A = 0 ∧ E = 0 ∧ mn = 0 ∧ mx = N) ∨
      (A = 1 ∧ E = -1 ∧ mn = 1 ∧ mx = N) ∨
      (A = -1 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1))
    (hmn_mx : mn ≤ mx)
    (hlo : binLo N A E mn mx B3 B1 ≤ u)
    (hhi : u ≤ binHi N A E mn mx B3 B1 smax) :
    binL N A E mn B3 u ≤ binR N A E mx B1 u := by
  have hv := binLo_binHi_valid hB3 hB1 hN htype hmn_mx (le_trans hlo hhi)
  have hAE : -1 ≤ A ∧ A ≤ 1 ∧ E ≤ 1 := by
    rcases htype with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ |
      ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> omega
  exact binL_le_binR_convex (by omega) (by omega) (by omega)
    (Int.natCast_nonneg _) hAE.1 hAE.2.1 hAE.2.2 hv.2.1 hv.2.2 (by omega) (by omega)


-- =====================================================================
-- Section 3E Part 2A: Complete `s = 1, b2 ≥ 2` (`realizable_h1_s1_b2_ge2`)
-- + Single-Bin Crossover & Sum-Slack Lemmas for `s ≥ 2, b2 ≥ 2`
-- =====================================================================

/-- Helper: single-bin `binR` trichotomy at `s ∈ {0, 1}` for the `W1..W4` bin configurations. -/
private lemma binR_s1_split {N A E mx B1 s : ℤ} (_hB1 : 1 ≤ B1) (hN : 1 ≤ N)
    (hs : s = 0 ∨ s = 1)
    (hmx : mx = N - (if E = 1 then 1 else 0))
    (hAE : (A = 1 ∧ E = 0) ∨ (A = 0 ∧ E = 1) ∨ (A = 0 ∧ E = 0) ∨ (A = 1 ∧ E = -1) ∨ (A = -1 ∧ E = 1))
    (hs0_N : s = 0 → (A = 0 ∧ E = 0 → 2 ≤ N) ∧ (A = 1 ∧ E = -1 → N ≠ 2) ∧ (A = 0 ∧ E = 1 → 2 ≤ N))
    (hs1_AE : s = 1 → ((A = 1 ∧ E = 0) ∨ (A = 0 ∧ E = 1)) ∧ 2 ≤ N) :
    (binR N A E mx B1 s = (2 * N + A - s) / 3 ∨
     (N + s - E) + B1 - 1 ≤ 2 * binR N A E mx B1 s) ∧
    (N + s - E) - (if s = 1 ∧ ((A = 1 ∧ E = 0 ∧ (N = 2 ∨ N = 4)) ∨ (A = 0 ∧ E = 1 ∧ N = 3)) then 1 else 0) ≤
      2 * ((2 * N + A - s) / 3) := by
  dsimp only [binR]
  rcases hAE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hs with rfl | rfl
  · simp [hmx]; omega
  · have h1 := (hs1_AE rfl).2; simp [hmx]; split_ifs <;> omega
  · have h0 := (hs0_N rfl).2.2 ⟨rfl, rfl⟩; simp [hmx]; omega
  · have h1 := (hs1_AE rfl).2; simp [hmx]; split_ifs <;> omega
  · have h0 := (hs0_N rfl).1 ⟨rfl, rfl⟩; simp [hmx]; omega
  · exfalso; rcases (hs1_AE rfl).1 with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
  · have h0 := (hs0_N rfl).2.1 ⟨rfl, rfl⟩; simp [hmx]; omega
  · exfalso; rcases (hs1_AE rfl).1 with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
  · simp [hmx]; omega
  · exfalso; rcases (hs1_AE rfl).1 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-- Sum of 3 bins' `binR` at `s1 + s2 + s3 = 1` is `≥ nB` whenever pure `R1` sum is `≥ nB`. -/
private lemma s1_FR_ge_of_R1 {N1 A1 E1 M1 N2 A2 E2 M2 N3 A3 E3 M3 B3 B1 nB C2 : ℤ}
    {s1 s2 s3 : ℤ}
    (hB3 : 0 ≤ B3) (hB1 : 1 ≤ B1) (hs1 : s1 = 0 ∨ s1 = 1) (hs2 : s2 = 0 ∨ s2 = 1) (hs3 : s3 = 0 ∨ s3 = 1)
    (hs_sum : s1 + s2 + s3 = 1)
    (hN1 : 1 ≤ N1) (hN2 : 1 ≤ N2) (hN3 : 1 ≤ N3)
    (hM1 : M1 = N1 - (if E1 = 1 then 1 else 0))
    (hM2 : M2 = N2 - (if E2 = 1 then 1 else 0))
    (hM3 : M3 = N3 - (if E3 = 1 then 1 else 0))
    (hAE1 : (A1 = 1 ∧ E1 = 0) ∨ (A1 = 0 ∧ E1 = 1) ∨ (A1 = 0 ∧ E1 = 0) ∨ (A1 = 1 ∧ E1 = -1) ∨ (A1 = -1 ∧ E1 = 1))
    (hAE2 : (A2 = 1 ∧ E2 = 0) ∨ (A2 = 0 ∧ E2 = 1) ∨ (A2 = 0 ∧ E2 = 0) ∨ (A2 = 1 ∧ E2 = -1) ∨ (A2 = -1 ∧ E2 = 1))
    (hAE3 : (A3 = 1 ∧ E3 = 0) ∨ (A3 = 0 ∧ E3 = 1) ∨ (A3 = 0 ∧ E3 = 0) ∨ (A3 = 1 ∧ E3 = -1) ∨ (A3 = -1 ∧ E3 = 1))
    (h01 : s1 = 0 → (A1 = 0 ∧ E1 = 0 → 2 ≤ N1) ∧ (A1 = 1 ∧ E1 = -1 → N1 ≠ 2) ∧ (A1 = 0 ∧ E1 = 1 → 2 ≤ N1))
    (h02 : s2 = 0 → (A2 = 0 ∧ E2 = 0 → 2 ≤ N2) ∧ (A2 = 1 ∧ E2 = -1 → N2 ≠ 2) ∧ (A2 = 0 ∧ E2 = 1 → 2 ≤ N2))
    (h03 : s3 = 0 → (A3 = 0 ∧ E3 = 0 → 2 ≤ N3) ∧ (A3 = 1 ∧ E3 = -1 → N3 ≠ 2) ∧ (A3 = 0 ∧ E3 = 1 → 2 ≤ N3))
    (hn1 : s1 = 1 → ((A1 = 1 ∧ E1 = 0) ∨ (A1 = 0 ∧ E1 = 1)) ∧ 2 ≤ N1 ∧
      (B3 = 0 ∧ A1 = 1 ∧ E1 = 0 → N1 ≠ 2 ∧ N1 ≠ 4) ∧ (B3 = 0 ∧ A1 = 0 ∧ E1 = 1 → N1 ≠ 3))
    (hn2 : s2 = 1 → ((A2 = 1 ∧ E2 = 0) ∨ (A2 = 0 ∧ E2 = 1)) ∧ 2 ≤ N2 ∧
      (B3 = 0 ∧ A2 = 1 ∧ E2 = 0 → N2 ≠ 2 ∧ N2 ≠ 4) ∧ (B3 = 0 ∧ A2 = 0 ∧ E2 = 1 → N2 ≠ 3))
    (hn3 : s3 = 1 → ((A3 = 1 ∧ E3 = 0) ∨ (A3 = 0 ∧ E3 = 1)) ∧ 2 ≤ N3 ∧
      (B3 = 0 ∧ A3 = 1 ∧ E3 = 0 → N3 ≠ 2 ∧ N3 ≠ 4) ∧ (B3 = 0 ∧ A3 = 0 ∧ E3 = 1 → N3 ≠ 3))
    (hW_sum : (N1 + s1 - E1) + (N2 + s2 - E2) + (N3 + s3 - E3) = 2 * nB + B3 - B1)
    (hR1_sum : (2 * N1 + A1 - s1) + (2 * N2 + A2 - s2) + (2 * N3 + A3 - s3) = 3 * nB + C2)
    (hmod3 : (2 * N1 + A1 - s1) % 3 + (2 * N2 + A2 - s2) % 3 + (2 * N3 + A3 - s3) % 3 ≤ C2) :
    nB ≤ binR N1 A1 E1 M1 B1 s1 + binR N2 A2 E2 M2 B1 s2 + binR N3 A3 E3 M3 B1 s3 := by
  rcases binR_s1_split hB1 hN1 hs1 hM1 hAE1 h01 (fun h => ⟨(hn1 h).1, (hn1 h).2.1⟩) with ⟨h1', hW1⟩
  rcases binR_s1_split hB1 hN2 hs2 hM2 hAE2 h02 (fun h => ⟨(hn2 h).1, (hn2 h).2.1⟩) with ⟨h2', hW2⟩
  rcases binR_s1_split hB1 hN3 hs3 hM3 hAE3 h03 (fun h => ⟨(hn3 h).1, (hn3 h).2.1⟩) with ⟨h3', hW3⟩
  have hpen1 : (if s1 = 1 ∧ ((A1 = 1 ∧ E1 = 0 ∧ (N1 = 2 ∨ N1 = 4)) ∨ (A1 = 0 ∧ E1 = 1 ∧ N1 = 3)) then (1 : ℤ) else 0) ≤ B3 := by
    split_ifs with h
    · have h' := hn1 h.1; rcases h.2 with ⟨hA, hE, hN⟩ | ⟨hA, hE, hN⟩ <;> omega
    · omega
  have hpen2 : (if s2 = 1 ∧ ((A2 = 1 ∧ E2 = 0 ∧ (N2 = 2 ∨ N2 = 4)) ∨ (A2 = 0 ∧ E2 = 1 ∧ N2 = 3)) then (1 : ℤ) else 0) ≤ B3 := by
    split_ifs with h
    · have h' := hn2 h.1; rcases h.2 with ⟨hA, hE, hN⟩ | ⟨hA, hE, hN⟩ <;> omega
    · omega
  have hpen3 : (if s3 = 1 ∧ ((A3 = 1 ∧ E3 = 0 ∧ (N3 = 2 ∨ N3 = 4)) ∨ (A3 = 0 ∧ E3 = 1 ∧ N3 = 3)) then (1 : ℤ) else 0) ≤ B3 := by
    split_ifs with h
    · have h' := hn3 h.1; rcases h.2 with ⟨hA, hE, hN⟩ | ⟨hA, hE, hN⟩ <;> omega
    · omega
  have hpen_sum :
      (if s1 = 1 ∧ ((A1 = 1 ∧ E1 = 0 ∧ (N1 = 2 ∨ N1 = 4)) ∨ (A1 = 0 ∧ E1 = 1 ∧ N1 = 3)) then (1 : ℤ) else 0) +
      (if s2 = 1 ∧ ((A2 = 1 ∧ E2 = 0 ∧ (N2 = 2 ∨ N2 = 4)) ∨ (A2 = 0 ∧ E2 = 1 ∧ N2 = 3)) then (1 : ℤ) else 0) +
      (if s3 = 1 ∧ ((A3 = 1 ∧ E3 = 0 ∧ (N3 = 2 ∨ N3 = 4)) ∨ (A3 = 0 ∧ E3 = 1 ∧ N3 = 3)) then (1 : ℤ) else 0) ≤ B3 := by
    clear * - hpen1 hpen2 hpen3 hs1 hs2 hs3 hs_sum hB3
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;> simp_all
  rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2' <;> rcases h3' with h3' | h3'
  · rw [h1', h2', h3']; clear * - hR1_sum hmod3; omega
  · rw [h1', h2']; clear * - hW1 hW2 h3' hW_sum hpen_sum hB3; omega
  · rw [h1', h3']; clear * - hW1 hW3 h2' hW_sum hpen_sum hB3; omega
  · rw [h1']; clear * - hW1 h2' h3' hW_sum hpen_sum hB3 hB1; omega
  · rw [h2', h3']; clear * - hW2 hW3 h1' hW_sum hpen_sum hB3; omega
  · rw [h2']; clear * - hW2 h1' h3' hW_sum hpen_sum hB3 hB1; omega
  · rw [h3']; clear * - hW3 h1' h2' hW_sum hpen_sum hB3 hB1; omega
  · clear * - h1' h2' h3' hW_sum hB3 hB1; omega

/-- Helper: single-bin `binL` upper bound at `s ∈ {0, 1}` when `B3 ≥ 0` (for `W1..W4` bins). -/
private lemma binL_s1_upper {N A E mn B3 s : ℤ} (hB3 : 0 ≤ B3) (hN : 1 ≤ N)
    (hs : s = 0 ∨ s = 1)
    (hAE : (A = 1 ∧ E = 0 ∧ mn = 1) ∨ (A = 0 ∧ E = 1 ∧ mn = 0) ∨ (A = 0 ∧ E = 0 ∧ mn = 0) ∨
      (A = 1 ∧ E = -1 ∧ mn = 1) ∨ (A = -1 ∧ E = 1 ∧ mn = 0))
    (hs1_AE : s = 1 → ((A = 1 ∧ E = 0) ∨ (A = 0 ∧ E = 1)) ∧ 2 ≤ N) :
    2 * binL N A E mn B3 s ≤ (N + A - s) + (N + A - s) % 2 +
      (if B3 = 0 ∧ s = 1 ∧ (N + A - s) % 2 = 0 ∧ A + E = 1 then 2 else 0) := by
  dsimp only [binL]
  rcases hAE with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hs with rfl | rfl
  all_goals
    try (have h1 := hs1_AE rfl)
    omega

/-- Helper: single-bin `binL ≤ binR` at `s ∈ {0, 1}` for all 7 bin shapes used in `W1..W4`. -/
private lemma binL_le_binR_s01 {N A E mn mx B3 B1 s : ℤ}
    (hB3 : 0 ≤ B3) (hB1 : 1 ≤ B1)
    (hcase :
      (A = 1 ∧ E = 0 ∧ mn = 1 ∧ mx = N ∧ s = 0 ∧ 1 ≤ N ∧ N ≠ 2 ∧ (2 ≤ B1 ∨ N % 2 = 1)) ∨
      (A = 1 ∧ E = 0 ∧ mn = 1 ∧ mx = N ∧ s = 1 ∧ 2 ≤ N ∧ (1 ≤ B3 ∨ (N ≠ 2 ∧ N ≠ 4))) ∨
      (A = 0 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1 ∧ s = 0 ∧ 2 ≤ N ∧ (2 ≤ B1 ∨ N % 2 = 0)) ∨
      (A = 0 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1 ∧ s = 1 ∧ 2 ≤ N ∧ (1 ≤ B3 ∨ N ≠ 3)) ∨
      (A = -1 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1 ∧ s = 0 ∧ 1 ≤ N) ∨
      (A = 1 ∧ E = -1 ∧ mn = 1 ∧ mx = N ∧ s = 0 ∧ 1 ≤ N ∧ N ≠ 2) ∨
      (A = 0 ∧ E = 0 ∧ mn = 0 ∧ mx = N ∧ s = 0 ∧ 2 ≤ N)) :
    binL N A E mn B3 s ≤ binR N A E mx B1 s := by
  simp only [binL, binR, max_le_iff]
  simp only [le_min_iff]
  rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl, hN, hN2, hpar⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, hN, hB⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, hN, hpar⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, hN, hB⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, hN⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, hN, hN2⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, hN⟩
  all_goals
    refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩,
      ⟨⟨⟨by omega, ?_⟩, ⟨by omega, by omega⟩⟩,
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩⟩
  · omega
  · by_cases h2 : mx = 2
    · subst h2; decide
    · exact Int.ediv_le_ediv (by norm_num) (by omega)
  · omega
  · by_cases h2 : N = 2
    · subst h2; decide
    · exact Int.ediv_le_ediv (by norm_num) (by omega)
  · by_cases h1 : N = 1
    · subst h1; decide
    · exact Int.ediv_le_ediv (by norm_num) (by omega)
  · omega
  · omega

/-- Soundness of the 4 explicit linear witnesses `W1..W4` for `s = 1, b2 ≥ 2, c3 ≥ 3`. -/
private lemma s1_b2ge2_w1_sound {d p q t b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hb3 : 2 ≤ b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hc3 : 3 ≤ c3) (_hc2 : 1 ≤ c2)
    (hd_a : p + q + t + 1 = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = b1 + 4)
    (hp3 : p ≠ 3) (hpb1 : 2 ≤ b1 ∨ p % 2 = 0) (hqb3 : 3 ≤ b3 ∨ (q ≠ 3 ∧ q ≠ 5))
    (hFLc : p % 2 + t % 2 + (q + 1) % 2 + (if b3 = 2 ∧ q % 2 = 1 then 2 else 0) ≤ c3 - 2)
    (hFRc : (2 * p - 1) % 3 + (2 * t - 7) % 3 + (2 * q - 2) % 3 ≤ c2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ht4 : 4 ≤ t := by omega
  have hL1 : binL (p - 1 : ℤ) 1 0 1 (b3 - 2 : ℕ) 0 ≤ binR (p - 1 : ℤ) 1 0 (p - 1 : ℤ) b1 0 :=
    binL_le_binR_s01 (by omega) (by omega) (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, by omega, by omega,
      hpb1.imp (fun h => by omega) (fun h => by omega)⟩)
  have hL2 : binL (t - 3 : ℤ) (-1) 1 0 (b3 - 2 : ℕ) 0 ≤ binR (t - 3 : ℤ) (-1) 1 ((t - 3 : ℤ) - 1) b1 0 :=
    binL_le_binR_s01 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, rfl, rfl, rfl, rfl, by omega⟩)))))
  have hL3 : binL (q - 1 : ℤ) 1 0 1 (b3 - 2 : ℕ) 1 ≤ binR (q - 1 : ℤ) 1 0 (q - 1 : ℤ) b1 1 :=
    binL_le_binR_s01 (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, by omega,
      hqb3.imp (fun h => by omega) (fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩)⟩))
  have hFL : binL (p - 1 : ℤ) 1 0 1 (b3 - 2 : ℕ) 0 +
      binL (t - 3 : ℤ) (-1) 1 0 (b3 - 2 : ℕ) 0 +
      binL (q - 1 : ℤ) 1 0 1 (b3 - 2 : ℕ) 1 ≤ ((b3 - 2 : ℕ) : ℤ) + (b2 : ℤ) + (b1 : ℤ) := by
    have b1u := binL_s1_upper (N := p - 1) (A := 1) (E := 0) (mn := 1) (B3 := (b3 - 2 : ℕ)) (s := 0)
      (by omega) (by omega) (Or.inl rfl) (Or.inl ⟨rfl, rfl, rfl⟩) (by omega)
    have b2u := binL_s1_upper (N := t - 3) (A := -1) (E := 1) (mn := 0) (B3 := (b3 - 2 : ℕ)) (s := 0)
      (by omega) (by omega) (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) (by omega)
    have b3u := binL_s1_upper (N := q - 1) (A := 1) (E := 0) (mn := 1) (B3 := (b3 - 2 : ℕ)) (s := 1)
      (by omega) (by omega) (Or.inr rfl) (Or.inl ⟨rfl, rfl, rfl⟩) (fun _ => ⟨Or.inl ⟨rfl, rfl⟩, by omega⟩)
    simp only [show (0 : ℤ) = 1 ↔ False by decide, false_and, and_false, ite_false] at b1u b2u
    by_cases hbon : b3 = 2 ∧ q % 2 = 1
    · rw [if_pos hbon] at hFLc
      rw [if_pos (by omega)] at b3u
      clear * - b1u b2u b3u hp2 hq3 ht4 hb3 hb2 hb1 hc3 hd_a hd_b hbc3 hFLc; omega
    · rw [if_neg hbon] at hFLc
      rw [if_neg (by omega)] at b3u
      clear * - b1u b2u b3u hp2 hq3 ht4 hb3 hb2 hb1 hc3 hd_a hd_b hbc3 hFLc; omega
  have hFR : ((b3 - 2 : ℕ) : ℤ) + (b2 : ℤ) + (b1 : ℤ) ≤
      binR (p - 1 : ℤ) 1 0 (p - 1 : ℤ) b1 0 +
      binR (t - 3 : ℤ) (-1) 1 ((t - 3 : ℤ) - 1) b1 0 +
      binR (q - 1 : ℤ) 1 0 (q - 1 : ℤ) b1 1 := by
    have har : (0 : ℤ) ≤ ((b3 - 2 : ℕ) : ℤ) ∧ (1 : ℤ) ≤ (b1 : ℤ) ∧
        (1 : ℤ) ≤ (p : ℤ) - 1 ∧ (1 : ℤ) ≤ (t : ℤ) - 3 ∧ (1 : ℤ) ≤ (q : ℤ) - 1 ∧
        ((p : ℤ) - 1 + 0 - 0) + ((t : ℤ) - 3 + 0 - 1) + ((q : ℤ) - 1 + 1 - 0) =
          2 * (((b3 - 2 : ℕ) : ℤ) + (b2 : ℤ) + (b1 : ℤ)) + ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) ∧
        (2 * ((p : ℤ) - 1) + 1 - 0) + (2 * ((t : ℤ) - 3) + (-1) - 0) + (2 * ((q : ℤ) - 1) + 1 - 1) =
          3 * (((b3 - 2 : ℕ) : ℤ) + (b2 : ℤ) + (b1 : ℤ)) + (c2 : ℤ) := by omega
    exact s1_FR_ge_of_R1 (B3 := (b3 - 2 : ℕ)) (B1 := b1)
      (nB := ((b3 - 2 : ℕ) : ℤ) + (b2 : ℤ) + (b1 : ℤ)) (C2 := c2)
      har.1 har.2.1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) rfl
      har.2.2.1 har.2.2.2.1 har.2.2.2.2.1 (by simp) (by simp) (by simp)
      (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (Or.inl ⟨rfl, rfl⟩)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun _ => ⟨Or.inl ⟨rfl, rfl⟩, by omega, by rcases hqb3 with h | ⟨h1, h2⟩ <;> omega, by omega⟩)
      har.2.2.2.2.2.1 har.2.2.2.2.2.2 (by
        have hm1 : (2 * ((p : ℤ) - 1) + 1 - 0) % 3 = (((2 * p - 1) % 3 : ℕ) : ℤ) := by omega
        have hm2 : (2 * ((t : ℤ) - 3) + (-1) - 0) % 3 = (((2 * t - 7) % 3 : ℕ) : ℤ) := by omega
        have hm3 : (2 * ((q : ℤ) - 1) + 1 - 1) % 3 = (((2 * q - 2) % 3 : ℕ) : ℤ) := by omega
        rw [hm1, hm2, hm3]; exact_mod_cast hFRc)
  have hc_ar : 3 ≤ t ∧ 2 ≤ q ∧ p + t + q + 1 = d ∧
      (p - 1) + (t - 3) + (q - 1) = ((b3 - 2) + b2 + b1) + ((c3 - 2) + c2) ∧
      2 * (1 : ℤ) = ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) + ((c3 - 2 : ℕ) : ℤ) + 2 ∧
      2 * ((((b3 - 2 : ℕ) + b2 + b1 : ℕ) : ℤ) - (((c3 - 2 : ℕ) + c2 : ℕ) : ℤ)) =
        ((c3 - 2 : ℕ) : ℤ) - (((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ)) := by omega
  have hres := chain3_of_3bin_bounds_b2_ge2 (d := d) (f1 := p) (f2 := t) (f3 := q) (s := 1)
    (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2) (s1 := 0) (s2 := 0) (s3 := 1)
    (del1 := 1) (del2 := -2) (del3 := 1) (Or.inl rfl) (Or.inl rfl) (by norm_num)
    hp2 hc_ar.1 hc_ar.2.1 hb2 hc_ar.2.2.1 rfl hc_ar.2.2.2.1
    (by simpa using hc_ar.2.2.2.2.1) (by simpa using hc_ar.2.2.2.2.2)
    (by simpa using hL1) (by simpa using hL2) (by simpa using hL3)
    (by simpa using hFL) (by simpa using hFR)
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]; exact Multiset.cons_swap t q _ ▸ rfl
  · rw [hfy, show b3 - 2 + 2 = b3 by omega]
  · rw [hfz, show c3 - 2 + 2 = c3 by omega]

private lemma s1_b2ge2_w2_sound {d p q t b3 b2 b1 c3 c2 : ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t)
    (hb3 : 2 ≤ b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hc3 : 3 ≤ c3) (_hc2 : 1 ≤ c2)
    (hd_a : p + q + t + 1 = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = b1 + 4)
    (hpb1 : 2 ≤ b1 ∨ p % 2 = 1) (hqb3 : 3 ≤ b3 ∨ q ≠ 4) (ht5 : t ≠ 5)
    (hFLc : (p + 1) % 2 + t % 2 + q % 2 + (if b3 = 2 ∧ q % 2 = 0 then 2 else 0) ≤ c3 - 2)
    (hFRc : (2 * p - 2) % 3 + (2 * t - 5) % 3 + (2 * q - 3) % 3 ≤ c2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ht4 : 4 ≤ t := by omega
  have hL1 : binL (p - 1 : ℤ) 0 1 0 (b3 - 2 : ℕ) 0 ≤ binR (p - 1 : ℤ) 0 1 (p - 2 : ℤ) b1 0 :=
    binL_le_binR_s01 (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega, rfl, by omega,
      hpb1.imp (fun h => by omega) (fun h => by omega)⟩)))
  have hL2 : binL (t - 3 : ℤ) 1 (-1) 1 (b3 - 2 : ℕ) 0 ≤ binR (t - 3 : ℤ) 1 (-1) (t - 3 : ℤ) b1 0 :=
    binL_le_binR_s01 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, rfl, rfl, rfl, rfl, by omega, by omega⟩))))))
  have hL3 : binL (q - 1 : ℤ) 0 1 0 (b3 - 2 : ℕ) 1 ≤ binR (q - 1 : ℤ) 0 1 (q - 2 : ℤ) b1 1 :=
    binL_le_binR_s01 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega, rfl, by omega,
      hqb3.imp (fun h => by omega) (fun h => by omega)⟩))))
  have hFL : binL (p - 1 : ℤ) 0 1 0 (b3 - 2 : ℕ) 0 +
      binL (t - 3 : ℤ) 1 (-1) 1 (b3 - 2 : ℕ) 0 +
      binL (q - 1 : ℤ) 0 1 0 (b3 - 2 : ℕ) 1 ≤ ((b3 - 2 : ℕ) : ℤ) + (b2 : ℤ) + (b1 : ℤ) := by
    have b1u := binL_s1_upper (N := p - 1) (A := 0) (E := 1) (mn := 0) (B3 := (b3 - 2 : ℕ)) (s := 0)
      (by omega) (by omega) (Or.inl rfl) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by omega)
    have b2u := binL_s1_upper (N := t - 3) (A := 1) (E := -1) (mn := 1) (B3 := (b3 - 2 : ℕ)) (s := 0)
      (by omega) (by omega) (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) (by omega)
    have b3u := binL_s1_upper (N := q - 1) (A := 0) (E := 1) (mn := 0) (B3 := (b3 - 2 : ℕ)) (s := 1)
      (by omega) (by omega) (Or.inr rfl) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (fun _ => ⟨Or.inr ⟨rfl, rfl⟩, by omega⟩)
    simp only [show (0 : ℤ) = 1 ↔ False by decide, false_and, and_false, ite_false] at b1u b2u
    by_cases hbon : b3 = 2 ∧ q % 2 = 0
    · rw [if_pos hbon] at hFLc
      rw [if_pos (by omega)] at b3u
      clear * - b1u b2u b3u hp3 hpq ht4 hb3 hb2 hb1 hc3 hd_a hd_b hbc3 hFLc; omega
    · rw [if_neg hbon] at hFLc
      rw [if_neg (by omega)] at b3u
      clear * - b1u b2u b3u hp3 hpq ht4 hb3 hb2 hb1 hc3 hd_a hd_b hbc3 hFLc; omega
  have hFR : ((b3 - 2 : ℕ) : ℤ) + (b2 : ℤ) + (b1 : ℤ) ≤
      binR (p - 1 : ℤ) 0 1 (p - 2 : ℤ) b1 0 +
      binR (t - 3 : ℤ) 1 (-1) (t - 3 : ℤ) b1 0 +
      binR (q - 1 : ℤ) 0 1 (q - 2 : ℤ) b1 1 := by
    have har : (0 : ℤ) ≤ ((b3 - 2 : ℕ) : ℤ) ∧ (1 : ℤ) ≤ (b1 : ℤ) ∧
        (1 : ℤ) ≤ (p : ℤ) - 1 ∧ (1 : ℤ) ≤ (t : ℤ) - 3 ∧ (1 : ℤ) ≤ (q : ℤ) - 1 ∧
        ((p : ℤ) - 1 + 0 - 1) + ((t : ℤ) - 3 + 0 - (-1)) + ((q : ℤ) - 1 + 1 - 1) =
          2 * (((b3 - 2 : ℕ) : ℤ) + (b2 : ℤ) + (b1 : ℤ)) + ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) ∧
        (2 * ((p : ℤ) - 1) + 0 - 0) + (2 * ((t : ℤ) - 3) + 1 - 0) + (2 * ((q : ℤ) - 1) + 0 - 1) =
          3 * (((b3 - 2 : ℕ) : ℤ) + (b2 : ℤ) + (b1 : ℤ)) + (c2 : ℤ) := by omega
    exact s1_FR_ge_of_R1 (B3 := (b3 - 2 : ℕ)) (B1 := b1)
      (nB := ((b3 - 2 : ℕ) : ℤ) + (b2 : ℤ) + (b1 : ℤ)) (C2 := c2)
      har.1 har.2.1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) rfl
      har.2.2.1 har.2.2.2.1 har.2.2.2.2.1 (by simp; omega) (by simp) (by simp; omega)
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Or.inr (Or.inl ⟨rfl, rfl⟩))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun _ => ⟨Or.inr ⟨rfl, rfl⟩, by omega, by omega, by rcases hqb3 with h | h <;> omega⟩)
      har.2.2.2.2.2.1 har.2.2.2.2.2.2 (by
        have hm1 : (2 * ((p : ℤ) - 1) + 0 - 0) % 3 = (((2 * p - 2) % 3 : ℕ) : ℤ) := by omega
        have hm2 : (2 * ((t : ℤ) - 3) + 1 - 0) % 3 = (((2 * t - 5) % 3 : ℕ) : ℤ) := by omega
        have hm3 : (2 * ((q : ℤ) - 1) + 0 - 1) % 3 = (((2 * q - 3) % 3 : ℕ) : ℤ) := by omega
        rw [hm1, hm2, hm3]; exact_mod_cast hFRc)
  have hc_ar : 2 ≤ p ∧ 3 ≤ t ∧ 2 ≤ q ∧ p + t + q + 1 = d ∧
      (p - 1) + (t - 3) + (q - 1) = ((b3 - 2) + b2 + b1) + ((c3 - 2) + c2) ∧
      2 * (1 : ℤ) = ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) + ((c3 - 2 : ℕ) : ℤ) + 2 ∧
      2 * ((((b3 - 2 : ℕ) + b2 + b1 : ℕ) : ℤ) - (((c3 - 2 : ℕ) + c2 : ℕ) : ℤ)) =
        ((c3 - 2 : ℕ) : ℤ) - (((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ)) := by omega
  have hres := chain3_of_3bin_bounds_b2_ge2 (d := d) (f1 := p) (f2 := t) (f3 := q) (s := 1)
    (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2) (s1 := 0) (s2 := 0) (s3 := 1)
    (del1 := -1) (del2 := 2) (del3 := -1) (Or.inr rfl) (Or.inr rfl) (by norm_num)
    hc_ar.1 hc_ar.2.1 hc_ar.2.2.1 hb2 hc_ar.2.2.2.1 rfl hc_ar.2.2.2.2.1
    (by simpa using hc_ar.2.2.2.2.2.1) (by simpa using hc_ar.2.2.2.2.2.2)
    (by simpa using hL1) (by simpa using hL2) (by simpa using hL3)
    (by simpa using hFL) (by simpa using hFR)
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]; exact Multiset.cons_swap t q _ ▸ rfl
  · rw [hfy, show b3 - 2 + 2 = b3 by omega]
  · rw [hfz, show c3 - 2 + 2 = c3 by omega]

private lemma s1_b2ge2_w3_sound {d p q t b3 b2 b1 c3 c2 : ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t)
    (hb3 : 2 ≤ b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hc3 : 3 ≤ c3) (_hc2 : 1 ≤ c2)
    (hd_a : p + q + t + 1 = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = b1 + 4)
    (hq3n : q ≠ 3) (hqb1 : 2 ≤ b1 ∨ q % 2 = 0) (hpb3 : 3 ≤ b3 ∨ p ≠ 4)
    (hFLc : p % 2 + (t + 1) % 2 + q % 2 + (if b3 = 2 ∧ p % 2 = 0 then 2 else 0) ≤ c3 - 2)
    (hFRc : (2 * p - 3) % 3 + (2 * t - 6) % 3 + (2 * q - 1) % 3 ≤ c2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ht5 : 5 ≤ t := by
    by_contra hlt
    have ht4 : t = 4 := by omega
    have hq4 : q = 4 := by omega
    omega
  have hL1 : binL (p - 1 : ℤ) 0 1 0 (b3 - 2 : ℕ) 1 ≤ binR (p - 1 : ℤ) 0 1 (p - 2 : ℤ) b1 1 :=
    binL_le_binR_s01 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega, rfl, by omega,
      hpb3.imp (fun h => by omega) (fun h => by omega)⟩))))
  have hL2 : binL (t - 3 : ℤ) 0 0 0 (b3 - 2 : ℕ) 0 ≤ binR (t - 3 : ℤ) 0 0 (t - 3 : ℤ) b1 0 :=
    binL_le_binR_s01 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨rfl, rfl, rfl, rfl, rfl, by omega⟩))))))
  have hL3 : binL (q - 1 : ℤ) 1 0 1 (b3 - 2 : ℕ) 0 ≤ binR (q - 1 : ℤ) 1 0 (q - 1 : ℤ) b1 0 :=
    binL_le_binR_s01 (by omega) (by omega) (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, by omega, by omega,
      hqb1.imp (fun h => by omega) (fun h => by omega)⟩)
  have hFL : binL (p - 1 : ℤ) 0 1 0 (b3 - 2 : ℕ) 1 +
      binL (t - 3 : ℤ) 0 0 0 (b3 - 2 : ℕ) 0 +
      binL (q - 1 : ℤ) 1 0 1 (b3 - 2 : ℕ) 0 ≤ ((b3 - 2 : ℕ) : ℤ) + (b2 : ℤ) + (b1 : ℤ) := by
    have b1u := binL_s1_upper (N := p - 1) (A := 0) (E := 1) (mn := 0) (B3 := (b3 - 2 : ℕ)) (s := 1)
      (by omega) (by omega) (Or.inr rfl) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (fun _ => ⟨Or.inr ⟨rfl, rfl⟩, by omega⟩)
    have b2u := binL_s1_upper (N := t - 3) (A := 0) (E := 0) (mn := 0) (B3 := (b3 - 2 : ℕ)) (s := 0)
      (by omega) (by omega) (Or.inl rfl) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (by omega)
    have b3u := binL_s1_upper (N := q - 1) (A := 1) (E := 0) (mn := 1) (B3 := (b3 - 2 : ℕ)) (s := 0)
      (by omega) (by omega) (Or.inl rfl) (Or.inl ⟨rfl, rfl, rfl⟩) (by omega)
    simp only [show (0 : ℤ) = 1 ↔ False by decide, false_and, and_false, ite_false] at b2u b3u
    by_cases hbon : b3 = 2 ∧ p % 2 = 0
    · rw [if_pos hbon] at hFLc
      rw [if_pos (by omega)] at b1u
      clear * - b1u b2u b3u hp3 hpq ht5 hb3 hb2 hb1 hc3 hd_a hd_b hbc3 hFLc; omega
    · rw [if_neg hbon] at hFLc
      rw [if_neg (by omega)] at b1u
      clear * - b1u b2u b3u hp3 hpq ht5 hb3 hb2 hb1 hc3 hd_a hd_b hbc3 hFLc; omega
  have hFR : ((b3 - 2 : ℕ) : ℤ) + (b2 : ℤ) + (b1 : ℤ) ≤
      binR (p - 1 : ℤ) 0 1 (p - 2 : ℤ) b1 1 +
      binR (t - 3 : ℤ) 0 0 (t - 3 : ℤ) b1 0 +
      binR (q - 1 : ℤ) 1 0 (q - 1 : ℤ) b1 0 := by
    have har : (0 : ℤ) ≤ ((b3 - 2 : ℕ) : ℤ) ∧ (1 : ℤ) ≤ (b1 : ℤ) ∧
        (1 : ℤ) ≤ (p : ℤ) - 1 ∧ (1 : ℤ) ≤ (t : ℤ) - 3 ∧ (1 : ℤ) ≤ (q : ℤ) - 1 ∧
        ((p : ℤ) - 1 + 1 - 1) + ((t : ℤ) - 3 + 0 - 0) + ((q : ℤ) - 1 + 0 - 0) =
          2 * (((b3 - 2 : ℕ) : ℤ) + (b2 : ℤ) + (b1 : ℤ)) + ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) ∧
        (2 * ((p : ℤ) - 1) + 0 - 1) + (2 * ((t : ℤ) - 3) + 0 - 0) + (2 * ((q : ℤ) - 1) + 1 - 0) =
          3 * (((b3 - 2 : ℕ) : ℤ) + (b2 : ℤ) + (b1 : ℤ)) + (c2 : ℤ) := by omega
    exact s1_FR_ge_of_R1 (B3 := (b3 - 2 : ℕ)) (B1 := b1)
      (nB := ((b3 - 2 : ℕ) : ℤ) + (b2 : ℤ) + (b1 : ℤ)) (C2 := c2)
      har.1 har.2.1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) rfl
      har.2.2.1 har.2.2.2.1 har.2.2.2.2.1 (by simp; omega) (by simp) (by simp)
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Or.inl ⟨rfl, rfl⟩)
      (by omega) (by omega) (by omega)
      (fun _ => ⟨Or.inr ⟨rfl, rfl⟩, by omega, by omega, by rcases hpb3 with h | h <;> omega⟩)
      (by omega) (by omega)
      har.2.2.2.2.2.1 har.2.2.2.2.2.2 (by
        have hm1 : (2 * ((p : ℤ) - 1) + 0 - 1) % 3 = (((2 * p - 3) % 3 : ℕ) : ℤ) := by omega
        have hm2 : (2 * ((t : ℤ) - 3) + 0 - 0) % 3 = (((2 * t - 6) % 3 : ℕ) : ℤ) := by omega
        have hm3 : (2 * ((q : ℤ) - 1) + 1 - 0) % 3 = (((2 * q - 1) % 3 : ℕ) : ℤ) := by omega
        rw [hm1, hm2, hm3]; exact_mod_cast hFRc)
  have hc_ar : 2 ≤ p ∧ 3 ≤ t ∧ 2 ≤ q ∧ p + t + q + 1 = d ∧
      (p - 1) + (t - 3) + (q - 1) = ((b3 - 2) + b2 + b1) + ((c3 - 2) + c2) ∧
      2 * (1 : ℤ) = ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) + ((c3 - 2 : ℕ) : ℤ) + 2 ∧
      2 * ((((b3 - 2 : ℕ) + b2 + b1 : ℕ) : ℤ) - (((c3 - 2 : ℕ) + c2 : ℕ) : ℤ)) =
        ((c3 - 2 : ℕ) : ℤ) - (((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ)) := by omega
  have hres := chain3_of_3bin_bounds_b2_ge2 (d := d) (f1 := p) (f2 := t) (f3 := q) (s := 1)
    (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2) (s1 := 1) (s2 := 0) (s3 := 0)
    (del1 := -1) (del2 := 0) (del3 := 1) (Or.inr rfl) (Or.inl rfl) (by norm_num)
    hc_ar.1 hc_ar.2.1 hc_ar.2.2.1 hb2 hc_ar.2.2.2.1 rfl hc_ar.2.2.2.2.1
    (by simpa using hc_ar.2.2.2.2.2.1) (by simpa using hc_ar.2.2.2.2.2.2)
    (by simpa using hL1) (by simpa using hL2) (by simpa using hL3)
    (by simpa using hFL) (by simpa using hFR)
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]; exact Multiset.cons_swap t q _ ▸ rfl
  · rw [hfy, show b3 - 2 + 2 = b3 by omega]
  · rw [hfz, show c3 - 2 + 2 = c3 by omega]

private lemma s1_b2ge2_w4_sound {d p q t b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hb3 : 2 ≤ b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hc3 : 3 ≤ c3) (_hc2 : 1 ≤ c2)
    (hd_a : p + q + t + 1 = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = b1 + 4)
    (hp3n : p ≠ 3) (hpb1 : 2 ≤ b1 ∨ p % 2 = 0) (hqb3 : 3 ≤ b3 ∨ q ≠ 4)
    (hFLc : p % 2 + (t + 1) % 2 + q % 2 + (if b3 = 2 ∧ q % 2 = 0 then 2 else 0) ≤ c3 - 2)
    (hFRc : (2 * p - 1) % 3 + (2 * t - 6) % 3 + (2 * q - 3) % 3 ≤ c2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ht5 : 5 ≤ t := by
    by_contra hlt
    have ht4 : t = 4 := by omega
    omega
  have hL1 : binL (p - 1 : ℤ) 1 0 1 (b3 - 2 : ℕ) 0 ≤ binR (p - 1 : ℤ) 1 0 (p - 1 : ℤ) b1 0 :=
    binL_le_binR_s01 (by omega) (by omega) (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, by omega, by omega,
      hpb1.imp (fun h => by omega) (fun h => by omega)⟩)
  have hL2 : binL (t - 3 : ℤ) 0 0 0 (b3 - 2 : ℕ) 0 ≤ binR (t - 3 : ℤ) 0 0 (t - 3 : ℤ) b1 0 :=
    binL_le_binR_s01 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨rfl, rfl, rfl, rfl, rfl, by omega⟩))))))
  have hL3 : binL (q - 1 : ℤ) 0 1 0 (b3 - 2 : ℕ) 1 ≤ binR (q - 1 : ℤ) 0 1 (q - 2 : ℤ) b1 1 :=
    binL_le_binR_s01 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega, rfl, by omega,
      hqb3.imp (fun h => by omega) (fun h => by omega)⟩))))
  have hFL : binL (p - 1 : ℤ) 1 0 1 (b3 - 2 : ℕ) 0 +
      binL (t - 3 : ℤ) 0 0 0 (b3 - 2 : ℕ) 0 +
      binL (q - 1 : ℤ) 0 1 0 (b3 - 2 : ℕ) 1 ≤ ((b3 - 2 : ℕ) : ℤ) + (b2 : ℤ) + (b1 : ℤ) := by
    have b1u := binL_s1_upper (N := p - 1) (A := 1) (E := 0) (mn := 1) (B3 := (b3 - 2 : ℕ)) (s := 0)
      (by omega) (by omega) (Or.inl rfl) (Or.inl ⟨rfl, rfl, rfl⟩) (by omega)
    have b2u := binL_s1_upper (N := t - 3) (A := 0) (E := 0) (mn := 0) (B3 := (b3 - 2 : ℕ)) (s := 0)
      (by omega) (by omega) (Or.inl rfl) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (by omega)
    have b3u := binL_s1_upper (N := q - 1) (A := 0) (E := 1) (mn := 0) (B3 := (b3 - 2 : ℕ)) (s := 1)
      (by omega) (by omega) (Or.inr rfl) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (fun _ => ⟨Or.inr ⟨rfl, rfl⟩, by omega⟩)
    simp only [show (0 : ℤ) = 1 ↔ False by decide, false_and, and_false, ite_false] at b1u b2u
    by_cases hbon : b3 = 2 ∧ q % 2 = 0
    · rw [if_pos hbon] at hFLc
      rw [if_pos (by omega)] at b3u
      clear * - b1u b2u b3u hp2 hq3 ht5 hb3 hb2 hb1 hc3 hd_a hd_b hbc3 hFLc; omega
    · rw [if_neg hbon] at hFLc
      rw [if_neg (by omega)] at b3u
      clear * - b1u b2u b3u hp2 hq3 ht5 hb3 hb2 hb1 hc3 hd_a hd_b hbc3 hFLc; omega
  have hFR : ((b3 - 2 : ℕ) : ℤ) + (b2 : ℤ) + (b1 : ℤ) ≤
      binR (p - 1 : ℤ) 1 0 (p - 1 : ℤ) b1 0 +
      binR (t - 3 : ℤ) 0 0 (t - 3 : ℤ) b1 0 +
      binR (q - 1 : ℤ) 0 1 (q - 2 : ℤ) b1 1 := by
    have har : (0 : ℤ) ≤ ((b3 - 2 : ℕ) : ℤ) ∧ (1 : ℤ) ≤ (b1 : ℤ) ∧
        (1 : ℤ) ≤ (p : ℤ) - 1 ∧ (1 : ℤ) ≤ (t : ℤ) - 3 ∧ (1 : ℤ) ≤ (q : ℤ) - 1 ∧
        ((p : ℤ) - 1 + 0 - 0) + ((t : ℤ) - 3 + 0 - 0) + ((q : ℤ) - 1 + 1 - 1) =
          2 * (((b3 - 2 : ℕ) : ℤ) + (b2 : ℤ) + (b1 : ℤ)) + ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) ∧
        (2 * ((p : ℤ) - 1) + 1 - 0) + (2 * ((t : ℤ) - 3) + 0 - 0) + (2 * ((q : ℤ) - 1) + 0 - 1) =
          3 * (((b3 - 2 : ℕ) : ℤ) + (b2 : ℤ) + (b1 : ℤ)) + (c2 : ℤ) := by omega
    exact s1_FR_ge_of_R1 (B3 := (b3 - 2 : ℕ)) (B1 := b1)
      (nB := ((b3 - 2 : ℕ) : ℤ) + (b2 : ℤ) + (b1 : ℤ)) (C2 := c2)
      har.1 har.2.1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) rfl
      har.2.2.1 har.2.2.2.1 har.2.2.2.2.1 (by simp) (by simp) (by simp; omega)
      (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Or.inr (Or.inl ⟨rfl, rfl⟩))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun _ => ⟨Or.inr ⟨rfl, rfl⟩, by omega, by omega, by rcases hqb3 with h | h <;> omega⟩)
      har.2.2.2.2.2.1 har.2.2.2.2.2.2 (by
        have hm1 : (2 * ((p : ℤ) - 1) + 1 - 0) % 3 = (((2 * p - 1) % 3 : ℕ) : ℤ) := by omega
        have hm2 : (2 * ((t : ℤ) - 3) + 0 - 0) % 3 = (((2 * t - 6) % 3 : ℕ) : ℤ) := by omega
        have hm3 : (2 * ((q : ℤ) - 1) + 0 - 1) % 3 = (((2 * q - 3) % 3 : ℕ) : ℤ) := by omega
        rw [hm1, hm2, hm3]; exact_mod_cast hFRc)
  have hc_ar : 3 ≤ t ∧ 2 ≤ q ∧ p + t + q + 1 = d ∧
      (p - 1) + (t - 3) + (q - 1) = ((b3 - 2) + b2 + b1) + ((c3 - 2) + c2) ∧
      2 * (1 : ℤ) = ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) + ((c3 - 2 : ℕ) : ℤ) + 2 ∧
      2 * ((((b3 - 2 : ℕ) + b2 + b1 : ℕ) : ℤ) - (((c3 - 2 : ℕ) + c2 : ℕ) : ℤ)) =
        ((c3 - 2 : ℕ) : ℤ) - (((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ)) := by omega
  have hres := chain3_of_3bin_bounds_b2_ge2 (d := d) (f1 := p) (f2 := t) (f3 := q) (s := 1)
    (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2) (s1 := 0) (s2 := 0) (s3 := 1)
    (del1 := 1) (del2 := 0) (del3 := -1) (Or.inl rfl) (Or.inr rfl) (by norm_num)
    hp2 hc_ar.1 hc_ar.2.1 hb2 hc_ar.2.2.1 rfl hc_ar.2.2.2.1
    (by simpa using hc_ar.2.2.2.2.1) (by simpa using hc_ar.2.2.2.2.2)
    (by simpa using hL1) (by simpa using hL2) (by simpa using hL3)
    (by simpa using hFL) (by simpa using hFR)
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]; exact Multiset.cons_swap t q _ ▸ rfl
  · rw [hfy, show b3 - 2 + 2 = b3 by omega]
  · rw [hfz, show c3 - 2 + 2 = c3 by omega]

private def s1Case2Bool (c3 : ℕ) (b3_2 : Bool) (p q : ℕ) : Bool :=
  let b1_1 := (c3 == 3) && b3_2
  let tp := (c3 + 1 + p + q) % 2
  !(p ≤ q) ||
  ((p != 3) && (!b1_1 || p % 2 == 0) && (!b3_2 || (q != 3 && q != 5)) &&
    p % 2 + tp + (q + 1) % 2 + (if b3_2 && q % 2 == 1 then 2 else 0) ≤ c3 - 2) ||
  ((3 ≤ p) && (!b1_1 || p % 2 == 1) && (!b3_2 || q != 4) &&
    (p + 1) % 2 + tp + q % 2 + (if b3_2 && q % 2 == 0 then 2 else 0) ≤ c3 - 2) ||
  ((3 ≤ p) && (q != 3) && (!b1_1 || q % 2 == 0) && (!b3_2 || p != 4) &&
    p % 2 + (tp + 1) % 2 + q % 2 + (if b3_2 && p % 2 == 0 then 2 else 0) ≤ c3 - 2) ||
  ((p != 3) && (!b1_1 || p % 2 == 0) && (!b3_2 || q != 4) &&
    p % 2 + (tp + 1) % 2 + q % 2 + (if b3_2 && q % 2 == 0 then 2 else 0) ≤ c3 - 2)

private lemma s1Case2Bool_all :
    (List.range 2).all (fun c3i => ([false, true] : List Bool).all (fun b3_2 =>
      (List.range 5).all (fun pi => (List.range 5).all (fun qi =>
        s1Case2Bool (c3i + 3) b3_2 (pi + 2) (qi + 3))))) = true := by
  decide +kernel

private def s1Case3Bool (c2 : ℕ) (b3_2 : Bool) (p q : ℕ) : Bool :=
  let t := 6 + (2 * c2 + 2 * (p + q) + 2) % 3
  (p ≤ 4 && !(p ≤ q)) || (5 ≤ p && !(5 ≤ q)) ||
  ((p != 3) && (!b3_2 || (q != 3 && q != 5)) &&
    (2 * p - 1) % 3 + (2 * t - 7) % 3 + (2 * q - 2) % 3 ≤ c2) ||
  ((3 ≤ p) && (!b3_2 || q != 4) &&
    (2 * p - 2) % 3 + (2 * t - 5) % 3 + (2 * q - 3) % 3 ≤ c2) ||
  ((3 ≤ p) && (q != 3) && (!b3_2 || p != 4) &&
    (2 * p - 3) % 3 + (2 * t - 6) % 3 + (2 * q - 1) % 3 ≤ c2) ||
  ((p != 3) && (!b3_2 || q != 4) &&
    (2 * p - 1) % 3 + (2 * t - 6) % 3 + (2 * q - 3) % 3 ≤ c2)

private lemma s1Case3Bool_all :
    (List.range 3).all (fun c2i => ([false, true] : List Bool).all (fun b3_2 =>
      (List.range 6).all (fun pi => (List.range 6).all (fun qi =>
        s1Case3Bool (c2i + 1) b3_2 (pi + 2) (qi + 3))))) = true := by
  decide +kernel

private def s1Case4Bool (c3 c2 b3 p q : ℕ) : Bool :=
  let d := 3 * c3 + 2 * c2
  let b1 := b3 + c3 - 4
  let t := d - 1 - p - q
  !(b3 + c3 == b1 + 4 && 1 ≤ b1 && 3 * b3 + b1 + 4 ≤ d && (d - 3 * b3 - b1) % 2 == 0 &&
    p ≤ q && p + q + 1 ≤ d && q ≤ t) ||
  ((p != 3) && (2 ≤ b1 || p % 2 == 0) && (3 ≤ b3 || (q != 3 && q != 5)) &&
    p % 2 + t % 2 + (q + 1) % 2 + (if b3 == 2 && q % 2 == 1 then 2 else 0) ≤ c3 - 2 &&
    (2 * p - 1) % 3 + (2 * t - 7) % 3 + (2 * q - 2) % 3 ≤ c2) ||
  ((3 ≤ p) && (2 ≤ b1 || p % 2 == 1) && (3 ≤ b3 || q != 4) && (t != 5) &&
    (p + 1) % 2 + t % 2 + q % 2 + (if b3 == 2 && q % 2 == 0 then 2 else 0) ≤ c3 - 2 &&
    (2 * p - 2) % 3 + (2 * t - 5) % 3 + (2 * q - 3) % 3 ≤ c2) ||
  ((3 ≤ p) && (q != 3) && (2 ≤ b1 || q % 2 == 0) && (3 ≤ b3 || p != 4) &&
    p % 2 + (t + 1) % 2 + q % 2 + (if b3 == 2 && p % 2 == 0 then 2 else 0) ≤ c3 - 2 &&
    (2 * p - 3) % 3 + (2 * t - 6) % 3 + (2 * q - 1) % 3 ≤ c2) ||
  ((p != 3) && (2 ≤ b1 || p % 2 == 0) && (3 ≤ b3 || q != 4) &&
    p % 2 + (t + 1) % 2 + q % 2 + (if b3 == 2 && q % 2 == 0 then 2 else 0) ≤ c3 - 2 &&
    (2 * p - 1) % 3 + (2 * t - 6) % 3 + (2 * q - 3) % 3 ≤ c2)

private lemma s1Case4Bool_all :
    (List.range 2).all (fun c3i => (List.range 3).all (fun c2i =>
      (List.range 5).all (fun b3i => (List.range 4).all (fun pi =>
        (List.range 6).all (fun qi =>
          s1Case4Bool (c3i + 3) (c2i + 1) (b3i + 2) (pi + 2) (qi + 3)))))) = true := by
  decide +kernel

private lemma mod3_eq_of_mod3 {a b k : ℕ} (ha : k ≤ 2 * a) (hb : k ≤ 2 * b)
    (hm : a % 3 = b % 3) : (2 * a - k) % 3 = (2 * b - k) % 3 := by omega

private lemma s1_rep_mod3_p {p : ℕ} (hp2 : 2 ≤ p) : ∃ pc : ℕ,
    pc - 2 < 6 ∧ pc - 2 + 2 = pc ∧ pc % 3 = p % 3 ∧
    (pc = 2 ↔ p = 2) ∧ (pc = 3 ↔ p = 3) ∧ (pc = 4 ↔ p = 4) ∧
    (pc ≤ 4 → pc = p) ∧ (5 ≤ pc → 5 ≤ p) := by
  by_cases hp4 : p ≤ 4
  · exact ⟨p, by omega, by omega, rfl, Iff.rfl, Iff.rfl, Iff.rfl, fun _ => rfl, fun h => by omega⟩
  · exact ⟨5 + (p + 1) % 3, by omega, by omega, by omega,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      fun h => by omega, fun _ => by omega⟩

private lemma s1_rep_mod3_q {p q : ℕ} (hpq : p ≤ q) (hq3 : 3 ≤ q) : ∃ qc : ℕ,
    qc - 3 < 6 ∧ qc - 3 + 3 = qc ∧ qc % 3 = q % 3 ∧
    (qc = 3 ↔ q = 3) ∧ (qc = 4 ↔ q = 4) ∧ (qc = 5 ↔ q = 5) ∧
    (p ≤ 4 → p ≤ qc) ∧ (5 ≤ p → 5 ≤ qc) := by
  by_cases hq5 : q ≤ 5
  · exact ⟨q, by omega, by omega, rfl, Iff.rfl, Iff.rfl, Iff.rfl, fun _ => hpq, fun h => by omega⟩
  · exact ⟨6 + q % 3, by omega, by omega, by omega,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      fun h => by omega, fun _ => by omega⟩

private lemma s1_rep_mod2_p {p : ℕ} (hp2 : 2 ≤ p) : ∃ pc : ℕ,
    pc - 2 < 5 ∧ pc - 2 + 2 = pc ∧ pc % 2 = p % 2 ∧
    (pc = 2 ↔ p = 2) ∧ (pc = 3 ↔ p = 3) ∧ (pc = 4 ↔ p = 4) ∧ pc ≤ p := by
  by_cases hp4 : p ≤ 4
  · exact ⟨p, by omega, by omega, rfl, Iff.rfl, Iff.rfl, Iff.rfl, le_rfl⟩
  · exact ⟨5 + (p + 1) % 2, by omega, by omega, by omega,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩

private lemma s1_rep_mod2_q {p q pc : ℕ} (hpq : p ≤ q) (hq3 : 3 ≤ q)
    (hpc_le : pc ≤ p) (hpc_ub : pc - 2 < 5) : ∃ qc : ℕ,
    qc - 3 < 5 ∧ qc - 3 + 3 = qc ∧ qc % 2 = q % 2 ∧
    (qc = 3 ↔ q = 3) ∧ (qc = 4 ↔ q = 4) ∧ (qc = 5 ↔ q = 5) ∧ pc ≤ qc := by
  by_cases hq5 : q ≤ 5
  · exact ⟨q, by omega, by omega, rfl, Iff.rfl, Iff.rfl, Iff.rfl, le_trans hpc_le hpq⟩
  · exact ⟨6 + q % 2, by omega, by omega, by omega,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩

private lemma s1_cover_hi_c3 {d p q t b3 b1 c3 c2 : ℕ} {P1 P2 P3 P4 : Prop}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hb3 : 2 ≤ b3) (hc5 : 5 ≤ c3) (hc2_1 : 1 ≤ c2) (hc2_3 : c2 ≤ 3)
    (hd_a : p + q + t + 1 = d) (hd_c : 3 * c3 + 2 * c2 = d) (hbc3 : b3 + c3 = b1 + 4)
    (hfl : P1 ∧ P2 ∧ P3 ∧ P4) :
    (p ≠ 3 ∧ (2 ≤ b1 ∨ p % 2 = 0) ∧ (3 ≤ b3 ∨ (q ≠ 3 ∧ q ≠ 5)) ∧ P1 ∧
      (2 * p - 1) % 3 + (2 * t - 7) % 3 + (2 * q - 2) % 3 ≤ c2) ∨
    (3 ≤ p ∧ (2 ≤ b1 ∨ p % 2 = 1) ∧ (3 ≤ b3 ∨ q ≠ 4) ∧ t ≠ 5 ∧ P2 ∧
      (2 * p - 2) % 3 + (2 * t - 5) % 3 + (2 * q - 3) % 3 ≤ c2) ∨
    (3 ≤ p ∧ q ≠ 3 ∧ (2 ≤ b1 ∨ q % 2 = 0) ∧ (3 ≤ b3 ∨ p ≠ 4) ∧ P3 ∧
      (2 * p - 3) % 3 + (2 * t - 6) % 3 + (2 * q - 1) % 3 ≤ c2) ∨
    (p ≠ 3 ∧ (2 ≤ b1 ∨ p % 2 = 0) ∧ (3 ≤ b3 ∨ q ≠ 4) ∧ P4 ∧
      (2 * p - 1) % 3 + (2 * t - 6) % 3 + (2 * q - 3) % 3 ≤ c2) := by
  have hb1_2 : 2 ≤ b1 := by omega
  have ht6 : 6 ≤ t := by omega
  obtain ⟨pc, hpc_lt, hpc_add, hpc_mod, hpc2, hpc3, hpc4, hpc_le4, hpc_ge5⟩ := s1_rep_mod3_p hp2
  obtain ⟨qc, hqc_lt, hqc_add, hqc_mod, hqc3, hqc4, hqc5, hqc_ge_p, hqc_ge5⟩ := s1_rep_mod3_q hpq hq3
  have hord : (pc ≤ 4 → pc ≤ qc) ∧ (5 ≤ pc → 5 ≤ qc) :=
    ⟨fun h => by rw [hpc_le4 h]; exact hqc_ge_p (by rw [← hpc_le4 h]; exact h),
     fun h => hqc_ge5 (hpc_ge5 h)⟩
  have hbool : s1Case3Bool c2 (decide (b3 = 2)) pc qc = true := by
    have h1 := List.all_eq_true.mp s1Case3Bool_all (c2 - 1) (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 (decide (b3 = 2)) (by cases decide (b3 = 2) <;> simp)
    have h3 := List.all_eq_true.mp h2 (pc - 2) (List.mem_range.mpr hpc_lt)
    have h4 := List.all_eq_true.mp h3 (qc - 3) (List.mem_range.mpr hqc_lt)
    rwa [show c2 - 1 + 1 = c2 by omega, hpc_add, hqc_add] at h4
  have hpc2' : 2 ≤ pc := by omega
  have hqc3' : 3 ≤ qc := by omega
  have hmod_t : (6 + (2 * c2 + 2 * (pc + qc) + 2) % 3) % 3 = t % 3 := by
    clear * - hd_a hd_c hpc_mod hqc_mod; omega
  have htc6 : 6 ≤ 6 + (2 * c2 + 2 * (pc + qc) + 2) % 3 := Nat.le_add_right 6 _
  have hb3_imp : b3 ≠ 2 → 3 ≤ b3 := fun h => by omega
  have hp3_of : 3 ≤ pc → 3 ≤ p := fun h => by
    have hne : p ≠ 2 := mt hpc2.mpr (by omega); omega
  simp only [s1Case3Bool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, bne_iff_ne] at hbool
  rcases hbool with ((((h | h) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨h1, h2⟩, h3⟩
  · exfalso; exact h.2 (hord.1 h.1)
  · exfalso; exact h.2 (hord.2 h.1)
  · refine Or.inl ⟨mt hpc3.mpr h1, Or.inl hb1_2, h2.imp hb3_imp (fun ⟨ha, hb⟩ => ⟨mt hqc3.mpr ha, mt hqc5.mpr hb⟩),
      hfl.1, ?_⟩
    rw [mod3_eq_of_mod3 (by omega) (by omega) hpc_mod.symm,
      mod3_eq_of_mod3 (by omega) (by omega) hmod_t.symm,
      mod3_eq_of_mod3 (by omega) (by omega) hqc_mod.symm]
    exact h3
  · refine Or.inr (Or.inl ⟨hp3_of h1, Or.inl hb1_2, h2.imp hb3_imp (mt hqc4.mpr), by omega, hfl.2.1, ?_⟩)
    rw [mod3_eq_of_mod3 (by omega) (by omega) hpc_mod.symm,
      mod3_eq_of_mod3 (by omega) (by omega) hmod_t.symm,
      mod3_eq_of_mod3 (by omega) (by omega) hqc_mod.symm]
    exact h3
  · refine Or.inr (Or.inr (Or.inl ⟨hp3_of h1, mt hqc3.mpr h2, Or.inl hb1_2,
      h3.imp hb3_imp (mt hpc4.mpr), hfl.2.2.1, ?_⟩))
    rw [mod3_eq_of_mod3 (by omega) (by omega) hpc_mod.symm,
      mod3_eq_of_mod3 (by omega) (by omega) hmod_t.symm,
      mod3_eq_of_mod3 (by omega) (by omega) hqc_mod.symm]
    exact h4
  · refine Or.inr (Or.inr (Or.inr ⟨mt hpc3.mpr h1, Or.inl hb1_2, h2.imp hb3_imp (mt hqc4.mpr), hfl.2.2.2, ?_⟩))
    rw [mod3_eq_of_mod3 (by omega) (by omega) hpc_mod.symm,
      mod3_eq_of_mod3 (by omega) (by omega) hmod_t.symm,
      mod3_eq_of_mod3 (by omega) (by omega) hqc_mod.symm]
    exact h3

private lemma s1_par_shift_eq {a b : ℕ} (h : a % 2 = b % 2) : (a + 1) % 2 = (b + 1) % 2 := by omega

private lemma s1_cover_hi_c2 {d p q t b3 b1 c3 c2 : ℕ} {Q1 Q2 Q3 Q4 : Prop}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hb3 : 2 ≤ b3) (hc3_3 : 3 ≤ c3) (hc3_4 : c3 ≤ 4) (hc4 : 4 ≤ c2)
    (hd_a : p + q + t + 1 = d) (hd_c : 3 * c3 + 2 * c2 = d) (hbc3 : b3 + c3 = b1 + 4)
    (hfr : Q1 ∧ Q2 ∧ Q3 ∧ Q4) :
    (p ≠ 3 ∧ (2 ≤ b1 ∨ p % 2 = 0) ∧ (3 ≤ b3 ∨ (q ≠ 3 ∧ q ≠ 5)) ∧
      p % 2 + t % 2 + (q + 1) % 2 + (if b3 = 2 ∧ q % 2 = 1 then 2 else 0) ≤ c3 - 2 ∧ Q1) ∨
    (3 ≤ p ∧ (2 ≤ b1 ∨ p % 2 = 1) ∧ (3 ≤ b3 ∨ q ≠ 4) ∧ t ≠ 5 ∧
      (p + 1) % 2 + t % 2 + q % 2 + (if b3 = 2 ∧ q % 2 = 0 then 2 else 0) ≤ c3 - 2 ∧ Q2) ∨
    (3 ≤ p ∧ q ≠ 3 ∧ (2 ≤ b1 ∨ q % 2 = 0) ∧ (3 ≤ b3 ∨ p ≠ 4) ∧
      p % 2 + (t + 1) % 2 + q % 2 + (if b3 = 2 ∧ p % 2 = 0 then 2 else 0) ≤ c3 - 2 ∧ Q3) ∨
    (p ≠ 3 ∧ (2 ≤ b1 ∨ p % 2 = 0) ∧ (3 ≤ b3 ∨ q ≠ 4) ∧
      p % 2 + (t + 1) % 2 + q % 2 + (if b3 = 2 ∧ q % 2 = 0 then 2 else 0) ≤ c3 - 2 ∧ Q4) := by
  have ht6 : 6 ≤ t := by omega
  obtain ⟨pc, hpc_lt, hpc_add, hpc_mod, hpc2, hpc3, hpc4, hpc_le⟩ := s1_rep_mod2_p hp2
  obtain ⟨qc, hqc_lt, hqc_add, hqc_mod, hqc3, hqc4, hqc5, hord⟩ := s1_rep_mod2_q hpq hq3 hpc_le hpc_lt
  have hbool : s1Case2Bool c3 (decide (b3 = 2)) pc qc = true := by
    have h1 := List.all_eq_true.mp s1Case2Bool_all (c3 - 3) (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 (decide (b3 = 2)) (by cases decide (b3 = 2) <;> simp)
    have h3 := List.all_eq_true.mp h2 (pc - 2) (List.mem_range.mpr hpc_lt)
    have h4 := List.all_eq_true.mp h3 (qc - 3) (List.mem_range.mpr hqc_lt)
    rwa [show c3 - 3 + 3 = c3 by omega, hpc_add, hqc_add] at h4
  have hmod_t : (c3 + 1 + pc + qc) % 2 = t % 2 := by clear * - hd_a hd_c hpc_mod hqc_mod; omega
  have hmod_t1 : ((c3 + 1 + pc + qc) % 2 + 1) % 2 = (t + 1) % 2 := by clear * - hmod_t; omega
  have hb1_eq : (((c3 == 3) && decide (b3 = 2)) = false) → 2 ≤ b1 := by
    intro h; by_cases h3 : c3 = 3 <;> by_cases hb : b3 = 2 <;> simp [h3, hb] at h <;> omega
  have hb3_imp : b3 ≠ 2 → 3 ≤ b3 := fun h => by omega
  have hp3_of : 3 ≤ pc → 3 ≤ p := fun h => by
    have hne : p ≠ 2 := mt hpc2.mpr (by omega); omega
  simp only [s1Case2Bool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, bne_iff_ne, beq_iff_eq] at hbool
  rcases hbool with ((((h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩)
  · exact absurd hord h
  · refine Or.inl ⟨mt hpc3.mpr h1, h2.imp hb1_eq (fun h => hpc_mod.symm.trans h),
      h3.imp hb3_imp (fun ⟨ha, hb⟩ => ⟨mt hqc3.mpr ha, mt hqc5.mpr hb⟩), ?_, hfr.1⟩
    rw [← hpc_mod, ← hmod_t, s1_par_shift_eq hqc_mod.symm, ← hqc_mod]; exact h4
  · refine Or.inr (Or.inl ⟨hp3_of h1, h2.imp hb1_eq (fun h => hpc_mod.symm.trans h),
      h3.imp hb3_imp (mt hqc4.mpr), by omega, ?_, hfr.2.1⟩)
    rw [s1_par_shift_eq hpc_mod.symm, ← hmod_t, ← hqc_mod]; exact h4
  · refine Or.inr (Or.inr (Or.inl ⟨hp3_of h1, mt hqc3.mpr h2, h3.imp hb1_eq (fun h => hqc_mod.symm.trans h),
      h4.imp hb3_imp (mt hpc4.mpr), ?_, hfr.2.2.1⟩))
    rw [← hpc_mod, ← hmod_t1, ← hqc_mod]; exact h5
  · refine Or.inr (Or.inr (Or.inr ⟨mt hpc3.mpr h1, h2.imp hb1_eq (fun h => hpc_mod.symm.trans h),
      h3.imp hb3_imp (mt hqc4.mpr), ?_, hfr.2.2.2⟩))
    rw [← hpc_mod, ← hmod_t1, ← hqc_mod]; exact h4

private lemma s1_cover_small {d p q t b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hb3 : 2 ≤ b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hc3_3 : 3 ≤ c3) (hc3_4 : c3 ≤ 4)
    (hc2_1 : 1 ≤ c2) (hc2_3 : c2 ≤ 3)
    (hd_a : p + q + t + 1 = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = b1 + 4) :
    (p ≠ 3 ∧ (2 ≤ b1 ∨ p % 2 = 0) ∧ (3 ≤ b3 ∨ (q ≠ 3 ∧ q ≠ 5)) ∧
      p % 2 + t % 2 + (q + 1) % 2 + (if b3 = 2 ∧ q % 2 = 1 then 2 else 0) ≤ c3 - 2 ∧
      (2 * p - 1) % 3 + (2 * t - 7) % 3 + (2 * q - 2) % 3 ≤ c2) ∨
    (3 ≤ p ∧ (2 ≤ b1 ∨ p % 2 = 1) ∧ (3 ≤ b3 ∨ q ≠ 4) ∧ t ≠ 5 ∧
      (p + 1) % 2 + t % 2 + q % 2 + (if b3 = 2 ∧ q % 2 = 0 then 2 else 0) ≤ c3 - 2 ∧
      (2 * p - 2) % 3 + (2 * t - 5) % 3 + (2 * q - 3) % 3 ≤ c2) ∨
    (3 ≤ p ∧ q ≠ 3 ∧ (2 ≤ b1 ∨ q % 2 = 0) ∧ (3 ≤ b3 ∨ p ≠ 4) ∧
      p % 2 + (t + 1) % 2 + q % 2 + (if b3 = 2 ∧ p % 2 = 0 then 2 else 0) ≤ c3 - 2 ∧
      (2 * p - 3) % 3 + (2 * t - 6) % 3 + (2 * q - 1) % 3 ≤ c2) ∨
    (p ≠ 3 ∧ (2 ≤ b1 ∨ p % 2 = 0) ∧ (3 ≤ b3 ∨ q ≠ 4) ∧
      p % 2 + (t + 1) % 2 + q % 2 + (if b3 = 2 ∧ q % 2 = 0 then 2 else 0) ≤ c3 - 2 ∧
      (2 * p - 1) % 3 + (2 * t - 6) % 3 + (2 * q - 3) % 3 ≤ c2) := by
  have hbool : s1Case4Bool c3 c2 b3 p q = true := by
    have h1 := List.all_eq_true.mp s1Case4Bool_all (c3 - 3) (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 (c2 - 1) (List.mem_range.mpr (by omega))
    have h3 := List.all_eq_true.mp h2 (b3 - 2) (List.mem_range.mpr (by omega))
    have h4 := List.all_eq_true.mp h3 (p - 2) (List.mem_range.mpr (by omega))
    have h5 := List.all_eq_true.mp h4 (q - 3) (List.mem_range.mpr (by omega))
    rwa [show c3 - 3 + 3 = c3 by omega, show c2 - 1 + 1 = c2 by omega,
      show b3 - 2 + 2 = b3 by omega, show p - 2 + 2 = p by omega, show q - 3 + 3 = q by omega] at h5
  have h6 : b3 + c3 - 4 = b1 := by omega
  have h7 : 3 * c3 + 2 * c2 - 1 - p - q = t := by omega
  simp only [s1Case4Bool, h6, h7, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hbool
  rcases hbool with ((((h | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩) | ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6'⟩) |
      ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6'⟩) | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩)
  · exfalso
    have ht : (b3 + c3 == b1 + 4 && decide (1 ≤ b1) && decide (3 * b3 + b1 + 4 ≤ 3 * c3 + 2 * c2) &&
        (3 * c3 + 2 * c2 - 3 * b3 - b1) % 2 == 0 && decide (p ≤ q) &&
        decide (p + q + 1 ≤ 3 * c3 + 2 * c2) && decide (q ≤ t)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨⟨⟨⟨⟨hbc3, hb1⟩, by omega⟩, by omega⟩, hpq⟩, by omega⟩, hqt⟩
    rw [ht] at h; exact Bool.noConfusion h
  · exact Or.inl ⟨h1, h2, h3, by split_ifs at h4 ⊢ <;> simp_all, h5⟩
  · exact Or.inr (Or.inl ⟨h1, h2, h3, h4, by split_ifs at h5 ⊢ <;> simp_all, h6'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, by split_ifs at h5 ⊢ <;> simp_all, h6'⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, by split_ifs at h4 ⊢ <;> simp_all, h5⟩))

private lemma s1_b2ge2_cover {d p q t b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hb3 : 2 ≤ b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hc3 : 3 ≤ c3) (hc2 : 1 ≤ c2)
    (hd_a : p + q + t + 1 = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = b1 + 4) :
    (p ≠ 3 ∧ (2 ≤ b1 ∨ p % 2 = 0) ∧ (3 ≤ b3 ∨ (q ≠ 3 ∧ q ≠ 5)) ∧
      p % 2 + t % 2 + (q + 1) % 2 + (if b3 = 2 ∧ q % 2 = 1 then 2 else 0) ≤ c3 - 2 ∧
      (2 * p - 1) % 3 + (2 * t - 7) % 3 + (2 * q - 2) % 3 ≤ c2) ∨
    (3 ≤ p ∧ (2 ≤ b1 ∨ p % 2 = 1) ∧ (3 ≤ b3 ∨ q ≠ 4) ∧ t ≠ 5 ∧
      (p + 1) % 2 + t % 2 + q % 2 + (if b3 = 2 ∧ q % 2 = 0 then 2 else 0) ≤ c3 - 2 ∧
      (2 * p - 2) % 3 + (2 * t - 5) % 3 + (2 * q - 3) % 3 ≤ c2) ∨
    (3 ≤ p ∧ q ≠ 3 ∧ (2 ≤ b1 ∨ q % 2 = 0) ∧ (3 ≤ b3 ∨ p ≠ 4) ∧
      p % 2 + (t + 1) % 2 + q % 2 + (if b3 = 2 ∧ p % 2 = 0 then 2 else 0) ≤ c3 - 2 ∧
      (2 * p - 3) % 3 + (2 * t - 6) % 3 + (2 * q - 1) % 3 ≤ c2) ∨
    (p ≠ 3 ∧ (2 ≤ b1 ∨ p % 2 = 0) ∧ (3 ≤ b3 ∨ q ≠ 4) ∧
      p % 2 + (t + 1) % 2 + q % 2 + (if b3 = 2 ∧ q % 2 = 0 then 2 else 0) ≤ c3 - 2 ∧
      (2 * p - 1) % 3 + (2 * t - 6) % 3 + (2 * q - 3) % 3 ≤ c2) := by
  have ht4 : 4 ≤ t := by omega
  have hFL_auto : 5 ≤ c3 →
      p % 2 + t % 2 + (q + 1) % 2 + (if b3 = 2 ∧ q % 2 = 1 then 2 else 0) ≤ c3 - 2 ∧
      (p + 1) % 2 + t % 2 + q % 2 + (if b3 = 2 ∧ q % 2 = 0 then 2 else 0) ≤ c3 - 2 ∧
      p % 2 + (t + 1) % 2 + q % 2 + (if b3 = 2 ∧ p % 2 = 0 then 2 else 0) ≤ c3 - 2 ∧
      p % 2 + (t + 1) % 2 + q % 2 + (if b3 = 2 ∧ q % 2 = 0 then 2 else 0) ≤ c3 - 2 := by
    intro hc5
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (split_ifs <;> omega)
  have hFR_auto : 4 ≤ c2 →
      (2 * p - 1) % 3 + (2 * t - 7) % 3 + (2 * q - 2) % 3 ≤ c2 ∧
      (2 * p - 2) % 3 + (2 * t - 5) % 3 + (2 * q - 3) % 3 ≤ c2 ∧
      (2 * p - 3) % 3 + (2 * t - 6) % 3 + (2 * q - 1) % 3 ≤ c2 ∧
      (2 * p - 1) % 3 + (2 * t - 6) % 3 + (2 * q - 3) % 3 ≤ c2 := by
    intro hc4
    exact ⟨by omega, by omega, by omega, by omega⟩
  by_cases hc5 : 5 ≤ c3
  · by_cases hc4 : 4 ≤ c2
    · have hb1_2 : 2 ≤ b1 := by omega
      have ht6 : 6 ≤ t := by omega
      have hfl := hFL_auto hc5; have hfr := hFR_auto hc4
      by_cases hp2' : p = 2
      · by_cases hq4 : q = 4
        · exact Or.inl ⟨by clear * - hp2'; omega, Or.inl hb1_2, Or.inr ⟨by clear * - hq4; omega, by clear * - hq4; omega⟩, hfl.1, hfr.1⟩
        · exact Or.inr (Or.inr (Or.inr ⟨by clear * - hp2'; omega, Or.inl hb1_2, Or.inr hq4, hfl.2.2.2, hfr.2.2.2⟩))
      · by_cases hq4 : q = 4
        · by_cases hp3' : p = 3
          · exact Or.inr (Or.inr (Or.inl ⟨by clear * - hp3'; omega, by clear * - hq4; omega, Or.inl hb1_2, Or.inr (by clear * - hp3'; omega), hfl.2.2.1, hfr.2.2.1⟩))
          · exact Or.inl ⟨hp3', Or.inl hb1_2, Or.inr ⟨by clear * - hq4; omega, by clear * - hq4; omega⟩, hfl.1, hfr.1⟩
        · exact Or.inr (Or.inl ⟨by clear * - hp2 hp2'; omega, Or.inl hb1_2, Or.inr hq4, by clear * - ht6; omega, hfl.2.1, hfr.2.1⟩)
    · exact s1_cover_hi_c3 hp2 hpq hqt hq3 hb3 hc5 hc2 (by omega) hd_a hd_c hbc3 (hFL_auto hc5)
  · by_cases hc4 : 4 ≤ c2
    · exact s1_cover_hi_c2 hp2 hpq hqt hq3 hb3 hc3 (by omega) hc4 hd_a hd_c hbc3 (hFR_auto hc4)
    · exact s1_cover_small hp2 hpq hqt hq3 hb3 hb2 hb1 hc3 (by omega) hc2 (by omega) hd_a hd_b hd_c hbc3

/-- Complete `s = 1, b2 ≥ 2` solver (all `2 ≤ b3`, `2 ≤ c3`, `1 ≤ b1`, `1 ≤ c2`). -/
private lemma realizable_h1_s1_b2_ge2 {d p q t b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hb3 : 2 ≤ b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hc3 : 2 ≤ c3) (hc2 : 1 ≤ c2)
    (hd_a : p + q + t + 1 = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = b1 + 4) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hc3_2 : c3 = 2
  · subst hc3_2
    have hb3_eq : b3 = b1 + 2 := by omega
    subst hb3_eq
    exact realizable_h1_s1_c3_2_b2_ge2 hp2 hpq hqt hq3 hb1 hb2 hd_a hd_b (by omega)
  · have hc3_ge3 : 3 ≤ c3 := by omega
    rcases s1_b2ge2_cover hp2 hpq hqt hq3 hb3 hb2 hb1 hc3_ge3 hc2 hd_a hd_b hd_c hbc3 with
      ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact s1_b2ge2_w1_sound hp2 hpq hqt hq3 hb3 hb2 hb1 hc3_ge3 hc2 hd_a hd_b hd_c hbc3 h1 h2 h3 h4 h5
    · exact s1_b2ge2_w2_sound h1 hpq hqt hb3 hb2 hb1 hc3_ge3 hc2 hd_a hd_b hd_c hbc3 h2 h3 h4 h5 h6
    · exact s1_b2ge2_w3_sound h1 hpq hqt hb3 hb2 hb1 hc3_ge3 hc2 hd_a hd_b hd_c hbc3 h2 h3 h4 h5 h6
    · exact s1_b2ge2_w4_sound hp2 hpq hqt hq3 hb3 hb2 hb1 hc3_ge3 hc2 hd_a hd_b hd_c hbc3 h1 h2 h3 h4 h5

-- =====================================================================
-- Generic Water-Fill Target & Crossover Lemmas for `s ≥ 2, b2 ≥ 2`
-- =====================================================================

private def v0 (N A E B3 : ℤ) : ℕ :=
  (min ((N + 3 * A + 2 * E) / 5) ((A + E + B3) / 2)).toNat

private def u0 (N A E B1 : ℤ) : ℕ :=
  ((N + 2 * A + 3 * E - 3 * B1) / 5).toNat

private def uHi (N A E B1 : ℤ) : ℕ :=
  let u := u0 N A E B1
  if min (N + (u : ℤ) - E) ((N + (u : ℤ) - E + B1) / 2) < (2 * N + A - (u : ℤ)) / 3
  then u + 1 else u

/-- Single-bin `L` bound for `s ≤ v0`: pure `L1` (`max(L2, L3) ≤ L1`). -/
private lemma binL_le_L1_of_le_v0 {N A E mn B3 : ℤ} {s : ℕ}
    (hB3 : 1 ≤ B3) (hN : 1 ≤ N)
    (htype : (A = 1 ∧ E = 0 ∧ mn = 1) ∨ (A = 0 ∧ E = 1 ∧ mn = 0) ∨ (A = 0 ∧ E = 0 ∧ mn = 0) ∨
      (A = 1 ∧ E = -1 ∧ mn = 1) ∨ (A = -1 ∧ E = 1 ∧ mn = 0))
    (hs : s ≤ v0 N A E B3) :
    binL N A E mn B3 s = (N + A - s + 1) / 2 := by
  have hvs : (s : ℤ) ≤ (N + 3 * A + 2 * E) / 5 ∧ (s : ℤ) ≤ (A + E + B3) / 2 := by
    by_cases hs0 : s = 0
    · subst hs0
      rcases htype with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        exact ⟨by omega, by omega⟩
    · dsimp only [v0] at hs
      have h1 : (s : ℤ) ≤ min ((N + 3 * A + 2 * E) / 5) ((A + E + B3) / 2) := by omega
      exact ⟨le_trans h1 (min_le_left _ _), le_trans h1 (min_le_right _ _)⟩
  have h1 : 5 * (s : ℤ) ≤ N + 3 * A + 2 * E := by clear * - hvs; omega
  have h2 : 2 * (s : ℤ) ≤ A + E + B3 := by clear * - hvs; omega
  have hm0 : mn ≤ (N + A - s + 1) / 2 := by
    rcases htype with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (clear * - hN h1; omega)
  have hm2 : (N + s - E + 2) / 3 ≤ (N + A - s + 1) / 2 := by
    rcases htype with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (clear * - hN h1; omega)
  have hm3 : (N + s - E - B3 + 1) / 2 ≤ (N + A - s + 1) / 2 := by
    clear * - h2; omega
  dsimp only [binL]
  rw [max_eq_right hm0, max_eq_left (max_le hm2 hm3)]

/-- Single-bin `R` bound for `uHi ≤ s`: pure `R1` (`binR = floor((2*N + A - s)/3)`). -/
private lemma binR_ge_uHi_eq_R1 {N A E mx B1 : ℤ} {s : ℕ}
    (_hB1 : 1 ≤ B1) (hN : 1 ≤ N)
    (htype : (A = 1 ∧ E = 0 ∧ mx = N) ∨ (A = 0 ∧ E = 1 ∧ mx = N - 1) ∨ (A = 0 ∧ E = 0 ∧ mx = N) ∨
      (A = 1 ∧ E = -1 ∧ mx = N) ∨ (A = -1 ∧ E = 1 ∧ mx = N - 1))
    (hN_e : E = 1 ∧ N = 1 → 1 ≤ s)
    (hs : uHi N A E B1 ≤ s) :
    binR N A E mx B1 s = (2 * N + A - s) / 3 := by
  have h1 : (2 * N + A - (s : ℤ)) / 3 ≤ mx := by
    rcases htype with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (try (have := hN_e); clear * - hN this; omega)
  have h23 : (2 * N + A - (s : ℤ)) / 3 ≤ N + (s : ℤ) - E ∧
      (2 * N + A - (s : ℤ)) / 3 ≤ (N + (s : ℤ) - E + B1) / 2 := by
    dsimp only [uHi] at hs
    set u := u0 N A E B1
    have hu_ge : (N + 2 * A + 3 * E - 3 * B1) / 5 ≤ (u : ℤ) := by dsimp only [u, u0]; omega
    split_ifs at hs with hlt
    · have hsu : (u : ℤ) + 1 ≤ (s : ℤ) := by omega
      have h5 : N + 2 * A + 3 * E - 3 * B1 ≤ 5 * (u : ℤ) + 4 := by clear * - hu_ge; omega
      exact ⟨by rcases htype with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          (clear * - _hB1 hN h5 hsu; omega),
        by clear * - _hB1 h5 hsu; omega⟩
    · have hle : (2 * N + A - (u : ℤ)) / 3 ≤ min (N + (u : ℤ) - E) ((N + (u : ℤ) - E + B1) / 2) := not_lt.mp hlt
      have hsu : (u : ℤ) ≤ (s : ℤ) := by omega
      have h2' : (2 * N + A - (u : ℤ)) / 3 ≤ N + (u : ℤ) - E := le_trans hle (min_le_left _ _)
      have h3' : (2 * N + A - (u : ℤ)) / 3 ≤ (N + (u : ℤ) - E + B1) / 2 := le_trans hle (min_le_right _ _)
      exact ⟨by clear * - h2' hsu; omega, by clear * - h3' hsu; omega⟩
  dsimp only [binR]
  rw [min_eq_right h1, min_eq_left (le_min h23.1 h23.2)]

private lemma le_binHi_of_valid {N A E mn mx B3 B1 : ℤ} {smax s : ℕ}
    (hraw : (s : ℤ) ≤ binHiRaw N A E mn mx B3 smax)
    (hval : binL N A E mn B3 s ≤ binR N A E mx B1 s) :
    s ≤ binHi N A E mn mx B3 B1 smax := by
  dsimp only [binHi]
  split_ifs with hh0
  · omega
  · by_contra hgt
    have heq : binHiRaw N A E mn mx B3 smax = (s : ℤ) := by omega
    exact hh0 ⟨by omega, heq ▸ hval⟩

private lemma binLo_le_v0 {N A E mn mx B3 B1 : ℤ}
    (hB3 : 1 ≤ B3) (hB1 : 1 ≤ B1) (hN : 1 ≤ N)
    (htype : (A = 1 ∧ E = 0 ∧ mn = 1 ∧ mx = N) ∨
      (A = 0 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1) ∨
      (A = 0 ∧ E = 0 ∧ mn = 0 ∧ mx = N) ∨
      (A = 1 ∧ E = -1 ∧ mn = 1 ∧ mx = N) ∨
      (A = -1 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1))
    (hmn_mx : mn ≤ mx)
    (hvalid : binLo N A E mn mx B3 B1 ≤ binHi N A E mn mx B3 B1 (N.toNat + B3.toNat + 5)) :
    binLo N A E mn mx B3 B1 ≤ v0 N A E B3 := by
  have hv := binLo_binHi_valid hB3 hB1 hN htype hmn_mx hvalid
  have h1 := hv.2.1
  dsimp only [binLo] at h1 ⊢
  split_ifs at h1 ⊢ with h0
  · exact Nat.zero_le _
  · by_contra hlt_nat
    have hlt : min ((N + 3 * A + 2 * E) / 5) ((A + E + B3) / 2) ≤ 0 := by dsimp only [v0] at hlt_nat; omega
    have hlt_lin : N + 3 * A + 2 * E ≤ 4 ∨ A + E + B3 ≤ 1 := by
      rcases min_le_iff.mp hlt with h | h
      · exact Or.inl (by clear * - h; omega)
      · exact Or.inr (by clear * - h; omega)
    have h0_l : binL N A E mn B3 0 = (N + A - 0 + 1) / 2 := by
      have htype3 : (A = 1 ∧ E = 0 ∧ mn = 1) ∨ (A = 0 ∧ E = 1 ∧ mn = 0) ∨ (A = 0 ∧ E = 0 ∧ mn = 0) ∨
          (A = 1 ∧ E = -1 ∧ mn = 1) ∨ (A = -1 ∧ E = 1 ∧ mn = 0) := by
        rcases htype with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp
      exact binL_le_L1_of_le_v0 (s := 0) hB3 hN htype3 (Nat.zero_le _)
    have h0_f : ¬ ((N + A - 0 + 1) / 2 ≤ binR N A E mx B1 0) := by rwa [← h0_l]
    simp only [binR, le_min_iff] at h0_f
    have h1_21 : (N + 1 - E + 2) / 3 ≤ (2 * N + A - 1) / 3 :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans h1 (le_trans (min_le_left _ _) (min_le_right _ _)))
    have h1_20 : (N + 1 - E + 2) / 3 ≤ mx :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans h1 (le_trans (min_le_left _ _) (min_le_left _ _)))
    have h1_01 : mn ≤ (2 * N + A - 1) / 3 :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans h1 (le_trans (min_le_left _ _) (min_le_right _ _)))
    simp only [not_and_or, not_le] at h0_f
    rcases htype with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rcases h0_f with (hc | hc) | (hc | hc)
      · clear * - hN hc; omega
      · have h2 : mx = 2 := by clear * - hN hc; omega
        clear * - hB3 hlt_lin h2; omega
      · clear * - hN hc; omega
      · clear * - hB3 hB1 hN hlt_lin hc; omega
    · have hN2 : 2 ≤ N := by clear * - hN h1_20; omega
      rcases h0_f with (hc | hc) | (hc | hc)
      · clear * - hN2 hc; omega
      · clear * - hN2 hc; omega
      · clear * - hN2 hc; omega
      · have hN_le2 : N ≤ 2 := by clear * - hB3 hlt_lin; omega
        clear * - hB1 hN2 hN_le2 hc; omega
    · rcases h0_f with (hc | hc) | (hc | hc)
      · clear * - hN hc; omega
      · clear * - hN h1_21 h1_20 hc; omega
      · clear * - hN hc; omega
      · clear * - hB3 hB1 hN hlt_lin h1_21 hc; omega
    · rcases h0_f with (hc | hc) | (hc | hc)
      · clear * - hN hc; omega
      · have h2 : mx = 2 := by clear * - hN hc; omega
        subst h2; clear * - h1_21; omega
      · clear * - hN hc; omega
      · clear * - hB3 hB1 hN hlt_lin hc; omega
    · have hN2 : 2 ≤ N := by clear * - hN h1_20; omega
      rcases h0_f with (hc | hc) | (hc | hc)
      · clear * - hN2 hc; omega
      · clear * - hN2 hc; omega
      · clear * - hN2 hc; omega
      · clear * - hB1 hN2 hc; omega

private lemma v0_le_binHi_unbounded {N A E mn mx B3 B1 : ℤ} {smax : ℕ}
    (hB3 : 1 ≤ B3) (hB1 : 1 ≤ B1) (hN : 1 ≤ N)
    (htype : (A = 1 ∧ E = 0 ∧ mn = 1 ∧ mx = N) ∨
      (A = 0 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1) ∨
      (A = 0 ∧ E = 0 ∧ mn = 0 ∧ mx = N) ∨
      (A = 1 ∧ E = -1 ∧ mn = 1 ∧ mx = N) ∨
      (A = -1 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1))
    (hmn_mx : mn ≤ mx)
    (hlo_hi : binLo N A E mn mx B3 B1 ≤ binHi N A E mn mx B3 B1 smax)
    (hv_le_s : v0 N A E B3 ≤ smax) :
    v0 N A E B3 ≤ binHi N A E mn mx B3 B1 smax := by
  have _ := hlo_hi
  by_cases hv0 : v0 N A E B3 = 0
  · rw [hv0]; exact Nat.zero_le _
  · set v := v0 N A E B3
    have hv_pos : 1 ≤ (v : ℤ) := by omega
    have hv_ub : (v : ℤ) ≤ (N + 3 * A + 2 * E) / 5 ∧ (v : ℤ) ≤ (A + E + B3) / 2 := by
      have h1 : (v : ℤ) ≤ min ((N + 3 * A + 2 * E) / 5) ((A + E + B3) / 2) := by dsimp only [v, v0] at hv0 ⊢; omega
      exact ⟨le_trans h1 (min_le_left _ _), le_trans h1 (min_le_right _ _)⟩
    have h5 : 5 * (v : ℤ) ≤ N + 3 * A + 2 * E := by clear * - hv_ub; omega
    have h2 : 2 * (v : ℤ) ≤ A + E + B3 := by clear * - hv_ub; omega
    have hraw : (v : ℤ) ≤ binHiRaw N A E mn mx B3 smax := by
      dsimp only [binHiRaw]
      refine le_min (by omega) (le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_))))
      all_goals
        rcases htype with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        (clear * - hB3 hN hmn_mx hv_pos h5 h2; omega)
    have hval : binL N A E mn B3 v ≤ binR N A E mx B1 v := by
      have htype3 : (A = 1 ∧ E = 0 ∧ mn = 1) ∨ (A = 0 ∧ E = 1 ∧ mn = 0) ∨ (A = 0 ∧ E = 0 ∧ mn = 0) ∨
          (A = 1 ∧ E = -1 ∧ mn = 1) ∨ (A = -1 ∧ E = 1 ∧ mn = 0) := by
        rcases htype with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp
      rw [binL_le_L1_of_le_v0 hB3 hN htype3 (le_refl v)]
      simp only [binR, le_min_iff]
      rcases htype with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      exact ⟨⟨by clear * - hN hmn_mx hv_pos h5; omega, by clear * - hN hv_pos h5; omega⟩,
        ⟨by clear * - hN hv_pos h5; omega, by clear * - hB1 hN hv_pos h5; omega⟩⟩
    exact le_binHi_of_valid hraw hval

private lemma uHi_le_binHi_unbounded {N A E mn mx B3 B1 : ℤ} {smax : ℕ}
    (hB3 : 1 ≤ B3) (hB1 : 1 ≤ B1) (hN : 1 ≤ N)
    (htype : (A = 1 ∧ E = 0 ∧ mn = 1 ∧ mx = N) ∨
      (A = 0 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1) ∨
      (A = 0 ∧ E = 0 ∧ mn = 0 ∧ mx = N) ∨
      (A = 1 ∧ E = -1 ∧ mn = 1 ∧ mx = N) ∨
      (A = -1 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1))
    (hmn_mx : mn ≤ mx)
    (hlo_hi : binLo N A E mn mx B3 B1 ≤ binHi N A E mn mx B3 B1 smax)
    (hu_le_s : uHi N A E B1 ≤ smax) :
    uHi N A E B1 ≤ binHi N A E mn mx B3 B1 smax := by
  have _ := hlo_hi
  by_cases hu0 : uHi N A E B1 = 0
  · rw [hu0]; exact Nat.zero_le _
  · set uh := uHi N A E B1
    have huh_pos : 1 ≤ (uh : ℤ) := by omega
    have hstep : min (N + ((uh - 1 : ℕ) : ℤ) - E) ((N + ((uh - 1 : ℕ) : ℤ) - E + B1) / 2) <
        (2 * N + A - ((uh - 1 : ℕ) : ℤ)) / 3 := by
      dsimp only [uh, uHi] at hu0 ⊢
      set u := u0 N A E B1
      split_ifs at hu0 ⊢ with hlt
      · simpa only [Nat.add_sub_cancel] using hlt
      · have hu_pos : 1 ≤ u := by omega
        have hu_le : 5 * (u : ℤ) ≤ N + 2 * A + 3 * E - 3 * B1 := by dsimp only [u, u0] at hu_pos ⊢; omega
        have hlt3 : ((N + ((u - 1 : ℕ) : ℤ) - E + B1) / 2) < (2 * N + A - ((u - 1 : ℕ) : ℤ)) / 3 := by
          clear * - hB1 hu_pos hu_le; omega
        exact lt_of_le_of_lt (min_le_right _ _) hlt3
    have hlt_b : (N + (uh : ℤ) - 1 - E) < (2 * N + A - (uh : ℤ) + 1) / 3 ∨
        (N + (uh : ℤ) - 1 - E + B1) / 2 < (2 * N + A - (uh : ℤ) + 1) / 3 := by
      have hcast : ((uh - 1 : ℕ) : ℤ) = (uh : ℤ) - 1 := by omega
      rw [hcast] at hstep
      rcases min_choice (N + ((uh : ℤ) - 1) - E) ((N + ((uh : ℤ) - 1) - E + B1) / 2) with h | h
      · rw [h] at hstep; exact Or.inl (by clear * - hstep; omega)
      · rw [h] at hstep; exact Or.inr (by clear * - hstep; omega)
    have h5u : 5 * (uh : ℤ) ≤ N + 2 * A + 3 * E - 3 * B1 + 2 := by
      rcases hlt_b with h | h
      · exfalso
        rcases htype with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> (clear * - hN huh_pos h; omega)
      · clear * - h; omega
    have hN_ge2_of_E1 : E = 1 → 2 ≤ N := by
      rintro rfl
      by_contra hlt
      have hN1 : N = 1 := by omega
      subst hN1
      have hmn0 : mn = 0 ∧ mx = 0 := by
        rcases htype with ⟨_, h, _, _⟩ | ⟨_, _, h1, h2⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, h1, h2⟩ <;> omega
      have hlo1 : binLo 1 A 1 mn mx B3 B1 = 1 := by
        dsimp only [binLo]; rw [if_neg]; intro h0
        have hm1 : (1 + A - 0 + 1) / 2 ≤ mx :=
          le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
            (le_trans h0 (le_trans (min_le_left _ _) (min_le_left _ _)))
        have hm2 : (1 + 0 - 1 + 2) / 3 ≤ mx :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
            (le_trans h0 (le_trans (min_le_left _ _) (min_le_left _ _)))
        rcases htype with ⟨_, h, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨rfl, _, _, _⟩ <;> omega
      have hhi0 : binHi 1 A 1 mn mx B3 B1 smax = 0 := by
        have hraw0 : binHiRaw 1 A 1 mn mx B3 smax ≤ 3 * mx + 1 - 1 :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        dsimp only [binHi]; split_ifs <;> omega
      omega
    have hraw : (uh : ℤ) ≤ binHiRaw N A E mn mx B3 smax := by
      dsimp only [binHiRaw]
      refine le_min (by omega) (le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_))))
      all_goals
        rcases htype with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · clear * - hB3 hB1 hN hmn_mx huh_pos h5u; omega
        · have hN2 := hN_ge2_of_E1 rfl; clear * - hB3 hB1 hN2 hmn_mx huh_pos h5u; omega
        · clear * - hB3 hB1 hN hmn_mx huh_pos h5u; omega
        · clear * - hB3 hB1 hN hmn_mx huh_pos h5u; omega
        · have hN2 := hN_ge2_of_E1 rfl; clear * - hB3 hB1 hN2 hmn_mx huh_pos h5u; omega
    have hval : binL N A E mn B3 uh ≤ binR N A E mx B1 uh := by
      have htype3 : (A = 1 ∧ E = 0 ∧ mx = N) ∨ (A = 0 ∧ E = 1 ∧ mx = N - 1) ∨ (A = 0 ∧ E = 0 ∧ mx = N) ∨
          (A = 1 ∧ E = -1 ∧ mx = N) ∨ (A = -1 ∧ E = 1 ∧ mx = N - 1) := by
        rcases htype with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp
      rw [binR_ge_uHi_eq_R1 hB1 hN htype3 (fun _ => by omega) (le_refl uh)]
      simp only [binL, max_le_iff]
      rcases htype with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨⟨by clear * - hB1 hN hmn_mx huh_pos h5u; omega, by clear * - hB1 hN huh_pos h5u; omega⟩,
          ⟨by clear * - hB1 hN huh_pos h5u; omega, by clear * - hB3 hB1 hN huh_pos h5u; omega⟩⟩
      · have hN2 := hN_ge2_of_E1 rfl
        exact ⟨⟨by clear * - hB1 hN2 hmn_mx huh_pos h5u; omega, by clear * - hB1 hN2 huh_pos h5u; omega⟩,
          ⟨by clear * - hB1 hN2 huh_pos h5u; omega, by clear * - hB3 hB1 hN2 huh_pos h5u; omega⟩⟩
      · exact ⟨⟨by clear * - hB1 hN hmn_mx huh_pos h5u; omega, by clear * - hB1 hN huh_pos h5u; omega⟩,
          ⟨by clear * - hB1 hN huh_pos h5u; omega, by clear * - hB3 hB1 hN huh_pos h5u; omega⟩⟩
      · exact ⟨⟨by clear * - hB1 hN hmn_mx huh_pos h5u; omega, by clear * - hB1 hN huh_pos h5u; omega⟩,
          ⟨by clear * - hB1 hN huh_pos h5u; omega, by clear * - hB3 hB1 hN huh_pos h5u; omega⟩⟩
      · have hN2 := hN_ge2_of_E1 rfl
        exact ⟨⟨by clear * - hB1 hN2 hmn_mx huh_pos h5u; omega, by clear * - hB1 hN2 huh_pos h5u; omega⟩,
          ⟨by clear * - hB1 hN2 huh_pos h5u; omega, by clear * - hB3 hB1 hN2 huh_pos h5u; omega⟩⟩
    exact le_binHi_of_valid hraw hval

/-- Single-bin `R` lower bound for `s < uHi` (`R3` active). -/
private lemma binR_lt_uHi_bound {N A E mx B1 : ℤ} {s : ℕ}
    (hB1 : 1 ≤ B1) (hN : 1 ≤ N)
    (htype : (A = 1 ∧ E = 0 ∧ mx = N) ∨ (A = 0 ∧ E = 1 ∧ mx = N - 1) ∨ (A = 0 ∧ E = 0 ∧ mx = N) ∨
      (A = 1 ∧ E = -1 ∧ mx = N) ∨ (A = -1 ∧ E = 1 ∧ mx = N - 1))
    (hN_e : E = 1 ∧ N = 1 → 1 ≤ s)
    (hs : s < uHi N A E B1) :
    (N + s - E) + B1 - 1 ≤ 2 * binR N A E mx B1 s := by
  have hlt_s : min (N + (s : ℤ) - E) ((N + (s : ℤ) - E + B1) / 2) < (2 * N + A - (s : ℤ)) / 3 := by
    dsimp only [uHi] at hs
    set u := u0 N A E B1
    split_ifs at hs with hlt
    · have hsu : (s : ℤ) ≤ (u : ℤ) := by omega
      rcases min_choice (N + (u : ℤ) - E) ((N + (u : ℤ) - E + B1) / 2) with h | h <;> rw [h] at hlt
      · exact lt_of_le_of_lt (min_le_left _ _) (by clear * - hlt hsu; omega)
      · exact lt_of_le_of_lt (min_le_right _ _) (by clear * - hlt hsu; omega)
    · have hsu : (s : ℤ) + 1 ≤ (u : ℤ) := by omega
      have hu_le : 5 * (u : ℤ) ≤ N + 2 * A + 3 * E - 3 * B1 := by dsimp only [u, u0] at hsu ⊢; omega
      exact lt_of_le_of_lt (min_le_right _ _) (by clear * - hB1 hsu hu_le; omega)
  have hW_ge : (2 * N + A - (s : ℤ)) / 3 ≤ N + (s : ℤ) - E := by
    rcases htype with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (clear * - hN; omega)
  have hlt_r3 : (N + (s : ℤ) - E + B1) / 2 < (2 * N + A - (s : ℤ)) / 3 := by
    rcases min_choice (N + (s : ℤ) - E) ((N + (s : ℤ) - E + B1) / 2) with h | h
    · rw [h] at hlt_s; omega
    · rw [h] at hlt_s; exact hlt_s
  have h1 : (N + (s : ℤ) - E) + B1 - 1 ≤ 2 * mx := by
    rcases htype with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (try (have := hN_e); clear * - hB1 hN hlt_r3 this; omega)
  have h2 : (N + (s : ℤ) - E) + B1 - 1 ≤ 2 * ((2 * N + A - (s : ℤ)) / 3) := by
    clear * - hlt_r3; omega
  have h3 : (N + (s : ℤ) - E) + B1 - 1 ≤ 2 * (N + (s : ℤ) - E) := by
    rcases htype with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (try (have := hN_e); clear * - hB1 hN hlt_r3 this; omega)
  have h4 : (N + (s : ℤ) - E) + B1 - 1 ≤ 2 * ((N + (s : ℤ) - E + B1) / 2) := by omega
  dsimp only [binR]
  rcases min_choice (min mx ((2 * N + A - (s : ℤ)) / 3)) (min (N + (s : ℤ) - E) ((N + (s : ℤ) - E + B1) / 2)) with h | h <;>
    rw [h]
  · rcases min_choice mx ((2 * N + A - (s : ℤ)) / 3) with h' | h' <;> rw [h']; exact h1; exact h2
  · rcases min_choice (N + (s : ℤ) - E) ((N + (s : ℤ) - E + B1) / 2) with h' | h' <;> rw [h']; exact h3; exact h4

private lemma binR_eq_uHi_bound {N A E mx B1 : ℤ} {s : ℕ}
    (hB1 : 1 ≤ B1) (hN : 1 ≤ N)
    (htype : (A = 1 ∧ E = 0 ∧ mx = N) ∨ (A = 0 ∧ E = 1 ∧ mx = N - 1) ∨ (A = 0 ∧ E = 0 ∧ mx = N) ∨
      (A = 1 ∧ E = -1 ∧ mx = N) ∨ (A = -1 ∧ E = 1 ∧ mx = N - 1))
    (hN_e : E = 1 ∧ N = 1 → 1 ≤ s)
    (hN00 : A = 0 ∧ E = 0 → 2 ≤ N) (hN1m : A = 1 ∧ E = -1 → N ≠ 2)
    (hs : s ≤ max (binLo N A E (if A = 1 then 1 else 0) mx 1 B1) (uHi N A E B1))
    (hge : uHi N A E B1 ≤ s) :
    (N + s - E) - (if B1 = 1 ∨ (s = 1 ∧ uHi N A E B1 = 0) then 1 else 0) ≤ 2 * binR N A E mx B1 s := by
  have hR1 := binR_ge_uHi_eq_R1 hB1 hN htype hN_e hge
  rw [hR1]
  have hlo1 : binLo N A E (if A = 1 then 1 else 0) mx 1 B1 ≤ 1 := by dsimp only [binLo]; split_ifs <;> omega
  have hs1 : s = 0 ∨ (s = 1 ∧ uHi N A E B1 = 0) ∨ (1 ≤ uHi N A E B1 ∧ s = uHi N A E B1) := by omega
  rcases hs1 with rfl | ⟨rfl, hu0⟩ | ⟨hu1, rfl⟩
  · rcases htype with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (try (have := hN_e); try (have := hN00); try (have := hN1m); split_ifs <;> omega)
  · have hlo_eq1 : binLo N A E (if A = 1 then 1 else 0) mx 1 B1 = 1 := by omega
    have h0_fail : ¬ (binL N A E (if A = 1 then 1 else 0) 1 0 ≤ binR N A E mx B1 0) := by
      dsimp only [binLo] at hlo_eq1; by_contra hc; simp [hc] at hlo_eq1
    have hcond : B1 = 1 ∨ (1 = 1 ∧ uHi N A E B1 = 0) := Or.inr ⟨rfl, hu0⟩
    rw [if_pos hcond]
    rcases htype with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hne1 : mx ≠ 1 := by
        rintro rfl; apply h0_fail; simp only [binL, binR, max_le_iff, le_min_iff]; norm_num; omega
      clear * - hN hne1; omega
    · clear * - hN; omega
    · have h2 := hN00 ⟨rfl, rfl⟩
      have hne3 : mx ≠ 3 := by
        rintro rfl; apply h0_fail; simp only [binL, binR, max_le_iff, le_min_iff]; norm_num; omega
      clear * - h2 hne3; omega
    · have hne2 := hN1m ⟨rfl, rfl⟩
      have hne1 : mx ≠ 1 := by
        rintro rfl; apply h0_fail; simp only [binL, binR, max_le_iff, le_min_iff]; norm_num; omega
      have hne4 : mx ≠ 4 := by
        rintro rfl; apply h0_fail; simp only [binL, binR, max_le_iff, le_min_iff]; norm_num; omega
      clear * - hN hne1 hne2 hne4; omega
    · have hne2 : N ≠ 2 := by
        rintro rfl; apply h0_fail; simp only [binL, binR, max_le_iff, le_min_iff]; norm_num; omega
      clear * - hN hne2; omega
  · set uh := uHi N A E B1
    have hstep : min (N + ((uh - 1 : ℕ) : ℤ) - E) ((N + ((uh - 1 : ℕ) : ℤ) - E + B1) / 2) <
        (2 * N + A - ((uh - 1 : ℕ) : ℤ)) / 3 := by
      dsimp only [uh, uHi] at hu1 ⊢
      set u := u0 N A E B1
      split_ifs at hu1 ⊢ with hlt
      · simpa only [Nat.add_sub_cancel] using hlt
      · have hu_pos : 1 ≤ u := by omega
        have hu_le : 5 * (u : ℤ) ≤ N + 2 * A + 3 * E - 3 * B1 := by dsimp only [u, u0] at hu_pos ⊢; omega
        exact lt_of_le_of_lt (min_le_right _ _) (by clear * - hB1 hu_pos hu_le; omega)
    have hcast : ((uh - 1 : ℕ) : ℤ) = (uh : ℤ) - 1 := by omega
    rw [hcast] at hstep
    have hlt_r3 : (N + ((uh : ℤ) - 1) - E + B1) / 2 < (2 * N + A - ((uh : ℤ) - 1)) / 3 := by
      rcases min_choice (N + ((uh : ℤ) - 1) - E) ((N + ((uh : ℤ) - 1) - E + B1) / 2) with h | h
      · rw [h] at hstep
        exfalso
        rcases htype with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          (clear * - hN hu1 hstep; omega)
      · rw [h] at hstep; exact hstep
    by_cases hB1_1 : B1 = 1
    · rw [if_pos (Or.inl hB1_1)]; clear * - hB1_1 hu1 hlt_r3; omega
    · split_ifs
      · clear * - hB1 hu1 hlt_r3; omega
      · clear * - hB1 hB1_1 hu1 hlt_r3; omega



-- =====================================================================
-- Section 4A: Complete `s = 2, b2 ≥ 2` (`realizable_h1_s2_b2_ge2`)
-- =====================================================================

private def s2Gap (N A E s : ℤ) : ℤ :=
  if s = 0 then 0
  else if A = 1 ∧ E = 0 then if N = 2 ∨ N = 4 then 1 else 0
  else if A = 0 ∧ E = 1 then if N = 3 then 1 else 0
  else if A = 0 ∧ E = 0 then if N = 2 ∨ N = 4 ∨ N = 6 then 1 else 0
  else if A = -1 ∧ E = 1 then if N = 3 ∨ N = 5 then 1 else 0
  else if A = 1 ∧ E = -1 then if N = 4 then 2 else if N = 3 ∨ N = 5 ∨ N = 7 then 1 else 0
  else 0

private lemma s2Gap_nonneg (N A E s : ℤ) : 0 ≤ s2Gap N A E s := by
  dsimp only [s2Gap]; split_ifs <;> omega

private lemma binR_s2_split {N A E mx B1 s : ℤ} (_hB1 : 1 ≤ B1) (hN : 1 ≤ N)
    (hs : s = 0 ∨ s = 1)
    (hmx : mx = N - (if E = 1 then 1 else 0))
    (hAE : (A = 1 ∧ E = 0) ∨ (A = 0 ∧ E = 1) ∨ (A = 0 ∧ E = 0) ∨ (A = 1 ∧ E = -1) ∨ (A = -1 ∧ E = 1))
    (hs0_N : s = 0 → (A = 0 ∧ E = 0 → 2 ≤ N) ∧ (A = 1 ∧ E = -1 → N ≠ 2) ∧ (A = 0 ∧ E = 1 → 2 ≤ N))
    (hs1_N : s = 1 → 2 ≤ N ∧ (A = 0 ∧ E = 0 → N ≠ 3) ∧ ((A = -1 ∧ E = 1) ∨ (A = 1 ∧ E = -1) → 3 ≤ N)) :
    (binR N A E mx B1 s = (2 * N + A - s) / 3 ∨
     (N + s - E) + B1 - 1 ≤ 2 * binR N A E mx B1 s) ∧
    (N + s - E) - s2Gap N A E s ≤ 2 * ((2 * N + A - s) / 3) := by
  dsimp only [binR, s2Gap]
  rcases hAE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hs with rfl | rfl
  · simp [hmx]; omega
  · have h1 := (hs1_N rfl).1; simp [hmx]; split_ifs <;> omega
  · have h0 := (hs0_N rfl).2.2 ⟨rfl, rfl⟩; simp [hmx]; omega
  · have h1 := (hs1_N rfl).1; simp [hmx]; split_ifs <;> omega
  · have h0 := (hs0_N rfl).1 ⟨rfl, rfl⟩; simp [hmx]; omega
  · have h1 := (hs1_N rfl).1; have hne3 := (hs1_N rfl).2.1 ⟨rfl, rfl⟩; simp [hmx]; split_ifs <;> omega
  · have h0 := (hs0_N rfl).2.1 ⟨rfl, rfl⟩; simp [hmx]; omega
  · have h3 := (hs1_N rfl).2.2 (Or.inr ⟨rfl, rfl⟩); simp [hmx]; split_ifs <;> omega
  · simp [hmx]; omega
  · have h3 := (hs1_N rfl).2.2 (Or.inl ⟨rfl, rfl⟩); simp [hmx]; split_ifs <;> omega

private lemma s2_FR_ge_of_R1 {N1 A1 E1 M1 N2 A2 E2 M2 N3 A3 E3 M3 B3 B1 nB C2 : ℤ}
    {s1 s2 s3 : ℤ}
    (hB3 : 1 ≤ B3) (hB1 : 1 ≤ B1) (hs1 : s1 = 0 ∨ s1 = 1) (hs2 : s2 = 0 ∨ s2 = 1) (hs3 : s3 = 0 ∨ s3 = 1)
    (hN1 : 1 ≤ N1) (hN2 : 1 ≤ N2) (hN3 : 1 ≤ N3)
    (hM1 : M1 = N1 - (if E1 = 1 then 1 else 0))
    (hM2 : M2 = N2 - (if E2 = 1 then 1 else 0))
    (hM3 : M3 = N3 - (if E3 = 1 then 1 else 0))
    (hAE1 : (A1 = 1 ∧ E1 = 0) ∨ (A1 = 0 ∧ E1 = 1) ∨ (A1 = 0 ∧ E1 = 0) ∨ (A1 = 1 ∧ E1 = -1) ∨ (A1 = -1 ∧ E1 = 1))
    (hAE2 : (A2 = 1 ∧ E2 = 0) ∨ (A2 = 0 ∧ E2 = 1) ∨ (A2 = 0 ∧ E2 = 0) ∨ (A2 = 1 ∧ E2 = -1) ∨ (A2 = -1 ∧ E2 = 1))
    (hAE3 : (A3 = 1 ∧ E3 = 0) ∨ (A3 = 0 ∧ E3 = 1) ∨ (A3 = 0 ∧ E3 = 0) ∨ (A3 = 1 ∧ E3 = -1) ∨ (A3 = -1 ∧ E3 = 1))
    (h01 : s1 = 0 → (A1 = 0 ∧ E1 = 0 → 2 ≤ N1) ∧ (A1 = 1 ∧ E1 = -1 → N1 ≠ 2) ∧ (A1 = 0 ∧ E1 = 1 → 2 ≤ N1))
    (h02 : s2 = 0 → (A2 = 0 ∧ E2 = 0 → 2 ≤ N2) ∧ (A2 = 1 ∧ E2 = -1 → N2 ≠ 2) ∧ (A2 = 0 ∧ E2 = 1 → 2 ≤ N2))
    (h03 : s3 = 0 → (A3 = 0 ∧ E3 = 0 → 2 ≤ N3) ∧ (A3 = 1 ∧ E3 = -1 → N3 ≠ 2) ∧ (A3 = 0 ∧ E3 = 1 → 2 ≤ N3))
    (h11 : s1 = 1 → 2 ≤ N1 ∧ (A1 = 0 ∧ E1 = 0 → N1 ≠ 3) ∧ ((A1 = -1 ∧ E1 = 1) ∨ (A1 = 1 ∧ E1 = -1) → 3 ≤ N1))
    (h12 : s2 = 1 → 2 ≤ N2 ∧ (A2 = 0 ∧ E2 = 0 → N2 ≠ 3) ∧ ((A2 = -1 ∧ E2 = 1) ∨ (A2 = 1 ∧ E2 = -1) → 3 ≤ N2))
    (h13 : s3 = 1 → 2 ≤ N3 ∧ (A3 = 0 ∧ E3 = 0 → N3 ≠ 3) ∧ ((A3 = -1 ∧ E3 = 1) ∨ (A3 = 1 ∧ E3 = -1) → 3 ≤ N3))
    (hpen_sum : s2Gap N1 A1 E1 s1 + s2Gap N2 A2 E2 s2 + s2Gap N3 A3 E3 s3 ≤ B3)
    (hW_sum : (N1 + s1 - E1) + (N2 + s2 - E2) + (N3 + s3 - E3) = 2 * nB + B3 - B1)
    (hR1_sum : (2 * N1 + A1 - s1) + (2 * N2 + A2 - s2) + (2 * N3 + A3 - s3) = 3 * nB + C2)
    (hmod3 : (2 * N1 + A1 - s1) % 3 + (2 * N2 + A2 - s2) % 3 + (2 * N3 + A3 - s3) % 3 ≤ C2) :
    nB ≤ binR N1 A1 E1 M1 B1 s1 + binR N2 A2 E2 M2 B1 s2 + binR N3 A3 E3 M3 B1 s3 := by
  rcases binR_s2_split hB1 hN1 hs1 hM1 hAE1 h01 h11 with ⟨h1', hW1⟩
  rcases binR_s2_split hB1 hN2 hs2 hM2 hAE2 h02 h12 with ⟨h2', hW2⟩
  rcases binR_s2_split hB1 hN3 hs3 hM3 hAE3 h03 h13 with ⟨h3', hW3⟩
  have hg1 := s2Gap_nonneg N1 A1 E1 s1
  have hg2 := s2Gap_nonneg N2 A2 E2 s2
  have hg3 := s2Gap_nonneg N3 A3 E3 s3
  rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2' <;> rcases h3' with h3' | h3'
  · rw [h1', h2', h3']; clear * - hR1_sum hmod3; omega
  · rw [h1', h2']; clear * - hW1 hW2 h3' hW_sum hpen_sum hg1 hg2 hg3 hB3; omega
  · rw [h1', h3']; clear * - hW1 hW3 h2' hW_sum hpen_sum hg1 hg2 hg3 hB3; omega
  · rw [h1']; clear * - hW1 h2' h3' hW_sum hpen_sum hg1 hg2 hg3 hB3 hB1; omega
  · rw [h2', h3']; clear * - hW2 hW3 h1' hW_sum hpen_sum hg1 hg2 hg3 hB3; omega
  · rw [h2']; clear * - hW2 h1' h3' hW_sum hpen_sum hg1 hg2 hg3 hB3 hB1; omega
  · rw [h3']; clear * - hW3 h1' h2' hW_sum hpen_sum hg1 hg2 hg3 hB3 hB1; omega
  · clear * - h1' h2' h3' hW_sum hB3 hB1; omega

private lemma binL_s2_mid_upper {N A E mn B3 : ℤ} (hB3 : 1 ≤ B3)
    (hAE : (A = 0 ∧ E = 0 ∧ mn = 0 ∧ 2 ≤ N ∧ N ≠ 3) ∨
      (A = 1 ∧ E = -1 ∧ mn = 1 ∧ 3 ≤ N) ∨
      (A = -1 ∧ E = 1 ∧ mn = 0 ∧ 3 ≤ N)) :
    2 * binL N A E mn B3 1 ≤ (N + A - 1) + (N + A - 1) % 2 +
      (if (A = 0 ∧ E = 0 ∧ B3 = 1 ∧ N % 2 = 1) ∨
          (A = 1 ∧ E = -1 ∧ B3 = 1 ∧ N % 2 = 0) ∨
          (A = -1 ∧ E = 1 ∧ (N = 4 ∨ (B3 = 1 ∧ N % 2 = 0)))
       then 2 else 0) := by
  dsimp only [binL]
  rcases hAE with ⟨rfl, rfl, rfl, hN2, hN3⟩ | ⟨rfl, rfl, rfl, hN3⟩ | ⟨rfl, rfl, rfl, hN3⟩ <;>
    (split_ifs <;> omega)

private lemma binL_le_binR_s2_mid {N A E mn mx B3 B1 : ℤ} (hB3 : 1 ≤ B3) (hB1 : 1 ≤ B1)
    (hcase :
      (A = -1 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1 ∧ 3 ≤ N) ∨
      (A = 1 ∧ E = -1 ∧ mn = 1 ∧ mx = N ∧ 3 ≤ N ∧ (2 ≤ B3 ∨ N ≠ 4)) ∨
      (A = 0 ∧ E = 0 ∧ mn = 0 ∧ mx = N ∧ 2 ≤ N ∧ N ≠ 3)) :
    binL N A E mn B3 1 ≤ binR N A E mx B1 1 := by
  simp only [binL, binR, max_le_iff]
  simp only [le_min_iff]
  rcases hcase with ⟨rfl, rfl, rfl, rfl, hN⟩ |
    ⟨rfl, rfl, rfl, rfl, hN, hB3'⟩ |
    ⟨rfl, rfl, rfl, rfl, hN, hN3⟩
  all_goals
    refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩,
      ⟨⟨⟨by omega, ?_⟩, ⟨by omega, by omega⟩⟩,
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩⟩
  · by_cases h3 : N = 3
    · subst h3; decide
    · exact Int.ediv_le_ediv (by norm_num) (by omega)
  · by_cases h3 : mx = 3
    · subst h3; decide
    · exact Int.ediv_le_ediv (by norm_num) (by omega)
  · by_cases h2 : mx = 2
    · subst h2; decide
    · exact Int.ediv_le_ediv (by norm_num) (by omega)

private lemma s2_b2ge2_w1_sound {d p q t b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hb3 : 3 ≤ b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hc3 : 3 ≤ c3) (_hc2 : 1 ≤ c2)
    (hd_a : p + q + t + 2 = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = b1 + 6)
    (hp3 : p ≠ 3) (hpb1 : 2 ≤ b1 ∨ p % 2 = 0)
    (ht6 : 6 ≤ t)
    (hpen : 4 ≤ b3 ∨ ¬ ((t = 6 ∨ t = 8) ∧ (q = 3 ∨ q = 5)))
    (hfl : p % 2 + (t + 1) % 2 + (q + 1) % 2 + (if t = 7 ∨ (b3 = 3 ∧ t % 2 = 1) then 2 else 0) ≤ c3 - 2)
    (hfr : (2 * p - 1) % 3 + (2 * t - 8) % 3 + (2 * q - 2) % 3 ≤ c2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate 2 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h1 : binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) 0 ≤
      binR ((p - 1 : ℕ) : ℤ) 1 0 ((p - 1 : ℕ) : ℤ) (b1 : ℤ) 0 :=
    binL_le_binR_s01 (by omega) (by omega) (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, by omega, by omega,
      hpb1.imp (fun h => by omega) (fun h => by omega)⟩)
  have h2 : binL ((t - 3 : ℕ) : ℤ) (-1) 1 0 ((b3 - 2 : ℕ) : ℤ) 1 ≤
      binR ((t - 3 : ℕ) : ℤ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) (b1 : ℤ) 1 :=
    binL_le_binR_s2_mid (by omega) (by omega) (Or.inl ⟨rfl, rfl, rfl, rfl, by omega⟩)
  have h3 : binL ((q - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) 1 ≤
      binR ((q - 1 : ℕ) : ℤ) 1 0 ((q - 1 : ℕ) : ℤ) (b1 : ℤ) 1 :=
    binL_le_binR_s01 (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, by omega, Or.inl (by omega)⟩))
  have hFL : binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) 0 +
      binL ((t - 3 : ℕ) : ℤ) (-1) 1 0 ((b3 - 2 : ℕ) : ℤ) 1 +
      binL ((q - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) 1 ≤ (((b3 - 2) + b2 + b1 : ℕ) : ℤ) := by
    have hL1 := binL_s1_upper (N := ((p - 1 : ℕ) : ℤ)) (A := 1) (E := 0) (mn := 1) (B3 := ((b3 - 2 : ℕ) : ℤ))
      (s := 0) (by omega) (by omega) (Or.inl rfl) (Or.inl ⟨rfl, rfl, rfl⟩) (by omega)
    have hL2 := binL_s2_mid_upper (N := ((t - 3 : ℕ) : ℤ)) (A := -1) (E := 1) (mn := 0) (B3 := ((b3 - 2 : ℕ) : ℤ))
      (by omega) (Or.inr (Or.inr ⟨rfl, rfl, rfl, by omega⟩))
    have hL3 := binL_s1_upper (N := ((q - 1 : ℕ) : ℤ)) (A := 1) (E := 0) (mn := 1) (B3 := ((b3 - 2 : ℕ) : ℤ))
      (s := 1) (by omega) (by omega) (Or.inr rfl) (Or.inl ⟨rfl, rfl, rfl⟩) (fun _ => ⟨Or.inl ⟨rfl, rfl⟩, by omega⟩)
    rw [if_neg (by omega)] at hL1; rw [if_neg (by omega)] at hL3
    by_cases hbon : t = 7 ∨ (b3 = 3 ∧ t % 2 = 1)
    · rw [if_pos hbon] at hfl
      rw [if_pos (by right; right; refine ⟨rfl, rfl, ?_⟩; rcases hbon with rfl | ⟨rfl, h⟩; left; omega; right; omega)] at hL2
      clear * - hL1 hL2 hL3 hp2 hq3 ht6 hb3 hb2 hb1 hc3 hd_a hd_b hbc3 hfl; omega
    · rw [if_neg hbon] at hfl
      rw [if_neg (by clear * - ht6 hb3 hbon; omega)] at hL2
      clear * - hL1 hL2 hL3 hp2 hq3 ht6 hb3 hb2 hb1 hc3 hd_a hd_b hbc3 hfl; omega
  have hFR : (((b3 - 2) + b2 + b1 : ℕ) : ℤ) ≤
      binR ((p - 1 : ℕ) : ℤ) 1 0 ((p - 1 : ℕ) : ℤ) (b1 : ℤ) 0 +
      binR ((t - 3 : ℕ) : ℤ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) (b1 : ℤ) 1 +
      binR ((q - 1 : ℕ) : ℤ) 1 0 ((q - 1 : ℕ) : ℤ) (b1 : ℤ) 1 := by
    have har : (1 : ℤ) ≤ ((b3 - 2 : ℕ) : ℤ) ∧ (1 : ℤ) ≤ (b1 : ℤ) ∧
        (1 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) ∧ (1 : ℤ) ≤ ((t - 3 : ℕ) : ℤ) ∧ (1 : ℤ) ≤ ((q - 1 : ℕ) : ℤ) ∧
        (((p - 1 : ℕ) : ℤ) + 0 - 0) + (((t - 3 : ℕ) : ℤ) + 1 - 1) + (((q - 1 : ℕ) : ℤ) + 1 - 0) =
          2 * (((b3 - 2) + b2 + b1 : ℕ) : ℤ) + ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) ∧
        (2 * ((p - 1 : ℕ) : ℤ) + 1 - 0) + (2 * ((t - 3 : ℕ) : ℤ) + (-1) - 1) + (2 * ((q - 1 : ℕ) : ℤ) + 1 - 1) =
          3 * (((b3 - 2) + b2 + b1 : ℕ) : ℤ) + (c2 : ℤ) := by
      clear * - hp2 hq3 ht6 hb3 hb2 hb1 hc3 hd_a hd_b hd_c hbc3; omega
    have hgap : s2Gap ((p - 1 : ℕ) : ℤ) 1 0 0 + s2Gap ((t - 3 : ℕ) : ℤ) (-1) 1 1 + s2Gap ((q - 1 : ℕ) : ℤ) 1 0 1 ≤
        ((b3 - 2 : ℕ) : ℤ) := by
      have g1 : s2Gap ((p - 1 : ℕ) : ℤ) 1 0 0 = 0 := by dsimp only [s2Gap]; simp
      have g2 : s2Gap ((t - 3 : ℕ) : ℤ) (-1) 1 1 = if t = 6 ∨ t = 8 then 1 else 0 := by
        clear * - ht6; dsimp only [s2Gap]; norm_num; split_ifs <;> omega
      have g3 : s2Gap ((q - 1 : ℕ) : ℤ) 1 0 1 = if q = 3 ∨ q = 5 then 1 else 0 := by
        clear * - hq3; dsimp only [s2Gap]; split_ifs <;> omega
      rw [g1, g2, g3]
      rcases hpen with h | h
      · clear * - h; split_ifs <;> omega
      · split_ifs with h1 h2
        · exact absurd ⟨h1, h2⟩ h
        · clear * - hb3; omega
        · clear * - hb3; omega
        · clear * - hb3; omega
    exact s2_FR_ge_of_R1 (B3 := ((b3 - 2 : ℕ) : ℤ)) (B1 := (b1 : ℤ)) (C2 := (c2 : ℤ))
      har.1 har.2.1 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
      har.2.2.1 har.2.2.2.1 har.2.2.2.2.1 (by simp) (by simp) (by simp)
      (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (Or.inl ⟨rfl, rfl⟩)
      (by omega) (by omega) (by omega)
      (by omega) (fun _ => ⟨by omega, by omega, fun _ => by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)
      hgap har.2.2.2.2.2.1 har.2.2.2.2.2.2 (by
        have hm1 : (2 * ((p - 1 : ℕ) : ℤ) + 1 - 0) % 3 = (((2 * p - 1) % 3 : ℕ) : ℤ) := by clear * - hp2; omega
        have hm2 : (2 * ((t - 3 : ℕ) : ℤ) + (-1) - 1) % 3 = (((2 * t - 8) % 3 : ℕ) : ℤ) := by clear * - ht6; omega
        have hm3 : (2 * ((q - 1 : ℕ) : ℤ) + 1 - 1) % 3 = (((2 * q - 2) % 3 : ℕ) : ℤ) := by clear * - hq3; omega
        rw [hm1, hm2, hm3]; exact_mod_cast hfr)
  have hc_ar : 3 ≤ t ∧ 2 ≤ q ∧ p + t + q + 2 = d ∧
      (p - 1) + (t - 3) + (q - 1) = ((b3 - 2) + b2 + b1) + ((c3 - 2) + c2) ∧
      2 * (2 : ℤ) = ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) + ((c3 - 2 : ℕ) : ℤ) + 2 ∧
      2 * ((((b3 - 2 : ℕ) + b2 + b1 : ℕ) : ℤ) - (((c3 - 2 : ℕ) + c2 : ℕ) : ℤ)) =
        ((c3 - 2 : ℕ) : ℤ) - (((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ)) := by
    clear * - hp2 hpq hqt hq3 ht6 hb3 hb2 hb1 hc3 hd_a hd_b hd_c hbc3; omega
  have hcp : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  have hct : ((t - 3 : ℕ) : ℤ) = (t : ℤ) - 3 := by omega
  have hcq : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  rcases chain3_of_3bin_bounds_b2_ge2 (d := d) (f1 := p) (f2 := t) (f3 := q) (s := 2)
      (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2)
      (s1 := 0) (s2 := 1) (s3 := 1) (del1 := 1) (del2 := -2) (del3 := 1)
      (Or.inl rfl) (Or.inl rfl) (by norm_num) hp2 hc_ar.1 hc_ar.2.1 hb2
      hc_ar.2.2.1 rfl hc_ar.2.2.2.1
      (by simpa using hc_ar.2.2.2.2.1) (by simpa using hc_ar.2.2.2.2.2)
      (by simpa [hcp] using h1) (by simpa [hct] using h2) (by simpa [hcq] using h3)
      (by simpa [hcp, hct, hcq] using hFL) (by simpa [hcp, hct, hcq] using hFR) with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hx]; exact congrArg (p ::ₘ ·) (Multiset.cons_swap t q _)
  · rw [hy, show b3 - 2 + 2 = b3 by omega]
  · rw [hz, show c3 - 2 + 2 = c3 by omega]

private lemma s2_b2ge2_w2_sound {d p q t b3 b2 b1 c3 c2 : ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (_hqt : q ≤ t)
    (hb3 : 3 ≤ b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hc3 : 3 ≤ c3) (_hc2 : 1 ≤ c2)
    (hd_a : p + q + t + 2 = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = b1 + 6)
    (hpb1 : 2 ≤ b1 ∨ p % 2 = 1) (ht6 : 6 ≤ t) (htb3 : 4 ≤ b3 ∨ t ≠ 7)
    (hpen : (4 ≤ b3 ∨ ¬ ((t = 6 ∨ t = 8 ∨ t = 10) ∧ q = 4)) ∧ (5 ≤ b3 ∨ ¬ (t = 7 ∧ q = 4)))
    (hfl : (p + 1) % 2 + (t + 1) % 2 + q % 2 + (if b3 = 3 ∧ t % 2 = 1 then 2 else 0) ≤ c3 - 2)
    (hfr : (2 * p - 2) % 3 + (2 * t - 6) % 3 + (2 * q - 3) % 3 ≤ c2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate 2 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h1 : binL ((p - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) 0 ≤
      binR ((p - 1 : ℕ) : ℤ) 0 1 ((p - 2 : ℕ) : ℤ) (b1 : ℤ) 0 :=
    binL_le_binR_s01 (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega, rfl, by omega,
      hpb1.imp (fun h => by omega) (fun h => by omega)⟩)))
  have h2 : binL ((t - 3 : ℕ) : ℤ) 1 (-1) 1 ((b3 - 2 : ℕ) : ℤ) 1 ≤
      binR ((t - 3 : ℕ) : ℤ) 1 (-1) ((t - 3 : ℕ) : ℤ) (b1 : ℤ) 1 :=
    binL_le_binR_s2_mid (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by omega,
      htb3.imp (fun h => by omega) (fun h => by omega)⟩))
  have h3 : binL ((q - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) 1 ≤
      binR ((q - 1 : ℕ) : ℤ) 0 1 ((q - 2 : ℕ) : ℤ) (b1 : ℤ) 1 :=
    binL_le_binR_s01 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega, rfl, by omega, Or.inl (by omega)⟩))))
  have hFL : binL ((p - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) 0 +
      binL ((t - 3 : ℕ) : ℤ) 1 (-1) 1 ((b3 - 2 : ℕ) : ℤ) 1 +
      binL ((q - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) 1 ≤ (((b3 - 2) + b2 + b1 : ℕ) : ℤ) := by
    have hL1 := binL_s1_upper (N := ((p - 1 : ℕ) : ℤ)) (A := 0) (E := 1) (mn := 0) (B3 := ((b3 - 2 : ℕ) : ℤ))
      (s := 0) (by omega) (by omega) (Or.inl rfl) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by omega)
    have hL2 := binL_s2_mid_upper (N := ((t - 3 : ℕ) : ℤ)) (A := 1) (E := -1) (mn := 1) (B3 := ((b3 - 2 : ℕ) : ℤ))
      (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega⟩))
    have hL3 := binL_s1_upper (N := ((q - 1 : ℕ) : ℤ)) (A := 0) (E := 1) (mn := 0) (B3 := ((b3 - 2 : ℕ) : ℤ))
      (s := 1) (by omega) (by omega) (Or.inr rfl) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (fun _ => ⟨Or.inr ⟨rfl, rfl⟩, by omega⟩)
    rw [if_neg (by omega)] at hL1; rw [if_neg (by omega)] at hL3
    by_cases hbon : b3 = 3 ∧ t % 2 = 1
    · rw [if_pos hbon] at hfl
      rw [if_pos (Or.inr (Or.inl ⟨rfl, rfl, by omega, by omega⟩))] at hL2
      clear * - hL1 hL2 hL3 hp3 hpq ht6 hb3 hb2 hb1 hc3 hd_a hd_b hbc3 hfl; omega
    · rw [if_neg hbon] at hfl
      rw [if_neg (by clear * - ht6 hb3 hbon; omega)] at hL2
      clear * - hL1 hL2 hL3 hp3 hpq ht6 hb3 hb2 hb1 hc3 hd_a hd_b hbc3 hfl; omega
  have hFR : (((b3 - 2) + b2 + b1 : ℕ) : ℤ) ≤
      binR ((p - 1 : ℕ) : ℤ) 0 1 ((p - 2 : ℕ) : ℤ) (b1 : ℤ) 0 +
      binR ((t - 3 : ℕ) : ℤ) 1 (-1) ((t - 3 : ℕ) : ℤ) (b1 : ℤ) 1 +
      binR ((q - 1 : ℕ) : ℤ) 0 1 ((q - 2 : ℕ) : ℤ) (b1 : ℤ) 1 := by
    have har : (1 : ℤ) ≤ ((b3 - 2 : ℕ) : ℤ) ∧ (1 : ℤ) ≤ (b1 : ℤ) ∧
        (1 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) ∧ (1 : ℤ) ≤ ((t - 3 : ℕ) : ℤ) ∧ (1 : ℤ) ≤ ((q - 1 : ℕ) : ℤ) ∧
        (((p - 1 : ℕ) : ℤ) + 0 - 1) + (((t - 3 : ℕ) : ℤ) + 1 - (-1)) + (((q - 1 : ℕ) : ℤ) + 1 - 1) =
          2 * (((b3 - 2) + b2 + b1 : ℕ) : ℤ) + ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) ∧
        (2 * ((p - 1 : ℕ) : ℤ) + 0 - 0) + (2 * ((t - 3 : ℕ) : ℤ) + 1 - 1) + (2 * ((q - 1 : ℕ) : ℤ) + 0 - 1) =
          3 * (((b3 - 2) + b2 + b1 : ℕ) : ℤ) + (c2 : ℤ) := by
      clear * - hp3 hpq ht6 hb3 hb2 hb1 hc3 hd_a hd_b hd_c hbc3; omega
    have hgap : s2Gap ((p - 1 : ℕ) : ℤ) 0 1 0 + s2Gap ((t - 3 : ℕ) : ℤ) 1 (-1) 1 + s2Gap ((q - 1 : ℕ) : ℤ) 0 1 1 ≤
        ((b3 - 2 : ℕ) : ℤ) := by
      have g1 : s2Gap ((p - 1 : ℕ) : ℤ) 0 1 0 = 0 := by dsimp only [s2Gap]; simp
      have g2 : s2Gap ((t - 3 : ℕ) : ℤ) 1 (-1) 1 = if t = 7 then 2 else if t = 6 ∨ t = 8 ∨ t = 10 then 1 else 0 := by
        clear * - ht6; dsimp only [s2Gap]; norm_num; split_ifs <;> omega
      have g3 : s2Gap ((q - 1 : ℕ) : ℤ) 0 1 1 = if q = 4 then 1 else 0 := by
        clear * - hp3 hpq; dsimp only [s2Gap]; split_ifs <;> omega
      rw [g1, g2, g3]
      by_cases ht7 : t = 7
      · rw [if_pos ht7]
        have hb4 : 4 ≤ b3 := by rcases htb3 with h | h; exact h; exact absurd ht7 h
        by_cases hq4 : q = 4
        · rw [if_pos hq4]
          rcases hpen.2 with h | h
          · omega
          · exact absurd ⟨ht7, hq4⟩ h
        · rw [if_neg hq4]; omega
      · rw [if_neg ht7]
        rcases hpen.1 with h | h
        · clear * - h; split_ifs <;> omega
        · split_ifs with h1 h2
          · exact absurd ⟨h1, h2⟩ h
          · clear * - hb3; omega
          · clear * - hb3; omega
          · clear * - hb3; omega
    exact s2_FR_ge_of_R1 (B3 := ((b3 - 2 : ℕ) : ℤ)) (B1 := (b1 : ℤ)) (C2 := (c2 : ℤ))
      har.1 har.2.1 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
      har.2.2.1 har.2.2.2.1 har.2.2.2.2.1 (by simp; omega) (by simp) (by simp; omega)
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Or.inr (Or.inl ⟨rfl, rfl⟩))
      (by omega) (by omega) (by omega)
      (by omega) (fun _ => ⟨by omega, by omega, fun _ => by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)
      hgap har.2.2.2.2.2.1 har.2.2.2.2.2.2 (by
        have hm1 : (2 * ((p - 1 : ℕ) : ℤ) + 0 - 0) % 3 = (((2 * p - 2) % 3 : ℕ) : ℤ) := by clear * - hp3; omega
        have hm2 : (2 * ((t - 3 : ℕ) : ℤ) + 1 - 1) % 3 = (((2 * t - 6) % 3 : ℕ) : ℤ) := by clear * - ht6; omega
        have hm3 : (2 * ((q - 1 : ℕ) : ℤ) + 0 - 1) % 3 = (((2 * q - 3) % 3 : ℕ) : ℤ) := by clear * - hp3 hpq; omega
        rw [hm1, hm2, hm3]; exact_mod_cast hfr)
  have hc_ar : 2 ≤ p ∧ 3 ≤ t ∧ 2 ≤ q ∧ p + t + q + 2 = d ∧
      (p - 1) + (t - 3) + (q - 1) = ((b3 - 2) + b2 + b1) + ((c3 - 2) + c2) ∧
      2 * (2 : ℤ) = ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) + ((c3 - 2 : ℕ) : ℤ) + 2 ∧
      2 * ((((b3 - 2 : ℕ) + b2 + b1 : ℕ) : ℤ) - (((c3 - 2 : ℕ) + c2 : ℕ) : ℤ)) =
        ((c3 - 2 : ℕ) : ℤ) - (((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ)) := by
    clear * - hp3 hpq ht6 hb3 hb2 hb1 hc3 hd_a hd_b hd_c hbc3; omega
  have hcp : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  have hcp2 : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
  have hct : ((t - 3 : ℕ) : ℤ) = (t : ℤ) - 3 := by omega
  have hcq : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have hcq2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
  rcases chain3_of_3bin_bounds_b2_ge2 (d := d) (f1 := p) (f2 := t) (f3 := q) (s := 2)
      (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2)
      (s1 := 0) (s2 := 1) (s3 := 1) (del1 := -1) (del2 := 2) (del3 := -1)
      (Or.inr rfl) (Or.inr rfl) (by norm_num) hc_ar.1 hc_ar.2.1 hc_ar.2.2.1 hb2
      hc_ar.2.2.2.1 rfl hc_ar.2.2.2.2.1
      (by simpa using hc_ar.2.2.2.2.2.1) (by simpa using hc_ar.2.2.2.2.2.2)
      (by simpa [hcp, hcp2] using h1) (by simpa [hct] using h2) (by simpa [hcq, hcq2] using h3)
      (by simpa [hcp, hct, hcq] using hFL) (by simpa [hcp, hcp2, hct, hcq, hcq2] using hFR) with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hx]; exact congrArg (p ::ₘ ·) (Multiset.cons_swap t q _)
  · rw [hy, show b3 - 2 + 2 = b3 by omega]
  · rw [hz, show c3 - 2 + 2 = c3 by omega]

private lemma s2_b2ge2_w3_sound {d p q t b3 b2 b1 c3 c2 : ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t)
    (hb3 : 3 ≤ b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hc3 : 3 ≤ c3) (_hc2 : 1 ≤ c2)
    (hd_a : p + q + t + 2 = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = b1 + 6)
    (hqne3 : q ≠ 3) (hqb1 : 2 ≤ b1 ∨ q % 2 = 0)
    (ht5 : 5 ≤ t) (htne6 : t ≠ 6)
    (hpen : 4 ≤ b3 ∨ ¬ (p = 4 ∧ (t = 5 ∨ t = 7 ∨ t = 9)))
    (hfl : p % 2 + t % 2 + q % 2 + (if b3 = 3 ∧ t % 2 = 0 then 2 else 0) ≤ c3 - 2)
    (hfr : (2 * p - 3) % 3 + (2 * t - 7) % 3 + (2 * q - 1) % 3 ≤ c2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate 2 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h1 : binL ((p - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) 1 ≤
      binR ((p - 1 : ℕ) : ℤ) 0 1 ((p - 2 : ℕ) : ℤ) (b1 : ℤ) 1 :=
    binL_le_binR_s01 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega, rfl, by omega, Or.inl (by omega)⟩))))
  have h2 : binL ((t - 3 : ℕ) : ℤ) 0 0 0 ((b3 - 2 : ℕ) : ℤ) 1 ≤
      binR ((t - 3 : ℕ) : ℤ) 0 0 ((t - 3 : ℕ) : ℤ) (b1 : ℤ) 1 :=
    binL_le_binR_s2_mid (by omega) (by omega) (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, by omega, by omega⟩))
  have h3 : binL ((q - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) 0 ≤
      binR ((q - 1 : ℕ) : ℤ) 1 0 ((q - 1 : ℕ) : ℤ) (b1 : ℤ) 0 :=
    binL_le_binR_s01 (by omega) (by omega) (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, by omega, by omega,
      hqb1.imp (fun h => by omega) (fun h => by omega)⟩)
  have hFL : binL ((p - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) 1 +
      binL ((t - 3 : ℕ) : ℤ) 0 0 0 ((b3 - 2 : ℕ) : ℤ) 1 +
      binL ((q - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) 0 ≤ (((b3 - 2) + b2 + b1 : ℕ) : ℤ) := by
    have hL1 := binL_s1_upper (N := ((p - 1 : ℕ) : ℤ)) (A := 0) (E := 1) (mn := 0) (B3 := ((b3 - 2 : ℕ) : ℤ))
      (s := 1) (by omega) (by omega) (Or.inr rfl) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (fun _ => ⟨Or.inr ⟨rfl, rfl⟩, by omega⟩)
    have hL2 := binL_s2_mid_upper (N := ((t - 3 : ℕ) : ℤ)) (A := 0) (E := 0) (mn := 0) (B3 := ((b3 - 2 : ℕ) : ℤ))
      (by omega) (Or.inl ⟨rfl, rfl, rfl, by omega, by omega⟩)
    have hL3 := binL_s1_upper (N := ((q - 1 : ℕ) : ℤ)) (A := 1) (E := 0) (mn := 1) (B3 := ((b3 - 2 : ℕ) : ℤ))
      (s := 0) (by omega) (by omega) (Or.inl rfl) (Or.inl ⟨rfl, rfl, rfl⟩) (by omega)
    rw [if_neg (by omega)] at hL1; rw [if_neg (by omega)] at hL3
    by_cases hbon : b3 = 3 ∧ t % 2 = 0
    · rw [if_pos hbon] at hfl
      rw [if_pos (Or.inl ⟨rfl, rfl, by omega, by omega⟩)] at hL2
      clear * - hL1 hL2 hL3 hp3 hpq ht5 hb3 hb2 hb1 hc3 hd_a hd_b hbc3 hfl; omega
    · rw [if_neg hbon] at hfl
      rw [if_neg (by clear * - ht5 hb3 hbon; omega)] at hL2
      clear * - hL1 hL2 hL3 hp3 hpq ht5 hb3 hb2 hb1 hc3 hd_a hd_b hbc3 hfl; omega
  have hFR : (((b3 - 2) + b2 + b1 : ℕ) : ℤ) ≤
      binR ((p - 1 : ℕ) : ℤ) 0 1 ((p - 2 : ℕ) : ℤ) (b1 : ℤ) 1 +
      binR ((t - 3 : ℕ) : ℤ) 0 0 ((t - 3 : ℕ) : ℤ) (b1 : ℤ) 1 +
      binR ((q - 1 : ℕ) : ℤ) 1 0 ((q - 1 : ℕ) : ℤ) (b1 : ℤ) 0 := by
    have har : (1 : ℤ) ≤ ((b3 - 2 : ℕ) : ℤ) ∧ (1 : ℤ) ≤ (b1 : ℤ) ∧
        (1 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) ∧ (1 : ℤ) ≤ ((t - 3 : ℕ) : ℤ) ∧ (1 : ℤ) ≤ ((q - 1 : ℕ) : ℤ) ∧
        (((p - 1 : ℕ) : ℤ) + 1 - 1) + (((t - 3 : ℕ) : ℤ) + 1 - 0) + (((q - 1 : ℕ) : ℤ) + 0 - 0) =
          2 * (((b3 - 2) + b2 + b1 : ℕ) : ℤ) + ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) ∧
        (2 * ((p - 1 : ℕ) : ℤ) + 0 - 1) + (2 * ((t - 3 : ℕ) : ℤ) + 0 - 1) + (2 * ((q - 1 : ℕ) : ℤ) + 1 - 0) =
          3 * (((b3 - 2) + b2 + b1 : ℕ) : ℤ) + (c2 : ℤ) := by
      clear * - hp3 hpq ht5 hb3 hb2 hb1 hc3 hd_a hd_b hd_c hbc3; omega
    have hgap : s2Gap ((p - 1 : ℕ) : ℤ) 0 1 1 + s2Gap ((t - 3 : ℕ) : ℤ) 0 0 1 + s2Gap ((q - 1 : ℕ) : ℤ) 1 0 0 ≤
        ((b3 - 2 : ℕ) : ℤ) := by
      have g1 : s2Gap ((p - 1 : ℕ) : ℤ) 0 1 1 = if p = 4 then 1 else 0 := by
        clear * - hp3; dsimp only [s2Gap]; split_ifs <;> omega
      have g2 : s2Gap ((t - 3 : ℕ) : ℤ) 0 0 1 = if t = 5 ∨ t = 7 ∨ t = 9 then 1 else 0 := by
        clear * - ht5; dsimp only [s2Gap]; split_ifs <;> omega
      have g3 : s2Gap ((q - 1 : ℕ) : ℤ) 1 0 0 = 0 := by dsimp only [s2Gap]; simp
      rw [g1, g2, g3]
      rcases hpen with h | h
      · clear * - h; split_ifs <;> omega
      · split_ifs with h1 h2
        · exact absurd ⟨h1, h2⟩ h
        · clear * - hb3; omega
        · clear * - hb3; omega
        · clear * - hb3; omega
    exact s2_FR_ge_of_R1 (B3 := ((b3 - 2 : ℕ) : ℤ)) (B1 := (b1 : ℤ)) (C2 := (c2 : ℤ))
      har.1 har.2.1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
      har.2.2.1 har.2.2.2.1 har.2.2.2.2.1 (by simp; omega) (by simp) (by simp)
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Or.inl ⟨rfl, rfl⟩)
      (by omega) (by omega) (by omega)
      (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, fun _ => by omega, by omega⟩) (by omega)
      hgap har.2.2.2.2.2.1 har.2.2.2.2.2.2 (by
        have hm1 : (2 * ((p - 1 : ℕ) : ℤ) + 0 - 1) % 3 = (((2 * p - 3) % 3 : ℕ) : ℤ) := by clear * - hp3; omega
        have hm2 : (2 * ((t - 3 : ℕ) : ℤ) + 0 - 1) % 3 = (((2 * t - 7) % 3 : ℕ) : ℤ) := by clear * - ht5; omega
        have hm3 : (2 * ((q - 1 : ℕ) : ℤ) + 1 - 0) % 3 = (((2 * q - 1) % 3 : ℕ) : ℤ) := by clear * - hp3 hpq; omega
        rw [hm1, hm2, hm3]; exact_mod_cast hfr)
  have hc_ar : 2 ≤ p ∧ 3 ≤ t ∧ 2 ≤ q ∧ p + t + q + 2 = d ∧
      (p - 1) + (t - 3) + (q - 1) = ((b3 - 2) + b2 + b1) + ((c3 - 2) + c2) ∧
      2 * (2 : ℤ) = ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) + ((c3 - 2 : ℕ) : ℤ) + 2 ∧
      2 * ((((b3 - 2 : ℕ) + b2 + b1 : ℕ) : ℤ) - (((c3 - 2 : ℕ) + c2 : ℕ) : ℤ)) =
        ((c3 - 2 : ℕ) : ℤ) - (((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ)) := by
    clear * - hp3 hpq hqt ht5 hb3 hb2 hb1 hc3 hd_a hd_b hd_c hbc3; omega
  have hcp : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  have hcp2 : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
  have hct : ((t - 3 : ℕ) : ℤ) = (t : ℤ) - 3 := by omega
  have hcq : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  rcases chain3_of_3bin_bounds_b2_ge2 (d := d) (f1 := p) (f2 := t) (f3 := q) (s := 2)
      (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2)
      (s1 := 1) (s2 := 1) (s3 := 0) (del1 := -1) (del2 := 0) (del3 := 1)
      (Or.inr rfl) (Or.inl rfl) (by norm_num) hc_ar.1 hc_ar.2.1 hc_ar.2.2.1 hb2
      hc_ar.2.2.2.1 rfl hc_ar.2.2.2.2.1
      (by simpa using hc_ar.2.2.2.2.2.1) (by simpa using hc_ar.2.2.2.2.2.2)
      (by simpa [hcp, hcp2] using h1) (by simpa [hct] using h2) (by simpa [hcq] using h3)
      (by simpa [hcp, hct, hcq] using hFL) (by simpa [hcp, hcp2, hct, hcq] using hFR) with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hx]; exact congrArg (p ::ₘ ·) (Multiset.cons_swap t q _)
  · rw [hy, show b3 - 2 + 2 = b3 by omega]
  · rw [hz, show c3 - 2 + 2 = c3 by omega]

private lemma s2_b2ge2_w4_sound {d p q t b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hb3 : 3 ≤ b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hc3 : 3 ≤ c3) (_hc2 : 1 ≤ c2)
    (hd_a : p + q + t + 2 = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = b1 + 6)
    (hp3 : p ≠ 3) (hpb1 : 2 ≤ b1 ∨ p % 2 = 0)
    (ht5 : 5 ≤ t) (htne6 : t ≠ 6)
    (hpen : 4 ≤ b3 ∨ ¬ ((t = 5 ∨ t = 7 ∨ t = 9) ∧ q = 4))
    (hfl : p % 2 + t % 2 + q % 2 + (if b3 = 3 ∧ t % 2 = 0 then 2 else 0) ≤ c3 - 2)
    (hfr : (2 * p - 1) % 3 + (2 * t - 7) % 3 + (2 * q - 3) % 3 ≤ c2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate 2 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h1 : binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) 0 ≤
      binR ((p - 1 : ℕ) : ℤ) 1 0 ((p - 1 : ℕ) : ℤ) (b1 : ℤ) 0 :=
    binL_le_binR_s01 (by omega) (by omega) (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, by omega, by omega,
      hpb1.imp (fun h => by omega) (fun h => by omega)⟩)
  have h2 : binL ((t - 3 : ℕ) : ℤ) 0 0 0 ((b3 - 2 : ℕ) : ℤ) 1 ≤
      binR ((t - 3 : ℕ) : ℤ) 0 0 ((t - 3 : ℕ) : ℤ) (b1 : ℤ) 1 :=
    binL_le_binR_s2_mid (by omega) (by omega) (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, by omega, by omega⟩))
  have h3 : binL ((q - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) 1 ≤
      binR ((q - 1 : ℕ) : ℤ) 0 1 ((q - 2 : ℕ) : ℤ) (b1 : ℤ) 1 :=
    binL_le_binR_s01 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega, rfl, by omega, Or.inl (by omega)⟩))))
  have hFL : binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) 0 +
      binL ((t - 3 : ℕ) : ℤ) 0 0 0 ((b3 - 2 : ℕ) : ℤ) 1 +
      binL ((q - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) 1 ≤ (((b3 - 2) + b2 + b1 : ℕ) : ℤ) := by
    have hL1 := binL_s1_upper (N := ((p - 1 : ℕ) : ℤ)) (A := 1) (E := 0) (mn := 1) (B3 := ((b3 - 2 : ℕ) : ℤ))
      (s := 0) (by omega) (by omega) (Or.inl rfl) (Or.inl ⟨rfl, rfl, rfl⟩) (by omega)
    have hL2 := binL_s2_mid_upper (N := ((t - 3 : ℕ) : ℤ)) (A := 0) (E := 0) (mn := 0) (B3 := ((b3 - 2 : ℕ) : ℤ))
      (by omega) (Or.inl ⟨rfl, rfl, rfl, by omega, by omega⟩)
    have hL3 := binL_s1_upper (N := ((q - 1 : ℕ) : ℤ)) (A := 0) (E := 1) (mn := 0) (B3 := ((b3 - 2 : ℕ) : ℤ))
      (s := 1) (by omega) (by omega) (Or.inr rfl) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (fun _ => ⟨Or.inr ⟨rfl, rfl⟩, by omega⟩)
    rw [if_neg (by omega)] at hL1; rw [if_neg (by omega)] at hL3
    by_cases hbon : b3 = 3 ∧ t % 2 = 0
    · rw [if_pos hbon] at hfl
      rw [if_pos (Or.inl ⟨rfl, rfl, by omega, by omega⟩)] at hL2
      clear * - hL1 hL2 hL3 hp2 hq3 ht5 hb3 hb2 hb1 hc3 hd_a hd_b hbc3 hfl; omega
    · rw [if_neg hbon] at hfl
      rw [if_neg (by clear * - ht5 hb3 hbon; omega)] at hL2
      clear * - hL1 hL2 hL3 hp2 hq3 ht5 hb3 hb2 hb1 hc3 hd_a hd_b hbc3 hfl; omega
  have hFR : (((b3 - 2) + b2 + b1 : ℕ) : ℤ) ≤
      binR ((p - 1 : ℕ) : ℤ) 1 0 ((p - 1 : ℕ) : ℤ) (b1 : ℤ) 0 +
      binR ((t - 3 : ℕ) : ℤ) 0 0 ((t - 3 : ℕ) : ℤ) (b1 : ℤ) 1 +
      binR ((q - 1 : ℕ) : ℤ) 0 1 ((q - 2 : ℕ) : ℤ) (b1 : ℤ) 1 := by
    have har : (1 : ℤ) ≤ ((b3 - 2 : ℕ) : ℤ) ∧ (1 : ℤ) ≤ (b1 : ℤ) ∧
        (1 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) ∧ (1 : ℤ) ≤ ((t - 3 : ℕ) : ℤ) ∧ (1 : ℤ) ≤ ((q - 1 : ℕ) : ℤ) ∧
        (((p - 1 : ℕ) : ℤ) + 0 - 0) + (((t - 3 : ℕ) : ℤ) + 1 - 0) + (((q - 1 : ℕ) : ℤ) + 1 - 1) =
          2 * (((b3 - 2) + b2 + b1 : ℕ) : ℤ) + ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) ∧
        (2 * ((p - 1 : ℕ) : ℤ) + 1 - 0) + (2 * ((t - 3 : ℕ) : ℤ) + 0 - 1) + (2 * ((q - 1 : ℕ) : ℤ) + 0 - 1) =
          3 * (((b3 - 2) + b2 + b1 : ℕ) : ℤ) + (c2 : ℤ) := by
      clear * - hp2 hq3 ht5 hb3 hb2 hb1 hc3 hd_a hd_b hd_c hbc3; omega
    have hgap : s2Gap ((p - 1 : ℕ) : ℤ) 1 0 0 + s2Gap ((t - 3 : ℕ) : ℤ) 0 0 1 + s2Gap ((q - 1 : ℕ) : ℤ) 0 1 1 ≤
        ((b3 - 2 : ℕ) : ℤ) := by
      have g1 : s2Gap ((p - 1 : ℕ) : ℤ) 1 0 0 = 0 := by dsimp only [s2Gap]; simp
      have g2 : s2Gap ((t - 3 : ℕ) : ℤ) 0 0 1 = if t = 5 ∨ t = 7 ∨ t = 9 then 1 else 0 := by
        clear * - ht5; dsimp only [s2Gap]; split_ifs <;> omega
      have g3 : s2Gap ((q - 1 : ℕ) : ℤ) 0 1 1 = if q = 4 then 1 else 0 := by
        clear * - hq3; dsimp only [s2Gap]; split_ifs <;> omega
      rw [g1, g2, g3]
      rcases hpen with h | h
      · clear * - h; split_ifs <;> omega
      · split_ifs with h1 h2
        · exact absurd ⟨h1, h2⟩ h
        · clear * - hb3; omega
        · clear * - hb3; omega
        · clear * - hb3; omega
    exact s2_FR_ge_of_R1 (B3 := ((b3 - 2 : ℕ) : ℤ)) (B1 := (b1 : ℤ)) (C2 := (c2 : ℤ))
      har.1 har.2.1 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
      har.2.2.1 har.2.2.2.1 har.2.2.2.2.1 (by simp) (by simp) (by simp; omega)
      (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Or.inr (Or.inl ⟨rfl, rfl⟩))
      (by omega) (by omega) (by omega)
      (by omega) (fun _ => ⟨by omega, fun _ => by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)
      hgap har.2.2.2.2.2.1 har.2.2.2.2.2.2 (by
        have hm1 : (2 * ((p - 1 : ℕ) : ℤ) + 1 - 0) % 3 = (((2 * p - 1) % 3 : ℕ) : ℤ) := by clear * - hp2; omega
        have hm2 : (2 * ((t - 3 : ℕ) : ℤ) + 0 - 1) % 3 = (((2 * t - 7) % 3 : ℕ) : ℤ) := by clear * - ht5; omega
        have hm3 : (2 * ((q - 1 : ℕ) : ℤ) + 0 - 1) % 3 = (((2 * q - 3) % 3 : ℕ) : ℤ) := by clear * - hq3; omega
        rw [hm1, hm2, hm3]; exact_mod_cast hfr)
  have hc_ar : 3 ≤ t ∧ 2 ≤ q ∧ p + t + q + 2 = d ∧
      (p - 1) + (t - 3) + (q - 1) = ((b3 - 2) + b2 + b1) + ((c3 - 2) + c2) ∧
      2 * (2 : ℤ) = ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) + ((c3 - 2 : ℕ) : ℤ) + 2 ∧
      2 * ((((b3 - 2 : ℕ) + b2 + b1 : ℕ) : ℤ) - (((c3 - 2 : ℕ) + c2 : ℕ) : ℤ)) =
        ((c3 - 2 : ℕ) : ℤ) - (((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ)) := by
    clear * - hp2 hpq hqt hq3 ht5 hb3 hb2 hb1 hc3 hd_a hd_b hd_c hbc3; omega
  have hcp : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  have hct : ((t - 3 : ℕ) : ℤ) = (t : ℤ) - 3 := by omega
  have hcq : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have hcq2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
  rcases chain3_of_3bin_bounds_b2_ge2 (d := d) (f1 := p) (f2 := t) (f3 := q) (s := 2)
      (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2)
      (s1 := 0) (s2 := 1) (s3 := 1) (del1 := 1) (del2 := 0) (del3 := -1)
      (Or.inl rfl) (Or.inr rfl) (by norm_num) hp2 hc_ar.1 hc_ar.2.1 hb2
      hc_ar.2.2.1 rfl hc_ar.2.2.2.1
      (by simpa using hc_ar.2.2.2.2.1) (by simpa using hc_ar.2.2.2.2.2)
      (by simpa [hcp] using h1) (by simpa [hct] using h2) (by simpa [hcq, hcq2] using h3)
      (by simpa [hcp, hct, hcq] using hFL) (by simpa [hcp, hct, hcq, hcq2] using hFR) with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hx]; exact congrArg (p ::ₘ ·) (Multiset.cons_swap t q _)
  · rw [hy, show b3 - 2 + 2 = b3 by omega]
  · rw [hz, show c3 - 2 + 2 = c3 by omega]

private def s2Case1Bool (c2 b3 pc qc tc : ℕ) : Bool :=
  let tmin := if qc ≤ 5 then max qc (min 12 (21 - pc - qc)) else max qc 7
  (pc ≤ 4 && !(pc ≤ qc)) || (5 ≤ pc && !(5 ≤ qc)) ||
  !(decide (tmin ≤ tc) && (pc + qc + tc) % 3 == (2 * c2 + 1) % 3) ||
  (pc != 3 && (4 ≤ b3 || !((tc == 6 || tc == 8) && (qc == 3 || qc == 5))) &&
    decide ((2 * pc - 1) % 3 + (2 * tc - 8) % 3 + (2 * qc - 2) % 3 ≤ c2)) ||
  (decide (3 ≤ pc) && (4 ≤ b3 || tc != 7) &&
    (4 ≤ b3 || !((tc == 6 || tc == 8 || tc == 10) && qc == 4)) &&
    (5 ≤ b3 || !(tc == 7 && qc == 4)) &&
    decide ((2 * pc - 2) % 3 + (2 * tc - 6) % 3 + (2 * qc - 3) % 3 ≤ c2)) ||
  (decide (3 ≤ pc) && qc != 3 && tc != 6 &&
    (4 ≤ b3 || !(pc == 4 && (tc == 5 || tc == 7 || tc == 9))) &&
    decide ((2 * pc - 3) % 3 + (2 * tc - 7) % 3 + (2 * qc - 1) % 3 ≤ c2)) ||
  (pc != 3 && tc != 6 &&
    (4 ≤ b3 || !((tc == 5 || tc == 7 || tc == 9) && qc == 4)) &&
    decide ((2 * pc - 1) % 3 + (2 * tc - 7) % 3 + (2 * qc - 3) % 3 ≤ c2))

private def s2Case1All : Bool :=
  (List.range 3).all (fun i =>
    let c2 := i + 1
    (List.range 3).all (fun j =>
      let b3 := j + 3
      (List.range 6).all (fun k =>
        let pc := k + 2
        (List.range 6).all (fun l =>
          let qc := l + 3
          if (pc ≤ 4 && !(pc ≤ qc)) || (5 ≤ pc && !(5 ≤ qc)) then true else
          (List.range 8).all (fun m =>
            s2Case1Bool c2 b3 pc qc (m + 7))))))

private lemma s2Case1Bool_all : s2Case1All = true := by decide +kernel

private def s2Case2Bool (c3 b3 b1 pc qc tc : ℕ) : Bool :=
  let ok_b :=
    !(b3 == 3 && c3 < 4) && !(b3 == 3 && b1 == 1 && c3 != 4) &&
    !(b3 == 3 && b1 == 2 && c3 < 5) && !(b3 == 4 && b1 == 1 && 3 < c3) &&
    !(b3 == 5 && b1 == 1)
  let tmin1 := max qc (if 5 ≤ c3 then 7 else 6)
  let tmin := if pc ≤ 4 && qc ≤ 5 then max tmin1 (min 12 (3 * c3 + 6 - pc - qc)) else tmin1
  !(ok_b && decide (pc ≤ qc) && decide (tmin ≤ tc) && (pc + qc + tc) % 2 == c3 % 2) ||
  (pc != 3 && (2 ≤ b1 || pc % 2 == 0) &&
    (4 ≤ b3 || !((tc == 6 || tc == 8) && (qc == 3 || qc == 5))) &&
    decide (pc % 2 + (tc + 1) % 2 + (qc + 1) % 2 + (if tc == 7 || (b3 == 3 && tc % 2 == 1) then 2 else 0) ≤ c3 - 2)) ||
  (decide (3 ≤ pc) && (2 ≤ b1 || pc % 2 == 1) && (4 ≤ b3 || tc != 7) &&
    (4 ≤ b3 || !((tc == 6 || tc == 8 || tc == 10) && qc == 4)) &&
    (5 ≤ b3 || !(tc == 7 && qc == 4)) &&
    decide ((pc + 1) % 2 + (tc + 1) % 2 + qc % 2 + (if b3 == 3 && tc % 2 == 1 then 2 else 0) ≤ c3 - 2)) ||
  (decide (3 ≤ pc) && qc != 3 && (2 ≤ b1 || qc % 2 == 0) && tc != 6 &&
    (4 ≤ b3 || !(pc == 4 && (tc == 5 || tc == 7 || tc == 9))) &&
    decide (pc % 2 + tc % 2 + qc % 2 + (if b3 == 3 && tc % 2 == 0 then 2 else 0) ≤ c3 - 2)) ||
  (pc != 3 && (2 ≤ b1 || pc % 2 == 0) && tc != 6 &&
    (4 ≤ b3 || !((tc == 5 || tc == 7 || tc == 9) && qc == 4)) &&
    decide (pc % 2 + tc % 2 + qc % 2 + (if b3 == 3 && tc % 2 == 0 then 2 else 0) ≤ c3 - 2))

private def s2Case2All : Bool :=
  (List.range 4).all (fun i =>
    let c3 := i + 3
    (List.range 3).all (fun j =>
      let b3 := j + 3
      (List.range 2).all (fun k =>
        let b1 := k + 1
        if (b3 == 3 && c3 < 4) || (b3 == 3 && b1 == 1 && c3 != 4) ||
           (b3 == 3 && b1 == 2 && c3 < 5) || (b3 == 4 && b1 == 1 && 3 < c3) ||
           (b3 == 5 && b1 == 1) then true else
        (List.range 5).all (fun l =>
          let pc := l + 2
          (List.range 5).all (fun m =>
            let qc := m + 3
            if !(pc ≤ qc) then true else
            (List.range 8).all (fun n =>
              s2Case2Bool c3 b3 b1 pc qc (n + 6)))))))

private lemma s2Case2Bool_all : s2Case2All = true := by decide +kernel

private def s2Case3Bool (c3 c2 b3 p q : ℕ) : Bool :=
  let d := 3 * c3 + 2 * c2
  let b1 := b3 + c3 - 6
  let t := d - 2 - p - q
  let valid := decide (b3 + c3 = b1 + 6) && decide (1 ≤ b1) && decide (3 * b3 + b1 + 4 ≤ d) &&
    (d - 3 * b3 - b1) % 2 == 0 && decide (p ≤ q) && decide (p + q + 2 ≤ d) && decide (q ≤ t) &&
    !(d == 14 && p == 4 && q == 4)
  !valid ||
  (p != 3 && (2 ≤ b1 || p % 2 == 0) && decide (6 ≤ t) &&
    (4 ≤ b3 || !((t == 6 || t == 8) && (q == 3 || q == 5))) &&
    decide (p % 2 + (t + 1) % 2 + (q + 1) % 2 + (if t == 7 || (b3 == 3 && t % 2 == 1) then 2 else 0) ≤ c3 - 2) &&
    decide ((2 * p - 1) % 3 + (2 * t - 8) % 3 + (2 * q - 2) % 3 ≤ c2)) ||
  (decide (3 ≤ p) && (2 ≤ b1 || p % 2 == 1) && decide (6 ≤ t) && (4 ≤ b3 || t != 7) &&
    (4 ≤ b3 || !((t == 6 || t == 8 || t == 10) && q == 4)) &&
    (5 ≤ b3 || !(t == 7 && q == 4)) &&
    decide ((p + 1) % 2 + (t + 1) % 2 + q % 2 + (if b3 == 3 && t % 2 == 1 then 2 else 0) ≤ c3 - 2) &&
    decide ((2 * p - 2) % 3 + (2 * t - 6) % 3 + (2 * q - 3) % 3 ≤ c2)) ||
  (decide (3 ≤ p) && q != 3 && (2 ≤ b1 || q % 2 == 0) && decide (5 ≤ t) && t != 6 &&
    (4 ≤ b3 || !(p == 4 && (t == 5 || t == 7 || t == 9))) &&
    decide (p % 2 + t % 2 + q % 2 + (if b3 == 3 && t % 2 == 0 then 2 else 0) ≤ c3 - 2) &&
    decide ((2 * p - 3) % 3 + (2 * t - 7) % 3 + (2 * q - 1) % 3 ≤ c2)) ||
  (p != 3 && (2 ≤ b1 || p % 2 == 0) && decide (5 ≤ t) && t != 6 &&
    (4 ≤ b3 || !((t == 5 || t == 7 || t == 9) && q == 4)) &&
    decide (p % 2 + t % 2 + q % 2 + (if b3 == 3 && t % 2 == 0 then 2 else 0) ≤ c3 - 2) &&
    decide ((2 * p - 1) % 3 + (2 * t - 7) % 3 + (2 * q - 3) % 3 ≤ c2))

private def s2Case3All : Bool :=
  (List.range 4).all (fun i =>
    let c3 := i + 3
    (List.range 3).all (fun j =>
      let c2 := j + 1
      let d := 3 * c3 + 2 * c2
      (List.range 5).all (fun k =>
        let b3 := k + 3
        if b3 + c3 < 7 then true else
        let b1 := b3 + c3 - 6
        if 3 * b3 + b1 + 4 > d || (d - 3 * b3 - b1) % 2 != 0 then true else
        (List.range 7).all (fun l =>
          let p := l + 2
          (List.range 9).all (fun m =>
            let q := m + 3
            if p > q || p + q + 2 > d || q > d - 2 - p - q then true else
            s2Case3Bool c3 c2 b3 p q)))))

private lemma s2Case3Bool_all : s2Case3All = true := by decide +kernel

private lemma s2_rep_mod3_t {t : ℕ} (ht7 : 7 ≤ t) : ∃ tc : ℕ,
    7 ≤ tc ∧ tc ≤ 14 ∧ tc % 3 = t % 3 ∧ (12 ≤ t → 12 ≤ tc) ∧ (t < 12 → tc = t) ∧
    (tc = 6 ↔ t = 6) ∧ (tc = 7 ↔ t = 7) ∧ (tc = 8 ↔ t = 8) ∧
    (tc = 9 ↔ t = 9) ∧ (tc = 10 ↔ t = 10) := by
  by_cases h12 : t < 12
  · exact ⟨t, ht7, by omega, rfl, by omega, fun _ => rfl,
      Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
  · exact ⟨12 + t % 3, by omega, by omega, by omega, fun _ => by omega, fun h => by omega,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private lemma s2_rep_mod2_t {t : ℕ} (ht6 : 6 ≤ t) : ∃ tc : ℕ,
    6 ≤ tc ∧ tc ≤ 13 ∧ tc % 2 = t % 2 ∧ (12 ≤ t → 12 ≤ tc) ∧ (t < 12 → tc = t) ∧
    (tc = 6 ↔ t = 6) ∧ (tc = 7 ↔ t = 7) ∧ (tc = 8 ↔ t = 8) ∧
    (tc = 9 ↔ t = 9) ∧ (tc = 10 ↔ t = 10) := by
  by_cases h12 : t < 12
  · exact ⟨t, ht6, by omega, rfl, by omega, fun _ => rfl,
      Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
  · exact ⟨12 + t % 2, by omega, by omega, by omega, fun _ => by omega, fun h => by omega,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private lemma realizable_h1_s2_ex_14 :
    ∃ x y z : Perm (Fin 14),
      fullCycleType x = 4 ::ₘ 4 ::ₘ 4 ::ₘ Multiset.replicate 2 1 ∧
      fullCycleType y = Multiset.replicate 3 3 + Multiset.replicate 2 2 + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate 4 3 + Multiset.replicate 1 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h := chain3_of_3bin_bounds_b2_ge2 (d := 14) (f1 := 4) (f2 := 4) (f3 := 4) (s := 2)
    (B3 := 1) (B2 := 2) (B1 := 1) (C3 := 2) (C2 := 1)
    (s1 := 1) (s2 := 0) (s3 := 1) (del1 := 1) (del2 := -2) (del3 := 1)
    (Or.inl rfl) (Or.inl rfl) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa using h

private lemma realizable_h1_s2_ex_17 :
    ∃ x y z : Perm (Fin 17),
      fullCycleType x = 5 ::ₘ 5 ::ₘ 5 ::ₘ Multiset.replicate 2 1 ∧
      fullCycleType y = Multiset.replicate 4 3 + Multiset.replicate 2 2 + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate 3 3 + Multiset.replicate 4 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h := chain3_of_3bin_bounds_b2_ge2 (d := 17) (f1 := 5) (f2 := 5) (f3 := 5) (s := 2)
    (B3 := 2) (B2 := 2) (B1 := 1) (C3 := 1) (C2 := 4)
    (s1 := 1) (s2 := 0) (s3 := 1) (del1 := 1) (del2 := -2) (del3 := 1)
    (Or.inl rfl) (Or.inl rfl) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa using h

private lemma s2_hi_c3_tmin {d p q t c3 c2 pc qc tc : ℕ}
    (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q) (hc7 : 7 ≤ c3) (hc2 : 1 ≤ c2)
    (hd_a : p + q + t + 2 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hpc_lt : pc - 2 < 6) (hpc_add : pc - 2 + 2 = pc) (hpc_mod : pc % 3 = p % 3)
    (hpc_le4 : pc ≤ 4 → pc = p) (hpc_ge5 : 5 ≤ pc → 5 ≤ p)
    (hqc_lt : qc - 3 < 6) (hqc_add : qc - 3 + 3 = qc) (hqc_mod : qc % 3 = q % 3)
    (hqc3 : qc = 3 ↔ q = 3) (hqc4 : qc = 4 ↔ q = 4) (hqc5 : qc = 5 ↔ q = 5)
    (htc7 : 7 ≤ tc) (htc12 : 12 ≤ t → 12 ≤ tc) (htc_lt12 : t < 12 → tc = t) :
    (if qc ≤ 5 then max qc (min 12 (21 - pc - qc)) else max qc 7) ≤ tc := by
  have hqc_le_q : qc ≤ q := by
    by_cases hq5 : q ≤ 5
    · by_cases h3 : q = 3
      · rw [hqc3.mpr h3]; omega
      · by_cases h4 : q = 4
        · rw [hqc4.mpr h4]; omega
        · have h5 : q = 5 := by omega
          rw [hqc5.mpr h5]; omega
    · clear * - hq5 hqc_lt hqc_add hqc_mod; omega
  have htc_ge_qc : qc ≤ tc := by
    by_cases h12 : 12 ≤ t
    · have := htc12 h12; omega
    · rw [htc_lt12 (by omega)]; omega
  split_ifs with hq5
  · refine max_le htc_ge_qc ?_
    have hq_eq : q = qc := by
      by_cases h3 : qc = 3
      · exact (hqc3.mp h3).trans h3.symm
      · by_cases h4 : qc = 4
        · exact (hqc4.mp h4).trans h4.symm
        · have h5 : qc = 5 := by omega
          exact (hqc5.mp h5).trans h5.symm
    have hp_eq : p = pc := by
      by_cases hp4 : pc ≤ 4
      · exact (hpc_le4 hp4).symm
      · have hp5 : 5 ≤ p := hpc_ge5 (by omega)
        have hp_is5 : p = 5 := by omega
        clear * - hpc_lt hpc_add hpc_mod hp4 hp_is5; omega
    have ht_lb : 21 - pc - qc ≤ t := by clear * - hp_eq hq_eq hc7 hc2 hd_a hd_c; omega
    by_cases h12 : 12 ≤ t
    · have := htc12 h12; omega
    · rw [htc_lt12 (by omega)]; omega
  · exact max_le htc_ge_qc htc7

private lemma s2_cover_hi_c3 {d p q t b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hb3 : 3 ≤ b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hc7 : 7 ≤ c3) (hc2 : 1 ≤ c2) (hc2_3 : c2 ≤ 3)
    (hd_a : p + q + t + 2 = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = b1 + 6) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate 2 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hc3 : 3 ≤ c3 := by omega
  have hb1_2 : 2 ≤ b1 := by omega
  have ht7 : 7 ≤ t := by omega
  obtain ⟨pc, hpc_lt, hpc_add, hpc_mod, hpc2, hpc3, hpc4, hpc_le4, hpc_ge5⟩ := s1_rep_mod3_p hp2
  obtain ⟨qc, hqc_lt, hqc_add, hqc_mod, hqc3, hqc4, hqc5, hqc_ge_p, hqc_ge5⟩ := s1_rep_mod3_q hpq hq3
  obtain ⟨tc, htc7, htc14, htc_mod, htc12, htc_lt12, htc6, htc7', htc8, htc9, htc10⟩ := s2_rep_mod3_t ht7
  have hpc2' : 2 ≤ pc := by omega
  have hqc3' : 3 ≤ qc := by omega
  have hord : (pc ≤ 4 → pc ≤ qc) ∧ (5 ≤ pc → 5 ≤ qc) :=
    ⟨fun h => by rw [hpc_le4 h]; exact hqc_ge_p (by rw [← hpc_le4 h]; exact h),
     fun h => hqc_ge5 (hpc_ge5 h)⟩
  have htmin := s2_hi_c3_tmin hpq hqt hq3 hc7 hc2 hd_a hd_c hpc_lt hpc_add hpc_mod hpc_le4 hpc_ge5
    hqc_lt hqc_add hqc_mod hqc3 hqc4 hqc5 htc7 htc12 htc_lt12
  have hbool : s2Case1Bool c2 (min b3 5) pc qc tc = true := by
    have h0 := s2Case1Bool_all
    dsimp only [s2Case1All] at h0
    have h1 := List.all_eq_true.mp h0 (c2 - 1) (List.mem_range.mpr (by omega))
    rw [show c2 - 1 + 1 = c2 by omega] at h1
    have h2 := List.all_eq_true.mp h1 (min b3 5 - 3) (List.mem_range.mpr (by omega))
    rw [show min b3 5 - 3 + 3 = min b3 5 by omega] at h2
    have h3 := List.all_eq_true.mp h2 (pc - 2) (List.mem_range.mpr hpc_lt)
    rw [hpc_add] at h3
    have h4 := List.all_eq_true.mp h3 (qc - 3) (List.mem_range.mpr hqc_lt)
    rw [hqc_add] at h4
    have hcond : ((decide (pc ≤ 4) && !decide (pc ≤ qc)) || (decide (5 ≤ pc) && !decide (5 ≤ qc))) = false := by
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not, decide_eq_true_eq]
      exact ⟨by by_cases h : pc ≤ 4; exact Or.inr (hord.1 h); exact Or.inl h,
        by by_cases h : 5 ≤ pc; exact Or.inr (hord.2 h); exact Or.inl h⟩
    rw [hcond] at h4; simp only [Bool.false_eq_true, ↓reduceIte] at h4
    have h5 := List.all_eq_true.mp h4 (tc - 7) (List.mem_range.mpr (by omega))
    rwa [show tc - 7 + 7 = tc by omega] at h5
  have hmod_sum : (pc + qc + tc) % 3 = (2 * c2 + 1) % 3 := by
    clear * - hpc_mod hqc_mod htc_mod hd_a hd_c; omega
  have hp3_of : 3 ≤ pc → 3 ≤ p := fun h => by have : p ≠ 2 := mt hpc2.mpr (by omega); omega
  simp only [s2Case1Bool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hbool
  rcases hbool with ((((((h | h) | h) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩) |
      ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩)
  · exact absurd (hord.1 h.1) h.2
  · exact absurd (hord.2 h.1) h.2
  · exact absurd ⟨htmin, hmod_sum⟩ h
  · refine s2_b2ge2_w1_sound hp2 hpq hqt hq3 hb3 hb2 hb1 hc3 hc2 hd_a hd_b hd_c hbc3
      (mt hpc3.mpr h1) (Or.inl hb1_2) (by omega) ?_ (by clear * - hc7; split_ifs <;> omega) ?_
    · exact h2.imp (fun h => by omega) (fun h ⟨ht', hq'⟩ => h ⟨by rcases ht' with rfl | rfl; exact Or.inl (htc6.mpr rfl); exact Or.inr (htc8.mpr rfl),
        by rcases hq' with rfl | rfl; exact Or.inl (hqc3.mpr rfl); exact Or.inr (hqc5.mpr rfl)⟩)
    · rw [mod3_eq_of_mod3 (by omega) (by omega) hpc_mod.symm,
        mod3_eq_of_mod3 (by omega) (by omega) htc_mod.symm,
        mod3_eq_of_mod3 (by omega) (by omega) hqc_mod.symm]; exact h3
  · refine s2_b2ge2_w2_sound (hp3_of h1) hpq hqt hb3 hb2 hb1 hc3 hc2 hd_a hd_b hd_c hbc3
      (Or.inl hb1_2) (by omega) (h2.imp (fun h => by omega) (mt htc7'.mpr))
      ⟨h3.imp (fun h => by omega) (fun h ⟨ht', hq'⟩ => h ⟨by rcases ht' with rfl | rfl | rfl; exact Or.inl (Or.inl (htc6.mpr rfl)); exact Or.inl (Or.inr (htc8.mpr rfl)); exact Or.inr (htc10.mpr rfl), hqc4.mpr hq'⟩),
       h4.imp (fun h => by omega) (fun h ⟨ht', hq'⟩ => h ⟨htc7'.mpr ht', hqc4.mpr hq'⟩)⟩
      (by clear * - hc7; split_ifs <;> omega) ?_
    rw [mod3_eq_of_mod3 (by omega) (by omega) hpc_mod.symm,
      mod3_eq_of_mod3 (by omega) (by omega) htc_mod.symm,
      mod3_eq_of_mod3 (by omega) (by omega) hqc_mod.symm]; exact h5
  · refine s2_b2ge2_w3_sound (hp3_of h1) hpq hqt hb3 hb2 hb1 hc3 hc2 hd_a hd_b hd_c hbc3
      (mt hqc3.mpr h2) (Or.inl hb1_2) (by omega) (mt htc6.mpr h3)
      (h4.imp (fun h => by omega) (fun h ⟨hp', ht'⟩ => h ⟨hpc4.mpr hp',
        by rcases ht' with rfl | rfl | rfl; omega; exact Or.inl (Or.inr (htc7'.mpr rfl)); exact Or.inr (htc9.mpr rfl)⟩))
      (by clear * - hc7; split_ifs <;> omega) ?_
    rw [mod3_eq_of_mod3 (by omega) (by omega) hpc_mod.symm,
      mod3_eq_of_mod3 (by omega) (by omega) htc_mod.symm,
      mod3_eq_of_mod3 (by omega) (by omega) hqc_mod.symm]; exact h5
  · refine s2_b2ge2_w4_sound hp2 hpq hqt hq3 hb3 hb2 hb1 hc3 hc2 hd_a hd_b hd_c hbc3
      (mt hpc3.mpr h1) (Or.inl hb1_2) (by omega) (mt htc6.mpr h2)
      (h3.imp (fun h => by omega) (fun h ⟨ht', hq'⟩ => h ⟨
        by rcases ht' with rfl | rfl | rfl; omega; exact Or.inl (Or.inr (htc7'.mpr rfl)); exact Or.inr (htc9.mpr rfl), hqc4.mpr hq'⟩))
      (by clear * - hc7; split_ifs <;> omega) ?_
    rw [mod3_eq_of_mod3 (by omega) (by omega) hpc_mod.symm,
      mod3_eq_of_mod3 (by omega) (by omega) htc_mod.symm,
      mod3_eq_of_mod3 (by omega) (by omega) hqc_mod.symm]; exact h4

private lemma s2_hi_c2_tmin {d p q t c3 c2 pc qc tc : ℕ}
    (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q) (hc4 : 4 ≤ c2)
    (hd_a : p + q + t + 2 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hpc_lt : pc - 2 < 5) (hpc_add : pc - 2 + 2 = pc)
    (hpc2 : pc = 2 ↔ p = 2) (hpc3 : pc = 3 ↔ p = 3) (hpc4 : pc = 4 ↔ p = 4)
    (hqc_lt : qc - 3 < 5) (hqc_add : qc - 3 + 3 = qc) (hqc_mod : qc % 2 = q % 2)
    (hqc3 : qc = 3 ↔ q = 3) (hqc4 : qc = 4 ↔ q = 4) (hqc5 : qc = 5 ↔ q = 5)
    (htc6 : 6 ≤ tc) (htc12 : 12 ≤ t → 12 ≤ tc) (htc_lt12 : t < 12 → tc = t) (htc6' : tc = 6 ↔ t = 6) :
    (if pc ≤ 4 ∧ qc ≤ 5 then max (max qc (if 5 ≤ c3 then 7 else 6)) (min 12 (3 * c3 + 6 - pc - qc))
      else max qc (if 5 ≤ c3 then 7 else 6)) ≤ tc := by
  have hqc_le_q : qc ≤ q := by
    by_cases hq5 : q ≤ 5
    · by_cases h3 : q = 3
      · rw [hqc3.mpr h3]; omega
      · by_cases h4 : q = 4
        · rw [hqc4.mpr h4]; omega
        · have h5 : q = 5 := by omega
          rw [hqc5.mpr h5]; omega
    · clear * - hq5 hqc_lt hqc_add hqc_mod; omega
  have htc_ge_qc : qc ≤ tc := by
    by_cases h12 : 12 ≤ t
    · have := htc12 h12; omega
    · rw [htc_lt12 (by omega)]; omega
  have hbase : max qc (if 5 ≤ c3 then 7 else 6) ≤ tc := by
    split_ifs with hc5
    · have ht7 : 7 ≤ t := by clear * - hpq hqt hc5 hc4 hd_a hd_c; omega
      exact max_le htc_ge_qc (by have : tc ≠ 6 := mt htc6'.mp (by omega); omega)
    · exact max_le htc_ge_qc htc6
  by_cases h45 : pc ≤ 4 ∧ qc ≤ 5
  · rw [if_pos h45]
    refine max_le hbase ?_
    have hp_eq : p = pc := by
      by_cases h2 : pc = 2
      · exact (hpc2.mp h2).trans h2.symm
      · by_cases h3 : pc = 3
        · exact (hpc3.mp h3).trans h3.symm
        · have h4 : pc = 4 := by clear * - hpc_lt hpc_add h45 h2 h3; omega
          exact (hpc4.mp h4).trans h4.symm
    have hq_eq : q = qc := by
      by_cases h3 : qc = 3
      · exact (hqc3.mp h3).trans h3.symm
      · by_cases h4 : qc = 4
        · exact (hqc4.mp h4).trans h4.symm
        · have h5 : qc = 5 := by clear * - hqc_lt hqc_add h45 h3 h4; omega
          exact (hqc5.mp h5).trans h5.symm
    have ht_lb : 3 * c3 + 6 - pc - qc ≤ t := by clear * - hp_eq hq_eq hc4 hd_a hd_c; omega
    by_cases h12 : 12 ≤ t
    · have := htc12 h12; omega
    · rw [htc_lt12 (by omega)]; omega
  · rw [if_neg h45]; exact hbase

private lemma s2_cover_hi_c2 {d p q t b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q) (ht6 : 6 ≤ t)
    (hb3 : 3 ≤ b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hc3 : 3 ≤ c3) (hc3_6 : c3 ≤ 6) (hc4 : 4 ≤ c2)
    (hd_a : p + q + t + 2 = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = b1 + 6) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate 2 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hc2 : 1 ≤ c2 := by omega
  obtain ⟨pc, hpc_lt, hpc_add, hpc_mod, hpc2, hpc3, hpc4, hpc_le⟩ := s1_rep_mod2_p hp2
  obtain ⟨qc, hqc_lt, hqc_add, hqc_mod, hqc3, hqc4, hqc5, hord⟩ := s1_rep_mod2_q hpq hq3 hpc_le hpc_lt
  obtain ⟨tc, htc6, htc13, htc_mod, htc12, htc_lt12, htc6', htc7', htc8, htc9, htc10⟩ := s2_rep_mod2_t ht6
  have htmin := s2_hi_c2_tmin hpq hqt hq3 hc4 hd_a hd_c hpc_lt hpc_add hpc2 hpc3 hpc4
    hqc_lt hqc_add hqc_mod hqc3 hqc4 hqc5 htc6 htc12 htc_lt12 htc6'
  have hbool : s2Case2Bool c3 (min b3 5) (min b1 2) pc qc tc = true := by
    have h0 := s2Case2Bool_all
    dsimp only [s2Case2All] at h0
    have h1 := List.all_eq_true.mp h0 (c3 - 3) (List.mem_range.mpr (by omega))
    rw [show c3 - 3 + 3 = c3 by omega] at h1
    have h2 := List.all_eq_true.mp h1 (min b3 5 - 3) (List.mem_range.mpr (by omega))
    rw [show min b3 5 - 3 + 3 = min b3 5 by omega] at h2
    have h3 := List.all_eq_true.mp h2 (min b1 2 - 1) (List.mem_range.mpr (by omega))
    rw [show min b1 2 - 1 + 1 = min b1 2 by omega] at h3
    have hcond1 : ((min b3 5 == 3 && decide (c3 < 4)) || (min b3 5 == 3 && min b1 2 == 1 && c3 != 4) ||
        (min b3 5 == 3 && min b1 2 == 2 && decide (c3 < 5)) || (min b3 5 == 4 && min b1 2 == 1 && decide (3 < c3)) ||
        (min b3 5 == 5 && min b1 2 == 1)) = false := by
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> (clear * - hb3 hb1 hc3 hbc3; omega)
    rw [hcond1] at h3; simp only [Bool.false_eq_true, ↓reduceIte] at h3
    have h4 := List.all_eq_true.mp h3 (pc - 2) (List.mem_range.mpr hpc_lt)
    rw [hpc_add] at h4
    have h5 := List.all_eq_true.mp h4 (qc - 3) (List.mem_range.mpr hqc_lt)
    rw [hqc_add] at h5
    have hcond2 : (!decide (pc ≤ qc)) = false := by simp only [Bool.not_eq_false', decide_eq_true_eq]; exact hord
    rw [hcond2] at h5; simp only [Bool.false_eq_true, ↓reduceIte] at h5
    have h6 := List.all_eq_true.mp h5 (tc - 6) (List.mem_range.mpr (by omega))
    rwa [show tc - 6 + 6 = tc by omega] at h6
  have hmod_sum : (pc + qc + tc) % 2 = c3 % 2 := by
    clear * - hpc_mod hqc_mod htc_mod hd_a hd_c; omega
  have hp3_of : 3 ≤ pc → 3 ≤ p := fun h => by have : p ≠ 2 := mt hpc2.mpr (by omega); omega
  have hb3_eq3 : min b3 5 = 3 ↔ b3 = 3 := by omega
  simp only [s2Case2Bool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hbool
  rcases hbool with ((((h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩) |
      ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩) | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩)
  · exfalso; apply h
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hord⟩, ?_⟩, hmod_sum⟩
    · clear * - hb3 hb1 hc3 hbc3; omega
    · clear * - hb3 hb1 hc3 hbc3; omega
    · clear * - hb3 hb1 hc3 hbc3; omega
    · clear * - hb3 hb1 hc3 hbc3; omega
    · clear * - hb3 hb1 hc3 hbc3; omega
    · exact htmin
  · refine s2_b2ge2_w1_sound hp2 hpq hqt hq3 hb3 hb2 hb1 hc3 hc2 hd_a hd_b hd_c hbc3
      (mt hpc3.mpr h1) (h2.imp (fun h => by clear * - h; omega) (fun h => hpc_mod.symm.trans h)) ht6
      (h3.imp (fun h => by clear * - h; omega) (fun h ⟨ht', hq'⟩ => h ⟨by rcases ht' with rfl | rfl; exact Or.inl (htc6'.mpr rfl); exact Or.inr (htc8.mpr rfl),
        by rcases hq' with rfl | rfl; exact Or.inl (hqc3.mpr rfl); exact Or.inr (hqc5.mpr rfl)⟩))
      ?_ (by clear * - hp2 hpq hqt hq3 ht6 hc4 hd_a hd_c; omega)
    rw [← hpc_mod, s1_par_shift_eq htc_mod.symm, s1_par_shift_eq hqc_mod.symm]
    by_cases hb : t = 7 ∨ (b3 = 3 ∧ t % 2 = 1)
    · rw [if_pos hb]; rw [if_pos (by rcases hb with rfl | ⟨rfl, h⟩; exact Or.inl (htc7'.mpr rfl); exact Or.inr ⟨by decide, htc_mod.trans h⟩)] at h4; exact h4
    · rw [if_neg hb]; rw [if_neg (by intro hc; apply hb; rcases hc with hc | ⟨h1', h2'⟩; exact Or.inl (htc7'.mp hc); exact Or.inr ⟨hb3_eq3.mp h1', htc_mod.symm.trans h2'⟩)] at h4; exact h4
  · refine s2_b2ge2_w2_sound (hp3_of h1) hpq hqt hb3 hb2 hb1 hc3 hc2 hd_a hd_b hd_c hbc3
      (h2.imp (fun h => by clear * - h; omega) (fun h => hpc_mod.symm.trans h)) ht6
      (h3.imp (fun h => by clear * - h; omega) (mt htc7'.mpr))
      ⟨h4.imp (fun h => by clear * - h; omega) (fun h ⟨ht', hq'⟩ => h ⟨by rcases ht' with rfl | rfl | rfl; exact Or.inl (Or.inl (htc6'.mpr rfl)); exact Or.inl (Or.inr (htc8.mpr rfl)); exact Or.inr (htc10.mpr rfl), hqc4.mpr hq'⟩),
       h5.imp (fun h => by clear * - h; omega) (fun h ⟨ht', hq'⟩ => h ⟨htc7'.mpr ht', hqc4.mpr hq'⟩)⟩
      ?_ (by clear * - hp2 hpq hqt hq3 ht6 hc4 hd_a hd_c; omega)
    rw [s1_par_shift_eq hpc_mod.symm, s1_par_shift_eq htc_mod.symm, ← hqc_mod]
    by_cases hb : b3 = 3 ∧ t % 2 = 1
    · rw [if_pos hb]; rw [if_pos ⟨hb3_eq3.mpr hb.1, htc_mod.trans hb.2⟩] at h6; exact h6
    · rw [if_neg hb]; rw [if_neg (fun ⟨h1', h2'⟩ => hb ⟨hb3_eq3.mp h1', htc_mod.symm.trans h2'⟩)] at h6; exact h6
  · refine s2_b2ge2_w3_sound (hp3_of h1) hpq hqt hb3 hb2 hb1 hc3 hc2 hd_a hd_b hd_c hbc3
      (mt hqc3.mpr h2) (h3.imp (fun h => by clear * - h; omega) (fun h => hqc_mod.symm.trans h)) (by clear * - ht6; omega) (mt htc6'.mpr h4)
      (h5.imp (fun h => by clear * - h; omega) (fun h ⟨hp', ht'⟩ => h ⟨hpc4.mpr hp',
        by rcases ht' with rfl | rfl | rfl; (clear * - ht6; omega); exact Or.inl (Or.inr (htc7'.mpr rfl)); exact Or.inr (htc9.mpr rfl)⟩))
      ?_ (by clear * - hp2 hpq hqt hq3 ht6 hc4 hd_a hd_c; omega)
    rw [← hpc_mod, ← htc_mod, ← hqc_mod]
    by_cases hb : b3 = 3 ∧ tc % 2 = 0
    · rw [if_pos hb]; rw [if_pos ⟨hb3_eq3.mpr hb.1, hb.2⟩] at h6; exact h6
    · rw [if_neg hb]; rw [if_neg (fun ⟨h1', h2'⟩ => hb ⟨hb3_eq3.mp h1', h2'⟩)] at h6; exact h6
  · refine s2_b2ge2_w4_sound hp2 hpq hqt hq3 hb3 hb2 hb1 hc3 hc2 hd_a hd_b hd_c hbc3
      (mt hpc3.mpr h1) (h2.imp (fun h => by clear * - h; omega) (fun h => hpc_mod.symm.trans h)) (by clear * - ht6; omega) (mt htc6'.mpr h3)
      (h4.imp (fun h => by clear * - h; omega) (fun h ⟨ht', hq'⟩ => h ⟨
        by rcases ht' with rfl | rfl | rfl; (clear * - ht6; omega); exact Or.inl (Or.inr (htc7'.mpr rfl)); exact Or.inr (htc9.mpr rfl), hqc4.mpr hq'⟩))
      ?_ (by clear * - hp2 hpq hqt hq3 ht6 hc4 hd_a hd_c; omega)
    rw [← hpc_mod, ← htc_mod, ← hqc_mod]
    by_cases hb : b3 = 3 ∧ tc % 2 = 0
    · rw [if_pos hb]; rw [if_pos ⟨hb3_eq3.mpr hb.1, hb.2⟩] at h5; exact h5
    · rw [if_neg hb]; rw [if_neg (fun ⟨h1', h2'⟩ => hb ⟨hb3_eq3.mp h1', h2'⟩)] at h5; exact h5

private lemma s2_cover_small {d p q t b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hb3 : 3 ≤ b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hc3 : 3 ≤ c3) (hc3_6 : c3 ≤ 6) (hc2 : 1 ≤ c2) (hc2_3 : c2 ≤ 3)
    (hd_a : p + q + t + 2 = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = b1 + 6) (hex14 : ¬ (d = 14 ∧ p = 4 ∧ q = 4)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate 2 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbool : s2Case3Bool c3 c2 b3 p q = true := by
    have h0 := s2Case3Bool_all
    dsimp only [s2Case3All] at h0
    have h1 := List.all_eq_true.mp h0 (c3 - 3) (List.mem_range.mpr (by omega))
    rw [show c3 - 3 + 3 = c3 by omega] at h1
    have h2 := List.all_eq_true.mp h1 (c2 - 1) (List.mem_range.mpr (by omega))
    rw [show c2 - 1 + 1 = c2 by omega, hd_c] at h2
    have h3 := List.all_eq_true.mp h2 (b3 - 3) (List.mem_range.mpr (by omega))
    rw [show b3 - 3 + 3 = b3 by omega, if_neg (by omega), show b3 + c3 - 6 = b1 by omega] at h3
    have hcond1 : (decide (3 * b3 + b1 + 4 > d) || (d - 3 * b3 - b1) % 2 != 0) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]; omega
    rw [hcond1] at h3; simp only [Bool.false_eq_true, ↓reduceIte] at h3
    have h4 := List.all_eq_true.mp h3 (p - 2) (List.mem_range.mpr (by omega))
    rw [show p - 2 + 2 = p by omega] at h4
    have h5 := List.all_eq_true.mp h4 (q - 3) (List.mem_range.mpr (by omega))
    rw [show q - 3 + 3 = q by omega] at h5
    have hcond2 : (decide (p > q) || decide (p + q + 2 > d) || decide (q > d - 2 - p - q)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hcond2] at h5; simp only [Bool.false_eq_true, ↓reduceIte] at h5
    exact h5
  have hb1_eq : b3 + c3 - 6 = b1 := by omega
  have ht_eq : d - 2 - p - q = t := by omega
  simp only [s2Case3Bool, hd_c, hb1_eq, ht_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, or_assoc] at hbool
  rcases hbool with (h | ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ |
      ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ |
      ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ |
      ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩)
  · exact absurd ⟨⟨⟨⟨⟨⟨⟨hbc3, hb1⟩, by omega⟩, by omega⟩, hpq⟩, by omega⟩, hqt⟩, fun ⟨⟨a, b⟩, c⟩ => hex14 ⟨a, b, c⟩⟩ h
  · exact s2_b2ge2_w1_sound hp2 hpq hqt hq3 hb3 hb2 hb1 hc3 hc2 hd_a hd_b hd_c hbc3
      h1 h2 h3 h4 (by simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using h5) h6
  · exact s2_b2ge2_w2_sound h1 hpq hqt hb3 hb2 hb1 hc3 hc2 hd_a hd_b hd_c hbc3
      h2 h3 h4 ⟨h5, h6⟩ (by simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using h7) h8
  · exact s2_b2ge2_w3_sound h1 hpq hqt hb3 hb2 hb1 hc3 hc2 hd_a hd_b hd_c hbc3
      h2 h3 h4 h5 h6 (by simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using h7) h8
  · exact s2_b2ge2_w4_sound hp2 hpq hqt hq3 hb3 hb2 hb1 hc3 hc2 hd_a hd_b hd_c hbc3
      h1 h2 h3 h4 h5 (by simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using h6) h7

/-- Complete `s = 2, b2 ≥ 2` solver (all `3 ≤ b3`, `3 ≤ c3`, `1 ≤ b1`, `1 ≤ c2`). -/
private lemma realizable_h1_s2_b2_ge2 {d p q t b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hb3 : 3 ≤ b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hc3 : 3 ≤ c3) (hc2 : 1 ≤ c2)
    (hd_a : p + q + t + 2 = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = b1 + 6) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate 2 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hex14 : d = 14 ∧ p = 4 ∧ q = 4
  · rcases hex14 with ⟨rfl, rfl, rfl⟩
    have ht4 : t = 4 := by omega
    have hb3_3 : b3 = 3 := by omega
    have hb2_2 : b2 = 2 := by omega
    have hb1_1 : b1 = 1 := by omega
    have hc3_4 : c3 = 4 := by omega
    have hc2_1 : c2 = 1 := by omega
    subst ht4; subst hb3_3; subst hb2_2; subst hb1_1; subst hc3_4; subst hc2_1
    exact realizable_h1_s2_ex_14
  by_cases hex17 : d = 17 ∧ p = 5 ∧ q = 5 ∧ t = 5 ∧ 4 ≤ c2
  · rcases hex17 with ⟨rfl, rfl, rfl, rfl, hc4⟩
    have hb3_4 : b3 = 4 := by clear * - hb3 hb2 hb1 hc3 hc4 hd_b hd_c hbc3; omega
    have hb2_2 : b2 = 2 := by clear * - hb3_4 hb2 hb1 hc3 hc4 hd_b hd_c hbc3; omega
    have hb1_1 : b1 = 1 := by clear * - hb3_4 hb2_2 hb1 hc3 hc4 hd_b hd_c hbc3; omega
    have hc3_3 : c3 = 3 := by clear * - hc3 hc4 hd_c; omega
    have hc2_4 : c2 = 4 := by clear * - hc3_3 hd_c; omega
    subst hb3_4; subst hb2_2; subst hb1_1; subst hc3_3; subst hc2_4
    exact realizable_h1_s2_ex_17
  by_cases hc7 : 7 ≤ c3
  · by_cases hc4 : 4 ≤ c2
    · have hb1_2 : 2 ≤ b1 := by omega
      have ht9 : 9 ≤ t := by omega
      by_cases hp3' : p = 3
      · refine s2_b2ge2_w2_sound (by omega) hpq hqt hb3 hb2 hb1 hc3 hc2 hd_a hd_b hd_c hbc3
          (Or.inl hb1_2) (by omega) (Or.inr (by omega)) ⟨Or.inr ?_, Or.inr (fun ⟨ht', _⟩ => by clear * - ht9 ht'; omega)⟩
          (by clear * - hc7; split_ifs <;> omega) (by clear * - hp2 hpq hqt hq3 ht9 hc4 hd_a hd_c; omega)
        rintro ⟨ht', hq4⟩; clear * - hp3' ht' hq4 hc7 hc4 hd_a hd_c; omega
      · exact s2_b2ge2_w1_sound hp2 hpq hqt hq3 hb3 hb2 hb1 hc3 hc2 hd_a hd_b hd_c hbc3
          hp3' (Or.inl hb1_2) (by omega) (Or.inr (fun ⟨ht', _⟩ => by clear * - ht9 ht'; omega))
          (by clear * - hc7; split_ifs <;> omega) (by clear * - hp2 hpq hqt hq3 ht9 hc4 hd_a hd_c; omega)
    · exact s2_cover_hi_c3 hp2 hpq hqt hq3 hb3 hb2 hb1 hc7 hc2 (by omega) hd_a hd_b hd_c hbc3
  · by_cases hc4 : 4 ≤ c2
    · have ht6 : 6 ≤ t := by
        by_contra hlt
        have ht5 : t = 5 := by clear * - hp2 hpq hqt hq3 hc3 hc4 hd_a hd_c hlt; omega
        have hp5 : p = 5 := by clear * - hp2 hpq hqt hq3 hc3 hc4 hd_a hd_c ht5; omega
        have hq5 : q = 5 := by clear * - hp2 hpq hqt hq3 hc3 hc4 hd_a hd_c ht5; omega
        exact hex17 ⟨by omega, hp5, hq5, ht5, hc4⟩
      exact s2_cover_hi_c2 hp2 hpq hqt hq3 ht6 hb3 hb2 hb1 hc3 (by omega) hc4 hd_a hd_b hd_c hbc3
    · exact s2_cover_small hp2 hpq hqt hq3 hb3 hb2 hb1 hc3 (by omega) hc2 (by omega) hd_a hd_b hd_c hbc3 hex14

-- =====================================================================
-- Section 4B: Finite `Nat` Kernel Checker for `s ∈ {3, 4, 5}, d ≤ 30`
-- =====================================================================

-- Pure-Nat exact evaluator of `binL` and `binR` for Mode 1 and Mode 3 bins (when `N ≥ 2` for E=1).

private def binLNat (N Aplus1 Eplus1 mn B3 s : ℕ) : ℕ :=
  let l1 := if N + Aplus1 ≤ s + 1 then 0 else (N + Aplus1 - s) / 2
  let w := N + s + 1 - Eplus1
  let l2 := (w + 2) / 3
  let l3 := if w ≤ B3 then 0 else (w - B3 + 1) / 2
  max (max mn l1) (max l2 l3)

private def binRNat (N Aplus1 Eplus1 mx B1 s : ℕ) : ℕ :=
  let r1 := (2 * N + Aplus1 - 1 - s) / 3
  let w := N + s + 1 - Eplus1
  let r3 := (w + B1) / 2
  min (min mx r1) (min w r3)

private lemma binLNat_eq {N Aplus1 Eplus1 mn B3 s : ℕ}
    (hAE : (Aplus1 = 2 ∧ Eplus1 = 1 ∧ mn = 1 ∧ 1 ≤ N) ∨
           (Aplus1 = 1 ∧ Eplus1 = 1 ∧ mn = 0 ∧ 1 ≤ N) ∨
           (Aplus1 = 1 ∧ Eplus1 = 2 ∧ mn = 0 ∧ 2 ≤ N) ∨
           (Aplus1 = 0 ∧ Eplus1 = 2 ∧ mn = 0 ∧ 2 ≤ N)) :
    (binLNat N Aplus1 Eplus1 mn B3 s : ℤ) =
      binL (N : ℤ) ((Aplus1 : ℤ) - 1) ((Eplus1 : ℤ) - 1) (mn : ℤ) (B3 : ℤ) (s : ℤ) := by
  dsimp only [binLNat, binL]
  rcases hAE with ⟨rfl, rfl, rfl, hN⟩ | ⟨rfl, rfl, rfl, hN⟩ | ⟨rfl, rfl, rfl, hN⟩ | ⟨rfl, rfl, rfl, hN⟩ <;>
    (split_ifs <;> omega)

private lemma binRNat_eq {N Aplus1 Eplus1 mx B1 s : ℕ}
    (hAE : (Aplus1 = 2 ∧ Eplus1 = 1 ∧ mx = N ∧ 1 ≤ N) ∨
           (Aplus1 = 1 ∧ Eplus1 = 1 ∧ mx = N ∧ 1 ≤ N) ∨
           (Aplus1 = 1 ∧ Eplus1 = 2 ∧ mx = N - 1 ∧ 2 ≤ N) ∨
           (Aplus1 = 0 ∧ Eplus1 = 2 ∧ mx = N - 1 ∧ 2 ≤ N))
    (hs : s ≤ 2 * N + Aplus1 - 1) :
    (binRNat N Aplus1 Eplus1 mx B1 s : ℤ) =
      binR (N : ℤ) ((Aplus1 : ℤ) - 1) ((Eplus1 : ℤ) - 1) (mx : ℤ) (B1 : ℤ) (s : ℤ) := by
  dsimp only [binRNat, binR]
  rcases hAE with ⟨rfl, rfl, rfl, hN⟩ | ⟨rfl, rfl, rfl, hN⟩ | ⟨rfl, rfl, rfl, hN⟩ | ⟨rfl, rfl, rfl, hN⟩ <;>
    omega

private def s345PtM1 (p q t B3 B1 nB s1 s2 s3 : ℕ) : Bool :=
  decide (s1 ≤ 2 * p - 1) && decide (s2 ≤ 2 * (t - 3)) && decide (s3 ≤ 2 * (q - 1)) &&
  let l1 := binLNat (p - 1) 2 1 1 B3 s1
  let r1 := binRNat (p - 1) 2 1 (p - 1) B1 s1
  let l2 := binLNat (t - 3) 1 1 0 B3 s2
  let r2 := binRNat (t - 3) 1 1 (t - 3) B1 s2
  let l3 := binLNat (q - 1) 1 2 0 B3 s3
  let r3 := binRNat (q - 1) 1 2 (q - 2) B1 s3
  decide (l1 ≤ r1) && decide (l2 ≤ r2) && decide (l3 ≤ r3) &&
  decide (l1 + l2 + l3 ≤ nB) && decide (nB ≤ r1 + r2 + r3)

private def s345PtM3 (p q t B3 B1 nB s1 s2 s3 : ℕ) : Bool :=
  decide (5 ≤ t) &&
  decide (s1 ≤ 2 * p - 1) && decide (s2 + 1 ≤ 2 * (t - 3)) && decide (s3 ≤ 2 * q - 1) &&
  let l1 := binLNat (p - 1) 2 1 1 B3 s1
  let r1 := binRNat (p - 1) 2 1 (p - 1) B1 s1
  let l2 := binLNat (t - 3) 0 2 0 B3 s2
  let r2 := binRNat (t - 3) 0 2 (t - 4) B1 s2
  let l3 := binLNat (q - 1) 2 1 1 B3 s3
  let r3 := binRNat (q - 1) 2 1 (q - 1) B1 s3
  decide (l1 ≤ r1) && decide (l2 ≤ r2) && decide (l3 ≤ r3) &&
  decide (l1 + l2 + l3 ≤ nB) && decide (nB ≤ r1 + r2 + r3)

private def s345SearchOk (p q t s B3 B1 nB : ℕ) : Bool :=
  (List.range (s + 1)).any (fun s1 =>
    (List.range (s + 1 - s1)).any (fun s3 =>
      let s2 := s - s1 - s3
      s345PtM1 p q t B3 B1 nB s1 s2 s3 || s345PtM3 p q t B3 B1 nB s1 s2 s3))

private def s345CheckS (s : ℕ) : Bool :=
  (List.range (10 - (s + 1))).all (fun ic3 =>
    let c3 := ic3 + (s + 1)
    (List.range ((30 - 3 * c3) / 2)).all (fun ic2 =>
      let c2 := ic2 + 1
      let d := 3 * c3 + 2 * c2
      (List.range (10 - (s + 1))).all (fun ib3 =>
        let b3 := ib3 + (s + 1)
        if b3 + c3 < 2 * s + 3 then true else
        let b1 := b3 + c3 - (2 * s + 2)
        if 3 * b3 + b1 + 4 > d || (d - 3 * b3 - b1) % 2 != 0 then true else
        let b2 := (d - 3 * b3 - b1) / 2
        let nB := b3 - 2 + b2 + b1
        (List.range ((d - s) / 3 - 1)).all (fun ip =>
          let p := ip + 2
          let q0 := max 3 p
          (List.range ((d - s - p) / 2 + 1 - q0)).all (fun iq =>
            let q := iq + q0
            s345SearchOk p q (d - s - p - q) s (b3 - 2) b1 nB)))))

private lemma s345CheckS_3 : s345CheckS 3 = true := by decide +kernel

private lemma s345CheckS_4 : s345CheckS 4 = true := by decide +kernel

private lemma s345CheckS_5 : s345CheckS 5 = true := by decide +kernel

private lemma s345_search_extract {d p q t s b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hs3 : 3 ≤ s) (hs5 : s ≤ 5) (hd30 : d ≤ 30)
    (hsb3 : s < b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hsc3 : s < c3) (hc2 : 1 ≤ c2)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = 2 * s + b1 + 2) :
    s345SearchOk p q t s (b3 - 2) b1 (b3 - 2 + b2 + b1) = true := by
  have hck : s345CheckS s = true := by
    rcases (show s = 3 ∨ s = 4 ∨ s = 5 by omega) with rfl | rfl | rfl
    · exact s345CheckS_3
    · exact s345CheckS_4
    · exact s345CheckS_5
  dsimp only [s345CheckS] at hck
  have h1 := List.all_eq_true.mp hck (c3 - (s + 1)) (List.mem_range.mpr (by omega))
  rw [show c3 - (s + 1) + (s + 1) = c3 by omega] at h1
  have h2 := List.all_eq_true.mp h1 (c2 - 1) (List.mem_range.mpr (by omega))
  rw [show c2 - 1 + 1 = c2 by omega, hd_c] at h2
  have h3 := List.all_eq_true.mp h2 (b3 - (s + 1)) (List.mem_range.mpr (by omega))
  rw [show b3 - (s + 1) + (s + 1) = b3 by omega] at h3
  rw [if_neg (by omega)] at h3
  rw [show b3 + c3 - (2 * s + 2) = b1 by omega] at h3
  have hcond_f : (decide (3 * b3 + b1 + 4 > d) || (d - 3 * b3 - b1) % 2 != 0) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]; omega
  rw [hcond_f] at h3; simp only [Bool.false_eq_true, ↓reduceIte] at h3
  rw [show (d - 3 * b3 - b1) / 2 = b2 by omega] at h3
  have h4 := List.all_eq_true.mp h3 (p - 2) (List.mem_range.mpr (by omega))
  rw [show p - 2 + 2 = p by omega] at h4
  have h5 := List.all_eq_true.mp h4 (q - max 3 p) (List.mem_range.mpr (by omega))
  rwa [show q - max 3 p + max 3 p = q by omega, show d - s - p - q = t by omega] at h5

private lemma s345_m1_sound {d p q t s b3 b2 b1 c3 c2 s1 s2 s3 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (hs3 : 3 ≤ s)
    (hsb3 : s < b3) (hb2 : 2 ≤ b2) (_hb1 : 1 ≤ b1) (hsc3 : s < c3)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = 2 * s + b1 + 2) (hs_sum : s1 + s2 + s3 = s)
    (hm1 : s345PtM1 p q t (b3 - 2) b1 (b3 - 2 + b2 + b1) s1 s2 s3 = true) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  simp only [s345PtM1, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hm1
  rcases hm1 with ⟨hs1b, hs2b, hs3b, h1, h2, h3, hFL, hFR⟩
  have ht4 : 4 ≤ t := by omega
  have hl1 := binLNat_eq (N := p - 1) (Aplus1 := 2) (Eplus1 := 1) (mn := 1) (B3 := b3 - 2) (s := s1) (Or.inl ⟨rfl, rfl, rfl, by omega⟩)
  have hr1 := binRNat_eq (N := p - 1) (Aplus1 := 2) (Eplus1 := 1) (mx := p - 1) (B1 := b1) (s := s1) (Or.inl ⟨rfl, rfl, rfl, by omega⟩) (by omega)
  have hl2 := binLNat_eq (N := t - 3) (Aplus1 := 1) (Eplus1 := 1) (mn := 0) (B3 := b3 - 2) (s := s2) (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega⟩))
  have hr2 := binRNat_eq (N := t - 3) (Aplus1 := 1) (Eplus1 := 1) (mx := t - 3) (B1 := b1) (s := s2) (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega⟩)) (by omega)
  have hl3 := binLNat_eq (N := q - 1) (Aplus1 := 1) (Eplus1 := 2) (mn := 0) (B3 := b3 - 2) (s := s3) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega⟩)))
  have hr3 := binRNat_eq (N := q - 1) (Aplus1 := 1) (Eplus1 := 2) (mx := q - 2) (B1 := b1) (s := s3) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega, by omega⟩))) (by omega)
  have hb1' : binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (s1 : ℤ) ≤ binR ((p - 1 : ℕ) : ℤ) 1 0 ((p - 1 : ℕ) : ℤ) (b1 : ℤ) (s1 : ℤ) := by
    norm_num at hl1 hr1; rw [← hl1, ← hr1]; exact_mod_cast h1
  have hb2' : binL ((t - 3 : ℕ) : ℤ) 0 0 0 ((b3 - 2 : ℕ) : ℤ) (s2 : ℤ) ≤ binR ((t - 3 : ℕ) : ℤ) 0 0 ((t - 3 : ℕ) : ℤ) (b1 : ℤ) (s2 : ℤ) := by
    norm_num at hl2 hr2; rw [← hl2, ← hr2]; exact_mod_cast h2
  have hb3' : binL ((q - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) (s3 : ℤ) ≤ binR ((q - 1 : ℕ) : ℤ) 0 1 ((q - 2 : ℕ) : ℤ) (b1 : ℤ) (s3 : ℤ) := by
    norm_num at hl3 hr3; rw [← hl3, ← hr3]; exact_mod_cast h3
  have hbFL : binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (s1 : ℤ) +
      binL ((t - 3 : ℕ) : ℤ) 0 0 0 ((b3 - 2 : ℕ) : ℤ) (s2 : ℤ) +
      binL ((q - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) (s3 : ℤ) ≤ (((b3 - 2) + b2 + b1 : ℕ) : ℤ) := by
    norm_num at hl1 hl2 hl3; rw [← hl1, ← hl2, ← hl3]; exact_mod_cast hFL
  have hbFR : (((b3 - 2) + b2 + b1 : ℕ) : ℤ) ≤
      binR ((p - 1 : ℕ) : ℤ) 1 0 ((p - 1 : ℕ) : ℤ) (b1 : ℤ) (s1 : ℤ) +
      binR ((t - 3 : ℕ) : ℤ) 0 0 ((t - 3 : ℕ) : ℤ) (b1 : ℤ) (s2 : ℤ) +
      binR ((q - 1 : ℕ) : ℤ) 0 1 ((q - 2 : ℕ) : ℤ) (b1 : ℤ) (s3 : ℤ) := by
    norm_num at hr1 hr2 hr3; rw [← hr1, ← hr2, ← hr3]; exact_mod_cast hFR
  have hcp : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  have hct : ((t - 3 : ℕ) : ℤ) = (t : ℤ) - 3 := by omega
  have hcq : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have hcq2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
  have har : 3 ≤ t ∧ 2 ≤ q ∧ p + t + q + s = d ∧
      (p - 1) + (t - 3) + (q - 1) = ((b3 - 2) + b2 + b1) + ((c3 - 2) + c2) ∧
      2 * (s : ℤ) = ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) + ((c3 - 2 : ℕ) : ℤ) + 2 ∧
      2 * ((((b3 - 2 : ℕ) + b2 + b1 : ℕ) : ℤ) - (((c3 - 2 : ℕ) + c2 : ℕ) : ℤ)) =
        ((c3 - 2 : ℕ) : ℤ) - (((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ)) := by
    clear * - hp2 hq3 ht4 hs3 hsb3 hb2 hsc3 hd_a hd_b hd_c hbc3; omega
  rcases chain3_of_3bin_bounds_b2_ge2 (d := d) (f1 := p) (f2 := t) (f3 := q) (s := s)
      (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2)
      (s1 := s1) (s2 := s2) (s3 := s3) (del1 := 1) (del2 := 0) (del3 := -1)
      (Or.inl rfl) (Or.inr rfl) (by norm_num) hp2 har.1 har.2.1 hb2
      har.2.2.1 hs_sum har.2.2.2.1
      (by simpa using har.2.2.2.2.1) (by simpa using har.2.2.2.2.2)
      (by simpa [hcp] using hb1') (by simpa [hct] using hb2') (by simpa [hcq, hcq2] using hb3')
      (by simpa [hcp, hct, hcq] using hbFL) (by simpa [hcp, hct, hcq, hcq2] using hbFR) with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hx]; exact congrArg (p ::ₘ ·) (Multiset.cons_swap t q _)
  · rw [hy, show b3 - 2 + 2 = b3 by omega]
  · rw [hz, show c3 - 2 + 2 = c3 by omega]

private lemma s345_m3_sound {d p q t s b3 b2 b1 c3 c2 s1 s2 s3 : ℕ}
    (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hs3 : 3 ≤ s)
    (hsb3 : s < b3) (hb2 : 2 ≤ b2) (_hb1 : 1 ≤ b1) (hsc3 : s < c3)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = 2 * s + b1 + 2) (hs_sum : s1 + s2 + s3 = s)
    (hm3 : s345PtM3 p q t (b3 - 2) b1 (b3 - 2 + b2 + b1) s1 s2 s3 = true) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  simp only [s345PtM3, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hm3
  rcases hm3 with ⟨ht5, hs1b, hs2b, hs3b, h1, h2, h3, hFL, hFR⟩
  have hl1 := binLNat_eq (N := p - 1) (Aplus1 := 2) (Eplus1 := 1) (mn := 1) (B3 := b3 - 2) (s := s1) (Or.inl ⟨rfl, rfl, rfl, by omega⟩)
  have hr1 := binRNat_eq (N := p - 1) (Aplus1 := 2) (Eplus1 := 1) (mx := p - 1) (B1 := b1) (s := s1) (Or.inl ⟨rfl, rfl, rfl, by omega⟩) (by omega)
  have hl2 := binLNat_eq (N := t - 3) (Aplus1 := 0) (Eplus1 := 2) (mn := 0) (B3 := b3 - 2) (s := s2) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, by omega⟩)))
  have hr2 := binRNat_eq (N := t - 3) (Aplus1 := 0) (Eplus1 := 2) (mx := t - 4) (B1 := b1) (s := s2) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega, by omega⟩))) (by omega)
  have hl3 := binLNat_eq (N := q - 1) (Aplus1 := 2) (Eplus1 := 1) (mn := 1) (B3 := b3 - 2) (s := s3) (Or.inl ⟨rfl, rfl, rfl, by omega⟩)
  have hr3 := binRNat_eq (N := q - 1) (Aplus1 := 2) (Eplus1 := 1) (mx := q - 1) (B1 := b1) (s := s3) (Or.inl ⟨rfl, rfl, rfl, by omega⟩) (by omega)
  have hb1' : binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (s1 : ℤ) ≤ binR ((p - 1 : ℕ) : ℤ) 1 0 ((p - 1 : ℕ) : ℤ) (b1 : ℤ) (s1 : ℤ) := by
    norm_num at hl1 hr1; rw [← hl1, ← hr1]; exact_mod_cast h1
  have hb2' : binL ((t - 3 : ℕ) : ℤ) (-1) 1 0 ((b3 - 2 : ℕ) : ℤ) (s2 : ℤ) ≤ binR ((t - 3 : ℕ) : ℤ) (-1) 1 ((t - 4 : ℕ) : ℤ) (b1 : ℤ) (s2 : ℤ) := by
    norm_num at hl2 hr2; rw [← hl2, ← hr2]; exact_mod_cast h2
  have hb3' : binL ((q - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (s3 : ℤ) ≤ binR ((q - 1 : ℕ) : ℤ) 1 0 ((q - 1 : ℕ) : ℤ) (b1 : ℤ) (s3 : ℤ) := by
    norm_num at hl3 hr3; rw [← hl3, ← hr3]; exact_mod_cast h3
  have hbFL : binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (s1 : ℤ) +
      binL ((t - 3 : ℕ) : ℤ) (-1) 1 0 ((b3 - 2 : ℕ) : ℤ) (s2 : ℤ) +
      binL ((q - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (s3 : ℤ) ≤ (((b3 - 2) + b2 + b1 : ℕ) : ℤ) := by
    norm_num at hl1 hl2 hl3; rw [← hl1, ← hl2, ← hl3]; exact_mod_cast hFL
  have hbFR : (((b3 - 2) + b2 + b1 : ℕ) : ℤ) ≤
      binR ((p - 1 : ℕ) : ℤ) 1 0 ((p - 1 : ℕ) : ℤ) (b1 : ℤ) (s1 : ℤ) +
      binR ((t - 3 : ℕ) : ℤ) (-1) 1 ((t - 4 : ℕ) : ℤ) (b1 : ℤ) (s2 : ℤ) +
      binR ((q - 1 : ℕ) : ℤ) 1 0 ((q - 1 : ℕ) : ℤ) (b1 : ℤ) (s3 : ℤ) := by
    norm_num at hr1 hr2 hr3; rw [← hr1, ← hr2, ← hr3]; exact_mod_cast hFR
  have hcp : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  have hct : ((t - 3 : ℕ) : ℤ) = (t : ℤ) - 3 := by omega
  have hct4 : ((t - 4 : ℕ) : ℤ) = (t : ℤ) - 3 - 1 := by omega
  have hcq : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have har : 3 ≤ t ∧ 2 ≤ q ∧ p + t + q + s = d ∧
      (p - 1) + (t - 3) + (q - 1) = ((b3 - 2) + b2 + b1) + ((c3 - 2) + c2) ∧
      2 * (s : ℤ) = ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) + ((c3 - 2 : ℕ) : ℤ) + 2 ∧
      2 * ((((b3 - 2 : ℕ) + b2 + b1 : ℕ) : ℤ) - (((c3 - 2 : ℕ) + c2 : ℕ) : ℤ)) =
        ((c3 - 2 : ℕ) : ℤ) - (((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ)) := by
    clear * - hp2 hq3 ht5 hs3 hsb3 hb2 hsc3 hd_a hd_b hd_c hbc3; omega
  rcases chain3_of_3bin_bounds_b2_ge2 (d := d) (f1 := p) (f2 := t) (f3 := q) (s := s)
      (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2)
      (s1 := s1) (s2 := s2) (s3 := s3) (del1 := 1) (del2 := -2) (del3 := 1)
      (Or.inl rfl) (Or.inl rfl) (by norm_num) hp2 har.1 har.2.1 hb2
      har.2.2.1 hs_sum har.2.2.2.1
      (by simpa using har.2.2.2.2.1) (by simpa using har.2.2.2.2.2)
      (by simpa [hcp] using hb1') (by simpa [hct, hct4] using hb2') (by simpa [hcq] using hb3')
      (by simpa [hcp, hct, hcq] using hbFL) (by simpa [hcp, hct, hct4, hcq] using hbFR) with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hx]; exact congrArg (p ::ₘ ·) (Multiset.cons_swap t q _)
  · rw [hy, show b3 - 2 + 2 = b3 by omega]
  · rw [hz, show c3 - 2 + 2 = c3 by omega]

private lemma realizable_h1_s345_small_d {d p q t s b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hs3 : 3 ≤ s) (hs5 : s ≤ 5) (hd30 : d ≤ 30)
    (hsb3 : s < b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hsc3 : s < c3) (hc2 : 1 ≤ c2)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = 2 * s + b1 + 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hsearch := s345_search_extract hp2 hpq hqt hq3 hs3 hs5 hd30 hsb3 hb2 hb1 hsc3 hc2 hd_a hd_b hd_c hbc3
  rcases List.any_eq_true.mp hsearch with ⟨s1, hs1_mem, hinner⟩
  rcases List.any_eq_true.mp hinner with ⟨s3, hs3_mem, hpt⟩
  have hs1_le : s1 ≤ s := by have := List.mem_range.mp hs1_mem; omega
  have hs3_le : s3 ≤ s - s1 := by have := List.mem_range.mp hs3_mem; omega
  have hs_sum : s1 + (s - s1 - s3) + s3 = s := by omega
  rcases (Bool.or_eq_true _ _).mp hpt with hm1 | hm3
  · exact s345_m1_sound hp2 hpq hq3 hqt hs3 hsb3 hb2 hb1 hsc3 hd_a hd_b hd_c hbc3 hs_sum hm1
  · exact s345_m3_sound hp2 hq3 hs3 hsb3 hb2 hb1 hsc3 hd_a hd_b hd_c hbc3 hs_sum hm3

private lemma small_pq_const_bin {N A E mn mx B3 B1 s c : ℤ}
    (h1 : binL N A E mn B3 s = c) (h2 : binR N A E mx B1 s = c) :
    binL N A E mn B3 s ≤ binR N A E mx B1 s := by rw [h1, h2]

private lemma small_pq_mode3_wrap {d p q t s b3 b2 b1 c3 c2 s1 s3 c1 c3' : ℕ}
    (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (ht6 : 6 ≤ t) (hs3 : 3 ≤ s)
    (hsb3 : s < b3) (hb2 : 2 ≤ b2) (_hb1 : 1 ≤ b1) (hsc3 : s < c3)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = 2 * s + b1 + 2) (hs13 : s1 + s3 ≤ s)
    (hl1 : binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (s1 : ℤ) = (c1 : ℤ))
    (hr1 : binR ((p - 1 : ℕ) : ℤ) 1 0 ((p - 1 : ℕ) : ℤ) (b1 : ℤ) (s1 : ℤ) = (c1 : ℤ))
    (hl3 : binL ((q - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (s3 : ℤ) = (c3' : ℤ))
    (hr3 : binR ((q - 1 : ℕ) : ℤ) 1 0 ((q - 1 : ℕ) : ℤ) (b1 : ℤ) (s3 : ℤ) = (c3' : ℤ))
    (hnB_L2 : binL ((t - 3 : ℕ) : ℤ) (-1) 1 0 ((b3 - 2 : ℕ) : ℤ) ((s - s1 - s3 : ℕ) : ℤ) ≤
      (((b3 - 2) + b2 + b1 : ℕ) : ℤ) - (c1 : ℤ) - (c3' : ℤ))
    (hnB_R2 : (((b3 - 2) + b2 + b1 : ℕ) : ℤ) - (c1 : ℤ) - (c3' : ℤ) ≤
      binR ((t - 3 : ℕ) : ℤ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) (b1 : ℤ) ((s - s1 - s3 : ℕ) : ℤ)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set s2 := s - s1 - s3
  have hs_sum : s1 + s2 + s3 = s := by omega
  have h2 := le_trans hnB_L2 hnB_R2
  have hFL : binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (s1 : ℤ) +
      binL ((t - 3 : ℕ) : ℤ) (-1) 1 0 ((b3 - 2 : ℕ) : ℤ) (s2 : ℤ) +
      binL ((q - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (s3 : ℤ) ≤ (((b3 - 2) + b2 + b1 : ℕ) : ℤ) := by
    rw [hl1, hl3]; omega
  have hFR : (((b3 - 2) + b2 + b1 : ℕ) : ℤ) ≤
      binR ((p - 1 : ℕ) : ℤ) 1 0 ((p - 1 : ℕ) : ℤ) (b1 : ℤ) (s1 : ℤ) +
      binR ((t - 3 : ℕ) : ℤ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) (b1 : ℤ) (s2 : ℤ) +
      binR ((q - 1 : ℕ) : ℤ) 1 0 ((q - 1 : ℕ) : ℤ) (b1 : ℤ) (s3 : ℤ) := by
    rw [hr1, hr3]; omega
  have hcp : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  have hct : ((t - 3 : ℕ) : ℤ) = (t : ℤ) - 3 := by omega
  have hcq : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have har : 3 ≤ t ∧ 2 ≤ q ∧ p + t + q + s = d ∧
      (p - 1) + (t - 3) + (q - 1) = ((b3 - 2) + b2 + b1) + ((c3 - 2) + c2) ∧
      2 * (s : ℤ) = ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) + ((c3 - 2 : ℕ) : ℤ) + 2 ∧
      2 * ((((b3 - 2 : ℕ) + b2 + b1 : ℕ) : ℤ) - (((c3 - 2 : ℕ) + c2 : ℕ) : ℤ)) =
        ((c3 - 2 : ℕ) : ℤ) - (((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ)) := by
    clear * - hp2 hq3 ht6 hs3 hsb3 hb2 hsc3 hd_a hd_b hd_c hbc3; omega
  rcases chain3_of_3bin_bounds_b2_ge2 (d := d) (f1 := p) (f2 := t) (f3 := q) (s := s)
      (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2)
      (s1 := s1) (s2 := s2) (s3 := s3) (del1 := 1) (del2 := -2) (del3 := 1)
      (Or.inl rfl) (Or.inl rfl) (by norm_num) hp2 har.1 har.2.1 hb2
      har.2.2.1 hs_sum har.2.2.2.1
      (by simpa using har.2.2.2.2.1) (by simpa using har.2.2.2.2.2)
      (by simpa [hcp] using small_pq_const_bin hl1 hr1) (by simpa [hct] using h2)
      (by simpa [hcq] using small_pq_const_bin hl3 hr3)
      (by simpa [hcp, hct, hcq] using hFL) (by simpa [hcp, hct, hcq] using hFR) with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hx]; exact congrArg (p ::ₘ ·) (Multiset.cons_swap t q _)
  · rw [hy, show b3 - 2 + 2 = b3 by omega]
  · rw [hz, show c3 - 2 + 2 = c3 by omega]

private lemma realizable_h1_s_ge3_small_pq {d p q t s b3 b2 b1 c3 c2 : ℕ}
    (hpq_case : (p = 2 ∧ q = 3) ∨ (p = 2 ∧ q = 4) ∨ (p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 4))
    (_hqt : q ≤ t) (hs3 : 3 ≤ s)
    (hsb3 : s < b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hsc3 : s < c3) (hc2 : 1 ≤ c2)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = 2 * s + b1 + 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ht6 : 6 ≤ t := by
    rcases hpq_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hB3_2 : 2 ≤ b3 - 2 := by omega
  rcases hpq_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact small_pq_mode3_wrap (s1 := 0) (s3 := 1) (c1 := 1) (c3' := 1)
      (by decide) (by decide) ht6 hs3 hsb3 hb2 hb1 hsc3 hd_a hd_b hd_c hbc3 (by omega)
      (by simp only [binL]; clear * - hB3_2; omega) (by simp only [binR]; clear * - hb1; omega)
      (by simp only [binL]; clear * - hB3_2; omega) (by simp only [binR]; clear * - hb1; omega)
      (by simp only [binL, max_le_iff]; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
      (by simp only [binR, le_min_iff]; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
  · exact small_pq_mode3_wrap (s1 := 0) (s3 := 1) (c1 := 1) (c3' := 2)
      (by decide) (by decide) ht6 hs3 hsb3 hb2 hb1 hsc3 hd_a hd_b hd_c hbc3 (by omega)
      (by simp only [binL]; clear * - hB3_2; omega) (by simp only [binR]; clear * - hb1; omega)
      (by simp only [binL]; clear * - hB3_2; omega) (by simp only [binR]; clear * - hb1; omega)
      (by simp only [binL, max_le_iff]; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
      (by simp only [binR, le_min_iff]; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
  · have hl1 : binL ((3 - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (1 : ℤ) = 1 := by simp only [binL]; clear * - hB3_2; omega
    have hr1 : binR ((3 - 1 : ℕ) : ℤ) 1 0 ((3 - 1 : ℕ) : ℤ) (b1 : ℤ) (1 : ℤ) = 1 := by simp only [binR]; clear * - hb1; omega
    have hl3 : binL ((3 - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) (1 : ℤ) = 1 := by simp only [binL]; clear * - hB3_2; omega
    have hr3 : binR ((3 - 1 : ℕ) : ℤ) 0 1 (((3 - 1 : ℕ) : ℤ) - 1) (b1 : ℤ) (1 : ℤ) = 1 := by simp only [binR]; clear * - hb1; omega
    have hnB_L2 : binL ((t - 3 : ℕ) : ℤ) 0 0 0 ((b3 - 2 : ℕ) : ℤ) ((s - 2 : ℕ) : ℤ) ≤ (((b3 - 2) + b2 + b1 : ℕ) : ℤ) - 2 := by
      simp only [binL, max_le_iff]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have hnB_R2 : (((b3 - 2) + b2 + b1 : ℕ) : ℤ) - 2 ≤ binR ((t - 3 : ℕ) : ℤ) 0 0 ((t - 3 : ℕ) : ℤ) (b1 : ℤ) ((s - 2 : ℕ) : ℤ) := by
      simp only [binR, le_min_iff]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have h2 := le_trans hnB_L2 hnB_R2
    have hFL : binL ((3 - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) 1 +
        binL ((t - 3 : ℕ) : ℤ) 0 0 0 ((b3 - 2 : ℕ) : ℤ) ((s - 2 : ℕ) : ℤ) +
        binL ((3 - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) 1 ≤ (((b3 - 2) + b2 + b1 : ℕ) : ℤ) := by
      rw [hl1, hl3]; omega
    have hFR : (((b3 - 2) + b2 + b1 : ℕ) : ℤ) ≤
        binR ((3 - 1 : ℕ) : ℤ) 1 0 ((3 - 1 : ℕ) : ℤ) (b1 : ℤ) 1 +
        binR ((t - 3 : ℕ) : ℤ) 0 0 ((t - 3 : ℕ) : ℤ) (b1 : ℤ) ((s - 2 : ℕ) : ℤ) +
        binR ((3 - 1 : ℕ) : ℤ) 0 1 (((3 - 1 : ℕ) : ℤ) - 1) (b1 : ℤ) 1 := by
      rw [hr1, hr3]; omega
    have hct : ((t - 3 : ℕ) : ℤ) = (t : ℤ) - 3 := by omega
    rcases chain3_of_3bin_bounds_b2_ge2 (d := d) (f1 := 3) (f2 := t) (f3 := 3) (s := s)
        (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2)
        (s1 := 1) (s2 := s - 2) (s3 := 1) (del1 := 1) (del2 := 0) (del3 := -1)
        (Or.inl rfl) (Or.inr rfl) (by norm_num) (by decide) (by omega) (by decide) hb2
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simpa using small_pq_const_bin hl1 hr1) (by simpa [hct] using h2)
        (by simpa using small_pq_const_bin hl3 hr3)
        (by simpa [hct] using hFL) (by simpa [hct] using hFR) with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hx]; exact congrArg (3 ::ₘ ·) (Multiset.cons_swap t 3 _)
    · rw [hy, show b3 - 2 + 2 = b3 by omega]
    · rw [hz, show c3 - 2 + 2 = c3 by omega]
  · exact small_pq_mode3_wrap (s1 := 1) (s3 := 1) (c1 := 1) (c3' := 2)
      (by decide) (by decide) ht6 hs3 hsb3 hb2 hb1 hsc3 hd_a hd_b hd_c hbc3 (by omega)
      (by simp only [binL]; clear * - hB3_2; omega) (by simp only [binR]; clear * - hb1; omega)
      (by simp only [binL]; clear * - hB3_2; omega) (by simp only [binR]; clear * - hb1; omega)
      (by simp only [binL, max_le_iff]; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
      (by simp only [binR, le_min_iff]; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
  · exact small_pq_mode3_wrap (s1 := 1) (s3 := 1) (c1 := 2) (c3' := 2)
      (by decide) (by decide) ht6 hs3 hsb3 hb2 hb1 hsc3 hd_a hd_b hd_c hbc3 (by omega)
      (by simp only [binL]; clear * - hB3_2; omega) (by simp only [binR]; clear * - hb1; omega)
      (by simp only [binL]; clear * - hB3_2; omega) (by simp only [binR]; clear * - hb1; omega)
      (by simp only [binL, max_le_iff]; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
      (by simp only [binR, le_min_iff]; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)

private lemma smallM_choose_s {d p q t s b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq5 : 5 ≤ q)
    (hs5 : 5 ≤ s) (hbig : 6 ≤ s ∨ 31 ≤ d)
    (hsb3 : s < b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hsc3 : s < c3) (hc2_3 : c2 ≤ 3)
    (hM17 : d ≤ 3 * s + 17)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = 2 * s + b1 + 2) :
    ∃ s1 s2 s3 bb s3_0 : ℕ,
      (p - 2 ≤ 2 * s1 ∧ 2 * s1 ≤ p - 1 ∧ (p % 2 = 0 → 2 * s1 = p - 2) ∧ (p % 2 = 1 → 2 * s1 = p - 1)) ∧
      (q - 2 ≤ 2 * s3_0 ∧ 2 * s3_0 ≤ q - 1 ∧ (q % 2 = 0 → 2 * s3_0 = q - 2) ∧ (q % 2 = 1 → 2 * s3_0 = q - 1)) ∧
      (bb = 0 ∨ bb = 1) ∧ 3 * bb ≤ s3_0 ∧
      s3 = s3_0 - 3 * bb ∧ s1 + s2 + s3 = s ∧
      (s1 ≤ b3 - 2 ∧ s3 ≤ b3 - 2 ∧ s2 ≤ b3 - 3 ∧ p - 1 + s1 ≤ 3 * (b3 - 2) + 1 ∧ q - 1 + s3 ≤ 3 * (b3 - 2) + 1) ∧
      ((3 ≤ p → 1 ≤ s1) ∧ (q = 5 ∨ q = 6 → 1 ≤ s3) ∧ (s3 = 0 → 7 ≤ p ∧ s = 5 ∧ 3 ≤ b1) ∧
        (bb = 1 → s < s1 + s3_0 ∨ b3 - 2 < s3_0) ∧ (bb = 1 → 3 ≤ s3 + b1)) ∧
      (2 * s2 ≤ t - 4 ∧ (p % 2 = 1 ∧ q % 2 = 1 → 2 * s2 ≤ t - 5) ∧ t - 15 ≤ 2 * s2) := by
  obtain ⟨s1_0, hs10⟩ : ∃ x : ℕ, p - 2 ≤ 2 * x ∧ 2 * x ≤ p - 1 ∧ (p % 2 = 0 → 2 * x = p - 2) ∧ (p % 2 = 1 → 2 * x = p - 1) :=
    ⟨if p % 2 = 0 then p / 2 - 1 else (p - 1) / 2, by split_ifs <;> omega⟩
  obtain ⟨s3_0, hs30⟩ : ∃ x : ℕ, q - 2 ≤ 2 * x ∧ 2 * x ≤ q - 1 ∧ (q % 2 = 0 → 2 * x = q - 2) ∧ (q % 2 = 1 → 2 * x = q - 1) :=
    ⟨if q % 2 = 0 then q / 2 - 1 else (q - 1) / 2, by split_ifs <;> omega⟩
  have hd_lo : 3 * s + 8 ≤ d := by omega
  have hsum_le : s1_0 + s3_0 ≤ s + 3 := by clear * - hpq hqt hs5 hM17 hd_a hs10 hs30; omega
  have hp_w : p - 1 + s1_0 ≤ 3 * (b3 - 2) + 1 := by clear * - hpq hqt hs5 hsb3 hM17 hd_a hs10; omega
  by_cases h1 : s1_0 + s3_0 ≤ s ∧ s3_0 ≤ b3 - 2
  · refine ⟨s1_0, s - s1_0 - s3_0, s3_0, 0, s3_0, hs10, hs30, Or.inl rfl,
      by omega, by omega, by omega, ⟨by omega, h1.2, ?_, hp_w, ?_⟩,
      ⟨?_, ?_, ?_, fun h => by omega, fun h => by omega⟩, ⟨?_, ?_, ?_⟩⟩
    · clear * - hq5 hs5 hsb3 hs30 h1; omega
    · clear * - hp2 hpq hqt hq5 hs5 hsb3 hM17 hd_a hs30 h1; omega
    · clear * - hp2 hs10; omega
    · clear * - hs30; omega
    · clear * - hq5 hs30; omega
    · clear * - hp2 hpq hqt hq5 hs5 hd_lo hM17 hd_a hs10 hs30 h1; omega
    · intro hodd; clear * - hp2 hpq hqt hq5 hs5 hd_lo hM17 hd_a hs10 hs30 h1 hodd; omega
    · clear * - hp2 hpq hqt hq5 hs5 hM17 hd_a hs10 hs30 h1; omega
  · have hbb3 : 3 ≤ s3_0 := by clear * - hp2 hpq hqt hq5 hs5 hd_lo hM17 hd_a hsb3 hs10 hs30 h1; omega
    have htrig : s < s1_0 + s3_0 ∨ b3 - 2 < s3_0 := by clear * - h1; omega
    have hs3_b1 : 3 ≤ s3_0 - 3 + b1 := by
      rcases hbig with hs6 | hd31 <;> rcases htrig with hlt | hlt
      · clear * - hp2 hpq hqt hq5 hs6 hsb3 hb1 hsc3 hc2_3 hd_a hd_c hbc3 hs10 hs30 hbb3 hlt; omega
      · clear * - hp2 hpq hqt hq5 hs6 hsb3 hb1 hsc3 hc2_3 hd_a hd_c hbc3 hs10 hs30 hbb3 hlt; omega
      · clear * - hp2 hpq hqt hq5 hs5 hd31 hsb3 hb1 hsc3 hc2_3 hd_a hd_c hbc3 hs10 hs30 hbb3 hlt; omega
      · clear * - hp2 hpq hqt hq5 hs5 hd31 hsb3 hb1 hsc3 hc2_3 hd_a hd_c hbc3 hs10 hs30 hbb3 hlt; omega
    refine ⟨s1_0, s - s1_0 - (s3_0 - 3), s3_0 - 3, 1, s3_0, hs10, hs30, Or.inr rfl,
      by omega, rfl, ?_, ⟨?_, ?_, ?_, hp_w, ?_⟩,
      ⟨?_, ?_, ?_, fun _ => htrig, fun _ => hs3_b1⟩, ⟨?_, ?_, ?_⟩⟩
    · clear * - h1 hsum_le hbb3 hs10 hs30 hsb3 hd_lo hM17 hd_a hpq hqt hs5; omega
    · clear * - h1 hsum_le hbb3 hs10 hs30 hsb3 hd_lo hM17 hd_a hpq hqt hs5; omega
    · clear * - h1 hsum_le hbb3 hs10 hs30 hsb3 hd_lo hM17 hd_a hpq hqt hs5; omega
    · clear * - h1 hsum_le hbb3 hs10 hs30 hsb3 hd_lo hM17 hd_a hpq hqt hs5; omega
    · clear * - hp2 hpq hqt hq5 hs5 hsb3 hM17 hd_a hs30 hbb3; omega
    · clear * - hp2 hs10; omega
    · clear * - hbb3 hs30; omega
    · rcases hbig with hs6 | hd31 <;> rcases htrig with hlt | hlt
      · clear * - hlt hbb3 hs10 hs30 hsb3 hpq hs6 hsc3 hc2_3 hd_c hbc3; omega
      · clear * - hlt hbb3 hs10 hs30 hsb3 hpq hs6 hsc3 hc2_3 hd_c hbc3; omega
      · clear * - hlt hbb3 hs10 hs30 hsb3 hpq hs5 hd31 hsc3 hc2_3 hd_c hbc3; omega
      · clear * - hlt hbb3 hs10 hs30 hsb3 hpq hs5 hd31 hsc3 hc2_3 hd_c hbc3; omega
    · rcases hbig with hs6 | hd31
      · clear * - htrig hsum_le hbb3 hs10 hs30 hsb3 hd_lo hM17 hd_a hpq hqt hs6; omega
      · clear * - htrig hsum_le hbb3 hs10 hs30 hsb3 hd31 hM17 hd_a hpq hqt hs5; omega
    · intro hodd
      rcases hbig with hs6 | hd31
      · clear * - htrig hsum_le hbb3 hs10 hs30 hsb3 hd_lo hM17 hd_a hpq hqt hs6 hodd; omega
      · clear * - htrig hsum_le hbb3 hs10 hs30 hsb3 hd31 hM17 hd_a hpq hqt hs5 hodd; omega
    · clear * - h1 hsum_le hbb3 hs10 hs30 hsb3 hd_lo hM17 hd_a hpq hqt hs5; omega

private lemma smallM_binL_le_binR_end {N A E mn mx B3 B1 s : ℤ}
    (hB3 : 4 ≤ B3) (hB1 : 1 ≤ B1) (hN : 1 ≤ N)
    (hcase :
      (A = 1 ∧ E = 0 ∧ mn = 1 ∧ mx = N ∧ 0 ≤ s ∧ s ≤ N / 2 ∧ s ≤ B3 ∧ (2 ≤ N → 1 ≤ s ∨ (3 ≤ N ∧ 2 ≤ B1))) ∨
      (A = 0 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1 ∧ 4 ≤ N ∧ 0 ≤ s ∧ s ≤ N / 2 ∧ s ≤ B3 ∧
        (N = 4 → 1 ≤ s) ∧ (N = 5 → 1 ≤ s) ∧ (s = 0 → N % 2 = 0))) :
    binL N A E mn B3 s ≤ binR N A E mx B1 s := by
  simp only [binL, binR, le_min_iff, max_le_iff]
  rcases hcase with ⟨rfl, rfl, rfl, rfl, hs0, hs_h, hs_B, hN2⟩ |
    ⟨rfl, rfl, rfl, rfl, hN4, hs0, hs_h, hs_B, h4, h5, hev⟩
  · refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        ⟨⟨by omega, by omega⟩, ⟨?_, by omega⟩⟩⟩,
      ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩⟩
    by_cases h1 : mx = 1
    · subst h1; omega
    · by_cases heq : mx = 2 * s
      · subst heq; omega
      · exact Int.ediv_le_ediv (by norm_num) (by omega)
  · refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        ⟨⟨by omega, by omega⟩, ⟨?_, by omega⟩⟩⟩,
      ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        ⟨⟨by omega, ?_⟩, ⟨by omega, by omega⟩⟩⟩⟩
    · by_cases heq : N = 2 * s
      · subst heq; omega
      · exact Int.ediv_le_ediv (by norm_num) (by omega)
    · by_cases hs0' : s = 0
      · have := hev hs0'; subst hs0'; omega
      · omega

private lemma smallM_binL_le_binR_mid {N A E mn mx B3 B1 s : ℤ}
    (hB3 : 4 ≤ B3) (hB1 : 1 ≤ B1) (hN4 : 4 ≤ N) (hs0 : 0 ≤ s) (hs_B : s ≤ B3) (hs_l : N - 12 ≤ 2 * s)
    (hcase :
      (A = 0 ∧ E = 0 ∧ mn = 0 ∧ mx = N ∧ 2 * s ≤ N - 2) ∨
      (A = -1 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1 ∧ 2 * s ≤ N - 1)) :
    binL N A E mn B3 s ≤ binR N A E mx B1 s := by
  simp only [binL, binR, le_min_iff, max_le_iff]
  rcases hcase with ⟨rfl, rfl, rfl, rfl, hs_h⟩ | ⟨rfl, rfl, rfl, rfl, hs_h⟩
  · refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        ⟨⟨by omega, by omega⟩, ⟨Int.ediv_le_ediv (by norm_num) (by omega), by omega⟩⟩⟩,
      ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩⟩
  · refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        ⟨⟨by omega, by omega⟩, ⟨?_, by omega⟩⟩⟩,
      ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩⟩
    by_cases heq : N = 2 * s + 1
    · subst heq; omega
    · exact Int.ediv_le_ediv (by norm_num) (by omega)

private lemma smallM_binL_ub_half {N A E mn B3 s : ℤ}
    (_hB3 : 4 ≤ B3) (hN : 1 ≤ N) (hs0 : 0 ≤ s) (hw3B : N + s - E ≤ 3 * B3 + 1)
    (hAE : (A = 1 ∧ E = 0 ∧ mn = 1 ∧ 2 * s ≤ N) ∨ (A = 0 ∧ E = 1 ∧ mn = 0 ∧ 4 ≤ N ∧ 2 * s ≤ N)) :
    (N - 2 * s ≤ 1 → 3 * binL N A E mn B3 s ≤ N + s - E + 2) ∧
    (3 * binL N A E mn B3 s ≤ N + s - E + 2 ∨ 2 * binL N A E mn B3 s ≤ N + A - s + 1) := by
  have hL3 : (N + s - E - B3 + 1) / 2 ≤ (N + s - E + 2) / 3 := by clear * - hw3B; omega
  have hmn : mn ≤ (N + s - E + 2) / 3 := by
    rcases hAE with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, h4, _⟩ <;> omega
  have hdef : binL N A E mn B3 s = max ((N + A - s + 1) / 2) ((N + s - E + 2) / 3) := by
    dsimp only [binL]
    rw [max_eq_left hL3]
    rcases max_choice mn ((N + A - s + 1) / 2) with h | h
    · rw [h, max_eq_right hmn]
      have : (N + A - s + 1) / 2 ≤ (N + s - E + 2) / 3 := le_trans (by omega) hmn
      exact (max_eq_right this).symm
    · rw [h]
  rw [hdef]
  constructor
  · intro htight
    have : (N + A - s + 1) / 2 ≤ (N + s - E + 2) / 3 := by
      rcases hAE with ⟨rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, h4, h⟩ <;> omega
    rw [max_eq_right this]; omega
  · rcases max_choice ((N + A - s + 1) / 2) ((N + s - E + 2) / 3) with h | h <;> rw [h]
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)

private lemma smallM_binL_trichot {N A E mn B3 s : ℤ}
    (hmn : mn ≤ (N + s - E + 2) / 3) :
    3 * binL N A E mn B3 s ≤ N + s - E + 2 ∨
    2 * binL N A E mn B3 s ≤ N + s - E - B3 + 1 ∨
    2 * binL N A E mn B3 s ≤ N + A - s + 1 := by
  dsimp only [binL]
  rcases max_choice (max mn ((N + A - s + 1) / 2)) (max ((N + s - E + 2) / 3) ((N + s - E - B3 + 1) / 2)) with h | h <;> rw [h]
  · rcases max_choice mn ((N + A - s + 1) / 2) with h' | h' <;> rw [h']
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (by omega))
  · rcases max_choice ((N + s - E + 2) / 3) ((N + s - E - B3 + 1) / 2) with h' | h' <;> rw [h']
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))

private lemma smallM_hFL_m1 {d p q t s b3 b2 b1 c3 c2 s1 s2 s3 bb s3_0 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq5 : 5 ≤ q) (ht7 : 7 ≤ t)
    (hs5 : 5 ≤ s) (_hbig : 6 ≤ s ∨ 31 ≤ d)
    (hsb3 : s < b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (_hsc3 : s < c3) (hc2_3 : c2 ≤ 3)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = 2 * s + b1 + 2)
    (hpq_odd : p % 2 = 1 ∧ q % 2 = 1)
    (hs1_eq : 2 * s1 = p - 1) (hs30_eq : 2 * s3_0 = q - 1)
    (hbb : bb = 0 ∨ bb = 1) (hbb_le : 3 * bb ≤ s3_0) (hs3_eq : s3 = s3_0 - 3 * bb)
    (hs_sum : s1 + s2 + s3 = s) (hw1 : p - 1 + s1 ≤ 3 * (b3 - 2) + 1) (hw3 : q - 1 + s3 ≤ 3 * (b3 - 2) + 1)
    (hs3_0_imp : s3 = 0 → 7 ≤ p ∧ s = 5 ∧ 3 ≤ b1) (hbb_s3b1 : bb = 1 → 3 ≤ s3 + b1) :
    binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (s1 : ℤ) +
    binL ((t - 3 : ℕ) : ℤ) 0 0 0 ((b3 - 2 : ℕ) : ℤ) (s2 : ℤ) +
    binL ((q - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) (s3 : ℤ) ≤
      (((b3 - 2) + b2 + b1 : ℕ) : ℤ) := by
  have hL1_eq : 3 * binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (s1 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) + (s1 : ℤ) := by
    have h1 := (smallM_binL_ub_half (N := ((p - 1 : ℕ) : ℤ)) (A := 1) (E := 0) (mn := 1)
      (B3 := ((b3 - 2 : ℕ) : ℤ)) (s := (s1 : ℤ)) (by omega) (by omega) (by omega) (by omega)
      (Or.inl ⟨rfl, rfl, rfl, by omega⟩)).1 (by omega)
    clear * - h1 hp2 hs1_eq; omega
  have hL3_ub := smallM_binL_ub_half (N := ((q - 1 : ℕ) : ℤ)) (A := 0) (E := 1) (mn := 0)
    (B3 := ((b3 - 2 : ℕ) : ℤ)) (s := (s3 : ℤ)) (by omega) (by omega) (by omega) (by omega)
    (Or.inr ⟨rfl, rfl, rfl, by omega, by omega⟩)
  have hL2_ub := smallM_binL_trichot (N := ((t - 3 : ℕ) : ℤ)) (A := 0) (E := 0) (mn := 0)
    (B3 := ((b3 - 2 : ℕ) : ℤ)) (s := (s2 : ℤ)) (by omega)
  rcases hL2_ub with h2 | h2 | h2
  · rcases hL3_ub.2 with h3 | h3
    · clear * - hL1_eq h2 h3 hp2 hq5 ht7 hsb3 hb2 hb1 hd_a hd_b hs_sum; omega
    · rcases hbb with rfl | rfl
      · have h3' := hL3_ub.1 (by omega)
        clear * - hL1_eq h2 h3' hp2 hq5 ht7 hsb3 hb2 hb1 hd_a hd_b hs_sum; omega
      · have hs3b1 := hbb_s3b1 rfl
        clear * - hL1_eq h2 h3 hs3b1 hp2 hq5 ht7 hsb3 hb2 hb1 hd_a hd_b hs30_eq hbb_le hs3_eq hs_sum; omega
  · rcases hL3_ub.2 with h3 | h3
    · clear * - hL1_eq h2 h3 hp2 hq5 ht7 hsb3 hb2 hb1 hd_a hd_b hs_sum; omega
    · by_cases hs30' : s3 = 0
      · have h75 := hs3_0_imp hs30'
        clear * - hL1_eq h2 h3 hs30' h75 hp2 hq5 ht7 hsb3 hb2 hb1 hd_a hd_b hs_sum; omega
      · clear * - hL1_eq h2 h3 hs30' hp2 hq5 ht7 hsb3 hb2 hb1 hd_a hd_b hs_sum; omega
  · rcases hL3_ub.2 with h3 | h3
    · clear * - hL1_eq h2 h3 hp2 hpq hqt hq5 ht7 hs5 hsb3 hb2 hb1 hc2_3 hd_a hd_b hd_c hbc3 hpq_odd hs1_eq hs30_eq hbb hbb_le hs3_eq hs_sum; omega
    · clear * - hL1_eq h2 h3 hp2 hpq hqt hq5 ht7 hs5 hsb3 hb2 hb1 hc2_3 hd_a hd_b hd_c hbc3 hs1_eq hs30_eq hbb hbb_le hs3_eq hs_sum; omega

private lemma smallM_hFL_m3 {d p q t s b3 b2 b1 c3 c2 s1 s2 s3 bb s3_0 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq5 : 5 ≤ q) (ht7 : 7 ≤ t)
    (hs5 : 5 ≤ s) (hbig : 6 ≤ s ∨ 31 ≤ d)
    (hsb3 : s < b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (_hsc3 : s < c3) (hc2_3 : c2 ≤ 3)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = 2 * s + b1 + 2)
    (_hpq_even : p % 2 = 0 ∨ q % 2 = 0)
    (hs1_par : (p % 2 = 0 → 2 * s1 = p - 2) ∧ (p % 2 = 1 → 2 * s1 = p - 1))
    (hs30_par : (q % 2 = 0 → 2 * s3_0 = q - 2) ∧ (q % 2 = 1 → 2 * s3_0 = q - 1))
    (hbb : bb = 0 ∨ bb = 1) (hbb_le : 3 * bb ≤ s3_0) (hs3_eq : s3 = s3_0 - 3 * bb)
    (hs_sum : s1 + s2 + s3 = s) (hw1 : p - 1 + s1 ≤ 3 * (b3 - 2) + 1) (hw3 : q - 1 + s3 ≤ 3 * (b3 - 2) + 1)
    (hs3_0_imp : s3 = 0 → 7 ≤ p ∧ s = 5 ∧ 3 ≤ b1)
    (hbb_trig : bb = 1 → s < s1 + s3_0 ∨ b3 - 2 < s3_0) (hbb_s3b1 : bb = 1 → 3 ≤ s3 + b1) :
    binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (s1 : ℤ) +
    binL ((t - 3 : ℕ) : ℤ) (-1) 1 0 ((b3 - 2 : ℕ) : ℤ) (s2 : ℤ) +
    binL ((q - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (s3 : ℤ) ≤
      (((b3 - 2) + b2 + b1 : ℕ) : ℤ) := by
  have hd_id : d = 3 * s + b2 + 2 * b1 + c2 + 3 := by clear * - hd_b hd_c hbc3; omega
  have hmod3_c2 : (b2 = 2 → b1 = 1 → c2 = 1) ∧ (b2 = 3 → b1 = 1 → c2 = 2) :=
    ⟨by clear * - hd_b hd_c hc2_3; omega, by clear * - hd_b hd_c hc2_3; omega⟩
  have hs1_b : p - 2 ≤ 2 * s1 ∧ 2 * s1 ≤ p - 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · have h1 := hs1_par.1 h; clear * - h1; omega
    · have h1 := hs1_par.2 h; clear * - h1; omega
  have hs30_b : q - 2 ≤ 2 * s3_0 ∧ 2 * s3_0 ≤ q - 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · have h1 := hs30_par.1 h; clear * - h1; omega
    · have h1 := hs30_par.2 h; clear * - h1; omega
  have hL1_ub := (smallM_binL_ub_half (N := ((p - 1 : ℕ) : ℤ)) (A := 1) (E := 0) (mn := 1)
    (B3 := ((b3 - 2 : ℕ) : ℤ)) (s := (s1 : ℤ)) (by clear * - hs5 hsb3; omega) (by clear * - hp2; omega)
    (by omega) (by clear * - hp2 hw1; omega)
    (Or.inl ⟨rfl, rfl, rfl, by clear * - hp2 hs1_b; omega⟩)).1 (by clear * - hp2 hs1_b; omega)
  have hL3_ub := smallM_binL_ub_half (N := ((q - 1 : ℕ) : ℤ)) (A := 1) (E := 0) (mn := 1)
    (B3 := ((b3 - 2 : ℕ) : ℤ)) (s := (s3 : ℤ)) (by clear * - hs5 hsb3; omega) (by clear * - hq5; omega)
    (by omega) (by clear * - hq5 hw3; omega)
    (Or.inl ⟨rfl, rfl, rfl, by clear * - hq5 hs30_b hbb_le hs3_eq; omega⟩)
  have hL2_ub := smallM_binL_trichot (N := ((t - 3 : ℕ) : ℤ)) (A := -1) (E := 1) (mn := 0)
    (B3 := ((b3 - 2 : ℕ) : ℤ)) (s := (s2 : ℤ)) (by clear * - ht7; omega)
  generalize hL1g : binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (s1 : ℤ) = L1 at hL1_ub ⊢
  generalize hL2g : binL ((t - 3 : ℕ) : ℤ) (-1) 1 0 ((b3 - 2 : ℕ) : ℤ) (s2 : ℤ) = L2 at hL2_ub ⊢
  generalize hL3g : binL ((q - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (s3 : ℤ) = L3 at hL3_ub ⊢
  rcases hL2_ub with h2 | h2 | h2
  · rcases hL3_ub.2 with h3 | h3
    · clear * - hL1_ub h2 h3 hp2 hq5 ht7 hsb3 hb2 hb1 hd_a hd_b hs_sum; omega
    · rcases hbb with rfl | rfl
      · have h3' := hL3_ub.1 (by clear * - hq5 hs30_b hs3_eq; omega)
        clear * - hL1_ub h2 h3' hp2 hq5 ht7 hsb3 hb2 hb1 hd_a hd_b hs_sum; omega
      · have htr := hbb_trig rfl; have hs3b1 := hbb_s3b1 rfl
        have hW : (((p - 1 : ℕ) : ℤ) + s1) + (((t - 3 : ℕ) : ℤ) + s2 - 1) + (((q - 1 : ℕ) : ℤ) + s3) =
            3 * (((b3 - 2) + b2 + b1 : ℕ) : ℤ) - (b2 : ℤ) - 2 * (b1 : ℤ) := by
          clear * - hp2 hq5 ht7 hs5 hsb3 hb2 hb1 hd_a hd_b hs_sum; omega
        have h2b2_4b1 : 2 * (b2 : ℤ) + 4 * (b1 : ℤ) + 3 * (s3 : ℤ) ≥ 16 := by
          rcases htr with hlt | hlt
          · by_cases h21 : b2 = 2 ∧ b1 = 1
            · have hc1 := hmod3_c2.1 h21.1 h21.2
              clear * - hlt h21 hc1 hd_a hd_id hs1_b hs30_b hpq hqt hs5; omega
            · rcases hbig with hs6 | hd31
              · clear * - hlt h21 hs3b1 hd_a hd_id hs1_b hs30_b hpq hqt hs6 hb2 hb1 hc2_3 hbb_le hs3_eq; omega
              · clear * - hlt h21 hs3b1 hd_a hd_id hs1_b hs30_b hpq hqt hs5 hd31 hb2 hb1 hc2_3 hbb_le hs3_eq; omega
          · clear * - hlt hsb3 hs5 hd_a hd_id hs30_b hqt hp2 hc2_3; omega
        clear * - hL1_ub h2 h3 hW h2b2_4b1 hq5 hs30_b hbb_le hs3_eq; omega
  · rcases hL3_ub.2 with h3 | h3
    · clear * - hL1_ub h2 h3 hp2 hq5 ht7 hsb3 hb2 hb1 hd_a hd_b hs_sum; omega
    · by_cases hs30' : s3 = 0
      · have h75 := hs3_0_imp hs30'
        clear * - hL1_ub h2 h3 hs30' h75 hp2 hq5 ht7 hsb3 hb2 hb1 hd_a hd_b hs_sum; omega
      · clear * - hL1_ub h2 h3 hs30' hp2 hq5 ht7 hsb3 hb2 hb1 hd_a hd_b hs_sum; omega
  · rcases hL3_ub.2 with h3 | h3
    · have hW : (((p - 1 : ℕ) : ℤ) + s1) + (((t - 3 : ℕ) : ℤ) + s2 - 1) + (((q - 1 : ℕ) : ℤ) + s3) =
          3 * (((b3 - 2) + b2 + b1 : ℕ) : ℤ) - (b2 : ℤ) - 2 * (b1 : ℤ) := by
        clear * - hp2 hq5 ht7 hs5 hsb3 hb2 hb1 hd_a hd_b hs_sum; omega
      have ht_ub : t ≤ b2 + 2 * b1 + 2 * s2 + c2 + 1 := by
        clear * - hp2 hq5 hd_a hd_id hs1_b hs30_b hbb_le hs3_eq hs_sum; omega
      have hbd : 2 * (b2 : ℤ) + 4 * (b1 : ℤ) ≥ 3 * (((t - 3 : ℕ) : ℤ) - 1 - s2) - 2 * (((t - 3 : ℕ) : ℤ) + s2 - 1) + 6 := by
        by_cases h21 : b2 = 2 ∧ b1 = 1
        · have hc1 := hmod3_c2.1 h21.1 h21.2; clear * - h21 hc1 ht_ub ht7; omega
        · by_cases h31 : b2 = 3 ∧ b1 = 1
          · have hc2' := hmod3_c2.2 h31.1 h31.2; clear * - h31 hc2' ht_ub ht7; omega
          · clear * - h21 h31 ht_ub hb2 hb1 hc2_3 ht7; omega
      clear * - hL1_ub h2 h3 hW hbd; omega
    · have hW : (((p - 1 : ℕ) : ℤ) + s1) + (((t - 3 : ℕ) : ℤ) + s2 - 1) + (((q - 1 : ℕ) : ℤ) + s3) =
          3 * (((b3 - 2) + b2 + b1 : ℕ) : ℤ) - (b2 : ℤ) - 2 * (b1 : ℤ) := by
        clear * - hp2 hq5 ht7 hs5 hsb3 hb2 hb1 hd_a hd_b hs_sum; omega
      have htq_ub : t + q ≤ b2 + 2 * b1 + 2 * s2 + 2 * s3 + c2 + 2 := by
        clear * - hp2 hd_a hd_id hs1_b hs_sum; omega
      have hbd : 2 * (b2 : ℤ) + 4 * (b1 : ℤ) ≥
          3 * (((t - 3 : ℕ) : ℤ) - 1 - s2) - 2 * (((t - 3 : ℕ) : ℤ) + s2 - 1) +
          3 * (((q - 1 : ℕ) : ℤ) + 1 - s3) - 2 * (((q - 1 : ℕ) : ℤ) + s3) + 5 := by
        by_cases h21 : b2 = 2 ∧ b1 = 1
        · have hc1 := hmod3_c2.1 h21.1 h21.2
          have hs23 : 1 ≤ s2 + s3 := by clear * - hp2 h21 hc1 hd_a hd_id hs1_b hs_sum hpq hqt hs5 hc2_3; omega
          clear * - h21 hc1 hs23 htq_ub hq5 ht7; omega
        · by_cases hs23 : 1 ≤ s2 + s3
          · clear * - h21 hs23 htq_ub hb2 hb1 hc2_3 hq5 ht7; omega
          · clear * - hp2 h21 hs23 hd_a hd_id hs1_b hs_sum hpq hqt hs5 hb2 hb1 hc2_3; omega
      clear * - hL1_ub h2 h3 hW hbd; omega

private lemma smallM_binR_end_eq {N A E mx B1 s r : ℤ}
    (h1 : r = (2 * N + A - s) / 3) (hmx : r ≤ mx) (hw : r ≤ N + s - E) (hr3 : 2 * r ≤ N + s - E + B1) :
    binR N A E mx B1 s = r := by
  dsimp only [binR]
  rw [← h1]
  have hr3' : r ≤ (N + s - E + B1) / 2 := by clear * - hr3; omega
  rw [min_eq_right hmx, min_eq_left (le_min hw hr3')]

private lemma smallM_binR_mid_disj {N A E mx B1 s : ℤ} (hN4 : 4 ≤ N) (_hB1 : 1 ≤ B1) (hs0 : 0 ≤ s)
    (hAE : (A = 0 ∧ E = 0 ∧ mx = N ∧ 2 * s ≤ N - 2) ∨ (A = -1 ∧ E = 1 ∧ mx = N - 1 ∧ 2 * s ≤ N - 1)) :
    binR N A E mx B1 s = (2 * N + A - s) / 3 ∨ (N + s - E) + B1 - 1 ≤ 2 * binR N A E mx B1 s := by
  dsimp only [binR]
  rcases hAE with ⟨rfl, rfl, rfl, hs⟩ | ⟨rfl, rfl, rfl, hs⟩ <;> omega

private lemma smallM_m1_solve {d p q t s b3 b2 b1 c3 c2 s1 s2 s3 bb s3_0 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq5 : 5 ≤ q) (ht7 : 7 ≤ t)
    (hs5 : 5 ≤ s) (hbig : 6 ≤ s ∨ 31 ≤ d)
    (hsb3 : s < b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hsc3 : s < c3) (hc2 : 1 ≤ c2) (hc2_3 : c2 ≤ 3)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = 2 * s + b1 + 2)
    (hpq_odd : p % 2 = 1 ∧ q % 2 = 1)
    (hs1_eq : 2 * s1 = p - 1) (hs30_eq : 2 * s3_0 = q - 1)
    (hbb : bb = 0 ∨ bb = 1) (hbb_le : 3 * bb ≤ s3_0) (hs3_eq : s3 = s3_0 - 3 * bb)
    (hs_sum : s1 + s2 + s3 = s)
    (hB : s1 ≤ b3 - 2 ∧ s3 ≤ b3 - 2 ∧ s2 ≤ b3 - 3 ∧ p - 1 + s1 ≤ 3 * (b3 - 2) + 1 ∧ q - 1 + s3 ≤ 3 * (b3 - 2) + 1)
    (haux : (3 ≤ p → 1 ≤ s1) ∧ (q = 5 ∨ q = 6 → 1 ≤ s3) ∧ (s3 = 0 → 7 ≤ p ∧ s = 5 ∧ 3 ≤ b1) ∧ (bb = 1 → 3 ≤ s3 + b1))
    (hs2_b : 2 * s2 ≤ t - 5 ∧ t - 15 ≤ 2 * s2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h1 : binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (s1 : ℤ) ≤
      binR ((p - 1 : ℕ) : ℤ) 1 0 ((p - 1 : ℕ) : ℤ) (b1 : ℤ) (s1 : ℤ) :=
    smallM_binL_le_binR_end (by clear * - hs5 hsb3; omega) (by clear * - hb1; omega) (by clear * - hp2; omega)
      (Or.inl ⟨rfl, rfl, rfl, rfl, Int.natCast_nonneg s1, by clear * - hp2 hs1_eq; omega,
        by clear * - hB; omega, fun h => Or.inl (by have := haux.1 (by clear * - h hp2; omega); clear * - this; omega)⟩)
  have h2 : binL ((t - 3 : ℕ) : ℤ) 0 0 0 ((b3 - 2 : ℕ) : ℤ) (s2 : ℤ) ≤
      binR ((t - 3 : ℕ) : ℤ) 0 0 ((t - 3 : ℕ) : ℤ) (b1 : ℤ) (s2 : ℤ) :=
    smallM_binL_le_binR_mid (by clear * - hs5 hsb3; omega) (by clear * - hb1; omega) (by clear * - ht7; omega)
      (Int.natCast_nonneg s2) (by clear * - hB; omega) (by clear * - ht7 hs2_b; omega)
      (Or.inl ⟨rfl, rfl, rfl, rfl, by clear * - ht7 hs2_b; omega⟩)
  have h3 : binL ((q - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) (s3 : ℤ) ≤
      binR ((q - 1 : ℕ) : ℤ) 0 1 ((q - 2 : ℕ) : ℤ) (b1 : ℤ) (s3 : ℤ) := by
    have h := smallM_binL_le_binR_end (N := ((q - 1 : ℕ) : ℤ)) (A := 0) (E := 1) (mn := 0)
      (mx := ((q - 1 : ℕ) : ℤ) - 1) (B3 := ((b3 - 2 : ℕ) : ℤ)) (B1 := (b1 : ℤ)) (s := (s3 : ℤ))
      (by clear * - hs5 hsb3; omega) (by clear * - hb1; omega) (by clear * - hq5; omega)
      (Or.inr ⟨rfl, rfl, rfl, rfl, by clear * - hq5; omega, Int.natCast_nonneg s3,
        by clear * - hq5 hs30_eq hbb_le hs3_eq; omega, by clear * - hB; omega,
        fun h4 => by have := haux.2.1 (Or.inl (by clear * - h4 hq5; omega)); clear * - this; omega,
        fun h5 => by have := haux.2.1 (Or.inr (by clear * - h5 hq5; omega)); clear * - this; omega,
        fun _ => by clear * - hq5 hpq_odd; omega⟩)
    rwa [show ((q - 1 : ℕ) : ℤ) - 1 = ((q - 2 : ℕ) : ℤ) by clear * - hq5; omega] at h
  have hFL := smallM_hFL_m1 hp2 hpq hqt hq5 ht7 hs5 hbig hsb3 hb2 hb1 hsc3 hc2_3 hd_a hd_b hd_c hbc3
    hpq_odd hs1_eq hs30_eq hbb hbb_le hs3_eq hs_sum hB.2.2.2.1 hB.2.2.2.2 haux.2.2.1 haux.2.2.2
  have hR1 : binR ((p - 1 : ℕ) : ℤ) 1 0 ((p - 1 : ℕ) : ℤ) (b1 : ℤ) (s1 : ℤ) = (s1 : ℤ) :=
    smallM_binR_end_eq (by clear * - hp2 hs1_eq; omega) (by clear * - hp2 hs1_eq; omega)
      (by clear * - hp2 hs1_eq; omega) (by clear * - hp2 hs1_eq hb1; omega)
  have hR3 : binR ((q - 1 : ℕ) : ℤ) 0 1 ((q - 2 : ℕ) : ℤ) (b1 : ℤ) (s3 : ℤ) = (s3 : ℤ) + 4 * (bb : ℤ) :=
    smallM_binR_end_eq (by clear * - hq5 hs30_eq hbb_le hs3_eq; omega) (by clear * - hq5 hs30_eq hbb hbb_le hs3_eq; omega)
      (by clear * - hq5 hs30_eq hbb hbb_le hs3_eq; omega)
      (by rcases hbb with rfl | rfl; clear * - hq5 hs30_eq hs3_eq hb1; omega; have := haux.2.2.2 rfl; clear * - this hq5 hs30_eq hbb_le hs3_eq; omega)
  have hR2 := smallM_binR_mid_disj (N := ((t - 3 : ℕ) : ℤ)) (A := 0) (E := 0) (mx := ((t - 3 : ℕ) : ℤ))
    (B1 := (b1 : ℤ)) (s := (s2 : ℤ)) (by clear * - ht7; omega) (by clear * - hb1; omega) (Int.natCast_nonneg s2)
    (Or.inl ⟨rfl, rfl, rfl, by clear * - ht7 hs2_b; omega⟩)
  have hFR : (((b3 - 2) + b2 + b1 : ℕ) : ℤ) ≤
      binR ((p - 1 : ℕ) : ℤ) 1 0 ((p - 1 : ℕ) : ℤ) (b1 : ℤ) (s1 : ℤ) +
      binR ((t - 3 : ℕ) : ℤ) 0 0 ((t - 3 : ℕ) : ℤ) (b1 : ℤ) (s2 : ℤ) +
      binR ((q - 1 : ℕ) : ℤ) 0 1 ((q - 2 : ℕ) : ℤ) (b1 : ℤ) (s3 : ℤ) := by
    rw [hR1, hR3]
    rcases hR2 with hr2 | hr2
    · rw [hr2]; clear * - hp2 hq5 ht7 hsb3 hb2 hb1 hsc3 hc2 hc2_3 hd_a hd_b hd_c hbc3 hs1_eq hs30_eq hbb_le hs3_eq hs_sum; omega
    · clear * - hr2 hp2 hq5 ht7 hsb3 hb2 hb1 hd_a hd_b hs1_eq hs30_eq hbb_le hs3_eq hs_sum; omega
  have hcp : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by clear * - hp2; omega
  have hct : ((t - 3 : ℕ) : ℤ) = (t : ℤ) - 3 := by clear * - ht7; omega
  have hcq : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by clear * - hq5; omega
  have hcq2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by clear * - hq5; omega
  have har : 3 ≤ t ∧ 2 ≤ q ∧ p + t + q + s = d ∧
      (p - 1) + (t - 3) + (q - 1) = ((b3 - 2) + b2 + b1) + ((c3 - 2) + c2) ∧
      2 * (s : ℤ) = ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) + ((c3 - 2 : ℕ) : ℤ) + 2 ∧
      2 * ((((b3 - 2 : ℕ) + b2 + b1 : ℕ) : ℤ) - (((c3 - 2 : ℕ) + c2 : ℕ) : ℤ)) =
        ((c3 - 2 : ℕ) : ℤ) - (((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ)) := by
    clear * - hp2 hq5 ht7 hs5 hsb3 hb2 hb1 hsc3 hd_a hd_b hd_c hbc3; omega
  rcases chain3_of_3bin_bounds_b2_ge2 (d := d) (f1 := p) (f2 := t) (f3 := q) (s := s)
      (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2)
      (s1 := s1) (s2 := s2) (s3 := s3) (del1 := 1) (del2 := 0) (del3 := -1)
      (Or.inl rfl) (Or.inr rfl) (by norm_num) hp2 har.1 har.2.1 hb2
      har.2.2.1 hs_sum har.2.2.2.1
      (by simpa using har.2.2.2.2.1) (by simpa using har.2.2.2.2.2)
      (by simpa [hcp] using h1) (by simpa [hct] using h2) (by simpa [hcq, hcq2] using h3)
      (by simpa [hcp, hct, hcq] using hFL) (by simpa [hcp, hct, hcq, hcq2] using hFR) with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hx]; exact congrArg (p ::ₘ ·) (Multiset.cons_swap t q _)
  · rw [hy, show b3 - 2 + 2 = b3 by clear * - hs5 hsb3; omega]
  · rw [hz, show c3 - 2 + 2 = c3 by clear * - hs5 hsc3; omega]

private lemma smallM_m3_solve {d p q t s b3 b2 b1 c3 c2 s1 s2 s3 bb s3_0 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq5 : 5 ≤ q) (ht7 : 7 ≤ t)
    (hs5 : 5 ≤ s) (hbig : 6 ≤ s ∨ 31 ≤ d)
    (hsb3 : s < b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hsc3 : s < c3) (hc2 : 1 ≤ c2) (hc2_3 : c2 ≤ 3)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = 2 * s + b1 + 2)
    (hpq_even : p % 2 = 0 ∨ q % 2 = 0)
    (hs1_p : p - 2 ≤ 2 * s1 ∧ 2 * s1 ≤ p - 1 ∧ (p % 2 = 0 → 2 * s1 = p - 2) ∧ (p % 2 = 1 → 2 * s1 = p - 1))
    (hs30_p : q - 2 ≤ 2 * s3_0 ∧ 2 * s3_0 ≤ q - 1 ∧ (q % 2 = 0 → 2 * s3_0 = q - 2) ∧ (q % 2 = 1 → 2 * s3_0 = q - 1))
    (hbb : bb = 0 ∨ bb = 1) (hbb_le : 3 * bb ≤ s3_0) (hs3_eq : s3 = s3_0 - 3 * bb)
    (hs_sum : s1 + s2 + s3 = s)
    (hB : s1 ≤ b3 - 2 ∧ s3 ≤ b3 - 2 ∧ s2 ≤ b3 - 3 ∧ p - 1 + s1 ≤ 3 * (b3 - 2) + 1 ∧ q - 1 + s3 ≤ 3 * (b3 - 2) + 1)
    (haux : (3 ≤ p → 1 ≤ s1) ∧ (s3 = 0 → 7 ≤ p ∧ s = 5 ∧ 3 ≤ b1) ∧
      (bb = 1 → s < s1 + s3_0 ∨ b3 - 2 < s3_0) ∧ (bb = 1 → 3 ≤ s3 + b1))
    (hs2_b : 2 * s2 ≤ t - 4 ∧ t - 15 ≤ 2 * s2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h1 : binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (s1 : ℤ) ≤
      binR ((p - 1 : ℕ) : ℤ) 1 0 ((p - 1 : ℕ) : ℤ) (b1 : ℤ) (s1 : ℤ) :=
    smallM_binL_le_binR_end (by clear * - hs5 hsb3; omega) (by clear * - hb1; omega) (by clear * - hp2; omega)
      (Or.inl ⟨rfl, rfl, rfl, rfl, Int.natCast_nonneg s1, by clear * - hp2 hs1_p; omega,
        by clear * - hB; omega, fun h => Or.inl (by have := haux.1 (by clear * - h hp2; omega); clear * - this; omega)⟩)
  have h2 : binL ((t - 3 : ℕ) : ℤ) (-1) 1 0 ((b3 - 2 : ℕ) : ℤ) (s2 : ℤ) ≤
      binR ((t - 3 : ℕ) : ℤ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) (b1 : ℤ) (s2 : ℤ) :=
    smallM_binL_le_binR_mid (by clear * - hs5 hsb3; omega) (by clear * - hb1; omega) (by clear * - ht7; omega)
      (Int.natCast_nonneg s2) (by clear * - hB; omega) (by clear * - ht7 hs2_b; omega)
      (Or.inr ⟨rfl, rfl, rfl, rfl, by clear * - ht7 hs2_b; omega⟩)
  have h3 : binL ((q - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (s3 : ℤ) ≤
      binR ((q - 1 : ℕ) : ℤ) 1 0 ((q - 1 : ℕ) : ℤ) (b1 : ℤ) (s3 : ℤ) :=
    smallM_binL_le_binR_end (by clear * - hs5 hsb3; omega) (by clear * - hb1; omega) (by clear * - hq5; omega)
      (Or.inl ⟨rfl, rfl, rfl, rfl, Int.natCast_nonneg s3, by clear * - hq5 hs30_p hbb_le hs3_eq; omega,
        by clear * - hB; omega, fun _ => by
        by_cases hs30' : s3 = 0
        · exact Or.inr ⟨by clear * - hq5; omega, by have := haux.2.1 hs30'; clear * - this; omega⟩
        · exact Or.inl (by clear * - hs30'; omega)⟩)
  have hFL := smallM_hFL_m3 hp2 hpq hqt hq5 ht7 hs5 hbig hsb3 hb2 hb1 hsc3 hc2_3 hd_a hd_b hd_c hbc3
    hpq_even hs1_p.2.2 hs30_p.2.2 hbb hbb_le hs3_eq hs_sum hB.2.2.2.1 hB.2.2.2.2 haux.2.1 haux.2.2.1 haux.2.2.2
  have hR1 : binR ((p - 1 : ℕ) : ℤ) 1 0 ((p - 1 : ℕ) : ℤ) (b1 : ℤ) (s1 : ℤ) =
      (s1 : ℤ) + (if p % 2 = 0 then 1 else 0) :=
    smallM_binR_end_eq (by clear * - hp2 hs1_p; split_ifs <;> omega) (by clear * - hp2 hs1_p; split_ifs <;> omega)
      (by clear * - hp2 hs1_p; split_ifs <;> omega) (by clear * - hp2 hs1_p hb1; split_ifs <;> omega)
  have hR3 : binR ((q - 1 : ℕ) : ℤ) 1 0 ((q - 1 : ℕ) : ℤ) (b1 : ℤ) (s3 : ℤ) =
      (s3 : ℤ) + (if q % 2 = 0 then 1 else 0) + 4 * (bb : ℤ) :=
    smallM_binR_end_eq (by clear * - hq5 hs30_p hbb_le hs3_eq; split_ifs <;> omega)
      (by clear * - hq5 hs30_p hbb hbb_le hs3_eq; split_ifs <;> omega)
      (by clear * - hq5 hs30_p hbb hbb_le hs3_eq; split_ifs <;> omega)
      (by rcases hbb with rfl | rfl
          · clear * - hq5 hs30_p hs3_eq hb1; split_ifs <;> omega
          · have := haux.2.2.2 rfl; clear * - this hq5 hs30_p hbb_le hs3_eq; split_ifs <;> omega)
  have hR2 := smallM_binR_mid_disj (N := ((t - 3 : ℕ) : ℤ)) (A := -1) (E := 1) (mx := ((t - 3 : ℕ) : ℤ) - 1)
    (B1 := (b1 : ℤ)) (s := (s2 : ℤ)) (by clear * - ht7; omega) (by clear * - hb1; omega) (Int.natCast_nonneg s2)
    (Or.inr ⟨rfl, rfl, rfl, by clear * - ht7 hs2_b; omega⟩)
  have hFR : (((b3 - 2) + b2 + b1 : ℕ) : ℤ) ≤
      binR ((p - 1 : ℕ) : ℤ) 1 0 ((p - 1 : ℕ) : ℤ) (b1 : ℤ) (s1 : ℤ) +
      binR ((t - 3 : ℕ) : ℤ) (-1) 1 (((t - 3 : ℕ) : ℤ) - 1) (b1 : ℤ) (s2 : ℤ) +
      binR ((q - 1 : ℕ) : ℤ) 1 0 ((q - 1 : ℕ) : ℤ) (b1 : ℤ) (s3 : ℤ) := by
    rw [hR1, hR3]
    have h1e : 2 * s1 = p - (if p % 2 = 0 then 2 else 1) := by
      split_ifs with h
      · exact hs1_p.2.2.1 h
      · exact hs1_p.2.2.2 (by clear * - h; omega)
    have h3e : 2 * s3_0 = q - (if q % 2 = 0 then 2 else 1) := by
      split_ifs with h
      · exact hs30_p.2.2.1 h
      · exact hs30_p.2.2.2 (by clear * - h; omega)
    rcases hR2 with hr2 | hr2
    · rw [hr2]; clear * - hp2 hq5 ht7 hs5 hsb3 hb2 hb1 hsc3 hc2 hc2_3 hd_a hd_b hd_c hbc3 hpq_even h1e h3e hbb_le hs3_eq hs_sum; split_ifs at h1e h3e ⊢ <;> omega
    · clear * - hr2 hp2 hq5 ht7 hs5 hsb3 hb2 hb1 hd_a hd_b hpq_even h1e h3e hbb_le hs3_eq hs_sum; split_ifs at h1e h3e ⊢ <;> omega
  have hcp : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by clear * - hp2; omega
  have hct : ((t - 3 : ℕ) : ℤ) = (t : ℤ) - 3 := by clear * - ht7; omega
  have hct4 : ((t - 3 : ℕ) : ℤ) - 1 = (t : ℤ) - 3 - 1 := by clear * - ht7; omega
  have hcq : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by clear * - hq5; omega
  have har : 3 ≤ t ∧ 2 ≤ q ∧ p + t + q + s = d ∧
      (p - 1) + (t - 3) + (q - 1) = ((b3 - 2) + b2 + b1) + ((c3 - 2) + c2) ∧
      2 * (s : ℤ) = ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) + ((c3 - 2 : ℕ) : ℤ) + 2 ∧
      2 * ((((b3 - 2 : ℕ) + b2 + b1 : ℕ) : ℤ) - (((c3 - 2 : ℕ) + c2 : ℕ) : ℤ)) =
        ((c3 - 2 : ℕ) : ℤ) - (((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ)) := by
    clear * - hp2 hq5 ht7 hs5 hsb3 hb2 hb1 hsc3 hd_a hd_b hd_c hbc3; omega
  rcases chain3_of_3bin_bounds_b2_ge2 (d := d) (f1 := p) (f2 := t) (f3 := q) (s := s)
      (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2)
      (s1 := s1) (s2 := s2) (s3 := s3) (del1 := 1) (del2 := -2) (del3 := 1)
      (Or.inl rfl) (Or.inl rfl) (by norm_num) hp2 har.1 har.2.1 hb2
      har.2.2.1 hs_sum har.2.2.2.1
      (by simpa using har.2.2.2.2.1) (by simpa using har.2.2.2.2.2)
      (by simpa [hcp] using h1) (by simpa [hct, hct4] using h2) (by simpa [hcq] using h3)
      (by simpa [hcp, hct, hcq] using hFL) (by simpa [hcp, hct, hct4, hcq] using hFR) with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hx]; exact congrArg (p ::ₘ ·) (Multiset.cons_swap t q _)
  · rw [hy, show b3 - 2 + 2 = b3 by clear * - hs5 hsb3; omega]
  · rw [hz, show c3 - 2 + 2 = c3 by clear * - hs5 hsc3; omega]

private lemma realizable_h1_s_ge3_smallM {d p q t s b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hnot_sm : ¬ ((p = 2 ∧ q = 3) ∨ (p = 2 ∧ q = 4) ∨ (p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 4)))
    (hs3 : 3 ≤ s) (hbig : 6 ≤ s ∨ 31 ≤ d)
    (hsb3 : s < b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hsc3 : s < c3) (hc2 : 1 ≤ c2) (hc2_3 : c2 ≤ 3)
    (hM17 : d ≤ 3 * s + 17)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = 2 * s + b1 + 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hq5 : 5 ≤ q := by clear * - hp2 hpq hq3 hnot_sm; omega
  have hs5 : 5 ≤ s := by clear * - hs3 hbig hM17; omega
  have ht7 : 7 ≤ t := by clear * - hpq hqt hs5 hbig hsb3 hb2 hb1 hd_a hd_b; omega
  rcases smallM_choose_s hp2 hpq hqt hq5 hs5 hbig hsb3 hb2 hb1 hsc3 hc2_3 hM17 hd_a hd_b hd_c hbc3 with
    ⟨s1, s2, s3, bb, s3_0, hs1_p, hs30_p, hbb, hbb_le, hs3_eq, hs_sum, hB, haux, hs2_b⟩
  by_cases hpq_odd : p % 2 = 1 ∧ q % 2 = 1
  · exact smallM_m1_solve hp2 hpq hqt hq5 ht7 hs5 hbig hsb3 hb2 hb1 hsc3 hc2 hc2_3 hd_a hd_b hd_c hbc3
      hpq_odd (hs1_p.2.2.2 hpq_odd.1) (hs30_p.2.2.2 hpq_odd.2) hbb hbb_le hs3_eq hs_sum hB
      ⟨haux.1, haux.2.1, haux.2.2.1, haux.2.2.2.2⟩ ⟨hs2_b.2.1 hpq_odd, hs2_b.2.2⟩
  · exact smallM_m3_solve hp2 hpq hqt hq5 ht7 hs5 hbig hsb3 hb2 hb1 hsc3 hc2 hc2_3 hd_a hd_b hd_c hbc3
      (by omega) hs1_p hs30_p hbb hbb_le hs3_eq hs_sum hB
      ⟨haux.1, haux.2.2.1, haux.2.2.2.1, haux.2.2.2.2⟩ ⟨hs2_b.1, hs2_b.2.2⟩

-- =====================================================================
-- Section 4D: Main Universal Mode 1 Engine (`s ≥ 3`, `6 ≤ s ∨ 31 ≤ d`,
--   `c2 ≥ 4 ∨ d - 3 * s ≥ 18`, `(p, q) ∉ {(2,3),(2,4),(3,3),(3,4),(4,4)}`)
-- =====================================================================

private def vHi (N A E B3 : ℤ) : ℕ :=
  let v := v0 N A E B3
  if max ((N + (v : ℤ) - E + 2) / 3) ((N + (v : ℤ) - E - B3 + 1) / 2) < (N + A - (v : ℤ) + 1) / 2
  then v + 1 else v

private lemma binL_eq_max_L2_L3_of_ge_vHi {N A E mn B3 : ℤ} {s : ℕ}
    (hB3 : 2 ≤ B3) (hN : 1 ≤ N)
    (htype : (A = 1 ∧ E = 0 ∧ mn = 1) ∨ (A = 0 ∧ E = 0 ∧ mn = 0) ∨ (A = 0 ∧ E = 1 ∧ mn = 0))
    (hN2_E1 : E = 1 → 2 ≤ N)
    (hs : vHi N A E B3 ≤ s) :
    (3 * binL N A E mn B3 s ≤ (N + (s : ℤ) - E) + 2 ∨
     2 * binL N A E mn B3 s ≤ (N + (s : ℤ) - E) - B3 + 1) ∧
    (2 * binL N A E mn B3 s ≤ (N + (s : ℤ) - E) + (if (N + (s : ℤ) - E) ≤ 1 then 1 else 0)) := by
  have hL1_le : (N + A - (s : ℤ) + 1) / 2 ≤ max ((N + (s : ℤ) - E + 2) / 3) ((N + (s : ℤ) - E - B3 + 1) / 2) := by
    dsimp only [vHi] at hs
    obtain ⟨v, hv⟩ : ∃ v : ℕ, v = v0 N A E B3 := ⟨_, rfl⟩
    rw [← hv] at hs
    split_ifs at hs with hlt
    · have hsv : (v : ℤ) + 1 ≤ (s : ℤ) := by omega
      have hge_min : min ((N + 3 * A + 2 * E) / 5) ((A + E + B3) / 2) ≤ (v : ℤ) := by rw [hv]; dsimp only [v0]; omega
      rcases min_le_iff.mp hge_min with h1 | h2
      · exact le_trans (by clear * - h1 hsv; omega) (le_max_left _ _)
      · exact le_trans (by clear * - h2 hsv; omega) (le_max_right _ _)
    · have hle := not_lt.mp hlt
      have hsv : (v : ℤ) ≤ (s : ℤ) := by omega
      rcases max_choice ((N + (v : ℤ) - E + 2) / 3) ((N + (v : ℤ) - E - B3 + 1) / 2) with h | h <;> rw [h] at hle
      · exact le_trans (by clear * - hle hsv; omega) (le_max_left _ _)
      · exact le_trans (by clear * - hle hsv; omega) (le_max_right _ _)
  have hmn_le : mn ≤ (N + (s : ℤ) - E + 2) / 3 := by
    rcases htype with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · clear * - hN; omega
    · clear * - hN; omega
    · have := hN2_E1 rfl; clear * - this; omega
  have hbin : binL N A E mn B3 s = max ((N + (s : ℤ) - E + 2) / 3) ((N + (s : ℤ) - E - B3 + 1) / 2) := by
    dsimp only [binL]
    exact max_eq_right (max_le (le_trans hmn_le (le_max_left _ _)) hL1_le)
  rw [hbin]
  rcases max_choice ((N + (s : ℤ) - E + 2) / 3) ((N + (s : ℤ) - E - B3 + 1) / 2) with h | h <;> rw [h]
  · exact ⟨Or.inl (by omega), by split_ifs <;> omega⟩
  · exact ⟨Or.inr (by omega), by split_ifs <;> omega⟩

private lemma binL_vHi_eq_v0 {N A E mn B3 : ℤ}
    (hB3 : 2 ≤ B3) (hN : 1 ≤ N)
    (htype : (A = 1 ∧ E = 0 ∧ mn = 1) ∨ (A = 0 ∧ E = 0 ∧ mn = 0) ∨ (A = 0 ∧ E = 1 ∧ mn = 0))
    (hN2_E1 : E = 1 → 2 ≤ N)
    (hdiff : vHi N A E B3 = v0 N A E B3 + 1) :
    binL N A E mn B3 (v0 N A E B3 + 1) = binL N A E mn B3 (v0 N A E B3) := by
  obtain ⟨v, hv⟩ : ∃ v : ℕ, v = v0 N A E B3 := ⟨_, rfl⟩
  rw [← hv]
  have hlt : max ((N + (v : ℤ) - E + 2) / 3) ((N + (v : ℤ) - E - B3 + 1) / 2) < (N + A - (v : ℤ) + 1) / 2 := by
    dsimp only [vHi] at hdiff; rw [← hv] at hdiff; split_ifs at hdiff with h; exact h; omega
  have hL0 : binL N A E mn B3 v = (N + A - (v : ℤ) + 1) / 2 := by
    rw [hv]
    rcases htype with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact binL_le_L1_of_le_v0 (by omega) hN (Or.inl ⟨rfl, rfl, rfl⟩) (le_refl _)
    · exact binL_le_L1_of_le_v0 (by omega) hN (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (le_refl _)
    · exact binL_le_L1_of_le_v0 (by omega) hN (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (le_refl _)
  have hv_ge : min ((N + 3 * A + 2 * E) / 5) ((A + E + B3) / 2) ≤ (v : ℤ) := by rw [hv]; dsimp only [v0]; omega
  have hL1_ub : (N + A - ((v + 1 : ℕ) : ℤ) + 1) / 2 ≤
      max ((N + ((v + 1 : ℕ) : ℤ) - E + 2) / 3) ((N + ((v + 1 : ℕ) : ℤ) - E - B3 + 1) / 2) := by
    rcases min_le_iff.mp hv_ge with h1 | h2
    · exact le_trans (by clear * - h1; omega) (le_max_left _ _)
    · exact le_trans (by clear * - h2; omega) (le_max_right _ _)
  have hmn : mn ≤ (N + ((v + 1 : ℕ) : ℤ) - E + 2) / 3 := by
    rcases htype with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · clear * - hN; omega
    · clear * - hN; omega
    · have := hN2_E1 rfl; clear * - this; omega
  have hL1_eq : binL N A E mn B3 (v + 1) =
      max ((N + ((v + 1 : ℕ) : ℤ) - E + 2) / 3) ((N + ((v + 1 : ℕ) : ℤ) - E - B3 + 1) / 2) := by
    dsimp only [binL]; exact max_eq_right (max_le (le_trans hmn (le_max_left _ _)) hL1_ub)
  rcases max_lt_iff.mp hlt with ⟨hlt1, hlt2⟩
  rw [hL0, hL1_eq]
  rcases min_le_iff.mp hv_ge with h1 | h2
  · have hge1 : (N + A - (v : ℤ) + 1) / 2 ≤ (N + ((v + 1 : ℕ) : ℤ) - E + 2) / 3 := by clear * - h1; omega
    have hle1 : (N + ((v + 1 : ℕ) : ℤ) - E + 2) / 3 ≤ (N + A - (v : ℤ) + 1) / 2 := by clear * - hlt1; omega
    have hle2 : (N + ((v + 1 : ℕ) : ℤ) - E - B3 + 1) / 2 ≤ (N + A - (v : ℤ) + 1) / 2 := by clear * - hlt2; omega
    clear * - hge1 hle1 hle2; omega
  · have hge2 : (N + A - (v : ℤ) + 1) / 2 ≤ (N + ((v + 1 : ℕ) : ℤ) - E - B3 + 1) / 2 := by clear * - h2; omega
    have hle1 : (N + ((v + 1 : ℕ) : ℤ) - E + 2) / 3 ≤ (N + A - (v : ℤ) + 1) / 2 := by clear * - hlt1; omega
    have hle2 : (N + ((v + 1 : ℕ) : ℤ) - E - B3 + 1) / 2 ≤ (N + A - (v : ℤ) + 1) / 2 := by clear * - hlt2; omega
    clear * - hge2 hle1 hle2; omega

private lemma vHi_le_binHi_mode1 {N A E mn mx B3 B1 : ℤ} {smax : ℕ}
    (hB3 : 2 ≤ B3) (hB1 : 1 ≤ B1) (hN : 1 ≤ N)
    (htype : (A = 1 ∧ E = 0 ∧ mn = 1 ∧ mx = N) ∨
      (A = 0 ∧ E = 0 ∧ mn = 0 ∧ mx = N ∧ 4 ≤ N) ∨
      (A = 0 ∧ E = 1 ∧ mn = 0 ∧ mx = N - 1 ∧ 2 ≤ N))
    (hlo_hi : binLo N A E mn mx B3 B1 ≤ binHi N A E mn mx B3 B1 smax)
    (hvh_le_s : vHi N A E B3 ≤ smax) :
    vHi N A E B3 ≤ binHi N A E mn mx B3 B1 smax := by
  by_cases hdiff : vHi N A E B3 = v0 N A E B3
  · rw [hdiff]
    rcases htype with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, rfl, _⟩
    · exact v0_le_binHi_unbounded (by omega) hB1 hN (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (by omega) hlo_hi (by omega)
    · exact v0_le_binHi_unbounded (by omega) hB1 hN (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) (by omega) hlo_hi (by omega)
    · exact v0_le_binHi_unbounded (by omega) hB1 hN (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) (by omega) hlo_hi (by omega)
  · obtain ⟨v, hv⟩ : ∃ v : ℕ, v = v0 N A E B3 := ⟨_, rfl⟩
    have hvh_eq : vHi N A E B3 = v + 1 := by dsimp only [vHi] at hdiff ⊢; rw [← hv] at hdiff ⊢; split_ifs at hdiff ⊢ <;> omega
    have hlt : max ((N + (v : ℤ) - E + 2) / 3) ((N + (v : ℤ) - E - B3 + 1) / 2) < (N + A - (v : ℤ) + 1) / 2 := by
      dsimp only [vHi] at hdiff; rw [← hv] at hdiff; split_ifs at hdiff with h; exact h; omega
    have hv_ub : 5 * (v : ℤ) ≤ N + 3 * A + 2 * E ∧ 2 * (v : ℤ) ≤ A + E + B3 := by
      by_cases hv0 : v = 0
      · subst hv0; rcases htype with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, rfl, _⟩ <;> omega
      · have : (v : ℤ) ≤ min ((N + 3 * A + 2 * E) / 5) ((A + E + B3) / 2) := by rw [hv] at hv0 ⊢; dsimp only [v0] at hv0 ⊢; omega
        exact ⟨by have := le_trans this (min_le_left _ _); omega, by have := le_trans this (min_le_right _ _); omega⟩
    have hv_ge : min ((N + 3 * A + 2 * E) / 5) ((A + E + B3) / 2) ≤ (v : ℤ) := by rw [hv]; dsimp only [v0]; omega
    have hlt1 : (N + (v : ℤ) - E + 2) / 3 < (N + A - (v : ℤ) + 1) / 2 := lt_of_le_of_lt (le_max_left _ _) hlt
    have hlt2 : (N + (v : ℤ) - E - B3 + 1) / 2 < (N + A - (v : ℤ) + 1) / 2 := lt_of_le_of_lt (le_max_right _ _) hlt
    have hraw : ((v + 1 : ℕ) : ℤ) ≤ binHiRaw N A E mn mx B3 smax := by
      dsimp only [binHiRaw]
      rcases htype with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hN4⟩ | ⟨rfl, rfl, rfl, rfl, hN2⟩
      · refine le_min (by omega) (le_min (by clear * - hB3 hN hv_ub hlt1 hlt2; omega)
          (le_min (by clear * - hB3 hN hv_ub hlt1 hlt2; omega)
          (le_min (by clear * - hB3 hN hv_ub hlt1 hlt2; omega)
          (le_min (by clear * - hB3 hN hv_ub hlt1 hlt2; omega)
                  (by clear * - hB3 hN hv_ub hlt1 hlt2; omega)))))
      · refine le_min (by omega) (le_min (by clear * - hB3 hN4 hv_ub hlt1 hlt2; omega)
          (le_min (by clear * - hB3 hN4 hv_ub hlt1 hlt2; omega)
          (le_min (by clear * - hB3 hN4 hv_ub hlt1 hlt2; omega)
          (le_min (by clear * - hB3 hN4 hv_ub hlt1 hlt2; omega)
                  (by clear * - hB3 hN4 hv_ub hlt1 hlt2; omega)))))
      · refine le_min (by omega) (le_min (by clear * - hB3 hN2 hv_ub hlt1 hlt2; omega)
          (le_min (by clear * - hB3 hN2 hv_ub hlt1 hlt2; omega)
          (le_min (by clear * - hB3 hN2 hv_ub hlt1 hlt2; omega)
          (le_min (by clear * - hB3 hN2 hv_ub hlt1 hlt2; omega)
                  (by clear * - hB3 hN2 hv_ub hlt1 hlt2; omega)))))
    have hval : binL N A E mn B3 (v + 1) ≤ binR N A E mx B1 (v + 1) := by
      have htype3 : (A = 1 ∧ E = 0 ∧ mn = 1) ∨ (A = 0 ∧ E = 0 ∧ mn = 0) ∨ (A = 0 ∧ E = 1 ∧ mn = 0) := by
        rcases htype with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, rfl, _⟩ <;> simp
      have h_eq : binL N A E mn B3 (v + 1) = (N + A - (v : ℤ) + 1) / 2 := by
        have hb := binL_vHi_eq_v0 hB3 hN htype3 (by rcases htype with ⟨_, h, _, _⟩ | ⟨_, h, _, _, _⟩ | ⟨_, _, _, _, h2⟩ <;> omega) (by omega)
        rw [← hv] at hb; rw [hb, hv]
        rcases htype3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact binL_le_L1_of_le_v0 (by omega) hN (Or.inl ⟨rfl, rfl, rfl⟩) (le_refl _)
        · exact binL_le_L1_of_le_v0 (by omega) hN (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (le_refl _)
        · exact binL_le_L1_of_le_v0 (by omega) hN (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (le_refl _)
      rw [h_eq]; simp only [binR, le_min_iff]
      rcases htype with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hN4⟩ | ⟨rfl, rfl, rfl, rfl, hN2⟩
      · exact ⟨⟨by clear * - hN hv_ub hv_ge hlt1 hB3 hlt2; omega, by clear * - hN hv_ub hv_ge hlt1 hB3 hlt2; omega⟩,
          ⟨by clear * - hN hv_ub hv_ge hlt1 hB3 hlt2; omega, by clear * - hB1 hN hv_ub hv_ge hlt1 hB3 hlt2; omega⟩⟩
      · exact ⟨⟨by clear * - hN4 hv_ub hv_ge hlt1 hB3 hlt2; omega, by clear * - hN4 hv_ub hv_ge hlt1 hB3 hlt2; omega⟩,
          ⟨by clear * - hN4 hv_ub hv_ge hlt1 hB3 hlt2; omega, by clear * - hB1 hN4 hv_ub hv_ge hlt1 hB3 hlt2; omega⟩⟩
      · exact ⟨⟨by clear * - hN2 hv_ub hv_ge hlt1 hB3 hlt2; omega, by clear * - hN2 hv_ub hv_ge hlt1 hB3 hlt2; omega⟩,
          ⟨by clear * - hN2 hv_ub hv_ge hlt1 hB3 hlt2; omega, by clear * - hB1 hN2 hv_ub hv_ge hlt1 hB3 hlt2; omega⟩⟩
    rw [hvh_eq]
    exact le_binHi_of_valid hraw hval

private lemma binHi_mode1_lb1 {p B3 B1 s : ℕ} (hp2 : 2 ≤ p) (hs3 : 3 ≤ s) (hB3 : s - 1 ≤ B3) (hB1 : 1 ≤ B1) :
    (if p = 3 then 1 else min s (min ((p - 2) / 2) ((p + 3 * B3 - 1) / 5))) ≤
      binHi ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) (B3 : ℤ) (B1 : ℤ) s := by
  by_cases hp3 : p = 3
  · subst hp3; rw [if_pos rfl]
    apply le_binHi_of_valid
    · dsimp only [binHiRaw]; clear * - hs3 hB3; omega
    · dsimp only [binL, binR]; clear * - hs3 hB3 hB1; omega
  · rw [if_neg hp3]
    obtain ⟨u, hu_eq, hu1, hu2, hu3⟩ : ∃ u : ℕ, u = min s (min ((p - 2) / 2) ((p + 3 * B3 - 1) / 5)) ∧
        u ≤ s ∧ u ≤ (p - 2) / 2 ∧ u ≤ (p + 3 * B3 - 1) / 5 :=
      ⟨_, rfl, min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
        le_trans (min_le_right _ _) (min_le_right _ _)⟩
    have hu_lb : 4 ≤ p → 1 ≤ u := fun h4 => by
      rw [hu_eq]; exact le_min (by omega) (le_min (by omega) (by omega))
    rw [← hu_eq]
    apply le_binHi_of_valid
    · dsimp only [binHiRaw]
      refine le_min (by clear * - hu1; omega) (le_min (by clear * - hp2 hp3 hu2; omega)
        (le_min (by clear * - hp2 hp3 hu2; omega) (le_min (by clear * - hp2 hp3 hs3 hB3 hu2; omega)
        (le_min (by clear * - hp2 hp3 hu2; omega) (by clear * - hp2 hp3 hu3; omega)))))
    · simp only [binL, binR, le_min_iff, max_le_iff]
      refine ⟨⟨⟨⟨by clear * - hp2 hp3 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega,
          by clear * - hp2 hp3 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega⟩,
        ⟨by clear * - hp2 hp3 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega,
          by clear * - hp2 hp3 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega⟩⟩,
        ⟨⟨by clear * - hp2 hp3 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega,
          by clear * - hp2 hp3 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega⟩,
        ⟨by clear * - hp2 hp3 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega,
          by clear * - hp2 hp3 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega⟩⟩⟩,
        ⟨⟨⟨by clear * - hp2 hp3 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega,
          by clear * - hp2 hp3 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega⟩,
        ⟨by clear * - hp2 hp3 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega,
          by clear * - hp2 hp3 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega⟩⟩,
        ⟨⟨by clear * - hp2 hp3 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega,
          by clear * - hp2 hp3 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega⟩,
        ⟨by clear * - hp2 hp3 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega,
          by clear * - hp2 hp3 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega⟩⟩⟩⟩

private lemma binHi_mode1_lb2 {t B3 B1 s : ℕ} (ht5 : 5 ≤ t) (_hs3 : 3 ≤ s) (_hB3 : s - 1 ≤ B3) (hB1 : 1 ≤ B1) :
    min s (min ((t - 5) / 2) ((t - 5 + 3 * B3) / 5)) ≤
      binHi ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (B1 : ℤ) s := by
  obtain ⟨u, hu_eq, hu1, hu2, hu3⟩ : ∃ u : ℕ, u = min s (min ((t - 5) / 2) ((t - 5 + 3 * B3) / 5)) ∧
      u ≤ s ∧ u ≤ (t - 5) / 2 ∧ u ≤ (t - 5 + 3 * B3) / 5 :=
    ⟨_, rfl, min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  rw [← hu_eq]
  apply le_binHi_of_valid
  · dsimp only [binHiRaw]
    refine le_min (by clear * - hu1; omega) (le_min (by clear * - ht5 hu2; omega)
      (le_min (by clear * - ht5 hu2; omega) (le_min (by clear * - ht5 hu2; omega)
      (le_min (by clear * - ht5 hu2; omega) (by clear * - ht5 hu3; omega)))))
  · simp only [binL, binR, le_min_iff, max_le_iff]
    refine ⟨⟨⟨⟨by clear * - ht5 hB1 hu1 hu2 hu3; omega,
        by clear * - ht5 hB1 hu1 hu2 hu3; omega⟩,
      ⟨by clear * - ht5 hB1 hu1 hu2 hu3; omega,
        by clear * - ht5 hB1 hu1 hu2 hu3; omega⟩⟩,
      ⟨⟨by clear * - ht5 hB1 hu1 hu2 hu3; omega,
        by clear * - ht5 hB1 hu1 hu2 hu3; omega⟩,
      ⟨by clear * - ht5 hB1 hu1 hu2 hu3; omega,
        by clear * - ht5 hB1 hu1 hu2 hu3; omega⟩⟩⟩,
      ⟨⟨⟨by clear * - ht5 hB1 hu1 hu2 hu3; omega,
        by clear * - ht5 hB1 hu1 hu2 hu3; omega⟩,
      ⟨by clear * - ht5 hB1 hu1 hu2 hu3; omega,
        by clear * - ht5 hB1 hu1 hu2 hu3; omega⟩⟩,
      ⟨⟨by clear * - ht5 hB1 hu1 hu2 hu3; omega,
        by clear * - ht5 hB1 hu1 hu2 hu3; omega⟩,
      ⟨by clear * - ht5 hB1 hu1 hu2 hu3; omega,
        by clear * - ht5 hB1 hu1 hu2 hu3; omega⟩⟩⟩⟩

private lemma binHi_mode1_lb3 {q B3 B1 s : ℕ} (hq5 : 5 ≤ q) (hs3 : 3 ≤ s) (hB3 : s - 1 ≤ B3) (hB1 : 1 ≤ B1) :
    min s (min (if q = 5 ∨ q = 6 then 2 else (q - 2) / 2) ((q + 3 * B3) / 5)) ≤
      binHi ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) (B3 : ℤ) (B1 : ℤ) s := by
  by_cases hq56 : q = 5 ∨ q = 6
  · rw [if_pos hq56]
    obtain ⟨u, hu_eq, hu1, hu2, hu3⟩ : ∃ u : ℕ, u = min s (min 2 ((q + 3 * B3) / 5)) ∧
        u ≤ s ∧ u ≤ 2 ∧ u ≤ (q + 3 * B3) / 5 :=
      ⟨_, rfl, min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
        le_trans (min_le_right _ _) (min_le_right _ _)⟩
    have hu_lb : 2 ≤ u := by rw [hu_eq]; exact le_min (by omega) (le_min (le_refl 2) (by rcases hq56 with rfl | rfl <;> omega))
    rw [← hu_eq]
    apply le_binHi_of_valid
    · dsimp only [binHiRaw]; rcases hq56 with rfl | rfl <;> (clear * - hs3 hB3 hu1 hu2 hu3; omega)
    · dsimp only [binL, binR]; rcases hq56 with rfl | rfl <;> (clear * - hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega)
  · rw [if_neg hq56]
    have hq7 : 7 ≤ q := by clear * - hq5 hq56; omega
    obtain ⟨u, hu_eq, hu1, hu2, hu3⟩ : ∃ u : ℕ, u = min s (min ((q - 2) / 2) ((q + 3 * B3) / 5)) ∧
        u ≤ s ∧ u ≤ (q - 2) / 2 ∧ u ≤ (q + 3 * B3) / 5 :=
      ⟨_, rfl, min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
        le_trans (min_le_right _ _) (min_le_right _ _)⟩
    have hu_lb : 2 ≤ u := by rw [hu_eq]; exact le_min (by omega) (le_min (by omega) (by omega))
    rw [← hu_eq]
    apply le_binHi_of_valid
    · dsimp only [binHiRaw]
      refine le_min (by clear * - hu1; omega) (le_min (by clear * - hq7 hu2; omega)
        (le_min (by clear * - hq7 hu2; omega) (le_min (by clear * - hq7 hs3 hB3 hu2; omega)
        (le_min (by clear * - hq7 hu2; omega) (by clear * - hq7 hu3; omega)))))
    · simp only [binL, binR, le_min_iff, max_le_iff]
      refine ⟨⟨⟨⟨by clear * - hq7 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega,
          by clear * - hq7 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega⟩,
        ⟨by clear * - hq7 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega,
          by clear * - hq7 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega⟩⟩,
        ⟨⟨by clear * - hq7 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega,
          by clear * - hq7 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega⟩,
        ⟨by clear * - hq7 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega,
          by clear * - hq7 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega⟩⟩⟩,
        ⟨⟨⟨by clear * - hq7 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega,
          by clear * - hq7 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega⟩,
        ⟨by clear * - hq7 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega,
          by clear * - hq7 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega⟩⟩,
        ⟨⟨by clear * - hq7 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega,
          by clear * - hq7 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega⟩,
        ⟨by clear * - hq7 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega,
          by clear * - hq7 hs3 hB3 hB1 hu1 hu2 hu3 hu_lb; omega⟩⟩⟩⟩

private lemma binL_mode1_ub {p q t B3 B1 : ℕ} (hp2 : 2 ≤ p) (hq5 : 5 ≤ q) (ht5 : 5 ≤ t)
    (hB3 : 2 ≤ B3) (hB1 : 1 ≤ B1) :
    max (binLo ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) (B3 : ℤ) (B1 : ℤ))
        (uHi ((p - 1 : ℕ) : ℤ) 1 0 (B1 : ℤ)) ≤
      (if p = 2 then 0 else if p = 3 then 1 else ((p + 3 : ℤ) - 3 * (B1 : ℤ)).toNat / 5) ∧
    max (binLo ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (B1 : ℤ))
        (uHi ((t - 3 : ℕ) : ℤ) 0 0 (B1 : ℤ)) ≤
      (((t - 1 : ℤ) - 3 * (B1 : ℤ)).toNat / 5) ∧
    max (binLo ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) (B3 : ℤ) (B1 : ℤ))
        (uHi ((q - 1 : ℕ) : ℤ) 0 1 (B1 : ℤ)) ≤
      (((q + 4 : ℤ) - 3 * (B1 : ℤ)).toNat / 5) := by
  refine ⟨max_le ?_ ?_, max_le ?_ ?_, max_le ?_ ?_⟩
  · by_cases hp2' : p = 2
    · subst hp2'; rw [if_pos rfl]; dsimp only [binLo]; rw [if_pos]; dsimp only [binL, binR]; clear * - hB3 hB1; omega
    · rw [if_neg hp2']
      by_cases hp3' : p = 3
      · subst hp3'; rw [if_pos rfl]; dsimp only [binLo]; split_ifs <;> omega
      · rw [if_neg hp3']
        dsimp only [binLo]
        split_ifs with h
        · exact Nat.zero_le _
        · have h5B : 5 ≤ p ∧ B1 = 1 := by
            by_contra hc; apply h; dsimp only [binL, binR]; clear * - hp2 hp2' hp3' hB3 hB1 hc; omega
          clear * - h5B; omega
  · obtain ⟨u, hu⟩ : ∃ u : ℕ, u = u0 ((p - 1 : ℕ) : ℤ) 1 0 (B1 : ℤ) := ⟨_, rfl⟩
    dsimp only [uHi]; rw [← hu]
    have hu_eq : u = ((((p - 1 : ℕ) : ℤ) + 2 - 3 * (B1 : ℤ)) / 5).toNat := by rw [hu]; dsimp only [u0]; omega
    by_cases hp2' : p = 2
    · subst hp2'; rw [if_pos rfl]; split_ifs with hlt <;> (clear * - hB1 hu_eq hlt; omega)
    · rw [if_neg hp2']
      by_cases hp3' : p = 3
      · subst hp3'; rw [if_pos rfl]; split_ifs with hlt <;> (clear * - hB1 hu_eq hlt; omega)
      · rw [if_neg hp3']; split_ifs with hlt <;> (clear * - hp2 hp2' hp3' hB1 hu_eq hlt; omega)
  · have h0 : binLo ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (B1 : ℤ) = 0 := by
      dsimp only [binLo]; rw [if_pos]; dsimp only [binL, binR]; clear * - ht5 hB3 hB1; omega
    rw [h0]; exact Nat.zero_le _
  · obtain ⟨u, hu⟩ : ∃ u : ℕ, u = u0 ((t - 3 : ℕ) : ℤ) 0 0 (B1 : ℤ) := ⟨_, rfl⟩
    dsimp only [uHi]; rw [← hu]
    have hu_eq : u = ((((t - 3 : ℕ) : ℤ) - 3 * (B1 : ℤ)) / 5).toNat := by rw [hu]; dsimp only [u0]; omega
    split_ifs with hlt <;> (clear * - ht5 hB1 hu_eq hlt; omega)
  · dsimp only [binLo]
    split_ifs with h
    · exact Nat.zero_le _
    · have hB1' : B1 = 1 := by
        by_contra hc; apply h; dsimp only [binL, binR]; clear * - hq5 hB3 hB1 hc; omega
      clear * - hq5 hB1'; omega
  · obtain ⟨u, hu⟩ : ∃ u : ℕ, u = u0 ((q - 1 : ℕ) : ℤ) 0 1 (B1 : ℤ) := ⟨_, rfl⟩
    dsimp only [uHi]; rw [← hu]
    have hu_eq : u = ((((q - 1 : ℕ) : ℤ) + 3 - 3 * (B1 : ℤ)) / 5).toNat := by rw [hu]; dsimp only [u0]; omega
    split_ifs with hlt <;> (clear * - hq5 hB1 hu_eq hlt; omega)

private lemma r1_mod3_1d_slice {L2 H2 L3 H3 s M1 M2 M3 C2 : ℤ}
    (hC2 : 1 ≤ C2) (hL2 : L2 ≤ H2) (hL3 : L3 ≤ H3)
    (hsum_mod : (M1 + M2 + M3 - s) % 3 = C2 % 3)
    (q1 : ℤ)
    (hs_lo : L2 + L3 ≤ s - q1) (hs_hi : s - q1 ≤ H2 + H3)
    (hcase :
      (C2 ≥ 3 ∧ ((M1 - q1) % 3 ≤ 1 ∨ (L2 + 1 ≤ H2 ∧ L3 + 1 ≤ H3 ∧ L2 + L3 + 1 ≤ s - q1 ∧ s - q1 ≤ H2 + H3 - 1))) ∨
      (C2 = 2 ∧ ((M1 - q1) % 3 = 0 ∨ ((M1 - q1) % 3 = 1 ∧ L2 + 1 ≤ H2 ∧ L3 + 1 ≤ H3 ∧ L2 + L3 + 1 ≤ s - q1 ∧ s - q1 ≤ H2 + H3 - 1) ∨
        (L2 + 2 ≤ H2 ∧ L3 + 2 ≤ H3 ∧ L2 + L3 + 2 ≤ s - q1 ∧ s - q1 ≤ H2 + H3 - 2))) ∨
      (C2 = 1 ∧ (((M1 - q1) % 3 = 0 ∧ L2 + 1 ≤ H2 ∧ L3 + 1 ≤ H3 ∧ L2 + L3 + 1 ≤ s - q1 ∧ s - q1 ≤ H2 + H3 - 1) ∨
        ((M1 - q1) % 3 ≤ 1 ∧ L2 + 2 ≤ H2 ∧ L3 + 2 ≤ H3 ∧ L2 + L3 + 2 ≤ s - q1 ∧ s - q1 ≤ H2 + H3 - 2)))) :
    ∃ q2 q3 : ℤ, L2 ≤ q2 ∧ q2 ≤ H2 ∧ L3 ≤ q3 ∧ q3 ≤ H3 ∧ q1 + q2 + q3 = s ∧
      (M1 - q1) % 3 + (M2 - q2) % 3 + (M3 - q3) % 3 ≤ C2 := by
  set a := max L2 (s - q1 - H3)
  set b := min H2 (s - q1 - L3)
  have hab : a ≤ b := by omega
  -- Check points a, a+1, a+2 (when ≤ b)!
  by_cases ha0 : (M1 - q1) % 3 + (M2 - a) % 3 + (M3 - (s - q1 - a)) % 3 ≤ C2
  · exact ⟨a, s - q1 - a, by omega, by omega, by omega, by omega, by omega, ha0⟩
  by_cases ha1 : a + 1 ≤ b ∧ (M1 - q1) % 3 + (M2 - (a + 1)) % 3 + (M3 - (s - q1 - (a + 1))) % 3 ≤ C2
  · exact ⟨a + 1, s - q1 - (a + 1), by omega, by omega, by omega, by omega, by omega, ha1.2⟩
  by_cases ha2 : a + 2 ≤ b ∧ (M1 - q1) % 3 + (M2 - (a + 2)) % 3 + (M3 - (s - q1 - (a + 2))) % 3 ≤ C2
  · exact ⟨a + 2, s - q1 - (a + 2), by omega, by omega, by omega, by omega, by omega, ha2.2⟩
  exfalso
  rcases hcase with ⟨hC3, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rcases h with hm | ⟨_, _, _, _⟩ <;> omega
  · rcases h with hm | ⟨hm, _, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
  · rcases h with ⟨hm, _, _, _, _⟩ | ⟨hm, _, _, _, _⟩ <;> omega

private lemma r1_mod3_box_exists {L1 H1 L2 H2 L3 H3 s M1 M2 M3 C2 : ℤ}
    (hC2 : 1 ≤ C2) (h1 : L1 ≤ H1) (h2 : L2 ≤ H2) (h3 : L3 ≤ H3)
    (hlo : L1 + L2 + L3 ≤ s) (hhi : s ≤ H1 + H2 + H3)
    (hsum_mod : (M1 + M2 + M3 - s) % 3 = C2 % 3)
    (hcond :
      4 ≤ C2 ∨
      (C2 = 3 ∧ ((L1 = H1 ∧ (M1 - L1) % 3 ≤ 1) ∨ (L1 + L2 + L3 + 1 ≤ s ∧ s + 1 ≤ H1 + H2 + H3 ∧
        ((L1 + 1 ≤ H1 ∧ L2 + 1 ≤ H2) ∨ (L1 + 1 ≤ H1 ∧ L3 + 1 ≤ H3) ∨ (L2 + 1 ≤ H2 ∧ L3 + 1 ≤ H3))))) ∨
      (C2 = 2 ∧ ((L1 = H1 ∧ (M1 - L1) % 3 = 0) ∨
        (L1 = H1 ∧ (M1 - L1) % 3 = 1 ∧ L2 + 1 ≤ H2 ∧ L3 + 1 ≤ H3 ∧ L1 + L2 + L3 + 1 ≤ s ∧ s + 1 ≤ H1 + H2 + H3) ∨
        (L1 + 1 ≤ H1 ∧ L2 + 1 ≤ H2 ∧ L3 + 1 ≤ H3 ∧ L1 + L2 + L3 + 2 ≤ s ∧ s + 1 ≤ H1 + H2 + H3) ∨
        (max L1 (s - H2 - H3) + 2 ≤ min H1 (s - L2 - L3)) ∨
        (max L2 (s - H1 - H3) + 2 ≤ min H2 (s - L1 - L3)) ∨
        (max L3 (s - H1 - H2) + 2 ≤ min H3 (s - L1 - L2)))) ∨
      (C2 = 1 ∧ ((L1 = H1 ∧ (M1 - L1) % 3 = 0 ∧ L2 + 1 ≤ H2 ∧ L3 + 1 ≤ H3 ∧ L1 + L2 + L3 + 1 ≤ s ∧ s + 1 ≤ H1 + H2 + H3) ∨
        (L1 = H1 ∧ (M1 - L1) % 3 = 1 ∧ L2 + 2 ≤ H2 ∧ L3 + 2 ≤ H3 ∧ L1 + L2 + L3 + 2 ≤ s ∧ s + 2 ≤ H1 + H2 + H3) ∨
        (L2 + 2 ≤ H2 ∧ L3 + 2 ≤ H3 ∧ max (L1 + 1) (s - H2 - H3 + 2) ≤ min H1 (s - L2 - L3 - 2))))) :
    ∃ q1 q2 q3 : ℤ, L1 ≤ q1 ∧ q1 ≤ H1 ∧ L2 ≤ q2 ∧ q2 ≤ H2 ∧ L3 ≤ q3 ∧ q3 ≤ H3 ∧
      q1 + q2 + q3 = s ∧ (M1 - q1) % 3 + (M2 - q2) % 3 + (M3 - q3) % 3 ≤ C2 := by
  have pick1 : ∀ (q1 : ℤ), L1 ≤ q1 → q1 ≤ H1 → L2 + L3 ≤ s - q1 → s - q1 ≤ H2 + H3 →
      ((C2 ≥ 3 ∧ ((M1 - q1) % 3 ≤ 1 ∨ (L2 + 1 ≤ H2 ∧ L3 + 1 ≤ H3 ∧ L2 + L3 + 1 ≤ s - q1 ∧ s - q1 ≤ H2 + H3 - 1))) ∨
       (C2 = 2 ∧ ((M1 - q1) % 3 = 0 ∨ ((M1 - q1) % 3 = 1 ∧ L2 + 1 ≤ H2 ∧ L3 + 1 ≤ H3 ∧ L2 + L3 + 1 ≤ s - q1 ∧ s - q1 ≤ H2 + H3 - 1) ∨
         (L2 + 2 ≤ H2 ∧ L3 + 2 ≤ H3 ∧ L2 + L3 + 2 ≤ s - q1 ∧ s - q1 ≤ H2 + H3 - 2))) ∨
       (C2 = 1 ∧ (((M1 - q1) % 3 = 0 ∧ L2 + 1 ≤ H2 ∧ L3 + 1 ≤ H3 ∧ L2 + L3 + 1 ≤ s - q1 ∧ s - q1 ≤ H2 + H3 - 1) ∨
         ((M1 - q1) % 3 ≤ 1 ∧ L2 + 2 ≤ H2 ∧ L3 + 2 ≤ H3 ∧ L2 + L3 + 2 ≤ s - q1 ∧ s - q1 ≤ H2 + H3 - 2)))) →
      ∃ q1 q2 q3 : ℤ, L1 ≤ q1 ∧ q1 ≤ H1 ∧ L2 ≤ q2 ∧ q2 ≤ H2 ∧ L3 ≤ q3 ∧ q3 ≤ H3 ∧
        q1 + q2 + q3 = s ∧ (M1 - q1) % 3 + (M2 - q2) % 3 + (M3 - q3) % 3 ≤ C2 := by
    intro q1 hq1l hq1r hsl hsr hc
    rcases r1_mod3_1d_slice hC2 h2 h3 hsum_mod q1 hsl hsr hc with ⟨q2, q3, h2l, h2r, h3l, h3r, hqsum, hmod⟩
    exact ⟨q1, q2, q3, hq1l, hq1r, h2l, h2r, h3l, h3r, hqsum, hmod⟩
  have pick2 : ∀ (q2 : ℤ), L2 ≤ q2 → q2 ≤ H2 → L1 + L3 ≤ s - q2 → s - q2 ≤ H1 + H3 →
      ((C2 ≥ 3 ∧ ((M2 - q2) % 3 ≤ 1 ∨ (L1 + 1 ≤ H1 ∧ L3 + 1 ≤ H3 ∧ L1 + L3 + 1 ≤ s - q2 ∧ s - q2 ≤ H1 + H3 - 1))) ∨
       (C2 = 2 ∧ ((M2 - q2) % 3 = 0 ∨ ((M2 - q2) % 3 = 1 ∧ L1 + 1 ≤ H1 ∧ L3 + 1 ≤ H3 ∧ L1 + L3 + 1 ≤ s - q2 ∧ s - q2 ≤ H1 + H3 - 1) ∨
         (L1 + 2 ≤ H1 ∧ L3 + 2 ≤ H3 ∧ L1 + L3 + 2 ≤ s - q2 ∧ s - q2 ≤ H1 + H3 - 2))) ∨
       (C2 = 1 ∧ (((M2 - q2) % 3 = 0 ∧ L1 + 1 ≤ H1 ∧ L3 + 1 ≤ H3 ∧ L1 + L3 + 1 ≤ s - q2 ∧ s - q2 ≤ H1 + H3 - 1) ∨
         ((M2 - q2) % 3 ≤ 1 ∧ L1 + 2 ≤ H1 ∧ L3 + 2 ≤ H3 ∧ L1 + L3 + 2 ≤ s - q2 ∧ s - q2 ≤ H1 + H3 - 2)))) →
      ∃ q1 q2 q3 : ℤ, L1 ≤ q1 ∧ q1 ≤ H1 ∧ L2 ≤ q2 ∧ q2 ≤ H2 ∧ L3 ≤ q3 ∧ q3 ≤ H3 ∧
        q1 + q2 + q3 = s ∧ (M1 - q1) % 3 + (M2 - q2) % 3 + (M3 - q3) % 3 ≤ C2 := by
    intro q2 hq2l hq2r hsl hsr hc
    rcases r1_mod3_1d_slice hC2 h1 h3 (by rw [show M2 + M1 + M3 - s = M1 + M2 + M3 - s by ring]; exact hsum_mod) q2 hsl hsr hc with ⟨q1, q3, h1l, h1r, h3l, h3r, hqsum, hmod⟩
    exact ⟨q1, q2, q3, h1l, h1r, hq2l, hq2r, h3l, h3r, by omega, by omega⟩
  have pick3 : ∀ (q3 : ℤ), L3 ≤ q3 → q3 ≤ H3 → L1 + L2 ≤ s - q3 → s - q3 ≤ H1 + H2 →
      ((C2 ≥ 3 ∧ ((M3 - q3) % 3 ≤ 1 ∨ (L1 + 1 ≤ H1 ∧ L2 + 1 ≤ H2 ∧ L1 + L2 + 1 ≤ s - q3 ∧ s - q3 ≤ H1 + H2 - 1))) ∨
       (C2 = 2 ∧ ((M3 - q3) % 3 = 0 ∨ ((M3 - q3) % 3 = 1 ∧ L1 + 1 ≤ H1 ∧ L2 + 1 ≤ H2 ∧ L1 + L2 + 1 ≤ s - q3 ∧ s - q3 ≤ H1 + H2 - 1) ∨
         (L1 + 2 ≤ H1 ∧ L2 + 2 ≤ H2 ∧ L1 + L2 + 2 ≤ s - q3 ∧ s - q3 ≤ H1 + H2 - 2))) ∨
       (C2 = 1 ∧ (((M3 - q3) % 3 = 0 ∧ L1 + 1 ≤ H1 ∧ L2 + 1 ≤ H2 ∧ L1 + L2 + 1 ≤ s - q3 ∧ s - q3 ≤ H1 + H2 - 1) ∨
         ((M3 - q3) % 3 ≤ 1 ∧ L1 + 2 ≤ H1 ∧ L2 + 2 ≤ H2 ∧ L1 + L2 + 2 ≤ s - q3 ∧ s - q3 ≤ H1 + H2 - 2)))) →
      ∃ q1 q2 q3 : ℤ, L1 ≤ q1 ∧ q1 ≤ H1 ∧ L2 ≤ q2 ∧ q2 ≤ H2 ∧ L3 ≤ q3 ∧ q3 ≤ H3 ∧
        q1 + q2 + q3 = s ∧ (M1 - q1) % 3 + (M2 - q2) % 3 + (M3 - q3) % 3 ≤ C2 := by
    intro q3 hq3l hq3r hsl hsr hc
    rcases r1_mod3_1d_slice hC2 h1 h2 (by rw [show M3 + M1 + M2 - s = M1 + M2 + M3 - s by ring]; exact hsum_mod) q3 hsl hsr hc with ⟨q1, q2, h1l, h1r, h2l, h2r, hqsum, hmod⟩
    exact ⟨q1, q2, q3, h1l, h1r, h2l, h2r, hq3l, hq3r, by omega, by omega⟩
  rcases hcond with h4 | ⟨rfl, hc3⟩ | ⟨rfl, hc2⟩ | ⟨rfl, hc1⟩
  · rcases exists_sum3_in_box h1 h2 h3 hlo hhi with ⟨q1, q2, q3, h1l, h1r, h2l, h2r, h3l, h3r, hqs⟩
    exact ⟨q1, q2, q3, h1l, h1r, h2l, h2r, h3l, h3r, hqs, by omega⟩
  · rcases hc3 with ⟨hLH, hm⟩ | ⟨hr0, hr1, hw⟩
    · rcases exists_sum3_in_box h1 h2 h3 hlo hhi with ⟨q1, q2, q3, h1l, h1r, h2l, h2r, h3l, h3r, hqs⟩
      have hq1_eq : q1 = L1 := by omega
      exact ⟨q1, q2, q3, h1l, h1r, h2l, h2r, h3l, h3r, hqs, by rw [hq1_eq]; omega⟩
    · -- Any box with R0 >= 1, R1 >= 1, and two w >= 1 has a 1D slice of length >= 1!
      rcases hw with ⟨hw1, hw2⟩ | ⟨hw1, hw3⟩ | ⟨hw2, hw3⟩
      · set q3 := max L3 (min H3 (s - L1 - L2 - 1))
        by_cases hq3_ok : L1 + L2 + 1 ≤ s - q3 ∧ s - q3 ≤ H1 + H2 - 1
        · exact pick3 q3 (by omega) (by omega) (by omega) (by omega) (Or.inl ⟨by omega, Or.inr ⟨hw1, hw2, hq3_ok.1, hq3_ok.2⟩⟩)
        · -- Then q3 = L3 or q3 = H3 and s - q3 = H1 + H2 (impossible since s <= H1+H2+H3-1 => s - H3 <= H1+H2-1!)
          exact pick3 (min H3 (s - L1 - L2 - 1)) (by omega) (by omega) (by omega) (by omega)
            (Or.inl ⟨by omega, Or.inr ⟨hw1, hw2, by omega, by omega⟩⟩)
      · exact pick2 (max L2 (min H2 (s - L1 - L3 - 1))) (by omega) (by omega) (by omega) (by omega)
          (Or.inl ⟨by omega, Or.inr ⟨hw1, hw3, by omega, by omega⟩⟩)
      · exact pick1 (max L1 (min H1 (s - L2 - L3 - 1))) (by omega) (by omega) (by omega) (by omega)
          (Or.inl ⟨by omega, Or.inr ⟨hw2, hw3, by omega, by omega⟩⟩)
  · rcases hc2 with ⟨hLH, hm⟩ | ⟨hLH, hm, hw2, hw3, hr0, hr1⟩ | ⟨hw1, hw2, hw3, hr0, hr1⟩ | hr | hr | hr
    · exact pick1 L1 (le_refl L1) h1 (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, Or.inl hm⟩))
    · exact pick1 L1 (le_refl L1) h1 (by omega) (by omega)
        (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨hm, hw2, hw3, by omega, by omega⟩)⟩))
    · -- R0 >= 2, R1 >= 1, all w >= 1: pick q1 in {lo_q1, lo_q1 + 1} with (M1 - q1)%3 <= 1!
      -- Specifically if R0 = 2 and q1 = L1 has M1%3 = 2, try q1 = L1+1 (M1%3 = 1) with remaining (q2, q3) len >= 1!
      set a1 := max L1 (s - H2 - H3 + 1)
      set b1 := min H1 (s - L2 - L3 - 1)
      by_cases hab1 : a1 + 1 ≤ b1
      · set q1 := if (M1 - a1) % 3 ≤ 1 then a1 else a1 + 1
        exact pick1 q1 (by omega) (by omega) (by omega) (by omega)
          (Or.inr (Or.inl ⟨rfl, by
            by_cases hm0 : (M1 - q1) % 3 = 0
            · exact Or.inl hm0
            · exact Or.inr (Or.inl ⟨by dsimp only [q1]; split_ifs <;> omega, hw2, hw3, by omega, by omega⟩)⟩))
      · by_cases hH1 : a1 < H1
        · set q1 := (a1 - 1) + (M1 - (a1 - 1)) % 3
          exact pick1 q1 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, Or.inl (by omega)⟩))
        · by_cases hmH : (M1 - H1) % 3 ≤ 1
          · exact pick1 H1 h1 (le_refl H1) (by omega) (by omega)
              (Or.inr (Or.inl ⟨rfl, by
                by_cases hm0 : (M1 - H1) % 3 = 0
                · exact Or.inl hm0
                · exact Or.inr (Or.inl ⟨by omega, hw2, hw3, by omega, by omega⟩)⟩))
          · exact pick1 (H1 - 1) (by omega) (by omega) (by omega) (by omega)
              (Or.inr (Or.inl ⟨rfl, Or.inl (by omega)⟩))
    · set a1 := max L1 (s - H2 - H3)
      set q1 := a1 + (M1 - a1) % 3
      exact pick1 q1 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, Or.inl (by omega)⟩))
    · set a2 := max L2 (s - H1 - H3)
      set q2 := a2 + (M2 - a2) % 3
      exact pick2 q2 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, Or.inl (by omega)⟩))
    · set a3 := max L3 (s - H1 - H2)
      set q3 := a3 + (M3 - a3) % 3
      exact pick3 q3 (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, Or.inl (by omega)⟩))
  · rcases hc1 with ⟨hLH, hm, hw2, hw3, hr0, hr1⟩ | ⟨hLH, hm, hw2, hw3, hr0, hr1⟩ | ⟨hw2, hw3, hr⟩
    · exact pick1 L1 (le_refl L1) h1 (by omega) (by omega)
        (Or.inr (Or.inr ⟨rfl, Or.inl ⟨hm, hw2, hw3, by omega, by omega⟩⟩))
    · exact pick1 L1 (le_refl L1) h1 (by omega) (by omega)
        (Or.inr (Or.inr ⟨rfl, Or.inr ⟨by omega, hw2, hw3, by omega, by omega⟩⟩))
    · set q1 := max (L1 + 1) (s - H2 - H3 + 2)
      by_cases hm : (M1 - q1) % 3 ≤ 1
      · exact pick1 q1 (by omega) (by omega) (by omega) (by omega)
          (Or.inr (Or.inr ⟨rfl, Or.inr ⟨hm, hw2, hw3, by omega, by omega⟩⟩))
      · exact pick1 (q1 - 1) (by omega) (by omega) (by omega) (by omega)
          (Or.inr (Or.inr ⟨rfl, Or.inl ⟨by omega, by omega, by omega, by omega, by omega⟩⟩))

private lemma binHi_mono {N A E mn mx B3 B1 : ℤ} {s1 s2 : ℕ} (hs : s1 ≤ s2) :
    binHi N A E mn mx B3 B1 s1 ≤ binHi N A E mn mx B3 B1 s2 := by
  have hraw : binHiRaw N A E mn mx B3 s1 ≤ binHiRaw N A E mn mx B3 s2 := by
    dsimp only [binHiRaw]; exact min_le_min_right _ (Int.ofNat_le.mpr hs)
  dsimp only [binHi]
  by_cases heq : binHiRaw N A E mn mx B3 s1 = binHiRaw N A E mn mx B3 s2
  · rw [heq]
  · split_ifs <;> omega

private lemma mode1_dom {d p q t s b3 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hq5 : 5 ≤ q) (ht7 : 7 ≤ t) (hs3 : 3 ≤ s)
    (hc2_or_M : 4 ≤ c2 ∨ 3 * s + 18 ≤ d)
    (hsb3 : s < b3) (hb1 : 1 ≤ b1) (hsc3 : s < c3)
    (hd_a : p + q + t + s = d) (hd_c : 3 * c3 + 2 * c2 = d) :
    let B3 := b3 - 2
    let l1 := binLo ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ)
    let l2 := binLo ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ)
    let l3 := binLo ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ)
    let h1 := binHi ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s
    let h2 := binHi ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s
    let h3 := binHi ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s
    l1 ≤ h1 ∧ l2 ≤ h2 ∧ l3 ≤ h3 ∧ l1 + l2 + l3 ≤ s ∧ s ≤ h1 + h2 + h3 := by
  dsimp only
  obtain ⟨B3, hB3_eq⟩ : ∃ x : ℕ, x = b3 - 2 := ⟨_, rfl⟩
  rw [← hB3_eq]
  obtain ⟨L1, hL1⟩ : ∃ x : ℕ, x = binLo ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ x : ℕ, x = binLo ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) := ⟨_, rfl⟩
  obtain ⟨L3, hL3⟩ : ∃ x : ℕ, x = binLo ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) := ⟨_, rfl⟩
  obtain ⟨H1, hH1⟩ : ∃ x : ℕ, x = binHi ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s := ⟨_, rfl⟩
  obtain ⟨H2, hH2⟩ : ∃ x : ℕ, x = binHi ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s := ⟨_, rfl⟩
  obtain ⟨H3, hH3⟩ : ∃ x : ℕ, x = binHi ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s := ⟨_, rfl⟩
  rw [← hL1, ← hL2, ← hL3, ← hH1, ← hH2, ← hH3]
  have hB3_ge : s - 1 ≤ B3 := by clear * - hsb3 hB3_eq; omega
  have h1_lb := binHi_mode1_lb1 (B3 := B3) (B1 := b1) (s := s) hp2 hs3 hB3_ge hb1
  have h2_lb := binHi_mode1_lb2 (t := t) (B3 := B3) (B1 := b1) (s := s) (by clear * - ht7; omega) hs3 hB3_ge hb1
  have h3_lb := binHi_mode1_lb3 (B3 := B3) (B1 := b1) (s := s) hq5 hs3 hB3_ge hb1
  rw [← hH1] at h1_lb; rw [← hH2] at h2_lb; rw [← hH3] at h3_lb
  have hl_le1 : L1 ≤ 1 ∧ L2 ≤ 1 ∧ L3 ≤ 1 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hL1]; dsimp only [binLo]; split_ifs <;> omega
    · rw [hL2]; dsimp only [binLo]; split_ifs <;> omega
    · rw [hL3]; dsimp only [binLo]; split_ifs <;> omega
  have hl1_hi : L1 ≤ H1 := by
    by_cases hp2' : p = 2
    · subst hp2'
      have hlo0 : L1 = 0 := by
        rw [hL1]; dsimp only [binLo]; rw [if_pos]; dsimp only [binL, binR]; clear * - hs3 hB3_ge hb1; omega
      rw [hlo0]; exact Nat.zero_le _
    · by_cases hp3' : p = 3
      · subst hp3'; rw [if_pos rfl] at h1_lb; clear * - hl_le1 h1_lb; omega
      · rw [if_neg hp3'] at h1_lb; clear * - hl_le1 h1_lb hp2 hp2' hp3' hs3 hB3_ge; omega
  have hs_hi : s ≤ H1 + H2 + H3 := by
    have hd_lb : 3 * s + 11 ≤ d := by
      rcases hc2_or_M with hc4 | hM18
      · clear * - hsc3 hc4 hd_c; omega
      · clear * - hM18; omega
    have h1' : min s (min ((p - 2) / 2) ((p + 3 * B3 - 1) / 5)) ≤ H1 := by
      by_cases hp3' : p = 3
      · subst hp3'; rw [if_pos rfl] at h1_lb; clear * - h1_lb; omega
      · rw [if_neg hp3'] at h1_lb; exact h1_lb
    have h3' : min s (min ((q - 2) / 2) ((q + 3 * B3) / 5)) ≤ H3 := by
      by_cases hq56 : q = 5 ∨ q = 6
      · rw [if_pos hq56] at h3_lb; clear * - hq56 h3_lb; omega
      · rw [if_neg hq56] at h3_lb; exact h3_lb
    rcases min_choice s (min ((p - 2) / 2) ((p + 3 * B3 - 1) / 5)) with hm1 | hm1 <;> rw [hm1] at h1'
    · clear * - h1'; omega
    rcases min_choice s (min ((t - 5) / 2) ((t - 5 + 3 * B3) / 5)) with hm2 | hm2 <;> rw [hm2] at h2_lb
    · clear * - h2_lb; omega
    rcases min_choice s (min ((q - 2) / 2) ((q + 3 * B3) / 5)) with hm3 | hm3 <;> rw [hm3] at h3'
    · clear * - h3'; omega
    rcases min_choice ((p - 2) / 2) ((p + 3 * B3 - 1) / 5) with ha1 | ha1 <;> rw [ha1] at h1' <;>
    rcases min_choice ((t - 5) / 2) ((t - 5 + 3 * B3) / 5) with ha2 | ha2 <;> rw [ha2] at h2_lb <;>
    rcases min_choice ((q - 2) / 2) ((q + 3 * B3) / 5) with ha3 | ha3 <;> rw [ha3] at h3' <;>
      (clear * - hp2 hq5 ht7 hs3 hB3_ge hd_a hd_lb h1' h2_lb h3'; omega)
  have hl2_hi : L2 ≤ H2 := by clear * - hl_le1 h2_lb ht7 hs3 hB3_ge; omega
  have hl3_hi : L3 ≤ H3 := by split_ifs at h3_lb <;> (clear * - hl_le1 h3_lb hq5 hs3 hB3_ge; omega)
  exact ⟨hl1_hi, hl2_hi, hl3_hi, by clear * - hl_le1 hs3; omega, hs_hi⟩

private lemma mode1_fl_le_v {d p q t s b3 b2 b1 c3 c2 l1 h1 l2 h2 l3 h3 : ℕ}
    (hp2 : 2 ≤ p) (hq5 : 5 ≤ q) (ht7 : 7 ≤ t) (hs3 : 3 ≤ s)
    (hsb3 : s < b3) (_hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hsc3 : s < c3)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = 2 * s + b1 + 2)
    (hl1_eq : l1 = binLo ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ))
    (hl2_eq : l2 = binLo ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ))
    (hl3_eq : l3 = binLo ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ))
    (hh1_eq : h1 = binHi ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) s)
    (hh2_eq : h2 = binHi ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) s)
    (hh3_eq : h3 = binHi ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) s)
    (hl_hi : l1 ≤ h1 ∧ l2 ≤ h2 ∧ l3 ≤ h3) (hlo_s : l1 + l2 + l3 ≤ s) (hs_hi : s ≤ h1 + h2 + h3)
    (hl_v : l1 ≤ v0 ((p - 1 : ℕ) : ℤ) 1 0 ((b3 - 2 : ℕ) : ℤ) ∧
      l2 ≤ v0 ((t - 3 : ℕ) : ℤ) 0 0 ((b3 - 2 : ℕ) : ℤ) ∧
      l3 ≤ v0 ((q - 1 : ℕ) : ℤ) 0 1 ((b3 - 2 : ℕ) : ℤ))
    (hs_le_v : s ≤ v0 ((p - 1 : ℕ) : ℤ) 1 0 ((b3 - 2 : ℕ) : ℤ) +
      v0 ((t - 3 : ℕ) : ℤ) 0 0 ((b3 - 2 : ℕ) : ℤ) +
      v0 ((q - 1 : ℕ) : ℤ) 0 1 ((b3 - 2 : ℕ) : ℤ)) :
    ∃ p1 p2 p3 : ℕ, l1 ≤ p1 ∧ p1 ≤ h1 ∧ l2 ≤ p2 ∧ p2 ≤ h2 ∧ l3 ≤ p3 ∧ p3 ≤ h3 ∧ p1 + p2 + p3 = s ∧
      binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (p1 : ℤ) +
      binL ((t - 3 : ℕ) : ℤ) 0 0 0 ((b3 - 2 : ℕ) : ℤ) (p2 : ℤ) +
      binL ((q - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) (p3 : ℤ) ≤ (((b3 - 2) + b2 + b1 : ℕ) : ℤ) := by
  obtain ⟨v1, hv1⟩ : ∃ x : ℕ, x = v0 ((p - 1 : ℕ) : ℤ) 1 0 ((b3 - 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ x : ℕ, x = v0 ((t - 3 : ℕ) : ℤ) 0 0 ((b3 - 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨v3, hv3⟩ : ∃ x : ℕ, x = v0 ((q - 1 : ℕ) : ℤ) 0 1 ((b3 - 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hv1, ← hv2, ← hv3] at hl_v hs_le_v
  have hwf := waterfill3_spec hl_hi.1 hl_hi.2.1 hl_hi.2.2 hlo_s hs_hi (t1 := v1) (t2 := v2) (t3 := v3)
  set w := waterfill3 l1 h1 l2 h2 l3 h3 v1 v2 v3 s
  have h1_lb := binHi_mode1_lb1 (B3 := b3 - 2) (B1 := b1) (s := s) hp2 hs3 (by omega) hb1
  have h2_lb := binHi_mode1_lb2 (t := t) (B3 := b3 - 2) (B1 := b1) (s := s) (by omega) hs3 (by omega) hb1
  have h3_lb := binHi_mode1_lb3 (B3 := b3 - 2) (B1 := b1) (s := s) hq5 hs3 (by omega) hb1
  rw [← hh1_eq] at h1_lb; rw [← hh2_eq] at h2_lb; rw [← hh3_eq] at h3_lb
  have h1v : v1 ≤ s → v1 ≤ h1 := fun h => by
    rw [hv1, hh1_eq]; exact v0_le_binHi_unbounded (by omega) (by omega) (by omega)
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (by omega) (by rw [← hl1_eq, ← hh1_eq]; exact hl_hi.1) (by omega)
  have h2v : v2 ≤ s → v2 ≤ h2 := fun h => by
    rw [hv2, hh2_eq]; exact v0_le_binHi_unbounded (by omega) (by omega) (by omega)
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) (by omega) (by rw [← hl2_eq, ← hh2_eq]; exact hl_hi.2.1) (by omega)
  have h3v : v3 ≤ s → v3 ≤ h3 := fun h => by
    rw [hv3, hh3_eq]
    have hq_sub : ((q - 1 : ℕ) : ℤ) - 1 = ((q - 2 : ℕ) : ℤ) := by omega
    have := v0_le_binHi_unbounded (N := ((q - 1 : ℕ) : ℤ)) (A := 0) (E := 1) (mn := 0)
      (mx := ((q - 1 : ℕ) : ℤ) - 1) (B3 := ((b3 - 2 : ℕ) : ℤ)) (B1 := (b1 : ℤ)) (smax := s)
      (by omega) (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) (by omega)
      (by rw [hq_sub, ← hl3_eq, ← hh3_eq]; exact hl_hi.2.2) (by omega)
    rwa [hq_sub] at this
  have hc_sum : s ≤ max l1 (min h1 v1) + max l2 (min h2 v2) + max l3 (min h3 v3) := by
    by_cases hv1s : v1 ≤ s
    · by_cases hv2s : v2 ≤ s
      · by_cases hv3s : v3 ≤ s
        · have h1_ := h1v hv1s; have h2_ := h2v hv2s; have h3_ := h3v hv3s; clear * - h1_ h2_ h3_ hs_le_v; omega
        · have hv3_ub : v3 ≤ (q + 1) / 5 ∧ v3 ≤ (1 + (b3 - 2)) / 2 := by rw [hv3]; dsimp only [v0]; omega
          have hs_h3 : s ≤ h3 := by
            by_cases hq56 : q = 5 ∨ q = 6
            · rw [if_pos hq56] at h3_lb; clear * - hq56 hv3s hv3_ub hs3; omega
            · rw [if_neg hq56] at h3_lb; clear * - hq56 hv3s h3_lb hv3_ub hq5 hs3 hsb3; omega
          clear * - hs_h3 hv3s; omega
      · have hv2_ub : v2 ≤ (t - 3) / 5 ∧ v2 ≤ (b3 - 2) / 2 := by rw [hv2]; dsimp only [v0]; omega
        have hs_h2 : s ≤ h2 := by clear * - hv2s h2_lb hv2_ub ht7 hs3 hsb3; omega
        clear * - hs_h2 hv2s; omega
    · have hv1_ub : v1 ≤ (p + 2) / 5 ∧ v1 ≤ (1 + (b3 - 2)) / 2 := by rw [hv1]; dsimp only [v0]; omega
      have hs_h1 : s ≤ h1 := by
        by_cases hp3' : p = 3
        · subst hp3'; clear * - hv1s hv1_ub hs3; omega
        · rw [if_neg hp3'] at h1_lb; clear * - hv1s h1_lb hv1_ub hp2 hs3 hsb3; omega
      clear * - hs_h1 hv1s; omega
  have hw_le : w.1 ≤ v1 ∧ w.2.1 ≤ v2 ∧ w.2.2 ≤ v3 := by
    rcases hwf.2.2.2.2.2.2.2 with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
    · exact ⟨by clear * - h1' hl_v; omega, by clear * - h2' hl_v; omega, by clear * - h3' hl_v; omega⟩
    · exact ⟨by clear * - h1' h2' h3' hwf hc_sum hl_v; omega,
        by clear * - h1' h2' h3' hwf hc_sum hl_v; omega,
        by clear * - h1' h2' h3' hwf hc_sum hl_v; omega⟩
  have hL1 := binL_le_L1_of_le_v0 (by omega) (by omega) (Or.inl ⟨rfl, rfl, rfl⟩) (hv1 ▸ hw_le.1)
  have hL2 := binL_le_L1_of_le_v0 (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (hv2 ▸ hw_le.2.1)
  have hL3 := binL_le_L1_of_le_v0 (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (hv3 ▸ hw_le.2.2)
  refine ⟨w.1, w.2.1, w.2.2, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1, hwf.1, ?_⟩
  rw [hL1, hL2, hL3]
  have hK_sum : (((p - 1 : ℕ) : ℤ) + 1 - w.1) + (((t - 3 : ℕ) : ℤ) + 0 - w.2.1) + (((q - 1 : ℕ) : ℤ) + 0 - w.2.2) =
      2 * (((b3 - 2) + b2 + b1 : ℕ) : ℤ) - ((c3 - 2 : ℕ) : ℤ) := by
    clear * - hp2 hq5 ht7 hs3 hsb3 hb1 hsc3 hd_a hd_b hd_c hbc3 hwf; omega
  have hC3_2 : 2 ≤ c3 - 2 := by clear * - hs3 hsc3; omega
  clear * - hK_sum hC3_2; omega

private lemma mode1_fl_ge_vh {d p q t s b3 b2 b1 l1 h1 l2 h2 l3 h3 vh1 vh2 vh3 : ℕ}
    (hp2 : 2 ≤ p) (hq5 : 5 ≤ q) (ht7 : 7 ≤ t) (hs3 : 3 ≤ s)
    (hsb3 : s < b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d)
    (hvh1 : vh1 = vHi ((p - 1 : ℕ) : ℤ) 1 0 ((b3 - 2 : ℕ) : ℤ))
    (hvh2 : vh2 = vHi ((t - 3 : ℕ) : ℤ) 0 0 ((b3 - 2 : ℕ) : ℤ))
    (hvh3 : vh3 = vHi ((q - 1 : ℕ) : ℤ) 0 1 ((b3 - 2 : ℕ) : ℤ))
    (hl_hi : l1 ≤ h1 ∧ l2 ≤ h2 ∧ l3 ≤ h3) (hlo_s : l1 + l2 + l3 ≤ s) (hs_hi : s ≤ h1 + h2 + h3)
    (hl_vh : l1 ≤ vh1 ∧ l2 ≤ vh2 ∧ l3 ≤ vh3) (hvh_hi : vh1 ≤ h1 ∧ vh2 ≤ h2 ∧ vh3 ≤ h3)
    (hvh_le_s : vh1 + vh2 + vh3 ≤ s) :
    ∃ p1 p2 p3 : ℕ, l1 ≤ p1 ∧ p1 ≤ h1 ∧ l2 ≤ p2 ∧ p2 ≤ h2 ∧ l3 ≤ p3 ∧ p3 ≤ h3 ∧ p1 + p2 + p3 = s ∧
      binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (p1 : ℤ) +
      binL ((t - 3 : ℕ) : ℤ) 0 0 0 ((b3 - 2 : ℕ) : ℤ) (p2 : ℤ) +
      binL ((q - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) (p3 : ℤ) ≤ (((b3 - 2) + b2 + b1 : ℕ) : ℤ) := by
  have hwf := waterfill3_spec hl_hi.1 hl_hi.2.1 hl_hi.2.2 hlo_s hs_hi (t1 := vh1) (t2 := vh2) (t3 := vh3)
  set w := waterfill3 l1 h1 l2 h2 l3 h3 vh1 vh2 vh3 s
  have hw_ge : vh1 ≤ w.1 ∧ vh2 ≤ w.2.1 ∧ vh3 ≤ w.2.2 := by
    have hc1 : max l1 (min h1 vh1) = vh1 := by clear * - hl_vh hvh_hi; omega
    have hc2 : max l2 (min h2 vh2) = vh2 := by clear * - hl_vh hvh_hi; omega
    have hc3 : max l3 (min h3 vh3) = vh3 := by clear * - hl_vh hvh_hi; omega
    rw [hc1, hc2, hc3] at hwf
    rcases hwf.2.2.2.2.2.2.2 with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
    · exact ⟨by clear * - h1' h2' h3' hwf hvh_le_s; omega,
        by clear * - h1' h2' h3' hwf hvh_le_s; omega,
        by clear * - h1' h2' h3' hwf hvh_le_s; omega⟩
    · exact ⟨h1', h2', h3'⟩
  have hb1' := binL_eq_max_L2_L3_of_ge_vHi (by omega) (by omega) (Or.inl ⟨rfl, rfl, rfl⟩) (by omega) (hvh1 ▸ hw_ge.1)
  have hb2' := binL_eq_max_L2_L3_of_ge_vHi (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by omega) (hvh2 ▸ hw_ge.2.1)
  have hb3' := binL_eq_max_L2_L3_of_ge_vHi (by omega) (by omega) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (fun _ => by omega) (hvh3 ▸ hw_ge.2.2)
  have hW_sum : (((p - 1 : ℕ) : ℤ) + w.1 - 0) + (((t - 3 : ℕ) : ℤ) + w.2.1 - 0) + (((q - 1 : ℕ) : ℤ) + w.2.2 - 1) =
      3 * (((b3 - 2) + b2 + b1 : ℕ) : ℤ) - (b2 : ℤ) - 2 * (b1 : ℤ) := by
    clear * - hp2 hq5 ht7 hs3 hsb3 hb2 hb1 hd_a hd_b hwf; omega
  have hW_sum2 : (((p - 1 : ℕ) : ℤ) + w.1 - 0) + (((t - 3 : ℕ) : ℤ) + w.2.1 - 0) + (((q - 1 : ℕ) : ℤ) + w.2.2 - 1) - ((b3 - 2 : ℕ) : ℤ) =
      2 * (((b3 - 2) + b2 + b1 : ℕ) : ℤ) - (b1 : ℤ) := by
    clear * - hW_sum; omega
  refine ⟨w.1, w.2.1, w.2.2, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1, hwf.1, ?_⟩
  have h_1 := hb1'.2; have h_2 := hb2'.2; have h_3 := hb3'.2
  rcases hb1'.1 with h1' | h1' <;> rcases hb2'.1 with h2' | h2' <;> rcases hb3'.1 with h3' | h3'
  · clear * - h1' h2' h3' hW_sum hb2 hb1; omega
  · clear * - h3' h_1 h_2 ht7 hq5 hp2 hb1 hW_sum2; split_ifs at * <;> omega
  · clear * - h2' h_1 h_3 ht7 hq5 hp2 hb1 hW_sum2; split_ifs at * <;> omega
  · clear * - h2' h_1 h_3 ht7 hq5 hp2 hb1 hW_sum2; split_ifs at * <;> omega
  · clear * - h1' h_2 h_3 ht7 hq5 hp2 hb1 hW_sum2; split_ifs at * <;> omega
  · clear * - h1' h_2 h_3 ht7 hq5 hp2 hb1 hW_sum2; split_ifs at * <;> omega
  · clear * - h1' h_2 h_3 ht7 hq5 hp2 hb1 hW_sum2; split_ifs at * <;> omega
  · clear * - h1' h_2 h_3 ht7 hq5 hp2 hb1 hW_sum2; split_ifs at * <;> omega

private lemma mode1_fl_band {d p q t s b3 b2 b1 c3 c2 l1 h1 l2 h2 l3 h3 v1 v2 v3 vh1 vh2 vh3 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq5 : 5 ≤ q) (ht7 : 7 ≤ t) (hs3 : 3 ≤ s)
    (hbig : 6 ≤ s ∨ 31 ≤ d)
    (hsb3 : s < b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hsc3 : s < c3)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = 2 * s + b1 + 2)
    (hv1 : v1 = v0 ((p - 1 : ℕ) : ℤ) 1 0 ((b3 - 2 : ℕ) : ℤ))
    (hv2 : v2 = v0 ((t - 3 : ℕ) : ℤ) 0 0 ((b3 - 2 : ℕ) : ℤ))
    (hv3 : v3 = v0 ((q - 1 : ℕ) : ℤ) 0 1 ((b3 - 2 : ℕ) : ℤ))
    (hvh1 : vh1 = vHi ((p - 1 : ℕ) : ℤ) 1 0 ((b3 - 2 : ℕ) : ℤ))
    (hvh2 : vh2 = vHi ((t - 3 : ℕ) : ℤ) 0 0 ((b3 - 2 : ℕ) : ℤ))
    (hvh3 : vh3 = vHi ((q - 1 : ℕ) : ℤ) 0 1 ((b3 - 2 : ℕ) : ℤ))
    (hl_v : l1 ≤ v1 ∧ l2 ≤ v2 ∧ l3 ≤ v3) (hvh_hi : vh1 ≤ h1 ∧ vh2 ≤ h2 ∧ vh3 ≤ h3)
    (hv_le_vh : v1 ≤ vh1 ∧ vh1 ≤ v1 + 1 ∧ v2 ≤ vh2 ∧ vh2 ≤ v2 + 1 ∧ v3 ≤ vh3 ∧ vh3 ≤ v3 + 1)
    (hs_gt_v : v1 + v2 + v3 < s) (hs_lt_vh : s < vh1 + vh2 + vh3) :
    ∃ p1 p2 p3 : ℕ, l1 ≤ p1 ∧ p1 ≤ h1 ∧ l2 ≤ p2 ∧ p2 ≤ h2 ∧ l3 ≤ p3 ∧ p3 ≤ h3 ∧ p1 + p2 + p3 = s ∧
      binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (p1 : ℤ) +
      binL ((t - 3 : ℕ) : ℤ) 0 0 0 ((b3 - 2 : ℕ) : ℤ) (p2 : ℤ) +
      binL ((q - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) (p3 : ℤ) ≤ (((b3 - 2) + b2 + b1 : ℕ) : ℤ) := by
  have hwf := waterfill3_spec hv_le_vh.1 hv_le_vh.2.2.1 hv_le_vh.2.2.2.2.1 (by omega) (by omega)
    (t1 := v1) (t2 := v2) (t3 := v3) (s := s)
  set u := waterfill3 v1 vh1 v2 vh2 v3 vh3 v1 v2 v3 s
  have hu_eq1 : binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (u.1 : ℤ) =
      binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (v1 : ℤ) := by
    by_cases h : u.1 = v1
    · rw [h]
    · have h1' : vh1 = v1 + 1 := by clear * - h hwf hv_le_vh; omega
      have h2' : u.1 = v1 + 1 := by clear * - h hwf hv_le_vh; omega
      rw [h2', hv1]; exact binL_vHi_eq_v0 (by omega) (by omega) (Or.inl ⟨rfl, rfl, rfl⟩) (by omega) (by rw [← hvh1, ← hv1]; exact h1')
  have hu_eq2 : binL ((t - 3 : ℕ) : ℤ) 0 0 0 ((b3 - 2 : ℕ) : ℤ) (u.2.1 : ℤ) =
      binL ((t - 3 : ℕ) : ℤ) 0 0 0 ((b3 - 2 : ℕ) : ℤ) (v2 : ℤ) := by
    by_cases h : u.2.1 = v2
    · rw [h]
    · have h1' : vh2 = v2 + 1 := by clear * - h hwf hv_le_vh; omega
      have h2' : u.2.1 = v2 + 1 := by clear * - h hwf hv_le_vh; omega
      rw [h2', hv2]; exact binL_vHi_eq_v0 (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by omega) (by rw [← hvh2, ← hv2]; exact h1')
  have hu_eq3 : binL ((q - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) (u.2.2 : ℤ) =
      binL ((q - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) (v3 : ℤ) := by
    by_cases h : u.2.2 = v3
    · rw [h]
    · have h1' : vh3 = v3 + 1 := by clear * - h hwf hv_le_vh; omega
      have h2' : u.2.2 = v3 + 1 := by clear * - h hwf hv_le_vh; omega
      rw [h2', hv3]; exact binL_vHi_eq_v0 (by omega) (by omega) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (fun _ => by omega) (by rw [← hvh3, ← hv3]; exact h1')
  refine ⟨u.1, u.2.1, u.2.2, by clear * - hl_v hwf; omega, by clear * - hvh_hi hwf; omega,
    by clear * - hl_v hwf; omega, by clear * - hvh_hi hwf; omega,
    by clear * - hl_v hwf; omega, by clear * - hvh_hi hwf; omega, hwf.1, ?_⟩
  by_cases hC3_4 : 4 ≤ c3 - 2
  · rw [hu_eq1, hu_eq2, hu_eq3, hv1, hv2, hv3,
      binL_le_L1_of_le_v0 (by omega) (by omega) (Or.inl ⟨rfl, rfl, rfl⟩) (le_refl _),
      binL_le_L1_of_le_v0 (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (le_refl _),
      binL_le_L1_of_le_v0 (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (le_refl _)]
    rw [← hv1, ← hv2, ← hv3]
    clear * - hp2 hq5 ht7 hs3 hsb3 hb2 hb1 hsc3 hd_a hd_b hd_c hbc3 hs_gt_v hs_lt_vh hv_le_vh hC3_4; omega
  · have hb21_6 : 6 ≤ b2 + 2 * b1 := by clear * - hs3 hbig hsb3 hb2 hb1 hsc3 hd_b hbc3 hC3_4; omega
    have hu_eq1' : binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (u.1 : ℤ) =
        binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (vh1 : ℤ) := by
      rw [hu_eq1]
      by_cases h : vh1 = v1
      · rw [h]
      · have h1' : vh1 = v1 + 1 := by clear * - h hv_le_vh; omega
        rw [h1', hv1]; exact (binL_vHi_eq_v0 (by omega) (by omega) (Or.inl ⟨rfl, rfl, rfl⟩) (by omega) (by rw [← hvh1, ← hv1]; exact h1')).symm
    have hu_eq2' : binL ((t - 3 : ℕ) : ℤ) 0 0 0 ((b3 - 2 : ℕ) : ℤ) (u.2.1 : ℤ) =
        binL ((t - 3 : ℕ) : ℤ) 0 0 0 ((b3 - 2 : ℕ) : ℤ) (vh2 : ℤ) := by
      rw [hu_eq2]
      by_cases h : vh2 = v2
      · rw [h]
      · have h1' : vh2 = v2 + 1 := by clear * - h hv_le_vh; omega
        rw [h1', hv2]; exact (binL_vHi_eq_v0 (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by omega) (by rw [← hvh2, ← hv2]; exact h1')).symm
    have hu_eq3' : binL ((q - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) (u.2.2 : ℤ) =
        binL ((q - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) (vh3 : ℤ) := by
      rw [hu_eq3]
      by_cases h : vh3 = v3
      · rw [h]
      · have h1' : vh3 = v3 + 1 := by clear * - h hv_le_vh; omega
        rw [h1', hv3]; exact (binL_vHi_eq_v0 (by omega) (by omega) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (fun _ => by omega) (by rw [← hvh3, ← hv3]; exact h1')).symm
    rw [hu_eq1', hu_eq2', hu_eq3']
    have hb1' := binL_eq_max_L2_L3_of_ge_vHi (by omega) (by omega) (Or.inl ⟨rfl, rfl, rfl⟩) (by omega) (le_of_eq hvh1.symm)
    have hb2' := binL_eq_max_L2_L3_of_ge_vHi (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by omega) (le_of_eq hvh2.symm)
    have hb3' := binL_eq_max_L2_L3_of_ge_vHi (by omega) (by omega) (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (fun _ => by omega) (le_of_eq hvh3.symm)
    have hW_vh : (((p - 1 : ℕ) : ℤ) + (vh1 : ℤ) - 0) + (((t - 3 : ℕ) : ℤ) + (vh2 : ℤ) - 0) + (((q - 1 : ℕ) : ℤ) + (vh3 : ℤ) - 1) ≤
        3 * (((b3 - 2) + b2 + b1 : ℕ) : ℤ) - (b2 : ℤ) - 2 * (b1 : ℤ) + 2 := by
      clear * - hp2 hq5 ht7 hs3 hsb3 hb2 hb1 hd_a hd_b hs_gt_v hs_lt_vh hv_le_vh; omega
    have hp2_vh1 : p = 2 → vh1 = v1 := by
      rintro rfl
      have hv1_0 : v1 = 0 := by rw [hv1]; dsimp only [v0]; norm_num
      have hvh1_0 : vh1 = 0 := by rw [hvh1]; dsimp only [vHi]; rw [← hv1, hv1_0]; norm_num
      rw [hvh1_0, hv1_0]
    have hvh_sum_le : vh1 + vh2 + vh3 ≤ s + (if p = 2 then 1 else 2) := by
      split_ifs with hp2'
      · have h1eq := hp2_vh1 hp2'; clear * - h1eq hs_gt_v hv_le_vh; omega
      · clear * - hs_gt_v hv_le_vh; omega
    have ht9 : 9 ≤ t := by clear * - hp2 hpq hqt hq5 ht7 hs3 hbig hsb3 hb2 hb1 hsc3 hd_a hd_b hbc3 hC3_4; omega
    have hq_w4 : q - 2 + vh3 = 4 → vh3 = v3 := by
      intro hw4
      have hB3_2 : 2 ≤ b3 - 2 := by clear * - hs3 hsb3; omega
      have hq56 : q = 5 ∨ q = 6 := by clear * - hq5 hw4; omega
      rcases hq56 with rfl | rfl
      · have hv3_1 : v3 = 1 := by
          rw [hv3]; dsimp only [v0]; norm_num; rw [min_eq_left (by clear * - hB3_2; omega)]; rfl
        clear * - hv3_1 hw4; omega
      · clear * - hv_le_vh hw4; omega
    have hvh_sum_w4 : q - 2 + vh3 = 4 → p ≠ 2 ∧ vh1 + vh2 + vh3 ≤ s + 1 := by
      intro hw4
      have h3eq := hq_w4 hw4
      have hpne2 : p ≠ 2 := by
        intro hp2'
        have h1eq := hp2_vh1 hp2'
        clear * - h1eq h3eq hs_gt_v hs_lt_vh hv_le_vh; omega
      exact ⟨hpne2, by clear * - h3eq hs_gt_v hv_le_vh; omega⟩
    have hB3_2 : 2 ≤ b3 - 2 := by clear * - hs3 hsb3; omega
    generalize hL1g : binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (vh1 : ℤ) = L1 at hb1' ⊢
    generalize hL2g : binL ((t - 3 : ℕ) : ℤ) 0 0 0 ((b3 - 2 : ℕ) : ℤ) (vh2 : ℤ) = L2 at hb2' ⊢
    generalize hL3g : binL ((q - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) (vh3 : ℤ) = L3 at hb3' ⊢
    have hW2_sum : (((p - 1 : ℕ) : ℤ) + (vh1 : ℤ)) + (((t - 3 : ℕ) : ℤ) + (vh2 : ℤ)) + (((q - 1 : ℕ) : ℤ) + (vh3 : ℤ) - 1) - ((b3 - 2 : ℕ) : ℤ) =
        2 * (((b3 - 2) + b2 + b1 : ℕ) : ℤ) - (b1 : ℤ) + ((vh1 + vh2 + vh3 : ℕ) : ℤ) - (s : ℤ) := by
      clear * - hp2 hq5 ht7 hs3 hsb3 hb2 hb1 hd_a hd_b; omega
    rcases hb1'.1 with h1' | h1' <;> rcases hb2'.1 with h2' | h2' <;> rcases hb3'.1 with h3' | h3'
    · clear * - h1' h2' h3' hW_vh hb21_6; omega
    · clear * - h1' h2' h3' hp2 hq5 ht9 hB3_2 hb1 hW2_sum hvh_sum_le; split_ifs at hvh_sum_le <;> omega
    · by_cases hw4 : q - 2 + vh3 = 4
      · have hw := hvh_sum_w4 hw4
        clear * - h1' h2' h3' hp2 hq5 ht9 hB3_2 hb1 hW2_sum hw; omega
      · clear * - h1' h2' h3' hp2 hq5 ht9 hB3_2 hb1 hW2_sum hvh_sum_le hw4; split_ifs at hvh_sum_le <;> omega
    · clear * - h1' h2' h3' hp2 hq5 ht9 hB3_2 hb1 hW2_sum hvh_sum_le; split_ifs at hvh_sum_le <;> omega
    · clear * - h1' h2' h3' hp2 hq5 ht9 hB3_2 hb1 hW2_sum hvh_sum_le; split_ifs at hvh_sum_le <;> omega
    · clear * - h1' h2' h3' hp2 hq5 ht9 hB3_2 hb1 hW2_sum hvh_sum_le; split_ifs at hvh_sum_le <;> omega
    · clear * - h1' h2' h3' hp2 hq5 ht9 hB3_2 hb1 hW2_sum hvh_sum_le; split_ifs at hvh_sum_le <;> omega
    · clear * - h1' h2' h3' hp2 hq5 ht9 hB3_2 hb1 hW2_sum hvh_sum_le; split_ifs at hvh_sum_le <;> omega

private lemma mode1_fl_exists {d p q t s b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq5 : 5 ≤ q) (ht7 : 7 ≤ t) (hs3 : 3 ≤ s)
    (hbig : 6 ≤ s ∨ 31 ≤ d)
    (hsb3 : s < b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hsc3 : s < c3)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = 2 * s + b1 + 2)
    (hdom :
      let B3 := b3 - 2
      let l1 := binLo ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ)
      let l2 := binLo ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ)
      let l3 := binLo ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ)
      let h1 := binHi ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s
      let h2 := binHi ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s
      let h3 := binHi ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s
      l1 ≤ h1 ∧ l2 ≤ h2 ∧ l3 ≤ h3 ∧ l1 + l2 + l3 ≤ s ∧ s ≤ h1 + h2 + h3) :
    let B3 := b3 - 2
    ∃ p1 p2 p3 : ℕ,
      binLo ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) ≤ p1 ∧
      p1 ≤ binHi ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s ∧
      binLo ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) ≤ p2 ∧
      p2 ≤ binHi ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s ∧
      binLo ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) ≤ p3 ∧
      p3 ≤ binHi ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s ∧
      p1 + p2 + p3 = s ∧
      binL ((p - 1 : ℕ) : ℤ) 1 0 1 (B3 : ℤ) (p1 : ℤ) +
      binL ((t - 3 : ℕ) : ℤ) 0 0 0 (B3 : ℤ) (p2 : ℤ) +
      binL ((q - 1 : ℕ) : ℤ) 0 1 0 (B3 : ℤ) (p3 : ℤ) ≤ (((b3 - 2) + b2 + b1 : ℕ) : ℤ) := by
  dsimp only at hdom ⊢
  obtain ⟨l1, hl1⟩ : ∃ x : ℕ, x = binLo ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) := ⟨_, rfl⟩
  obtain ⟨l2, hl2⟩ : ∃ x : ℕ, x = binLo ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) := ⟨_, rfl⟩
  obtain ⟨l3, hl3⟩ : ∃ x : ℕ, x = binLo ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) := ⟨_, rfl⟩
  obtain ⟨h1, hh1⟩ : ∃ x : ℕ, x = binHi ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) s := ⟨_, rfl⟩
  obtain ⟨h2, hh2⟩ : ∃ x : ℕ, x = binHi ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) s := ⟨_, rfl⟩
  obtain ⟨h3, hh3⟩ : ∃ x : ℕ, x = binHi ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) s := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ x : ℕ, x = v0 ((p - 1 : ℕ) : ℤ) 1 0 ((b3 - 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ x : ℕ, x = v0 ((t - 3 : ℕ) : ℤ) 0 0 ((b3 - 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨v3, hv3⟩ : ∃ x : ℕ, x = v0 ((q - 1 : ℕ) : ℤ) 0 1 ((b3 - 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨vh1, hvh1⟩ : ∃ x : ℕ, x = vHi ((p - 1 : ℕ) : ℤ) 1 0 ((b3 - 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨vh2, hvh2⟩ : ∃ x : ℕ, x = vHi ((t - 3 : ℕ) : ℤ) 0 0 ((b3 - 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨vh3, hvh3⟩ : ∃ x : ℕ, x = vHi ((q - 1 : ℕ) : ℤ) 0 1 ((b3 - 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hl1, ← hl2, ← hl3, ← hh1, ← hh2, ← hh3] at hdom ⊢
  have hl_v : l1 ≤ v1 ∧ l2 ≤ v2 ∧ l3 ≤ v3 := by
    have hv_big1 : l1 ≤ binHi ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) (p - 1 + (b3 - 2) + 5) :=
      le_trans (hh1 ▸ hdom.1) (binHi_mono (by clear * - hp2 hs3 hsb3; omega))
    have hv_big2 : l2 ≤ binHi ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) (t - 3 + (b3 - 2) + 5) :=
      le_trans (hh2 ▸ hdom.2.1) (binHi_mono (by clear * - ht7 hs3 hsb3; omega))
    have hv_big3 : l3 ≤ binHi ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) (q - 1 + (b3 - 2) + 5) :=
      le_trans (hh3 ▸ hdom.2.2.1) (binHi_mono (by clear * - hq5 hs3 hsb3; omega))
    refine ⟨?_, ?_, ?_⟩
    · rw [hl1, hv1]; exact binLo_le_v0 (by omega) (by omega) (by omega) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (by omega) (by simpa [hl1] using hv_big1)
    · rw [hl2, hv2]; exact binLo_le_v0 (by omega) (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) (by omega) (by simpa [hl2] using hv_big2)
    · rw [hl3, hv3]
      have hq_sub : ((q - 1 : ℕ) : ℤ) - 1 = ((q - 2 : ℕ) : ℤ) := by omega
      have h := binLo_le_v0 (N := ((q - 1 : ℕ) : ℤ)) (A := 0) (E := 1) (mn := 0) (mx := ((q - 1 : ℕ) : ℤ) - 1)
        (B3 := ((b3 - 2 : ℕ) : ℤ)) (B1 := (b1 : ℤ)) (by omega) (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
        (by omega) (by simpa [hq_sub, hl3] using hv_big3)
      rwa [hq_sub] at h
  have hv_le_vh : v1 ≤ vh1 ∧ vh1 ≤ v1 + 1 ∧ v2 ≤ vh2 ∧ vh2 ≤ v2 + 1 ∧ v3 ≤ vh3 ∧ vh3 ≤ v3 + 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hv1, hvh1]; dsimp only [vHi]; split_ifs <;> omega
    · rw [hv1, hvh1]; dsimp only [vHi]; split_ifs <;> omega
    · rw [hv2, hvh2]; dsimp only [vHi]; split_ifs <;> omega
    · rw [hv2, hvh2]; dsimp only [vHi]; split_ifs <;> omega
    · rw [hv3, hvh3]; dsimp only [vHi]; split_ifs <;> omega
    · rw [hv3, hvh3]; dsimp only [vHi]; split_ifs <;> omega
  by_cases hs_le_v : s ≤ v1 + v2 + v3
  · exact mode1_fl_le_v hp2 hq5 ht7 hs3 hsb3 hb2 hb1 hsc3 hd_a hd_b hd_c hbc3 hl1 hl2 hl3 hh1 hh2 hh3
      ⟨hdom.1, hdom.2.1, hdom.2.2.1⟩ hdom.2.2.2.1 hdom.2.2.2.2 (by rw [← hv1, ← hv2, ← hv3]; exact hl_v)
      (by rw [← hv1, ← hv2, ← hv3]; exact hs_le_v)
  · have hvh_hi : vh1 ≤ h1 ∧ vh2 ≤ h2 ∧ vh3 ≤ h3 := by
      have hvh_le : vh1 ≤ s ∧ vh2 ≤ s ∧ vh3 ≤ s := by clear * - hs_le_v hv_le_vh; omega
      refine ⟨?_, ?_, ?_⟩
      · rw [hvh1, hh1]; exact vHi_le_binHi_mode1 (by clear * - hs3 hsb3; omega) (by clear * - hb1; omega) (by clear * - hp2; omega)
          (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (by rw [← hl1, ← hh1]; exact hdom.1) (by rw [← hvh1]; exact hvh_le.1)
      · rw [hvh2, hh2]; exact vHi_le_binHi_mode1 (by clear * - hs3 hsb3; omega) (by clear * - hb1; omega) (by clear * - ht7; omega)
          (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by clear * - ht7; omega⟩)) (by rw [← hl2, ← hh2]; exact hdom.2.1) (by rw [← hvh2]; exact hvh_le.2.1)
      · rw [hvh3, hh3]
        have hq_sub : ((q - 1 : ℕ) : ℤ) - 1 = ((q - 2 : ℕ) : ℤ) := by clear * - hq5; omega
        have h := vHi_le_binHi_mode1 (N := ((q - 1 : ℕ) : ℤ)) (A := 0) (E := 1) (mn := 0)
          (mx := ((q - 1 : ℕ) : ℤ) - 1) (B3 := ((b3 - 2 : ℕ) : ℤ)) (B1 := (b1 : ℤ)) (smax := s)
          (by clear * - hs3 hsb3; omega) (by clear * - hb1; omega) (by clear * - hq5; omega)
          (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, by clear * - hq5; omega⟩))
          (by rw [hq_sub, ← hl3, ← hh3]; exact hdom.2.2.1) (by rw [← hvh3]; exact hvh_le.2.2)
        rwa [hq_sub] at h
    by_cases hvh_le_s : vh1 + vh2 + vh3 ≤ s
    · exact mode1_fl_ge_vh hp2 hq5 ht7 hs3 hsb3 hb2 hb1 hd_a hd_b hvh1 hvh2 hvh3
        ⟨hdom.1, hdom.2.1, hdom.2.2.1⟩ hdom.2.2.2.1 hdom.2.2.2.2
        ⟨by clear * - hl_v hv_le_vh; omega, by clear * - hl_v hv_le_vh; omega, by clear * - hl_v hv_le_vh; omega⟩ hvh_hi hvh_le_s
    · exact mode1_fl_band hp2 hpq hqt hq5 ht7 hs3 hbig hsb3 hb2 hb1 hsc3 hd_a hd_b hd_c hbc3
        hv1 hv2 hv3 hvh1 hvh2 hvh3 hl_v hvh_hi hv_le_vh (by omega) (by omega)

private lemma mode1_fr_r3 {d p q t s b3 b2 b1 : ℕ}
    (hp2 : 2 ≤ p) (hq5 : 5 ≤ q) (ht7 : 7 ≤ t) (hs3 : 3 ≤ s)
    (hsb3 : s < b3) (_hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d)
    (hdom :
      let B3 := b3 - 2
      let l1 := binLo ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ)
      let l2 := binLo ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ)
      let l3 := binLo ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ)
      let h1 := binHi ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s
      let h2 := binHi ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s
      let h3 := binHi ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s
      l1 ≤ h1 ∧ l2 ≤ h2 ∧ l3 ≤ h3 ∧ l1 + l2 + l3 ≤ s ∧ s ≤ h1 + h2 + h3)
    (hs_lt_L : s <
      max (binLo ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ)) (uHi ((p - 1 : ℕ) : ℤ) 1 0 (b1 : ℤ)) +
      max (binLo ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ)) (uHi ((t - 3 : ℕ) : ℤ) 0 0 (b1 : ℤ)) +
      max (binLo ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ)) (uHi ((q - 1 : ℕ) : ℤ) 0 1 (b1 : ℤ))) :
    let B3 := b3 - 2
    ∃ q1 q2 q3 : ℕ,
      binLo ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) ≤ q1 ∧
      q1 ≤ binHi ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s ∧
      binLo ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) ≤ q2 ∧
      q2 ≤ binHi ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s ∧
      binLo ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) ≤ q3 ∧
      q3 ≤ binHi ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s ∧
      q1 + q2 + q3 = s ∧
      (((b3 - 2) + b2 + b1 : ℕ) : ℤ) ≤
        binR ((p - 1 : ℕ) : ℤ) 1 0 ((p - 1 : ℕ) : ℤ) (b1 : ℤ) (q1 : ℤ) +
        binR ((t - 3 : ℕ) : ℤ) 0 0 ((t - 3 : ℕ) : ℤ) (b1 : ℤ) (q2 : ℤ) +
        binR ((q - 1 : ℕ) : ℤ) 0 1 ((q - 2 : ℕ) : ℤ) (b1 : ℤ) (q3 : ℤ) := by
  dsimp only at hdom ⊢
  obtain ⟨B3, hB3_eq⟩ : ∃ x : ℕ, x = b3 - 2 := ⟨_, rfl⟩
  obtain ⟨nB, hnB_eq⟩ : ∃ x : ℕ, x = B3 + b2 + b1 := ⟨_, rfl⟩
  rw [← hB3_eq] at hdom hs_lt_L ⊢
  obtain ⟨l1, hl1⟩ : ∃ x : ℕ, x = binLo ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) := ⟨_, rfl⟩
  obtain ⟨l2, hl2⟩ : ∃ x : ℕ, x = binLo ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) := ⟨_, rfl⟩
  obtain ⟨l3, hl3⟩ : ∃ x : ℕ, x = binLo ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) := ⟨_, rfl⟩
  obtain ⟨h1, hh1⟩ : ∃ x : ℕ, x = binHi ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s := ⟨_, rfl⟩
  obtain ⟨h2, hh2⟩ : ∃ x : ℕ, x = binHi ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s := ⟨_, rfl⟩
  obtain ⟨h3, hh3⟩ : ∃ x : ℕ, x = binHi ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ x : ℕ, x = uHi ((p - 1 : ℕ) : ℤ) 1 0 (b1 : ℤ) := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ x : ℕ, x = uHi ((t - 3 : ℕ) : ℤ) 0 0 (b1 : ℤ) := ⟨_, rfl⟩
  obtain ⟨u3, hu3⟩ : ∃ x : ℕ, x = uHi ((q - 1 : ℕ) : ℤ) 0 1 (b1 : ℤ) := ⟨_, rfl⟩
  rw [← hl1, ← hl2, ← hl3, ← hh1, ← hh2, ← hh3] at hdom ⊢
  rw [← hl1, ← hl2, ← hl3, ← hu1, ← hu2, ← hu3] at hs_lt_L
  have hB3_2 : 2 ≤ B3 := by clear * - hs3 hsb3 hB3_eq; omega
  have hB3_s : s - 1 ≤ B3 := by clear * - hsb3 hB3_eq; omega
  have hwf := waterfill3_spec hdom.1 hdom.2.1 hdom.2.2.1 hdom.2.2.2.1 hdom.2.2.2.2 (t1 := u1) (t2 := u2) (t3 := u3)
  set w := waterfill3 l1 h1 l2 h2 l3 h3 u1 u2 u3 s
  have h1_lb := binHi_mode1_lb1 (B3 := B3) (B1 := b1) (s := s) hp2 hs3 hB3_s hb1
  have h2_lb := binHi_mode1_lb2 (t := t) (B3 := B3) (B1 := b1) (s := s) (by clear * - ht7; omega) hs3 hB3_s hb1
  have h3_lb := binHi_mode1_lb3 (B3 := B3) (B1 := b1) (s := s) hq5 hs3 hB3_s hb1
  rw [← hh1] at h1_lb; rw [← hh2] at h2_lb; rw [← hh3] at h3_lb
  have hu_hi1 : u1 ≤ s → u1 ≤ h1 := fun h => by
    rw [hu1, hh1]; exact uHi_le_binHi_unbounded (by clear * - hB3_2; omega) (by clear * - hb1; omega)
      (by clear * - hp2; omega) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (by clear * - hp2; omega) (by rw [← hl1, ← hh1]; exact hdom.1) (by rw [← hu1]; exact h)
  have hu_hi2 : u2 ≤ s → u2 ≤ h2 := fun h => by
    rw [hu2, hh2]; exact uHi_le_binHi_unbounded (by clear * - hB3_2; omega) (by clear * - hb1; omega)
      (by clear * - ht7; omega) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) (by clear * - ht7; omega) (by rw [← hl2, ← hh2]; exact hdom.2.1) (by rw [← hu2]; exact h)
  have hu_hi3 : u3 ≤ s → u3 ≤ h3 := fun h => by
    rw [hu3, hh3]
    have hq_sub : ((q - 1 : ℕ) : ℤ) - 1 = ((q - 2 : ℕ) : ℤ) := by clear * - hq5; omega
    have := uHi_le_binHi_unbounded (N := ((q - 1 : ℕ) : ℤ)) (A := 0) (E := 1) (mn := 0)
      (mx := ((q - 1 : ℕ) : ℤ) - 1) (B3 := (B3 : ℤ)) (B1 := (b1 : ℤ)) (smax := s)
      (by clear * - hB3_2; omega) (by clear * - hb1; omega) (by clear * - hq5; omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) (by clear * - hq5; omega)
      (by rw [hq_sub, ← hl3, ← hh3]; exact hdom.2.2.1) (by rw [← hu3]; exact h)
    rwa [hq_sub] at this
  have huHi_le : ∀ N A E B1 : ℤ, uHi N A E B1 ≤ u0 N A E B1 + 1 := fun N A E B1 => by
    dsimp only [uHi]; split_ifs <;> omega
  have hw_le : w.1 ≤ max l1 u1 ∧ w.2.1 ≤ max l2 u2 ∧ w.2.2 ≤ max l3 u3 := by
    have hc_ge : s ≤ max l1 (min h1 u1) + max l2 (min h2 u2) + max l3 (min h3 u3) := by
      by_cases h1s : u1 ≤ s
      · by_cases h2s : u2 ≤ s
        · by_cases h3s : u3 ≤ s
          · have h1_ := hu_hi1 h1s; have h2_ := hu_hi2 h2s; have h3_ := hu_hi3 h3s; clear * - h1_ h2_ h3_ hs_lt_L; omega
          · have h3_u : u3 ≤ (q + 4) / 5 := by
              have h := huHi_le ((q - 1 : ℕ) : ℤ) 0 1 (b1 : ℤ); rw [← hu3] at h; dsimp only [u0] at h
              clear * - h hq5 hb1; omega
            have hs_h3 : s ≤ h3 := by
              by_cases hq56 : q = 5 ∨ q = 6
              · rw [if_pos hq56] at h3_lb; clear * - hq56 h3s h3_u hs3; omega
              · rw [if_neg hq56] at h3_lb; clear * - hq56 h3s h3_u h3_lb hq5 hs3 hB3_s; omega
            clear * - hs_h3 h3s; omega
        · have h2_u : u2 ≤ t / 5 := by
            have h := huHi_le ((t - 3 : ℕ) : ℤ) 0 0 (b1 : ℤ); rw [← hu2] at h; dsimp only [u0] at h
            clear * - h ht7 hb1; omega
          have hs_h2 : s ≤ h2 := by clear * - h2s h2_u h2_lb ht7 hs3 hB3_s; omega
          clear * - hs_h2 h2s; omega
      · have h1_u : u1 ≤ (p + 3) / 5 := by
          have h := huHi_le ((p - 1 : ℕ) : ℤ) 1 0 (b1 : ℤ); rw [← hu1] at h; dsimp only [u0] at h
          clear * - h hp2 hb1; omega
        have hs_h1 : s ≤ h1 := by
          by_cases hp3' : p = 3
          · subst hp3'; clear * - h1s h1_u hs3; omega
          · rw [if_neg hp3'] at h1_lb; clear * - h1s h1_u h1_lb hp2 hs3 hB3_s; omega
        clear * - hs_h1 h1s; omega
    rcases hwf.2.2.2.2.2.2.2 with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
    · exact ⟨by clear * - h1'; omega, by clear * - h2'; omega, by clear * - h3'; omega⟩
    · exact ⟨by clear * - h1' h2' h3' hwf hc_ge; omega,
        by clear * - h1' h2' h3' hwf hc_ge; omega,
        by clear * - h1' h2' h3' hwf hc_ge; omega⟩
  have hB1_eq : ∀ {N A E mx : ℤ} {wi ui li : ℕ},
      (A = 1 ∧ E = 0 ∧ mx = N) ∨ (A = 0 ∧ E = 0 ∧ mx = N) ∨ (A = 0 ∧ E = 1 ∧ mx = N - 1) →
      (A = 0 ∧ E = 0 → 2 ≤ N) → (E = 1 → 2 ≤ N) → 1 ≤ N →
      li = binLo N A E (if A = 1 then 1 else 0) mx (B3 : ℤ) (b1 : ℤ) →
      ui = uHi N A E (b1 : ℤ) →
      wi ≤ max li ui →
      (wi < ui → (N + (wi : ℤ) - E) + (b1 : ℤ) - 1 ≤ 2 * binR N A E mx (b1 : ℤ) (wi : ℤ)) ∧
      (ui ≤ wi → (N + (wi : ℤ) - E) - 1 ≤ 2 * binR N A E mx (b1 : ℤ) (wi : ℤ)) := by
    intro N A E mx wi ui li hAE hN00 hE1 hN hli hui hle
    have hAE5 : (A = 1 ∧ E = 0 ∧ mx = N) ∨ (A = 0 ∧ E = 1 ∧ mx = N - 1) ∨ (A = 0 ∧ E = 0 ∧ mx = N) ∨
        (A = 1 ∧ E = -1 ∧ mx = N) ∨ (A = -1 ∧ E = 1 ∧ mx = N - 1) := by
      rcases hAE with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
    refine ⟨fun hlt => binR_lt_uHi_bound (by clear * - hb1; omega) hN hAE5 (fun h => by have := hE1 h.1; omega) (by rw [← hui]; exact hlt),
      fun hge => ?_⟩
    have hlo_mono : binLo N A E (if A = 1 then 1 else 0) mx (B3 : ℤ) (b1 : ℤ) ≤
        binLo N A E (if A = 1 then 1 else 0) mx 1 (b1 : ℤ) := by
      generalize (if A = 1 then (1 : ℤ) else 0) = mn
      dsimp only [binLo]; split_ifs with ha hb hb
      · exact le_refl 0
      · exact Nat.zero_le 1
      · exfalso; apply ha
        have : binL N A E mn (B3 : ℤ) 0 ≤ binL N A E mn 1 0 := by
          dsimp only [binL]; clear * - hB3_2; omega
        exact le_trans this hb
      · exact le_refl 1
    have h := binR_eq_uHi_bound (N := N) (A := A) (E := E) (mx := mx) (B1 := (b1 : ℤ)) (s := wi)
      (by clear * - hb1; omega) hN hAE5 (fun h => by have := hE1 h.1; omega) hN00
      (by rcases hAE with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega)
      (by rw [← hui]; clear * - hle hli hlo_mono; omega) (by rw [← hui]; exact hge)
    split_ifs at h <;> (clear * - h; omega)
  have h1' := hB1_eq (N := ((p - 1 : ℕ) : ℤ)) (A := 1) (E := 0) (mx := ((p - 1 : ℕ) : ℤ))
    (Or.inl ⟨rfl, rfl, rfl⟩) (by omega) (by omega) (by clear * - hp2; omega) (by simpa using hl1) hu1 hw_le.1
  have h2' := hB1_eq (N := ((t - 3 : ℕ) : ℤ)) (A := 0) (E := 0) (mx := ((t - 3 : ℕ) : ℤ))
    (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (fun _ => by clear * - ht7; omega) (by omega) (by clear * - ht7; omega) (by simpa using hl2) hu2 hw_le.2.1
  have h3' := hB1_eq (N := ((q - 1 : ℕ) : ℤ)) (A := 0) (E := 1) (mx := ((q - 1 : ℕ) : ℤ) - 1)
    (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (by omega) (fun _ => by clear * - hq5; omega) (by clear * - hq5; omega)
    (by simpa [show ((q - 1 : ℕ) : ℤ) - 1 = ((q - 2 : ℕ) : ℤ) by clear * - hq5; omega] using hl3) hu3 hw_le.2.2
  rw [show ((q - 1 : ℕ) : ℤ) - 1 = ((q - 2 : ℕ) : ℤ) by clear * - hq5; omega] at h3'
  have hW_sum : (((p - 1 : ℕ) : ℤ) + (w.1 : ℤ) - 0) + (((t - 3 : ℕ) : ℤ) + (w.2.1 : ℤ) - 0) +
      (((q - 1 : ℕ) : ℤ) + (w.2.2 : ℤ) - 1) = 2 * (nB : ℤ) + (B3 : ℤ) - (b1 : ℤ) := by
    clear * - hp2 hq5 ht7 hs3 hsb3 hB3_eq hnB_eq hb1 hd_a hd_b hwf; omega
  rw [← hnB_eq]
  refine ⟨w.1, w.2.1, w.2.2, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1, hwf.1, ?_⟩
  by_cases h1c : w.1 < u1 <;> by_cases h2c : w.2.1 < u2 <;> by_cases h3c : w.2.2 < u3
  · have ha := h1'.1 h1c; have hb := h2'.1 h2c; have hc := h3'.1 h3c; clear * - ha hb hc hW_sum hB3_2 hb1; omega
  · have ha := h1'.1 h1c; have hb := h2'.1 h2c; have hc := h3'.2 (by clear * - h3c; omega); clear * - ha hb hc hW_sum hB3_2 hb1; omega
  · have ha := h1'.1 h1c; have hb := h2'.2 (by clear * - h2c; omega); have hc := h3'.1 h3c; clear * - ha hb hc hW_sum hB3_2 hb1; omega
  · have ha := h1'.1 h1c; have hb := h2'.2 (by clear * - h2c; omega); have hc := h3'.2 (by clear * - h3c; omega); clear * - ha hb hc hW_sum hB3_2 hb1; omega
  · have ha := h1'.2 (by clear * - h1c; omega); have hb := h2'.1 h2c; have hc := h3'.1 h3c; clear * - ha hb hc hW_sum hB3_2 hb1; omega
  · have ha := h1'.2 (by clear * - h1c; omega); have hb := h2'.1 h2c; have hc := h3'.2 (by clear * - h3c; omega); clear * - ha hb hc hW_sum hB3_2 hb1; omega
  · have ha := h1'.2 (by clear * - h1c; omega); have hb := h2'.2 (by clear * - h2c; omega); have hc := h3'.1 h3c; clear * - ha hb hc hW_sum hB3_2 hb1; omega
  · exfalso; clear * - h1c h2c h3c hwf hw_le hs_lt_L; omega

private lemma mode1_r1_c1_p2 {q t s B3 b1 L2 h2 L3 h3 : ℕ}
    (hqt : q ≤ t) (hq5 : 5 ≤ q) (ht7 : 7 ≤ t) (hs3 : 3 ≤ s)
    (_hbig : 6 ≤ s ∨ 31 ≤ 2 + q + t + s) (hB3 : s - 1 ≤ B3) (hB1 : 5 ≤ b1)
    (hM18 : 2 * s + 18 ≤ 2 + q + t) (h3b1 : 2 + q + t ≤ 2 * s + 3 * b1 + 5)
    (h2_lb : min s (min ((t - 5) / 2) ((t - 5 + 3 * B3) / 5)) ≤ h2)
    (h3_lb : min s (min (if q = 5 ∨ q = 6 then 2 else (q - 2) / 2) ((q + 3 * B3) / 5)) ≤ h3)
    (hL2u : L2 ≤ ((t - 1 : ℤ) - 3 * (b1 : ℤ)).toNat / 5)
    (hL3u : L3 ≤ ((q + 4 : ℤ) - 3 * (b1 : ℤ)).toNat / 5) :
    (L2 : ℤ) + 1 ≤ (h2 : ℤ) ∧ (L3 : ℤ) + 1 ≤ (h3 : ℤ) ∧
    (L2 : ℤ) + (L3 : ℤ) + 1 ≤ (s : ℤ) ∧ (s : ℤ) + 1 ≤ (h2 : ℤ) + (h3 : ℤ) := by
  have h2u : L2 + 1 ≤ min s (min ((t - 5) / 2) ((t - 5 + 3 * B3) / 5)) := by
    clear * - hqt hq5 ht7 hs3 hB3 hB1 hM18 h3b1 hL2u; omega
  have h3u : L3 + 1 ≤ min s (min (if q = 5 ∨ q = 6 then 2 else (q - 2) / 2) ((q + 3 * B3) / 5)) := by
    by_cases hq56 : q = 5 ∨ q = 6
    · rw [if_pos hq56]; clear * - hq56 hs3 hB3 hB1 hL3u; omega
    · rw [if_neg hq56]; clear * - hqt hq5 hq56 ht7 hs3 hB3 hB1 h3b1 hL3u; omega
  have hsum_lo : L2 + L3 + 1 ≤ s := by clear * - hqt hq5 ht7 hs3 hB1 h3b1 hL2u hL3u; omega
  have hsum_hi : s + 1 ≤ h2 + h3 := by
    rcases min_choice s (min ((t - 5) / 2) ((t - 5 + 3 * B3) / 5)) with hm2 | hm2 <;> rw [hm2] at h2_lb
    · have : 1 ≤ h3 := by clear * - h3u h3_lb; omega
      clear * - h2_lb this; omega
    rcases min_choice s (min (if q = 5 ∨ q = 6 then 2 else (q - 2) / 2) ((q + 3 * B3) / 5)) with hm3 | hm3 <;> rw [hm3] at h3_lb
    · have : 1 ≤ h2 := by clear * - h2u h2_lb; omega
      clear * - h3_lb this; omega
    by_cases hq56 : q = 5 ∨ q = 6
    · rw [if_pos hq56] at h3_lb
      rcases min_choice ((t - 5) / 2) ((t - 5 + 3 * B3) / 5) with ha2 | ha2 <;> rw [ha2] at h2_lb <;>
      rcases min_choice 2 ((q + 3 * B3) / 5) with ha3 | ha3 <;> rw [ha3] at h3_lb <;>
        (clear * - hq56 ht7 hs3 hB3 hM18 h2_lb h3_lb; omega)
    · rw [if_neg hq56] at h3_lb
      rcases min_choice ((t - 5) / 2) ((t - 5 + 3 * B3) / 5) with ha2 | ha2 <;> rw [ha2] at h2_lb <;>
      rcases min_choice ((q - 2) / 2) ((q + 3 * B3) / 5) with ha3 | ha3 <;> rw [ha3] at h3_lb <;>
        (clear * - hqt hq5 hq56 ht7 hs3 hB3 hM18 h2_lb h3_lb; omega)
  exact ⟨by omega, by omega, by omega, by omega⟩

private lemma mode1_r1_c1_p3 {q t s B3 b1 L2 h2 L3 h3 : ℕ}
    (hqt : q ≤ t) (hq5 : 5 ≤ q) (ht7 : 7 ≤ t) (hs3 : 3 ≤ s)
    (_hbig : 6 ≤ s ∨ 31 ≤ 3 + q + t + s) (hB3 : s - 1 ≤ B3) (hB1 : 5 ≤ b1)
    (hM18 : 2 * s + 18 ≤ 3 + q + t) (h3b1 : 3 + q + t ≤ 2 * s + 3 * b1 + 5)
    (h2_lb : min s (min ((t - 5) / 2) ((t - 5 + 3 * B3) / 5)) ≤ h2)
    (h3_lb : min s (min (if q = 5 ∨ q = 6 then 2 else (q - 2) / 2) ((q + 3 * B3) / 5)) ≤ h3)
    (hL2u : L2 ≤ ((t - 1 : ℤ) - 3 * (b1 : ℤ)).toNat / 5)
    (hL3u : L3 ≤ ((q + 4 : ℤ) - 3 * (b1 : ℤ)).toNat / 5) :
    (L2 : ℤ) + 2 ≤ (h2 : ℤ) ∧ (L3 : ℤ) + 2 ≤ (h3 : ℤ) ∧
    (1 : ℤ) + (L2 : ℤ) + (L3 : ℤ) + 2 ≤ (s : ℤ) ∧ (s : ℤ) + 2 ≤ (1 : ℤ) + (h2 : ℤ) + (h3 : ℤ) := by
  have h2u : L2 + 2 ≤ min s (min ((t - 5) / 2) ((t - 5 + 3 * B3) / 5)) := by
    clear * - hqt hq5 ht7 hs3 hB3 hB1 hM18 h3b1 hL2u; omega
  have h3u : L3 + 2 ≤ min s (min (if q = 5 ∨ q = 6 then 2 else (q - 2) / 2) ((q + 3 * B3) / 5)) := by
    by_cases hq56 : q = 5 ∨ q = 6
    · rw [if_pos hq56]; clear * - hq56 hs3 hB3 hB1 hL3u; omega
    · rw [if_neg hq56]; clear * - hqt hq5 hq56 ht7 hs3 hB3 hB1 h3b1 hL3u; omega
  have hsum_lo : 1 + L2 + L3 + 2 ≤ s := by clear * - hqt hq5 ht7 hs3 hB1 h3b1 hL2u hL3u; omega
  have hsum_hi : s + 2 ≤ 1 + h2 + h3 := by
    rcases min_choice s (min ((t - 5) / 2) ((t - 5 + 3 * B3) / 5)) with hm2 | hm2 <;> rw [hm2] at h2_lb
    · have : 2 ≤ h3 := by clear * - h3u h3_lb; omega
      clear * - h2_lb this; omega
    rcases min_choice s (min (if q = 5 ∨ q = 6 then 2 else (q - 2) / 2) ((q + 3 * B3) / 5)) with hm3 | hm3 <;> rw [hm3] at h3_lb
    · have : 2 ≤ h2 := by clear * - h2u h2_lb; omega
      clear * - h3_lb this; omega
    by_cases hq56 : q = 5 ∨ q = 6
    · rw [if_pos hq56] at h3_lb
      rcases min_choice ((t - 5) / 2) ((t - 5 + 3 * B3) / 5) with ha2 | ha2 <;> rw [ha2] at h2_lb <;>
      rcases min_choice 2 ((q + 3 * B3) / 5) with ha3 | ha3 <;> rw [ha3] at h3_lb <;>
        (clear * - hq56 ht7 hs3 hB3 hM18 h2_lb h3_lb; omega)
    · rw [if_neg hq56] at h3_lb
      rcases min_choice ((t - 5) / 2) ((t - 5 + 3 * B3) / 5) with ha2 | ha2 <;> rw [ha2] at h2_lb <;>
      rcases min_choice ((q - 2) / 2) ((q + 3 * B3) / 5) with ha3 | ha3 <;> rw [ha3] at h3_lb <;>
        (clear * - hqt hq5 hq56 ht7 hs3 hB3 hM18 h2_lb h3_lb; omega)
  exact ⟨by omega, by omega, by omega, by omega⟩

private lemma mode1_r1_c1_p4 {p q t s B3 b1 L1 h1 L2 h2 L3 h3 : ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq5 : 5 ≤ q) (ht7 : 7 ≤ t)
    (hs3 : 3 ≤ s) (hbig : 6 ≤ s ∨ 31 ≤ p + q + t + s)
    (hB3 : s - 1 ≤ B3) (hB1_5 : 5 ≤ b1)
    (hM18 : 2 * s + 18 ≤ p + q + t)
    (h_pqt_3b1 : p + q + t ≤ 2 * s + 3 * b1 + 5)
    (h1_lb : min s (min ((p - 2) / 2) ((p + 3 * B3 - 1) / 5)) ≤ h1)
    (h2_lb : min s (min ((t - 5) / 2) ((t - 5 + 3 * B3) / 5)) ≤ h2)
    (h3_lb : min s (min (if q = 5 ∨ q = 6 then 2 else (q - 2) / 2) ((q + 3 * B3) / 5)) ≤ h3)
    (hL1u : L1 ≤ ((p + 3 : ℤ) - 3 * (b1 : ℤ)).toNat / 5)
    (hL2u : L2 ≤ ((t - 1 : ℤ) - 3 * (b1 : ℤ)).toNat / 5)
    (hL3u : L3 ≤ ((q + 4 : ℤ) - 3 * (b1 : ℤ)).toNat / 5) :
    (L2 : ℤ) + 2 ≤ (h2 : ℤ) ∧ (L3 : ℤ) + 2 ≤ (h3 : ℤ) ∧
    max ((L1 : ℤ) + 1) ((s : ℤ) - (h2 : ℤ) - (h3 : ℤ) + 2) ≤ min (h1 : ℤ) ((s : ℤ) - (L2 : ℤ) - (L3 : ℤ) - 2) := by
  have h1u : L1 + 1 ≤ h1 := by
    have : L1 + 1 ≤ min s (min ((p - 2) / 2) ((p + 3 * B3 - 1) / 5)) := by
      clear * - hp4 hpq hqt hs3 hB3 hB1_5 h_pqt_3b1 hL1u; omega
    omega
  have h2u : L2 + 2 ≤ h2 := by
    have : L2 + 2 ≤ min s (min ((t - 5) / 2) ((t - 5 + 3 * B3) / 5)) := by
      clear * - hp4 hpq hqt hq5 ht7 hs3 hbig hB3 hB1_5 hM18 h_pqt_3b1 hL2u; omega
    omega
  have h3u : L3 + 2 ≤ h3 := by
    have : L3 + 2 ≤ min s (min (if q = 5 ∨ q = 6 then 2 else (q - 2) / 2) ((q + 3 * B3) / 5)) := by
      by_cases hq56 : q = 5 ∨ q = 6
      · rw [if_pos hq56]; clear * - hq56 hs3 hB3 hB1_5 hL3u; omega
      · rw [if_neg hq56]; clear * - hp4 hpq hqt hq5 hq56 hs3 hB3 hB1_5 h_pqt_3b1 hL3u; omega
    omega
  have hsum_lo : L1 + L2 + L3 + 3 ≤ s := by
    clear * - hp4 hpq hqt hq5 ht7 hs3 hbig hB1_5 h_pqt_3b1 hL1u hL2u hL3u; omega
  have hsum_hi : s + 2 ≤ h1 + h2 + h3 := by
    rcases min_choice s (min ((p - 2) / 2) ((p + 3 * B3 - 1) / 5)) with hm1 | hm1 <;> rw [hm1] at h1_lb
    · clear * - h1_lb h2u; omega
    rcases min_choice s (min ((t - 5) / 2) ((t - 5 + 3 * B3) / 5)) with hm2 | hm2 <;> rw [hm2] at h2_lb
    · clear * - h2_lb h3u; omega
    rcases min_choice s (min (if q = 5 ∨ q = 6 then 2 else (q - 2) / 2) ((q + 3 * B3) / 5)) with hm3 | hm3 <;> rw [hm3] at h3_lb
    · clear * - h3_lb h2u; omega
    by_cases hq56 : q = 5 ∨ q = 6
    · rw [if_pos hq56] at h3_lb
      rcases min_choice ((p - 2) / 2) ((p + 3 * B3 - 1) / 5) with ha1 | ha1 <;> rw [ha1] at h1_lb <;>
      rcases min_choice ((t - 5) / 2) ((t - 5 + 3 * B3) / 5) with ha2 | ha2 <;> rw [ha2] at h2_lb <;>
      rcases min_choice 2 ((q + 3 * B3) / 5) with ha3 | ha3 <;> rw [ha3] at h3_lb <;>
        (clear * - hp4 hpq hqt hq56 ht7 hs3 hbig hB3 hM18 h1_lb h2_lb h3_lb; omega)
    · rw [if_neg hq56] at h3_lb
      rcases min_choice ((p - 2) / 2) ((p + 3 * B3 - 1) / 5) with ha1 | ha1 <;> rw [ha1] at h1_lb <;>
      rcases min_choice ((t - 5) / 2) ((t - 5 + 3 * B3) / 5) with ha2 | ha2 <;> rw [ha2] at h2_lb <;>
      rcases min_choice ((q - 2) / 2) ((q + 3 * B3) / 5) with ha3 | ha3 <;> rw [ha3] at h3_lb <;>
        (clear * - hp4 hpq hqt hq5 hq56 ht7 hs3 hbig hB3 hM18 h1_lb h2_lb h3_lb; omega)
  exact ⟨by omega, by omega, by clear * - h1u h2u h3u hsum_lo hsum_hi; omega⟩

private lemma mode1_r1_c2_p3 {q t s B3 b1 L2 h2 L3 h3 : ℕ}
    (hqt : q ≤ t) (hq5 : 5 ≤ q) (ht7 : 7 ≤ t) (hs3 : 3 ≤ s)
    (_hbig : 6 ≤ s ∨ 31 ≤ 3 + q + t + s) (hB3 : s - 1 ≤ B3) (hB1 : 4 ≤ b1)
    (hM18 : 2 * s + 18 ≤ 3 + q + t) (h3b1 : 3 + q + t ≤ 2 * s + 3 * b1 + 7)
    (h2_lb : min s (min ((t - 5) / 2) ((t - 5 + 3 * B3) / 5)) ≤ h2)
    (h3_lb : min s (min (if q = 5 ∨ q = 6 then 2 else (q - 2) / 2) ((q + 3 * B3) / 5)) ≤ h3)
    (hL2u : L2 ≤ ((t - 1 : ℤ) - 3 * (b1 : ℤ)).toNat / 5)
    (hL3u : L3 ≤ ((q + 4 : ℤ) - 3 * (b1 : ℤ)).toNat / 5) :
    (L2 : ℤ) + 1 ≤ (h2 : ℤ) ∧ (L3 : ℤ) + 1 ≤ (h3 : ℤ) ∧
    (1 : ℤ) + (L2 : ℤ) + (L3 : ℤ) + 1 ≤ (s : ℤ) ∧ (s : ℤ) + 1 ≤ (1 : ℤ) + (h2 : ℤ) + (h3 : ℤ) := by
  have h2u : L2 + 1 ≤ h2 := by
    have : L2 + 1 ≤ min s (min ((t - 5) / 2) ((t - 5 + 3 * B3) / 5)) := by
      clear * - hqt hq5 ht7 hs3 hB3 hB1 hM18 h3b1 hL2u; omega
    omega
  have h3u : L3 + 1 ≤ h3 := by
    have : L3 + 1 ≤ min s (min (if q = 5 ∨ q = 6 then 2 else (q - 2) / 2) ((q + 3 * B3) / 5)) := by
      by_cases hq56 : q = 5 ∨ q = 6
      · rw [if_pos hq56]; clear * - hq56 hs3 hB3 hB1 hL3u; omega
      · rw [if_neg hq56]; clear * - hqt hq5 hq56 ht7 hs3 hB3 hB1 h3b1 hL3u; omega
    omega
  have hsum_lo : 1 + L2 + L3 + 1 ≤ s := by clear * - hqt hq5 ht7 hs3 hB1 h3b1 hL2u hL3u; omega
  have hsum_hi : s + 1 ≤ 1 + h2 + h3 := by
    rcases min_choice s (min ((t - 5) / 2) ((t - 5 + 3 * B3) / 5)) with hm2 | hm2 <;> rw [hm2] at h2_lb
    · clear * - h2_lb; omega
    rcases min_choice s (min (if q = 5 ∨ q = 6 then 2 else (q - 2) / 2) ((q + 3 * B3) / 5)) with hm3 | hm3 <;> rw [hm3] at h3_lb
    · clear * - h3_lb; omega
    by_cases hq56 : q = 5 ∨ q = 6
    · rw [if_pos hq56] at h3_lb
      rcases min_choice ((t - 5) / 2) ((t - 5 + 3 * B3) / 5) with ha2 | ha2 <;> rw [ha2] at h2_lb <;>
      rcases min_choice 2 ((q + 3 * B3) / 5) with ha3 | ha3 <;> rw [ha3] at h3_lb <;>
        (clear * - hq56 ht7 hs3 hB3 hM18 h2_lb h3_lb; omega)
    · rw [if_neg hq56] at h3_lb
      rcases min_choice ((t - 5) / 2) ((t - 5 + 3 * B3) / 5) with ha2 | ha2 <;> rw [ha2] at h2_lb <;>
      rcases min_choice ((q - 2) / 2) ((q + 3 * B3) / 5) with ha3 | ha3 <;> rw [ha3] at h3_lb <;>
        (clear * - hqt hq5 hq56 ht7 hs3 hB3 hM18 h2_lb h3_lb; omega)
  exact ⟨by omega, by omega, by omega, by omega⟩

private lemma mode1_r1_c23_p4 {p q t s B3 b1 L1 h1 L2 h2 L3 h3 c2 : ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq5 : 5 ≤ q) (ht7 : 7 ≤ t)
    (hs3 : 3 ≤ s) (_hbig : 6 ≤ s ∨ 31 ≤ p + q + t + s) (hc2 : c2 = 2 ∨ c2 = 3)
    (hB3 : s - 1 ≤ B3) (hB1 : 6 - c2 ≤ b1)
    (hM18 : 2 * s + 18 ≤ p + q + t) (h3b1 : p + q + t ≤ 2 * s + 3 * b1 + 2 * c2 + 3)
    (h1_lb : min s (min ((p - 2) / 2) ((p + 3 * B3 - 1) / 5)) ≤ h1)
    (h2_lb : min s (min ((t - 5) / 2) ((t - 5 + 3 * B3) / 5)) ≤ h2)
    (h3_lb : min s (min (if q = 5 ∨ q = 6 then 2 else (q - 2) / 2) ((q + 3 * B3) / 5)) ≤ h3)
    (hL1u : L1 ≤ ((p + 3 : ℤ) - 3 * (b1 : ℤ)).toNat / 5)
    (hL2u : L2 ≤ ((t - 1 : ℤ) - 3 * (b1 : ℤ)).toNat / 5)
    (hL3u : L3 ≤ ((q + 4 : ℤ) - 3 * (b1 : ℤ)).toNat / 5) :
    (c2 = 2 → (L1 : ℤ) + 1 ≤ (h1 : ℤ) ∧ (L2 : ℤ) + 1 ≤ (h2 : ℤ) ∧ (L3 : ℤ) + 1 ≤ (h3 : ℤ) ∧
      (L1 : ℤ) + (L2 : ℤ) + (L3 : ℤ) + 2 ≤ (s : ℤ) ∧ (s : ℤ) + 1 ≤ (h1 : ℤ) + (h2 : ℤ) + (h3 : ℤ)) ∧
    (c2 = 3 → (L1 : ℤ) + (L2 : ℤ) + (L3 : ℤ) + 1 ≤ (s : ℤ) ∧ (s : ℤ) + 1 ≤ (h1 : ℤ) + (h2 : ℤ) + (h3 : ℤ) ∧
      (L2 : ℤ) + 1 ≤ (h2 : ℤ) ∧ (L3 : ℤ) + 1 ≤ (h3 : ℤ)) := by
  have h2u : L2 + 1 ≤ h2 := by
    have : L2 + 1 ≤ min s (min ((t - 5) / 2) ((t - 5 + 3 * B3) / 5)) := by
      clear * - hp4 hpq hqt hq5 ht7 hs3 hc2 hB3 hB1 hM18 h3b1 hL2u; omega
    omega
  have h3u : L3 + 1 ≤ h3 := by
    have : L3 + 1 ≤ min s (min (if q = 5 ∨ q = 6 then 2 else (q - 2) / 2) ((q + 3 * B3) / 5)) := by
      by_cases hq56 : q = 5 ∨ q = 6
      · rw [if_pos hq56]; clear * - hq56 hs3 hc2 hB3 hB1 hL3u; omega
      · rw [if_neg hq56]; clear * - hp4 hpq hqt hq5 hq56 hs3 hc2 hB3 hB1 h3b1 hL3u; omega
    omega
  have hsum_hi : s + 1 ≤ h1 + h2 + h3 := by
    rcases min_choice s (min ((p - 2) / 2) ((p + 3 * B3 - 1) / 5)) with hm1 | hm1 <;> rw [hm1] at h1_lb
    · clear * - h1_lb h2u; omega
    rcases min_choice s (min ((t - 5) / 2) ((t - 5 + 3 * B3) / 5)) with hm2 | hm2 <;> rw [hm2] at h2_lb
    · clear * - h2_lb h3u; omega
    rcases min_choice s (min (if q = 5 ∨ q = 6 then 2 else (q - 2) / 2) ((q + 3 * B3) / 5)) with hm3 | hm3 <;> rw [hm3] at h3_lb
    · clear * - h3_lb h2u; omega
    by_cases hq56 : q = 5 ∨ q = 6
    · rw [if_pos hq56] at h3_lb
      rcases min_choice ((p - 2) / 2) ((p + 3 * B3 - 1) / 5) with ha1 | ha1 <;> rw [ha1] at h1_lb <;>
      rcases min_choice ((t - 5) / 2) ((t - 5 + 3 * B3) / 5) with ha2 | ha2 <;> rw [ha2] at h2_lb <;>
      rcases min_choice 2 ((q + 3 * B3) / 5) with ha3 | ha3 <;> rw [ha3] at h3_lb <;>
        (clear * - hp4 hpq hqt hq56 ht7 hs3 hB3 hM18 h1_lb h2_lb h3_lb; omega)
    · rw [if_neg hq56] at h3_lb
      rcases min_choice ((p - 2) / 2) ((p + 3 * B3 - 1) / 5) with ha1 | ha1 <;> rw [ha1] at h1_lb <;>
      rcases min_choice ((t - 5) / 2) ((t - 5 + 3 * B3) / 5) with ha2 | ha2 <;> rw [ha2] at h2_lb <;>
      rcases min_choice ((q - 2) / 2) ((q + 3 * B3) / 5) with ha3 | ha3 <;> rw [ha3] at h3_lb <;>
        (clear * - hp4 hpq hqt hq5 hq56 ht7 hs3 hB3 hM18 h1_lb h2_lb h3_lb; omega)
  constructor
  · intro hc2_2
    have h1u : L1 + 1 ≤ h1 := by
      have : L1 + 1 ≤ min s (min ((p - 2) / 2) ((p + 3 * B3 - 1) / 5)) := by
        clear * - hp4 hpq hqt hs3 hc2_2 hB3 hB1 h3b1 hL1u; omega
      omega
    have hsum_lo : L1 + L2 + L3 + 2 ≤ s := by
      clear * - hp4 hpq hqt hq5 ht7 hs3 hc2_2 hB1 h3b1 hL1u hL2u hL3u; omega
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · intro hc2_3
    have hsum_lo : L1 + L2 + L3 + 1 ≤ s := by
      clear * - hp4 hpq hqt hq5 ht7 hs3 hc2_3 hB1 h3b1 hL1u hL2u hL3u; omega
    exact ⟨by omega, by omega, by omega, by omega⟩

private lemma mode1_fr_r1 {d p q t s b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq5 : 5 ≤ q) (ht7 : 7 ≤ t)
    (hs3 : 3 ≤ s) (hbig : 6 ≤ s ∨ 31 ≤ d) (hc2_or_M : 4 ≤ c2 ∨ 3 * s + 18 ≤ d)
    (hsb3 : s < b3) (_hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (_hsc3 : s < c3) (hc2 : 1 ≤ c2)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = 2 * s + b1 + 2)
    (hdom :
      let B3 := b3 - 2
      let l1 := binLo ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ)
      let l2 := binLo ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ)
      let l3 := binLo ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ)
      let h1 := binHi ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s
      let h2 := binHi ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s
      let h3 := binHi ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s
      l1 ≤ h1 ∧ l2 ≤ h2 ∧ l3 ≤ h3 ∧ l1 + l2 + l3 ≤ s ∧ s ≤ h1 + h2 + h3)
    (hL_le_s :
      max (binLo ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ)) (uHi ((p - 1 : ℕ) : ℤ) 1 0 (b1 : ℤ)) +
      max (binLo ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ)) (uHi ((t - 3 : ℕ) : ℤ) 0 0 (b1 : ℤ)) +
      max (binLo ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ)) (uHi ((q - 1 : ℕ) : ℤ) 0 1 (b1 : ℤ)) ≤ s) :
    let B3 := b3 - 2
    ∃ q1 q2 q3 : ℕ,
      binLo ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) ≤ q1 ∧
      q1 ≤ binHi ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s ∧
      binLo ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) ≤ q2 ∧
      q2 ≤ binHi ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s ∧
      binLo ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) ≤ q3 ∧
      q3 ≤ binHi ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s ∧
      q1 + q2 + q3 = s ∧
      (((b3 - 2) + b2 + b1 : ℕ) : ℤ) ≤
        binR ((p - 1 : ℕ) : ℤ) 1 0 ((p - 1 : ℕ) : ℤ) (b1 : ℤ) (q1 : ℤ) +
        binR ((t - 3 : ℕ) : ℤ) 0 0 ((t - 3 : ℕ) : ℤ) (b1 : ℤ) (q2 : ℤ) +
        binR ((q - 1 : ℕ) : ℤ) 0 1 ((q - 2 : ℕ) : ℤ) (b1 : ℤ) (q3 : ℤ) := by
  dsimp only at hdom ⊢
  obtain ⟨B3, hB3_eq⟩ : ∃ x : ℕ, x = b3 - 2 := ⟨_, rfl⟩
  obtain ⟨nB, hnB_eq⟩ : ∃ x : ℕ, x = B3 + b2 + b1 := ⟨_, rfl⟩
  rw [← hB3_eq] at hdom hL_le_s ⊢
  obtain ⟨l1, hl1⟩ : ∃ x : ℕ, x = binLo ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) := ⟨_, rfl⟩
  obtain ⟨l2, hl2⟩ : ∃ x : ℕ, x = binLo ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) := ⟨_, rfl⟩
  obtain ⟨l3, hl3⟩ : ∃ x : ℕ, x = binLo ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) := ⟨_, rfl⟩
  obtain ⟨h1, hh1⟩ : ∃ x : ℕ, x = binHi ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s := ⟨_, rfl⟩
  obtain ⟨h2, hh2⟩ : ∃ x : ℕ, x = binHi ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s := ⟨_, rfl⟩
  obtain ⟨h3, hh3⟩ : ∃ x : ℕ, x = binHi ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) (B3 : ℤ) (b1 : ℤ) s := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ x : ℕ, x = uHi ((p - 1 : ℕ) : ℤ) 1 0 (b1 : ℤ) := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ x : ℕ, x = uHi ((t - 3 : ℕ) : ℤ) 0 0 (b1 : ℤ) := ⟨_, rfl⟩
  obtain ⟨u3, hu3⟩ : ∃ x : ℕ, x = uHi ((q - 1 : ℕ) : ℤ) 0 1 (b1 : ℤ) := ⟨_, rfl⟩
  obtain ⟨L1, hL1⟩ : ∃ x : ℕ, x = max l1 u1 := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ x : ℕ, x = max l2 u2 := ⟨_, rfl⟩
  obtain ⟨L3, hL3⟩ : ∃ x : ℕ, x = max l3 u3 := ⟨_, rfl⟩
  rw [← hl1, ← hl2, ← hl3, ← hh1, ← hh2, ← hh3] at hdom ⊢
  rw [← hl1, ← hl2, ← hl3, ← hu1, ← hu2, ← hu3, ← hL1, ← hL2, ← hL3] at hL_le_s
  have hB3_2 : 2 ≤ B3 := by clear * - hs3 hsb3 hB3_eq; omega
  have hB3_s : s - 1 ≤ B3 := by clear * - hsb3 hB3_eq; omega
  have hlu_le : l1 ≤ L1 ∧ u1 ≤ L1 ∧ l2 ≤ L2 ∧ u2 ≤ L2 ∧ l3 ≤ L3 ∧ u3 ≤ L3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hL1]; exact le_max_left _ _
    · rw [hL1]; exact le_max_right _ _
    · rw [hL2]; exact le_max_left _ _
    · rw [hL2]; exact le_max_right _ _
    · rw [hL3]; exact le_max_left _ _
    · rw [hL3]; exact le_max_right _ _
  have hL_le_h : L1 ≤ h1 ∧ L2 ≤ h2 ∧ L3 ≤ h3 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hL1]; refine max_le hdom.1 ?_
      rw [hu1, hh1]; exact uHi_le_binHi_unbounded (by clear * - hB3_2; omega) (by clear * - hb1; omega)
        (by clear * - hp2; omega) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (by clear * - hp2; omega) (by rw [← hl1, ← hh1]; exact hdom.1)
        (by rw [← hu1]; clear * - hL_le_s hlu_le; omega)
    · rw [hL2]; refine max_le hdom.2.1 ?_
      rw [hu2, hh2]; exact uHi_le_binHi_unbounded (by clear * - hB3_2; omega) (by clear * - hb1; omega)
        (by clear * - ht7; omega) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) (by clear * - ht7; omega) (by rw [← hl2, ← hh2]; exact hdom.2.1)
        (by rw [← hu2]; clear * - hL_le_s hlu_le; omega)
    · rw [hL3]; refine max_le hdom.2.2.1 ?_
      rw [hu3, hh3]
      have hq_sub : ((q - 1 : ℕ) : ℤ) - 1 = ((q - 2 : ℕ) : ℤ) := by clear * - hq5; omega
      have := uHi_le_binHi_unbounded (N := ((q - 1 : ℕ) : ℤ)) (A := 0) (E := 1) (mn := 0)
        (mx := ((q - 1 : ℕ) : ℤ) - 1) (B3 := (B3 : ℤ)) (B1 := (b1 : ℤ)) (smax := s)
        (by clear * - hB3_2; omega) (by clear * - hb1; omega) (by clear * - hq5; omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) (by clear * - hq5; omega)
        (by rw [hq_sub, ← hl3, ← hh3]; exact hdom.2.2.1) (by rw [← hu3]; clear * - hL_le_s hlu_le; omega)
      rwa [hq_sub] at this
  have hM_sum : (2 * ((p - 1 : ℕ) : ℤ) + 1) + (2 * ((t - 3 : ℕ) : ℤ) + 0) + (2 * ((q - 1 : ℕ) : ℤ) + 0) - (s : ℤ) =
      3 * (nB : ℤ) + (c2 : ℤ) := by
    clear * - hp2 hq5 ht7 hs3 hsb3 hB3_eq hnB_eq hb1 hd_a hd_b hd_c hbc3; omega
  have hbox_cond :
      4 ≤ (c2 : ℤ) ∨
      ((c2 : ℤ) = 3 ∧ (((L1 : ℤ) = (h1 : ℤ) ∧ ((2 * ((p - 1 : ℕ) : ℤ) + 1) - (L1 : ℤ)) % 3 ≤ 1) ∨
        ((L1 : ℤ) + (L2 : ℤ) + (L3 : ℤ) + 1 ≤ (s : ℤ) ∧ (s : ℤ) + 1 ≤ (h1 : ℤ) + (h2 : ℤ) + (h3 : ℤ) ∧
        (((L1 : ℤ) + 1 ≤ (h1 : ℤ) ∧ (L2 : ℤ) + 1 ≤ (h2 : ℤ)) ∨
         ((L1 : ℤ) + 1 ≤ (h1 : ℤ) ∧ (L3 : ℤ) + 1 ≤ (h3 : ℤ)) ∨
         ((L2 : ℤ) + 1 ≤ (h2 : ℤ) ∧ (L3 : ℤ) + 1 ≤ (h3 : ℤ)))))) ∨
      ((c2 : ℤ) = 2 ∧ (((L1 : ℤ) = (h1 : ℤ) ∧ ((2 * ((p - 1 : ℕ) : ℤ) + 1) - (L1 : ℤ)) % 3 = 0) ∨
        ((L1 : ℤ) = (h1 : ℤ) ∧ ((2 * ((p - 1 : ℕ) : ℤ) + 1) - (L1 : ℤ)) % 3 = 1 ∧
          (L2 : ℤ) + 1 ≤ (h2 : ℤ) ∧ (L3 : ℤ) + 1 ≤ (h3 : ℤ) ∧
          (L1 : ℤ) + (L2 : ℤ) + (L3 : ℤ) + 1 ≤ (s : ℤ) ∧ (s : ℤ) + 1 ≤ (h1 : ℤ) + (h2 : ℤ) + (h3 : ℤ)) ∨
        ((L1 : ℤ) + 1 ≤ (h1 : ℤ) ∧ (L2 : ℤ) + 1 ≤ (h2 : ℤ) ∧ (L3 : ℤ) + 1 ≤ (h3 : ℤ) ∧
          (L1 : ℤ) + (L2 : ℤ) + (L3 : ℤ) + 2 ≤ (s : ℤ) ∧ (s : ℤ) + 1 ≤ (h1 : ℤ) + (h2 : ℤ) + (h3 : ℤ)) ∨
        (max (L1 : ℤ) ((s : ℤ) - (h2 : ℤ) - (h3 : ℤ)) + 2 ≤ min (h1 : ℤ) ((s : ℤ) - (L2 : ℤ) - (L3 : ℤ))) ∨
        (max (L2 : ℤ) ((s : ℤ) - (h1 : ℤ) - (h3 : ℤ)) + 2 ≤ min (h2 : ℤ) ((s : ℤ) - (L1 : ℤ) - (L3 : ℤ))) ∨
        (max (L3 : ℤ) ((s : ℤ) - (h1 : ℤ) - (h2 : ℤ)) + 2 ≤ min (h3 : ℤ) ((s : ℤ) - (L1 : ℤ) - (L2 : ℤ))))) ∨
      ((c2 : ℤ) = 1 ∧ (((L1 : ℤ) = (h1 : ℤ) ∧ ((2 * ((p - 1 : ℕ) : ℤ) + 1) - (L1 : ℤ)) % 3 = 0 ∧
          (L2 : ℤ) + 1 ≤ (h2 : ℤ) ∧ (L3 : ℤ) + 1 ≤ (h3 : ℤ) ∧
          (L1 : ℤ) + (L2 : ℤ) + (L3 : ℤ) + 1 ≤ (s : ℤ) ∧ (s : ℤ) + 1 ≤ (h1 : ℤ) + (h2 : ℤ) + (h3 : ℤ)) ∨
        ((L1 : ℤ) = (h1 : ℤ) ∧ ((2 * ((p - 1 : ℕ) : ℤ) + 1) - (L1 : ℤ)) % 3 = 1 ∧
          (L2 : ℤ) + 2 ≤ (h2 : ℤ) ∧ (L3 : ℤ) + 2 ≤ (h3 : ℤ) ∧
          (L1 : ℤ) + (L2 : ℤ) + (L3 : ℤ) + 2 ≤ (s : ℤ) ∧ (s : ℤ) + 2 ≤ (h1 : ℤ) + (h2 : ℤ) + (h3 : ℤ)) ∨
        ((L2 : ℤ) + 2 ≤ (h2 : ℤ) ∧ (L3 : ℤ) + 2 ≤ (h3 : ℤ) ∧
          max ((L1 : ℤ) + 1) ((s : ℤ) - (h2 : ℤ) - (h3 : ℤ) + 2) ≤ min (h1 : ℤ) ((s : ℤ) - (L2 : ℤ) - (L3 : ℤ) - 2)))) := by
    by_cases hc4 : 4 ≤ c2
    · exact Or.inl (by clear * - hc4; omega)
    · have hM18 : 3 * s + 18 ≤ d := by rcases hc2_or_M with h | h; exact absurd h hc4; exact h
      have h1_lb := binHi_mode1_lb1 (B3 := B3) (B1 := b1) (s := s) hp2 hs3 hB3_s hb1
      have h2_lb := binHi_mode1_lb2 (t := t) (B3 := B3) (B1 := b1) (s := s) (by clear * - ht7; omega) hs3 hB3_s hb1
      have h3_lb := binHi_mode1_lb3 (B3 := B3) (B1 := b1) (s := s) hq5 hs3 hB3_s hb1
      rw [← hh1] at h1_lb; rw [← hh2] at h2_lb; rw [← hh3] at h3_lb
      have hLub := binL_mode1_ub (t := t) hp2 hq5 (by clear * - ht7; omega) hB3_2 hb1
      rw [← hl1, ← hl2, ← hl3, ← hu1, ← hu2, ← hu3, ← hL1, ← hL2, ← hL3] at hLub
      have hL1u : L1 ≤ (if p = 2 then 0 else if p = 3 then 1 else ((p + 3 : ℤ) - 3 * (b1 : ℤ)).toNat / 5) := hLub.1
      have hL2u : L2 ≤ ((t - 1 : ℤ) - 3 * (b1 : ℤ)).toNat / 5 := hLub.2.1
      have hL3u : L3 ≤ ((q + 4 : ℤ) - 3 * (b1 : ℤ)).toNat / 5 := hLub.2.2
      have hB1_lb : 6 - c2 ≤ b1 := by clear * - hM18 hc2 hc4 hsb3 hb1 hd_b hd_c hbc3; omega
      have h_pqt_3b1 : p + q + t ≤ 2 * s + 3 * b1 + 2 * c2 + 3 := by
        clear * - hsb3 hb1 hd_a hd_b hd_c hbc3; omega
      have hp2_h1 : p = 2 → L1 = 0 ∧ h1 = 0 := by
        rintro rfl
        have hraw0 : binHiRaw ((2 - 1 : ℕ) : ℤ) 1 0 1 ((2 - 1 : ℕ) : ℤ) (B3 : ℤ) s ≤ 0 := by
          dsimp only [binHiRaw]; exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by norm_num))
        have hh10 : h1 = 0 := by rw [hh1]; dsimp only [binHi]; split_ifs <;> (clear * - hraw0; omega)
        exact ⟨by clear * - hL_le_h hh10; omega, hh10⟩
      have hp3_h1 : p = 3 → L1 = 1 ∧ h1 = 1 := by
        rintro rfl
        have hraw1 : binHiRaw ((3 - 1 : ℕ) : ℤ) 1 0 1 ((3 - 1 : ℕ) : ℤ) (B3 : ℤ) s ≤ 1 := by
          dsimp only [binHiRaw]
          exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
            (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by norm_num)))))
        have hh1_le : h1 ≤ 1 := by rw [hh1]; dsimp only [binHi]; split_ifs <;> (clear * - hraw1; omega)
        have hh1_ge : 1 ≤ h1 := by rw [if_pos rfl] at h1_lb; exact h1_lb
        have hl1_eq : l1 = 1 := by
          rw [hl1]; dsimp only [binLo]; rw [if_neg]
          dsimp only [binL, binR]; clear * - hB3_2 hb1; omega
        exact ⟨by clear * - hL_le_h hlu_le hl1_eq hh1_le; omega, by clear * - hh1_le hh1_ge; omega⟩
      have hc123 : c2 = 1 ∨ c2 = 2 ∨ c2 = 3 := by clear * - hc2 hc4; omega
      rcases hc123 with rfl | rfl | rfl
      · right; right; right; refine ⟨rfl, ?_⟩
        by_cases hp2' : p = 2
        · rcases hp2_h1 hp2' with ⟨hL10, hh10⟩
          subst hp2'
          rcases mode1_r1_c1_p2 hqt hq5 ht7 hs3 (by rwa [hd_a]) hB3_s (by clear * - hB1_lb; omega)
            (by clear * - hM18 hd_a; omega) (by clear * - h_pqt_3b1; omega)
            h2_lb h3_lb hL2u hL3u with ⟨ha, hb, hc, hd⟩
          exact Or.inl ⟨by clear * - hL10 hh10; omega, by clear * - hL10; omega, ha, hb,
            by clear * - hL10 hc; omega, by clear * - hh10 hd; omega⟩
        · by_cases hp3' : p = 3
          · rcases hp3_h1 hp3' with ⟨hL11, hh11⟩
            subst hp3'
            rcases mode1_r1_c1_p3 hqt hq5 ht7 hs3 (by rwa [hd_a]) hB3_s (by clear * - hB1_lb; omega)
              (by clear * - hM18 hd_a; omega) (by clear * - h_pqt_3b1; omega)
              h2_lb h3_lb hL2u hL3u with ⟨ha, hb, hc, hd⟩
            exact Or.inr (Or.inl ⟨by clear * - hL11 hh11; omega, by clear * - hL11; omega, ha, hb,
              by clear * - hL11 hc; omega, by clear * - hh11 hd; omega⟩)
          · have hp4 : 4 ≤ p := by clear * - hp2 hp2' hp3'; omega
            rw [if_neg hp3'] at h1_lb; rw [if_neg hp2', if_neg hp3'] at hL1u
            exact Or.inr (Or.inr (mode1_r1_c1_p4 hp4 hpq hqt hq5 ht7 hs3 (by rwa [hd_a]) hB3_s
              (by clear * - hB1_lb; omega) (by clear * - hM18 hd_a; omega) (by clear * - h_pqt_3b1; omega)
              h1_lb h2_lb h3_lb hL1u hL2u hL3u))
      · right; right; left; refine ⟨rfl, ?_⟩
        by_cases hp2' : p = 2
        · rcases hp2_h1 hp2' with ⟨hL10, hh10⟩
          exact Or.inl ⟨by clear * - hL10 hh10; omega, by subst hp2'; clear * - hL10; omega⟩
        · by_cases hp3' : p = 3
          · rcases hp3_h1 hp3' with ⟨hL11, hh11⟩
            subst hp3'
            rcases mode1_r1_c2_p3 hqt hq5 ht7 hs3 (by rwa [hd_a]) hB3_s (by clear * - hB1_lb; omega)
              (by clear * - hM18 hd_a; omega) (by clear * - h_pqt_3b1; omega)
              h2_lb h3_lb hL2u hL3u with ⟨ha, hb, hc, hd⟩
            exact Or.inr (Or.inl ⟨by clear * - hL11 hh11; omega, by clear * - hL11; omega, ha, hb,
              by clear * - hL11 hc; omega, by clear * - hh11 hd; omega⟩)
          · have hp4 : 4 ≤ p := by clear * - hp2 hp2' hp3'; omega
            rw [if_neg hp3'] at h1_lb; rw [if_neg hp2', if_neg hp3'] at hL1u
            exact Or.inr (Or.inr (Or.inl ((mode1_r1_c23_p4 hp4 hpq hqt hq5 ht7 hs3 (by rwa [hd_a]) (Or.inl rfl)
              hB3_s (by clear * - hB1_lb; omega) (by clear * - hM18 hd_a; omega) (by clear * - h_pqt_3b1; omega)
              h1_lb h2_lb h3_lb hL1u hL2u hL3u).1 rfl)))
      · right; left; refine ⟨rfl, ?_⟩
        by_cases hp2' : p = 2
        · rcases hp2_h1 hp2' with ⟨hL10, hh10⟩; left; exact ⟨by clear * - hL10 hh10; omega, by subst hp2'; clear * - hL10; omega⟩
        · by_cases hp3' : p = 3
          · rcases hp3_h1 hp3' with ⟨hL11, hh11⟩; left; exact ⟨by clear * - hL11 hh11; omega, by subst hp3'; clear * - hL11; omega⟩
          · have hp4 : 4 ≤ p := by clear * - hp2 hp2' hp3'; omega
            rw [if_neg hp3'] at h1_lb; rw [if_neg hp2', if_neg hp3'] at hL1u
            rcases (mode1_r1_c23_p4 hp4 hpq hqt hq5 ht7 hs3 (by rwa [hd_a]) (Or.inr rfl)
              hB3_s (by clear * - hB1_lb; omega) (by clear * - hM18 hd_a; omega) (by clear * - h_pqt_3b1; omega)
              h1_lb h2_lb h3_lb hL1u hL2u hL3u).2 rfl with ⟨ha, hb, hc, hd⟩
            exact Or.inr ⟨ha, hb, Or.inr (Or.inr ⟨hc, hd⟩)⟩
  rcases r1_mod3_box_exists (L1 := (L1 : ℤ)) (H1 := (h1 : ℤ)) (L2 := (L2 : ℤ)) (H2 := (h2 : ℤ))
      (L3 := (L3 : ℤ)) (H3 := (h3 : ℤ)) (s := (s : ℤ))
      (M1 := 2 * ((p - 1 : ℕ) : ℤ) + 1) (M2 := 2 * ((t - 3 : ℕ) : ℤ) + 0) (M3 := 2 * ((q - 1 : ℕ) : ℤ) + 0)
      (C2 := (c2 : ℤ)) (by clear * - hc2; omega) (by clear * - hL_le_h; omega) (by clear * - hL_le_h; omega)
      (by clear * - hL_le_h; omega) (by clear * - hL_le_s; omega) (by clear * - hdom; omega)
      (by clear * - hM_sum; omega) hbox_cond with ⟨q1z, q2z, q3z, h1l, h1r, h2l, h2r, h3l, h3r, hqs, hmod⟩
  obtain ⟨q1, hq1⟩ : ∃ n : ℕ, (n : ℤ) = q1z := ⟨q1z.toNat, by clear * - h1l; omega⟩
  obtain ⟨q2, hq2⟩ : ∃ n : ℕ, (n : ℤ) = q2z := ⟨q2z.toNat, by clear * - h2l; omega⟩
  obtain ⟨q3, hq3'⟩ : ∃ n : ℕ, (n : ℤ) = q3z := ⟨q3z.toNat, by clear * - h3l; omega⟩
  subst hq1; subst hq2; subst hq3'
  have hR1_eq := binR_ge_uHi_eq_R1 (N := ((p - 1 : ℕ) : ℤ)) (A := 1) (E := 0) (mx := ((p - 1 : ℕ) : ℤ))
    (B1 := (b1 : ℤ)) (s := q1) (by clear * - hb1; omega) (by clear * - hp2; omega) (Or.inl ⟨rfl, rfl, rfl⟩)
    (by omega) (by rw [← hu1]; clear * - h1l hlu_le; omega)
  have hR2_eq := binR_ge_uHi_eq_R1 (N := ((t - 3 : ℕ) : ℤ)) (A := 0) (E := 0) (mx := ((t - 3 : ℕ) : ℤ))
    (B1 := (b1 : ℤ)) (s := q2) (by clear * - hb1; omega) (by clear * - ht7; omega) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    (by omega) (by rw [← hu2]; clear * - h2l hlu_le; omega)
  have hR3_eq := binR_ge_uHi_eq_R1 (N := ((q - 1 : ℕ) : ℤ)) (A := 0) (E := 1) (mx := ((q - 1 : ℕ) : ℤ) - 1)
    (B1 := (b1 : ℤ)) (s := q3) (by clear * - hb1; omega) (by clear * - hq5; omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    (by clear * - hq5; omega) (by rw [← hu3]; clear * - h3l hlu_le; omega)
  rw [show ((q - 1 : ℕ) : ℤ) - 1 = ((q - 2 : ℕ) : ℤ) by clear * - hq5; omega] at hR3_eq
  rw [← hnB_eq]
  refine ⟨q1, q2, q3, by clear * - h1l hlu_le; omega, by clear * - h1r; omega,
    by clear * - h2l hlu_le; omega, by clear * - h2r; omega,
    by clear * - h3l hlu_le; omega, by clear * - h3r; omega, by clear * - hqs; omega, ?_⟩
  rw [hR1_eq, hR2_eq, hR3_eq]
  clear * - hM_sum hqs hmod; omega

/-- Main Mode 1 realization for `s ≥ 3`, `6 ≤ s ∨ 31 ≤ d`, `4 ≤ c2 ∨ 3 * s + 18 ≤ d`,
    and `(p, q) ∉ {(2,3),(2,4),(3,3),(3,4),(4,4)}`. -/
private lemma realizable_h1_s_ge3_mode1 {d p q t s b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hnot_sm : ¬ ((p = 2 ∧ q = 3) ∨ (p = 2 ∧ q = 4) ∨ (p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 4)))
    (hs3 : 3 ≤ s) (hbig : 6 ≤ s ∨ 31 ≤ d) (hc2_or_M : 4 ≤ c2 ∨ 3 * s + 18 ≤ d)
    (hsb3 : s < b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hsc3 : s < c3) (hc2 : 1 ≤ c2)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = 2 * s + b1 + 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hq5 : 5 ≤ q := by clear * - hp2 hpq hq3 hnot_sm; omega
  have ht7 : 7 ≤ t := by clear * - hpq hqt hs3 hbig hsb3 hb2 hb1 hd_a hd_b; omega
  have hdom := mode1_dom hp2 hq5 ht7 hs3 hc2_or_M hsb3 hb1 hsc3 hd_a hd_c
  rcases mode1_fl_exists hp2 hpq hqt hq5 ht7 hs3 hbig hsb3 hb2 hb1 hsc3 hd_a hd_b hd_c hbc3 hdom with
    ⟨p1, p2, p3, hp1l, hp1r, hp2l, hp2r, hp3l, hp3r, hp_sum, hFL⟩
  have hFR_ex : ∃ q1 q2 q3 : ℕ,
      binLo ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) ≤ q1 ∧
      q1 ≤ binHi ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) s ∧
      binLo ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) ≤ q2 ∧
      q2 ≤ binHi ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) s ∧
      binLo ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) ≤ q3 ∧
      q3 ≤ binHi ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) s ∧
      q1 + q2 + q3 = s ∧
      (((b3 - 2) + b2 + b1 : ℕ) : ℤ) ≤
        binR ((p - 1 : ℕ) : ℤ) 1 0 ((p - 1 : ℕ) : ℤ) (b1 : ℤ) (q1 : ℤ) +
        binR ((t - 3 : ℕ) : ℤ) 0 0 ((t - 3 : ℕ) : ℤ) (b1 : ℤ) (q2 : ℤ) +
        binR ((q - 1 : ℕ) : ℤ) 0 1 ((q - 2 : ℕ) : ℤ) (b1 : ℤ) (q3 : ℤ) := by
    by_cases hs_lt_L : s <
        max (binLo ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ)) (uHi ((p - 1 : ℕ) : ℤ) 1 0 (b1 : ℤ)) +
        max (binLo ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ)) (uHi ((t - 3 : ℕ) : ℤ) 0 0 (b1 : ℤ)) +
        max (binLo ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ)) (uHi ((q - 1 : ℕ) : ℤ) 0 1 (b1 : ℤ))
    · exact mode1_fr_r3 hp2 hq5 ht7 hs3 hsb3 hb2 hb1 hd_a hd_b hdom hs_lt_L
    · exact mode1_fr_r1 hp2 hpq hqt hq5 ht7 hs3 hbig hc2_or_M hsb3 hb2 hb1 hsc3 hc2 hd_a hd_b hd_c hbc3 hdom (by omega)
  rcases hFR_ex with ⟨q1, q2, q3, hq1l, hq1r, hq2l, hq2r, hq3l, hq3r, hq_sum, hFR⟩
  have hvalid : ∀ u1 u2 u3 : ℕ,
      binLo ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) ≤ u1 →
      u1 ≤ binHi ((p - 1 : ℕ) : ℤ) 1 0 1 ((p - 1 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) s →
      binLo ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) ≤ u2 →
      u2 ≤ binHi ((t - 3 : ℕ) : ℤ) 0 0 0 ((t - 3 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) s →
      binLo ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) ≤ u3 →
      u3 ≤ binHi ((q - 1 : ℕ) : ℤ) 0 1 0 ((q - 2 : ℕ) : ℤ) ((b3 - 2 : ℕ) : ℤ) (b1 : ℤ) s →
      binL ((p - 1 : ℕ) : ℤ) 1 0 1 ((b3 - 2 : ℕ) : ℤ) (u1 : ℤ) ≤ binR ((p - 1 : ℕ) : ℤ) 1 0 ((p - 1 : ℕ) : ℤ) (b1 : ℤ) (u1 : ℤ) ∧
      binL ((t - 3 : ℕ) : ℤ) 0 0 0 ((b3 - 2 : ℕ) : ℤ) (u2 : ℤ) ≤ binR ((t - 3 : ℕ) : ℤ) 0 0 ((t - 3 : ℕ) : ℤ) (b1 : ℤ) (u2 : ℤ) ∧
      binL ((q - 1 : ℕ) : ℤ) 0 1 0 ((b3 - 2 : ℕ) : ℤ) (u3 : ℤ) ≤ binR ((q - 1 : ℕ) : ℤ) 0 1 ((q - 2 : ℕ) : ℤ) (b1 : ℤ) (u3 : ℤ) := by
    intro u1 u2 u3 h1l h1r h2l h2r h3l h3r
    refine ⟨bin_valid_of_lo_hi (by omega) (by omega) (by omega) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (by omega) h1l h1r,
      bin_valid_of_lo_hi (by omega) (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) (by omega) h2l h2r,
      ?_⟩
    have hv3 := bin_valid_of_lo_hi (N := ((q - 1 : ℕ) : ℤ)) (A := 0) (E := 1) (mn := 0)
      (mx := ((q - 1 : ℕ) : ℤ) - 1) (B3 := ((b3 - 2 : ℕ) : ℤ)) (B1 := (b1 : ℤ)) (smax := s) (u := u3)
      (by omega) (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) (by omega)
      (by rwa [show ((q - 1 : ℕ) : ℤ) - 1 = ((q - 2 : ℕ) : ℤ) by omega])
      (by rwa [show ((q - 1 : ℕ) : ℤ) - 1 = ((q - 2 : ℕ) : ℤ) by omega])
    rwa [show ((q - 1 : ℕ) : ℤ) - 1 = ((q - 2 : ℕ) : ℤ) by omega] at hv3
  have hpv := hvalid p1 p2 p3 hp1l hp1r hp2l hp2r hp3l hp3r
  have hqv := hvalid q1 q2 q3 hq1l hq1r hq2l hq2r hq3l hq3r
  rcases exists_3bin_ivt (N1 := ((p - 1 : ℕ) : ℤ)) (A1 := 1) (E1 := 0) (m1 := 1) (M1 := ((p - 1 : ℕ) : ℤ))
      (N2 := ((t - 3 : ℕ) : ℤ)) (A2 := 0) (E2 := 0) (m2 := 0) (M2 := ((t - 3 : ℕ) : ℤ))
      (N3 := ((q - 1 : ℕ) : ℤ)) (A3 := 0) (E3 := 1) (m3 := 0) (M3 := ((q - 2 : ℕ) : ℤ))
      (B3 := ((b3 - 2 : ℕ) : ℤ)) (B1 := (b1 : ℤ)) (nB := (((b3 - 2) + b2 + b1 : ℕ) : ℤ))
      (s := s) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      ((p1 - q1 : ℤ).natAbs + (p2 - q2 : ℤ).natAbs + (p3 - q3 : ℤ).natAbs)
      p1 p2 p3 q1 q2 q3 hp_sum hq_sum (le_refl _)
      hpv.1 hpv.2.1 hpv.2.2 hqv.1 hqv.2.1 hqv.2.2 hFL hFR with
    ⟨s1, s2, s3, hs_sum, hs1v, hs2v, hs3v, hFLs, hFRs⟩
  have hcp : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  have hct : ((t - 3 : ℕ) : ℤ) = (t : ℤ) - 3 := by omega
  have hcq : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have hcq2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
  have har : 3 ≤ t ∧ 2 ≤ q ∧ p + t + q + s = d ∧
      (p - 1) + (t - 3) + (q - 1) = ((b3 - 2) + b2 + b1) + ((c3 - 2) + c2) ∧
      2 * (s : ℤ) = ((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ) + ((c3 - 2 : ℕ) : ℤ) + 2 ∧
      2 * ((((b3 - 2 : ℕ) + b2 + b1 : ℕ) : ℤ) - (((c3 - 2 : ℕ) + c2 : ℕ) : ℤ)) =
        ((c3 - 2 : ℕ) : ℤ) - (((b3 - 2 : ℕ) : ℤ) - (b1 : ℤ)) := by
    clear * - hp2 hq5 ht7 hs3 hsb3 hb2 hb1 hsc3 hd_a hd_b hd_c hbc3; omega
  rcases chain3_of_3bin_bounds_b2_ge2 (d := d) (f1 := p) (f2 := t) (f3 := q) (s := s)
      (B3 := b3 - 2) (B2 := b2) (B1 := b1) (C3 := c3 - 2) (C2 := c2)
      (s1 := s1) (s2 := s2) (s3 := s3) (del1 := 1) (del2 := 0) (del3 := -1)
      (Or.inl rfl) (Or.inr rfl) (by norm_num) hp2 har.1 har.2.1 hb2
      har.2.2.1 hs_sum har.2.2.2.1
      (by simpa using har.2.2.2.2.1) (by simpa using har.2.2.2.2.2)
      (by simpa [hcp] using hs1v) (by simpa [hct] using hs2v) (by simpa [hcq, hcq2] using hs3v)
      (by simpa [hcp, hct, hcq] using hFLs) (by simpa [hcp, hct, hcq, hcq2] using hFRs) with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hx]; exact congrArg (p ::ₘ ·) (Multiset.cons_swap t q _)
  · rw [hy, show b3 - 2 + 2 = b3 by omega]
  · rw [hz, show c3 - 2 + 2 = c3 by omega]

/-- Complete `s ≥ 3, b2 ≥ 2` solver. -/
private lemma realizable_h1_s_ge3_b2_ge2 {d p q t s b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hq3 : 3 ≤ q)
    (hs3 : 3 ≤ s)
    (hsb3 : s < b3) (hb2 : 2 ≤ b2) (hb1 : 1 ≤ b1) (hsc3 : s < c3) (hc2 : 1 ≤ c2)
    (hd_a : p + q + t + s = d) (hd_b : 3 * b3 + 2 * b2 + b1 = d) (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = 2 * s + b1 + 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hsm_d : s ≤ 5 ∧ d ≤ 30
  · exact realizable_h1_s345_small_d hp2 hpq hqt hq3 hs3 hsm_d.1 hsm_d.2 hsb3 hb2 hb1 hsc3 hc2 hd_a hd_b hd_c hbc3
  have hbig : 6 ≤ s ∨ 31 ≤ d := by omega
  by_cases hsm_pq : (p = 2 ∧ q = 3) ∨ (p = 2 ∧ q = 4) ∨ (p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 4)
  · exact realizable_h1_s_ge3_small_pq hsm_pq hqt hs3 hsb3 hb2 hb1 hsc3 hc2 hd_a hd_b hd_c hbc3
  by_cases hsm_M : c2 ≤ 3 ∧ d ≤ 3 * s + 17
  · exact realizable_h1_s_ge3_smallM hp2 hpq hqt hq3 hsm_pq hs3 hbig hsb3 hb2 hb1 hsc3 hc2 hsm_M.1 hsm_M.2 hd_a hd_b hd_c hbc3
  exact realizable_h1_s_ge3_mode1 hp2 hpq hqt hq3 hsm_pq hs3 hbig (by omega) hsb3 hb2 hb1 hsc3 hc2 hd_a hd_b hd_c hbc3

-- =====================================================================
-- Top-Level Unpacking & Proof of H1.R1.H3.R1.H2 (`s < min(b3, c3) ∧ 2 ≤ b2`)
-- =====================================================================

private lemma multiset_card_sum_123_h2 {m : Multiset ℕ}
    (hpos : ∀ x ∈ m, 0 < x) (hle3 : ∀ x ∈ m, x ≤ 3) :
    m.card = m.count 3 + m.count 2 + m.count 1 ∧
    m.sum = 3 * m.count 3 + 2 * m.count 2 + m.count 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha_pos : 0 < a := hpos a (Multiset.mem_cons_self a s)
    have ha_le3 : a ≤ 3 := hle3 a (Multiset.mem_cons_self a s)
    have hih := ih (fun x hx => hpos x (Multiset.mem_cons_of_mem hx))
      (fun x hx => hle3 x (Multiset.mem_cons_of_mem hx))
    have ha123 : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases ha123 with rfl | rfl | rfl <;> (simp; omega)

private lemma unpack_r3_a_h2 {d : ℕ} {a : Multiset ℕ}
    (ha : Branch d a) (ha4 : 4 ≤ a.card)
    (hr3 : (a.filter (2 ≤ ·)).card = 3) (ha2 : a.count 2 ≤ 1) :
    ∃ p q t : ℕ, 2 ≤ p ∧ p ≤ q ∧ q ≤ t ∧ 3 ≤ q ∧ 1 ≤ a.count 1 ∧
      a.card = a.count 1 + 3 ∧
      a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate (a.count 1) 1 ∧
      p + q + t + a.count 1 = d := by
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
  exact ⟨p, q, t, hp2, hpq, hqt, hq3, hs1, hcard, ha_eq, hsum⟩

private lemma unpack_b3c3_h2 {d s : ℕ} {b c : Multiset ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (h1b : 1 ∈ b) (h1nc : 1 ∉ c)
    (hb3 : ∀ x ∈ b, x ≤ 3) (hc3 : ∀ y ∈ c, y ≤ 3)
    (hsum_card : (s + 3) + b.card + c.card = d + 2) :
    1 ≤ b.count 1 ∧ 1 ≤ c.count 3 ∧ 1 ≤ c.count 2 ∧
    b = Multiset.replicate (b.count 3) 3 + Multiset.replicate (b.count 2) 2 + Multiset.replicate (b.count 1) 1 ∧
    c = Multiset.replicate (c.count 3) 3 + Multiset.replicate (c.count 2) 2 ∧
    3 * b.count 3 + 2 * b.count 2 + b.count 1 = d ∧
    3 * c.count 3 + 2 * c.count 2 = d ∧
    b.count 3 + c.count 3 = 2 * s + b.count 1 + 2 := by
  have hb1 : 1 ≤ b.count 1 := Multiset.count_pos.mpr h1b
  have hcs_b := multiset_card_sum_123_h2 hb.1 hb3
  have hcs_c := multiset_card_sum_123_h2 hc.1 hc3
  rw [hb.2.1] at hcs_b; rw [hc.2.1] at hcs_c
  have hc1_0 : c.count 1 = 0 := Multiset.count_eq_zero.mpr h1nc
  have hc3_pos : 1 ≤ c.count 3 := by
    by_contra h0
    have hdvd : 2 ∣ c.gcd := Multiset.dvd_gcd.mpr fun y hy => by
      have hpos := hc.1 y hy; have hle := hc3 y hy
      have hne1 : y ≠ 1 := fun h => h1nc (h ▸ hy)
      have hne3 : y ≠ 3 := fun h => by
        have := Multiset.count_pos.mpr (h ▸ hy); omega
      have hy2 : y = 2 := by omega
      rw [hy2]
    rw [hc.2.2.2] at hdvd; omega
  have hc2_pos : 1 ≤ c.count 2 := by
    by_contra h0
    have hdvd : 3 ∣ c.gcd := Multiset.dvd_gcd.mpr fun y hy => by
      have hpos := hc.1 y hy; have hle := hc3 y hy
      have hne1 : y ≠ 1 := fun h => h1nc (h ▸ hy)
      have hne2 : y ≠ 2 := fun h => by
        have := Multiset.count_pos.mpr (h ▸ hy); omega
      have hy3 : y = 3 := by omega
      rw [hy3]
    rw [hc.2.2.2] at hdvd; omega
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
  exact ⟨hb1, hc3_pos, hc2_pos, hb_eq, hc_eq, by omega, by omega, by omega⟩

private theorem solution_impl : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro d _hd10 a b c ha hb hc ha4 _hab _hac hsum _hb6 _hc6 hr3 _hrb2 _hrc2 ha2 hone hb3 hc3 hlt hb2 _hal _hbl _hcl _hlcm
  rcases unpack_r3_a_h2 ha ha4 hr3 ha2 with ⟨p, q, t, hp2, hpq_le, hqt_le, hq3, hs1, ha_card, ha_eq, hd_a⟩
  have hsum_card : (a.count 1 + 3) + b.card + c.card = d + 2 := by rw [← ha_card]; exact hsum
  rcases unpack_b3c3_h2 hb hc hone.1 hone.2 hb3 hc3 hsum_card with
    ⟨hb1, _hc3_pos, hc2_pos, hb_eq, hc_eq, hd_b, hd_c, hbc3⟩
  rw [ha_eq, hb_eq, hc_eq]
  by_cases hs_1 : a.count 1 = 1
  · rw [hs_1] at hd_a hlt hbc3 ⊢
    exact realizable_h1_s1_b2_ge2 hp2 hpq_le hqt_le hq3 (by omega) hb2 hb1 (by omega) hc2_pos hd_a hd_b hd_c (by omega)
  · by_cases hs_2 : a.count 1 = 2
    · rw [hs_2] at hd_a hlt hbc3 ⊢
      exact realizable_h1_s2_b2_ge2 hp2 hpq_le hqt_le hq3 (by omega) hb2 hb1 (by omega) hc2_pos hd_a hd_b hd_c (by omega)
    · exact realizable_h1_s_ge3_b2_ge2 hp2 hpq_le hqt_le hq3 (by omega) hlt.1 hb2 hb1 hlt.2 hc2_pos hd_a hd_b hd_c hbc3

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2.solution_impl
