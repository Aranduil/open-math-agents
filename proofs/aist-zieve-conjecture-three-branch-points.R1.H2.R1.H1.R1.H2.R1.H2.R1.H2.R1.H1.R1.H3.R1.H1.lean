import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

-- Proof of H1.R1.H3.R1.H1 (bounded-3 c3 <= s branch) for genus-0 r(a) = 3 one-sided-leaf covers
-- Credit: @pokemonlover1234
--
-- Proves the c.count 3 <= a.count 1 branch of the bounded-3 residual (b <= 3, c <= 3,
-- 1 in b, 1 notin c, a.count 2 <= 1, r(a) = 3, h = 0).
-- 1. Peels c.count 3 copies of (3, 3, 1) via lift_opA_from_c_pure2 into a pure-2 black side
-- c' = 2^(d'/2), handling the two d' = 12 base exceptions directly at d = 13.
-- 2. Closes p + q <= sp + b1 + e + 2 via the HasSep2Z pure-lift subdivision/split engine.
-- 3. Closes p + q >= sp + b1 + e + 3 via the r = 0 HasC2Theta forward-growth engine
-- (Mode A direct attachment, p = 2 closed-form split, and p >= 3 greedy placement).

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1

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

/-- Forget tracked buckets on `HasC2List` to obtain realizability for `c = replicate (d / 2) 2`. -/
private lemma HasC2List.toRealizable {d p q s : ℕ} {bC bP bQ : List ℕ} {b c : Multiset ℕ}
    (hb : ((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ) = b)
    (hc : Multiset.replicate (d / 2) 2 = c)
    (h : HasC2List d p q s bC bP bQ) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, _, _, _, _, hxyz, htr, hfx, hfy, hfz, _⟩
  exact ⟨x, y, z, hfx, by rw [hfy, hb], by rw [hfz, hc], hxyz, htr⟩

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

private lemma HasC2Leaves.toRealizable {d p q s r : ℕ} {bC bP bQ : List ℕ} {b c : Multiset ℕ}
    (hb : ((bC ++ bP ++ bQ : List ℕ) : Multiset ℕ) = b)
    (hc : Multiset.replicate ((d - r) / 2) 2 + Multiset.replicate r 1 = c)
    (h : HasC2Leaves d p q s r bC bP bQ) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, _, _, _, _, hxyz, htr, hfx, hfy, hfz, _⟩
  exact ⟨x, y, z, hfx, by rw [hfy, hb], by rw [hfz, hc], hxyz, htr⟩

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

private def HasFaceB1 (d q p s : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = q ::ₘ p ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = 1 ∧ oL x (y u) = p

private lemma HasFaceB1.toRealizable {d q p s : ℕ} {b c : Multiset ℕ}
    (h : HasFaceB1 d q p s b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩; exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩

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

/-- A genus-0 map on `Fin d` with arbitrary face profile `a` and a tracked `(f0, w0)` corner. -/
private def HasFaceAtGen (d f₀ w₀ : ℕ) (a b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w₀ ∧ oL x (y u) = f₀

private lemma HasFaceAtGen.toRealizable {d f₀ w₀ : ℕ} {a b c : Multiset ℕ}
    (h : HasFaceAtGen d f₀ w₀ a b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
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

/-- Swap `b ↔ c` on `HasFaceAtGen` when forgetting the corner (to realizability). -/
private lemma hasFaceAtGen_to_realizable_swap {d f₀ w₀ : ℕ} {a b c : Multiset ℕ}
    (h : HasFaceAtGen d f₀ w₀ a b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = c ∧ fullCycleType z = b ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, _, _⟩
  exact (hasFaceAtGen_of_black_corner x y z u hxyz htr hfx hfy hfz rfl rfl).toRealizable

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

-- Write your proof section here (keep 'end <namespace>' at the bottom).



-- Write your proof section here (keep 'end <namespace>' at the bottom).

/-! ### Section 3 Core: Disjoint `(2, 2)` Matching, `lift_opA` Iteration, `lift_subdivide_2cycle`, `lift_31_split`, `lift_33_s1_split`, and Base Maps -/

/-- Any transitive triple `(x, y, z)` on `Fin d` where `y` is all `2`-cycles (`∀ v, oL y v = 2`)
    admits a matching of ALL `2`-cycles of `z` (inside any proper `z`-invariant subset `S` of `2`-cycles)
    to pairwise distinct `y`-cycles. -/
private lemma exists_disjoint_22_matching_aux {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hy2 : ∀ v : Fin d, oL y v = 2) :
    ∀ (n : ℕ) (S : Finset (Fin d)), S.card = 2 * n →
      S ≠ Finset.univ →
      (∀ v ∈ S, oL z v = 2 ∧ z v ∈ S) →
      ∃ L : List (Fin d), L.length = n ∧
        (∀ u ∈ L, u ∈ S) ∧
        L.Pairwise (fun a b => ¬ y.SameCycle a b ∧ ¬ z.SameCycle a b) := by
  intro n
  induction n with
  | zero =>
    intro S _ _ _
    exact ⟨[], rfl, by simp, List.Pairwise.nil⟩
  | succ k ih =>
    intro S hcard hne hS
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hcomp_ne : ∃ w : Fin d, w ∉ S := by
      by_contra hall; push Not at hall
      exact hne (Finset.eq_univ_iff_forall.mpr hall)
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    -- Since `S` is nonempty, proper, and `z`-invariant, `S` cannot be `y`-invariant!
    have hex_bdry : ∃ a ∈ S, y a ∉ S := by
      by_contra hclosed; push Not at hclosed
      rcases hS_ne with ⟨u0, hu0⟩
      rcases hcomp_ne with ⟨w0, hw0⟩
      rcases htr_yz u0 w0 with ⟨g, hg, hguw⟩
      have hstab : ∀ f ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))), ∀ v ∈ S, f v ∈ S := by
        intro f hf
        induction hf using Subgroup.closure_induction with
        | mem s hs =>
          rcases hs with rfl | rfl
          · exact hclosed
          · exact fun v hv => (hS v hv).2
        | one => exact fun v hv => hv
        | mul f1 f2 _ _ ih1 ih2 => exact fun v hv => ih1 _ (ih2 v hv)
        | inv f _ ihf =>
          intro v hv
          have hmaps : ∀ t ∈ S, f t ∈ S := ihf
          have hsub : S.image f ⊆ S := fun t ht => by
            rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩; exact hmaps s hs
          have heq : S.image f = S := Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_image_of_injective S f.injective])
          have hv' : v ∈ S.image f := by rw [heq]; exact hv
          rcases Finset.mem_image.mp hv' with ⟨s, hs, hfs⟩
          rw [← hfs, perm_inv_apply]; exact hs
      exact hw0 (hguw ▸ hstab g hg u0 hu0)
    rcases hex_bdry with ⟨a, haS, hya_not⟩
    have hza_mem : z a ∈ S := (hS a haS).2
    have ⟨hzza, hza_ne⟩ := perm_apply_apply_of_oL_two (hS a haS).1
    set S' := (S.erase a).erase (z a)
    have hS'_sub : S' ⊆ S := fun v hv => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)
    have hS'_card : S'.card = 2 * k := by
      have h1 : z a ∈ S.erase a := Finset.mem_erase.mpr ⟨hza_ne, hza_mem⟩
      rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem haS]; omega
    have hS'_ne_univ : S' ≠ Finset.univ := by
      intro hu; apply hne
      exact Finset.eq_univ_iff_forall.mpr fun v => hS'_sub (hu ▸ Finset.mem_univ v)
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
      · exact haS
      · exact hS'_sub (hL'_mem u hmem)
    · refine List.pairwise_cons.mpr ⟨?_, hL'_pw⟩
      intro v hv
      have hvS' := hL'_mem v hv
      have hvS := hS'_sub hvS'
      have hv_ne_za : v ≠ z a := (Finset.mem_erase.mp hvS').1
      have hv_ne_a : v ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hvS')).1
      constructor
      · intro hsc
        rcases sameCycle_eq_or_apply_of_oL_two (hy2 a) hsc with rfl | rfl
        · exact hv_ne_a rfl
        · exact hya_not hvS
      · intro hsc
        rcases sameCycle_eq_or_apply_of_oL_two (hS a haS).1 hsc with rfl | rfl
        · exact hv_ne_a rfl
        · exact hv_ne_za rfl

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

/-- Complete `c3 ≤ s` reduction: lifts ANY realization with pure `2`-cycles in `c'` (`b' = (3^b3', 2^(b2 + k), 1^b1)`,
    `c' = 2^(c2 + k)`) by `k` disjoint `lift_opA` steps into `(3^(b3'+k), 2^b2, 1^b1)` and `(3^k, 2^c2)`! -/
private lemma lift_opA_from_c_pure2 {d' k b3' b2 b1 c2 : ℕ} {a : Multiset ℕ}
    (hb1 : 1 ≤ b1)
    (hreal : ∃ x y z : Perm (Fin d'),
      fullCycleType x = a ∧
      fullCycleType y = Multiset.replicate b3' 3 + Multiset.replicate (b2 + k) 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate (c2 + k) 2 ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin (d' + k)),
      fullCycleType x = a + Multiset.replicate k 1 ∧
      fullCycleType y = Multiset.replicate (b3' + k) 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate k 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases hreal with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  -- Swap `y` and `z` into `(x⁻¹, z⁻¹, y⁻¹)` so `z⁻¹` (pure 2s!) plays the role of `y` in `exists_disjoint_22_matching_aux`!
  have hxyz_s : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr_s : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d'))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d'))) := by
      rw [Subgroup.closure_le]; intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({g⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d')))))
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x⁻¹, z⁻¹, g⁻¹} : Set (Perm (Fin d')))))
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x⁻¹, g⁻¹, y⁻¹} : Set (Perm (Fin d')))))
    intro i j; rcases htr i j with ⟨g, hg, hgi⟩; exact ⟨g, hsub hg, hgi⟩
  have hz2 : ∀ v : Fin d', oL z⁻¹ v = 2 := by
    intro v; rw [oL_inv]
    have hm : oL z v ∈ fullCycleType z := oL_mem_fullCycleType z v
    rw [hfz] at hm; exact (Multiset.mem_replicate.mp hm).2
  set S : Finset (Fin d') := Finset.univ.filter (fun v => oL y⁻¹ v = 2)
  have hS_inv : ∀ v ∈ S, oL y⁻¹ v = 2 ∧ y⁻¹ v ∈ S := by
    intro v hv
    have hv2 : oL y⁻¹ v = 2 := (Finset.mem_filter.mp hv).2
    refine ⟨hv2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [← oL_of_sameCycle (⟨1, by rw [zpow_one]⟩ : y⁻¹.SameCycle v (y⁻¹ v))]; exact hv2
  have hS_ne_univ : S ≠ Finset.univ := by
    have h1_in : 1 ∈ fullCycleType y⁻¹ := by
      rw [fullCycleType_inv, hfy]
      exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    rcases exists_mem_oL_of_mem_fullCycleType h1_in with ⟨w, hw⟩
    intro hu
    have hwS : w ∈ S := by rw [hu]; exact Finset.mem_univ w
    have := (Finset.mem_filter.mp hwS).2; omega
  have hS_card : S.card = 2 * (b2 + k) := by
    have hc := (mul_count_fullCycleType y⁻¹ 2).symm
    rw [fullCycleType_inv, hfy] at hc
    have hcnt : (Multiset.replicate b3' 3 + Multiset.replicate (b2 + k) 2 + Multiset.replicate b1 1).count 2 = b2 + k := by
      simp [Multiset.count_replicate]
    rw [hcnt] at hc; exact hc
  rcases exists_disjoint_22_matching_aux hxyz_s htr_s hz2 (b2 + k) S hS_card hS_ne_univ hS_inv with
    ⟨L, hL_len, hL_mem, hL_pw⟩
  set L0 := L.take k
  have hL0_len : L0.length = k := by simp only [L0, List.length_take]; omega
  have hL0_22 : ∀ u ∈ L0, oL y u = 2 ∧ oL z u = 2 := by
    intro u hu
    have huL : u ∈ L := List.mem_of_mem_take hu
    have huS := hL_mem u huL
    have hyu : oL y u = 2 := by rw [← oL_inv]; exact (Finset.mem_filter.mp huS).2
    have hzu : oL z u = 2 := by rw [← oL_inv]; exact hz2 u
    exact ⟨hyu, hzu⟩
  have hL0_pw : L0.Pairwise (fun u v => ¬ y.SameCycle u v ∧ ¬ z.SameCycle u v) := by
    have h1 : L0.Pairwise (fun u v => ¬ z⁻¹.SameCycle u v ∧ ¬ y⁻¹.SameCycle u v) := hL_pw.take
    exact h1.imp fun {u v} h =>
      ⟨fun hc => h.2 ((sameCycle_inv_iff y u v).mpr hc),
       fun hc => h.1 ((sameCycle_inv_iff z u v).mpr hc)⟩
  have hfy_rep : fullCycleType y = Multiset.replicate k 2 +
      (Multiset.replicate b3' 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1) := by
    rw [hfy, show b2 + k = k + b2 by omega, Multiset.replicate_add]; abel
  have hfz_rep : fullCycleType z = Multiset.replicate k 2 + Multiset.replicate c2 2 := by
    rw [hfz, show c2 + k = k + c2 by omega, Multiset.replicate_add]
  rcases lift_opA_list x y z L0 hL0_len hxyz htr hfx hfy_rep hfz_rep hL0_22 hL0_pw with
    ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩
  refine ⟨x', y', z', hfx', ?_, hfz', hxyz', htr'⟩
  rw [hfy', Multiset.replicate_add]; abel

/-- A realization `(x, y, z)` on `Fin d` with a separating `2`-cycle `(u, v)` of `z`
    between two distinct cycles of `x` of lengths `f1, f2`, plus an optional fixed `1`-cycle `w` of `z`
    lying in `u`'s face (`x.SameCycle w u`, when `has_z1 = true`). -/
private def HasSep2Z (d f1 f2 : ℕ) (a_rem b c : Multiset ℕ) (has_z1 : Bool) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u v : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = f1 ::ₘ f2 ::ₘ a_rem ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    z u = v ∧ z v = u ∧ u ≠ v ∧
    oL x u = f1 ∧ oL x v = f2 ∧ ¬ x.SameCycle u v ∧
    (has_z1 = true → ∃ w : Fin d, z w = w ∧ x.SameCycle w u)

/-- Subdivide the separating `2`-cycle `(u, v)` of `z`:
    `d ↦ d + 2`, `(f1, f2) ↦ (f1 + 1, f2 + 1)`, `b ↦ b + {2}`, `c ↦ c + {2}`, preserving `HasSep2Z`! -/
private def HasSep2Z_y2 (d f1 f2 : ℕ) (a_rem b c : Multiset ℕ) (has_z1 : Bool) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u v : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = f1 ::ₘ f2 ::ₘ a_rem ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    z u = v ∧ z v = u ∧ u ≠ v ∧
    oL x u = f1 ∧ oL x v = f2 ∧ ¬ x.SameCycle u v ∧
    oL y v = 2 ∧
    (has_z1 = true → ∃ w : Fin d, z w = w ∧ x.SameCycle w u)

private lemma lift_subdivide_2cycle_y2 {d f1 f2 : ℕ} {a_rem b c : Multiset ℕ} {has_z1 : Bool}
    (h : HasSep2Z d f1 f2 a_rem b c has_z1) :
    HasSep2Z_y2 (d + 2) (f1 + 1) (f2 + 1) a_rem (2 ::ₘ b) (2 ::ₘ c) has_z1 := by
  rcases h with ⟨x, y, z, u, v, hxyz, htr, hfx, hfy, hfz, hzu, hzv, huv, hoxu, hoxv, hnx, hw_ex⟩
  let ext2 : Perm (Fin d) → Perm (Fin (d + 2)) := fun p => ext0 (ext0 p)
  let e0 : Fin (d + 2) := 0
  let e1 : Fin (d + 2) := (0 : Fin (d + 1)).succ
  have he01 : e0 ≠ e1 := (Fin.succ_ne_zero _).symm
  have hext2_0 : ∀ p, ext2 p e0 = e0 := fun p => ext0_zero _
  have hext2_1 : ∀ p, ext2 p e1 = e1 := fun p => by
    dsimp only [ext2, e1]; rw [ext0_succ, ext0_zero]
  have hext2_ss : ∀ p (i : Fin d), ext2 p i.succ.succ = (p i).succ.succ := fun p i => by
    dsimp only [ext2]; rw [ext0_succ, ext0_succ]
  have hext2_mul : ∀ p q, ext2 (p * q) = ext2 p * ext2 q := fun p q => by
    dsimp only [ext2]; rw [ext0_mul, ext0_mul]
  let u' : Fin (d + 2) := u.succ.succ
  let v' : Fin (d + 2) := v.succ.succ
  have hu'_ne0 : u' ≠ e0 := Fin.succ_ne_zero _
  have hv'_ne0 : v' ≠ e0 := Fin.succ_ne_zero _
  have hu'_ne1 : u' ≠ e1 := fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
  have hv'_ne1 : v' ≠ e1 := fun h => Fin.succ_ne_zero v (Fin.succ_injective _ h)
  have hu'_nev' : u' ≠ v' := fun h => huv (Fin.succ_injective _ (Fin.succ_injective _ h))
  let sw01 : Perm (Fin (d + 2)) := swap e0 e1
  let σ : Perm (Fin (d + 2)) := swap v' e0
  let y' : Perm (Fin (d + 2)) := ext2 y * sw01
  let z' : Perm (Fin (d + 2)) := σ * (ext2 z * sw01) * σ
  let x' : Perm (Fin (d + 2)) := (y' * z')⁻¹
  have hxyz' : x' * y' * z' = 1 := by simp only [x', mul_assoc, inv_mul_cancel]
  have hsw_comm : ∀ p : Perm (Fin d), sw01 * ext2 p = ext2 p * sw01 := by
    intro p; apply Equiv.ext; intro a
    refine Fin.cases ?_ (fun a1 => Fin.cases ?_ (fun i => ?_) a1) a
    · simp only [Perm.mul_apply]
      rw [show (0 : Fin (d + 2)) = e0 from rfl, hext2_0]
      dsimp only [sw01]; rw [swap_apply_left, hext2_1]
    · simp only [Perm.mul_apply]
      rw [show (0 : Fin (d + 1)).succ = e1 from rfl, hext2_1]
      dsimp only [sw01]; rw [swap_apply_right, hext2_0]
    · have h1 : i.succ.succ ≠ e0 := Fin.succ_ne_zero _
      have h2 : i.succ.succ ≠ e1 := fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
      have h3 : (p i).succ.succ ≠ e0 := Fin.succ_ne_zero _
      have h4 : (p i).succ.succ ≠ e1 := fun h => Fin.succ_ne_zero (p i) (Fin.succ_injective _ h)
      simp only [Perm.mul_apply, sw01, hext2_ss, swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne h3 h4]
  have hy'_0 : y' e0 = e1 := by simp only [y', Perm.mul_apply, sw01, swap_apply_left, hext2_1]
  have hy'_1 : y' e1 = e0 := by simp only [y', Perm.mul_apply, sw01, swap_apply_right, hext2_0]
  have hy'_ss : ∀ i : Fin d, y' i.succ.succ = (y i).succ.succ := fun i => by
    have h1 : i.succ.succ ≠ e0 := Fin.succ_ne_zero _
    have h2 : i.succ.succ ≠ e1 := fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
    simp only [y', Perm.mul_apply, sw01, swap_apply_of_ne_of_ne h1 h2, hext2_ss]
  have hz'_u' : z' u' = e0 := by
    simp only [z', σ, sw01, Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne hu'_nev' hu'_ne0, swap_apply_of_ne_of_ne hu'_ne0 hu'_ne1,
      show u' = u.succ.succ from rfl, hext2_ss, hzu, show v.succ.succ = v' from rfl]
    exact swap_apply_left v' e0
  have hz'_0 : z' e0 = u' := by
    simp only [z', σ, sw01, Perm.mul_apply]
    rw [swap_apply_right, swap_apply_of_ne_of_ne hv'_ne0 hv'_ne1,
      show v' = v.succ.succ from rfl, hext2_ss, hzv, show u.succ.succ = u' from rfl]
    exact swap_apply_of_ne_of_ne hu'_nev' hu'_ne0
  have hz'_v' : z' v' = e1 := by
    dsimp only [z', σ, sw01]; simp only [Perm.mul_apply]
    rw [swap_apply_left, swap_apply_left, hext2_1, swap_apply_of_ne_of_ne hv'_ne1.symm he01.symm]
  have hz'_1 : z' e1 = v' := by
    dsimp only [z', σ, sw01]; simp only [Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne hv'_ne1.symm he01.symm, swap_apply_right, hext2_0, swap_apply_right]
  have hz'_other : ∀ i : Fin d, i ≠ u → i ≠ v → z' i.succ.succ = (z i).succ.succ := by
    intro i hiu hiv
    have hi_nev : i.succ.succ ≠ v' := fun h => hiv (Fin.succ_injective _ (Fin.succ_injective _ h))
    have hi_ne0 : i.succ.succ ≠ e0 := Fin.succ_ne_zero _
    have hi_ne1 : i.succ.succ ≠ e1 := fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
    have hzi_nev : (z i).succ.succ ≠ v' := fun h => hiu (z.injective ((Fin.succ_injective _ (Fin.succ_injective _ h)).trans hzu.symm))
    have hzi_ne0 : (z i).succ.succ ≠ e0 := Fin.succ_ne_zero _
    simp [z', σ, sw01, swap_apply_of_ne_of_ne hi_nev hi_ne0, swap_apply_of_ne_of_ne hi_ne0 hi_ne1,
      hext2_ss, swap_apply_of_ne_of_ne hzi_nev hzi_ne0]
  -- Transitivity of `(x', y', z')`:
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hxyz']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 2))))
    have hyG : y' ∈ G := Subgroup.subset_closure (by simp)
    have hzG : z' ∈ G := Subgroup.subset_closure (by simp)
    have hstep : ∀ a : Fin d, (∃ g ∈ G, g a.succ.succ = (y a).succ.succ) ∧
        (∃ g ∈ G, g a.succ.succ = (z a).succ.succ) := by
      intro a; refine ⟨⟨y', hyG, hy'_ss a⟩, ?_⟩
      by_cases hau : a = u
      · rw [hau]
        exact ⟨z' * y' * z', G.mul_mem (G.mul_mem hzG hyG) hzG, by
          simp only [Perm.mul_apply]
          have h1 : z' u.succ.succ = e0 := hz'_u'
          rw [h1, hy'_0, hz'_1, hzu]⟩
      · by_cases hav : a = v
        · rw [hav]
          exact ⟨z' * y' * z', G.mul_mem (G.mul_mem hzG hyG) hzG, by
            simp only [Perm.mul_apply]
            have h1 : z' v.succ.succ = e1 := hz'_v'
            rw [h1, hy'_1, hz'_0, hzv]⟩
        · exact ⟨z', hzG, hz'_other a hau hav⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ a : Fin d, ∃ g ∈ G, g a.succ.succ = (g0 a).succ.succ := by
      intro g0 hg0; induction hg0 using Subgroup.closure_induction with
      | mem s hs => intro a; rcases hs with rfl | rfl; exact (hstep a).1; exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a; rcases ih2 a with ⟨g2, hg2, h2⟩; rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a; rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ.succ = a.succ.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach : ∀ t : Fin (d + 2), ∃ g ∈ G, g u' = t := by
      intro t
      refine Fin.cases ?_ (fun t1 => Fin.cases ?_ (fun i => ?_) t1) t
      · exact ⟨z', hzG, hz'_u'⟩
      · exact ⟨y' * z', G.mul_mem hyG hzG, by simp only [Perm.mul_apply]; rw [hz'_u', hy'_0]⟩
      · rcases htr_yz u i with ⟨g0, hg0, hgi⟩
        rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
        exact ⟨g, hg, by simpa [u', hgi] using hgg⟩
    intro i j
    rcases hreach i with ⟨gi, hgi, hi⟩; rcases hreach j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  -- `fullCycleType y'` and `fullCycleType z'`:
  have hny01 : ¬ (ext2 y).SameCycle e0 e1 := fun h => by
    have := ext0_not_sameCycle_zero (ext0 y) 0; exact this h.symm
  have hfy' : fullCycleType y' = 2 ::ₘ b := by
    have h1 := fullCycleType_mul_swap (ext2 y) hny01
    have hf2 : fullCycleType (ext2 y) = b + {1} + {1} := by
      dsimp only [ext2]; rw [ext0_fullCycleType, ext0_fullCycleType, hfy]
    have ho0 : oL (ext2 y) e0 = 1 := ext0_oL_zero _
    have ho1 : oL (ext2 y) e1 = 1 := by dsimp only [ext2, e1]; rw [ext0_oL_succ, ext0_oL_zero]
    rw [hf2, ho0, ho1] at h1
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at h1
    have hc : fullCycleType y' + ({1} + {1}) = (2 ::ₘ b) + ({1} + {1}) := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hnz01 : ¬ (ext2 z).SameCycle e0 e1 := fun h => by
    have := ext0_not_sameCycle_zero (ext0 z) 0; exact this h.symm
  have hfz' : fullCycleType z' = 2 ::ₘ c := by
    have hconj : fullCycleType z' = fullCycleType (ext2 z * sw01) := by
      have hsi : σ = σ⁻¹ := by simp [σ]
      rw [show z' = σ * (ext2 z * sw01) * σ⁻¹ by rw [← hsi]]; exact fullCycleType_conj _ _
    rw [hconj]
    have h1 := fullCycleType_mul_swap (ext2 z) hnz01
    have hf2 : fullCycleType (ext2 z) = c + {1} + {1} := by
      dsimp only [ext2]; rw [ext0_fullCycleType, ext0_fullCycleType, hfz]
    have ho0 : oL (ext2 z) e0 = 1 := ext0_oL_zero _
    have ho1 : oL (ext2 z) e1 = 1 := by dsimp only [ext2, e1]; rw [ext0_oL_succ, ext0_oL_zero]
    rw [hf2, ho0, ho1] at h1
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at h1
    have hc : fullCycleType (ext2 z * sw01) + ({1} + {1}) = (2 ::ₘ c) + ({1} + {1}) := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  -- Compute `x'⁻¹ = y' * z' = swap (y v)'' e1 * ext2 (x⁻¹) * swap v' e0`!
  have hyz_eq : x'⁻¹ = swap (y v).succ.succ e1 * ext2 x⁻¹ * swap v' e0 := by
    have hxyz_inv : y * z = x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
    have h1 : sw01 * σ * sw01 = swap v' e1 := by
      apply Equiv.ext; intro a
      refine Fin.cases ?_ (fun a1 => Fin.cases ?_ (fun i => ?_) a1) a
      · simp only [Perm.mul_apply]
        rw [show (0 : Fin (d + 2)) = e0 from rfl]
        dsimp only [sw01, σ]
        rw [swap_apply_left, swap_apply_of_ne_of_ne hv'_ne1.symm he01.symm, swap_apply_right,
          swap_apply_of_ne_of_ne hv'_ne0.symm he01]
      · simp only [Perm.mul_apply]
        rw [show (0 : Fin (d + 1)).succ = e1 from rfl]
        dsimp only [sw01, σ]
        rw [swap_apply_right, swap_apply_right, swap_apply_of_ne_of_ne hv'_ne0 hv'_ne1, swap_apply_right]
      · by_cases hiv : i = v
        · rw [hiv]; simp only [Perm.mul_apply]
          rw [show v.succ.succ = v' from rfl]
          dsimp only [sw01, σ]
          rw [swap_apply_of_ne_of_ne hv'_ne0 hv'_ne1, swap_apply_left, swap_apply_left, swap_apply_left]
        · have hnev : i.succ.succ ≠ v' := fun h => hiv (Fin.succ_injective _ (Fin.succ_injective _ h))
          have hne0 : i.succ.succ ≠ e0 := Fin.succ_ne_zero _
          have hne1 : i.succ.succ ≠ e1 := fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
          simp only [Perm.mul_apply, sw01, σ, swap_apply_of_ne_of_ne hne0 hne1,
            swap_apply_of_ne_of_ne hnev hne0, swap_apply_of_ne_of_ne hnev hne1]
    have h2 : ext2 y * swap v' e1 = swap (y v).succ.succ e1 * ext2 y := by
      apply Equiv.ext; intro a
      refine Fin.cases ?_ (fun a1 => Fin.cases ?_ (fun i => ?_) a1) a
      · simp only [Perm.mul_apply]
        rw [show (0 : Fin (d + 2)) = e0 from rfl, swap_apply_of_ne_of_ne hv'_ne0.symm he01, hext2_0,
          swap_apply_of_ne_of_ne (Fin.succ_ne_zero _ : (y v).succ.succ ≠ e0).symm he01]
      · simp only [Perm.mul_apply]
        rw [show (0 : Fin (d + 1)).succ = e1 from rfl, swap_apply_right, hext2_1, swap_apply_right]
        exact hext2_ss y v
      · by_cases hiv : i = v
        · rw [hiv]; simp only [Perm.mul_apply]
          rw [hext2_ss, show v.succ.succ = v' from rfl, swap_apply_left, hext2_1, swap_apply_left]
        · have hnev : i.succ.succ ≠ v' := fun h => hiv (Fin.succ_injective _ (Fin.succ_injective _ h))
          have hne1 : i.succ.succ ≠ e1 := fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
          have hne_yv : (y i).succ.succ ≠ (y v).succ.succ := fun h => hiv (y.injective (Fin.succ_injective _ (Fin.succ_injective _ h)))
          have hne_y1 : (y i).succ.succ ≠ e1 := fun h => Fin.succ_ne_zero (y i) (Fin.succ_injective _ h)
          simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hnev hne1, hext2_ss,
            swap_apply_of_ne_of_ne hne_yv hne_y1]
    calc x'⁻¹ = y' * z' := inv_inv _
      _ = ext2 y * (sw01 * σ * (ext2 z * sw01)) * σ := by simp only [y', z', mul_assoc]
      _ = ext2 y * (sw01 * σ * sw01) * ext2 z * σ := by rw [← hsw_comm z]; simp only [mul_assoc]
      _ = (ext2 y * swap v' e1) * ext2 z * σ := by rw [h1]
      _ = swap (y v).succ.succ e1 * (ext2 y * ext2 z) * σ := by rw [h2]; simp only [mul_assoc]
      _ = swap (y v).succ.succ e1 * ext2 x⁻¹ * swap v' e0 := by rw [← hext2_mul, hxyz_inv]
  -- Track `p1 = swap (y v)'' e1 * ext2 x⁻¹` and `x'⁻¹ = p1 * swap v' e0`:
  set yv' : Fin (d + 2) := (y v).succ.succ
  set p1 : Perm (Fin (d + 2)) := swap yv' e1 * ext2 x⁻¹
  have hxyv_u : x⁻¹.SameCycle (y v) u := by
    have hx_inv : x⁻¹ u = y v := by
      have : (x * y * z) u = u := by rw [hxyz]; rfl
      simp only [Perm.mul_apply, hzu] at this
      exact (eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz) ▸ (by simp [hzu]))
    have hsc1 : x⁻¹.SameCycle u (y v) := ⟨1, by rw [zpow_one]; exact hx_inv⟩
    exact hsc1.symm
  have ho_yv : oL x⁻¹ (y v) = f1 := by
    rw [oL_of_sameCycle hxyv_u, oL_inv, hoxu]
  have ho_v : oL x⁻¹ v = f2 := by rw [oL_inv, hoxv]
  have hnyv_1 : ¬ (ext2 x⁻¹).SameCycle yv' e1 := by
    intro h; have h1 := (ext0_sameCycle_succ (ext0 x⁻¹) (y v).succ 0).mp h
    exact ext0_not_sameCycle_zero x⁻¹ (y v) h1
  have hfp1 : fullCycleType p1 = (f1 + 1) ::ₘ f2 ::ₘ a_rem + {1} := by
    have h1 := fullCycleType_swap_mul (ext2 x⁻¹) hnyv_1
    have hf2 : fullCycleType (ext2 x⁻¹) = f1 ::ₘ f2 ::ₘ a_rem + {1} + {1} := by
      dsimp only [ext2]; rw [ext0_fullCycleType, ext0_fullCycleType, fullCycleType_inv, hfx]
    have ho1 : oL (ext2 x⁻¹) yv' = f1 := by
      dsimp only [ext2, yv']; rw [ext0_oL_succ, ext0_oL_succ, ho_yv]
    have ho2 : oL (ext2 x⁻¹) e1 = 1 := by
      dsimp only [ext2, e1]; rw [ext0_oL_succ, ext0_oL_zero]
    rw [hf2, ho1, ho2] at h1
    have hpair : ({f1, 1} : Multiset ℕ) = {f1} + {1} := rfl
    rw [hpair] at h1
    have hc : fullCycleType p1 + ({f1} + {1}) = ((f1 + 1) ::ₘ f2 ::ₘ a_rem + {1}) + ({f1} + {1}) := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  -- In `p1`, `e0` is still a fixed point (`oL p1 e0 = 1`), and `v'` is untouched (`oL p1 v' = f2`, disjoint from `yv'` and `e1`)!
  have hsc_ext2 : ∀ i j : Fin d, (ext2 x⁻¹).SameCycle i.succ.succ j.succ.succ ↔ x⁻¹.SameCycle i j := fun i j => by
    dsimp only [ext2]; rw [ext0_sameCycle_succ, ext0_sameCycle_succ]
  have hnv'_yv : ¬ (ext2 x⁻¹).SameCycle yv' v' := by
    intro h; have h1 := (hsc_ext2 (y v) v).mp h
    exact hnx ((sameCycle_inv_iff x u v).mp (hxyv_u.symm.trans h1))
  have hnv'_e1 : ¬ (ext2 x⁻¹).SameCycle e1 v' := by
    intro h; have h1 := (ext0_sameCycle_succ (ext0 x⁻¹) 0 v.succ).mp h
    exact ext0_not_sameCycle_zero x⁻¹ v h1.symm
  have hn0_yv : ¬ (ext2 x⁻¹).SameCycle yv' e0 := fun h => ext0_not_sameCycle_zero (ext0 x⁻¹) (y v).succ h
  have hn0_e1 : ¬ (ext2 x⁻¹).SameCycle e1 e0 := fun h => ext0_not_sameCycle_zero (ext0 x⁻¹) 0 h
  have hp1_e0 : p1 e0 = e0 := by
    simp only [p1, Perm.mul_apply]
    rw [hext2_0, swap_apply_of_ne_of_ne (Fin.succ_ne_zero _ : yv' ≠ e0).symm he01]
  have hp1_o0 : oL p1 e0 = 1 := (oL_eq_one_iff p1 e0).mpr hp1_e0
  have hp1_e0_eq : ∀ t, p1.SameCycle e0 t → t = e0 := by
    intro t ht
    have hm : t ∈ orbSet p1 e0 := mem_orbSet.mpr ht
    rw [orbSet_eq_singleton hp1_e0, Finset.mem_singleton] at hm
    exact hm
  have hp1_nv0 : ¬ p1.SameCycle v' e0 := fun h => hv'_ne0 (hp1_e0_eq v' h.symm)
  -- Also `p1` fixes the orbit of `v'` (equal to `ext2 x⁻¹` on `v'`'s orbit) and merges `yv'` and `e1` into a single cycle of length `f1 + 1`!
  have hp1_ov' : oL p1 v' = f2 := by
    have h1 := oL_swap_mul_other (ext2 x⁻¹) hnv'_yv hnv'_e1
    rw [h1]; dsimp only [ext2, v']; rw [ext0_oL_succ, ext0_oL_succ, ho_v]
  have hfx' : fullCycleType x' = (f1 + 1) ::ₘ (f2 + 1) ::ₘ a_rem := by
    rw [← fullCycleType_inv, hyz_eq]
    have h1 := fullCycleType_mul_swap p1 hp1_nv0
    rw [hfp1, hp1_ov', hp1_o0] at h1
    have hpair : ({f2, 1} : Multiset ℕ) = {f2} + {1} := rfl
    rw [hpair] at h1
    have hc : fullCycleType (p1 * swap v' e0) + ({f2} + {1}) =
        ((f1 + 1) ::ₘ (f2 + 1) ::ₘ a_rem) + ({f2} + {1}) := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  -- Now track `oL x' u' = f1 + 1`, `oL x' e0 = f2 + 1`, `¬ x'.SameCycle u' e0`, and `w`:
  have hp1_u'_yv : p1.SameCycle yv' u' := by
    have h1 : (ext2 x⁻¹).SameCycle yv' u' := (hsc_ext2 (y v) u).mpr hxyv_u
    exact (sameCycle_swap_mul (ext2 x⁻¹) hnyv_1 u').mpr (Or.inl h1)
  have hp1_ou' : oL p1 u' = f1 + 1 := by
    rw [← oL_of_sameCycle hp1_u'_yv, oL_swap_mul_left (ext2 x⁻¹) hnyv_1]
    dsimp only [ext2, yv', e1]; rw [ext0_oL_succ, ext0_oL_succ, ext0_oL_succ, ext0_oL_zero, ho_yv]
  have hp1_nu'_v' : ¬ p1.SameCycle v' u' := by
    intro h
    have h2 : p1.SameCycle yv' v' := hp1_u'_yv.trans h.symm
    rcases (sameCycle_swap_mul (ext2 x⁻¹) hnyv_1 v').mp h2 with ha | hb
    · exact hnv'_yv ha
    · exact hnv'_e1 hb
  have hp1_nu'_e0 : ¬ p1.SameCycle e0 u' := fun h => hu'_ne0 (hp1_e0_eq u' h)
  have hox'_u' : oL x' u' = f1 + 1 := by
    rw [← oL_inv, hyz_eq, oL_mul_swap_other p1 hp1_nu'_v' hp1_nu'_e0, hp1_ou']
  have hx'i_sc_v0 : x'⁻¹.SameCycle v' e0 := by
    rw [hyz_eq]; exact (sameCycle_mul_swap p1 hp1_nv0 e0).mpr (Or.inr (SameCycle.refl _ e0))
  have hox'_e0 : oL x' e0 = f2 + 1 := by
    rw [← oL_inv, ← oL_of_sameCycle hx'i_sc_v0, hyz_eq, oL_mul_swap_left p1 hp1_nv0, hp1_ov', hp1_o0]
  have hnx'_u0 : ¬ x'.SameCycle u' e0 := by
    intro h
    have h1 : x'⁻¹.SameCycle v' u' := hx'i_sc_v0.trans ((sameCycle_inv_iff x' u' e0).mpr h).symm
    rw [hyz_eq] at h1
    rcases (sameCycle_mul_swap p1 hp1_nv0 u').mp h1 with ha | hb
    · exact hp1_nu'_v' ha
    · exact hp1_nu'_e0 hb
  have hoy'_e0 : oL y' e0 = 2 := by
    rw [oL_mul_swap_left (ext2 y) hny01, ext0_oL_zero]
    dsimp only [ext2, e1]; rw [ext0_oL_succ, ext0_oL_zero]
  refine ⟨x', y', z', u', e0, hxyz', htr', hfx', hfy', hfz', hz'_u', hz'_0, hu'_ne0,
    hox'_u', hox'_e0, hnx'_u0, hoy'_e0, ?_⟩
  intro hz1
  rcases hw_ex hz1 with ⟨w, hzw, hwxu⟩
  have hwu : w ≠ u := fun h => huv (by rw [← hzu, ← h, hzw])
  have hwv : w ≠ v := fun h => huv (by rw [← hzv, ← h, hzw])
  refine ⟨w.succ.succ, by rw [hz'_other w hwu hwv, hzw], ?_⟩
  have hp1_wu : p1.SameCycle w.succ.succ u' := by
    have h1 : (ext2 x⁻¹).SameCycle yv' w.succ.succ :=
      (hsc_ext2 (y v) w).mpr (hxyv_u.trans ((sameCycle_inv_iff x w u).mpr hwxu).symm)
    exact ((sameCycle_swap_mul (ext2 x⁻¹) hnyv_1 w.succ.succ).mpr (Or.inl h1)).symm.trans hp1_u'_yv
  have hp1_nw_v' : ¬ p1.SameCycle v' w.succ.succ := fun h => hp1_nu'_v' (h.trans hp1_wu)
  have hp1_nw_e0 : ¬ p1.SameCycle e0 w.succ.succ := fun h => hp1_nu'_e0 (h.trans hp1_wu)
  have hsc_inv : x'⁻¹.SameCycle w.succ.succ u' := by
    rw [hyz_eq]; exact (sameCycle_mul_swap_other p1 hp1_nw_v' hp1_nw_e0).mpr hp1_wu
  exact (sameCycle_inv_iff x' w.succ.succ u').mp hsc_inv

private lemma lift_subdivide_2cycle {d f1 f2 : ℕ} {a_rem b c : Multiset ℕ} {has_z1 : Bool}
    (h : HasSep2Z d f1 f2 a_rem b c has_z1) :
    HasSep2Z (d + 2) (f1 + 1) (f2 + 1) a_rem (2 ::ₘ b) (2 ::ₘ c) has_z1 := by
  rcases lift_subdivide_2cycle_y2 h with ⟨x, y, z, u, v, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, h13⟩
  exact ⟨x, y, z, u, v, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h13⟩

/-- Concrete d = 13 map base_d13_4441: a = [4, 4, 4, 1], b = [3, 3, 3, 3, 1], c = [3, 2, 2, 2, 2, 2]. -/
private def d13_4441X : Perm (Fin 13) := formPermProd [[0, 1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11]]

private def d13_4441Y : Perm (Fin 13) := formPermProd [[0, 12, 3], [1, 2, 4], [5, 7, 11], [6, 10, 8]]

private def d13_4441Z : Perm (Fin 13) := formPermProd [[0, 12], [1, 3], [2, 4, 5], [6, 11], [7, 8], [9, 10]]

private def d13_4441X_fn : Fin 13 → Fin 13
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0
  | 4 => 5 | 5 => 6 | 6 => 7 | 7 => 4
  | 8 => 9 | 9 => 10 | 10 => 11 | 11 => 8
  | 12 => 12

private def d13_4441Y_fn : Fin 13 → Fin 13
  | 0 => 12 | 12 => 3 | 3 => 0
  | 1 => 2 | 2 => 4 | 4 => 1
  | 5 => 7 | 7 => 11 | 11 => 5
  | 6 => 10 | 10 => 8 | 8 => 6
  | 9 => 9

private def d13_4441Z_fn : Fin 13 → Fin 13
  | 0 => 12 | 12 => 0
  | 1 => 3 | 3 => 1
  | 2 => 4 | 4 => 5 | 5 => 2
  | 6 => 11 | 11 => 6
  | 7 => 8 | 8 => 7
  | 9 => 10 | 10 => 9

private def d13_4441Path : Fin 13 → List Bool
  | 0 => []
  | 1 => [true, false, false]
  | 2 => [false, true, false, false]
  | 3 => [false, false]
  | 4 => [false, false, true, false, false]
  | 5 => [true, false, false, true, false, false]
  | 6 => [true, false, false, true, false, false, true, false, false]
  | 7 => [false, true, false, false, true, false, false]
  | 8 => [true, false, true, false, false, true, false, false]
  | 9 => [true, false, true, false, false, true, false, false, true, false, false]
  | 10 => [false, true, false, false, true, false, false, true, false, false]
  | 11 => [false, false, true, false, false, true, false, false]
  | 12 => [false]

private lemma base_d13_4441 :
    ∃ x y z : Perm (Fin 13),
      fullCycleType x = 1 ::ₘ Multiset.replicate 3 4 ∧
      fullCycleType y = 1 ::ₘ Multiset.replicate 4 3 ∧
      fullCycleType z = 3 ::ₘ Multiset.replicate 5 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hfx : ∀ v : Fin 13, d13_4441X v = d13_4441X_fn v := fun v => by fin_cases v <;> decide
  have hfy : ∀ v : Fin 13, d13_4441Y v = d13_4441Y_fn v := fun v => by fin_cases v <;> decide
  have hfz : ∀ v : Fin 13, d13_4441Z v = d13_4441Z_fn v := fun v => by fin_cases v <;> decide
  have ⟨hxyz, htr⟩ := mkBaseTrans (by omega : 0 < 13) d13_4441X d13_4441Y d13_4441Z d13_4441Y_fn d13_4441Z_fn d13_4441X_fn d13_4441Path
    hfy hfz hfx (by decide) (by decide)
  have hd13_4441X : fullCycleType d13_4441X = 1 ::ₘ Multiset.replicate 3 4 := by
    have h := fullCycleType_of_formPermProd d13_4441X [[0, 1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11]] rfl
      (by decide) (by decide) (by decide)
    rw [h]
    change 4 ::ₘ 4 ::ₘ 4 ::ₘ {1} = _
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, ← Multiset.singleton_add]
    abel
  have hd13_4441Y : fullCycleType d13_4441Y = 1 ::ₘ Multiset.replicate 4 3 := by
    have h := fullCycleType_of_formPermProd d13_4441Y [[0, 12, 3], [1, 2, 4], [5, 7, 11], [6, 10, 8]] rfl
      (by decide) (by decide) (by decide)
    rw [h]
    change 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ {1} = _
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, ← Multiset.singleton_add]
    abel
  have hd13_4441Z : fullCycleType d13_4441Z = 3 ::ₘ Multiset.replicate 5 2 := by
    have h := fullCycleType_of_formPermProd d13_4441Z [[0, 12], [1, 3], [2, 4, 5], [6, 11], [7, 8], [9, 10]] rfl
      (by decide) (by decide) (by decide)
    rw [h]
    change 2 ::ₘ 2 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ {2} = _
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, ← Multiset.singleton_add]
    abel
  exact ⟨d13_4441X, d13_4441Y, d13_4441Z, hd13_4441X, hd13_4441Y, hd13_4441Z, hxyz, htr⟩

/-- Concrete d = 13 map base_d13_5521: a = [5, 5, 2, 1], b = [3, 3, 3, 3, 1], c = [3, 2, 2, 2, 2, 2]. -/
private def d13_5521X : Perm (Fin 13) := formPermProd [[0, 1, 2, 3, 4], [5, 6, 7, 8, 9], [10, 11]]

private def d13_5521Y : Perm (Fin 13) := formPermProd [[0, 12, 4], [1, 3, 7], [2, 10, 8], [6, 9, 11]]

private def d13_5521Z : Perm (Fin 13) := formPermProd [[0, 12], [1, 4], [2, 7, 11], [3, 8], [5, 6], [9, 10]]

private def d13_5521X_fn : Fin 13 → Fin 13
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0
  | 5 => 6 | 6 => 7 | 7 => 8 | 8 => 9 | 9 => 5
  | 10 => 11 | 11 => 10
  | 12 => 12

private def d13_5521Y_fn : Fin 13 → Fin 13
  | 0 => 12 | 12 => 4 | 4 => 0
  | 1 => 3 | 3 => 7 | 7 => 1
  | 2 => 10 | 10 => 8 | 8 => 2
  | 6 => 9 | 9 => 11 | 11 => 6
  | 5 => 5

private def d13_5521Z_fn : Fin 13 → Fin 13
  | 0 => 12 | 12 => 0
  | 1 => 4 | 4 => 1
  | 2 => 7 | 7 => 11 | 11 => 2
  | 3 => 8 | 8 => 3
  | 5 => 6 | 6 => 5
  | 9 => 10 | 10 => 9

private def d13_5521Path : Fin 13 → List Bool
  | 0 => []
  | 1 => [true, false, false]
  | 2 => [false, true, false, true, false, false]
  | 3 => [false, true, false, false]
  | 4 => [false, false]
  | 5 => [true, false, true, false, false, true, false, false]
  | 6 => [false, true, false, false, true, false, false]
  | 7 => [false, false, true, false, false]
  | 8 => [true, false, true, false, false]
  | 9 => [false, false, true, false, false, true, false, false]
  | 10 => [false, false, true, false, true, false, false]
  | 11 => [true, false, false, true, false, false]
  | 12 => [false]

private lemma base_d13_5521 :
    ∃ x y z : Perm (Fin 13),
      fullCycleType x = 5 ::ₘ 5 ::ₘ 2 ::ₘ {1} ∧
      fullCycleType y = 1 ::ₘ Multiset.replicate 4 3 ∧
      fullCycleType z = 3 ::ₘ Multiset.replicate 5 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hfx : ∀ v : Fin 13, d13_5521X v = d13_5521X_fn v := fun v => by fin_cases v <;> decide
  have hfy : ∀ v : Fin 13, d13_5521Y v = d13_5521Y_fn v := fun v => by fin_cases v <;> decide
  have hfz : ∀ v : Fin 13, d13_5521Z v = d13_5521Z_fn v := fun v => by fin_cases v <;> decide
  have ⟨hxyz, htr⟩ := mkBaseTrans (by omega : 0 < 13) d13_5521X d13_5521Y d13_5521Z d13_5521Y_fn d13_5521Z_fn d13_5521X_fn d13_5521Path
    hfy hfz hfx (by decide) (by decide)
  have hd13_5521X : fullCycleType d13_5521X = 5 ::ₘ 5 ::ₘ 2 ::ₘ {1} := by
    have h := fullCycleType_of_formPermProd d13_5521X [[0, 1, 2, 3, 4], [5, 6, 7, 8, 9], [10, 11]] rfl
      (by decide) (by decide) (by decide)
    exact h
  have hd13_5521Y : fullCycleType d13_5521Y = 1 ::ₘ Multiset.replicate 4 3 := by
    have h := fullCycleType_of_formPermProd d13_5521Y [[0, 12, 4], [1, 3, 7], [2, 10, 8], [6, 9, 11]] rfl
      (by decide) (by decide) (by decide)
    rw [h]
    change 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ {1} = _
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, ← Multiset.singleton_add]
    abel
  have hd13_5521Z : fullCycleType d13_5521Z = 3 ::ₘ Multiset.replicate 5 2 := by
    have h := fullCycleType_of_formPermProd d13_5521Z [[0, 12], [1, 4], [2, 7, 11], [3, 8], [5, 6], [9, 10]] rfl
      (by decide) (by decide) (by decide)
    rw [h]
    change 2 ::ₘ 2 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ {2} = _
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, ← Multiset.singleton_add]
    abel
  exact ⟨d13_5521X, d13_5521Y, d13_5521Z, hd13_5521X, hd13_5521Y, hd13_5521Z, hxyz, htr⟩

/-- Concrete d = 14 map base_d14_662: a = [6, 6, 2], b = [3, 3, 3, 2, 2, 1], c = [2, 2, 2, 2, 2, 2, 2]. -/
private def d14_662X : Perm (Fin 14) := formPermProd [[0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11], [12, 13]]

private def d14_662Y : Perm (Fin 14) := formPermProd [[0, 2, 11], [1, 10, 6], [3, 5, 13], [4, 12], [7, 9]]

private def d14_662Z : Perm (Fin 14) := formPermProd [[0, 3], [1, 11], [2, 6], [4, 13], [5, 12], [7, 10], [8, 9]]

private def d14_662X_fn : Fin 14 → Fin 14
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 0
  | 6 => 7 | 7 => 8 | 8 => 9 | 9 => 10 | 10 => 11 | 11 => 6
  | 12 => 13 | 13 => 12

private def d14_662Y_fn : Fin 14 → Fin 14
  | 0 => 2 | 2 => 11 | 11 => 0
  | 1 => 10 | 10 => 6 | 6 => 1
  | 3 => 5 | 5 => 13 | 13 => 3
  | 4 => 12 | 12 => 4
  | 7 => 9 | 9 => 7
  | 8 => 8

private def d14_662Z_fn : Fin 14 → Fin 14
  | 0 => 3 | 3 => 0
  | 1 => 11 | 11 => 1
  | 2 => 6 | 6 => 2
  | 4 => 13 | 13 => 4
  | 5 => 12 | 12 => 5
  | 7 => 10 | 10 => 7
  | 8 => 9 | 9 => 8

private def d14_662Path : Fin 14 → List Bool
  | 0 => []
  | 1 => [true, false, false]
  | 2 => [false]
  | 3 => [true]
  | 4 => [true, false, false, true]
  | 5 => [false, true]
  | 6 => [true, false]
  | 7 => [true, false, true, false, false]
  | 8 => [true, false, true, false, true, false, false]
  | 9 => [false, true, false, true, false, false]
  | 10 => [false, true, false, false]
  | 11 => [false, false]
  | 12 => [true, false, true]
  | 13 => [false, false, true]

private lemma hasSep2Z_cast {d d' f1 f2 : ℕ} (hd : d = d') {a_rem b c : Multiset ℕ} {has_z1 : Bool}
    (h : HasSep2Z d f1 f2 a_rem b c has_z1) :
    HasSep2Z d' f1 f2 a_rem b c has_z1 := by
  subst hd; exact h

/-- Iterated `lift_subdivide_2cycle`: `k` subdivisions add `2 * k` darts, `k` to both faces,
    `k` copies of `2` to `b`, and `k` copies of `2` to `c`. -/
private lemma lift_subdivide_2cycle_iter (k : ℕ) :
    ∀ {d f1 f2 : ℕ} {a_rem b c : Multiset ℕ} {has_z1 : Bool},
      HasSep2Z d f1 f2 a_rem b c has_z1 →
      HasSep2Z (d + 2 * k) (f1 + k) (f2 + k) a_rem
        (Multiset.replicate k 2 + b) (Multiset.replicate k 2 + c) has_z1 := by
  induction k with
  | zero =>
    intro d f1 f2 a_rem b c has_z1 h; simpa using h
  | succ m ih =>
    intro d f1 f2 a_rem b c has_z1 h
    have h1 := lift_subdivide_2cycle (ih h)
    refine hasSep2Z_cast (by omega : d + 2 * m + 2 = d + 2 * (m + 1)) ?_
    have hf1 : f1 + m + 1 = f1 + (m + 1) := by omega
    have hf2 : f2 + m + 1 = f2 + (m + 1) := by omega
    rw [hf1, hf2] at h1
    have hb : 2 ::ₘ (Multiset.replicate m 2 + b) = Multiset.replicate (m + 1) 2 + b := by
      rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
    have hc : 2 ::ₘ (Multiset.replicate m 2 + c) = Multiset.replicate (m + 1) 2 + c := by
      rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
    rw [hb, hc] at h1
    exact h1

/-- Core `(3, 1)`-and-`(3, 3, s+1)` split lifts on top of `HasSep2Z_y2`:
    returns both the `d + 2` `(3, 1)` lift (`f1 += 2`, `b: 2 ↦ (3, 1)`, `c += 2`)
    and the `d + 4` `(3, 3, s+1)` lift (`f1 += 3`, `a += 1`, `b: 2 ↦ (3, 3)`, `c += (2, 2)`). -/
private lemma lift_31_and_33_from_y2 {d f1 f2 : ℕ} {a_rem b_rem c : Multiset ℕ} {has_z1 : Bool}
    (h : HasSep2Z_y2 d f1 f2 a_rem (2 ::ₘ b_rem) c has_z1) :
    HasSep2Z (d + 2) (f1 + 2) f2 a_rem (3 ::ₘ 1 ::ₘ b_rem) (2 ::ₘ c) has_z1 ∧
    HasSep2Z (d + 4) (f1 + 3) f2 (1 ::ₘ a_rem) (3 ::ₘ 3 ::ₘ b_rem) (2 ::ₘ 2 ::ₘ c) has_z1 := by
  rcases h with ⟨x, y, z, u, v, hxyz, htr, hfx, hfy, hfz, hzu, hzv, huv, hoxu, hoxv, hnx, hoyv, hw_ex⟩
  -- Automatically `x (y v) = u`, so `x.SameCycle (y v) u` and `oL x (y v) = f1`!
  have hxyv_eq : x (y v) = u := by
    have h1 := congrArg (fun p : Perm (Fin d) => p u) hxyz
    simp only [Perm.mul_apply, Perm.one_apply, hzu] at h1; exact h1
  have hxyv_sc : x.SameCycle (y v) u := ⟨1, by rw [zpow_one]; exact hxyv_eq⟩
  have hox_yv : oL x (y v) = f1 := by rw [oL_of_sameCycle hxyv_sc, hoxu]
  -- Step 1: `lift_opW` at `v` (`d ↦ d + 1`, `f1 ↦ f1 + 1`, `b: 2 ↦ 3`, `c ↦ c + {1}`).
  obtain ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hoy1_0, hoz1_0, _, _, _, _⟩ := lift_opW hxyz htr v
  let t1 := swap v.succ (0 : Fin (d + 1))
  let ty1 := swap (y v).succ (0 : Fin (d + 1))
  let x1 := ext0 x * ty1
  let y1 := ext0 y * t1
  let z1 := ext0 z
  have hnx0 : ¬ (ext0 x).SameCycle (y v).succ 0 := ext0_not_sameCycle_zero x (y v)
  have hsc_x1_u : x1.SameCycle (y v).succ u.succ :=
    (sameCycle_mul_swap (ext0 x) hnx0 u.succ).mpr (Or.inl ((ext0_sameCycle_succ x (y v) u).mpr hxyv_sc))
  have hsc_x1_0 : x1.SameCycle (y v).succ 0 :=
    (sameCycle_mul_swap (ext0 x) hnx0 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hnx_v_yv : ¬ (ext0 x).SameCycle (y v).succ v.succ := fun hc =>
    hnx (hxyv_sc.symm.trans ((ext0_sameCycle_succ x (y v) v).mp hc))
  have hnx_v_0 : ¬ (ext0 x).SameCycle 0 v.succ := fun hc =>
    ext0_not_sameCycle_zero x v hc.symm
  have hox1_u : oL x1 u.succ = f1 + 1 := by
    rw [← oL_of_sameCycle hsc_x1_u, oL_mul_swap_left (ext0 x) hnx0, ext0_oL_succ, ext0_oL_zero, hox_yv]
  have hox1_v : oL x1 v.succ = f2 := by
    rw [oL_mul_swap_other (ext0 x) hnx_v_yv hnx_v_0, ext0_oL_succ, hoxv]
  have hnx1_uv : ¬ x1.SameCycle u.succ v.succ := by
    intro hc
    have h2 : x1.SameCycle (y v).succ v.succ := hsc_x1_u.trans hc
    rcases (sameCycle_mul_swap (ext0 x) hnx0 v.succ).mp h2 with ha | hb
    · exact hnx_v_yv ha
    · exact hnx_v_0 hb
  have hy1_0 : y1 0 = (y v).succ := by
    simp only [y1, t1, Perm.mul_apply, swap_apply_right, ext0_succ]
  have hox1_y10 : oL x1 (y1 0) = f1 + 1 := by
    rw [hy1_0, ← oL_of_sameCycle hsc_x1_u.symm, hox1_u]
  have hfx1' : fullCycleType x1 = (f1 + 1) ::ₘ f2 ::ₘ a_rem := by
    rw [hfx, hox_yv] at hfx1
    have hc : fullCycleType x1 + {f1} = ((f1 + 1) ::ₘ f2 ::ₘ a_rem) + {f1} := by
      rw [hfx1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfy1' : fullCycleType y1 = 3 ::ₘ b_rem := by
    rw [hfy, hoyv] at hfy1
    have hc : fullCycleType y1 + {2} = (3 ::ₘ b_rem) + {2} := by
      rw [hfy1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfz1' : fullCycleType z1 = 1 ::ₘ c := by
    rw [hfz1, hfz]; simp only [← Multiset.singleton_add]; abel
  -- Step 2: `lift_opB` at `0 : Fin (d + 1)` (`d + 1 ↦ d + 2`, `f1 + 1 ↦ f1 + 2`, `b ↦ 1 :: b`, `c: 1 ↦ 2`).
  obtain ⟨hxyz2, htr2, hfx2, hfy2, hfz2, hoy2_0, hoz2_0, _, _, _, _⟩ := lift_opB hxyz1 htr1 (0 : Fin (d + 1))
  let t2 := swap (0 : Fin (d + 1)).succ (0 : Fin (d + 2))
  let ty2 := swap (y1 0).succ (0 : Fin (d + 2))
  let x2 := ext0 x1 * ty2
  let y2 := ext0 y1
  let z2 := t2 * ext0 z1
  have hnx1_0 : ¬ (ext0 x1).SameCycle (y1 0).succ 0 := ext0_not_sameCycle_zero x1 (y1 0)
  have hsc_x1_y10_u : x1.SameCycle (y1 0) u.succ := by rw [hy1_0]; exact hsc_x1_u
  have hsc_x2_u : x2.SameCycle (y1 0).succ u.succ.succ :=
    (sameCycle_mul_swap (ext0 x1) hnx1_0 u.succ.succ).mpr (Or.inl ((ext0_sameCycle_succ x1 (y1 0) u.succ).mpr hsc_x1_y10_u))
  have hsc_x2_0 : x2.SameCycle (y1 0).succ 0 :=
    (sameCycle_mul_swap (ext0 x1) hnx1_0 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hnx2_v_y10 : ¬ (ext0 x1).SameCycle (y1 0).succ v.succ.succ := fun hc =>
    hnx1_uv (hsc_x1_y10_u.symm.trans ((ext0_sameCycle_succ x1 (y1 0) v.succ).mp hc))
  have hnx2_v_0 : ¬ (ext0 x1).SameCycle 0 v.succ.succ := fun hc =>
    ext0_not_sameCycle_zero x1 v.succ hc.symm
  have hox2_u : oL x2 u.succ.succ = f1 + 2 := by
    rw [← oL_of_sameCycle hsc_x2_u, oL_mul_swap_left (ext0 x1) hnx1_0, ext0_oL_succ, ext0_oL_zero, hox1_y10]
  have hox2_v : oL x2 v.succ.succ = f2 := by
    rw [oL_mul_swap_other (ext0 x1) hnx2_v_y10 hnx2_v_0, ext0_oL_succ, hox1_v]
  have hnx2_uv : ¬ x2.SameCycle u.succ.succ v.succ.succ := by
    intro hc
    have h2 : x2.SameCycle (y1 0).succ v.succ.succ := hsc_x2_u.trans hc
    rcases (sameCycle_mul_swap (ext0 x1) hnx1_0 v.succ.succ).mp h2 with ha | hb
    · exact hnx2_v_y10 ha
    · exact hnx2_v_0 hb
  have hfx2' : fullCycleType x2 = (f1 + 2) ::ₘ f2 ::ₘ a_rem := by
    rw [hfx1', hox1_y10] at hfx2
    have hc : fullCycleType x2 + {f1 + 1} = ((f1 + 2) ::ₘ f2 ::ₘ a_rem) + {f1 + 1} := by
      rw [hfx2]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfy2' : fullCycleType y2 = 3 ::ₘ 1 ::ₘ b_rem := by
    rw [hfy2, hfy1']; simp only [← Multiset.singleton_add]; abel
  have hfz2' : fullCycleType z2 = 2 ::ₘ c := by
    rw [hfz1', hoz1_0] at hfz2
    have hc : fullCycleType z2 + {1} = (2 ::ₘ c) + {1} := by
      rw [hfz2]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hz2_ss : ∀ i : Fin d, z2 i.succ.succ = (z i).succ.succ := fun i => by
    have hne1 : (z i).succ.succ ≠ (0 : Fin (d + 1)).succ := fun h => Fin.succ_ne_zero (z i) (Fin.succ_injective _ h)
    have hne0 : (z i).succ.succ ≠ 0 := Fin.succ_ne_zero _
    simp only [z2, z1, t2, Perm.mul_apply, ext0_succ, swap_apply_of_ne_of_ne hne1 hne0]
  have hz2_u : z2 u.succ.succ = v.succ.succ := by rw [hz2_ss u, hzu]
  have hz2_v : z2 v.succ.succ = u.succ.succ := by rw [hz2_ss v, hzv]
  have huv2 : u.succ.succ ≠ v.succ.succ := fun h => huv (Fin.succ_injective _ (Fin.succ_injective _ h))
  have hw2_ex : has_z1 = true → ∃ w : Fin (d + 2), z2 w = w ∧ x2.SameCycle w u.succ.succ := by
    intro hz1; rcases hw_ex hz1 with ⟨w, hzw, hwxu⟩
    refine ⟨w.succ.succ, by rw [hz2_ss w, hzw], ?_⟩
    have h1 : x1.SameCycle w.succ u.succ := by
      have hsc_w : x1.SameCycle (y v).succ w.succ :=
        (sameCycle_mul_swap (ext0 x) hnx0 w.succ).mpr (Or.inl ((ext0_sameCycle_succ x (y v) w).mpr (hxyv_sc.trans hwxu.symm)))
      exact hsc_w.symm.trans hsc_x1_u
    have h2 : x2.SameCycle (y1 0).succ w.succ.succ :=
      (sameCycle_mul_swap (ext0 x1) hnx1_0 w.succ.succ).mpr (Or.inl ((ext0_sameCycle_succ x1 (y1 0) w.succ).mpr (hsc_x1_y10_u.trans h1.symm)))
    exact h2.symm.trans hsc_x2_u
  refine ⟨⟨x2, y2, z2, u.succ.succ, v.succ.succ, hxyz2, htr2, hfx2', hfy2', hfz2',
    hz2_u, hz2_v, huv2, hox2_u, hox2_v, hnx2_uv, hw2_ex⟩, ?_⟩
  -- Step 3: `lift_opW` at `0 : Fin (d + 2)` (`d + 2 ↦ d + 3`, `f1 + 2 ↦ f1 + 3`, `b: 1 ↦ 2`, `c ↦ 1 :: c`).
  have hy2_0 : y2 0 = 0 := ext0_zero y1
  have hsc_x2_0u : x2.SameCycle 0 u.succ.succ := hsc_x2_0.symm.trans hsc_x2_u
  have hox2_y20 : oL x2 (y2 0) = f1 + 2 := by rw [hy2_0, oL_of_sameCycle hsc_x2_0u, hox2_u]
  obtain ⟨hxyz3, htr3, hfx3, hfy3, hfz3, hoy3_0, hoz3_0, _, _, _, _⟩ := lift_opW hxyz2 htr2 (0 : Fin (d + 2))
  let t3 := swap (0 : Fin (d + 2)).succ (0 : Fin (d + 3))
  let ty3 := swap (y2 0).succ (0 : Fin (d + 3))
  let x3 := ext0 x2 * ty3
  let y3 := ext0 y2 * t3
  let z3 := ext0 z2
  have hnx2_0 : ¬ (ext0 x2).SameCycle (y2 0).succ 0 := ext0_not_sameCycle_zero x2 (y2 0)
  have hsc_x2_y20_u : x2.SameCycle (y2 0) u.succ.succ := by rw [hy2_0]; exact hsc_x2_0u
  have hsc_x3_u : x3.SameCycle (y2 0).succ u.succ.succ.succ :=
    (sameCycle_mul_swap (ext0 x2) hnx2_0 u.succ.succ.succ).mpr
      (Or.inl ((ext0_sameCycle_succ x2 (y2 0) u.succ.succ).mpr hsc_x2_y20_u))
  have hnx3_v_y20 : ¬ (ext0 x2).SameCycle (y2 0).succ v.succ.succ.succ := fun hc =>
    hnx2_uv (hsc_x2_y20_u.symm.trans ((ext0_sameCycle_succ x2 (y2 0) v.succ.succ).mp hc))
  have hnx3_v_0 : ¬ (ext0 x2).SameCycle 0 v.succ.succ.succ := fun hc =>
    ext0_not_sameCycle_zero x2 v.succ.succ hc.symm
  have hox3_u : oL x3 u.succ.succ.succ = f1 + 3 := by
    rw [← oL_of_sameCycle hsc_x3_u, oL_mul_swap_left (ext0 x2) hnx2_0, ext0_oL_succ, ext0_oL_zero, hox2_y20]
  have hox3_v : oL x3 v.succ.succ.succ = f2 := by
    rw [oL_mul_swap_other (ext0 x2) hnx3_v_y20 hnx3_v_0, ext0_oL_succ, hox2_v]
  have hnx3_uv : ¬ x3.SameCycle u.succ.succ.succ v.succ.succ.succ := by
    intro hc
    have h2 : x3.SameCycle (y2 0).succ v.succ.succ.succ := hsc_x3_u.trans hc
    rcases (sameCycle_mul_swap (ext0 x2) hnx2_0 v.succ.succ.succ).mp h2 with ha | hb
    · exact hnx3_v_y20 ha
    · exact hnx3_v_0 hb
  have hfx3' : fullCycleType x3 = (f1 + 3) ::ₘ f2 ::ₘ a_rem := by
    rw [hfx2', hox2_y20] at hfx3
    have hc : fullCycleType x3 + {f1 + 2} = ((f1 + 3) ::ₘ f2 ::ₘ a_rem) + {f1 + 2} := by
      rw [hfx3]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfy3' : fullCycleType y3 = 3 ::ₘ 2 ::ₘ b_rem := by
    rw [hfy2', hoy2_0] at hfy3
    have hc : fullCycleType y3 + {1} = (3 ::ₘ 2 ::ₘ b_rem) + {1} := by
      rw [hfy3]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfz3' : fullCycleType z3 = 1 ::ₘ 2 ::ₘ c := by
    rw [hfz3, hfz2']; simp only [← Multiset.singleton_add]; abel
  -- Step 4: `lift_opA` at `0 : Fin (d + 3)` (`d + 3 ↦ d + 4`, `a ↦ 1 :: a`, `b: 2 ↦ 3`, `c: 1 ↦ 2`).
  obtain ⟨hxyz4, htr4, hfx4, hfy4, hfz4, _, _, _, _⟩ := lift_opA hxyz3 htr3 (0 : Fin (d + 3))
  let t4 := swap (0 : Fin (d + 3)).succ (0 : Fin (d + 4))
  let x4 := t4 * ext0 x3 * t4
  let y4 := t4 * ext0 y3
  let z4 := ext0 z3 * t4
  have hfx4' : fullCycleType x4 = (f1 + 3) ::ₘ f2 ::ₘ 1 ::ₘ a_rem := by
    rw [hfx4, hfx3']; simp only [← Multiset.singleton_add]; abel
  have hfy4' : fullCycleType y4 = 3 ::ₘ 3 ::ₘ b_rem := by
    rw [hfy3', hoy3_0, hoy2_0] at hfy4
    have hc : fullCycleType y4 + {2} = (3 ::ₘ 3 ::ₘ b_rem) + {2} := by
      rw [hfy4]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfz4' : fullCycleType z4 = 2 ::ₘ 2 ::ₘ c := by
    rw [hfz3', hoz3_0] at hfz4
    have hc : fullCycleType z4 + {1} = (2 ::ₘ 2 ::ₘ c) + {1} := by
      rw [hfz4]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have ht4_fix : ∀ i : Fin (d + 2), t4 i.succ.succ = i.succ.succ := fun i => by
    have h1 : i.succ.succ ≠ (0 : Fin (d + 3)).succ := fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
    have h2 : i.succ.succ ≠ 0 := Fin.succ_ne_zero _
    exact swap_apply_of_ne_of_ne h1 h2
  have hz4_ss : ∀ i : Fin (d + 2), z4 i.succ.succ = (z2 i).succ.succ := fun i => by
    simp only [z4, z3, Perm.mul_apply, ht4_fix i, ext0_succ]
  -- Conjugation by `t4` preserves `oL` and `SameCycle` for `i.succ.succ` (fixed by `t4`):
  have ht4_inv : t4⁻¹ = t4 := by simp [t4]
  have ht4_sq : ∀ p, t4 (t4 p) = p := fun p => by simp [t4]
  have hx4_zpow : ∀ k : ℤ, x4 ^ k = t4 * (ext0 x3) ^ k * t4 := fun k => by
    have h1 : x4 = t4 * ext0 x3 * t4⁻¹ := by rw [ht4_inv]
    rw [h1, conj_zpow, ht4_inv]
  have hx4_conj : ∀ a b : Fin (d + 3),
      x4.SameCycle (t4 a.succ) (t4 b.succ) ↔ x3.SameCycle a b := fun a b => by
    constructor
    · rintro ⟨k, hk⟩
      rw [hx4_zpow, Perm.mul_apply, Perm.mul_apply, ht4_sq] at hk
      exact (ext0_sameCycle_succ x3 a b).mp ⟨k, t4.injective hk⟩
    · intro hsc
      rcases (ext0_sameCycle_succ x3 a b).mpr hsc with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hx4_zpow, Perm.mul_apply, Perm.mul_apply, ht4_sq, hk]
  have hx4_oL : ∀ a : Fin (d + 3), oL x4 (t4 a.succ) = oL x3 a := fun a => by
    have hbij : (orbSet x4 (t4 a.succ)).card = (orbSet (ext0 x3) a.succ).card := by
      refine Finset.card_bij (fun p _ => t4 p) ?_ ?_ ?_
      · intro p hp; rw [mem_orbSet] at hp ⊢
        rcases hp with ⟨k, hk⟩; refine ⟨k, ?_⟩
        rw [hx4_zpow, Perm.mul_apply, Perm.mul_apply, ht4_sq] at hk
        have h := congrArg t4 hk; rwa [ht4_sq] at h
      · intro p1 _ p2 _ h; exact t4.injective h
      · intro q hq; refine ⟨t4 q, ?_, ht4_sq q⟩
        rw [mem_orbSet] at hq ⊢
        rcases hq with ⟨k, hk⟩; refine ⟨k, ?_⟩
        rw [hx4_zpow, Perm.mul_apply, Perm.mul_apply, ht4_sq, hk]
    change (orbSet x4 (t4 a.succ)).card = oL x3 a
    rw [hbij]; exact ext0_oL_succ x3 a
  let u4 : Fin (d + 4) := u.succ.succ.succ.succ
  let v4 : Fin (d + 4) := v.succ.succ.succ.succ
  have hox4_u : oL x4 u4 = f1 + 3 := by
    have h := hx4_oL u.succ.succ.succ; rw [ht4_fix u.succ.succ] at h; rw [h, hox3_u]
  have hox4_v : oL x4 v4 = f2 := by
    have h := hx4_oL v.succ.succ.succ; rw [ht4_fix v.succ.succ] at h; rw [h, hox3_v]
  have hnx4_uv : ¬ x4.SameCycle u4 v4 := by
    have h := hx4_conj u.succ.succ.succ v.succ.succ.succ
    rw [ht4_fix u.succ.succ, ht4_fix v.succ.succ] at h; rw [h]; exact hnx3_uv
  refine ⟨x4, y4, z4, u4, v4, hxyz4, htr4, hfx4', hfy4', hfz4',
    by rw [hz4_ss u.succ.succ, hz2_u], by rw [hz4_ss v.succ.succ, hz2_v],
    fun h => huv2 (Fin.succ_injective _ (Fin.succ_injective _ h)),
    hox4_u, hox4_v, hnx4_uv, ?_⟩
  intro hz1; rcases hw_ex hz1 with ⟨w, hzw, hwxu⟩
  have hw2_sc : x2.SameCycle w.succ.succ u.succ.succ := by
    have h1 : x1.SameCycle w.succ u.succ := by
      have hsc_w : x1.SameCycle (y v).succ w.succ :=
        (sameCycle_mul_swap (ext0 x) hnx0 w.succ).mpr (Or.inl ((ext0_sameCycle_succ x (y v) w).mpr (hxyv_sc.trans hwxu.symm)))
      exact hsc_w.symm.trans hsc_x1_u
    have h2 : x2.SameCycle (y1 0).succ w.succ.succ :=
      (sameCycle_mul_swap (ext0 x1) hnx1_0 w.succ.succ).mpr (Or.inl ((ext0_sameCycle_succ x1 (y1 0) w.succ).mpr (hsc_x1_y10_u.trans h1.symm)))
    exact h2.symm.trans hsc_x2_u
  have hw3_sc : x3.SameCycle w.succ.succ.succ u.succ.succ.succ := by
    have h2 : x3.SameCycle (y2 0).succ w.succ.succ.succ :=
      (sameCycle_mul_swap (ext0 x2) hnx2_0 w.succ.succ.succ).mpr
        (Or.inl ((ext0_sameCycle_succ x2 (y2 0) w.succ.succ).mpr (hsc_x2_y20_u.trans hw2_sc.symm)))
    exact h2.symm.trans hsc_x3_u
  refine ⟨w.succ.succ.succ.succ, by rw [hz4_ss w.succ.succ, hz2_ss w, hzw], ?_⟩
  have h := hx4_conj w.succ.succ.succ u.succ.succ.succ
  rw [ht4_fix w.succ.succ, ht4_fix u.succ.succ] at h; exact h.mpr hw3_sc

private lemma lift_31_split {d f1 f2 : ℕ} {a_rem b c : Multiset ℕ} {has_z1 : Bool}
    (h : HasSep2Z d f1 f2 a_rem b c has_z1) :
    HasSep2Z (d + 4) (f1 + 3) (f2 + 1) a_rem (3 ::ₘ 1 ::ₘ b) (2 ::ₘ 2 ::ₘ c) has_z1 := by
  have h1 := (lift_31_and_33_from_y2 (lift_subdivide_2cycle_y2 h)).1
  exact hasSep2Z_cast (by omega : d + 2 + 2 = d + 4) (by simpa [Nat.add_assoc] using h1)

private lemma lift_33_s1_split {d f1 f2 : ℕ} {a_rem b c : Multiset ℕ} {has_z1 : Bool}
    (h : HasSep2Z d f1 f2 a_rem b c has_z1) :
    HasSep2Z (d + 6) (f1 + 4) (f2 + 1) (1 ::ₘ a_rem) (3 ::ₘ 3 ::ₘ b) (2 ::ₘ 2 ::ₘ 2 ::ₘ c) has_z1 := by
  have h1 := (lift_31_and_33_from_y2 (lift_subdivide_2cycle_y2 h)).2
  exact hasSep2Z_cast (by omega : d + 2 + 4 = d + 6) (by simpa [Nat.add_assoc] using h1)

private lemma lift_31_split_iter (k : ℕ) :
    ∀ {d f1 f2 : ℕ} {a_rem b c : Multiset ℕ} {has_z1 : Bool},
      HasSep2Z d f1 f2 a_rem b c has_z1 →
      HasSep2Z (d + 4 * k) (f1 + 3 * k) (f2 + k) a_rem
        (Multiset.replicate k 3 + Multiset.replicate k 1 + b)
        (Multiset.replicate (2 * k) 2 + c) has_z1 := by
  induction k with
  | zero => intro d f1 f2 a_rem b c has_z1 h; simpa using h
  | succ m ih =>
    intro d f1 f2 a_rem b c has_z1 h
    have h1 := lift_31_split (ih h)
    refine hasSep2Z_cast (by omega : d + 4 * m + 4 = d + 4 * (m + 1)) ?_
    have hf1 : f1 + 3 * m + 3 = f1 + 3 * (m + 1) := by omega
    have hf2 : f2 + m + 1 = f2 + (m + 1) := by omega
    rw [hf1, hf2] at h1
    have hb : 3 ::ₘ 1 ::ₘ (Multiset.replicate m 3 + Multiset.replicate m 1 + b) =
        Multiset.replicate (m + 1) 3 + Multiset.replicate (m + 1) 1 + b := by
      rw [Multiset.replicate_succ, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
    have hc : 2 ::ₘ 2 ::ₘ (Multiset.replicate (2 * m) 2 + c) =
        Multiset.replicate (2 * (m + 1)) 2 + c := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, Multiset.replicate_succ, Multiset.replicate_succ]
      simp only [← Multiset.singleton_add]; abel
    rw [hb, hc] at h1; exact h1

private lemma lift_33_s1_split_iter (k : ℕ) :
    ∀ {d f1 f2 : ℕ} {a_rem b c : Multiset ℕ} {has_z1 : Bool},
      HasSep2Z d f1 f2 a_rem b c has_z1 →
      HasSep2Z (d + 6 * k) (f1 + 4 * k) (f2 + k)
        (Multiset.replicate k 1 + a_rem)
        (Multiset.replicate (2 * k) 3 + b)
        (Multiset.replicate (3 * k) 2 + c) has_z1 := by
  induction k with
  | zero => intro d f1 f2 a_rem b c has_z1 h; simpa using h
  | succ m ih =>
    intro d f1 f2 a_rem b c has_z1 h
    have h1 := lift_33_s1_split (ih h)
    refine hasSep2Z_cast (by omega : d + 6 * m + 6 = d + 6 * (m + 1)) ?_
    have hf1 : f1 + 4 * m + 4 = f1 + 4 * (m + 1) := by omega
    have hf2 : f2 + m + 1 = f2 + (m + 1) := by omega
    rw [hf1, hf2] at h1
    have ha : 1 ::ₘ (Multiset.replicate m 1 + a_rem) = Multiset.replicate (m + 1) 1 + a_rem := by
      rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
    have hb : 3 ::ₘ 3 ::ₘ (Multiset.replicate (2 * m) 3 + b) =
        Multiset.replicate (2 * (m + 1)) 3 + b := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, Multiset.replicate_succ, Multiset.replicate_succ]
      simp only [← Multiset.singleton_add]; abel
    have hc : 2 ::ₘ 2 ::ₘ 2 ::ₘ (Multiset.replicate (3 * m) 2 + c) =
        Multiset.replicate (3 * (m + 1)) 2 + c := by
      rw [show 3 * (m + 1) = 3 * m + 3 by omega, Multiset.replicate_succ, Multiset.replicate_succ, Multiset.replicate_succ]
      simp only [← Multiset.singleton_add]; abel
    rw [ha, hb, hc] at h1; exact h1

/-- Concrete 3-dart base map `base_d3_12`: `a = (2, 1)`, `b = (3)`, `c = (1, 2)`, `HasSep2Z ... true`. -/
private lemma base_d3_12 :
    HasSep2Z 3 2 1 0 ({3} : Multiset ℕ) (1 ::ₘ ({2} : Multiset ℕ)) true := by
  let x : Perm (Fin 3) := formPermProd [[0, 1]]
  let y : Perm (Fin 3) := formPermProd [[0, 2, 1]]
  let z : Perm (Fin 3) := formPermProd [[0, 2]]
  let fx : Fin 3 → Fin 3 | 0 => 1 | 1 => 0 | 2 => 2
  let fy : Fin 3 → Fin 3 | 0 => 2 | 1 => 0 | 2 => 1
  let fz : Fin 3 → Fin 3 | 0 => 2 | 1 => 1 | 2 => 0
  let paths : Fin 3 → List Bool | 0 => [] | 1 => [false, false] | 2 => [false]
  have hfxv : ∀ v : Fin 3, x v = fx v := fun v => by fin_cases v <;> decide
  have hfyv : ∀ v : Fin 3, y v = fy v := fun v => by fin_cases v <;> decide
  have hfzv : ∀ v : Fin 3, z v = fz v := fun v => by fin_cases v <;> decide
  have ⟨hxyz, htr⟩ := mkBaseTrans (by omega : 0 < 3) x y z fy fz fx paths hfyv hfzv hfxv (by decide) (by decide)
  have hfx : fullCycleType x = 2 ::ₘ 1 ::ₘ 0 := by
    have h := fullCycleType_of_formPermProd x [[0, 1]] rfl (by decide) (by decide) (by decide)
    rw [h]; rfl
  have hfy : fullCycleType y = ({3} : Multiset ℕ) := by
    have h := fullCycleType_of_formPermProd y [[0, 2, 1]] rfl (by decide) (by decide) (by decide)
    rw [h]; rfl
  have hfz : fullCycleType z = 1 ::ₘ ({2} : Multiset ℕ) := by
    have h := fullCycleType_of_formPermProd z [[0, 2]] rfl (by decide) (by decide) (by decide)
    rw [h]; change 2 ::ₘ {1} = 1 ::ₘ {2}; simp only [← Multiset.singleton_add]; abel
  have hox0 : oL x 0 = 2 :=
    (mkBaseOrbit x fx hfxv 0 2 (by omega) (by decide) (by decide)).1
  have hox2 : oL x 2 = 1 := (oL_eq_one_iff x 2).mpr (hfxv 2)
  have hnx02 : ¬ x.SameCycle 0 2 := fun h => by
    have := oL_of_sameCycle h; omega
  have hsc10 : x.SameCycle 1 0 := ⟨1, by rw [zpow_one]; exact hfxv 1⟩
  exact ⟨x, y, z, 0, 2, hxyz, htr, hfx, hfy, hfz, hfzv 0, hfzv 2,
    by decide, hox0, hox2, hnx02, fun _ => ⟨1, hfzv 1, hsc10⟩⟩

/-- Convert `HasSep2Z ... true` into a swapped `HasFaceAtGen` at the black `1`-vertex on face `f1`. -/
private lemma hasSep2Z_to_faceAtGen_z1 {d f1 f2 : ℕ} {a_rem b c' : Multiset ℕ}
    (h : HasSep2Z d f1 f2 a_rem b (1 ::ₘ c') true) :
    HasFaceAtGen d f1 1 (f1 ::ₘ f2 ::ₘ a_rem) (1 ::ₘ c') b := by
  rcases h with ⟨x, y, z, u, _, hxyz, htr, hfx, hfy, hfz, _, _, _, hoxu, _, _, hw_ex⟩
  rcases hw_ex rfl with ⟨w, hzw, hwxu⟩
  have hxyw : x (y w) = w := by
    have h1 := congrArg (fun p : Perm (Fin d) => p w) hxyz
    simp only [Perm.mul_apply, Perm.one_apply, hzw] at h1; exact h1
  have hox_yw : oL x (y w) = f1 := by
    have hsc : x.SameCycle (y w) w := ⟨1, by rw [zpow_one]; exact hxyw⟩
    rw [oL_of_sameCycle (hsc.trans hwxu), hoxu]
  have hozw : oL z w = 1 := (oL_eq_one_iff z w).mpr hzw
  exact hasFaceAtGen_of_black_corner x y z w hxyz htr hfx hfy hfz hozw hox_yw

private lemma split_one_bin_3 {need sp b1 e : ℕ} (hle : need ≤ sp + b1 + e) :
    ∃ s1 o1 e1 : ℕ, s1 ≤ sp ∧ o1 ≤ b1 ∧ e1 ≤ e ∧ s1 + o1 + e1 = need := by
  refine ⟨min sp need, min b1 (need - min sp need), need - min sp need - min b1 (need - min sp need),
    ?_, ?_, ?_, ?_⟩ <;> omega

private lemma build_d3_12_lifted (si oi ei : ℕ) :
    HasFaceAtGen (3 + 2 * ei + 4 * oi + 6 * si) (2 + ei + 3 * oi + 4 * si) 1
      ((2 + ei + 3 * oi + 4 * si) ::ₘ (1 + ei + oi + si) ::ₘ Multiset.replicate si 1)
      (1 ::ₘ Multiset.replicate (1 + ei + 2 * oi + 3 * si) 2)
      (Multiset.replicate (1 + 2 * si + oi) 3 + Multiset.replicate ei 2 + Multiset.replicate oi 1) := by
  have h1 := lift_subdivide_2cycle_iter ei base_d3_12
  have h2 := lift_31_split_iter oi h1
  have h3 := lift_33_s1_split_iter si h2
  have h4 : HasSep2Z (3 + 2 * ei + 4 * oi + 6 * si) (2 + ei + 3 * oi + 4 * si) (1 + ei + oi + si)
      (Multiset.replicate si 1)
      (Multiset.replicate (1 + 2 * si + oi) 3 + Multiset.replicate ei 2 + Multiset.replicate oi 1)
      (1 ::ₘ Multiset.replicate (1 + ei + 2 * oi + 3 * si) 2) true := by
    have ha_eq : Multiset.replicate si 1 + (0 : Multiset ℕ) = Multiset.replicate si 1 := by simp
    have hb_eq : Multiset.replicate (2 * si) 3 + (Multiset.replicate oi 3 + Multiset.replicate oi 1 +
        (Multiset.replicate ei 2 + ({3} : Multiset ℕ))) =
        Multiset.replicate (1 + 2 * si + oi) 3 + Multiset.replicate ei 2 + Multiset.replicate oi 1 := by
      rw [show 1 + 2 * si + oi = (2 * si + oi) + 1 by omega,
        Multiset.replicate_succ, Multiset.replicate_add]
      simp only [← Multiset.singleton_add]; abel
    have hc_eq : Multiset.replicate (3 * si) 2 + (Multiset.replicate (2 * oi) 2 +
        (Multiset.replicate ei 2 + (1 ::ₘ ({2} : Multiset ℕ)))) =
        1 ::ₘ Multiset.replicate (1 + ei + 2 * oi + 3 * si) 2 := by
      rw [show 1 + ei + 2 * oi + 3 * si = 3 * si + (2 * oi + (ei + 1)) by omega,
        Multiset.replicate_add, Multiset.replicate_add, Multiset.replicate_succ]
      simp only [← Multiset.singleton_add]; abel
    rw [ha_eq, hb_eq, hc_eq] at h3
    exact h3
  exact hasSep2Z_to_faceAtGen_z1 h4

private lemma build_small_pq_tail {st ot et : ℕ} (hne : st + ot + et ≠ 0) :
    HasMultiTree (6 * st + 4 * ot + 2 * et)
      (1 ::ₘ 1 ::ₘ Multiset.replicate (3 * st + 2 * ot + et - 1) 2)
      (Multiset.replicate (2 * st + ot) 3 + Multiset.replicate et 2 + Multiset.replicate ot 1) := by
  let dT := 6 * st + 4 * ot + 2 * et
  let c2T := 3 * st + 2 * ot + et - 1
  let bT : Multiset ℕ := 1 ::ₘ 1 ::ₘ Multiset.replicate c2T 2
  let cT : Multiset ℕ := Multiset.replicate (2 * st + ot) 3 + Multiset.replicate et 2 + Multiset.replicate ot 1
  have hbT_sum : bT.sum = dT := by simp [bT, dT, c2T]; clear * - hne; omega
  have hcT_sum : cT.sum = dT := by simp [cT, dT]; clear * -; omega
  have hbT_card : bT.card = c2T + 2 := by simp [bT]
  have hcT_card : cT.card = 2 * st + 2 * ot + et := by simp [cT]; clear * -; omega
  have hgcdT : (bT + cT).gcd = 1 := multiset_gcd_eq_one_of_mem_one (by simp [bT])
  exact universal_multiTree (bT.card + cT.card) rfl (by simp)
    (by intro h0; have := congrArg Multiset.card h0; simp at this; clear * - hne this; omega)
    (by intro v hv; simp only [Multiset.mem_cons, Multiset.mem_replicate] at hv
        rcases hv with rfl | rfl | ⟨_, rfl⟩ <;> decide)
    (by intro v hv; simp only [Multiset.mem_add, Multiset.mem_replicate] at hv
        rcases hv with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> decide)
    hbT_sum hcT_sum (by rw [hgcdT, one_mul, hbT_card, hcT_card]; clear * - hne; omega)

/-- Complete `c_pure2` small-`(p + q)` theorem (`p + q ≤ sp + b1 + e + 2`):
    glues two lifted copies of `base_d3_12` (with optional multi-tree tail) on their black `1`-vertices. -/
private lemma realizable_h1_c_pure2_small_pq {d' p q t sp b1 e : ℕ}
    (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hb1 : 1 ≤ b1) (he : 1 ≤ e)
    (hd' : d' = 6 * sp + 4 * b1 + 2 * e + 6)
    (ha_sum : p + q + t + sp = d')
    (hpq_le : p + q ≤ sp + b1 + e + 2) :
    ∃ x y z : Perm (Fin d'),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate sp 1 ∧
      fullCycleType y = Multiset.replicate (2 * sp + b1 + 2) 3 + Multiset.replicate e 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate (3 * sp + 2 * b1 + e + 3) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := And.intro hb1 he
  rcases split_one_bin_3 (need := p - 1) (sp := sp) (b1 := b1) (e := e) (by clear * - hp2 hq3 hpq_le; omega) with
    ⟨s1, o1, e1, hs1, ho1, he1, h1_sum⟩
  rcases split_one_bin_3 (need := q - 1) (sp := sp - s1) (b1 := b1 - o1) (e := e - e1)
      (by clear * - hp2 hq3 hpq_le hs1 ho1 he1 h1_sum; omega) with
    ⟨s2, o2, e2, hs2, ho2, he2, h2_sum⟩
  obtain ⟨st, hs_sum⟩ : ∃ st, s1 + s2 + st = sp := ⟨sp - s1 - s2, by clear * - hs1 hs2; omega⟩
  obtain ⟨ot, ho_sum⟩ : ∃ ot, o1 + o2 + ot = b1 := ⟨b1 - o1 - o2, by clear * - ho1 ho2; omega⟩
  obtain ⟨et, he_sum⟩ : ∃ et, e1 + e2 + et = e := ⟨e - e1 - e2, by clear * - he1 he2; omega⟩
  have hM1 := build_d3_12_lifted s1 o1 e1
  have hM2 := build_d3_12_lifted s2 o2 e2
  have hf1_p : 1 + e1 + o1 + s1 = p := by clear * - hp2 h1_sum; omega
  have hf2_q : 1 + e2 + o2 + s2 = q := by clear * - hq3 h2_sum; omega
  rw [hf1_p] at hM1; rw [hf2_q] at hM2
  by_cases htail : st + ot + et = 0
  · have hgl := glue_faceAtGen_faceAtGen hM1 hM2
    have hreal := hasFaceAtGen_to_realizable_swap hgl
    refine realizable_cast (by clear * - hd' hs_sum ho_sum he_sum htail; omega :
      (3 + 2 * e1 + 4 * o1 + 6 * s1) + (3 + 2 * e2 + 4 * o2 + 6 * s2) = d') ?_
    rcases hreal with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx]
      have ht_eq : (2 + e1 + 3 * o1 + 4 * s1) + (2 + e2 + 3 * o2 + 4 * s2) = t := by
        clear * - hd' ha_sum hs_sum ho_sum he_sum hf1_p hf2_q htail; omega
      rw [ht_eq, show sp = s1 + s2 by clear * - hs_sum htail; omega, Multiset.replicate_add]
      simp only [← Multiset.singleton_add]; abel
    · rw [hfy]
      rw [show 2 * sp + b1 + 2 = (1 + 2 * s1 + o1) + (1 + 2 * s2 + o2) by clear * - hs_sum ho_sum htail; omega,
        show e = e1 + e2 by clear * - he_sum htail; omega,
        show b1 = o1 + o2 by clear * - ho_sum htail; omega]
      simp only [Multiset.replicate_add]; abel
    · rw [hfz, show (1 + 1 : ℕ) = 2 from rfl]
      rw [show 3 * sp + 2 * b1 + e + 3 = ((1 + e1 + 2 * o1 + 3 * s1) + (1 + e2 + 2 * o2 + 3 * s2)) + 1 by
          clear * - hs_sum ho_sum he_sum htail; omega,
        Multiset.replicate_succ]
      simp only [Multiset.replicate_add, ← Multiset.singleton_add]
  · have hMT := build_small_pq_tail htail
    have hkT : (1 ::ₘ 1 ::ₘ Multiset.replicate (3 * st + 2 * ot + et - 1) 2).card +
        (Multiset.replicate (2 * st + ot) 3 + Multiset.replicate et 2 + Multiset.replicate ot 1).card - 1 =
        5 * st + 4 * ot + 2 * et := by
      simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]
      clear * - htail; omega
    have hM1T := glue_faceAtGen_multiTree_keep_white (w₂ := 1) (w₃ := 1) hkT hM1 hMT
    have hgl := glue_faceAtGen_faceAtGen hM1T hM2
    have hreal := hasFaceAtGen_to_realizable_swap hgl
    refine realizable_cast (by clear * - hd' hs_sum ho_sum he_sum; omega :
      (3 + 2 * e1 + 4 * o1 + 6 * s1 + (6 * st + 4 * ot + 2 * et)) + (3 + 2 * e2 + 4 * o2 + 6 * s2) = d') ?_
    rcases hreal with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx]
      have ht_eq : (2 + e1 + 3 * o1 + 4 * s1 + (5 * st + 4 * ot + 2 * et)) +
          (2 + e2 + 3 * o2 + 4 * s2) = t := by
        clear * - hd' ha_sum hs_sum ho_sum he_sum hf1_p hf2_q; omega
      have hdt_k : 6 * st + 4 * ot + 2 * et - (5 * st + 4 * ot + 2 * et) = st := by clear * -; omega
      rw [ht_eq, hdt_k, show sp = s1 + st + s2 by clear * - hs_sum; omega,
        Multiset.replicate_add, Multiset.replicate_add]
      simp only [← Multiset.singleton_add]; abel
    · rw [hfy]
      rw [show 2 * sp + b1 + 2 = (1 + 2 * s1 + o1) + (2 * st + ot) + (1 + 2 * s2 + o2) by
          clear * - hs_sum ho_sum; omega,
        show e = e1 + et + e2 by clear * - he_sum; omega,
        show b1 = o1 + ot + o2 by clear * - ho_sum; omega]
      simp only [Multiset.replicate_add]; abel
    · rw [hfz]
      rw [show 3 * sp + 2 * b1 + e + 3 =
          1 + 1 + ((1 + e1 + 2 * o1 + 3 * s1) + (3 * st + 2 * ot + et - 1) + (1 + e2 + 2 * o2 + 3 * s2)) by
          clear * - hs_sum ho_sum he_sum htail; omega]
      simp only [Multiset.replicate_add, Multiset.replicate_succ, ← Multiset.singleton_add]; abel

private lemma d14_662X_val : ∀ v : Fin 14, d14_662X v = d14_662X_fn v := fun v => by fin_cases v <;> decide

private lemma d14_662Y_val : ∀ v : Fin 14, d14_662Y v = d14_662Y_fn v := fun v => by fin_cases v <;> decide

private lemma d14_662Z_val : ∀ v : Fin 14, d14_662Z v = d14_662Z_fn v := fun v => by fin_cases v <;> decide

private lemma d14_662_types :
    fullCycleType d14_662X = 6 ::ₘ 6 ::ₘ ({2} : Multiset ℕ) ∧
    fullCycleType d14_662Y = 2 ::ₘ 2 ::ₘ 1 ::ₘ Multiset.replicate 3 3 ∧
    fullCycleType d14_662Z = Multiset.replicate 7 2 := by
  refine ⟨fullCycleType_of_formPermProd d14_662X [[0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11], [12, 13]] rfl
      (by decide) (by decide) (by decide), ?_, ?_⟩
  · have h := fullCycleType_of_formPermProd d14_662Y [[0, 2, 11], [1, 10, 6], [3, 5, 13], [4, 12], [7, 9]] rfl
      (by decide) (by decide) (by decide)
    rw [h]; change 3 ::ₘ 3 ::ₘ 3 ::ₘ 2 ::ₘ 2 ::ₘ {1} = _
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, ← Multiset.singleton_add]; abel
  · have h := fullCycleType_of_formPermProd d14_662Z [[0, 3], [1, 11], [2, 6], [4, 13], [5, 12], [7, 10], [8, 9]] rfl
      (by decide) (by decide) (by decide)
    rw [h]; change 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ {2} = _
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, ← Multiset.singleton_add]; abel

private lemma iter_congr {α : Type*} {f g : α → α} (h : ∀ v, f v = g v) :
    ∀ n v, (f^[n]) v = (g^[n]) v
  | 0, _ => rfl
  | n + 1, v => by simp only [Function.iterate_succ_apply', iter_congr h n, h]

/-- `HasSep2Z` wrapper on `d14_662` (`u = 1, v = 11`: separating `2`-cycle `(1, 11)` of `z`
    between the two `6`-cycles of `x`). -/
private lemma base_d14_662_sep :
    HasSep2Z 14 6 6 ({2} : Multiset ℕ) (2 ::ₘ 2 ::ₘ 1 ::ₘ Multiset.replicate 3 3)
      (Multiset.replicate 7 2) false := by
  have ⟨hxyz, htr⟩ := mkBaseTrans (by omega : 0 < 14) d14_662X d14_662Y d14_662Z
    d14_662Y_fn d14_662Z_fn d14_662X_fn d14_662Path d14_662Y_val d14_662Z_val d14_662X_val
    (by decide) (by decide)
  rcases d14_662_types with ⟨hX, hY, hZ⟩
  have horb1 := mkBaseOrbit d14_662X d14_662X_fn d14_662X_val 1 6 (by omega) (by decide) (by decide)
  have hox1 : oL d14_662X 1 = 6 := horb1.1
  have hox11 : oL d14_662X 11 = 6 :=
    (mkBaseOrbit d14_662X d14_662X_fn d14_662X_val 11 6 (by omega) (by decide) (by decide)).1
  have hnx : ¬ d14_662X.SameCycle 1 11 := by
    intro hsc
    have hm : (11 : Fin 14) ∈ orbSet d14_662X 1 := mem_orbSet.mpr hsc
    rw [horb1.2, Finset.mem_image] at hm
    rcases hm with ⟨k, _, hk⟩
    rw [iter_congr d14_662X_val] at hk
    have hne : ∀ j : Fin 6, (d14_662X_fn^[j.val]) 1 ≠ 11 := by decide
    exact hne k hk
  exact ⟨d14_662X, d14_662Y, d14_662Z, 1, 11, hxyz, htr, hX, hY, hZ,
    d14_662Z_val 1, d14_662Z_val 11, by decide, hox1, hox11, hnx, fun h => by cases h⟩

/-- Closes the `p = 2, sp = 0, b1 = 1, q = t = e + 4` (`e ≥ 2`) infinite family in `c_pure2`. -/
private lemma realizable_h1_c_pure2_p2_m1 {e : ℕ} (he2 : 2 ≤ e) :
    ∃ x y z : Perm (Fin (2 * e + 10)),
      fullCycleType x = 2 ::ₘ (e + 4) ::ₘ ({e + 4} : Multiset ℕ) ∧
      fullCycleType y = Multiset.replicate 3 3 + Multiset.replicate e 2 + ({1} : Multiset ℕ) ∧
      fullCycleType z = Multiset.replicate (e + 5) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h1 := lift_subdivide_2cycle_iter (e - 2) base_d14_662_sep
  rcases h1 with ⟨x, y, z, _, _, hxyz, htr, hfx, hfy, hfz, _, _, _, _, _, _, _⟩
  refine realizable_cast (by omega : 14 + 2 * (e - 2) = 2 * e + 10) ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show 6 + (e - 2) = e + 4 by omega]; simp only [← Multiset.singleton_add]; abel
  · rw [hfy]
    have he_rep : Multiset.replicate e 2 = Multiset.replicate (e - 2) 2 + 2 ::ₘ ({2} : Multiset ℕ) := by
      rw [show e = (e - 2) + 1 + 1 by omega, Multiset.replicate_succ, Multiset.replicate_succ]
      simp only [← Multiset.singleton_add]; abel
    rw [he_rep]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, show e + 5 = (e - 2) + 7 by omega, Multiset.replicate_add]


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

/-- Add 1 loop on `fp` onto the head of `bB` (derived via `rot` + `swap_pq`!). -/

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


-- =====================================================================
-- Section 3D: `HasC2Theta (r = 0)` Pure-2 Engine and Master `c3 ≤ s`
-- =====================================================================

private lemma HasC2Theta.toRealizable_r0 {d p q t s h1 h2 : ℕ}
    {bA bB bC bP bQ bT : List ℕ} {b c : Multiset ℕ}
    (hb : h1 ::ₘ h2 ::ₘ ((bA ++ bB ++ bC ++ bP ++ bQ ++ bT : List ℕ) : Multiset ℕ) = b)
    (hc : Multiset.replicate (d / 2) 2 = c)
    (h : HasC2Theta d p q t s 0 h1 h2 bA bB bC bP bQ bT) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, _, _, _, _, _, _, _, _, _, _, hxyz, htr, hfx, hfy, hfz, _⟩
  simp only [Nat.sub_zero, Multiset.replicate_zero, add_zero] at hfz
  exact ⟨x, y, z, hfx, hfy.trans hb, hfz.trans hc, hxyz, htr⟩

private lemma list_perm_swap_prefix {α : Type*} (l1 l2 l3 : List α) :
    (l1 ++ (l2 ++ l3)).Perm (l2 ++ (l1 ++ l3)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right l3

/-- Attach `k` pendants (`1` leaves) onto `k` `2`-vertices of `bA` inside face `P`. -/
private lemma HasC2Theta.add_pendant_A_iter (k : ℕ) :
    ∀ {d p q t s h1 h2 : ℕ} {bA bB bC bP bQ bT : List ℕ},
      HasC2Theta d p q t s 0 h1 h2 (List.replicate k 2 ++ bA) bB bC bP bQ bT →
      HasC2Theta (d + 2 * k) (p + 2 * k) q t s 0 h1 h2
        (List.replicate k 3 ++ bA) bB bC (List.replicate k 1 ++ bP) bQ bT := by
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; simpa using h
  | succ k ih =>
    intro d p q t s h1 h2 bA bB bC bP bQ bT h
    rw [List.replicate_succ, List.cons_append] at h
    have h1' := h.add_pendant_A_p
    have hp1 : (3 :: (List.replicate k 2 ++ bA)).Perm (List.replicate k 2 ++ (3 :: bA)) := by
      simpa [List.cons_append] using (List.perm_middle (a := 3) (l₁ := List.replicate k 2) (l₂ := bA)).symm
    have h2' := ih (h1'.perm hp1 List.Perm.rfl List.Perm.rfl List.Perm.rfl List.Perm.rfl List.Perm.rfl)
    have hp2 : (List.replicate k 3 ++ (3 :: bA)).Perm (List.replicate (k + 1) 3 ++ bA) := by
      rw [List.replicate_succ, List.cons_append]
      exact List.perm_middle (a := 3) (l₁ := List.replicate k 3) (l₂ := bA)
    have hpP : (List.replicate k 1 ++ (1 :: bP)).Perm (List.replicate (k + 1) 1 ++ bP) := by
      rw [List.replicate_succ, List.cons_append]
      exact List.perm_middle (a := 1) (l₁ := List.replicate k 1) (l₂ := bP)
    have h3' := h2'.perm hp2 List.Perm.rfl List.Perm.rfl hpP List.Perm.rfl List.Perm.rfl
    have hd_e : d + 2 + 2 * k = d + 2 * (k + 1) := by omega
    have hp_e : p + 2 + 2 * k = p + 2 * (k + 1) := by omega
    rwa [hd_e, hp_e] at h3'

/-- Attach `k` lollipops (`3` + `1`-loop) onto `k` `2`-vertices of `bA` inside face `P`. -/
private lemma HasC2Theta.add_lollipop_A_iter (k : ℕ) :
    ∀ {d p q t s h1 h2 : ℕ} {bA bB bC bP bQ bT : List ℕ},
      HasC2Theta d p q t s 0 h1 h2 (List.replicate k 2 ++ bA) bB bC bP bQ bT →
      HasC2Theta (d + 4 * k) (p + 3 * k) q t (s + k) 0 h1 h2
        (List.replicate k 3 ++ bA) bB bC (List.replicate k 3 ++ bP) bQ bT := by
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; simpa using h
  | succ k ih =>
    intro d p q t s h1 h2 bA bB bC bP bQ bT h
    rw [List.replicate_succ, List.cons_append] at h
    have h1' := h.add_pendant_A_p.add_loop_P
    have hp1 : (3 :: (List.replicate k 2 ++ bA)).Perm (List.replicate k 2 ++ (3 :: bA)) := by
      simpa [List.cons_append] using (List.perm_middle (a := 3) (l₁ := List.replicate k 2) (l₂ := bA)).symm
    have h2' := ih (h1'.perm hp1 List.Perm.rfl List.Perm.rfl List.Perm.rfl List.Perm.rfl List.Perm.rfl)
    have hp2 : (List.replicate k 3 ++ (3 :: bA)).Perm (List.replicate (k + 1) 3 ++ bA) := by
      rw [List.replicate_succ, List.cons_append]
      exact List.perm_middle (a := 3) (l₁ := List.replicate k 3) (l₂ := bA)
    have hpP : (List.replicate k 3 ++ (3 :: bP)).Perm (List.replicate (k + 1) 3 ++ bP) := by
      rw [List.replicate_succ, List.cons_append]
      exact List.perm_middle (a := 3) (l₁ := List.replicate k 3) (l₂ := bP)
    have h3' := h2'.perm hp2 List.Perm.rfl List.Perm.rfl hpP List.Perm.rfl List.Perm.rfl
    have hd_e : d + 2 + 2 + 4 * k = d + 4 * (k + 1) := by omega
    have hp_e : p + 2 + 1 + 3 * k = p + 3 * (k + 1) := by omega
    have hs_e : s + 1 + k = s + (k + 1) := by omega
    rwa [hd_e, hp_e, hs_e] at h3'

/-- Attach `k` pendants (`1` leaves) onto `k` `2`-vertices of `bB` inside face `P`. -/
private lemma HasC2Theta.add_pendant_B_iter (k : ℕ)
    {d p q t s h1 h2 : ℕ} {bA bB bC bP bQ bT : List ℕ}
    (h : HasC2Theta d p q t s 0 h1 h2 bA (List.replicate k 2 ++ bB) bC bP bQ bT) :
    HasC2Theta (d + 2 * k) (p + 2 * k) q t s 0 h1 h2
      bA (List.replicate k 3 ++ bB) bC (List.replicate k 1 ++ bP) bQ bT :=
  (h.rot.rot.swap_pq.add_pendant_A_iter k).swap_pq.rot

/-- Attach `k` lollipops (`3` + `1`-loop) onto `k` `2`-vertices of `bB` inside face `P`. -/
private lemma HasC2Theta.add_lollipop_B_iter (k : ℕ)
    {d p q t s h1 h2 : ℕ} {bA bB bC bP bQ bT : List ℕ}
    (h : HasC2Theta d p q t s 0 h1 h2 bA (List.replicate k 2 ++ bB) bC bP bQ bT) :
    HasC2Theta (d + 4 * k) (p + 3 * k) q t (s + k) 0 h1 h2
      bA (List.replicate k 3 ++ bB) bC (List.replicate k 3 ++ bP) bQ bT :=
  (h.rot.rot.swap_pq.add_lollipop_A_iter k).swap_pq.rot

/-- Attach `k` `2`-vertices onto an existing leaf `1` in `bP`, adding `2 * k` to `p` and `d`. -/
private lemma HasC2Theta.add_twos_on_leaf_P (k : ℕ) :
    ∀ {d p q t s h1 h2 : ℕ} {bA bB bC bP bQ bT : List ℕ},
      HasC2Theta d p q t s 0 h1 h2 bA bB bC (1 :: bP) bQ bT →
      HasC2Theta (d + 2 * k) (p + 2 * k) q t s 0 h1 h2 bA bB bC (1 :: (List.replicate k 2 ++ bP)) bQ bT := by
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; simpa using h
  | succ k ih =>
    intro d p q t s h1 h2 bA bB bC bP bQ bT h
    have h1' := h.add_pendant_P
    have h2' := ih h1'
    have hpP : (1 :: (List.replicate k 2 ++ (2 :: bP))).Perm (1 :: (List.replicate (k + 1) 2 ++ bP)) := by
      apply List.Perm.cons
      rw [List.replicate_succ, List.cons_append]
      exact List.perm_middle (a := 2) (l₁ := List.replicate k 2) (l₂ := bP)
    have h3' := h2'.perm List.Perm.rfl List.Perm.rfl List.Perm.rfl hpP List.Perm.rfl List.Perm.rfl
    have hd_e : d + 2 + 2 * k = d + 2 * (k + 1) := by omega
    have hp_e : p + 2 + 2 * k = p + 2 * (k + 1) := by omega
    rwa [hd_e, hp_e] at h3'

/-- Attach `tP` lollipops, `o1P` pendants, and `emv` off-path `2`-vertices inside face `P`,
    consuming `pA` of `bA` and `pB` of `bB` (`pA + pB = tP + o1P`, `emv = 0 ∨ 1 ≤ tP + o1P`). -/
private lemma HasC2Theta.attach_face_P {d p q t s h1 h2 pA pB tP o1P emv : ℕ}
    {bA bB bC bP bQ bT : List ℕ}
    (hsum : pA + pB = tP + o1P) (hemv : emv = 0 ∨ 1 ≤ tP + o1P)
    (h : HasC2Theta d p q t s 0 h1 h2 (List.replicate pA 2 ++ bA) (List.replicate pB 2 ++ bB) bC bP bQ bT) :
    HasC2Theta (d + 4 * tP + 2 * o1P + 2 * emv) (p + 3 * tP + 2 * o1P + 2 * emv) q t (s + tP) 0 h1 h2
      (List.replicate pA 3 ++ bA) (List.replicate pB 3 ++ bB) bC
      (List.replicate tP 3 ++ List.replicate o1P 1 ++ List.replicate emv 2 ++ bP) bQ bT := by
  set tA := min pA tP
  set oA := pA - tA
  set tB := tP - tA
  set oB := pB - tB
  have hsplit : tA + oA = pA ∧ tB + oB = pB ∧ tA + tB = tP ∧ oA + oB = o1P := by
    dsimp only [tA, oA, tB, oB]; omega
  by_cases ho1 : 1 ≤ o1P
  · -- Attach all `tP` lollipops and `o1P` pendants, then attach `emv` twos onto one of the `1`-leaves in `bP`!
    have hA_rep : List.replicate pA 2 ++ bA = List.replicate tA 2 ++ (List.replicate oA 2 ++ bA) := by
      rw [← hsplit.1, List.replicate_add, List.append_assoc]
    have hB_rep : List.replicate pB 2 ++ bB = List.replicate tB 2 ++ (List.replicate oB 2 ++ bB) := by
      rw [← hsplit.2.1, List.replicate_add, List.append_assoc]
    rw [hA_rep, hB_rep] at h
    have h1' := h.add_lollipop_A_iter tA
    have hpA1 : (List.replicate tA 3 ++ (List.replicate oA 2 ++ bA)).Perm
        (List.replicate oA 2 ++ (List.replicate tA 3 ++ bA)) :=
      list_perm_swap_prefix _ _ _
    have h2' := (h1'.perm hpA1 List.Perm.rfl List.Perm.rfl List.Perm.rfl List.Perm.rfl List.Perm.rfl).add_pendant_A_iter oA
    have h3' := h2'.add_lollipop_B_iter tB
    have hpB1 : (List.replicate tB 3 ++ (List.replicate oB 2 ++ bB)).Perm
        (List.replicate oB 2 ++ (List.replicate tB 3 ++ bB)) :=
      list_perm_swap_prefix _ _ _
    have h4' := (h3'.perm List.Perm.rfl hpB1 List.Perm.rfl List.Perm.rfl List.Perm.rfl List.Perm.rfl).add_pendant_B_iter oB
    -- Rearrange `bP` to `1 :: (List.replicate tP 3 ++ List.replicate (o1P - 1) 1 ++ bP)`
    have hpP_pre : (List.replicate oB 1 ++ (List.replicate tB 3 ++ (List.replicate oA 1 ++ (List.replicate tA 3 ++ bP)))).Perm
        (1 :: (List.replicate tP 3 ++ List.replicate (o1P - 1) 1 ++ bP)) := by
      apply Multiset.coe_eq_coe.mp
      simp only [← Multiset.coe_add, Multiset.coe_replicate, multiset_coe_cons_eq]
      have h1_add : Multiset.replicate oB 1 + Multiset.replicate oA 1 = 1 ::ₘ Multiset.replicate (o1P - 1) 1 := by
        rw [← Multiset.replicate_add, show oB + oA = (o1P - 1) + 1 by omega, Multiset.replicate_succ]
      have h3_add : Multiset.replicate tB 3 + Multiset.replicate tA 3 = Multiset.replicate tP 3 := by
        rw [← Multiset.replicate_add, show tB + tA = tP by omega]
      simp only [← Multiset.singleton_add] at h1_add ⊢
      calc Multiset.replicate oB 1 + (Multiset.replicate tB 3 + (Multiset.replicate oA 1 + (Multiset.replicate tA 3 + (bP : Multiset ℕ))))
          = (Multiset.replicate oB 1 + Multiset.replicate oA 1) + (Multiset.replicate tB 3 + Multiset.replicate tA 3) + (bP : Multiset ℕ) := by abel
        _ = ({1} + Multiset.replicate (o1P - 1) 1) + Multiset.replicate tP 3 + (bP : Multiset ℕ) := by rw [h1_add, h3_add]
        _ = {1} + (Multiset.replicate tP 3 + Multiset.replicate (o1P - 1) 1 + (bP : Multiset ℕ)) := by abel
    have h5' := (h4'.perm List.Perm.rfl List.Perm.rfl List.Perm.rfl hpP_pre List.Perm.rfl List.Perm.rfl).add_twos_on_leaf_P emv
    have hpA_fin : (List.replicate oA 3 ++ (List.replicate tA 3 ++ bA)).Perm (List.replicate pA 3 ++ bA) := by
      rw [← List.append_assoc, ← List.replicate_add, show oA + tA = pA by omega]
    have hpB_fin : (List.replicate oB 3 ++ (List.replicate tB 3 ++ bB)).Perm (List.replicate pB 3 ++ bB) := by
      rw [← List.append_assoc, ← List.replicate_add, show oB + tB = pB by omega]
    have hpP_fin : (1 :: (List.replicate emv 2 ++ (List.replicate tP 3 ++ List.replicate (o1P - 1) 1 ++ bP))).Perm
        (List.replicate tP 3 ++ List.replicate o1P 1 ++ List.replicate emv 2 ++ bP) := by
      apply Multiset.coe_eq_coe.mp
      simp only [← Multiset.coe_add, Multiset.coe_replicate, multiset_coe_cons_eq]
      have ho1_eq : Multiset.replicate o1P 1 = 1 ::ₘ Multiset.replicate (o1P - 1) 1 := by
        rw [← Multiset.replicate_succ, show o1P - 1 + 1 = o1P by omega]
      rw [ho1_eq]
      simp only [← Multiset.singleton_add]; abel
    have h6' := h5'.perm hpA_fin hpB_fin List.Perm.rfl hpP_fin List.Perm.rfl List.Perm.rfl
    have hd_e : d + 4 * tA + 2 * oA + 4 * tB + 2 * oB + 2 * emv = d + 4 * tP + 2 * o1P + 2 * emv := by omega
    have hp_e : p + 3 * tA + 2 * oA + 3 * tB + 2 * oB + 2 * emv = p + 3 * tP + 2 * o1P + 2 * emv := by omega
    have hs_e : s + tA + tB = s + tP := by omega
    rwa [hd_e, hp_e, hs_e] at h6'
  · -- `o1P = 0`: either `emv = 0` or `1 ≤ tP` (put `emv` twos on the leaf before closing the first lollipop with `add_loop_P`!)
    have ho0 : o1P = 0 := by omega
    subst ho0
    by_cases hemv0 : emv = 0
    · subst hemv0
      have h1' := (h.add_lollipop_A_iter pA).add_lollipop_B_iter pB
      have hpP_fin : (List.replicate pB 3 ++ (List.replicate pA 3 ++ bP)).Perm
          (List.replicate tP 3 ++ List.replicate 0 1 ++ List.replicate 0 2 ++ bP) := by
        simp only [List.replicate_zero, List.append_nil]
        rw [← List.append_assoc, ← List.replicate_add, show pB + pA = tP by omega]
      have h2' := h1'.perm List.Perm.rfl List.Perm.rfl List.Perm.rfl hpP_fin List.Perm.rfl List.Perm.rfl
      have hd_e : d + 4 * pA + 4 * pB = d + 4 * tP + 2 * 0 + 2 * 0 := by omega
      have hp_e : p + 3 * pA + 3 * pB = p + 3 * tP + 2 * 0 + 2 * 0 := by omega
      have hs_e : s + pA + pB = s + tP := by omega
      rwa [hd_e, hp_e, hs_e] at h2'
    · have htP1 : 1 ≤ tP := by omega
      by_cases hpA1 : 1 ≤ pA
      · have hA_eq : List.replicate pA 2 ++ bA = 2 :: (List.replicate (pA - 1) 2 ++ bA) := by
          conv_lhs => rw [show pA = (pA - 1) + 1 by omega, List.replicate_succ, List.cons_append]
        rw [hA_eq] at h
        -- First pendant + `emv` twos + loop = 1 lollipop + `emv` twos!
        have h1' := ((h.add_pendant_A_p.add_twos_on_leaf_P emv).add_loop_P)
        have hpA1' : (3 :: (List.replicate (pA - 1) 2 ++ bA)).Perm (List.replicate (pA - 1) 2 ++ (3 :: bA)) := by
          simpa [List.cons_append] using (List.perm_middle (a := 3) (l₁ := List.replicate (pA - 1) 2) (l₂ := bA)).symm
        have h2' := ((h1'.perm hpA1' List.Perm.rfl List.Perm.rfl List.Perm.rfl List.Perm.rfl List.Perm.rfl).add_lollipop_A_iter (pA - 1)).add_lollipop_B_iter pB
        have hpA_fin : (List.replicate (pA - 1) 3 ++ (3 :: bA)).Perm (List.replicate pA 3 ++ bA) := by
          conv_rhs => rw [show pA = (pA - 1) + 1 by omega, List.replicate_succ, List.cons_append]
          exact List.perm_middle (a := 3) (l₁ := List.replicate (pA - 1) 3) (l₂ := bA)
        have hpP_fin : (List.replicate pB 3 ++ (List.replicate (pA - 1) 3 ++ (3 :: (List.replicate emv 2 ++ bP)))).Perm
            (List.replicate tP 3 ++ List.replicate 0 1 ++ List.replicate emv 2 ++ bP) := by
          apply Multiset.coe_eq_coe.mp
          simp only [← Multiset.coe_add, Multiset.coe_replicate, multiset_coe_cons_eq,
            Multiset.replicate_zero, add_zero]
          have h3s : Multiset.replicate pB 3 + Multiset.replicate (pA - 1) 3 + {3} = Multiset.replicate tP 3 := by
            rw [← Multiset.replicate_add, show pB + (pA - 1) = tP - 1 by omega, add_comm,
              Multiset.singleton_add, ← Multiset.replicate_succ, show tP - 1 + 1 = tP by omega]
          simp only [← Multiset.singleton_add] at h3s ⊢
          calc Multiset.replicate pB 3 + (Multiset.replicate (pA - 1) 3 + ({3} + (Multiset.replicate emv 2 + (bP : Multiset ℕ))))
              = (Multiset.replicate pB 3 + Multiset.replicate (pA - 1) 3 + {3}) + Multiset.replicate emv 2 + (bP : Multiset ℕ) := by abel
            _ = Multiset.replicate tP 3 + Multiset.replicate emv 2 + (bP : Multiset ℕ) := by rw [h3s]
        have h3' := h2'.perm hpA_fin List.Perm.rfl List.Perm.rfl hpP_fin List.Perm.rfl List.Perm.rfl
        have hd_e : d + 2 + 2 * emv + 2 + 4 * (pA - 1) + 4 * pB = d + 4 * tP + 2 * 0 + 2 * emv := by omega
        have hp_e : p + 2 + 2 * emv + 1 + 3 * (pA - 1) + 3 * pB = p + 3 * tP + 2 * 0 + 2 * emv := by omega
        have hs_e : s + 1 + (pA - 1) + pB = s + tP := by omega
        rwa [hd_e, hp_e, hs_e] at h3'
      · have hpA0 : pA = 0 := by omega
        have hpB1 : 1 ≤ pB := by omega
        subst hpA0
        have hB_eq : List.replicate pB 2 ++ bB = 2 :: (List.replicate (pB - 1) 2 ++ bB) := by
          conv_lhs => rw [show pB = (pB - 1) + 1 by omega, List.replicate_succ, List.cons_append]
        rw [hB_eq] at h
        have h1' := ((h.add_pendant_B_p.add_twos_on_leaf_P emv).add_loop_P)
        have hpB1' : (3 :: (List.replicate (pB - 1) 2 ++ bB)).Perm (List.replicate (pB - 1) 2 ++ (3 :: bB)) := by
          simpa [List.cons_append] using (List.perm_middle (a := 3) (l₁ := List.replicate (pB - 1) 2) (l₂ := bB)).symm
        have h2' := (h1'.perm List.Perm.rfl hpB1' List.Perm.rfl List.Perm.rfl List.Perm.rfl List.Perm.rfl).add_lollipop_B_iter (pB - 1)
        have hpB_fin : (List.replicate (pB - 1) 3 ++ (3 :: bB)).Perm (List.replicate pB 3 ++ bB) := by
          conv_rhs => rw [show pB = (pB - 1) + 1 by omega, List.replicate_succ, List.cons_append]
          exact List.perm_middle (a := 3) (l₁ := List.replicate (pB - 1) 3) (l₂ := bB)
        have hpP_fin : (List.replicate (pB - 1) 3 ++ (3 :: (List.replicate emv 2 ++ bP))).Perm
            (List.replicate tP 3 ++ List.replicate 0 1 ++ List.replicate emv 2 ++ bP) := by
          apply Multiset.coe_eq_coe.mp
          simp only [← Multiset.coe_add, Multiset.coe_replicate, multiset_coe_cons_eq,
            Multiset.replicate_zero, add_zero]
          have h3s : Multiset.replicate (pB - 1) 3 + {3} = Multiset.replicate tP 3 := by
            rw [show pB - 1 = tP - 1 by omega, add_comm,
              Multiset.singleton_add, ← Multiset.replicate_succ, show tP - 1 + 1 = tP by omega]
          simp only [← Multiset.singleton_add] at h3s ⊢
          calc Multiset.replicate (pB - 1) 3 + ({3} + (Multiset.replicate emv 2 + (bP : Multiset ℕ)))
              = (Multiset.replicate (pB - 1) 3 + {3}) + Multiset.replicate emv 2 + (bP : Multiset ℕ) := by abel
            _ = Multiset.replicate tP 3 + Multiset.replicate emv 2 + (bP : Multiset ℕ) := by rw [h3s]
        have h3' := h2'.perm List.Perm.rfl hpB_fin List.Perm.rfl hpP_fin List.Perm.rfl List.Perm.rfl
        have hd_e : d + 2 + 2 * emv + 2 + 4 * (pB - 1) = d + 4 * tP + 2 * 0 + 2 * emv := by omega
        have hp_e : p + 2 + 2 * emv + 1 + 3 * (pB - 1) = p + 3 * tP + 2 * 0 + 2 * emv := by omega
        have hs_e : s + 1 + (pB - 1) = s + tP := by omega
        rwa [hd_e, hp_e, hs_e] at h3'

/-- Explicit Hall marriage split of `(oP, oQ, oT)` onto the 3 theta edges `(eA, eB, eC)`. -/
private lemma split_3edges {eA eB eC oP oQ oT : ℕ}
    (hP : oP ≤ eA + eB) (hQ : oQ ≤ eB + eC) (hT : oT ≤ eA + eC)
    (hsum : oP + oQ + oT ≤ eA + eB + eC) :
    ∃ pA pB qB qC tA tC : ℕ,
      pA + pB = oP ∧ qB + qC = oQ ∧ tA + tC = oT ∧
      pA + tA ≤ eA ∧ pB + qB ≤ eB ∧ qC + tC ≤ eC := by
  obtain ⟨pA, hpA1, hpA2, hpA3, hpA_eq⟩ :
      ∃ pA : ℕ, pA ≤ eA ∧ pA ≤ oP ∧ pA ≤ eA + eC - oT ∧
        (pA = eA ∨ pA = oP ∨ pA = eA + eC - oT) := by
    refine ⟨min eA (min oP (eA + eC - oT)), min_le_left _ _,
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _), ?_⟩
    rcases min_choice eA (min oP (eA + eC - oT)) with h | h
    · exact Or.inl h
    · rcases min_choice oP (eA + eC - oT) with h' | h'
      · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr (h.trans h'))
  obtain ⟨qB, hqB1, hqB2, hqB_eq⟩ :
      ∃ qB : ℕ, qB ≤ eB - (oP - pA) ∧ qB ≤ oQ ∧ (qB = eB - (oP - pA) ∨ qB = oQ) :=
    ⟨min (eB - (oP - pA)) oQ, min_le_left _ _, min_le_right _ _, min_choice _ _⟩
  obtain ⟨tA, htA1, htA2, htA_eq⟩ :
      ∃ tA : ℕ, tA ≤ eA - pA ∧ tA ≤ oT ∧ (tA = eA - pA ∨ tA = oT) :=
    ⟨min (eA - pA) oT, min_le_left _ _, min_le_right _ _, min_choice _ _⟩
  refine ⟨pA, oP - pA, qB, oQ - qB, tA, oT - tA,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Master `HasC2Theta (r = 0)` driver for pure-`2` black side (`c' = 2^{d'/2}`):
    given base face lengths `(pe, qe, te)` and per-face `(t*, o1*)` counts + `emv` off-path `2`s in `T`. -/
private lemma hasC2_theta_r0_of_counts {d' p q t sp b1 e pe qe te tP o1P tQ o1Q tT o1T emv : ℕ}
    (hemv_le : emv ≤ e) (hemv_ok : emv = 0 ∨ 1 ≤ tT + o1T)
    (ht_sum : tP + tQ + tT = sp) (ho1_sum : o1P + o1Q + o1T = b1)
    (hp_eq : pe + 3 * tP + 2 * o1P = p)
    (hq_eq : qe + 3 * tQ + 2 * o1Q = q)
    (ht_eq : te + 3 * tT + 2 * o1T + 2 * emv = t)
    (hpe_lo : tP + o1P + 2 ≤ pe) (hqe_lo : tQ + o1Q + 2 ≤ qe) (hte_lo : tT + o1T + 2 ≤ te)
    (hpe_hi : pe ≤ sp + b1 + (e - emv) + 2)
    (hqe_hi : qe ≤ sp + b1 + (e - emv) + 2)
    (hte_hi : te ≤ sp + b1 + (e - emv) + 2)
    (hpqt_base : pe + qe + te = 2 * (sp + b1 + (e - emv)) + 6)
    (hd' : d' = 6 * sp + 4 * b1 + 2 * e + 6) :
    ∃ x y z : Perm (Fin d'),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate sp 1 ∧
      fullCycleType y = Multiset.replicate (2 * sp + b1 + 2) 3 + Multiset.replicate e 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate (3 * sp + 2 * b1 + e + 3) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set n0 := sp + b1 + (e - emv)
  set a := n0 + 3 - qe
  set b := n0 + 3 - te
  set c := n0 + 3 - pe
  have ha1 : 1 ≤ a := by dsimp only [a]; omega
  have hb1' : 1 ≤ b := by dsimp only [b]; omega
  have hc1 : 1 ≤ c := by dsimp only [c]; omega
  have hab : a + b = pe := by dsimp only [a, b, n0]; omega
  have hbc : b + c = qe := by dsimp only [b, c, n0]; omega
  have hca : c + a = te := by dsimp only [c, a, n0]; omega
  have habc : a + b + c = n0 + 3 := by dsimp only [a, b, c, n0]; omega
  set eA := a - 1; set eB := b - 1; set eC := c - 1
  rcases split_3edges (eA := eA) (eB := eB) (eC := eC) (oP := tP + o1P) (oQ := tQ + o1Q) (oT := tT + o1T)
      (by dsimp only [eA, eB]; omega) (by dsimp only [eB, eC]; omega)
      (by dsimp only [eA, eC]; omega) (by dsimp only [eA, eB, eC, n0]; omega) with
    ⟨pA, pB, qB, qC, tA, tC, hpAB, hqBC, htAC, hA_le, hB_le, hC_le⟩
  set rA := eA - pA - tA
  set rB := eB - pB - qB
  set rC := eC - qC - tC
  have hcore := hasC2_theta_core a b c ha1 hb1' hc1
  rw [hab, hbc, hca] at hcore
  have hrepA : List.replicate (a - 1) 2 = List.replicate pA 2 ++ (List.replicate tA 2 ++ List.replicate rA 2) := by
    rw [← List.replicate_add, ← List.replicate_add]; congr 1; dsimp only [rA, eA]; omega
  have hrepB : List.replicate (b - 1) 2 = List.replicate pB 2 ++ (List.replicate qB 2 ++ List.replicate rB 2) := by
    rw [← List.replicate_add, ← List.replicate_add]; congr 1; dsimp only [rB, eB]; omega
  have hrepC : List.replicate (c - 1) 2 = List.replicate qC 2 ++ (List.replicate tC 2 ++ List.replicate rC 2) := by
    rw [← List.replicate_add, ← List.replicate_add]; congr 1; dsimp only [rC, eC]; omega
  rw [hrepA, hrepB, hrepC] at hcore
  -- Step 1: attach face P (`pA` from `bA`, `pB` from `bB`, `emv = 0`)
  have hP1 := hcore.attach_face_P (emv := 0) hpAB (Or.inl rfl)
  -- Rotate to Q (`bB, bC, bA`) and permute `bB` so `qB` is at the front
  have hQ0 := hP1.rot.perm (list_perm_swap_prefix _ _ _)
    List.Perm.rfl List.Perm.rfl List.Perm.rfl List.Perm.rfl List.Perm.rfl
  -- Step 2: attach face Q (`qB` from `bB`, `qC` from `bC`, `emv = 0`)
  have hQ1 := hQ0.attach_face_P (emv := 0) hqBC (Or.inl rfl)
  -- Rotate to T (`bC, bA, bB`) and permute `bC` (`tC` front) and `bA` (`tA` front)
  have hT0 := hQ1.rot.perm (list_perm_swap_prefix _ _ _) (list_perm_swap_prefix _ _ _)
    List.Perm.rfl List.Perm.rfl List.Perm.rfl List.Perm.rfl
  -- Step 3: attach face T (`tC` from `bC`, `tA` from `bA`, `emv` twos)
  have hT1 := hT0.attach_face_P (emv := emv) (by omega : tC + tA = tT + o1T) hemv_ok
  -- Rotate back to `(P, Q, T)`
  have hFin := hT1.rot
  have hd_fin : 2 * (pe + c) + 4 * tP + 2 * o1P + 2 * 0 + 4 * tQ + 2 * o1Q + 2 * 0 +
      4 * tT + 2 * o1T + 2 * emv = d' := by omega
  have hp_fin : pe + 3 * tP + 2 * o1P + 2 * 0 = p := by omega
  have hq_fin : qe + 3 * tQ + 2 * o1Q + 2 * 0 = q := by omega
  have ht_fin : te + 3 * tT + 2 * o1T + 2 * emv = t := by omega
  have hs_fin : 0 + tP + tQ + tT = sp := by omega
  rw [hd_fin, hp_fin, hq_fin, ht_fin, hs_fin] at hFin
  refine hFin.toRealizable_r0 ?_ (by rw [show d' / 2 = 3 * sp + 2 * b1 + e + 3 by omega])
  simp only [← Multiset.coe_add, Multiset.coe_replicate, List.replicate_zero, List.append_nil]
  have h3_cnt : 2 + tA + pA + qB + pB + tC + qC + tP + tQ + tT = 2 * sp + b1 + 2 := by omega
  have h2_cnt : rA + rB + rC + emv = e := by dsimp only [rA, rB, rC, eA, eB, eC, n0]; omega
  have h1_cnt : o1P + o1Q + o1T = b1 := ho1_sum
  have hr3 : (3 ::ₘ 3 ::ₘ (Multiset.replicate tA 3 + Multiset.replicate pA 3 +
      Multiset.replicate qB 3 + Multiset.replicate pB 3 + Multiset.replicate tC 3 +
      Multiset.replicate qC 3 + Multiset.replicate tP 3 + Multiset.replicate tQ 3 +
      Multiset.replicate tT 3)) = Multiset.replicate (2 * sp + b1 + 2) 3 := by
    simp only [← Multiset.replicate_add]
    rw [show 2 * sp + b1 + 2 = (tA + pA + qB + pB + tC + qC + tP + tQ + tT) + 1 + 1 by omega,
      Multiset.replicate_succ, Multiset.replicate_succ]
  have hr2 : Multiset.replicate rA 2 + Multiset.replicate rB 2 + Multiset.replicate rC 2 +
      Multiset.replicate emv 2 = Multiset.replicate e 2 := by
    simp only [← Multiset.replicate_add, h2_cnt]
  have hr1 : Multiset.replicate o1P 1 + Multiset.replicate o1Q 1 + Multiset.replicate o1T 1 =
      Multiset.replicate b1 1 := by
    simp only [← Multiset.replicate_add, h1_cnt]
  simp only [← Multiset.singleton_add] at hr3 ⊢
  rw [← hr3, ← hr2, ← hr1]; abel

private lemma c_pure2_theta_step_slot {m e rs rb oP oQ oT rp rq rt : ℕ}
    (he : 1 ≤ e) (hm : oP + oQ + oT + rs + rb = m)
    (hsum : rp + rq + rt = 2 * (m + e) + 6 + 3 * rs + 2 * rb)
    (hrp3 : 3 ≤ rp) (hrq3 : 3 ≤ rq) (hrt3 : 3 ≤ rt)
    (hP : oP + 2 ≤ rp) (hQ : oQ + 2 ≤ rq) (hT : oT + 2 ≤ rt)
    (hPQ : m + e + 4 ≤ rp + rq) (hPT : m + e + 4 ≤ rp + rt) (hQT : m + e + 4 ≤ rq + rt) :
    (1 ≤ rs → 1 ≤ rb →
      (oP + 6 ≤ rp ∧ m + e + 7 ≤ rp + rq ∧ m + e + 7 ≤ rp + rt) ∨
      (oQ + 6 ≤ rq ∧ m + e + 7 ≤ rp + rq ∧ m + e + 7 ≤ rq + rt) ∨
      (oT + 6 ≤ rt ∧ m + e + 7 ≤ rp + rt ∧ m + e + 7 ≤ rq + rt)) ∧
    (rs = 0 → 1 ≤ rb →
      ¬ (m = 1 ∧ e = 1 ∧ rs = 0 ∧ rb = 1 ∧ rp = 4 ∧ rq = 4 ∧ rt = 4) →
      (oP + 5 ≤ rp ∧ m + e + 6 ≤ rp + rq ∧ m + e + 6 ≤ rp + rt) ∨
      (oQ + 5 ≤ rq ∧ m + e + 6 ≤ rp + rq ∧ m + e + 6 ≤ rq + rt) ∨
      (oT + 5 ≤ rt ∧ m + e + 6 ≤ rp + rt ∧ m + e + 6 ≤ rq + rt)) := by
  refine ⟨fun hrs hrb => ?_, fun hrs0 hrb hnot4 => ?_⟩
  · by_contra hneg; push Not at hneg; omega
  · by_contra hneg; push Not at hneg; omega

/-- Greedy inductive step for `c_pure2_theta` with `3 ≤ p ≤ q ≤ t`: distributes `rs` lollipops (cost 3)
    first while `1 ≤ rb` (`b1 ≥ 1`), then `rb` pendants (cost 2), preserving `rem_i ≥ max(3, oc_i + 2)`
    and `rem_i + rem_j ≥ n0 + 4`. -/
private lemma c_pure2_theta_greedy {m e : ℕ} (he : 1 ≤ e) :
    ∀ (k : ℕ) (rs rb oP oQ oT rp rq rt : ℕ),
      rs + rb = k →
      oP + oQ + oT + rs + rb = m →
      (1 ≤ rs → 1 ≤ rb) →
      rp + rq + rt = 2 * (m + e) + 6 + 3 * rs + 2 * rb →
      3 ≤ rp → 3 ≤ rq → 3 ≤ rt →
      oP + 2 ≤ rp → oQ + 2 ≤ rq → oT + 2 ≤ rt →
      m + e + 4 ≤ rp + rq → m + e + 4 ≤ rp + rt → m + e + 4 ≤ rq + rt →
      ¬ (m = 1 ∧ e = 1 ∧ rs = 0 ∧ rb = 1 ∧ rp = 4 ∧ rq = 4 ∧ rt = 4) →
      ∃ tP o1P tQ o1Q tT o1T : ℕ,
        tP + tQ + tT = rs ∧ o1P + o1Q + o1T = rb ∧
        oP + tP + o1P + 2 ≤ rp - 3 * tP - 2 * o1P ∧
        oQ + tQ + o1Q + 2 ≤ rq - 3 * tQ - 2 * o1Q ∧
        oT + tT + o1T + 2 ≤ rt - 3 * tT - 2 * o1T ∧
        3 * tP + 2 * o1P ≤ rp ∧ 3 * tQ + 2 * o1Q ≤ rq ∧ 3 * tT + 2 * o1T ≤ rt ∧
        (rp - 3 * tP - 2 * o1P) ≤ m + e + 2 ∧
        (rq - 3 * tQ - 2 * o1Q) ≤ m + e + 2 ∧
        (rt - 3 * tT - 2 * o1T) ≤ m + e + 2 := by
  intro k
  induction k with
  | zero =>
    intro rs rb oP oQ oT rp rq rt hk _ _ hsum _ _ _ hP hQ hT hPQ hPT hQT _
    exact ⟨0, 0, 0, 0, 0, 0, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega⟩
  | succ k ih =>
    intro rs rb oP oQ oT rp rq rt hk hm hrb hsum hrp3 hrq3 hrt3 hP hQ hT hPQ hPT hQT hnot4
    have hslot := c_pure2_theta_step_slot he hm hsum hrp3 hrq3 hrt3 hP hQ hT hPQ hPT hQT
    have hstep : ∀ (cost : ℕ), cost = 3 ∨ cost = 2 →
        (cost = 3 → 1 ≤ rs) → (cost = 2 → rs = 0 ∧ 1 ≤ rb) →
        ((oP + cost + 3 ≤ rp ∧ m + e + 4 + cost ≤ rp + rq ∧ m + e + 4 + cost ≤ rp + rt) ∨
         (oQ + cost + 3 ≤ rq ∧ m + e + 4 + cost ≤ rp + rq ∧ m + e + 4 + cost ≤ rq + rt) ∨
         (oT + cost + 3 ≤ rt ∧ m + e + 4 + cost ≤ rp + rt ∧ m + e + 4 + cost ≤ rq + rt)) →
        ∃ tP o1P tQ o1Q tT o1T : ℕ,
          tP + tQ + tT = rs ∧ o1P + o1Q + o1T = rb ∧
          oP + tP + o1P + 2 ≤ rp - 3 * tP - 2 * o1P ∧
          oQ + tQ + o1Q + 2 ≤ rq - 3 * tQ - 2 * o1Q ∧
          oT + tT + o1T + 2 ≤ rt - 3 * tT - 2 * o1T ∧
          3 * tP + 2 * o1P ≤ rp ∧ 3 * tQ + 2 * o1Q ≤ rq ∧ 3 * tT + 2 * o1T ≤ rt ∧
          (rp - 3 * tP - 2 * o1P) ≤ m + e + 2 ∧
          (rq - 3 * tQ - 2 * o1Q) ≤ m + e + 2 ∧
          (rt - 3 * tT - 2 * o1T) ≤ m + e + 2 := by
      intro cost hcost hc3 hc2 hex
      set ds := if cost = 3 then 1 else 0
      set db := if cost = 3 then 0 else 1
      have hdsb : ds + db = 1 ∧ 3 * ds + 2 * db = cost ∧ ds ≤ rs ∧ db ≤ rb ∧
          (1 ≤ rs - ds → 1 ≤ rb - db) ∧
          ¬ (m = 1 ∧ e = 1 ∧ rs - ds = 0 ∧ rb - db = 1 ∧ rp - cost = 4 ∧ rq = 4 ∧ rt = 4) ∧
          ¬ (m = 1 ∧ e = 1 ∧ rs - ds = 0 ∧ rb - db = 1 ∧ rp = 4 ∧ rq - cost = 4 ∧ rt = 4) ∧
          ¬ (m = 1 ∧ e = 1 ∧ rs - ds = 0 ∧ rb - db = 1 ∧ rp = 4 ∧ rq = 4 ∧ rt - cost = 4) := by
        rcases hcost with rfl | rfl
        · have h1 := hc3 rfl; have h2 := hrb h1
          have hds : ds = 1 := rfl; have hdb : db = 0 := rfl; rw [hds, hdb]; omega
        · have ⟨h1, h2⟩ := hc2 rfl
          have hds : ds = 0 := rfl; have hdb : db = 1 := rfl; rw [hds, hdb]; omega
      rcases hex with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rcases ih (rs - ds) (rb - db) (oP + 1) oQ oT (rp - cost) rq rt
            (by omega) (by omega) hdsb.2.2.2.2.1 (by omega) (by omega) hrq3 hrt3
            (by omega) hQ hT (by omega) (by omega) hQT hdsb.2.2.2.2.2.1 with
          ⟨tP, o1P, tQ, o1Q, tT, o1T, hts, hos, hb1, hb2, hb3, hl1, hl2, hl3, hu1, hu2, hu3⟩
        exact ⟨tP + ds, o1P + db, tQ, o1Q, tT, o1T, by omega, by omega, by omega, hb2, hb3,
          by omega, hl2, hl3, by omega, hu2, hu3⟩
      · rcases ih (rs - ds) (rb - db) oP (oQ + 1) oT rp (rq - cost) rt
            (by omega) (by omega) hdsb.2.2.2.2.1 (by omega) hrp3 (by omega) hrt3
            hP (by omega) hT (by omega) hPT (by omega) hdsb.2.2.2.2.2.2.1 with
          ⟨tP, o1P, tQ, o1Q, tT, o1T, hts, hos, hb1, hb2, hb3, hl1, hl2, hl3, hu1, hu2, hu3⟩
        exact ⟨tP, o1P, tQ + ds, o1Q + db, tT, o1T, by omega, by omega, hb1, by omega, hb3,
          hl1, by omega, hl3, hu1, by omega, hu3⟩
      · rcases ih (rs - ds) (rb - db) oP oQ (oT + 1) rp rq (rt - cost)
            (by omega) (by omega) hdsb.2.2.2.2.1 (by omega) hrp3 hrq3 (by omega)
            hP hQ (by omega) hPQ (by omega) (by omega) hdsb.2.2.2.2.2.2.2 with
          ⟨tP, o1P, tQ, o1Q, tT, o1T, hts, hos, hb1, hb2, hb3, hl1, hl2, hl3, hu1, hu2, hu3⟩
        exact ⟨tP, o1P, tQ, o1Q, tT + ds, o1T + db, by omega, by omega, hb1, hb2, by omega,
          hl1, hl2, by omega, hu1, hu2, by omega⟩
    by_cases hrs : 1 ≤ rs
    · exact hstep 3 (Or.inl rfl) (fun _ => hrs) (fun h => by omega) (hslot.1 hrs (hrb hrs))
    · have hrs0 : rs = 0 := by omega
      have hrb1 : 1 ≤ rb := by omega
      exact hstep 2 (Or.inr rfl) (fun h => by omega) (fun _ => ⟨hrs0, hrb1⟩) (hslot.2 hrs0 hrb1 hnot4)

private lemma exists_p2_tQ_o1Q {sp b1 T0 : ℕ}
    (hb1 : 1 ≤ b1) (hm2 : 2 ≤ sp + b1) (hT0_ge1 : 1 ≤ T0) (hT0_hi : 2 * T0 ≤ 3 * sp + 2 * b1) :
    ∃ emv tQ o1Q : ℕ, emv ≤ 1 ∧ tQ ≤ sp ∧ o1Q ≤ b1 ∧
      3 * tQ + 2 * o1Q = T0 + emv ∧ (emv = 0 ∨ 1 ≤ (sp - tQ) + (b1 - o1Q)) := by
  by_cases hle : T0 ≤ 2 * b1
  · by_cases hev : T0 % 2 = 0
    · exact ⟨0, 0, T0 / 2, by omega, by omega, by omega, by omega, Or.inl rfl⟩
    · by_cases hsp3 : 1 ≤ sp ∧ 3 ≤ T0
      · exact ⟨0, 1, (T0 - 3) / 2, by omega, by omega, by omega, by omega, Or.inl rfl⟩
      · exact ⟨1, 0, (T0 + 1) / 2, by omega, by omega, by omega, by omega, Or.inr (by omega)⟩
  · set raw := (T0 - 2 * b1 + 2) / 3
    have hraw_le : raw ≤ sp ∧ 3 * raw ≤ T0 ∧ T0 - 2 * b1 ≤ 3 * raw := by
      dsimp only [raw]; omega
    by_cases hpar : raw % 2 = T0 % 2
    · exact ⟨0, raw, (T0 - 3 * raw) / 2, by omega, hraw_le.1, by omega, by omega, Or.inl rfl⟩
    · by_cases hinc : raw + 1 ≤ sp ∧ 3 * (raw + 1) ≤ T0
      · exact ⟨0, raw + 1, (T0 - 3 * (raw + 1)) / 2, by omega, hinc.1, by omega, by omega, Or.inl rfl⟩
      · exact ⟨1, raw, (T0 + 1 - 3 * raw) / 2, by omega, hraw_le.1, by omega, by omega, Or.inr (by omega)⟩

/-- Complete pure-`2` black side solver for `p + q ≥ sp + b1 + e + 3`, excluding the two `d' = 12`
    base exceptions `(4, 4, 4)` and `(2, 5, 5)` (which are handled directly at `d = 13` by `base_d13_*`). -/
private lemma realizable_h1_c_pure2_theta {d' p q t sp b1 e : ℕ}
    (hp2 : 2 ≤ p) (hpq_le : p ≤ q) (hqt_le : q ≤ t) (hq3 : 3 ≤ q)
    (hb1 : 1 ≤ b1) (he : 1 ≤ e)
    (hd' : d' = 6 * sp + 4 * b1 + 2 * e + 6)
    (ha_sum : p + q + t + sp = d')
    (hpq_ge : sp + b1 + e + 3 ≤ p + q)
    (hnot_d12 : ¬ (sp = 0 ∧ b1 = 1 ∧ e = 1 ∧ ((p = 4 ∧ q = 4 ∧ t = 4) ∨ (p = 2 ∧ q = 5 ∧ t = 5)))) :
    ∃ x y z : Perm (Fin d'),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate sp 1 ∧
      fullCycleType y = Multiset.replicate (2 * sp + b1 + 2) 3 + Multiset.replicate e 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate (3 * sp + 2 * b1 + e + 3) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set m := sp + b1
  by_cases hA : p + q ≤ m + e + 4
  · -- Mode A (`p + q ∈ {m + e + 3, m + e + 4}`): put ALL `sp` lollipops, `b1` pendants, and `emv` twos into `T`!
    set emv := m + e + 4 - (p + q)
    have hA_ar : emv ≤ e ∧ 1 ≤ sp + b1 ∧
        (t - 3 * sp - 2 * b1 - 2 * emv) + 3 * sp + 2 * b1 + 2 * emv = t ∧
        sp + b1 + 2 ≤ t - 3 * sp - 2 * b1 - 2 * emv ∧
        p ≤ sp + b1 + (e - emv) + 2 ∧ q ≤ sp + b1 + (e - emv) + 2 ∧
        t - 3 * sp - 2 * b1 - 2 * emv ≤ sp + b1 + (e - emv) + 2 ∧
        p + q + (t - 3 * sp - 2 * b1 - 2 * emv) = 2 * (sp + b1 + (e - emv)) + 6 := by
      dsimp only [emv, m] at *; omega
    exact hasC2_theta_r0_of_counts (pe := p) (qe := q) (te := t - 3 * sp - 2 * b1 - 2 * emv)
      (tP := 0) (o1P := 0) (tQ := 0) (o1Q := 0) (tT := sp) (o1T := b1) (emv := emv)
      hA_ar.1 (Or.inr hA_ar.2.1) (by omega) (by omega)
      (by omega) (by omega) hA_ar.2.2.1
      (by omega) (by omega) hA_ar.2.2.2.1
      hA_ar.2.2.2.2.1 hA_ar.2.2.2.2.2.1 hA_ar.2.2.2.2.2.2.1 hA_ar.2.2.2.2.2.2.2 hd'
  · -- `p + q ≥ m + e + 5`: split `p = 2` vs `p ≥ 3`
    by_cases hp2_eq : p = 2
    · subst hp2_eq
      by_cases hm_eq1 : m = 1
      · -- `sp = 0, b1 = 1, e ≥ 2, q = t = e + 4` → `realizable_h1_c_pure2_p2_m1`!
        have hsp0 : sp = 0 := by dsimp only [m] at hm_eq1; omega
        have hb1_1 : b1 = 1 := by dsimp only [m] at hm_eq1; omega
        have hqt_e : q = e + 4 ∧ t = e + 4 := by omega
        have he2 : 2 ≤ e := by
          by_contra hlt; have he1 : e = 1 := by omega
          exact hnot_d12 ⟨hsp0, hb1_1, he1, Or.inr ⟨rfl, by omega, by omega⟩⟩
        subst hsp0; subst hb1_1
        rcases hqt_e with ⟨rfl, rfl⟩
        refine realizable_cast (by omega : 2 * e + 10 = d') ?_
        rcases realizable_h1_c_pure2_p2_m1 he2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
        · rw [hfx]; simp only [Multiset.replicate_zero, Multiset.cons_zero]
        · rw [hfy]; simp only [Multiset.replicate_one]
        · rw [hfz]; congr 1; omega
      · -- `p = 2, m ≥ 2`: closed-form `emv ∈ {0, 1}`, putting `(tQ, o1Q)` in `Q` and rest in `T`!
        set T0 := q - (m + e + 2)
        rcases exists_p2_tQ_o1Q (sp := sp) (b1 := b1) (T0 := T0) hb1 (by dsimp only [m] at hm_eq1; omega)
            (by dsimp only [T0, m] at *; omega) (by dsimp only [T0, m] at *; omega) with
          ⟨emv, tQ, o1Q, hemv1, htQ, ho1Q, hTQ, hT_ok⟩
        have hB_ar : emv ≤ e ∧
            (m + e - emv + 2) + 3 * tQ + 2 * o1Q = q ∧
            (t - 3 * (sp - tQ) - 2 * (b1 - o1Q) - 2 * emv) + 3 * (sp - tQ) + 2 * (b1 - o1Q) + 2 * emv = t ∧
            tQ + o1Q + 2 ≤ m + e - emv + 2 ∧
            (sp - tQ) + (b1 - o1Q) + 2 ≤ t - 3 * (sp - tQ) - 2 * (b1 - o1Q) - 2 * emv ∧
            m + e - emv + 2 ≤ sp + b1 + (e - emv) + 2 ∧
            t - 3 * (sp - tQ) - 2 * (b1 - o1Q) - 2 * emv ≤ sp + b1 + (e - emv) + 2 ∧
            2 + (m + e - emv + 2) + (t - 3 * (sp - tQ) - 2 * (b1 - o1Q) - 2 * emv) =
              2 * (sp + b1 + (e - emv)) + 6 := by
          dsimp only [T0, m] at *; omega
        exact hasC2_theta_r0_of_counts (pe := 2) (qe := m + e - emv + 2)
          (te := t - 3 * (sp - tQ) - 2 * (b1 - o1Q) - 2 * emv)
          (tP := 0) (o1P := 0) (tQ := tQ) (o1Q := o1Q) (tT := sp - tQ) (o1T := b1 - o1Q) (emv := emv)
          hB_ar.1 hT_ok (by omega) (by omega)
          (by omega) hB_ar.2.1 hB_ar.2.2.1
          (by omega) hB_ar.2.2.2.1 hB_ar.2.2.2.2.1
          (by omega) hB_ar.2.2.2.2.2.1 hB_ar.2.2.2.2.2.2.1 hB_ar.2.2.2.2.2.2.2 hd'
    · -- `3 ≤ p`: greedy loop with `emv = 0`!
      have hnot4 : ¬ (m = 1 ∧ e = 1 ∧ sp = 0 ∧ b1 = 1 ∧ p = 4 ∧ q = 4 ∧ t = 4) := by
        rintro ⟨_, he1, hsp0, hb1_1, hp4, hq4, ht4⟩
        exact hnot_d12 ⟨hsp0, hb1_1, he1, Or.inl ⟨hp4, hq4, ht4⟩⟩
      have hG_pre : 0 + 0 + 0 + sp + b1 = m ∧ p + q + t = 2 * (m + e) + 6 + 3 * sp + 2 * b1 ∧
          3 ≤ p ∧ 3 ≤ t ∧ 0 + 2 ≤ p ∧ 0 + 2 ≤ q ∧ 0 + 2 ≤ t ∧
          m + e + 4 ≤ p + q ∧ m + e + 4 ≤ p + t ∧ m + e + 4 ≤ q + t := by
        dsimp only [m] at *; omega
      rcases c_pure2_theta_greedy (m := m) (e := e) he (sp + b1) sp b1 0 0 0 p q t rfl
          hG_pre.1 (fun _ => hb1) hG_pre.2.1 hG_pre.2.2.1 hq3 hG_pre.2.2.2.1
          hG_pre.2.2.2.2.1 hG_pre.2.2.2.2.2.1 hG_pre.2.2.2.2.2.2.1
          hG_pre.2.2.2.2.2.2.2.1 hG_pre.2.2.2.2.2.2.2.2.1 hG_pre.2.2.2.2.2.2.2.2.2 hnot4 with
        ⟨tP, o1P, tQ, o1Q, tT, o1T, hts, hos, hb1', hb2', hb3', hl1, hl2, hl3, hu1, hu2, hu3⟩
      have hG_post :
          (p - 3 * tP - 2 * o1P) + 3 * tP + 2 * o1P = p ∧
          (q - 3 * tQ - 2 * o1Q) + 3 * tQ + 2 * o1Q = q ∧
          (t - 3 * tT - 2 * o1T) + 3 * tT + 2 * o1T + 2 * 0 = t ∧
          tP + o1P + 2 ≤ p - 3 * tP - 2 * o1P ∧
          tQ + o1Q + 2 ≤ q - 3 * tQ - 2 * o1Q ∧
          tT + o1T + 2 ≤ t - 3 * tT - 2 * o1T ∧
          p - 3 * tP - 2 * o1P ≤ sp + b1 + (e - 0) + 2 ∧
          q - 3 * tQ - 2 * o1Q ≤ sp + b1 + (e - 0) + 2 ∧
          t - 3 * tT - 2 * o1T ≤ sp + b1 + (e - 0) + 2 ∧
          (p - 3 * tP - 2 * o1P) + (q - 3 * tQ - 2 * o1Q) + (t - 3 * tT - 2 * o1T) =
            2 * (sp + b1 + (e - 0)) + 6 := by
        dsimp only [m] at *; omega
      exact hasC2_theta_r0_of_counts (pe := p - 3 * tP - 2 * o1P)
        (qe := q - 3 * tQ - 2 * o1Q) (te := t - 3 * tT - 2 * o1T)
        (tP := tP) (o1P := o1P) (tQ := tQ) (o1Q := o1Q) (tT := tT) (o1T := o1T) (emv := 0)
        (Nat.zero_le e) (Or.inl rfl) hts hos hG_post.1 hG_post.2.1 hG_post.2.2.1
        hG_post.2.2.2.1 hG_post.2.2.2.2.1 hG_post.2.2.2.2.2.1
        hG_post.2.2.2.2.2.2.1 hG_post.2.2.2.2.2.2.2.1 hG_post.2.2.2.2.2.2.2.2.1
        hG_post.2.2.2.2.2.2.2.2.2 hd'

/-- Master `c3 ≤ s` theorem for `b ≤ 3 ∧ c ≤ 3`: peels `c3` copies of `(3, 3)` via `lift_opA_from_c_pure2`
    into `c' = 2^{d'/2}`, routing the two `d' = 12` base exceptions `(4,4,4)` and `(2,5,5)` at `c3 = 1`
    directly to `base_d13_4441` / `base_d13_5521`. -/
private lemma realizable_h1_c3_le_s {d p q t s b3 b2 b1 c3 c2 : ℕ}
    (hp2 : 2 ≤ p) (hpq_le : p ≤ q) (hqt_le : q ≤ t) (hq3 : 3 ≤ q)
    (hb1 : 1 ≤ b1) (hc3_pos : 1 ≤ c3) (hc2_pos : 1 ≤ c2) (hc3_le : c3 ≤ s)
    (hd_a : p + q + t + s = d)
    (hd_b : 3 * b3 + 2 * b2 + b1 = d)
    (hd_c : 3 * c3 + 2 * c2 = d)
    (hbc3 : b3 + c3 = 2 * s + b1 + 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b3 3 + Multiset.replicate b2 2 + Multiset.replicate b1 1 ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate c2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hc2_pos
  set sp := s - c3
  set e := b2 + c3
  set d' := d - c3
  have hd'_eq : d' = 6 * sp + 4 * b1 + 2 * e + 6 := by dsimp only [d', sp, e]; omega
  have ha'_sum : p + q + t + sp = d' := by dsimp only [d', sp]; omega
  have he_pos : 1 ≤ e := by dsimp only [e]; omega
  by_cases hd12 : sp = 0 ∧ b1 = 1 ∧ e = 1 ∧ ((p = 4 ∧ q = 4 ∧ t = 4) ∨ (p = 2 ∧ q = 5 ∧ t = 5))
  · rcases hd12 with ⟨hsp0, hb1_1, he1, hcase⟩
    have hc3_1 : c3 = 1 := by dsimp only [e] at he1; omega
    have hb2_0 : b2 = 0 := by dsimp only [e] at he1; omega
    have hs_1 : s = 1 := by dsimp only [sp] at hsp0; omega
    have hb3_4 : b3 = 4 := by omega
    have hc2_5 : c2 = 5 := by omega
    have hd_13 : d = 13 := by omega
    subst hd_13; subst hs_1; subst hb3_4; subst hb2_0; subst hb1_1; subst hc3_1; subst hc2_5
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rcases base_d13_4441 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
      · rw [hfx]; decide
      · rw [hfy]; decide
      · rw [hfz]; decide
    · rcases base_d13_5521 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
      · rw [hfx]; decide
      · rw [hfy]; decide
      · rw [hfz]; decide
  · have hreal' : ∃ x y z : Perm (Fin d'),
        fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate sp 1 ∧
        fullCycleType y = Multiset.replicate (2 * sp + b1 + 2) 3 + Multiset.replicate (b2 + c3) 2 + Multiset.replicate b1 1 ∧
        fullCycleType z = Multiset.replicate (c2 + c3) 2 ∧
        x * y * z = 1 ∧ Transitive x y z := by
      have hc_cnt : 3 * sp + 2 * b1 + e + 3 = c2 + c3 := by dsimp only [sp, e]; omega
      rw [← hc_cnt]
      by_cases hpq_sm : p + q ≤ sp + b1 + e + 2
      · exact realizable_h1_c_pure2_small_pq hp2 hq3 hb1 he_pos hd'_eq ha'_sum hpq_sm
      · exact realizable_h1_c_pure2_theta hp2 hpq_le hqt_le hq3 hb1 he_pos hd'_eq ha'_sum (by omega) hd12
    have hlifted := lift_opA_from_c_pure2 (d' := d') (k := c3) (b3' := 2 * sp + b1 + 2)
      (b2 := b2) (b1 := b1) (c2 := c2) (a := p ::ₘ q ::ₘ t ::ₘ Multiset.replicate sp 1) hb1 hreal'
    refine realizable_cast (by dsimp only [d']; omega : d' + c3 = d) ?_
    rcases hlifted with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, hfz, hxyz, htr⟩
    · rw [hfx]; simp only [Multiset.cons_add, ← Multiset.replicate_add]
      rw [show sp + c3 = s by dsimp only [sp]; omega]
    · rw [hfy, show 2 * sp + b1 + 2 + c3 = b3 by dsimp only [sp]; omega]

-- =====================================================================
-- Top-Level Unpacking & Proof of H1.R1.H3.R1.H1 (`c3 ≤ s`)
-- =====================================================================

private lemma multiset_card_sum_123_h1 {m : Multiset ℕ}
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
    rcases ha123 with rfl | rfl | rfl <;>
      (simp; omega)

private lemma unpack_r3_a {d : ℕ} {a : Multiset ℕ}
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

private lemma unpack_b3c3 {d s : ℕ} {b c : Multiset ℕ}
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
  have hcs_b := multiset_card_sum_123_h1 hb.1 hb3
  have hcs_c := multiset_card_sum_123_h1 hc.1 hc3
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

private theorem solution_impl : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro d _hd10 a b c ha hb hc ha4 _hab _hac hsum _hb6 _hc6 hr3 _hrb2 _hrc2 ha2 hone hb3 hc3 hc3_le _hal _hbl _hcl _hlcm
  rcases unpack_r3_a ha ha4 hr3 ha2 with ⟨p, q, t, hp2, hpq_le, hqt_le, hq3, _hs1, ha_card, ha_eq, hd_a⟩
  have hsum_card : (a.count 1 + 3) + b.card + c.card = d + 2 := by rw [← ha_card]; exact hsum
  rcases unpack_b3c3 hb hc hone.1 hone.2 hb3 hc3 hsum_card with
    ⟨hb1, hc3_pos, hc2_pos, hb_eq, hc_eq, hd_b, hd_c, hbc3⟩
  rw [ha_eq, hb_eq, hc_eq]
  exact realizable_h1_c3_le_s hp2 hpq_le hqt_le hq3 hb1 hc3_pos hc2_pos hc3_le hd_a hd_b hd_c hbc3

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1.solution_impl
