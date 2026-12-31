import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

-- Proof of H3.R1.H3.R1.H1 (b.count 1 = 2, max(c) = 3, max(b) >= 4)
-- Credit: @pokemonlover1234
--
-- Proves genus-0 r(a) = 3 one-sided-leaf p = 2, b.count 1 = 2, max(c) = 3 via PlaceB_gen_no1 and discrete Helly-or-Cross.
-- Proves all oriented genus-0 r(a) = 3 one-sided two-leaf covers with a.count 2 = 1, 3 notin a,
-- b.count 1 = 2, and large max (w, v >= 3, w + v >= 7):
-- 1. Core two-leaf engines: leaf-free unequal-endpoint multi-tree edge builder (gcd = 1),
-- zero-extra-leaf w1 = 1 p = 2 edge lift, unified 2D E1_two_leaf 6-inequality Helly with
-- (2, odd) reservation in T2 and automatic diagonal avoidance, black-leaf p = 2 lift
-- (ModeB_v2eq1 / ModeW_w2eq1), 2-target 1-one HasC2List, and loop-subdivision engine.
-- 2. Complete case analysis:
-- - v >= 4 with an odd element in Lb + Lc (both 2 in c and 2 notin c): unified E1_two_leaf
-- (unconditional at fa = q for v >= 5; fa = q/t + ModeB/ModeW for v = 4).
-- - v = 3 (C = (3^a, 2^k)): base_M3 + 2-target for a = 1; res2_v2eq1 + ModeB/ModeW + loop/M6
-- for a >= 2.
-- - v >= 4 with all-even Lb + Lc: loop engine for B = (w, 2^r, 1, 1), base_M4_opB + CPQ /
-- base_M_delta / halved E1_v2eq1 + ModeW for remaining all-even profiles.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1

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

private lemma e2_ge_two_mul_card_of_ge4 {m : Multiset ℕ} (hge4 : ∀ x ∈ m, 4 ≤ x) :
    2 * m.card ≤ e2 m := by
  induction m using Multiset.induction_on with
  | empty => simp [e2]
  | cons a s ih =>
    have ha : 4 ≤ a := hge4 a (Multiset.mem_cons_self _ _)
    have hs := ih (fun x hx => hge4 x (Multiset.mem_cons_of_mem hx))
    rw [e2_cons, Multiset.card_cons]
    omega

private lemma mem_erase_of_count_ge2 {m : Multiset ℕ} {x : ℕ} (h : 2 ≤ m.count x) :
    x ∈ m.erase x := by
  rw [← Multiset.count_pos, Multiset.count_erase_self]; omega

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

/-- Helper: `((L.take ep).map f).sum + ((L.drop ep).map f).sum = (L.map f).sum`. -/
private lemma list_map_sum_take_drop (L : List ℕ) (f : ℕ → ℕ) (ep : ℕ) :
    ((L.take ep).map f).sum + ((L.drop ep).map f).sum = (L.map f).sum := by
  rw [← List.sum_append, ← List.map_append, List.take_append_drop]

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

private lemma split_sub_with_one {m sub : Multiset ℕ}
    (hle : sub ≤ m) (h1 : sub.count 1 + 1 ≤ m.count 1) :
    ∃ r, m = sub + r ∧ 1 ∈ r := by
  refine ⟨m - sub, (add_tsub_cancel_of_le hle).symm, Multiset.count_pos.mp ?_⟩
  rw [Multiset.count_sub]; omega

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

/-- Helper: move a target element `t ∈ L` to the head of `L`. -/
private lemma list_perm_cons_of_mem {α : Type*} [DecidableEq α] {t : α} {L : List α} (ht : t ∈ L) :
    ∃ L', L.Perm (t :: L') :=
  ⟨L.erase t, List.perm_cons_erase ht⟩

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

/-- Embed `HasMultiTreeDigonAt d (w ::ₘ b') c w` as `HasFaceAtGen d 1 w (1 ::ₘ f ::ₘ replicate (s - 1) 1) (w ::ₘ b') c`. -/
private lemma hasMultiTreeDigonAt_toFaceAtGen {d w f s : ℕ} {b' c : Multiset ℕ}
    (hf : (w ::ₘ b').card + c.card - 1 = f)
    (hs : d - f = s) (hs1 : 1 ≤ s)
    (ht : HasMultiTreeDigonAt d (w ::ₘ b') c w) :
    HasFaceAtGen d 1 w (1 ::ₘ f ::ₘ Multiset.replicate (s - 1) 1) (w ::ₘ b') c := by
  rcases ht with ⟨x, y, z, g, u, hxyz, htr, _, hfx, hfy, hfz, hyu, hxu, _, _⟩
  have hfx' : fullCycleType x = 1 ::ₘ f ::ₘ Multiset.replicate (s - 1) 1 := by
    rw [hfx, hf, hs, show s = (s - 1) + 1 by omega, Multiset.replicate_succ]
    simp only [← Multiset.singleton_add]; abel
  exact ⟨x, y, z, u, hxyz, htr, hfx', hfy, hfz, hyu, hxu⟩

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

/-- `base_M3` with `delta` iterated `lift_opA` steps at the `(2, 3)` edge:
    gives both `HasEdgeAt` at `(2 + delta, 3 + delta)` and `HasFaceAtGen` at `(1, 2 + delta)`. -/
private lemma base_M_delta (delta : ℕ) :
    HasEdgeAt (3 + delta) (1 ::ₘ 2 ::ₘ Multiset.replicate delta 1)
      ((2 + delta) ::ₘ ({1} : Multiset ℕ)) ({3 + delta} : Multiset ℕ) (2 + delta) (3 + delta) ∧
    HasFaceAtGen (3 + delta) 1 (2 + delta) (1 ::ₘ 2 ::ₘ Multiset.replicate delta 1)
      ((2 + delta) ::ₘ ({1} : Multiset ℕ)) ({3 + delta} : Multiset ℕ) := by
  induction delta with
  | zero =>
    rcases base_M3 with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hxu⟩
    have hzu : oL z u = 3 := by
      have hm := oL_mem_fullCycleType z u
      rw [hfz, Multiset.mem_singleton] at hm; exact hm
    have hfx' : fullCycleType x = 1 ::ₘ 2 ::ₘ Multiset.replicate 0 1 := by
      rw [hfx, Multiset.replicate_zero]; rfl
    exact ⟨⟨x, y, z, u, hxyz, htr, hfx', hfy, hfz, hyu, hzu⟩,
           ⟨x, y, z, u, hxyz, htr, hfx', hfy, hfz, hyu, hxu⟩⟩
  | succ k ih =>
    have hstep := lift_opA_edgeAt_both (c' := 0) ih.1
    have hfx_eq : 1 ::ₘ 1 ::ₘ 2 ::ₘ Multiset.replicate k 1 =
        1 ::ₘ 2 ::ₘ Multiset.replicate (k + 1) 1 := by
      rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
    have h1 := hasEdgeAt_cast (show 3 + k + 1 = 3 + (k + 1) by omega) hstep.1
    have h2 := hasFaceAtGen_cast (show 3 + k + 1 = 3 + (k + 1) by omega) hstep.2
    rw [hfx_eq, show 2 + k + 1 = 2 + (k + 1) by omega,
        show 3 + k + 1 = 3 + (k + 1) by omega] at h1 h2
    exact ⟨h1, h2⟩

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

/-- Any list `L` with all elements in `[2 .. M]` (`2 ≤ M`) satisfies `maxGapOk (M - 2) L`. -/
private lemma maxGapOk_of_ge2_le {L : List ℕ} {M : ℕ} (hM : 2 ≤ M)
    (hbounds : ∀ x ∈ L, 2 ≤ x ∧ x ≤ M) : maxGapOk (M - 2) L := by
  intro i hi
  have h1 := hbounds L[i] (List.getElem_mem (by omega))
  have h2 := hbounds L[i + 1] (List.getElem_mem hi)
  omega

/-- Mode W 1-vertex digon gluing: glues a digon corner `(1, w₁)` of `HasMultiTreeDigonAt`
    (with large face `f_a` and `s₁ ≥ 1` digons) onto a large-face corner `(f_b - 1, w₂)` of
    a `p = 2` lifted `HasFaceAtGen` (with `s + 1 - s₁` digons), producing `a = (f_b, f_a, 2, 1^s)`. -/
private lemma glue_1v_digon_lift_p2 {d f_a f_b s s₁ w₁ w₂ : ℕ}
    {B₁' B₂' C₁ C₂ : Multiset ℕ}
    (hd : d = f_a + f_b + 2 + s) (hfb : 2 ≤ f_b) (hs1 : 1 ≤ s₁) (hs1_le : s₁ ≤ s + 1)
    (hf1 : (w₁ ::ₘ B₁').card + C₁.card - 1 = f_a)
    (hT1 : HasMultiTreeDigonAt (f_a + s₁) (w₁ ::ₘ B₁') C₁ w₁)
    (hT2 : HasFaceAtGen (f_b + 1 + (s + 1 - s₁)) (f_b - 1) w₂
      ((f_b - 1) ::ₘ 2 ::ₘ Multiset.replicate (s + 1 - s₁) 1) (w₂ ::ₘ B₂') C₂) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f_b ::ₘ f_a ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = (w₁ + w₂) ::ₘ (B₁' + B₂') ∧
      fullCycleType z = C₁ + C₂ ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hF1 := hasMultiTreeDigonAt_toFaceAtGen (f := f_a) (s := s₁) hf1 (by omega) hs1 hT1
  have hg := glue_faceAtGen_faceAtGen hF1 hT2
  have hcast := hasFaceAtGen_cast (show (f_a + s₁) + (f_b + 1 + (s + 1 - s₁)) = d by omega) hg
  rcases hcast.toRealizable with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, hfy, hfz, hxyz, htr⟩
  rw [hfx, show 1 + (f_b - 1) = f_b by omega]
  have hrep : Multiset.replicate (s₁ - 1) 1 + Multiset.replicate (s + 1 - s₁) 1 = Multiset.replicate s 1 := by
    rw [← Multiset.replicate_add, show (s₁ - 1) + (s + 1 - s₁) = s by omega]
  calc f_b ::ₘ ((f_a ::ₘ Multiset.replicate (s₁ - 1) 1) + (2 ::ₘ Multiset.replicate (s + 1 - s₁) 1))
      = f_b ::ₘ f_a ::ₘ 2 ::ₘ (Multiset.replicate (s₁ - 1) 1 + Multiset.replicate (s + 1 - s₁) 1) := by
          simp only [← Multiset.singleton_add]; abel
    _ = f_b ::ₘ f_a ::ₘ 2 ::ₘ Multiset.replicate s 1 := by rw [hrep]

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

/-- Helper: given a list `L` containing `a` and `b` and `2 ≤ r ≤ L.length`, extract a sublist
    `C` of length `r` containing both `a` and `b`, plus its complement `C_rem`. -/
private lemma list_extract_two_sublist {L : List ℕ} {a b r : ℕ}
    (ha : a ∈ L) (hb : b ∈ L) (hr2 : 2 ≤ r) (hrL : r ≤ L.length) :
    ∃ C C_rem : List ℕ, L.Perm (C ++ C_rem) ∧ C.length = r ∧ a ∈ C ∧ b ∈ C := by
  rcases list_perm_cons_of_mem ha with ⟨L1, hL1⟩
  by_cases hab : a = b
  · subst hab
    refine ⟨a :: L1.take (r - 1), L1.drop (r - 1), ?_, ?_, List.mem_cons_self .., List.mem_cons_self ..⟩
    · exact hL1.trans (List.Perm.cons a (List.Perm.of_eq (List.take_append_drop (r - 1) L1).symm))
    · have hlen := hL1.length_eq; simp at hlen ⊢; omega
  · have hb1 : b ∈ L1 := (List.mem_cons.mp (hL1.mem_iff.mp hb)).elim (fun h => absurd h.symm hab) id
    rcases list_perm_cons_of_mem hb1 with ⟨L2, hL2⟩
    refine ⟨a :: b :: L2.take (r - 2), L2.drop (r - 2), ?_, ?_,
      List.mem_cons_self .., List.mem_cons_of_mem a (List.mem_cons_self ..)⟩
    · exact hL1.trans (List.Perm.cons a (hL2.trans (List.Perm.cons b (List.Perm.of_eq (List.take_append_drop (r - 2) L2).symm))))
    · have h1 := hL1.length_eq; have h2 := hL2.length_eq; simp at h1 h2 ⊢; omega

/-- Helper for `hasC2_of_two_ones_C`: Case A (`min p q ≤ C0.length`). -/
private lemma hasC2_two_ones_caseA {p q s w_tgt m_c : ℕ} {B : Multiset ℕ} {L C0 R : List ℕ}
    (hp2 : 2 ≤ p) (hq2 : 2 ≤ q)
    (hL_coe : (L : Multiset ℕ) = B) (hL_CR : L.Perm (C0 ++ R))
    (hcard : 2 * B.card + s = p + q) (hsum : B.sum = p + q + s)
    (hC0_ge2 : ∀ x ∈ C0, 2 ≤ x) (hw_C0 : w_tgt ∈ C0) (hC0_has3 : ∃ x ∈ C0, 3 ≤ x)
    (hR_pos : ∀ x ∈ R, 1 ≤ x) (hC0_odd_len : (C0.filter (fun x => decide (Odd x))).length = m_c)
    (hR_odd_len : (R.filter (fun x => decide (Odd x))).length = R.length)
    (hm_le_R : m_c ≤ R.length) (hR_ge1 : 1 ≤ R.length)
    (hA : min p q ≤ C0.length) :
    ∃ C' P Q : List ℕ, ((w_tgt :: C' ++ P ++ Q : List ℕ) : Multiset ℕ) = B ∧
      HasC2List (p + q + s) p q s (w_tgt :: C') P Q := by
  rcases hC0_has3 with ⟨x3, hx3_in, hx3_ge3⟩
  rcases list_extract_two_sublist hw_C0 hx3_in (by omega) hA with
    ⟨C, C_rem, hC0_sp, hC_len, hw_C, hx3_C⟩
  let Q := C_rem ++ R
  have hL_CQ : L.Perm (C ++ Q) :=
    hL_CR.trans ((hC0_sp.append_right R).trans (by simp [Q, List.append_assoc]))
  have hC_ge2 : ∀ x ∈ C, 2 ≤ x := fun x hx => hC0_ge2 x (hC0_sp.mem_iff.mpr (List.mem_append_left _ hx))
  have hQ_pos : ∀ x ∈ Q, 1 ≤ x := fun x hx =>
    (List.mem_append.mp hx).elim
      (fun h1 => by have := hC0_ge2 x (hC0_sp.mem_iff.mpr (List.mem_append_right _ h1)); omega)
      (hR_pos x)
  have hQ_odd_ge : R.length ≤ (Q.filter (fun x => decide (Odd x))).length := by
    simp only [Q, List.filter_append, List.length_append, hR_odd_len]; omega
  have hC_odd_le_mc : (C.filter (fun x => decide (Odd x))).length ≤ m_c := by
    have h1 := (hC0_sp.filter (fun x => decide (Odd x))).length_eq
    rw [List.filter_append, List.length_append, hC0_odd_len] at h1; omega
  have hCQ_len : C.length + Q.length = B.card := by
    have h1 := hL_CQ.length_eq; rw [List.length_append] at h1
    have h2 : L.length = B.card := by rw [← Multiset.coe_card, hL_coe]
    omega
  have hCQ_sum : C.sum + Q.sum = p + q + s := by
    have h1 := hL_CQ.sum_eq; rw [List.sum_append] at h1
    have h2 : L.sum = B.sum := by rw [← Multiset.sum_coe, hL_coe]
    omega
  rcases list_perm_cons_of_mem hw_C with ⟨C', hC'⟩
  by_cases hpq : p ≤ q
  · have hp_eq : min p q = p := min_eq_left hpq
    have hbase := hasC2_caseA_exact (p := p) (q := q) (s := s) (C := C) (Q := Q)
      (by omega) (by rw [hC_len, hp_eq]) hC_ge2 ⟨x3, hx3_C, hx3_ge3⟩ hQ_pos
      (by omega) (by omega) (by omega) hCQ_sum
    have hperm := hbase.perm hC' (List.Perm.refl _) (List.Perm.refl _)
    refine ⟨C', [], Q, ?_, hperm⟩
    have hp2' : L.Perm (w_tgt :: C' ++ [] ++ Q) := by
      simpa [List.append_nil] using hL_CQ.trans (hC'.append_right Q)
    rw [← hL_coe]; exact Multiset.coe_eq_coe.mpr hp2'.symm
  · have hq_eq : min p q = q := min_eq_right (by omega)
    have hbase := hasC2_caseA_exact (p := q) (q := p) (s := s) (C := C) (Q := Q)
      (by omega) (by rw [hC_len, hq_eq]) hC_ge2 ⟨x3, hx3_C, hx3_ge3⟩ hQ_pos
      (by omega) (by omega) (by omega) (by omega)
    have hsw := hbase.swap_pq.perm hC' (List.Perm.refl _) (List.Perm.refl _)
    rw [show q + p + s = p + q + s by omega] at hsw
    refine ⟨C', Q, [], ?_, hsw⟩
    have hp2' : L.Perm (w_tgt :: C' ++ Q ++ []) := by
      simpa [List.append_nil] using hL_CQ.trans (hC'.append_right Q)
    rw [← hL_coe]; exact Multiset.coe_eq_coe.mpr hp2'.symm

/-- Helper for `hasC2_of_two_ones_C`: finalize `HasC2List` from an odd split `R ~ P ++ Q`. -/
private lemma hasC2_two_ones_finish {p' q' s w_tgt m_c : ℕ} {B : Multiset ℕ}
    {L C0 C' R P Q : List ℕ}
    (hL_coe : (L : Multiset ℕ) = B) (hL_CR : L.Perm (C0 ++ R))
    (hC' : C0.Perm (w_tgt :: C')) (hw_C0 : w_tgt ∈ C0)
    (hC0_ge2 : ∀ x ∈ C0, 2 ≤ x) (hR_odd : ∀ x ∈ R, Odd x)
    (hC0_odd_len : (C0.filter (fun x => decide (Odd x))).length = m_c)
    (hm_le_R : m_c ≤ R.length)
    (hCR_len : 2 * (C0.length + R.length) + s = p' + q')
    (hCR_sum : C0.sum + R.sum = p' + q' + s)
    (hPQ : R.Perm (P ++ Q))
    (hP_wt : (P.map (fun x => (x - 1) / 2)).sum + C0.length + 2 * P.length ≤ p')
    (hQ_wt : (Q.map (fun x => (x - 1) / 2)).sum + C0.length + 2 * Q.length ≤ q') :
    ∃ C'' P' Q' : List ℕ, ((w_tgt :: C'' ++ P' ++ Q' : List ℕ) : Multiset ℕ) = B ∧
      HasC2List (p' + q' + s) p' q' s (w_tgt :: C'') P' Q' := by
  have hP_odd : ∀ x ∈ P, Odd x := fun x hx => hR_odd x (hPQ.mem_iff.mpr (List.mem_append_left _ hx))
  have hQ_odd : ∀ x ∈ Q, Odd x := fun x hx => hR_odd x (hPQ.mem_iff.mpr (List.mem_append_right _ hx))
  have hPQ_len : P.length + Q.length = R.length := by
    have := hPQ.length_eq; rw [List.length_append] at this; exact this.symm
  have hPQ_sum : P.sum + Q.sum = R.sum := by
    have := hPQ.sum_eq; rw [List.sum_append] at this; exact this.symm
  have hP_f : (P.filter (fun x => decide (Odd x))).length = P.length := by
    rw [List.filter_eq_self.mpr (fun x hx => by simpa using hP_odd x hx)]
  have hQ_f : (Q.filter (fun x => decide (Odd x))).length = Q.length := by
    rw [List.filter_eq_self.mpr (fun x hx => by simpa using hQ_odd x hx)]
  have hbase := hasC2_of_CPQ_wt (p := p') (q := q') (s := s) (C := C0) (P := P) (Q := Q)
    (fun h0 => by rw [h0] at hw_C0; simp at hw_C0) hC0_ge2
    (fun x hx => by rcases hP_odd x hx with ⟨k, hk⟩; omega)
    (fun x hx => by rcases hQ_odd x hx with ⟨k, hk⟩; omega)
    (fun hne => by rcases List.exists_mem_of_ne_nil P hne with ⟨x, hx⟩; exact ⟨x, hx, hP_odd x hx⟩)
    (fun hne => by rcases List.exists_mem_of_ne_nil Q hne with ⟨x, hx⟩; exact ⟨x, hx, hQ_odd x hx⟩)
    hP_wt hQ_wt (by rw [hC0_odd_len, hP_f, hQ_f]; omega) (by omega) (by omega)
  refine ⟨C', P, Q, ?_, hbase.perm hC' (List.Perm.refl _) (List.Perm.refl _)⟩
  have hp2 : L.Perm (w_tgt :: C' ++ P ++ Q) := by
    have h1 : L.Perm (C0 ++ (P ++ Q)) := hL_CR.trans (hPQ.append_left C0)
    have h2 : (C0 ++ (P ++ Q)).Perm ((w_tgt :: C') ++ (P ++ Q)) := hC'.append_right _
    simpa [List.append_assoc] using h1.trans h2
  rw [← hL_coe]; exact Multiset.coe_eq_coe.mpr hp2.symm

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

private lemma perm_swap_tr {d : ℕ} {x y z : Perm (Fin d)} (htr : Transitive x y z) :
    Transitive x⁻¹ z⁻¹ y⁻¹ := by
  have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
      Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
    rw [Subgroup.closure_le]
    intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · simpa using Subgroup.inv_mem _
        (Subgroup.subset_closure (by simp : s⁻¹ ∈ ({s⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    · simpa using Subgroup.inv_mem _
        (Subgroup.subset_closure (by simp : s⁻¹ ∈ ({x⁻¹, z⁻¹, s⁻¹} : Set (Perm (Fin d)))))
    · simpa using Subgroup.inv_mem _
        (Subgroup.subset_closure (by simp : s⁻¹ ∈ ({x⁻¹, s⁻¹, y⁻¹} : Set (Perm (Fin d)))))
  intro i j
  rcases htr i j with ⟨g, hg, hgj⟩
  exact ⟨g, hsub hg, hgj⟩

private lemma base_cycle_one :
    ∃ (x y z : Perm (Fin 2)),
      x * y * z = 1 ∧ Transitive x y z ∧
      x = 1 ∧ y = swap (0 : Fin 2) 1 ∧ z = swap (0 : Fin 2) 1 ∧
      fullCycleType x = {1, 1} ∧ fullCycleType y = {2} ∧ fullCycleType z = {2} ∧
      oL y 0 = 2 ∧ oL y 1 = 2 ∧ oL z 0 = 2 ∧ oL z 1 = 2 := by
  have hsw_fct : fullCycleType (swap (0 : Fin 2) 1) = {2} := by
    have hnot : ¬ (1 : Perm (Fin 2)).SameCycle 0 1 := fun h => by
      exact absurd (h.eq_of_left rfl) (by decide)
    have h := fullCycleType_mul_swap (1 : Perm (Fin 2)) hnot
    have ho0 : oL (1 : Perm (Fin 2)) 0 = 1 := (oL_eq_one_iff 1 0).mpr rfl
    have ho1 : oL (1 : Perm (Fin 2)) 1 = 1 := (oL_eq_one_iff 1 1).mpr rfl
    rw [one_mul, ho0, ho1] at h
    have hf1 : fullCycleType (1 : Perm (Fin 2)) = {1, 1} := by simp [fullCycleType]
    rw [hf1] at h
    have hp : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hp] at h
    exact add_right_cancel (by simpa [add_comm] using h :
      fullCycleType (swap (0 : Fin 2) 1) + ({1} + {1}) = {2} + ({1} + {1}))
  have hoL_sw0 : oL (swap (0 : Fin 2) 1) 0 = 2 := by
    have h01 : (swap (0 : Fin 2) 1).SameCycle 0 1 := ⟨1, by decide⟩
    have hset : orbSet (swap (0 : Fin 2) 1) 0 = Finset.univ := by
      ext w; fin_cases w
      · exact ⟨fun _ => Finset.mem_univ _, fun _ => mem_orbSet.mpr (SameCycle.refl _ _)⟩
      · exact ⟨fun _ => Finset.mem_univ _, fun _ => mem_orbSet.mpr h01⟩
    simp [oL, hset]
  have hoL_sw1 : oL (swap (0 : Fin 2) 1) 1 = 2 := by
    have h01 : (swap (0 : Fin 2) 1).SameCycle 0 1 := ⟨1, by decide⟩
    rw [← oL_of_sameCycle h01, hoL_sw0]
  refine ⟨1, swap (0 : Fin 2) 1, swap (0 : Fin 2) 1, by simp, ?_, rfl, rfl, rfl, ?_, hsw_fct, hsw_fct,
    hoL_sw0, hoL_sw1, hoL_sw0, hoL_sw1⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
    · exact ⟨swap 0 1, Subgroup.subset_closure (by simp), by decide⟩
    · exact ⟨swap 0 1, Subgroup.subset_closure (by simp), by decide⟩
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
  · simp [fullCycleType]

/-- Gluing a white loop (`base_cycle_one`) at dart `v` onto a constellation `(x, y, z)`
    merges the `y`-cycle of `v` with a 2-cycle, adds 1 to the `x`-cycle of `y v` and a fixed point,
    adds 2 to `z`, and preserves an `(f1, f2)`-edge `u` (even if `v = u`). -/
private lemma glue_whiteLoop {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (v : Fin d) :
    let x₂ : Perm (Fin 2) := 1
    let y₂ : Perm (Fin 2) := swap 0 1
    let z₂ : Perm (Fin 2) := swap 0 1
    let i₁ : Fin (d + 2) := finSumFinEquiv (Sum.inl v)
    let i₂ : Fin (d + 2) := finSumFinEquiv (Sum.inr 0)
    let j₁ : Fin (d + 2) := finSumFinEquiv (Sum.inl (y v))
    let j₂ : Fin (d + 2) := finSumFinEquiv (Sum.inr 1)
    let x' := permSum x x₂ * swap j₁ j₂
    let y' := permSum y y₂ * swap i₁ i₂
    let z' := permSum z z₂
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y v)} = fullCycleType x + {oL x (y v) + 1} + {1} ∧
    fullCycleType y' + {oL y v} = fullCycleType y + {oL y v + 2} ∧
    fullCycleType z' = fullCycleType z + {2} ∧
    (∀ a : Fin d, x.SameCycle (y v) a →
      x'.SameCycle j₁ (finSumFinEquiv (Sum.inl a)) ∧ oL x' (finSumFinEquiv (Sum.inl a)) = oL x (y v) + 1) ∧
    (∀ a : Fin d, ¬ x.SameCycle (y v) a →
      ¬ x'.SameCycle j₁ (finSumFinEquiv (Sum.inl a)) ∧ oL x' (finSumFinEquiv (Sum.inl a)) = oL x a ∧
      (∀ b : Fin d, ¬ x.SameCycle (y v) b →
        (x'.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔ x.SameCycle a b))) ∧
    (∀ a : Fin d, y.SameCycle v a →
      y'.SameCycle i₁ (finSumFinEquiv (Sum.inl a)) ∧ oL y' (finSumFinEquiv (Sum.inl a)) = oL y v + 2) ∧
    (∀ a : Fin d, ¬ y.SameCycle v a →
      ¬ y'.SameCycle i₁ (finSumFinEquiv (Sum.inl a)) ∧ oL y' (finSumFinEquiv (Sum.inl a)) = oL y a ∧
      y' (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl (y a))) ∧
    (∀ a : Fin d, a ≠ v → y' (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl (y a))) ∧
    x'.SameCycle j₁ (y' i₁) ∧
    (∀ a : Fin d, oL z' (finSumFinEquiv (Sum.inl a)) = oL z a ∧
      z' (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl (z a)) ∧
      (∀ b : Fin d, z'.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔ z.SameCycle a b)) := by
  intro x₂ y₂ z₂ i₁ i₂ j₁ j₂ x' y' z'
  rcases base_cycle_one with ⟨xb, yb, zb, hxyzb, htrb, hxb, hyb, hzb, hfxb, hfyb, hfzb, hyb0, _, _, _⟩
  have hx2 : x₂ = xb := hxb.symm
  have hy2 : y₂ = yb := hyb.symm
  have hz2 : z₂ = zb := hzb.symm
  have hj2 : j₂ = finSumFinEquiv (Sum.inr (y₂ 0)) := by simp [j₂, y₂]
  have hxyz' : x' * y' * z' = 1 := by
    dsimp only [x', y', z', i₁, i₂, j₁]; rw [hj2]
    exact permSum_glue_alg hxyz (by rw [hx2, hy2, hz2]; exact hxyzb) v 0
  have htr' : Transitive x' y' z' := by
    dsimp only [x', y', z', i₁, i₂, j₁]; rw [hj2]
    exact permSum_glue_transitive hxyz (by rw [hx2, hy2, hz2]; exact hxyzb) htr
      (by rw [hx2, hy2, hz2]; exact htrb) v 0
  have hnot_x : ¬ (permSum x x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x x₂ (y v) 1
  have hnot_y : ¬ (permSum y y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y y₂ v 0
  have hoL_x2 : oL x₂ 1 = 1 := (oL_eq_one_iff x₂ 1).mpr rfl
  have hoL_y2 : oL y₂ 0 = 2 := by rw [hy2]; exact hyb0
  have hfx' : fullCycleType x' + {oL x (y v)} = fullCycleType x + {oL x (y v) + 1} + {1} := by
    have h := fullCycleType_mul_swap (permSum x x₂) hnot_x
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hx2, hfxb, ← hx2, hoL_x2] at h
    have hpair : ({oL x (y v), 1} : Multiset ℕ) = {oL x (y v)} + {1} := rfl
    have hpair2 : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair, hpair2] at h
    have hcancel : (fullCycleType x' + {oL x (y v)}) + {1} =
        (fullCycleType x + {oL x (y v) + 1} + {1}) + {1} := by
      calc (fullCycleType x' + {oL x (y v)}) + {1}
          = fullCycleType x' + ({oL x (y v)} + {1}) := by abel
        _ = fullCycleType x + ({1} + {1}) + {oL x (y v) + 1} := h
        _ = (fullCycleType x + {oL x (y v) + 1} + {1}) + {1} := by abel
    exact add_right_cancel hcancel
  have hfy' : fullCycleType y' + {oL y v} = fullCycleType y + {oL y v + 2} := by
    have h := fullCycleType_mul_swap (permSum y y₂) hnot_y
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hy2, hfyb, ← hy2, hoL_y2] at h
    have hpair : ({oL y v, 2} : Multiset ℕ) = {oL y v} + {2} := rfl
    rw [hpair] at h
    have hcancel : (fullCycleType y' + {oL y v}) + {2} =
        (fullCycleType y + {oL y v + 2}) + {2} := by
      calc (fullCycleType y' + {oL y v}) + {2}
          = fullCycleType y' + ({oL y v} + {2}) := by abel
        _ = fullCycleType y + {2} + {oL y v + 2} := h
        _ = (fullCycleType y + {oL y v + 2}) + {2} := by abel
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = fullCycleType z + {2} := by
    rw [show z' = permSum z z₂ from rfl, permSum_fullCycleType, hz2, hfzb]
  refine ⟨hxyz', htr', hfx', hfy', hfz', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have hsc1 : (permSum x x₂).SameCycle j₁ (finSumFinEquiv (Sum.inl a)) :=
      (permSum_sameCycle_inl x x₂ (y v) a).mpr ha
    have hsc' : x'.SameCycle j₁ (finSumFinEquiv (Sum.inl a)) :=
      (sameCycle_mul_swap (permSum x x₂) hnot_x _).mpr (Or.inl hsc1)
    refine ⟨hsc', ?_⟩
    rw [← oL_of_sameCycle hsc', oL_mul_swap_left (permSum x x₂) hnot_x,
      permSum_oL_inl, permSum_oL_inr, hoL_x2]
  · intro a ha
    have h1 : ¬ (permSum x x₂).SameCycle j₁ (finSumFinEquiv (Sum.inl a)) := by
      rw [permSum_sameCycle_inl]; exact ha
    have h2 : ¬ (permSum x x₂).SameCycle j₂ (finSumFinEquiv (Sum.inl a)) := fun h =>
      permSum_not_sameCycle_lr x x₂ a 1 h.symm
    refine ⟨?_, ?_, ?_⟩
    · intro hsc
      rcases (sameCycle_mul_swap (permSum x x₂) hnot_x _).mp hsc with h | h
      · exact h1 h
      · exact h2 h
    · rw [oL_mul_swap_other (permSum x x₂) h1 h2, permSum_oL_inl]
    · intro b hb
      rw [sameCycle_mul_swap_other (permSum x x₂) h1 h2, permSum_sameCycle_inl]
  · intro a ha
    have hsc1 : (permSum y y₂).SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
      (permSum_sameCycle_inl y y₂ v a).mpr ha
    have hsc' : y'.SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
      (sameCycle_mul_swap (permSum y y₂) hnot_y _).mpr (Or.inl hsc1)
    refine ⟨hsc', ?_⟩
    rw [← oL_of_sameCycle hsc', oL_mul_swap_left (permSum y y₂) hnot_y,
      permSum_oL_inl, permSum_oL_inr, hoL_y2]
  · intro a ha
    have h1 : ¬ (permSum y y₂).SameCycle i₁ (finSumFinEquiv (Sum.inl a)) := by
      rw [permSum_sameCycle_inl]; exact ha
    have h2 : ¬ (permSum y y₂).SameCycle i₂ (finSumFinEquiv (Sum.inl a)) := fun h =>
      permSum_not_sameCycle_lr y y₂ a 0 h.symm
    refine ⟨?_, ?_, ?_⟩
    · intro hsc
      rcases (sameCycle_mul_swap (permSum y y₂) hnot_y _).mp hsc with h | h
      · exact h1 h
      · exact h2 h
    · rw [oL_mul_swap_other (permSum y y₂) h1 h2, permSum_oL_inl]
    · have hne1 : finSumFinEquiv (Sum.inl a) ≠ i₁ := fun h => h1 (h ▸ SameCycle.refl _ _)
      have hne2 : finSumFinEquiv (Sum.inl a) ≠ i₂ := fun h => h2 (h ▸ SameCycle.refl _ _)
      change permSum y y₂ (swap i₁ i₂ (finSumFinEquiv (Sum.inl a))) = finSumFinEquiv (Sum.inl (y a))
      rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl]
  · intro a hne
    have hne1 : finSumFinEquiv (Sum.inl a) ≠ i₁ := fun h => hne (Sum.inl.inj (finSumFinEquiv.injective h))
    have hne2 : finSumFinEquiv (Sum.inl a) ≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
    change permSum y y₂ (swap i₁ i₂ (finSumFinEquiv (Sum.inl a))) = finSumFinEquiv (Sum.inl (y a))
    rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl]
  · have hyi : y' i₁ = j₂ := by
      change permSum y y₂ (swap i₁ i₂ i₁) = j₂
      rw [swap_apply_left, permSum_inr]; rfl
    rw [hyi]
    exact (sameCycle_mul_swap (permSum x x₂) hnot_x j₂).mpr (Or.inr (SameCycle.refl _ j₂))
  · intro a
    refine ⟨permSum_oL_inl z z₂ a, permSum_inl z z₂ a, fun b => permSum_sameCycle_inl z z₂ a b⟩

/-- Subdividing an `(f1, f2)`-edge `u` adds a fresh white 2-vertex `{0, 1}` and black 2-vertex `{0, u''}`,
    increments both `f1` and `f2` by 1, and preserves `u''` as an `(f1 + 1, f2 + 1)`-edge. -/
private lemma lift_subdiv {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (u : Fin d) (hnx : ¬ x.SameCycle u (y u)) :
    let u2 : Fin (d + 2) := u.succ.succ
    let yu2 : Fin (d + 2) := (y u).succ.succ
    let x0 : Perm (Fin (d + 2)) := ext0 (ext0 x)
    let y0 : Perm (Fin (d + 2)) := ext0 (ext0 y)
    let z0 : Perm (Fin (d + 2)) := ext0 (ext0 z)
    let x' : Perm (Fin (d + 2)) := swap u2 1 * x0 * swap yu2 0
    let y' : Perm (Fin (d + 2)) := y0 * swap 0 1
    let z' : Perm (Fin (d + 2)) := (swap u2 1 * z0 * swap u2 1) * swap u2 0
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x u, oL x (y u)} = fullCycleType x + {oL x u + 1, oL x (y u) + 1} ∧
    fullCycleType y' = fullCycleType y + {2} ∧
    fullCycleType z' = fullCycleType z + {2} ∧
    oL x' u2 = oL x u + 1 ∧ oL x' yu2 = oL x (y u) + 1 ∧ ¬ x'.SameCycle u2 yu2 ∧
    y' u2 = yu2 ∧ oL y' u2 = oL y u ∧ ¬ y'.SameCycle 0 u2 ∧
    y' 0 = 1 ∧ y' 1 = 0 ∧ oL y' 0 = 2 ∧
    x'.SameCycle u2 1 ∧ x'.SameCycle yu2 0 ∧
    z' 0 = u2 ∧ z' u2 = 0 ∧ oL z' 0 = 2 := by
  intro u2 yu2 x0 y0 z0 x' y' z'
  have hu2_ne0 : u2 ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
  have hu2_ne1 : u2 ≠ (1 : Fin (d + 2)) := fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
  have hyu2_ne0 : yu2 ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
  have hyu2_ne1 : yu2 ≠ (1 : Fin (d + 2)) := fun h => Fin.succ_ne_zero (y u) (Fin.succ_injective _ h)
  have h01 : (0 : Fin (d + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
  have hy0_0 : y0 0 = 0 := ext0_zero _
  have hy0_1 : y0 1 = 1 := by change ext0 (ext0 y) (0 : Fin (d + 1)).succ = (0 : Fin (d + 1)).succ; rw [ext0_succ, ext0_zero]
  have hz0_0 : z0 0 = 0 := ext0_zero _
  have hz0_1 : z0 1 = 1 := by change ext0 (ext0 z) (0 : Fin (d + 1)).succ = (0 : Fin (d + 1)).succ; rw [ext0_succ, ext0_zero]
  have hx0_0 : x0 0 = 0 := ext0_zero _
  have hx0_1 : x0 1 = 1 := by change ext0 (ext0 x) (0 : Fin (d + 1)).succ = (0 : Fin (d + 1)).succ; rw [ext0_succ, ext0_zero]
  have hy0_u2 : y0 u2 = yu2 := by simp [y0, u2, yu2, ext0_succ]
  have hcomm_y : swap yu2 0 * y0 = y0 * swap u2 0 := by
    apply Equiv.ext; intro v
    simp only [Perm.mul_apply]
    by_cases hv0 : v = 0
    · subst hv0; simp [hy0_0, hy0_u2]
    · by_cases hvu : v = u2
      · subst hvu; simp [hy0_0, hy0_u2]
      · have hyv0 : y0 v ≠ 0 := fun h => hv0 (y0.injective (h.trans hy0_0.symm))
        have hyvu : y0 v ≠ yu2 := fun h => hvu (y0.injective (h.trans hy0_u2.symm))
        rw [swap_apply_of_ne_of_ne hvu hv0, swap_apply_of_ne_of_ne hyvu hyv0]
  have hsw1 : swap u2 0 * swap 0 1 * swap u2 1 = swap 0 1 := by
    apply Equiv.ext; intro v
    simp only [Perm.mul_apply]
    by_cases hv0 : v = 0
    · subst hv0
      rw [swap_apply_of_ne_of_ne hu2_ne0.symm h01, swap_apply_left,
        swap_apply_of_ne_of_ne hu2_ne1.symm h01.symm]
    · by_cases hv1 : v = 1
      · subst hv1
        rw [swap_apply_right, swap_apply_of_ne_of_ne hu2_ne0 hu2_ne1, swap_apply_left, swap_apply_right]
      · by_cases hvu : v = u2
        · subst hvu
          rw [swap_apply_left, swap_apply_right, swap_apply_right,
            swap_apply_of_ne_of_ne hu2_ne0 hu2_ne1]
        · rw [swap_apply_of_ne_of_ne hvu hv1, swap_apply_of_ne_of_ne hv0 hv1,
            swap_apply_of_ne_of_ne hvu hv0]
  have hsw2 : swap 0 1 * swap u2 1 * swap u2 0 = swap u2 1 := by
    apply Equiv.ext; intro v
    simp only [Perm.mul_apply]
    by_cases hv0 : v = 0
    · subst hv0
      rw [swap_apply_right, swap_apply_left, swap_apply_right,
        swap_apply_of_ne_of_ne hu2_ne0.symm h01]
    · by_cases hv1 : v = 1
      · subst hv1
        rw [swap_apply_of_ne_of_ne hu2_ne1.symm h01.symm, swap_apply_right,
          swap_apply_of_ne_of_ne hu2_ne0 hu2_ne1]
      · by_cases hvu : v = u2
        · subst hvu
          rw [swap_apply_left, swap_apply_of_ne_of_ne hu2_ne0.symm h01, swap_apply_left,
            swap_apply_left]
        · rw [swap_apply_of_ne_of_ne hvu hv0, swap_apply_of_ne_of_ne hvu hv1,
            swap_apply_of_ne_of_ne hv0 hv1]
  have hcomm_z : swap 0 1 * z0 = z0 * swap 0 1 := by
    apply Equiv.ext; intro v
    simp only [Perm.mul_apply]
    by_cases hv0 : v = 0
    · subst hv0; simp [hz0_0, hz0_1]
    · by_cases hv1 : v = 1
      · subst hv1; simp [hz0_0, hz0_1]
      · have hzv0 : z0 v ≠ 0 := fun h => hv0 (z0.injective (h.trans hz0_0.symm))
        have hzv1 : z0 v ≠ 1 := fun h => hv1 (z0.injective (h.trans hz0_1.symm))
        rw [swap_apply_of_ne_of_ne hv0 hv1, swap_apply_of_ne_of_ne hzv0 hzv1]
  have hxyz0 : x0 * y0 * z0 = 1 := by
    simp only [x0, y0, z0, ← ext0_mul, hxyz, ext0_one]
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z'
        = swap u2 1 * x0 * (swap yu2 0 * y0) * swap 0 1 * (swap u2 1 * z0 * swap u2 1) * swap u2 0 := by
            simp only [x', y', z']; group
      _ = swap u2 1 * x0 * (y0 * swap u2 0) * swap 0 1 * (swap u2 1 * z0 * swap u2 1) * swap u2 0 := by
            rw [hcomm_y]
      _ = swap u2 1 * x0 * y0 * (swap u2 0 * swap 0 1 * swap u2 1) * z0 * swap u2 1 * swap u2 0 := by
            group
      _ = swap u2 1 * x0 * y0 * (swap 0 1 * z0) * swap u2 1 * swap u2 0 := by
            rw [hsw1]; group
      _ = swap u2 1 * x0 * y0 * (z0 * swap 0 1) * swap u2 1 * swap u2 0 := by
            rw [hcomm_z]
      _ = swap u2 1 * (x0 * y0 * z0) * (swap 0 1 * swap u2 1 * swap u2 0) := by group
      _ = swap u2 1 * 1 * swap u2 1 := by rw [hxyz0, hsw2]
      _ = 1 := by simp
  -- Basic action values of y' and z'
  have hy'_0 : y' 0 = 1 := by simp [y', hy0_1]
  have hy'_1 : y' 1 = 0 := by simp [y', hy0_0]
  have hy'_u2 : y' u2 = yu2 := by
    simp only [y', Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne hu2_ne0 hu2_ne1, hy0_u2]
  have hz'_0 : z' 0 = u2 := by
    simp only [z', Perm.mul_apply]
    rw [swap_apply_right, swap_apply_left, hz0_1, swap_apply_right]
  have hz'_u2 : z' u2 = 0 := by
    simp only [z', Perm.mul_apply]
    rw [swap_apply_left, swap_apply_of_ne_of_ne hu2_ne0.symm h01, hz0_0,
      swap_apply_of_ne_of_ne hu2_ne0.symm h01]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hxyz']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 2))))
    have hy'G : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz'G : z' ∈ G := Subgroup.subset_closure (by simp)
    have hstep_y : ∀ a : Fin d, y' a.succ.succ = (y a).succ.succ := by
      intro a
      have ha0 : a.succ.succ ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
      have ha1 : a.succ.succ ≠ (1 : Fin (d + 2)) := fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h)
      simp only [y', Perm.mul_apply]
      rw [swap_apply_of_ne_of_ne ha0 ha1]; simp [y0, ext0_succ]
    have hstep_z : ∀ a : Fin d, ∃ g ∈ G, g a.succ.succ = (z a).succ.succ := by
      intro a
      by_cases hau : a = u
      · rw [hau]
        by_cases hzu : z u = u
        · exact ⟨1, G.one_mem, by rw [hzu]; rfl⟩
        · refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hz'G hy'G) hz'G, ?_⟩
          simp only [Perm.mul_apply]
          rw [show u.succ.succ = u2 from rfl, hz'_u2, hy'_0]
          have hz'_1 : z' 1 = (z u).succ.succ := by
            simp only [z', Perm.mul_apply, swap_apply_of_ne_of_ne hu2_ne1.symm h01.symm, swap_apply_right]
            have hzu2 : z0 u2 = (z u).succ.succ := by simp [z0, u2, ext0_succ]
            rw [hzu2]
            have hne_u : (z u).succ.succ ≠ u2 := fun h =>
              hzu (Fin.succ_injective _ (Fin.succ_injective _ h))
            have hne_1 : (z u).succ.succ ≠ (1 : Fin (d + 2)) := fun h =>
              Fin.succ_ne_zero (z u) (Fin.succ_injective _ h)
            exact swap_apply_of_ne_of_ne hne_u hne_1
          exact hz'_1
      · have ha0 : a.succ.succ ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
        have ha1 : a.succ.succ ≠ (1 : Fin (d + 2)) := fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h)
        have hau2 : a.succ.succ ≠ u2 := fun h => hau (Fin.succ_injective _ (Fin.succ_injective _ h))
        have hza : z0 a.succ.succ = (z a).succ.succ := by simp [z0, ext0_succ]
        by_cases hza_u : z a = u
        · refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hz'G hy'G) hz'G, ?_⟩
          simp only [Perm.mul_apply]
          have hz_a : z' a.succ.succ = 1 := by
            simp only [z', Perm.mul_apply, swap_apply_of_ne_of_ne hau2 ha0,
              swap_apply_of_ne_of_ne hau2 ha1, hza, hza_u]
            exact swap_apply_left u2 1
          rw [hz_a, hy'_1, hz'_0, hza_u]
        · refine ⟨z', hz'G, ?_⟩
          simp only [z', Perm.mul_apply, swap_apply_of_ne_of_ne hau2 ha0,
            swap_apply_of_ne_of_ne hau2 ha1, hza]
          have hne_u : (z a).succ.succ ≠ u2 := fun h =>
            hza_u (Fin.succ_injective _ (Fin.succ_injective _ h))
          have hne_1 : (z a).succ.succ ≠ (1 : Fin (d + 2)) := fun h =>
            Fin.succ_ne_zero (z a) (Fin.succ_injective _ h)
          exact swap_apply_of_ne_of_ne hne_u hne_1
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ a : Fin d, ∃ g ∈ G, g a.succ.succ = (g0 a).succ.succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact ⟨y', hy'G, hstep_y a⟩
        · exact hstep_z a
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
        have h' : g (f⁻¹ a).succ.succ = a.succ.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ v : Fin (d + 2), ∃ g ∈ G, g 0 = v := by
      intro v
      refine Fin.cases ⟨1, G.one_mem, rfl⟩ (Fin.cases ⟨y', hy'G, hy'_0⟩ (fun a => ?_)) v
      rcases htr_yz u a with ⟨g0, hg0, hga⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgu⟩
      exact ⟨g * z', G.mul_mem hg hz'G, by rw [Perm.mul_apply, hz'_0, hgu, hga]⟩
    intro i j
    rcases hreach0 i with ⟨gi, hgi, hi⟩
    rcases hreach0 j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  -- Cycle types of y' and z'
  have hny01 : ¬ y0.SameCycle 0 1 := fun h => h01 (h.eq_of_left hy0_0)
  have hfy' : fullCycleType y' = fullCycleType y + {2} := by
    have h := fullCycleType_mul_swap y0 hny01
    have hfy0 : fullCycleType y0 = fullCycleType y + {1} + {1} := by
      simp [y0, ext0_fullCycleType]
    have ho0 : oL y0 0 = 1 := (oL_eq_one_iff y0 0).mpr hy0_0
    have ho1 : oL y0 1 = 1 := (oL_eq_one_iff y0 1).mpr hy0_1
    rw [hfy0, ho0, ho1] at h
    have hp : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hp] at h
    have hcancel : fullCycleType y' + ({1} + {1}) = (fullCycleType y + {2}) + ({1} + {1}) := by
      dsimp only [y']; rw [h]; abel
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = fullCycleType z + {2} := by
    let zc := swap u2 1 * z0 * swap u2 1
    have hzc_u2 : zc u2 = u2 := by simp [zc, hz0_1]
    have hzc_0 : zc 0 = 0 := by
      simp [zc, swap_apply_of_ne_of_ne hu2_ne0.symm h01, hz0_0]
    have hnz : ¬ zc.SameCycle u2 0 := fun h => hu2_ne0 (h.eq_of_left hzc_u2)
    have h := fullCycleType_mul_swap zc hnz
    have hfzc : fullCycleType zc = fullCycleType z + {1} + {1} := by
      have hconj : zc = swap u2 1 * z0 * (swap u2 1)⁻¹ := by simp [zc]
      rw [hconj, fullCycleType_conj]
      simp [z0, ext0_fullCycleType]
    have ho_u2 : oL zc u2 = 1 := (oL_eq_one_iff zc u2).mpr hzc_u2
    have ho_0 : oL zc 0 = 1 := (oL_eq_one_iff zc 0).mpr hzc_0
    rw [hfzc, ho_u2, ho_0] at h
    have hp : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hp] at h
    have hcancel : fullCycleType z' + ({1} + {1}) = (fullCycleType z + {2}) + ({1} + {1}) := by
      dsimp only [z']; rw [show swap u2 1 * z0 * swap u2 1 = zc from rfl, h]; abel
    exact add_right_cancel hcancel
  -- Cycle type and orbits of x' = swap u2 1 * (x0 * swap yu2 0)
  let x1 := x0 * swap yu2 0
  have hnx0_yu : ¬ x0.SameCycle yu2 0 := fun h => hyu2_ne0 (h.symm.eq_of_left hx0_0).symm
  have hoL_x0_u2 : oL x0 u2 = oL x u := by simp [x0, u2, ext0_oL_succ]
  have hoL_x0_yu2 : oL x0 yu2 = oL x (y u) := by simp [x0, yu2, ext0_oL_succ]
  have hoL_x0_0 : oL x0 0 = 1 := (oL_eq_one_iff x0 0).mpr hx0_0
  have hoL_x0_1 : oL x0 1 = 1 := (oL_eq_one_iff x0 1).mpr hx0_1
  have hnx0_u_yu : ¬ x0.SameCycle yu2 u2 := by
    intro hsc
    have h1 : (ext0 x).SameCycle (y u).succ u.succ := (ext0_sameCycle_succ (ext0 x) (y u).succ u.succ).mp hsc
    exact hnx ((ext0_sameCycle_succ x (y u) u).mp h1).symm
  have hnx0_0_u : ¬ x0.SameCycle 0 u2 := fun h => hu2_ne0 (h.eq_of_left hx0_0).symm
  have hnx0_yu_1 : ¬ x0.SameCycle yu2 1 := fun h => hyu2_ne1 (h.symm.eq_of_left hx0_1).symm
  have hnx0_0_1 : ¬ x0.SameCycle 0 1 := fun h => h01 (h.eq_of_left hx0_0)
  have hnx0_u_1 : ¬ x0.SameCycle u2 1 := fun h => hu2_ne1 (h.symm.eq_of_left hx0_1).symm
  have hnx1_u_1 : ¬ x1.SameCycle u2 1 := by
    rw [sameCycle_mul_swap_other x0 hnx0_u_yu hnx0_0_u]; exact hnx0_u_1
  have hoL_x1_u2 : oL x1 u2 = oL x u := by
    rw [oL_mul_swap_other x0 hnx0_u_yu hnx0_0_u, hoL_x0_u2]
  have hoL_x1_1 : oL x1 1 = 1 := by
    rw [oL_mul_swap_other x0 hnx0_yu_1 hnx0_0_1, hoL_x0_1]
  have hoL_x1_yu2 : oL x1 yu2 = oL x (y u) + 1 := by
    rw [oL_mul_swap_left x0 hnx0_yu, hoL_x0_yu2, hoL_x0_0]
  have hfx1 : fullCycleType x1 + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} + {1} := by
    have h := fullCycleType_mul_swap x0 hnx0_yu
    have hfx0 : fullCycleType x0 = fullCycleType x + {1} + {1} := by simp [x0, ext0_fullCycleType]
    rw [hfx0, hoL_x0_yu2, hoL_x0_0] at h
    have hp : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hp] at h
    have hc : (fullCycleType x1 + {oL x (y u)}) + {1} =
        (fullCycleType x + {oL x (y u) + 1} + {1}) + {1} := by
      calc (fullCycleType x1 + {oL x (y u)}) + {1}
          = fullCycleType x1 + ({oL x (y u)} + {1}) := by abel
        _ = fullCycleType x + {1} + {1} + {oL x (y u) + 1} := h
        _ = (fullCycleType x + {oL x (y u) + 1} + {1}) + {1} := by abel
    exact add_right_cancel hc
  -- Notice x' = swap u2 1 * x1 = swap u2 1 * (x1 * swap u2 1) * (swap u2 1)⁻¹!
  have hx'_conj : x' = swap u2 1 * (x1 * swap u2 1) * (swap u2 1)⁻¹ := by
    simp [x', x1, mul_assoc]
  have hfx' : fullCycleType x' + {oL x u, oL x (y u)} =
      fullCycleType x + {oL x u + 1, oL x (y u) + 1} := by
    rw [hx'_conj, fullCycleType_conj]
    have h := fullCycleType_mul_swap x1 hnx1_u_1
    rw [hoL_x1_u2, hoL_x1_1] at h
    have hp1 : ({oL x u, 1} : Multiset ℕ) = {oL x u} + {1} := rfl
    have hp2 : ({oL x u, oL x (y u)} : Multiset ℕ) = {oL x u} + {oL x (y u)} := rfl
    have hp3 : ({oL x u + 1, oL x (y u) + 1} : Multiset ℕ) = {oL x u + 1} + {oL x (y u) + 1} := rfl
    rw [hp1] at h; rw [hp2, hp3]
    have hc : (fullCycleType (x1 * swap u2 1) + {oL x u} + {oL x (y u)}) + {1} =
        (fullCycleType x + {oL x u + 1} + {oL x (y u) + 1}) + {1} := by
      calc (fullCycleType (x1 * swap u2 1) + {oL x u} + {oL x (y u)}) + {1}
          = (fullCycleType (x1 * swap u2 1) + ({oL x u} + {1})) + {oL x (y u)} := by abel
        _ = (fullCycleType x1 + {oL x u + 1}) + {oL x (y u)} := by rw [h]
        _ = (fullCycleType x1 + {oL x (y u)}) + {oL x u + 1} := by abel
        _ = (fullCycleType x + {oL x (y u) + 1} + {1}) + {oL x u + 1} := by rw [hfx1]
        _ = (fullCycleType x + {oL x u + 1} + {oL x (y u) + 1}) + {1} := by abel
    have hc' : fullCycleType (x1 * swap u2 1) + {oL x u} + {oL x (y u)} =
        fullCycleType x + {oL x u + 1} + {oL x (y u) + 1} := add_right_cancel hc
    simpa [add_assoc] using hc'
  -- Orbits of x' at u2, 1, yu2, 0
  have hsc_x'_iff : ∀ a b : Fin (d + 2),
      x'.SameCycle a b ↔ (x1 * swap u2 1).SameCycle (swap u2 1 a) (swap u2 1 b) := by
    intro a b
    rw [hx'_conj]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [conj_zpow, Perm.mul_apply, Perm.mul_apply] at hn
      have h1 := congrArg (swap u2 1) hn
      simpa using h1
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [conj_zpow, Perm.mul_apply, Perm.mul_apply]
      simpa using congrArg (swap u2 1) hn
  have hoL_x'_eq : ∀ a : Fin (d + 2), oL x' a = oL (x1 * swap u2 1) (swap u2 1 a) := by
    intro a
    simp only [oL]
    refine Finset.card_bij (fun b _ => swap u2 1 b) ?_ ?_ ?_
    · intro b hb; rw [mem_orbSet] at hb ⊢; exact (hsc_x'_iff a b).mp hb
    · intro b1 _ b2 _ h; exact (swap u2 1).injective h
    · intro b hb; refine ⟨swap u2 1 b, ?_, by simp⟩
      rw [mem_orbSet] at hb ⊢; exact (hsc_x'_iff a (swap u2 1 b)).mpr (by simpa using hb)
  have hsc_x'_u2_1 : x'.SameCycle u2 1 := by
    rw [hsc_x'_iff, swap_apply_left, swap_apply_right]
    exact ((sameCycle_mul_swap x1 hnx1_u_1 1).mpr (Or.inr (SameCycle.refl _ 1))).symm
  have hoL_x'_u2 : oL x' u2 = oL x u + 1 := by
    rw [oL_of_sameCycle hsc_x'_u2_1, hoL_x'_eq, swap_apply_right,
      oL_mul_swap_left x1 hnx1_u_1, hoL_x1_u2, hoL_x1_1]
  have hnx1_u_yu : ¬ x1.SameCycle u2 yu2 := by
    rw [sameCycle_mul_swap_other x0 hnx0_u_yu hnx0_0_u]
    exact fun h => hnx0_u_yu h.symm
  have hnx1_1_yu : ¬ x1.SameCycle 1 yu2 := by
    rw [sameCycle_mul_swap_other x0 hnx0_yu_1 hnx0_0_1]
    exact fun h => hnx0_yu_1 h.symm
  have hsw_yu2 : swap u2 1 yu2 = yu2 := by
    have hne : yu2 ≠ u2 := fun h => hnx0_u_yu (h ▸ SameCycle.refl _ _)
    exact swap_apply_of_ne_of_ne hne hyu2_ne1
  have hsw_0 : swap u2 1 0 = 0 := swap_apply_of_ne_of_ne hu2_ne0.symm h01
  have hoL_x'_yu2 : oL x' yu2 = oL x (y u) + 1 := by
    rw [hoL_x'_eq, hsw_yu2, oL_mul_swap_other x1 hnx1_u_yu hnx1_1_yu, hoL_x1_yu2]
  have hnx'_u2_yu2 : ¬ x'.SameCycle u2 yu2 := by
    rw [hsc_x'_iff, swap_apply_left, hsw_yu2]
    intro hsc
    have h1 := ((sameCycle_mul_swap x1 hnx1_u_1 1).mpr (Or.inr (SameCycle.refl _ 1))).trans hsc
    rcases (sameCycle_mul_swap x1 hnx1_u_1 yu2).mp h1 with h | h
    · exact hnx1_u_yu h
    · exact hnx1_1_yu h
  have hsc_x'_yu2_0 : x'.SameCycle yu2 0 := by
    rw [hsc_x'_iff, hsw_yu2, hsw_0, sameCycle_mul_swap_other x1 hnx1_u_yu hnx1_1_yu]
    exact (sameCycle_mul_swap x0 hnx0_yu 0).mpr (Or.inr (SameCycle.refl _ 0))
  -- Orbits of y' at u2, 0 and z' at 0
  have hny0_0_u2 : ¬ y0.SameCycle 0 u2 := fun h => hu2_ne0 (h.eq_of_left hy0_0).symm
  have hny0_1_u2 : ¬ y0.SameCycle 1 u2 := fun h => hu2_ne1 (h.eq_of_left hy0_1).symm
  have hoL_y'_u2 : oL y' u2 = oL y u := by
    rw [oL_mul_swap_other y0 hny0_0_u2 hny0_1_u2]; simp [y0, u2, ext0_oL_succ]
  have hny'_0_u2 : ¬ y'.SameCycle 0 u2 := by
    intro hsc
    rcases (sameCycle_mul_swap y0 hny01 u2).mp hsc with h | h
    · exact hny0_0_u2 h
    · exact hny0_1_u2 h
  have hoL_y'_0 : oL y' 0 = 2 := by
    rw [oL_mul_swap_left y0 hny01, (oL_eq_one_iff y0 0).mpr hy0_0, (oL_eq_one_iff y0 1).mpr hy0_1]
  have hoL_z'_0 : oL z' 0 = 2 := by
    let zc := swap u2 1 * z0 * swap u2 1
    have hzc_u2 : zc u2 = u2 := by simp [zc, hz0_1]
    have hzc_0 : zc 0 = 0 := by simp [zc, swap_apply_of_ne_of_ne hu2_ne0.symm h01, hz0_0]
    have hnz : ¬ zc.SameCycle u2 0 := fun h => hu2_ne0 (h.eq_of_left hzc_u2)
    have hsc0 : z'.SameCycle u2 0 := (sameCycle_mul_swap zc hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
    rw [← oL_of_sameCycle hsc0, oL_mul_swap_left zc hnz,
      (oL_eq_one_iff zc u2).mpr hzc_u2, (oL_eq_one_iff zc 0).mpr hzc_0]
  exact ⟨hxyz', htr', hfx', hfy', hfz', hoL_x'_u2, hoL_x'_yu2, hnx'_u2_yu2,
    hy'_u2, hoL_y'_u2, hny'_0_u2, hy'_0, hy'_1, hoL_y'_0,
    hsc_x'_u2_1, hsc_x'_yu2_0, hz'_0, hz'_u2, hoL_z'_0⟩

/-! ### Section 1: Core Two-Leaf Gluing, Lift, and `HasC2List` Engines -/

/-- Core digon-lift case (`3 ≤ y₀ ∨ ∃ x ∈ B₁, 3 ≤ x`) of `multiTree_lift_p2_at_b1`. -/
private lemma multiTree_lift_p2_at_b1_core {d₁ y₀ : ℕ} {B₁ C₁'' : Multiset ℕ}
    (hy0 : 2 ≤ y₀) (hB_ne : B₁ ≠ 0)
    (hB_pos : ∀ x ∈ B₁, 0 < x) (hC_pos : ∀ y ∈ C₁'', 0 < y)
    (hB_sum : B₁.sum = d₁) (hC_sum : y₀ + 1 + C₁''.sum = d₁)
    (hs1 : B₁.card + C₁''.card + 2 ≤ d₁)
    (hdig_cond : 3 ≤ y₀ ∨ ∃ x ∈ B₁, 3 ≤ x) :
    HasFaceAtGen (d₁ + 1) (B₁.card + C₁''.card + 1) 1
      ((B₁.card + C₁''.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (d₁ - (B₁.card + C₁''.card + 1) - 1) 1)
      ((y₀ + 1) ::ₘ 1 ::ₘ C₁'') (1 ::ₘ B₁) := by
  have hgcd1 : ((y₀ ::ₘ 1 ::ₘ C₁'') + B₁).gcd = 1 :=
    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self 1 _))))
  have hB_card1 : 1 ≤ B₁.card := Multiset.card_pos.mpr hB_ne
  have hdig : HasMultiTreeDigonAt d₁ (y₀ ::ₘ 1 ::ₘ C₁'') B₁ y₀ := by
    apply universal_multiTree_digonAt ((1 ::ₘ C₁'').card + 1 + B₁.card)
      rfl hB_ne hy0
      (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => h ▸ Nat.one_pos) (hC_pos y))
      hB_pos (by simp only [Multiset.sum_cons]; omega) hB_sum
      (by simp only [Multiset.card_cons]; omega)
      (by rw [hgcd1, one_mul]; simp only [Multiset.card_cons]; omega)
    rcases hdig_cond with hy3 | ⟨x, hx, hx3⟩
    · exact Or.inl hy3
    · exact Or.inr (Or.inl ⟨x, hx, hx3⟩)
  rcases hdig with ⟨x₀, y₀p, z₀, _, u₀, hxyz₀, htr₀, _, hfx₀, hfy₀, hfz₀, hyu₀, hxu₀, _, _⟩
  let x := x₀⁻¹; let y := z₀⁻¹; let z := y₀p⁻¹
  have hxyz : x * y * z = 1 := by
    dsimp only [x, y, z]
    calc x₀⁻¹ * z₀⁻¹ * y₀p⁻¹ = (y₀p * z₀ * x₀)⁻¹ := by group
      _ = (x₀⁻¹ * (x₀ * y₀p * z₀) * x₀)⁻¹ := by group
      _ = 1 := by rw [hxyz₀]; group
  have htr : Transitive x y z := by
    have hsub : Subgroup.closure ({x₀, y₀p, z₀} : Set (Perm (Fin d₁))) ≤
        Subgroup.closure ({x, y, z} : Set (Perm (Fin d₁))) := by
      rw [Subgroup.closure_le]; intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · simpa [x] using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : x ∈ ({x, y, z} : Set _)))
      · simpa [z] using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : z ∈ ({x, y, z} : Set _)))
      · simpa [y] using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : y ∈ ({x, y, z} : Set _)))
    intro i j; rcases htr₀ i j with ⟨g, hg, hij⟩; exact ⟨g, hsub hg, hij⟩
  set f₁ := B₁.card + C₁''.card + 1
  have hf1_eq : (y₀ ::ₘ 1 ::ₘ C₁'').card + B₁.card - 1 = f₁ := by simp only [Multiset.card_cons, f₁]; omega
  have hfx : fullCycleType x = f₁ ::ₘ Multiset.replicate (d₁ - f₁) 1 := by
    rw [show x = x₀⁻¹ from rfl, fullCycleType_inv, hfx₀, hf1_eq]
  have hfy : fullCycleType y = B₁ := by rw [show y = z₀⁻¹ from rfl, fullCycleType_inv, hfz₀]
  have hfz : fullCycleType z = y₀ ::ₘ 1 ::ₘ C₁'' := by rw [show z = y₀p⁻¹ from rfl, fullCycleType_inv, hfy₀]
  have hzu : oL z u₀ = y₀ := by rw [show z = y₀p⁻¹ from rfl, oL_inv, hyu₀]
  have hxu : oL x (y u₀) = 1 := by
    have h1 : x (y u₀) = z⁻¹ u₀ := by
      have hxy : x * y = z⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
      rw [← hxy, Perm.mul_apply]
    have hsc : x.SameCycle (y u₀) (x (y u₀)) := ⟨1, by simp⟩
    rw [oL_of_sameCycle hsc, h1, show z⁻¹ u₀ = y₀p u₀ from rfl, show x = x₀⁻¹ from rfl, oL_inv, hxu₀]
  have h1z : 1 ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self 1 _)
  rcases exists_mem_oL_of_mem_fullCycleType h1z with ⟨v₁, hv₁_oL⟩
  have hv1_fix : z v₁ = v₁ := (oL_eq_one_iff z v₁).mp hv₁_oL
  have hxv1_ne1 : oL x (y v₁) ≠ 1 := by
    intro h1
    have hfix_x : x (y v₁) = y v₁ := (oL_eq_one_iff x (y v₁)).mp h1
    have hxyz_v : x (y (z v₁)) = v₁ := by
      have := congrArg (fun p : Perm (Fin d₁) => p v₁) hxyz; simpa [Perm.mul_apply] using this
    rw [hv1_fix, hfix_x] at hxyz_v
    have hfix_y : y v₁ = v₁ := hxyz_v
    have hfix_xv : x v₁ = v₁ := by rwa [hfix_y] at hfix_x
    have hne : u₀ ≠ v₁ := fun h => by rw [h] at hzu; omega
    let K : Subgroup (Perm (Fin d₁)) := {
      carrier := { g | g v₁ = v₁ }
      mul_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, Perm.mul_apply]; rw [hb, ha]
      one_mem' := rfl
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        calc a⁻¹ v₁ = a⁻¹ (a v₁) := by rw [ha]
          _ = v₁ := perm_inv_apply a v₁
    }
    have hle : Subgroup.closure ({x, y, z} : Set (Perm (Fin d₁))) ≤ K := by
      rw [Subgroup.closure_le]; intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl <;> assumption
    rcases htr v₁ u₀ with ⟨g, hg, hgu⟩
    exact hne (hgu.symm.trans (hle hg))
  have hxv1_f1 : oL x (y v₁) = f₁ := by
    have hm := oL_mem_fullCycleType x (y v₁)
    rw [hfx] at hm
    rcases Multiset.mem_cons.mp hm with h | h
    · exact h
    · exact absurd (Multiset.mem_replicate.mp h).2 hxv1_ne1
  rcases lift_opB hxyz htr u₀ with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, _, _, _, _⟩
  let x' := ext0 x * swap (y u₀).succ (0 : Fin (d₁ + 1))
  let y' := ext0 y
  let z' := swap u₀.succ (0 : Fin (d₁ + 1)) * ext0 z
  have hfx' : fullCycleType x' = f₁ ::ₘ 2 ::ₘ Multiset.replicate (d₁ - f₁ - 1) 1 := by
    rw [hxu, hfx] at hfx1
    have hrep : Multiset.replicate (d₁ - f₁) 1 = 1 ::ₘ Multiset.replicate (d₁ - f₁ - 1) 1 := by
      conv_lhs => rw [show d₁ - f₁ = (d₁ - f₁ - 1) + 1 by omega, Multiset.replicate_succ]
    have h2 : fullCycleType x' + {1} = (f₁ ::ₘ 2 ::ₘ Multiset.replicate (d₁ - f₁ - 1) 1) + {1} := by
      rw [hfx1, show (1 : ℕ) + 1 = 2 from rfl, hrep]; simp only [← Multiset.singleton_add]; ac_rfl
    exact add_right_cancel h2
  have hfy' : fullCycleType y' = 1 ::ₘ B₁ := by rw [hfy1, hfy, multiset_add_singleton]
  have hfz' : fullCycleType z' = (y₀ + 1) ::ₘ 1 ::ₘ C₁'' := by
    rw [hzu, hfz] at hfz1
    have h2 : fullCycleType z' + {y₀} = ((y₀ + 1) ::ₘ 1 ::ₘ C₁'') + {y₀} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hoz_v1 : oL z' v₁.succ = 1 := by
    have hne1 : ¬ (ext0 z).SameCycle u₀.succ v₁.succ := fun hsc => by
      have := oL_of_sameCycle ((ext0_sameCycle_succ z u₀ v₁).mp hsc); omega
    have hne2 : ¬ (ext0 z).SameCycle 0 v₁.succ := fun hsc => ext0_not_sameCycle_zero z v₁ hsc.symm
    rw [show z' = swap u₀.succ 0 * ext0 z from rfl, oL_swap_mul_other (ext0 z) hne1 hne2,
      ext0_oL_succ, hv₁_oL]
  have hox_v1 : oL x' (y' v₁.succ) = f₁ := by
    have hyv : y' v₁.succ = (y v₁).succ := by simp [y', ext0_succ]
    rw [hyv]
    have hne1 : ¬ (ext0 x).SameCycle (y u₀).succ (y v₁).succ := fun hsc => by
      have := oL_of_sameCycle ((ext0_sameCycle_succ x (y u₀) (y v₁)).mp hsc); omega
    have hne2 : ¬ (ext0 x).SameCycle 0 (y v₁).succ := fun hsc => ext0_not_sameCycle_zero x (y v₁) hsc.symm
    rw [show x' = ext0 x * swap (y u₀).succ 0 from rfl, oL_mul_swap_other (ext0 x) hne1 hne2,
      ext0_oL_succ, hxv1_f1]
  exact hasFaceAtGen_of_black_corner x' y' z' v₁.succ hxyz1 htr1 hfx' hfy' hfz' hoz_v1 hox_v1

/-- Black-leaf `p = 2` corner lift (`multiTree_lift_p2_at_b1`):
    lifts a black `y₀`-digon (or `G6_33` when `y₀ = 2`, `B₁ ≤ 2`, `3 ∈ C₁''`) to `p = 2` + white
    `1`-leaf while exposing the black `1`-leaf corner `(f₁, 1)` (as `HasFaceAtGen` with `b ↔ c`
    swapped). ZERO `gcd` hypothesis (`1 ∈ C₁` is automatic!). -/
private lemma multiTree_lift_p2_at_b1 {d₁ y₀ : ℕ} {B₁ C₁'' : Multiset ℕ}
    (hy0 : 2 ≤ y₀) (hB_ne : B₁ ≠ 0)
    (hB_pos : ∀ x ∈ B₁, 0 < x) (hC_pos : ∀ y ∈ C₁'', 0 < y)
    (hB_sum : B₁.sum = d₁) (hC_sum : y₀ + 1 + C₁''.sum = d₁)
    (hs1 : B₁.card + C₁''.card + 2 ≤ d₁)
    (hdig_cond : 3 ≤ y₀ ∨ (∃ x ∈ B₁, 3 ≤ x) ∨ (∃ y ∈ C₁'', 3 ≤ y)) :
    HasFaceAtGen (d₁ + 1) (B₁.card + C₁''.card + 1) 1
      ((B₁.card + C₁''.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (d₁ - (B₁.card + C₁''.card + 1) - 1) 1)
      ((y₀ + 1) ::ₘ 1 ::ₘ C₁'') (1 ::ₘ B₁) := by
  by_cases hdig1 : 3 ≤ y₀ ∨ ∃ x ∈ B₁, 3 ≤ x
  · exact multiTree_lift_p2_at_b1_core hy0 hB_ne hB_pos hC_pos hB_sum hC_sum hs1 hdig1
  · have hy0_eq : y₀ = 2 := by clear * - hy0 hdig1; omega
    subst hy0_eq
    have hB_le2 : ∀ x ∈ B₁, x ≤ 2 := fun x hx => by
      by_contra hlt; exact hdig1 (Or.inr ⟨x, hx, by omega⟩)
    have hC3 : ∃ y₁ ∈ C₁'', 3 ≤ y₁ := by
      rcases hdig_cond with h | h | h
      · exact absurd (Or.inl h) hdig1
      · exact absurd (Or.inr h) hdig1
      · exact h
    rcases hC3 with ⟨y₁, hy₁_mem, hy₁3⟩
    by_cases hy₁4 : 4 ≤ y₁
    · set C_alt := 3 ::ₘ C₁''.erase y₁
      have hC_eq : C₁'' = y₁ ::ₘ C₁''.erase y₁ := (Multiset.cons_erase hy₁_mem).symm
      have hC_card : C_alt.card = C₁''.card := by
        have := congrArg Multiset.card hC_eq; simp only [C_alt, Multiset.card_cons] at this ⊢; omega
      have hC_sum' : (y₁ - 1) + 1 + C_alt.sum = d₁ := by
        have := congrArg Multiset.sum hC_eq
        simp only [C_alt, Multiset.sum_cons] at this ⊢; clear * - this hC_sum hy₁4; omega
      have hcore := multiTree_lift_p2_at_b1_core (d₁ := d₁) (y₀ := y₁ - 1) (B₁ := B₁) (C₁'' := C_alt)
        (by clear * - hy₁4; omega) hB_ne hB_pos
        (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun h => hC_pos y (Multiset.mem_of_mem_erase h)))
        hB_sum hC_sum' (by rw [hC_card]; exact hs1) (Or.inl (by clear * - hy₁4; omega))
      have hC_out : ((y₁ - 1) + 1) ::ₘ 1 ::ₘ C_alt = (2 + 1) ::ₘ 1 ::ₘ C₁'' := by
        rw [hC_eq, show y₁ - 1 + 1 = y₁ by clear * - hy₁4; omega]
        simp only [C_alt, ← Multiset.singleton_add]; abel
      rw [hC_card, hC_out] at hcore
      exact hcore
    · have hy₁_eq : y₁ = 3 := by clear * - hy₁3 hy₁4; omega
      subst hy₁_eq
      have h12 := multiset_12_card_sum hB_pos hB_le2
      have hC_card1 : 1 ≤ C₁''.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hy₁_mem)
      have hB_c2_3 : 3 ≤ B₁.count 2 := by clear * - h12 hB_sum hs1 hC_card1; omega
      have hB_card3 : 3 ≤ B₁.card := by clear * - h12 hB_c2_3; omega
      rcases multiset_sub_replicate (v := 2) (k := 3) hB_c2_3 with ⟨B_rest, hBr_eq⟩
      have hBr_pos : ∀ x ∈ B_rest, 0 < x := fun x hx =>
        hB_pos x (hBr_eq ▸ Multiset.mem_add.mpr (Or.inr hx))
      have hBr_card : B_rest.card + 3 = B₁.card := by
        have := congrArg Multiset.card hBr_eq; simp at this; clear * - this; omega
      have hBr_sum : B_rest.sum + 6 = d₁ := by
        have := congrArg Multiset.sum hBr_eq; simp at this; clear * - this hB_sum; omega
      set C_rest := C₁''.erase 3
      have hC_eq : C₁'' = 3 ::ₘ C_rest := (Multiset.cons_erase hy₁_mem).symm
      have hCr_pos : ∀ y ∈ C_rest, 0 < y := fun y hy => hC_pos y (Multiset.mem_of_mem_erase hy)
      have hCr_card : C_rest.card + 1 = C₁''.card := by
        have := congrArg Multiset.card hC_eq; simp at this; clear * - this; omega
      have hCr_sum : C_rest.sum + 3 = C₁''.sum := by
        have := congrArg Multiset.sum hC_eq; simp at this; clear * - this; omega
      have hMT : HasMultiTree (d₁ - 5) (1 ::ₘ B_rest) (1 ::ₘ C_rest) := by
        apply universal_multiTree ((1 ::ₘ B_rest).card + (1 ::ₘ C_rest).card) rfl
          Multiset.cons_ne_zero Multiset.cons_ne_zero
          (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ Nat.one_pos) (hBr_pos x))
          (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => h ▸ Nat.one_pos) (hCr_pos y))
          (by simp only [Multiset.sum_cons]; clear * - hBr_sum; omega)
          (by simp only [Multiset.sum_cons]; clear * - hC_sum hCr_sum; omega)
        rw [multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 _))), one_mul]
        simp only [Multiset.card_cons]; clear * - hBr_card hCr_card hs1; omega
      have hgl := glue_faceAtGen_multiTree_keep_black (k₂ := B₁.card + C₁''.card - 3)
        (by simp only [Multiset.card_cons]; clear * - hBr_card hCr_card; omega)
        G6_33_at_w1 hMT
      have hf_eq : 4 + (B₁.card + C₁''.card - 3) = B₁.card + C₁''.card + 1 := by
        clear * - hB_card3 hC_card1; omega
      have ha_eq : (4 + (B₁.card + C₁''.card - 3)) ::ₘ (({2} : Multiset ℕ) +
          Multiset.replicate (d₁ - 5 - (B₁.card + C₁''.card - 3)) 1) =
          (B₁.card + C₁''.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (d₁ - (B₁.card + C₁''.card + 1) - 1) 1 := by
        rw [hf_eq, show d₁ - 5 - (B₁.card + C₁''.card - 3) = d₁ - (B₁.card + C₁''.card + 1) - 1 by
          clear * - hs1 hB_card3 hC_card1; omega, Multiset.singleton_add]
      have hb_eq' : 1 ::ₘ ((3 ::ₘ ({3} : Multiset ℕ)) + C_rest) = (2 + 1) ::ₘ 1 ::ₘ C₁'' := by
        rw [hC_eq]; simp only [← Multiset.singleton_add]; abel
      have hc_eq' : (1 + 1) ::ₘ ((2 ::ₘ 2 ::ₘ ({1} : Multiset ℕ)) + B_rest) = 1 ::ₘ B₁ := by
        rw [hBr_eq, show Multiset.replicate 3 2 = 2 ::ₘ 2 ::ₘ ({2} : Multiset ℕ) from rfl]
        simp only [← Multiset.singleton_add]; abel
      rw [ha_eq, hf_eq, hb_eq', hc_eq'] at hgl
      exact hasFaceAtGen_cast (by clear * - hBr_sum; omega) hgl

/-- 2-target `HasC2List` constructor when `B.count 1 = 1` and `s ≥ 1`:
    produces `HasC2List (p + q + s) p q s` OR `(p + 1) (q - 1) s` with `w_tgt` in `C`! -/
private lemma hasC2_of_one_one_2target {p q s w_tgt : ℕ} {B : Multiset ℕ}
    (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hs1 : 1 ≤ s)
    (hB_pos : ∀ x ∈ B, 1 ≤ x) (h1B : B.count 1 = 1)
    (hcard : 2 * B.card + s = p + q) (hsum : B.sum = p + q + s)
    (hw_in : w_tgt ∈ B) (hw2 : 2 ≤ w_tgt)
    (hw_top : Even w_tgt ∨ ∀ y ∈ B, Odd y → y ≤ w_tgt + 2) :
    (∃ C' P Q : List ℕ, ((w_tgt :: C' ++ P ++ Q : List ℕ) : Multiset ℕ) = B ∧
      HasC2List (p + q + s) p q s (w_tgt :: C') P Q) ∨
    (∃ C' P Q : List ℕ, ((w_tgt :: C' ++ P ++ Q : List ℕ) : Multiset ℕ) = B ∧
      HasC2List (p + q + s) (p + 1) (q - 1) s (w_tgt :: C') P Q) := by
  have _ := hs1
  let L := B.sort (· ≤ ·)
  have hL_coe : (L : Multiset ℕ) = B := Multiset.sort_eq B (· ≤ ·)
  have hL_sort : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort B (· ≤ ·)
  have hL_pos : ∀ x ∈ L, 1 ≤ x := fun x hx => hB_pos x (hL_coe ▸ Multiset.mem_coe.mpr hx)
  let O := L.filter (fun x => decide (Odd x))
  let E := L.filter (fun x => decide (Even x))
  have hOE_perm : L.Perm (O ++ E) := by
    have hpart : ∀ (f : ℕ → Bool) (l : List ℕ), l.Perm (l.filter f ++ l.filter (fun x => !f x)) := by
      intro f l; induction l with
      | nil => exact List.Perm.refl []
      | cons a t ih =>
        cases hf : f a
        · simp only [List.filter_cons, hf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          exact (ih.cons a).trans List.perm_middle.symm
        · simp only [List.filter_cons, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
          exact ih.cons a
    have h1 := hpart (fun x => decide (Odd x)) L
    have h2 : L.filter (fun x => !decide (Odd x)) = E := by
      apply List.filter_congr; intro x _
      by_cases ho : Odd x
      · simp [ho, Nat.not_even_iff_odd.mpr ho]
      · simp [ho, Nat.not_odd_iff_even.mp ho]
    rwa [h2] at h1
  have hO_sort : O.Pairwise (· ≤ ·) := hL_sort.filter _
  have hO_odd : ∀ x ∈ O, Odd x := fun x hx => by simpa using (List.mem_filter.mp hx).2
  have hE_ev : ∀ x ∈ E, Even x ∧ 2 ≤ x := fun x hx => by
    have he : Even x := by simpa using (List.mem_filter.mp hx).2
    have hp := hL_pos x (List.mem_filter.mp hx).1
    rcases he with ⟨k, hk⟩; exact ⟨⟨k, hk⟩, by omega⟩
  have hO_ev_len : Even O.length := by
    have hsum_ev : Even L.sum := by
      rw [← Multiset.sum_coe, hL_coe, hsum]; exact ⟨B.card + s, by omega⟩
    have hpe := hOE_perm.sum_eq; rw [List.sum_append] at hpe
    have hE_sum_ev : Even E.sum := by
      have hsub : ∀ l : List ℕ, (∀ x ∈ l, Even x) → Even l.sum := by
        intro l; induction l with
        | nil => intro _; exact ⟨0, rfl⟩
        | cons a t ih =>
          intro h; rcases h a (List.mem_cons_self ..) with ⟨ka, hka⟩
          rcases ih (fun x hx => h x (List.mem_cons_of_mem a hx)) with ⟨kt, hkt⟩
          exact ⟨ka + kt, by simp [hka, hkt]; omega⟩
      exact hsub E (fun x hx => (hE_ev x hx).1)
    have hO_sum_ev : Even O.sum := by
      rcases hsum_ev with ⟨ks, hks⟩; rcases hE_sum_ev with ⟨ke, hke⟩; exact ⟨ks - ke, by omega⟩
    have hsub_o : ∀ l : List ℕ, (∀ x ∈ l, Odd x) → (Even l.sum ↔ Even l.length) := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro h; rcases h a (List.mem_cons_self ..) with ⟨ka, hka⟩
        have iht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
        simp only [List.sum_cons, List.length_cons]
        constructor
        · intro ⟨k, hk⟩; rw [hka] at hk
          have : ¬ Even t.sum := fun ⟨kt, hkt⟩ => by omega
          have : ¬ Even t.length := fun ht => this (iht.mpr ht)
          rcases Nat.not_even_iff_odd.mp this with ⟨kt, hkt⟩; exact ⟨kt + 1, by omega⟩
        · intro ⟨k, hk⟩
          have : ¬ Even t.length := fun ⟨kt, hkt⟩ => by omega
          have : ¬ Even t.sum := fun hs => this (iht.mp hs)
          rcases Nat.not_even_iff_odd.mp this with ⟨kt, hkt⟩; exact ⟨ka + kt + 1, by omega⟩
    exact (hsub_o O hO_odd).mp hO_sum_ev
  rcases hO_ev_len with ⟨oh, hO_len⟩
  let O1 := O.filter (fun x => decide (x = 1))
  let O3 := O.filter (fun x => decide (3 ≤ x))
  have hO_part : O.Perm (O1 ++ O3) := by
    have hpart : ∀ (f : ℕ → Bool) (l : List ℕ), l.Perm (l.filter f ++ l.filter (fun x => !f x)) := by
      intro f l; induction l with
      | nil => exact List.Perm.refl []
      | cons a t ih =>
        cases hf : f a
        · simp only [List.filter_cons, hf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          exact (ih.cons a).trans List.perm_middle.symm
        · simp only [List.filter_cons, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
          exact ih.cons a
    have h1 := hpart (fun x => decide (x = 1)) O
    have h2 : O.filter (fun x => !decide (x = 1)) = O3 := by
      apply List.filter_congr; intro x hx
      rcases hO_odd x hx with ⟨k, hk⟩
      by_cases h1 : x = 1
      · simp [h1]
      · simp [h1, show 3 ≤ x by omega]
    rwa [h2] at h1
  have hO1_len : O1.length = 1 := by
    have hcnt : ∀ l : List ℕ, (l.filter (fun x => decide (x = 1))).length = l.count 1 := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih => by_cases ha : a = 1 <;> simp [ha, ih]
    have h1 : O1.length = O.count 1 := hcnt O
    have h2 : O.count 1 = L.count 1 := by
      have := hOE_perm.count_eq 1; rw [List.count_append] at this
      have hE1 : E.count 1 = 0 := List.count_eq_zero.mpr (fun hm => by have := (hE_ev 1 hm).2; omega)
      omega
    have h3 : L.count 1 = B.count 1 := by rw [← Multiset.coe_count, hL_coe]
    omega
  have hO1_eq : O1 = [1] := by
    have hrep : O1 = List.replicate O1.length 1 :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx => by simpa using (List.mem_filter.mp hx).2⟩
    rw [hO1_len] at hrep; simpa using hrep
  have hO3_sort : O3.Pairwise (· ≤ ·) := hO_sort.filter _
  have hO3_ge3 : ∀ x ∈ O3, 3 ≤ x := fun x hx => by simpa using (List.mem_filter.mp hx).2
  have hO3_odd : ∀ x ∈ O3, Odd x := fun x hx => hO_odd x (List.mem_filter.mp hx).1
  have hO3_len : O3.length + 1 = 2 * oh := by
    have := hO_part.length_eq; rw [List.length_append, hO1_len] at this; omega
  have hoh1 : 1 ≤ oh := by omega
  have hO_wt : (O3.map (fun x => (x - 1) / 2)).sum + (E.map (fun x => (x - 1) / 2)).sum = oh + s := by
    have h1 := list_wt_identity hL_pos
    have hL_sum : L.sum = p + q + s := by rw [← Multiset.sum_coe, hL_coe]; exact hsum
    have hL_len : L.length = B.card := by rw [← Multiset.coe_card, hL_coe]
    have hwt_perm : (L.map (fun x => (x - 1) / 2)).sum =
        (O1.map (fun x => (x - 1) / 2)).sum + (O3.map (fun x => (x - 1) / 2)).sum +
        (E.map (fun x => (x - 1) / 2)).sum := by
      have hp1 : L.Perm ((O1 ++ O3) ++ E) := hOE_perm.trans (hO_part.append_right E)
      have hp2 := (hp1.map (fun x => (x - 1) / 2)).sum_eq
      simp only [List.map_append, List.sum_append] at hp2; exact hp2
    have hO1_wt : (O1.map (fun x => (x - 1) / 2)).sum = 0 := by rw [hO1_eq]; simp
    have hE_f : (L.filter (fun x => decide (Even x))).length = E.length := rfl
    have hOE_len : O.length + E.length = B.card := by
      have := hOE_perm.length_eq; rw [List.length_append, hL_len] at this; exact this.symm
    rw [hwt_perm, hO1_wt, zero_add, hE_f, hL_sum, hL_len] at h1; omega
  let C_odd0 := O3.drop (oh - 1)
  let R_odd0 := O3.take (oh - 1)
  have hO3_sp : O3 = R_odd0 ++ C_odd0 := (List.take_append_drop _ _).symm
  have hC0_len : C_odd0.length = oh := by simp [C_odd0]; omega
  have hR0_len : R_odd0.length = oh - 1 := by simp [R_odd0]; omega
  have hR0_le_C0 : ∀ x ∈ R_odd0, ∀ y ∈ C_odd0, x ≤ y := by
    intro x hx y hy; rw [List.mem_iff_getElem] at hx hy
    rcases hx with ⟨i, hi, rfl⟩; rcases hy with ⟨j, hj, rfl⟩
    simp only [R_odd0, C_odd0, List.getElem_take, List.getElem_drop]
    exact hO3_sort.rel_get_of_lt (Fin.mk_lt_mk.mpr (by simp [R_odd0] at hi; omega))
  have hwt_sp : (O3.map (fun x => (x - 1) / 2)).sum =
      (R_odd0.map (fun x => (x - 1) / 2)).sum + (C_odd0.map (fun x => (x - 1) / 2)).sum := by
    conv_lhs => rw [hO3_sp]; simp
  have hwt_C0_ge : oh ≤ (C_odd0.map (fun x => (x - 1) / 2)).sum := by
    have := list_map_wt_sum_ge (L := C_odd0) (m := 1)
      (fun x hx => by have := hO3_ge3 x (List.mem_of_mem_drop hx); omega)
    simpa [hC0_len] using this
  have hR0_wt_le_s : (R_odd0.map (fun x => (x - 1) / 2)).sum ≤ s := by omega
  have hw_L : w_tgt ∈ L := Multiset.mem_coe.mp (hL_coe.symm ▸ hw_in)
  have hsplit_O3 : ∃ C_odd R_odd : List ℕ,
      O3.Perm (C_odd ++ R_odd) ∧ C_odd.length = oh ∧ (Odd w_tgt → w_tgt ∈ C_odd) ∧
      (R_odd.map (fun y => (y - 1) / 2)).sum ≤ s ∧
      (((R_odd.map (fun y => (y - 1) / 2)).sum = s ∧ ∀ x ∈ R_odd, x = 3) ∨
        ((R_odd.map (fun y => (y - 1) / 2)).sum < s ∧
          ∀ x ∈ R_odd, (x - 1) / 2 ≤ s - (R_odd.map (fun y => (y - 1) / 2)).sum + 1)) := by
    by_cases hkeep : Even w_tgt ∨ w_tgt ∈ C_odd0
    · refine ⟨C_odd0, R_odd0, by rw [hO3_sp]; exact List.perm_append_comm, hC0_len,
        fun ho => hkeep.elim (fun he => absurd he (Nat.not_even_iff_odd.mpr ho)) id, hR0_wt_le_s, ?_⟩
      by_cases hsat : (R_odd0.map (fun x => (x - 1) / 2)).sum = s
      · left; refine ⟨hsat, fun x hx => ?_⟩
        have hC0_ne : C_odd0 ≠ [] := List.ne_nil_of_length_pos (by omega)
        rcases List.exists_mem_of_ne_nil C_odd0 hC0_ne with ⟨y, hy⟩
        have hy_wt1 : (y - 1) / 2 ≤ 1 := by
          rcases list_perm_cons_of_mem hy with ⟨Ct, hCt⟩
          have hwt_eq := (hCt.map (fun z => (z - 1) / 2)).sum_eq
          have hCt_ge := list_map_wt_sum_ge (L := Ct) (m := 1)
            (fun z hz => by have := hO3_ge3 z (List.mem_of_mem_drop (hCt.mem_iff.mpr (List.mem_cons_of_mem y hz))); omega)
          have hlen_eq := hCt.length_eq
          simp only [List.map_cons, List.sum_cons, List.length_cons, mul_one] at hwt_eq hCt_ge hlen_eq
          omega
        have hx_le := hR0_le_C0 x hx y hy
        have hx3 := hO3_ge3 x (List.mem_of_mem_take hx)
        rcases hO3_odd y (List.mem_of_mem_drop hy) with ⟨ky, hky⟩; omega
      · right; refine ⟨by omega, fun x hx => ?_⟩
        have hoh2 : 2 ≤ oh := by
          by_contra h1; have : R_odd0 = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [this] at hx; simp at hx
        have hC0_ge_x : oh * ((x - 1) / 2) ≤ (C_odd0.map (fun y => (y - 1) / 2)).sum := by
          have := list_map_wt_sum_ge (L := C_odd0) (m := (x - 1) / 2)
            (fun y hy => by have := hR0_le_C0 x hx y hy; omega)
          rwa [hC0_len] at this
        have hx1 : 1 ≤ (x - 1) / 2 := by have := hO3_ge3 x (List.mem_of_mem_take hx); omega
        have hmul : 2 * ((x - 1) / 2 - 1) ≤ oh * ((x - 1) / 2 - 1) := Nat.mul_le_mul_right _ hoh2
        simp only [Nat.mul_sub, mul_one] at hmul; omega
    · push Not at hkeep
      have hw_odd : Odd w_tgt := Nat.not_even_iff_odd.mp hkeep.1
      have hw_O3 : w_tgt ∈ O3 := List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨hw_L, by simpa using hw_odd⟩, by rcases hw_odd with ⟨k, hk⟩; simp; omega⟩
      have hw_R0 : w_tgt ∈ R_odd0 :=
        (List.mem_append.mp (hO3_sp ▸ hw_O3)).elim id (fun h => absurd h hkeep.2)
      have hoh2 : 2 ≤ oh := by
        by_contra h1; have : R_odd0 = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [this] at hw_R0; simp at hw_R0
      have hw_top' : ∀ y ∈ O3, y ≤ w_tgt + 2 :=
        (hw_top.elim (fun he => absurd he hkeep.1) id) |> fun h y hy =>
          h y (hL_coe ▸ Multiset.mem_coe.mpr (List.mem_filter.mp (List.mem_filter.mp hy).1).1) (hO3_odd y hy)
      have hC0_all : ∀ y ∈ C_odd0, y = w_tgt + 2 := by
        intro y hy
        have hge := hR0_le_C0 w_tgt hw_R0 y hy
        have hle := hw_top' y (List.mem_of_mem_drop hy)
        have hne : y ≠ w_tgt := fun h => hkeep.2 (h ▸ hy)
        rcases hw_odd with ⟨kw, hkw⟩; rcases hO3_odd y (List.mem_of_mem_drop hy) with ⟨ky, hky⟩; omega
      cases hC0_eq : C_odd0 with
      | nil => have := congrArg List.length hC0_eq; simp [hC0_len] at this; omega
      | cons y0 Ct =>
        have hy0_eq : y0 = w_tgt + 2 := hC0_all y0 (hC0_eq ▸ List.mem_cons_self ..)
        rcases list_perm_cons_of_mem hw_R0 with ⟨Rt, hRt⟩
        let C_odd := w_tgt :: Ct
        let R_odd := y0 :: Rt
        have hperm : O3.Perm (C_odd ++ R_odd) := by
          rw [hO3_sp, hC0_eq]
          have h1 : (R_odd0 ++ (y0 :: Ct)).Perm ((w_tgt :: Rt) ++ (y0 :: Ct)) := hRt.append_right _
          have h2 : (Rt ++ (y0 :: Ct)).Perm (y0 :: (Rt ++ Ct)) := List.perm_middle
          have h3 : (y0 :: (Rt ++ Ct)).Perm (y0 :: (Ct ++ Rt)) := List.Perm.cons y0 List.perm_append_comm
          have h4 : (y0 :: (Ct ++ Rt)).Perm (Ct ++ (y0 :: Rt)) := List.perm_middle.symm
          exact h1.trans (List.Perm.cons w_tgt (h2.trans (h3.trans h4)))
        have hw3 : 3 ≤ w_tgt := hO3_ge3 w_tgt hw_O3
        have hwt_C0_val : (C_odd0.map (fun x => (x - 1) / 2)).sum = oh * ((y0 - 1) / 2) := by
          have h1 : C_odd0 = List.replicate oh y0 :=
            List.eq_replicate_iff.mpr ⟨hC0_len, fun y hy => by rw [hC0_all y hy, hy0_eq]⟩
          rw [h1, List.map_replicate, List.sum_replicate, smul_eq_mul]
        have hwt_R_eq : (R_odd.map (fun x => (x - 1) / 2)).sum =
            (R_odd0.map (fun x => (x - 1) / 2)).sum + 1 := by
          have h1 := (hRt.map (fun x => (x - 1) / 2)).sum_eq
          simp only [R_odd, List.map_cons, List.sum_cons] at h1 ⊢; omega
        have hmul : 2 * ((y0 - 1) / 2 - 1) ≤ oh * ((y0 - 1) / 2 - 1) := Nat.mul_le_mul_right _ hoh2
        simp only [Nat.mul_sub, mul_one] at hmul
        refine ⟨C_odd, R_odd, hperm, ?_, fun _ => List.mem_cons_self .., by omega,
          Or.inr ⟨by omega, fun x hx => ?_⟩⟩
        · have := congrArg List.length hC0_eq; simp [C_odd, hC0_len] at this ⊢; omega
        · rcases List.mem_cons.mp hx with rfl | hxt
          · omega
          · have hx_R0 : x ∈ R_odd0 := hRt.mem_iff.mpr (List.mem_cons_of_mem w_tgt hxt)
            have hx_le := hR0_le_C0 x hx_R0 y0 (hC0_eq ▸ List.mem_cons_self ..); omega
  rcases hsplit_O3 with ⟨C_odd, R_odd, hO3_perm, hCodd_len, hw_Codd, hRodd_wt_le, hRodd_dich⟩
  let C0 := E ++ C_odd
  let R := R_odd ++ O1
  have hL_CR : L.Perm (C0 ++ R) := by
    have h1 : L.Perm (E ++ O) := hOE_perm.trans List.perm_append_comm
    have h2 : O.Perm (C_odd ++ R) :=
      hO_part.trans (List.perm_append_comm.trans ((hO3_perm.append_right O1).trans (by simp [R, List.append_assoc])))
    exact h1.trans ((h2.append_left E).trans (by simp [C0, List.append_assoc]))
  have hC0_ge2 : ∀ x ∈ C0, 2 ≤ x := fun x hx => by
    rcases List.mem_append.mp hx with hE | hC
    · exact (hE_ev x hE).2
    · have := hO3_ge3 x (hO3_perm.mem_iff.mpr (List.mem_append_left _ hC)); omega
  have hw_C0 : w_tgt ∈ C0 := by
    by_cases he : Even w_tgt
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hw_L, by simpa using he⟩)
    · exact List.mem_append_right _ (hw_Codd (Nat.not_even_iff_odd.mp he))
  have hC0_has3 : ∃ x ∈ C0, 3 ≤ x := by
    have hne : C_odd ≠ [] := List.ne_nil_of_length_pos (by omega)
    rcases List.exists_mem_of_ne_nil C_odd hne with ⟨x, hx⟩
    exact ⟨x, List.mem_append_right _ hx, hO3_ge3 x (hO3_perm.mem_iff.mpr (List.mem_append_left _ hx))⟩
  have hR_odd : ∀ x ∈ R, Odd x := fun x hx => by
    rcases List.mem_append.mp hx with hR | h1
    · exact hO3_odd x (hO3_perm.mem_iff.mpr (List.mem_append_right _ hR))
    · rw [hO1_eq] at h1; simp at h1; rw [h1]; exact ⟨0, rfl⟩
  have hR_pos : ∀ x ∈ R, 1 ≤ x := fun x hx => by rcases hR_odd x hx with ⟨k, hk⟩; omega
  have hC0_odd_len : (C0.filter (fun x => decide (Odd x))).length = oh := by
    simp only [C0, List.filter_append, List.length_append]
    have hE0 : (E.filter (fun x => decide (Odd x))).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx; simp only [decide_eq_true_eq]; exact Nat.not_odd_iff_even.mpr (hE_ev x hx).1
    have hC1 : (C_odd.filter (fun x => decide (Odd x))).length = C_odd.length := by
      rw [List.filter_eq_self.mpr (fun x hx => by
        simp [hO3_odd x (hO3_perm.mem_iff.mpr (List.mem_append_left _ hx))])]
    omega
  have hR_odd_len : (R.filter (fun x => decide (Odd x))).length = R.length := by
    rw [List.filter_eq_self.mpr (fun x hx => by simp [hR_odd x hx])]
  have hR_len : R.length = oh := by
    have h1 := hO3_perm.length_eq; rw [List.length_append] at h1
    simp only [R, List.length_append, hO1_len]; omega
  by_cases hA : min p q ≤ C0.length
  · left
    exact hasC2_two_ones_caseA hp2 (by omega) hL_coe hL_CR hcard hsum hC0_ge2 hw_C0 hC0_has3
      hR_pos hC0_odd_len hR_odd_len (by omega) (by omega) hA
  · have hC0_lt_p : C0.length < p := by omega
    have hC0_lt_q : C0.length < q := by omega
    have hCR_len : C0.length + R.length = B.card := by
      have := hL_CR.length_eq; rw [List.length_append, ← Multiset.coe_card, hL_coe] at this; omega
    have hRodd_len : R_odd.length = oh - 1 := by simp only [R, List.length_append, hO1_len] at hR_len; omega
    have hR_wt_eq : (R.map (fun x => (x - 1) / 2)).sum = (R_odd.map (fun x => (x - 1) / 2)).sum := by
      simp [R, hO1_eq]
    have hW_R_eq : (R.map (fun x => (x - 1) / 2)).sum + 2 * R.length =
        (R_odd.map (fun x => (x - 1) / 2)).sum + 2 * R_odd.length + 2 := by rw [hR_wt_eq]; omega
    let S : ℕ → ℕ := fun k => ((R_odd.take k).map (fun x => (x - 1) / 2)).sum + 2 * k
    have hS0 : S 0 = 0 := by simp [S]
    have hS_step : ∀ (k : ℕ) (hk : k < R_odd.length), S (k + 1) = S k + (R_odd[k]'hk - 1) / 2 + 2 := by
      intro k hk
      simp only [S, List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]; omega
    have hS_mono : ∀ k < R_odd.length, S k ≤ S (k + 1) := fun k hk => by rw [hS_step k hk]; omega
    have hS_top : S R_odd.length = (R_odd.map (fun x => (x - 1) / 2)).sum + 2 * R_odd.length := by
      dsimp only [S]; rw [List.take_length]
    have hS_le_top : ∀ k ≤ R_odd.length, S k ≤ S R_odd.length := by
      intro k hk
      have hsp := (list_map_sum_take_drop R_odd (fun x => (x - 1) / 2) k).symm
      rw [hS_top, hsp]; dsimp only [S]; omega
    have hfinish_k : ∀ (k : ℕ) (hk : k ≤ R_odd.length) (use1 : Bool) (p' q' : ℕ),
        p' + q' = p + q → 2 ≤ p' → 2 ≤ q' →
        C0.length + S k + (if use1 then 2 else 0) ≤ p' →
        C0.length + (S R_odd.length - S k) + (if use1 then 0 else 2) ≤ q' →
        ∃ C' P Q : List ℕ, ((w_tgt :: C' ++ P ++ Q : List ℕ) : Multiset ℕ) = B ∧
          HasC2List (p + q + s) p' q' s (w_tgt :: C') P Q := by
      intro k hk use1 p' q' hpq' _hp'2 _hq'2 hP_le hQ_le
      have hlen_t : (R_odd.take k).length = k := List.length_take_of_le hk
      have hlen_d : (R_odd.drop k).length = R_odd.length - k := by simp
      have hwt_spR : (R_odd.map (fun x => (x - 1) / 2)).sum =
          ((R_odd.take k).map (fun x => (x - 1) / 2)).sum +
          ((R_odd.drop k).map (fun x => (x - 1) / 2)).sum :=
        (list_map_sum_take_drop R_odd (fun x => (x - 1) / 2) k).symm
      have hS_sub : S R_odd.length - S k =
          ((R_odd.drop k).map (fun x => (x - 1) / 2)).sum + 2 * (R_odd.drop k).length := by
        rw [hS_top, hwt_spR, hlen_d]; dsimp [S]; omega
      rcases list_perm_cons_of_mem hw_C0 with ⟨C', hC'⟩
      have hCR_sum : C0.sum + R.sum = p' + q' + s := by
        have := hL_CR.sum_eq; rw [List.sum_append, ← Multiset.sum_coe, hL_coe] at this; omega
      rw [← hpq']
      cases use1
      · refine hasC2_two_ones_finish hL_coe hL_CR hC' hw_C0 hC0_ge2 hR_odd hC0_odd_len (by omega)
          (by omega) hCR_sum (P := R_odd.take k) (Q := R_odd.drop k ++ O1) ?_ ?_ ?_
        · simp only [R]; rw [← List.append_assoc, List.take_append_drop]
        · dsimp only [S] at hP_le; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hP_le
          rw [hlen_t]; clear * - hP_le; omega
        · simp only [List.map_append, List.sum_append, List.length_append, hO1_eq, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
          rw [hS_sub] at hQ_le; simp only [Bool.false_eq_true, ↓reduceIte] at hQ_le
          clear * - hQ_le; omega
      · refine hasC2_two_ones_finish hL_coe hL_CR hC' hw_C0 hC0_ge2 hR_odd hC0_odd_len (by omega)
          (by omega) hCR_sum (P := O1 ++ R_odd.take k) (Q := R_odd.drop k) ?_ ?_ ?_
        · simp only [R]
          have h1 : (O1 ++ R_odd.take k) ++ R_odd.drop k = O1 ++ R_odd := by
            rw [List.append_assoc, List.take_append_drop]
          rw [h1]; exact List.perm_append_comm
        · simp only [List.map_append, List.sum_append, List.length_append, hlen_t, hO1_eq,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
          dsimp only [S] at hP_le; simp only [↓reduceIte] at hP_le
          clear * - hP_le; omega
        · rw [hS_sub] at hQ_le; simp only [↓reduceIte, add_zero] at hQ_le
          clear * - hQ_le; omega
    -- Target interval for (p, q) is [lo, hi] with width slack = s - wt(R_odd), and for (p+1, q-1) is [lo+1, hi+1]!
    -- Notice: A = lo = C0.length + S R_odd.length + 2 - q, hi = p - C0.length, hi - lo = slack!
    -- We look for v ∈ [lo, hi + 1] achieved by S k or S k + 2!
    let lo := C0.length + S R_odd.length + 2 - q
    let hi := p - C0.length
    have hlo_le_hi : lo ≤ hi := by
      dsimp [lo, hi]; rw [hS_top]; omega
    have hlo_le_top2 : lo ≤ S R_odd.length + 2 := by dsimp [lo]; omega
    have hhit_to_goal : ∀ (k : ℕ) (hk : k ≤ R_odd.length) (use1 : Bool),
        let val := S k + (if use1 then 2 else 0)
        lo ≤ val → val ≤ hi + 1 →
        (∃ C' P Q : List ℕ, ((w_tgt :: C' ++ P ++ Q : List ℕ) : Multiset ℕ) = B ∧
          HasC2List (p + q + s) p q s (w_tgt :: C') P Q) ∨
        (∃ C' P Q : List ℕ, ((w_tgt :: C' ++ P ++ Q : List ℕ) : Multiset ℕ) = B ∧
          HasC2List (p + q + s) (p + 1) (q - 1) s (w_tgt :: C') P Q) := by
      intro k hk use1 val hlo_v hhi_v
      have hSk_le : S k ≤ S R_odd.length := hS_le_top k hk
      have huse : (if use1 then 2 else 0) + (if use1 then 0 else 2) = 2 := by cases use1 <;> rfl
      by_cases hv_le : val ≤ hi
      · left; exact hfinish_k k hk use1 p q rfl hp2 (by omega)
          (by dsimp [val, hi] at hv_le; omega) (by dsimp [val, lo] at hlo_v; omega)
      · right
        have hv_eq : val = hi + 1 := by omega
        exact hfinish_k k hk use1 (p + 1) (q - 1) (by omega) (by omega) (by omega)
          (by dsimp [val, hi] at hv_eq; omega) (by dsimp [val, lo, hi] at hv_eq hlo_le_hi; omega)
    rcases hRodd_dich with ⟨hsat, hall3⟩ | ⟨hlt_s, hstep_ub⟩
    · -- Every x ∈ R_odd is 3, so S k = 3 * k! Union {3k, 3k+2} covers all of [0, 3m+2] except 3k+1!
      have hS_3k : ∀ k ≤ R_odd.length, S k = 3 * k := by
        intro k hk; induction k with
        | zero => simp [S]
        | succ k ihk =>
          rw [hS_step k (by omega), ihk (by omega), hall3 R_odd[k] (List.getElem_mem (by omega))]; omega
      have hlo_ub : lo ≤ 3 * R_odd.length + 2 := by rw [← hS_3k R_odd.length le_rfl]; exact hlo_le_top2
      by_cases hmod0 : lo % 3 = 0
      · exact hhit_to_goal (lo / 3) (by omega) false (by rw [hS_3k _ (by omega)]; simp; omega)
          (by rw [hS_3k _ (by omega)]; simp; omega)
      · by_cases hmod2 : lo % 3 = 2
        · exact hhit_to_goal (lo / 3) (by omega) true (by rw [hS_3k _ (by omega)]; simp; omega)
            (by rw [hS_3k _ (by omega)]; simp; omega)
        · have hmod1 : lo % 3 = 1 := by omega
          exact hhit_to_goal (lo / 3) (by omega) true (by rw [hS_3k _ (by omega)]; simp; omega)
            (by rw [hS_3k _ (by omega)]; simp; omega)
    · -- wt(R_odd) < s: slack = hi - lo >= 1, step(k) <= slack + 3, so {S k, S k + 2} cannot jump [lo, hi + 1]!
      have hex_ge : ∃ k, k ≤ R_odd.length ∧ lo ≤ S k + 2 := ⟨R_odd.length, le_rfl, hlo_le_top2⟩
      let k := Nat.find hex_ge
      have hk_spec : k ≤ R_odd.length ∧ lo ≤ S k + 2 := Nat.find_spec hex_ge
      by_cases hk0 : k = 0
      · have h0 : lo ≤ 2 := by simpa [hk0, hS0] using hk_spec.2
        by_cases hlo0 : lo = 0
        · exact hhit_to_goal 0 (Nat.zero_le _) false (by simp [hS0]; omega) (by simp [hS0])
        · exact hhit_to_goal 0 (Nat.zero_le _) true (by simp [hS0]; omega)
            (by simp [hS0]; dsimp [lo, hi] at hlo0 hlo_le_hi ⊢; rw [hS_top] at hlo0 hlo_le_hi; omega)
      · have hk_prev_lt : S (k - 1) + 2 < lo := by
          by_contra hge
          exact Nat.find_min hex_ge (show k - 1 < k by omega) ⟨by omega, by omega⟩
        have hstep_k : S k ≤ S (k - 1) + (s - (R_odd.map (fun y => (y - 1) / 2)).sum) + 3 := by
          have hs1 := hS_step (k - 1) (by omega)
          have hsub := hstep_ub R_odd[k - 1] (List.getElem_mem (by omega))
          rw [show k - 1 + 1 = k by omega] at hs1; omega
        have hslack_eq : hi - lo = s - (R_odd.map (fun y => (y - 1) / 2)).sum := by
          dsimp [lo, hi]; rw [hS_top]; omega
        by_cases hsk_ge : lo ≤ S k
        · exact hhit_to_goal k hk_spec.1 false (by simp; omega) (by simp; omega)
        · exact hhit_to_goal k hk_spec.1 true (by simp; omega) (by simp; omega)

/-- Direct zero-GCD driver for `ModeW_w2eq1` (`T₁` white digon at `wg - 1` with `1 ∈ B₁`;
    `T₂` `multiTree_lift_p2_at_w` at white `1`, black `y₀ = yl - 1` with `1 ∈ B₂₀`!). -/
private lemma realizable_ModeW_w2eq1 {d f_a f_b s wg yl kb kc : ℕ}
    {b c Sb1 Sb2 Sc1 Sc2 : Multiset ℕ} {Lb Lc : List ℕ}
    (hd : d = f_a + f_b + 2 + s) (hfa : 4 ≤ f_a) (hfb : 4 ≤ f_b)
    (hwg : 3 ≤ wg) (hyl : 3 ≤ yl)
    (hcard : b.card + c.card = f_a + f_b + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_eq : b = wg ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = yl ::ₘ (Lc : Multiset ℕ))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y)
    (hK : kb + kc = f_a - 1) (hkc1 : 1 ≤ kc)
    (hLc_sp : (Lc : Multiset ℕ) = Sc1 + Sc2) (hSc1_card : Sc1.card = kc)
    (hLb_sp : (Lb : Multiset ℕ) = Sb1 + Sb2) (hSb1_card : Sb1.card = kb)
    (hsc_lo : f_a + 1 ≤ Sc1.sum) (hsc_hi : Sc1.sum ≤ f_a + s + 1)
    (hsb_eq : Sb1.sum + wg = Sc1.sum)
    (hdig1 : 4 ≤ wg ∨ ∃ y ∈ Sc1, 3 ≤ y)
    (hdig2 : 4 ≤ yl ∨ 3 ∈ Sc2 ∨ ∃ x ∈ Sb2, 3 ≤ x) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f_b ::ₘ f_a ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hSb1_pos : ∀ x ∈ Sb1, 0 < x := fun x hx =>
    hLb_pos x (Multiset.mem_coe.mp (hLb_sp ▸ Multiset.mem_add.mpr (Or.inl hx)))
  have hSb2_pos : ∀ x ∈ Sb2, 0 < x := fun x hx =>
    hLb_pos x (Multiset.mem_coe.mp (hLb_sp ▸ Multiset.mem_add.mpr (Or.inr hx)))
  have hSc1_pos : ∀ y ∈ Sc1, 0 < y := fun y hy => by
    have := hLc_ge2 y (Multiset.mem_coe.mp (hLc_sp ▸ Multiset.mem_add.mpr (Or.inl hy))); omega
  have hSc2_ge2 : ∀ y ∈ Sc2, 2 ≤ y := fun y hy =>
    hLc_ge2 y (Multiset.mem_coe.mp (hLc_sp ▸ Multiset.mem_add.mpr (Or.inr hy)))
  have hb_card_eq : Lb.length + 3 = b.card := by
    have := congrArg Multiset.card hb_eq; simp at this; omega
  have hc_card_eq : Lc.length + 1 = c.card := by
    have := congrArg Multiset.card hc_eq; simp at this; omega
  have hSb2_card : Sb2.card + kb = Lb.length := by
    have := congrArg Multiset.card hLb_sp; simp [hSb1_card] at this; omega
  have hSc2_card : Sc2.card + kc = Lc.length := by
    have := congrArg Multiset.card hLc_sp; simp [hSc1_card] at this; omega
  have hSb2_sum : Sb1.sum + Sb2.sum + wg + 2 = d := by
    have h1 := congrArg Multiset.sum hb_eq; have h2 := congrArg Multiset.sum hLb_sp
    simp at h1 h2; omega
  have hSc2_sum : Sc1.sum + Sc2.sum + yl = d := by
    have h1 := congrArg Multiset.sum hc_eq; have h2 := congrArg Multiset.sum hLc_sp
    simp at h1 h2; omega
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : ℕ, f_a + s1 = Sc1.sum := ⟨Sc1.sum - f_a, by omega⟩
  have hs1_1 : 1 ≤ s1 := by clear * - hsc_lo hs1_eq; omega
  have hs1_le : s1 ≤ s + 1 := by clear * - hsc_hi hs1_eq; omega
  have hT1_sum_b : (wg - 1) + (1 ::ₘ Sb1).sum = f_a + s1 := by
    simp only [Multiset.sum_cons]; clear * - hwg hsb_eq hs1_eq; omega
  have hT1_card : (1 ::ₘ Sb1).card + 1 + Sc1.card ≤ f_a + s1 := by
    simp only [Multiset.card_cons, hSb1_card, hSc1_card]; clear * - hfa hK hs1_1; omega
  have hT1_card_mul : (1 ::ₘ Sb1).card + 1 + Sc1.card - 1 ≤ f_a + s1 := by
    simp only [Multiset.card_cons, hSb1_card, hSc1_card]; clear * - hfa hK hs1_1; omega
  have hT2_sum_b : 1 + Sb2.sum = f_b + (s + 1 - s1) := by
    clear * - hd hSb2_sum hsb_eq hs1_eq hs1_le; omega
  have hT2_sum_c : (yl - 1) + Sc2.sum = f_b + (s + 1 - s1) := by
    clear * - hd hyl hSc2_sum hs1_eq hs1_le; omega
  have hT2_hs : Sb2.card + Sc2.card + 2 ≤ f_b + (s + 1 - s1) := by
    clear * - hfa hfb hcard hb_card_eq hc_card_eq hSb2_card hSc2_card hK; omega
  have hf2_eq : Sb2.card + Sc2.card + 1 = f_b - 1 := by
    clear * - hfa hfb hcard hb_card_eq hc_card_eq hSb2_card hSc2_card hK; omega
  have hs2_eq : f_b + (s + 1 - s1) - (f_b - 1) - 1 = s + 1 - s1 := by
    clear * - hfb; omega
  have hgcd1 : (((wg - 1) ::ₘ 1 ::ₘ Sb1) + Sc1).gcd = 1 :=
    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self 1 _))))
  have hT1 : HasMultiTreeDigonAt (f_a + s1) ((wg - 1) ::ₘ 1 ::ₘ Sb1) Sc1 (wg - 1) := by
    refine universal_multiTree_digonAt ((1 ::ₘ Sb1).card + 1 + Sc1.card) rfl
      (Multiset.card_pos.mp (by clear * - hSc1_card hkc1; omega)) (by clear * - hwg; omega)
      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ Nat.one_pos) (hSb1_pos x))
      hSc1_pos hT1_sum_b hs1_eq.symm hT1_card
      (by rw [hgcd1, one_mul]; exact hT1_card_mul)
      (hdig1.elim (fun h => Or.inl (by clear * - h; omega)) (fun h => Or.inr (Or.inl h)))
  have hSb2_ne : Sb2 ≠ 0 := by
    intro h0; have hs0 : Sb2.sum = 0 := by rw [h0]; rfl
    have hc0 : Sb2.card = 0 := by rw [h0]; rfl
    have hSc2_ge : 2 * Sc2.card ≤ Sc2.sum := by
      have := multiset_sum_ge_mul_card hSc2_ge2; clear * - this; omega
    clear * - hd hfa hfb hyl hcard hb_card_eq hc_card_eq hSb2_card hSc2_card hK hSb2_sum hSc2_sum hsb_eq hs0 hc0 hSc2_ge; omega
  have hT2_cond : 3 ≤ yl - 1 ∨ (∃ x ∈ (1 : ℕ) ::ₘ Sb2, 3 ≤ x) ∨ (yl - 1 = 2 ∧ 3 ∈ Sc2) := by
    by_cases h4 : 4 ≤ yl
    · exact Or.inl (by clear * - h4; omega)
    · rcases hdig2 with h4' | h3c | ⟨x, hx, hx3⟩
      · exact Or.inl (by clear * - h4'; omega)
      · exact Or.inr (Or.inr ⟨by clear * - hyl h4; omega, h3c⟩)
      · exact Or.inr (Or.inl ⟨x, Multiset.mem_cons_of_mem hx, hx3⟩)
  have hT2 := multiTree_lift_p2_at_w (d₁ := f_b + (s + 1 - s1)) (w₁ := 1) (y₀ := yl - 1)
    (B₁' := Sb2) (C₁' := Sc2)
    le_rfl (by clear * - hyl; omega) hSb2_ne hSb2_pos hSc2_ge2
    hT2_sum_b hT2_sum_c hT2_hs (Multiset.mem_cons_self 1 _) hT2_cond
  rw [hf2_eq, hs2_eq, show yl - 1 + 1 = yl by clear * - hyl; omega] at hT2
  have hT2' := hasFaceAtGen_cast (show f_b + (s + 1 - s1) + 1 = f_b + 1 + (s + 1 - s1) by clear * -; omega) hT2
  rcases glue_1v_digon_lift_p2 hd (by clear * - hfb; omega) hs1_1 hs1_le
    (by simp [hSb1_card, hSc1_card]; clear * - hfa hK; omega) hT1 hT2' with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, hb_eq, hLb_sp, show wg - 1 + 1 = wg by clear * - hwg; omega]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, hc_eq, hLc_sp]; simp only [← Multiset.singleton_add]; abel

/-- A genus-0 `p = 2` two-leaf constellation realizing `(t ::ₘ q ::ₘ 2 ::ₘ 1^s, 1 ::ₘ 1 ::ₘ b_rem, c)`
    with tracked `(t, q)`-edge `e12` and two distinct white `1`-leaves `l1` (on `t`) and `l2` (on `q`). -/
private def HasTwoLeafEdge (d t q s : ℕ) (b_rem c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (e12 l1 l2 : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = 1 ::ₘ 1 ::ₘ b_rem ∧
    fullCycleType z = c ∧
    oL x e12 = t ∧ oL x (y e12) = q ∧ ¬ x.SameCycle e12 (y e12) ∧
    oL y l1 = 1 ∧ oL y l2 = 1 ∧ l1 ≠ l2 ∧
    x.SameCycle (y l1) e12 ∧ x.SameCycle (y l2) (y e12)

private lemma hasTwoLeafEdge_cast {d d' t q s : ℕ} (hd : d = d') {b_rem c : Multiset ℕ}
    (h : HasTwoLeafEdge d t q s b_rem c) : HasTwoLeafEdge d' t q s b_rem c := by
  subst hd; exact h

private lemma HasTwoLeafEdge.toRealizable {d t q s : ℕ} {b_rem c : Multiset ℕ}
    (h : HasTwoLeafEdge d t q s b_rem c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ 1 ::ₘ b_rem ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, _, _, hxyz, htr, hfx, hfy, hfz, _⟩
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

/-- Subdivide the `(t, q)`-edge `e12` via `lift_subdiv`: adds `(+1, +1)` to `(t, q)` and `2` to both `b_rem` and `c`. -/
private lemma twoLeafEdge_subdiv {d t q s : ℕ} {b_rem c : Multiset ℕ}
    (h : HasTwoLeafEdge d t q s b_rem c) :
    HasTwoLeafEdge (d + 2) (t + 1) (q + 1) s (2 ::ₘ b_rem) (2 ::ₘ c) := by
  rcases h with ⟨x, y, z, e12, l1, l2, hxyz, htr, hfx, hfy, hfz,
    hxe, hxye, hne, hyl1, hyl2, hl12, hxl1, hxl2⟩
  rcases lift_subdiv hxyz htr e12 hne with
    ⟨hxyz', htr', hfx', hfy', hfz', hxe', hxye', hne', hye', _, _, _, _, _, _, _, _, _, _⟩
  let u2 : Fin (d + 2) := e12.succ.succ
  let yu2 : Fin (d + 2) := (y e12).succ.succ
  let x0 : Perm (Fin (d + 2)) := ext0 (ext0 x)
  let y0 : Perm (Fin (d + 2)) := ext0 (ext0 y)
  let z0 : Perm (Fin (d + 2)) := ext0 (ext0 z)
  let x' : Perm (Fin (d + 2)) := swap u2 1 * x0 * swap yu2 0
  let y' : Perm (Fin (d + 2)) := y0 * swap 0 1
  let z' : Perm (Fin (d + 2)) := (swap u2 1 * z0 * swap u2 1) * swap u2 0
  have hfx_eq : fullCycleType x' = (t + 1) ::ₘ (q + 1) ::ₘ 2 ::ₘ Multiset.replicate s 1 := by
    rw [hxe, hxye, hfx] at hfx'
    have h2 : fullCycleType x' + ({t} + {q}) =
        ((t + 1) ::ₘ (q + 1) ::ₘ 2 ::ₘ Multiset.replicate s 1) + ({t} + {q}) := by
      calc fullCycleType x' + ({t} + {q}) = fullCycleType x' + {t, q} := rfl
        _ = (t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1) + ({t + 1} + {q + 1}) := hfx'
        _ = ((t + 1) ::ₘ (q + 1) ::ₘ 2 ::ₘ Multiset.replicate s 1) + ({t} + {q}) := by
            simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy_eq : fullCycleType y' = 1 ::ₘ 1 ::ₘ (2 ::ₘ b_rem) := by
    rw [hfy', hfy]; simp only [← Multiset.singleton_add]; abel
  have hfz_eq : fullCycleType z' = 2 ::ₘ c := by
    rw [hfz', hfz, add_comm]; rfl
  have hl1_fix : y l1 = l1 := (oL_eq_one_iff y l1).mp hyl1
  have hl2_fix : y l2 = l2 := (oL_eq_one_iff y l2).mp hyl2
  have hy'_succ2 : ∀ a : Fin d, y' a.succ.succ = (y a).succ.succ := fun a => by
    have ha0 : a.succ.succ ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
    have ha1 : a.succ.succ ≠ (1 : Fin (d + 2)) := fun hc => Fin.succ_ne_zero a (Fin.succ_injective _ hc)
    simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne ha0 ha1, y0, ext0_succ]
  have hyl1' : oL y' l1.succ.succ = 1 :=
    (oL_eq_one_iff y' l1.succ.succ).mpr (by rw [hy'_succ2, hl1_fix])
  have hyl2' : oL y' l2.succ.succ = 1 :=
    (oL_eq_one_iff y' l2.succ.succ).mpr (by rw [hy'_succ2, hl2_fix])
  have hl12' : l1.succ.succ ≠ l2.succ.succ := fun hc =>
    hl12 (Fin.succ_injective _ (Fin.succ_injective _ hc))
  have hx0_sc : ∀ a b : Fin d, x0.SameCycle a.succ.succ b.succ.succ ↔ x.SameCycle a b := fun a b => by
    simp only [x0, ext0_sameCycle_succ]
  have hnot_yu2_0 : ¬ x0.SameCycle yu2 0 := ext0_not_sameCycle_zero (ext0 x) (y e12).succ
  have hx_mid_sc_other : ∀ a b : Fin d, ¬ x.SameCycle (y e12) a →
      ((x0 * swap yu2 0).SameCycle a.succ.succ b.succ.succ ↔ x.SameCycle a b) := by
    intro a b hna
    have h1 : ¬ x0.SameCycle yu2 a.succ.succ := fun hc => hna ((hx0_sc _ _).mp hc)
    have h2 : ¬ x0.SameCycle 0 a.succ.succ := fun hc => ext0_not_sameCycle_zero (ext0 x) a.succ hc.symm
    rw [sameCycle_mul_swap_other x0 h1 h2, hx0_sc]
  have hnot_u2_1 : ¬ (x0 * swap yu2 0).SameCycle u2 1 := by
    have h1 : ¬ x0.SameCycle yu2 (1 : Fin (d + 2)) := by
      intro hc
      have := (ext0_sameCycle_succ (ext0 x) (y e12).succ (0 : Fin (d + 1))).mp hc
      exact ext0_not_sameCycle_zero x (y e12) this
    have h2 : ¬ x0.SameCycle 0 (1 : Fin (d + 2)) := fun hc =>
      ext0_not_sameCycle_zero (ext0 x) (0 : Fin (d + 1)) hc.symm
    intro hc
    have := (sameCycle_mul_swap_other x0 h1 h2).mp hc.symm
    have := (ext0_sameCycle_succ (ext0 x) (0 : Fin (d + 1)) e12.succ).mp this
    exact ext0_not_sameCycle_zero x e12 this.symm
  have hxl1' : x'.SameCycle (y' l1.succ.succ) u2 := by
    rw [hy'_succ2, hl1_fix]
    have hsc1 : (x0 * swap yu2 0).SameCycle u2 l1.succ.succ :=
      (hx_mid_sc_other e12 l1 (fun hc => hne hc.symm)).mpr (by rw [hl1_fix] at hxl1; exact hxl1.symm)
    have hsc2 : x'.SameCycle u2 l1.succ.succ := by
      have : x' = swap u2 1 * (x0 * swap yu2 0) := by simp [x', mul_assoc]
      rw [this]
      exact (sameCycle_swap_mul (x0 * swap yu2 0) hnot_u2_1 l1.succ.succ).mpr (Or.inl hsc1)
    exact hsc2.symm
  have hxl2' : x'.SameCycle (y' l2.succ.succ) (y' u2) := by
    rw [hy'_succ2, hl2_fix, hye']
    have hsc0 : x0.SameCycle yu2 l2.succ.succ :=
      (hx0_sc (y e12) l2).mpr (by rw [hl2_fix] at hxl2; exact hxl2.symm)
    have hsc1 : (x0 * swap yu2 0).SameCycle yu2 l2.succ.succ :=
      (sameCycle_mul_swap x0 hnot_yu2_0 l2.succ.succ).mpr (Or.inl hsc0)
    have hna : ¬ (x0 * swap yu2 0).SameCycle u2 yu2 := by
      intro hc
      exact hne ((hx_mid_sc_other e12 (y e12) (fun h => hne h.symm)).mp hc)
    have hnb : ¬ (x0 * swap yu2 0).SameCycle 1 yu2 := by
      intro hc
      have h1 : ¬ x0.SameCycle yu2 (1 : Fin (d + 2)) := fun h =>
        ext0_not_sameCycle_zero x (y e12) ((ext0_sameCycle_succ (ext0 x) (y e12).succ 0).mp h)
      have h2 : ¬ x0.SameCycle 0 (1 : Fin (d + 2)) := fun h =>
        ext0_not_sameCycle_zero (ext0 x) 0 h.symm
      exact h1 ((sameCycle_mul_swap_other x0 h1 h2).mp hc).symm
    have hsc2 : x'.SameCycle yu2 l2.succ.succ := by
      have : x' = swap u2 1 * (x0 * swap yu2 0) := by simp [x', mul_assoc]
      rw [this]
      exact (sameCycle_swap_mul_other (x0 * swap yu2 0) hna hnb).mpr hsc1
    exact hsc2.symm
  exact ⟨x', y', z', u2, l1.succ.succ, l2.succ.succ, hxyz', htr', hfx_eq, hfy_eq, hfz_eq,
    by rw [hxe', hxe], by rw [hye', hxye', hxye], by rw [hye']; exact hne',
    hyl1', hyl2', hl12', hxl1', hxl2'⟩

/-- Iterate `twoLeafEdge_subdiv` `m` times: adds `(+m, +m)` to `(t, q)` and `m` twos to `b_rem` and `c`. -/
private lemma twoLeafEdge_subdiv_iter (m : ℕ) {d t q s : ℕ} {b_rem c : Multiset ℕ}
    (h : HasTwoLeafEdge d t q s b_rem c) :
    HasTwoLeafEdge (d + 2 * m) (t + m) (q + m) s
      (Multiset.replicate m 2 + b_rem) (Multiset.replicate m 2 + c) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have h1 := twoLeafEdge_subdiv ih
    have h2 : 2 ::ₘ (Multiset.replicate m 2 + b_rem) = Multiset.replicate (m + 1) 2 + b_rem := by
      rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
    have h3 : 2 ::ₘ (Multiset.replicate m 2 + c) = Multiset.replicate (m + 1) 2 + c := by
      rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
    rw [h2, h3, show t + m + 1 = t + (m + 1) by omega, show q + m + 1 = q + (m + 1) by omega] at h1
    exact hasTwoLeafEdge_cast (by omega) h1

/-- Extend white `1`-leaf `l1` on face `t` by a `2`-edge (`x₂ = swap 0 1, y₂ = 1, z₂ = swap 0 1`):
    adds `+2` to `t`, adds `2` to `b_rem` and `c`, and moves `l1` to `inr 1`. -/
private lemma twoLeafEdge_ext_t {d t q s : ℕ} {b_rem c : Multiset ℕ}
    (h : HasTwoLeafEdge d t q s b_rem c) :
    HasTwoLeafEdge (d + 2) (t + 2) q s (2 ::ₘ b_rem) (2 ::ₘ c) := by
  rcases h with ⟨x, y, z, e12, l1, l2, hxyz, htr, hfx, hfy, hfz,
    hxe, hxye, hne, hyl1, hyl2, hl12, hxl1, hxl2⟩
  let x₂ : Perm (Fin 2) := swap 0 1
  let y₂ : Perm (Fin 2) := 1
  let z₂ : Perm (Fin 2) := swap 0 1
  have hxyz₂ : x₂ * y₂ * z₂ = 1 := by simp [x₂, y₂, z₂]
  have htr₂ : Transitive x₂ y₂ z₂ := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
    · exact ⟨x₂, Subgroup.subset_closure (by simp), by decide⟩
    · exact ⟨x₂, Subgroup.subset_closure (by simp), by decide⟩
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
  have hfx₂ : fullCycleType x₂ = {2} := by
    have hc : x₂.IsCycle := isCycle_swap (by decide : (0 : Fin 2) ≠ 1)
    have hs : x₂.support.card = 2 := by rw [support_swap (by decide : (0 : Fin 2) ≠ 1)]; decide
    rw [fullCycleType, hc.cycleType, hs]; simp
  have hfy₂ : fullCycleType y₂ = 1 ::ₘ {1} := by
    rw [fullCycleType]; simp [y₂, Multiset.replicate_succ]
  have hfz₂ : fullCycleType z₂ = {2} := hfx₂
  have hl1_fix : y l1 = l1 := (oL_eq_one_iff y l1).mp hyl1
  have hl2_fix : y l2 = l2 := (oL_eq_one_iff y l2).mp hyl2
  let i₁ : Fin (d + 2) := finSumFinEquiv (Sum.inl l1)
  let i₂ : Fin (d + 2) := finSumFinEquiv (Sum.inr 0)
  let j₁ : Fin (d + 2) := finSumFinEquiv (Sum.inl (y l1))
  let j₂ : Fin (d + 2) := finSumFinEquiv (Sum.inr (y₂ 0))
  let x' := permSum x x₂ * swap j₁ j₂
  let y' := permSum y y₂ * swap i₁ i₂
  let z' := permSum z z₂
  have hxyz' : x' * y' * z' = 1 := permSum_glue_alg hxyz hxyz₂ l1 0
  have htr' : Transitive x' y' z' := permSum_glue_transitive hxyz hxyz₂ htr htr₂ l1 0
  have hnot_x : ¬ (permSum x x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x x₂ (y l1) (y₂ 0)
  have hnot_y : ¬ (permSum y y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y y₂ l1 0
  have hox_l1 : oL x (y l1) = t := by rw [oL_of_sameCycle hxl1, hxe]
  have hox2_0 : oL x₂ (y₂ 0) = 2 := by
    have hm := oL_mem_fullCycleType x₂ (y₂ 0); rw [hfx₂, Multiset.mem_singleton] at hm; exact hm
  have hoy2_0 : oL y₂ 0 = 1 := (oL_eq_one_iff y₂ 0).mpr rfl
  have hfx' : fullCycleType x' = (t + 2) ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 := by
    have hsw := fullCycleType_mul_swap (permSum x x₂) hnot_x
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hox_l1, hox2_0, hfx, hfx₂] at hsw
    have h2 : fullCycleType x' + ({t} + {2}) =
        ((t + 2) ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1) + ({t} + {2}) := by
      calc fullCycleType x' + ({t} + {2}) = fullCycleType x' + {t, 2} := rfl
        _ = (t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1) + {2} + {t + 2} := hsw
        _ = ((t + 2) ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1) + ({t} + {2}) := by
            simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy' : fullCycleType y' = 1 ::ₘ 1 ::ₘ (2 ::ₘ b_rem) := by
    have hsw := fullCycleType_mul_swap (permSum y y₂) hnot_y
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hyl1, hoy2_0, hfy, hfy₂] at hsw
    have h2 : fullCycleType y' + ({1} + {1}) = (1 ::ₘ 1 ::ₘ (2 ::ₘ b_rem)) + ({1} + {1}) := by
      calc fullCycleType y' + ({1} + {1}) = fullCycleType y' + {1, 1} := rfl
        _ = (1 ::ₘ 1 ::ₘ b_rem) + (1 ::ₘ {1}) + {1 + 1} := hsw
        _ = (1 ::ₘ 1 ::ₘ (2 ::ₘ b_rem)) + ({1} + {1}) := by
            simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz' : fullCycleType z' = 2 ::ₘ c := by
    rw [show z' = permSum z z₂ from rfl, permSum_fullCycleType, hfz, hfz₂, add_comm]; rfl
  let e12' : Fin (d + 2) := finSumFinEquiv (Sum.inl e12)
  let l1' : Fin (d + 2) := finSumFinEquiv (Sum.inr 1)
  let l2' : Fin (d + 2) := finSumFinEquiv (Sum.inl l2)
  have he12_ne_l1 : e12 ≠ l1 := fun hc => hne (by rw [hc, hl1_fix])
  have hye12' : y' e12' = finSumFinEquiv (Sum.inl (y e12)) := by
    have hne1 : e12' ≠ i₁ := fun hc => he12_ne_l1 (Sum.inl.inj (finSumFinEquiv.injective hc))
    have hne2 : e12' ≠ i₂ := fun hc => Sum.inl_ne_inr (finSumFinEquiv.injective hc)
    simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2, e12', permSum_inl]
  have hyl1'_fix : y' l1' = l1' := by
    have hne1 : l1' ≠ i₁ := fun hc => Sum.inr_ne_inl (finSumFinEquiv.injective hc)
    have hne2 : l1' ≠ i₂ := fun hc => (by decide : (1 : Fin 2) ≠ 0) (Sum.inr.inj (finSumFinEquiv.injective hc))
    simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2, l1', permSum_inr, y₂, Perm.coe_one, id_eq]
  have hyl2'_fix : y' l2' = l2' := by
    have hne1 : l2' ≠ i₁ := fun hc => hl12 (Sum.inl.inj (finSumFinEquiv.injective hc)).symm
    have hne2 : l2' ≠ i₂ := fun hc => Sum.inl_ne_inr (finSumFinEquiv.injective hc)
    simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2, l2', permSum_inl, hl2_fix]
  have hsc_j1_e12' : x'.SameCycle j₁ e12' :=
    (sameCycle_mul_swap (permSum x x₂) hnot_x e12').mpr (Or.inl ((permSum_sameCycle_inl x x₂ _ _).mpr hxl1))
  have hxe' : oL x' e12' = t + 2 := by
    rw [← oL_of_sameCycle hsc_j1_e12', oL_mul_swap_left (permSum x x₂) hnot_x,
      permSum_oL_inl, permSum_oL_inr, hox_l1, hox2_0]
  have hnx_q1 : ¬ (permSum x x₂).SameCycle j₁ (y' e12') := by
    rw [hye12', permSum_sameCycle_inl]; exact fun hc => hne (hxl1.symm.trans hc)
  have hnx_q2 : ¬ (permSum x x₂).SameCycle j₂ (y' e12') := by
    rw [hye12']; exact fun hc => permSum_not_sameCycle_lr x x₂ (y e12) (y₂ 0) hc.symm
  have hxye' : oL x' (y' e12') = q := by
    rw [oL_mul_swap_other (permSum x x₂) hnx_q1 hnx_q2, hye12', permSum_oL_inl, hxye]
  have hne' : ¬ x'.SameCycle e12' (y' e12') := fun hc => by
    have := (sameCycle_mul_swap (permSum x x₂) hnot_x (y' e12')).mp (hsc_j1_e12'.trans hc)
    rcases this with h1 | h2
    · exact hnx_q1 h1
    · exact hnx_q2 h2
  have hxl1' : x'.SameCycle (y' l1') e12' := by
    rw [hyl1'_fix]
    have h1 : x'.SameCycle j₁ l1' :=
      (sameCycle_mul_swap (permSum x x₂) hnot_x l1').mpr
        (Or.inr ((permSum_sameCycle_inr x x₂ (y₂ 0) 1).mpr ⟨1, by decide⟩))
    exact h1.symm.trans hsc_j1_e12'
  have hxl2' : x'.SameCycle (y' l2') (y' e12') := by
    rw [hyl2'_fix, hye12']
    have hq1 : ¬ (permSum x x₂).SameCycle j₁ (finSumFinEquiv (Sum.inl (y e12))) := by
      rw [← hye12']; exact hnx_q1
    have hq2 : ¬ (permSum x x₂).SameCycle j₂ (finSumFinEquiv (Sum.inl (y e12))) := by
      rw [← hye12']; exact hnx_q2
    exact ((sameCycle_mul_swap_other (permSum x x₂) hq1 hq2).mpr
      ((permSum_sameCycle_inl x x₂ (y e12) l2).mpr (by rw [hl2_fix] at hxl2; exact hxl2.symm))).symm
  exact ⟨x', y', z', e12', l1', l2', hxyz', htr', hfx', hfy', hfz',
    hxe', hxye', hne', (oL_eq_one_iff y' l1').mpr hyl1'_fix, (oL_eq_one_iff y' l2').mpr hyl2'_fix,
    fun hc => Sum.inr_ne_inl (finSumFinEquiv.injective hc), hxl1', hxl2'⟩

/-- Symmetric `twoLeafEdge_ext_q`: extends white `1`-leaf `l2` on face `q`, adding `+2` to `q`. -/
private lemma twoLeafEdge_ext_q {d t q s : ℕ} {b_rem c : Multiset ℕ}
    (h : HasTwoLeafEdge d t q s b_rem c) :
    HasTwoLeafEdge (d + 2) t (q + 2) s (2 ::ₘ b_rem) (2 ::ₘ c) := by
  rcases h with ⟨x, y, z, e12, l1, l2, hxyz, htr, hfx, hfy, hfz,
    hxe, hxye, hne, hyl1, hyl2, hl12, hxl1, hxl2⟩
  let x₂ : Perm (Fin 2) := swap 0 1
  let y₂ : Perm (Fin 2) := 1
  let z₂ : Perm (Fin 2) := swap 0 1
  have hxyz₂ : x₂ * y₂ * z₂ = 1 := by simp [x₂, y₂, z₂]
  have htr₂ : Transitive x₂ y₂ z₂ := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
    · exact ⟨x₂, Subgroup.subset_closure (by simp), by decide⟩
    · exact ⟨x₂, Subgroup.subset_closure (by simp), by decide⟩
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
  have hfx₂ : fullCycleType x₂ = {2} := by
    have hc : x₂.IsCycle := isCycle_swap (by decide : (0 : Fin 2) ≠ 1)
    have hs : x₂.support.card = 2 := by rw [support_swap (by decide : (0 : Fin 2) ≠ 1)]; decide
    rw [fullCycleType, hc.cycleType, hs]; simp
  have hfy₂ : fullCycleType y₂ = 1 ::ₘ {1} := by
    rw [fullCycleType]; simp [y₂, Multiset.replicate_succ]
  have hfz₂ : fullCycleType z₂ = {2} := hfx₂
  have hl1_fix : y l1 = l1 := (oL_eq_one_iff y l1).mp hyl1
  have hl2_fix : y l2 = l2 := (oL_eq_one_iff y l2).mp hyl2
  let i₁ : Fin (d + 2) := finSumFinEquiv (Sum.inl l2)
  let i₂ : Fin (d + 2) := finSumFinEquiv (Sum.inr 0)
  let j₁ : Fin (d + 2) := finSumFinEquiv (Sum.inl (y l2))
  let j₂ : Fin (d + 2) := finSumFinEquiv (Sum.inr (y₂ 0))
  let x' := permSum x x₂ * swap j₁ j₂
  let y' := permSum y y₂ * swap i₁ i₂
  let z' := permSum z z₂
  have hxyz' : x' * y' * z' = 1 := permSum_glue_alg hxyz hxyz₂ l2 0
  have htr' : Transitive x' y' z' := permSum_glue_transitive hxyz hxyz₂ htr htr₂ l2 0
  have hnot_x : ¬ (permSum x x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x x₂ (y l2) (y₂ 0)
  have hnot_y : ¬ (permSum y y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y y₂ l2 0
  have hox_l2 : oL x (y l2) = q := by rw [oL_of_sameCycle hxl2, hxye]
  have hox2_0 : oL x₂ (y₂ 0) = 2 := by
    have hm := oL_mem_fullCycleType x₂ (y₂ 0); rw [hfx₂, Multiset.mem_singleton] at hm; exact hm
  have hoy2_0 : oL y₂ 0 = 1 := (oL_eq_one_iff y₂ 0).mpr rfl
  have hfx' : fullCycleType x' = t ::ₘ (q + 2) ::ₘ 2 ::ₘ Multiset.replicate s 1 := by
    have hsw := fullCycleType_mul_swap (permSum x x₂) hnot_x
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hox_l2, hox2_0, hfx, hfx₂] at hsw
    have h2 : fullCycleType x' + ({q} + {2}) =
        (t ::ₘ (q + 2) ::ₘ 2 ::ₘ Multiset.replicate s 1) + ({q} + {2}) := by
      calc fullCycleType x' + ({q} + {2}) = fullCycleType x' + {q, 2} := rfl
        _ = (t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1) + {2} + {q + 2} := hsw
        _ = (t ::ₘ (q + 2) ::ₘ 2 ::ₘ Multiset.replicate s 1) + ({q} + {2}) := by
            simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy' : fullCycleType y' = 1 ::ₘ 1 ::ₘ (2 ::ₘ b_rem) := by
    have hsw := fullCycleType_mul_swap (permSum y y₂) hnot_y
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hyl2, hoy2_0, hfy, hfy₂] at hsw
    have h2 : fullCycleType y' + ({1} + {1}) = (1 ::ₘ 1 ::ₘ (2 ::ₘ b_rem)) + ({1} + {1}) := by
      calc fullCycleType y' + ({1} + {1}) = fullCycleType y' + {1, 1} := rfl
        _ = (1 ::ₘ 1 ::ₘ b_rem) + (1 ::ₘ {1}) + {1 + 1} := hsw
        _ = (1 ::ₘ 1 ::ₘ (2 ::ₘ b_rem)) + ({1} + {1}) := by
            simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz' : fullCycleType z' = 2 ::ₘ c := by
    rw [show z' = permSum z z₂ from rfl, permSum_fullCycleType, hfz, hfz₂, add_comm]; rfl
  let e12' : Fin (d + 2) := finSumFinEquiv (Sum.inl e12)
  let l1' : Fin (d + 2) := finSumFinEquiv (Sum.inl l1)
  let l2' : Fin (d + 2) := finSumFinEquiv (Sum.inr 1)
  have he12_ne_l2 : e12 ≠ l2 := fun hc => hne (by rw [hc, hl2_fix])
  have hye12' : y' e12' = finSumFinEquiv (Sum.inl (y e12)) := by
    have hne1 : e12' ≠ i₁ := fun hc => he12_ne_l2 (Sum.inl.inj (finSumFinEquiv.injective hc))
    have hne2 : e12' ≠ i₂ := fun hc => Sum.inl_ne_inr (finSumFinEquiv.injective hc)
    simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2, e12', permSum_inl]
  have hyl1'_fix : y' l1' = l1' := by
    have hne1 : l1' ≠ i₁ := fun hc => hl12 (Sum.inl.inj (finSumFinEquiv.injective hc))
    have hne2 : l1' ≠ i₂ := fun hc => Sum.inl_ne_inr (finSumFinEquiv.injective hc)
    simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2, l1', permSum_inl, hl1_fix]
  have hyl2'_fix : y' l2' = l2' := by
    have hne1 : l2' ≠ i₁ := fun hc => Sum.inr_ne_inl (finSumFinEquiv.injective hc)
    have hne2 : l2' ≠ i₂ := fun hc => (by decide : (1 : Fin 2) ≠ 0) (Sum.inr.inj (finSumFinEquiv.injective hc))
    simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2, l2', permSum_inr, y₂, Perm.coe_one, id_eq]
  have hsc_j1_ye12' : x'.SameCycle j₁ (y' e12') := by
    rw [hye12']
    exact (sameCycle_mul_swap (permSum x x₂) hnot_x _).mpr (Or.inl ((permSum_sameCycle_inl x x₂ _ _).mpr hxl2))
  have hxye' : oL x' (y' e12') = q + 2 := by
    rw [← oL_of_sameCycle hsc_j1_ye12', oL_mul_swap_left (permSum x x₂) hnot_x,
      permSum_oL_inl, permSum_oL_inr, hox_l2, hox2_0]
  have hnx_t1 : ¬ (permSum x x₂).SameCycle j₁ e12' := by
    rw [permSum_sameCycle_inl]; exact fun hc => hne (hc.symm.trans hxl2)
  have hnx_t2 : ¬ (permSum x x₂).SameCycle j₂ e12' := fun hc =>
    permSum_not_sameCycle_lr x x₂ e12 (y₂ 0) hc.symm
  have hxe' : oL x' e12' = t := by
    rw [oL_mul_swap_other (permSum x x₂) hnx_t1 hnx_t2, permSum_oL_inl, hxe]
  have hne' : ¬ x'.SameCycle e12' (y' e12') := fun hc => by
    have := (sameCycle_mul_swap (permSum x x₂) hnot_x e12').mp (hsc_j1_ye12'.trans hc.symm)
    rcases this with h1 | h2
    · exact hnx_t1 h1
    · exact hnx_t2 h2
  have hxl1' : x'.SameCycle (y' l1') e12' := by
    rw [hyl1'_fix]
    exact ((sameCycle_mul_swap_other (permSum x x₂) hnx_t1 hnx_t2).mpr
      ((permSum_sameCycle_inl x x₂ e12 l1).mpr (by rw [hl1_fix] at hxl1; exact hxl1.symm))).symm
  have hxl2' : x'.SameCycle (y' l2') (y' e12') := by
    rw [hyl2'_fix]
    have h1 : x'.SameCycle j₁ l2' :=
      (sameCycle_mul_swap (permSum x x₂) hnot_x l2').mpr
        (Or.inr ((permSum_sameCycle_inr x x₂ (y₂ 0) 1).mpr ⟨1, by decide⟩))
    exact h1.symm.trans hsc_j1_ye12'
  exact ⟨x', y', z', e12', l1', l2', hxyz', htr', hfx', hfy', hfz',
    hxe', hxye', hne', (oL_eq_one_iff y' l1').mpr hyl1'_fix, (oL_eq_one_iff y' l2').mpr hyl2'_fix,
    fun hc => Sum.inl_ne_inr (finSumFinEquiv.injective hc), hxl1', hxl2'⟩

private lemma twoLeafEdge_ext_t_iter (m : ℕ) {d t q s : ℕ} {b_rem c : Multiset ℕ}
    (h : HasTwoLeafEdge d t q s b_rem c) :
    HasTwoLeafEdge (d + 2 * m) (t + 2 * m) q s
      (Multiset.replicate m 2 + b_rem) (Multiset.replicate m 2 + c) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have h1 := twoLeafEdge_ext_t ih
    have h2 : 2 ::ₘ (Multiset.replicate m 2 + b_rem) = Multiset.replicate (m + 1) 2 + b_rem := by
      rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
    have h3 : 2 ::ₘ (Multiset.replicate m 2 + c) = Multiset.replicate (m + 1) 2 + c := by
      rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
    rw [h2, h3, show t + 2 * m + 2 = t + 2 * (m + 1) by omega] at h1
    exact hasTwoLeafEdge_cast (by omega) h1

private lemma twoLeafEdge_ext_q_iter (m : ℕ) {d t q s : ℕ} {b_rem c : Multiset ℕ}
    (h : HasTwoLeafEdge d t q s b_rem c) :
    HasTwoLeafEdge (d + 2 * m) t (q + 2 * m) s
      (Multiset.replicate m 2 + b_rem) (Multiset.replicate m 2 + c) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have h1 := twoLeafEdge_ext_q ih
    have h2 : 2 ::ₘ (Multiset.replicate m 2 + b_rem) = Multiset.replicate (m + 1) 2 + b_rem := by
      rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
    have h3 : 2 ::ₘ (Multiset.replicate m 2 + c) = Multiset.replicate (m + 1) 2 + c := by
      rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
    rw [h2, h3, show q + 2 * m + 2 = q + 2 * (m + 1) by omega] at h1
    exact hasTwoLeafEdge_cast (by omega) h1

/-- Reach any `(t', q')` with `t ≤ t'`, `q ≤ q'`, `Even ((t' - t) + (q' - q))` from `HasTwoLeafEdge`
    via `subdiv` (`(t'-t)%2` times) plus `ext_t` and `ext_q`, adding `((t'-t)+(q'-q))/2` twos to both `b_rem` and `c`. -/
private lemma twoLeafEdge_grow_tq {d t q s t' q' : ℕ} {b_rem c : Multiset ℕ}
    (ht : t ≤ t') (hq : q ≤ q') (hev : (t' - t + (q' - q)) % 2 = 0)
    (h : HasTwoLeafEdge d t q s b_rem c) :
    let m := (t' - t + (q' - q)) / 2
    HasTwoLeafEdge (d + 2 * m) t' q' s
      (Multiset.replicate m 2 + b_rem) (Multiset.replicate m 2 + c) := by
  dsimp only
  set m := (t' - t + (q' - q)) / 2
  set ms := (t' - t) % 2
  set mt := (t' - t - ms) / 2
  set mq := (q' - q - ms) / 2
  have hpar_q : (q' - q) % 2 = ms := by omega
  have hm_eq : ms + mt + mq = m := by omega
  have h1 := twoLeafEdge_subdiv_iter ms h
  have h2 := twoLeafEdge_ext_t_iter mt h1
  have h3 := twoLeafEdge_ext_q_iter mq h2
  have hrep_b : Multiset.replicate mq 2 + (Multiset.replicate mt 2 + (Multiset.replicate ms 2 + b_rem)) =
      Multiset.replicate m 2 + b_rem := by
    rw [← add_assoc, ← add_assoc, ← Multiset.replicate_add, ← Multiset.replicate_add,
      show mq + mt + ms = m by omega]
  have hrep_c : Multiset.replicate mq 2 + (Multiset.replicate mt 2 + (Multiset.replicate ms 2 + c)) =
      Multiset.replicate m 2 + c := by
    rw [← add_assoc, ← add_assoc, ← Multiset.replicate_add, ← Multiset.replicate_add,
      show mq + mt + ms = m by omega]
  rw [hrep_b, hrep_c, show t + ms + 2 * mt = t' by omega, show q + ms + 2 * mq = q' by omega] at h3
  exact hasTwoLeafEdge_cast (by omega) h3

/-- White-loop base: `HasTwoLeafEdge` augmented with two darts `w1, w2` on a white `w`-vertex
    touching faces `t` and `q` respectively. -/
private def HasLoopBase (d t q s w : ℕ) (b_rest c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (e12 l1 l2 w1 w2 : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = 1 ::ₘ 1 ::ₘ w ::ₘ b_rest ∧
    fullCycleType z = c ∧
    oL x e12 = t ∧ oL x (y e12) = q ∧ ¬ x.SameCycle e12 (y e12) ∧
    oL y l1 = 1 ∧ oL y l2 = 1 ∧ l1 ≠ l2 ∧
    x.SameCycle (y l1) e12 ∧ x.SameCycle (y l2) (y e12) ∧
    oL y w1 = w ∧ oL y w2 = w ∧ y.SameCycle w1 w2 ∧
    x.SameCycle (y w1) e12 ∧ x.SameCycle (y w2) (y e12)

private lemma hasLoopBase_cast {d d' t q s w : ℕ} (hd : d = d') {b_rest c : Multiset ℕ}
    (h : HasLoopBase d t q s w b_rest c) : HasLoopBase d' t q s w b_rest c := by
  subst hd; exact h

private lemma HasLoopBase.toTwoLeafEdge {d t q s w : ℕ} {b_rest c : Multiset ℕ}
    (h : HasLoopBase d t q s w b_rest c) :
    HasTwoLeafEdge d t q s (w ::ₘ b_rest) c := by
  rcases h with ⟨x, y, z, e12, l1, l2, _, _, hxyz, htr, hfx, hfy, hfz,
    hxe, hxye, hne, hyl1, hyl2, hl12, hxl1, hxl2, _⟩
  exact ⟨x, y, z, e12, l1, l2, hxyz, htr, hfx, hfy, hfz,
    hxe, hxye, hne, hyl1, hyl2, hl12, hxl1, hxl2⟩

/-- Glue a white loop at `w1` (face `t`): adds `+1` to `t`, `+1` to `s`, `+2` to `w`, `+2` to `c`. -/
private lemma loopBase_whiteLoop_t {d t q s w : ℕ} {b_rest c : Multiset ℕ}
    (hw2 : 2 ≤ w) (h : HasLoopBase d t q s w b_rest c) :
    HasLoopBase (d + 2) (t + 1) q (s + 1) (w + 2) b_rest (2 ::ₘ c) := by
  rcases h with ⟨x, y, z, e12, l1, l2, w1, w2, hxyz, htr, hfx, hfy, hfz,
    hxe, hxye, hne, hyl1, hyl2, hl12, hxl1, hxl2, hyw1, hyw2, hyw12, hxw1, hxw2⟩
  rcases glue_whiteLoop hxyz htr w1 with
    ⟨hxyz', htr', hfx', hfy', hfz', hxsame, hxother, hysame, hyother, hyne, hxyi, _⟩
  let x₂ : Perm (Fin 2) := 1
  let y₂ : Perm (Fin 2) := swap 0 1
  let z₂ : Perm (Fin 2) := swap 0 1
  let i₁ : Fin (d + 2) := finSumFinEquiv (Sum.inl w1)
  let i₂ : Fin (d + 2) := finSumFinEquiv (Sum.inr 0)
  let j₁ : Fin (d + 2) := finSumFinEquiv (Sum.inl (y w1))
  let j₂ : Fin (d + 2) := finSumFinEquiv (Sum.inr 1)
  let x' := permSum x x₂ * swap j₁ j₂
  let y' := permSum y y₂ * swap i₁ i₂
  let z' := permSum z z₂
  have hox_yw1 : oL x (y w1) = t := by rw [oL_of_sameCycle hxw1, hxe]
  have hfx_eq : fullCycleType x' = (t + 1) ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate (s + 1) 1 := by
    rw [hox_yw1, hfx] at hfx'
    have h2 : fullCycleType x' + {t} =
        ((t + 1) ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate (s + 1) 1) + {t} := by
      rw [hfx', Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy_eq : fullCycleType y' = 1 ::ₘ 1 ::ₘ (w + 2) ::ₘ b_rest := by
    rw [hyw1, hfy] at hfy'
    have h2 : fullCycleType y' + {w} = (1 ::ₘ 1 ::ₘ (w + 2) ::ₘ b_rest) + {w} := by
      rw [hfy']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz_eq : fullCycleType z' = 2 ::ₘ c := by rw [hfz', hfz, add_comm]; rfl
  have he12_ne_w1 : e12 ≠ w1 := fun hc => hne (by rw [show y e12 = y w1 from congrArg y hc]; exact hxw1.symm)
  have hl1_ny : ¬ y.SameCycle w1 l1 := fun hc => by
    have := oL_of_sameCycle hc; rw [hyw1, hyl1] at this; omega
  have hl2_ny : ¬ y.SameCycle w1 l2 := fun hc => by
    have := oL_of_sameCycle hc; rw [hyw1, hyl2] at this; omega
  have hye12_nx : ¬ x.SameCycle (y w1) (y e12) := fun hc => hne (hxw1.symm.trans hc)
  have hxe12_sc : x.SameCycle (y w1) e12 := hxw1
  have hsc_e12 := hxsame e12 hxe12_sc
  have hsc_ye12 := hxother (y e12) hye12_nx
  have hy_e12' : y' (finSumFinEquiv (Sum.inl e12)) = finSumFinEquiv (Sum.inl (y e12)) :=
    hyne e12 he12_ne_w1
  have hy_l1' := hyother l1 hl1_ny
  have hy_l2' := hyother l2 hl2_ny
  have hy_w1' := hysame w1 (SameCycle.refl y w1)
  have hy_w2' := hysame w2 hyw12
  have hxl1' : x'.SameCycle (y' (finSumFinEquiv (Sum.inl l1))) (finSumFinEquiv (Sum.inl e12)) := by
    rw [hy_l1'.2.2]
    exact (hxsame (y l1) (hxw1.trans hxl1.symm)).1.symm.trans hsc_e12.1
  have hxl2' : x'.SameCycle (y' (finSumFinEquiv (Sum.inl l2))) (y' (finSumFinEquiv (Sum.inl e12))) := by
    rw [hy_l2'.2.2, hy_e12']
    have hnl2 : ¬ x.SameCycle (y w1) (y l2) := fun hc => hye12_nx (hc.trans hxl2)
    exact ((hxother (y l2) hnl2).2.2 (y e12) hye12_nx).mpr hxl2
  have hxw1' : x'.SameCycle (y' i₁) (finSumFinEquiv (Sum.inl e12)) := hxyi.symm.trans hsc_e12.1
  have hxw2' : x'.SameCycle (y' (finSumFinEquiv (Sum.inl w2))) (y' (finSumFinEquiv (Sum.inl e12))) := by
    have hw2_ne_w1 : w2 ≠ w1 := fun hc => hye12_nx (by rw [← hc]; exact hxw2)
    rw [hyne w2 hw2_ne_w1, hy_e12']
    have hnw2 : ¬ x.SameCycle (y w1) (y w2) := fun hc => hye12_nx (hc.trans hxw2)
    exact ((hxother (y w2) hnw2).2.2 (y e12) hye12_nx).mpr hxw2
  refine ⟨x', y', z', finSumFinEquiv (Sum.inl e12), finSumFinEquiv (Sum.inl l1),
    finSumFinEquiv (Sum.inl l2), i₁, finSumFinEquiv (Sum.inl w2),
    hxyz', htr', hfx_eq, hfy_eq, hfz_eq,
    by rw [hsc_e12.2, hox_yw1], by rw [hy_e12', hsc_ye12.2.1, hxye],
    fun hc => hsc_ye12.1 (by rw [← hy_e12']; exact hsc_e12.1.trans hc),
    by rw [hy_l1'.2.1, hyl1], by rw [hy_l2'.2.1, hyl2],
    fun hc => hl12 (Sum.inl.inj (finSumFinEquiv.injective hc)),
    hxl1', hxl2', by rw [hy_w1'.2, hyw1], by rw [hy_w2'.2, hyw1], hy_w2'.1, hxw1', hxw2'⟩

/-- Glue a white loop at `w2` (face `q`, even when `w2 = e12`!): adds `+1` to `q`, `+1` to `s`, `+2` to `w`, `+2` to `c`. -/
private lemma loopBase_whiteLoop_q {d t q s w : ℕ} {b_rest c : Multiset ℕ}
    (hw2 : 2 ≤ w) (h : HasLoopBase d t q s w b_rest c) :
    HasLoopBase (d + 2) t (q + 1) (s + 1) (w + 2) b_rest (2 ::ₘ c) := by
  rcases h with ⟨x, y, z, e12, l1, l2, w1, w2, hxyz, htr, hfx, hfy, hfz,
    hxe, hxye, hne, hyl1, hyl2, hl12, hxl1, hxl2, hyw1, hyw2, hyw12, hxw1, hxw2⟩
  rcases glue_whiteLoop hxyz htr w2 with
    ⟨hxyz', htr', hfx', hfy', hfz', hxsame, hxother, hysame, hyother, hyne, hxyi, _⟩
  let x₂ : Perm (Fin 2) := 1
  let y₂ : Perm (Fin 2) := swap 0 1
  let z₂ : Perm (Fin 2) := swap 0 1
  let i₁ : Fin (d + 2) := finSumFinEquiv (Sum.inl w2)
  let i₂ : Fin (d + 2) := finSumFinEquiv (Sum.inr 0)
  let j₁ : Fin (d + 2) := finSumFinEquiv (Sum.inl (y w2))
  let j₂ : Fin (d + 2) := finSumFinEquiv (Sum.inr 1)
  let x' := permSum x x₂ * swap j₁ j₂
  let y' := permSum y y₂ * swap i₁ i₂
  let z' := permSum z z₂
  have hox_yw2 : oL x (y w2) = q := by rw [oL_of_sameCycle hxw2, hxye]
  have hfx_eq : fullCycleType x' = t ::ₘ (q + 1) ::ₘ 2 ::ₘ Multiset.replicate (s + 1) 1 := by
    rw [hox_yw2, hfx] at hfx'
    have h2 : fullCycleType x' + {q} =
        (t ::ₘ (q + 1) ::ₘ 2 ::ₘ Multiset.replicate (s + 1) 1) + {q} := by
      rw [hfx', Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy_eq : fullCycleType y' = 1 ::ₘ 1 ::ₘ (w + 2) ::ₘ b_rest := by
    rw [hyw2, hfy] at hfy'
    have h2 : fullCycleType y' + {w} = (1 ::ₘ 1 ::ₘ (w + 2) ::ₘ b_rest) + {w} := by
      rw [hfy']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz_eq : fullCycleType z' = 2 ::ₘ c := by rw [hfz', hfz, add_comm]; rfl
  have hl1_ny : ¬ y.SameCycle w2 l1 := fun hc => by
    have := oL_of_sameCycle hc; rw [hyw2, hyl1] at this; omega
  have hl2_ny : ¬ y.SameCycle w2 l2 := fun hc => by
    have := oL_of_sameCycle hc; rw [hyw2, hyl2] at this; omega
  have he12_nx : ¬ x.SameCycle (y w2) e12 := fun hc => hne (hc.symm.trans hxw2)
  have hsc_e12 := hxother e12 he12_nx
  have hsc_ye12_j1 : x'.SameCycle j₁ (y' (finSumFinEquiv (Sum.inl e12))) := by
    by_cases hew : e12 = w2
    · rw [hew]; exact hxyi
    · rw [hyne e12 hew]; exact (hxsame (y e12) hxw2).1
  have hxye' : oL x' (y' (finSumFinEquiv (Sum.inl e12))) = q + 1 := by
    rw [← oL_of_sameCycle hsc_ye12_j1]
    have h0 := (hxsame (y w2) (SameCycle.refl x (y w2))).2
    rw [h0, hox_yw2]
  have hy_l1' := hyother l1 hl1_ny
  have hy_l2' := hyother l2 hl2_ny
  have hy_w1' := hysame w1 hyw12.symm
  have hy_w2' := hysame w2 (SameCycle.refl y w2)
  have hxl1' : x'.SameCycle (y' (finSumFinEquiv (Sum.inl l1))) (finSumFinEquiv (Sum.inl e12)) := by
    rw [hy_l1'.2.2]
    have hnl1 : ¬ x.SameCycle (y w2) (y l1) := fun hc => he12_nx (hc.trans hxl1)
    exact ((hxother (y l1) hnl1).2.2 e12 he12_nx).mpr hxl1
  have hxl2' : x'.SameCycle (y' (finSumFinEquiv (Sum.inl l2))) (y' (finSumFinEquiv (Sum.inl e12))) := by
    rw [hy_l2'.2.2]
    have h1 := (hxsame (y l2) (hxw2.trans hxl2.symm)).1
    exact h1.symm.trans hsc_ye12_j1
  have hxw1' : x'.SameCycle (y' (finSumFinEquiv (Sum.inl w1))) (finSumFinEquiv (Sum.inl e12)) := by
    have hw1_ne_w2 : w1 ≠ w2 := fun hc => he12_nx (by rw [← hc]; exact hxw1)
    rw [hyne w1 hw1_ne_w2]
    have hnw1 : ¬ x.SameCycle (y w2) (y w1) := fun hc => he12_nx (hc.trans hxw1)
    exact ((hxother (y w1) hnw1).2.2 e12 he12_nx).mpr hxw1
  have hxw2' : x'.SameCycle (y' i₁) (y' (finSumFinEquiv (Sum.inl e12))) := hxyi.symm.trans hsc_ye12_j1
  refine ⟨x', y', z', finSumFinEquiv (Sum.inl e12), finSumFinEquiv (Sum.inl l1),
    finSumFinEquiv (Sum.inl l2), finSumFinEquiv (Sum.inl w1), i₁,
    hxyz', htr', hfx_eq, hfy_eq, hfz_eq,
    by rw [hsc_e12.2.1, hxe], hxye',
    fun hc => hsc_e12.1 (hsc_ye12_j1.trans hc.symm),
    by rw [hy_l1'.2.1, hyl1], by rw [hy_l2'.2.1, hyl2],
    fun hc => hl12 (Sum.inl.inj (finSumFinEquiv.injective hc)),
    hxl1', hxl2', by rw [hy_w1'.2, hyw2], by rw [hy_w2'.2, hyw2], hy_w1'.1.symm, hxw1', hxw2'⟩

private lemma loopBase_whiteLoop_iter (a1 a2 : ℕ) {d t q s w : ℕ} {b_rest c : Multiset ℕ}
    (hw2 : 2 ≤ w) (h : HasLoopBase d t q s w b_rest c) :
    HasLoopBase (d + 2 * (a1 + a2)) (t + a1) (q + a2) (s + a1 + a2) (w + 2 * (a1 + a2))
      b_rest (Multiset.replicate (a1 + a2) 2 + c) := by
  have ht : ∀ m : ℕ, HasLoopBase (d + 2 * m) (t + m) q (s + m) (w + 2 * m)
      b_rest (Multiset.replicate m 2 + c) := by
    intro m
    induction m with
    | zero => simpa using h
    | succ m ih =>
      have h1 := loopBase_whiteLoop_t (by omega) ih
      have hc : 2 ::ₘ (Multiset.replicate m 2 + c) = Multiset.replicate (m + 1) 2 + c := by
        rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
      rw [hc, show t + m + 1 = t + (m + 1) by omega, show s + m + 1 = s + (m + 1) by omega,
        show w + 2 * m + 2 = w + 2 * (m + 1) by omega] at h1
      exact hasLoopBase_cast (by omega) h1
  have h1 := ht a1
  induction a2 with
  | zero => simpa using h1
  | succ m ih =>
    have h2 := loopBase_whiteLoop_q (by omega) ih
    have hc : 2 ::ₘ (Multiset.replicate (a1 + m) 2 + c) = Multiset.replicate (a1 + (m + 1)) 2 + c := by
      rw [show a1 + (m + 1) = (a1 + m) + 1 by omega, Multiset.replicate_succ]
      simp only [← Multiset.singleton_add]; abel
    rw [hc, show q + m + 1 = q + (m + 1) by omega, show s + a1 + m + 1 = s + a1 + (m + 1) by omega,
      show w + 2 * (a1 + m) + 2 = w + 2 * (a1 + (m + 1)) by omega] at h2
    exact hasLoopBase_cast (by omega) h2

/-- Base map `loop_433` (`d = 8`, `a = (3, 3, 2)`, `B = (4, 2, 1, 1)`, `C = (3, 3, 2)`). -/
private lemma base_loop_433 : HasLoopBase 8 3 3 0 4 (Multiset.replicate 1 2) (3 ::ₘ 3 ::ₘ Multiset.replicate 1 2) := by
  let Ly : List (List (Fin 8)) := [[0, 3, 1, 6], [2, 4]]
  let Lz : List (List (Fin 8)) := [[0, 1, 2], [3, 4, 5], [6, 7]]
  let Lx : List (List (Fin 8)) := [[0, 7, 6], [1, 5, 4], [2, 3]]
  let fy : Fin 8 → Fin 8 := ![3, 6, 4, 1, 2, 5, 0, 7]
  let fz : Fin 8 → Fin 8 := ![1, 2, 0, 4, 5, 3, 7, 6]
  let fx : Fin 8 → Fin 8 := ![7, 5, 3, 2, 1, 4, 0, 6]
  let paths : Fin 8 → List Bool := fun i => match i with
    | 0 => [] | 1 => [true] | 2 => [true, true] | 3 => [false]
    | 4 => [true, false] | 5 => [true, true, false] | 6 => [false, true] | 7 => [true, false, true]
  let y := formPermProd Ly
  let z := formPermProd Lz
  let x := formPermProd Lx
  have hiter : ∀ (p : Perm (Fin 8)) (fp : Fin 8 → Fin 8), (∀ u, p u = fp u) →
      ∀ n u, (p ^ n) u = (fp^[n]) u := by
    intro p fp hfp n
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro u; rw [pow_succ', Perm.mul_apply, ih, Function.iterate_succ_apply', hfp]
  have hfy_val : ∀ u, y u = fy u := by decide
  have hfz_val : ∀ u, z u = fz u := by decide
  have hfx_val : ∀ u, x u = fx u := by decide
  rcases mkBaseTrans (by decide : 0 < 8) x y z fy fz fx paths hfy_val hfz_val hfx_val
    (by decide) (by decide) with ⟨hxyz, htr⟩
  have hfx : fullCycleType x = 3 ::ₘ 3 ::ₘ 2 ::ₘ Multiset.replicate 0 1 :=
    (fullCycleType_of_formPermProd x Lx rfl (by decide) (by decide) (by decide)).trans (by decide)
  have hfy : fullCycleType y = 1 ::ₘ 1 ::ₘ 4 ::ₘ Multiset.replicate 1 2 :=
    (fullCycleType_of_formPermProd y Ly rfl (by decide) (by decide) (by decide)).trans (by decide)
  have hfz : fullCycleType z = 3 ::ₘ 3 ::ₘ Multiset.replicate 1 2 :=
    (fullCycleType_of_formPermProd z Lz rfl (by decide) (by decide) (by decide)).trans (by decide)
  rcases mkBaseOrbit x fx hfx_val (1 : Fin 8) 3 (by decide) (by decide) (by decide) with ⟨hxe, horb_e⟩
  rcases mkBaseOrbit x fx hfx_val (fy 1) 3 (by decide) (by decide) (by decide) with ⟨hxye, _⟩
  rcases mkBaseOrbit y fy hfy_val (3 : Fin 8) 4 (by decide) (by decide) (by decide) with ⟨hyw1, _⟩
  have hne : ¬ x.SameCycle 1 (y 1) := by
    intro hc
    have hmem : fy 1 ∈ orbSet x 1 := by rw [← hfy_val 1]; exact mem_orbSet.mpr hc
    rw [horb_e, Finset.mem_image] at hmem
    rcases hmem with ⟨j, _, hj⟩
    rw [← Equiv.Perm.coe_pow, hiter x fx hfx_val] at hj
    exact (by decide : ∀ j : Fin 3, (fx^[j.val]) 1 ≠ fy 1) j hj
  have hyw12 : y.SameCycle 3 1 := sameCycle_of_nat_pow (k := 1) (by rw [hiter y fy hfy_val]; decide)
  refine ⟨x, y, z, 1, 5, 7, 3, 1, hxyz, htr, hfx, hfy, hfz,
    hxe, by rw [hfy_val]; exact hxye, hne,
    (oL_eq_one_iff y 5).mpr (by rw [hfy_val]; decide),
    (oL_eq_one_iff y 7).mpr (by rw [hfy_val]; decide), by decide,
    (sameCycle_of_nat_pow (k := 1) (by rw [hiter x fx hfx_val, hfy_val]; decide)).symm,
    (sameCycle_of_nat_pow (k := 2) (by rw [hiter x fx hfx_val, hfy_val, hfy_val]; decide)).symm,
    hyw1, by rw [← oL_of_sameCycle hyw12, hyw1], hyw12,
    (sameCycle_of_nat_pow (k := 0) (by rw [hiter x fx hfx_val, hfy_val]; decide)).symm,
    SameCycle.refl x (y 1)⟩

/-- Unconditional solver for `B = (2*s + 4, 2^r, 1, 1), C = (3, 3, 2^k)` (`4 ≤ q ≤ t`, `r ≥ 1`). -/
private lemma realizable_b_2s4_2r11_c_33_2k {d t q s r k : ℕ}
    (hq4 : 4 ≤ q) (hqt : q ≤ t) (hr1 : 1 ≤ r)
    (hd_eq : d = t + q + 2 + s) (hd_b : d = (2 * s + 4) + 2 + 2 * r) (hd_c : d = 6 + 2 * k) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ 1 ::ₘ (2 * s + 4) ::ₘ Multiset.replicate r 2 ∧
      fullCycleType z = 3 ::ₘ 3 ::ₘ Multiset.replicate k 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set a1 := min s (t - 3)
  set a2 := s - a1
  have h1 := loopBase_whiteLoop_iter a1 a2 (by omega) base_loop_433
  have h2 := twoLeafEdge_grow_tq (t' := t) (q' := q) (by omega) (by omega) (by omega) h1.toTwoLeafEdge
  set m := (t - (3 + a1) + (q - (3 + a2))) / 2
  have hm_r : m + 1 = r := by omega
  have hm_k : m + (a1 + a2) + 1 = k := by omega
  have hd_fin : 8 + 2 * (a1 + a2) + 2 * m = d := by omega
  refine realizable_cast hd_fin ?_
  rcases h2.toRealizable with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show 0 + a1 + a2 = s by omega]
  · rw [hfy]
    have hrep : Multiset.replicate m 2 + ((4 + 2 * (a1 + a2)) ::ₘ Multiset.replicate 1 2) =
        (2 * s + 4) ::ₘ Multiset.replicate r 2 := by
      have hw_eq : 4 + 2 * (a1 + a2) = 2 * s + 4 := by omega
      rw [hw_eq]
      calc Multiset.replicate m 2 + ((2 * s + 4) ::ₘ Multiset.replicate 1 2)
          = (2 * s + 4) ::ₘ (Multiset.replicate m 2 + Multiset.replicate 1 2) := by
            simp only [← Multiset.singleton_add]; abel
        _ = (2 * s + 4) ::ₘ Multiset.replicate r 2 := by rw [← Multiset.replicate_add, hm_r]
    rw [hrep]
  · rw [hfz]
    have hrep : Multiset.replicate m 2 + (Multiset.replicate (a1 + a2) 2 + (3 ::ₘ 3 ::ₘ Multiset.replicate 1 2)) =
        3 ::ₘ 3 ::ₘ Multiset.replicate k 2 := by
      calc Multiset.replicate m 2 + (Multiset.replicate (a1 + a2) 2 + (3 ::ₘ 3 ::ₘ Multiset.replicate 1 2))
          = 3 ::ₘ 3 ::ₘ (Multiset.replicate m 2 + Multiset.replicate (a1 + a2) 2 + Multiset.replicate 1 2) := by
            simp only [← Multiset.singleton_add]; abel
        _ = 3 ::ₘ 3 ::ₘ Multiset.replicate k 2 := by
            rw [← Multiset.replicate_add, ← Multiset.replicate_add, hm_k]
    rw [hrep]

/-! ### Section 3A: Zero-GCD `E1_v2eq1`, `Placement A/B`, Diagonal `(2,2)`, `M4_ext`, and `C = (v, 2^k)` Engines -/

/-- Glues `base_M_delta (v - 3)` (`v ≥ 3`) to `HasC2List` (`hasC2_of_one_one_2target`)
    for `C = (v, 2^k)` whenever `v + 1 ≤ w`, `v - 2 ≤ s`, and `w - (v - 1)` satisfies `hw_top`
    (unconditional for `v = 3`, for all-even `Lb`, and whenever `w - (v - 1)` is even). -/
private lemma realizable_c_v2k_Mdelta {d q t s w v k : ℕ} {b : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqt : q ≤ t) (hv3 : 3 ≤ v) (hws : v + 1 ≤ w) (hs_ge : v - 2 ≤ s)
    (hd : d = t + q + 2 + s)
    (hw_in : w ∈ b)
    (hw_top : Even (w - (v - 1)) ∨ ∀ y ∈ (b.erase w).erase 1, Odd y → y ≤ w - (v - 1) + 2)
    (hb_pos : ∀ x ∈ b, 1 ≤ x) (hb_sum : b.sum = d) (hb1 : b.count 1 = 2)
    (hcard : b.card + (k + 1) = t + q + 1) (hc_sum : v + 2 * k = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = v ::ₘ Multiset.replicate k 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set delta := v - 3
  have h1b : 1 ∈ b := Multiset.count_pos.mp (by omega)
  have hne_w1 : w ≠ 1 := by omega
  have h1_in_ew : 1 ∈ b.erase w := (Multiset.mem_erase_of_ne hne_w1.symm).mpr h1b
  set b_rest := (b.erase w).erase 1
  have hb_split : b = w ::ₘ 1 ::ₘ b_rest := by
    dsimp only [b_rest]
    rw [Multiset.cons_erase h1_in_ew, Multiset.cons_erase hw_in]
  set B1 := (w - (v - 1)) ::ₘ b_rest
  have hB1_pos : ∀ x ∈ B1, 1 ≤ x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · omega
    · exact hb_pos x (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx'))
  have hB1_card : B1.card + 1 = b.card := by
    have := congrArg Multiset.card hb_split; simp [B1] at this ⊢; omega
  have hB1_sum : B1.sum + v = d := by
    have := congrArg Multiset.sum hb_split; simp [B1] at this ⊢; omega
  have hB1_c1_rest : b_rest.count 1 = 1 := by
    have := congrArg (Multiset.count 1) hb_split
    rw [Multiset.count_cons, if_neg hne_w1.symm, Multiset.count_cons_self] at this; omega
  have hB1_c1 : B1.count 1 = 1 := by
    rw [show B1 = (w - (v - 1)) ::ₘ b_rest from rfl, Multiset.count_cons, if_neg (by omega), hB1_c1_rest]
  have hs1_pos : 1 ≤ s - delta := by omega
  have hbase := (base_M_delta delta).2
  have hglue_p : ∀ {C' P Q : List ℕ}, ((w - (v - 1)) :: C' ++ P ++ Q : List ℕ) = (B1 : Multiset ℕ) →
      HasC2List ((q - 1) + t + (s - delta)) (q - 1) t (s - delta) ((w - (v - 1)) :: C') P Q →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = v ::ₘ Multiset.replicate k 2 ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro C' P Q hB1_eq hC2
    have hF1 := hC2.toFaceAtGen_p
    have hg := glue_faceAtGen_faceAtGen hbase hF1
    have hdim : (3 + delta) + ((q - 1) + t + (s - delta)) = d := by omega
    refine realizable_cast hdim ?_
    rcases hg.toRealizable with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx]
      have hrep : Multiset.replicate delta 1 + Multiset.replicate (s - delta) 1 = Multiset.replicate s 1 := by
        rw [← Multiset.replicate_add]; congr 1; omega
      calc (1 + (q - 1)) ::ₘ ((2 ::ₘ Multiset.replicate delta 1) + (t ::ₘ Multiset.replicate (s - delta) 1))
          = t ::ₘ q ::ₘ 2 ::ₘ (Multiset.replicate delta 1 + Multiset.replicate (s - delta) 1) := by
            rw [show 1 + (q - 1) = q by omega]; simp only [← Multiset.singleton_add]; abel
        _ = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 := by rw [hrep]
    · rw [hfy]
      have hB1_m : ((C' ++ P ++ Q : List ℕ) : Multiset ℕ) = b_rest := by
        have h1 : (w - (v - 1)) ::ₘ ((C' ++ P ++ Q : List ℕ) : Multiset ℕ) = (w - (v - 1)) ::ₘ b_rest := by
          simpa [List.cons_append, B1] using hB1_eq
        exact (Multiset.cons_inj_right _).mp h1
      rw [hB1_m, hb_split, show (2 + delta) + (w - (v - 1)) = w by omega]
      simp only [← Multiset.singleton_add]
    · rw [hfz, show 3 + delta = v by omega, show ((q - 1) + t + (s - delta)) / 2 = k by omega]
      simp only [← Multiset.singleton_add]
  have hglue_q : ∀ {C' P Q : List ℕ}, ((w - (v - 1)) :: C' ++ P ++ Q : List ℕ) = (B1 : Multiset ℕ) →
      HasC2List ((q - 1) + t + (s - delta)) q (t - 1) (s - delta) ((w - (v - 1)) :: C') P Q →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = v ::ₘ Multiset.replicate k 2 ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro C' P Q hB1_eq hC2
    have hF1 := hC2.swap_pq.toFaceAtGen_p
    have hg := glue_faceAtGen_faceAtGen hbase hF1
    have hdim : (3 + delta) + ((q - 1) + t + (s - delta)) = d := by omega
    refine realizable_cast hdim ?_
    rcases hg.toRealizable with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx]
      have hrep : Multiset.replicate delta 1 + Multiset.replicate (s - delta) 1 = Multiset.replicate s 1 := by
        rw [← Multiset.replicate_add]; congr 1; omega
      calc (1 + (t - 1)) ::ₘ ((2 ::ₘ Multiset.replicate delta 1) + (q ::ₘ Multiset.replicate (s - delta) 1))
          = t ::ₘ q ::ₘ 2 ::ₘ (Multiset.replicate delta 1 + Multiset.replicate (s - delta) 1) := by
            rw [show 1 + (t - 1) = t by omega]; simp only [← Multiset.singleton_add]; abel
        _ = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 := by rw [hrep]
    · rw [hfy]
      have hB1_m : ((C' ++ Q ++ P : List ℕ) : Multiset ℕ) = b_rest := by
        have h1 : (w - (v - 1)) ::ₘ ((C' ++ P ++ Q : List ℕ) : Multiset ℕ) = (w - (v - 1)) ::ₘ b_rest := by
          simpa [List.cons_append, B1] using hB1_eq
        have h2 := (Multiset.cons_inj_right _).mp h1
        rw [← h2]; simp only [← Multiset.coe_add]; abel
      rw [hB1_m, hb_split, show (2 + delta) + (w - (v - 1)) = w by omega]
      simp only [← Multiset.singleton_add]
    · rw [hfz, show 3 + delta = v by omega, show ((q - 1) + t + (s - delta)) / 2 = k by omega]
      simp only [← Multiset.singleton_add]
  have hw_top' : Even (w - (v - 1)) ∨ ∀ y ∈ B1, Odd y → y ≤ w - (v - 1) + 2 := by
    rcases hw_top with hev | hle
    · exact Or.inl hev
    · refine Or.inr fun y hy hodd => ?_
      rcases Multiset.mem_cons.mp hy with rfl | hy'
      · omega
      · exact hle y hy' hodd
  rcases hasC2_of_one_one_2target (p := q - 1) (q := t) (s := s - delta) (w_tgt := w - (v - 1))
      (by omega) (by omega) hs1_pos hB1_pos hB1_c1 (by omega) (by omega)
      (Multiset.mem_cons_self _ _) (by omega) hw_top' with
    ⟨C', P, Q, hB1_eq, hC2⟩ | ⟨C', P, Q, hB1_eq, hC2⟩
  · exact hglue_p hB1_eq hC2
  · rw [show q - 1 + 1 = q by omega] at hC2; exact hglue_q hB1_eq hC2

/-- Exact head-element crossing bound for any sorted ascending list `L`:
    `minSum L (k + 1) ≤ maxSum L k + L[0]` whenever `k + 1 ≤ L.length`. -/
private lemma minSum_succ_le_maxSum_add_head {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k : ℕ} (hk : k + 1 ≤ L.length) :
    minSum L (k + 1) ≤ maxSum L k + L[0]'(by omega) := by
  have h1 : minSum L (k + 1) = L[0]'(by omega) + (Finset.range k).sum (fun i =>
      if h : i + 1 < L.length then L[i + 1]'h else 0) := by
    rw [← sum_finset_take hk]
    have hsplit : (Finset.univ.filter (fun i : Fin L.length => i.val < k + 1)).sum (fun i => L[i.val]) =
        L[0]'(by omega) + (Finset.univ.filter (fun i : Fin L.length => 0 < i.val ∧ i.val < k + 1)).sum (fun i => L[i.val]) := by
      let z0 : Fin L.length := ⟨0, by omega⟩
      have hz_mem : z0 ∈ Finset.univ.filter (fun i : Fin L.length => i.val < k + 1) := by simp [z0]
      rw [← Finset.add_sum_erase _ _ hz_mem]
      congr 1
      apply Finset.sum_congr
      · ext i; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, z0]
        omega
      · intro _ _; rfl
    rw [hsplit]; congr 1
    refine Finset.sum_bij (fun (i : Fin L.length) _ => i.val - 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact Fin.ext (by omega)
    · intro j hj; simp only [Finset.mem_range] at hj
      refine ⟨⟨j + 1, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hlt : i.val - 1 + 1 < L.length := by omega
      rw [dif_pos hlt]; congr 1; omega
  have h2 : maxSum L k = (Finset.range k).sum (fun i =>
      if h : L.length - k + i < L.length then L[L.length - k + i]'h else 0) := by
    rw [← sum_finset_drop (by omega : k ≤ L.length)]
    refine Finset.sum_bij (fun (i : Fin L.length) _ => i.val - (L.length - k)) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact Fin.ext (by omega)
    · intro j hj; simp only [Finset.mem_range] at hj
      refine ⟨⟨L.length - k + j, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hlt : L.length - k + (i.val - (L.length - k)) < L.length := by omega
      rw [dif_pos hlt]; congr 1; omega
  rw [h1, h2, add_comm]
  refine Nat.add_le_add_right (Finset.sum_le_sum fun i hi => ?_) _
  simp only [Finset.mem_range] at hi
  rw [dif_pos (by omega), dif_pos (by omega)]
  exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)

/-- Zero-GCD, zero-digon `PlaceB_no1` engine for `3, 3 ∈ c` (`3 ≤ w`):
    `T₁ = universal_multiTree_edgeAt` at `(w - 1, 1)` with `1 ∈ 1 ::ₘ Sb1`,
    `T₂ = lift_opW_faceAtGen_edge (multiTree_lift_p2_at_b1 (y₀ := 2))` at `(1, 2)` with `3 ∈ C₂`.
    Parity `Sb2.sum = 3 + Sc2.sum` automatically forces an odd element `≥ 3` in `Sb2 + Sc2`! -/
private lemma realizable_PlaceB_no1_of_pair {d f_a f_b s w kb kc : ℕ}
    {b c Sb1 Sb2 Sc1 Sc2 : Multiset ℕ} {Lb Lc : List ℕ}
    (hd : d = f_a + f_b + 2 + s) (hfa : 4 ≤ f_a) (hfb : 4 ≤ f_b)
    (hw3 : 3 ≤ w)
    (hcard : b.card + c.card = f_a + f_b + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = 3 ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x) (hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y)
    (hK : kb + kc = f_a - 2)
    (hLb_sp : (Lb : Multiset ℕ) = Sb1 + Sb2) (hSb1_card : Sb1.card = kb)
    (hLc_sp : (Lc : Multiset ℕ) = Sc1 + Sc2) (hSc1_card : Sc1.card = kc)
    (hsb_lo : f_a ≤ Sb1.sum + w) (hsb_hi : Sb1.sum + w ≤ f_a + s)
    (hmatch : Sb1.sum + w = 1 + Sc1.sum) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f_b ::ₘ f_a ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_card_eq : Lb.length + 3 = b.card := by
    have := congrArg Multiset.card hb_eq; simp at this; clear * - this; omega
  have hc_card_eq : Lc.length + 2 = c.card := by
    have := congrArg Multiset.card hc_eq; simp at this; clear * - this; omega
  have hSb2_card : Sb2.card + kb = Lb.length := by
    have := congrArg Multiset.card hLb_sp; simp [hSb1_card] at this; clear * - this; omega
  have hSc2_card : Sc2.card + kc = Lc.length := by
    have := congrArg Multiset.card hLc_sp; simp [hSc1_card] at this; clear * - this; omega
  have hSb_sum : Sb1.sum + Sb2.sum + w + 2 = d := by
    have h1 := congrArg Multiset.sum hb_eq; have h2 := congrArg Multiset.sum hLb_sp
    simp at h1 h2; clear * - h1 h2 hb_sum; omega
  have hSc_sum : Sc1.sum + Sc2.sum + 6 = d := by
    have h1 := congrArg Multiset.sum hc_eq; have h2 := congrArg Multiset.sum hLc_sp
    simp at h1 h2; clear * - h1 h2 hc_sum; omega
  have hSb1_pos : ∀ x ∈ Sb1, 0 < x := fun x hx => by
    have := hLb_ge2 x (Multiset.mem_coe.mp (hLb_sp ▸ Multiset.mem_add.mpr (Or.inl hx))); omega
  have hSb2_ge2 : ∀ x ∈ Sb2, 2 ≤ x := fun x hx =>
    hLb_ge2 x (Multiset.mem_coe.mp (hLb_sp ▸ Multiset.mem_add.mpr (Or.inr hx)))
  have hSb2_pos : ∀ x ∈ Sb2, 0 < x := fun x hx => by have := hSb2_ge2 x hx; omega
  have hSc1_pos : ∀ y ∈ Sc1, 0 < y := fun y hy => by
    have := hLc_ge2 y (Multiset.mem_coe.mp (hLc_sp ▸ Multiset.mem_add.mpr (Or.inl hy))); omega
  have hSc2_ge2 : ∀ y ∈ Sc2, 2 ≤ y := fun y hy =>
    hLc_ge2 y (Multiset.mem_coe.mp (hLc_sp ▸ Multiset.mem_add.mpr (Or.inr hy)))
  have hSc2_pos : ∀ y ∈ Sc2, 0 < y := fun y hy => by have := hSc2_ge2 y hy; omega
  obtain ⟨d₁, hd₁_eq⟩ : ∃ n, n = Sb1.sum + w := ⟨_, rfl⟩
  obtain ⟨s1, hs1_eq⟩ : ∃ n, n = d₁ - f_a := ⟨_, rfl⟩
  obtain ⟨d₂', hd₂'_eq⟩ : ∃ n, n = Sb2.sum := ⟨_, rfl⟩
  have hs_b : s1 ≤ s ∧ d₁ = f_a + s1 ∧ d₂' = 3 + Sc2.sum ∧ d₂' + 2 + d₁ = d := by
    clear * - hd₁_eq hs1_eq hd₂'_eq hsb_lo hsb_hi hmatch hSb_sum hSc_sum hd; omega
  have hf1_eq : (1 ::ₘ Sb1).card + Sc1.card + 1 = f_a := by
    simp only [Multiset.card_cons, hSb1_card, hSc1_card]; clear * - hK hfa; omega
  have hf2_eq : Sb2.card + Sc2.card + 1 = f_b - 1 := by
    clear * - hSb2_card hSc2_card hK hfa hfb hb_card_eq hc_card_eq hcard; omega
  have hSb2_ne : Sb2 ≠ 0 := by
    intro h0; have : Sb2.sum = 0 := by rw [h0]; rfl
    clear * - this hd₂'_eq hs_b; omega
  have hdig2 : 3 ≤ 2 ∨ (∃ x ∈ Sb2, 3 ≤ x) ∨ (∃ y ∈ Sc2, 3 ≤ y) := by
    by_cases hb3 : ∃ x ∈ Sb2, 3 ≤ x
    · exact Or.inr (Or.inl hb3)
    · by_cases hc3 : ∃ y ∈ Sc2, 3 ≤ y
      · exact Or.inr (Or.inr hc3)
      · exfalso
        have hball2 : ∀ x ∈ Sb2, x = 2 := fun x hx => by
          have h2 := hSb2_ge2 x hx; by_contra hne; exact hb3 ⟨x, hx, by omega⟩
        have hcall2 : ∀ y ∈ Sc2, y = 2 := fun y hy => by
          have h2 := hSc2_ge2 y hy; by_contra hne; exact hc3 ⟨y, hy, by omega⟩
        have hsb_ev : Sb2.sum = 2 * Sb2.card := by
          have := Multiset.eq_replicate_card.mpr hball2
          conv_lhs => rw [this]
          simp [smul_eq_mul, mul_comm]
        have hsc_ev : Sc2.sum = 2 * Sc2.card := by
          have := Multiset.eq_replicate_card.mpr hcall2
          conv_lhs => rw [this]
          simp [smul_eq_mul, mul_comm]
        clear * - hsb_ev hsc_ev hd₂'_eq hs_b; omega
  have hT1 : HasMultiTreeEdgeAt d₁ ((w - 1) ::ₘ 1 ::ₘ Sb1) (1 ::ₘ Sc1) (w - 1) 1 :=
    universal_multiTree_edgeAt d₁ (by clear * - hf1_eq hfa; omega)
      (by clear * - hw3; omega) le_rfl (by clear * - hw3; omega)
      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ Nat.one_pos) (hSb1_pos x))
      hSc1_pos
      (by simp only [Multiset.sum_cons]; clear * - hd₁_eq hw3; omega)
      (by clear * - hd₁_eq hmatch; omega)
      (by clear * - hf1_eq hs_b; omega) (Or.inl (Multiset.mem_cons_self 1 _))
  have hF2 := multiTree_lift_p2_at_b1 (d₁ := d₂') (y₀ := 2) (B₁ := Sb2) (C₁'' := Sc2)
    le_rfl hSb2_ne hSb2_pos hSc2_pos hd₂'_eq.symm
    (by clear * - hs_b; omega)
    (by clear * - hf2_eq hs_b hd hfb; omega) hdig2
  rw [hf2_eq, Multiset.cons_swap 3 1 Sc2] at hF2
  have hT2 := hasEdgeAt_symm (lift_opW_faceAtGen_edge hF2)
  have hglue := glue_2edge_gen hT2 hT1
  refine realizable_cast (show d₂' + 1 + 1 + d₁ = d by clear * - hs_b; omega) ?_
  rcases hglue with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hf1_eq, show f_b - 1 + 1 = f_b by clear * - hfb; omega,
      show d₁ - f_a = s1 by clear * - hs_b; omega,
      show d₂' - (f_b - 1) - 1 = s - s1 by clear * - hs_b hd hfb; omega]
    have hrep : Multiset.replicate (s - s1) 1 + Multiset.replicate s1 1 = Multiset.replicate s 1 := by
      rw [← Multiset.replicate_add, show (s - s1) + s1 = s by clear * - hs_b; omega]
    calc (f_b ::ₘ 2 ::ₘ Multiset.replicate (s - s1) 1) + (f_a ::ₘ Multiset.replicate s1 1)
        = f_b ::ₘ f_a ::ₘ 2 ::ₘ (Multiset.replicate (s - s1) 1 + Multiset.replicate s1 1) := by
            simp only [← Multiset.singleton_add]; abel
      _ = f_b ::ₘ f_a ::ₘ 2 ::ₘ Multiset.replicate s 1 := by rw [hrep]
  · rw [hfy, hb_eq, hLb_sp, show 1 + (w - 1) = w by clear * - hw3; omega]
    simp only [← Multiset.singleton_add]; abel
  · rw [hfz, hc_eq, hLc_sp]; simp only [← Multiset.singleton_add]; abel

/-- Generic 1D discrete Helly-or-crossing dichotomy on `[lo, hi]`:
    given `P lo` and `Q hi`, produces either `k ∈ [lo, hi]` with `P k ∧ Q k`,
    or a crossing `k ∈ [lo, hi)` with `P k ∧ ¬ Q k ∧ ¬ P (k + 1)`. -/
private lemma discrete_helly_or_cross {lo hi : ℕ} {P Q : ℕ → Prop}
    (hle : lo ≤ hi) (hP : P lo) (hQ : Q hi) :
    (∃ k, lo ≤ k ∧ k ≤ hi ∧ P k ∧ Q k) ∨
    (∃ k, lo ≤ k ∧ k < hi ∧ P k ∧ ¬ Q k ∧ ¬ P (k + 1)) := by
  obtain ⟨n, hn⟩ : ∃ n, hi - lo = n := ⟨_, rfl⟩
  induction n generalizing lo with
  | zero =>
    have heq : lo = hi := by omega
    subst heq; exact Or.inl ⟨lo, le_rfl, le_rfl, hP, hQ⟩
  | succ n ih =>
    by_cases hQl : Q lo
    · exact Or.inl ⟨lo, le_rfl, hle, hP, hQl⟩
    · by_cases hPn : P (lo + 1)
      · rcases ih (by omega) hPn (by omega) with ⟨k, hk1, hk2, hpk, hqk⟩ | ⟨k, hk1, hk2, hpk, hqk, hp1⟩
        · exact Or.inl ⟨k, by omega, hk2, hpk, hqk⟩
        · exact Or.inr ⟨k, by omega, hk2, hpk, hqk, hp1⟩
      · exact Or.inr ⟨lo, le_rfl, by omega, hP, hQl, hPn⟩

/-- If a sorted ascending list `L` satisfies `minSum L k = maxSum L k` for some `1 ≤ k < L.length`,
    then every element of `L` equals `L[0]`. -/
private lemma list_all_eq_of_minSum_eq_maxSum {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k < L.length) (heq : minSum L k = maxSum L k) :
    ∀ x ∈ L, x = L[0]'(by omega) := by
  have hlt_n : 0 < L.length := by omega
  have hlast_le : L[L.length - 1]'(by omega) ≤ L[0]'hlt_n := by
    by_contra hgt
    have h1 : minSum L k = L[0]'hlt_n + (Finset.range (k - 1)).sum (fun i =>
        if h : i + 1 < L.length then L[i + 1]'h else 0) := by
      rw [← sum_finset_take (by omega : k ≤ L.length)]
      let z0 : Fin L.length := ⟨0, hlt_n⟩
      have hz : z0 ∈ Finset.univ.filter (fun i : Fin L.length => i.val < k) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, z0]; omega
      rw [← Finset.add_sum_erase _ _ hz]; congr 1
      refine Finset.sum_bij (fun (i : Fin L.length) _ => i.val - 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, z0, Fin.ext_iff] at hi
        simp only [Finset.mem_range]; omega
      · intro i₁ hi₁ i₂ hi₂ heq'
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, z0, Fin.ext_iff] at hi₁ hi₂
        exact Fin.ext (by omega)
      · intro j hj; simp only [Finset.mem_range] at hj
        refine ⟨⟨j + 1, by omega⟩, ?_, Nat.add_sub_cancel j 1⟩
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, z0, Fin.ext_iff]; omega
      · intro i hi; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, z0, Fin.ext_iff] at hi
        rw [dif_pos (by omega)]; congr 1; omega
    have h2 : maxSum L k = L[L.length - 1]'(by omega) + (Finset.range (k - 1)).sum (fun i =>
        if h : L.length - k + i < L.length then L[L.length - k + i]'h else 0) := by
      rw [← sum_finset_drop (by omega : k ≤ L.length)]
      let zl : Fin L.length := ⟨L.length - 1, by omega⟩
      have hz : zl ∈ Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val) := by
        simp [zl]; omega
      rw [← Finset.add_sum_erase _ _ hz]; congr 1
      refine Finset.sum_bij (fun (i : Fin L.length) _ => i.val - (L.length - k)) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, zl, Fin.ext_iff] at hi
        simp only [Finset.mem_range]; omega
      · intro i₁ hi₁ i₂ hi₂ heq'
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, zl, Fin.ext_iff] at hi₁ hi₂
        exact Fin.ext (by omega)
      · intro j hj; simp only [Finset.mem_range] at hj
        refine ⟨⟨L.length - k + j, by omega⟩, ?_, by dsimp; omega⟩
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, zl, Fin.ext_iff]; omega
      · intro i hi; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, zl, Fin.ext_iff] at hi
        rw [dif_pos (by omega)]; congr 1; omega
    have hsum_le : (Finset.range (k - 1)).sum (fun i => if h : i + 1 < L.length then L[i + 1]'h else 0) ≤
        (Finset.range (k - 1)).sum (fun i => if h : L.length - k + i < L.length then L[L.length - k + i]'h else 0) := by
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [Finset.mem_range] at hi
      rw [dif_pos (by omega), dif_pos (by omega)]
      exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)
    omega
  intro x hx
  rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
  have hge := list_getElem_mono_of_pairwise hsort (i := 0) (j := i) (by omega) hi
  have hle := list_getElem_mono_of_pairwise hsort (i := i) (j := L.length - 1) (by omega) (by omega)
  omega

/-- Multiset cancellation helper for replacing one element via `lift_opW`/`lift_opB`/`lift_opA`. -/
private lemma multiset_replace_of_add_eq {m r : Multiset ℕ} {a b : ℕ}
    (h : m + {a} = (a ::ₘ r) + {b}) : m = b ::ₘ r :=
  add_right_cancel (h.trans (by simp only [← Multiset.singleton_add]; abel))

/-- Conjugation by an involution `t` fixing `u, v` preserves `SameCycle` and `oL`. -/
private lemma sameCycle_conj_involution {d : ℕ} (p t : Perm (Fin d)) {u v : Fin d}
    (ht : t * t = 1) (hu : t u = u) (hv : t v = v) :
    (t * p * t).SameCycle u v ↔ p.SameCycle u v := by
  have ht_inv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  have hpow : ∀ n : ℤ, (t * p * t) ^ n = t * p ^ n * t := fun n => by
    have h := (map_zpow (MulAut.conj t) p n).symm
    simpa [MulAut.conj_apply, ht_inv] using h
  constructor <;> rintro ⟨n, hn⟩ <;> refine ⟨n, ?_⟩
  · have h := congrArg t hn
    rw [hpow n, Perm.mul_apply, Perm.mul_apply, hu, hv, ← Perm.mul_apply, ht, Perm.one_apply] at h
    exact h
  · rw [hpow n, Perm.mul_apply, Perm.mul_apply, hu, hn, hv]

private lemma oL_conj_involution {d : ℕ} (p t : Perm (Fin d)) {u : Fin d}
    (ht : t * t = 1) (hu : t u = u) :
    oL (t * p * t) u = oL p u := by
  have ht_inv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  have hpow : ∀ n : ℤ, (t * p * t) ^ n = t * p ^ n * t := fun n => by
    have h := (map_zpow (MulAut.conj t) p n).symm
    simpa [MulAut.conj_apply, ht_inv] using h
  have ht_idem : ∀ x : Fin d, t (t x) = x := fun x => by
    have := congrArg (fun q : Perm (Fin d) => q x) ht
    simpa [Perm.mul_apply] using this
  unfold oL
  symm
  refine Finset.card_bij (fun x _ => t x) ?_ ?_ ?_
  · intro x hx
    rw [mem_orbSet] at hx ⊢
    rcases hx with ⟨n, rfl⟩
    exact ⟨n, by rw [hpow n, Perm.mul_apply, Perm.mul_apply, hu]⟩
  · intro x₁ _ x₂ _ heq
    exact t.injective heq
  · intro y hy
    rw [mem_orbSet] at hy
    rcases hy with ⟨n, hn⟩
    refine ⟨t y, ?_, ht_idem y⟩
    rw [mem_orbSet]
    refine ⟨n, ?_⟩
    have h := congrArg t hn
    rw [hpow n, Perm.mul_apply, Perm.mul_apply, hu, ht_idem] at h
    exact h

/-- Inductive invariant for `C = 3 ::ₘ replicate k 2` and all-even `w₀ ::ₘ L` plus one white `1`-leaf,
    carrying corners `u_w` (at `w₀`) and `u_1` (at `1`) on the same `f₀`-face. -/
private def HasEven2kInv (d f₀ s' w₀ : ℕ) (L : List ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u_w u_1 : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = f₀ ::ₘ 2 ::ₘ Multiset.replicate s' 1 ∧
    fullCycleType y = w₀ ::ₘ 1 ::ₘ (L : Multiset ℕ) ∧
    fullCycleType z = 3 ::ₘ Multiset.replicate ((d - 3) / 2) 2 ∧
    oL y u_w = w₀ ∧ oL x (y u_w) = f₀ ∧
    oL y u_1 = 1 ∧ oL x (y u_1) = f₀ ∧
    x.SameCycle (y u_w) (y u_1)

/-- 5-dart base map for `HasEven2kInv`: `a = (3, 2), B = (2, 1, 2), C = (3, 2)` with three pairwise
    disjoint `y`-cycles (`u_w = 1`, `u_2 = 3`, `u_1 = 2`) all incident to the `3`-face. -/
private lemma base_M5_three :
    ∃ (x y z : Perm (Fin 5)) (u_w u_2 u_1 : Fin 5),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = 3 ::ₘ 2 ::ₘ Multiset.replicate 0 1 ∧
      fullCycleType y = 2 ::ₘ 1 ::ₘ ({2} : Multiset ℕ) ∧
      fullCycleType z = 3 ::ₘ Multiset.replicate 1 2 ∧
      oL y u_w = 2 ∧ oL y u_2 = 2 ∧ oL y u_1 = 1 ∧
      oL x (y u_w) = 3 ∧ oL x (y u_2) = 3 ∧ oL x (y u_1) = 3 ∧
      x.SameCycle (y u_w) (y u_2) ∧ x.SameCycle (y u_w) (y u_1) ∧
      ¬ y.SameCycle u_w u_2 ∧ ¬ y.SameCycle u_w u_1 ∧ ¬ y.SameCycle u_2 u_1 := by
  let Ly : List (List (Fin 5)) := [[0, 1], [3, 4]]
  let Lz : List (List (Fin 5)) := [[0, 2, 3], [1, 4]]
  let Lx : List (List (Fin 5)) := [[0, 4, 2], [1, 3]]
  let fy : Fin 5 → Fin 5 := ![1, 0, 2, 4, 3]
  let fz : Fin 5 → Fin 5 := ![2, 4, 3, 0, 1]
  let fx : Fin 5 → Fin 5 := ![4, 3, 0, 1, 2]
  let paths : Fin 5 → List Bool := fun i => match i with
    | 0 => [] | 1 => [false] | 2 => [true] | 3 => [true, true] | 4 => [true, false]
  let y := formPermProd Ly
  let z := formPermProd Lz
  let x := formPermProd Lx
  have hfy_v : ∀ u, y u = fy u := by decide
  have hfz_v : ∀ u, z u = fz u := by decide
  have hfx_v : ∀ u, x u = fx u := by decide
  rcases mkBaseTrans (by decide : 0 < 5) x y z fy fz fx paths hfy_v hfz_v hfx_v
    (by decide) (by decide) with ⟨hxyz, htr⟩
  have hfx : fullCycleType x = 3 ::ₘ 2 ::ₘ Multiset.replicate 0 1 :=
    (fullCycleType_of_formPermProd x Lx rfl (by decide) (by decide) (by decide)).trans (by decide)
  have hfy : fullCycleType y = 2 ::ₘ 1 ::ₘ ({2} : Multiset ℕ) :=
    (fullCycleType_of_formPermProd y Ly rfl (by decide) (by decide) (by decide)).trans (by decide)
  have hfz : fullCycleType z = 3 ::ₘ Multiset.replicate 1 2 :=
    (fullCycleType_of_formPermProd z Lz rfl (by decide) (by decide) (by decide)).trans (by decide)
  rcases mkBaseOrbit y fy hfy_v 1 2 (by decide) (by decide) (by decide) with ⟨hy1, horb1⟩
  rcases mkBaseOrbit y fy hfy_v 3 2 (by decide) (by decide) (by decide) with ⟨hy3, _⟩
  rcases mkBaseOrbit y fy hfy_v 2 1 (by decide) (by decide) (by decide) with ⟨hy2, _⟩
  rcases mkBaseOrbit x fx hfx_v 0 3 (by decide) (by decide) (by decide) with ⟨hx0, _⟩
  rcases mkBaseOrbit x fx hfx_v 4 3 (by decide) (by decide) (by decide) with ⟨hx4, _⟩
  rcases mkBaseOrbit x fx hfx_v 2 3 (by decide) (by decide) (by decide) with ⟨hx2, _⟩
  have hy1_eq : y 1 = 0 := by rw [hfy_v]; decide
  have hy3_eq : y 3 = 4 := by rw [hfy_v]; decide
  have hy2_eq : y 2 = 2 := by rw [hfy_v]; decide
  have hsc04 : x.SameCycle 0 4 := ⟨1, by rw [zpow_one, hfx_v]; decide⟩
  have hsc02 : x.SameCycle 0 2 := ⟨2, by rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, sq, Perm.mul_apply, hfx_v, hfx_v]; decide⟩
  have hns13 : ¬ y.SameCycle 1 3 := by
    intro h; have hm : (3 : Fin 5) ∈ orbSet y 1 := mem_orbSet.mpr h
    rw [horb1] at hm; rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩
    fin_cases k
    · simp at hk
    · simp only [Function.iterate_one, hfy_v] at hk; exact absurd hk (by decide)
  have hns12 : ¬ y.SameCycle 1 2 := fun h => by have := oL_of_sameCycle h; omega
  have hns32 : ¬ y.SameCycle 3 2 := fun h => by have := oL_of_sameCycle h; omega
  exact ⟨x, y, z, 1, 3, 2, hxyz, htr, hfx, hfy, hfz, hy1, hy3, hy2,
    by rw [hy1_eq]; exact hx0, by rw [hy3_eq]; exact hx4, by rw [hy2_eq]; exact hx2,
    by rw [hy1_eq, hy3_eq]; exact hsc04, by rw [hy1_eq, hy2_eq]; exact hsc02, hns13, hns12, hns32⟩

/-- Add one loop (`lift_opW` + `lift_opA`) at white vertex `u_g` on the `f₀`-face,
    incrementing `w_g ↦ w_g + 2`, `f₀ ↦ f₀ + 1`, `s' ↦ s' + 1`, adding `2` to `C`,
    and preserving two kept darts `u_k1, u_k2` in distinct `y`-cycles on the same large face. -/
private lemma even2k_add_loop {d f₀ s' w_g k : ℕ} {B_rem : Multiset ℕ}
    {x y z : Perm (Fin d)} {u_g u_k1 u_k2 : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = f₀ ::ₘ 2 ::ₘ Multiset.replicate s' 1)
    (hfy : fullCycleType y = w_g ::ₘ B_rem)
    (hfz : fullCycleType z = 3 ::ₘ Multiset.replicate k 2)
    (hyg : oL y u_g = w_g) (hxg : oL x (y u_g) = f₀)
    (hsc1 : x.SameCycle (y u_g) (y u_k1)) (hsc2 : x.SameCycle (y u_g) (y u_k2))
    (hns1 : ¬ y.SameCycle u_g u_k1) (hns2 : ¬ y.SameCycle u_g u_k2) :
    ∃ (x' y' z' : Perm (Fin (d + 2))) (u_g' u_k1' u_k2' : Fin (d + 2)),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' = (f₀ + 1) ::ₘ 2 ::ₘ Multiset.replicate (s' + 1) 1 ∧
      fullCycleType y' = (w_g + 2) ::ₘ B_rem ∧
      fullCycleType z' = 3 ::ₘ Multiset.replicate (k + 1) 2 ∧
      oL y' u_g' = w_g + 2 ∧ oL y' u_k1' = oL y u_k1 ∧ oL y' u_k2' = oL y u_k2 ∧
      oL x' (y' u_g') = f₀ + 1 ∧ oL x' (y' u_k1') = f₀ + 1 ∧ oL x' (y' u_k2') = f₀ + 1 ∧
      x'.SameCycle (y' u_g') (y' u_k1') ∧ x'.SameCycle (y' u_g') (y' u_k2') ∧
      ¬ y'.SameCycle u_g' u_k1' ∧ ¬ y'.SameCycle u_g' u_k2' ∧
      (¬ y.SameCycle u_k1 u_k2 → ¬ y'.SameCycle u_k1' u_k2') := by
  rcases lift_opW hxyz htr u_g with
    ⟨hxyz1, htr1, hfx1_add, hfy1_add, hfz1_add, hy1_0, hz1_0, hy1_sc0, hy1_other, _, _⟩
  set t1 : Perm (Fin (d + 1)) := swap u_g.succ 0
  set ty1 : Perm (Fin (d + 1)) := swap (y u_g).succ 0
  set x1 : Perm (Fin (d + 1)) := ext0 x * ty1
  set y1 : Perm (Fin (d + 1)) := ext0 y * t1
  set z1 : Perm (Fin (d + 1)) := ext0 z
  have hfx1 : fullCycleType x1 = (f₀ + 1) ::ₘ 2 ::ₘ Multiset.replicate s' 1 :=
    multiset_replace_of_add_eq (by rwa [hxg, hfx] at hfx1_add)
  have hfy1 : fullCycleType y1 = (w_g + 1) ::ₘ B_rem :=
    multiset_replace_of_add_eq (by rwa [hyg, hfy] at hfy1_add)
  have hfz1 : fullCycleType z1 = 1 ::ₘ 3 ::ₘ Multiset.replicate k 2 := by
    rw [hfz1_add, hfz]; simp only [← Multiset.singleton_add]; abel
  have hy1_0_val : y1 0 = (y u_g).succ := by
    simp only [y1, t1, Perm.mul_apply, Equiv.swap_apply_right, ext0_succ]
  have hne1 : u_k1 ≠ u_g := fun h => hns1 (h ▸ Perm.SameCycle.rfl)
  have hne2 : u_k2 ≠ u_g := fun h => hns2 (h ▸ Perm.SameCycle.rfl)
  have hy1_k1_val : y1 u_k1.succ = (y u_k1).succ := by
    simp only [y1, t1, Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne hne1) (Fin.succ_ne_zero _), ext0_succ]
  have hy1_k2_val : y1 u_k2.succ = (y u_k2).succ := by
    simp only [y1, t1, Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne hne2) (Fin.succ_ne_zero _), ext0_succ]
  have hx1_g : oL x1 (y u_g).succ = f₀ + 1 := by
    have h := oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y u_g))
    rw [ext0_oL_succ, ext0_oL_zero, hxg] at h; exact h
  have hx1_sc1 : x1.SameCycle (y u_g).succ (y u_k1).succ :=
    (sameCycle_mul_swap (ext0 x) (ext0_not_sameCycle_zero x (y u_g)) (y u_k1).succ).mpr
      (Or.inl ((ext0_sameCycle_succ x (y u_g) (y u_k1)).mpr hsc1))
  have hx1_sc2 : x1.SameCycle (y u_g).succ (y u_k2).succ :=
    (sameCycle_mul_swap (ext0 x) (ext0_not_sameCycle_zero x (y u_g)) (y u_k2).succ).mpr
      (Or.inl ((ext0_sameCycle_succ x (y u_g) (y u_k2)).mpr hsc2))
  have hns1_0 : ¬ y1.SameCycle 0 u_k1.succ := fun h => (hy1_other u_k1 hns1).2 (hy1_sc0.trans h)
  have hns2_0 : ¬ y1.SameCycle 0 u_k2.succ := fun h => (hy1_other u_k2 hns2).2 (hy1_sc0.trans h)
  rcases lift_opA hxyz1 htr1 (0 : Fin (d + 1)) with
    ⟨hxyz2, htr2, hfx2_add, hfy2_add, hfz2_add, hy2_other, hy2_same, _, _⟩
  set t2 : Perm (Fin (d + 2)) := swap (0 : Fin (d + 1)).succ 0
  set x2 : Perm (Fin (d + 2)) := t2 * ext0 x1 * t2
  set y2 : Perm (Fin (d + 2)) := t2 * ext0 y1
  set z2 : Perm (Fin (d + 2)) := ext0 z1 * t2
  have ht2_sq : t2 * t2 = 1 := Equiv.swap_mul_self _ _
  have ht2_fix : ∀ a : Fin d, t2 a.succ.succ = a.succ.succ := fun a =>
    Equiv.swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne (Fin.succ_ne_zero a)) (Fin.succ_ne_zero _)
  have hfx2 : fullCycleType x2 = (f₀ + 1) ::ₘ 2 ::ₘ Multiset.replicate (s' + 1) 1 := by
    rw [hfx2_add, hfx1, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
  have hfy2 : fullCycleType y2 = (w_g + 2) ::ₘ B_rem :=
    multiset_replace_of_add_eq (by rw [hy1_0, hfy1, hyg] at hfy2_add; exact hfy2_add)
  have hfz2 : fullCycleType z2 = 3 ::ₘ Multiset.replicate (k + 1) 2 := by
    have h : fullCycleType z2 = 2 ::ₘ 3 ::ₘ Multiset.replicate k 2 :=
      multiset_replace_of_add_eq (by rw [hz1_0, hfz1] at hfz2_add; exact hfz2_add)
    rw [h, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
  have hy2_0_val : y2 (0 : Fin (d + 1)).succ = (y u_g).succ.succ := by
    simp only [y2, Perm.mul_apply, ext0_succ, hy1_0_val, ht2_fix]
  have hy2_k1_val : y2 u_k1.succ.succ = (y u_k1).succ.succ := by
    simp only [y2, Perm.mul_apply, ext0_succ, hy1_k1_val, ht2_fix]
  have hy2_k2_val : y2 u_k2.succ.succ = (y u_k2).succ.succ := by
    simp only [y2, Perm.mul_apply, ext0_succ, hy1_k2_val, ht2_fix]
  have hx2_g : oL x2 (y2 (0 : Fin (d + 1)).succ) = f₀ + 1 := by
    rw [hy2_0_val, oL_conj_involution (ext0 x1) t2 ht2_sq (ht2_fix (y u_g)), ext0_oL_succ, hx1_g]
  have hx2_sc1 : x2.SameCycle (y2 (0 : Fin (d + 1)).succ) (y2 u_k1.succ.succ) := by
    rw [hy2_0_val, hy2_k1_val,
      sameCycle_conj_involution (ext0 x1) t2 ht2_sq (ht2_fix (y u_g)) (ht2_fix (y u_k1)),
      ext0_sameCycle_succ]
    exact hx1_sc1
  have hx2_sc2 : x2.SameCycle (y2 (0 : Fin (d + 1)).succ) (y2 u_k2.succ.succ) := by
    rw [hy2_0_val, hy2_k2_val,
      sameCycle_conj_involution (ext0 x1) t2 ht2_sq (ht2_fix (y u_g)) (ht2_fix (y u_k2)),
      ext0_sameCycle_succ]
    exact hx1_sc2
  have hx2_k1 : oL x2 (y2 u_k1.succ.succ) = f₀ + 1 := (oL_of_sameCycle hx2_sc1).symm.trans hx2_g
  have hx2_k2 : oL x2 (y2 u_k2.succ.succ) = f₀ + 1 := (oL_of_sameCycle hx2_sc2).symm.trans hx2_g
  refine ⟨x2, y2, z2, (0 : Fin (d + 1)).succ, u_k1.succ.succ, u_k2.succ.succ,
    hxyz2, htr2, hfx2, hfy2, hfz2,
    by have := (hy2_same 0 Perm.SameCycle.rfl).1; omega,
    by rw [(hy2_other u_k1.succ hns1_0).1, (hy1_other u_k1 hns1).1],
    by rw [(hy2_other u_k2.succ hns2_0).1, (hy1_other u_k2 hns2).1],
    hx2_g, hx2_k1, hx2_k2, hx2_sc1, hx2_sc2,
    (hy2_other u_k1.succ hns1_0).2, (hy2_other u_k2.succ hns2_0).2, ?_⟩
  intro hns12 hsc12
  have h12_1 : y1.SameCycle u_k1.succ u_k2.succ :=
    (sameCycle_swap_zero_mul_iff y1 0 u_k1.succ u_k2.succ).mp hsc12
  exact hns12 ((sameCycle_mul_swap_zero_iff y u_g u_k1 u_k2).mp h12_1)

/-- Iterated `m`-loop addition via `even2k_add_loop`. -/
private lemma even2k_add_loops (m : ℕ) :
    ∀ {d f₀ s' w_g k : ℕ} {B_rem : Multiset ℕ}
      {x y z : Perm (Fin d)} {u_g u_k1 u_k2 : Fin d},
      x * y * z = 1 → Transitive x y z →
      fullCycleType x = f₀ ::ₘ 2 ::ₘ Multiset.replicate s' 1 →
      fullCycleType y = w_g ::ₘ B_rem →
      fullCycleType z = 3 ::ₘ Multiset.replicate k 2 →
      oL y u_g = w_g → oL x (y u_g) = f₀ →
      x.SameCycle (y u_g) (y u_k1) → x.SameCycle (y u_g) (y u_k2) →
      ¬ y.SameCycle u_g u_k1 → ¬ y.SameCycle u_g u_k2 →
      ∃ (x' y' z' : Perm (Fin (d + 2 * m))) (u_g' u_k1' u_k2' : Fin (d + 2 * m)),
        x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
        fullCycleType x' = (f₀ + m) ::ₘ 2 ::ₘ Multiset.replicate (s' + m) 1 ∧
        fullCycleType y' = (w_g + 2 * m) ::ₘ B_rem ∧
        fullCycleType z' = 3 ::ₘ Multiset.replicate (k + m) 2 ∧
        oL y' u_g' = w_g + 2 * m ∧ oL y' u_k1' = oL y u_k1 ∧ oL y' u_k2' = oL y u_k2 ∧
        oL x' (y' u_g') = f₀ + m ∧ oL x' (y' u_k1') = f₀ + m ∧ oL x' (y' u_k2') = f₀ + m ∧
        x'.SameCycle (y' u_g') (y' u_k1') ∧ x'.SameCycle (y' u_g') (y' u_k2') ∧
        ¬ y'.SameCycle u_g' u_k1' ∧ ¬ y'.SameCycle u_g' u_k2' ∧
        (¬ y.SameCycle u_k1 u_k2 → ¬ y'.SameCycle u_k1' u_k2') := by
  induction m with
  | zero =>
    intro d f₀ s' w_g k B_rem x y z u_g u_k1 u_k2 hxyz htr hfx hfy hfz
      hyg hxg hsc1 hsc2 hns1 hns2
    exact ⟨x, y, z, u_g, u_k1, u_k2, hxyz, htr, hfx, hfy, hfz,
      hyg, rfl, rfl, hxg, (oL_of_sameCycle hsc1).symm.trans hxg,
      (oL_of_sameCycle hsc2).symm.trans hxg, hsc1, hsc2, hns1, hns2, id⟩
  | succ m ih =>
    intro d f₀ s' w_g k B_rem x y z u_g u_k1 u_k2 hxyz htr hfx hfy hfz
      hyg hxg hsc1 hsc2 hns1 hns2
    rcases ih hxyz htr hfx hfy hfz hyg hxg hsc1 hsc2 hns1 hns2 with
      ⟨x1, y1, z1, ug1, uk1, uk2, hxyz1, htr1, hfx1, hfy1, hfz1,
       hyg1, hyk1, hyk2, hxg1, _, _, hsc1_1, hsc2_1, hns1_1, hns2_1, hns12_1⟩
    rcases even2k_add_loop hxyz1 htr1 hfx1 hfy1 hfz1 hyg1 hxg1
      hsc1_1 hsc2_1 hns1_1 hns2_1 with
      ⟨x2, y2, z2, ug2, uk1_2, uk2_2, hxyz2, htr2, hfx2, hfy2, hfz2,
       hyg2, hyk1_2, hyk2_2, hxg2, hxk1_2, hxk2_2, hsc1_2, hsc2_2, hns1_2, hns2_2, hns12_2⟩
    refine ⟨x2, y2, z2, ug2, uk1_2, uk2_2, hxyz2, htr2, ?_, ?_, ?_,
      ?_, hyk1_2.trans hyk1, hyk2_2.trans hyk2, ?_, ?_, ?_, hsc1_2, hsc2_2,
      hns1_2, hns2_2, fun h => hns12_2 (hns12_1 h)⟩
    · simpa [Nat.add_assoc] using hfx2
    · simpa [Nat.mul_succ, Nat.add_assoc] using hfy2
    · simpa [Nat.add_assoc] using hfz2
    · omega
    · simpa [Nat.add_assoc] using hxg2
    · simpa [Nat.add_assoc] using hxk1_2
    · simpa [Nat.add_assoc] using hxk2_2

/-- Extend `HasEven2kInv` by one new even part `2 + 2 * m` (`lift_opW` on `u_1`, `lift_opB` on `0`,
    then `even2k_add_loops m` on the new `2`-vertex). -/
private lemma even2k_add_elem {d f₀ s' w₀ : ℕ} {L : List ℕ} (hw2 : 2 ≤ w₀) (hd3 : 3 ≤ d)
    (hd_odd : d % 2 = 1) (h : HasEven2kInv d f₀ s' w₀ L) (m : ℕ) :
    HasEven2kInv (d + 2 + 2 * m) (f₀ + 2 + m) (s' + m) w₀ ((2 + 2 * m) :: L) := by
  rcases h with ⟨x, y, z, uw, u1, hxyz, htr, hfx, hfy, hfz, hyw, hxw, hy1, hx1, hscw1⟩
  have hns_1w : ¬ y.SameCycle u1 uw := fun h => by have := oL_of_sameCycle h; omega
  have hne_w1 : uw ≠ u1 := fun h => hns_1w (h ▸ Perm.SameCycle.rfl)
  rcases lift_opW hxyz htr u1 with
    ⟨hxyz1, htr1, hfx1_add, hfy1_add, hfz1_add, hy1_0, hz1_0, hy1_sc0, hy1_other, _, _⟩
  set t1 : Perm (Fin (d + 1)) := swap u1.succ 0
  set ty1 : Perm (Fin (d + 1)) := swap (y u1).succ 0
  set x1 : Perm (Fin (d + 1)) := ext0 x * ty1
  set y1 : Perm (Fin (d + 1)) := ext0 y * t1
  set z1 : Perm (Fin (d + 1)) := ext0 z
  have hfx1 : fullCycleType x1 = (f₀ + 1) ::ₘ 2 ::ₘ Multiset.replicate s' 1 :=
    multiset_replace_of_add_eq (by rwa [hx1, hfx] at hfx1_add)
  have hfy1 : fullCycleType y1 = 2 ::ₘ w₀ ::ₘ (L : Multiset ℕ) := by
    have hfy' : fullCycleType y = 1 ::ₘ w₀ ::ₘ (L : Multiset ℕ) := by
      rw [hfy, Multiset.cons_swap]
    exact multiset_replace_of_add_eq (by rwa [hy1, hfy'] at hfy1_add)
  have hfz1 : fullCycleType z1 = 1 ::ₘ 3 ::ₘ Multiset.replicate ((d - 3) / 2) 2 := by
    rw [hfz1_add, hfz]; simp only [← Multiset.singleton_add]; abel
  have hy1_0_val : y1 0 = (y u1).succ := by
    simp only [y1, t1, Perm.mul_apply, Equiv.swap_apply_right, ext0_succ]
  have hy1_w_val : y1 uw.succ = (y uw).succ := by
    simp only [y1, t1, Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne hne_w1) (Fin.succ_ne_zero _), ext0_succ]
  have hx1_0 : oL x1 (y1 0) = f₀ + 1 := by
    rw [hy1_0_val]
    have h := oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y u1))
    rw [ext0_oL_succ, ext0_oL_zero, hx1] at h; exact h
  have hx1_scw : x1.SameCycle (y1 0) (y1 uw.succ) := by
    rw [hy1_0_val, hy1_w_val]
    exact (sameCycle_mul_swap (ext0 x) (ext0_not_sameCycle_zero x (y u1)) (y uw).succ).mpr
      (Or.inl ((ext0_sameCycle_succ x (y u1) (y uw)).mpr hscw1.symm))
  have hns_0w : ¬ y1.SameCycle 0 uw.succ := fun h => (hy1_other uw hns_1w).2 (hy1_sc0.trans h)
  rcases lift_opB hxyz1 htr1 (0 : Fin (d + 1)) with
    ⟨hxyz2, htr2, hfx2_add, hfy2_add, hfz2_add, hy2_0, hz2_0, _, _, _, hy2_succ⟩
  set t2 : Perm (Fin (d + 2)) := swap (0 : Fin (d + 1)).succ 0
  set ty2 : Perm (Fin (d + 2)) := swap (y1 0).succ 0
  set x2 : Perm (Fin (d + 2)) := ext0 x1 * ty2
  set y2 : Perm (Fin (d + 2)) := ext0 y1
  set z2 : Perm (Fin (d + 2)) := t2 * ext0 z1
  have hfx2 : fullCycleType x2 = (f₀ + 2) ::ₘ 2 ::ₘ Multiset.replicate s' 1 :=
    multiset_replace_of_add_eq (by rwa [hx1_0, hfx1] at hfx2_add)
  have hfy2 : fullCycleType y2 = 2 ::ₘ (w₀ ::ₘ 1 ::ₘ (L : Multiset ℕ)) := by
    rw [hfy2_add, hfy1]; simp only [← Multiset.singleton_add]; abel
  have hfz2 : fullCycleType z2 = 3 ::ₘ Multiset.replicate ((d - 3) / 2 + 1) 2 := by
    have h : fullCycleType z2 = 2 ::ₘ 3 ::ₘ Multiset.replicate ((d - 3) / 2) 2 :=
      multiset_replace_of_add_eq (by rw [hz1_0, hfz1] at hfz2_add; exact hfz2_add)
    rw [h, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
  have hy2_new_val : y2 (0 : Fin (d + 1)).succ = (y1 0).succ := ext0_succ y1 0
  have hy2_w_val : y2 uw.succ.succ = (y1 uw.succ).succ := ext0_succ y1 uw.succ
  have hy2_0_val : y2 0 = 0 := ext0_zero y1
  have hx2_new : oL x2 (y2 (0 : Fin (d + 1)).succ) = f₀ + 2 := by
    rw [hy2_new_val]
    have h := oL_mul_swap_left (ext0 x1) (ext0_not_sameCycle_zero x1 (y1 0))
    rw [ext0_oL_succ, ext0_oL_zero, hx1_0] at h; exact h
  have hx2_sc_new_0 : x2.SameCycle (y2 (0 : Fin (d + 1)).succ) (y2 0) := by
    rw [hy2_new_val, hy2_0_val]
    exact (sameCycle_mul_swap (ext0 x1) (ext0_not_sameCycle_zero x1 (y1 0)) 0).mpr
      (Or.inr Perm.SameCycle.rfl)
  have hx2_sc_new_w : x2.SameCycle (y2 (0 : Fin (d + 1)).succ) (y2 uw.succ.succ) := by
    rw [hy2_new_val, hy2_w_val]
    exact (sameCycle_mul_swap (ext0 x1) (ext0_not_sameCycle_zero x1 (y1 0)) (y1 uw.succ).succ).mpr
      (Or.inl ((ext0_sameCycle_succ x1 (y1 0) (y1 uw.succ)).mpr hx1_scw))
  have hns_new_w : ¬ y2.SameCycle (0 : Fin (d + 1)).succ uw.succ.succ := by
    rw [(hy2_succ 0).2 uw.succ]; exact hns_0w
  have hns_new_0 : ¬ y2.SameCycle (0 : Fin (d + 1)).succ 0 := ext0_not_sameCycle_zero y1 0
  rcases even2k_add_loops m hxyz2 htr2 hfx2 hfy2 hfz2
    (by rw [(hy2_succ 0).1, hy1_0, hy1]) hx2_new
    hx2_sc_new_w hx2_sc_new_0 hns_new_w hns_new_0 with
    ⟨x3, y3, z3, un3, uw3, u1_3, hxyz3, htr3, hfx3, hfy3, hfz3,
     _, hyw3, hy1_3, _, hxw3, hx1_3, hsc_nw, hsc_n1, _, _, _⟩
  refine ⟨x3, y3, z3, uw3, u1_3, hxyz3, htr3, hfx3, ?_, ?_,
    by rw [hyw3, (hy2_succ uw.succ).1, (hy1_other uw hns_1w).1, hyw],
    hxw3, by rw [hy1_3, hy2_0], hx1_3, hsc_nw.symm.trans hsc_n1⟩
  · rw [hfy3]; change (2 + 2 * m) ::ₘ w₀ ::ₘ 1 ::ₘ (L : Multiset ℕ) = w₀ ::ₘ 1 ::ₘ (2 + 2 * m) ::ₘ (L : Multiset ℕ)
    simp only [← Multiset.singleton_add]; abel
  · rw [hfz3]; congr 2; omega

/-- Build `HasFaceAtGen` when `w₀ ::ₘ Sb2` is all even (`Sb2 ≠ 0`, all `≥ 2`) and `C = 3 ::ₘ replicate k 2`. -/
private lemma hasFaceAtGen_even_2k {d₀ f₀ s2 w₀ k : ℕ} {Sb2 : Multiset ℕ}
    (hSb2_ne : Sb2 ≠ 0) (hw0_ge2 : 2 ≤ w₀) (hw0_ev : Even w₀)
    (hSb2_ge2 : ∀ x ∈ Sb2, 2 ≤ x) (hSb2_ev : ∀ x ∈ Sb2, Even x)
    (hf0_eq : Sb2.card + k + 1 = f₀) (hd0 : d₀ = f₀ + s2) (hs2 : 1 ≤ s2)
    (hB_sum : w₀ + Sb2.sum = d₀) (hC_sum : 2 + 2 * k = d₀) :
    HasFaceAtGen (d₀ + 1) f₀ w₀
      (f₀ ::ₘ 2 ::ₘ Multiset.replicate (s2 - 1) 1)
      (w₀ ::ₘ 1 ::ₘ Sb2) (3 ::ₘ Multiset.replicate k 2) := by
  obtain ⟨L, hL_eq⟩ : ∃ L : List ℕ, (L : Multiset ℕ) = Sb2 := Quotient.exists_rep Sb2
  rcases L with _ | ⟨x1, Lr⟩
  · exact absurd hL_eq.symm hSb2_ne
  have hx1_mem : x1 ∈ Sb2 := hL_eq ▸ Multiset.mem_coe.mpr List.mem_cons_self
  have hx1_ge2 : 2 ≤ x1 := hSb2_ge2 x1 hx1_mem
  have hx1_ev : Even x1 := hSb2_ev x1 hx1_mem
  obtain ⟨a, ha⟩ : ∃ a, w₀ = 2 + 2 * a := by rcases hw0_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
  obtain ⟨b1, hb1⟩ : ∃ b1, x1 = 2 + 2 * b1 := by rcases hx1_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
  have hbase : HasEven2kInv (5 + 2 * a + 2 * b1) (3 + a + b1) (a + b1) w₀ [x1] := by
    rcases base_M5_three with ⟨x0, y0, z0, uw0, u2_0, u1_0, hxyz0, htr0, hfx0, hfy0, hfz0,
      hyw0, hy2_0, hy1_0, hxw0, _, _, hsc_w2, hsc_w1, hns_w2, hns_w1, hns_21⟩
    rcases even2k_add_loops a hxyz0 htr0 hfx0 hfy0 hfz0 hyw0 hxw0
      hsc_w2 hsc_w1 hns_w2 hns_w1 with
      ⟨x1', y1', z1', uw1, u2_1, u1_1, hxyz1, htr1, hfx1, hfy1, hfz1,
       hyw1, hy2_1, hy1_1, _, hx2_1, _, hsc_w2_1, hsc_w1_1, hns_w2_1, hns_w1_1, hns_21_1⟩
    have hfy1' : fullCycleType y1' = 2 ::ₘ ((2 + 2 * a) ::ₘ ({1} : Multiset ℕ)) := by
      rw [hfy1]; simp only [← Multiset.singleton_add]; abel
    rcases even2k_add_loops b1 hxyz1 htr1 hfx1 hfy1' hfz1
      (by rw [hy2_1, hy2_0]) hx2_1
      hsc_w2_1.symm (hsc_w2_1.symm.trans hsc_w1_1)
      (fun h => hns_w2_1 h.symm) (hns_21_1 hns_21) with
      ⟨x2', y2', z2', u2_2, uw2, u1_2, hxyz2, htr2, hfx2, hfy2, hfz2,
       _, hyw2, hy1_2, _, hxw2, hx1_2, hsc_2w, hsc_21, _, _, _⟩
    refine ⟨x2', y2', z2', uw2, u1_2, hxyz2, htr2, ?_, ?_, ?_,
      by rw [hyw2, hyw1, ha], hxw2, by rw [hy1_2, hy1_1, hy1_0], hx1_2, hsc_2w.symm.trans hsc_21⟩
    · simpa [Nat.zero_add] using hfx2
    · rw [hfy2, ha, hb1]; change (2 + 2 * b1) ::ₘ (2 + 2 * a) ::ₘ ({1} : Multiset ℕ) =
        (2 + 2 * a) ::ₘ 1 ::ₘ ({2 + 2 * b1} : Multiset ℕ)
      simp only [← Multiset.singleton_add]; abel
    · rw [hfz2]; congr 2; omega
  have hbuild : ∀ (Lt : List ℕ), (∀ x ∈ Lt, 2 ≤ x ∧ Even x) →
      ∃ d' f' s', d' = 1 + w₀ + (Lt ++ [x1]).sum ∧
        f' = (Lt ++ [x1]).length + (w₀ + (Lt ++ [x1]).sum - 2) / 2 + 1 ∧
        s' = (w₀ + (Lt ++ [x1]).sum - 2) / 2 - (Lt ++ [x1]).length ∧
        HasEven2kInv d' f' s' w₀ (Lt ++ [x1]) := by
    intro Lt
    induction Lt with
    | nil =>
      intro _
      refine ⟨5 + 2 * a + 2 * b1, 3 + a + b1, a + b1, ?_, ?_, ?_, hbase⟩ <;> (simp [ha, hb1]; omega)
    | cons xh tl ih =>
      intro hall
      rcases ih (fun z hz => hall z (List.mem_cons_of_mem _ hz)) with ⟨d', f', s', hd', hf', hs', hinv⟩
      rcases hall xh List.mem_cons_self with ⟨hxh2, hxh_ev⟩
      obtain ⟨m, hm⟩ : ∃ m, xh = 2 + 2 * m := by rcases hxh_ev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
      have hd_odd : d' % 2 = 1 := by
        have htl_ev : Even (tl ++ [x1]).sum := by
          have : ∀ L0 : List ℕ, (∀ z ∈ L0, Even z) → Even L0.sum := fun L0 => by
            induction L0 with
            | nil => intro _; exact ⟨0, rfl⟩
            | cons u us ihu =>
              intro hu; simp only [List.sum_cons]
              exact Even.add (hu u List.mem_cons_self) (ihu (fun z hz => hu z (List.mem_cons_of_mem _ hz)))
          refine this (tl ++ [x1]) fun z hz => ?_
          rcases List.mem_append.mp hz with h1 | h2
          · exact (hall z (List.mem_cons_of_mem _ h1)).2
          · simp at h2; subst h2; exact hx1_ev
        rcases hw0_ev with ⟨rw0, hrw0⟩; rcases htl_ev with ⟨rtl, hrtl⟩; omega
      have hsum_ge : 2 * (tl ++ [x1]).length ≤ (tl ++ [x1]).sum := by
        have h1 := list_length_mul_le_sum (a := 2) (L := tl ++ [x1]) fun z hz => by
          rcases List.mem_append.mp hz with h1 | h2
          · exact (hall z (List.mem_cons_of_mem _ h1)).1
          · simp at h2; subst h2; exact hx1_ge2
        omega
      have hnext := even2k_add_elem hw0_ge2 (by omega) hd_odd hinv m
      rw [← hm] at hnext
      refine ⟨d' + 2 + 2 * m, f' + 2 + m, s' + m, ?_, ?_, ?_, hnext⟩ <;>
        (simp only [List.cons_append, List.sum_cons, List.length_cons] at *; omega)
  rcases hbuild Lr (fun z hz =>
    let hzm : z ∈ Sb2 := hL_eq ▸ Multiset.mem_coe.mpr (List.mem_cons_of_mem _ hz)
    ⟨hSb2_ge2 z hzm, hSb2_ev z hzm⟩) with ⟨d', f', s', hd', hf', hs', hinv⟩
  have hperm : ((Lr ++ [x1] : List ℕ) : Multiset ℕ) = Sb2 := by
    rw [← hL_eq]; exact Multiset.coe_eq_coe.mpr (List.perm_append_singleton x1 Lr)
  have hsum_eq : (Lr ++ [x1]).sum = Sb2.sum := by
    have := congrArg Multiset.sum hperm; simpa using this
  have hlen_eq : (Lr ++ [x1]).length = Sb2.card := by
    have := congrArg Multiset.card hperm; simpa using this
  have hd_eq : d' = d₀ + 1 := by omega
  have hf_eq : f' = f₀ := by omega
  have hs_eq : s' = s2 - 1 := by omega
  have hk_eq : (d' - 3) / 2 = k := by omega
  rcases hinv with ⟨x, y, z, uw, _, hxyz, htr, hfx, hfy, hfz, hyw, hxw, _, _, _⟩
  refine hasFaceAtGen_cast hd_eq ⟨x, y, z, uw, hxyz, htr, ?_, ?_, ?_, hyw, ?_⟩
  · rwa [hf_eq, hs_eq] at hfx
  · rwa [hperm] at hfy
  · rwa [hk_eq] at hfz
  · rwa [hf_eq] at hxw

/-- Star case (`Sb2 = 0`) of `hasFaceAtGen_placeB_gen_T2`: lifts a digon on `2 ∈ C` via `lift_opB`. -/
private lemma hasFaceAtGen_placeB_gen_T2_star {d₀ f₀ s2 w₀ : ℕ} {Sc2 : Multiset ℕ}
    (hf0 : 3 ≤ f₀) (hs2 : 1 ≤ s2)
    (hSc2_ge2 : ∀ y ∈ Sc2, 2 ≤ y)
    (hf0_eq : Sc2.card + 1 = f₀) (hd0 : d₀ = f₀ + s2)
    (hw0_eq : w₀ = d₀) (hC_sum : 2 + Sc2.sum = d₀) :
    HasFaceAtGen (d₀ + 1) f₀ w₀
      (f₀ ::ₘ 2 ::ₘ Multiset.replicate (s2 - 1) 1)
      (w₀ ::ₘ ({1} : Multiset ℕ)) (3 ::ₘ Sc2) := by
  have hSc2_sum_ge : 2 * Sc2.card ≤ Sc2.sum := by
    have := multiset_sum_ge_mul_card hSc2_ge2; omega
  have hg_le2 : ((2 ::ₘ Sc2) + ({w₀} : Multiset ℕ)).gcd ≤ 2 :=
    Nat.le_of_dvd (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 2 _))))
  have hdig : HasMultiTreeDigonAt d₀ (2 ::ₘ Sc2) ({w₀} : Multiset ℕ) 2 :=
    universal_multiTree_digonAt (f₀ + 1) (by simp; omega) (by simp) le_rfl
      (fun y hy => by have := hSc2_ge2 y hy; omega)
      (fun x hx => by simp at hx; omega)
      hC_sum (by simp [hw0_eq]) (by omega)
      (by
        have hmul : ((2 ::ₘ Sc2) + ({w₀} : Multiset ℕ)).gcd * f₀ ≤ 2 * f₀ :=
          Nat.mul_le_mul_right f₀ hg_le2
        simpa [Nat.add_sub_cancel] using le_trans hmul (by omega))
      (Or.inr (Or.inl ⟨w₀, Multiset.mem_singleton_self w₀, by omega⟩))
  rcases hdig with ⟨x, y, z, _, u, hxyz, htr, _, hfx, hfy, hfz, hyu, hxu, _, _⟩
  have hf_card : (2 ::ₘ Sc2).card + ({w₀} : Multiset ℕ).card - 1 = f₀ := by simp; omega
  rw [hf_card, show d₀ - f₀ = s2 by omega] at hfx
  have hxyz_s : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    have h1 : y * z = x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
    rw [mul_assoc, ← mul_inv_rev, h1, inv_inv, inv_mul_cancel]
  have htr_s : Transitive x⁻¹ z⁻¹ y⁻¹ := perm_swap_tr htr
  have hfx_s : fullCycleType x⁻¹ = f₀ ::ₘ Multiset.replicate s2 1 := (fullCycleType_inv x).trans hfx
  have hfy_s : fullCycleType z⁻¹ = {w₀} := (fullCycleType_inv z).trans hfz
  have hfz_s : fullCycleType y⁻¹ = 2 ::ₘ Sc2 := (fullCycleType_inv y).trans hfy
  have hzu_eq : z⁻¹ u = y u := by
    have hxy_fix : x (y u) = y u := (oL_eq_one_iff x (y u)).mp hxu
    have hz_yu : z (y u) = u := by
      have h1 := congrArg (fun p : Perm (Fin d₀) => p (y u)) hxyz
      simp only [Perm.mul_apply, Perm.one_apply] at h1
      have h3 : y (z (y u)) = y u := by
        have hx1 : x⁻¹ (y u) = y u := Perm.inv_eq_iff_eq.mpr hxy_fix.symm
        calc y (z (y u)) = x⁻¹ (x (y (z (y u)))) := by simp
          _ = x⁻¹ (y u) := by rw [h1]
          _ = y u := hx1
      exact y.injective h3
    exact Perm.inv_eq_iff_eq.mpr hz_yu.symm
  have hxu_s : oL x⁻¹ (z⁻¹ u) = 1 := by rw [hzu_eq, oL_inv, hxu]
  have hyu_s : oL y⁻¹ u = 2 := (oL_inv y u).trans hyu
  rcases lift_opB hxyz_s htr_s u with
    ⟨hxyz', htr', hfx'_add, hfy'_add, hfz'_add, _, _, _, _, _, hy'_succ⟩
  set x' : Perm (Fin (d₀ + 1)) := ext0 x⁻¹ * swap (z⁻¹ u).succ 0
  set y' : Perm (Fin (d₀ + 1)) := ext0 z⁻¹
  set z' : Perm (Fin (d₀ + 1)) := swap u.succ 0 * ext0 y⁻¹
  have hfx' : fullCycleType x' = f₀ ::ₘ 2 ::ₘ Multiset.replicate (s2 - 1) 1 := by
    have hfx_sp : fullCycleType x⁻¹ = 1 ::ₘ f₀ ::ₘ Multiset.replicate (s2 - 1) 1 := by
      rw [hfx_s, show s2 = (s2 - 1) + 1 by omega, Multiset.replicate_succ]
      simp only [← Multiset.singleton_add]; abel
    have h : fullCycleType x' = 2 ::ₘ f₀ ::ₘ Multiset.replicate (s2 - 1) 1 :=
      multiset_replace_of_add_eq (by rw [hxu_s, hfx_sp] at hfx'_add; exact hfx'_add)
    rw [h, Multiset.cons_swap]
  have hfy' : fullCycleType y' = w₀ ::ₘ ({1} : Multiset ℕ) := by
    rw [hfy'_add, hfy_s, Multiset.singleton_add]
  have hfz' : fullCycleType z' = 3 ::ₘ Sc2 :=
    multiset_replace_of_add_eq (by rw [hyu_s, hfz_s] at hfz'_add; exact hfz'_add)
  obtain ⟨v, hv⟩ := exists_mem_oL_of_mem_fullCycleType (p := x')
    (by rw [hfx']; exact Multiset.mem_cons_self f₀ _)
  have hx'_0 : oL x' 0 = 2 := by
    have hsc := (sameCycle_mul_swap (ext0 x⁻¹) (ext0_not_sameCycle_zero x⁻¹ (z⁻¹ u)) 0).mpr
      (Or.inr Perm.SameCycle.rfl)
    have h := oL_mul_swap_left (ext0 x⁻¹) (ext0_not_sameCycle_zero x⁻¹ (z⁻¹ u))
    rw [ext0_oL_succ, ext0_oL_zero, hxu_s] at h
    exact (oL_of_sameCycle hsc).symm.trans h
  have hv_ne0 : v ≠ 0 := fun h0 => by rw [h0, hx'_0] at hv; omega
  obtain ⟨i, rfl⟩ : ∃ i : Fin d₀, v = i.succ :=
    Fin.cases (motive := fun x => x ≠ 0 → ∃ i : Fin d₀, x = i.succ)
      (fun h => absurd rfl h) (fun j _ => ⟨j, rfl⟩) v hv_ne0
  refine ⟨x', y', z', (z i).succ, hxyz', htr', hfx', hfy', hfz', ?_, ?_⟩
  · rw [(hy'_succ (z i)).1, hw0_eq]
    exact oL_eq_of_fullCycleType_singleton (hw0_eq ▸ hfy_s) (z i)
  · have hy'_zi : y' (z i).succ = i.succ := by
      calc y' (z i).succ = (z⁻¹ (z i)).succ := ext0_succ z⁻¹ (z i)
        _ = ((z⁻¹ * z) i).succ := rfl
        _ = i.succ := by rw [inv_mul_cancel]; rfl
    rwa [hy'_zi]

/-- Universal zero-GCD `HasFaceAtGen` builder for `T₂` before attaching the black `1`-leaf. -/
private lemma hasFaceAtGen_placeB_gen_T2 {d₀ f₀ s2 w₀ : ℕ} {Sb2 Sc2 : Multiset ℕ}
    (hf0 : 3 ≤ f₀) (hs2 : 1 ≤ s2) (hw0 : 1 ≤ w₀)
    (hSb2_pos : ∀ x ∈ Sb2, 0 < x) (hSc2_ge2 : ∀ y ∈ Sc2, 2 ≤ y)
    (hf0_eq : Sb2.card + Sc2.card + 1 = f₀) (hd0 : d₀ = f₀ + s2)
    (hB_sum : w₀ + Sb2.sum = d₀) (hC_sum : 2 + Sc2.sum = d₀) :
    HasFaceAtGen (d₀ + 1) f₀ w₀
      (f₀ ::ₘ 2 ::ₘ Multiset.replicate (s2 - 1) 1)
      (w₀ ::ₘ 1 ::ₘ Sb2) (3 ::ₘ Sc2) := by
  by_cases hSb2_0 : Sb2 = 0
  · subst hSb2_0
    simp only [Multiset.card_zero, Multiset.sum_zero, zero_add, add_zero] at hf0_eq hB_sum
    exact hasFaceAtGen_placeB_gen_T2_star hf0 hs2 hSc2_ge2 hf0_eq hd0 hB_sum hC_sum
  have hle2_sum : ∀ m : Multiset ℕ, (∀ x ∈ m, x ≤ 2) → m.sum ≤ 2 * m.card := fun m => by
    induction m using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro h; simp only [Multiset.sum_cons, Multiset.card_cons]
      have := h a (Multiset.mem_cons_self a s)
      have := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)); omega
  by_cases h1B : 1 ∈ w₀ ::ₘ Sb2
  · by_cases hcond : (∃ x ∈ w₀ ::ₘ Sb2, 3 ≤ x) ∨ 3 ∈ Sc2
    · have h := multiTree_lift_p2_at_w (d₁ := d₀) (w₁ := w₀) (y₀ := 2) (B₁' := Sb2) (C₁' := Sc2)
        hw0 le_rfl hSb2_0 hSb2_pos hSc2_ge2 hB_sum hC_sum (by omega) h1B
        (hcond.elim (fun h1 => Or.inr (Or.inl h1)) (fun h3 => Or.inr (Or.inr ⟨rfl, h3⟩)))
      rwa [hf0_eq, show d₀ - f₀ - 1 = s2 - 1 by omega] at h
    · push Not at hcond
      rcases hcond with ⟨hB_le2, h3nSc2⟩
      have hex4 : ∃ y₀ ∈ Sc2, 4 ≤ y₀ := by
        by_contra hno4; push Not at hno4
        have hSc2_all2 : ∀ y ∈ Sc2, y = 2 := fun y hy => by
          have := hSc2_ge2 y hy; have := hno4 y hy
          have hne3 : y ≠ 3 := fun h => h3nSc2 (h ▸ hy); omega
        have hSc2_s : Sc2.sum = 2 * Sc2.card := by
          have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr hSc2_all2)
          simp at this; omega
        have h1e := Multiset.cons_erase h1B
        have hsm := hle2_sum ((w₀ ::ₘ Sb2).erase 1)
          (fun x hx => Nat.lt_succ_iff.mp (hB_le2 x (Multiset.mem_of_mem_erase hx)))
        have hs := congrArg Multiset.sum h1e
        have hc := congrArg Multiset.card h1e
        simp at hs hc; omega
      rcases hex4 with ⟨y₀, hy₀_mem, hy₀_4⟩
      set Sc2' := Sc2.erase y₀
      have hSc2_eq : Sc2 = y₀ ::ₘ Sc2' := (Multiset.cons_erase hy₀_mem).symm
      have hSc2'_card : Sc2'.card + 1 = Sc2.card := by
        have := congrArg Multiset.card hSc2_eq; simp at this; omega
      have hSc2'_sum : y₀ + Sc2'.sum = Sc2.sum := by
        have := congrArg Multiset.sum hSc2_eq; simp at this; omega
      have h := multiTree_lift_p2_at_w (d₁ := d₀) (w₁ := w₀) (y₀ := y₀ - 1) (B₁' := Sb2) (C₁' := 3 ::ₘ Sc2')
        hw0 (by omega) hSb2_0 hSb2_pos
        (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun h => hSc2_ge2 y (Multiset.mem_of_mem_erase h)))
        hB_sum (by simp; omega) (by simp; omega) h1B (Or.inl (by omega))
      have hf_eq' : Sb2.card + (3 ::ₘ Sc2').card + 1 = f₀ := by simp; omega
      rw [hf_eq', show d₀ - f₀ - 1 = s2 - 1 by omega, show y₀ - 1 + 1 = y₀ by omega,
        Multiset.cons_swap y₀ 3 Sc2', ← hSc2_eq] at h
      exact h
  · have hw0_ge2 : 2 ≤ w₀ := by
      have hne1 : w₀ ≠ 1 := fun h => h1B (h ▸ Multiset.mem_cons_self w₀ Sb2); omega
    have hSb2_ge2 : ∀ x ∈ Sb2, 2 ≤ x := fun x hx => by
      have hp := hSb2_pos x hx
      have hne1 : x ≠ 1 := fun h => h1B (Multiset.mem_cons_of_mem (h ▸ hx)); omega
    by_cases h3a : (∃ x ∈ w₀ ::ₘ Sb2, 3 ≤ x) ∧ ((2 ::ₘ Sc2) + (w₀ ::ₘ Sb2)).gcd * f₀ ≤ d₀
    · have hdig : HasMultiTreeDigonAt d₀ (2 ::ₘ Sc2) (w₀ ::ₘ Sb2) 2 :=
        universal_multiTree_digonAt (f₀ + 1) (by simp; omega) (by simp) le_rfl
          (fun y hy => by have := hSc2_ge2 y hy; omega)
          (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (hSb2_pos x))
          hC_sum (by simp [hB_sum]) (by omega)
          (by simpa [Nat.add_sub_cancel] using h3a.2) (Or.inr (Or.inl h3a.1))
      exact lift_digon_p2_at_w (by simp; omega) (by omega) (by omega) hs2 hSb2_0 hdig
    · by_cases hex4 : ∃ y₀ ∈ Sc2, 4 ≤ y₀
      · rcases hex4 with ⟨y₀, hy₀_mem, hy₀_4⟩
        set Sc2' := Sc2.erase y₀
        have hSc2_eq : Sc2 = y₀ ::ₘ Sc2' := (Multiset.cons_erase hy₀_mem).symm
        have hSc2'_card : Sc2'.card + 1 = Sc2.card := by
          have := congrArg Multiset.card hSc2_eq; simp at this; omega
        have hSc2'_sum : y₀ + Sc2'.sum = Sc2.sum := by
          have := congrArg Multiset.sum hSc2_eq; simp at this; omega
        set g' := (((y₀ - 1) ::ₘ 3 ::ₘ Sc2') + (w₀ ::ₘ Sb2)).gcd
        have hg'_dvd3 : g' ∣ 3 := Multiset.gcd_dvd
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self 3 _))))
        have hg'_le : g' * f₀ ≤ d₀ := by
          have hg'_pos : 0 < g' := Nat.pos_of_dvd_of_pos hg'_dvd3 (by omega)
          have hg'_le3 : g' ≤ 3 := Nat.le_of_dvd (by omega) hg'_dvd3
          by_cases hg1 : g' = 1
          · rw [hg1, one_mul]; omega
          have hg3 : g' = 3 := by
            by_contra hne3; have hg2 : g' = 2 := by omega
            rw [hg2] at hg'_dvd3; omega
          have h3_dvd_w0 : 3 ∣ w₀ := hg3 ▸ Multiset.gcd_dvd
            (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self w₀ _)))
          have hw0_ge3 : 3 ≤ w₀ := Nat.le_of_dvd (by omega) h3_dvd_w0
          have hg_gt : d₀ < ((2 ::ₘ Sc2) + (w₀ ::ₘ Sb2)).gcd * f₀ := by
            by_contra hle; exact h3a ⟨⟨w₀, Multiset.mem_cons_self _ _, hw0_ge3⟩, by omega⟩
          have hg2_dvd : ((2 ::ₘ Sc2) + (w₀ ::ₘ Sb2)).gcd ∣ 2 := Multiset.gcd_dvd
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 2 _)))
          have hg2_eq : ((2 ::ₘ Sc2) + (w₀ ::ₘ Sb2)).gcd = 2 := by
            have hle2 := Nat.le_of_dvd (by omega) hg2_dvd
            have hpos := Nat.pos_of_dvd_of_pos hg2_dvd (by omega)
            by_contra hne2; have h1 : ((2 ::ₘ Sc2) + (w₀ ::ₘ Sb2)).gcd = 1 := by omega
            rw [h1, one_mul] at hg_gt; omega
          have h6_B : ∀ x ∈ w₀ ::ₘ Sb2, 6 ≤ x := fun x hx => by
            have h2 : 2 ∣ x := by rw [← hg2_eq]; exact Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx))
            have h3 : 3 ∣ x := by rw [← hg3]; exact Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx))
            have hpos : 0 < x := (Multiset.mem_cons.mp hx).elim (fun h => by omega) (hSb2_pos x)
            rcases h2 with ⟨a, rfl⟩; rcases h3 with ⟨b, hb⟩; omega
          have h6_C : ∀ y ∈ Sc2', 6 ≤ y := fun y hy => by
            have h2 : 2 ∣ y := by
              rw [← hg2_eq]
              exact Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_of_mem_erase hy))))
            have h3 : 3 ∣ y := by
              rw [← hg3]
              exact Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy))))
            have hpos : 0 < y := by have := hSc2_ge2 y (Multiset.mem_of_mem_erase hy); omega
            rcases h2 with ⟨a, rfl⟩; rcases h3 with ⟨b, hb⟩; omega
          have hsB := multiset_sum_ge_mul_card h6_B
          have hsC := multiset_sum_ge_mul_card h6_C
          simp at hsB; rw [hg3]; omega
        have hdig : HasMultiTreeDigonAt d₀ ((y₀ - 1) ::ₘ 3 ::ₘ Sc2') (w₀ ::ₘ Sb2) (y₀ - 1) :=
          universal_multiTree_digonAt (f₀ + 1) (by simp; omega) (by simp) (by omega)
            (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega)
              (fun h => by have := hSc2_ge2 y (Multiset.mem_of_mem_erase h); omega))
            (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (hSb2_pos x))
            (by simp; omega) (by simp [hB_sum]) (by omega)
            (by rw [Nat.add_sub_cancel]; exact hg'_le) (Or.inl (by omega))
        have hF := lift_digon_p2_at_w (d₁ := d₀) (w₁ := w₀) (y₀ := y₀ - 1) (f₁ := f₀) (s₁ := s2)
          (B₁' := Sb2) (C₁' := 3 ::ₘ Sc2') (by simp; omega) (by omega) (by omega) hs2 hSb2_0 hdig
        rwa [show y₀ - 1 + 1 = y₀ by omega, Multiset.cons_swap y₀ 3 Sc2', ← hSc2_eq] at hF
      · push Not at hex4
        have hSc2_le3 : ∀ y ∈ Sc2, y ≤ 3 := fun y hy => by have := hex4 y hy; omega
        by_cases hB_all2 : ∀ x ∈ w₀ ::ₘ Sb2, x = 2
        · have hw0_eq2 : w₀ = 2 := hB_all2 w₀ (Multiset.mem_cons_self _ _)
          have hSb2_all2 : ∀ x ∈ Sb2, x = 2 := fun x hx => hB_all2 x (Multiset.mem_cons_of_mem hx)
          subst hw0_eq2
          by_cases h3_in : 3 ∈ Sc2
          · set c3 := Sc2.count 3
            set c2 := Sc2.count 2
            have hSc2_sp : Sc2 = Multiset.replicate c3 3 + Multiset.replicate c2 2 := by
              ext a
              rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
              by_cases ha3 : a = 3
              · subst ha3; simp [c3]
              · by_cases ha2 : a = 2
                · subst ha2; simp [c2]
                · simp only [if_neg (Ne.symm ha3), if_neg (Ne.symm ha2), add_zero]
                  exact Multiset.count_eq_zero.mpr fun ha => by
                    have := hSc2_ge2 a ha; have := hSc2_le3 a ha; omega
            have hSb2_rep : Sb2 = Multiset.replicate Sb2.card 2 := Multiset.eq_replicate_card.mpr hSb2_all2
            have hSb2_s : Sb2.sum = 2 * Sb2.card := by
              have := congrArg Multiset.sum hSb2_rep; simp at this; omega
            have hSc2_c : Sc2.card = c3 + c2 := by
              have := congrArg Multiset.card hSc2_sp; simp at this; omega
            have hSc2_s : Sc2.sum = 3 * c3 + 2 * c2 := by
              have := congrArg Multiset.sum hSc2_sp; simp at this; omega
            have hc3_pos : 1 ≤ c3 := Multiset.count_pos.mpr h3_in
            obtain ⟨m, hm1, hc3_2m⟩ : ∃ m, 1 ≤ m ∧ c3 = 2 * m := ⟨c3 / 2, by omega, by omega⟩
            have hSb2_c : Sb2.card = 3 * m + c2 := by omega
            set b₂' : Multiset ℕ := Multiset.replicate (3 * m + c2 - 2) 2
            set c₂ : Multiset ℕ := Multiset.replicate (2 * m - 1) 3 + Multiset.replicate c2 2
            set d₂ := 6 * m + 2 * c2 - 3
            set k₂ := 5 * m + 2 * c2 - 3
            have ht₂ : HasMultiTree d₂ (1 ::ₘ b₂') c₂ :=
              universal_multiTree ((1 ::ₘ b₂').card + c₂.card) rfl (by simp)
                (by intro h0; have := congrArg Multiset.card h0; simp [c₂] at this; omega)
                (fun x hx => by
                  rcases Multiset.mem_cons.mp hx with rfl | hx'
                  · omega
                  · rw [Multiset.mem_replicate] at hx'; omega)
                (fun y hy => by
                  rcases Multiset.mem_add.mp hy with h1 | h2
                  · rw [Multiset.mem_replicate] at h1; omega
                  · rw [Multiset.mem_replicate] at h2; omega)
                (by simp [b₂', d₂]; omega) (by simp [c₂, d₂]; omega)
                (by
                  have hg1 : ((1 ::ₘ b₂') + c₂).gcd = 1 :=
                    Nat.dvd_one.mp (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 _))))
                  rw [hg1, one_mul]; simp [b₂', c₂, d₂]; omega)
            have hG := (G6_33_glue_multiTree_all (k₂ := k₂) (by simp [b₂', c₂, k₂]; omega) ht₂).2.1
            have hcast := hasFaceAtGen_cast (show 6 + d₂ = d₀ + 1 by omega) hG
            rw [show 4 + k₂ = f₀ by omega, show d₂ - k₂ = s2 - 1 by omega] at hcast
            have hB_eq' : (2 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ b₂') = 2 ::ₘ 1 ::ₘ Sb2 := by
              rw [hSb2_rep, hSb2_c]
              have hr : Multiset.replicate (3 * m + c2) 2 = 2 ::ₘ 2 ::ₘ b₂' := by
                change Multiset.replicate (3 * m + c2) 2 = 2 ::ₘ 2 ::ₘ Multiset.replicate (3 * m + c2 - 2) 2
                conv_lhs => rw [show 3 * m + c2 = (3 * m + c2 - 2) + 1 + 1 by omega]
                rw [Multiset.replicate_succ, Multiset.replicate_succ]
              rw [hr]; simp only [← Multiset.singleton_add]; abel
            have hC_eq' : (3 ::ₘ 3 ::ₘ c₂) = 3 ::ₘ Sc2 := by
              rw [hSc2_sp, hc3_2m]
              have hr : Multiset.replicate (2 * m) 3 = 3 ::ₘ Multiset.replicate (2 * m - 1) 3 := by
                conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega]
                rw [Multiset.replicate_succ]
              rw [hr]; simp only [c₂, ← Multiset.singleton_add]; abel
            rwa [hB_eq', hC_eq'] at hcast
          · have hSc2_all2 : ∀ y ∈ Sc2, y = 2 := fun y hy => by
              have := hSc2_ge2 y hy; have := hSc2_le3 y hy
              have hne3 : y ≠ 3 := fun h => h3_in (h ▸ hy); omega
            have hSc2_rep : Sc2 = Multiset.replicate Sc2.card 2 := Multiset.eq_replicate_card.mpr hSc2_all2
            have hSc2_s : Sc2.sum = 2 * Sc2.card := by
              have := congrArg Multiset.sum hSc2_rep; simp at this; omega
            rw [hSc2_rep]
            exact hasFaceAtGen_even_2k hSb2_0 hw0_ge2 ⟨1, by omega⟩ hSb2_ge2
              (fun x hx => ⟨1, by have := hSb2_all2 x hx; omega⟩) hf0_eq hd0 hs2 hB_sum (by omega)
        · have hex3 : ∃ x ∈ w₀ ::ₘ Sb2, 3 ≤ x := by
            by_contra hno3; push Not at hno3
            exact hB_all2 fun x hx => by
              have hle := hno3 x hx
              have hge : 2 ≤ x := (Multiset.mem_cons.mp hx).elim (fun h => by omega) (hSb2_ge2 x)
              omega
          have hg_gt : d₀ < ((2 ::ₘ Sc2) + (w₀ ::ₘ Sb2)).gcd * f₀ := by
            by_contra hle; exact h3a ⟨hex3, by omega⟩
          have hg2_dvd : ((2 ::ₘ Sc2) + (w₀ ::ₘ Sb2)).gcd ∣ 2 := Multiset.gcd_dvd
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 2 _)))
          have hg2_eq : ((2 ::ₘ Sc2) + (w₀ ::ₘ Sb2)).gcd = 2 := by
            have hle2 := Nat.le_of_dvd (by omega) hg2_dvd
            have hpos := Nat.pos_of_dvd_of_pos hg2_dvd (by omega)
            by_contra hne2; have h1 : ((2 ::ₘ Sc2) + (w₀ ::ₘ Sb2)).gcd = 1 := by omega
            rw [h1, one_mul] at hg_gt; omega
          have hw0_ev : Even w₀ := even_iff_two_dvd.mpr
            (hg2_eq ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self w₀ _))))
          have hSb2_ev : ∀ x ∈ Sb2, Even x := fun x hx => even_iff_two_dvd.mpr
            (hg2_eq ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hx))))
          have hSc2_all2 : ∀ y ∈ Sc2, y = 2 := fun y hy => by
            have h2 := hg2_eq ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hy)))
            have hge := hSc2_ge2 y hy; have hle := hSc2_le3 y hy
            rcases h2 with ⟨r, rfl⟩; omega
          have hSc2_rep : Sc2 = Multiset.replicate Sc2.card 2 := Multiset.eq_replicate_card.mpr hSc2_all2
          have hSc2_s : Sc2.sum = 2 * Sc2.card := by
            have := congrArg Multiset.sum hSc2_rep; simp at this; omega
          rw [hSc2_rep]
          exact hasFaceAtGen_even_2k hSb2_0 hw0_ge2 hw0_ev hSb2_ge2 hSb2_ev
            hf0_eq hd0 hs2 hB_sum (by omega)

/-- Zero-GCD `HasEdgeAt` builder for `T₂` of `PlaceB_gen_no1`: attaches black `1`-leaf at `(w₂ - 1)`. -/
private lemma hasEdgeAt_placeB_gen_T2 {d₂' f_b s2 w₂ : ℕ} {Sb2 Sc2 : Multiset ℕ}
    (hfb : 4 ≤ f_b) (hs2 : 1 ≤ s2) (hw2 : 2 ≤ w₂)
    (hSb2_pos : ∀ x ∈ Sb2, 0 < x) (hSc2_ge2 : ∀ y ∈ Sc2, 2 ≤ y)
    (hf2 : Sb2.card + Sc2.card + 2 = f_b) (hd2 : d₂' = f_b + s2)
    (hB_sum : w₂ + Sb2.sum = d₂') (hC_sum : 3 + Sc2.sum = d₂') :
    HasEdgeAt (d₂' + 1)
      (f_b ::ₘ 2 ::ₘ Multiset.replicate (s2 - 1) 1)
      (w₂ ::ₘ 1 ::ₘ Sb2) (1 ::ₘ 3 ::ₘ Sc2) w₂ 1 := by
  have hF := hasFaceAtGen_placeB_gen_T2 (d₀ := d₂' - 1) (f₀ := f_b - 1) (s2 := s2) (w₀ := w₂ - 1)
    (by omega) hs2 (by omega) hSb2_pos hSc2_ge2 (by omega) (by omega) (by omega) (by omega)
  have hE := lift_opW_faceAtGen_edge (hasFaceAtGen_cast (show d₂' - 1 + 1 = d₂' by omega) hF)
  rwa [show f_b - 1 + 1 = f_b by omega, show w₂ - 1 + 1 = w₂ by omega] at hE

/-- Zero-GCD, zero-digon general Placement B engine (`3 ≤ w`, `3, 3 ∈ c`):
    `T₁ = universal_multiTree_edgeAt` at `(w₁, 2)` (`1 ≤ w₁ ≤ w - 2`) with `1 ∈ 1 ::ₘ Sb1`,
    `T₂ = hasEdgeAt_placeB_gen_T2` at `(w - w₁, 1)` with `1 ∈ w₂ ::ₘ 1 ::ₘ Sb2`. -/
private lemma realizable_PlaceB_gen_no1_of_pair {d f_a f_b s w kb kc : ℕ}
    {b c Sb1 Sb2 Sc1 Sc2 : Multiset ℕ} {Lb Lc : List ℕ}
    (hd : d = f_a + f_b + 2 + s) (hfa : 4 ≤ f_a) (hfb : 4 ≤ f_b) (hw3 : 3 ≤ w)
    (hcard : b.card + c.card = f_a + f_b + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = 3 ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y)
    (hK : kb + kc = f_a - 2)
    (hLb_sp : (Lb : Multiset ℕ) = Sb1 + Sb2) (hSb1_card : Sb1.card = kb)
    (hLc_sp : (Lc : Multiset ℕ) = Sc1 + Sc2) (hSc1_card : Sc1.card = kc)
    (hsc_lo : f_a ≤ Sc1.sum + 2) (hsc_hi : Sc1.sum + 2 ≤ f_a + s)
    (hsb_lo : Sb1.sum ≤ Sc1.sum) (hsb_hi : Sc1.sum ≤ Sb1.sum + w - 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f_b ::ₘ f_a ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_card_eq : Lb.length + 3 = b.card := by
    have := congrArg Multiset.card hb_eq; simp at this; clear * - this; omega
  have hc_card_eq : Lc.length + 2 = c.card := by
    have := congrArg Multiset.card hc_eq; simp at this; clear * - this; omega
  have hSb2_card : Sb2.card + kb = Lb.length := by
    have := congrArg Multiset.card hLb_sp; simp [hSb1_card] at this; clear * - this; omega
  have hSc2_card : Sc2.card + kc = Lc.length := by
    have := congrArg Multiset.card hLc_sp; simp [hSc1_card] at this; clear * - this; omega
  have hSb_sum : Sb1.sum + Sb2.sum + w + 2 = d := by
    have h1 := congrArg Multiset.sum hb_eq; have h2 := congrArg Multiset.sum hLb_sp
    simp at h1 h2; clear * - h1 h2 hb_sum; omega
  have hSc_sum : Sc1.sum + Sc2.sum + 6 = d := by
    have h1 := congrArg Multiset.sum hc_eq; have h2 := congrArg Multiset.sum hLc_sp
    simp at h1 h2; clear * - h1 h2 hc_sum; omega
  have hSb1_pos : ∀ x ∈ Sb1, 0 < x := fun x hx =>
    hLb_pos x (Multiset.mem_coe.mp (hLb_sp ▸ Multiset.mem_add.mpr (Or.inl hx)))
  have hSb2_pos : ∀ x ∈ Sb2, 0 < x := fun x hx =>
    hLb_pos x (Multiset.mem_coe.mp (hLb_sp ▸ Multiset.mem_add.mpr (Or.inr hx)))
  have hSc1_pos : ∀ y ∈ Sc1, 0 < y := fun y hy => by
    have := hLc_ge2 y (Multiset.mem_coe.mp (hLc_sp ▸ Multiset.mem_add.mpr (Or.inl hy))); omega
  have hSc2_ge2 : ∀ y ∈ Sc2, 2 ≤ y := fun y hy =>
    hLc_ge2 y (Multiset.mem_coe.mp (hLc_sp ▸ Multiset.mem_add.mpr (Or.inr hy)))
  obtain ⟨d₁, hd₁_eq⟩ : ∃ n, n = Sc1.sum + 2 := ⟨_, rfl⟩
  obtain ⟨s1, hs1_eq⟩ : ∃ n, n = d₁ - f_a := ⟨_, rfl⟩
  obtain ⟨w₁, hw₁_eq⟩ : ∃ n, n = d₁ - 1 - Sb1.sum := ⟨_, rfl⟩
  obtain ⟨w₂, hw₂_eq⟩ : ∃ n, n = w - w₁ := ⟨_, rfl⟩
  obtain ⟨s2, hs2_eq⟩ : ∃ n, n = s + 1 - s1 := ⟨_, rfl⟩
  have hs_b : s1 ≤ s ∧ 1 ≤ s2 ∧ d₁ = f_a + s1 ∧ f_b + s2 + 1 + d₁ = d := by
    clear * - hd₁_eq hs1_eq hs2_eq hsc_lo hsc_hi hd; omega
  have hw_b : 1 ≤ w₁ ∧ 2 ≤ w₂ ∧ w₁ + w₂ = w ∧ w₁ + (1 + Sb1.sum) = d₁ := by
    clear * - hd₁_eq hw₁_eq hw₂_eq hsb_lo hsb_hi hw3; omega
  have hf1_eq : (1 ::ₘ Sb1).card + Sc1.card + 1 = f_a := by
    simp only [Multiset.card_cons, hSb1_card, hSc1_card]; clear * - hK hfa; omega
  have hf2_eq : Sb2.card + Sc2.card + 2 = f_b := by
    clear * - hSb2_card hSc2_card hK hfa hb_card_eq hc_card_eq hcard; omega
  have hT1 : HasMultiTreeEdgeAt d₁ (w₁ ::ₘ 1 ::ₘ Sb1) (2 ::ₘ Sc1) w₁ 2 :=
    universal_multiTree_edgeAt d₁ (by clear * - hf1_eq hfa; omega)
      hw_b.1 (by omega) (by clear * - hw_b; omega)
      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ Nat.one_pos) (hSb1_pos x))
      hSc1_pos
      (by simp only [Multiset.sum_cons]; exact hw_b.2.2.2)
      (by clear * - hd₁_eq; omega)
      (by clear * - hf1_eq hs_b; omega) (Or.inl (Multiset.mem_cons_self 1 _))
  have hT2 := hasEdgeAt_placeB_gen_T2 (d₂' := f_b + s2) hfb hs_b.2.1 hw_b.2.1
    hSb2_pos hSc2_ge2 hf2_eq rfl
    (by clear * - hSb_sum hw_b hs_b hd; omega)
    (by clear * - hSc_sum hd₁_eq hs_b hd; omega)
  have hglue := glue_2edge_gen hT2 hT1
  refine realizable_cast hs_b.2.2.2 ?_
  rcases hglue with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hf1_eq, show d₁ - f_a = s1 by clear * - hs_b; omega]
    have hrep : Multiset.replicate (s2 - 1) 1 + Multiset.replicate s1 1 = Multiset.replicate s 1 := by
      rw [← Multiset.replicate_add]; congr 1; clear * - hs_b hs2_eq; omega
    calc (f_b ::ₘ 2 ::ₘ Multiset.replicate (s2 - 1) 1) + (f_a ::ₘ Multiset.replicate s1 1)
        = f_b ::ₘ f_a ::ₘ 2 ::ₘ (Multiset.replicate (s2 - 1) 1 + Multiset.replicate s1 1) := by
            simp only [← Multiset.singleton_add]; abel
      _ = f_b ::ₘ f_a ::ₘ 2 ::ₘ Multiset.replicate s 1 := by rw [hrep]
  · rw [hfy, hb_eq, hLb_sp, show w₂ + w₁ = w by clear * - hw_b; omega]
    simp only [← Multiset.singleton_add]; abel
  · rw [hfz, hc_eq, hLc_sp]; simp only [← Multiset.singleton_add]; abel

/-- Helly-or-crossing driver for `PlaceB_gen_no1` (`v = 3, w ≥ 4, 2 ≤ c.count 3`). -/
private lemma placeB_gen_no1_or_cross {d fa fb s w : ℕ} {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hfa : 4 ≤ fa) (hfb : 4 ≤ fb) (hs1 : 1 ≤ s) (hw4 : 4 ≤ w)
    (hd_f : d = fa + fb + 2 + s) (hcard_f : b.card + c.card = fa + fb + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = 3 ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x) (hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y)
    (hnb_eq : Lb.length + 3 = b.card) (hnc_eq : Lc.length + 2 = c.card)
    (hLb_sum : Lb.sum + w + 2 = d) (hLc_sum : Lc.sum + 6 = d)
    (hgapB : maxGapOk (w - 2) Lb) (hgapC : maxGapOk 1 Lc) :
    (∃ x y z : Perm (Fin d),
      fullCycleType x = fb ::ₘ fa ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) ∨
    (∃ k, (fa - 2) - Lc.length ≤ k ∧ k < min Lb.length (fa - 2) ∧
      (minSum Lb k ≤ fa + s - 2 ∧ fa - 2 ≤ maxSum Lc ((fa - 2) - k) ∧
        minSum Lb k ≤ maxSum Lc ((fa - 2) - k)) ∧
      ¬ (fa + 1 ≤ maxSum Lb k + w ∧ minSum Lc ((fa - 2) - k) ≤ fa + s - 2 ∧
        minSum Lc ((fa - 2) - k) ≤ maxSum Lb k + w - 3) ∧
      ¬ (minSum Lb (k + 1) ≤ fa + s - 2 ∧ fa - 2 ≤ maxSum Lc ((fa - 2) - (k + 1)) ∧
        minSum Lb (k + 1) ≤ maxSum Lc ((fa - 2) - (k + 1)))) := by
  set K := fa - 2
  set lo := K - Lc.length
  obtain ⟨hi, hhi_eq⟩ : ∃ hi, hi = min Lb.length K := ⟨_, rfl⟩
  have hlo_hi : lo ≤ hi := by clear * - hhi_eq hnb_eq hnc_eq hcard_f hfa hfb; omega
  let P : ℕ → Prop := fun k =>
    minSum Lb k ≤ fa + s - 2 ∧ fa - 2 ≤ maxSum Lc (K - k) ∧ minSum Lb k ≤ maxSum Lc (K - k)
  let Q : ℕ → Prop := fun k =>
    fa + 1 ≤ maxSum Lb k + w ∧ minSum Lc (K - k) ≤ fa + s - 2 ∧
    minSum Lc (K - k) ≤ maxSum Lb k + w - 3
  have hPlo : P lo := by
    dsimp only [P]
    by_cases hKnc : K ≤ Lc.length
    · have hlo0 : lo = 0 := by clear * - hKnc; omega
      have hkc : K - lo = K := by clear * - hlo0; omega
      have hmin0 : minSum Lb 0 = 0 := rfl
      have hmax2 := maxSum_ge_two_mul hLc_ge2 (k := K) hKnc
      rw [hlo0, show K - 0 = K by omega, hmin0]
      clear * - hmax2 hfa hs1; exact ⟨by omega, by omega, by omega⟩
    · have hkc : K - lo = Lc.length := by clear * - hKnc; omega
      have hmax_all : maxSum Lc Lc.length = Lc.sum := by simp [maxSum]
      have hcompl := minSum_add_maxSum_compl Lb (k := lo) (by clear * - hlo_hi hhi_eq; omega)
      have htail := maxSum_ge_two_mul hLb_ge2 (k := Lb.length - lo) (by clear * - hlo_hi hhi_eq; omega)
      rw [hkc, hmax_all]
      clear * - hcompl htail hLb_sum hLc_sum hnb_eq hnc_eq hcard_f hd_f hfa hfb hw4 hs1 hKnc
      exact ⟨by omega, by omega, by omega⟩
  have hQhi : Q hi := by
    dsimp only [Q]
    by_cases hKnb : K ≤ Lb.length
    · have hhi : hi = K := by clear * - hhi_eq hKnb; omega
      have hmin0 : minSum Lc 0 = 0 := rfl
      have hmax2 := maxSum_ge_two_mul hLb_ge2 (k := K) hKnb
      rw [hhi, show K - K = 0 by omega, hmin0]
      clear * - hmax2 hfa hs1 hw4; exact ⟨by omega, by omega, by omega⟩
    · have hhi : hi = Lb.length := by clear * - hhi_eq hKnb; omega
      have hmax_all : maxSum Lb Lb.length = Lb.sum := by simp [maxSum]
      have hcompl := minSum_add_maxSum_compl Lc (k := K - Lb.length) (by clear * - hlo_hi hhi_eq hKnb; omega)
      have htail := maxSum_ge_two_mul hLc_ge2 (k := Lc.length - (K - Lb.length)) (by clear * - hlo_hi hhi_eq hKnb; omega)
      rw [hhi, hmax_all]
      clear * - hcompl htail hLb_sum hLc_sum hnb_eq hnc_eq hcard_f hd_f hfa hfb hw4 hs1 hKnb
      exact ⟨by omega, by omega, by omega⟩
  rcases discrete_helly_or_cross hlo_hi hPlo hQhi with ⟨k, hk1, hk2, hPk, hQk⟩ | ⟨k, hk1, hk2, hPk, hnQk, hnP1⟩
  · left
    dsimp only [P, Q] at hPk hQk
    have hk_le_nb : k ≤ Lb.length := le_trans hk2 (hhi_eq ▸ min_le_left _ _)
    have hk_le_K : k ≤ K := le_trans hk2 (hhi_eq ▸ min_le_right _ _)
    have hkc_le_nc : K - k ≤ Lc.length := by clear * - hk1 hk_le_K; omega
    obtain ⟨kc, hkc_eq⟩ : ∃ kc, kc = K - k := ⟨_, rfl⟩
    rw [← hkc_eq] at hPk hQk hkc_le_nc
    have hmc_le := minSum_le_maxSum hLc_sort hkc_le_nc
    obtain ⟨A, hA_eq⟩ : ∃ A, A = max (fa + 1 - w) (minSum Lc kc + 3 - w) := ⟨_, rfl⟩
    obtain ⟨B, hB_eq⟩ : ∃ B, B = min (fa + s - 2) (maxSum Lc kc) := ⟨_, rfl⟩
    have hAB : A ≤ B := by
      rw [hA_eq, hB_eq]; clear * - hPk hQk hmc_le hw4 hs1 hfa; omega
    have hmin_le : minSum Lb k ≤ B := by rw [hB_eq]; clear * - hPk; omega
    have hmax_ge : A ≤ maxSum Lb k := by rw [hA_eq]; clear * - hQk hw4; omega
    have hstepB : A ≤ minSum Lb k ∨ maxSum Lb k ≤ B ∨ w - 2 ≤ B - A + 1 := by
      by_cases hA0 : A = 0
      · exact Or.inl (by clear * - hA0; omega)
      · right; right; rw [hA_eq] at hA0 ⊢; rw [hB_eq]
        clear * - hA0 hPk hQk hmc_le hw4 hs1 hfa; omega
    rcases discrete_ivt_sorted hLb_sort hgapB (k := k) hk_le_nb hAB hmin_le hmax_ge hstepB with
      ⟨Sb1, Sb2, hLb_sp, hSb1_c, hSb_lo, hSb_hi⟩
    obtain ⟨Ac, hAc_eq⟩ : ∃ Ac, Ac = max (fa - 2) Sb1.sum := ⟨_, rfl⟩
    obtain ⟨Bc, hBc_eq⟩ : ∃ Bc, Bc = min (fa + s - 2) (Sb1.sum + w - 3) := ⟨_, rfl⟩
    have hAcBc : Ac ≤ Bc := by
      rw [hAc_eq, hBc_eq]; rw [hA_eq] at hSb_lo; rw [hB_eq] at hSb_hi; clear * - hSb_lo hSb_hi hw4 hs1 hfa; omega
    have hminC_le : minSum Lc kc ≤ Bc := by
      rw [hBc_eq]; rw [hA_eq] at hSb_lo; rw [hB_eq] at hSb_hi; clear * - hSb_lo hSb_hi hQk hw4; omega
    have hmaxC_ge : Ac ≤ maxSum Lc kc := by
      rw [hAc_eq]; rw [hA_eq] at hSb_lo; rw [hB_eq] at hSb_hi; clear * - hSb_lo hSb_hi hPk hw4; omega
    rcases discrete_ivt_sorted hLc_sort hgapC (k := kc) hkc_le_nc hAcBc hminC_le hmaxC_ge
        (Or.inr (Or.inr (by clear * - hAcBc; omega))) with ⟨Sc1, Sc2, hLc_sp, hSc1_c, hSc_lo, hSc_hi⟩
    exact realizable_PlaceB_gen_no1_of_pair hd_f hfa hfb (by clear * - hw4; omega) hcard_f hb_sum hc_sum
      hb_eq hc_eq (fun x hx => by have := hLb_ge2 x hx; omega) hLc_ge2
      (by clear * - hkc_eq hk_le_K; omega)
      hLb_sp hSb1_c hLc_sp hSc1_c
      (by rw [hAc_eq] at hSc_lo; clear * - hSc_lo hfa; omega)
      (by rw [hBc_eq] at hSc_hi; clear * - hSc_hi hfa hs1; omega)
      (by rw [hAc_eq] at hSc_lo; clear * - hSc_lo; omega)
      (by rw [hBc_eq] at hSc_hi; clear * - hSc_hi hw4; omega)
  · exact Or.inr ⟨k, hk1, hhi_eq ▸ hk2, hPk, hnQk, hnP1⟩

/-- If `∀ x ∈ L, 2 ≤ x` and `e2 (L : Multiset ℕ) = 0`, then every element of `L` equals `2`. -/
private lemma list_all_eq2_of_e2_zero {L : List ℕ} (hge2 : ∀ x ∈ L, 2 ≤ x)
    (he0 : e2 (L : Multiset ℕ) = 0) : ∀ x ∈ L, x = 2 := by
  have he := e2_add_two_card (m := (L : Multiset ℕ)) (fun z hz => by have := hge2 z (Multiset.mem_coe.mp hz); omega)
  have hc1 : (L : Multiset ℕ).count 1 = 0 := Multiset.count_eq_zero.mpr fun h => by
    have := hge2 1 (Multiset.mem_coe.mp h); omega
  rw [he0, hc1, Multiset.coe_card, Multiset.sum_coe] at he
  intro x hx
  have hx2 := hge2 x hx
  by_contra hne
  rcases List.append_of_mem hx with ⟨l1, l2, hsp⟩
  have h1 := list_length_mul_le_sum (a := 2) (L := l1) (fun z hz => hge2 z (by rw [hsp]; simp [hz]))
  have h2 := list_length_mul_le_sum (a := 2) (L := l2) (fun z hz => hge2 z (by rw [hsp]; simp [hz]))
  rw [hsp] at he; simp at he; omega

/-- Helper for `PlaceB_gen_no1` crossing: if `w = 4`, `k + 1 < Lb.length`, and total tail excess
    is `≤ 1`, then every element of `Lb` is `≤ 3`. -/
private lemma placeB_gen_cross_tail_le3 {Lb Lc : List ℕ} {k kc : ℕ}
    (hLb_sort : Lb.Pairwise (· ≤ ·))
    (hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x) (hLb_le4 : ∀ x ∈ Lb, x ≤ 4)
    (hnb_gt : k + 1 < Lb.length)
    (htail_ex : maxSum Lb (Lb.length - (k + 1)) - 2 * (Lb.length - (k + 1)) +
      (maxSum Lc (Lc.length - kc) - 2 * (Lc.length - kc)) ≤ 1) :
    ∀ x ∈ Lb, x ≤ 3 := by
  intro x hx
  by_contra hx4
  have hlast4 : Lb[Lb.length - 1]'(by omega) = 4 := by
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    have := list_getElem_mono_of_pairwise hLb_sort (i := i) (j := Lb.length - 1) (by omega) (by omega)
    have := hLb_le4 (Lb[Lb.length - 1]'(by omega)) (List.getElem_mem _); omega
  have hdrop_eq : maxSum Lb (Lb.length - (k + 1)) = (Lb.drop (k + 1)).sum := by
    simp [maxSum, show Lb.length - (Lb.length - (k + 1)) = k + 1 by omega]
  set D := Lb.drop (k + 1)
  have hD_len : D.length = Lb.length - (k + 1) := List.length_drop
  have htk := List.take_succ_eq_append_getElem (l := D) (i := D.length - 1) (by omega)
  rw [show D.length - 1 + 1 = D.length by omega, List.take_length] at htk
  have hD_last : D[D.length - 1]'(by omega) = 4 := by
    simp only [D, List.getElem_drop, List.length_drop]
    convert hlast4 using 2; omega
  have hpre_ge : 2 * (D.length - 1) ≤ (D.take (D.length - 1)).sum := by
    have h1 := list_length_mul_le_sum (a := 2) (L := D.take (D.length - 1))
      (fun z hz => hLb_ge2 z (List.mem_of_mem_drop (List.mem_of_mem_take hz)))
    simp only [List.length_take, show min (D.length - 1) D.length = D.length - 1 by omega] at h1
    omega
  have hD_sum : D.sum = (D.take (D.length - 1)).sum + 4 := by
    conv_lhs => rw [htk]
    simp [hD_last]
  omega

/-- Helper for `PlaceB_gen_no1` crossing: both `minSum Lb (k + 1)` and `minSum Lc kc` being
    `≥ fa + s - 1` contradicts `hloop`. -/
private lemma placeB_gen_cross_both_ge {d fa fb s w k kc : ℕ} {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hfa : 4 ≤ fa) (hfb : 4 ≤ fb) (hs1 : 1 ≤ s) (hw4 : 4 ≤ w)
    (hd_f : d = fa + fb + 2 + s) (hcard_f : b.card + c.card = fa + fb + 1)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x) (hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y)
    (hnb_eq : Lb.length + 3 = b.card) (hnc_eq : Lc.length + 2 = c.card)
    (hLb_sum : Lb.sum + w + 2 = d) (hLc_sum : Lc.sum + 6 = d)
    (hloop : ¬ ((∀ x ∈ Lb, x = 2) ∧ (∀ y ∈ Lc, y = 2)))
    (hk_lt_nb : k < Lb.length) (hkc_lt : kc < Lc.length) (hkc_eq : kc = (fa - 2) - k)
    (hkc1 : 1 ≤ kc)
    (hnP1' : fa + s - 1 ≤ minSum Lb (k + 1)) (hnQ2 : fa + s - 1 ≤ minSum Lc kc) : False := by
  have hcompl_b := minSum_add_maxSum_compl Lb (k := k + 1) (by omega)
  have htail_b := maxSum_ge_two_mul hLb_ge2 (k := Lb.length - (k + 1)) (by omega)
  have hcompl_c := minSum_add_maxSum_compl Lc (k := kc) (by omega)
  have htail_c := maxSum_ge_two_mul hLc_ge2 (k := Lc.length - kc) (by omega)
  have hw4_eq : w = 4 := by
    clear * - hnQ2 hnP1' hcompl_b htail_b hcompl_c htail_c hLb_sum hLc_sum hnb_eq hnc_eq hcard_f hd_f hw4 hfa hfb hs1 hkc_eq hkc1 hk_lt_nb hkc_lt; omega
  have htb_eq : maxSum Lb (Lb.length - (k + 1)) = 2 * (Lb.length - (k + 1)) := by
    clear * - hw4_eq hnQ2 hnP1' hcompl_b htail_b hcompl_c htail_c hLb_sum hLc_sum hnb_eq hnc_eq hcard_f hd_f hfa hfb hs1 hkc_eq hkc1 hk_lt_nb hkc_lt; omega
  have htc_eq : maxSum Lc (Lc.length - kc) = 2 * (Lc.length - kc) := by
    clear * - hw4_eq hnQ2 hnP1' hcompl_b htail_b hcompl_c htail_c hLb_sum hLc_sum hnb_eq hnc_eq hcard_f hd_f hfa hfb hs1 hkc_eq hkc1 hk_lt_nb hkc_lt; omega
  have hnb_gt : k + 1 < Lb.length := by
    by_contra hge
    have hkb_eq : k + 1 = Lb.length := by omega
    clear * - hkb_eq hnQ2 hcompl_c htail_c hLc_sum hnb_eq hnc_eq hcard_f hd_f hfa hfb hs1 hkc_eq hkc1; omega
  have hall2_b := list_all_le2_of_maxSum_eq_two_mul hLb_sort
    (fun x hx => by have := hLb_ge2 x hx; omega) (by omega) (by omega)
    (by rw [show Lb.length - (Lb.length - (k + 1)) = k + 1 by omega]
        have := minSum_ge_two_mul hLb_ge2 (k := k + 1) (by omega); omega) htb_eq
  have hall2_c := list_all_le2_of_maxSum_eq_two_mul hLc_sort
    (fun y hy => by have := hLc_ge2 y hy; omega) (by omega) (by omega)
    (by rw [show Lc.length - (Lc.length - kc) = kc by omega]
        have := minSum_ge_two_mul hLc_ge2 (k := kc) (by omega); omega) htc_eq
  exact hloop ⟨fun x hx => by have := hLb_ge2 x hx; have := hall2_b x hx; omega,
    fun y hy => by have := hLc_ge2 y hy; have := hall2_c y hy; omega⟩

/-- Case 3 of `placeB_gen_cross_solve`: `maxSum Lb k + w ≤ minSum Lc kc` forces `w = 4`,
    `Lc` all `2`s, and a modular residual (`fa = 4`, `Lb = 4^{nb}` with `fa % 3 = 1`, or `Lb = 3^{nb}` with `fa % 5 = 4`). -/
private lemma placeB_gen_cross_case3 {d fa s w k kc : ℕ} {Lb Lc : List ℕ}
    (hfa : 4 ≤ fa) (hw4 : 4 ≤ w)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y) (hLc_le3 : ∀ y ∈ Lc, y ≤ 3)
    (hLb_sum : Lb.sum + w + 2 = d) (hLc_sum : Lc.sum + 6 = d)
    (hnb_ge : s ≤ Lb.length) (hnc_ge : s + 1 ≤ Lc.length)
    (he2_eq : e2 (Lb : Multiset ℕ) + e2 (Lc : Multiset ℕ) + w = 2 * s + 4)
    (hLc_head : Lc[0]'(by omega) = 2)
    (hk_lt_nb : k < Lb.length) (hkc_eq : kc = (fa - 2) - k)
    (hkc1 : 1 ≤ kc) (hkc_lt : kc < Lc.length)
    (hLb0_le4 : Lb[0]'(by omega) ≤ 4)
    (hgc_b : minSum Lb (k + 1) ≤ maxSum Lb k + Lb[0]'(by omega))
    (hgc_c : minSum Lc kc ≤ maxSum Lc (kc - 1) + 2)
    (hge_w : maxSum Lb k + w ≤ minSum Lc kc)
    (hnP3 : maxSum Lc (kc - 1) < minSum Lb (k + 1)) :
    w = 4 ∧ (∀ y ∈ Lc, y = 2) ∧
      (fa = 4 ∨ ((∀ x ∈ Lb, x = 4) ∧ fa % 3 = 1) ∨ ((∀ x ∈ Lb, x = 3) ∧ fa % 5 = 4)) := by
  have hw_le_lb : w ≤ Lb[0]'(by omega) + 1 := by clear * - hge_w hgc_c hnP3 hgc_b; omega
  by_cases hLb0_4 : Lb[0]'(by omega) = 4
  · have hge4_Lb : ∀ z ∈ (Lb : Multiset ℕ), 4 ≤ z := fun z hz => by
      rcases List.getElem_of_mem (Multiset.mem_coe.mp hz) with ⟨j, hj, rfl⟩
      have := list_getElem_mono_of_pairwise hLb_sort (i := 0) (j := j) (by omega) hj; omega
    have he2_lb : 2 * Lb.length ≤ e2 (Lb : Multiset ℕ) := by
      have := e2_ge_two_mul_card_of_ge4 hge4_Lb; simpa using this
    have hw4_eq : w = 4 := by clear * - he2_lb he2_eq hnb_ge hw4; omega
    have hLb_all4 : ∀ x ∈ Lb, x = 4 := fun x hx => by
      have := hge4_Lb x (Multiset.mem_coe.mpr hx); have := hLb_le x hx; omega
    have hLc_all2 : ∀ y ∈ Lc, y = 2 :=
      list_all_eq2_of_e2_zero hLc_ge2 (by clear * - he2_lb he2_eq hnb_ge hw4_eq; omega)
    have hmaxb_4k : maxSum Lb k = 4 * k := by
      have := maxSum_replicate_eq (List.eq_replicate_iff.mpr ⟨rfl, hLb_all4⟩) (by omega : k ≤ Lb.length); omega
    have hminb_4k : minSum Lb (k + 1) = 4 * (k + 1) := by
      have := minSum_replicate_eq (List.eq_replicate_iff.mpr ⟨rfl, hLb_all4⟩) (by omega : k + 1 ≤ Lb.length); omega
    have hminc_2k : minSum Lc kc = 2 * kc := by
      have := minSum_replicate_eq (List.eq_replicate_iff.mpr ⟨rfl, hLc_all2⟩) (by omega : kc ≤ Lc.length); omega
    have hmaxc_2k : maxSum Lc (kc - 1) = 2 * (kc - 1) := by
      have := maxSum_replicate_eq (List.eq_replicate_iff.mpr ⟨rfl, hLc_all2⟩) (by omega : kc - 1 ≤ Lc.length); omega
    exact ⟨hw4_eq, hLc_all2, Or.inr (Or.inl ⟨hLb_all4,
      by clear * - hge_w hmaxb_4k hminb_4k hminc_2k hmaxc_2k hnP3 hkc_eq hkc1 hw4_eq hfa; omega⟩)⟩
  · have hLb0_3 : Lb[0]'(by omega) = 3 := by clear * - hw_le_lb hLb0_le4 hLb0_4 hw4; omega
    have hw4_eq : w = 4 := by clear * - hw_le_lb hLb0_3 hw4; omega
    have hminc_eq : minSum Lc kc = maxSum Lb k + 4 := by clear * - hge_w hgc_c hnP3 hgc_b hLb0_3 hw4_eq; omega
    have hminb1_eq : minSum Lb (k + 1) = maxSum Lb k + 3 := by clear * - hge_w hgc_c hnP3 hgc_b hLb0_3 hw4_eq; omega
    have hmaxc_eq : maxSum Lc (kc - 1) = maxSum Lb k + 2 := by clear * - hge_w hgc_c hnP3 hgc_b hLb0_3 hw4_eq; omega
    have hLc_all2 : ∀ y ∈ Lc, y = 2 := by
      by_cases hkc_eq1 : kc = 1
      · have h0 : maxSum Lc 0 = 0 := by simp [maxSum]
        rw [show kc - 1 = 0 by omega, h0] at hmaxc_eq; omega
      · have htc := sorted_tail_const_of_head_golden_eq hLc_sort (k := kc - 1) (by omega) (by omega)
          (by rw [hLc_head, show kc - 1 + 1 = kc by omega]; omega)
        by_cases hLc1_2 : Lc[1]'(by omega) = 2
        · intro y hy
          rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
          by_cases hi0 : i = 0
          · subst hi0; exact hLc_head
          · rw [htc i hi (by omega), hLc1_2]
        · exfalso
          have hLc1_3 : Lc[1]'(by omega) = 3 := by
            have := hLc_ge2 (Lc[1]'(by omega)) (List.getElem_mem _)
            have := hLc_le3 (Lc[1]'(by omega)) (List.getElem_mem _); omega
          have hLc_tail3 : ∀ i (hi : i < Lc.length), 1 ≤ i → Lc[i]'hi = 3 := fun i hi hi1 => by
            rw [htc i hi hi1, hLc1_3]
          have hLc_cons : Lc = 2 :: List.replicate (Lc.length - 1) 3 := by
            apply List.ext_getElem (by simp; omega)
            intro i hi1 _
            cases i with
            | zero => simpa using hLc_head
            | succ j =>
              simp only [List.getElem_cons_succ, List.getElem_replicate]
              exact hLc_tail3 (j + 1) hi1 (by omega)
          have hLc_s : Lc.sum = 2 + 3 * (Lc.length - 1) := by
            conv_lhs => rw [hLc_cons]
            simp; omega
          have he2_c : Lc.length - 1 ≤ e2 (Lc : Multiset ℕ) := by
            have he := e2_add_two_card (m := (Lc : Multiset ℕ)) (fun z hz => by have := hLc_ge2 z (Multiset.mem_coe.mp hz); omega)
            have hc1 : (Lc : Multiset ℕ).count 1 = 0 := Multiset.count_eq_zero.mpr fun h => by
              have := hLc_ge2 1 (Multiset.mem_coe.mp h); omega
            rw [hc1, Multiset.coe_card, Multiset.sum_coe] at he; omega
          have hge3_Lb : ∀ z ∈ (Lb : Multiset ℕ), 3 ≤ z := fun z hz => by
            rcases List.getElem_of_mem (Multiset.mem_coe.mp hz) with ⟨j, hj, rfl⟩
            have := list_getElem_mono_of_pairwise hLb_sort (i := 0) (j := j) (by omega) hj; omega
          have he2_b : Lb.length ≤ e2 (Lb : Multiset ℕ) := by
            have hsum_b := multiset_sum_ge_mul_card hge3_Lb
            have he := e2_add_two_card (m := (Lb : Multiset ℕ)) (fun z hz => by have := hge3_Lb z hz; omega)
            have hc1 : (Lb : Multiset ℕ).count 1 = 0 := Multiset.count_eq_zero.mpr fun h => by
              have := hge3_Lb 1 h; omega
            rw [hc1, Multiset.coe_card, Multiset.sum_coe] at he
            rw [Multiset.coe_card, Multiset.sum_coe] at hsum_b; omega
          have hLb_all3 : ∀ x ∈ Lb, x = 3 := by
            have he2_b_eq : e2 (Lb : Multiset ℕ) = Lb.length := by clear * - he2_b he2_c he2_eq hnb_ge hnc_ge hw4_eq; omega
            have he := e2_add_two_card (m := (Lb : Multiset ℕ)) (fun z hz => by have := hge3_Lb z hz; omega)
            have hc1 : (Lb : Multiset ℕ).count 1 = 0 := Multiset.count_eq_zero.mpr fun h => by
              have := hge3_Lb 1 h; omega
            rw [hc1, Multiset.coe_card, Multiset.sum_coe] at he
            have hLb_s3 : Lb.sum = 3 * Lb.length := by omega
            intro x hx
            have hx3 := hge3_Lb x (Multiset.mem_coe.mpr hx)
            by_contra hne3
            rcases List.append_of_mem hx with ⟨l1, l2, hsp⟩
            have hs1 := list_length_mul_le_sum (a := 3) (L := l1) (fun z hz => hge3_Lb z (Multiset.mem_coe.mpr (by rw [hsp]; simp [hz])))
            have hs2 := list_length_mul_le_sum (a := 3) (L := l2) (fun z hz => hge3_Lb z (Multiset.mem_coe.mpr (by rw [hsp]; simp [hz])))
            rw [hsp] at hLb_s3; simp at hLb_s3; omega
          have hmaxb_3k : maxSum Lb k = 3 * k := by
            have := maxSum_replicate_eq (List.eq_replicate_iff.mpr ⟨rfl, hLb_all3⟩) (by omega : k ≤ Lb.length); omega
          have hminc_val : minSum Lc kc = 3 * kc - 1 := by
            rw [minSum, show kc = (kc - 1) + 1 by omega]
            conv_lhs => rw [hLc_cons]
            rw [List.take_succ_cons, List.sum_cons, List.take_replicate,
              show min (kc - 1) (Lc.length - 1) = kc - 1 by omega, List.sum_replicate, smul_eq_mul]
            omega
          omega
    have hminc_2k : minSum Lc kc = 2 * kc := by
      have := minSum_replicate_eq (List.eq_replicate_iff.mpr ⟨rfl, hLc_all2⟩) (by omega : kc ≤ Lc.length); omega
    by_cases hk0 : k = 0
    · have hmax0 : maxSum Lb 0 = 0 := by simp [maxSum]
      rw [hk0, hmax0] at hminc_eq
      exact ⟨hw4_eq, hLc_all2, Or.inl (by clear * - hminc_eq hminc_2k hkc_eq hk0 hfa; omega)⟩
    have hk_ge1 : 1 ≤ k := by omega
    have hLc_s2 : Lc.sum = 2 * Lc.length := by
      have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun y hy => hLc_all2 y (Multiset.mem_coe.mp hy)))
      simp at this; omega
    have hk1_lt : k + 1 < Lb.length := by
      by_contra hge
      have hkb_eq : k + 1 = Lb.length := by omega
      have h1 : minSum Lb Lb.length = Lb.sum := by simp [minSum]
      rw [← hkb_eq] at h1
      clear * - h1 hminb1_eq hminc_eq hminc_2k hLb_sum hLc_sum hLc_s2 hw4_eq; omega
    have htb := sorted_tail_const_of_head_golden_eq hLb_sort hk_ge1 hk1_lt
      (by rw [hLb0_3]; exact hminb1_eq)
    by_cases hLb1_3 : Lb[1]'(by omega) = 3
    · have hLb_all3 : ∀ x ∈ Lb, x = 3 := fun x hx => by
        rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
        by_cases hi0 : i = 0
        · subst hi0; exact hLb0_3
        · rw [htb i hi (by omega), hLb1_3]
      have hmaxb_3k : maxSum Lb k = 3 * k := by
        have := maxSum_replicate_eq (List.eq_replicate_iff.mpr ⟨rfl, hLb_all3⟩) (by omega : k ≤ Lb.length); omega
      exact ⟨hw4_eq, hLc_all2, Or.inr (Or.inr ⟨hLb_all3,
        by clear * - hminc_eq hminc_2k hmaxb_3k hkc_eq hkc1 hfa; omega⟩)⟩
    · exfalso
      have hLb1_4 : Lb[1]'(by omega) = 4 := by
        have := hLb_ge2 (Lb[1]'(by omega)) (List.getElem_mem _)
        have := hLb_le (Lb[1]'(by omega)) (List.getElem_mem _)
        have := list_getElem_mono_of_pairwise hLb_sort (i := 0) (j := 1) (by omega) (by omega); omega
      have hLb_cons : Lb = 3 :: List.replicate (Lb.length - 1) 4 := by
        apply List.ext_getElem (by simp; omega)
        intro i hi1 _
        cases i with
        | zero => simpa using hLb0_3
        | succ j =>
          simp only [List.getElem_cons_succ, List.getElem_replicate]
          rw [htb (j + 1) hi1 (by omega), hLb1_4]
      have hLb_s : Lb.sum = 3 + 4 * (Lb.length - 1) := by
        conv_lhs => rw [hLb_cons]
        simp; omega
      clear * - hLb_s hLb_sum hLc_sum hLc_s2 hw4_eq; omega

/-- Non-main crossing branch (`¬ (¬Q3 ∧ ¬P3)`) of `placeB_gen_cross_solve`: always closes locally
    via `PlaceB_no1` or derives a contradiction. -/
private lemma placeB_gen_cross_not_Q3P3 {d fa fb s w k kc : ℕ} {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hfa : 4 ≤ fa) (hfb : 4 ≤ fb) (hs1 : 1 ≤ s) (hw4 : 4 ≤ w)
    (hd_f : d = fa + fb + 2 + s) (hcard_f : b.card + c.card = fa + fb + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = 3 ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y)
    (hnb_eq : Lb.length + 3 = b.card) (hnc_eq : Lc.length + 2 = c.card)
    (hLb_sum : Lb.sum + w + 2 = d) (hLc_sum : Lc.sum + 6 = d)
    (hgapC : maxGapOk 1 Lc)
    (hloop : ¬ ((∀ x ∈ Lb, x = 2) ∧ (∀ y ∈ Lc, y = 2)))
    (hk_lt_nb : k < Lb.length) (hkc_eq : kc = (fa - 2) - k)
    (hkc1 : 1 ≤ kc) (hkc_lt : kc < Lc.length)
    (hLb0_ge2 : 2 ≤ Lb[0]'(by omega)) (hLb0_le4 : Lb[0]'(by omega) ≤ 4)
    (hLb0_4_imp : Lb[0]'(by omega) = 4 → w = 4)
    (hgc_b : minSum Lb (k + 1) ≤ maxSum Lb k + Lb[0]'(by omega))
    (hgc_c : minSum Lc kc ≤ maxSum Lc (kc - 1) + 2)
    (hQ1_imp : maxSum Lb k + w < fa + 1 → maxSum Lb k + w - 3 < minSum Lc kc)
    (hP2_imp : maxSum Lc (kc - 1) < fa - 2 → maxSum Lc (kc - 1) < minSum Lb (k + 1))
    (hnQk : ¬ (fa + 1 ≤ maxSum Lb k + w ∧ minSum Lc kc ≤ fa + s - 2 ∧
      minSum Lc kc ≤ maxSum Lb k + w - 3))
    (hnP1 : ¬ (minSum Lb (k + 1) ≤ fa + s - 2 ∧ fa - 2 ≤ maxSum Lc (kc - 1) ∧
      minSum Lb (k + 1) ≤ maxSum Lc (kc - 1)))
    (hQ3_or_P3 : minSum Lc kc ≤ maxSum Lb k + w - 3 ∨ minSum Lb (k + 1) ≤ maxSum Lc (kc - 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = fb ::ₘ fa ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcompl_b := minSum_add_maxSum_compl Lb (k := k + 1) (by omega)
  have htail_b := maxSum_ge_two_mul hLb_ge2 (k := Lb.length - (k + 1)) (by omega)
  have hcompl_c := minSum_add_maxSum_compl Lc (k := kc) (by omega)
  have htail_c := maxSum_ge_two_mul hLc_ge2 (k := Lc.length - kc) (by omega)
  rcases hQ3_or_P3 with hQ3 | hP3
  · have hnQ2 : fa + s - 1 ≤ minSum Lc kc := by
      by_contra hq2
      have hQ1 : fa + 1 ≤ maxSum Lb k + w := by
        by_contra hq1; exact absurd (hQ1_imp (by clear * - hq1; omega)) (by clear * - hQ3; omega)
      exact hnQk ⟨hQ1, by clear * - hq2; omega, hQ3⟩
    by_cases hnP1' : fa + s - 1 ≤ minSum Lb (k + 1)
    · exact False.elim (placeB_gen_cross_both_ge hfa hfb hs1 hw4 hd_f hcard_f
        hLb_sort hLc_sort hLb_ge2 hLc_ge2 hnb_eq hnc_eq hLb_sum hLc_sum
        hloop hk_lt_nb hkc_lt hkc_eq hkc1 hnP1' hnQ2)
    · have hnP3 : maxSum Lc (kc - 1) < minSum Lb (k + 1) := by
        by_contra hp3
        have hP2 : fa - 2 ≤ maxSum Lc (kc - 1) := by
          by_contra hp2; exact absurd (hP2_imp (by clear * - hp2; omega)) (by clear * - hp3; omega)
        exact hnP1 ⟨by clear * - hnP1'; omega, hP2, by clear * - hp3; omega⟩
      have hminc_eq : minSum Lc kc = fa + s - 1 := by
        clear * - hnQ2 hnP3 hgc_c hcompl_b htail_b hcompl_c htail_c hLb_sum hLc_sum hnb_eq hnc_eq hcard_f hd_f hw4 hfa hfb hs1 hkc_eq hkc1 hk_lt_nb hkc_lt; omega
      have hminb1_eq : minSum Lb (k + 1) = fa + s - 2 := by
        clear * - hnQ2 hnP1' hnP3 hgc_c hminc_eq; omega
      have hw_le5 : w ≤ 5 := by
        clear * - hminc_eq hminb1_eq hcompl_b htail_b hcompl_c htail_c hLb_sum hLc_sum hnb_eq hnc_eq hcard_f hd_f hw4 hfa hfb hs1 hkc_eq hkc1 hk_lt_nb hkc_lt; omega
      have hnb_gt : k + 1 < Lb.length := by
        by_contra hge
        have hkb_eq : k + 1 = Lb.length := by omega
        have h1 : minSum Lb Lb.length = Lb.sum := by simp [minSum]
        rw [← hkb_eq] at h1
        clear * - h1 hminb1_eq hLb_sum hw_le5 hw4 hd_f hfa hfb hs1; omega
      have hw4_eq : w = 4 := by
        by_contra hne4
        have hw5 : w = 5 := by clear * - hw4 hw_le5 hne4; omega
        have htb_eq : maxSum Lb (Lb.length - (k + 1)) = 2 * (Lb.length - (k + 1)) := by
          clear * - hw5 hminc_eq hminb1_eq hcompl_b htail_b hcompl_c htail_c hLb_sum hLc_sum hnb_eq hnc_eq hcard_f hd_f hfa hfb hs1 hkc_eq hkc1 hk_lt_nb hkc_lt; omega
        have htc_eq : maxSum Lc (Lc.length - kc) = 2 * (Lc.length - kc) := by
          clear * - hw5 hminc_eq hminb1_eq hcompl_b htail_b hcompl_c htail_c hLb_sum hLc_sum hnb_eq hnc_eq hcard_f hd_f hfa hfb hs1 hkc_eq hkc1 hk_lt_nb hkc_lt; omega
        have hall2_b := list_all_le2_of_maxSum_eq_two_mul hLb_sort
          (fun x hx => by have := hLb_ge2 x hx; omega) (by omega) (by omega)
          (by rw [show Lb.length - (Lb.length - (k + 1)) = k + 1 by omega]
              have := minSum_ge_two_mul hLb_ge2 (k := k + 1) (by omega); omega) htb_eq
        have hall2_c := list_all_le2_of_maxSum_eq_two_mul hLc_sort
          (fun y hy => by have := hLc_ge2 y hy; omega) (by omega) (by omega)
          (by rw [show Lc.length - (Lc.length - kc) = kc by omega]
              have := minSum_ge_two_mul hLc_ge2 (k := kc) (by omega); omega) htc_eq
        exact hloop ⟨fun x hx => by have := hLb_ge2 x hx; have := hall2_b x hx; omega,
          fun y hy => by have := hLc_ge2 y hy; have := hall2_c y hy; omega⟩
      have htail_ex : maxSum Lb (Lb.length - (k + 1)) - 2 * (Lb.length - (k + 1)) +
          (maxSum Lc (Lc.length - kc) - 2 * (Lc.length - kc)) ≤ 1 := by
        clear * - hw4_eq hminc_eq hminb1_eq hcompl_b htail_b hcompl_c htail_c hLb_sum hLc_sum hnb_eq hnc_eq hcard_f hd_f hfa hfb hs1 hkc_eq hkc1 hk_lt_nb hkc_lt; omega
      have hLb_le3 := placeB_gen_cross_tail_le3 hLb_sort hLb_ge2
        (fun x hx => by have := hLb_le x hx; omega) hnb_gt htail_ex
      have hgapB1 : maxGapOk 1 Lb := by
        simpa using maxGapOk_of_ge2_le (M := 3) (by omega) (fun x hx => ⟨hLb_ge2 x hx, hLb_le3 x hx⟩)
      have hminb_le : minSum Lb k ≤ fa + s - 4 := by
        have hsucc : minSum Lb (k + 1) = minSum Lb k + Lb[k]'hk_lt_nb := by
          simp only [minSum, List.take_succ_eq_append_getElem hk_lt_nb, List.sum_append, List.sum_singleton]
        have hge2 := hLb_ge2 _ (List.getElem_mem hk_lt_nb)
        clear * - hsucc hge2 hminb1_eq; omega
      rcases discrete_ivt_sorted hLb_sort hgapB1 (k := k) (by clear * - hk_lt_nb; omega) le_rfl hminb_le
          (by clear * - hQ3 hminc_eq hw4_eq; omega) (Or.inr (Or.inr (by omega))) with
        ⟨Sb1, Sb2, hLb_sp, hSb1_c, hS1, hS2⟩
      rcases discrete_ivt_sorted hLc_sort hgapC (k := kc) (by clear * - hkc_lt; omega) le_rfl le_rfl
          (minSum_le_maxSum hLc_sort (by clear * - hkc_lt; omega)) (Or.inl le_rfl) with
        ⟨Sc1, Sc2, hLc_sp, hSc1_c, hC1, hC2⟩
      exact realizable_PlaceB_no1_of_pair hd_f hfa hfb (by clear * - hw4; omega) hcard_f hb_sum hc_sum
        hb_eq hc_eq hLb_ge2 hLc_ge2 (by clear * - hkc_eq hkc1; omega) hLb_sp hSb1_c hLc_sp hSc1_c
        (by clear * - hS1 hw4_eq hfa hs1; omega) (by clear * - hS2 hw4_eq hfa hs1; omega)
        (by clear * - hS1 hS2 hC1 hC2 hminc_eq hw4_eq hfa hs1; omega)
  · exfalso
    have hnP1' : fa + s - 1 ≤ minSum Lb (k + 1) := by
      by_contra hp1
      have hP2 : fa - 2 ≤ maxSum Lc (kc - 1) := by
        by_contra hp2; exact absurd (hP2_imp (by clear * - hp2; omega)) (by clear * - hP3; omega)
      exact hnP1 ⟨by clear * - hp1; omega, hP2, hP3⟩
    by_cases hnQ2 : fa + s - 1 ≤ minSum Lc kc
    · exact placeB_gen_cross_both_ge hfa hfb hs1 hw4 hd_f hcard_f
        hLb_sort hLc_sort hLb_ge2 hLc_ge2 hnb_eq hnc_eq hLb_sum hLc_sum
        hloop hk_lt_nb hkc_lt hkc_eq hkc1 hnP1' hnQ2
    · have hnQ3 : maxSum Lb k + w - 3 < minSum Lc kc := by
        by_contra hq3
        have hQ1 : fa + 1 ≤ maxSum Lb k + w := by
          by_contra hq1; exact absurd (hQ1_imp (by clear * - hq1; omega)) (by clear * - hq3; omega)
        exact hnQk ⟨hQ1, by clear * - hnQ2; omega, by clear * - hq3; omega⟩
      have h2w : 2 * w ≤ Lb[0]'(by omega) + 6 := by
        clear * - hnP1' hnQ3 hgc_b hcompl_b htail_b hcompl_c htail_c hLb_sum hLc_sum hnb_eq hnc_eq hcard_f hd_f hw4 hfa hfb hs1 hkc_eq hkc1 hk_lt_nb hkc_lt; omega
      have hw4_eq : w = 4 := by
        by_cases h4 : Lb[0]'(by omega) = 4
        · exact hLb0_4_imp h4
        · clear * - h2w hLb0_le4 h4 hw4; omega
      have htc_eq : maxSum Lc (Lc.length - kc) = 2 * (Lc.length - kc) := by
        by_cases hnb_gt : k + 1 < Lb.length
        · have htail_lb0 : (Lb.length - (k + 1)) * Lb[0]'(by omega) ≤ maxSum Lb (Lb.length - (k + 1)) := by
            have h1 := list_length_mul_le_sum (a := Lb[0]'(by omega)) (L := Lb.drop (k + 1)) (fun z hz => by
              rcases List.getElem_of_mem (List.mem_of_mem_drop hz) with ⟨i, hi, rfl⟩
              exact list_getElem_mono_of_pairwise hLb_sort (by omega) hi)
            simpa [maxSum, show Lb.length - (Lb.length - (k + 1)) = k + 1 by omega] using h1
          have hge1 : 1 * (Lb[0]'(by omega) - 2) ≤ (Lb.length - (k + 1)) * (Lb[0]'(by omega) - 2) :=
            Nat.mul_le_mul_right _ (by omega)
          have hmul_sub : (Lb.length - (k + 1)) * Lb[0]'(by omega) =
              2 * (Lb.length - (k + 1)) + (Lb.length - (k + 1)) * (Lb[0]'(by omega) - 2) := by
            calc (Lb.length - (k + 1)) * Lb[0]'(by omega)
                = (Lb.length - (k + 1)) * (2 + (Lb[0]'(by omega) - 2)) := by congr 1; omega
              _ = (Lb.length - (k + 1)) * 2 + (Lb.length - (k + 1)) * (Lb[0]'(by omega) - 2) := Nat.mul_add _ _ _
              _ = 2 * (Lb.length - (k + 1)) + (Lb.length - (k + 1)) * (Lb[0]'(by omega) - 2) := by rw [Nat.mul_comm _ 2]
          clear * - hw4_eq hnP1' hnQ3 hgc_b hcompl_b htail_lb0 hge1 hmul_sub hcompl_c htail_c hLb_sum hLc_sum hnb_eq hnc_eq hcard_f hd_f hfa hfb hs1 hkc_eq hkc1 hk_lt_nb hkc_lt
          omega
        · have hkb_eq : k + 1 = Lb.length := by omega
          have h1 : minSum Lb Lb.length = Lb.sum := by simp [minSum]
          rw [← hkb_eq] at h1
          clear * - hkb_eq h1 hw4_eq hnQ3 hgc_b hLb0_le4 hcompl_c htail_c hLb_sum hLc_sum hnb_eq hnc_eq hcard_f hd_f hfa hfb hs1 hkc_eq hkc1
          omega
      have hall2_c := list_all_le2_of_maxSum_eq_two_mul hLc_sort
        (fun y hy => by have := hLc_ge2 y hy; omega) (by omega) (by omega)
        (by rw [show Lc.length - (Lc.length - kc) = kc by omega]
            have := minSum_ge_two_mul hLc_ge2 (k := kc) (by omega); omega) htc_eq
      have hLc_all2 : ∀ y ∈ Lc, y = 2 := fun y hy => by have := hLc_ge2 y hy; have := hall2_c y hy; omega
      have hminc_2k : minSum Lc kc = 2 * kc := by
        have := minSum_replicate_eq (List.eq_replicate_iff.mpr ⟨rfl, hLc_all2⟩) (by omega : kc ≤ Lc.length); omega
      have hmaxc_2k : maxSum Lc (kc - 1) = 2 * (kc - 1) := by
        have := maxSum_replicate_eq (List.eq_replicate_iff.mpr ⟨rfl, hLc_all2⟩) (by omega : kc - 1 ≤ Lc.length); omega
      clear * - hP3 hnP1' hnQ2 hminc_2k hmaxc_2k hkc1; omega

/-- Crossing analyzer for `PlaceB_gen_no1`: closes locally via `PlaceB_no1` / `ModeW(w)`
    or forces `w = 4`, `Lc` all `2`s, and a constant `Lb` (`4`s with `fa % 3 = 1`, `3`s with `fa % 5 = 4`, or `fa = 4`). -/
private lemma placeB_gen_cross_solve {d fa fb s w k : ℕ} {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hfa : 4 ≤ fa) (hfb : 4 ≤ fb) (hs1 : 1 ≤ s) (hw4 : 4 ≤ w)
    (hd_f : d = fa + fb + 2 + s) (hcard_f : b.card + c.card = fa + fb + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = 3 ::ₘ 3 ::ₘ (Lc : Multiset ℕ))
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x) (hLb_le : ∀ x ∈ Lb, x ≤ w)
    (hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y) (hLc_le3 : ∀ y ∈ Lc, y ≤ 3)
    (hnb_eq : Lb.length + 3 = b.card) (hnc_eq : Lc.length + 2 = c.card)
    (hLb_sum : Lb.sum + w + 2 = d) (hLc_sum : Lc.sum + 6 = d)
    (hnb_ge : s ≤ Lb.length) (hnc_ge : s + 1 ≤ Lc.length)
    (he2_eq : e2 (Lb : Multiset ℕ) + e2 (Lc : Multiset ℕ) + w = 2 * s + 4)
    (hLc_head : Lc[0]'(by omega) = 2)
    (hgapB : maxGapOk (w - 2) Lb) (hgapC : maxGapOk 1 Lc)
    (hloop : ¬ ((∀ x ∈ Lb, x = 2) ∧ (∀ y ∈ Lc, y = 2)))
    (hk_lo : (fa - 2) - Lc.length ≤ k) (hk_hi : k < min Lb.length (fa - 2))
    (_hPk : minSum Lb k ≤ fa + s - 2 ∧ fa - 2 ≤ maxSum Lc ((fa - 2) - k) ∧
      minSum Lb k ≤ maxSum Lc ((fa - 2) - k))
    (hnQk : ¬ (fa + 1 ≤ maxSum Lb k + w ∧ minSum Lc ((fa - 2) - k) ≤ fa + s - 2 ∧
      minSum Lc ((fa - 2) - k) ≤ maxSum Lb k + w - 3))
    (hnP1 : ¬ (minSum Lb (k + 1) ≤ fa + s - 2 ∧ fa - 2 ≤ maxSum Lc ((fa - 2) - (k + 1)) ∧
      minSum Lb (k + 1) ≤ maxSum Lc ((fa - 2) - (k + 1)))) :
    (∃ x y z : Perm (Fin d),
      fullCycleType x = fb ::ₘ fa ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) ∨
    (w = 4 ∧ (∀ y ∈ Lc, y = 2) ∧
      (fa = 4 ∨ ((∀ x ∈ Lb, x = 4) ∧ fa % 3 = 1) ∨ ((∀ x ∈ Lb, x = 3) ∧ fa % 5 = 4))) := by
  have hk_lt_nb : k < Lb.length := lt_of_lt_of_le hk_hi (min_le_left _ _)
  have hk_lt_K : k < fa - 2 := lt_of_lt_of_le hk_hi (min_le_right _ _)
  clear hk_hi
  obtain ⟨kc, hkc_eq⟩ : ∃ kc, kc = (fa - 2) - k := ⟨_, rfl⟩
  have hkc1 : 1 ≤ kc := by clear * - hkc_eq hk_lt_K; omega
  have hkc_le_nc : kc ≤ Lc.length := by clear * - hkc_eq hk_lo hk_lt_K; omega
  have hkc_sub : (fa - 2) - (k + 1) = kc - 1 := by clear * - hkc_eq hk_lt_K; omega
  rw [← hkc_eq] at hnQk
  rw [hkc_sub] at hnP1
  have hkc_lt : kc < Lc.length := by
    by_contra hge
    have hkc_all : kc = Lc.length := by clear * - hkc_le_nc hge; omega
    have hcompl := minSum_add_maxSum_compl Lb (k := k + 1) (by clear * - hk_lt_nb; omega)
    have htail := maxSum_ge_two_mul hLb_ge2 (k := Lb.length - (k + 1)) (by clear * - hk_lt_nb; omega)
    have hLc_m1 : maxSum Lc (Lc.length - 1) = Lc.sum - 2 := by
      have h0 := minSum_add_maxSum_compl Lc (k := 1) (by clear * - hnc_ge hs1; omega)
      have h1 : minSum Lc 1 = 2 := by
        have htk := List.take_succ_eq_append_getElem (l := Lc) (i := 0) (by clear * - hnc_ge hs1; omega)
        simp only [minSum, htk, List.take_zero, List.nil_append, List.sum_singleton]
        exact hLc_head
      rw [h1] at h0; clear * - h0; omega
    apply hnP1
    rw [hkc_all, hLc_m1]
    clear * - hcompl htail hLb_sum hLc_sum hnb_eq hnc_eq hcard_f hd_f hfa hfb hw4 hs1 hkc_all hkc_eq hkc1 hk_lt_nb
    exact ⟨by omega, by omega, by omega⟩
  have hPB_at_max : ∀ (hlo : fa ≤ maxSum Lb k + w) (hhi : maxSum Lb k + w ≤ fa + s)
      (hc1 : minSum Lc kc ≤ maxSum Lb k + w - 1) (hc2 : maxSum Lb k + w - 1 ≤ maxSum Lc kc),
      ∃ x y z : Perm (Fin d),
        fullCycleType x = fb ::ₘ fa ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro hlo hhi hc1 hc2
    rcases discrete_ivt_sorted hLb_sort hgapB (k := k) (by clear * - hk_lt_nb; omega) le_rfl
        (minSum_le_maxSum hLb_sort (by clear * - hk_lt_nb; omega)) le_rfl (Or.inr (Or.inl le_rfl)) with
      ⟨Sb1, Sb2, hLb_sp, hSb1_c, hS1, hS2⟩
    rcases discrete_ivt_sorted hLc_sort hgapC (k := kc) (by clear * - hkc_lt; omega) le_rfl hc1 hc2
        (Or.inr (Or.inr (by omega))) with ⟨Sc1, Sc2, hLc_sp, hSc1_c, hC1, hC2⟩
    exact realizable_PlaceB_no1_of_pair hd_f hfa hfb (by clear * - hw4; omega) hcard_f hb_sum hc_sum
      hb_eq hc_eq hLb_ge2 hLc_ge2 (by clear * - hkc_eq hkc1; omega) hLb_sp hSb1_c hLc_sp hSc1_c
      (by clear * - hS1 hS2 hlo; omega) (by clear * - hS1 hS2 hhi; omega)
      (by clear * - hS1 hS2 hC1 hC2 hw4; omega)
  have hMW_at_max : ∀ (hLc_all2 : ∀ y ∈ Lc, y = 2)
      (hlo : fa + 1 ≤ maxSum Lb k + w) (hhi : maxSum Lb k + w ≤ fa + s + 1)
      (heq_sc : maxSum Lb k + w = 2 * (kc + 1)),
      ∃ x y z : Perm (Fin d),
        fullCycleType x = fb ::ₘ fa ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro hLc_all2 hlo hhi heq_sc
    rcases discrete_ivt_sorted hLb_sort hgapB (k := k) (by clear * - hk_lt_nb; omega) le_rfl
        (minSum_le_maxSum hLb_sort (by clear * - hk_lt_nb; omega)) le_rfl (Or.inr (Or.inl le_rfl)) with
      ⟨Sb1, Sb2, hLb_sp, hSb1_c, hS1, hS2⟩
    have hLc_rep : (Lc : Multiset ℕ) = Multiset.replicate Lc.length 2 := by
      have h := Multiset.eq_replicate_card.mpr (fun y hy => hLc_all2 y (Multiset.mem_coe.mp hy))
      simpa using h
    set Lc_mw : List ℕ := 3 :: Lc
    have hc_mw : c = 3 ::ₘ (Lc_mw : Multiset ℕ) := by simpa [Lc_mw] using hc_eq
    set Sc1 : Multiset ℕ := Multiset.replicate (kc + 1) 2
    set Sc2 : Multiset ℕ := 3 ::ₘ Multiset.replicate (Lc.length - (kc + 1)) 2
    have hSc_sp : (Lc_mw : Multiset ℕ) = Sc1 + Sc2 := by
      change 3 ::ₘ (Lc : Multiset ℕ) = Sc1 + Sc2
      rw [hLc_rep]
      have hrep : Multiset.replicate (kc + 1) 2 + Multiset.replicate (Lc.length - (kc + 1)) 2 =
          Multiset.replicate Lc.length 2 := by
        rw [← Multiset.replicate_add]; congr 1; clear * - hkc_lt; omega
      calc 3 ::ₘ Multiset.replicate Lc.length 2
          = 3 ::ₘ (Multiset.replicate (kc + 1) 2 + Multiset.replicate (Lc.length - (kc + 1)) 2) := by rw [hrep]
        _ = Sc1 + Sc2 := by simp only [Sc1, Sc2, ← Multiset.singleton_add]; abel
    exact realizable_ModeW_w2eq1 (kb := k) (kc := kc + 1) hd_f hfa hfb (by clear * - hw4; omega) le_rfl hcard_f hb_sum hc_sum
      hb_eq hc_mw (fun x hx => by have := hLb_ge2 x hx; omega)
      (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; omega; exact hLc_ge2 y hy')
      (by clear * - hkc_eq hkc1 hfa; omega) (by omega) hSc_sp (by simp [Sc1]) hLb_sp hSb1_c
      (by simp [Sc1]; clear * - heq_sc hlo; omega) (by simp [Sc1]; clear * - heq_sc hhi; omega)
      (by simp [Sc1]; clear * - hS1 hS2 heq_sc; omega)
      (Or.inl hw4) (Or.inr (Or.inl (Multiset.mem_cons_self 3 _)))
  have hLb0_ge2 : 2 ≤ Lb[0]'(by omega) := hLb_ge2 _ (List.getElem_mem (by omega))
  have hLb0_le_w : Lb[0]'(by omega) ≤ w := hLb_le _ (List.getElem_mem (by omega))
  have hLb0_le4 : Lb[0]'(by omega) ≤ 4 := by
    have hge_all : ∀ x ∈ (Lb : Multiset ℕ), Lb[0]'(by omega) ≤ x := fun x hx => by
      rcases List.getElem_of_mem (Multiset.mem_coe.mp hx) with ⟨i, hi, rfl⟩
      exact list_getElem_mono_of_pairwise hLb_sort (by omega) hi
    have hsum_ge := multiset_sum_ge_mul_card hge_all
    have he2_lb : Lb.length * (Lb[0]'(by omega) - 2) ≤ e2 (Lb : Multiset ℕ) := by
      have he := e2_add_two_card (m := (Lb : Multiset ℕ)) (fun x hx => by have := hLb_ge2 x (Multiset.mem_coe.mp hx); omega)
      have hc1_0 : (Lb : Multiset ℕ).count 1 = 0 := Multiset.count_eq_zero.mpr fun h => by
        have := hLb_ge2 1 (Multiset.mem_coe.mp h); omega
      rw [hc1_0, Multiset.coe_card, Multiset.sum_coe] at he
      rw [Multiset.coe_card, Multiset.sum_coe] at hsum_ge
      rw [Nat.mul_sub_left_distrib]
      clear * - he hsum_ge; omega
    by_contra hgt
    have h3 : 3 * Lb.length ≤ e2 (Lb : Multiset ℕ) := by
      have : Lb.length * 3 ≤ Lb.length * (Lb[0]'(by omega) - 2) := Nat.mul_le_mul_left _ (by omega)
      clear * - this he2_lb; omega
    clear * - h3 he2_eq hnb_ge hw4 hs1 hLb0_le_w hgt; omega
  have hLb0_4_imp : Lb[0]'(by omega) = 4 → w = 4 := fun h4 => by
    have hge4 : ∀ z ∈ (Lb : Multiset ℕ), 4 ≤ z := fun z hz => by
      rcases List.getElem_of_mem (Multiset.mem_coe.mp hz) with ⟨j, hj, rfl⟩
      have := list_getElem_mono_of_pairwise hLb_sort (i := 0) (j := j) (by omega) hj; omega
    have he2_lb : 2 * Lb.length ≤ e2 (Lb : Multiset ℕ) := by
      have := e2_ge_two_mul_card_of_ge4 hge4; simpa using this
    clear * - he2_lb he2_eq hnb_ge hw4; omega
  have hgc_b := minSum_succ_le_maxSum_add_head hLb_sort (k := k) (by clear * - hk_lt_nb; omega)
  have hgc_c : minSum Lc kc ≤ maxSum Lc (kc - 1) + 2 := by
    have h := minSum_succ_le_maxSum_add_head hLc_sort (k := kc - 1) (by clear * - hkc1 hkc_lt; omega)
    rw [hLc_head] at h
    rwa [show kc - 1 + 1 = kc by clear * - hkc1; omega] at h
  have hmax_b2 := maxSum_ge_two_mul hLb_ge2 (k := k) (by clear * - hk_lt_nb; omega)
  have hmin_b1_2 := minSum_ge_two_mul hLb_ge2 (k := k + 1) (by clear * - hk_lt_nb; omega)
  have hmin_c2 := minSum_ge_two_mul hLc_ge2 (k := kc) (by clear * - hkc_lt; omega)
  have hmax_c1_2 := maxSum_ge_two_mul hLc_ge2 (k := kc - 1) (by clear * - hkc_lt; omega)
  have hQ1_imp : maxSum Lb k + w < fa + 1 → maxSum Lb k + w - 3 < minSum Lc kc := fun hq1 => by
    clear * - hq1 hmax_b2 hmin_c2 hw4 hkc_eq hk_lt_K; omega
  have hP2_imp : maxSum Lc (kc - 1) < fa - 2 → maxSum Lc (kc - 1) < minSum Lb (k + 1) := fun hp2 => by
    clear * - hp2 hmax_c1_2 hmin_b1_2 hkc_eq hk_lt_K; omega
  by_cases hQ3P3 : maxSum Lb k + w - 3 < minSum Lc kc ∧ maxSum Lc (kc - 1) < minSum Lb (k + 1)
  · rcases hQ3P3 with ⟨hnQ3, hnP3⟩
    have hcompl_b := minSum_add_maxSum_compl Lb (k := k + 1) (by clear * - hk_lt_nb; omega)
    have htail_b := maxSum_ge_two_mul hLb_ge2 (k := Lb.length - (k + 1)) (by clear * - hk_lt_nb; omega)
    have hcompl_c := minSum_add_maxSum_compl Lc (k := kc) (by clear * - hkc_lt; omega)
    have htail_c := maxSum_ge_two_mul hLc_ge2 (k := Lc.length - kc) (by clear * - hkc_lt; omega)
    have hminc_le_s : minSum Lc kc ≤ fa + s - 1 := by
      clear * - hnP3 hgc_c hcompl_b htail_b hcompl_c htail_c hLb_sum hLc_sum hnb_eq hnc_eq hcard_f hd_f hw4 hfa hfb hs1 hkc_eq hkc1 hk_lt_nb hkc_lt; omega
    by_cases hcase1 : minSum Lc kc = maxSum Lb k + w - 1
    · have hmaxb_lo : fa ≤ maxSum Lb k + w := by
        clear * - hcase1 hmax_b2 hmin_c2 hw4 hfa hkc_eq hk_lt_K; omega
      exact Or.inl (hPB_at_max hmaxb_lo (by clear * - hcase1 hminc_le_s hw4; omega)
        (by clear * - hcase1; omega)
        (by have := minSum_le_maxSum hLc_sort (k := kc) (by clear * - hkc_lt; omega); clear * - hcase1 this; omega))
    by_cases hcase2 : minSum Lc kc = maxSum Lb k + w - 2
    · have hmaxb_lo : fa ≤ maxSum Lb k + w := by
        clear * - hcase2 hmax_b2 hmin_c2 hw4 hfa hkc_eq hk_lt_K; omega
      by_cases hlt_c : minSum Lc kc < maxSum Lc kc
      · by_cases hminc_s2 : minSum Lc kc ≤ fa + s - 2
        · exact Or.inl (hPB_at_max hmaxb_lo (by clear * - hcase2 hminc_s2 hw4; omega)
            (by clear * - hcase2 hw4; omega) (by clear * - hcase2 hlt_c hw4; omega))
        · have hminc_eq : minSum Lc kc = fa + s - 1 := by clear * - hminc_le_s hminc_s2; omega
          have hw_le5 : w ≤ 5 := by
            clear * - hminc_eq hnP3 hgc_c hcompl_b htail_b hcompl_c htail_c hLb_sum hLc_sum hnb_eq hnc_eq hcard_f hd_f hw4 hfa hfb hs1 hkc_eq hkc1 hk_lt_nb hkc_lt; omega
          have hw_eq4 : w = 4 := by
            by_contra hne4
            have hw5 : w = 5 := by clear * - hw4 hw_le5 hne4; omega
            have htail_c_eq : maxSum Lc (Lc.length - kc) = 2 * (Lc.length - kc) := by
              clear * - hw5 hminc_eq hnP3 hgc_c hcompl_b htail_b hcompl_c htail_c hLb_sum hLc_sum hnb_eq hnc_eq hcard_f hd_f hfa hfb hs1 hkc_eq hkc1 hk_lt_nb hkc_lt; omega
            have hall2_c := list_all_le2_of_maxSum_eq_two_mul hLc_sort
              (fun y hy => by have := hLc_ge2 y hy; omega) (by omega) (by omega)
              (by rw [show Lc.length - (Lc.length - kc) = kc by omega]
                  have := minSum_ge_two_mul hLc_ge2 (k := kc) (by omega); omega) htail_c_eq
            have hLc_all2 : ∀ y ∈ Lc, y = 2 := fun y hy => by have := hLc_ge2 y hy; have := hall2_c y hy; omega
            have hmin_eq := minSum_replicate_eq (List.eq_replicate_iff.mpr ⟨rfl, hLc_all2⟩) (by omega : kc ≤ Lc.length)
            have hmax_eq := maxSum_replicate_eq (List.eq_replicate_iff.mpr ⟨rfl, hLc_all2⟩) (by omega : kc ≤ Lc.length)
            clear * - hlt_c hmin_eq hmax_eq; omega
          by_cases hmb1_hi : fa + s - 1 ≤ minSum Lb (k + 1)
          · exact False.elim (placeB_gen_cross_both_ge hfa hfb hs1 hw4 hd_f hcard_f
              hLb_sort hLc_sort hLb_ge2 hLc_ge2 hnb_eq hnc_eq hLb_sum hLc_sum
              hloop hk_lt_nb hkc_lt hkc_eq hkc1 hmb1_hi (by clear * - hminc_eq; omega))
          have hminb1_eq : minSum Lb (k + 1) = fa + s - 2 := by
            clear * - hmb1_hi hminc_eq hnP3 hgc_c; omega
          have hnb_gt : k + 1 < Lb.length := by
            by_contra hge
            have hkb_eq : k + 1 = Lb.length := by omega
            have h1 : minSum Lb Lb.length = Lb.sum := by simp [minSum]
            rw [← hkb_eq] at h1
            clear * - h1 hminb1_eq hLb_sum hw_eq4 hd_f hfa hfb hs1; omega
          have htail_ex : maxSum Lb (Lb.length - (k + 1)) - 2 * (Lb.length - (k + 1)) +
              (maxSum Lc (Lc.length - kc) - 2 * (Lc.length - kc)) ≤ 1 := by
            clear * - hw_eq4 hminc_eq hminb1_eq hcompl_b htail_b hcompl_c htail_c hLb_sum hLc_sum hnb_eq hnc_eq hcard_f hd_f hfa hfb hs1 hkc_eq hkc1 hk_lt_nb hkc_lt; omega
          have hLb_le3 := placeB_gen_cross_tail_le3 hLb_sort hLb_ge2
            (fun x hx => by have := hLb_le x hx; omega) hnb_gt htail_ex
          have hgapB1 : maxGapOk 1 Lb := by
            simpa using maxGapOk_of_ge2_le (M := 3) (by omega) (fun x hx => ⟨hLb_ge2 x hx, hLb_le3 x hx⟩)
          have hminb_le : minSum Lb k ≤ fa + s - 4 := by
            have hsucc : minSum Lb (k + 1) = minSum Lb k + Lb[k]'hk_lt_nb := by
              simp only [minSum, List.take_succ_eq_append_getElem hk_lt_nb, List.sum_append, List.sum_singleton]
            have hge2 := hLb_ge2 _ (List.getElem_mem hk_lt_nb)
            clear * - hsucc hge2 hminb1_eq; omega
          rcases discrete_ivt_sorted hLb_sort hgapB1 (k := k) (by clear * - hk_lt_nb; omega) le_rfl hminb_le
              (by clear * - hcase2 hminc_eq hw_eq4; omega) (Or.inr (Or.inr (by omega))) with
            ⟨Sb1, Sb2, hLb_sp, hSb1_c, hS1, hS2⟩
          rcases discrete_ivt_sorted hLc_sort hgapC (k := kc) (by clear * - hkc_lt; omega) le_rfl le_rfl
              (minSum_le_maxSum hLc_sort (by clear * - hkc_lt; omega)) (Or.inl le_rfl) with
            ⟨Sc1, Sc2, hLc_sp, hSc1_c, hC1, hC2⟩
          exact Or.inl (realizable_PlaceB_no1_of_pair hd_f hfa hfb (by clear * - hw4; omega) hcard_f hb_sum hc_sum
            hb_eq hc_eq hLb_ge2 hLc_ge2 (by clear * - hkc_eq hkc1; omega) hLb_sp hSb1_c hLc_sp hSc1_c
            (by clear * - hS1 hw_eq4 hfa hs1; omega) (by clear * - hS2 hw_eq4 hfa hs1; omega)
            (by clear * - hS1 hS2 hC1 hC2 hminc_eq hw_eq4 hfa hs1; omega))
      · have hLc_eq_m : minSum Lc kc = maxSum Lc kc := by
          have := minSum_le_maxSum hLc_sort (k := kc) (by clear * - hkc_lt; omega); clear * - hlt_c this; omega
        have hLc_all2 : ∀ y ∈ Lc, y = 2 := fun y hy => by
          have := list_all_eq_of_minSum_eq_maxSum hLc_sort hkc1 hkc_lt hLc_eq_m y hy
          rwa [hLc_head] at this
        have hminc_2k : minSum Lc kc = 2 * kc := by
          have := minSum_replicate_eq (List.eq_replicate_iff.mpr ⟨rfl, hLc_all2⟩) (by omega : kc ≤ Lc.length); omega
        exact Or.inl (hMW_at_max hLc_all2
          (by clear * - hcase2 hminc_2k hmax_b2 hw4 hfa hkc_eq hk_lt_K; omega)
          (by clear * - hcase2 hminc_le_s hw4; omega)
          (by clear * - hcase2 hminc_2k hw4; omega))
    · exact Or.inr (placeB_gen_cross_case3 hfa hw4 hLb_sort hLc_sort hLb_ge2 hLb_le hLc_ge2 hLc_le3
        hLb_sum hLc_sum hnb_ge hnc_ge he2_eq hLc_head hk_lt_nb hkc_eq hkc1 hkc_lt hLb0_le4 hgc_b hgc_c
        (by clear * - hnQ3 hcase1 hcase2 hw4; omega) hnP3)
  · have hQ3_or_P3 : minSum Lc kc ≤ maxSum Lb k + w - 3 ∨ minSum Lb (k + 1) ≤ maxSum Lc (kc - 1) := by
      by_contra h; push Not at h; exact hQ3P3 h
    exact Or.inl (placeB_gen_cross_not_Q3P3 hfa hfb hs1 hw4 hd_f hcard_f hb_sum hc_sum hb_eq hc_eq
      hLb_sort hLc_sort hLb_ge2 hLb_le hLc_ge2 hnb_eq hnc_eq hLb_sum hLc_sum hgapC hloop
      hk_lt_nb hkc_eq hkc1 hkc_lt hLb0_ge2 hLb0_le4 hLb0_4_imp hgc_b hgc_c hQ1_imp hP2_imp hnQk hnP1 hQ3_or_P3)

/-- Theorem 3B (`v = 3, w ≥ 4`): 100% zero-GCD realizability for all `d ≥ 10` using
    `realizable_c_v2k_Mdelta` (`c.count 3 = 1`), `realizable_b_2s4_2r11_c_33_2k` (`Loop433`),
    `realizable_PlaceB_gen_no1_of_pair` (`t/q`), and local crossing closers `PlaceB_no1` + `ModeW(w)`. -/
private theorem realizable_h3_b1eq2_v3 {d q t s w : ℕ} {b c : Multiset ℕ}
    (hq4 : 4 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s) (hw4 : 4 ≤ w)
    (hd : d = t + q + 2 + s)
    (hb : Branch d b) (hc : Branch d c)
    (hb_ge : s + 3 ≤ b.card) (hc_ge : s + 3 ≤ c.card)
    (hcard : b.card + c.card = t + q + 1)
    (hb1 : b.count 1 = 2) (h1nc : 1 ∉ c)
    (hw_in : w ∈ b) (hb_max : ∀ x ∈ b, x ≤ w)
    (hc3 : 3 ∈ c) (hc_max : ∀ y ∈ c, y ≤ 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_pos : ∀ x ∈ b, 1 ≤ x := fun x hx => hb.1 x hx
  have hc_ge2 : ∀ y ∈ c, 2 ≤ y := fun y hy => by
    have h1 := hc.1 y hy; have hne : y ≠ 1 := fun h => h1nc (h ▸ hy); omega
  have hex := excess_sum_eq_p2 hd hcard hb.2.1 hc.2.1 (fun x hx => hb_pos x hx) hc_ge2
  rw [hb1] at hex
  by_cases hc3_1 : c.count 3 = 1
  · set c_rem := c.erase 3
    have hc_eq : c = 3 ::ₘ c_rem := (Multiset.cons_erase hc3).symm
    have hcrem_all2 : ∀ y ∈ c_rem, y = 2 := fun y hy => by
      have hyc : y ∈ c := Multiset.mem_of_mem_erase hy
      have hge2 := hc_ge2 y hyc; have hle3 := hc_max y hyc
      by_contra hne
      have hy3 : y = 3 := by omega
      subst hy3
      have hcnt := Multiset.count_pos.mpr hy
      rw [show c_rem.count 3 = c.count 3 - 1 by exact Multiset.count_erase_self 3 c] at hcnt
      omega
    have hcrem_rep : c_rem = Multiset.replicate c_rem.card 2 := Multiset.eq_replicate_card.mpr hcrem_all2
    have hc_rep : c = 3 ::ₘ Multiset.replicate c_rem.card 2 := by rw [hc_eq]; congr 1
    have hccard : c.card = c_rem.card + 1 := by rw [hc_rep]; simp
    have hcsum : 3 + 2 * c_rem.card = d := by
      have := congrArg Multiset.sum hc_rep; simp [hc.2.1] at this; omega
    rw [hc_rep]
    exact realizable_c_v2k_Mdelta hq4 hqt le_rfl (by omega) (by omega) hd hw_in
      (Or.inr fun y hy _ => by
        have hyb : y ∈ b := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hy)
        have := hb_max y hyb; omega)
      hb_pos hb.2.1 hb1 (by omega) hcsum
  have hc3_ge2 : 2 ≤ c.count 3 := by have := Multiset.count_pos.mpr hc3; omega
  have h1b : 1 ∈ b := Multiset.count_pos.mp (by omega)
  have h1_in_ew : 1 ∈ b.erase w := (Multiset.mem_erase_of_ne (by omega)).mpr h1b
  have h1_in_ew1 : 1 ∈ (b.erase w).erase 1 := by
    rw [← Multiset.count_pos, Multiset.count_erase_self, Multiset.count_erase_of_ne (by omega)]; omega
  set mb := ((b.erase w).erase 1).erase 1
  have hb_sp_m : b = w ::ₘ 1 ::ₘ 1 ::ₘ mb := by
    dsimp only [mb]
    rw [Multiset.cons_erase h1_in_ew1, Multiset.cons_erase h1_in_ew, Multiset.cons_erase hw_in]
  have h3_in_e3 : 3 ∈ c.erase 3 := mem_erase_of_count_ge2 hc3_ge2
  set mc := (c.erase 3).erase 3
  have hc_sp_m : c = 3 ::ₘ 3 ::ₘ mc := by
    dsimp only [mc]; rw [Multiset.cons_erase h3_in_e3, Multiset.cons_erase hc3]
  set Lb : List ℕ := mb.sort (· ≤ ·)
  set Lc : List ℕ := mc.sort (· ≤ ·)
  have hLb_coe : (Lb : Multiset ℕ) = mb := Multiset.sort_eq mb (· ≤ ·)
  have hLc_coe : (Lc : Multiset ℕ) = mc := Multiset.sort_eq mc (· ≤ ·)
  have hLb_sort : Lb.Pairwise (· ≤ ·) := Multiset.pairwise_sort mb (· ≤ ·)
  have hLc_sort : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort mc (· ≤ ·)
  have hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ) := by rw [hLb_coe]; exact hb_sp_m
  have hc_eq : c = 3 ::ₘ 3 ::ₘ (Lc : Multiset ℕ) := by rw [hLc_coe]; exact hc_sp_m
  have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx => by
    have hxm : x ∈ mb := hLb_coe ▸ Multiset.mem_coe.mp hx
    have hxb : x ∈ b := hb_sp_m ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hxm))
    have hpos := hb_pos x hxb
    by_contra hlt
    have hx1 : x = 1 := by omega
    subst hx1
    have hc1 := congrArg (Multiset.count 1) hb_sp_m
    rw [Multiset.count_cons_of_ne (by omega), Multiset.count_cons_self, Multiset.count_cons_self] at hc1
    have hpos1 := Multiset.count_pos.mpr hxm; omega
  have hLb_le : ∀ x ∈ Lb, x ≤ w := fun x hx =>
    hb_max x (hb_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx))))
  have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy =>
    hc_ge2 y (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)))
  have hLc_le3 : ∀ y ∈ Lc, y ≤ 3 := fun y hy =>
    hc_max y (hc_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)))
  have hnb_eq : Lb.length + 3 = b.card := by have := congrArg Multiset.card hb_eq; simp at this; omega
  have hnc_eq : Lc.length + 2 = c.card := by have := congrArg Multiset.card hc_eq; simp at this; omega
  have hLb_sum : Lb.sum + w + 2 = d := by have := congrArg Multiset.sum hb_eq; simp [hb.2.1] at this; omega
  have hLc_sum : Lc.sum + 6 = d := by have := congrArg Multiset.sum hc_eq; simp [hc.2.1] at this; omega
  have hnb_ge : s ≤ Lb.length := by omega
  have hnc_ge : s + 1 ≤ Lc.length := by omega
  have he2_eq : e2 (Lb : Multiset ℕ) + e2 (Lc : Multiset ℕ) + w = 2 * s + 4 := by
    have he1 : e2 b = (w - 2) + e2 (Lb : Multiset ℕ) := by
      rw [hb_eq, e2_cons, e2_cons, e2_cons]; omega
    have he2 : e2 c = 2 + e2 (Lc : Multiset ℕ) := by
      rw [hc_eq, e2_cons, e2_cons]; omega
    omega
  have h2_in_Lc : 2 ∈ Lc := by
    by_contra h2n
    have hall3 : ∀ y ∈ c, 3 ∣ y := fun y hy => by
      have hge := hc_ge2 y hy; have hle := hc_max y hy
      by_cases hy3 : y = 3
      · rw [hy3]
      · exfalso
        have hy2 : y = 2 := by omega
        subst hy2
        have : 2 ∈ mc := by
          rcases Multiset.mem_cons.mp (hc_sp_m ▸ hy) with h0 | h1
          · omega
          · rcases Multiset.mem_cons.mp h1 with h0 | h2'
            · omega
            · exact h2'
        exact h2n (Multiset.mem_coe.mp (hLc_coe.symm ▸ this))
    have h3dvd : 3 ∣ c.gcd := Multiset.dvd_gcd.mpr hall3
    rw [hc.2.2.2] at h3dvd; omega
  have hLc_head : Lc[0]'(by omega) = 2 := by
    have hge := hLc_ge2 (Lc[0]'(by omega)) (List.getElem_mem _)
    rcases List.getElem_of_mem h2_in_Lc with ⟨i, hi, hi2⟩
    have hle := list_getElem_mono_of_pairwise hLc_sort (i := 0) (j := i) (by omega) hi
    omega
  have hgapB : maxGapOk (w - 2) Lb :=
    maxGapOk_of_ge2_le (by omega) (fun x hx => ⟨hLb_ge2 x hx, hLb_le x hx⟩)
  have hgapC : maxGapOk 1 Lc := by
    simpa using maxGapOk_of_ge2_le (M := 3) (by omega) (fun y hy => ⟨hLc_ge2 y hy, hLc_le3 y hy⟩)
  by_cases hloop : (∀ x ∈ Lb, x = 2) ∧ (∀ y ∈ Lc, y = 2)
  · have hLb_rep : (Lb : Multiset ℕ) = Multiset.replicate Lb.length 2 := by
      have h := Multiset.eq_replicate_card.mpr (fun x hx => hloop.1 x (Multiset.mem_coe.mp hx))
      simpa using h
    have hLc_rep : (Lc : Multiset ℕ) = Multiset.replicate Lc.length 2 := by
      have h := Multiset.eq_replicate_card.mpr (fun y hy => hloop.2 y (Multiset.mem_coe.mp hy))
      simpa using h
    have hLb_s2 : Lb.sum = 2 * Lb.length := by
      have := congrArg Multiset.sum hLb_rep; simp at this; omega
    have hLc_s2 : Lc.sum = 2 * Lc.length := by
      have := congrArg Multiset.sum hLc_rep; simp at this; omega
    have hw_eq : w = 2 * s + 4 := by omega
    rw [hb_eq, hc_eq, hLb_rep, hLc_rep, hw_eq]
    have hres := realizable_b_2s4_2r11_c_33_2k (r := Lb.length) (k := Lc.length)
      hq4 hqt (by omega) hd (by omega) (by omega)
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, hfx, ?_, hfz, hxyz, htr⟩
    rw [hfy]; simp only [← Multiset.singleton_add]; abel
  have ht4 : 4 ≤ t := le_trans hq4 hqt
  have hd_q : d = q + t + 2 + s := by clear * - hd; omega
  have hcard_q : b.card + c.card = q + t + 1 := by clear * - hcard; omega
  rcases placeB_gen_no1_or_cross ht4 hq4 hs1 hw4 hd hcard hb.2.1 hc.2.1
      hb_eq hc_eq hLb_sort hLc_sort hLb_ge2 hLc_ge2 hnb_eq hnc_eq hLb_sum hLc_sum hgapB hgapC with
    hsol | ⟨kt, hkt1, hkt2, hPt, hnQt, hnP1t⟩
  · rcases hsol with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩
  rcases placeB_gen_no1_or_cross hq4 ht4 hs1 hw4 hd_q hcard_q hb.2.1 hc.2.1
      hb_eq hc_eq hLb_sort hLc_sort hLb_ge2 hLc_ge2 hnb_eq hnc_eq hLb_sum hLc_sum hgapB hgapC with
    hsol | ⟨kq, hkq1, hkq2, hPq, hnQq, hnP1q⟩
  · exact hsol
  rcases placeB_gen_cross_solve ht4 hq4 hs1 hw4 hd hcard hb.2.1 hc.2.1
      hb_eq hc_eq hLb_sort hLc_sort hLb_ge2 hLb_le hLc_ge2 hLc_le3 hnb_eq hnc_eq hLb_sum hLc_sum
      hnb_ge hnc_ge he2_eq hLc_head hgapB hgapC hloop hkt1 hkt2 hPt hnQt hnP1t with
    hsol | ⟨hw4_eq, hLc_all2, hres_t⟩
  · rcases hsol with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩
  rcases placeB_gen_cross_solve hq4 ht4 hs1 hw4 hd_q hcard_q hb.2.1 hc.2.1
      hb_eq hc_eq hLb_sort hLc_sort hLb_ge2 hLb_le hLc_ge2 hLc_le3 hnb_eq hnc_eq hLb_sum hLc_sum
      hnb_ge hnc_ge he2_eq hLc_head hgapB hgapC hloop hkq1 hkq2 hPq hnQq hnP1q with
    hsol | ⟨_, _, hres_q⟩
  · exact hsol
  exfalso
  have hLc_s2 : Lc.sum = 2 * Lc.length := by
    have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun y hy => hLc_all2 y (Multiset.mem_coe.mp hy)))
    simp at this; omega
  rcases hres_t with ht4_eq | ⟨hLb4, ht3⟩ | ⟨hLb3, ht5⟩
  · clear * - ht4_eq hq4 hqt hs1 hnb_ge hnc_ge hnb_eq hnc_eq hcard hd hLc_sum hLc_s2; omega
  · have hLb_s4 : Lb.sum = 4 * Lb.length := by
      have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun x hx => hLb4 x (Multiset.mem_coe.mp hx)))
      simp at this; omega
    have hq3 : q % 3 = 1 := by
      rcases hres_q with hq4_eq | ⟨_, hq3⟩ | ⟨hLb3, _⟩
      · omega
      · exact hq3
      · exfalso
        have h4 := hLb4 (Lb[0]'(by omega)) (List.getElem_mem (by omega))
        have h3 := hLb3 (Lb[0]'(by omega)) (List.getElem_mem (by omega)); omega
    clear * - hLb_s4 hLc_s2 hLb_sum hLc_sum hnb_eq hnc_eq hcard hw4_eq ht3 hq3; omega
  · have hLb_s3 : Lb.sum = 3 * Lb.length := by
      have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun x hx => hLb3 x (Multiset.mem_coe.mp hx)))
      simp at this; omega
    have hq5 : q % 5 = 4 := by
      rcases hres_q with hq4_eq | ⟨hLb4, _⟩ | ⟨_, hq5⟩
      · omega
      · exfalso
        have h4 := hLb4 (Lb[0]'(by omega)) (List.getElem_mem (by omega))
        have h3 := hLb3 (Lb[0]'(by omega)) (List.getElem_mem (by omega)); omega
      · exact hq5
    clear * - hLb_s3 hLc_s2 hLb_sum hLc_sum hnb_eq hnc_eq hcard hw4_eq ht5 hq5; omega

/-! ### Section 3C: Unified Theorem 3CD-Even (`w ≥ 3, v ≥ 4`, all-even `Lb` and `Lc`) -/

private theorem solution_impl : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro d _ a b c ha hb hc ha4 hab hac hsum_c _ _ hr3 _ _ ha2 h3na ⟨_, h1nc⟩ hbig hb1 hc_le3 _ _ _ _
  rcases a_split_p2_ge4 ha ha4 hr3 ha2 h3na with ⟨q, t, s, hq4, hqt, hs1, ha_eq, hd_eq, ha_card⟩
  have hb_ge : s + 3 ≤ b.card := by omega
  have hc_ge : s + 3 ≤ c.card := by omega
  have hcard : b.card + c.card = t + q + 1 := by omega
  have hd : d = t + q + 2 + s := by omega
  have hb_ne : b ≠ 0 := by intro h; rw [h] at hb_ge; simp at hb_ge
  have hex_max : ∀ m : Multiset ℕ, m ≠ 0 → ∃ u ∈ m, ∀ x ∈ m, x ≤ u := by
    intro m; induction m using Multiset.induction_on with
    | empty => intro h; exact (h rfl).elim
    | cons a s ih =>
      intro _
      by_cases hs0 : s = 0
      · subst hs0; exact ⟨a, Multiset.mem_cons_self _ _, fun x hx => by simp at hx; omega⟩
      · rcases ih hs0 with ⟨u, hu, hmax⟩
        by_cases hau : a ≤ u
        · exact ⟨u, Multiset.mem_cons_of_mem hu, fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ hau) (hmax x)⟩
        · exact ⟨a, Multiset.mem_cons_self _ _, fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ le_rfl) (fun h => le_trans (hmax x h) (by omega))⟩
  rcases hex_max b hb_ne with ⟨w, hw_in, hb_max⟩
  rcases hbig with ⟨w0, hw0_in, v0, hv0_in, hw0_3, hv0_3, hwv0⟩
  have hv0_eq : v0 = 3 := by have := hc_le3 v0 hv0_in; omega
  have hw4 : 4 ≤ w := by have := hb_max w0 hw0_in; omega
  rcases realizable_h3_b1eq2_v3 hq4 hqt hs1 hw4 hd hb hc hb_ge hc_ge hcard hb1 h1nc
      hw_in hb_max (hv0_eq ▸ hv0_in) hc_le3 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hfx, ha_eq], hfy, hfz, hxyz, htr⟩

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1.solution_impl
