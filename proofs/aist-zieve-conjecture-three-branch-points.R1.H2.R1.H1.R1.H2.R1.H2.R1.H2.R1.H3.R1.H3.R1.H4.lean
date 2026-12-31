import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

-- Proof of H3.R1.H3.R1.H4 (b.count 1 = 2, max(c) >= 5, has odd remaining entry)
-- Credit: @pokemonlover1234
--
-- Proves genus-0 r(a) = 3 one-sided-leaf p = 2, b.count 1 = 2, max(c) >= 5 with at least one odd remaining non-leaf entry.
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

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

/-- Excess above 2: `e2 m = ∑ (x - 2)` over `x ∈ m`. -/
private def e2 (m : Multiset ℕ) : ℕ := (m.map (fun x => x - 2)).sum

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

private lemma list_length_mul_le_sum {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, a ≤ x) :
    L.length * a ≤ L.sum := by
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

/-- Induction helper for `multiTree_edge_22_of_odd_twos`: constructs a marked `(2, 2)` edge
    together with a disjoint white `(2m + 1)`-cycle incident to the big face. -/
private lemma multiTree_edge_22_odd_aux :
    ∀ (m : ℕ) {d : ℕ} {b_rem c_rem : Multiset ℕ},
    c_rem ≠ 0 →
    (∀ x ∈ b_rem, 0 < x) → (∀ y ∈ c_rem, 0 < y) →
    2 + (2 * m + 1) + b_rem.sum = d →
    2 + 2 * m + c_rem.sum = d →
    b_rem.card + c_rem.card + 2 * m + 2 ≤ d →
    ∃ (x y z : Perm (Fin d)) (u_edge v_odd : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = (b_rem.card + c_rem.card + m + 2) ::ₘ
        Multiset.replicate (d - (b_rem.card + c_rem.card + m + 2)) 1 ∧
      fullCycleType y = 2 ::ₘ (2 * m + 1) ::ₘ b_rem ∧
      fullCycleType z = 2 ::ₘ (Multiset.replicate m 2 + c_rem) ∧
      oL y u_edge = 2 ∧ oL z u_edge = 2 ∧
      oL y v_odd = 2 * m + 1 ∧ oL x (y v_odd) = b_rem.card + c_rem.card + m + 2 ∧
      ¬ y.SameCycle v_odd u_edge := by
  intro m
  induction m with
  | zero =>
    intro d b_rem c_rem hcr_ne hbr_pos hcr_pos hbsum hcsum hle
    have hcr_card : 1 ≤ c_rem.card := Multiset.card_pos.mpr hcr_ne
    have hmt := universal_multiTree_edgeAt d (w := 2) (v := 2) (b_rem := 1 ::ₘ b_rem) (c_rem := c_rem)
      (by simp only [Multiset.card_cons]; omega) (by omega) (by omega) (by omega)
      (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hxb; exact Nat.one_pos; exact hbr_pos x hxb)
      hcr_pos
      (by simp only [Multiset.sum_cons]; omega)
      (by omega)
      (by simp only [Multiset.card_cons]; omega)
      (Or.inl (Multiset.mem_cons_self 1 b_rem))
    rcases hmt with ⟨x, y, z, u_edge, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
    have hcard_eq : (2 ::ₘ 1 ::ₘ b_rem).card + (2 ::ₘ c_rem).card - 1 =
        b_rem.card + c_rem.card + 0 + 2 := by
      simp only [Multiset.card_cons]; omega
    rw [hcard_eq] at hfx
    rcases exists_mem_oL_of_mem_fullCycleType
      (hfy ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self 1 b_rem)) with ⟨v_odd, hv_oL⟩
    have hv_fix : y v_odd = v_odd := (oL_eq_one_iff y v_odd).mp hv_oL
    have hv_ne_x : x v_odd ≠ v_odd := by
      intro hxfix
      have hzfix : z v_odd = v_odd := by
        have h1 : (x * y * z) v_odd = v_odd := by rw [hxyz]; rfl
        simp only [Perm.mul_apply] at h1
        exact y.injective (x.injective (by rw [hv_fix, hxfix]; exact h1))
      have hne_u : u_edge ≠ v_odd := by
        intro h; subst h; omega
      let K : Subgroup (Perm (Fin d)) := {
        carrier := { g | g v_odd = v_odd }
        mul_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, Perm.mul_apply]; rw [hb, ha]
        one_mem' := rfl
        inv_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq] at ha ⊢
          calc a⁻¹ v_odd = a⁻¹ (a v_odd) := by rw [ha]
            _ = v_odd := perm_inv_apply a v_odd
      }
      have hK : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤ K := by
        rw [Subgroup.closure_le]
        intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with hg | hg | hg <;> rw [hg] <;> assumption
      rcases htr v_odd u_edge with ⟨g, hg, hgu⟩
      have : g v_odd = v_odd := hK hg
      exact hne_u (hgu.symm.trans this)
    have hxv_oL : oL x (y v_odd) = b_rem.card + c_rem.card + 0 + 2 := by
      rw [hv_fix]
      have hmem := oL_mem_fullCycleType x v_odd
      rw [hfx] at hmem
      rcases Multiset.mem_cons.mp hmem with heq | hrep
      · exact heq
      · have h1 : oL x v_odd = 1 := (Multiset.mem_replicate.mp hrep).2
        exact absurd ((oL_eq_one_iff x v_odd).mp h1) hv_ne_x
    have hnot_sc : ¬ y.SameCycle v_odd u_edge := by
      intro hsc; have := oL_of_sameCycle hsc; rw [hv_oL, hyu] at this; omega
    refine ⟨x, y, z, u_edge, v_odd, hxyz, htr, hfx, hfy, ?_, hyu, hzu, hv_oL, hxv_oL, hnot_sc⟩
    simpa using hfz
  | succ m ih =>
    intro d b_rem c_rem hcr_ne hbr_pos hcr_pos hbsum hcsum hle
    have hd2 : 2 ≤ d := by omega
    rcases ih (d := d - 2) hcr_ne hbr_pos hcr_pos (by omega) (by omega) (by omega) with
      ⟨x₀, y₀, z₀, u_edge, v_odd, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu₀, hzu₀, hv_oL₀, hxv_oL₀, hnot_y₀⟩
    set f₀ := b_rem.card + c_rem.card + m + 2
    rcases lift_opW hxyz₀ htr₀ v_odd with
      ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, _, hy1_other, _, hz1_pres⟩
    let x₁ := ext0 x₀ * swap (y₀ v_odd).succ 0
    let y₁ := ext0 y₀ * swap v_odd.succ 0
    let z₁ := ext0 z₀
    have hfx₁_eq : fullCycleType x₁ = (f₀ + 1) ::ₘ Multiset.replicate (d - 1 - (f₀ + 1)) 1 := by
      change fullCycleType x₁ + {oL x₀ (y₀ v_odd)} = fullCycleType x₀ + {oL x₀ (y₀ v_odd) + 1} at hfx₁
      rw [hxv_oL₀, hfx₀] at hfx₁
      have hrep : d - 2 - f₀ = d - 1 - (f₀ + 1) := by omega
      rw [hrep] at hfx₁
      have hcancel : fullCycleType x₁ + {f₀} =
          ((f₀ + 1) ::ₘ Multiset.replicate (d - 1 - (f₀ + 1)) 1) + {f₀} := by
        calc fullCycleType x₁ + {f₀}
            = (f₀ ::ₘ Multiset.replicate (d - 1 - (f₀ + 1)) 1) + {f₀ + 1} := hfx₁
          _ = ((f₀ + 1) ::ₘ Multiset.replicate (d - 1 - (f₀ + 1)) 1) + {f₀} :=
              multiset_cons_add_singleton _ _ _
      exact add_right_cancel hcancel
    have hfy₁_eq : fullCycleType y₁ = 2 ::ₘ (2 * m + 2) ::ₘ b_rem := by
      change fullCycleType y₁ + {oL y₀ v_odd} = fullCycleType y₀ + {oL y₀ v_odd + 1} at hfy₁
      rw [hv_oL₀, hfy₀] at hfy₁
      have hcancel : fullCycleType y₁ + {2 * m + 1} = (2 ::ₘ (2 * m + 2) ::ₘ b_rem) + {2 * m + 1} := by
        rw [hfy₁, show 2 * m + 1 + 1 = 2 * m + 2 by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel hcancel
    have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ 2 ::ₘ (Multiset.replicate m 2 + c_rem) := by
      change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁
      rw [hfz₁, hfz₀, multiset_add_singleton]
    have hy1_apply0 : y₁ 0 = (y₀ v_odd).succ := by
      simp only [y₁, Perm.mul_apply, swap_apply_right, ext0_succ]
    have hx1_y10 : oL x₁ (y₁ 0) = f₀ + 1 := by
      rw [hy1_apply0]
      simp only [x₁]
      rw [oL_mul_swap_left (ext0 x₀) (ext0_not_sameCycle_zero x₀ (y₀ v_odd)),
        ext0_oL_succ, ext0_oL_zero, hxv_oL₀]
    have hy1_u : oL y₁ u_edge.succ = 2 := by
      rw [(hy1_other u_edge hnot_y₀).1, hyu₀]
    have hz1_u : oL z₁ u_edge.succ = 2 := by
      rw [(hz1_pres u_edge).1, hzu₀]
    have hnot_y1 : ¬ y₁.SameCycle 0 u_edge.succ := by
      intro hsc
      have hsc_v : y₁.SameCycle v_odd.succ 0 :=
        (sameCycle_mul_swap (ext0 y₀) (ext0_not_sameCycle_zero y₀ v_odd) 0).mpr
          (Or.inr (SameCycle.refl _ _))
      have hsc_vu : y₁.SameCycle v_odd.succ u_edge.succ := hsc_v.trans hsc
      have hsc_orig : y₀.SameCycle v_odd u_edge :=
        (sameCycle_mul_swap_zero_iff y₀ v_odd v_odd u_edge).mp hsc_vu
      exact hnot_y₀ hsc_orig
    have hnot_z1 : ¬ z₁.SameCycle 0 u_edge.succ := by
      intro hsc
      exact ext0_not_sameCycle_zero z₀ u_edge hsc.symm
    rcases lift_opA hxyz₁ htr₁ 0 with
      ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hy2_other, hy2_same, hz2_other, _⟩
    let t := swap (0 : Fin (d - 2 + 1)).succ (0 : Fin (d - 2 + 1 + 1))
    let x₂ := t * ext0 x₁ * t
    let y₂ := t * ext0 y₁
    let z₂ := ext0 z₁ * t
    have hfx₂_eq : fullCycleType x₂ = (f₀ + 1) ::ₘ Multiset.replicate (d - (f₀ + 1)) 1 := by
      change fullCycleType x₂ = fullCycleType x₁ + {1} at hfx₂
      rw [hfx₂, hfx₁_eq, Multiset.cons_add]
      have hrep : Multiset.replicate (d - 1 - (f₀ + 1)) 1 + {1} =
          Multiset.replicate (d - (f₀ + 1)) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [hrep]
    have hfy₂_eq : fullCycleType y₂ = 2 ::ₘ (2 * (m + 1) + 1) ::ₘ b_rem := by
      change fullCycleType y₂ + {oL y₁ 0} = fullCycleType y₁ + {oL y₁ 0 + 1} at hfy₂
      rw [hy1_0, hv_oL₀, hfy₁_eq] at hfy₂
      have hcancel : fullCycleType y₂ + {2 * m + 2} =
          (2 ::ₘ (2 * (m + 1) + 1) ::ₘ b_rem) + {2 * m + 2} := by
        rw [hfy₂, show 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel hcancel
    have hfz₂_eq : fullCycleType z₂ = 2 ::ₘ (Multiset.replicate (m + 1) 2 + c_rem) := by
      change fullCycleType z₂ + {oL z₁ 0} = fullCycleType z₁ + {oL z₁ 0 + 1} at hfz₂
      rw [hz1_0, hfz₁_eq] at hfz₂
      have hcancel : fullCycleType z₂ + {1} =
          (2 ::ₘ (Multiset.replicate (m + 1) 2 + c_rem)) + {1} := by
        rw [hfz₂, Multiset.replicate_succ]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel hcancel
    have hy2_u : oL y₂ u_edge.succ.succ = 2 := by
      rw [(hy2_other u_edge.succ hnot_y1).1, hy1_u]
    have hz2_u : oL z₂ u_edge.succ.succ = 2 := by
      rw [(hz2_other u_edge.succ hnot_z1).1, hz1_u]
    have hy2_v : oL y₂ (0 : Fin (d - 2 + 1)).succ = 2 * (m + 1) + 1 := by
      rw [(hy2_same 0 (SameCycle.refl _ _)).1, hy1_0, hv_oL₀]; omega
    have hnot_y2 : ¬ y₂.SameCycle (0 : Fin (d - 2 + 1)).succ u_edge.succ.succ := by
      intro hsc
      exact hnot_y1 ((sameCycle_swap_zero_mul_iff y₁ 0 0 u_edge.succ).mp hsc)
    have hx2_v : oL x₂ (y₂ (0 : Fin (d - 2 + 1)).succ) = f₀ + 1 := by
      have hy10_ne0 : y₁ 0 ≠ 0 := by rw [hy1_apply0]; exact Fin.succ_ne_zero _
      have hy2_val : y₂ (0 : Fin (d - 2 + 1)).succ = (y₁ 0).succ := by
        show t (ext0 y₁ (0 : Fin (d - 2 + 1)).succ) = (y₁ 0).succ
        rw [ext0_succ]
        exact swap_apply_of_ne_of_ne (fun h => hy10_ne0 (Fin.succ_inj.mp h)) (Fin.succ_ne_zero _)
      rw [hy2_val]
      have hconj : x₂ = t * ext0 x₁ * t⁻¹ := by simp [x₂, t]
      have hcard : (orbSet x₂ (y₁ 0).succ).card = (orbSet (ext0 x₁) (t (y₁ 0).succ)).card := by
        refine Finset.card_bij (fun a _ => t a) ?_ ?_ ?_
        · intro a ha
          rw [mem_orbSet] at ha ⊢
          rcases ha with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          rw [hconj, conj_zpow, Perm.mul_apply, Perm.mul_apply] at hk
          have h2 := congrArg t hk
          have hti : t⁻¹ (y₁ 0).succ = t (y₁ 0).succ := by simp [t]
          rw [hti] at h2
          simpa [t] using h2
        · intro a1 _ a2 _ h; exact t.injective h
        · intro b hb
          rw [mem_orbSet] at hb
          refine ⟨t b, ?_, by simp [t]⟩
          rw [mem_orbSet]
          rcases hb with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          rw [hconj, conj_zpow, Perm.mul_apply, Perm.mul_apply]
          have hti : t⁻¹ (y₁ 0).succ = t (y₁ 0).succ := by simp [t]
          rw [hti, hk]
      have ht_fix : t (y₁ 0).succ = (y₁ 0).succ :=
        swap_apply_of_ne_of_ne (fun h => hy10_ne0 (Fin.succ_inj.mp h)) (Fin.succ_ne_zero _)
      rw [oL, hcard, ht_fix, ← oL, ext0_oL_succ, hx1_y10]
    have hdim : d - 2 + 1 + 1 = d := by omega
    have hf1_eq : b_rem.card + c_rem.card + (m + 1) + 2 = f₀ + 1 := by omega
    have hres : ∃ (x y z : Perm (Fin (d - 2 + 1 + 1))) (u_edge v_odd : Fin (d - 2 + 1 + 1)),
        x * y * z = 1 ∧ Transitive x y z ∧
        fullCycleType x = (b_rem.card + c_rem.card + (m + 1) + 2) ::ₘ
          Multiset.replicate ((d - 2 + 1 + 1) - (b_rem.card + c_rem.card + (m + 1) + 2)) 1 ∧
        fullCycleType y = 2 ::ₘ (2 * (m + 1) + 1) ::ₘ b_rem ∧
        fullCycleType z = 2 ::ₘ (Multiset.replicate (m + 1) 2 + c_rem) ∧
        oL y u_edge = 2 ∧ oL z u_edge = 2 ∧
        oL y v_odd = 2 * (m + 1) + 1 ∧
        oL x (y v_odd) = b_rem.card + c_rem.card + (m + 1) + 2 ∧
        ¬ y.SameCycle v_odd u_edge := by
      refine ⟨x₂, y₂, z₂, u_edge.succ.succ, (0 : Fin (d - 2 + 1)).succ, hxyz₂, htr₂,
        ?_, hfy₂_eq, hfz₂_eq, hy2_u, hz2_u, hy2_v, ?_, hnot_y2⟩
      · rw [hf1_eq, show d - 2 + 1 + 1 - (f₀ + 1) = d - (f₀ + 1) by omega]; exact hfx₂_eq
      · rw [hf1_eq]; exact hx2_v
    exact hdim ▸ hres

/-- Marked `(2, 2)` multi-tree edge whenever `b` contains an odd `2m + 1` and `c` contains
    at least `m` copies of `2`. -/
private lemma multiTree_edge_22_of_odd_twos {d m : ℕ} {b_rem c_rem : Multiset ℕ}
    (hcr_ne : c_rem ≠ 0)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 2 + (2 * m + 1) + b_rem.sum = d)
    (hcsum : 2 + 2 * m + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 2 * m + 2 ≤ d) :
    HasMultiTreeEdgeAt d (2 ::ₘ (2 * m + 1) ::ₘ b_rem) (2 ::ₘ (Multiset.replicate m 2 + c_rem)) 2 2 := by
  rcases multiTree_edge_22_odd_aux m hcr_ne hbr_pos hcr_pos hbsum hcsum hle with
    ⟨x, y, z, u_edge, _, hxyz, htr, hfx, hfy, hfz, hyu, hzu, _, _, _⟩
  refine ⟨x, y, z, u_edge, hxyz, htr, ?_, hfy, hfz, hyu, hzu⟩
  have hcard : (2 ::ₘ (2 * m + 1) ::ₘ b_rem).card +
      (2 ::ₘ (Multiset.replicate m 2 + c_rem)).card - 1 = b_rem.card + c_rem.card + m + 2 := by
    simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]; omega
  rw [hcard]; exact hfx

/-- Symmetric version: `c` contains `2m + 1` and `b` contains at least `m` copies of `2`. -/
private lemma multiTree_edge_22_of_twos_odd {d m : ℕ} {b_rem c_rem : Multiset ℕ}
    (hbr_ne : b_rem ≠ 0)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 2 + 2 * m + b_rem.sum = d)
    (hcsum : 2 + (2 * m + 1) + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 2 * m + 2 ≤ d) :
    HasMultiTreeEdgeAt d (2 ::ₘ (Multiset.replicate m 2 + b_rem)) (2 ::ₘ (2 * m + 1) ::ₘ c_rem) 2 2 :=
  edgeAt_symm (multiTree_edge_22_of_odd_twos hbr_ne hcr_pos hbr_pos hcsum hbsum (by omega))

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

/-- Any list `L` with all elements in `[2 .. M]` (`2 ≤ M`) satisfies `maxGapOk (M - 2) L`. -/
private lemma maxGapOk_of_ge2_le {L : List ℕ} {M : ℕ} (hM : 2 ≤ M)
    (hbounds : ∀ x ∈ L, 2 ≤ x ∧ x ≤ M) : maxGapOk (M - 2) L := by
  intro i hi
  have h1 := hbounds L[i] (List.getElem_mem (by omega))
  have h2 := hbounds L[i + 1] (List.getElem_mem hi)
  omega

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

/-! ### Section 1: Core Two-Leaf Gluing, Lift, and `HasC2List` Engines -/

/-- Monotonicity of `Multiset.gcd`: if `sub ≤ m` and `sub.gcd = 1`, then `m.gcd = 1`. -/
private lemma multiset_gcd_eq_one_of_le {sub m : Multiset ℕ}
    (hle : sub ≤ m) (hg : sub.gcd = 1) : m.gcd = 1 := by
  have hdvd : m.gcd ∣ sub.gcd := by
    rw [Multiset.dvd_gcd]
    intro x hx
    exact Multiset.gcd_dvd (Multiset.mem_of_le hle hx)
  rw [hg] at hdvd
  exact Nat.dvd_one.mp hdvd

/-- Star helper for `universal_multiTree_edgeAt_ne_gcd1`: when `b_rem = 0`, every dart already
    has `oL y u = w = d`, so any dart of `v ∈ v ::ₘ c_rem` yields `HasMultiTreeEdgeAt`. -/
private lemma multiTree_edgeAt_star_left {d v : ℕ} {c_rem : Multiset ℕ}
    (hd : 1 ≤ d) (hv : 1 ≤ v) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hcsum : v + c_rem.sum = d) (hle : ({d} + (v ::ₘ c_rem)).gcd * c_rem.card ≤ d) :
    HasMultiTreeEdgeAt d ({d} : Multiset ℕ) (v ::ₘ c_rem) d v := by
  have _ := hle
  have hle' : ({d} + (v ::ₘ c_rem)).gcd * (({d} : Multiset ℕ).card + (v ::ₘ c_rem).card - 1) ≤ d := by
    let g := ({d} + (v ::ₘ c_rem)).gcd
    have hgv : g ≤ v := dvd_le_of_pos hv
      (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self v c_rem))))
    have hgy : ∀ y ∈ c_rem, g ≤ y := fun y hy =>
      dvd_le_of_pos (hcr_pos y hy)
        (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hy))))
    have hsum_ge : c_rem.card * g ≤ c_rem.sum := multiset_sum_ge_mul_card hgy
    have hcard_eq : ({d} : Multiset ℕ).card + (v ::ₘ c_rem).card - 1 = c_rem.card + 1 := by
      simp only [Multiset.card_singleton, Multiset.card_cons]; omega
    rw [hcard_eq]
    calc g * (c_rem.card + 1) = c_rem.card * g + g := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
      _ ≤ c_rem.sum + v := Nat.add_le_add hsum_ge hgv
      _ = d := Nat.add_comm c_rem.sum v ▸ hcsum
  have hmt : HasMultiTree d ({d} : Multiset ℕ) (v ::ₘ c_rem) :=
    universal_multiTree (({d} : Multiset ℕ).card + (v ::ₘ c_rem).card) rfl (by simp) (by simp)
      (fun x hx => by simp at hx; omega)
      (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (hcr_pos y))
      (by simp) (by simp only [Multiset.sum_cons]; exact hcsum) hle'
  rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v c_rem) with ⟨u, hu⟩
  have hyu : oL y u = d := by
    have hm := oL_mem_fullCycleType y u; rw [hfy, Multiset.mem_singleton] at hm; exact hm
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hu⟩

/-- Leaf-free unequal-endpoint multi-tree marked-edge theorem: whenever `w ≠ v`, `1 ≤ w, v`,
    every element of `b_rem` and `c_rem` is `≥ 2`, and `(b_rem + c_rem).gcd = 1`,
    a marked `(w, v)` edge exists without requiring `1 ∈ b_rem ∨ 1 ∈ c_rem` (including stars). -/
private lemma universal_multiTree_edgeAt_ne_gcd1 :
    ∀ (k : ℕ) {d w v : ℕ} {b_rem c_rem : Multiset ℕ},
    min w v = k + 1 → w ≠ v →
    (∀ x ∈ b_rem, 2 ≤ x) → (∀ y ∈ c_rem, 2 ≤ y) →
    w + b_rem.sum = d → v + c_rem.sum = d →
    (b_rem + c_rem).gcd = 1 →
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  intro k
  induction k with
  | zero =>
    intro d w v b_rem c_rem hmin hne hbr2 hcr2 hbsum hcsum hgcd
    have hbr_pos : ∀ x ∈ b_rem, 0 < x := fun x hx => by have := hbr2 x hx; omega
    have hcr_pos : ∀ y ∈ c_rem, 0 < y := fun y hy => by have := hcr2 y hy; omega
    have hbr_ge : 2 * b_rem.card ≤ b_rem.sum := by
      have := multiset_sum_ge_mul_card hbr2; omega
    have hcr_ge : 2 * c_rem.card ≤ c_rem.sum := by
      have := multiset_sum_ge_mul_card hcr2; omega
    have hle : b_rem.card + c_rem.card + 1 ≤ d := by
      have : 1 ≤ w := by omega
      have : 1 ≤ v := by omega
      omega
    by_cases hbr0 : b_rem = 0
    · subst hbr0
      have hwd : w = d := by simp at hbsum; exact hbsum
      subst hwd
      have hgcd' : ({w} + (v ::ₘ c_rem)).gcd = 1 :=
        multiset_gcd_eq_one_of_le (by
          rw [Multiset.le_iff_count]; intro x
          simp only [Multiset.count_add, Multiset.count_cons, Multiset.zero_add]; split_ifs <;> omega) hgcd
      exact multiTree_edgeAt_star_left (by omega) (by omega) hcr_pos hcsum (by rw [hgcd', one_mul]; omega)
    · by_cases hcr0 : c_rem = 0
      · subst hcr0
        have hvd : v = d := by simp at hcsum; exact hcsum
        subst hvd
        have hgcd' : ({v} + (w ::ₘ b_rem)).gcd = 1 :=
          multiset_gcd_eq_one_of_le (by
            rw [Multiset.le_iff_count]; intro x
            simp only [Multiset.count_add, Multiset.count_cons, Multiset.add_zero]; split_ifs <;> omega) hgcd
        exact edgeAt_symm (multiTree_edgeAt_star_left (by omega) (by omega) hbr_pos hbsum
          (by rw [hgcd', one_mul]; omega))
      · rcases (show (w = 1 ∧ 2 ≤ v) ∨ (v = 1 ∧ 2 ≤ w) by omega) with ⟨rfl, hv2⟩ | ⟨rfl, hw2⟩
        · have hgcd' : (b_rem + ((v - 1) ::ₘ c_rem)).gcd = 1 :=
            multiset_gcd_eq_one_of_le (by
              rw [Multiset.le_iff_count]; intro x
              simp only [Multiset.count_add, Multiset.count_cons]; split_ifs <;> omega) hgcd
          have hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem) :=
            universal_multiTree (b_rem.card + ((v - 1) ::ₘ c_rem).card) rfl hbr0 (by simp)
              hbr_pos
              (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (hcr_pos y))
              (by omega) (by simp only [Multiset.sum_cons]; omega)
              (by rw [hgcd', one_mul]; simp only [Multiset.card_cons]; omega)
          exact multiTree_to_edge_1v hv2 (by omega) hle hmt
        · have hgcd' : (((w - 1) ::ₘ b_rem) + c_rem).gcd = 1 :=
            multiset_gcd_eq_one_of_le (by
              rw [Multiset.le_iff_count]; intro x
              simp only [Multiset.count_add, Multiset.count_cons]; split_ifs <;> omega) hgcd
          have hmt : HasMultiTree (d - 1) ((w - 1) ::ₘ b_rem) c_rem :=
            universal_multiTree (((w - 1) ::ₘ b_rem).card + c_rem.card) rfl (by simp) hcr0
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (hbr_pos x))
              hcr_pos
              (by simp only [Multiset.sum_cons]; omega) (by omega)
              (by rw [hgcd', one_mul]; simp only [Multiset.card_cons]; omega)
          exact multiTree_to_edge_w1 hw2 (by omega) hle hmt
  | succ k ih =>
    intro d w v b_rem c_rem hmin hne hbr2 hcr2 hbsum hcsum hgcd
    have hw2 : 2 ≤ w := by omega
    have hv2 : 2 ≤ v := by omega
    have hbr_ge : 2 * b_rem.card ≤ b_rem.sum := by
      have := multiset_sum_ge_mul_card hbr2; omega
    have hcr_ge : 2 * c_rem.card ≤ c_rem.sum := by
      have := multiset_sum_ge_mul_card hcr2; omega
    have hprev : HasMultiTreeEdgeAt (d - 1) ((w - 1) ::ₘ b_rem) ((v - 1) ::ₘ c_rem) (w - 1) (v - 1) :=
      ih (by omega) (by omega) hbr2 hcr2 (by omega) (by omega) hgcd
    rcases hprev with ⟨x₀, y₀, z₀, u₀, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu₀, hzu₀⟩
    rcases lift_opA hxyz₀ htr₀ u₀ with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, hy1_same, _, hz1_same⟩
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
    apply edgeAt_cast (show d - 1 + 1 = d by omega)
    refine ⟨swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0, swap u₀.succ 0 * ext0 y₀,
      ext0 z₀ * swap u₀.succ 0, u₀.succ, hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
    · rw [hcard1, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
      exact hfx_eq
    · have := (hy1_same u₀ (SameCycle.refl y₀ u₀)).1; rw [this, hyu₀]; omega
    · have := (hz1_same u₀ (SameCycle.refl z₀ u₀)).1; rw [this, hzu₀]; omega

/-- Concrete `d = 4` two-loop gadget (`a = (1, 2, 1), C = {4}, B = (2, 2)`), corner `(f₀ = 1, w₀ = 4)`. -/
private lemma gadget_G4_loops :
    HasFaceAtGen 4 1 4 (1 ::ₘ 2 ::ₘ ({1} : Multiset ℕ)) (4 ::ₘ (0 : Multiset ℕ))
      (2 ::ₘ ({2} : Multiset ℕ)) := by
  let Ly : List (List (Fin 4)) := [[0, 1, 2, 3]]
  let Lz : List (List (Fin 4)) := [[0, 1], [2, 3]]
  let Lx : List (List (Fin 4)) := [[0, 2]]
  let fy : Fin 4 → Fin 4 := ![1, 2, 3, 0]
  let fz : Fin 4 → Fin 4 := ![1, 0, 3, 2]
  let fx : Fin 4 → Fin 4 := ![2, 1, 0, 3]
  let paths : Fin 4 → List Bool
    | 0 => [] | 1 => [false] | 2 => [false, false] | 3 => [false, false, false]
  exact mkFaceAtGen (by decide : 0 < 4) (by decide : 0 < 1) (by decide : 0 < 4) 0
    Ly Lz Lx fy fz fx paths
    (1 ::ₘ 2 ::ₘ ({1} : Multiset ℕ)) (4 ::ₘ (0 : Multiset ℕ)) (2 ::ₘ ({2} : Multiset ℕ))
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Leaf-free `w₁ = 1` `p = 2` marked-edge lift: uses `1 ∈ 1 ::ₘ B₁'` itself for `gcd = 1`,
    requiring ZERO `1`s in `B₁'` (only `3 ≤ v₁ ∨ ∃ x ∈ B₁', 3 ≤ x ∨ ∃ y ∈ C₁', 3 ≤ y`). -/
private lemma multiTree_edgeAt_lift_p2_w1_no1 {d₁ v₁ : ℕ} {B₁' C₁' : Multiset ℕ}
    (hv1 : 2 ≤ v₁)
    (hB_pos : ∀ x ∈ B₁', 0 < x) (hC_pos : ∀ y ∈ C₁', 0 < y)
    (hB_sum : 1 + B₁'.sum = d₁) (hC_sum : v₁ + C₁'.sum = d₁)
    (hs1 : B₁'.card + C₁'.card + 2 ≤ d₁)
    (hdig_cond : 3 ≤ v₁ ∨ (∃ x ∈ B₁', 3 ≤ x) ∨ (∃ y ∈ C₁', 3 ≤ y)) :
    HasEdgeAt (d₁ + 1)
      ((B₁'.card + C₁'.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (d₁ - (B₁'.card + C₁'.card + 1) - 1) 1)
      (1 ::ₘ 1 ::ₘ B₁') ((v₁ + 1) ::ₘ C₁') 1 (v₁ + 1) := by
  by_cases hdig1 : 3 ≤ v₁ ∨ ∃ x ∈ B₁', 3 ≤ x
  · have hgcd1 : ((v₁ ::ₘ C₁') + (1 ::ₘ B₁')).gcd = 1 :=
      multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self 1 B₁')))
    have hdig : HasMultiTreeDigonAt d₁ (v₁ ::ₘ C₁') (1 ::ₘ B₁') v₁ := by
      apply universal_multiTree_digonAt (C₁'.card + 1 + (1 ::ₘ B₁').card)
        rfl (by simp) hv1 hC_pos
        (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | h; exact Nat.one_pos; exact hB_pos x h)
        hC_sum (by simp only [Multiset.sum_cons]; omega)
        (by simp only [Multiset.card_cons]; omega)
        (by rw [hgcd1, one_mul]; simp only [Multiset.card_cons]; omega)
      rcases hdig1 with hv3 | ⟨x, hx, hx3⟩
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
  · have hv1_eq : v₁ = 2 := by clear * - hv1 hdig1; omega
    subst hv1_eq
    have hB_le2 : ∀ x ∈ B₁', x ≤ 2 := fun x hx => by
      by_contra hlt; exact hdig1 (Or.inr ⟨x, hx, by omega⟩)
    have hC3 : ∃ y₀ ∈ C₁', 3 ≤ y₀ := by
      rcases hdig_cond with h | h | h
      · exact absurd (Or.inl h) hdig1
      · exact absurd (Or.inr h) hdig1
      · exact h
    rcases hC3 with ⟨y₀, hy₀_mem, hy₀3⟩
    have h12 := multiset_12_card_sum hB_pos hB_le2
    have hC_card1 : 1 ≤ C₁'.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hy₀_mem)
    have hB_c2_ge : C₁'.card + 1 ≤ B₁'.count 2 := by clear * - h12 hB_sum hs1; omega
    have hB_c2_2 : 2 ≤ B₁'.count 2 := by clear * - hB_c2_ge hC_card1; omega
    have hB_card2 : 2 ≤ B₁'.card := by clear * - h12 hB_c2_2; omega
    set C₁'' := C₁'.erase y₀
    have hC1_eq : C₁' = y₀ ::ₘ C₁'' := (Multiset.cons_erase hy₀_mem).symm
    have hC1''_pos : ∀ y ∈ C₁'', 0 < y := fun y hy => hC_pos y (Multiset.mem_of_mem_erase hy)
    have hC1''_card : C₁''.card + 1 = C₁'.card := by
      have := congrArg Multiset.card hC1_eq; simp at this; clear * - this; omega
    have hC1''_sum : y₀ + C₁''.sum = C₁'.sum := by
      have := congrArg Multiset.sum hC1_eq; simp at this; clear * - this; omega
    by_cases hy₀4 : 4 ≤ y₀
    · rcases multiset_sub_replicate (v := 2) (k := 2) hB_c2_2 with ⟨B₂, hB2_eq⟩
      have hB2_pos : ∀ x ∈ B₂, 0 < x := fun x hx =>
        hB_pos x (hB2_eq ▸ Multiset.mem_add.mpr (Or.inr hx))
      have hB2_le2 : ∀ x ∈ B₂, x ≤ 2 := fun x hx =>
        hB_le2 x (hB2_eq ▸ Multiset.mem_add.mpr (Or.inr hx))
      have hB2_card : B₂.card + 2 = B₁'.card := by
        have := congrArg Multiset.card hB2_eq; simp at this; clear * - this; omega
      have hB2_sum : B₂.sum + 4 = B₁'.sum := by
        have := congrArg Multiset.sum hB2_eq; simp at this; clear * - this; omega
      have hB2_ne : B₂ ≠ 0 := by
        intro h0; have : B₂.sum = 0 := by rw [h0]; rfl
        clear * - this hB2_sum hB_sum hC_sum hC1''_sum hy₀4; omega
      set g := (((y₀ - 3) ::ₘ C₁'') + B₂).gcd
      by_cases hgcd_ok : g * (B₁'.card + C₁'.card - 3) ≤ d₁ - 5
      · have hMT : HasMultiTree (d₁ - 5) ((y₀ - 3) ::ₘ C₁'') B₂ := by
          apply universal_multiTree (((y₀ - 3) ::ₘ C₁'').card + B₂.card) rfl
            Multiset.cons_ne_zero hB2_ne
            (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h hy₀4; omega) (hC1''_pos y))
            hB2_pos
            (by simp only [Multiset.sum_cons]; clear * - hC_sum hC1''_sum hy₀4; omega)
            (by clear * - hB_sum hB2_sum; omega)
          have hck : ((y₀ - 3) ::ₘ C₁'').card + B₂.card - 1 = B₁'.card + C₁'.card - 3 := by
            simp only [Multiset.card_cons]; clear * - hB2_card hC1''_card hB_card2 hC_card1; omega
          rw [hck]; exact hgcd_ok
        have hgl := hasEdgeAt_symm (glue_faceAndEdge_multiTree (k₂ := B₁'.card + C₁'.card - 3)
          (by clear * - hB2_card hC1''_card hB_card2 hC_card1; omega) gadget_1_22_v3_z3 hMT)
        have ha_eq : (4 + (B₁'.card + C₁'.card - 3)) ::ₘ (({2} : Multiset ℕ) +
            Multiset.replicate (d₁ - 5 - (B₁'.card + C₁'.card - 3)) 1) =
            (B₁'.card + C₁'.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (d₁ - (B₁'.card + C₁'.card + 1) - 1) 1 := by
          rw [show 4 + (B₁'.card + C₁'.card - 3) = B₁'.card + C₁'.card + 1 by clear * - hB_card2 hC_card1; omega,
            show d₁ - 5 - (B₁'.card + C₁'.card - 3) = d₁ - (B₁'.card + C₁'.card + 1) - 1 by
              clear * - hs1 hB_card2 hC_card1; omega, Multiset.singleton_add]
        have hb_eq' : (1 ::ₘ 1 ::ₘ 2 ::ₘ ({2} : Multiset ℕ)) + B₂ = 1 ::ₘ 1 ::ₘ B₁' := by
          rw [hB2_eq, show Multiset.replicate 2 2 = 2 ::ₘ ({2} : Multiset ℕ) from rfl]
          simp only [← Multiset.singleton_add]; abel
        have hc_eq' : (y₀ - 3 + 3) ::ₘ (({3} : Multiset ℕ) + C₁'') = (2 + 1) ::ₘ C₁' := by
          rw [hC1_eq, show y₀ - 3 + 3 = y₀ by clear * - hy₀4; omega]
          simp only [← Multiset.singleton_add]; abel
        rw [ha_eq, hb_eq', hc_eq'] at hgl
        exact hasEdgeAt_cast (by clear * - hB_sum hB2_sum; omega) hgl
      · have hg_ge2 : 2 ≤ g := by
          by_contra hlt
          have hle1 : g * (B₁'.card + C₁'.card - 3) ≤ 1 * (B₁'.card + C₁'.card - 3) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [one_mul] at hle1
          exact hgcd_ok (by clear * - hle1 hs1 hB_card2 hC_card1; omega)
        have hB2_all2 : ∀ x ∈ B₂, x = 2 := fun x hx => by
          have hdvd : g ∣ x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx))
          have hle := dvd_le_of_pos (hB2_pos x hx) hdvd
          have h2 := hB2_le2 x hx
          clear * - hg_ge2 hle h2; omega
        have hg_eq2 : g = 2 := by
          rcases Multiset.exists_mem_of_ne_zero hB2_ne with ⟨x, hx⟩
          have hdvd : g ∣ x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx))
          have hle := dvd_le_of_pos (hB2_pos x hx) hdvd
          have hx2 := hB2_all2 x hx
          clear * - hg_ge2 hle hx2; omega
        have hy0_5 : 5 ≤ y₀ := by
          have hdvd : 2 ∣ y₀ - 3 := hg_eq2 ▸ Multiset.gcd_dvd
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self (y₀ - 3) C₁'')))
          rcases hdvd with ⟨m, hm⟩
          clear * - hm hy₀4; omega
        have hC1''_ge2 : ∀ y ∈ C₁'', 2 ≤ y := fun y hy => by
          have hdvd : 2 ∣ y := hg_eq2 ▸ Multiset.gcd_dvd
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hy)))
          exact dvd_le_of_pos (hC1''_pos y hy) hdvd
        have hB2_sum2 : B₂.sum = 2 * B₂.card := by
          have := Multiset.eq_replicate_card.mpr hB2_all2
          conv_lhs => rw [this]
          simp [smul_eq_mul, mul_comm]
        have hC1''_sum2 : 2 * C₁''.card ≤ C₁''.sum := by
          have := multiset_sum_ge_mul_card hC1''_ge2; clear * - this; omega
        have hhs3 : B₁'.card + C₁'.card + 3 ≤ d₁ := by
          clear * - hB_sum hB2_sum hB2_card hB2_sum2 hC_sum hC1''_sum hC1''_card hC1''_sum2 hy0_5; omega
        have hT2 : HasMultiTreeEdgeAt (d₁ - 3) (3 ::ₘ (y₀ - 4) ::ₘ C₁'') (1 ::ₘ 1 ::ₘ B₂) 3 1 :=
          universal_multiTree_edgeAt (d₁ - 3)
            (by simp only [Multiset.card_cons]; clear * - hB2_card hC1''_card hB_card2 hC_card1; omega)
            (by omega) le_rfl (by omega)
            (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h hy0_5; omega) (hC1''_pos y))
            (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ Nat.one_pos) (hB2_pos x))
            (by simp only [Multiset.sum_cons]; clear * - hC_sum hC1''_sum hy0_5; omega)
            (by simp only [Multiset.sum_cons]; clear * - hB_sum hB2_sum; omega)
            (by simp only [Multiset.card_cons]; clear * - hB2_card hC1''_card hhs3; omega)
            (Or.inr (Multiset.mem_cons_self 1 _))
        have hgl := hasEdgeAt_symm (glue_faceAtGen_multiTreeEdgeAt_other (k₂ := B₁'.card + C₁'.card)
          (by simp only [Multiset.card_cons]; clear * - hB2_card hC1''_card hB_card2 hC_card1; omega)
          (by clear * - hB_card2 hC_card1; omega) gadget_G4_loops hT2)
        have ha_eq : (1 + (B₁'.card + C₁'.card)) ::ₘ ((2 ::ₘ ({1} : Multiset ℕ)) +
            Multiset.replicate (d₁ - 3 - (B₁'.card + C₁'.card)) 1) =
            (B₁'.card + C₁'.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (d₁ - (B₁'.card + C₁'.card + 1) - 1) 1 := by
          have hrep : ({1} : Multiset ℕ) + Multiset.replicate (d₁ - 3 - (B₁'.card + C₁'.card)) 1 =
              Multiset.replicate (d₁ - (B₁'.card + C₁'.card + 1) - 1) 1 := by
            rw [Multiset.singleton_add, ← Multiset.replicate_succ,
              show d₁ - 3 - (B₁'.card + C₁'.card) + 1 = d₁ - (B₁'.card + C₁'.card + 1) - 1 by
                clear * - hhs3; omega]
          rw [show 1 + (B₁'.card + C₁'.card) = B₁'.card + C₁'.card + 1 by omega]
          calc (B₁'.card + C₁'.card + 1) ::ₘ ((2 ::ₘ ({1} : Multiset ℕ)) +
                Multiset.replicate (d₁ - 3 - (B₁'.card + C₁'.card)) 1)
              = (B₁'.card + C₁'.card + 1) ::ₘ 2 ::ₘ (({1} : Multiset ℕ) +
                Multiset.replicate (d₁ - 3 - (B₁'.card + C₁'.card)) 1) := by
                simp only [← Multiset.singleton_add]; abel
            _ = (B₁'.card + C₁'.card + 1) ::ₘ 2 ::ₘ
                Multiset.replicate (d₁ - (B₁'.card + C₁'.card + 1) - 1) 1 := by rw [hrep]
        have hb_eq' : 1 ::ₘ ((2 ::ₘ ({2} : Multiset ℕ)) + (1 ::ₘ B₂)) = 1 ::ₘ 1 ::ₘ B₁' := by
          rw [hB2_eq, show Multiset.replicate 2 2 = 2 ::ₘ ({2} : Multiset ℕ) from rfl]
          simp only [← Multiset.singleton_add]; abel
        have hc_eq' : 3 ::ₘ (4 + (y₀ - 4)) ::ₘ ((0 : Multiset ℕ) + C₁'') = (2 + 1) ::ₘ C₁' := by
          rw [zero_add, hC1_eq, show 4 + (y₀ - 4) = y₀ by clear * - hy0_5; omega]
        rw [ha_eq, hb_eq', hc_eq'] at hgl
        exact hasEdgeAt_cast (by clear * - hB_sum hB2_sum; omega) hgl
    · have hy₀_eq : y₀ = 3 := by clear * - hy₀3 hy₀4; omega
      subst hy₀_eq
      by_cases hC1''_0 : C₁'' = 0
      · have hC1_s : C₁' = {3} := by rw [hC1_eq, hC1''_0]; rfl
        have hd1_5 : d₁ = 5 := by
          have : C₁'.sum = 3 := by rw [hC1_s]; simp
          clear * - this hC_sum; omega
        have hB1_c1 : B₁'.count 1 = 0 := by clear * - h12 hB_sum hd1_5 hB_c2_2; omega
        have hB1_c2 : B₁'.count 2 = 2 := by clear * - h12 hB_sum hd1_5 hB1_c1; omega
        have hB1_s : B₁' = 2 ::ₘ {2} := by
          rcases multiset_sub_replicate (v := 2) (k := 2) hB_c2_2 with ⟨r, hr⟩
          have hr0 : r = 0 := Multiset.card_eq_zero.mp (by
            have := congrArg Multiset.card hr; simp at this; clear * - this h12 hB1_c1 hB1_c2; omega)
          rw [hr, hr0, add_zero]; rfl
        rcases gadget_1_22_v3_y1 with ⟨x, y, z, _, u_e, hxyz, htr, hfx, hfy, hfz, _, _, hye, hze, _⟩
        refine hasEdgeAt_cast (show 6 = d₁ + 1 by omega) ⟨x, y, z, u_e, hxyz, htr, ?_, ?_, ?_, hye, hze⟩
        · rw [hfx, hB1_s, hC1_s, hd1_5]; decide
        · rw [hfy, hB1_s]
        · rw [hfz, hC1_s]
      · have hC1_card2 : 2 ≤ C₁'.card := by
          have := Multiset.card_pos.mpr hC1''_0; clear * - this hC1''_card; omega
        have hB_c2_3 : 3 ≤ B₁'.count 2 := by clear * - hB_c2_ge hC1_card2; omega
        rcases multiset_sub_replicate (v := 2) (k := 3) hB_c2_3 with ⟨B_rest, hBr_eq⟩
        have hBr_pos : ∀ x ∈ B_rest, 0 < x := fun x hx =>
          hB_pos x (hBr_eq ▸ Multiset.mem_add.mpr (Or.inr hx))
        have hBr_card : B_rest.card + 3 = B₁'.card := by
          have := congrArg Multiset.card hBr_eq; simp at this; clear * - this; omega
        have hBr_sum : B_rest.sum + 6 = B₁'.sum := by
          have := congrArg Multiset.sum hBr_eq; simp at this; clear * - this; omega
        have hMT : HasMultiTree (d₁ - 5) (1 ::ₘ 1 ::ₘ B_rest) C₁'' := by
          apply universal_multiTree ((1 ::ₘ 1 ::ₘ B_rest).card + C₁''.card) rfl
            Multiset.cons_ne_zero hC1''_0
            (fun x hx => by
              rcases Multiset.mem_cons.mp hx with rfl | h
              · exact Nat.one_pos
              · rcases Multiset.mem_cons.mp h with rfl | h'
                · exact Nat.one_pos
                · exact hBr_pos x h')
            hC1''_pos
            (by simp only [Multiset.sum_cons]; clear * - hB_sum hBr_sum; omega)
            (by clear * - hC_sum hC1''_sum; omega)
          rw [multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 _))), one_mul]
          simp only [Multiset.card_cons]; clear * - hBr_card hC1''_card hs1; omega
        have hgl := glue_faceAndEdge_multiTree (k₂ := B₁'.card + C₁'.card - 3)
          (by simp only [Multiset.card_cons]; clear * - hBr_card hC1''_card; omega)
          gadget_1_22_v3_y1 hMT
        have ha_eq : (4 + (B₁'.card + C₁'.card - 3)) ::ₘ (({2} : Multiset ℕ) +
            Multiset.replicate (d₁ - 5 - (B₁'.card + C₁'.card - 3)) 1) =
            (B₁'.card + C₁'.card + 1) ::ₘ 2 ::ₘ Multiset.replicate (d₁ - (B₁'.card + C₁'.card + 1) - 1) 1 := by
          rw [show 4 + (B₁'.card + C₁'.card - 3) = B₁'.card + C₁'.card + 1 by clear * - hB_card2 hC_card1; omega,
            show d₁ - 5 - (B₁'.card + C₁'.card - 3) = d₁ - (B₁'.card + C₁'.card + 1) - 1 by
              clear * - hs1 hB_card2 hC_card1; omega, Multiset.singleton_add]
        have hb_eq' : (1 + 1) ::ₘ ((1 ::ₘ 2 ::ₘ ({2} : Multiset ℕ)) + (1 ::ₘ B_rest)) = 1 ::ₘ 1 ::ₘ B₁' := by
          rw [hBr_eq, show Multiset.replicate 3 2 = 2 ::ₘ 2 ::ₘ ({2} : Multiset ℕ) from rfl]
          simp only [← Multiset.singleton_add]; abel
        have hc_eq' : (3 ::ₘ ({3} : Multiset ℕ)) + C₁'' = (2 + 1) ::ₘ C₁' := by
          rw [hC1_eq]; simp only [← Multiset.singleton_add]; abel
        rw [ha_eq, hb_eq', hc_eq'] at hgl
        exact hasEdgeAt_cast (by clear * - hB_sum hBr_sum; omega) hgl

/-- Valid `s₁` selector for `E1_two_leaf` off the `w₂ = v₂` diagonal (`sb + w + 2 ≠ sc + v`):
    setting `d₁ := min (min (f_a + s + 1) (sc + v - 1)) (sb + w)` produces either
    `lift_p2` on `T₁` (`2 ≤ v₁`, `w - w₁ ≠ v - (v₁ + 1)`) or `lift_p2` on `T₂` (`v₁ = 1, w₁ = w - 1, s₁ ≤ s`). -/
private lemma choose_s1_valid_E1_two_leaf {f_a s w v sc sb : ℕ}
    (hs : 1 ≤ s) (hw : 3 ≤ w) (hv : 4 ≤ v)
    (hsc_lo : f_a + 3 ≤ sc + v) (hsc_hi : sc + 1 ≤ f_a + s)
    (hsb_fa : f_a + 1 ≤ sb + w) (hsb_sc : sc + 1 ≤ sb + w)
    (hsb_hi1 : sb + 1 ≤ f_a + s) (hsb_hi2 : sb + 4 ≤ sc + v)
    (hdiag : sb + w + 2 ≠ sc + v) :
    ∃ s1 : ℕ, 1 ≤ s1 ∧ s1 ≤ s + 1 ∧
      let w₁ := f_a + s1 - 1 - sb
      let v₁ := f_a + s1 - sc
      1 ≤ w₁ ∧ w₁ < w ∧ 1 ≤ v₁ ∧ v₁ + 1 < v ∧
      sb + 1 + w₁ = f_a + s1 ∧ sc + v₁ = f_a + s1 ∧
      ((2 ≤ v₁ ∧ w - w₁ ≠ v - (v₁ + 1)) ∨ (v₁ = 1 ∧ w₁ = w - 1 ∧ s1 ≤ s)) := by
  let d₁ := min (min (f_a + s + 1) (sc + v - 2)) (sb + w)
  have hd_ge : f_a + 1 ≤ d₁ := by dsimp [d₁]; omega
  have hd_le_s : d₁ ≤ f_a + s + 1 := by dsimp [d₁]; omega
  have hd_le_sc : d₁ ≤ sc + v - 2 := by dsimp [d₁]; omega
  have hd_le_sb : d₁ ≤ sb + w := by dsimp [d₁]; omega
  have hd_ge_sc : sc + 1 ≤ d₁ := by dsimp [d₁]; omega
  have hd_ge_sb : sb + 2 ≤ d₁ := by dsimp [d₁]; omega
  refine ⟨d₁ - f_a, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, ?_⟩
  by_cases hv1_2 : 2 ≤ d₁ - sc
  · left; exact ⟨by omega, by omega⟩
  · right
    have hv1_eq : d₁ - sc = 1 := by omega
    have hd_eq : d₁ = sc + 1 := by omega
    have hdw : d₁ = sb + w := by dsimp [d₁] at hd_eq ⊢; omega
    exact ⟨by omega, by omega, by omega⟩

/-- Direct gluing driver for `E1_two_leaf` from an off-diagonal split `(Sc1, Sc2, Sb1, Sb2)`. -/
private lemma realizable_E1_two_leaf_of_pair {d f_a f_b s w v kb kc : ℕ}
    {b c Rb Rc : Multiset ℕ} {Lb_f Lc_f : List ℕ}
    (hd : d = f_a + f_b + 2 + s) (hfa : 4 ≤ f_a) (hfb : 4 ≤ f_b) (hs : 1 ≤ s)
    (hw : 3 ≤ w) (hv : 4 ≤ v)
    (hcard : b.card + c.card = f_a + f_b + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ ((Lb_f : Multiset ℕ) + Rb))
    (hc_eq : c = v ::ₘ ((Lc_f : Multiset ℕ) + Rc))
    (hRb_ge2 : ∀ x ∈ Rb, 2 ≤ x) (hRc_ge2 : ∀ y ∈ Rc, 2 ≤ y)
    (hLb_ge2 : ∀ x ∈ Lb_f, 2 ≤ x) (hLc_ge2 : ∀ y ∈ Lc_f, 2 ≤ y)
    (hR_card : Rb.card + Rc.card = 2) (hR_gcd : (Rb + Rc).gcd = 1)
    (hT2_case3 : 5 ≤ v ∨ (∃ x ∈ Rb, 3 ≤ x) ∨ (∃ y ∈ Rc, 3 ≤ y))
    (hK : kb + kc = f_a - 2)
    (Sc1 Sc2 Sb1 Sb2 : Multiset ℕ)
    (hLc_sp : (Lc_f : Multiset ℕ) = Sc1 + Sc2) (hSc1_card : Sc1.card = kc)
    (hLb_sp : (Lb_f : Multiset ℕ) = Sb1 + Sb2) (hSb1_card : Sb1.card = kb)
    (hsc_lo : f_a + 3 ≤ Sc1.sum + v) (hsc_hi : Sc1.sum + 1 ≤ f_a + s)
    (hsb_fa : f_a + 1 ≤ Sb1.sum + w) (hsb_sc : Sc1.sum + 1 ≤ Sb1.sum + w)
    (hsb_hi1 : Sb1.sum + 1 ≤ f_a + s) (hsb_hi2 : Sb1.sum + 4 ≤ Sc1.sum + v)
    (hdiag : Sb1.sum + w + 2 ≠ Sc1.sum + v) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hfb
  have hSb1_ge2 : ∀ x ∈ Sb1, 2 ≤ x := fun x hx =>
    hLb_ge2 x (Multiset.mem_coe.mp (hLb_sp ▸ Multiset.mem_add.mpr (Or.inl hx)))
  have hSb2_ge2 : ∀ x ∈ Sb2, 2 ≤ x := fun x hx =>
    hLb_ge2 x (Multiset.mem_coe.mp (hLb_sp ▸ Multiset.mem_add.mpr (Or.inr hx)))
  have hSc1_ge2 : ∀ y ∈ Sc1, 2 ≤ y := fun y hy =>
    hLc_ge2 y (Multiset.mem_coe.mp (hLc_sp ▸ Multiset.mem_add.mpr (Or.inl hy)))
  have hSc2_ge2 : ∀ y ∈ Sc2, 2 ≤ y := fun y hy =>
    hLc_ge2 y (Multiset.mem_coe.mp (hLc_sp ▸ Multiset.mem_add.mpr (Or.inr hy)))
  have hSb1_pos : ∀ x ∈ Sb1, 0 < x := fun x hx => by have := hSb1_ge2 x hx; omega
  have hSc1_pos : ∀ y ∈ Sc1, 0 < y := fun y hy => by have := hSc1_ge2 y hy; omega
  have hb_card_eq : Lb_f.length + Rb.card + 3 = b.card := by
    have := congrArg Multiset.card hb_eq; simp at this; omega
  have hc_card_eq : Lc_f.length + Rc.card + 1 = c.card := by
    have := congrArg Multiset.card hc_eq; simp at this; omega
  have hSb2_card : Sb2.card + kb = Lb_f.length := by
    have := congrArg Multiset.card hLb_sp; simp [hSb1_card] at this; omega
  have hSc2_card : Sc2.card + kc = Lc_f.length := by
    have := congrArg Multiset.card hLc_sp; simp [hSc1_card] at this; omega
  have hb_sum_eq : Sb1.sum + Sb2.sum + Rb.sum + w + 2 = d := by
    have h1 := congrArg Multiset.sum hb_eq; have h2 := congrArg Multiset.sum hLb_sp
    simp at h1 h2; omega
  have hc_sum_eq : Sc1.sum + Sc2.sum + Rc.sum + v = d := by
    have h1 := congrArg Multiset.sum hc_eq; have h2 := congrArg Multiset.sum hLc_sp
    simp at h1 h2; omega
  rcases choose_s1_valid_E1_two_leaf hs hw hv hsc_lo hsc_hi hsb_fa hsb_sc hsb_hi1 hsb_hi2 hdiag with
    ⟨s1, hs1_1, hs1_le, hw1_1, hw1_lt, hv1_1, hv1_lt, hsb_eq, hsc_eq, hbranch⟩
  set w₁ := f_a + s1 - 1 - Sb1.sum
  set v₁ := f_a + s1 - Sc1.sum
  have hB2R_ge2 : ∀ x ∈ Sb2 + Rb, 2 ≤ x := fun x hx =>
    (Multiset.mem_add.mp hx).elim (hSb2_ge2 x) (hRb_ge2 x)
  have hC2R_ge2 : ∀ y ∈ Sc2 + Rc, 2 ≤ y := fun y hy =>
    (Multiset.mem_add.mp hy).elim (hSc2_ge2 y) (hRc_ge2 y)
  have hB2R_pos : ∀ x ∈ Sb2 + Rb, 0 < x := fun x hx => by have := hB2R_ge2 x hx; omega
  have hC2R_pos : ∀ y ∈ Sc2 + Rc, 0 < y := fun y hy => by have := hC2R_ge2 y hy; omega
  have hf1_eq : (1 ::ₘ Sb1).card + Sc1.card + 1 = f_a := by
    simp only [Multiset.card_cons, hSb1_card, hSc1_card]; clear * - hfa hK; omega
  have hf2_eq : (Sb2 + Rb).card + (Sc2 + Rc).card + 1 = f_b := by
    simp only [Multiset.card_add]
    clear * - hfa hcard hb_card_eq hc_card_eq hSb2_card hSc2_card hK; omega
  rcases hbranch with ⟨hv1_2, hne2⟩ | ⟨hv1_eq1, hw1_eq, hs1_le_s⟩
  · have hT1 := multiTree_edgeAt_lift_p2 (d₁ := f_a + s1) (w₁ := w₁) (v₁ := v₁)
      (B₁' := 1 ::ₘ Sb1) (C₁' := Sc1)
      (by clear * - hf1_eq hfa; omega) hw1_1 hv1_2 (by clear * - hw1_1 hv1_2; omega)
      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ Nat.one_pos) (hSb1_pos x))
      hSc1_ge2
      (by simp only [Multiset.sum_cons]; clear * - hsb_eq; omega) (by clear * - hsc_eq; omega)
      (by clear * - hf1_eq hs1_1; omega) (Multiset.mem_cons_self 1 _)
    have hgcd2 : ((Sb2 + Rb) + (Sc2 + Rc)).gcd = 1 :=
      multiset_gcd_eq_one_of_le (by
        have h1 : Rb ≤ Sb2 + Rb := Multiset.le_add_left Rb Sb2
        have h2 : Rc ≤ Sc2 + Rc := Multiset.le_add_left Rc Sc2
        exact add_le_add h1 h2) hR_gcd
    have hT2 : HasMultiTreeEdgeAt (f_b + (s + 1 - s1))
        ((w - w₁) ::ₘ (Sb2 + Rb)) ((v - (v₁ + 1)) ::ₘ (Sc2 + Rc)) (w - w₁) (v - (v₁ + 1)) :=
      universal_multiTree_edgeAt_ne_gcd1 (min (w - w₁) (v - (v₁ + 1)) - 1)
        (by clear * - hw1_lt hv1_lt; omega) hne2 hB2R_ge2 hC2R_ge2
        (by simp only [Multiset.sum_add]; clear * - hd hb_sum_eq hsb_eq hw1_lt hs1_le; omega)
        (by simp only [Multiset.sum_add]; clear * - hd hc_sum_eq hsc_eq hv1_lt hs1_le; omega) hgcd2
    apply realizable_cast (show (f_a + s1 + 1) + (f_b + (s + 1 - s1)) = d by clear * - hd hs1_le; omega)
    rcases glue_2edge_gen hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx, hf1_eq, hf2_eq,
          show f_a + s1 - f_a - 1 = s1 - 1 by clear * - hs1_1; omega,
          show f_b + (s + 1 - s1) - f_b = s + 1 - s1 by clear * -; omega]
      have hrep : Multiset.replicate (s1 - 1) 1 + Multiset.replicate (s + 1 - s1) 1 =
          Multiset.replicate s 1 := by
        rw [← Multiset.replicate_add, show (s1 - 1) + (s + 1 - s1) = s by clear * - hs1_1 hs1_le; omega]
      calc (f_a ::ₘ 2 ::ₘ Multiset.replicate (s1 - 1) 1) + (f_b ::ₘ Multiset.replicate (s + 1 - s1) 1)
          = f_a ::ₘ f_b ::ₘ 2 ::ₘ (Multiset.replicate (s1 - 1) 1 + Multiset.replicate (s + 1 - s1) 1) := by
              simp only [← Multiset.singleton_add]; abel
        _ = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 := by rw [hrep]
    · rw [hfy, hb_eq, hLb_sp, show w₁ + (w - w₁) = w by clear * - hw1_lt; omega]
      simp only [← Multiset.singleton_add]; abel
    · rw [hfz, hc_eq, hLc_sp, show v₁ + 1 + (v - (v₁ + 1)) = v by clear * - hv1_lt; omega]
      simp only [← Multiset.singleton_add]; abel
  · -- Branch 2: v1 = 1, w1 = w - 1, s1 <= s -> T1 has (w-1, 1) with 1 in B1', T2 lifted by multiTree_edgeAt_lift_p2_w1_no1!
    have hT1 : HasMultiTreeEdgeAt (f_a + s1) ((w - 1) ::ₘ 1 ::ₘ Sb1) (1 ::ₘ Sc1) (w - 1) 1 :=
      universal_multiTree_edgeAt (f_a + s1) (by clear * - hf1_eq hfa; omega)
        (by clear * - hw; omega) le_rfl (by clear * - hw; omega)
        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ Nat.one_pos) (hSb1_pos x))
        hSc1_pos
        (by simp only [Multiset.sum_cons]; clear * - hsb_eq hw1_eq; omega)
        (by clear * - hsc_eq hv1_eq1; omega)
        (by clear * - hf1_eq; omega) (Or.inl (Multiset.mem_cons_self 1 _))
    have hdig_c : 3 ≤ v - 2 ∨ (∃ x ∈ Sb2 + Rb, 3 ≤ x) ∨ (∃ y ∈ Sc2 + Rc, 3 ≤ y) := by
      rcases hT2_case3 with hv5 | ⟨x, hx, hx3⟩ | ⟨y, hy, hy3⟩
      · exact Or.inl (by clear * - hv5; omega)
      · exact Or.inr (Or.inl ⟨x, Multiset.mem_add.mpr (Or.inr hx), hx3⟩)
      · exact Or.inr (Or.inr ⟨y, Multiset.mem_add.mpr (Or.inr hy), hy3⟩)
    have hT2 := multiTree_edgeAt_lift_p2_w1_no1 (d₁ := f_b + (s + 1 - s1)) (v₁ := v - 2)
      (B₁' := Sb2 + Rb) (C₁' := Sc2 + Rc)
      (by clear * - hv; omega) hB2R_pos hC2R_pos
      (by simp only [Multiset.sum_add]; clear * - hd hb_sum_eq hsb_eq hw1_eq hw hs1_le_s; omega)
      (by simp only [Multiset.sum_add]; clear * - hd hc_sum_eq hsc_eq hv1_eq1 hv hs1_le_s; omega)
      (by clear * - hf2_eq hs1_le_s; omega) hdig_c
    apply realizable_cast (show (f_b + (s + 1 - s1) + 1) + (f_a + s1) = d by clear * - hd hs1_le_s; omega)
    rcases glue_2edge_gen hT2 hT1 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx, hf1_eq, hf2_eq,
          show f_a + s1 - f_a = s1 by clear * -; omega,
          show f_b + (s + 1 - s1) - f_b - 1 = s - s1 by clear * - hs1_le_s; omega]
      have hrep : Multiset.replicate (s - s1) 1 + Multiset.replicate s1 1 = Multiset.replicate s 1 := by
        rw [← Multiset.replicate_add, show (s - s1) + s1 = s by clear * - hs1_le_s; omega]
      calc (f_b ::ₘ 2 ::ₘ Multiset.replicate (s - s1) 1) + (f_a ::ₘ Multiset.replicate s1 1)
          = f_a ::ₘ f_b ::ₘ 2 ::ₘ (Multiset.replicate (s - s1) 1 + Multiset.replicate s1 1) := by
              simp only [← Multiset.singleton_add]; abel
        _ = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 := by rw [hrep]
    · rw [hfy, hb_eq, hLb_sp, show 1 + (w - 1) = w by clear * - hw; omega]
      simp only [← Multiset.singleton_add]; abel
    · rw [hfz, hc_eq, hLc_sp, show (v - 2 + 1) + 1 = v by clear * - hv; omega]
      simp only [← Multiset.singleton_add]; abel

/-- Key `2 * d₁`-cancellation bound on the diagonal `Sb1.sum + w + 2 = Sc1.sum + v`:
    whenever `Rb + Rc` contains an odd element `≥ 3` and all elements of `Sb2 + Rb + Sc2 + Rc` are `≥ 2`,
    any diagonal split automatically satisfies `Sc1.sum + v ≤ f_a + s + 2` (forcing `R_sb = Sc1.sum + v - 3`)! -/
private lemma e1_two_leaf_diag_bound {d f_a f_b s w v kb kc o : ℕ}
    {b c Rb Rc Sc1 Sc2 Sb1 Sb2 : Multiset ℕ} {Lb_f Lc_f : List ℕ}
    (hd : d = f_a + f_b + 2 + s) (hfa : 2 ≤ f_a)
    (hcard : b.card + c.card = f_a + f_b + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ ((Lb_f : Multiset ℕ) + Rb))
    (hc_eq : c = v ::ₘ ((Lc_f : Multiset ℕ) + Rc))
    (hRb_ge2 : ∀ x ∈ Rb, 2 ≤ x) (hRc_ge2 : ∀ y ∈ Rc, 2 ≤ y)
    (hLb_ge2 : ∀ x ∈ Lb_f, 2 ≤ x) (hLc_ge2 : ∀ y ∈ Lc_f, 2 ≤ y)
    (hR_card : Rb.card + Rc.card = 2)
    (ho_mem : o ∈ Rb + Rc) (ho3 : 3 ≤ o)
    (hK : kb + kc = f_a - 2)
    (hLc_sp : (Lc_f : Multiset ℕ) = Sc1 + Sc2) (hSc1_card : Sc1.card = kc)
    (hLb_sp : (Lb_f : Multiset ℕ) = Sb1 + Sb2) (hSb1_card : Sb1.card = kb)
    (hdiag : Sb1.sum + w + 2 = Sc1.sum + v) :
    Sc1.sum + v ≤ f_a + s + 2 := by
  have hb_card_eq : Lb_f.length + Rb.card + 3 = b.card := by
    have := congrArg Multiset.card hb_eq; simp at this; omega
  have hc_card_eq : Lc_f.length + Rc.card + 1 = c.card := by
    have := congrArg Multiset.card hc_eq; simp at this; omega
  have hSb2_card : Sb2.card + kb = Lb_f.length := by
    have := congrArg Multiset.card hLb_sp; simp [hSb1_card] at this; omega
  have hSc2_card : Sc2.card + kc = Lc_f.length := by
    have := congrArg Multiset.card hLc_sp; simp [hSc1_card] at this; omega
  have hb_sum_eq : Sb1.sum + Sb2.sum + Rb.sum + w + 2 = d := by
    have h1 := congrArg Multiset.sum hb_eq; have h2 := congrArg Multiset.sum hLb_sp
    simp at h1 h2; omega
  have hc_sum_eq : Sc1.sum + Sc2.sum + Rc.sum + v = d := by
    have h1 := congrArg Multiset.sum hc_eq; have h2 := congrArg Multiset.sum hLc_sp
    simp at h1 h2; omega
  have hall2 : ∀ z ∈ (Sb2 + Rb) + (Sc2 + Rc), 2 ≤ z := fun z hz => by
    rcases Multiset.mem_add.mp hz with h1 | h2
    · rcases Multiset.mem_add.mp h1 with h | h
      · exact hLb_ge2 z (Multiset.mem_coe.mp (hLb_sp ▸ Multiset.mem_add.mpr (Or.inr h)))
      · exact hRb_ge2 z h
    · rcases Multiset.mem_add.mp h2 with h | h
      · exact hLc_ge2 z (Multiset.mem_coe.mp (hLc_sp ▸ Multiset.mem_add.mpr (Or.inr h)))
      · exact hRc_ge2 z h
  have ho_in : o ∈ (Sb2 + Rb) + (Sc2 + Rc) := by
    rcases Multiset.mem_add.mp ho_mem with h | h
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr h)))
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr h)))
  have her := Multiset.cons_erase ho_in
  have her_ge : 2 * (((Sb2 + Rb) + (Sc2 + Rc)).erase o).card ≤ (((Sb2 + Rb) + (Sc2 + Rc)).erase o).sum := by
    have := multiset_sum_ge_mul_card (s := ((Sb2 + Rb) + (Sc2 + Rc)).erase o) (m := 2)
      (fun z hz => hall2 z (Multiset.mem_of_mem_erase hz))
    omega
  have hsum_ge : 2 * ((Sb2 + Rb) + (Sc2 + Rc)).card + 1 ≤ ((Sb2 + Rb) + (Sc2 + Rc)).sum := by
    have hc := congrArg Multiset.card her; have hs := congrArg Multiset.sum her
    simp only [Multiset.card_cons, Multiset.sum_cons] at hc hs; omega
  simp only [Multiset.card_add, Multiset.sum_add] at hsum_ge
  omega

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

/-- Dropping `r ≤ L.count 2` leading `2`s from a sorted list with all elements `≥ 2`. -/
private lemma list_drop_twos_eq {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hge2 : ∀ x ∈ L, 2 ≤ x) {r : ℕ} (hr : r ≤ L.count 2) :
    L = List.replicate r 2 ++ L.drop r ∧
    (L.drop r).Pairwise (· ≤ ·) ∧
    (L.drop r).length + r = L.length ∧
    (L.drop r).sum + 2 * r = L.sum := by
  have hr_le : r ≤ L.length := le_trans hr (List.count_le_length)
  have htake : L.take r = List.replicate r 2 := by
    apply List.ext_getElem
    · simp [List.length_take, hr_le]
    · intro i hi1 _
      simp only [List.getElem_take, List.getElem_replicate]
      have hge := hge2 _ (List.getElem_mem (show i < L.length by simp [List.length_take] at hi1; omega))
      by_contra hne
      have hge3 : 3 ≤ L[i]'(by simp [List.length_take] at hi1; omega) := by omega
      have hdrop_no2 : (L.drop i).count 2 = 0 := by
        rw [List.count_eq_zero]; intro h2
        rcases List.getElem_of_mem h2 with ⟨j, hj, hj2⟩
        rw [List.getElem_drop] at hj2
        have hm := list_getElem_mono_of_pairwise hsort (i := i) (j := i + j) (by omega)
          (by simp [List.length_drop] at hj; omega)
        omega
      have hcnt : L.count 2 = (L.take i).count 2 + (L.drop i).count 2 := by
        conv_lhs => rw [← List.take_append_drop i L]
        rw [List.count_append]
      have hle_i : (L.take i).count 2 ≤ i := by
        have := List.count_le_length (a := 2) (l := L.take i)
        simp [List.length_take] at this; omega
      simp [List.length_take] at hi1; omega
  have heq : L = List.replicate r 2 ++ L.drop r := by
    rw [← htake, List.take_append_drop]
  have hsort_d : (L.drop r).Pairwise (· ≤ ·) := by
    rw [heq] at hsort; exact (List.pairwise_append.mp hsort).2.1
  have hlen : (L.drop r).length + r = L.length := by
    simp [List.length_drop]; omega
  have hsum : (L.drop r).sum + 2 * r = L.sum := by
    have := congrArg List.sum heq; simp at this; omega
  exact ⟨heq, hsort_d, hlen, hsum⟩

/-- Count lower bound on `2`s in a list with all elements `≥ 2` (and optionally `3 ∉ L`). -/
private lemma list_count2_ge_of_sum {L : List ℕ} (hge2 : ∀ x ∈ L, 2 ≤ x) :
    L.length ≤ L.count 2 + (L.sum - 2 * L.length) := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha := hge2 a List.mem_cons_self
    have htl := fun x hx => hge2 x (List.mem_cons_of_mem _ hx)
    have htl_s := list_length_mul_le_sum (a := 2) htl
    have hih := ih htl
    by_cases ha2 : a = 2
    · subst ha2; simp [List.count_cons_self]; omega
    · simp [List.count_cons_of_ne ha2]; omega

private lemma list_count2_ge_of_no3 {L : List ℕ} (hge2 : ∀ x ∈ L, 2 ≤ x) (hno3 : 3 ∉ L) :
    2 * L.length ≤ 2 * L.count 2 + (L.sum - 2 * L.length) := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha := hge2 a List.mem_cons_self
    have ha3 : a ≠ 3 := fun h => hno3 (h ▸ List.mem_cons_self)
    have htl := fun x hx => hge2 x (List.mem_cons_of_mem _ hx)
    have hno3_tl : 3 ∉ tl := fun h => hno3 (List.mem_cons_of_mem _ h)
    have htl_s := list_length_mul_le_sum (a := 2) htl
    have hih := ih htl hno3_tl
    by_cases ha2 : a = 2
    · subst ha2; simp [List.count_cons_self]; omega
    · simp [List.count_cons_of_ne ha2]; omega

/-- Any list with all elements `≥ 2` and excess `L.sum = 2 * L.length + 1` must contain `3`. -/
private lemma list_exists_three_of_excess_one {L : List ℕ}
    (hge2 : ∀ x ∈ L, 2 ≤ x) (hex : L.sum = 2 * L.length + 1) : 3 ∈ L := by
  induction L with
  | nil => simp at hex
  | cons a tl ih =>
    have ha := hge2 a List.mem_cons_self
    have htl := fun x hx => hge2 x (List.mem_cons_of_mem _ hx)
    have hts := list_length_mul_le_sum (a := 2) htl
    simp at hex
    by_cases ha3 : a = 3
    · subst ha3; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih htl (by omega))

/-- Pick opposite-side `(Rb, Rc) = ({2*m+1}, {2})` or `({2}, {2*m+1})` (`m ≥ 1`), preferring `m = 1`,
    with exact `2`-count bounds on the remaining `2`-side list. -/
private lemma pick_opp_2odd {d q t s w v : ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s) (hw3 : 3 ≤ w) (hv5 : 5 ≤ v)
    (hd : d = t + q + 2 + s)
    (hnb_ge : s ≤ Lb.length) (hnc_ge : s + 2 ≤ Lc.length)
    (hcard : Lb.length + Lc.length + 3 = t + q)
    (hb_sum : w + 2 + Lb.sum = d) (hc_sum : v + Lc.sum = d)
    (hLb_b : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ w) (hLc_b : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ v)
    (hodd : (∃ x ∈ Lb, Odd x) ∨ (∃ y ∈ Lc, Odd y)) :
    ∃ (m : ℕ) (isB : Bool) (Lb_f Lc_f : List ℕ),
      1 ≤ m ∧ Lb_f.Pairwise (· ≤ ·) ∧ Lc_f.Pairwise (· ≤ ·) ∧
      (∀ x ∈ Lb_f, 2 ≤ x ∧ x ≤ w) ∧ (∀ y ∈ Lc_f, 2 ≤ y ∧ y ≤ v) ∧
      (2 ≤ m → ¬ (3 ∈ Lb ∧ 2 ∈ Lc) ∧ ¬ (2 ∈ Lb ∧ 3 ∈ Lc)) ∧
      (isB = false → ¬ (3 ∈ Lb ∧ 2 ∈ Lc)) ∧
      ((isB = true ∧
          (Lb : Multiset ℕ) = (Lb_f : Multiset ℕ) + {2 * m + 1} ∧
          (Lc : Multiset ℕ) = (Lc_f : Multiset ℕ) + {2} ∧
          2 * m + 1 ≤ w ∧ 2 * m ≤ s + 1 ∧
          (2 ≤ m → m + 1 ≤ Lc_f.count 2)) ∨
       (isB = false ∧
          (Lb : Multiset ℕ) = (Lb_f : Multiset ℕ) + {2} ∧
          (Lc : Multiset ℕ) = (Lc_f : Multiset ℕ) + {2 * m + 1} ∧
          2 * m + 1 ≤ v ∧ 2 * m ≤ s + 2 ∧
          (2 ≤ m → m - 1 ≤ Lb_f.count 2) ∧
          (2 ≤ m → 3 ∉ Lb → 2 * m - 3 ≤ Lb_f.count 2) ∧
          (2 ≤ m → 3 ∈ Lb → 2 * m - 1 ≤ Lb_f.count 2))) := by
  have _ := hq4; have _ := hqt
  have hLb_s := list_length_mul_le_sum (a := 2) (fun x hx => (hLb_b x hx).1)
  have hLc_s := list_length_mul_le_sum (a := 2) (fun y hy => (hLc_b y hy).1)
  set eb := Lb.sum - 2 * Lb.length
  set ec := Lc.sum - 2 * Lc.length
  have hex : eb + ec + w + v = 2 * s + 8 := by
    clear * - hLb_s hLc_s hb_sum hc_sum hcard hd; omega
  have hmk : ∀ (L : List ℕ) (a : ℕ), a ∈ L →
      ∃ L' : List ℕ, L'.Pairwise (· ≤ ·) ∧ (L : Multiset ℕ) = (L' : Multiset ℕ) + {a} ∧
        (∀ x ∈ L', x ∈ L) ∧ L'.count 2 = if a = 2 then L.count 2 - 1 else L.count 2 := by
    intro L a ha
    set L0 := L.erase a
    set L' := L0.mergeSort (· ≤ ·)
    have hp : L'.Perm L0 := List.mergeSort_perm L0 (· ≤ ·)
    have hs : L'.Pairwise (· ≤ ·) :=
      (List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
        (fun _ _ _ h1 h2 => by simp at h1 h2 ⊢; omega)
        (fun _ _ => by simp; omega) L0).imp (fun h => by simpa using h)
    have hms : (L : Multiset ℕ) = (L' : Multiset ℕ) + {a} := by
      have h1 : (L' : Multiset ℕ) = (L0 : Multiset ℕ) := Multiset.coe_eq_coe.mpr hp
      rw [h1, Multiset.add_comm, Multiset.singleton_add]
      exact (Multiset.cons_erase (Multiset.mem_coe.mpr ha)).symm
    have hsub : ∀ x ∈ L', x ∈ L := fun x hx => List.mem_of_mem_erase (hp.subset hx)
    have hcnt : L'.count 2 = if a = 2 then L.count 2 - 1 else L.count 2 := by
      rw [hp.count_eq 2, List.count_erase]; by_cases h : a = 2 <;> simp [h]
    exact ⟨L', hs, hms, hsub, hcnt⟩
  -- Priority 1: `3 ∈ Lb ∧ 2 ∈ Lc` (`m = 1, isB = true`).
  by_cases h3b2c : 3 ∈ Lb ∧ 2 ∈ Lc
  · rcases hmk Lb 3 h3b2c.1 with ⟨Lb_f, hsb, hmb, hsubb, _⟩
    rcases hmk Lc 2 h3b2c.2 with ⟨Lc_f, hsc, hmc, hsubc, _⟩
    refine ⟨1, true, Lb_f, Lc_f, le_rfl, hsb, hsc,
      fun x hx => hLb_b x (hsubb x hx), fun y hy => hLc_b y (hsubc y hy),
      fun h => by omega, fun h => by simp at h, Or.inl ?_⟩
    exact ⟨rfl, hmb, hmc, (hLb_b 3 h3b2c.1).2, by omega, fun h => by omega⟩
  -- Priority 2: `2 ∈ Lb ∧ 3 ∈ Lc` (`m = 1, isB = false`).
  by_cases h2b3c : 2 ∈ Lb ∧ 3 ∈ Lc
  · rcases hmk Lb 2 h2b3c.1 with ⟨Lb_f, hsb, hmb, hsubb, _⟩
    rcases hmk Lc 3 h2b3c.2 with ⟨Lc_f, hsc, hmc, hsubc, _⟩
    refine ⟨1, false, Lb_f, Lc_f, le_rfl, hsb, hsc,
      fun x hx => hLb_b x (hsubb x hx), fun y hy => hLc_b y (hsubc y hy),
      fun h => by omega, fun _ => h3b2c, Or.inr ?_⟩
    exact ⟨rfl, hmb, hmc, (hLc_b 3 h2b3c.2).2, by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
  -- Priority 3: `∃ z ∈ Lb, Odd z` and `2 ∈ Lc`.
  by_cases hzb2c : (∃ z ∈ Lb, Odd z) ∧ 2 ∈ Lc
  · rcases hzb2c with ⟨⟨z, hzm, m, rfl⟩, h2c⟩
    have hm1 : 1 ≤ m := by have := (hLb_b _ hzm).1; omega
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1' : m = 1 := by omega
      subst hm1'; exact h3b2c ⟨hzm, h2c⟩
    have hzw : 2 * m + 1 ≤ w := (hLb_b _ hzm).2
    have heb_ge : 2 * m - 1 ≤ eb := by
      rcases List.mem_iff_append.mp hzm with ⟨l1, l2, hl⟩
      have h1 := list_length_mul_le_sum (L := l1) (a := 2) (fun x hx => (hLb_b x (by rw [hl]; simp [hx])).1)
      have h2 := list_length_mul_le_sum (L := l2) (a := 2) (fun x hx => (hLb_b x (by rw [hl]; simp [hx])).1)
      have hlen := congrArg List.length hl; have hsum := congrArg List.sum hl
      simp at hlen hsum; clear * - h1 h2 hlen hsum hLb_s hm1; omega
    have h2m_s : 2 * m ≤ s + 1 := by clear * - hex hzw heb_ge hv5; omega
    rcases hmk Lb (2 * m + 1) hzm with ⟨Lb_f, hsb, hmb, hsubb, _⟩
    rcases hmk Lc 2 h2c with ⟨Lc_f, hsc, hmc, hsubc, hcntc⟩
    have hcnt_ge : m + 1 ≤ Lc_f.count 2 := by
      by_cases h3c : 3 ∈ Lc
      · have h2nb : 2 ∉ Lb := fun h2b => h2b3c ⟨h2b, h3c⟩
        have heb_big : Lb.length + (2 * m - 2) ≤ eb := by
          rcases List.mem_iff_append.mp hzm with ⟨l1, l2, hl⟩
          have hge3 : ∀ x ∈ Lb, 3 ≤ x := fun x hx => by
            have := (hLb_b x hx).1; by_contra hlt; exact h2nb (by convert hx; omega)
          have h1 := list_length_mul_le_sum (L := l1) (a := 3) (fun x hx => hge3 x (by rw [hl]; simp [hx]))
          have h2 := list_length_mul_le_sum (L := l2) (a := 3) (fun x hx => hge3 x (by rw [hl]; simp [hx]))
          have hlen := congrArg List.length hl; have hsum := congrArg List.sum hl
          simp at hlen hsum; clear * - h1 h2 hlen hsum hLb_s hm2; omega
        have hc2 := list_count2_ge_of_sum (fun y hy => (hLc_b y hy).1)
        simp at hcntc; clear * - hc2 hcntc heb_big hex hzw hv5 hnb_ge hnc_ge hm2; omega
      · have hc2 := list_count2_ge_of_no3 (fun y hy => (hLc_b y hy).1) h3c
        simp at hcntc; clear * - hc2 hcntc heb_ge hex hzw hv5 hnc_ge hm2; omega
    refine ⟨m, true, Lb_f, Lc_f, hm1, hsb, hsc,
      fun x hx => hLb_b x (hsubb x hx), fun y hy => hLc_b y (hsubc y hy),
      fun _ => ⟨h3b2c, h2b3c⟩, fun h => by simp at h, Or.inl ?_⟩
    exact ⟨rfl, hmb, hmc, hzw, h2m_s, fun _ => hcnt_ge⟩
  -- Priority 4: `2 ∈ Lb` and `∃ z ∈ Lc, Odd z`.
  by_cases h2bzc : 2 ∈ Lb ∧ ∃ z ∈ Lc, Odd z
  · rcases h2bzc with ⟨h2b, ⟨z, hzm, m, rfl⟩⟩
    have hm1 : 1 ≤ m := by have := (hLc_b _ hzm).1; omega
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1' : m = 1 := by omega
      subst hm1'; exact h2b3c ⟨h2b, hzm⟩
    have hzv : 2 * m + 1 ≤ v := (hLc_b _ hzm).2
    have hec_ge : 2 * m - 1 ≤ ec := by
      rcases List.mem_iff_append.mp hzm with ⟨l1, l2, hl⟩
      have h1 := list_length_mul_le_sum (L := l1) (a := 2) (fun y hy => (hLc_b y (by rw [hl]; simp [hy])).1)
      have h2 := list_length_mul_le_sum (L := l2) (a := 2) (fun y hy => (hLc_b y (by rw [hl]; simp [hy])).1)
      have hlen := congrArg List.length hl; have hsum := congrArg List.sum hl
      simp at hlen hsum; clear * - h1 h2 hlen hsum hLc_s hm1; omega
    have h2m_s : 2 * m ≤ s + 2 := by clear * - hex hzv hec_ge hw3; omega
    rcases hmk Lb 2 h2b with ⟨Lb_f, hsb, hmb, hsubb, hcntb⟩
    rcases hmk Lc (2 * m + 1) hzm with ⟨Lc_f, hsc, hmc, hsubc, _⟩
    have hcnt_no3 : 3 ∉ Lb → 2 * m - 3 ≤ Lb_f.count 2 := fun h3nb => by
      have hb2 := list_count2_ge_of_no3 (fun x hx => (hLb_b x hx).1) h3nb
      simp at hcntb; clear * - hb2 hcntb hec_ge hex hzv hw3 hnb_ge hm2; omega
    have hcnt_has3 : 3 ∈ Lb → 2 * m - 1 ≤ Lb_f.count 2 := fun h3b => by
      have h2nc : 2 ∉ Lc := fun h2c => h3b2c ⟨h3b, h2c⟩
      have hec_big : Lc.length + (2 * m - 2) ≤ ec := by
        rcases List.mem_iff_append.mp hzm with ⟨l1, l2, hl⟩
        have hge3 : ∀ y ∈ Lc, 3 ≤ y := fun y hy => by
          have := (hLc_b y hy).1; by_contra hlt; exact h2nc (by convert hy; omega)
        have h1 := list_length_mul_le_sum (L := l1) (a := 3) (fun y hy => hge3 y (by rw [hl]; simp [hy]))
        have h2 := list_length_mul_le_sum (L := l2) (a := 3) (fun y hy => hge3 y (by rw [hl]; simp [hy]))
        have hlen := congrArg List.length hl; have hsum := congrArg List.sum hl
        simp at hlen hsum; clear * - h1 h2 hlen hsum hLc_s hm2; omega
      have hb2 := list_count2_ge_of_sum (fun x hx => (hLb_b x hx).1)
      simp at hcntb; clear * - hb2 hcntb hec_big hex hzv hw3 hnb_ge hnc_ge hm2; omega
    have hcnt_ge : m - 1 ≤ Lb_f.count 2 := by
      by_cases h3b : 3 ∈ Lb
      · have := hcnt_has3 h3b; omega
      · have := hcnt_no3 h3b; omega
    refine ⟨m, false, Lb_f, Lc_f, hm1, hsb, hsc,
      fun x hx => hLb_b x (hsubb x hx), fun y hy => hLc_b y (hsubc y hy),
      fun _ => ⟨h3b2c, h2b3c⟩, fun _ => h3b2c, Or.inr ?_⟩
    exact ⟨rfl, hmb, hmc, hzv, h2m_s, fun _ => hcnt_ge, fun _ => hcnt_no3, fun _ => hcnt_has3⟩
  -- Otherwise impossible: `eb + ec + w + v > 2*s + 8`.
  exfalso
  rcases hodd with ⟨zb, hzb, hozb⟩ | ⟨zc, hzc, hozc⟩
  · have h2nc : 2 ∉ Lc := fun h2c => hzb2c ⟨⟨zb, hzb, hozb⟩, h2c⟩
    by_cases hoddc : ∃ zc ∈ Lc, Odd zc
    · have h2nb : 2 ∉ Lb := fun h2b => h2bzc ⟨h2b, hoddc⟩
      have h1 := list_length_mul_le_sum (a := 3) (L := Lb) (fun x hx => by
        have := (hLb_b x hx).1; by_contra hlt; exact h2nb (by convert hx; omega))
      have h2 := list_length_mul_le_sum (a := 3) (L := Lc) (fun y hy => by
        have := (hLc_b y hy).1; by_contra hlt; exact h2nc (by convert hy; omega))
      clear * - h1 h2 hex hnb_ge hnc_ge hw3 hv5 hLb_s hLc_s; omega
    · have hge4 : ∀ y ∈ Lc, 4 ≤ y := fun y hy => by
        have h2 := (hLc_b y hy).1
        have hev : Even y := Nat.not_odd_iff_even.mp (fun ho => hoddc ⟨y, hy, ho⟩)
        rcases hev with ⟨r, rfl⟩
        by_contra hlt; exact h2nc (by convert hy; omega)
      have h2 := list_length_mul_le_sum (a := 4) hge4
      clear * - h2 hex hnc_ge hw3 hv5 hLc_s; omega
  · have h2nb : 2 ∉ Lb := fun h2b => h2bzc ⟨h2b, ⟨zc, hzc, hozc⟩⟩
    by_cases hoddb : ∃ zb ∈ Lb, Odd zb
    · have h2nc : 2 ∉ Lc := fun h2c => hzb2c ⟨hoddb, h2c⟩
      have h1 := list_length_mul_le_sum (a := 3) (L := Lb) (fun x hx => by
        have := (hLb_b x hx).1; by_contra hlt; exact h2nb (by convert hx; omega))
      have h2 := list_length_mul_le_sum (a := 3) (L := Lc) (fun y hy => by
        have := (hLc_b y hy).1; by_contra hlt; exact h2nc (by convert hy; omega))
      clear * - h1 h2 hex hnb_ge hnc_ge hw3 hv5 hLb_s hLc_s; omega
    · have hge4 : ∀ x ∈ Lb, 4 ≤ x := fun x hx => by
        have h2 := (hLb_b x hx).1
        have hev : Even x := Nat.not_odd_iff_even.mp (fun ho => hoddb ⟨x, hx, ho⟩)
        rcases hev with ⟨r, rfl⟩
        by_contra hlt; exact h2nb (by convert hx; omega)
      have h1 := list_length_mul_le_sum (a := 4) hge4
      have hw4 : 4 ≤ w := by
        have hne : 0 < Lb.length := by omega
        exact le_trans (hge4 _ (List.getElem_mem hne)) (hLb_b _ (List.getElem_mem hne)).2
      have hec1 : 1 ≤ ec := by
        rcases List.mem_iff_append.mp hzc with ⟨l1, l2, hl⟩
        have hzc3 : 3 ≤ zc := by have := (hLc_b zc hzc).1; rcases hozc with ⟨r, rfl⟩; omega
        have h1' := list_length_mul_le_sum (L := l1) (a := 2) (fun y hy => (hLc_b y (by rw [hl]; simp [hy])).1)
        have h2' := list_length_mul_le_sum (L := l2) (a := 2) (fun y hy => (hLc_b y (by rw [hl]; simp [hy])).1)
        have hlen := congrArg List.length hl; have hsum := congrArg List.sum hl
        simp at hlen hsum; clear * - h1' h2' hlen hsum hzc3 hLc_s; omega
      clear * - h1 hex hw4 hv5 hec1 hnb_ge hLb_s; omega

/-- Generalized diagonal `(2, 2)` closer for `E1_two_leaf` at arbitrary odd `2*m + 1` (`m ≥ 1`),
    using `multiTree_edge_22_of_odd_twos (m := m)` / `multiTree_edge_22_of_twos_odd (m := m)`. -/
private lemma realizable_E1_two_leaf_diag22_gen {d f_a f_b s w v kb kc m : ℕ}
    {b c Rb Rc Sc1 Sc2 Sb1 Sb2 : Multiset ℕ} {Lb_f Lc_f : List ℕ}
    (hd : d = f_a + f_b + 2 + s) (hfa : 4 ≤ f_a) (hfb : 4 ≤ f_b)
    (hw : 3 ≤ w) (hv5 : 5 ≤ v) (hm1 : 1 ≤ m)
    (hcard : b.card + c.card = f_a + f_b + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ ((Lb_f : Multiset ℕ) + Rb))
    (hc_eq : c = v ::ₘ ((Lc_f : Multiset ℕ) + Rc))
    (hLb_ge2 : ∀ x ∈ Lb_f, 2 ≤ x) (hLc_ge2 : ∀ y ∈ Lc_f, 2 ≤ y)
    (hK : kb + kc = f_a - 2)
    (hLc_sp : (Lc_f : Multiset ℕ) = Sc1 + Sc2) (hSc1_card : Sc1.card = kc)
    (hLb_sp : (Lb_f : Multiset ℕ) = Sb1 + Sb2) (hSb1_card : Sb1.card = kb)
    (hdiag : Sb1.sum + w + 2 = Sc1.sum + v)
    (hd1_lo : f_a + 2 ≤ Sb1.sum + w)
    (hopp : (Rb = {2 * m + 1} ∧ Rc = {2} ∧ ∃ Sc2_p : Multiset ℕ, Sc2 = Sc2_p + Multiset.replicate (m - 1) 2 ∧ Sc2_p ≠ 0) ∨
            (Rb = {2} ∧ Rc = {2 * m + 1} ∧ ∃ Sb2_p : Multiset ℕ, Sb2 = Sb2_p + Multiset.replicate (m - 1) 2 ∧ Sb2_p ≠ 0)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hfb
  have hRb_ge2 : ∀ x ∈ Rb, 2 ≤ x := by
    rcases hopp with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> intro x hx <;> simp at hx <;> omega
  have hRc_ge2 : ∀ y ∈ Rc, 2 ≤ y := by
    rcases hopp with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> intro y hy <;> simp at hy <;> omega
  have hR_card : Rb.card + Rc.card = 2 := by
    rcases hopp with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp
  have ho_in : 2 * m + 1 ∈ Rb + Rc := by
    rcases hopp with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp
  have hdiag_ub := e1_two_leaf_diag_bound hd (by omega) hcard hb_sum hc_sum hb_eq hc_eq
    hRb_ge2 hRc_ge2 hLb_ge2 hLc_ge2 hR_card ho_in (by omega) hK hLc_sp hSc1_card hLb_sp hSb1_card hdiag
  have hb_card_eq : Lb_f.length + Rb.card + 3 = b.card := by
    have := congrArg Multiset.card hb_eq; simp at this; clear * - this; omega
  have hc_card_eq : Lc_f.length + Rc.card + 1 = c.card := by
    have := congrArg Multiset.card hc_eq; simp at this; clear * - this; omega
  have hSb2_card : Sb2.card + kb = Lb_f.length := by
    have := congrArg Multiset.card hLb_sp; simp [hSb1_card] at this; clear * - this; omega
  have hSc2_card : Sc2.card + kc = Lc_f.length := by
    have := congrArg Multiset.card hLc_sp; simp [hSc1_card] at this; clear * - this; omega
  have hSb_sum : Sb1.sum + Sb2.sum + Rb.sum + w + 2 = d := by
    have h1 := congrArg Multiset.sum hb_eq; have h2 := congrArg Multiset.sum hLb_sp
    simp at h1 h2; clear * - h1 h2 hb_sum; omega
  have hSc_sum : Sc1.sum + Sc2.sum + Rc.sum + v = d := by
    have h1 := congrArg Multiset.sum hc_eq; have h2 := congrArg Multiset.sum hLc_sp
    simp at h1 h2; clear * - h1 h2 hc_sum; omega
  have hSb1_pos : ∀ x ∈ Sb1, 0 < x := fun x hx => by
    have := hLb_ge2 x (Multiset.mem_coe.mp (hLb_sp ▸ Multiset.mem_add.mpr (Or.inl hx))); omega
  have hSb2_pos : ∀ x ∈ Sb2, 0 < x := fun x hx => by
    have := hLb_ge2 x (Multiset.mem_coe.mp (hLb_sp ▸ Multiset.mem_add.mpr (Or.inr hx))); omega
  have hSc1_ge2 : ∀ y ∈ Sc1, 2 ≤ y := fun y hy =>
    hLc_ge2 y (Multiset.mem_coe.mp (hLc_sp ▸ Multiset.mem_add.mpr (Or.inl hy)))
  have hSc2_pos : ∀ y ∈ Sc2, 0 < y := fun y hy => by
    have := hLc_ge2 y (Multiset.mem_coe.mp (hLc_sp ▸ Multiset.mem_add.mpr (Or.inr hy))); omega
  obtain ⟨d₁, hd₁_eq⟩ : ∃ n, n = Sb1.sum + w - 1 := ⟨_, rfl⟩
  obtain ⟨s1, hs1_eq⟩ : ∃ n, n = d₁ - f_a := ⟨_, rfl⟩
  have hs1_b : 1 ≤ s1 ∧ s1 ≤ s ∧ d₁ = f_a + s1 := by
    clear * - hd₁_eq hs1_eq hd1_lo hdiag hdiag_ub; omega
  have hT1 := multiTree_edgeAt_lift_p2 (d₁ := d₁) (w₁ := w - 2) (v₁ := v - 3)
    (B₁' := 1 ::ₘ Sb1) (C₁' := Sc1)
    (by simp only [Multiset.card_cons, hSb1_card, hSc1_card]; clear * - hK hfa; omega)
    (by clear * - hw; omega) (by clear * - hv5; omega) (by clear * - hw hv5; omega)
    (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => h ▸ Nat.one_pos) (hSb1_pos x))
    hSc1_ge2
    (by simp only [Multiset.sum_cons]; clear * - hd₁_eq hw; omega)
    (by clear * - hd₁_eq hdiag hv5; omega)
    (by simp only [Multiset.card_cons, hSb1_card, hSc1_card]; clear * - hK hfa hs1_b; omega)
    (Multiset.mem_cons_self 1 _)
  have hSb2_ge2 : ∀ x ∈ Sb2, 2 ≤ x := fun x hx =>
    hLb_ge2 x (Multiset.mem_coe.mp (hLb_sp ▸ Multiset.mem_add.mpr (Or.inr hx)))
  have hSc2_ge2 : ∀ y ∈ Sc2, 2 ≤ y := fun y hy =>
    hLc_ge2 y (Multiset.mem_coe.mp (hLc_sp ▸ Multiset.mem_add.mpr (Or.inr hy)))
  have hT2 : HasMultiTreeEdgeAt (f_b + (s + 1 - s1)) (2 ::ₘ (Sb2 + Rb)) (2 ::ₘ (Sc2 + Rc)) 2 2 := by
    rcases hopp with ⟨rfl, rfl, Sc2_p, hSc2_eq, hSc2_ne⟩ | ⟨rfl, rfl, Sb2_p, hSb2_eq, hSb2_ne⟩
    · have hSc2_p_ge2 : ∀ y ∈ Sc2_p, 2 ≤ y := fun y hy => hSc2_ge2 y (by rw [hSc2_eq]; exact Multiset.mem_add.mpr (Or.inl hy))
      have hSc2_p_pos : ∀ y ∈ Sc2_p, 0 < y := fun y hy => by have := hSc2_p_ge2 y hy; omega
      have hSc2_p_c : Sc2_p.card + (m - 1) = Sc2.card := by
        have := congrArg Multiset.card hSc2_eq; simp at this; omega
      have hSc2_p_s : Sc2_p.sum + 2 * (m - 1) = Sc2.sum := by
        have := congrArg Multiset.sum hSc2_eq; simp at this; omega
      have hSb2_2 := Multiset.card_nsmul_le_sum (a := 2) hSb2_ge2
      have hSc2p_2 := Multiset.card_nsmul_le_sum (a := 2) hSc2_p_ge2
      simp only [smul_eq_mul] at hSb2_2 hSc2p_2
      have h1 := multiTree_edge_22_of_odd_twos (d := f_b + (s + 1 - s1)) (m := m)
        (b_rem := Sb2) (c_rem := Sc2_p) hSc2_ne hSb2_pos hSc2_p_pos
        (by clear * - hSb_sum hd₁_eq hs1_b hd hw hm1; simp at hSb_sum; omega)
        (by clear * - hSc_sum hSc2_p_s hd₁_eq hdiag hs1_b hd hv5 hm1; simp at hSc_sum; omega)
        (by simp at hb_card_eq hc_card_eq hSb_sum hSc_sum
            clear * - hSb2_card hSc2_card hSc2_p_c hSc2_p_s hSb2_2 hSc2p_2 hSb_sum hSc_sum
              hd₁_eq hdiag hK hfa hb_card_eq hc_card_eq hcard hs1_b hd hw hv5 hm1; omega)
      have hB2 : (2 ::ₘ (2 * m + 1) ::ₘ Sb2) = 2 ::ₘ (Sb2 + {2 * m + 1}) := by
        congr 1; simp only [← Multiset.singleton_add]; abel
      have hC2 : (2 ::ₘ (Multiset.replicate m 2 + Sc2_p)) = 2 ::ₘ (Sc2 + {2}) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, Multiset.replicate_add, Multiset.replicate_one]
        rw [hSc2_eq]; congr 1; ac_rfl
      rwa [hB2, hC2] at h1
    · have hSb2_p_ge2 : ∀ x ∈ Sb2_p, 2 ≤ x := fun x hx => hSb2_ge2 x (by rw [hSb2_eq]; exact Multiset.mem_add.mpr (Or.inl hx))
      have hSb2_p_pos : ∀ x ∈ Sb2_p, 0 < x := fun x hx => by have := hSb2_p_ge2 x hx; omega
      have hSb2_p_c : Sb2_p.card + (m - 1) = Sb2.card := by
        have := congrArg Multiset.card hSb2_eq; simp at this; omega
      have hSb2_p_s : Sb2_p.sum + 2 * (m - 1) = Sb2.sum := by
        have := congrArg Multiset.sum hSb2_eq; simp at this; omega
      have hSb2p_2 := Multiset.card_nsmul_le_sum (a := 2) hSb2_p_ge2
      have hSc2_2 := Multiset.card_nsmul_le_sum (a := 2) hSc2_ge2
      simp only [smul_eq_mul] at hSb2p_2 hSc2_2
      have h1 := multiTree_edge_22_of_twos_odd (d := f_b + (s + 1 - s1)) (m := m)
        (b_rem := Sb2_p) (c_rem := Sc2) hSb2_ne hSb2_p_pos hSc2_pos
        (by clear * - hSb_sum hSb2_p_s hd₁_eq hs1_b hd hw hm1; simp at hSb_sum; omega)
        (by clear * - hSc_sum hd₁_eq hdiag hs1_b hd hv5 hm1; simp at hSc_sum; omega)
        (by simp at hb_card_eq hc_card_eq hSb_sum hSc_sum
            clear * - hSb2_card hSb2_p_c hSb2_p_s hSc2_card hSb2p_2 hSc2_2 hSb_sum hSc_sum
              hd₁_eq hdiag hK hfa hb_card_eq hc_card_eq hcard hs1_b hd hw hv5 hm1; omega)
      have hB2 : (2 ::ₘ (Multiset.replicate m 2 + Sb2_p)) = 2 ::ₘ (Sb2 + {2}) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, Multiset.replicate_add, Multiset.replicate_one]
        rw [hSb2_eq]; congr 1; ac_rfl
      have hC2 : (2 ::ₘ (2 * m + 1) ::ₘ Sc2) = 2 ::ₘ (Sc2 + {2 * m + 1}) := by
        congr 1; simp only [← Multiset.singleton_add]; abel
      rwa [hB2, hC2] at h1
  have hf1_eq : (1 ::ₘ Sb1).card + Sc1.card + 1 = f_a := by
    simp only [Multiset.card_cons, hSb1_card, hSc1_card]; clear * - hfa hK; omega
  have hf2_eq : (Sb2 + Rb).card + (Sc2 + Rc).card + 1 = f_b := by
    simp only [Multiset.card_add]
    clear * - hfa hcard hb_card_eq hc_card_eq hSb2_card hSc2_card hK; omega
  apply realizable_cast (show (d₁ + 1) + (f_b + (s + 1 - s1)) = d by clear * - hd hs1_b; omega)
  rcases glue_2edge_gen hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hf1_eq, hf2_eq,
        show d₁ - f_a - 1 = s1 - 1 by clear * - hs1_b; omega,
        show f_b + (s + 1 - s1) - f_b = s + 1 - s1 by clear * -; omega]
    have hrep : Multiset.replicate (s1 - 1) 1 + Multiset.replicate (s + 1 - s1) 1 =
        Multiset.replicate s 1 := by
      rw [← Multiset.replicate_add, show (s1 - 1) + (s + 1 - s1) = s by clear * - hs1_b; omega]
    calc (f_a ::ₘ 2 ::ₘ Multiset.replicate (s1 - 1) 1) + (f_b ::ₘ Multiset.replicate (s + 1 - s1) 1)
        = f_a ::ₘ f_b ::ₘ 2 ::ₘ (Multiset.replicate (s1 - 1) 1 + Multiset.replicate (s + 1 - s1) 1) := by
            simp only [← Multiset.singleton_add]; abel
      _ = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 := by rw [hrep]
  · rw [hfy, hb_eq, hLb_sp, show (w - 2) + 2 = w by clear * - hw; omega]
    simp only [← Multiset.singleton_add]; abel
  · rw [hfz, hc_eq, hLc_sp, show (v - 3 + 1) + 2 = v by clear * - hv5; omega]
    simp only [← Multiset.singleton_add]; abel

/-- Close any concrete split `(Sb1, Sb2_p, Sc1, Sc2_p)` of pre-reserved `(Lb_p, Lc_p)` for `v ≥ 5`
    whenever `fa + 3 - v ≤ sc ≤ fa + s - 1`, `fa + 1 - w ≤ sb ≤ fa + s - 1`, `sc + 1 - w ≤ sb ≤ sc + v - 4`,
    and `(sb + w + 2 ≠ sc + v ∨ fa + 2 ≤ sb + w)` (since `Sc2_p = 0` / `Sb2_p = 0` can never hit the diagonal!). -/
private lemma realizable_vge5_pair_close {d f_a f_b s w v kb kc m : ℕ} {isB : Bool}
    {b c Sb1 Sb2_p Sc1 Sc2_p : Multiset ℕ} {Lb_f Lc_f Lb_p Lc_p : List ℕ}
    (hd : d = f_a + f_b + 2 + s) (hfa : 4 ≤ f_a) (hfb : 4 ≤ f_b) (hs : 1 ≤ s)
    (hw : 3 ≤ w) (hv5 : 5 ≤ v) (hm1 : 1 ≤ m)
    (hcard : b.card + c.card = f_a + f_b + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hLb_ge2 : ∀ x ∈ Lb_f, 2 ≤ x) (hLc_ge2 : ∀ y ∈ Lc_f, 2 ≤ y)
    (hres : (isB = true ∧
        b = w ::ₘ 1 ::ₘ 1 ::ₘ ((Lb_f : Multiset ℕ) + {2 * m + 1}) ∧
        c = v ::ₘ ((Lc_f : Multiset ℕ) + {2}) ∧
        (Lb_f : Multiset ℕ) = (Lb_p : Multiset ℕ) ∧
        (Lc_f : Multiset ℕ) = (Lc_p : Multiset ℕ) + Multiset.replicate (m - 1) 2) ∨
      (isB = false ∧
        b = w ::ₘ 1 ::ₘ 1 ::ₘ ((Lb_f : Multiset ℕ) + {2}) ∧
        c = v ::ₘ ((Lc_f : Multiset ℕ) + {2 * m + 1}) ∧
        (Lb_f : Multiset ℕ) = (Lb_p : Multiset ℕ) + Multiset.replicate (m - 1) 2 ∧
        (Lc_f : Multiset ℕ) = (Lc_p : Multiset ℕ)))
    (hK : kb + kc = f_a - 2)
    (hLb_sp : (Lb_p : Multiset ℕ) = Sb1 + Sb2_p) (hSb1_c : Sb1.card = kb)
    (hLc_sp : (Lc_p : Multiset ℕ) = Sc1 + Sc2_p) (hSc1_c : Sc1.card = kc)
    (hsc_lo : f_a + 3 ≤ Sc1.sum + v) (hsc_hi : Sc1.sum + 1 ≤ f_a + s)
    (hsb_lo : f_a + 1 ≤ Sb1.sum + w) (hsb_hi : Sb1.sum + 1 ≤ f_a + s)
    (hrel1 : Sc1.sum + 1 ≤ Sb1.sum + w) (hrel2 : Sb1.sum + 4 ≤ Sc1.sum + v)
    (hdiag_ok : Sb1.sum + w + 2 ≠ Sc1.sum + v ∨ f_a + 2 ≤ Sb1.sum + w) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hgcd : ({2 * m + 1} + {2} : Multiset ℕ).gcd = 1 := by
    change Multiset.gcd ((2 * m + 1) ::ₘ {2}) = 1
    rw [Multiset.gcd_cons, Multiset.gcd_singleton]
    have h1 : Nat.gcd (2 * m + 1) 2 ∣ 2 := Nat.gcd_dvd_right _ _
    have h2 : Nat.gcd (2 * m + 1) 2 ∣ 2 * m + 1 := Nat.gcd_dvd_left _ _
    have hne2 : Nat.gcd (2 * m + 1) 2 ≠ 2 := fun h => by rw [h] at h2; omega
    have hpos : 0 < Nat.gcd (2 * m + 1) 2 := Nat.gcd_pos_of_pos_right _ (by omega)
    have hle : Nat.gcd (2 * m + 1) 2 ≤ 2 := Nat.le_of_dvd (by omega) h1
    show Nat.gcd (2 * m + 1) 2 = 1; clear * - hpos hle hne2; omega
  rcases hres with ⟨_, hb_eq, hc_eq, hLb_p_eq, hLc_p_eq⟩ | ⟨_, hb_eq, hc_eq, hLb_p_eq, hLc_p_eq⟩
  · have hLb_sp' : (Lb_f : Multiset ℕ) = Sb1 + Sb2_p := by rw [hLb_p_eq, hLb_sp]
    have hLc_sp' : (Lc_f : Multiset ℕ) = Sc1 + (Sc2_p + Multiset.replicate (m - 1) 2) := by
      rw [hLc_p_eq, hLc_sp, add_assoc]
    by_cases hneq : Sb1.sum + w + 2 ≠ Sc1.sum + v
    · exact realizable_E1_two_leaf_of_pair hd hfa hfb hs hw (by omega) hcard hb_sum hc_sum hb_eq hc_eq
        (fun x hx => by simp at hx; omega) (fun y hy => by simp at hy; omega) hLb_ge2 hLc_ge2
        (by simp) hgcd (Or.inl hv5) hK Sc1 (Sc2_p + Multiset.replicate (m - 1) 2) Sb1 Sb2_p
        hLc_sp' hSc1_c hLb_sp' hSb1_c hsc_lo hsc_hi hsb_lo hrel1 hsb_hi hrel2 hneq
    · push Not at hneq
      have hd1_lo : f_a + 2 ≤ Sb1.sum + w := hdiag_ok.resolve_left (by omega)
      have hSc2_ne : Sc2_p ≠ 0 := by
        intro h0; rw [h0, zero_add] at hLc_sp'
        have h1 := congrArg Multiset.sum hb_eq; rw [hLb_sp'] at h1; simp [hb_sum] at h1
        have h2 := congrArg Multiset.sum hc_eq; rw [hLc_sp'] at h2; simp [hc_sum] at h2
        clear * - h1 h2 hneq hm1; omega
      exact realizable_E1_two_leaf_diag22_gen hd hfa hfb hw hv5 hm1 hcard hb_sum hc_sum hb_eq hc_eq
        hLb_ge2 hLc_ge2 hK hLc_sp' hSc1_c hLb_sp' hSb1_c hneq hd1_lo
        (Or.inl ⟨rfl, rfl, Sc2_p, rfl, hSc2_ne⟩)
  · have hLb_sp' : (Lb_f : Multiset ℕ) = Sb1 + (Sb2_p + Multiset.replicate (m - 1) 2) := by
      rw [hLb_p_eq, hLb_sp, add_assoc]
    have hLc_sp' : (Lc_f : Multiset ℕ) = Sc1 + Sc2_p := by rw [hLc_p_eq, hLc_sp]
    have hgcd2 : ({2} + {2 * m + 1} : Multiset ℕ).gcd = 1 := by rw [add_comm]; exact hgcd
    by_cases hneq : Sb1.sum + w + 2 ≠ Sc1.sum + v
    · exact realizable_E1_two_leaf_of_pair hd hfa hfb hs hw (by omega) hcard hb_sum hc_sum hb_eq hc_eq
        (fun x hx => by simp at hx; omega) (fun y hy => by simp at hy; omega) hLb_ge2 hLc_ge2
        (by simp) hgcd2 (Or.inl hv5) hK Sc1 Sc2_p Sb1 (Sb2_p + Multiset.replicate (m - 1) 2)
        hLc_sp' hSc1_c hLb_sp' hSb1_c hsc_lo hsc_hi hsb_lo hrel1 hsb_hi hrel2 hneq
    · push Not at hneq
      have hd1_lo : f_a + 2 ≤ Sb1.sum + w := hdiag_ok.resolve_left (by omega)
      have hSb2_ne : Sb2_p ≠ 0 := by
        intro h0; rw [h0, zero_add] at hLb_sp'
        have h1 := congrArg Multiset.sum hb_eq; rw [hLb_sp'] at h1; simp [hb_sum] at h1
        have h2 := congrArg Multiset.sum hc_eq; rw [hLc_sp'] at h2; simp [hc_sum] at h2
        clear * - h1 h2 hneq hm1; omega
      exact realizable_E1_two_leaf_diag22_gen hd hfa hfb hw hv5 hm1 hcard hb_sum hc_sum hb_eq hc_eq
        hLb_ge2 hLc_ge2 hK hLc_sp' hSc1_c hLb_sp' hSb1_c hneq hd1_lo
        (Or.inr ⟨rfl, rfl, Sb2_p, rfl, hSb2_ne⟩)

/-- For `v ≥ 5` and `s ≥ 2`, ANY `P_clean(k) ∧ Q_clean(k)` hit on pre-reserved `(Lb_p, Lc_p)` closes unconditionally! -/
private lemma realizable_vge5_p_hit_close {d f_a f_b s w v kb kc m : ℕ} {isB : Bool}
    {b c : Multiset ℕ} {Lb_f Lc_f Lb_p Lc_p : List ℕ}
    (hd : d = f_a + f_b + 2 + s) (hfa : 4 ≤ f_a) (hfb : 4 ≤ f_b) (hs2 : 2 ≤ s)
    (hw : 3 ≤ w) (hv5 : 5 ≤ v) (hm1 : 1 ≤ m)
    (hcard : b.card + c.card = f_a + f_b + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hLb_ge2 : ∀ x ∈ Lb_f, 2 ≤ x) (hLc_ge2 : ∀ y ∈ Lc_f, 2 ≤ y)
    (hLb_p_sort : Lb_p.Pairwise (· ≤ ·)) (hLc_p_sort : Lc_p.Pairwise (· ≤ ·))
    (hLb_p_b : ∀ x ∈ Lb_p, 2 ≤ x ∧ x ≤ w) (hLc_p_b : ∀ y ∈ Lc_p, 2 ≤ y ∧ y ≤ v)
    (hres : (isB = true ∧
        b = w ::ₘ 1 ::ₘ 1 ::ₘ ((Lb_f : Multiset ℕ) + {2 * m + 1}) ∧
        c = v ::ₘ ((Lc_f : Multiset ℕ) + {2}) ∧
        (Lb_f : Multiset ℕ) = (Lb_p : Multiset ℕ) ∧
        (Lc_f : Multiset ℕ) = (Lc_p : Multiset ℕ) + Multiset.replicate (m - 1) 2) ∨
      (isB = false ∧
        b = w ::ₘ 1 ::ₘ 1 ::ₘ ((Lb_f : Multiset ℕ) + {2}) ∧
        c = v ::ₘ ((Lc_f : Multiset ℕ) + {2 * m + 1}) ∧
        (Lb_f : Multiset ℕ) = (Lb_p : Multiset ℕ) + Multiset.replicate (m - 1) 2 ∧
        (Lc_f : Multiset ℕ) = (Lc_p : Multiset ℕ)))
    (hK : kb + kc = f_a - 2) (hkb : kb ≤ Lb_p.length) (hkc : kc ≤ Lc_p.length)
    (hP1 : minSum Lb_p kb ≤ f_a + s - 2)
    (hP2 : f_a + 3 ≤ maxSum Lc_p kc + v)
    (hP3 : minSum Lb_p kb + 4 ≤ maxSum Lc_p kc + v)
    (hQ1 : f_a + 2 ≤ maxSum Lb_p kb + w)
    (hQ2 : minSum Lc_p kc ≤ f_a + s - 1)
    (hQ3 : minSum Lc_p kc + 1 ≤ maxSum Lb_p kb + w) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hgapB : maxGapOk (w - 2) Lb_p := maxGapOk_of_ge2_le (by omega) hLb_p_b
  have hgapC : maxGapOk (v - 2) Lc_p := maxGapOk_of_ge2_le (by omega) hLc_p_b
  have hbmM := minSum_le_maxSum hLb_p_sort hkb
  obtain ⟨Ac, hAc_eq⟩ : ∃ n, n = max (f_a + 3 - v) (minSum Lb_p kb + 4 - v) := ⟨_, rfl⟩
  obtain ⟨Bc, hBc_eq⟩ : ∃ n, n = min (f_a + s - 1) (maxSum Lb_p kb + w - 1) := ⟨_, rfl⟩
  have hAcBc : Ac ≤ Bc := by rw [hAc_eq, hBc_eq]; clear * - hP1 hQ1 hbmM hs2 hw hv5; omega
  have hstepC : Ac ≤ minSum Lc_p kc ∨ maxSum Lc_p kc ≤ Bc ∨ v - 2 ≤ Bc - Ac + 1 := by
    by_cases hAc0 : Ac = 0
    · exact Or.inl (by omega)
    · right; right; rw [hAc_eq] at hAc0; rw [hAc_eq, hBc_eq]; clear * - hAc0 hP1 hQ1 hbmM hs2 hw hv5; omega
  rcases discrete_ivt_sorted hLc_p_sort hgapC (k := kc) hkc hAcBc
      (by rw [hBc_eq]; clear * - hQ2 hQ3; omega)
      (by rw [hAc_eq]; clear * - hP2 hP3 hv5; omega) hstepC with
    ⟨Sc1, Sc2_p, hLc_sp, hSc1_c, hC1, hC2⟩
  rw [hAc_eq] at hC1; rw [hBc_eq] at hC2
  obtain ⟨Ab, hAb_eq⟩ : ∃ n, n = max (f_a + 2 - w) (Sc1.sum + 1 - w) := ⟨_, rfl⟩
  obtain ⟨Bb, hBb_eq⟩ : ∃ n, n = min (f_a + s - 1) (Sc1.sum + v - 4) := ⟨_, rfl⟩
  have hAbBb : Ab ≤ Bb := by rw [hAb_eq, hBb_eq]; clear * - hC1 hC2 hs2 hw hv5; omega
  have hstepB : Ab ≤ minSum Lb_p kb ∨ maxSum Lb_p kb ≤ Bb ∨ w - 2 ≤ Bb - Ab + 1 := by
    by_cases hAb0 : Ab = 0
    · exact Or.inl (by omega)
    · right; right; rw [hAb_eq] at hAb0; rw [hAb_eq, hBb_eq]; clear * - hAb0 hC1 hC2 hs2 hw hv5; omega
  rcases discrete_ivt_sorted hLb_p_sort hgapB (k := kb) hkb hAbBb
      (by rw [hBb_eq]; clear * - hP1 hC1 hv5; omega)
      (by rw [hAb_eq]; clear * - hQ1 hC2 hw; omega) hstepB with
    ⟨Sb1, Sb2_p, hLb_sp, hSb1_c, hB1, hB2⟩
  rw [hAb_eq] at hB1; rw [hBb_eq] at hB2
  exact realizable_vge5_pair_close hd hfa hfb (by omega) hw hv5 hm1 hcard hb_sum hc_sum
    hLb_ge2 hLc_ge2 hres hK hLb_sp hSb1_c hLc_sp hSc1_c
    (by clear * - hC1 hv5; omega) (by clear * - hC2 hfa; omega)
    (by clear * - hB1 hw; omega) (by clear * - hB2 hfa; omega)
    (by clear * - hB1 hw; omega) (by clear * - hB2 hv5; omega)
    (Or.inr (by clear * - hB1 hw; omega))

/-- Subcase 3D-A (`v ≥ 5`, `s = 1`): `(w, v) ∈ {(3, 6), (4, 5), (3, 5)}` and `eb + ec ∈ {1, 2}`.
    After removing `(Rb, Rc) = {3, 2}`, both `Lb_f` and `Lc_f` have `maxGapOk 1` (at most one `3` total!). -/
private lemma realizable_vge5_s1 {d q t w v : ℕ} {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqt : q ≤ t) (hw3 : 3 ≤ w) (hv5 : 5 ≤ v)
    (hd : d = t + q + 2 + 1)
    (hb : Branch d b) (hc : Branch d c)
    (hb_ge : 4 ≤ b.card) (hc_ge : 4 ≤ c.card)
    (hcard : b.card + c.card = t + q + 1)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hLb_b : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ w) (hLc_b : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ v)
    (hodd : (∃ x ∈ Lb, Odd x) ∨ (∃ y ∈ Lc, Odd y)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_sum : b.sum = d := hb.2.1
  have hc_sum : c.sum = d := hc.2.1
  have hnb_eq : Lb.length + 3 = b.card := by have := congrArg Multiset.card hb_eq; simp at this; omega
  have hnc_eq : Lc.length + 1 = c.card := by have := congrArg Multiset.card hc_eq; simp at this; omega
  have hsb_eq : w + 2 + Lb.sum = d := by have := congrArg Multiset.sum hb_eq; simp [hb_sum] at this; omega
  have hsc_eq : v + Lc.sum = d := by have := congrArg Multiset.sum hc_eq; simp [hc_sum] at this; omega
  rcases pick_opp_2odd hq4 hqt le_rfl hw3 hv5 hd (by omega) (by omega)
      (by clear * - hnb_eq hnc_eq hcard; omega) hsb_eq hsc_eq hLb_b hLc_b hodd with
    ⟨m, isB, Lb_f, Lc_f, hm1, hsb_sort, hsc_sort, hLb_fb, hLc_fb, _, _, hpick⟩
  have hm_eq : m = 1 := by
    rcases hpick with ⟨_, _, _, _, h2m, _⟩ | ⟨_, _, _, _, h2m, _, _, _⟩ <;> omega
  subst hm_eq
  have hres : (isB = true ∧
      b = w ::ₘ 1 ::ₘ 1 ::ₘ ((Lb_f : Multiset ℕ) + {3}) ∧
      c = v ::ₘ ((Lc_f : Multiset ℕ) + {2}) ∧
      (Lb_f : Multiset ℕ) = (Lb_f : Multiset ℕ) ∧
      (Lc_f : Multiset ℕ) = (Lc_f : Multiset ℕ) + Multiset.replicate 0 2) ∨
    (isB = false ∧
      b = w ::ₘ 1 ::ₘ 1 ::ₘ ((Lb_f : Multiset ℕ) + {2}) ∧
      c = v ::ₘ ((Lc_f : Multiset ℕ) + {3}) ∧
      (Lb_f : Multiset ℕ) = (Lb_f : Multiset ℕ) + Multiset.replicate 0 2 ∧
      (Lc_f : Multiset ℕ) = (Lc_f : Multiset ℕ)) := by
    rcases hpick with ⟨rfl, hmb, hmc, _, _, _⟩ | ⟨rfl, hmb, hmc, _, _, _, _, _⟩
    · exact Or.inl ⟨rfl, by rw [hb_eq, hmb], by rw [hc_eq, hmc], rfl, by simp⟩
    · exact Or.inr ⟨rfl, by rw [hb_eq, hmb], by rw [hc_eq, hmc], by simp, rfl⟩
  have hnb_f : Lb_f.length + 1 = Lb.length := by
    rcases hpick with ⟨_, hmb, _, _, _, _⟩ | ⟨_, hmb, _, _, _, _, _, _⟩ <;>
    · have := congrArg Multiset.card hmb; simp at this; omega
  have hnc_f : Lc_f.length + 1 = Lc.length := by
    rcases hpick with ⟨_, _, hmc, _, _, _⟩ | ⟨_, _, hmc, _, _, _, _, _⟩ <;>
    · have := congrArg Multiset.card hmc; simp at this; omega
  have hsum_f : Lb_f.sum + Lc_f.sum + w + v + 7 = 2 * d := by
    rcases hpick with ⟨_, hmb, hmc, _, _, _⟩ | ⟨_, hmb, hmc, _, _, _, _, _⟩ <;>
    · have h1 := congrArg Multiset.sum hmb; have h2 := congrArg Multiset.sum hmc
      simp at h1 h2; clear * - h1 h2 hsb_eq hsc_eq; omega
  have hLb_fs := list_length_mul_le_sum (a := 2) (fun x hx => (hLb_fb x hx).1)
  have hLc_fs := list_length_mul_le_sum (a := 2) (fun y hy => (hLc_fb y hy).1)
  set eb_f := Lb_f.sum - 2 * Lb_f.length
  set ec_f := Lc_f.sum - 2 * Lc_f.length
  have hex_f : eb_f + ec_f + w + v = 9 := by
    clear * - hsum_f hLb_fs hLc_fs hnb_f hnc_f hnb_eq hnc_eq hcard hd; omega
  -- Helper: split a list by `take k` / `drop k` or `drop (n - k)` / `take (n - k)`.
  have htake_sp : ∀ (L : List ℕ) (k : ℕ), k ≤ L.length →
      ∃ s1 s2 : Multiset ℕ, (L : Multiset ℕ) = s1 + s2 ∧ s1.card = k ∧ s1.sum = minSum L k := fun L k hk =>
    ⟨(L.take k : Multiset ℕ), (L.drop k : Multiset ℕ),
      by rw [Multiset.coe_add, List.take_append_drop], by simp [List.length_take, hk], rfl⟩
  have hdrop_sp : ∀ (L : List ℕ) (k : ℕ), k ≤ L.length →
      ∃ s1 s2 : Multiset ℕ, (L : Multiset ℕ) = s1 + s2 ∧ s1.card = k ∧ s1.sum = maxSum L k := fun L k hk =>
    ⟨(L.drop (L.length - k) : Multiset ℕ), (L.take (L.length - k) : Multiset ℕ),
      by rw [add_comm, Multiset.coe_add, List.take_append_drop],
      by simp [List.length_drop]; omega, rfl⟩
  -- Every `s = 1, v ≥ 5` instance has `eb_f + ec_f ≤ 1`, so `eb_f = 0` or `ec_f = 0` and `(w, v) ∈ {(3,6), (4,5), (3,5)}`!
  have hLb_f_sum : Lb_f.sum = 2 * Lb_f.length + eb_f := by clear * - hLb_fs; omega
  have hLc_f_sum : Lc_f.sum = 2 * Lc_f.length + ec_f := by clear * - hLc_fs; omega
  -- Helper: try `kb` at `fa = q, fb = t` with `(minSum, minSum)` or `(maxSum, minSum)` or `(minSum, maxSum)`.
  have htry_q : ∀ (kb : ℕ), kb ≤ Lb_f.length → q - 2 - kb ≤ Lc_f.length → kb ≤ q - 2 →
      ((q + 3 ≤ minSum Lc_f (q - 2 - kb) + v ∧ minSum Lc_f (q - 2 - kb) ≤ q ∧
        q + 1 ≤ minSum Lb_f kb + w ∧ minSum Lb_f kb ≤ q ∧
        minSum Lc_f (q - 2 - kb) + 1 ≤ minSum Lb_f kb + w ∧ minSum Lb_f kb + 4 ≤ minSum Lc_f (q - 2 - kb) + v ∧
        (minSum Lb_f kb + w + 2 ≠ minSum Lc_f (q - 2 - kb) + v ∨ q + 2 ≤ minSum Lb_f kb + w)) ∨
       (q + 3 ≤ maxSum Lc_f (q - 2 - kb) + v ∧ maxSum Lc_f (q - 2 - kb) ≤ q ∧
        q + 1 ≤ minSum Lb_f kb + w ∧ minSum Lb_f kb ≤ q ∧
        maxSum Lc_f (q - 2 - kb) + 1 ≤ minSum Lb_f kb + w ∧ minSum Lb_f kb + 4 ≤ maxSum Lc_f (q - 2 - kb) + v ∧
        (minSum Lb_f kb + w + 2 ≠ maxSum Lc_f (q - 2 - kb) + v ∨ q + 2 ≤ minSum Lb_f kb + w)) ∨
       (q + 3 ≤ minSum Lc_f (q - 2 - kb) + v ∧ minSum Lc_f (q - 2 - kb) ≤ q ∧
        q + 1 ≤ maxSum Lb_f kb + w ∧ maxSum Lb_f kb ≤ q ∧
        minSum Lc_f (q - 2 - kb) + 1 ≤ maxSum Lb_f kb + w ∧ maxSum Lb_f kb + 4 ≤ minSum Lc_f (q - 2 - kb) + v ∧
        (maxSum Lb_f kb + w + 2 ≠ minSum Lc_f (q - 2 - kb) + v ∨ q + 2 ≤ maxSum Lb_f kb + w))) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate 1 1 ∧
        fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro kb hkb hkc hkb_q hcond
    rcases htake_sp Lb_f kb hkb with ⟨Sbm, Sbm2, hsp_bm, hc_bm, hs_bm⟩
    rcases hdrop_sp Lb_f kb hkb with ⟨SbM, SbM2, hsp_bM, hc_bM, hs_bM⟩
    rcases htake_sp Lc_f (q - 2 - kb) hkc with ⟨Scm, Scm2, hsp_cm, hc_cm, hs_cm⟩
    rcases hdrop_sp Lc_f (q - 2 - kb) hkc with ⟨ScM, ScM2, hsp_cM, hc_cM, hs_cM⟩
    rcases hcond with h1 | h2 | h3
    · rcases realizable_vge5_pair_close (f_a := q) (f_b := t) (m := 1) (by omega) hq4 (by omega) le_rfl
        hw3 hv5 le_rfl (by omega) hb_sum hc_sum (fun x hx => (hLb_fb x hx).1) (fun y hy => (hLc_fb y hy).1)
        hres (by omega) hsp_bm hc_bm hsp_cm hc_cm (by rw [hs_cm]; exact h1.1) (by rw [hs_cm]; omega)
        (by rw [hs_bm]; exact h1.2.2.1) (by rw [hs_bm]; omega) (by rw [hs_bm, hs_cm]; exact h1.2.2.2.2.1)
        (by rw [hs_bm, hs_cm]; exact h1.2.2.2.2.2.1) (by rw [hs_bm, hs_cm]; exact h1.2.2.2.2.2.2) with
        ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩
    · rcases realizable_vge5_pair_close (f_a := q) (f_b := t) (m := 1) (by omega) hq4 (by omega) le_rfl
        hw3 hv5 le_rfl (by omega) hb_sum hc_sum (fun x hx => (hLb_fb x hx).1) (fun y hy => (hLc_fb y hy).1)
        hres (by omega) hsp_bm hc_bm hsp_cM hc_cM (by rw [hs_cM]; exact h2.1) (by rw [hs_cM]; omega)
        (by rw [hs_bm]; exact h2.2.2.1) (by rw [hs_bm]; omega) (by rw [hs_bm, hs_cM]; exact h2.2.2.2.2.1)
        (by rw [hs_bm, hs_cM]; exact h2.2.2.2.2.2.1) (by rw [hs_bm, hs_cM]; exact h2.2.2.2.2.2.2) with
        ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩
    · rcases realizable_vge5_pair_close (f_a := q) (f_b := t) (m := 1) (by omega) hq4 (by omega) le_rfl
        hw3 hv5 le_rfl (by omega) hb_sum hc_sum (fun x hx => (hLb_fb x hx).1) (fun y hy => (hLc_fb y hy).1)
        hres (by omega) hsp_bM hc_bM hsp_cm hc_cm (by rw [hs_cm]; exact h3.1) (by rw [hs_cm]; omega)
        (by rw [hs_bM]; exact h3.2.2.1) (by rw [hs_bM]; omega) (by rw [hs_bM, hs_cm]; exact h3.2.2.2.2.1)
        (by rw [hs_bM, hs_cm]; exact h3.2.2.2.2.2.1) (by rw [hs_bM, hs_cm]; exact h3.2.2.2.2.2.2) with
        ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩
  -- Note `Lb_f.length` and `Lc_f.length` satisfy exact relations with `q, t`!
  have hlen_sum : Lb_f.length + Lc_f.length = t + q - 5 := by clear * - hnb_f hnc_f hnb_eq hnc_eq hcard; omega
  have hlen_diff : 2 * Lb_f.length + eb_f + w + 3 = 2 * Lc_f.length + ec_f + v ∨
      2 * Lb_f.length + eb_f + w + 1 = 2 * Lc_f.length + ec_f + v := by
    rcases hpick with ⟨_, hmb, hmc, _, _, _⟩ | ⟨_, hmb, hmc, _, _, _, _, _⟩
    · left
      have h1 := congrArg Multiset.sum hmb; have h2 := congrArg Multiset.sum hmc
      simp at h1 h2; clear * - h1 h2 hsb_eq hsc_eq hLb_f_sum hLc_f_sum hw3 hv5; omega
    · right
      have h1 := congrArg Multiset.sum hmb; have h2 := congrArg Multiset.sum hmc
      simp at h1 h2; clear * - h1 h2 hsb_eq hsc_eq hLb_f_sum hLc_f_sum hw3 hv5; omega
  -- Helper bounds on `minSum`/`maxSum` when `eb_f ≤ 1, ec_f ≤ 1`:
  have hmin_le : ∀ (L : List ℕ) (k : ℕ), (∀ x ∈ L, 2 ≤ x) → k ≤ L.length →
      2 * k ≤ minSum L k ∧ minSum L k ≤ 2 * k + (L.sum - 2 * L.length) := by
    intro L k hge hk
    have h1 := list_length_mul_le_sum (a := 2) (L := L.take k) (fun x hx => hge x (List.mem_of_mem_take hx))
    have h2 := minSum_add_maxSum_compl L hk
    have h3 := list_length_mul_le_sum (a := 2) (L := L.drop (L.length - (L.length - k)))
      (fun x hx => hge x (List.mem_of_mem_drop hx))
    have h4 := list_length_mul_le_sum (a := 2) hge
    simp [List.length_take, hk] at h1
    simp [List.length_drop, show L.length - (L.length - (L.length - k)) = L.length - k by omega] at h3
    change k * 2 ≤ minSum L k at h1; change (L.length - k) * 2 ≤ maxSum L (L.length - k) at h3
    omega
  have hmax_le : ∀ (L : List ℕ) (k : ℕ), (∀ x ∈ L, 2 ≤ x) → k ≤ L.length →
      2 * k ≤ maxSum L k ∧ maxSum L k ≤ 2 * k + (L.sum - 2 * L.length) := by
    intro L k hge hk
    have h1 := list_length_mul_le_sum (a := 2) (L := L.drop (L.length - k)) (fun x hx => hge x (List.mem_of_mem_drop hx))
    have h2 := minSum_add_maxSum_compl L (k := L.length - k) (by omega)
    have h3 := list_length_mul_le_sum (a := 2) (L := L.take (L.length - k))
      (fun x hx => hge x (List.mem_of_mem_take hx))
    have h4 := list_length_mul_le_sum (a := 2) hge
    simp [List.length_drop, show L.length - (L.length - k) = k by omega] at h1
    simp [List.length_take] at h3
    rw [show L.length - (L.length - k) = k by omega] at h2
    change k * 2 ≤ maxSum L k at h1; change (L.length - k) * 2 ≤ minSum L (L.length - k) at h3
    omega
  have hlen_bounds : (q - 1) / 2 ≤ Lb_f.length ∧ q - 2 - (q - 1) / 2 ≤ Lc_f.length ∧
      (q - 2) / 2 ≤ Lb_f.length ∧ q - 2 - (q - 2) / 2 ≤ Lc_f.length := by
    clear * - hlen_sum hlen_diff hqt hq4 hex_f hw3 hv5; omega
  -- Explicit `kb` selection across the 3 pairs `(w, v) ∈ {(4, 5), (3, 6), (3, 5)}`:
  by_cases hwv : w + v = 9
  · -- `eb_f = ec_f = 0` (`Lb_f`, `Lc_f` both all-2), `(w, v) ∈ {(4, 5), (3, 6)}`:
    by_cases hw3' : w = 3
    · have hv6' : v = 6 := by clear * - hwv hw3'; omega
      set kb := (q - 1) / 2
      have hbm := hmin_le Lb_f kb (fun x hx => (hLb_fb x hx).1) hlen_bounds.1
      have hcm := hmin_le Lc_f (q - 2 - kb) (fun y hy => (hLc_fb y hy).1) hlen_bounds.2.1
      exact htry_q kb hlen_bounds.1 hlen_bounds.2.1 (by clear * - hq4; omega)
        (Or.inl ⟨by clear * - hbm hcm hex_f hw3' hv6' hq4; omega,
                 by clear * - hbm hcm hex_f hw3' hv6' hq4; omega,
                 by clear * - hbm hcm hex_f hw3' hv6' hq4; omega,
                 by clear * - hbm hcm hex_f hw3' hv6' hq4; omega,
                 by clear * - hbm hcm hex_f hw3' hv6' hq4; omega,
                 by clear * - hbm hcm hex_f hw3' hv6' hq4; omega,
                 by clear * - hbm hcm hex_f hw3' hv6' hq4; omega⟩)
    · have hw4' : w = 4 := by clear * - hwv hw3 hw3' hv5; omega
      have hv5' : v = 5 := by clear * - hwv hw4'; omega
      set kb := (q - 2) / 2
      have hbm := hmin_le Lb_f kb (fun x hx => (hLb_fb x hx).1) hlen_bounds.2.2.1
      have hcm := hmin_le Lc_f (q - 2 - kb) (fun y hy => (hLc_fb y hy).1) hlen_bounds.2.2.2
      exact htry_q kb hlen_bounds.2.2.1 hlen_bounds.2.2.2 (by clear * - hq4; omega)
        (Or.inl ⟨by clear * - hbm hcm hex_f hw4' hv5' hq4; omega,
                 by clear * - hbm hcm hex_f hw4' hv5' hq4; omega,
                 by clear * - hbm hcm hex_f hw4' hv5' hq4; omega,
                 by clear * - hbm hcm hex_f hw4' hv5' hq4; omega,
                 by clear * - hbm hcm hex_f hw4' hv5' hq4; omega,
                 by clear * - hbm hcm hex_f hw4' hv5' hq4; omega,
                 by clear * - hbm hcm hex_f hw4' hv5' hq4; omega⟩)
  · -- `w = 3, v = 5, eb_f + ec_f = 1`!
    have hw3' : w = 3 := by clear * - hex_f hwv hw3 hv5; omega
    have hv5' : v = 5 := by clear * - hex_f hwv hw3 hv5; omega
    subst hw3'; subst hv5'
    by_cases hq_even : q % 2 = 0
    · set kb := (q - 2) / 2
      have hkb_pos : 1 ≤ kb := by clear * - hq4 hq_even; omega
      have hkc_pos : 1 ≤ q - 2 - kb := by clear * - hq4 hq_even; omega
      have hbm := hmin_le Lb_f kb (fun x hx => (hLb_fb x hx).1) hlen_bounds.2.2.1
      have hbM := hmax_le Lb_f kb (fun x hx => (hLb_fb x hx).1) hlen_bounds.2.2.1
      have hcm := hmin_le Lc_f (q - 2 - kb) (fun y hy => (hLc_fb y hy).1) hlen_bounds.2.2.2
      have hcM := hmax_le Lc_f (q - 2 - kb) (fun y hy => (hLc_fb y hy).1) hlen_bounds.2.2.2
      by_cases hec1 : ec_f = 1
      · have h3_in_c : 3 ∈ Lc_f :=
          list_exists_three_of_excess_one (fun y hy => (hLc_fb y hy).1) (by clear * - hec1 hLc_fs; omega)
        have hlast_c : Lc_f[Lc_f.length - 1]'(by clear * - hlen_bounds hkc_pos; omega) ≥ 3 := by
          rcases List.getElem_of_mem h3_in_c with ⟨j, hj, hj3⟩
          have := list_getElem_mono_of_pairwise hsc_sort (i := j) (j := Lc_f.length - 1) (by clear * - hj; omega) (by clear * - hlen_bounds hkc_pos; omega)
          clear * - this hj3; omega
        have hcM_eq : maxSum Lc_f (q - 2 - kb) = q - 1 := by
          have hmem : Lc_f[Lc_f.length - 1]'(by clear * - hlen_bounds hkc_pos; omega) ∈
              Lc_f.drop (Lc_f.length - (q - 2 - kb)) := by
            rw [List.mem_iff_getElem]
            refine ⟨q - 2 - kb - 1, by simp [List.length_drop]; clear * - hlen_bounds hkc_pos; omega, ?_⟩
            rw [List.getElem_drop]; congr 1; clear * - hlen_bounds hkc_pos; omega
          rcases List.mem_iff_append.mp hmem with ⟨l1, l2, hl⟩
          have h1 := list_length_mul_le_sum (L := l1) (a := 2) (fun y hy => (hLc_fb y (List.mem_of_mem_drop (by rw [hl]; simp [hy]))).1)
          have h2 := list_length_mul_le_sum (L := l2) (a := 2) (fun y hy => (hLc_fb y (List.mem_of_mem_drop (by rw [hl]; simp [hy]))).1)
          have hlen := congrArg List.length hl; have hsum := congrArg List.sum hl
          simp [List.length_drop, show Lc_f.length - (Lc_f.length - (q - 2 - kb)) = q - 2 - kb by clear * - hlen_bounds; omega] at hlen hsum
          change maxSum Lc_f (q - 2 - kb) = _ at hsum
          clear * - h1 h2 hlen hsum hlast_c hcM hec1 hq_even hq4; omega
        exact htry_q kb hlen_bounds.2.2.1 hlen_bounds.2.2.2 (by clear * - hq4; omega)
          (Or.inr (Or.inl ⟨by clear * - hbm hcM_eq hex_f hec1 hq_even hq4; omega,
                           by clear * - hbm hcM_eq hex_f hec1 hq_even hq4; omega,
                           by clear * - hbm hcM_eq hex_f hec1 hq_even hq4; omega,
                           by clear * - hbm hcM_eq hex_f hec1 hq_even hq4; omega,
                           by clear * - hbm hcM_eq hex_f hec1 hq_even hq4; omega,
                           by clear * - hbm hcM_eq hex_f hec1 hq_even hq4; omega,
                           by clear * - hbm hcM_eq hex_f hec1 hq_even hq4; omega⟩))
      · have heb1 : eb_f = 1 := by clear * - hex_f hec1; omega
        have h3_in_b : 3 ∈ Lb_f :=
          list_exists_three_of_excess_one (fun x hx => (hLb_fb x hx).1) (by clear * - heb1 hLb_fs; omega)
        have hlast_b : Lb_f[Lb_f.length - 1]'(by clear * - hlen_bounds hkb_pos; omega) ≥ 3 := by
          rcases List.getElem_of_mem h3_in_b with ⟨j, hj, hj3⟩
          have := list_getElem_mono_of_pairwise hsb_sort (i := j) (j := Lb_f.length - 1) (by clear * - hj; omega) (by clear * - hlen_bounds hkb_pos; omega)
          clear * - this hj3; omega
        have hbM_eq : maxSum Lb_f kb = q - 1 := by
          have hmem : Lb_f[Lb_f.length - 1]'(by clear * - hlen_bounds hkb_pos; omega) ∈
              Lb_f.drop (Lb_f.length - kb) := by
            rw [List.mem_iff_getElem]
            refine ⟨kb - 1, by simp [List.length_drop]; clear * - hlen_bounds hkb_pos; omega, ?_⟩
            rw [List.getElem_drop]; congr 1; clear * - hlen_bounds hkb_pos; omega
          rcases List.mem_iff_append.mp hmem with ⟨l1, l2, hl⟩
          have h1 := list_length_mul_le_sum (L := l1) (a := 2) (fun x hx => (hLb_fb x (List.mem_of_mem_drop (by rw [hl]; simp [hx]))).1)
          have h2 := list_length_mul_le_sum (L := l2) (a := 2) (fun x hx => (hLb_fb x (List.mem_of_mem_drop (by rw [hl]; simp [hx]))).1)
          have hlen := congrArg List.length hl; have hsum := congrArg List.sum hl
          simp [List.length_drop, show Lb_f.length - (Lb_f.length - kb) = kb by clear * - hlen_bounds; omega] at hlen hsum
          change maxSum Lb_f kb = _ at hsum
          clear * - h1 h2 hlen hsum hlast_b hbM heb1 hq_even hq4; omega
        exact htry_q kb hlen_bounds.2.2.1 hlen_bounds.2.2.2 (by clear * - hq4; omega)
          (Or.inr (Or.inr ⟨by clear * - hbM_eq hcm hex_f heb1 hq_even hq4; omega,
                           by clear * - hbM_eq hcm hex_f heb1 hq_even hq4; omega,
                           by clear * - hbM_eq hcm hex_f heb1 hq_even hq4; omega,
                           by clear * - hbM_eq hcm hex_f heb1 hq_even hq4; omega,
                           by clear * - hbM_eq hcm hex_f heb1 hq_even hq4; omega,
                           by clear * - hbM_eq hcm hex_f heb1 hq_even hq4; omega,
                           by clear * - hbM_eq hcm hex_f heb1 hq_even hq4; omega⟩))
    · -- `q = 2*r + 1` odd: split on `ec_f = 1` vs `eb_f = 1`.
      by_cases hec1 : ec_f = 1
      · set kb := (q - 1) / 2
        have hkc_pos : 1 ≤ q - 2 - kb := by clear * - hq4 hq_even; omega
        have hbm := hmin_le Lb_f kb (fun x hx => (hLb_fb x hx).1) hlen_bounds.1
        have hcM := hmax_le Lc_f (q - 2 - kb) (fun y hy => (hLc_fb y hy).1) hlen_bounds.2.1
        have h3_in_c : 3 ∈ Lc_f :=
          list_exists_three_of_excess_one (fun y hy => (hLc_fb y hy).1) (by clear * - hec1 hLc_fs; omega)
        have hlast_c : Lc_f[Lc_f.length - 1]'(by clear * - hlen_bounds hkc_pos; omega) ≥ 3 := by
          rcases List.getElem_of_mem h3_in_c with ⟨j, hj, hj3⟩
          have := list_getElem_mono_of_pairwise hsc_sort (i := j) (j := Lc_f.length - 1) (by clear * - hj; omega) (by clear * - hlen_bounds hkc_pos; omega)
          clear * - this hj3; omega
        have hcM_eq : maxSum Lc_f (q - 2 - kb) = q - 2 := by
          have hmem : Lc_f[Lc_f.length - 1]'(by clear * - hlen_bounds hkc_pos; omega) ∈
              Lc_f.drop (Lc_f.length - (q - 2 - kb)) := by
            rw [List.mem_iff_getElem]
            refine ⟨q - 2 - kb - 1, by simp [List.length_drop]; clear * - hlen_bounds hkc_pos; omega, ?_⟩
            rw [List.getElem_drop]; congr 1; clear * - hlen_bounds hkc_pos; omega
          rcases List.mem_iff_append.mp hmem with ⟨l1, l2, hl⟩
          have h1 := list_length_mul_le_sum (L := l1) (a := 2) (fun y hy => (hLc_fb y (List.mem_of_mem_drop (by rw [hl]; simp [hy]))).1)
          have h2 := list_length_mul_le_sum (L := l2) (a := 2) (fun y hy => (hLc_fb y (List.mem_of_mem_drop (by rw [hl]; simp [hy]))).1)
          have hlen := congrArg List.length hl; have hsum := congrArg List.sum hl
          simp [List.length_drop, show Lc_f.length - (Lc_f.length - (q - 2 - kb)) = q - 2 - kb by clear * - hlen_bounds; omega] at hlen hsum
          change maxSum Lc_f (q - 2 - kb) = _ at hsum
          clear * - h1 h2 hlen hsum hlast_c hcM hec1 hq_even hq4; omega
        exact htry_q kb hlen_bounds.1 hlen_bounds.2.1 (by clear * - hq4; omega)
          (Or.inr (Or.inl ⟨by clear * - hbm hcM_eq hex_f hec1 hq_even hq4; omega,
                           by clear * - hbm hcM_eq hex_f hec1 hq_even hq4; omega,
                           by clear * - hbm hcM_eq hex_f hec1 hq_even hq4; omega,
                           by clear * - hbm hcM_eq hex_f hec1 hq_even hq4; omega,
                           by clear * - hbm hcM_eq hex_f hec1 hq_even hq4; omega,
                           by clear * - hbm hcM_eq hex_f hec1 hq_even hq4; omega,
                           by clear * - hbm hcM_eq hex_f hec1 hq_even hq4; omega⟩))
      · have heb1 : eb_f = 1 := by clear * - hex_f hec1; omega
        set kb := (q - 2) / 2
        have hkb_pos : 1 ≤ kb := by clear * - hq4 hq_even; omega
        have hbM := hmax_le Lb_f kb (fun x hx => (hLb_fb x hx).1) hlen_bounds.2.2.1
        have hcm := hmin_le Lc_f (q - 2 - kb) (fun y hy => (hLc_fb y hy).1) hlen_bounds.2.2.2
        have h3_in_b : 3 ∈ Lb_f :=
          list_exists_three_of_excess_one (fun x hx => (hLb_fb x hx).1) (by clear * - heb1 hLb_fs; omega)
        have hlast_b : Lb_f[Lb_f.length - 1]'(by clear * - hlen_bounds hkb_pos; omega) ≥ 3 := by
          rcases List.getElem_of_mem h3_in_b with ⟨j, hj, hj3⟩
          have := list_getElem_mono_of_pairwise hsb_sort (i := j) (j := Lb_f.length - 1) (by clear * - hj; omega) (by clear * - hlen_bounds hkb_pos; omega)
          clear * - this hj3; omega
        have hbM_eq : maxSum Lb_f kb = q - 2 := by
          have hmem : Lb_f[Lb_f.length - 1]'(by clear * - hlen_bounds hkb_pos; omega) ∈
              Lb_f.drop (Lb_f.length - kb) := by
            rw [List.mem_iff_getElem]
            refine ⟨kb - 1, by simp [List.length_drop]; clear * - hlen_bounds hkb_pos; omega, ?_⟩
            rw [List.getElem_drop]; congr 1; clear * - hlen_bounds hkb_pos; omega
          rcases List.mem_iff_append.mp hmem with ⟨l1, l2, hl⟩
          have h1 := list_length_mul_le_sum (L := l1) (a := 2) (fun x hx => (hLb_fb x (List.mem_of_mem_drop (by rw [hl]; simp [hx]))).1)
          have h2 := list_length_mul_le_sum (L := l2) (a := 2) (fun x hx => (hLb_fb x (List.mem_of_mem_drop (by rw [hl]; simp [hx]))).1)
          have hlen := congrArg List.length hl; have hsum := congrArg List.sum hl
          simp [List.length_drop, show Lb_f.length - (Lb_f.length - kb) = kb by clear * - hlen_bounds; omega] at hlen hsum
          change maxSum Lb_f kb = _ at hsum
          clear * - h1 h2 hlen hsum hlast_b hbM heb1 hq_even hq4; omega
        exact htry_q kb hlen_bounds.2.2.1 hlen_bounds.2.2.2 (by clear * - hq4; omega)
          (Or.inr (Or.inr ⟨by clear * - hbM_eq hcm hex_f heb1 hq_even hq4; omega,
                           by clear * - hbM_eq hcm hex_f heb1 hq_even hq4; omega,
                           by clear * - hbM_eq hcm hex_f heb1 hq_even hq4; omega,
                           by clear * - hbM_eq hcm hex_f heb1 hq_even hq4; omega,
                           by clear * - hbM_eq hcm hex_f heb1 hq_even hq4; omega,
                           by clear * - hbM_eq hcm hex_f heb1 hq_even hq4; omega,
                           by clear * - hbM_eq hcm hex_f heb1 hq_even hq4; omega⟩))

/-- Direct 5-line closer for the special family `B = (4^s, 2, 1, 1), C = (5, 3, 2^{2s-2})` (with `fa % 3 = 1`)
    via `realizable_E1_two_leaf_of_pair` with `Rb = ∅, Rc = {3, 2}`. -/
private lemma realizable_vge5_45_special {d f_a f_b s : ℕ} {b c : Multiset ℕ}
    (hd : d = f_a + f_b + 2 + s) (hfa : 4 ≤ f_a) (hfb : 4 ≤ f_b) (hs3 : 3 ≤ s)
    (hfa3 : f_a % 3 = 1)
    (hcard : b.card + c.card = f_a + f_b + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hb_eq : b = 4 ::ₘ 1 ::ₘ 1 ::ₘ (2 ::ₘ Multiset.replicate (s - 1) 4))
    (hc_eq : c = 5 ::ₘ (3 ::ₘ 2 ::ₘ Multiset.replicate (2 * s - 3) 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set r := (f_a - 1) / 3
  have hr1 : 1 ≤ r := by omega
  have hfa_eq : f_a = 3 * r + 1 := by omega
  have hb_card : b.card = s + 3 := by rw [hb_eq]; simp; omega
  have hc_card : c.card = 2 * s := by rw [hc_eq]; simp; omega
  have hr_le_s : r ≤ s := by clear * - hb_card hc_card hcard hfb hfa_eq; omega
  have h2r_le : 2 * r - 1 ≤ 2 * s - 3 := by clear * - hb_card hc_card hcard hfb hfa_eq hs3 hr1; omega
  set Lb_f : List ℕ := 2 :: List.replicate (s - 1) 4
  set Lc_f : List ℕ := List.replicate (2 * s - 3) 2
  set Sb1 : Multiset ℕ := 2 ::ₘ Multiset.replicate (r - 1) 4
  set Sb2 : Multiset ℕ := Multiset.replicate (s - r) 4
  set Sc1 : Multiset ℕ := Multiset.replicate (2 * r - 1) 2
  set Sc2 : Multiset ℕ := Multiset.replicate (2 * s - 3 - (2 * r - 1)) 2
  have hLb_sp : (Lb_f : Multiset ℕ) = Sb1 + Sb2 := by
    dsimp only [Lb_f, Sb1, Sb2]
    rw [← Multiset.cons_coe, Multiset.cons_add, ← Multiset.replicate_add]
    congr 1; rw [Multiset.coe_replicate]; congr 1; omega
  have hLc_sp : (Lc_f : Multiset ℕ) = Sc1 + Sc2 := by
    dsimp only [Lc_f, Sc1, Sc2]
    rw [← Multiset.replicate_add, Multiset.coe_replicate]; congr 1; omega
  have hgcd : ((0 : Multiset ℕ) + (3 ::ₘ {2})).gcd = 1 := by
    rw [zero_add, Multiset.gcd_cons, Multiset.gcd_singleton]; decide
  exact realizable_E1_two_leaf_of_pair (w := 4) (v := 5) (Rb := 0) (Rc := 3 ::ₘ {2})
    hd hfa hfb (by omega) (by omega) (by omega) hcard hb_sum hc_sum
    (by rw [hb_eq]; dsimp only [Lb_f]; rw [add_zero, ← Multiset.cons_coe, Multiset.coe_replicate])
    (by rw [hc_eq]; congr 1; dsimp only [Lc_f]; rw [Multiset.coe_replicate]
        simp only [← Multiset.singleton_add]; abel)
    (fun x hx => by simp at hx) (fun y hy => by simp at hy; omega)
    (fun x hx => by simp [Lb_f] at hx; rcases hx with rfl | ⟨_, rfl⟩ <;> omega)
    (fun y hy => by simp [Lc_f] at hy; omega)
    (by simp) hgcd (Or.inl (by omega)) (kb := r) (kc := 2 * r - 1) (by clear * - hfa_eq hr1; omega)
    Sc1 Sc2 Sb1 Sb2 hLc_sp (by simp [Sc1]) hLb_sp (by simp [Sb1]; clear * - hr1; omega)
    (by simp [Sc1]; clear * - hfa_eq hr1; omega) (by simp [Sc1]; clear * - hfa_eq hr1 hr_le_s; omega)
    (by simp [Sb1]; clear * - hfa_eq hr1; omega) (by simp [Sb1, Sc1]; clear * - hr1; omega)
    (by simp [Sb1]; clear * - hfa_eq hr1 hr_le_s; omega) (by simp [Sb1, Sc1]; clear * - hr1; omega)
    (by simp [Sb1, Sc1]; clear * - hr1; omega)

/-- Helper: for a sorted list `L` with all elements in `[2, M]`, `k ≤ L.length`, `minSum L k` and `maxSum L k` are `≥ 2*k`. -/
private lemma minSum_ge_2k {L : List ℕ} (hge2 : ∀ x ∈ L, 2 ≤ x) {k : ℕ} (hk : k ≤ L.length) :
    2 * k ≤ minSum L k := by
  have h := list_length_mul_le_sum (a := 2) (L := L.take k) (fun x hx => hge2 x (List.mem_of_mem_take hx))
  simp [List.length_take, hk] at h; change k * 2 ≤ minSum L k at h; omega

private lemma maxSum_ge_2k {L : List ℕ} (hge2 : ∀ x ∈ L, 2 ≤ x) {k : ℕ} (hk : k ≤ L.length) :
    2 * k ≤ maxSum L k := by
  have h := list_length_mul_le_sum (a := 2) (L := L.drop (L.length - k)) (fun x hx => hge2 x (List.mem_of_mem_drop hx))
  simp [List.length_drop, show L.length - (L.length - k) = k by omega] at h
  change k * 2 ≤ maxSum L k at h; omega

/-- Helper: if `L` is sorted, `∀ x ∈ L, 2 ≤ x`, and `maxSum L k = 2 * k` with `1 ≤ k ≤ L.length`, then `∀ x ∈ L, x = 2`. -/
private lemma list_all_eq2_of_maxSum_eq_2k {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hge2 : ∀ x ∈ L, 2 ≤ x) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ L.length) (heq : maxSum L k = 2 * k) :
    ∀ x ∈ L, x = 2 := by
  have hlast : L[L.length - 1]'(by omega) = 2 := by
    have hmem : L[L.length - 1]'(by omega) ∈ L.drop (L.length - k) := by
      rw [List.mem_iff_getElem]
      refine ⟨k - 1, by simp [List.length_drop]; omega, ?_⟩
      rw [List.getElem_drop]; congr 1; omega
    rcases List.mem_iff_append.mp hmem with ⟨l1, l2, hl⟩
    have h1 := list_length_mul_le_sum (L := l1) (a := 2) (fun x hx => hge2 x (List.mem_of_mem_drop (by rw [hl]; simp [hx])))
    have h2 := list_length_mul_le_sum (L := l2) (a := 2) (fun x hx => hge2 x (List.mem_of_mem_drop (by rw [hl]; simp [hx])))
    have hge := hge2 (L[L.length - 1]'(by omega)) (List.getElem_mem (by omega))
    have hlen := congrArg List.length hl; have hsum := congrArg List.sum hl
    simp [List.length_drop, show L.length - (L.length - k) = k by omega] at hlen hsum
    change maxSum L k = _ at hsum; omega
  intro x hx
  rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
  have h1 := hge2 _ (List.getElem_mem hi)
  have h2 := list_getElem_mono_of_pairwise hsort (i := i) (j := L.length - 1) (by omega) (by omega)
  omega

/-- Helper for `realizable_vge5_sge2_cross`: handles the `Q.2 ∧ Q.3 ∧ ¬Q.1` branch (Pairs #1, #8, #9). -/
private lemma vge5_sge2_cross_Q3 {d f_a f_b s w v k m : ℕ} {isB : Bool}
    {b c : Multiset ℕ} {Lb_f Lc_f Lb_p Lc_p : List ℕ}
    (hd : d = f_a + f_b + 2 + s) (hfa : 4 ≤ f_a) (hfb : 4 ≤ f_b) (hs2 : 2 ≤ s)
    (hw3 : 3 ≤ w) (hv5 : 5 ≤ v) (hm1 : 1 ≤ m)
    (hcard : b.card + c.card = f_a + f_b + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hLb_ge2 : ∀ x ∈ Lb_f, 2 ≤ x) (hLc_ge2 : ∀ y ∈ Lc_f, 2 ≤ y)
    (hLb_p_sort : Lb_p.Pairwise (· ≤ ·)) (hLc_p_sort : Lc_p.Pairwise (· ≤ ·))
    (hLb_p_b : ∀ x ∈ Lb_p, 2 ≤ x ∧ x ≤ w) (hLc_p_b : ∀ y ∈ Lc_p, 2 ≤ y ∧ y ≤ v)
    (hres : (isB = true ∧
        b = w ::ₘ 1 ::ₘ 1 ::ₘ ((Lb_f : Multiset ℕ) + {2 * m + 1}) ∧
        c = v ::ₘ ((Lc_f : Multiset ℕ) + {2}) ∧
        (Lb_f : Multiset ℕ) = (Lb_p : Multiset ℕ) ∧
        (Lc_f : Multiset ℕ) = (Lc_p : Multiset ℕ) + Multiset.replicate (m - 1) 2 ∧
        2 * m + 1 ≤ w ∧ 2 * m ≤ s + 1 ∧ (2 ≤ m → m + 1 ≤ Lc_f.count 2)) ∨
      (isB = false ∧
        b = w ::ₘ 1 ::ₘ 1 ::ₘ ((Lb_f : Multiset ℕ) + {2}) ∧
        c = v ::ₘ ((Lc_f : Multiset ℕ) + {2 * m + 1}) ∧
        (Lb_f : Multiset ℕ) = (Lb_p : Multiset ℕ) + Multiset.replicate (m - 1) 2 ∧
        (Lc_f : Multiset ℕ) = (Lc_p : Multiset ℕ) ∧
        2 * m + 1 ≤ v ∧ 2 * m ≤ s + 2 ∧ (2 ≤ m → m - 1 ≤ Lb_f.count 2)))
    (hk_lo : f_a - 2 - Lc_p.length ≤ k) (hk_lt_nb : k < Lb_p.length) (hk_lt_K : k < f_a - 2)
    (hex_p : (Lb_p.sum - 2 * Lb_p.length) + (Lc_p.sum - 2 * Lc_p.length) + w + v + 2 * m = 2 * s + 9)
    (hQ2 : minSum Lc_p (f_a - 2 - k) ≤ f_a + s - 1)
    (hQ3 : minSum Lc_p (f_a - 2 - k) + 1 ≤ maxSum Lb_p k + w)
    (hQ1_neg : maxSum Lb_p k + w ≤ f_a + 1)
    (hP1_neg : f_a + s - 1 ≤ minSum Lb_p (k + 1) ∨
      maxSum Lc_p (f_a - 2 - k - 1) + v ≤ f_a + 2 ∨
      maxSum Lc_p (f_a - 2 - k - 1) + v ≤ minSum Lb_p (k + 1) + 3) :
    (∃ x y z : Perm (Fin d),
      fullCycleType x = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) ∨
    (w = 3 ∧ v = 5 ∧ f_a = 4 ∧ 2 ∈ Lc_p) := by
  have hres_core : (isB = true ∧
      b = w ::ₘ 1 ::ₘ 1 ::ₘ ((Lb_f : Multiset ℕ) + {2 * m + 1}) ∧
      c = v ::ₘ ((Lc_f : Multiset ℕ) + {2}) ∧
      (Lb_f : Multiset ℕ) = (Lb_p : Multiset ℕ) ∧
      (Lc_f : Multiset ℕ) = (Lc_p : Multiset ℕ) + Multiset.replicate (m - 1) 2) ∨
    (isB = false ∧
      b = w ::ₘ 1 ::ₘ 1 ::ₘ ((Lb_f : Multiset ℕ) + {2}) ∧
      c = v ::ₘ ((Lc_f : Multiset ℕ) + {2 * m + 1}) ∧
      (Lb_f : Multiset ℕ) = (Lb_p : Multiset ℕ) + Multiset.replicate (m - 1) 2 ∧
      (Lc_f : Multiset ℕ) = (Lc_p : Multiset ℕ)) := by
    rcases hres with ⟨h1, h2, h3, h4, h5, _, _, _⟩ | ⟨h1, h2, h3, h4, h5, _, _, _⟩
    · exact Or.inl ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inr ⟨h1, h2, h3, h4, h5⟩
  set kc := f_a - 2 - k
  have hkc_pos : 1 ≤ kc := by clear * - hk_lt_K; omega
  have hkc_le : kc ≤ Lc_p.length := by clear * - hk_lo; omega
  have hLbp_pos : 0 < Lb_p.length := by clear * - hk_lt_nb; omega
  have hLcp_pos : 0 < Lc_p.length := by clear * - hkc_pos hkc_le; omega
  have hhb_b : 2 ≤ Lb_p[0]'hLbp_pos ∧ Lb_p[0]'hLbp_pos ≤ w := hLb_p_b _ (List.getElem_mem hLbp_pos)
  have hgc_b := minSum_succ_le_maxSum_add_head hLb_p_sort (k := k) hk_lt_nb
  have hb0M_ge : 2 * k ≤ maxSum Lb_p k := maxSum_ge_2k (fun x hx => (hLb_p_b x hx).1) (by clear * - hk_lt_nb; omega)
  have hc1M_ge : 2 * (kc - 1) ≤ maxSum Lc_p (kc - 1) := maxSum_ge_2k (fun y hy => (hLc_p_b y hy).1) (by clear * - hkc_le; omega)
  have hc0m_ge : 2 * kc ≤ minSum Lc_p kc := minSum_ge_2k (fun y hy => (hLc_p_b y hy).1) hkc_le
  have htake_sp : ∀ (L : List ℕ) (r : ℕ), r ≤ L.length →
      ∃ s1 s2 : Multiset ℕ, (L : Multiset ℕ) = s1 + s2 ∧ s1.card = r ∧ s1.sum = minSum L r := fun L r hr =>
    ⟨(L.take r : Multiset ℕ), (L.drop r : Multiset ℕ),
      by rw [Multiset.coe_add, List.take_append_drop], by simp [List.length_take, hr], rfl⟩
  have hdrop_sp : ∀ (L : List ℕ) (r : ℕ), r ≤ L.length →
      ∃ s1 s2 : Multiset ℕ, (L : Multiset ℕ) = s1 + s2 ∧ s1.card = r ∧ s1.sum = maxSum L r := fun L r hr =>
    ⟨(L.drop (L.length - r) : Multiset ℕ), (L.take (L.length - r) : Multiset ℕ),
      by rw [add_comm, Multiset.coe_add, List.take_append_drop],
      by simp [List.length_drop]; omega, rfl⟩
  have hclose_b0M_c0m :
      f_a + 3 ≤ minSum Lc_p kc + v → minSum Lc_p kc + 1 ≤ f_a + s →
      f_a + 1 ≤ maxSum Lb_p k + w → maxSum Lb_p k + 1 ≤ f_a + s →
      minSum Lc_p kc + 1 ≤ maxSum Lb_p k + w → maxSum Lb_p k + 4 ≤ minSum Lc_p kc + v →
      (maxSum Lb_p k + w + 2 ≠ minSum Lc_p kc + v ∨ f_a + 2 ≤ maxSum Lb_p k + w) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro h1 h2 h3 h4 h5 h6 h7
    rcases hdrop_sp Lb_p k (by clear * - hk_lt_nb; omega) with ⟨Sb1, Sb2, hspb, hcb, hsb⟩
    rcases htake_sp Lc_p kc hkc_le with ⟨Sc1, Sc2, hspc, hcc, hsc⟩
    exact realizable_vge5_pair_close hd hfa hfb (by clear * - hs2; omega) hw3 hv5 hm1 hcard hb_sum hc_sum
      hLb_ge2 hLc_ge2 hres_core (by clear * - hk_lt_K; omega) hspb hcb hspc hcc
      (by rw [hsc]; exact h1) (by rw [hsc]; exact h2) (by rw [hsb]; exact h3) (by rw [hsb]; exact h4)
      (by rw [hsb, hsc]; exact h5) (by rw [hsb, hsc]; exact h6) (by rw [hsb, hsc]; exact h7)
  rcases hP1_neg with hp1 | hp2 | hp3
  · -- Pair #1: `b0M + w ≤ fa + 1` and `fa + s - 1 ≤ b1m` ⇒ `s = 2`, `Lb_p` all-`w`, `w = 3`, closes at `k + 1` or `(b0M, c0m)`!
    have hs2_eq : s = 2 ∧ Lb_p[0]'hLbp_pos = w ∧ maxSum Lb_p k + w = f_a + 1 ∧ minSum Lb_p (k + 1) = f_a + 1 := by
      clear * - hQ1_neg hp1 hgc_b hhb_b hs2; omega
    have hall_w : ∀ x ∈ Lb_p, x = w := fun x hx => by
      rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
      have h1 := list_getElem_mono_of_pairwise hLb_p_sort (i := 0) (j := i) (Nat.zero_le i) hi
      have h2 := (hLb_p_b _ (List.getElem_mem hi)).2; clear * - h1 h2 hs2_eq; omega
    have hLb_p_sum : Lb_p.sum = Lb_p.length * w := by
      have hrep : (Lb_p : Multiset ℕ) = Multiset.replicate Lb_p.length w := by
        simpa using Multiset.eq_replicate_card.mpr (fun x hx => hall_w x (Multiset.mem_coe.mp hx))
      have := congrArg Multiset.sum hrep; simp at this; exact this
    have h2b := list_length_mul_le_sum (a := 2) (fun x hx => (hLb_p_b x hx).1)
    have h2c := list_length_mul_le_sum (a := 2) (fun y hy => (hLc_p_b y hy).1)
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk0' : k = 0 := by clear * - hk0; omega
      have h0 : maxSum Lb_p 0 = 0 := by simp [maxSum]
      rw [hk0', h0] at hs2_eq
      have hw5 : 5 ≤ w := by clear * - hs2_eq hfa; omega
      have h5b : 5 * Lb_p.length ≤ Lb_p.sum := by nlinarith only [hLb_p_sum, hw5]
      clear * - h5b hLbp_pos hw5 hv5 hm1 hex_p hs2_eq h2b h2c; omega
    have hnb2 : 2 ≤ Lb_p.length := by clear * - hk_pos hk_lt_nb; omega
    have hw3_ec : w = 3 ∧ (Lc_p.sum - 2 * Lc_p.length) ≤ v - 3 := by
      have hw3' : w = 3 := by
        by_contra hne
        have hw4 : 4 ≤ w := by clear * - hw3 hne; omega
        have h4b : 4 * Lb_p.length ≤ Lb_p.sum := by nlinarith only [hLb_p_sum, hw4]
        clear * - h4b hnb2 hw4 hv5 hm1 hex_p hs2_eq h2b h2c; omega
      have h3b : Lb_p.sum = 3 * Lb_p.length := by rw [hLb_p_sum, hw3']; ring
      exact ⟨hw3', by clear * - h3b hnb2 hw3' hv5 hm1 hex_p hs2_eq h2b h2c; omega⟩
    by_cases hP1_23 : f_a + 3 ≤ maxSum Lc_p (kc - 1) + v ∧ minSum Lb_p (k + 1) + 4 ≤ maxSum Lc_p (kc - 1) + v
    · left
      have hc1m_le : minSum Lc_p (kc - 1) ≤ f_a + 1 := by
        have hle : minSum Lc_p (kc - 1) ≤ minSum Lc_p kc := by
          simp only [minSum]
          have h1 : Lc_p.take kc = Lc_p.take (kc - 1) ++ (Lc_p.drop (kc - 1)).take 1 := by
            rw [← List.take_add, show kc - 1 + 1 = kc by clear * - hkc_pos; omega]
          rw [h1, List.sum_append]; clear * -; omega
        clear * - hle hQ2 hs2_eq; omega
      have hgapC_tight : maxGapOk (v - 3) Lc_p := by
        have hle : ∀ y ∈ Lc_p, y ≤ v - 1 := fun y hy => by
          rcases List.mem_iff_append.mp hy with ⟨l1, l2, hl⟩
          have h1 := list_length_mul_le_sum (L := l1) (a := 2) (fun z hz => (hLc_p_b z (by rw [hl]; simp [hz])).1)
          have h2 := list_length_mul_le_sum (L := l2) (a := 2) (fun z hz => (hLc_p_b z (by rw [hl]; simp [hz])).1)
          have hy2 := (hLc_p_b y hy).1
          have hlen := congrArg List.length hl; have hsum := congrArg List.sum hl
          simp at hlen hsum; clear * - h1 h2 hy2 hlen hsum hw3_ec hv5; omega
        exact maxGapOk_of_ge2_le (M := v - 1) (by clear * - hv5; omega) (fun y hy => ⟨(hLc_p_b y hy).1, hle y hy⟩)
      obtain ⟨Ac, hAc_eq⟩ : ∃ n, n = f_a + 5 - v := ⟨_, rfl⟩
      obtain ⟨Bc, hBc_eq⟩ : ∃ n, n = f_a + 1 := ⟨_, rfl⟩
      have hstepC : Ac ≤ minSum Lc_p (kc - 1) ∨ maxSum Lc_p (kc - 1) ≤ Bc ∨ v - 3 ≤ Bc - Ac + 1 := by
        by_cases h0 : Ac = 0; exact Or.inl (by clear * - h0; omega)
        right; right; rw [hAc_eq] at h0; rw [hAc_eq, hBc_eq]; clear * - h0 hv5; omega
      rcases discrete_ivt_sorted hLc_p_sort hgapC_tight (k := kc - 1) (by clear * - hkc_le; omega)
          (by rw [hAc_eq, hBc_eq]; clear * - hv5; omega)
          (by rw [hBc_eq]; exact hc1m_le)
          (by rw [hAc_eq]; clear * - hP1_23 hs2_eq hv5; omega) hstepC with
        ⟨Sc1, Sc2, hspc, hcc, hC1, hC2⟩
      rw [hAc_eq] at hC1; rw [hBc_eq] at hC2
      rcases htake_sp Lb_p (k + 1) (by clear * - hk_lt_nb; omega) with ⟨Sb1, Sb2, hspb, hcb, hsb⟩
      exact realizable_vge5_pair_close hd hfa hfb (by clear * - hs2; omega) hw3 hv5 hm1 hcard hb_sum hc_sum
        hLb_ge2 hLc_ge2 hres_core (by clear * - hk_lt_K; omega) hspb hcb hspc hcc
        (by clear * - hC1 hv5; omega) (by clear * - hC2 hs2_eq; omega)
        (by rw [hsb, hs2_eq.2.2.2]; clear * - hw3; omega) (by rw [hsb, hs2_eq.2.2.2]; clear * - hs2_eq; omega)
        (by rw [hsb, hs2_eq.2.2.2]; clear * - hC2 hw3; omega)
        (by rw [hsb, hs2_eq.2.2.2]; clear * - hC1 hv5; omega)
        (Or.inr (by rw [hsb, hs2_eq.2.2.2]; clear * - hw3; omega))
    · have hc0m_v : f_a + 4 ≤ minSum Lc_p kc + v := by
        have hb0M_eq : maxSum Lb_p k = 3 * k := by
          have hrep : Lb_p = List.replicate Lb_p.length 3 := List.eq_replicate_iff.mpr ⟨rfl, fun x hx => by rw [hall_w x hx, hw3_ec.1]⟩
          have := maxSum_replicate_eq hrep (k := k) (by clear * - hk_lt_nb; omega); clear * - this; omega
        clear * - hb0M_eq hs2_eq hw3_ec hc0m_ge hv5 hfa hk_pos hk_lt_K; omega
      exact Or.inl (hclose_b0M_c0m (by clear * - hc0m_v; omega) (by clear * - hQ2 hs2; omega)
        (by clear * - hs2_eq; omega) (by clear * - hs2_eq hw3 hs2; omega) hQ3
        (by clear * - hc0m_v hs2_eq hw3_ec; omega) (Or.inl (by clear * - hc0m_v hs2_eq; omega)))
  · -- Pair #8: `Q.2 ∧ Q.3 ∧ b0M + w ≤ fa + 1 ∧ c1M + v ≤ fa + 2`.
    by_cases hgap0 : maxSum Lb_p k + w = f_a + 1
    · by_cases hc0m_v : f_a + 4 ≤ minSum Lc_p kc + v
      · exact Or.inl (hclose_b0M_c0m (by clear * - hc0m_v; omega) (by clear * - hQ2 hs2; omega)
          (by clear * - hgap0; omega) (by clear * - hgap0 hw3 hs2; omega)
          hQ3 (by clear * - hgap0 hc0m_v hw3; omega) (Or.inl (by clear * - hgap0 hc0m_v; omega)))
      · have hwv35 : w = 3 ∧ v = 5 ∧ maxSum Lb_p k = 2 * k ∧ minSum Lc_p kc = 2 * kc ∧ 2 * k = f_a - 2 := by
          clear * - hgap0 hc0m_v hb0M_ge hc0m_ge hw3 hv5 hfa; omega
        by_cases hfa4 : f_a = 4
        · right
          have h2_in : 2 ∈ Lc_p := by
            have hkc1 : kc = 1 := by clear * - hwv35 hfa4; omega
            have h1 : minSum Lc_p 1 = Lc_p[0]'hLcp_pos := by
              simp only [minSum, List.take_succ_eq_append_getElem hLcp_pos, List.take_zero, List.nil_append, List.sum_singleton]
            rw [hkc1, h1] at hwv35
            have h02 : Lc_p[0]'hLcp_pos = 2 := by clear * - hwv35; omega
            rw [← h02]; exact List.getElem_mem hLcp_pos
          exact ⟨hwv35.1, hwv35.2.1, hfa4, h2_in⟩
        · have hk_ge2 : 2 ≤ k := by clear * - hwv35 hfa4 hfa; omega
          have hkc_ge2 : 2 ≤ kc := by clear * - hwv35 hfa4 hfa; omega
          have hLb_all2 : ∀ x ∈ Lb_p, x = 2 := list_all_eq2_of_maxSum_eq_2k hLb_p_sort (fun x hx => (hLb_p_b x hx).1) (by clear * - hk_ge2; omega) (by clear * - hk_lt_nb; omega) hwv35.2.2.1
          have hLb_p_sum : Lb_p.sum = 2 * Lb_p.length := by
            have hrep : (Lb_p : Multiset ℕ) = Multiset.replicate Lb_p.length 2 := by
              simpa using Multiset.eq_replicate_card.mpr (fun x hx => hLb_all2 x (Multiset.mem_coe.mp hx))
            have := congrArg Multiset.sum hrep; simp at this; clear * - this; omega
          have hLc_p_sum : Lc_p.sum - 2 * Lc_p.length = 2 * s + 1 - 2 * m := by
            clear * - hex_p hLb_p_sum hwv35 hm1; omega
          have h2m_le : m = 1 ∨ (isB = false ∧ m = 2) := by
            rcases hres with ⟨rfl, _, _, _, _, hmw, _, _⟩ | ⟨rfl, _, _, _, _, hmv, _, _⟩
            · left; clear * - hmw hwv35 hm1; omega
            · by_cases hm1' : m = 1
              · exact Or.inl hm1'
              · exact Or.inr ⟨rfl, by clear * - hmv hwv35 hm1 hm1'; omega⟩
          have hec_pos : 1 ≤ Lc_p.sum - 2 * Lc_p.length := by clear * - hLc_p_sum h2m_le hs2; omega
          have hcM_ge : f_a - 1 ≤ maxSum Lc_p kc := by
            have hlast : 3 ≤ Lc_p[Lc_p.length - 1]'(by clear * - hLcp_pos; omega) := by
              by_contra hlt
              have hall2 : ∀ y ∈ Lc_p, y = 2 := fun y hy => by
                rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
                have h1 := (hLc_p_b _ (List.getElem_mem hi)).1
                have h2 := list_getElem_mono_of_pairwise hLc_p_sort (i := i) (j := Lc_p.length - 1) (by clear * - hi; omega) (by clear * - hLcp_pos; omega)
                clear * - h1 h2 hlt; omega
              have hrep : (Lc_p : Multiset ℕ) = Multiset.replicate Lc_p.length 2 := by
                simpa using Multiset.eq_replicate_card.mpr (fun y hy => hall2 y (Multiset.mem_coe.mp hy))
              have := congrArg Multiset.sum hrep; simp at this; clear * - this hec_pos; omega
            have hmem : Lc_p[Lc_p.length - 1]'(by clear * - hLcp_pos; omega) ∈ Lc_p.drop (Lc_p.length - kc) := by
              rw [List.mem_iff_getElem]
              refine ⟨kc - 1, by simp [List.length_drop]; clear * - hkc_pos hkc_le; omega, ?_⟩
              rw [List.getElem_drop]; congr 1; clear * - hkc_pos hkc_le; omega
            rcases List.mem_iff_append.mp hmem with ⟨l1, l2, hl⟩
            have h1 := list_length_mul_le_sum (L := l1) (a := 2) (fun y hy => (hLc_p_b y (List.mem_of_mem_drop (by rw [hl]; simp [hy]))).1)
            have h2 := list_length_mul_le_sum (L := l2) (a := 2) (fun y hy => (hLc_p_b y (List.mem_of_mem_drop (by rw [hl]; simp [hy]))).1)
            have hlen := congrArg List.length hl; have hsum := congrArg List.sum hl
            simp [List.length_drop, show Lc_p.length - (Lc_p.length - kc) = kc by clear * - hkc_le; omega] at hlen hsum
            change maxSum Lc_p kc = _ at hsum; clear * - h1 h2 hlen hsum hlast hwv35; omega
          have hc1_le : maxSum Lc_p (kc - 1) ≤ f_a - 3 := by clear * - hp2 hwv35; omega
          have hLc_le3 : ∀ y ∈ Lc_p, y ≤ 3 := fun y hy => by
            rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
            have hle := list_getElem_mono_of_pairwise hLc_p_sort (i := i) (j := Lc_p.length - 1) (by clear * - hi; omega) (by clear * - hLcp_pos; omega)
            have hmem : Lc_p[Lc_p.length - 1]'(by clear * - hLcp_pos; omega) ∈ Lc_p.drop (Lc_p.length - (kc - 1)) := by
              rw [List.mem_iff_getElem]
              refine ⟨kc - 2, by simp [List.length_drop]; clear * - hkc_ge2 hkc_le; omega, ?_⟩
              rw [List.getElem_drop]; congr 1; clear * - hkc_ge2 hkc_le; omega
            rcases List.mem_iff_append.mp hmem with ⟨l1, l2, hl⟩
            have h1 := list_length_mul_le_sum (L := l1) (a := 2) (fun z hz => (hLc_p_b z (List.mem_of_mem_drop (by rw [hl]; simp [hz]))).1)
            have h2 := list_length_mul_le_sum (L := l2) (a := 2) (fun z hz => (hLc_p_b z (List.mem_of_mem_drop (by rw [hl]; simp [hz]))).1)
            have hlen := congrArg List.length hl; have hsum := congrArg List.sum hl
            simp [List.length_drop, show Lc_p.length - (Lc_p.length - (kc - 1)) = kc - 1 by clear * - hkc_le; omega] at hlen hsum
            change maxSum Lc_p (kc - 1) = _ at hsum; clear * - h1 h2 hlen hsum hle hc1_le hwv35; omega
          left
          have hgapC1 : maxGapOk 1 Lc_p := maxGapOk_of_ge2_le (M := 3) (by omega) (fun y hy => ⟨(hLc_p_b y hy).1, hLc_le3 y hy⟩)
          rcases discrete_ivt_sorted hLc_p_sort hgapC1 (k := kc) hkc_le le_rfl
              (by clear * - hwv35; omega) hcM_ge (Or.inr (Or.inr (by omega))) with
            ⟨Sc1, Sc2, hspc, hcc, hC1, hC2⟩
          rcases hdrop_sp Lb_p k (by clear * - hk_lt_nb; omega) with ⟨Sb1, Sb2, hspb, hcb, hsb⟩
          exact realizable_vge5_pair_close hd hfa hfb (by clear * - hs2; omega) hw3 hv5 hm1 hcard hb_sum hc_sum
            hLb_ge2 hLc_ge2 hres_core (by clear * - hk_lt_K; omega) hspb hcb hspc hcc
            (by clear * - hC1 hwv35; omega) (by clear * - hC2 hs2; omega)
            (by rw [hsb]; clear * - hgap0; omega) (by rw [hsb]; clear * - hgap0 hw3 hs2; omega)
            (by rw [hsb]; clear * - hgap0 hC2; omega) (by rw [hsb]; clear * - hgap0 hC1 hwv35; omega)
            (Or.inl (by rw [hsb]; clear * - hgap0 hC1 hwv35; omega))
    · exfalso
      have hwv35 : w = 3 ∧ v = 5 ∧ maxSum Lb_p k = 2 * k ∧ maxSum Lc_p (kc - 1) = 2 * (kc - 1) ∧
          2 * k = f_a - 3 := by
        clear * - hQ1_neg hgap0 hp2 hb0M_ge hc1M_ge hw3 hv5 hfa; omega
      have hk1 : 1 ≤ k := by clear * - hwv35 hfa; omega
      have hkc2 : 1 ≤ kc - 1 := by clear * - hwv35 hfa; omega
      have hLb_all2 := list_all_eq2_of_maxSum_eq_2k hLb_p_sort (fun x hx => (hLb_p_b x hx).1) hk1 (by clear * - hk_lt_nb; omega) hwv35.2.2.1
      have hLc_all2 := list_all_eq2_of_maxSum_eq_2k hLc_p_sort (fun y hy => (hLc_p_b y hy).1) hkc2 (by clear * - hkc_le; omega) hwv35.2.2.2.1
      have hLb_s : Lb_p.sum = 2 * Lb_p.length := by
        have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun x hx => hLb_all2 x (Multiset.mem_coe.mp hx)))
        simp at this; clear * - this; omega
      have hLc_s : Lc_p.sum = 2 * Lc_p.length := by
        have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun y hy => hLc_all2 y (Multiset.mem_coe.mp hy)))
        simp at this; clear * - this; omega
      clear * - hex_p hLb_s hLc_s hwv35 hm1; omega
  · -- Pair #9: `Q.2 ∧ Q.3 ∧ b0M + w ≤ fa + 1 ∧ c1M + v ≤ b1m + 3`.
    by_cases hgap0 : maxSum Lb_p k + w = f_a + 1
    · by_cases hc0m_v : f_a + 4 ≤ minSum Lc_p kc + v
      · exact Or.inl (hclose_b0M_c0m (by clear * - hc0m_v; omega) (by clear * - hQ2 hs2; omega)
          (by clear * - hgap0; omega) (by clear * - hgap0 hw3 hs2; omega)
          hQ3 (by clear * - hgap0 hc0m_v hw3; omega) (Or.inl (by clear * - hgap0 hc0m_v; omega)))
      · have hwv35 : w = 3 ∧ v = 5 ∧ maxSum Lb_p k = 2 * k ∧ minSum Lc_p kc = 2 * kc ∧ 2 * k = f_a - 2 := by
          clear * - hgap0 hc0m_v hb0M_ge hc0m_ge hw3 hv5 hfa; omega
        by_cases hfa4 : f_a = 4
        · right
          have h2_in : 2 ∈ Lc_p := by
            have hkc1 : kc = 1 := by clear * - hwv35 hfa4; omega
            have h1 : minSum Lc_p 1 = Lc_p[0]'hLcp_pos := by
              simp only [minSum, List.take_succ_eq_append_getElem hLcp_pos, List.take_zero, List.nil_append, List.sum_singleton]
            rw [hkc1, h1] at hwv35
            have h02 : Lc_p[0]'hLcp_pos = 2 := by clear * - hwv35; omega
            rw [← h02]; exact List.getElem_mem hLcp_pos
          exact ⟨hwv35.1, hwv35.2.1, hfa4, h2_in⟩
        · have hk_ge2 : 2 ≤ k := by clear * - hwv35 hfa4 hfa; omega
          have hkc_ge2 : 2 ≤ kc := by clear * - hwv35 hfa4 hfa; omega
          have hLb_all2 := list_all_eq2_of_maxSum_eq_2k hLb_p_sort (fun x hx => (hLb_p_b x hx).1) (by clear * - hk_ge2; omega) (by clear * - hk_lt_nb; omega) hwv35.2.2.1
          have hb1m_eq : minSum Lb_p (k + 1) = f_a := by
            have hrep : Lb_p = List.replicate Lb_p.length 2 := List.eq_replicate_iff.mpr ⟨rfl, hLb_all2⟩
            have := minSum_replicate_eq hrep (k := k + 1) (by clear * - hk_lt_nb; omega); clear * - this hwv35 hfa; omega
          have hc1_le : maxSum Lc_p (kc - 1) ≤ f_a - 2 := by clear * - hp3 hb1m_eq hwv35 hfa hk_lt_K; omega
          have hLb_p_sum : Lb_p.sum = 2 * Lb_p.length := by
            have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun x hx => hLb_all2 x (Multiset.mem_coe.mp hx)))
            simp at this; clear * - this; omega
          have h2m_le : m = 1 ∨ (isB = false ∧ m = 2) := by
            rcases hres with ⟨rfl, _, _, _, _, hmw, _, _⟩ | ⟨rfl, _, _, _, _, hmv, _, _⟩
            · left; clear * - hmw hwv35 hm1; omega
            · by_cases hm1' : m = 1
              · exact Or.inl hm1'
              · exact Or.inr ⟨rfl, by clear * - hmv hwv35 hm1 hm1'; omega⟩
          have hec_pos : 1 ≤ Lc_p.sum - 2 * Lc_p.length := by clear * - hex_p hLb_p_sum hwv35 h2m_le hs2; omega
          left
          have hLc_le4 : ∀ y ∈ Lc_p, y ≤ 4 := fun y hy => by
            rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
            have hle := list_getElem_mono_of_pairwise hLc_p_sort (i := i) (j := Lc_p.length - 1) (by clear * - hi; omega) (by clear * - hLcp_pos; omega)
            have hmem : Lc_p[Lc_p.length - 1]'(by clear * - hLcp_pos; omega) ∈ Lc_p.drop (Lc_p.length - (kc - 1)) := by
              rw [List.mem_iff_getElem]
              refine ⟨kc - 2, by simp [List.length_drop]; clear * - hkc_ge2 hkc_le; omega, ?_⟩
              rw [List.getElem_drop]; congr 1; clear * - hkc_ge2 hkc_le; omega
            rcases List.mem_iff_append.mp hmem with ⟨l1, l2, hl⟩
            have h1 := list_length_mul_le_sum (L := l1) (a := 2) (fun z hz => (hLc_p_b z (List.mem_of_mem_drop (by rw [hl]; simp [hz]))).1)
            have h2 := list_length_mul_le_sum (L := l2) (a := 2) (fun z hz => (hLc_p_b z (List.mem_of_mem_drop (by rw [hl]; simp [hz]))).1)
            have hlen := congrArg List.length hl; have hsum := congrArg List.sum hl
            simp [List.length_drop, show Lc_p.length - (Lc_p.length - (kc - 1)) = kc - 1 by clear * - hkc_le; omega] at hlen hsum
            change maxSum Lc_p (kc - 1) = _ at hsum; clear * - h1 h2 hlen hsum hle hc1_le hwv35; omega
          have hcM_ge : f_a - 1 ≤ maxSum Lc_p kc := by
            have hlast : 3 ≤ Lc_p[Lc_p.length - 1]'(by clear * - hLcp_pos; omega) := by
              by_contra hlt
              have hall2 : ∀ y ∈ Lc_p, y = 2 := fun y hy => by
                rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
                have h1 := (hLc_p_b _ (List.getElem_mem hi)).1
                have h2 := list_getElem_mono_of_pairwise hLc_p_sort (i := i) (j := Lc_p.length - 1) (by clear * - hi; omega) (by clear * - hLcp_pos; omega)
                clear * - h1 h2 hlt; omega
              have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun y hy => hall2 y (Multiset.mem_coe.mp hy)))
              simp at this; clear * - this hec_pos; omega
            have hmem : Lc_p[Lc_p.length - 1]'(by clear * - hLcp_pos; omega) ∈ Lc_p.drop (Lc_p.length - kc) := by
              rw [List.mem_iff_getElem]
              refine ⟨kc - 1, by simp [List.length_drop]; clear * - hkc_pos hkc_le; omega, ?_⟩
              rw [List.getElem_drop]; congr 1; clear * - hkc_pos hkc_le; omega
            rcases List.mem_iff_append.mp hmem with ⟨l1, l2, hl⟩
            have h1 := list_length_mul_le_sum (L := l1) (a := 2) (fun y hy => (hLc_p_b y (List.mem_of_mem_drop (by rw [hl]; simp [hy]))).1)
            have h2 := list_length_mul_le_sum (L := l2) (a := 2) (fun y hy => (hLc_p_b y (List.mem_of_mem_drop (by rw [hl]; simp [hy]))).1)
            have hlen := congrArg List.length hl; have hsum := congrArg List.sum hl
            simp [List.length_drop, show Lc_p.length - (Lc_p.length - kc) = kc by clear * - hkc_le; omega] at hlen hsum
            change maxSum Lc_p kc = _ at hsum; clear * - h1 h2 hlen hsum hlast hwv35; omega
          have hgapC2 : maxGapOk 2 Lc_p := maxGapOk_of_ge2_le (M := 4) (by omega) (fun y hy => ⟨(hLc_p_b y hy).1, hLc_le4 y hy⟩)
          rcases discrete_ivt_sorted hLc_p_sort hgapC2 (k := kc) hkc_le (A := f_a - 1) (B := f_a) (by clear * - hfa; omega)
              (by clear * - hwv35 hfa hk_lt_K; omega) hcM_ge (Or.inr (Or.inr (by clear * - hfa; omega))) with
            ⟨Sc1, Sc2, hspc, hcc, hC1, hC2⟩
          rcases hdrop_sp Lb_p k (by clear * - hk_lt_nb; omega) with ⟨Sb1, Sb2, hspb, hcb, hsb⟩
          exact realizable_vge5_pair_close hd hfa hfb (by clear * - hs2; omega) hw3 hv5 hm1 hcard hb_sum hc_sum
            hLb_ge2 hLc_ge2 hres_core (by clear * - hk_lt_K; omega) hspb hcb hspc hcc
            (by clear * - hC1 hwv35; omega) (by clear * - hC2 hs2; omega)
            (by rw [hsb]; clear * - hgap0; omega) (by rw [hsb]; clear * - hgap0 hw3 hs2; omega)
            (by rw [hsb]; clear * - hgap0 hC2; omega) (by rw [hsb]; clear * - hgap0 hC1 hwv35; omega)
            (Or.inl (by rw [hsb]; clear * - hgap0 hC1 hwv35; omega))
    · exfalso
      have hwv_le9 : 2 * w + v ≤ Lb_p[0]'hLbp_pos + 9 ∧ w + v ≤ 9 := by
        clear * - hQ1_neg hgap0 hp3 hgc_b hb0M_ge hc1M_ge hhb_b hfa; omega
      by_cases hLb0_2 : Lb_p[0]'hLbp_pos = 2
      · have hwv35 : w = 3 ∧ v = 5 ∧ maxSum Lb_p k = 2 * k ∧ maxSum Lc_p (kc - 1) = 2 * (kc - 1) ∧ 2 * k = f_a - 3 := by
          clear * - hQ1_neg hgap0 hp3 hgc_b hLb0_2 hb0M_ge hc1M_ge hw3 hv5 hfa; omega
        have hk1 : 1 ≤ k := by clear * - hwv35 hfa; omega
        have hkc2 : 1 ≤ kc - 1 := by clear * - hwv35 hfa; omega
        have hLb_all2 := list_all_eq2_of_maxSum_eq_2k hLb_p_sort (fun x hx => (hLb_p_b x hx).1) hk1 (by clear * - hk_lt_nb; omega) hwv35.2.2.1
        have hLc_all2 := list_all_eq2_of_maxSum_eq_2k hLc_p_sort (fun y hy => (hLc_p_b y hy).1) hkc2 (by clear * - hkc_le; omega) hwv35.2.2.2.1
        have hLb_s : Lb_p.sum = 2 * Lb_p.length := by
          have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun x hx => hLb_all2 x (Multiset.mem_coe.mp hx)))
          simp at this; clear * - this; omega
        have hLc_s : Lc_p.sum = 2 * Lc_p.length := by
          have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun y hy => hLc_all2 y (Multiset.mem_coe.mp hy)))
          simp at this; clear * - this; omega
        clear * - hex_p hLb_s hLc_s hwv35 hm1; omega
      · have hge3 : ∀ x ∈ Lb_p, 3 ≤ x := fun x hx => by
          rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
          have := list_getElem_mono_of_pairwise hLb_p_sort (i := 0) (j := i) (Nat.zero_le i) hi
          clear * - this hhb_b hLb0_2; omega
        have hb0M_3k : 3 * k ≤ maxSum Lb_p k := by
          have h := list_length_mul_le_sum (a := 3) (L := Lb_p.drop (Lb_p.length - k)) (fun x hx => hge3 x (List.mem_of_mem_drop hx))
          simp [List.length_drop, show Lb_p.length - (Lb_p.length - k) = k by clear * - hk_lt_nb; omega] at h
          change k * 3 ≤ maxSum Lb_p k at h; clear * - h; omega
        by_cases hLb0_3 : Lb_p[0]'hLbp_pos = 3
        · by_cases hk0 : k = 0
          · have h0 : maxSum Lb_p 0 = 0 := by simp [maxSum]
            rw [hk0, h0] at hQ3
            clear * - hQ3 hc0m_ge hwv_le9 hLb0_3 hw3 hv5 hfa hk0; omega
          · clear * - hQ1_neg hgap0 hQ3 hc0m_ge hb0M_3k hw3 hfa hk0 hk_lt_K; omega
        · have hLb0_4 : Lb_p[0]'hLbp_pos = 4 ∧ w = 4 ∧ v = 5 := by
            clear * - hwv_le9 hhb_b hLb0_2 hLb0_3 hw3 hv5; omega
          have hge4 : ∀ x ∈ Lb_p, 4 ≤ x := fun x hx => by
            rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
            have := list_getElem_mono_of_pairwise hLb_p_sort (i := 0) (j := i) (Nat.zero_le i) hi
            clear * - this hLb0_4; omega
          have hb0M_4k : 4 * k ≤ maxSum Lb_p k := by
            have h := list_length_mul_le_sum (a := 4) (L := Lb_p.drop (Lb_p.length - k)) (fun x hx => hge4 x (List.mem_of_mem_drop hx))
            simp [List.length_drop, show Lb_p.length - (Lb_p.length - k) = k by clear * - hk_lt_nb; omega] at h
            change k * 4 ≤ maxSum Lb_p k at h; clear * - h; omega
          have hk0 : k = 0 ∧ f_a = 4 := by
            clear * - hQ1_neg hgap0 hp3 hgc_b hLb0_4 hb0M_4k hc1M_ge hfa; omega
          have h0 : maxSum Lb_p 0 = 0 := by simp [maxSum]
          rw [hk0.1, h0] at hQ3
          clear * - hQ3 hc0m_ge hk0 hLb0_4; omega

/-- Helper for `realizable_vge5_sge2_cross`: handles the `¬Q.3` branch (Pairs #5, #6, #7). -/
private lemma vge5_sge2_cross_notQ3 {d f_a f_b s w v k m : ℕ} {isB : Bool}
    {b c : Multiset ℕ} {Lb_f Lc_f Lb_p Lc_p : List ℕ}
    (hd : d = f_a + f_b + 2 + s) (hfa : 4 ≤ f_a) (hfb : 4 ≤ f_b) (hs2 : 2 ≤ s)
    (hw3 : 3 ≤ w) (hv5 : 5 ≤ v) (hm1 : 1 ≤ m)
    (hcard : b.card + c.card = f_a + f_b + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hLb_p_sort : Lb_p.Pairwise (· ≤ ·)) (hLc_p_sort : Lc_p.Pairwise (· ≤ ·))
    (hLb_p_b : ∀ x ∈ Lb_p, 2 ≤ x ∧ x ≤ w) (hLc_p_b : ∀ y ∈ Lc_p, 2 ≤ y ∧ y ≤ v)
    (hres : (isB = true ∧
        b = w ::ₘ 1 ::ₘ 1 ::ₘ ((Lb_f : Multiset ℕ) + {2 * m + 1}) ∧
        c = v ::ₘ ((Lc_f : Multiset ℕ) + {2}) ∧
        (Lb_f : Multiset ℕ) = (Lb_p : Multiset ℕ) ∧
        (Lc_f : Multiset ℕ) = (Lc_p : Multiset ℕ) + Multiset.replicate (m - 1) 2 ∧
        2 * m + 1 ≤ w ∧ 2 * m ≤ s + 1 ∧ (2 ≤ m → m + 1 ≤ Lc_f.count 2)) ∨
      (isB = false ∧
        b = w ::ₘ 1 ::ₘ 1 ::ₘ ((Lb_f : Multiset ℕ) + {2}) ∧
        c = v ::ₘ ((Lc_f : Multiset ℕ) + {2 * m + 1}) ∧
        (Lb_f : Multiset ℕ) = (Lb_p : Multiset ℕ) + Multiset.replicate (m - 1) 2 ∧
        (Lc_f : Multiset ℕ) = (Lc_p : Multiset ℕ) ∧
        2 * m + 1 ≤ v ∧ 2 * m ≤ s + 2 ∧ (2 ≤ m → m - 1 ≤ Lb_f.count 2)))
    (hpref_m1 : ¬ (isB = false ∧ 2 ≤ m ∧ 2 ∈ Lb_p ∧ 3 ∈ Lc_p))
    (hpref_m2 : ¬ (isB = false ∧ 2 ≤ m ∧ 3 ∈ Lb_p ∧ 2 ∈ Lc_p))
    (hnb_c : Lb_p.length + Lc_p.length = f_a + f_b - 4 - m)
    (hsums_p : Lb_p.sum + Lc_p.sum + w + v + 4 * m + 3 = 2 * d ∧
      (isB = true → Lb_p.sum + w + 2 * m + 3 = d ∧ Lc_p.sum + v + 2 * m = d ∧ s ≤ Lb_p.length + 1 ∧ s + 2 ≤ Lc_p.length + m) ∧
      (isB = false → Lb_p.sum + w + 2 * m + 2 = d ∧ Lc_p.sum + v + 2 * m + 1 = d ∧ s ≤ Lb_p.length + m ∧ s + 2 ≤ Lc_p.length + 1))
    (hk_lo : f_a - 2 - Lc_p.length ≤ k) (hk_lt_nb : k < Lb_p.length) (hk_lt_K : k < f_a - 2)
    (hLc0_le3 : Lc_p[0]'(by clear * - hk_lo hk_lt_K; omega) ≤ 3)
    (hsum_compl : minSum Lc_p (f_a - 2 - k) + minSum Lb_p (k + 1) + w + v + 2 * m ≤ 2 * f_a + 2 * s + 7)
    (hex_p : (Lb_p.sum - 2 * Lb_p.length) + (Lc_p.sum - 2 * Lc_p.length) + w + v + 2 * m = 2 * s + 9)
    (hQ3 : maxSum Lb_p k + w ≤ minSum Lc_p (f_a - 2 - k))
    (hP1_neg : f_a + s - 1 ≤ minSum Lb_p (k + 1) ∨
      maxSum Lc_p (f_a - 2 - k - 1) + v ≤ f_a + 2 ∨
      maxSum Lc_p (f_a - 2 - k - 1) + v ≤ minSum Lb_p (k + 1) + 3) :
    (∃ x y z : Perm (Fin d),
      fullCycleType x = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) ∨
    (w = 3 ∧ v = 5 ∧ f_a % 5 = 3 ∧ (∀ x ∈ Lb_p, x = 2) ∧ (∀ y ∈ Lc_p, y = 3) ∧ m = 1) ∨
    (w = 3 ∧ v = 5 ∧ f_a % 5 = 1 ∧ (∀ x ∈ Lb_p, x = 3) ∧ (∀ y ∈ Lc_p, y = 2) ∧ m = 1) ∨
    (w = 4 ∧ v = 5 ∧ f_a % 3 = 1 ∧ (∀ x ∈ Lb_p, x = 4) ∧ (∀ y ∈ Lc_p, y = 2) ∧
      ((isB = true ∧ m = 1) ∨ (isB = false ∧ m = 2 ∧ 5 ≤ s))) ∨
    (w = 3 ∧ v = 5 ∧ (f_b = 4 ∨ (f_b = 5 ∧ 6 ≤ f_a)) ∧ 2 ∉ Lc_p) := by
  set kc := f_a - 2 - k
  have hkc_pos : 1 ≤ kc := by clear * - hk_lt_K; omega
  have hkc_le : kc ≤ Lc_p.length := by clear * - hk_lo; omega
  have hLbp_pos : 0 < Lb_p.length := by clear * - hk_lt_nb; omega
  have hLcp_pos : 0 < Lc_p.length := by clear * - hkc_pos hkc_le; omega
  have hhb_b : 2 ≤ Lb_p[0]'hLbp_pos ∧ Lb_p[0]'hLbp_pos ≤ w := hLb_p_b _ (List.getElem_mem hLbp_pos)
  have hhc_b : 2 ≤ Lc_p[0]'hLcp_pos ∧ Lc_p[0]'hLcp_pos ≤ v := hLc_p_b _ (List.getElem_mem hLcp_pos)
  have hgc_b := minSum_succ_le_maxSum_add_head hLb_p_sort (k := k) hk_lt_nb
  have hgc_c : minSum Lc_p kc ≤ maxSum Lc_p (kc - 1) + Lc_p[0]'hLcp_pos := by
    have h := minSum_succ_le_maxSum_add_head hLc_p_sort (k := kc - 1) (by clear * - hkc_pos hkc_le; omega)
    have h1 : kc - 1 + 1 = kc := by clear * - hkc_pos; omega
    simpa only [h1] using h
  have hb0M_ge : 2 * k ≤ maxSum Lb_p k := maxSum_ge_2k (fun x hx => (hLb_p_b x hx).1) (by clear * - hk_lt_nb; omega)
  have hc1M_ge : 2 * (kc - 1) ≤ maxSum Lc_p (kc - 1) := maxSum_ge_2k (fun y hy => (hLc_p_b y hy).1) (by clear * - hkc_le; omega)
  rcases hP1_neg with hp1 | hp2 | hp3
  · exfalso; clear * - hQ3 hp1 hgc_b hhb_b hsum_compl hw3 hv5 hm1; omega
  · exfalso
    have hwv35 : w = 3 ∧ v = 5 ∧ maxSum Lb_p k = 2 * k ∧ maxSum Lc_p (kc - 1) = 2 * (kc - 1) ∧ 2 * k = f_a - 3 := by
      clear * - hQ3 hp2 hgc_c hLc0_le3 hb0M_ge hc1M_ge hw3 hv5 hfa; omega
    have hk1 : 1 ≤ k := by clear * - hwv35 hfa; omega
    have hkc2 : 1 ≤ kc - 1 := by clear * - hwv35 hfa; omega
    have hLb_all2 := list_all_eq2_of_maxSum_eq_2k hLb_p_sort (fun x hx => (hLb_p_b x hx).1) hk1 (by clear * - hk_lt_nb; omega) hwv35.2.2.1
    have hLc_all2 := list_all_eq2_of_maxSum_eq_2k hLc_p_sort (fun y hy => (hLc_p_b y hy).1) hkc2 (by clear * - hkc_le; omega) hwv35.2.2.2.1
    have hLb_s : Lb_p.sum = 2 * Lb_p.length := by
      have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun x hx => hLb_all2 x (Multiset.mem_coe.mp hx)))
      simp at this; clear * - this; omega
    have hLc_s : Lc_p.sum = 2 * Lc_p.length := by
      have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun y hy => hLc_all2 y (Multiset.mem_coe.mp hy)))
      simp at this; clear * - this; omega
    clear * - hex_p hLb_s hLc_s hwv35 hm1; omega
  · have hgold_sum : w + v ≤ Lb_p[0]'hLbp_pos + Lc_p[0]'hLcp_pos + 3 := by
      clear * - hQ3 hp3 hgc_b hgc_c; omega
    by_cases hLc0_3 : Lc_p[0]'hLcp_pos = 3
    · have hLc_ge3 : ∀ y ∈ Lc_p, 3 ≤ y := fun y hy => by
        rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
        have := list_getElem_mono_of_pairwise hLc_p_sort (i := 0) (j := i) (Nat.zero_le i) hi
        clear * - this hLc0_3; omega
      have h2nc_p : 2 ∉ Lc_p := fun h2 => by have := hLc_ge3 2 h2; omega
      by_cases hfb4 : f_b = 4
      · have hLc_s3 := list_length_mul_le_sum (a := 3) hLc_ge3
        by_cases hLb0_2 : Lb_p[0]'hLbp_pos = 2
        · have hwv35 : w = 3 ∧ v = 5 := by clear * - hgold_sum hLc0_3 hLb0_2 hw3 hv5; omega
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hwv35.1, hwv35.2, Or.inl hfb4, h2nc_p⟩)))
        · exfalso
          have hLb_ge3 : ∀ x ∈ Lb_p, 3 ≤ x := fun x hx => by
            rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
            have := list_getElem_mono_of_pairwise hLb_p_sort (i := 0) (j := i) (Nat.zero_le i) hi
            clear * - this hhb_b hLb0_2; omega
          have hLb_s3 := list_length_mul_le_sum (a := 3) hLb_ge3
          cases hisB : isB
          · have hfs := hsums_p.2.2 hisB
            rcases hres with ⟨habs, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, h2ms, _⟩
            · rw [hisB] at habs; simp at habs
            · clear * - hLb_s3 hLc_s3 hfs hex_p hw3 hv5 hm1 h2ms; omega
          · have hts := hsums_p.2.1 hisB
            rcases hres with ⟨_, _, _, _, _, _, h2ms, _⟩ | ⟨habs, _, _, _, _, _, _, _⟩
            · clear * - hLb_s3 hLc_s3 hts hex_p hw3 hv5 hm1 h2ms; omega
            · rw [hisB] at habs; simp at habs
      · have hfb5 : 5 ≤ f_b := by clear * - hfb hfb4; omega
        have hLb0_2 : Lb_p[0]'hLbp_pos = 2 := by
          by_contra hne
          have hLb_ge3 : ∀ x ∈ Lb_p, 3 ≤ x := fun x hx => by
            rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
            have := list_getElem_mono_of_pairwise hLb_p_sort (i := 0) (j := i) (Nat.zero_le i) hi
            clear * - this hhb_b hne; omega
          have hLb_s3 := list_length_mul_le_sum (a := 3) hLb_ge3
          have hLc_s3 := list_length_mul_le_sum (a := 3) hLc_ge3
          cases hisB : isB
          · have hfs := hsums_p.2.2 hisB
            rcases hres with ⟨habs, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, h2ms, _⟩
            · rw [hisB] at habs; simp at habs
            · clear * - hLb_s3 hLc_s3 hfs hex_p hw3 hv5 hm1 h2ms; omega
          · have hts := hsums_p.2.1 hisB
            rcases hres with ⟨_, _, _, _, _, _, h2ms, _⟩ | ⟨habs, _, _, _, _, _, _, _⟩
            · clear * - hLb_s3 hLc_s3 hts hex_p hw3 hv5 hm1 h2ms; omega
            · rw [hisB] at habs; simp at habs
        have hwv35 : w = 3 ∧ v = 5 := by clear * - hgold_sum hLc0_3 hLb0_2 hw3 hv5; omega
        have hm_eq1 : m = 1 := by
          rcases hres with ⟨rfl, _, _, _, _, hmw, _, _⟩ | ⟨rfl, _, _, _, _, hmv, _, _⟩
          · clear * - hmw hwv35 hm1; omega
          · by_contra hne
            have hm2 : 2 ≤ m := by clear * - hne hm1; omega
            exact hpref_m1 ⟨rfl, hm2, hLb0_2 ▸ List.getElem_mem hLbp_pos, hLc0_3 ▸ List.getElem_mem hLcp_pos⟩
        have heq_all : minSum Lb_p (k + 1) = maxSum Lb_p k + 2 ∧
            minSum Lc_p kc = maxSum Lc_p (kc - 1) + 3 ∧
            maxSum Lb_p k + 3 = minSum Lc_p kc := by
          clear * - hQ3 hp3 hgc_b hgc_c hLb0_2 hLc0_3 hwv35; omega
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have hk0' : k = 0 := by clear * - hk0; omega
          have h0 : maxSum Lb_p 0 = 0 := by simp [maxSum]
          rw [hk0', h0] at heq_all
          have hc3 := list_length_mul_le_sum (a := 3) (L := Lc_p.take kc) (fun y hy => hLc_ge3 y (List.mem_of_mem_take hy))
          simp [List.length_take, hkc_le] at hc3; change kc * 3 ≤ minSum Lc_p kc at hc3
          clear * - hc3 heq_all hk0' hfa; omega
        have hk1_lt : k + 1 < Lb_p.length := by
          by_contra hge
          have hkb_eq : k + 1 = Lb_p.length := by clear * - hge hk_lt_nb; omega
          have h1 : minSum Lb_p Lb_p.length = Lb_p.sum := by simp [minSum]
          rw [← hkb_eq] at h1
          have hc_compl := minSum_add_maxSum_compl Lc_p hkc_le
          have hc_tail := list_length_mul_le_sum (a := 3) (L := Lc_p.drop (Lc_p.length - (Lc_p.length - kc)))
            (fun y hy => hLc_ge3 y (List.mem_of_mem_drop hy))
          simp [List.length_drop, show Lc_p.length - (Lc_p.length - (Lc_p.length - kc)) = Lc_p.length - kc by clear * - hkc_le; omega] at hc_tail
          change (Lc_p.length - kc) * 3 ≤ maxSum Lc_p (Lc_p.length - kc) at hc_tail
          cases hisB : isB
          · have hfs := hsums_p.2.2 hisB
            clear * - h1 heq_all hc_compl hc_tail hfs hnb_c hkb_eq hkc_le hk_lt_K hm_eq1 hwv35 hfb5 hd hfa; omega
          · have hts := hsums_p.2.1 hisB
            clear * - h1 heq_all hc_compl hc_tail hts hnb_c hkb_eq hkc_le hk_lt_K hm_eq1 hwv35 hfb5 hd hfa; omega
        have htb := sorted_tail_const_of_head_golden_eq hLb_p_sort hk1 hk1_lt (by rw [hLb0_2]; exact heq_all.1)
        have hLb_all2 : ∀ x ∈ Lb_p, x = 2 := by
          by_contra hne2
          have hLb1_3 : Lb_p[1]'(by clear * - hk1 hk1_lt; omega) = 3 := by
            have hb1 := hLb_p_b (Lb_p[1]'(by clear * - hk1 hk1_lt; omega)) (List.getElem_mem (by clear * - hk1 hk1_lt; omega))
            by_contra hne3
            have h12 : Lb_p[1]'(by clear * - hk1 hk1_lt; omega) = 2 := by clear * - hb1 hne3 hwv35; omega
            apply hne2; intro x hx
            rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
            by_cases hi0 : i = 0; subst hi0; exact hLb0_2
            rw [htb i hi (by clear * - hi0; omega), h12]
          rcases hLb_cons : Lb_p with _ | ⟨a, tl⟩
          · rw [hLb_cons] at hLbp_pos; simp at hLbp_pos
          · have ha : a = 2 := by have := hLb0_2; simp [hLb_cons] at this; exact this
            have htl3 : ∀ z ∈ tl, z = 3 := fun z hz => by
              rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
              have hidx : Lb_p[j + 1]'(by rw [hLb_cons]; simp; omega) = tl[j]'hj := by simp [hLb_cons]
              rw [← hidx, htb (j + 1) (by rw [hLb_cons]; simp; omega) (by omega), hLb1_3]
            have hts : tl.sum = 3 * tl.length := by
              have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun z hz => htl3 z (Multiset.mem_coe.mp hz)))
              simp at this; clear * - this; omega
            have hLb_s : Lb_p.sum = 3 * Lb_p.length - 1 := by
              have hlen := congrArg List.length hLb_cons; simp at hlen
              rw [hLb_cons]; simp [ha, hts]; clear * - hlen; omega
            have hLc_s3 := list_length_mul_le_sum (a := 3) hLc_ge3
            cases hisB : isB
            · have hfs := hsums_p.2.2 hisB; clear * - hLb_s hLc_s3 hfs hex_p hm_eq1 hwv35 hLbp_pos; omega
            · have hts' := hsums_p.2.1 hisB; clear * - hLb_s hLc_s3 hts' hex_p hm_eq1 hwv35 hLbp_pos; omega
        have hmaxb_2k : maxSum Lb_p k = 2 * k := by
          have hrep : Lb_p = List.replicate Lb_p.length 2 := List.eq_replicate_iff.mpr ⟨rfl, hLb_all2⟩
          have := maxSum_replicate_eq hrep (k := k) (by clear * - hk_lt_nb; omega); clear * - this; omega
        have hkc_gt1 : 1 ≤ kc - 1 := by
          by_contra hlt
          have hkc1 : kc = 1 := by clear * - hlt hkc_pos; omega
          have h0 : maxSum Lc_p (kc - 1) = 0 := by rw [hkc1]; simp [maxSum]
          rw [h0] at heq_all; clear * - heq_all hmaxb_2k hk1; omega
        by_cases hspec : kc = Lc_p.length ∧ isB = false
        · have hLb_s : Lb_p.sum = 2 * Lb_p.length := by
            have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun x hx => hLb_all2 x (Multiset.mem_coe.mp hx)))
            simp at this; clear * - this; omega
          have hLc_s_eq : Lc_p.sum = 2 * k + 3 := by
            have h1 : minSum Lc_p Lc_p.length = Lc_p.sum := by simp [minSum]
            rw [← hspec.1] at h1; clear * - h1 heq_all hmaxb_2k; omega
          have hfs := hsums_p.2.2 hspec.2
          have hfb5_eq : f_b = 5 ∧ 6 ≤ f_a := by
            clear * - hLb_s hLc_s_eq hfs hnb_c hspec hk1 hk_lt_K hm_eq1 hwv35 hs2 hd hfa hfb; omega
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hwv35.1, hwv35.2, Or.inr hfb5_eq, h2nc_p⟩)))
        · have hLc_all3 : ∀ y ∈ Lc_p, y = 3 := by
            by_cases hkc_lt : kc < Lc_p.length
            · have htc := sorted_tail_const_of_head_golden_eq hLc_p_sort hkc_gt1 (by clear * - hkc_lt hkc_pos; omega)
                (by rw [hLc0_3, show kc - 1 + 1 = kc by clear * - hkc_pos; omega]; exact heq_all.2.1)
              have hLc1_3 : Lc_p[1]'(by clear * - hkc_lt hkc_pos; omega) = 3 := by
                by_contra hne3
                have h4 : 4 ≤ Lc_p[1]'(by clear * - hkc_lt hkc_pos; omega) := by
                  have := hLc_ge3 (Lc_p[1]'(by clear * - hkc_lt hkc_pos; omega)) (List.getElem_mem (by clear * - hkc_lt hkc_pos; omega))
                  clear * - this hne3; omega
                rcases hLc_cons : Lc_p with _ | ⟨a, tl⟩
                · rw [hLc_cons] at hLcp_pos; simp at hLcp_pos
                · have ha : a = 3 := by have := hLc0_3; simp [hLc_cons] at this; exact this
                  have htl4 : ∀ z ∈ tl, 4 ≤ z := fun z hz => by
                    rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
                    have hidx : Lc_p[j + 1]'(by rw [hLc_cons]; simp; omega) = tl[j]'hj := by simp [hLc_cons]
                    rw [← hidx, htc (j + 1) (by rw [hLc_cons]; simp; omega) (by omega)]; exact h4
                  have hts := list_length_mul_le_sum (a := 4) htl4
                  have hlen := congrArg List.length hLc_cons; simp at hlen
                  have hLc_s : 4 * Lc_p.length - 1 ≤ Lc_p.sum := by rw [hLc_cons]; simp [ha]; clear * - hts hlen; omega
                  have hLb_s2 := list_length_mul_le_sum (a := 2) (fun x hx => (hLb_p_b x hx).1)
                  cases hisB : isB
                  · have hfs := hsums_p.2.2 hisB; clear * - hLc_s hLb_s2 hfs hex_p hm_eq1 hwv35 hLcp_pos; omega
                  · have hts' := hsums_p.2.1 hisB; clear * - hLc_s hLb_s2 hts' hex_p hm_eq1 hwv35 hLcp_pos; omega
              intro y hy
              rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
              by_cases hi0 : i = 0; subst hi0; exact hLc0_3
              rw [htc i hi (by clear * - hi0; omega), hLc1_3]
            · have hkc_eq : kc = Lc_p.length := by clear * - hkc_lt hkc_le; omega
              have hisBt : isB = true := by cases hisB : isB; exact (hspec ⟨hkc_eq, hisB⟩).elim; rfl
              have hLb_s : Lb_p.sum = 2 * Lb_p.length := by
                have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun x hx => hLb_all2 x (Multiset.mem_coe.mp hx)))
                simp at this; clear * - this; omega
              have hLc_s_eq : Lc_p.sum = 2 * k + 3 := by
                have h1 : minSum Lc_p Lc_p.length = Lc_p.sum := by simp [minSum]
                rw [← hkc_eq] at h1; clear * - h1 heq_all hmaxb_2k; omega
              have hLc_s3 := list_length_mul_le_sum (a := 3) hLc_ge3
              have hLc_s_3 : Lc_p.sum = 3 * Lc_p.length := by
                have hts' := hsums_p.2.1 hisBt; clear * - hLb_s hLc_s_eq hLc_s3 hts' hnb_c hkc_eq hk_lt_K hm_eq1 hwv35 hfb5 hd hfa; omega
              intro y hy
              rcases List.mem_iff_append.mp hy with ⟨l1, l2, hl⟩
              have h1 := list_length_mul_le_sum (L := l1) (a := 3) (fun z hz => hLc_ge3 z (by rw [hl]; simp [hz]))
              have h2 := list_length_mul_le_sum (L := l2) (a := 3) (fun z hz => hLc_ge3 z (by rw [hl]; simp [hz]))
              have hlen := congrArg List.length hl; have hsum := congrArg List.sum hl
              have hy3 := hLc_ge3 y hy; simp at hlen hsum; clear * - h1 h2 hlen hsum hy3 hLc_s_3; omega
          have hminc_3kc : minSum Lc_p kc = 3 * kc := by
            have hrep : Lc_p = List.replicate Lc_p.length 3 := List.eq_replicate_iff.mpr ⟨rfl, hLc_all3⟩
            have := minSum_replicate_eq hrep hkc_le; clear * - this; omega
          exact Or.inr (Or.inl ⟨hwv35.1, hwv35.2, by clear * - heq_all hmaxb_2k hminc_3kc hk_lt_K; omega,
            hLb_all2, hLc_all3, hm_eq1⟩)
    · -- `Lc_p[0] = 2`: `v = 5`, `Lb_p` all-`w`, `w ∈ {3, 4}`!
      have hLc0_2 : Lc_p[0]'hLcp_pos = 2 := by clear * - hhc_b hLc0_le3 hLc0_3; omega
      have hv5_Lb0 : v = 5 ∧ Lb_p[0]'hLbp_pos = w := by clear * - hgold_sum hLc0_2 hhb_b hv5; omega
      have hLb_allw : ∀ x ∈ Lb_p, x = w := fun x hx => by
        rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
        have h1 := list_getElem_mono_of_pairwise hLb_p_sort (i := 0) (j := i) (Nat.zero_le i) hi
        have h2 := (hLb_p_b _ (List.getElem_mem hi)).2; clear * - h1 h2 hv5_Lb0; omega
      have hLb_rep : Lb_p = List.replicate Lb_p.length w := List.eq_replicate_iff.mpr ⟨rfl, hLb_allw⟩
      have hmaxb_wk : maxSum Lb_p k = k * w := maxSum_replicate_eq hLb_rep (by clear * - hk_lt_nb; omega)
      have hminb_wk : minSum Lb_p (k + 1) = (k + 1) * w := minSum_replicate_eq hLb_rep (by clear * - hk_lt_nb; omega)
      have heq_c : minSum Lc_p kc = maxSum Lc_p (kc - 1) + 2 ∧ minSum Lc_p kc = (k + 1) * w := by
        have hmul : (k + 1) * w = k * w + w := by ring
        clear * - hQ3 hp3 hgc_c hLc0_2 hmaxb_wk hminb_wk hv5_Lb0 hmul; omega
      have hLb_s : Lb_p.sum = Lb_p.length * w := by
        have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun x hx => hLb_allw x (Multiset.mem_coe.mp hx)))
        simp at this; exact this
      have h2c := list_length_mul_le_sum (a := 2) (fun y hy => (hLc_p_b y hy).1)
      have hw_le4 : w ≤ 4 := by
        by_contra hgt
        have hw5 : 5 ≤ w := by clear * - hgt; omega
        have h5b : 5 * Lb_p.length ≤ Lb_p.sum := by nlinarith only [hLb_s, hw5]
        cases hisB : isB
        · have hfs := hsums_p.2.2 hisB
          rcases hres with ⟨habs, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hmv, _, _⟩
          · rw [hisB] at habs; simp at habs
          · have hm2 : m ≤ 2 := by clear * - hmv hv5_Lb0; omega
            clear * - h5b hLbp_pos hfs hex_p hw5 hv5_Lb0 hm1 hm2 h2c hs2; omega
        · have hts := hsums_p.2.1 hisB
          clear * - h5b hLbp_pos hts hex_p hw5 hv5_Lb0 hm1 h2c hs2; omega
      have hm_cases : m = 1 ∨ (isB = false ∧ m = 2 ∧ w = 4) := by
        rcases hres with ⟨rfl, _, _, _, _, hmw, _, _⟩ | ⟨rfl, _, _, _, _, hmv, _, _⟩
        · left; clear * - hmw hw_le4 hm1; omega
        · by_cases hm1' : m = 1
          · exact Or.inl hm1'
          · have hm2 : m = 2 := by clear * - hmv hv5_Lb0 hm1' hm1; omega
            by_cases hw3' : w = 3
            · exfalso
              have h3b : 3 ∈ Lb_p := by rw [← hw3', ← hv5_Lb0.2]; exact List.getElem_mem hLbp_pos
              have h2c_in : 2 ∈ Lc_p := by rw [← hLc0_2]; exact List.getElem_mem hLcp_pos
              exact hpref_m2 ⟨rfl, by clear * - hm2; omega, h3b, h2c_in⟩
            · exact Or.inr ⟨rfl, hm2, by clear * - hw3 hw_le4 hw3'; omega⟩
      have hkc_gt1 : 1 ≤ kc - 1 := by
        by_contra hlt
        have hkc1 : kc = 1 := by clear * - hlt hkc_pos; omega
        have h0 : maxSum Lc_p (kc - 1) = 0 := by rw [hkc1]; simp [maxSum]
        rw [h0] at heq_c; nlinarith only [heq_c, hw3]
      have hLc_all2 : ∀ y ∈ Lc_p, y = 2 := by
        by_cases hkc_lt : kc < Lc_p.length
        · have htc := sorted_tail_const_of_head_golden_eq hLc_p_sort hkc_gt1 (by clear * - hkc_lt hkc_pos; omega)
            (by rw [hLc0_2, show kc - 1 + 1 = kc by clear * - hkc_pos; omega]; exact heq_c.1)
          have hLc1_2 : Lc_p[1]'(by clear * - hkc_lt hkc_pos; omega) = 2 := by
            by_contra hne2
            have h3 : 3 ≤ Lc_p[1]'(by clear * - hkc_lt hkc_pos; omega) := by
              have := (hLc_p_b (Lc_p[1]'(by clear * - hkc_lt hkc_pos; omega)) (List.getElem_mem (by clear * - hkc_lt hkc_pos; omega))).1
              clear * - this hne2; omega
            rcases hLc_cons : Lc_p with _ | ⟨a, tl⟩
            · rw [hLc_cons] at hLcp_pos; simp at hLcp_pos
            · have ha : a = 2 := by have := hLc0_2; simp [hLc_cons] at this; exact this
              have htl3 : ∀ z ∈ tl, 3 ≤ z := fun z hz => by
                rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
                have hidx : Lc_p[j + 1]'(by rw [hLc_cons]; simp; omega) = tl[j]'hj := by simp [hLc_cons]
                rw [← hidx, htc (j + 1) (by rw [hLc_cons]; simp; omega) (by omega)]; exact h3
              have hts := list_length_mul_le_sum (a := 3) htl3
              have hlen := congrArg List.length hLc_cons; simp at hlen
              have hLc_s : 3 * Lc_p.length - 1 ≤ Lc_p.sum := by rw [hLc_cons]; simp [ha]; clear * - hts hlen; omega
              have h3b : 3 * Lb_p.length ≤ Lb_p.sum := by nlinarith only [hLb_s, hw3]
              rcases hm_cases with hm_eq1 | ⟨hisBf, hm2, hw4⟩
              · cases hisB : isB
                · have hfs := hsums_p.2.2 hisB; clear * - h3b hLc_s hfs hex_p hm_eq1 hw3 hv5_Lb0 hLcp_pos; omega
                · have hts' := hsums_p.2.1 hisB; clear * - h3b hLc_s hts' hex_p hm_eq1 hw3 hv5_Lb0 hLcp_pos; omega
              · have h4b : Lb_p.sum = 4 * Lb_p.length := by rw [hLb_s, hw4]; ring
                have hfs := hsums_p.2.2 hisBf
                clear * - h4b hLc_s hfs hex_p hm2 hw4 hv5_Lb0 hLcp_pos hs2; omega
          intro y hy
          rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
          by_cases hi0 : i = 0; subst hi0; exact hLc0_2
          rw [htc i hi (by clear * - hi0; omega), hLc1_2]
        · have hkc_eq : kc = Lc_p.length := by clear * - hkc_lt hkc_le; omega
          have hLc_s_eq : Lc_p.sum = (k + 1) * w := by
            have h1 : minSum Lc_p Lc_p.length = Lc_p.sum := by simp [minSum]
            rw [← hkc_eq] at h1; clear * - h1 heq_c; omega
          have hLc_s_2 : Lc_p.sum = 2 * Lc_p.length := by
            rcases hm_cases with hm_eq1 | ⟨hisBf, hm2, hw4⟩
            · by_cases hw3' : w = 3
              · rw [hw3'] at hLb_s hLc_s_eq
                cases hisB : isB
                · have hfs := hsums_p.2.2 hisB
                  clear * - hLb_s hLc_s_eq h2c hfs hnb_c hkc_eq hk_lt_nb hk_lt_K hm_eq1 hw3' hv5_Lb0 hfb; omega
                · have hts' := hsums_p.2.1 hisB
                  clear * - hLb_s hLc_s_eq h2c hts' hnb_c hkc_eq hk_lt_nb hk_lt_K hm_eq1 hw3' hv5_Lb0 hfb; omega
              · have hw4 : w = 4 := by clear * - hw3 hw_le4 hw3'; omega
                rw [hw4] at hLb_s hLc_s_eq
                cases hisB : isB
                · have hfs := hsums_p.2.2 hisB
                  clear * - hLb_s hLc_s_eq h2c hfs hex_p hnb_c hkc_eq hk_lt_nb hk_lt_K hm_eq1 hw4 hv5_Lb0 hfb; omega
                · have hts' := hsums_p.2.1 hisB
                  clear * - hLb_s hLc_s_eq h2c hts' hnb_c hkc_eq hk_lt_nb hk_lt_K hm_eq1 hw4 hv5_Lb0 hfb; omega
            · rw [hw4] at hLb_s
              have hfs := hsums_p.2.2 hisBf
              clear * - hLb_s h2c hfs hex_p hm2 hw4 hv5_Lb0 hs2; omega
          intro y hy
          rcases List.mem_iff_append.mp hy with ⟨l1, l2, hl⟩
          have h1 := list_length_mul_le_sum (L := l1) (a := 2) (fun z hz => (hLc_p_b z (by rw [hl]; simp [hz])).1)
          have h2 := list_length_mul_le_sum (L := l2) (a := 2) (fun z hz => (hLc_p_b z (by rw [hl]; simp [hz])).1)
          have hlen := congrArg List.length hl; have hsum := congrArg List.sum hl
          have hy2 := (hLc_p_b y hy).1; simp at hlen hsum; clear * - h1 h2 hlen hsum hy2 hLc_s_2; omega
      have hminc_2kc : minSum Lc_p kc = 2 * kc := by
        have hrep : Lc_p = List.replicate Lc_p.length 2 := List.eq_replicate_iff.mpr ⟨rfl, hLc_all2⟩
        have := minSum_replicate_eq hrep hkc_le; clear * - this; omega
      by_cases hw3' : w = 3
      · have hm_eq1 : m = 1 := by rcases hm_cases with h | ⟨_, _, hw4⟩; exact h; omega
        rw [hw3'] at heq_c
        exact Or.inr (Or.inr (Or.inl ⟨hw3', hv5_Lb0.1, by clear * - heq_c hminc_2kc hk_lt_K; omega,
          fun x hx => by rw [hLb_allw x hx, hw3'], hLc_all2, hm_eq1⟩))
      · have hw4 : w = 4 := by clear * - hw3 hw_le4 hw3'; omega
        rw [hw4] at heq_c
        have hfa3 : f_a % 3 = 1 := by clear * - heq_c hminc_2kc hk_lt_K; omega
        have hLc_s : Lc_p.sum = 2 * Lc_p.length := by
          have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun y hy => hLc_all2 y (Multiset.mem_coe.mp hy)))
          simp at this; clear * - this; omega
        rcases hm_cases with hm_eq1 | ⟨hisBf, hm2, _⟩
        · cases hisB : isB
          · left
            have hfs := hsums_p.2.2 hisB
            have hlens : Lb_p.length = s - 1 ∧ Lc_p.length = 2 * s - 2 ∧ 3 ≤ s := by
              rw [hw4] at hLb_s
              clear * - hLb_s hLc_s hfs hex_p hm_eq1 hw4 hv5_Lb0 hs2; omega
            rcases hres with ⟨habs, _, _, _, _, _, _, _⟩ | ⟨_, hb_eq, hc_eq, hLbp, hLcp, _, _, _⟩
            · rw [hisB] at habs; simp at habs
            · have hb_sp : b = 4 ::ₘ 1 ::ₘ 1 ::ₘ (2 ::ₘ Multiset.replicate (s - 1) 4) := by
                rw [hb_eq, hLbp, hm_eq1]; simp only [Nat.sub_self, Multiset.replicate_zero, add_zero]
                have hr : (Lb_p : Multiset ℕ) = Multiset.replicate (s - 1) 4 := by
                  rw [← hlens.1]
                  have h := Multiset.eq_replicate_card.mpr (fun x hx => by rw [hLb_allw x (Multiset.mem_coe.mp hx), hw4])
                  simpa using h
                rw [hr, hw4, add_comm, Multiset.singleton_add]
              have hc_sp : c = 5 ::ₘ (3 ::ₘ 2 ::ₘ Multiset.replicate (2 * s - 3) 2) := by
                rw [hc_eq, hLcp, hm_eq1, hv5_Lb0.1]
                have hr : (Lc_p : Multiset ℕ) = Multiset.replicate (2 * s - 2) 2 := by
                  rw [← hlens.2.1]
                  have h := Multiset.eq_replicate_card.mpr (fun y hy => hLc_all2 y (Multiset.mem_coe.mp hy))
                  simpa using h
                rw [hr, show 2 * s - 2 = (2 * s - 3) + 1 by clear * - hlens; omega, Multiset.replicate_add, Multiset.replicate_one]
                congr 1; simp only [← Multiset.singleton_add]; abel
              exact realizable_vge5_45_special hd hfa hfb hlens.2.2 hfa3 hcard hb_sum hc_sum hb_sp hc_sp
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hw4, hv5_Lb0.1, hfa3,
              fun x hx => by rw [hLb_allw x hx, hw4], hLc_all2, Or.inl ⟨rfl, hm_eq1⟩⟩)))
        · have hs5 : 5 ≤ s := by
            rw [hw4] at hLb_s
            have hfs := hsums_p.2.2 hisBf
            clear * - hLb_s hLc_s hfs hex_p hm2 hw4 hv5_Lb0 hs2; omega
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hw4, hv5_Lb0.1, hfa3,
            fun x hx => by rw [hLb_allw x hx, hw4], hLc_all2, Or.inr ⟨hisBf, hm2, hs5⟩⟩)))

/-- Crossing solver for `v ≥ 5, s ≥ 2`: given a `P_clean/Q_clean` crossing at `k`, closes via
    4 corners at `k`/`k + 1` or `realizable_vge5_45_special`, or returns one of 5 exact obstructions. -/
private lemma realizable_vge5_sge2_cross {d f_a f_b s w v k m : ℕ} {isB : Bool}
    {b c : Multiset ℕ} {Lb_f Lc_f Lb_p Lc_p : List ℕ}
    (hd : d = f_a + f_b + 2 + s) (hfa : 4 ≤ f_a) (hfb : 4 ≤ f_b) (hs2 : 2 ≤ s)
    (hw3 : 3 ≤ w) (hv5 : 5 ≤ v) (hm1 : 1 ≤ m)
    (hb_ge : s + 3 ≤ b.card) (hc_ge : s + 3 ≤ c.card)
    (hcard : b.card + c.card = f_a + f_b + 1)
    (hb_sum : b.sum = d) (hc_sum : c.sum = d)
    (hLb_ge2 : ∀ x ∈ Lb_f, 2 ≤ x) (hLc_ge2 : ∀ y ∈ Lc_f, 2 ≤ y)
    (hLb_p_sort : Lb_p.Pairwise (· ≤ ·)) (hLc_p_sort : Lc_p.Pairwise (· ≤ ·))
    (hLb_p_b : ∀ x ∈ Lb_p, 2 ≤ x ∧ x ≤ w) (hLc_p_b : ∀ y ∈ Lc_p, 2 ≤ y ∧ y ≤ v)
    (hres : (isB = true ∧
        b = w ::ₘ 1 ::ₘ 1 ::ₘ ((Lb_f : Multiset ℕ) + {2 * m + 1}) ∧
        c = v ::ₘ ((Lc_f : Multiset ℕ) + {2}) ∧
        (Lb_f : Multiset ℕ) = (Lb_p : Multiset ℕ) ∧
        (Lc_f : Multiset ℕ) = (Lc_p : Multiset ℕ) + Multiset.replicate (m - 1) 2 ∧
        2 * m + 1 ≤ w ∧ 2 * m ≤ s + 1 ∧ (2 ≤ m → m + 1 ≤ Lc_f.count 2)) ∨
      (isB = false ∧
        b = w ::ₘ 1 ::ₘ 1 ::ₘ ((Lb_f : Multiset ℕ) + {2}) ∧
        c = v ::ₘ ((Lc_f : Multiset ℕ) + {2 * m + 1}) ∧
        (Lb_f : Multiset ℕ) = (Lb_p : Multiset ℕ) + Multiset.replicate (m - 1) 2 ∧
        (Lc_f : Multiset ℕ) = (Lc_p : Multiset ℕ) ∧
        2 * m + 1 ≤ v ∧ 2 * m ≤ s + 2 ∧ (2 ≤ m → m - 1 ≤ Lb_f.count 2)))
    (hpref_m1 : ¬ (isB = false ∧ 2 ≤ m ∧ 2 ∈ Lb_p ∧ 3 ∈ Lc_p))
    (hpref_m2 : ¬ (isB = false ∧ 2 ≤ m ∧ 3 ∈ Lb_p ∧ 2 ∈ Lc_p))
    (hk_lo : f_a - 2 - Lc_p.length ≤ k) (hk_lt_nb : k < Lb_p.length) (hk_lt_K : k < f_a - 2)
    (hPk : minSum Lb_p k ≤ f_a + s - 2 ∧ f_a + 3 ≤ maxSum Lc_p (f_a - 2 - k) + v ∧
      minSum Lb_p k + 4 ≤ maxSum Lc_p (f_a - 2 - k) + v)
    (hnQk : ¬ (f_a + 2 ≤ maxSum Lb_p k + w ∧ minSum Lc_p (f_a - 2 - k) ≤ f_a + s - 1 ∧
      minSum Lc_p (f_a - 2 - k) + 1 ≤ maxSum Lb_p k + w))
    (hnP1 : ¬ (minSum Lb_p (k + 1) ≤ f_a + s - 2 ∧ f_a + 3 ≤ maxSum Lc_p (f_a - 2 - (k + 1)) + v ∧
      minSum Lb_p (k + 1) + 4 ≤ maxSum Lc_p (f_a - 2 - (k + 1)) + v)) :
    (∃ x y z : Perm (Fin d),
      fullCycleType x = f_a ::ₘ f_b ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) ∨
    (w = 3 ∧ v = 5 ∧ f_a = 4 ∧ 2 ∈ Lc_p) ∨
    (w = 3 ∧ v = 5 ∧ f_a % 5 = 3 ∧ (∀ x ∈ Lb_p, x = 2) ∧ (∀ y ∈ Lc_p, y = 3) ∧ m = 1) ∨
    (w = 3 ∧ v = 5 ∧ f_a % 5 = 1 ∧ (∀ x ∈ Lb_p, x = 3) ∧ (∀ y ∈ Lc_p, y = 2) ∧ m = 1) ∨
    (w = 4 ∧ v = 5 ∧ f_a % 3 = 1 ∧ (∀ x ∈ Lb_p, x = 4) ∧ (∀ y ∈ Lc_p, y = 2) ∧
      ((isB = true ∧ m = 1) ∨ (isB = false ∧ m = 2 ∧ 5 ≤ s))) ∨
    (w = 3 ∧ v = 5 ∧ (f_b = 4 ∨ (f_b = 5 ∧ 6 ≤ f_a)) ∧ 2 ∉ Lc_p) := by
  have _ := hPk
  have hnb_c : Lb_p.length + Lc_p.length = f_a + f_b - 4 - m := by
    rcases hres with ⟨_, hb_eq, hc_eq, hLbp, hLcp, _, _, _⟩ | ⟨_, hb_eq, hc_eq, hLbp, hLcp, _, _, _⟩ <;>
    · have h1 := congrArg Multiset.card hb_eq; have h2 := congrArg Multiset.card hc_eq
      have h3 := congrArg Multiset.card hLbp; have h4 := congrArg Multiset.card hLcp
      simp at h1 h2 h3 h4; clear * - h1 h2 h3 h4 hcard hm1; omega
  have hsums_p : Lb_p.sum + Lc_p.sum + w + v + 4 * m + 3 = 2 * d ∧
      (isB = true → Lb_p.sum + w + 2 * m + 3 = d ∧ Lc_p.sum + v + 2 * m = d ∧ s ≤ Lb_p.length + 1 ∧ s + 2 ≤ Lc_p.length + m) ∧
      (isB = false → Lb_p.sum + w + 2 * m + 2 = d ∧ Lc_p.sum + v + 2 * m + 1 = d ∧ s ≤ Lb_p.length + m ∧ s + 2 ≤ Lc_p.length + 1) := by
    rcases hres with ⟨rfl, hb_eq, hc_eq, hLbp, hLcp, _, _, _⟩ | ⟨rfl, hb_eq, hc_eq, hLbp, hLcp, _, _, _⟩
    · have h1 := congrArg Multiset.sum hb_eq; have h2 := congrArg Multiset.sum hc_eq
      have h3 := congrArg Multiset.sum hLbp; have h4 := congrArg Multiset.sum hLcp
      have hc1 := congrArg Multiset.card hb_eq; have hc2 := congrArg Multiset.card hc_eq
      have hc3 := congrArg Multiset.card hLbp; have hc4 := congrArg Multiset.card hLcp
      simp [hb_sum, hc_sum] at h1 h2 h3 h4 hc1 hc2 hc3 hc4
      refine ⟨by clear * - h1 h2 h3 h4 hm1; omega,
        fun _ => ⟨by clear * - h1 h3 hm1; omega, by clear * - h2 h4 hm1; omega,
                  by clear * - hc1 hc3 hb_ge; omega, by clear * - hc2 hc4 hc_ge hm1; omega⟩,
        fun h => by simp at h⟩
    · have h1 := congrArg Multiset.sum hb_eq; have h2 := congrArg Multiset.sum hc_eq
      have h3 := congrArg Multiset.sum hLbp; have h4 := congrArg Multiset.sum hLcp
      have hc1 := congrArg Multiset.card hb_eq; have hc2 := congrArg Multiset.card hc_eq
      have hc3 := congrArg Multiset.card hLbp; have hc4 := congrArg Multiset.card hLcp
      simp [hb_sum, hc_sum] at h1 h2 h3 h4 hc1 hc2 hc3 hc4
      refine ⟨by clear * - h1 h2 h3 h4 hm1; omega, fun h => by simp at h,
        fun _ => ⟨by clear * - h1 h3 hm1; omega, by clear * - h2 h4 hm1; omega,
                  by clear * - hc1 hc3 hb_ge hm1; omega, by clear * - hc2 hc4 hc_ge; omega⟩⟩
  set kc := f_a - 2 - k
  have hkc_pos : 1 ≤ kc := by clear * - hk_lt_K; omega
  have hkc_le : kc ≤ Lc_p.length := by clear * - hk_lo; omega
  have hLbp_pos : 0 < Lb_p.length := by clear * - hk_lt_nb; omega
  have hLcp_pos : 0 < Lc_p.length := by clear * - hkc_pos hkc_le; omega
  have hP1_neg : f_a + s - 1 ≤ minSum Lb_p (k + 1) ∨
      maxSum Lc_p (kc - 1) + v ≤ f_a + 2 ∨
      maxSum Lc_p (kc - 1) + v ≤ minSum Lb_p (k + 1) + 3 := by
    rw [show f_a - 2 - (k + 1) = kc - 1 by clear * - hk_lt_K; omega] at hnP1
    by_contra hall; push Not at hall
    exact hnP1 ⟨by clear * - hall; omega, by clear * - hall; omega, by clear * - hall; omega⟩
  clear hnP1 hPk
  have hgc_c : minSum Lc_p kc ≤ maxSum Lc_p (kc - 1) + Lc_p[0]'hLcp_pos := by
    have h := minSum_succ_le_maxSum_add_head hLc_p_sort (k := kc - 1) (by clear * - hkc_pos hkc_le; omega)
    have h1 : kc - 1 + 1 = kc := by clear * - hkc_pos; omega
    simpa only [h1] using h
  have hsum_compl : minSum Lc_p kc + minSum Lb_p (k + 1) + w + v + 2 * m ≤ 2 * f_a + 2 * s + 7 := by
    have hc1 := minSum_add_maxSum_compl Lc_p hkc_le
    have hc2 := maxSum_ge_2k (fun y hy => (hLc_p_b y hy).1) (k := Lc_p.length - kc) (by clear * - hkc_le; omega)
    have hb1 := minSum_add_maxSum_compl Lb_p (k := k + 1) (by clear * - hk_lt_nb; omega)
    have hb2 := maxSum_ge_2k (fun x hx => (hLb_p_b x hx).1) (k := Lb_p.length - (k + 1)) (by clear * - hk_lt_nb; omega)
    clear * - hc1 hc2 hb1 hb2 hsums_p hnb_c hk_lt_nb hkc_le hk_lt_K hd hfa hfb hm1; omega
  have hLc0_le3 : Lc_p[0]'hLcp_pos ≤ 3 := by
    by_contra hgt
    have hge4 : ∀ y ∈ Lc_p, 4 ≤ y := fun y hy => by
      rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
      have := list_getElem_mono_of_pairwise hLc_p_sort (i := 0) (j := i) (Nat.zero_le i) hi
      clear * - this hgt; omega
    have h4 := list_length_mul_le_sum (a := 4) hge4
    have h2b := list_length_mul_le_sum (a := 2) (fun x hx => (hLb_p_b x hx).1)
    cases hisB : isB
    · have hfs := hsums_p.2.2 hisB
      clear * - h4 h2b hfs hsums_p hnb_c hd hfa hfb hw3 hv5 hm1; omega
    · have hts := hsums_p.2.1 hisB
      rcases hres with ⟨_, _, _, _, _, _, h2ms, _⟩ | ⟨habs, _, _, _, _, _, _, _⟩
      · clear * - h4 h2b hts hsums_p hnb_c hd hfa hfb hw3 hv5 hm1 h2ms; omega
      · rw [hisB] at habs; simp at habs
  have hex_p : (Lb_p.sum - 2 * Lb_p.length) + (Lc_p.sum - 2 * Lc_p.length) + w + v + 2 * m = 2 * s + 9 := by
    have h2b := list_length_mul_le_sum (a := 2) (fun x hx => (hLb_p_b x hx).1)
    have h2c := list_length_mul_le_sum (a := 2) (fun y hy => (hLc_p_b y hy).1)
    clear * - h2b h2c hsums_p hnb_c hLbp_pos hd hfa hfb hm1; omega
  have hQ2 : minSum Lc_p kc ≤ f_a + s - 1 := by
    by_contra hgt
    rcases hP1_neg with hp1 | hp2 | hp3
    · clear * - hgt hp1 hsum_compl hw3 hv5 hm1; omega
    · clear * - hgt hp2 hgc_c hLc0_le3 hv5 hs2; omega
    · clear * - hgt hp3 hgc_c hLc0_le3 hsum_compl hw3 hv5 hm1; omega
  by_cases hQ3 : minSum Lc_p kc + 1 ≤ maxSum Lb_p k + w
  · have hQ1_neg : maxSum Lb_p k + w ≤ f_a + 1 := by
      by_contra hgt; exact hnQk ⟨by clear * - hgt; omega, hQ2, hQ3⟩
    clear hnQk
    rcases vge5_sge2_cross_Q3 hd hfa hfb hs2 hw3 hv5 hm1 hcard hb_sum hc_sum hLb_ge2 hLc_ge2
        hLb_p_sort hLc_p_sort hLb_p_b hLc_p_b hres hk_lo hk_lt_nb hk_lt_K hex_p hQ2 hQ3 hQ1_neg hP1_neg with
      hsol | hobs1
    · exact Or.inl hsol
    · exact Or.inr (Or.inl hobs1)
  · clear hnQk
    rcases vge5_sge2_cross_notQ3 hd hfa hfb hs2 hw3 hv5 hm1 hcard hb_sum hc_sum
        hLb_p_sort hLc_p_sort hLb_p_b hLc_p_b hres hpref_m1 hpref_m2 hnb_c hsums_p
        hk_lo hk_lt_nb hk_lt_K hLc0_le3 hsum_compl hex_p (by dsimp only [kc] at hQ3; clear * - hQ3; omega) hP1_neg with
      hsol | hobs2 | hobs3 | hobs4 | hobs5
    · exact Or.inl hsol
    · exact Or.inr (Or.inr (Or.inl hobs2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hobs3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hobs4))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hobs5))))

/-- Unified `v ≥ 5` theorem for 3CD-Odd (`w ≥ 3, v ≥ 5`, `Lb + Lc` has an odd element). -/
private theorem realizable_h3_b1eq2_v4_odd_ge5 {d q t s w v : ℕ} {b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s) (hw3 : 3 ≤ w) (hv5 : 5 ≤ v)
    (hd : d = t + q + 2 + s)
    (hb : Branch d b) (hc : Branch d c)
    (hb_ge : s + 3 ≤ b.card) (hc_ge : s + 3 ≤ c.card)
    (hcard : b.card + c.card = t + q + 1)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hLb_b : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ w) (hLc_b : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ v)
    (hodd : (∃ x ∈ Lb, Odd x) ∨ (∃ y ∈ Lc, Odd y)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ q ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hs_eq1 : s = 1
  · subst hs_eq1
    exact realizable_vge5_s1 hq4 hqt hw3 hv5 hd hb hc (by omega) (by omega) hcard hb_eq hc_eq hLb_b hLc_b hodd
  have hs2 : 2 ≤ s := by omega
  have hb_sum : b.sum = d := hb.2.1
  have hc_sum : c.sum = d := hc.2.1
  have hnb_eq : Lb.length + 3 = b.card := by have := congrArg Multiset.card hb_eq; simp at this; omega
  have hnc_eq : Lc.length + 1 = c.card := by have := congrArg Multiset.card hc_eq; simp at this; omega
  have hsb_eq : w + 2 + Lb.sum = d := by have := congrArg Multiset.sum hb_eq; simp [hb_sum] at this; omega
  have hsc_eq : v + Lc.sum = d := by have := congrArg Multiset.sum hc_eq; simp [hc_sum] at this; omega
  have ht_ge_s3 : s + 3 ≤ t := by clear * - hb_ge hc_ge hcard hqt; omega
  rcases pick_opp_2odd hq4 hqt hs1 hw3 hv5 hd (by omega) (by omega)
      (by clear * - hnb_eq hnc_eq hcard; omega) hsb_eq hsc_eq hLb_b hLc_b hodd with
    ⟨m, isB, Lb_f, Lc_f, hm1, hsb_sort, hsc_sort, hLb_fb, hLc_fb, hm2_no3, hno3b2c, hpick⟩
  -- Build pre-reserved `(Lb_p, Lc_p)` by dropping `m - 1` leading `2`s from the `2`-side!
  have hbuild_p : ∃ (Lb_p Lc_p : List ℕ),
      Lb_p.Pairwise (· ≤ ·) ∧ Lc_p.Pairwise (· ≤ ·) ∧
      (∀ x ∈ Lb_p, 2 ≤ x ∧ x ≤ w) ∧ (∀ y ∈ Lc_p, 2 ≤ y ∧ y ≤ v) ∧
      ((isB = true ∧
          b = w ::ₘ 1 ::ₘ 1 ::ₘ ((Lb_f : Multiset ℕ) + {2 * m + 1}) ∧
          c = v ::ₘ ((Lc_f : Multiset ℕ) + {2}) ∧
          (Lb_f : Multiset ℕ) = (Lb_p : Multiset ℕ) ∧
          (Lc_f : Multiset ℕ) = (Lc_p : Multiset ℕ) + Multiset.replicate (m - 1) 2 ∧
          2 * m + 1 ≤ w ∧ 2 * m ≤ s + 1 ∧ (2 ≤ m → m + 1 ≤ Lc_f.count 2)) ∨
       (isB = false ∧
          b = w ::ₘ 1 ::ₘ 1 ::ₘ ((Lb_f : Multiset ℕ) + {2}) ∧
          c = v ::ₘ ((Lc_f : Multiset ℕ) + {2 * m + 1}) ∧
          (Lb_f : Multiset ℕ) = (Lb_p : Multiset ℕ) + Multiset.replicate (m - 1) 2 ∧
          (Lc_f : Multiset ℕ) = (Lc_p : Multiset ℕ) ∧
          2 * m + 1 ≤ v ∧ 2 * m ≤ s + 2 ∧ (2 ≤ m → m - 1 ≤ Lb_f.count 2))) ∧
      ¬ (isB = false ∧ 2 ≤ m ∧ 2 ∈ Lb_p ∧ 3 ∈ Lc_p) ∧
      ¬ (isB = false ∧ 2 ≤ m ∧ 3 ∈ Lb_p ∧ 2 ∈ Lc_p) := by
    rcases hpick with ⟨rfl, hmb, hmc, hmw, h2m, hcnt⟩ | ⟨rfl, hmb, hmc, hmv, h2m, hcnt, _, _⟩
    · have hr : m - 1 ≤ Lc_f.count 2 := by
        by_cases hm2 : 2 ≤ m; have := hcnt hm2; omega; omega
      rcases list_drop_twos_eq hsc_sort (fun y hy => (hLc_fb y hy).1) hr with ⟨hdrop, hsd, _, _⟩
      refine ⟨Lb_f, Lc_f.drop (m - 1), hsb_sort, hsd, hLb_fb,
        fun y hy => hLc_fb y (List.mem_of_mem_drop hy), Or.inl ?_, fun h => by simp at h, fun h => by simp at h⟩
      refine ⟨rfl, by rw [hb_eq, hmb], by rw [hc_eq, hmc], rfl, ?_, hmw, h2m, hcnt⟩
      conv_lhs => rw [hdrop]
      rw [← Multiset.coe_add, Multiset.coe_replicate, add_comm]
    · have hr : m - 1 ≤ Lb_f.count 2 := by
        by_cases hm2 : 2 ≤ m; exact hcnt hm2; omega
      rcases list_drop_twos_eq hsb_sort (fun x hx => (hLb_fb x hx).1) hr with ⟨hdrop, hsd, _, _⟩
      have hnpref : ¬ (false = false ∧ 2 ≤ m ∧ 2 ∈ Lb_f.drop (m - 1) ∧ 3 ∈ Lc_f) := by
        rintro ⟨_, hm2, h2in, h3in⟩
        have h2b : 2 ∈ Lb := Multiset.mem_coe.mp (by rw [hmb]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (List.mem_of_mem_drop h2in))))
        have h3c : 3 ∈ Lc := Multiset.mem_coe.mp (by rw [hmc]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr h3in)))
        exact (hm2_no3 hm2).2 ⟨h2b, h3c⟩
      have hnpref2 : ¬ (false = false ∧ 2 ≤ m ∧ 3 ∈ Lb_f.drop (m - 1) ∧ 2 ∈ Lc_f) := by
        rintro ⟨_, hm2, h3in, h2in⟩
        have h3b : 3 ∈ Lb := Multiset.mem_coe.mp (by rw [hmb]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (List.mem_of_mem_drop h3in))))
        have h2c : 2 ∈ Lc := Multiset.mem_coe.mp (by rw [hmc]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr h2in)))
        exact (hm2_no3 hm2).1 ⟨h3b, h2c⟩
      refine ⟨Lb_f.drop (m - 1), Lc_f, hsd, hsc_sort,
        fun x hx => hLb_fb x (List.mem_of_mem_drop hx), hLc_fb, Or.inr ?_, hnpref, hnpref2⟩
      refine ⟨rfl, by rw [hb_eq, hmb], by rw [hc_eq, hmc], ?_, rfl, hmv, h2m, hcnt⟩
      conv_lhs => rw [hdrop]
      rw [← Multiset.coe_add, Multiset.coe_replicate, add_comm]
  rcases hbuild_p with ⟨Lb_p, Lc_p, hLbp_sort, hLcp_sort, hLbp_b, hLcp_b, hres, hpref_m1, hpref_m2⟩
  have hres_core : (isB = true ∧
      b = w ::ₘ 1 ::ₘ 1 ::ₘ ((Lb_f : Multiset ℕ) + {2 * m + 1}) ∧
      c = v ::ₘ ((Lc_f : Multiset ℕ) + {2}) ∧
      (Lb_f : Multiset ℕ) = (Lb_p : Multiset ℕ) ∧
      (Lc_f : Multiset ℕ) = (Lc_p : Multiset ℕ) + Multiset.replicate (m - 1) 2) ∨
    (isB = false ∧
      b = w ::ₘ 1 ::ₘ 1 ::ₘ ((Lb_f : Multiset ℕ) + {2}) ∧
      c = v ::ₘ ((Lc_f : Multiset ℕ) + {2 * m + 1}) ∧
      (Lb_f : Multiset ℕ) = (Lb_p : Multiset ℕ) + Multiset.replicate (m - 1) 2 ∧
      (Lc_f : Multiset ℕ) = (Lc_p : Multiset ℕ)) := by
    rcases hres with ⟨h1, h2, h3, h4, h5, _, _, _⟩ | ⟨h1, h2, h3, h4, h5, _, _, _⟩
    · exact Or.inl ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inr ⟨h1, h2, h3, h4, h5⟩
  -- Run `P_clean/Q_clean` at `(fa, fb)` whenever `2*m + 3 ≤ fb + s` and `m + 2 ≤ fb`!
  have htry_face : ∀ (fa fb : ℕ), 4 ≤ fa → 4 ≤ fb → d = fa + fb + 2 + s → b.card + c.card = fa + fb + 1 →
      2 * m + 3 ≤ fb + s → m + 2 ≤ fb → 2 * m + 7 ≤ 2 * fb + w → 2 * m + 8 ≤ 2 * fb + v →
      (∃ x y z : Perm (Fin d),
        fullCycleType x = fa ::ₘ fb ::ₘ 2 ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z) ∨
      (w = 3 ∧ v = 5 ∧ fa = 4 ∧ 2 ∈ Lc_p) ∨
      (w = 3 ∧ v = 5 ∧ fa % 5 = 3 ∧ (∀ x ∈ Lb_p, x = 2) ∧ (∀ y ∈ Lc_p, y = 3) ∧ m = 1) ∨
      (w = 3 ∧ v = 5 ∧ fa % 5 = 1 ∧ (∀ x ∈ Lb_p, x = 3) ∧ (∀ y ∈ Lc_p, y = 2) ∧ m = 1) ∨
      (w = 4 ∧ v = 5 ∧ fa % 3 = 1 ∧ (∀ x ∈ Lb_p, x = 4) ∧ (∀ y ∈ Lc_p, y = 2) ∧
        ((isB = true ∧ m = 1) ∨ (isB = false ∧ m = 2 ∧ 5 ≤ s))) ∨
      (w = 3 ∧ v = 5 ∧ (fb = 4 ∨ (fb = 5 ∧ 6 ≤ fa)) ∧ 2 ∉ Lc_p) := by
    intro fa fb hfa hfb hd_f hcard_f h2m_fbs hm_fb h2m_w h2m_v
    have hnb_c : Lb_p.length + Lc_p.length = fa + fb - 4 - m := by
      rcases hres_core with ⟨_, hb1, hc1, hLbp, hLcp⟩ | ⟨_, hb1, hc1, hLbp, hLcp⟩ <;>
      · have c1 := congrArg Multiset.card hb1; have c2 := congrArg Multiset.card hc1
        have c3 := congrArg Multiset.card hLbp; have c4 := congrArg Multiset.card hLcp
        simp at c1 c2 c3 c4; clear * - c1 c2 c3 c4 hcard_f hm1; omega
    have hsums_f : (Lb_p.sum + w + 2 * m + 3 = d ∧ Lc_p.sum + v + 2 * m = d) ∨
        (Lb_p.sum + w + 2 * m + 2 = d ∧ Lc_p.sum + v + 2 * m + 1 = d) := by
      rcases hres_core with ⟨_, hb1, hc1, hLbp, hLcp⟩ | ⟨_, hb1, hc1, hLbp, hLcp⟩
      · left
        have s1 := congrArg Multiset.sum hb1; have s2 := congrArg Multiset.sum hc1
        have s3 := congrArg Multiset.sum hLbp; have s4 := congrArg Multiset.sum hLcp
        simp [hb_sum, hc_sum] at s1 s2 s3 s4; exact ⟨by omega, by omega⟩
      · right
        have s1 := congrArg Multiset.sum hb1; have s2 := congrArg Multiset.sum hc1
        have s3 := congrArg Multiset.sum hLbp; have s4 := congrArg Multiset.sum hLcp
        simp [hb_sum, hc_sum] at s1 s2 s3 s4; exact ⟨by omega, by omega⟩
    set K := fa - 2
    set lo := K - Lc_p.length
    obtain ⟨hi, hhi_eq⟩ : ∃ n, n = min Lb_p.length K := ⟨_, rfl⟩
    have hlo_hi : lo ≤ hi := by clear * - hhi_eq hnb_c hm_fb hfa; omega
    let P : ℕ → Prop := fun k =>
      minSum Lb_p k ≤ fa + s - 2 ∧ fa + 3 ≤ maxSum Lc_p (K - k) + v ∧ minSum Lb_p k + 4 ≤ maxSum Lc_p (K - k) + v
    let Q : ℕ → Prop := fun k =>
      fa + 2 ≤ maxSum Lb_p k + w ∧ minSum Lc_p (K - k) ≤ fa + s - 1 ∧ minSum Lc_p (K - k) + 1 ≤ maxSum Lb_p k + w
    have hPlo : P lo := by
      by_cases hKnc : K ≤ Lc_p.length
      · have hlo0 : lo = 0 := by omega
        have hmin0 : minSum Lb_p 0 = 0 := rfl
        have hmaxK := maxSum_ge_2k (fun y hy => (hLcp_b y hy).1) (k := K) hKnc
        dsimp only [P]; rw [hlo0, hmin0, Nat.sub_zero]
        exact ⟨by clear * - hfa hs2; omega, by clear * - hmaxK hfa hv5; omega, by clear * - hmaxK hfa hv5; omega⟩
      · have hkc_eq : K - lo = Lc_p.length := by omega
        have hmax_all : maxSum Lc_p (K - lo) = Lc_p.sum := by rw [hkc_eq]; simp [maxSum]
        have hcompl := minSum_add_maxSum_compl Lb_p (k := lo) (by clear * - hlo_hi hhi_eq; omega)
        have htail := maxSum_ge_2k (fun x hx => (hLbp_b x hx).1) (k := Lb_p.length - lo) (by omega)
        dsimp only [P]; rw [hmax_all]
        rcases hsums_f with ⟨hsb, hsc⟩ | ⟨hsb, hsc⟩ <;>
        exact ⟨by clear * - hcompl htail hsb hnb_c hd_f hfa hfb hw3 hm1 hKnc; omega,
               by clear * - hsc hd_f h2m_fbs; omega,
               by clear * - hcompl htail hsb hsc hnb_c hd_f h2m_w hm1 hKnc; omega⟩
    have hQhi : Q hi := by
      by_cases hKnb : K ≤ Lb_p.length
      · have hhi : hi = K := by omega
        have hmin0 : minSum Lc_p (K - K) = 0 := by simp [minSum]
        have hmaxK := maxSum_ge_2k (fun x hx => (hLbp_b x hx).1) (k := K) hKnb
        dsimp only [Q]; rw [hhi, hmin0]
        exact ⟨by clear * - hmaxK hfa hw3; omega, by omega, by clear * - hmaxK hfa hw3; omega⟩
      · have hhi : hi = Lb_p.length := by omega
        have hmax_all : maxSum Lb_p Lb_p.length = Lb_p.sum := by simp [maxSum]
        have hcompl := minSum_add_maxSum_compl Lc_p (k := K - Lb_p.length) (by clear * - hnb_c hm_fb hfa hKnb; omega)
        have htail := maxSum_ge_2k (fun y hy => (hLcp_b y hy).1) (k := Lc_p.length - (K - Lb_p.length)) (by omega)
        dsimp only [Q]; rw [hhi, hmax_all]
        rcases hsums_f with ⟨hsb, hsc⟩ | ⟨hsb, hsc⟩ <;>
        exact ⟨by clear * - hsb hd_f h2m_fbs; omega,
               by clear * - hcompl htail hsc hnb_c hd_f hfa hfb hv5 hm1 hKnb; omega,
               by clear * - hcompl htail hsb hsc hnb_c hd_f h2m_v hm1 hKnb; omega⟩
    rcases discrete_helly_or_cross hlo_hi hPlo hQhi with ⟨k, hk1, hk2, hPk, hQk⟩ | ⟨k, hk1, hk2, hPk, hnQk, hnP1⟩
    · left
      exact realizable_vge5_p_hit_close hd_f hfa hfb hs2 hw3 hv5 hm1 hcard_f hb_sum hc_sum
        (fun x hx => (hLb_fb x hx).1) (fun y hy => (hLc_fb y hy).1) hLbp_sort hLcp_sort hLbp_b hLcp_b
        hres_core (kb := k) (kc := K - k) (by clear * - hk2 hhi_eq; omega)
        (by clear * - hk2 hhi_eq; omega) (by clear * - hk1; omega)
        hPk.1 hPk.2.1 hPk.2.2 hQk.1 hQk.2.1 hQk.2.2
    · exact realizable_vge5_sge2_cross hd_f hfa hfb hs2 hw3 hv5 hm1 hb_ge hc_ge hcard_f hb_sum hc_sum
        (fun x hx => (hLb_fb x hx).1) (fun y hy => (hLc_fb y hy).1) hLbp_sort hLcp_sort hLbp_b hLcp_b
        hres hpref_m1 hpref_m2 hk1 (by clear * - hk2 hhi_eq; omega) (by clear * - hk2 hhi_eq; omega)
        hPk hnQk hnP1
  -- Apply `htry_face` to `fa = q, fb = t` FIRST (where all `2*m` bounds hold unconditionally)!
  have h2m_t : 2 * m + 3 ≤ t + s ∧ m + 2 ≤ t ∧ 2 * m + 7 ≤ 2 * t + w ∧ 2 * m + 8 ≤ 2 * t + v := by
    rcases hres with ⟨_, _, _, _, _, _, h2ms, _⟩ | ⟨_, _, _, _, _, _, h2ms, _⟩ <;>
    exact ⟨by clear * - h2ms ht_ge_s3 hs2; omega,
           by clear * - h2ms ht_ge_s3 hm1; omega,
           by clear * - h2ms ht_ge_s3 hw3 hm1; omega,
           by clear * - h2ms ht_ge_s3 hv5 hm1; omega⟩
  rcases htry_face q t hq4 (by omega) (by omega) (by omega) h2m_t.1 h2m_t.2.1 h2m_t.2.2.1 h2m_t.2.2.2 with
    hsol | hobs_q
  · rcases hsol with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩
  -- Every `hobs_q` yields the `2*m` bounds needed at `fa = t, fb = q`.
  have hm_eq1_or_s3 : 2 * m + 3 ≤ q + s ∧ m + 2 ≤ q ∧ 2 * m + 7 ≤ 2 * q + w ∧ 2 * m + 8 ≤ 2 * q + v := by
    rcases hobs_q with ⟨hw3', hv5', hq4', h2c⟩ | ⟨hw3', hv5', _, _, _, hm1'⟩ | ⟨hw3', hv5', _, _, _, hm1'⟩ |
        ⟨hw4', hv5', _, _, _, hcase4⟩ | ⟨_, _, ht4', _⟩
    · have hm_le2 : m ≤ 2 := by
        rcases hres with ⟨_, _, _, _, _, hmw, _, _⟩ | ⟨_, _, _, _, _, hmv, _, _⟩ <;> omega
      by_cases hm1' : m = 1
      · clear * - hm1' hq4 hs2 hw3 hv5; omega
      · have hm2 : m = 2 := by omega
        -- For `m = 2, w = 3, v = 5`, `s = 2` would give `eb_p + ec_p = 1`, contradicting `hm2_no3`.
        have hs3 : 3 ≤ s := by
          by_contra hlt; have hs2' : s = 2 := by omega
          have h2b_s := list_length_mul_le_sum (a := 2) (fun x hx => (hLbp_b x hx).1)
          have h2c_s := list_length_mul_le_sum (a := 2) (fun y hy => (hLcp_b y hy).1)
          rcases hres with ⟨rfl, _, _, _, _, hmw, _, _⟩ | ⟨rfl, hb1, hc1, hLbp, hLcp, _, _, _⟩
          · omega
          · have s1 := congrArg Multiset.sum hb1; have s2 := congrArg Multiset.sum hc1
            have s3 := congrArg Multiset.sum hLbp; have s4 := congrArg Multiset.sum hLcp
            have c1 := congrArg Multiset.card hb1; have c2 := congrArg Multiset.card hc1
            have c3 := congrArg Multiset.card hLbp; have c4 := congrArg Multiset.card hLcp
            simp [hb_sum, hc_sum] at s1 s2 s3 s4 c1 c2 c3 c4
            have h1 : (Lb_p.sum - 2 * Lb_p.length) + (Lc_p.sum - 2 * Lc_p.length) = 1 := by
              clear * - s1 s2 s3 s4 c1 c2 c3 c4 h2b_s h2c_s hcard hd hw3' hv5' hm2 hs2'; omega
            by_cases heb1 : Lb_p.sum - 2 * Lb_p.length = 1
            · exfalso
              have h3b_p : 3 ∈ Lb_p :=
                list_exists_three_of_excess_one (fun x hx => (hLbp_b x hx).1) (by clear * - heb1 h2b_s; omega)
              have h3b : 3 ∈ Lb := by
                have h1 : (Lb : Multiset ℕ) = (Lb_f : Multiset ℕ) + {2} := by
                  rcases hpick with ⟨habs, _, _, _, _, _⟩ | ⟨_, hmb, _, _, _, _, _, _⟩
                  · simp at habs
                  · exact hmb
                exact Multiset.mem_coe.mp (by rw [h1, hLbp]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr h3b_p)))))
              have h2c_orig : 2 ∈ Lc := by
                have h1 : (Lc : Multiset ℕ) = (Lc_f : Multiset ℕ) + {2 * m + 1} := by
                  rcases hpick with ⟨habs, _, _, _, _, _⟩ | ⟨_, _, hmc, _, _, _, _, _⟩
                  · simp at habs
                  · exact hmc
                exact Multiset.mem_coe.mp (by rw [h1, hLcp]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr h2c)))
              exact (hm2_no3 (by omega)).1 ⟨h3b, h2c_orig⟩
            · have hec1 : Lc_p.sum - 2 * Lc_p.length = 1 := by omega
              exfalso
              have h3c_p : 3 ∈ Lc_p :=
                list_exists_three_of_excess_one (fun y hy => (hLcp_b y hy).1) (by clear * - hec1 h2c_s; omega)
              have h2b : 2 ∈ Lb := by
                have h1 : (Lb : Multiset ℕ) = (Lb_f : Multiset ℕ) + {2} := by
                  rcases hpick with ⟨habs, _, _, _, _, _⟩ | ⟨_, hmb, _, _, _, _, _, _⟩
                  · simp at habs
                  · exact hmb
                exact Multiset.mem_coe.mp (by rw [h1]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self 2)))
              have h3c : 3 ∈ Lc := by
                have h1 : (Lc : Multiset ℕ) = (Lc_f : Multiset ℕ) + {2 * m + 1} := by
                  rcases hpick with ⟨habs, _, _, _, _, _⟩ | ⟨_, _, hmc, _, _, _, _, _⟩
                  · simp at habs
                  · exact hmc
                exact Multiset.mem_coe.mp (by rw [h1, hLcp]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr h3c_p)))
              exact (hm2_no3 (by omega)).2 ⟨h2b, h3c⟩
        clear * - hm2 hs3 hq4 hw3' hv5'; omega
    · clear * - hm1' hq4 hs2 hw3' hv5'; omega
    · clear * - hm1' hq4 hs2 hw3' hv5'; omega
    · rcases hcase4 with ⟨_, hm1'⟩ | ⟨_, hm2', hs5'⟩
      · clear * - hm1' hq4 hs2 hw4' hv5'; omega
      · clear * - hm2' hs5' hq4 hw4' hv5'; omega
    · exfalso; clear * - ht4' ht_ge_s3 hs2 hqt; omega
  rcases htry_face t q (by omega) hq4 hd hcard hm_eq1_or_s3.1 hm_eq1_or_s3.2.1 hm_eq1_or_s3.2.2.1 hm_eq1_or_s3.2.2.2 with
    hsol | hobs_t
  · exact hsol
  -- Both `q` and `t` hit obstructions — kill every pair by mod-5, mod-3, `t ≥ 5`, or `2 ∈ Lc_p` vs `2 ∉ Lc_p`!
  exfalso
  have ht5 : 5 ≤ t := by clear * - ht_ge_s3 hs2; omega
  rcases hobs_t with ⟨_, _, ht4, _⟩ | ⟨hw3', hv5', ht5_3, hLb2, hLc3, hm1'⟩ |
      ⟨hw3', hv5', ht5_1, hLb3, hLc2, hm1'⟩ | ⟨hw4', hv5', ht3_1, hLb4, hLc2, hcase4⟩ | ⟨hw3', hv5', hq45, h2nc⟩
  · omega
  · -- `t % 5 = 3`, `Lb_p` all-2, `Lc_p` all-3, `m = 1`: check `t + q % 5 = 3` and `q % 5 = 3`!
    have hq5_3 : q % 5 = 3 := by
      rcases hobs_q with ⟨_, _, _, h2c⟩ | ⟨_, _, hq, _, _, _⟩ | ⟨_, _, _, hLb3, _, _⟩ | ⟨hw4', _, _, _, _, _⟩ | ⟨_, _, ht4, _⟩
      · have := hLc3 2 h2c; omega
      · exact hq
      · have hne : Lb_p ≠ [] := by
          intro h0; rcases hres_core with ⟨_, hb1, _, hLbp, _⟩ | ⟨_, hb1, _, hLbp, _⟩ <;>
          · have hc1 := congrArg Multiset.card hb1; have hc2 := congrArg Multiset.card hLbp
            simp [h0, hm1'] at hc1 hc2; rw [hc2] at hc1; simp at hc1; clear * - hb_ge hs2 hc1; omega
        rcases List.exists_mem_of_ne_nil Lb_p hne with ⟨x, hx⟩
        have := hLb2 x hx; have := hLb3 x hx; omega
      · omega
      · omega
    have hLb_s : Lb_p.sum = 2 * Lb_p.length := by
      have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun x hx => hLb2 x (Multiset.mem_coe.mp hx)))
      simp at this; omega
    have hLc_s : Lc_p.sum = 3 * Lc_p.length := by
      have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun y hy => hLc3 y (Multiset.mem_coe.mp hy)))
      simp at this; omega
    rcases hres_core with ⟨_, hb1, hc1, hLbp, hLcp⟩ | ⟨_, hb1, hc1, hLbp, hLcp⟩ <;>
    · have s1 := congrArg Multiset.sum hb1; have s2 := congrArg Multiset.sum hc1
      have s3 := congrArg Multiset.sum hLbp; have s4 := congrArg Multiset.sum hLcp
      have c1 := congrArg Multiset.card hb1; have c2 := congrArg Multiset.card hc1
      have c3 := congrArg Multiset.card hLbp; have c4 := congrArg Multiset.card hLcp
      simp [hb_sum, hc_sum, hm1'] at s1 s2 s3 s4 c1 c2 c3 c4
      clear * - s1 s2 s3 s4 c1 c2 c3 c4 hLb_s hLc_s hcard hd hw3' hv5' ht5_3 hq5_3; omega
  · -- `t % 5 = 1`, `Lb_p` all-3, `Lc_p` all-2, `m = 1`: `t + q ≡ 3 (mod 5)` (`isB = false` ruled out by `hno3b2c`!)
    have hLb_s : Lb_p.sum = 3 * Lb_p.length := by
      have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun x hx => hLb3 x (Multiset.mem_coe.mp hx)))
      simp at this; omega
    have hLc_s : Lc_p.sum = 2 * Lc_p.length := by
      have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun y hy => hLc2 y (Multiset.mem_coe.mp hy)))
      simp at this; omega
    have hne_b : Lb_p ≠ [] := by
      intro h0; rcases hres_core with ⟨_, hb1, _, hLbp, _⟩ | ⟨_, hb1, _, hLbp, _⟩ <;>
      · have hc1 := congrArg Multiset.card hb1; have hc2 := congrArg Multiset.card hLbp
        simp [h0, hm1'] at hc1 hc2; rw [hc2] at hc1; simp at hc1; clear * - hb_ge hs2 hc1; omega
    have hne_c : Lc_p ≠ [] := by
      intro h0; rcases hres_core with ⟨_, _, hc1, _, hLcp⟩ | ⟨_, _, hc1, _, hLcp⟩ <;>
      · have hc1' := congrArg Multiset.card hc1; have hc2' := congrArg Multiset.card hLcp
        simp [h0, hm1'] at hc1' hc2'; rw [hc2'] at hc1'; simp at hc1'; clear * - hc_ge hs2 hc1'; omega
    have hq5_1 : q % 5 = 1 ∨ q = 4 := by
      rcases hobs_q with ⟨_, _, hq4', _⟩ | ⟨_, _, _, hLb2, _, _⟩ | ⟨_, _, hq, _, _, _⟩ | ⟨hw4', _, _, _, _, _⟩ | ⟨_, _, ht4, _⟩
      · exact Or.inr hq4'
      · rcases List.exists_mem_of_ne_nil Lb_p hne_b with ⟨x, hx⟩
        have := hLb2 x hx; have := hLb3 x hx; omega
      · exact Or.inl hq
      · omega
      · omega
    rcases hres_core with ⟨_, hb1, hc1, hLbp, hLcp⟩ | ⟨hisBf, _, _, hLbp, hLcp⟩
    · have s1 := congrArg Multiset.sum hb1; have s2 := congrArg Multiset.sum hc1
      have s3 := congrArg Multiset.sum hLbp; have s4 := congrArg Multiset.sum hLcp
      have c1 := congrArg Multiset.card hb1; have c2 := congrArg Multiset.card hc1
      have c3 := congrArg Multiset.card hLbp; have c4 := congrArg Multiset.card hLcp
      simp [hb_sum, hc_sum, hm1'] at s1 s2 s3 s4 c1 c2 c3 c4
      clear * - s1 s2 s3 s4 c1 c2 c3 c4 hLb_s hLc_s hcard hd hw3' hv5' ht5_1 hq5_1; omega
    · rcases List.exists_mem_of_ne_nil Lb_p hne_b with ⟨x, hx⟩
      rcases List.exists_mem_of_ne_nil Lc_p hne_c with ⟨y, hy⟩
      have h3b_p : 3 ∈ Lb_p := hLb3 x hx ▸ hx
      have h2c_p : 2 ∈ Lc_p := hLc2 y hy ▸ hy
      rcases hpick with ⟨habs, _, _, _, _, _⟩ | ⟨_, hmb, hmc, _, _, _, _, _⟩
      · rw [hisBf] at habs; simp at habs
      · have h3b : 3 ∈ Lb := Multiset.mem_coe.mp (by rw [hmb, hLbp]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr h3b_p)))))
        have h2c : 2 ∈ Lc := Multiset.mem_coe.mp (by rw [hmc, hLcp]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr h2c_p)))
        exact hno3b2c hisBf ⟨h3b, h2c⟩
  · -- `w = 4, v = 5, t % 3 = 1, Lb_p all-4, Lc_p all-2`: both `(isB = true, m = 1)` (`t + q % 3 = 1`) and `(isB = false, m = 2)` (`t + q % 3 = 0`) contradict `q % 3 = 1`!
    have hq3_1 : q % 3 = 1 := by
      rcases hobs_q with ⟨hw3', _, _, _⟩ | ⟨hw3', _, _, _, _, _⟩ | ⟨hw3', _, _, _, _, _⟩ | ⟨_, _, hq, _, _, _⟩ | ⟨hw3', _, _, _⟩
      · omega
      · omega
      · omega
      · exact hq
      · omega
    have hLb_s : Lb_p.sum = 4 * Lb_p.length := by
      have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun x hx => hLb4 x (Multiset.mem_coe.mp hx)))
      simp at this; omega
    have hLc_s : Lc_p.sum = 2 * Lc_p.length := by
      have := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr (fun y hy => hLc2 y (Multiset.mem_coe.mp hy)))
      simp at this; omega
    rcases hcase4 with ⟨hisBt, hm1'⟩ | ⟨hisBf, hm2', _⟩
    · rcases hres_core with ⟨_, hb1, hc1, hLbp, hLcp⟩ | ⟨habs, _, _, _, _⟩
      · have s1 := congrArg Multiset.sum hb1; have s2 := congrArg Multiset.sum hc1
        have s3 := congrArg Multiset.sum hLbp; have s4 := congrArg Multiset.sum hLcp
        have c1 := congrArg Multiset.card hb1; have c2 := congrArg Multiset.card hc1
        have c3 := congrArg Multiset.card hLbp; have c4 := congrArg Multiset.card hLcp
        simp [hb_sum, hc_sum, hm1'] at s1 s2 s3 s4 c1 c2 c3 c4
        clear * - s1 s2 s3 s4 c1 c2 c3 c4 hLb_s hLc_s hcard hd hw4' hv5' ht3_1 hq3_1; omega
      · rw [hisBt] at habs; simp at habs
    · rcases hres_core with ⟨habs, _, _, _, _⟩ | ⟨_, hb1, hc1, hLbp, hLcp⟩
      · rw [hisBf] at habs; simp at habs
      · have s1 := congrArg Multiset.sum hb1; have s2 := congrArg Multiset.sum hc1
        have s3 := congrArg Multiset.sum hLbp; have s4 := congrArg Multiset.sum hLcp
        have c1 := congrArg Multiset.card hb1; have c2 := congrArg Multiset.card hc1
        have c3 := congrArg Multiset.card hLbp; have c4 := congrArg Multiset.card hLcp
        simp [hb_sum, hc_sum, hm2'] at s1 s2 s3 s4 c1 c2 c3 c4
        clear * - s1 s2 s3 s4 c1 c2 c3 c4 hLb_s hLc_s hcard hd hw4' hv5' ht3_1 hq3_1; omega
  · -- `hobs_t` = `2 ∉ Lc_p` (with `w = 3, v = 5, q = 4 ∨ (q = 5 ∧ 6 ≤ t)`): contradicts `hobs_q`!
    rcases hobs_q with ⟨_, _, _, h2c⟩ | ⟨_, _, hq5_3, _, _, _⟩ | ⟨_, _, _, _, hLc2, hm1'⟩ | ⟨hw4', _, _, _, _, _⟩ | ⟨_, _, ht45, _⟩
    · exact h2nc h2c
    · clear * - hq45 hq5_3; omega
    · have hne : Lc_p ≠ [] := by
        intro h0; rcases hres_core with ⟨_, _, hc1, _, hLcp⟩ | ⟨_, _, hc1, _, hLcp⟩ <;>
        · have hc1' := congrArg Multiset.card hc1; have hc2' := congrArg Multiset.card hLcp
          simp [h0, hm1'] at hc1' hc2'; rw [hc2'] at hc1'; simp at hc1'; clear * - hc_ge hs2 hc1'; omega
      rcases List.exists_mem_of_ne_nil Lc_p hne with ⟨y, hy⟩
      exact h2nc (hLc2 y hy ▸ hy)
    · clear * - hw3' hw4'; omega
    · clear * - ht45 ht5 hqt; omega

private theorem solution_impl : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro d _ a b c ha hb hc ha4 hab hac hsum_c _ _ hr3 _ _ ha2 h3na ⟨_, h1nc⟩ hbig hb1
    ⟨w, hw_in, v, hv_in, hv5, hb_max, hc_max, hodd_m⟩ _ _ _ _
  rcases a_split_p2_ge4 ha ha4 hr3 ha2 h3na with ⟨q, t, s, hq4, hqt, hs1, ha_eq, hd_eq, ha_card⟩
  have hb_ge : s + 3 ≤ b.card := by omega
  have hc_ge : s + 3 ≤ c.card := by omega
  have hcard : b.card + c.card = t + q + 1 := by omega
  have hd : d = t + q + 2 + s := by omega
  rcases hbig with ⟨w0, hw0_in, _, _, hw0_3, _, _⟩
  have hw3 : 3 ≤ w := le_trans hw0_3 (hb_max w0 hw0_in)
  set b_rest := ((b.erase w).erase 1).erase 1
  have hb_rest_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ b_rest := by
    have h1 : b = w ::ₘ b.erase w := (Multiset.cons_erase hw_in).symm
    have h1_cnt1 : (b.erase w).count 1 = 2 := by
      have := congrArg (Multiset.count 1) h1
      rw [Multiset.count_cons_of_ne (by omega)] at this; omega
    have h1_in1 : (1 : ℕ) ∈ b.erase w := Multiset.count_pos.mp (by omega)
    have h2 : b.erase w = 1 ::ₘ (b.erase w).erase 1 := (Multiset.cons_erase h1_in1).symm
    have h1_cnt2 : ((b.erase w).erase 1).count 1 = 1 := by
      have := congrArg (Multiset.count 1) h2
      rw [Multiset.count_cons_self] at this; omega
    have h1_in2 : (1 : ℕ) ∈ (b.erase w).erase 1 := Multiset.count_pos.mp (by omega)
    have h3 : (b.erase w).erase 1 = 1 ::ₘ b_rest := (Multiset.cons_erase h1_in2).symm
    rw [h1, h2, h3]
  have hb_rest_no1 : 1 ∉ b_rest := by
    intro h1
    have := congrArg (Multiset.count 1) hb_rest_eq
    rw [Multiset.count_cons_of_ne (by omega), Multiset.count_cons_self, Multiset.count_cons_self] at this
    have hpos : 0 < b_rest.count 1 := Multiset.count_pos.mpr h1
    omega
  obtain ⟨Lb, hLb_eq⟩ : ∃ L : List ℕ, (L : Multiset ℕ) = b_rest := Quot.exists_rep b_rest
  obtain ⟨Lc, hLc_eq⟩ : ∃ L : List ℕ, (L : Multiset ℕ) = c.erase v := Quot.exists_rep (c.erase v)
  have hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ) := by rw [hb_rest_eq, hLb_eq]
  have hc_eq : c = v ::ₘ (Lc : Multiset ℕ) := by rw [hLc_eq, Multiset.cons_erase hv_in]
  have hLb_b : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ w := fun x hx => by
    have hxm : x ∈ b_rest := hLb_eq ▸ Multiset.mem_coe.mpr hx
    have hxb : x ∈ b := by rw [hb_rest_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hxm))
    have hpos : 0 < x := hb.1 x hxb
    have hne1 : x ≠ 1 := fun h => hb_rest_no1 (h ▸ hxm)
    exact ⟨by omega, hb_max x hxb⟩
  have hLc_b : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ v := fun y hy => by
    have hyc : y ∈ c := Multiset.mem_of_mem_erase (hLc_eq ▸ Multiset.mem_coe.mpr hy)
    have hpos : 0 < y := hc.1 y hyc
    have hne1 : y ≠ 1 := fun h => h1nc (h ▸ hyc)
    exact ⟨by omega, hc_max y hyc⟩
  have hodd : (∃ x ∈ Lb, Odd x) ∨ (∃ y ∈ Lc, Odd y) := by
    rcases hodd_m with ⟨x, hx, ho⟩ | ⟨y, hy, ho⟩
    · exact Or.inl ⟨x, Multiset.mem_coe.mp (hLb_eq.symm ▸ hx), ho⟩
    · exact Or.inr ⟨y, Multiset.mem_coe.mp (hLc_eq.symm ▸ hy), ho⟩
  rcases realizable_h3_b1eq2_v4_odd_ge5 hq4 hqt hs1 hw3 hv5 hd hb hc hb_ge hc_ge hcard
      hb_eq hc_eq hLb_b hLc_b hodd with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hfx, ha_eq], hfy, hfz, hxyz, htr⟩

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4.solution_impl
