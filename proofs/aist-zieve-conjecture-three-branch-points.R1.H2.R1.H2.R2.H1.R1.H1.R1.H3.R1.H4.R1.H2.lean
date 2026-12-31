import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H4_R1

-- Higher-Genus r(a) = 2 One-Sided Const+1 Divisible m = s = 1 (H3.R1.H4.R1.H2)
-- Credit: @pokemonlover1234
--
-- Proves H3.R1.H4.R1.H2: higher-genus (h >= 2) constellations with a = {p, q, 1} (4 <= q <= p),
-- b = {w^k, 1} with w | p, c not Const+1, and w + v >= 7.
-- Closes r3(c) >= 2 via Mode A + opWB_b (3-option) + closed-form opWB_c; r3(c) = 1, w >= 4
-- via closed-form r2_lift_opWW; and r3(c) = 1, w = 3 via split_r1_to_r2_const + Mode A +
-- B2_1inC + glue_2y_opB + Base13 iterated s0_family_3333 (6,6) block.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H4_R1_H2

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

/-- 2-vertex edge gluing of two `HasR1Edge` constellations into a two-non-digon constellation
    `{p, q, 1^(d1 - p + (d2 - q))}` with merged `y`-cycle `w1 + w2` and merged `z`-cycle `v1 + v2`. -/
private lemma glue_2edge_r1 {d₁ d₂ p q w₁ w₂ v₁ v₂ : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasR1Edge d₁ p (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasR1Edge d₂ q (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate ((d₁ - p) + (d₂ - q)) 1 ∧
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
  have hfx' : fullCycleType x' = p ::ₘ q ::ₘ Multiset.replicate ((d₁ - p) + (d₂ - q)) 1 := by
    rw [permSum_fullCycleType, hfx₁, hfx₂, Multiset.cons_add, Multiset.add_cons, Multiset.replicate_add]
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hmerge := fullCycleType_mul_swap (permSum y₁ y₂) (permSum_not_sameCycle_lr y₁ y₂ u₁ u₂)
    rw [permSum_oL_inl, permSum_oL_inr, hyu₁, hyu₂, permSum_fullCycleType, hfy₁, hfy₂] at hmerge
    have hpair : ({w₁, w₂} : Multiset ℕ) = {w₁} + {w₂} := rfl
    rw [hpair] at hmerge
    exact add_right_cancel (by rw [hmerge]; simp only [← Multiset.singleton_add]; abel)
  have hfz' : fullCycleType z' = (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hmerge := fullCycleType_swap_mul (permSum z₁ z₂) (permSum_not_sameCycle_lr z₁ z₂ u₁ u₂)
    rw [permSum_oL_inl, permSum_oL_inr, hzu₁, hzu₂, permSum_fullCycleType, hfz₁, hfz₂] at hmerge
    have hpair : ({v₁, v₂} : Multiset ℕ) = {v₁} + {v₂} := rfl
    rw [hpair] at hmerge
    exact add_right_cancel (by rw [hmerge]; simp only [← Multiset.singleton_add]; abel)
  exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

private lemma transitive_of_reach0_xy {d : ℕ} [NeZero d] {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1)
    (hreach : ∀ v : Fin d, ∃ ps : List Bool, evalPath x y ps 0 = v) :
    Transitive x y z := by
  rw [transitive_iff_xy hxyz]
  intro i j
  rcases hreach i with ⟨pi, hpi⟩
  rcases hreach j with ⟨pj, hpj⟩
  refine ⟨applyPath x y pj * (applyPath x y pi)⁻¹,
    Subgroup.mul_mem _ (applyPath_mem x y pj) (Subgroup.inv_mem _ (applyPath_mem x y pi)), ?_⟩
  rw [Perm.mul_apply]
  have hi : (applyPath x y pi)⁻¹ i = 0 := by
    rw [← hpi, ← applyPath_eq_evalPath, perm_inv_apply]
  rw [hi, applyPath_eq_evalPath, hpj]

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

private lemma maxGapOk_tail {G : ℕ} {a : ℕ} {L : List ℕ} (h : maxGapOk G (a :: L)) :
    maxGapOk G L := by
  intro i hi
  have := h (i + 1) (by simpa using hi)
  simpa using this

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

private lemma list_sum_ge_len_of_pos {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) : L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons]
    have ha := hpos a (by simp)
    have ht := ih (fun x hx => hpos x (by simp [hx]))
    omega

private lemma minSum_ge_k {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) {k : ℕ} (hk : k ≤ L.length) :
    k ≤ minSum L k := by
  have h := list_sum_ge_len_of_pos (L := L.take k) (fun x hx => hpos x (List.mem_of_mem_take hx))
  rw [List.length_take, Nat.min_eq_left hk] at h; exact h

private lemma maxSum_ge_k {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) {k : ℕ} (hk : k ≤ L.length) :
    k ≤ maxSum L k := by
  have h := list_sum_ge_len_of_pos (L := L.drop (L.length - k))
    (fun x hx => hpos x (List.mem_of_mem_drop hx))
  rw [List.length_drop] at h; rw [maxSum]; omega

private lemma mul_minSum_le {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k ≤ L.length) :
    L.length * minSum L k ≤ k * L.sum := by
  by_cases hk0 : k = 0
  · subst hk0; simp [minSum]
  · by_cases hkl : k = L.length
    · subst hkl; simp [minSum]
    · set A := L.take k
      set B := L.drop k
      have hAlen : A.length = k := by simp [A, List.length_take, Nat.min_eq_left hk]
      have hBlen : B.length = L.length - k := by simp [B, List.length_drop]
      have hAB : A.sum + B.sum = L.sum := by
        rw [← List.sum_append, List.take_append_drop]
      have hle : ∀ a ∈ A, ∀ b ∈ B, a ≤ b := by
        intro a ha b hb
        rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
        rcases List.getElem_of_mem hb with ⟨j, hj, rfl⟩
        have h1 : A[i] = L[i]'(by omega) := List.getElem_take
        have h2 : B[j] = L[k + j]'(by omega) := List.getElem_drop
        rw [h1, h2]
        exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)
      have hmid : L[k - 1]'(by omega) ∈ A ∧ (∀ a ∈ A, a ≤ L[k - 1]'(by omega)) ∧
          (∀ b ∈ B, L[k - 1]'(by omega) ≤ b) := by
        refine ⟨?_, ?_, ?_⟩
        · have : A[k - 1]'(by omega) = L[k - 1]'(by omega) := List.getElem_take
          rw [← this]; exact List.getElem_mem (by omega)
        · intro a ha
          rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
          rw [List.getElem_take]
          exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)
        · intro b hb
          rcases List.getElem_of_mem hb with ⟨j, hj, rfl⟩
          rw [List.getElem_drop]
          exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)
      have hlist_le : ∀ (l : List ℕ) (m : ℕ), (∀ x ∈ l, x ≤ m) → l.sum ≤ l.length * m := by
        intro l m hm; induction l with
        | nil => simp
        | cons x t ih =>
          simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
          have := hm x (by simp); have := ih (fun y hy => hm y (by simp [hy])); omega
      have hlist_ge : ∀ (l : List ℕ) (m : ℕ), (∀ x ∈ l, m ≤ x) → l.length * m ≤ l.sum := by
        intro l m hm; induction l with
        | nil => simp
        | cons x t ih =>
          simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
          have := hm x (by simp); have := ih (fun y hy => hm y (by simp [hy])); omega
      have hA_le := hlist_le A (L[k - 1]'(by omega)) hmid.2.1
      have hB_ge := hlist_ge B (L[k - 1]'(by omega)) hmid.2.2
      rw [hAlen] at hA_le; rw [hBlen] at hB_ge
      have hcross : (L.length - k) * A.sum ≤ k * B.sum := by
        calc (L.length - k) * A.sum
            ≤ (L.length - k) * (k * L[k - 1]'(by omega)) := Nat.mul_le_mul_left _ hA_le
          _ = k * ((L.length - k) * L[k - 1]'(by omega)) := by ring
          _ ≤ k * B.sum := Nat.mul_le_mul_left _ hB_ge
      have hlen : L.length = (L.length - k) + k := by omega
      change L.length * A.sum ≤ k * L.sum
      calc L.length * A.sum
          = (L.length - k + k) * A.sum := by rw [← hlen]
        _ = (L.length - k) * A.sum + k * A.sum := Nat.add_mul _ _ _
        _ ≤ k * B.sum + k * A.sum := Nat.add_le_add_right hcross _
        _ = k * (A.sum + B.sum) := by ring
        _ = k * L.sum := by rw [hAB]

private lemma mul_maxSum_ge {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k ≤ L.length) :
    k * L.sum ≤ L.length * maxSum L k := by
  have h1 := mul_minSum_le hsort (show L.length - k ≤ L.length by omega)
  have h2 := minSum_add_maxSum_compl L (show L.length - k ≤ L.length by omega)
  rw [show L.length - (L.length - k) = k by omega] at h2
  have hlen : L.length = (L.length - k) + k := by omega
  nlinarith only [h1, h2, hlen]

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

/-- Exact `maxSum L k % (w - 1) = k % (w - 1)` for a sorted list supported on `{1, w}`. -/
private lemma maxSum_mod_of_1w {L : List ℕ} {w : ℕ} (hw3 : 3 ≤ w)
    (h1w : ∀ x ∈ L, x = 1 ∨ x = w) {k : ℕ} (hk : k ≤ L.length) :
    maxSum L k % (w - 1) = k % (w - 1) := by
  have hsub : ∀ (M : List ℕ), (∀ x ∈ M, x = 1 ∨ x = w) → M.sum % (w - 1) = M.length % (w - 1) := by
    intro M hM
    induction M with
    | nil => simp
    | cons a t ih =>
      have ha := hM a List.mem_cons_self
      have ht := ih (fun x hx => hM x (List.mem_cons_of_mem a hx))
      simp only [List.sum_cons, List.length_cons]
      rcases ha with ha | ha
      · rw [ha, Nat.add_mod, ht, ← Nat.add_mod, Nat.add_comm 1]
      · have hw' : (w + t.sum) % (w - 1) = (1 + t.sum) % (w - 1) := by
          have h1 : w + t.sum = (w - 1) + (1 + t.sum) := by omega
          rw [h1, Nat.add_mod_left]
        rw [ha, hw', Nat.add_mod, ht, ← Nat.add_mod, Nat.add_comm 1]
  rw [maxSum]
  have hdrop : ∀ x ∈ L.drop (L.length - k), x = 1 ∨ x = w :=
    fun x hx => h1w x (List.mem_of_mem_drop hx)
  rw [hsub (L.drop (L.length - k)) hdrop, List.length_drop, Nat.sub_sub_self hk]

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

private lemma add_mod_ne_self {a d m : ℕ} (hd1 : 1 ≤ d) (hdm : d < m) :
    (a + d) % m ≠ a % m := by
  intro heq
  rw [Nat.add_mod] at heq
  have hdm' : d % m = d := Nat.mod_eq_of_lt hdm
  rw [hdm'] at heq
  have ha : a % m < m := Nat.mod_lt a (by omega)
  by_cases hlt : a % m + d < m
  · rw [Nat.mod_eq_of_lt hlt] at heq; omega
  · have hsub : a % m + d = (a % m + d - m) + m := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at heq; omega

/-- A transitive two-non-digon constellation (`x = {p, q, 1^(d - p - q)}`) with a white `w`-cycle
    touching the `p`-face and a black `v`-cycle touching the `q`-face (distinct `x`-cycles). -/
private def HasR2Cross (d p q : ℕ) (b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g₁ g₂ e₁ e₂ : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL x g₁ = p ∧ oL x g₂ = q ∧ ¬ x.SameCycle g₁ g₂ ∧
    oL y e₁ = w ∧ x.SameCycle g₁ (y e₁) ∧
    oL z e₂ = v ∧ x.SameCycle g₂ (y e₂)

private lemma hasR2Cross_cast {d d' p p' q q' : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (hd : d = d') (hp : p = p') (hq : q = q')
    (hr : HasR2Cross d p q b c w v) : HasR2Cross d' p' q' b c w v := by
  subst hd; subst hp; subst hq; exact hr

private lemma hasR2Cross_to_realizable {d p q : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (hr : HasR2Cross d p q b c w v) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases hr with ⟨x, y, z, _, _, _, _, hxyz, htr, hfx, hfy, hfz, _⟩
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

/-- 2-vertex edge gluing of two `HasR1Edge` constellations returning a `HasR2Cross` witness on
    the merged `(w₁ + w₂, v₁ + v₂)` cycle pair. -/
private lemma glue_2edge_r1_cross {d₁ d₂ p q w₁ w₂ v₁ v₂ : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (hp1 : 1 ≤ p) (hpd : p ≤ d₁) (hq1 : 1 ≤ q) (hqd : q ≤ d₂)
    (ht₁ : HasR1Edge d₁ p (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasR1Edge d₂ q (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    HasR2Cross (d₁ + d₂) p q ((w₁ + w₂) ::ₘ (b₁' + b₂')) ((v₁ + v₂) ::ₘ (c₁' + c₂'))
      (w₁ + w₂) (v₁ + v₂) := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx₁ ▸ Multiset.mem_cons_self p _) with ⟨g₁, hg₁⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx₂ ▸ Multiset.mem_cons_self q _) with ⟨g₂, hg₂⟩
  rcases exists_face_dart_y_gen hxyz₁ htr₁ hp1 hfx₁ hg₁ u₁ with ⟨ea, hea_y, hea_x⟩
  rcases exists_face_dart_z_gen hxyz₂ htr₂ hq1 hfx₂ hg₂ u₂ with ⟨eb, heb_z, heb_x⟩
  let e₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂)
  let τ := swap e₁ e₂
  let x' := permSum x₁ x₂
  let y' := permSum y₁ y₂ * τ
  let z' := τ * permSum z₁ z₂
  have hny : ¬ (permSum y₁ y₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hnz : ¬ (permSum z₁ z₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr z₁ z₂ u₁ u₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  have htr' : Transitive x' y' z' := glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hfx' : fullCycleType x' = p ::ₘ q ::ₘ Multiset.replicate (d₁ + d₂ - p - q) 1 := by
    rw [permSum_fullCycleType, hfx₁, hfx₂, Multiset.cons_add, Multiset.add_cons,
      ← Multiset.replicate_add, show (d₁ - p) + (d₂ - q) = d₁ + d₂ - p - q by clear * - hpd hqd; omega]
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hm := fullCycleType_mul_swap (permSum y₁ y₂) hny
    rw [permSum_oL_inl, permSum_oL_inr, hyu₁, hyu₂, permSum_fullCycleType, hfy₁, hfy₂] at hm
    have hpair : ({w₁, w₂} : Multiset ℕ) = {w₁} + {w₂} := rfl
    rw [hpair] at hm
    exact add_right_cancel (by rw [hm]; simp only [← Multiset.singleton_add]; abel)
  have hfz' : fullCycleType z' = (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hm := fullCycleType_swap_mul (permSum z₁ z₂) hnz
    rw [permSum_oL_inl, permSum_oL_inr, hzu₁, hzu₂, permSum_fullCycleType, hfz₁, hfz₂] at hm
    have hpair : ({v₁, v₂} : Multiset ℕ) = {v₁} + {v₂} := rfl
    rw [hpair] at hm
    exact add_right_cancel (by rw [hm]; simp only [← Multiset.singleton_add]; abel)
  have hoy'_e1 : oL y' e₁ = w₁ + w₂ := by
    rw [oL_mul_swap_left (permSum y₁ y₂) hny, permSum_oL_inl, permSum_oL_inr, hyu₁, hyu₂]
  have hoz'_e1 : oL z' e₁ = v₁ + v₂ := by
    rw [oL_swap_mul_left (permSum z₁ z₂) hnz, permSum_oL_inl, permSum_oL_inr, hzu₁, hzu₂]
  let g₁' : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl g₁)
  let g₂' : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr g₂)
  have hd_w : ∃ d_w : Fin (d₁ + d₂), oL y' d_w = w₁ + w₂ ∧ x'.SameCycle g₁' (y' d_w) := by
    by_cases h1 : ea = u₁
    · subst h1
      refine ⟨e₂, ?_, ?_⟩
      · have hsc := (sameCycle_mul_swap (permSum y₁ y₂) hny e₂).mpr (Or.inr (SameCycle.refl _ e₂))
        rw [← oL_of_sameCycle hsc, hoy'_e1]
      · have hy'e2 : y' e₂ = finSumFinEquiv (Sum.inl (y₁ ea)) := by
          simp only [y', τ, Perm.mul_apply, swap_apply_right, e₁, permSum_inl]
        rw [hy'e2]; exact (permSum_sameCycle_inl x₁ x₂ g₁ (y₁ ea)).mpr hea_x
    · let dw : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl ea)
      have hne1 : dw ≠ e₁ := fun h => h1 (Sum.inl.inj (finSumFinEquiv.injective h))
      have hne2 : dw ≠ e₂ := fun h => by cases finSumFinEquiv.injective h
      refine ⟨dw, ?_, ?_⟩
      · have hsc := (sameCycle_mul_swap (permSum y₁ y₂) hny dw).mpr
          (Or.inl ((permSum_sameCycle_inl y₁ y₂ u₁ ea).mpr hea_y))
        rw [← oL_of_sameCycle hsc, hoy'_e1]
      · have hy'dw : y' dw = finSumFinEquiv (Sum.inl (y₁ ea)) := by
          simp only [y', τ, Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2, dw, permSum_inl]
        rw [hy'dw]; exact (permSum_sameCycle_inl x₁ x₂ g₁ (y₁ ea)).mpr hea_x
  have hd_v : ∃ d_v : Fin (d₁ + d₂), oL z' d_v = v₁ + v₂ ∧ x'.SameCycle g₂' (y' d_v) := by
    by_cases h2 : eb = u₂
    · subst h2
      refine ⟨e₁, hoz'_e1, ?_⟩
      have hy'e1 : y' e₁ = finSumFinEquiv (Sum.inr (y₂ eb)) := by
        simp only [y', τ, Perm.mul_apply, swap_apply_left, e₂, permSum_inr]
      rw [hy'e1]; exact (permSum_sameCycle_inr x₁ x₂ g₂ (y₂ eb)).mpr heb_x
    · let dv : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr eb)
      have hne1 : dv ≠ e₁ := fun h => by cases finSumFinEquiv.injective h
      have hne2 : dv ≠ e₂ := fun h => h2 (Sum.inr.inj (finSumFinEquiv.injective h))
      refine ⟨dv, ?_, ?_⟩
      · have hsc := (sameCycle_swap_mul (permSum z₁ z₂) hnz dv).mpr
          (Or.inr ((permSum_sameCycle_inr z₁ z₂ u₂ eb).mpr heb_z))
        rw [← oL_of_sameCycle hsc, hoz'_e1]
      · have hy'dv : y' dv = finSumFinEquiv (Sum.inr (y₂ eb)) := by
          simp only [y', τ, Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2, dv, permSum_inr]
        rw [hy'dv]; exact (permSum_sameCycle_inr x₁ x₂ g₂ (y₂ eb)).mpr heb_x
  rcases hd_w with ⟨d_w, hdw_oL, hdw_x⟩
  rcases hd_v with ⟨d_v, hdv_oL, hdv_x⟩
  exact ⟨x', y', z', g₁', g₂', d_w, d_v, hxyz', htr', hfx', hfy', hfz',
    by rw [permSum_oL_inl]; exact hg₁, by rw [permSum_oL_inr]; exact hg₂,
    permSum_not_sameCycle_lr x₁ x₂ g₁ g₂, hdw_oL, hdw_x, hdv_oL, hdv_x⟩

/-- Generic `E2_WB` lift (`lift_opW` on `wa ∈ M₁` and `lift_opB` on `vb ∈ M₂`, glued at
    `(w₁, v₁) + (w₂, v₂)` and genus-raised via `raise_genus_merge_yz`), raising
    `(p₀, q₀) → (p₀ + 1, q₀ + 1)`, `(wa, vb) → (wa + 2, vb + 2)`, and `h₁ + h₂ → h₁ + h₂ + 1`. -/
private lemma r2_lift_opWB {d₁ d₂ p₀ q₀ w₁ w₂ v₁ v₂ wa vb : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (hp1 : 1 ≤ p₀) (_hpd : p₀ ≤ d₁) (hq1 : 1 ≤ q₀) (_hqd : q₀ ≤ d₂)
    (ht₁ : HasR1Edge d₁ p₀ (w₁ ::ₘ wa ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasR1Edge d₂ q₀ (w₂ ::ₘ b₂') (v₂ ::ₘ vb ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂ + 2)),
      fullCycleType x = (p₀ + 1) ::ₘ (q₀ + 1) ::ₘ Multiset.replicate ((d₁ - p₀) + (d₂ - q₀)) 1 ∧
      fullCycleType y = (w₁ + w₂) ::ₘ (wa + 2) ::ₘ (b₁' + b₂') ∧
      fullCycleType z = (v₁ + v₂) ::ₘ (vb + 2) ::ₘ (c₁' + c₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx₁ ▸ Multiset.mem_cons_self p₀ _) with ⟨g₁, hg₁⟩
  rcases exists_other_elem_of_fullCycleType y₁ u₁ (by rw [hyu₁, hfy₁]) with ⟨ua, hny_ua, hua⟩
  rcases exists_face_dart_y_gen hxyz₁ htr₁ hp1 hfx₁ hg₁ ua with ⟨ea, hea_y, hea_x⟩
  have hoea_y : oL y₁ ea = wa := (oL_of_sameCycle hea_y).symm.trans hua
  have hoea_x : oL x₁ (y₁ ea) = p₀ := (oL_of_sameCycle hea_x).symm.trans hg₁
  have hny_eau : ¬ y₁.SameCycle ea u₁ := fun h => hny_ua (hea_y.trans h).symm
  rcases lift_opW hxyz₁ htr₁ ea with
    ⟨hxyz₁', htr₁', hfx₁', hfy₁', hfz₁', hy1'_0, hz1'_0, hy1'_sc0, hy1'_other, _, hz1'_succ⟩
  set x₁' := ext0 x₁ * swap (y₁ ea).succ (0 : Fin (d₁ + 1))
  set y₁' := ext0 y₁ * swap ea.succ (0 : Fin (d₁ + 1))
  set z₁' := ext0 z₁
  have hfx₁'_eq : fullCycleType x₁' = (p₀ + 1) ::ₘ Multiset.replicate (d₁ - p₀) 1 := by
    rw [hoea_x, hfx₁] at hfx₁'
    exact add_right_cancel (by rw [hfx₁']; simp only [← Multiset.singleton_add]; abel)
  have hfy₁'_eq : fullCycleType y₁' = w₁ ::ₘ (wa + 1) ::ₘ b₁' := by
    rw [hoea_y, hfy₁] at hfy₁'
    exact add_right_cancel (by rw [hfy₁']; simp only [← Multiset.singleton_add]; abel)
  have hfz₁'_eq : fullCycleType z₁' = 1 ::ₘ v₁ ::ₘ c₁' := by
    rw [hfz₁', hfz₁, multiset_add_singleton]
  have hy1'_u1 : oL y₁' u₁.succ = w₁ := (hy1'_other u₁ hny_eau).1.trans hyu₁
  have hny1'_0u1 : ¬ y₁'.SameCycle 0 u₁.succ := fun h =>
    (hy1'_other u₁ hny_eau).2 (hy1'_sc0.trans h)
  have hz1'_u1 : oL z₁' u₁.succ = v₁ := (hz1'_succ u₁).1.trans hzu₁
  have hnz1'_u10 : ¬ z₁'.SameCycle u₁.succ 0 := ext0_not_sameCycle_zero z₁ u₁
  rcases exists_mem_oL_of_mem_fullCycleType (hfx₂ ▸ Multiset.mem_cons_self q₀ _) with ⟨g₂, hg₂⟩
  rcases exists_other_elem_of_fullCycleType z₂ u₂ (by rw [hzu₂, hfz₂]) with ⟨ub, hnz_ub, hub⟩
  rcases exists_face_dart_z_gen hxyz₂ htr₂ hq1 hfx₂ hg₂ ub with ⟨eb, heb_z, heb_x⟩
  have hoeb_z : oL z₂ eb = vb := (oL_of_sameCycle heb_z).symm.trans hub
  have hoeb_x : oL x₂ (y₂ eb) = q₀ := (oL_of_sameCycle heb_x).symm.trans hg₂
  have hnz_ebu : ¬ z₂.SameCycle eb u₂ := fun h => hnz_ub (heb_z.trans h).symm
  rcases lift_opB hxyz₂ htr₂ eb with
    ⟨hxyz₂', htr₂', hfx₂', hfy₂', hfz₂', hy2'_0, hz2'_0, hz2'_sc0, hz2'_other, _, hy2'_succ⟩
  set x₂' := ext0 x₂ * swap (y₂ eb).succ (0 : Fin (d₂ + 1))
  set y₂' := ext0 y₂
  set z₂' := swap eb.succ (0 : Fin (d₂ + 1)) * ext0 z₂
  have hfx₂'_eq : fullCycleType x₂' = (q₀ + 1) ::ₘ Multiset.replicate (d₂ - q₀) 1 := by
    rw [hoeb_x, hfx₂] at hfx₂'
    exact add_right_cancel (by rw [hfx₂']; simp only [← Multiset.singleton_add]; abel)
  have hfy₂'_eq : fullCycleType y₂' = 1 ::ₘ w₂ ::ₘ b₂' := by
    rw [hfy₂', hfy₂, multiset_add_singleton]
  have hfz₂'_eq : fullCycleType z₂' = v₂ ::ₘ (vb + 1) ::ₘ c₂' := by
    rw [hoeb_z, hfz₂] at hfz₂'
    exact add_right_cancel (by rw [hfz₂']; simp only [← Multiset.singleton_add]; abel)
  have hy2'_u2 : oL y₂' u₂.succ = w₂ := (hy2'_succ u₂).1.trans hyu₂
  have hny2'_u20 : ¬ y₂'.SameCycle u₂.succ 0 := ext0_not_sameCycle_zero y₂ u₂
  have hz2'_u2 : oL z₂' u₂.succ = v₂ := (hz2'_other u₂ hnz_ebu).1.trans hzu₂
  have hnz2'_0u2 : ¬ z₂'.SameCycle 0 u₂.succ := fun h =>
    (hz2'_other u₂ hnz_ebu).2 (hz2'_sc0.trans h)
  let e₁ : Fin ((d₁ + 1) + (d₂ + 1)) := finSumFinEquiv (Sum.inl u₁.succ)
  let e₂ : Fin ((d₁ + 1) + (d₂ + 1)) := finSumFinEquiv (Sum.inr u₂.succ)
  let τ := swap e₁ e₂
  let x₃ := permSum x₁' x₂'
  let y₃ := permSum y₁' y₂' * τ
  let z₃ := τ * permSum z₁' z₂'
  have hxyz₃ : x₃ * y₃ * z₃ = 1 := by
    calc x₃ * y₃ * z₃ = permSum x₁' x₂' * permSum y₁' y₂' * (τ * τ) * permSum z₁' z₂' := by
          simp only [x₃, y₃, z₃, mul_assoc]
      _ = permSum (x₁' * y₁' * z₁') (x₂' * y₂' * z₂') := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁', hxyz₂', permSum_one]
  have htr₃ : Transitive x₃ y₃ z₃ := glue_2edge_transitive hxyz₁' hxyz₂' htr₁' htr₂' u₁.succ u₂.succ
  have hfx₃ : fullCycleType x₃ =
      (p₀ + 1) ::ₘ (q₀ + 1) ::ₘ Multiset.replicate ((d₁ - p₀) + (d₂ - q₀)) 1 := by
    rw [permSum_fullCycleType, hfx₁'_eq, hfx₂'_eq, Multiset.cons_add, Multiset.add_cons, Multiset.replicate_add]
  have hfy₃ : fullCycleType y₃ = (w₁ + w₂) ::ₘ (wa + 1) ::ₘ 1 ::ₘ (b₁' + b₂') := by
    have hm := fullCycleType_mul_swap (permSum y₁' y₂') (permSum_not_sameCycle_lr y₁' y₂' u₁.succ u₂.succ)
    rw [permSum_oL_inl, permSum_oL_inr, hy1'_u1, hy2'_u2, permSum_fullCycleType, hfy₁'_eq, hfy₂'_eq] at hm
    have hpair : ({w₁, w₂} : Multiset ℕ) = {w₁} + {w₂} := rfl
    rw [hpair] at hm
    exact add_right_cancel (by rw [hm]; simp only [← Multiset.singleton_add]; abel)
  have hfz₃ : fullCycleType z₃ = (v₁ + v₂) ::ₘ 1 ::ₘ (vb + 1) ::ₘ (c₁' + c₂') := by
    have hm := fullCycleType_swap_mul (permSum z₁' z₂') (permSum_not_sameCycle_lr z₁' z₂' u₁.succ u₂.succ)
    rw [permSum_oL_inl, permSum_oL_inr, hz1'_u1, hz2'_u2, permSum_fullCycleType, hfz₁'_eq, hfz₂'_eq] at hm
    have hpair : ({v₁, v₂} : Multiset ℕ) = {v₁} + {v₂} := rfl
    rw [hpair] at hm
    exact add_right_cancel (by rw [hm]; simp only [← Multiset.singleton_add]; abel)
  let p_a : Fin ((d₁ + 1) + (d₂ + 1)) := finSumFinEquiv (Sum.inl (0 : Fin (d₁ + 1)))
  let p_b : Fin ((d₁ + 1) + (d₂ + 1)) := finSumFinEquiv (Sum.inr (0 : Fin (d₂ + 1)))
  have hny_e1a : ¬ (permSum y₁' y₂').SameCycle e₁ p_a := fun h =>
    hny1'_0u1 ((permSum_sameCycle_inl y₁' y₂' u₁.succ 0).mp h).symm
  have hny_e2a : ¬ (permSum y₁' y₂').SameCycle e₂ p_a := fun h =>
    permSum_not_sameCycle_lr y₁' y₂' 0 u₂.succ h.symm
  have hny_e1b : ¬ (permSum y₁' y₂').SameCycle e₁ p_b := permSum_not_sameCycle_lr y₁' y₂' u₁.succ 0
  have hny_e2b : ¬ (permSum y₁' y₂').SameCycle e₂ p_b := fun h =>
    hny2'_u20 ((permSum_sameCycle_inr y₁' y₂' u₂.succ 0).mp h)
  have hnz_e1a : ¬ (permSum z₁' z₂').SameCycle e₁ p_a := fun h =>
    hnz1'_u10 ((permSum_sameCycle_inl z₁' z₂' u₁.succ 0).mp h)
  have hnz_e2a : ¬ (permSum z₁' z₂').SameCycle e₂ p_a := fun h =>
    permSum_not_sameCycle_lr z₁' z₂' 0 u₂.succ h.symm
  have hnz_e1b : ¬ (permSum z₁' z₂').SameCycle e₁ p_b := permSum_not_sameCycle_lr z₁' z₂' u₁.succ 0
  have hnz_e2b : ¬ (permSum z₁' z₂').SameCycle e₂ p_b := fun h =>
    hnz2'_0u2 ((permSum_sameCycle_inr z₁' z₂' u₂.succ 0).mp h).symm
  have hny₃ : ¬ y₃.SameCycle p_a p_b := by
    rw [sameCycle_mul_swap_other (permSum y₁' y₂') hny_e1a hny_e2a]
    exact permSum_not_sameCycle_lr y₁' y₂' 0 0
  have hnz₃ : ¬ z₃.SameCycle p_a p_b := by
    rw [sameCycle_swap_mul_other (permSum z₁' z₂') hnz_e1a hnz_e2a]
    exact permSum_not_sameCycle_lr z₁' z₂' 0 0
  have hoy3_a : oL y₃ p_a = wa + 1 := by
    rw [oL_mul_swap_other (permSum y₁' y₂') hny_e1a hny_e2a, permSum_oL_inl, hy1'_0, hoea_y]
  have hoy3_b : oL y₃ p_b = 1 := by
    rw [oL_mul_swap_other (permSum y₁' y₂') hny_e1b hny_e2b, permSum_oL_inr, hy2'_0]
  have hoz3_a : oL z₃ p_a = 1 := by
    rw [oL_swap_mul_other (permSum z₁' z₂') hnz_e1a hnz_e2a, permSum_oL_inl, hz1'_0]
  have hoz3_b : oL z₃ p_b = vb + 1 := by
    rw [oL_swap_mul_other (permSum z₁' z₂') hnz_e1b hnz_e2b, permSum_oL_inr, hz2'_0, hoeb_z]
  rcases raise_genus_merge_yz hxyz₃ htr₃ hny₃ hnz₃ with ⟨hxyz₄, htr₄, hfy₄, hfz₄⟩
  have hfy₄_eq : fullCycleType (y₃ * swap p_a p_b) = (w₁ + w₂) ::ₘ (wa + 2) ::ₘ (b₁' + b₂') := by
    rw [hoy3_a, hoy3_b, hfy₃] at hfy₄
    have hpair : ({wa + 1, 1} : Multiset ℕ) = {wa + 1} + {1} := rfl
    rw [hpair, show wa + 1 + 1 = wa + 2 by omega] at hfy₄
    exact add_right_cancel (by rw [hfy₄]; simp only [← Multiset.singleton_add]; abel)
  have hfz₄_eq : fullCycleType (swap p_a p_b * z₃) = (v₁ + v₂) ::ₘ (vb + 2) ::ₘ (c₁' + c₂') := by
    rw [hoz3_a, hoz3_b, hfz₃] at hfz₄
    have hpair : ({1, vb + 1} : Multiset ℕ) = {1} + {vb + 1} := rfl
    rw [hpair, show 1 + (vb + 1) = vb + 2 by omega] at hfz₄
    exact add_right_cancel (by rw [hfz₄]; simp only [← Multiset.singleton_add]; abel)
  exact realizable_cast (by omega)
    ⟨x₃, y₃ * swap p_a p_b, swap p_a p_b * z₃, hfx₃, hfy₄_eq, hfz₄_eq, hxyz₄, htr₄⟩

/-- Generic `E2_WW` lift (`lift_opW` on `wa ∈ M₁` and `lift_opW` on `wb ∈ M₂`, glued at
    `(w₁, v₁) + (w₂, v₂)` and genus-raised via `raise_genus_merge_yz`), raising
    `(p₀, q₀) → (p₀ + 1, q₀ + 1)`, merging `(wa, wb) → wa + wb + 2` in `y`, adding `2` to `z`,
    and raising `h₁ + h₂ → h₁ + h₂ + 1`. -/
private lemma r2_lift_opWW {d₁ d₂ p₀ q₀ w₁ w₂ v₁ v₂ wa wb : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (hp1 : 1 ≤ p₀) (_hpd : p₀ ≤ d₁) (hq1 : 1 ≤ q₀) (_hqd : q₀ ≤ d₂)
    (ht₁ : HasR1Edge d₁ p₀ (w₁ ::ₘ wa ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasR1Edge d₂ q₀ (w₂ ::ₘ wb ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂ + 2)),
      fullCycleType x = (p₀ + 1) ::ₘ (q₀ + 1) ::ₘ Multiset.replicate ((d₁ - p₀) + (d₂ - q₀)) 1 ∧
      fullCycleType y = (w₁ + w₂) ::ₘ (wa + wb + 2) ::ₘ (b₁' + b₂') ∧
      fullCycleType z = (v₁ + v₂) ::ₘ 2 ::ₘ (c₁' + c₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx₁ ▸ Multiset.mem_cons_self p₀ _) with ⟨g₁, hg₁⟩
  rcases exists_other_elem_of_fullCycleType y₁ u₁ (by rw [hyu₁, hfy₁]) with ⟨ua, hny_ua, hua⟩
  rcases exists_face_dart_y_gen hxyz₁ htr₁ hp1 hfx₁ hg₁ ua with ⟨ea, hea_y, hea_x⟩
  have hoea_y : oL y₁ ea = wa := (oL_of_sameCycle hea_y).symm.trans hua
  have hoea_x : oL x₁ (y₁ ea) = p₀ := (oL_of_sameCycle hea_x).symm.trans hg₁
  have hny_eau : ¬ y₁.SameCycle ea u₁ := fun h => hny_ua (hea_y.trans h).symm
  rcases lift_opW hxyz₁ htr₁ ea with
    ⟨hxyz₁', htr₁', hfx₁', hfy₁', hfz₁', hy1'_0, hz1'_0, hy1'_sc0, hy1'_other, _, hz1'_succ⟩
  set x₁' := ext0 x₁ * swap (y₁ ea).succ (0 : Fin (d₁ + 1))
  set y₁' := ext0 y₁ * swap ea.succ (0 : Fin (d₁ + 1))
  set z₁' := ext0 z₁
  have hfx₁'_eq : fullCycleType x₁' = (p₀ + 1) ::ₘ Multiset.replicate (d₁ - p₀) 1 := by
    rw [hoea_x, hfx₁] at hfx₁'
    exact add_right_cancel (by rw [hfx₁']; simp only [← Multiset.singleton_add]; abel)
  have hfy₁'_eq : fullCycleType y₁' = w₁ ::ₘ (wa + 1) ::ₘ b₁' := by
    rw [hoea_y, hfy₁] at hfy₁'
    exact add_right_cancel (by rw [hfy₁']; simp only [← Multiset.singleton_add]; abel)
  have hfz₁'_eq : fullCycleType z₁' = 1 ::ₘ v₁ ::ₘ c₁' := by rw [hfz₁', hfz₁, multiset_add_singleton]
  have hy1'_u1 : oL y₁' u₁.succ = w₁ := (hy1'_other u₁ hny_eau).1.trans hyu₁
  have hny1'_0u1 : ¬ y₁'.SameCycle 0 u₁.succ := fun h => (hy1'_other u₁ hny_eau).2 (hy1'_sc0.trans h)
  have hz1'_u1 : oL z₁' u₁.succ = v₁ := (hz1'_succ u₁).1.trans hzu₁
  have hnz1'_u10 : ¬ z₁'.SameCycle u₁.succ 0 := ext0_not_sameCycle_zero z₁ u₁
  rcases exists_mem_oL_of_mem_fullCycleType (hfx₂ ▸ Multiset.mem_cons_self q₀ _) with ⟨g₂, hg₂⟩
  rcases exists_other_elem_of_fullCycleType y₂ u₂ (by rw [hyu₂, hfy₂]) with ⟨ub, hny_ub, hub⟩
  rcases exists_face_dart_y_gen hxyz₂ htr₂ hq1 hfx₂ hg₂ ub with ⟨eb, heb_y, heb_x⟩
  have hoeb_y : oL y₂ eb = wb := (oL_of_sameCycle heb_y).symm.trans hub
  have hoeb_x : oL x₂ (y₂ eb) = q₀ := (oL_of_sameCycle heb_x).symm.trans hg₂
  have hny_ebu : ¬ y₂.SameCycle eb u₂ := fun h => hny_ub (heb_y.trans h).symm
  rcases lift_opW hxyz₂ htr₂ eb with
    ⟨hxyz₂', htr₂', hfx₂', hfy₂', hfz₂', hy2'_0, hz2'_0, hy2'_sc0, hy2'_other, _, hz2'_succ⟩
  set x₂' := ext0 x₂ * swap (y₂ eb).succ (0 : Fin (d₂ + 1))
  set y₂' := ext0 y₂ * swap eb.succ (0 : Fin (d₂ + 1))
  set z₂' := ext0 z₂
  have hfx₂'_eq : fullCycleType x₂' = (q₀ + 1) ::ₘ Multiset.replicate (d₂ - q₀) 1 := by
    rw [hoeb_x, hfx₂] at hfx₂'
    exact add_right_cancel (by rw [hfx₂']; simp only [← Multiset.singleton_add]; abel)
  have hfy₂'_eq : fullCycleType y₂' = w₂ ::ₘ (wb + 1) ::ₘ b₂' := by
    rw [hoeb_y, hfy₂] at hfy₂'
    exact add_right_cancel (by rw [hfy₂']; simp only [← Multiset.singleton_add]; abel)
  have hfz₂'_eq : fullCycleType z₂' = 1 ::ₘ v₂ ::ₘ c₂' := by rw [hfz₂', hfz₂, multiset_add_singleton]
  have hy2'_u2 : oL y₂' u₂.succ = w₂ := (hy2'_other u₂ hny_ebu).1.trans hyu₂
  have hny2'_0u2 : ¬ y₂'.SameCycle 0 u₂.succ := fun h => (hy2'_other u₂ hny_ebu).2 (hy2'_sc0.trans h)
  have hz2'_u2 : oL z₂' u₂.succ = v₂ := (hz2'_succ u₂).1.trans hzu₂
  have hnz2'_u20 : ¬ z₂'.SameCycle u₂.succ 0 := ext0_not_sameCycle_zero z₂ u₂
  let e₁ : Fin ((d₁ + 1) + (d₂ + 1)) := finSumFinEquiv (Sum.inl u₁.succ)
  let e₂ : Fin ((d₁ + 1) + (d₂ + 1)) := finSumFinEquiv (Sum.inr u₂.succ)
  let τ := swap e₁ e₂
  let x₃ := permSum x₁' x₂'
  let y₃ := permSum y₁' y₂' * τ
  let z₃ := τ * permSum z₁' z₂'
  have hxyz₃ : x₃ * y₃ * z₃ = 1 := by
    calc x₃ * y₃ * z₃ = permSum x₁' x₂' * permSum y₁' y₂' * (τ * τ) * permSum z₁' z₂' := by
          simp only [x₃, y₃, z₃, mul_assoc]
      _ = permSum (x₁' * y₁' * z₁') (x₂' * y₂' * z₂') := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁', hxyz₂', permSum_one]
  have htr₃ : Transitive x₃ y₃ z₃ := glue_2edge_transitive hxyz₁' hxyz₂' htr₁' htr₂' u₁.succ u₂.succ
  have hfx₃ : fullCycleType x₃ =
      (p₀ + 1) ::ₘ (q₀ + 1) ::ₘ Multiset.replicate ((d₁ - p₀) + (d₂ - q₀)) 1 := by
    rw [permSum_fullCycleType, hfx₁'_eq, hfx₂'_eq, Multiset.cons_add, Multiset.add_cons, Multiset.replicate_add]
  have hfy₃ : fullCycleType y₃ = (w₁ + w₂) ::ₘ (wa + 1) ::ₘ (wb + 1) ::ₘ (b₁' + b₂') := by
    have hm := fullCycleType_mul_swap (permSum y₁' y₂') (permSum_not_sameCycle_lr y₁' y₂' u₁.succ u₂.succ)
    rw [permSum_oL_inl, permSum_oL_inr, hy1'_u1, hy2'_u2, permSum_fullCycleType, hfy₁'_eq, hfy₂'_eq] at hm
    have hpair : ({w₁, w₂} : Multiset ℕ) = {w₁} + {w₂} := rfl
    rw [hpair] at hm
    exact add_right_cancel (by rw [hm]; simp only [← Multiset.singleton_add]; abel)
  have hfz₃ : fullCycleType z₃ = (v₁ + v₂) ::ₘ 1 ::ₘ 1 ::ₘ (c₁' + c₂') := by
    have hm := fullCycleType_swap_mul (permSum z₁' z₂') (permSum_not_sameCycle_lr z₁' z₂' u₁.succ u₂.succ)
    rw [permSum_oL_inl, permSum_oL_inr, hz1'_u1, hz2'_u2, permSum_fullCycleType, hfz₁'_eq, hfz₂'_eq] at hm
    have hpair : ({v₁, v₂} : Multiset ℕ) = {v₁} + {v₂} := rfl
    rw [hpair] at hm
    exact add_right_cancel (by rw [hm]; simp only [← Multiset.singleton_add]; abel)
  let p_a : Fin ((d₁ + 1) + (d₂ + 1)) := finSumFinEquiv (Sum.inl (0 : Fin (d₁ + 1)))
  let p_b : Fin ((d₁ + 1) + (d₂ + 1)) := finSumFinEquiv (Sum.inr (0 : Fin (d₂ + 1)))
  have hny_e1a : ¬ (permSum y₁' y₂').SameCycle e₁ p_a := fun h =>
    hny1'_0u1 ((permSum_sameCycle_inl y₁' y₂' u₁.succ 0).mp h).symm
  have hny_e2a : ¬ (permSum y₁' y₂').SameCycle e₂ p_a := fun h =>
    permSum_not_sameCycle_lr y₁' y₂' 0 u₂.succ h.symm
  have hny_e1b : ¬ (permSum y₁' y₂').SameCycle e₁ p_b := permSum_not_sameCycle_lr y₁' y₂' u₁.succ 0
  have hny_e2b : ¬ (permSum y₁' y₂').SameCycle e₂ p_b := fun h =>
    hny2'_0u2 ((permSum_sameCycle_inr y₁' y₂' u₂.succ 0).mp h).symm
  have hnz_e1a : ¬ (permSum z₁' z₂').SameCycle e₁ p_a := fun h =>
    hnz1'_u10 ((permSum_sameCycle_inl z₁' z₂' u₁.succ 0).mp h)
  have hnz_e2a : ¬ (permSum z₁' z₂').SameCycle e₂ p_a := fun h =>
    permSum_not_sameCycle_lr z₁' z₂' 0 u₂.succ h.symm
  have hnz_e1b : ¬ (permSum z₁' z₂').SameCycle e₁ p_b := permSum_not_sameCycle_lr z₁' z₂' u₁.succ 0
  have hnz_e2b : ¬ (permSum z₁' z₂').SameCycle e₂ p_b := fun h =>
    hnz2'_u20 ((permSum_sameCycle_inr z₁' z₂' u₂.succ 0).mp h)
  have hny₃ : ¬ y₃.SameCycle p_a p_b := by
    rw [sameCycle_mul_swap_other (permSum y₁' y₂') hny_e1a hny_e2a]
    exact permSum_not_sameCycle_lr y₁' y₂' 0 0
  have hnz₃ : ¬ z₃.SameCycle p_a p_b := by
    rw [sameCycle_swap_mul_other (permSum z₁' z₂') hnz_e1a hnz_e2a]
    exact permSum_not_sameCycle_lr z₁' z₂' 0 0
  have hoy3_a : oL y₃ p_a = wa + 1 := by
    rw [oL_mul_swap_other (permSum y₁' y₂') hny_e1a hny_e2a, permSum_oL_inl, hy1'_0, hoea_y]
  have hoy3_b : oL y₃ p_b = wb + 1 := by
    rw [oL_mul_swap_other (permSum y₁' y₂') hny_e1b hny_e2b, permSum_oL_inr, hy2'_0, hoeb_y]
  have hoz3_a : oL z₃ p_a = 1 := by
    rw [oL_swap_mul_other (permSum z₁' z₂') hnz_e1a hnz_e2a, permSum_oL_inl, hz1'_0]
  have hoz3_b : oL z₃ p_b = 1 := by
    rw [oL_swap_mul_other (permSum z₁' z₂') hnz_e1b hnz_e2b, permSum_oL_inr, hz2'_0]
  rcases raise_genus_merge_yz hxyz₃ htr₃ hny₃ hnz₃ with ⟨hxyz₄, htr₄, hfy₄, hfz₄⟩
  have hfy₄_eq : fullCycleType (y₃ * swap p_a p_b) = (w₁ + w₂) ::ₘ (wa + wb + 2) ::ₘ (b₁' + b₂') := by
    rw [hoy3_a, hoy3_b, hfy₃] at hfy₄
    have hpair : ({wa + 1, wb + 1} : Multiset ℕ) = {wa + 1} + {wb + 1} := rfl
    rw [hpair, show wa + 1 + (wb + 1) = wa + wb + 2 by omega] at hfy₄
    exact add_right_cancel (by rw [hfy₄]; simp only [← Multiset.singleton_add]; abel)
  have hfz₄_eq : fullCycleType (swap p_a p_b * z₃) = (v₁ + v₂) ::ₘ 2 ::ₘ (c₁' + c₂') := by
    rw [hoz3_a, hoz3_b, hfz₃] at hfz₄
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at hfz₄
    exact add_right_cancel (by rw [hfz₄]; simp only [← Multiset.singleton_add]; abel)
  exact realizable_cast (by omega)
    ⟨x₃, y₃ * swap p_a p_b, swap p_a p_b * z₃, hfx₃, hfy₄_eq, hfz₄_eq, hxyz₄, htr₄⟩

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

/-- Mean-bound inequality for `gcMinK`: `gcMinK L w t * (L.sum + w) ≤ (L.length + 1) * t`. -/
private lemma gcMinK_mul_le {L : List ℕ} {w t : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hle : ∀ x ∈ L, x ≤ w) (hw1 : 1 ≤ w)
    (ht : t ≤ L.sum + (w - 1)) :
    gcMinK L w t * (L.sum + w) ≤ (L.length + 1) * t := by
  rcases gcMinK_spec (L := L) (w := w) ht with ⟨hk_le, _, hk_min⟩
  set k := gcMinK L w t
  by_cases hk0 : k = 0
  · rw [hk0, zero_mul]; exact Nat.zero_le _
  · have hlt := hk_min (k - 1) (by omega)
    have hbound : maxSum L (k - 1) + w ≤ t := by omega
    let L' := L ++ [w]
    have hsort' : L'.Pairwise (· ≤ ·) :=
      List.pairwise_append.mpr ⟨hsort, List.pairwise_singleton _ _, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; exact hle a ha⟩
    have hlen' : L'.length = L.length + 1 := by simp [L']
    have hsum' : L'.sum = L.sum + w := by simp [L']
    have hmax' : maxSum L' k = maxSum L (k - 1) + w := by
      simp only [maxSum, L', List.length_append, List.length_singleton]
      have hsub : L.length + 1 - k = L.length - (k - 1) := by omega
      rw [hsub, List.drop_append_of_le_length (Nat.sub_le _ _), List.sum_append, List.sum_singleton]
    have hm := mul_maxSum_ge hsort' (k := k) (by rw [hlen']; omega)
    rw [hsum', hlen', hmax'] at hm
    exact le_trans hm (Nat.mul_le_mul_left _ hbound)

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

/-- Glue a valid `avoid11` split where Side 1 has genus `h ≥ 1` and Side 2 has genus `0`
    with a reserved leaf `1 ∈ b₂ ∨ 1 ∈ c₂`, returning a `HasR2Cross` witness. -/
private lemma gc_glue_leaf_side2 {d d₁ p q h w v : ℕ}
    {b₁ b₂ c₁ c₂ : Multiset ℕ} {w₁ w₂ v₁ v₂ : ℕ}
    (hh : 1 ≤ h) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q)
    (hd1 : p ≤ d₁) (hd2 : q ≤ d - d₁) (hd1_le : d₁ ≤ d)
    (hw1 : 1 ≤ w₁) (hw2 : 1 ≤ w₂) (hv1 : 1 ≤ v₁) (hv2 : 1 ≤ v₂)
    (hwv1 : 3 ≤ w₁ + v₁) (hwv2 : 3 ≤ w₂ + v₂)
    (hb1p : ∀ x ∈ b₁, 1 ≤ x) (hb2p : ∀ x ∈ b₂, 1 ≤ x)
    (hc1p : ∀ y ∈ c₁, 1 ≤ y) (hc2p : ∀ y ∈ c₂, 1 ≤ y)
    (hb1s : w₁ + b₁.sum = d₁) (hc1s : v₁ + c₁.sum = d₁)
    (hb2s : w₂ + b₂.sum = d - d₁) (hc2s : v₂ + c₂.sum = d - d₁)
    (hw : w₁ + w₂ = w) (hv : v₁ + v₂ = v)
    (hrh1 : (w₁ ::ₘ b₁).card + (v₁ ::ₘ c₁).card + 2 * h = p + 1)
    (hrh2 : b₂.card + c₂.card + 1 = q)
    (h1_2 : 1 ∈ b₂ ∨ 1 ∈ c₂) :
    HasR2Cross d p q (w ::ₘ (b₁ + b₂)) (v ::ₘ (c₁ + c₂)) w v := by
  have ht₁ := hasR1Edge_universal hh hp2 hd1 hw1 hv1 hwv1 hb1p hc1p hb1s hc1s hrh1
  have hmt₂ := universal_multiTree_edgeAt (d - d₁) (by omega) hw2 hv2 hwv2
    (fun x hx => hb2p x hx) (fun y hy => hc2p y hy) hb2s hc2s (by omega) h1_2
  have ht₂ : HasR1Edge (d - d₁) q (w₂ ::ₘ b₂) (v₂ ::ₘ c₂) w₂ v₂ :=
    hasR1Edge_cast rfl (by simp only [Multiset.card_cons]; omega) (hasR1Edge_of_multiTreeEdgeAt hmt₂)
  have hcr := glue_2edge_r1_cross (by omega) hd1 (by omega) hd2 ht₁ ht₂
  rw [hw, hv] at hcr
  exact hasR2Cross_cast (by omega) rfl rfl hcr

private lemma arc_oL_conj {α : Type*} [Fintype α] [DecidableEq α] (p q : Perm α) (a : α) :
    oL (q * p * q⁻¹) (q a) = oL p a := by
  unfold oL
  have himg : orbSet (q * p * q⁻¹) (q a) = (orbSet p a).map q.toEmbedding := by
    ext y
    simp only [mem_orbSet, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨q⁻¹ y, ⟨m, ?_⟩, q.apply_symm_apply y⟩
      rw [conj_zpow] at hm
      have h1 := congrArg (fun x => q⁻¹ x) hm
      simpa [Perm.mul_apply] using h1
    · rintro ⟨z, ⟨m, hm⟩, rfl⟩
      exact ⟨m, by rw [conj_zpow]; simp [Perm.mul_apply, hm]⟩
  rw [himg, Finset.card_map]

private lemma arc_sameCycle_conj_iff {α : Type*} (p q : Perm α) (a b : α) :
    (q * p * q⁻¹).SameCycle (q a) (q b) ↔ p.SameCycle a b := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [conj_zpow] at hm
    have h1 := congrArg (fun x => q⁻¹ x) hm
    simpa [Perm.mul_apply] using h1
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [conj_zpow]; simp [Perm.mul_apply, hm]⟩

private lemma orbSet_mul_swap_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    orbSet (p * swap a b) a = orbSet p a ∪ orbSet p b := by
  ext x
  simp only [mem_orbSet, Finset.mem_union]
  exact sameCycle_mul_swap p hab x

private lemma arc_fullCycleType_eq_image {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p = (Finset.univ.image (orbSet p)).val.map Finset.card := by
  ext k
  by_cases hk : k = 0
  · subst hk
    have h1 : (fullCycleType p).count 0 = 0 :=
      Multiset.count_eq_zero.mpr (fun h => Nat.ne_of_gt (fullCycleType_pos p 0 h) rfl)
    have h2 : ((Finset.univ.image (orbSet p)).val.map Finset.card).count 0 = 0 := by
      rw [Multiset.count_eq_zero, Multiset.mem_map]
      rintro ⟨S, hS, hcard⟩
      rw [Finset.mem_val, Finset.mem_image] at hS
      rcases hS with ⟨a, _, rfl⟩
      exact Nat.ne_of_gt (oL_pos p a) hcard
    rw [h1, h2]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    apply Nat.eq_of_mul_eq_mul_left hkpos
    rw [mul_count_fullCycleType p k, multiset_count_map_eq_card_filter]
    set O := (Finset.univ.image (orbSet p)).filter (fun S => S.card = k)
    have hcard_eq :
        (Multiset.filter (fun a => a.card = k) (Finset.univ.image (orbSet p)).val).card = O.card :=
      congrArg Multiset.card (Finset.filter_val (fun S : Finset (Fin d) => S.card = k) _).symm
    rw [hcard_eq]
    have hbi : Finset.univ.filter (fun u : Fin d => oL p u = k) = O.biUnion id := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq, O,
        Finset.mem_image]
      constructor
      · intro hu
        exact ⟨orbSet p u, ⟨⟨u, rfl⟩, hu⟩, self_mem_orbSet p u⟩
      · rintro ⟨S, ⟨⟨a, rfl⟩, hS⟩, hu⟩
        rw [← hS]
        exact (oL_of_sameCycle (mem_orbSet.mp hu)).symm
    have hdisj : (O : Set (Finset (Fin d))).PairwiseDisjoint id := by
      intro S1 hS1 S2 hS2 hne
      simp only [Finset.mem_coe, O, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and] at hS1 hS2
      rcases hS1 with ⟨⟨a, rfl⟩, _⟩
      rcases hS2 with ⟨⟨b, rfl⟩, _⟩
      exact orbSet_disjoint (fun hsc => hne (orbSet_eq_of_sameCycle hsc))
    rw [hbi, Finset.card_biUnion hdisj]
    have hsum : ∑ S ∈ O, (id S).card = ∑ _S ∈ O, k := by
      refine Finset.sum_congr rfl fun S hS => ?_
      simp only [O, Finset.mem_filter] at hS
      exact hS.2
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Helper: compute `fullCycleType p` on `Fin d` from `p ^ m = 1` by `decide`. -/
private lemma arc_fullCycleType_of_pow_one {d m : ℕ} (p : Perm (Fin d)) (hm : 0 < m)
    (hpm : p ^ m = 1) (t : Multiset ℕ)
    (hdec : (Finset.univ.image (fun a : Fin d => Finset.univ.filter
      (fun b : Fin d => ∃ k : Fin m, (p ^ (k : ℕ)) a = b))).val.map Finset.card = t) :
    fullCycleType p = t := by
  rw [arc_fullCycleType_eq_image, ← hdec]
  congr 2
  refine Finset.ext fun S => ?_
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have heq_orb : ∀ a : Fin d, orbSet p a = Finset.univ.filter
      (fun b : Fin d => ∃ k : Fin m, (p ^ (k : ℕ)) a = b) := fun a => by
    refine Finset.ext fun b => ?_
    simp only [mem_orbSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hsc; rcases hsc.exists_nat_pow_eq with ⟨k, hk⟩
      refine ⟨⟨k % m, Nat.mod_lt _ hm⟩, ?_⟩
      have : p ^ k = p ^ (k % m) := by
        conv_lhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul, hpm, one_pow, one_mul]
      simpa [this] using hk
    · rintro ⟨k, hk⟩; exact ⟨(k : ℕ), by simpa using hk⟩
  constructor <;> rintro ⟨a, rfl⟩ <;> exact ⟨a, by rw [heq_orb]⟩

/-- Helper: compute `oL p a` on `Fin d` from `p ^ m = 1` by `decide`. -/
private lemma arc_oL_of_pow_one {d m : ℕ} (p : Perm (Fin d)) (hm : 0 < m)
    (hpm : p ^ m = 1) (a : Fin d) (k : ℕ)
    (hdec : (Finset.univ.filter (fun b : Fin d => ∃ j : Fin m, (p ^ (j : ℕ)) a = b)).card = k) :
    oL p a = k := by
  rw [← hdec]
  unfold oL
  congr 1
  refine Finset.ext fun b => ?_
  simp only [mem_orbSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hsc; rcases hsc.exists_nat_pow_eq with ⟨j, hj⟩
    refine ⟨⟨j % m, Nat.mod_lt _ hm⟩, ?_⟩
    have : p ^ j = p ^ (j % m) := by
      conv_lhs => rw [← Nat.div_add_mod j m, pow_add, pow_mul, hpm, one_pow, one_mul]
    simpa [this] using hj
  · rintro ⟨j, hj⟩; exact ⟨(j : ℕ), by simpa using hj⟩

/-- Exact period and orbit characterization of `oL p u` on `Fin d`. -/
private lemma oL_pow_spec {d : ℕ} (p : Perm (Fin d)) (u : Fin d) :
    (p ^ oL p u) u = u ∧
    (∀ k : ℕ, (p ^ k) u = u → oL p u ∣ k) ∧
    (∀ i j : ℕ, i < oL p u → j < oL p u → (p ^ i) u = (p ^ j) u → i = j) ∧
    orbSet p u = (Finset.range (oL p u)).image (fun i => (p ^ i) u) := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ (p ^ n) u = u := by
    rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (d + 1) => (p ^ i.val) u)
      (by simp) with ⟨i, j, hij, heq⟩
    have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hij' with hlt | hgt
    · refine ⟨j.val - i.val, by omega, (p ^ i.val).injective ?_⟩
      rw [← Perm.mul_apply, ← pow_add, show i.val + (j.val - i.val) = j.val by omega]
      exact heq.symm
    · refine ⟨i.val - j.val, by omega, (p ^ j.val).injective ?_⟩
      rw [← Perm.mul_apply, ← pow_add, show j.val + (i.val - j.val) = i.val by omega]
      exact heq
  let per := Nat.find hex
  have hper : 0 < per ∧ (p ^ per) u = u := Nat.find_spec hex
  have hmin : ∀ k < per, ¬ (0 < k ∧ (p ^ k) u = u) := fun k hk => Nat.find_min hex hk
  have hpow_mul : ∀ q : ℕ, (p ^ (per * q)) u = u := by
    intro q; induction q with
    | zero => rfl
    | succ q ih =>
      rw [Nat.mul_succ, Nat.add_comm, pow_add, Perm.mul_apply, ih, hper.2]
  have hpow_mod : ∀ n : ℕ, (p ^ n) u = (p ^ (n % per)) u := by
    intro n
    conv_lhs => rw [← Nat.mod_add_div n per, pow_add, Perm.mul_apply, hpow_mul]
  have hinj : ∀ i j : ℕ, i < per → j < per → (p ^ i) u = (p ^ j) u → i = j := by
    intro i j hi hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (p ^ (j - i)) u = u := (p ^ i).injective (by
        rw [← Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega]; exact heq.symm)
      exact hmin (j - i) (by omega) ⟨by omega, h1⟩
    · have h1 : (p ^ (i - j)) u = u := (p ^ j).injective (by
        rw [← Perm.mul_apply, ← pow_add, show j + (i - j) = i by omega]; exact heq)
      exact hmin (i - j) (by omega) ⟨by omega, h1⟩
  have hzpow : ∀ z : ℤ, ∃ i < per, (p ^ z) u = (p ^ i) u := by
    intro z; induction z using Int.induction_on with
    | zero => exact ⟨0, hper.1, rfl⟩
    | succ z ih =>
      rcases ih with ⟨i, hi, heq⟩
      rw [show (z : ℤ) + 1 = 1 + (z : ℤ) by omega, zpow_add, zpow_one, Perm.mul_apply, heq]
      by_cases hlt : i + 1 < per
      · exact ⟨i + 1, hlt, by rw [pow_succ', Perm.mul_apply]⟩
      · refine ⟨0, hper.1, ?_⟩
        have h1 : i + 1 = per := by omega
        rw [← Perm.mul_apply, ← pow_succ', h1, hper.2]; rfl
    | pred z ih =>
      rcases ih with ⟨i, hi, heq⟩
      rw [show -(z : ℤ) - 1 = (-1 : ℤ) + -(z : ℤ) by omega, zpow_add, zpow_neg_one, Perm.mul_apply, heq]
      cases i with
      | zero =>
        refine ⟨per - 1, by omega, p.injective ?_⟩
        rw [perm_apply_inv, ← Perm.mul_apply, ← pow_succ', show per - 1 + 1 = per by omega, hper.2]; rfl
      | succ i' =>
        refine ⟨i', by omega, p.injective ?_⟩
        rw [perm_apply_inv, ← Perm.mul_apply, ← pow_succ']
  have horb : orbSet p u = (Finset.range per).image (fun i => (p ^ i) u) := by
    refine Finset.ext fun v => ?_
    simp only [mem_orbSet, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨z, rfl⟩; rcases hzpow z with ⟨i, hi, heq⟩; exact ⟨i, hi, heq.symm⟩
    · rintro ⟨i, _, rfl⟩; exact ⟨(i : ℤ), by simp⟩
  have hcard : oL p u = per := by
    rw [oL, horb, Finset.card_image_of_injOn (fun a ha b hb hab =>
      hinj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab), Finset.card_range]
  rw [hcard]
  refine ⟨hper.2, fun k hk => ?_, hinj, horb⟩
  rw [hpow_mod] at hk
  by_contra hnd
  have hpos : 0 < k % per := Nat.pos_of_ne_zero fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  exact hmin (k % per) (Nat.mod_lt k hper.1) ⟨hpos, hk⟩

/-- Cycle-splitting theorem: if `oL x u = p + q` (`2 ≤ p, 2 ≤ q`) and `v = (x ^ p) u`,
    then `x * swap u v` splits that `(p + q)`-cycle into a `p`-cycle and a `q`-cycle. -/
private lemma fullCycleType_mul_swap_split {d p q : ℕ} (x : Perm (Fin d)) (u : Fin d)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hxu_oL : oL x u = p + q) :
    let v := (x ^ p) u
    u ≠ v ∧ fullCycleType (x * swap u v) + {p + q} = fullCycleType x + {p, q} := by
  intro v
  rcases oL_pow_spec x u with ⟨hx_pow, hx_dvd, hx_inj, _⟩
  rw [hxu_oL] at hx_pow hx_dvd hx_inj
  have huv : u ≠ v := by
    intro heq
    have hle := Nat.le_of_dvd (by omega) (hx_dvd p heq.symm); omega
  set x' := x * swap u v
  have hpow_p : ∀ j : ℕ, j < p → (x' ^ j) (x u) = (x ^ (j + 1)) u := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hlt
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      have hne_u : (x ^ (j + 1)) u ≠ u := fun heq => by
        have := hx_inj (j + 1) 0 (by omega) (by omega) heq; omega
      have hne_v : (x ^ (j + 1)) u ≠ v := fun heq => by
        have := hx_inj (j + 1) p (by omega) (by omega) heq; omega
      simp only [x', Perm.mul_apply, swap_apply_of_ne_of_ne hne_u hne_v]
      rw [← Perm.mul_apply, ← pow_succ']
  have hx'p_eq : (x' ^ p) (x u) = x u := by
    have hp1 : p = (p - 1) + 1 := by omega
    conv_lhs => rw [hp1, pow_succ', Perm.mul_apply]
    rw [hpow_p (p - 1) (by omega), show p - 1 + 1 = p by omega]
    simp [x', v]
  have hoL_x'v : oL x' v = p := by
    have hsc_xv : x'.SameCycle (x u) v := by
      refine ⟨(p - 1 : ℕ), ?_⟩
      simpa [v, show p - 1 + 1 = p by omega] using hpow_p (p - 1) (by omega)
    rw [← oL_of_sameCycle hsc_xv]
    rcases oL_pow_spec x' (x u) with ⟨hpow_m, hdvd_m, _, _⟩
    have hle := Nat.le_of_dvd (by omega) (hdvd_m p hx'p_eq)
    have hpos := oL_pos x' (x u)
    by_contra hne
    have hlt : oL x' (x u) < p := by omega
    rw [hpow_p _ hlt] at hpow_m
    have := hx_inj (oL x' (x u) + 1) 1 (by omega) (by omega) (by simpa using hpow_m)
    omega
  have hpow_q : ∀ j : ℕ, 1 ≤ j → j < q → (x' ^ j) u = (x ^ (p + j)) u := by
    intro j; induction j with
    | zero => intro h1; omega
    | succ j ih =>
      intro _ hlt
      cases j with
      | zero => simp [x', v, pow_succ']
      | succ j' =>
        rw [pow_succ', Perm.mul_apply, ih (by omega) (by omega)]
        have hne_u : (x ^ (p + (j' + 1))) u ≠ u := fun heq => by
          have := hx_inj (p + (j' + 1)) 0 (by omega) (by omega) heq; omega
        have hne_v : (x ^ (p + (j' + 1))) u ≠ v := fun heq => by
          have := hx_inj (p + (j' + 1)) p (by omega) (by omega) heq; omega
        simp only [x', Perm.mul_apply, swap_apply_of_ne_of_ne hne_u hne_v]
        rw [← Perm.mul_apply, ← pow_succ', show p + (j' + 1) + 1 = p + (j' + 1 + 1) by omega]
  have hx'q_eq : (x' ^ q) u = u := by
    have hq1 : q = (q - 1) + 1 := by omega
    conv_lhs => rw [hq1, pow_succ', Perm.mul_apply]
    rw [hpow_q (q - 1) (by omega) (by omega)]
    have hne_u : (x ^ (p + (q - 1))) u ≠ u := fun heq => by
      have := hx_inj (p + (q - 1)) 0 (by omega) (by omega) heq; omega
    have hne_v : (x ^ (p + (q - 1))) u ≠ v := fun heq => by
      have := hx_inj (p + (q - 1)) p (by omega) (by omega) heq; omega
    simp only [x', Perm.mul_apply, swap_apply_of_ne_of_ne hne_u hne_v]
    rw [← Perm.mul_apply, ← pow_succ', show p + (q - 1) + 1 = p + q by omega, hx_pow]
  have hoL_x'u : oL x' u = q := by
    rcases oL_pow_spec x' u with ⟨hpow_m, hdvd_m, _, _⟩
    have hle := Nat.le_of_dvd (by omega) (hdvd_m q hx'q_eq)
    have hpos := oL_pos x' u
    by_contra hne
    have hlt : oL x' u < q := by omega
    rw [hpow_q _ hpos hlt] at hpow_m
    have := hx_inj (p + oL x' u) 0 (by omega) (by omega) hpow_m
    omega
  have hns_x' : ¬ x'.SameCycle u v := by
    intro hsc
    have hmem : v ∈ orbSet x' u := mem_orbSet.mpr hsc
    rw [(oL_pow_spec x' u).2.2.2, hoL_x'u, Finset.mem_image] at hmem
    rcases hmem with ⟨j, hj, hjeq⟩
    have hjlt : j < q := Finset.mem_range.mp hj
    cases j with
    | zero => exact huv hjeq
    | succ j' =>
      rw [hpow_q (j' + 1) (by omega) hjlt] at hjeq
      have := hx_inj (p + (j' + 1)) p (by omega) (by omega) hjeq; omega
  refine ⟨huv, ?_⟩
  have hm := fullCycleType_mul_swap x' hns_x'
  have hmul : x' * swap u v = x := by simp [x', mul_assoc]
  rw [hmul, hoL_x'u, hoL_x'v] at hm
  have hcomm : q + p = p + q := by omega
  rw [hcomm] at hm
  rw [← hm]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel

/-- Pre-insertion mirror of `lift_opB`: inserts `0` BEFORE `u.succ` on `x` (`x' 0 = u.succ`),
    fixes `0` on `y`, and inserts `0` into `u`'s `z`-cycle (`z' = ext0 z * swap u.succ 0`). -/
private lemma lift_opB_prev {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let x' := t * ext0 x
    let y' := ext0 y
    let z' := ext0 z * t
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x u} = fullCycleType x + {oL x u + 1} ∧
    fullCycleType y' = fullCycleType y + {1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    x' 0 = u.succ ∧ y' 0 = 0 ∧ oL x' 0 = oL x u + 1 ∧ oL y' u.succ = oL y u := by
  intro t x' y' z'
  have hxyz' : x' * y' * z' = 1 := by
    have h0 : ext0 x * ext0 y * ext0 z = 1 := by
      rw [← ext0_mul, ← ext0_mul, hxyz, ext0_one]
    calc x' * y' * z' = t * (ext0 x * ext0 y * ext0 z) * t := by dsimp only [x', y', z']; group
      _ = t * 1 * t := by rw [h0]
      _ = 1 := by simp [t]
  have hns_x : ¬ (ext0 x).SameCycle u.succ 0 := ext0_not_sameCycle_zero x u
  have hns_z : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx' : fullCycleType x' + {oL x u} = fullCycleType x + {oL x u + 1} := by
    have hm := fullCycleType_swap_mul (ext0 x) hns_x
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at hm
    exact add_right_cancel (b := {1}) (by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add] at hm ⊢
      calc (fullCycleType x' + {oL x u}) + {1}
          = fullCycleType x' + ({oL x u} + {1}) := by abel
        _ = fullCycleType x + {1} + {oL x u + 1} := hm
        _ = (fullCycleType x + {oL x u + 1}) + {1} := by abel)
  have hfz' : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have hm := fullCycleType_mul_swap (ext0 z) hns_z
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at hm
    exact add_right_cancel (b := {1}) (by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add] at hm ⊢
      calc (fullCycleType z' + {oL z u}) + {1}
          = fullCycleType z' + ({oL z u} + {1}) := by abel
        _ = fullCycleType z + {1} + {oL z u + 1} := hm
        _ = (fullCycleType z + {oL z u + 1}) + {1} := by abel)
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_xy hxyz']
    rw [transitive_iff_xy hxyz] at htr
    set H := Subgroup.closure ({x', y'} : Set (Perm (Fin (m + 1))))
    have hxH : x' ∈ H := Subgroup.subset_closure (by simp)
    have hyH : y' ∈ H := Subgroup.subset_closure (by simp)
    have h0u : x' 0 = u.succ := by simp [x', t, ext0_zero]
    have hstep_x : ∀ a : Fin m, ∃ g ∈ H, g a.succ = (x a).succ := by
      intro a
      by_cases hxa : x a = u
      · exact ⟨x' * x', H.mul_mem hxH hxH, by
          simp [Perm.mul_apply, x', t, ext0_succ, hxa, ext0_zero]⟩
      · exact ⟨x', hxH, by
          simp [x', Perm.mul_apply, ext0_succ, t,
            swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hxa) (Fin.succ_ne_zero _)]⟩
    have hreach : ∀ g ∈ Subgroup.closure ({x, y} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g' ∈ H, g' a.succ = (g a).succ := by
      intro g hg
      refine Subgroup.closure_induction (p := fun g _ => ∀ a : Fin m, ∃ g' ∈ H, g' a.succ = (g a).succ)
        ?_ ?_ ?_ ?_ hg
      · intro s hs a; rcases hs with rfl | rfl
        · exact hstep_x a
        · exact ⟨y', hyH, by simp [y', ext0_succ]⟩
      · intro a; exact ⟨1, H.one_mem, rfl⟩
      · intro g1 g2 _ _ ih1 ih2 a
        rcases ih2 a with ⟨h2, hh2, eh2⟩
        rcases ih1 (g2 a) with ⟨h1, hh1, eh1⟩
        exact ⟨h1 * h2, H.mul_mem hh1 hh2, by simp [Perm.mul_apply, eh2, eh1]⟩
      · intro g1 _ ih a
        rcases ih (g1⁻¹ a) with ⟨h1, hh1, eh1⟩
        exact ⟨h1⁻¹, H.inv_mem hh1, by
          have : h1 (g1⁻¹ a).succ = a.succ := by simpa using eh1
          rw [← this, perm_inv_apply]⟩
    intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact ⟨1, H.one_mem, rfl⟩
      | succ j =>
        rcases htr u j with ⟨g, hg, hgu⟩
        rcases hreach g hg u with ⟨g', hg', hgu'⟩
        exact ⟨g' * x', H.mul_mem hg' hxH, by simp [Perm.mul_apply, h0u, hgu', hgu]⟩
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        rcases htr i u with ⟨g, hg, hgi⟩
        rcases hreach g hg i with ⟨g', hg', hgi'⟩
        exact ⟨x'⁻¹ * g', H.mul_mem (H.inv_mem hxH) hg', by
          simp [Perm.mul_apply, hgi', hgi, ← h0u]⟩
      | succ j =>
        rcases htr i j with ⟨g, hg, hgi⟩
        rcases hreach g hg i with ⟨g', hg', hgi'⟩
        exact ⟨g', hg', hgi'.trans (congrArg Fin.succ hgi)⟩
  refine ⟨hxyz', htr', hfx', ext0_fullCycleType y, hfz', by simp [x', t, ext0_zero], ext0_zero y,
    ?_, ext0_oL_succ y u⟩
  rw [show x' = swap 0 u.succ * ext0 x by simp [x', t, swap_comm],
    oL_swap_mul_left (ext0 x) (fun h => hns_x h.symm), ext0_oL_zero, ext0_oL_succ]; omega

/-- Helper for `glue_2y_opB`: exact cycle type of `permSum X1 X2 * (swap a b * swap c d_)`. -/
private lemma glue_2y_opB_x_cycle {n1 n2 p q s1 s2 : ℕ}
    (X1 : Perm (Fin n1)) (X2 : Perm (Fin n2)) (e1' z1' : Fin n1) (e2' z2' : Fin n2)
    (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hne1 : e1' ≠ z1') (hne2 : e2' ≠ z2')
    (hX1e : X1 e1' = z1') (hX2z : X2 z2' = e2')
    (hoL1 : oL X1 z1' = p) (hoL2 : oL X2 z2' = q)
    (hfx1 : fullCycleType X1 = p ::ₘ Multiset.replicate s1 1)
    (hfx2 : fullCycleType X2 = q ::ₘ Multiset.replicate s2 1) :
    let a : Fin (n1 + n2) := finSumFinEquiv (Sum.inl e1')
    let c : Fin (n1 + n2) := finSumFinEquiv (Sum.inl z1')
    let b : Fin (n1 + n2) := finSumFinEquiv (Sum.inr z2')
    let d_ : Fin (n1 + n2) := finSumFinEquiv (Sum.inr e2')
    fullCycleType (permSum X1 X2 * (swap a b * swap c d_)) =
      p ::ₘ q ::ₘ Multiset.replicate (s1 + s2) 1 := by
  intro a c b d_
  have hab : a ≠ b := fun h => by have := finSumFinEquiv.injective h; simp at this
  have hac : a ≠ c := fun h => by have := finSumFinEquiv.injective h; simp [hne1] at this
  have had : a ≠ d_ := fun h => by have := finSumFinEquiv.injective h; simp at this
  have hbc : b ≠ c := fun h => by have := finSumFinEquiv.injective h; simp at this
  have hbd : b ≠ d_ := fun h => by have := finSumFinEquiv.injective h; simp [hne2.symm] at this
  have hcd : c ≠ d_ := fun h => by have := finSumFinEquiv.injective h; simp at this
  set σ : Perm (Fin (n1 + n2)) := swap a b * swap c d_
  set X0 := permSum X1 X2
  set Xm := X0 * swap a b
  set X := X0 * σ
  have hoL_X1_e : oL X1 e1' = p := by
    rw [← oL_of_sameCycle (show X1.SameCycle e1' z1' from ⟨1, by simpa using hX1e⟩).symm, hoL1]
  have hns_ab : ¬ X0.SameCycle a b := permSum_not_sameCycle_lr X1 X2 e1' z2'
  have hm1 := fullCycleType_mul_swap X0 hns_ab
  rw [permSum_fullCycleType, hfx1, hfx2,
    permSum_oL_inl X1 X2 e1', permSum_oL_inr X1 X2 z2', hoL_X1_e, hoL2] at hm1
  have hFXm : fullCycleType Xm = (p + q) ::ₘ Multiset.replicate (s1 + s2) 1 :=
    add_right_cancel (b := {p, q}) (by
      dsimp only [Xm]
      rw [hm1, Multiset.replicate_add]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)
  have hσa : σ a = b := by
    simp only [σ, Perm.mul_apply, swap_apply_of_ne_of_ne hac had, swap_apply_left]
  have hσb : σ b = a := by
    simp only [σ, Perm.mul_apply, swap_apply_of_ne_of_ne hbc hbd, swap_apply_right]
  have hσc : σ c = d_ := by
    simp only [σ, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne had.symm hbd.symm]
  have hσd : σ d_ = c := by
    simp only [σ, Perm.mul_apply, swap_apply_right, swap_apply_of_ne_of_ne hac.symm hbc.symm]
  have hXa : X a = d_ := by simp only [X, X0, Perm.mul_apply, hσa, b, d_, permSum_inr, hX2z]
  have hXb : X b = c := by simp only [X, X0, Perm.mul_apply, hσb, a, c, permSum_inl, hX1e]
  have hXc : X c = finSumFinEquiv (Sum.inr (X2 e2')) := by
    simp only [X, X0, Perm.mul_apply, hσc, d_, permSum_inr]
  have hXd : X d_ = finSumFinEquiv (Sum.inl (X1 z1')) := by
    simp only [X, X0, Perm.mul_apply, hσd, c, permSum_inl]
  have hX_other : ∀ u : Fin (n1 + n2), u ≠ a → u ≠ b → u ≠ c → u ≠ d_ → X u = X0 u := by
    intro u hua hub huc hud
    simp [X, X0, σ, Perm.mul_apply, swap_apply_of_ne_of_ne huc hud, swap_apply_of_ne_of_ne hua hub]
  rcases oL_pow_spec X1 z1' with ⟨hX1_pow, _, hX1_inj, _⟩
  rw [hoL1] at hX1_pow hX1_inj
  rcases oL_pow_spec X2 z2' with ⟨hX2_pow, _, hX2_inj, _⟩
  rw [hoL2] at hX2_pow hX2_inj
  have he1_pow : e1' = (X1 ^ (p - 1)) z1' := by
    apply X1.injective
    rw [hX1e, ← Perm.mul_apply, ← pow_succ', show p - 1 + 1 = p by omega, hX1_pow]
  have hpow_d : ∀ j : ℕ, 1 ≤ j → j < p → (X ^ j) d_ = finSumFinEquiv (Sum.inl ((X1 ^ j) z1')) := by
    intro j; induction j with
    | zero => intro h1; omega
    | succ j ih =>
      intro _ hlt
      cases j with
      | zero => simpa using hXd
      | succ j' =>
        rw [pow_succ', Perm.mul_apply, ih (by omega) (by omega)]
        have hne_a : finSumFinEquiv (Sum.inl ((X1 ^ (j' + 1)) z1')) ≠ a := fun h => by
          have h1 : (X1 ^ (j' + 1)) z1' = (X1 ^ (p - 1)) z1' := by
            have := finSumFinEquiv.injective h; simpa [he1_pow] using this
          have := hX1_inj (j' + 1) (p - 1) (by omega) (by omega) h1; omega
        have hne_b : finSumFinEquiv (Sum.inl ((X1 ^ (j' + 1)) z1')) ≠ b := fun h => by
          have := finSumFinEquiv.injective h; simp at this
        have hne_c : finSumFinEquiv (Sum.inl ((X1 ^ (j' + 1)) z1')) ≠ c := fun h => by
          have h1 : (X1 ^ (j' + 1)) z1' = (X1 ^ 0) z1' := by
            have := finSumFinEquiv.injective h; simpa using this
          have := hX1_inj (j' + 1) 0 (by omega) (by omega) h1; omega
        have hne_d : finSumFinEquiv (Sum.inl ((X1 ^ (j' + 1)) z1')) ≠ d_ := fun h => by
          have := finSumFinEquiv.injective h; simp at this
        rw [hX_other _ hne_a hne_b hne_c hne_d]
        simp only [X0, permSum_inl]; congr 2; rw [← Perm.mul_apply, ← pow_succ']
  have hXp_d : (X ^ p) d_ = d_ := by
    have hp1 : p = (p - 1) + 1 := by omega
    conv_lhs => rw [hp1, pow_succ', Perm.mul_apply]
    rw [hpow_d (p - 1) (by omega) (by omega), ← he1_pow]
    exact hXa
  have hoL_X_d : oL X d_ = p := by
    rcases oL_pow_spec X d_ with ⟨hpow_m, hdvd_m, _, _⟩
    have hle := Nat.le_of_dvd (by omega) (hdvd_m p hXp_d)
    have hpos := oL_pos X d_
    by_contra hne
    have hlt : oL X d_ < p := by omega
    rw [hpow_d _ hpos hlt] at hpow_m
    have := finSumFinEquiv.injective hpow_m; simp at this
  have hpow_c : ∀ j : ℕ, 1 ≤ j → j < q → (X ^ j) c = finSumFinEquiv (Sum.inr ((X2 ^ (j + 1)) z2')) := by
    intro j; induction j with
    | zero => intro h1; omega
    | succ j ih =>
      intro _ hlt
      cases j with
      | zero =>
        simp only [Nat.zero_add, pow_one, hXc, show 1 + 1 = 2 by rfl, pow_two, Perm.mul_apply, hX2z]
      | succ j' =>
        rw [pow_succ', Perm.mul_apply, ih (by omega) (by omega)]
        have hne_a : finSumFinEquiv (Sum.inr ((X2 ^ (j' + 2)) z2')) ≠ a := fun h => by
          have := finSumFinEquiv.injective h; simp at this
        have hne_b : finSumFinEquiv (Sum.inr ((X2 ^ (j' + 2)) z2')) ≠ b := fun h => by
          have h1 : (X2 ^ (j' + 2)) z2' = (X2 ^ 0) z2' := by
            have := finSumFinEquiv.injective h; simpa using this
          have := hX2_inj (j' + 2) 0 (by omega) (by omega) h1; omega
        have hne_c : finSumFinEquiv (Sum.inr ((X2 ^ (j' + 2)) z2')) ≠ c := fun h => by
          have := finSumFinEquiv.injective h; simp at this
        have hne_d : finSumFinEquiv (Sum.inr ((X2 ^ (j' + 2)) z2')) ≠ d_ := fun h => by
          have h1 : (X2 ^ (j' + 2)) z2' = (X2 ^ 1) z2' := by
            have := finSumFinEquiv.injective h; simpa [hX2z] using this
          have := hX2_inj (j' + 2) 1 (by omega) (by omega) h1; omega
        rw [hX_other _ hne_a hne_b hne_c hne_d]
        simp only [X0, permSum_inr]; congr 2; rw [← Perm.mul_apply, ← pow_succ']
  have hXq_c : (X ^ q) c = c := by
    have hq1 : q = (q - 1) + 1 := by omega
    conv_lhs => rw [hq1, pow_succ', Perm.mul_apply]
    rw [hpow_c (q - 1) (by omega) (by omega), show q - 1 + 1 = q by omega, hX2_pow]
    exact hXb
  have hoL_X_c : oL X c = q := by
    rcases oL_pow_spec X c with ⟨hpow_m, hdvd_m, _, _⟩
    have hle := Nat.le_of_dvd (by omega) (hdvd_m q hXq_c)
    have hpos := oL_pos X c
    by_contra hne
    have hlt : oL X c < q := by omega
    rw [hpow_c _ hpos hlt] at hpow_m
    have := finSumFinEquiv.injective hpow_m; simp at this
  have hns_cd_X : ¬ X.SameCycle c d_ := by
    intro hsc
    have hmem : d_ ∈ orbSet X c := mem_orbSet.mpr hsc
    rw [(oL_pow_spec X c).2.2.2, hoL_X_c, Finset.mem_image] at hmem
    rcases hmem with ⟨j, hj, hjeq⟩
    have hjlt : j < q := Finset.mem_range.mp hj
    cases j with
    | zero => exact hcd hjeq
    | succ j' =>
      rw [hpow_c (j' + 1) (by omega) hjlt] at hjeq
      have h1 : (X2 ^ (j' + 2)) z2' = e2' := by
        have := finSumFinEquiv.injective hjeq; simpa using this
      by_cases hlt2 : j' + 2 < q
      · have := hX2_inj (j' + 2) 1 hlt2 (by omega) (by simpa [hX2z] using h1); omega
      · have heq2 : j' + 2 = q := by omega
        rw [heq2, hX2_pow] at h1
        exact hne2 h1.symm
  have hm2 := fullCycleType_mul_swap X hns_cd_X
  have hmul : X * swap c d_ = Xm := by simp [X, Xm, σ, mul_assoc]
  rw [hmul, hFXm, hoL_X_c, hoL_X_d] at hm2
  exact add_right_cancel (b := {p + q}) (by
    have hcomm : q + p = p + q := by omega
    rw [hcomm] at hm2
    rw [← hm2]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)

/-- Helper for `glue_2y_opB`: transitivity of the two-swap disjoint-`z` glued triple. -/
private lemma glue_2y_opB_trans {n1 n2 : ℕ}
    {X1 Y1 Z1 : Perm (Fin n1)} {X2 Y2 Z2 : Perm (Fin n2)}
    {e1' z1' : Fin n1} {e2' z2' : Fin n2}
    (hne1 : e1' ≠ z1') (hne2 : e2' ≠ z2')
    (hXYZ1 : X1 * Y1 * Z1 = 1) (htr1 : Transitive X1 Y1 Z1)
    (hXYZ2 : X2 * Y2 * Z2 = 1) (htr2 : Transitive X2 Y2 Z2)
    (hX1e : X1 e1' = z1') (hX2z : X2 z2' = e2') (hY2z : Y2 z2' = z2') :
    let a : Fin (n1 + n2) := finSumFinEquiv (Sum.inl e1')
    let c : Fin (n1 + n2) := finSumFinEquiv (Sum.inl z1')
    let b : Fin (n1 + n2) := finSumFinEquiv (Sum.inr z2')
    let d_ : Fin (n1 + n2) := finSumFinEquiv (Sum.inr e2')
    let σ := swap a b * swap c d_
    Transitive (permSum X1 X2 * σ) (σ * permSum Y1 Y2) (permSum Z1 Z2) := by
  intro a c b d_ σ
  set X := permSum X1 X2 * σ
  set Y := σ * permSum Y1 Y2
  set Z := permSum Z1 Z2
  have hac : a ≠ c := fun h => by have := finSumFinEquiv.injective h; simp [hne1] at this
  have had : a ≠ d_ := fun h => by have := finSumFinEquiv.injective h; simp at this
  have hbc : b ≠ c := fun h => by have := finSumFinEquiv.injective h; simp at this
  have hbd : b ≠ d_ := fun h => by have := finSumFinEquiv.injective h; simp [hne2.symm] at this
  have hcomm_sw : swap a b * swap c d_ = swap c d_ * swap a b :=
    Equiv.Perm.Disjoint.commute (by
      rw [Equiv.Perm.disjoint_iff_eq_or_eq]
      intro x
      by_cases h1 : x = a
      · subst h1; right; exact swap_apply_of_ne_of_ne hac had
      · by_cases h2 : x = b
        · subst h2; right; exact swap_apply_of_ne_of_ne hbc hbd
        · left; exact swap_apply_of_ne_of_ne h1 h2)
  have hσ_sq : σ * σ = 1 := by
    calc σ * σ = swap a b * (swap c d_ * swap a b) * swap c d_ := by simp [σ, mul_assoc]
      _ = swap a b * (swap a b * swap c d_) * swap c d_ := by rw [← hcomm_sw]
      _ = (swap a b * swap a b) * (swap c d_ * swap c d_) := by group
      _ = 1 := by simp
  have hXYZ : X * Y * Z = 1 := by
    calc X * Y * Z = permSum X1 X2 * (σ * σ) * permSum Y1 Y2 * permSum Z1 Z2 := by
          dsimp only [X, Y, Z]; group
      _ = permSum X1 X2 * permSum Y1 Y2 * permSum Z1 Z2 := by simp [hσ_sq]
      _ = permSum (X1 * Y1 * Z1) (X2 * Y2 * Z2) := by simp [permSum_mul]
      _ = 1 := by rw [hXYZ1, hXYZ2, permSum_one]
  rw [transitive_iff_xy hXYZ]
  rw [transitive_iff_xy hXYZ1] at htr1
  rw [transitive_iff_xy hXYZ2] at htr2
  set H := Subgroup.closure ({X, Y} : Set (Perm (Fin (n1 + n2))))
  have hXH : X ∈ H := Subgroup.subset_closure (by simp)
  have hYH : Y ∈ H := Subgroup.subset_closure (by simp)
  set S : Set (Fin (n1 + n2)) := {u | ∃ g ∈ H, g a = u}
  have haS : a ∈ S := ⟨1, H.one_mem, rfl⟩
  have hσa : σ a = b := by
    simp only [σ, Perm.mul_apply, swap_apply_of_ne_of_ne hac had, swap_apply_left]
  have hσb : σ b = a := by
    simp only [σ, Perm.mul_apply, swap_apply_of_ne_of_ne hbc hbd, swap_apply_right]
  have hσc : σ c = d_ := by
    simp only [σ, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne had.symm hbd.symm]
  have hσd : σ d_ = c := by
    simp only [σ, Perm.mul_apply, swap_apply_right, swap_apply_of_ne_of_ne hac.symm hbc.symm]
  have hdS : d_ ∈ S := ⟨X, hXH, by simp only [X, Perm.mul_apply, hσa, b, d_, permSum_inr, hX2z]⟩
  have hYb : Y b = a := by simp only [Y, Perm.mul_apply, b, permSum_inr, hY2z, hσb]
  have hbS : b ∈ S := ⟨Y⁻¹, H.inv_mem hYH, by rw [← hYb, perm_inv_apply]⟩
  have hcS : c ∈ S := by
    rcases hbS with ⟨g, hg, hga⟩
    exact ⟨X * g, H.mul_mem hXH hg, by
      simp only [Perm.mul_apply, hga, X, hσb, a, c, permSum_inl, hX1e]⟩
  have hS_H : ∀ g ∈ H, ∀ u ∈ S, g u ∈ S := fun g hg u ⟨g0, hg0, h0⟩ =>
    ⟨g * g0, H.mul_mem hg hg0, by simp [Perm.mul_apply, h0]⟩
  have hS_σ : ∀ u ∈ S, σ u ∈ S := fun u hu => by
    by_cases h1 : u = a
    · subst h1; simpa [hσa] using hbS
    · by_cases h2 : u = b
      · subst h2; simpa [hσb] using haS
      · by_cases h3 : u = c
        · subst h3; simpa [hσc] using hdS
        · by_cases h4 : u = d_
          · subst h4; simpa [hσd] using hcS
          · simpa [σ, Perm.mul_apply, swap_apply_of_ne_of_ne h3 h4,
              swap_apply_of_ne_of_ne h1 h2] using hu
  have hS_X0Y0 : ∀ g ∈ Subgroup.closure ({permSum X1 X2, permSum Y1 Y2} : Set (Perm (Fin (n1 + n2)))),
      (∀ u ∈ S, g u ∈ S) ∧ (∀ u ∈ S, g⁻¹ u ∈ S) := by
    intro g hg
    refine Subgroup.closure_induction
      (p := fun g _ => (∀ u ∈ S, g u ∈ S) ∧ (∀ u ∈ S, g⁻¹ u ∈ S)) ?_ ?_ ?_ ?_ hg
    · intro s hs; rcases hs with rfl | rfl
      · refine ⟨fun u hu => ?_, fun u hu => ?_⟩
        · have : permSum X1 X2 u = X (σ u) := by
            have : X * σ = permSum X1 X2 := by simp [X, mul_assoc, hσ_sq]
            rw [← this]; rfl
          rw [this]; exact hS_H X hXH _ (hS_σ u hu)
        · have : (permSum X1 X2)⁻¹ u = σ (X⁻¹ u) := by
            have : σ * X⁻¹ = (permSum X1 X2)⁻¹ :=
              eq_inv_of_mul_eq_one_right (by
                calc permSum X1 X2 * (σ * X⁻¹) = (permSum X1 X2 * σ) * X⁻¹ := by group
                  _ = X * X⁻¹ := rfl
                  _ = 1 := by simp)
            rw [← this]; rfl
          rw [this]; exact hS_σ _ (hS_H X⁻¹ (H.inv_mem hXH) u hu)
      · refine ⟨fun u hu => ?_, fun u hu => ?_⟩
        · have : permSum Y1 Y2 u = σ (Y u) := by
            have : σ * Y = permSum Y1 Y2 := by simp [Y, ← mul_assoc, hσ_sq]
            rw [← this]; rfl
          rw [this]; exact hS_σ _ (hS_H Y hYH u hu)
        · have : (permSum Y1 Y2)⁻¹ u = Y⁻¹ (σ u) := by
            have : Y⁻¹ * σ = (permSum Y1 Y2)⁻¹ :=
              eq_inv_of_mul_eq_one_right (by
                calc permSum Y1 Y2 * (Y⁻¹ * σ) = (σ * Y) * (Y⁻¹ * σ) := by simp [Y, ← mul_assoc, hσ_sq]
                  _ = σ * (Y * Y⁻¹) * σ := by group
                  _ = σ * σ := by simp
                  _ = 1 := hσ_sq)
            rw [← this]; rfl
          rw [this]; exact hS_H Y⁻¹ (H.inv_mem hYH) _ (hS_σ u hu)
    · exact ⟨fun _ hu => hu, fun _ hu => hu⟩
    · intro g1 g2 _ _ ih1 ih2
      exact ⟨fun u hu => ih1.1 _ (ih2.1 u hu),
        fun u hu => by simpa [mul_inv_rev, Perm.mul_apply] using ih2.2 _ (ih1.2 u hu)⟩
    · intro g1 _ ih; exact ⟨ih.2, by simpa using ih.1⟩
  have hl_in : ∀ g1 ∈ Subgroup.closure ({X1, Y1} : Set (Perm (Fin n1))),
      (∀ i : Fin n1, finSumFinEquiv (Sum.inl i) ∈ S → finSumFinEquiv (Sum.inl (g1 i)) ∈ S) ∧
      (∀ i : Fin n1, finSumFinEquiv (Sum.inl i) ∈ S → finSumFinEquiv (Sum.inl (g1⁻¹ i)) ∈ S) := by
    intro g1 hg1
    refine Subgroup.closure_induction
      (p := fun g1 _ =>
        (∀ i : Fin n1, finSumFinEquiv (Sum.inl i) ∈ S → finSumFinEquiv (Sum.inl (g1 i)) ∈ S) ∧
        (∀ i : Fin n1, finSumFinEquiv (Sum.inl i) ∈ S → finSumFinEquiv (Sum.inl (g1⁻¹ i)) ∈ S))
      ?_ ?_ ?_ ?_ hg1
    · intro s hs; rcases hs with hs | hs
      · rw [hs]
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · have h := (hS_X0Y0 (permSum X1 X2) (Subgroup.subset_closure (by simp))).1 _ hi
          rwa [permSum_inl] at h
        · have h := (hS_X0Y0 (permSum X1 X2) (Subgroup.subset_closure (by simp))).2 _ hi
          rwa [permSum_inv, permSum_inl] at h
      · rw [hs]
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · have h := (hS_X0Y0 (permSum Y1 Y2) (Subgroup.subset_closure (by simp))).1 _ hi
          rwa [permSum_inl] at h
        · have h := (hS_X0Y0 (permSum Y1 Y2) (Subgroup.subset_closure (by simp))).2 _ hi
          rwa [permSum_inv, permSum_inl] at h
    · exact ⟨fun _ hi => hi, fun _ hi => hi⟩
    · intro g1 g2 _ _ ih1 ih2
      exact ⟨fun i hi => ih1.1 _ (ih2.1 i hi),
        fun i hi => by simpa [mul_inv_rev, Perm.mul_apply] using ih2.2 _ (ih1.2 i hi)⟩
    · intro g1 _ ih; exact ⟨ih.2, by simpa using ih.1⟩
  have hr_in : ∀ g2 ∈ Subgroup.closure ({X2, Y2} : Set (Perm (Fin n2))),
      (∀ j : Fin n2, finSumFinEquiv (Sum.inr j) ∈ S → finSumFinEquiv (Sum.inr (g2 j)) ∈ S) ∧
      (∀ j : Fin n2, finSumFinEquiv (Sum.inr j) ∈ S → finSumFinEquiv (Sum.inr (g2⁻¹ j)) ∈ S) := by
    intro g2 hg2
    refine Subgroup.closure_induction
      (p := fun g2 _ =>
        (∀ j : Fin n2, finSumFinEquiv (Sum.inr j) ∈ S → finSumFinEquiv (Sum.inr (g2 j)) ∈ S) ∧
        (∀ j : Fin n2, finSumFinEquiv (Sum.inr j) ∈ S → finSumFinEquiv (Sum.inr (g2⁻¹ j)) ∈ S))
      ?_ ?_ ?_ ?_ hg2
    · intro s hs; rcases hs with hs | hs
      · rw [hs]
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · have h := (hS_X0Y0 (permSum X1 X2) (Subgroup.subset_closure (by simp))).1 _ hj
          rwa [permSum_inr] at h
        · have h := (hS_X0Y0 (permSum X1 X2) (Subgroup.subset_closure (by simp))).2 _ hj
          rwa [permSum_inv, permSum_inr] at h
      · rw [hs]
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · have h := (hS_X0Y0 (permSum Y1 Y2) (Subgroup.subset_closure (by simp))).1 _ hj
          rwa [permSum_inr] at h
        · have h := (hS_X0Y0 (permSum Y1 Y2) (Subgroup.subset_closure (by simp))).2 _ hj
          rwa [permSum_inv, permSum_inr] at h
    · exact ⟨fun _ hj => hj, fun _ hj => hj⟩
    · intro g1 g2 _ _ ih1 ih2
      exact ⟨fun j hj => ih1.1 _ (ih2.1 j hj),
        fun j hj => by simpa [mul_inv_rev, Perm.mul_apply] using ih2.2 _ (ih1.2 j hj)⟩
    · intro g1 _ ih; exact ⟨ih.2, by simpa using ih.1⟩
  have hall : ∀ u : Fin (n1 + n2), u ∈ S := fun u => by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective u
    rcases s with i | j
    · rcases htr1 e1' i with ⟨g1, hg1, hgi⟩
      exact hgi ▸ (hl_in g1 hg1).1 e1' haS
    · rcases htr2 z2' j with ⟨g2, hg2, hgj⟩
      exact hgj ▸ (hr_in g2 hg2).1 z2' hbS
  intro u v
  rcases hall u with ⟨g1, hg1, h1⟩
  rcases hall v with ⟨g2, hg2, h2⟩
  exact ⟨g2 * g1⁻¹, H.mul_mem hg2 (H.inv_mem hg1), by simp [Perm.mul_apply, ← h1, h2]⟩

/-- In a transitive single-non-digon constellation (`fullCycleType x = f ::ₘ replicate (d - f) 1`,
    `1 ≤ f`), any `(w, v)` edge `(y.SameCycle u ·, z.SameCycle u ·)` contains a dart on the `f`-cycle
    of `x`. -/
private lemma exists_r1_face_edge {d f w v : ℕ} {x y z : Perm (Fin d)} (u : Fin d)
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (hf1 : 1 ≤ f)
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    (hyu : oL y u = w) (hzu : oL z u = v) :
    ∃ e : Fin d, oL x e = f ∧ oL y e = w ∧ oL z e = v := by
  by_cases hf : f = 1
  · subst hf
    have hxu : oL x u = 1 := by
      have hmem := oL_mem_fullCycleType x u
      rw [hfx, Multiset.mem_cons, Multiset.mem_replicate] at hmem
      rcases hmem with h1 | ⟨_, h1⟩ <;> exact h1
    exact ⟨u, hxu, hyu, hzu⟩
  · by_contra hnone
    have hfix : ∀ e : Fin d, y.SameCycle u e → z.SameCycle u e → x e = e := by
      intro e hye hze
      have hne : oL x e ≠ f := fun hxe =>
        hnone ⟨e, hxe, (oL_of_sameCycle hye).symm.trans hyu, (oL_of_sameCycle hze).symm.trans hzu⟩
      have hmem := oL_mem_fullCycleType x e
      rw [hfx, Multiset.mem_cons, Multiset.mem_replicate] at hmem
      rcases hmem with h1 | ⟨_, h1⟩
      · exact absurd h1 hne
      · exact (oL_eq_one_iff x e).mp h1
    have hyz_of_fix : ∀ e : Fin d, x e = e → y (z e) = e := fun e hxe => by
      have h1 : x (y (z e)) = e := by
        have := congrArg (fun g : Perm (Fin d) => g e) hxyz
        simpa using this
      exact x.injective (h1.trans hxe.symm)
    have hzk : ∀ k : ℕ, y.SameCycle u ((z ^ k) u) := by
      intro k; induction k with
      | zero => exact Perm.SameCycle.refl y u
      | succ k ih =>
        have hze : z.SameCycle u ((z ^ k) u) := sameCycle_of_nat_pow rfl
        have hyze : y (z ((z ^ k) u)) = (z ^ k) u := hyz_of_fix _ (hfix _ ih hze)
        have hsc : y.SameCycle ((z ^ k) u) (z ((z ^ k) u)) :=
          (show y.SameCycle (z ((z ^ k) u)) ((z ^ k) u) from ⟨1, by simpa using hyze⟩).symm
        rw [pow_succ', Perm.mul_apply]
        exact ih.trans hsc
    have hS_fix : ∀ e : Fin d, z.SameCycle u e → x e = e := by
      intro e hze
      have hmem : e ∈ orbSet z u := mem_orbSet.mpr hze
      rw [(oL_pow_spec z u).2.2.2, Finset.mem_image] at hmem
      rcases hmem with ⟨k, _, rfl⟩
      exact hfix _ (hzk k) hze
    set S : Set (Fin d) := {e | z.SameCycle u e}
    have huS : u ∈ S := Perm.SameCycle.refl z u
    have hS_z : ∀ e ∈ S, z e ∈ S := fun e he => he.trans ⟨1, by simp⟩
    have hS_zi : ∀ e ∈ S, z⁻¹ e ∈ S := fun e he => he.trans ⟨-1, by simp⟩
    have hS_y : ∀ e ∈ S, y e ∈ S := fun e he => by
      have h1 : y (z (z⁻¹ e)) = z⁻¹ e := hyz_of_fix _ (hS_fix _ (hS_zi e he))
      rw [perm_apply_inv] at h1
      rw [h1]; exact hS_zi e he
    have hS_yi : ∀ e ∈ S, y⁻¹ e ∈ S := fun e he => by
      have h1 : y (z e) = e := hyz_of_fix _ (hS_fix _ he)
      have h2 : y⁻¹ e = z e := y.injective (by rw [perm_apply_inv, h1])
      rw [h2]; exact hS_z e he
    have hS_yz : ∀ g ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        (∀ e ∈ S, g e ∈ S) ∧ (∀ e ∈ S, g⁻¹ e ∈ S) := by
      intro g hg
      refine Subgroup.closure_induction
        (p := fun g _ => (∀ e ∈ S, g e ∈ S) ∧ (∀ e ∈ S, g⁻¹ e ∈ S)) ?_ ?_ ?_ ?_ hg
      · intro s hs; rcases hs with hs | hs
        · rw [hs]; exact ⟨hS_y, hS_yi⟩
        · rw [hs]; exact ⟨hS_z, hS_zi⟩
      · exact ⟨fun _ he => he, fun _ he => he⟩
      · intro g1 g2 _ _ ih1 ih2
        exact ⟨fun e he => ih1.1 _ (ih2.1 e he),
          fun e he => by simpa [mul_inv_rev, Perm.mul_apply] using ih2.2 _ (ih1.2 e he)⟩
      · intro g1 _ ih; exact ⟨ih.2, by simpa using ih.1⟩
    rw [transitive_iff_yz hxyz] at htr
    have hall : ∀ e : Fin d, x e = e := fun e => by
      rcases htr u e with ⟨g, hg, hgu⟩
      exact hS_fix e (hgu ▸ (hS_yz g hg).1 u huS)
    have hf_mem : f ∈ fullCycleType x := by rw [hfx]; exact Multiset.mem_cons_self _ _
    rcases exists_mem_oL_of_mem_fullCycleType hf_mem with ⟨g, hg⟩
    have hg1 : oL x g = 1 := (oL_eq_one_iff x g).mpr (hall g)
    omega

/-- Group reversal identity: if `a * b * c = 1` then `a⁻¹ * b⁻¹ * (b * c⁻¹ * b⁻¹) = 1`. -/
private lemma triple_rev {G : Type*} [Group G] {a b c : G} (h : a * b * c = 1) :
    a⁻¹ * b⁻¹ * (b * c⁻¹ * b⁻¹) = 1 := by
  have h1 : a⁻¹ * c⁻¹ * b⁻¹ = 1 := by
    have hbc : b * c = a⁻¹ := eq_inv_of_mul_eq_one_right (by rwa [← mul_assoc])
    have h2 : b * c * a = 1 := by rw [hbc, inv_mul_cancel]
    have h3 : (b * c * a)⁻¹ = 1 := by rw [h2, inv_one]
    simpa [mul_inv_rev, mul_assoc] using h3
  calc a⁻¹ * b⁻¹ * (b * c⁻¹ * b⁻¹) = a⁻¹ * c⁻¹ * b⁻¹ := by group
    _ = 1 := h1

/-- 2-`y`-split disjoint-`z` gluing (`glue_2y_opB`): glues `M1` (`HasR1Edge` of degree `d1 - 1`)
    and `M2` (`HasR1Edge` of degree `d2 - 1`) by applying `lift_opB_prev` to both (reversing `M1`
    via `(x1'⁻¹, y1'⁻¹, y1' * z1'⁻¹ * y1'⁻¹)` so `X1(e1) = 0_1` while `X2(0_2) = e2`) and applying
    the two disjoint swaps `(e1, 0_2)` and `(0_1, e2)` on `(x, y)`, keeping `z = C1 + C2` disjoint! -/
private lemma glue_2y_opB {d₁ d₂ p q w w' v₁ v₂ : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hw2 : 2 ≤ w) (hw'2 : 2 ≤ w') (hv1 : 2 ≤ v₁) (hv2 : 2 ≤ v₂)
    (hp1 : p ≤ d₁) (hq1 : q ≤ d₂)
    (ht₁ : HasR1Edge (d₁ - 1) (p - 1) ((w - 1) ::ₘ b₁') ((v₁ - 1) ::ₘ c₁') (w - 1) (v₁ - 1))
    (ht₂ : HasR1Edge (d₂ - 1) (q - 1) ((w' - 1) ::ₘ b₂') ((v₂ - 1) ::ₘ c₂') (w' - 1) (v₂ - 1)) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate ((d₁ - p) + (d₂ - q)) 1 ∧
      fullCycleType y = w ::ₘ w' ::ₘ (b₁' + b₂') ∧
      fullCycleType z = v₁ ::ₘ v₂ ::ₘ (c₁' + c₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht₁ with ⟨x1, y1, z1, u1, hxyz1, htr1, hfx1, hfy1, hfz1, hyu1, hzu1⟩
  rcases exists_r1_face_edge u1 hxyz1 htr1 (by omega) hfx1 hyu1 hzu1 with ⟨e1, hxe1, hye1, hze1⟩
  rcases ht₂ with ⟨x2, y2, z2, u2, hxyz2, htr2, hfx2, hfy2, hfz2, hyu2, hzu2⟩
  rcases exists_r1_face_edge u2 hxyz2 htr2 (by omega) hfx2 hyu2 hzu2 with ⟨e2, hxe2, hye2, hze2⟩
  rcases lift_opB_prev hxyz1 htr1 e1 with
    ⟨hxyz1a, htr1a, hfx1a, hfy1a, hfz1a, hx1a_0, hy1a_0, hoLx1a, hoLy1a⟩
  set x1a : Perm (Fin (d₁ - 1 + 1)) := swap e1.succ (0 : Fin (d₁ - 1 + 1)) * ext0 x1
  set y1a : Perm (Fin (d₁ - 1 + 1)) := ext0 y1
  set z1a : Perm (Fin (d₁ - 1 + 1)) := ext0 z1 * swap e1.succ (0 : Fin (d₁ - 1 + 1))
  set X1 := x1a⁻¹
  set Y1 := y1a⁻¹
  set Z1 := y1a * z1a⁻¹ * y1a⁻¹
  have hXYZ1 : X1 * Y1 * Z1 = 1 := triple_rev hxyz1a
  have hX1_e1 : X1 e1.succ = 0 := by
    dsimp only [X1]; rw [← hx1a_0]; exact perm_inv_apply x1a 0
  have hY1_0 : Y1 0 = 0 := by
    dsimp only [Y1]; exact y1a.injective (by rw [perm_apply_inv, hy1a_0])
  have htr_X1 : Transitive X1 Y1 Z1 := by
    rw [transitive_iff_xy hXYZ1]
    rw [transitive_iff_xy hxyz1a] at htr1a
    have hle : Subgroup.closure ({x1a, y1a} : Set (Perm (Fin (d₁ - 1 + 1)))) ≤
        Subgroup.closure ({X1, Y1} : Set (Perm (Fin (d₁ - 1 + 1)))) := by
      rw [Subgroup.closure_le]
      intro s hs; rcases hs with hs | hs
      · rw [hs]
        have : x1a = X1⁻¹ := by simp [X1]
        rw [this]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · rw [hs]
        have : y1a = Y1⁻¹ := by simp [Y1]
        rw [this]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j; rcases htr1a i j with ⟨g, hg, hgi⟩; exact ⟨g, hle hg, hgi⟩
  rcases lift_opB_prev hxyz2 htr2 e2 with
    ⟨hXYZ2, htr2a, hfx2a, hfy2a, hfz2a, hX2_0, hY2_0, hoLX2, hoLY2⟩
  set X2 : Perm (Fin (d₂ - 1 + 1)) := swap e2.succ (0 : Fin (d₂ - 1 + 1)) * ext0 x2
  set Y2 : Perm (Fin (d₂ - 1 + 1)) := ext0 y2
  set Z2 : Perm (Fin (d₂ - 1 + 1)) := ext0 z2 * swap e2.succ (0 : Fin (d₂ - 1 + 1))
  let n1 := d₁ - 1 + 1
  let n2 := d₂ - 1 + 1
  set a : Fin (n1 + n2) := finSumFinEquiv (Sum.inl e1.succ)
  set c : Fin (n1 + n2) := finSumFinEquiv (Sum.inl 0)
  set b : Fin (n1 + n2) := finSumFinEquiv (Sum.inr 0)
  set d_ : Fin (n1 + n2) := finSumFinEquiv (Sum.inr e2.succ)
  set σ : Perm (Fin (n1 + n2)) := swap a b * swap c d_
  set X := permSum X1 X2 * σ
  set Y := σ * permSum Y1 Y2
  set Z := permSum Z1 Z2
  have hab : a ≠ b := fun h => by have := finSumFinEquiv.injective h; simp at this
  have hac : a ≠ c := fun h => by have := finSumFinEquiv.injective h; simp [Fin.succ_ne_zero] at this
  have had : a ≠ d_ := fun h => by have := finSumFinEquiv.injective h; simp at this
  have hbc : b ≠ c := fun h => by have := finSumFinEquiv.injective h; simp at this
  have hbd : b ≠ d_ := fun h => by
    have := finSumFinEquiv.injective h
    simp only [Sum.inr.injEq] at this
    exact Fin.succ_ne_zero e2 this.symm
  have hcomm_sw : swap a b * swap c d_ = swap c d_ * swap a b :=
    Equiv.Perm.Disjoint.commute (by
      rw [Equiv.Perm.disjoint_iff_eq_or_eq]; intro x
      by_cases h1 : x = a
      · subst h1; right; exact swap_apply_of_ne_of_ne hac had
      · by_cases h2 : x = b
        · subst h2; right; exact swap_apply_of_ne_of_ne hbc hbd
        · left; exact swap_apply_of_ne_of_ne h1 h2)
  have hσ_sq : σ * σ = 1 := by
    calc σ * σ = swap a b * (swap c d_ * swap a b) * swap c d_ := by dsimp only [σ]; group
      _ = swap a b * (swap a b * swap c d_) * swap c d_ := by rw [← hcomm_sw]
      _ = (swap a b * swap a b) * (swap c d_ * swap c d_) := by group
      _ = 1 := by simp
  have hXYZ : X * Y * Z = 1 := by
    calc X * Y * Z = permSum X1 X2 * (σ * σ) * permSum Y1 Y2 * permSum Z1 Z2 := by
          dsimp only [X, Y, Z]; group
      _ = permSum X1 X2 * permSum Y1 Y2 * permSum Z1 Z2 := by rw [hσ_sq, mul_one]
      _ = permSum (X1 * Y1 * Z1) (X2 * Y2 * Z2) := by rw [← permSum_mul, ← permSum_mul]
      _ = 1 := by rw [hXYZ1, hXYZ2, permSum_one]
  have hfx1_exact : fullCycleType X1 = p ::ₘ Multiset.replicate (d₁ - p) 1 := by
    rw [show fullCycleType X1 = fullCycleType x1a from fullCycleType_inv x1a]
    rw [hfx1, hxe1, show p - 1 + 1 = p by clear * - hp2; omega,
      show d₁ - 1 - (p - 1) = d₁ - p by clear * - hp2 hp1; omega] at hfx1a
    exact add_right_cancel (b := {p - 1}) (by
      rw [hfx1a]; simp only [← Multiset.singleton_add]; abel)
  have hfy1_exact : fullCycleType Y1 = 1 ::ₘ (w - 1) ::ₘ b₁' := by
    rw [show fullCycleType Y1 = fullCycleType y1a from fullCycleType_inv y1a, hfy1a, hfy1]
    simp only [← Multiset.singleton_add]; abel
  have hfz1_exact : fullCycleType Z1 = v₁ ::ₘ c₁' := by
    rw [show fullCycleType Z1 = fullCycleType z1a⁻¹ from fullCycleType_conj z1a⁻¹ y1a,
      fullCycleType_inv]
    rw [hfz1, hze1, show v₁ - 1 + 1 = v₁ by clear * - hv1; omega] at hfz1a
    exact add_right_cancel (b := {v₁ - 1}) (by
      rw [hfz1a]; simp only [← Multiset.singleton_add]; abel)
  have hfx2_exact : fullCycleType X2 = q ::ₘ Multiset.replicate (d₂ - q) 1 := by
    rw [hfx2, hxe2, show q - 1 + 1 = q by clear * - hq2; omega,
      show d₂ - 1 - (q - 1) = d₂ - q by clear * - hq2 hq1; omega] at hfx2a
    exact add_right_cancel (b := {q - 1}) (by
      rw [hfx2a]; simp only [← Multiset.singleton_add]; abel)
  have hfy2_exact : fullCycleType Y2 = 1 ::ₘ (w' - 1) ::ₘ b₂' := by
    rw [hfy2a, hfy2]
    simp only [← Multiset.singleton_add]; abel
  have hfz2_exact : fullCycleType Z2 = v₂ ::ₘ c₂' := by
    rw [hfz2, hze2, show v₂ - 1 + 1 = v₂ by clear * - hv2; omega] at hfz2a
    exact add_right_cancel (b := {v₂ - 1}) (by
      rw [hfz2a]; simp only [← Multiset.singleton_add]; abel)
  have hFZ : fullCycleType Z = v₁ ::ₘ v₂ ::ₘ (c₁' + c₂') := by
    rw [show Z = permSum Z1 Z2 from rfl, permSum_fullCycleType, hfz1_exact, hfz2_exact]
    simp only [← Multiset.singleton_add]; abel
  have hFY : fullCycleType Y = w ::ₘ w' ::ₘ (b₁' + b₂') := by
    set Y0 := permSum Y1 Y2
    set Ym := swap c d_ * Y0
    have hoL_Y1_0 : oL Y1 0 = 1 := (oL_eq_one_iff Y1 0).mpr hY1_0
    have hoL_Y1_e : oL Y1 e1.succ = w - 1 := by
      rw [show oL Y1 e1.succ = oL y1a e1.succ from oL_inv y1a e1.succ, hoLy1a, hye1]
    have hoL_Y2_e : oL Y2 e2.succ = w' - 1 := by rw [hoLY2, hye2]
    have hm1 := fullCycleType_swap_mul Y0 (permSum_not_sameCycle_lr Y1 Y2 0 e2.succ)
    rw [permSum_fullCycleType, hfy1_exact, hfy2_exact,
      permSum_oL_inl Y1 Y2 0, permSum_oL_inr Y1 Y2 e2.succ, hoL_Y1_0, hoL_Y2_e,
      show 1 + (w' - 1) = w' by clear * - hw'2; omega] at hm1
    have hFYm : fullCycleType Ym = w' ::ₘ 1 ::ₘ (w - 1) ::ₘ (b₁' + b₂') :=
      add_right_cancel (b := {1, w' - 1}) (by
        dsimp only [Ym]; rw [hm1]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)
    have hYm_b : Ym b = b := by
      simp only [Ym, Y0, b, Perm.mul_apply, permSum_inr, hY2_0]
      exact swap_apply_of_ne_of_ne hbc hbd
    have hns_ab : ¬ Ym.SameCycle a b := fun hsc => by
      rcases hsc.symm with ⟨n, hn⟩
      have hYm_bi : Ym⁻¹ b = b := Ym.injective (by rw [perm_apply_inv, hYm_b])
      have hfix : ∀ t : ℤ, (Ym ^ t) b = b := fun t => by
        induction t using Int.induction_on with
        | zero => rfl
        | succ t ih => rw [zpow_add_one, Perm.mul_apply, hYm_b, ih]
        | pred t ih => rw [zpow_sub_one, Perm.mul_apply, hYm_bi, ih]
      exact hab ((hfix n).symm.trans hn).symm
    have hns_ac : ¬ Y0.SameCycle a c := fun hsc => by
      rcases hsc.symm with ⟨n, hn⟩
      have hY0c : Y0 c = c := by simp only [Y0, c, permSum_inl, hY1_0]
      have hY0ci : Y0⁻¹ c = c := Y0.injective (by rw [perm_apply_inv, hY0c])
      have hfix : ∀ t : ℤ, (Y0 ^ t) c = c := fun t => by
        induction t using Int.induction_on with
        | zero => rfl
        | succ t ih => rw [zpow_add_one, Perm.mul_apply, hY0c, ih]
        | pred t ih => rw [zpow_sub_one, Perm.mul_apply, hY0ci, ih]
      exact hac ((hfix n).symm.trans hn).symm
    have hoL_Ym_a : oL Ym a = w - 1 := by
      rw [show oL Ym a = oL Y0 a from oL_swap_mul_other Y0 (fun h => hns_ac h.symm)
          (fun h => permSum_not_sameCycle_lr Y1 Y2 e1.succ e2.succ h.symm),
        permSum_oL_inl Y1 Y2 e1.succ, hoL_Y1_e]
    have hm2 := fullCycleType_swap_mul Ym hns_ab
    rw [show swap a b * Ym = Y by dsimp only [Y, Ym, Y0, σ]; group,
      hFYm, hoL_Ym_a, (oL_eq_one_iff Ym b).mpr hYm_b, show w - 1 + 1 = w by clear * - hw2; omega] at hm2
    exact add_right_cancel (b := {w - 1, 1}) (by
      rw [hm2]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel)
  have hoL_X1_0 : oL X1 0 = p := by
    rw [show oL X1 0 = oL x1a 0 from oL_inv x1a 0, hoLx1a, hxe1]; clear * - hp2; omega
  have hoL_X2_0 : oL X2 0 = q := by rw [hoLX2, hxe2]; clear * - hq2; omega
  have hFX : fullCycleType X = p ::ₘ q ::ₘ Multiset.replicate ((d₁ - p) + (d₂ - q)) 1 :=
    glue_2y_opB_x_cycle X1 X2 e1.succ 0 e2.succ 0 hp2 hq2 (Fin.succ_ne_zero e1) (Fin.succ_ne_zero e2)
      hX1_e1 hX2_0 hoL_X1_0 hoL_X2_0 hfx1_exact hfx2_exact
  have hTR : Transitive X Y Z :=
    glue_2y_opB_trans (Fin.succ_ne_zero e1) (Fin.succ_ne_zero e2) hXYZ1 htr_X1 hXYZ2 htr2a
      hX1_e1 hX2_0 hY2_0
  exact realizable_cast (show n1 + n2 = d₁ + d₂ by clear * - hp2 hp1 hq2 hq1; omega)
    ⟨X, Y, Z, hFX, hFY, hFZ, hXYZ, hTR⟩

/-- Higher-genus `r = 2` constellation with optional `(p,p)`, `(q,q)`, and `(p,q)` `y`-corners. -/
private def HasR2Corners (d p q : ℕ) (b c : Multiset ℕ) (hpp hqq hpq : Bool) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g₁ g₂ : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL x g₁ = p ∧ oL x g₂ = q ∧ ¬ x.SameCycle g₁ g₂ ∧
    (hpp = true → ∃ u : Fin d, y u ≠ u ∧ x.SameCycle g₁ u ∧ x.SameCycle g₁ (y u)) ∧
    (hqq = true → ∃ u : Fin d, y u ≠ u ∧ x.SameCycle g₂ u ∧ x.SameCycle g₂ (y u)) ∧
    (hpq = true → ∃ u : Fin d, y u ≠ u ∧ x.SameCycle g₁ u ∧ x.SameCycle g₂ (y u))

private lemma hasR2Corners_to_realizable {d p q : ℕ} {b c : Multiset ℕ} {hpp hqq hpq : Bool}
    (h : HasR2Corners d p q b c hpp hqq hpq) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, _, hxyz, htr, hfx, hfy, hfz, _⟩
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

private lemma hasR2Corners_cast {d d' p p' q q' : ℕ} {b b' c c' : Multiset ℕ}
    {hpp hqq hpq : Bool} (hd : d = d') (hp : p = p') (hq : q = q')
    (hb : b = b') (hc : c = c') (h : HasR2Corners d p q b c hpp hqq hpq) :
    HasR2Corners d' p' q' b' c' hpp hqq hpq := by
  subst hd; subst hp; subst hq; subst hb; subst hc; exact h

/-- Merging two disjoint cycles of `p` via `p * swap s t` only coarsens orbits. -/
private lemma sameCycle_mul_swap_imp {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {s t i j : α} (hst : ¬ p.SameCycle s t) (hij : p.SameCycle i j) :
    (p * swap s t).SameCycle i j := by
  by_cases hs : p.SameCycle s i
  · exact ((sameCycle_mul_swap p hst i).mpr (Or.inl hs)).symm.trans
      ((sameCycle_mul_swap p hst j).mpr (Or.inl (hs.trans hij)))
  · by_cases ht : p.SameCycle t i
    · exact ((sameCycle_mul_swap p hst i).mpr (Or.inr ht)).symm.trans
        ((sameCycle_mul_swap p hst j).mpr (Or.inr (ht.trans hij)))
    · exact (sameCycle_mul_swap_other p hs ht).mpr hij

/-- Core `y`-disjoint `z`-disjoint block insertion (`insert_block_yz_core`). -/
private lemma insert_block_yz_core {d m : ℕ}
    {x y z : Perm (Fin d)} {x₀ y₀ z₀ : Perm (Fin m)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hxyz₀ : x₀ * y₀ * z₀ = 1) (htr₀ : Transitive x₀ y₀ z₀)
    (u : Fin d) (hu : y u ≠ u)
    (a₀ : Fin m) (ha₀ : y₀ a₀ ≠ a₀) (hnx₀ : ¬ x₀.SameCycle a₀ (y₀ a₀)) :
    let u' : Fin (d + m) := finSumFinEquiv (Sum.inl u)
    let v' : Fin (d + m) := finSumFinEquiv (Sum.inl (y u))
    let a : Fin (d + m) := finSumFinEquiv (Sum.inr a₀)
    let b : Fin (d + m) := finSumFinEquiv (Sum.inr (y₀ a₀))
    let x' := swap u' a * permSum x x₀ * swap v' b
    let y' := permSum y y₀
    let z' := swap u' a * permSum z z₀ * swap u' a
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType y' = fullCycleType y + fullCycleType y₀ ∧
    fullCycleType z' = fullCycleType z + fullCycleType z₀ ∧
    (∀ w₁ w₂ : Fin d, x'.SameCycle (finSumFinEquiv (Sum.inl w₁)) (finSumFinEquiv (Sum.inl w₂)) ↔
      x.SameCycle w₁ w₂) ∧
    (∀ w : Fin d, oL x' (finSumFinEquiv (Sum.inl w)) =
      oL (permSum x x₀ * swap u' a * swap v' b) (finSumFinEquiv (Sum.inl w))) ∧
    fullCycleType x' = fullCycleType (permSum x x₀ * swap u' a * swap v' b) := by
  intro u' v' a b x' y' z'
  have huv' : u' ≠ v' := fun h => hu (by
    have := finSumFinEquiv.injective h; simp only [Sum.inl.injEq] at this; exact this.symm)
  have hab : a ≠ b := fun h => ha₀ (by
    have := finSumFinEquiv.injective h; simp only [Sum.inr.injEq] at this; exact this.symm)
  have hua : u' ≠ a := fun h => by have := finSumFinEquiv.injective h; simp at this
  have hub : u' ≠ b := fun h => by have := finSumFinEquiv.injective h; simp at this
  have hva : v' ≠ a := fun h => by have := finSumFinEquiv.injective h; simp at this
  have hcomm : swap v' b * swap u' a = swap u' a * swap v' b :=
    Equiv.Perm.Disjoint.commute (by
      rw [Equiv.Perm.disjoint_iff_eq_or_eq]; intro w
      by_cases h1 : w = v'
      · subst h1; right; exact swap_apply_of_ne_of_ne huv'.symm hva
      · by_cases h2 : w = b
        · subst h2; right; exact swap_apply_of_ne_of_ne hub.symm hab.symm
        · left; exact swap_apply_of_ne_of_ne h1 h2)
  have hy_conj : swap v' b * y' = y' * swap u' a := by
    apply Equiv.ext; intro w
    obtain ⟨w, rfl⟩ := finSumFinEquiv.surjective w
    cases w with
    | inl i =>
      simp only [Perm.mul_apply, y', permSum_inl]
      by_cases hi : i = u
      · subst hi
        change swap v' b v' = permSum y y₀ (swap u' a u')
        rw [swap_apply_left, swap_apply_left]; exact (permSum_inr y y₀ a₀).symm
      · have hne_u : finSumFinEquiv (Sum.inl i) ≠ u' := fun h => hi (by
          have := finSumFinEquiv.injective h; simp only [Sum.inl.injEq] at this; exact this)
        have hne_a : finSumFinEquiv (Sum.inl i) ≠ a := fun h => by
          have := finSumFinEquiv.injective h; simp at this
        have hne_v : finSumFinEquiv (Sum.inl (y i)) ≠ v' := fun h => hi (y.injective (by
          have := finSumFinEquiv.injective h; simp only [Sum.inl.injEq] at this; exact this))
        have hne_b : finSumFinEquiv (Sum.inl (y i)) ≠ b := fun h => by
          have := finSumFinEquiv.injective h; simp at this
        rw [swap_apply_of_ne_of_ne hne_v hne_b, swap_apply_of_ne_of_ne hne_u hne_a, permSum_inl]
    | inr j =>
      simp only [Perm.mul_apply, y', permSum_inr]
      by_cases hj : j = a₀
      · subst hj
        change swap v' b b = permSum y y₀ (swap u' a a)
        rw [swap_apply_right, swap_apply_right]; exact (permSum_inl y y₀ u).symm
      · have hne_a : finSumFinEquiv (Sum.inr j) ≠ a := fun h => hj (by
          have := finSumFinEquiv.injective h; simp only [Sum.inr.injEq] at this; exact this)
        have hne_u : finSumFinEquiv (Sum.inr j) ≠ u' := fun h => by
          have := finSumFinEquiv.injective h; simp at this
        have hne_b : finSumFinEquiv (Sum.inr (y₀ j)) ≠ b := fun h => hj (y₀.injective (by
          have := finSumFinEquiv.injective h; simp only [Sum.inr.injEq] at this; exact this))
        have hne_v : finSumFinEquiv (Sum.inr (y₀ j)) ≠ v' := fun h => by
          have := finSumFinEquiv.injective h; simp at this
        rw [swap_apply_of_ne_of_ne hne_v hne_b, swap_apply_of_ne_of_ne hne_u hne_a, permSum_inr]
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z'
        = swap u' a * permSum x x₀ * (swap v' b * y') * (swap u' a * permSum z z₀ * swap u' a) := by
          dsimp only [x', z']; group
      _ = swap u' a * permSum x x₀ * (y' * swap u' a) * (swap u' a * permSum z z₀ * swap u' a) := by
          rw [hy_conj]
      _ = swap u' a * permSum x x₀ * y' * (swap u' a * swap u' a) * permSum z z₀ * swap u' a := by
          group
      _ = swap u' a * (permSum x x₀ * permSum y y₀ * permSum z z₀) * swap u' a := by
          rw [swap_mul_self, mul_one]; dsimp only [y']; group
      _ = swap u' a * permSum (x * y * z) (x₀ * y₀ * z₀) * swap u' a := by
          rw [permSum_mul, permSum_mul]
      _ = 1 := by rw [hxyz, hxyz₀, permSum_one, mul_one, swap_mul_self]
  set X0 := permSum x x₀
  set X1 := X0 * swap u' a
  set X2 := X1 * swap v' b
  have hx'_conj : x' = swap u' a * X2 * (swap u' a)⁻¹ := by
    simp only [x', X2, X1, X0, swap_inv]
    calc swap u' a * permSum x x₀ * swap v' b
        = swap u' a * permSum x x₀ * swap v' b * (swap u' a * swap u' a) := by
          rw [swap_mul_self, mul_one]
      _ = swap u' a * permSum x x₀ * (swap v' b * swap u' a) * swap u' a := by group
      _ = swap u' a * (permSum x x₀ * swap u' a * swap v' b) * swap u' a := by
          rw [hcomm]; group
  have hns_ua : ¬ X0.SameCycle u' a := permSum_not_sameCycle_lr x x₀ u a₀
  have hnb_u : ¬ X0.SameCycle u' b := permSum_not_sameCycle_lr x x₀ u (y₀ a₀)
  have hnb_a : ¬ X0.SameCycle a b := fun h => hnx₀ ((permSum_sameCycle_inr x x₀ a₀ (y₀ a₀)).mp h)
  have hns_X1_vb : ¬ X1.SameCycle v' b := by
    intro hsc
    have hsc0 := (sameCycle_mul_swap_other X0 hnb_u hnb_a (y := v')).mp hsc.symm
    exact permSum_not_sameCycle_lr x x₀ (y u) (y₀ a₀) hsc0.symm
  have hsc_X2_ua : X2.SameCycle u' a :=
    sameCycle_mul_swap_imp X1 hns_X1_vb ((sameCycle_mul_swap X0 hns_ua a).mpr (Or.inr (Perm.SameCycle.refl _ a)))
  have hsc_X2_inl : ∀ w₁ w₂ : Fin d,
      X2.SameCycle (finSumFinEquiv (Sum.inl w₁)) (finSumFinEquiv (Sum.inl w₂)) ↔ x.SameCycle w₁ w₂ := by
    intro w₁ w₂
    have hX1_inl : ∀ i j : Fin d,
        X1.SameCycle (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) ↔ x.SameCycle i j := by
      intro i j
      by_cases hi : X0.SameCycle u' (finSumFinEquiv (Sum.inl i))
      · have hi1 : X1.SameCycle u' (finSumFinEquiv (Sum.inl i)) :=
          (sameCycle_mul_swap X0 hns_ua _).mpr (Or.inl hi)
        constructor
        · intro h
          rcases (sameCycle_mul_swap X0 hns_ua _).mp (hi1.trans h) with hj | hja
          · exact ((permSum_sameCycle_inl x x₀ u i).mp hi).symm.trans ((permSum_sameCycle_inl x x₀ u j).mp hj)
          · exact False.elim (permSum_not_sameCycle_lr x x₀ j a₀ hja.symm)
        · intro hij
          exact hi1.symm.trans ((sameCycle_mul_swap X0 hns_ua _).mpr (Or.inl (hi.trans ((permSum_sameCycle_inl x x₀ i j).mpr hij))))
      · have hna : ¬ X0.SameCycle a (finSumFinEquiv (Sum.inl i)) :=
          fun h => permSum_not_sameCycle_lr x x₀ i a₀ h.symm
        rw [sameCycle_mul_swap_other X0 hi hna, permSum_sameCycle_inl]
    by_cases hv : X1.SameCycle v' (finSumFinEquiv (Sum.inl w₁))
    · have hv2 : X2.SameCycle v' (finSumFinEquiv (Sum.inl w₁)) :=
        (sameCycle_mul_swap X1 hns_X1_vb _).mpr (Or.inl hv)
      constructor
      · intro h
        rcases (sameCycle_mul_swap X1 hns_X1_vb _).mp (hv2.trans h) with h2 | h2b
        · exact ((hX1_inl (y u) w₁).mp hv).symm.trans ((hX1_inl (y u) w₂).mp h2)
        · exact False.elim (permSum_not_sameCycle_lr x x₀ w₂ (y₀ a₀)
            ((sameCycle_mul_swap_other X0 hnb_u hnb_a).mp h2b).symm)
      · intro h12
        exact hv2.symm.trans ((sameCycle_mul_swap X1 hns_X1_vb _).mpr (Or.inl (hv.trans ((hX1_inl w₁ w₂).mpr h12))))
    · have hnb : ¬ X1.SameCycle b (finSumFinEquiv (Sum.inl w₁)) := fun h =>
        permSum_not_sameCycle_lr x x₀ w₁ (y₀ a₀) ((sameCycle_mul_swap_other X0 hnb_u hnb_a).mp h).symm
      rw [sameCycle_mul_swap_other X1 hv hnb, hX1_inl]
  have hconj_iff : ∀ p q : Fin (d + m), x'.SameCycle p q ↔ X2.SameCycle (swap u' a p) (swap u' a q) := by
    intro p q; rw [hx'_conj]
    simpa only [swap_apply_self] using arc_sameCycle_conj_iff X2 (swap u' a) (swap u' a p) (swap u' a q)
  have hrew_inl : ∀ w : Fin d,
      X2.SameCycle (swap u' a (finSumFinEquiv (Sum.inl w))) (finSumFinEquiv (Sum.inl w)) := by
    intro w
    by_cases hw : w = u
    · subst hw; change X2.SameCycle (swap u' a u') u'; rw [swap_apply_left]; exact hsc_X2_ua.symm
    · have h1 : finSumFinEquiv (Sum.inl w) ≠ u' := fun h => hw (by
        have := finSumFinEquiv.injective h; simp only [Sum.inl.injEq] at this; exact this)
      have h2 : finSumFinEquiv (Sum.inl w) ≠ a := fun h => by
        have := finSumFinEquiv.injective h; simp at this
      rw [swap_apply_of_ne_of_ne h1 h2]
  have hrew_inr : ∀ w : Fin m,
      X2.SameCycle (swap u' a (finSumFinEquiv (Sum.inr w))) (finSumFinEquiv (Sum.inr w)) := by
    intro w
    by_cases hw : w = a₀
    · subst hw; change X2.SameCycle (swap u' a a) a; rw [swap_apply_right]; exact hsc_X2_ua
    · have h1 : finSumFinEquiv (Sum.inr w) ≠ u' := fun h => by
        have := finSumFinEquiv.injective h; simp at this
      have h2 : finSumFinEquiv (Sum.inr w) ≠ a := fun h => hw (by
        have := finSumFinEquiv.injective h; simp only [Sum.inr.injEq] at this; exact this)
      rw [swap_apply_of_ne_of_ne h1 h2]
  have hsc_inl : ∀ w₁ w₂ : Fin d,
      x'.SameCycle (finSumFinEquiv (Sum.inl w₁)) (finSumFinEquiv (Sum.inl w₂)) ↔ x.SameCycle w₁ w₂ := by
    intro w₁ w₂; rw [hconj_iff]
    constructor
    · intro h; exact (hsc_X2_inl w₁ w₂).mp ((hrew_inl w₁).symm.trans (h.trans (hrew_inl w₂)))
    · intro h; exact (hrew_inl w₁).trans (((hsc_X2_inl w₁ w₂).mpr h).trans (hrew_inl w₂).symm)
  have hoL_inl : ∀ w : Fin d,
      oL x' (finSumFinEquiv (Sum.inl w)) = oL X2 (finSumFinEquiv (Sum.inl w)) := by
    intro w
    have h1 := arc_oL_conj X2 (swap u' a) (swap u' a (finSumFinEquiv (Sum.inl w)))
    rw [swap_apply_self, ← hx'_conj] at h1
    rw [h1]; exact oL_of_sameCycle (hrew_inl w)
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_xy hxyz']
    set H := Subgroup.closure ({x', y'} : Set (Perm (Fin (d + m))))
    have hxH : x' ∈ H := Subgroup.subset_closure (by simp)
    have hyH : y' ∈ H := Subgroup.subset_closure (by simp)
    have hpow_x : ∀ (p q : Fin (d + m)), x'.SameCycle p q → ∃ g ∈ H, g p = q := by
      rintro p q ⟨k, rfl⟩; exact ⟨x' ^ k, H.zpow_mem hxH k, rfl⟩
    have hreach_inl : ∀ i : Fin d, ∃ g ∈ H, g u' = finSumFinEquiv (Sum.inl i) := by
      have hsub : ∀ g ∈ Subgroup.closure ({x, y} : Set (Perm (Fin d))),
          ∀ i : Fin d, ∃ h ∈ H, h (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (g i)) := by
        intro g hg
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
        · intro s hs i; rcases hs with hs | hs
          · rw [hs]; exact hpow_x _ _ ((hsc_inl i (x i)).mpr ⟨1, by simp⟩)
          · rw [hs]; exact ⟨y', hyH, permSum_inl y y₀ i⟩
        · intro i; exact ⟨1, H.one_mem, rfl⟩
        · intro g₁ g₂ _ _ ih1 ih2 i
          rcases ih2 i with ⟨h2, hh2, eh2⟩
          rcases ih1 (g₂ i) with ⟨h1, hh1, eh1⟩
          exact ⟨h1 * h2, H.mul_mem hh1 hh2, by simp only [Perm.mul_apply, eh2, eh1]⟩
        · intro g₁ _ ih i
          rcases ih (g₁⁻¹ i) with ⟨h1, hh1, eh1⟩
          exact ⟨h1⁻¹, H.inv_mem hh1, by
            have e : h1 (finSumFinEquiv (Sum.inl (g₁⁻¹ i))) = finSumFinEquiv (Sum.inl i) := by
              rw [eh1, perm_apply_inv]
            calc h1⁻¹ (finSumFinEquiv (Sum.inl i))
                = h1⁻¹ (h1 (finSumFinEquiv (Sum.inl (g₁⁻¹ i)))) := by rw [e]
              _ = finSumFinEquiv (Sum.inl (g₁⁻¹ i)) := perm_inv_apply h1 _⟩
      intro i
      rw [transitive_iff_xy hxyz] at htr
      rcases htr u i with ⟨g, hg, rfl⟩
      exact hsub g hg u
    have hreach_inr : ∀ j : Fin m, ∃ g ∈ H, g a = finSumFinEquiv (Sum.inr j) := by
      have hsc_inr_imp : ∀ j₁ j₂ : Fin m, x₀.SameCycle j₁ j₂ →
          x'.SameCycle (finSumFinEquiv (Sum.inr j₁)) (finSumFinEquiv (Sum.inr j₂)) := by
        intro j₁ j₂ hj
        rw [hconj_iff]
        have h0 := (permSum_sameCycle_inr x x₀ j₁ j₂).mpr hj
        have h2 := sameCycle_mul_swap_imp X1 hns_X1_vb (sameCycle_mul_swap_imp X0 hns_ua h0)
        exact (hrew_inr j₁).trans (h2.trans (hrew_inr j₂).symm)
      have hsub : ∀ g ∈ Subgroup.closure ({x₀, y₀} : Set (Perm (Fin m))),
          ∀ j : Fin m, ∃ h ∈ H, h (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr (g j)) := by
        intro g hg
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
        · intro s hs j; rcases hs with hs | hs
          · rw [hs]; exact hpow_x _ _ (hsc_inr_imp j (x₀ j) ⟨1, by simp⟩)
          · rw [hs]; exact ⟨y', hyH, permSum_inr y y₀ j⟩
        · intro j; exact ⟨1, H.one_mem, rfl⟩
        · intro g₁ g₂ _ _ ih1 ih2 j
          rcases ih2 j with ⟨h2, hh2, eh2⟩
          rcases ih1 (g₂ j) with ⟨h1, hh1, eh1⟩
          exact ⟨h1 * h2, H.mul_mem hh1 hh2, by simp only [Perm.mul_apply, eh2, eh1]⟩
        · intro g₁ _ ih j
          rcases ih (g₁⁻¹ j) with ⟨h1, hh1, eh1⟩
          exact ⟨h1⁻¹, H.inv_mem hh1, by
            have e : h1 (finSumFinEquiv (Sum.inr (g₁⁻¹ j))) = finSumFinEquiv (Sum.inr j) := by
              rw [eh1, perm_apply_inv]
            calc h1⁻¹ (finSumFinEquiv (Sum.inr j))
                = h1⁻¹ (h1 (finSumFinEquiv (Sum.inr (g₁⁻¹ j)))) := by rw [e]
              _ = finSumFinEquiv (Sum.inr (g₁⁻¹ j)) := perm_inv_apply h1 _⟩
      intro j
      rw [transitive_iff_xy hxyz₀] at htr₀
      rcases htr₀ a₀ j with ⟨g, hg, rfl⟩
      exact hsub g hg a₀
    have hua_x' : ∃ g ∈ H, g u' = a :=
      hpow_x u' a ((hconj_iff u' a).mpr (by rw [swap_apply_left, swap_apply_right]; exact hsc_X2_ua.symm))
    have hfrom_u' : ∀ w : Fin (d + m), ∃ g ∈ H, g u' = w := by
      intro w; obtain ⟨w, rfl⟩ := finSumFinEquiv.surjective w
      cases w with
      | inl i => exact hreach_inl i
      | inr j =>
        rcases hua_x' with ⟨g1, hg1, eg1⟩
        rcases hreach_inr j with ⟨g2, hg2, eg2⟩
        exact ⟨g2 * g1, H.mul_mem hg2 hg1, by simp only [Perm.mul_apply, eg1, eg2]⟩
    intro p q
    rcases hfrom_u' p with ⟨g1, hg1, eg1⟩
    rcases hfrom_u' q with ⟨g2, hg2, eg2⟩
    exact ⟨g2 * g1⁻¹, H.mul_mem hg2 (H.inv_mem hg1), by
      simp only [Perm.mul_apply]; rw [← eg1, perm_inv_apply, eg2]⟩
  exact ⟨hxyz', htr', permSum_fullCycleType y y₀,
    by rw [show z' = swap u' a * permSum z z₀ * (swap u' a)⁻¹ by simp [z'],
      fullCycleType_conj, permSum_fullCycleType],
    hsc_inl, hoL_inl, by rw [hx'_conj, fullCycleType_conj]⟩

/-- Block insertion on a `(p, q)` bridge (`hpq = true`): raises `(p, q) → (p + r₁, q + r₂)`,
    adds `b₀` to `y` and `c₀` to `z`, and preserves all corners `(hpp, hqq, true)`. -/
private lemma insert_block_yz_pq {d m p q r₁ r₂ : ℕ}
    {b c b₀ c₀ : Multiset ℕ} {hpp hqq : Bool}
    (hbase : HasR2Corners d p q b c hpp hqq true)
    (hblk : ∃ (x₀ y₀ z₀ : Perm (Fin m)) (a₀ : Fin m),
      x₀ * y₀ * z₀ = 1 ∧ Transitive x₀ y₀ z₀ ∧
      fullCycleType x₀ = r₁ ::ₘ r₂ ::ₘ Multiset.replicate (m - r₁ - r₂) 1 ∧
      fullCycleType y₀ = b₀ ∧ fullCycleType z₀ = c₀ ∧
      y₀ a₀ ≠ a₀ ∧ oL x₀ a₀ = r₁ ∧ oL x₀ (y₀ a₀) = r₂ ∧ ¬ x₀.SameCycle a₀ (y₀ a₀)) :
    HasR2Corners (d + m) (p + r₁) (q + r₂) (b + b₀) (c + c₀) hpp hqq true := by
  rcases hbase with ⟨x, y, z, g₁, g₂, hxyz, htr, hfx, hfy, hfz, hg₁, hg₂, hns, h1, h2, h3⟩
  rcases h3 rfl with ⟨u, hu, hu1, hu2⟩
  rcases hblk with ⟨x₀, y₀, z₀, a₀, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, ha₀, hr₁, hr₂, hnx₀⟩
  have hpq : p + q ≤ d := by
    have h := fullCycleType_sum_eq x
    rw [hfx] at h; simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at h; omega
  have hr : r₁ + r₂ ≤ m := by
    have h := fullCycleType_sum_eq x₀
    rw [hfx₀] at h; simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at h; omega
  rcases insert_block_yz_core hxyz htr hxyz₀ htr₀ u hu a₀ ha₀ hnx₀ with
    ⟨hxyz', htr', hfy', hfz', hsc_inl, hoL_inl, hfx'_eq⟩
  set u' : Fin (d + m) := finSumFinEquiv (Sum.inl u)
  set v' : Fin (d + m) := finSumFinEquiv (Sum.inl (y u))
  set a : Fin (d + m) := finSumFinEquiv (Sum.inr a₀)
  set b' : Fin (d + m) := finSumFinEquiv (Sum.inr (y₀ a₀))
  set X0 := permSum x x₀
  set X1 := X0 * swap u' a
  set X2 := X1 * swap v' b'
  have hns_ua : ¬ X0.SameCycle u' a := permSum_not_sameCycle_lr x x₀ u a₀
  have hnv_u : ¬ X0.SameCycle u' v' := fun h => hns (hu1.trans (((permSum_sameCycle_inl x x₀ u (y u)).mp h).trans hu2.symm))
  have hnv_a : ¬ X0.SameCycle a v' := fun h => permSum_not_sameCycle_lr x x₀ (y u) a₀ h.symm
  have hnb_u : ¬ X0.SameCycle u' b' := permSum_not_sameCycle_lr x x₀ u (y₀ a₀)
  have hnb_a : ¬ X0.SameCycle a b' := fun h => hnx₀ ((permSum_sameCycle_inr x x₀ a₀ (y₀ a₀)).mp h)
  have hns_X1_vb : ¬ X1.SameCycle v' b' := fun h =>
    permSum_not_sameCycle_lr x x₀ (y u) (y₀ a₀) ((sameCycle_mul_swap_other X0 hnb_u hnb_a).mp h.symm).symm
  have hou : oL x u = p := (oL_of_sameCycle hu1).symm.trans hg₁
  have hov : oL x (y u) = q := (oL_of_sameCycle hu2).symm.trans hg₂
  have hX1_v : oL X1 v' = q := by rw [oL_mul_swap_other X0 hnv_u hnv_a, permSum_oL_inl, hov]
  have hX1_b : oL X1 b' = r₂ := by rw [oL_mul_swap_other X0 hnb_u hnb_a, permSum_oL_inr, hr₂]
  have hX1_u : oL X1 u' = p + r₁ := by rw [oL_mul_swap_left X0 hns_ua, permSum_oL_inl, permSum_oL_inr, hou, hr₁]
  have hX1_nuv : ¬ X1.SameCycle v' u' := fun h =>
    hnv_u ((sameCycle_mul_swap_other X0 hnv_u hnv_a).mp h).symm
  have hX1_nbu : ¬ X1.SameCycle b' u' := fun h =>
    hnb_u ((sameCycle_mul_swap_other X0 hnb_u hnb_a).mp h).symm
  have hfx1 := fullCycleType_mul_swap X0 hns_ua
  rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hou, hr₁, hfx, hfx₀] at hfx1
  have hfx2 := fullCycleType_mul_swap X1 hns_X1_vb
  rw [hX1_v, hX1_b] at hfx2
  have hfx' : fullCycleType (swap u' a * permSum x x₀ * swap v' b') =
      (p + r₁) ::ₘ (q + r₂) ::ₘ Multiset.replicate (d + m - (p + r₁) - (q + r₂)) 1 := by
    rw [hfx'_eq]
    have hrep : Multiset.replicate (d - p - q) 1 + Multiset.replicate (m - r₁ - r₂) 1 =
        Multiset.replicate (d + m - (p + r₁) - (q + r₂)) 1 := by
      rw [← Multiset.replicate_add]; congr 1; clear * - hpq hr; omega
    have hpair1 : ({p, r₁} : Multiset ℕ) = {p} + {r₁} := rfl
    have hpair2 : ({q, r₂} : Multiset ℕ) = {q} + {r₂} := rfl
    rw [hpair1] at hfx1; rw [hpair2] at hfx2
    have hsum : fullCycleType X2 + {p} + {r₁} + {q} + {r₂} =
        ((p + r₁) ::ₘ (q + r₂) ::ₘ Multiset.replicate (d + m - (p + r₁) - (q + r₂)) 1) +
        {p} + {r₁} + {q} + {r₂} := by
      calc fullCycleType X2 + {p} + {r₁} + {q} + {r₂}
          = (fullCycleType X2 + {q} + {r₂}) + ({p} + {r₁}) := by abel
        _ = (fullCycleType X1 + {q + r₂}) + ({p} + {r₁}) := by
            rw [show fullCycleType X2 + {q} + {r₂} = fullCycleType X2 + ({q} + {r₂}) by abel, hfx2]
        _ = (fullCycleType X1 + ({p} + {r₁})) + {q + r₂} := by abel
        _ = (p ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 +
            (r₁ ::ₘ r₂ ::ₘ Multiset.replicate (m - r₁ - r₂) 1) + {p + r₁}) + {q + r₂} := by rw [hfx1]
        _ = ((p + r₁) ::ₘ (q + r₂) ::ₘ (Multiset.replicate (d - p - q) 1 +
            Multiset.replicate (m - r₁ - r₂) 1)) + {p} + {r₁} + {q} + {r₂} := by
            simp only [← Multiset.singleton_add]; abel
        _ = _ := by rw [hrep]
    exact add_right_cancel (add_right_cancel (add_right_cancel (add_right_cancel hsum)))
  have hoL_g1 : oL (swap u' a * permSum x x₀ * swap v' b') (finSumFinEquiv (Sum.inl g₁)) = p + r₁ := by
    rw [oL_of_sameCycle ((hsc_inl g₁ u).mpr hu1), hoL_inl u]
    rw [oL_mul_swap_other X1 hX1_nuv hX1_nbu, hX1_u]
  have hoL_g2 : oL (swap u' a * permSum x x₀ * swap v' b') (finSumFinEquiv (Sum.inl g₂)) = q + r₂ := by
    rw [oL_of_sameCycle ((hsc_inl g₂ (y u)).mpr hu2), hoL_inl (y u)]
    rw [oL_mul_swap_left X1 hns_X1_vb, hX1_v, hX1_b]
  refine ⟨_, _, _, finSumFinEquiv (Sum.inl g₁), finSumFinEquiv (Sum.inl g₂),
    hxyz', htr', hfx', by rw [hfy', hfy, hfy₀], by rw [hfz', hfz, hfz₀],
    hoL_g1, hoL_g2, fun hc => hns ((hsc_inl g₁ g₂).mp hc), ?_, ?_, ?_⟩
  · intro hp'; rcases h1 hp' with ⟨w, hw, hw1, hw2⟩
    refine ⟨finSumFinEquiv (Sum.inl w), fun heq => hw (by
      rw [permSum_inl] at heq; have := finSumFinEquiv.injective heq; simpa using this),
      (hsc_inl g₁ w).mpr hw1, by rw [permSum_inl]; exact (hsc_inl g₁ (y w)).mpr hw2⟩
  · intro hq'; rcases h2 hq' with ⟨w, hw, hw1, hw2⟩
    refine ⟨finSumFinEquiv (Sum.inl w), fun heq => hw (by
      rw [permSum_inl] at heq; have := finSumFinEquiv.injective heq; simpa using this),
      (hsc_inl g₂ w).mpr hw1, by rw [permSum_inl]; exact (hsc_inl g₂ (y w)).mpr hw2⟩
  · intro _
    refine ⟨u', fun heq => hu (by
      rw [permSum_inl] at heq; have := finSumFinEquiv.injective heq; simpa using this),
      (hsc_inl g₁ u).mpr hu1, by rw [permSum_inl]; exact (hsc_inl g₂ (y u)).mpr hu2⟩

/-- Fast orbit/cycle-type verifier for concrete `Perm (Fin d)` given an explicit cycle partition `cs`. -/
private lemma fullCycleType_of_cycles {d : ℕ} (p : Perm (Fin d)) (cs : List (List (Fin d)))
    (hstep : ∀ c ∈ cs, c ≠ [] ∧ ∀ i : Fin c.length,
      p (c.get i) = c.get ⟨(i.val + 1) % c.length, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)
    (hnodup : cs.flatten.Nodup) (hlen : cs.flatten.length = d) :
    fullCycleType p = (cs.map List.length : Multiset ℕ) ∧
    (∀ c ∈ cs, ∀ a ∈ c, oL p a = c.length) ∧
    (∀ c ∈ cs, ∀ a b : Fin d, a ∈ c → b ∈ c → p.SameCycle a b) ∧
    (∀ c₁ c₂ : List (Fin d), c₁ ∈ cs → c₂ ∈ cs → c₁ ≠ c₂ →
      ∀ a b : Fin d, a ∈ c₁ → b ∈ c₂ → ¬ p.SameCycle a b) := by
  have hmem_flat : ∀ a : Fin d, a ∈ cs.flatten := by
    intro a
    have hcard : cs.flatten.toFinset.card = d := by
      rw [List.toFinset_card_of_nodup hnodup, hlen]
    have huniv : cs.flatten.toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
    exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ a)
  have hc_nodup : ∀ c ∈ cs, c.Nodup := fun c hc =>
    (List.nodup_flatten.mp hnodup).1 c hc
  have hpow : ∀ c ∈ cs, ∀ (i : Fin c.length) (k : ℕ),
      (p ^ k) (c.get i) = c.get ⟨(i.val + k) % c.length, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ := by
    intro c hc i k
    have hpos : 0 < c.length := Nat.pos_of_ne_zero fun h0 => (hstep c hc).1 (List.eq_nil_of_length_eq_zero h0)
    induction k with
    | zero =>
      simp only [pow_zero, Perm.coe_one, id_eq, Nat.add_zero]
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt).symm
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, (hstep c hc).2]
      congr 1; exact Fin.ext (by
        dsimp only
        rw [Nat.add_mod ((i.val + k) % c.length), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])
  have hsc_in : ∀ c ∈ cs, ∀ a b : Fin d, a ∈ c → b ∈ c → p.SameCycle a b := by
    intro c hc a b ha hb
    rcases List.mem_iff_get.mp ha with ⟨ia, rfl⟩
    rcases List.mem_iff_get.mp hb with ⟨ib, rfl⟩
    refine ⟨((ib.val + c.length - ia.val) : ℕ), ?_⟩
    rw [zpow_natCast, hpow c hc ia]
    congr 1; apply Fin.ext; dsimp only
    have h1 : ia.val + (ib.val + c.length - ia.val) = ib.val + c.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ib.isLt]
  have horb : ∀ c ∈ cs, ∀ a ∈ c, orbSet p a = c.toFinset := by
    intro c hc a ha
    have hpos : 0 < c.length := Nat.pos_of_ne_zero fun h0 => (hstep c hc).1 (List.eq_nil_of_length_eq_zero h0)
    refine Finset.ext fun b => ?_
    simp only [mem_orbSet, List.mem_toFinset]
    constructor
    · intro hsc
      rcases hsc.exists_nat_pow_eq with ⟨k, rfl⟩
      rcases List.mem_iff_get.mp ha with ⟨ia, rfl⟩
      rw [hpow c hc ia k]; exact List.get_mem _ _
    · intro hb; exact hsc_in c hc a b ha hb
  have hoL_c : ∀ c ∈ cs, ∀ a ∈ c, oL p a = c.length := by
    intro c hc a ha
    rw [oL, horb c hc a ha, List.toFinset_card_of_nodup (hc_nodup c hc)]
  have hdisj : ∀ c₁ c₂ : List (Fin d), c₁ ∈ cs → c₂ ∈ cs → c₁ ≠ c₂ →
      ∀ a b : Fin d, a ∈ c₁ → b ∈ c₂ → ¬ p.SameCycle a b := by
    intro c₁ c₂ hc1 hc2 hne a b ha hb hsc
    have hb1 : b ∈ c₁ := List.mem_toFinset.mp (horb c₁ hc1 a ha ▸ mem_orbSet.mpr hsc)
    have hpw := (List.nodup_flatten.mp hnodup).2
    have hdisj12 : List.Disjoint c₁ c₂ := by
      rcases List.mem_iff_get.mp hc1 with ⟨i1, rfl⟩
      rcases List.mem_iff_get.mp hc2 with ⟨i2, rfl⟩
      have hi : i1 ≠ i2 := fun h => hne (by rw [h])
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
      · exact List.pairwise_iff_get.mp hpw i1 i2 hlt
      · exact (List.pairwise_iff_get.mp hpw i2 i1 hgt).symm
    exact hdisj12 hb1 hb
  have hfc : fullCycleType p = (cs.map List.length : Multiset ℕ) := by
    rw [arc_fullCycleType_eq_image]
    have hnd_cs : cs.Nodup := by
      rw [List.nodup_iff_injective_get]
      intro i1 i2 heq
      by_contra hne
      have hc1 : cs.get i1 ∈ cs := List.get_mem _ _
      rcases List.exists_mem_of_ne_nil _ (hstep _ hc1).1 with ⟨a, ha⟩
      have hpw := (List.nodup_flatten.mp hnodup).2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact (List.pairwise_iff_get.mp hpw i1 i2 hlt) ha (heq ▸ ha)
      · exact (List.pairwise_iff_get.mp hpw i2 i1 hgt) (heq ▸ ha) ha
    have hnd_fs : (cs.map List.toFinset).Nodup := by
      rw [List.nodup_map_iff_inj_on hnd_cs]
      intro c1 hc1 c2 hc2 heq
      by_contra hne
      rcases List.exists_mem_of_ne_nil _ (hstep c1 hc1).1 with ⟨a, ha⟩
      have ha2 : a ∈ c2 := List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr ha)
      exact hdisj c1 c2 hc1 hc2 hne a a ha ha2 (Perm.SameCycle.refl p a)
    have himg : Finset.univ.image (orbSet p) = (cs.map List.toFinset).toFinset := by
      refine Finset.ext fun S => ?_
      simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨a, rfl⟩
        rcases List.mem_flatten.mp (hmem_flat a) with ⟨c, hc, ha⟩
        exact ⟨c, hc, (horb c hc a ha).symm⟩
      · rintro ⟨c, hc, rfl⟩
        rcases List.exists_mem_of_ne_nil _ (hstep c hc).1 with ⟨a, ha⟩
        exact ⟨a, horb c hc a ha⟩
    rw [himg, List.toFinset_val, List.dedup_eq_self.mpr hnd_fs,
      Multiset.map_coe, List.map_map]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    exact List.toFinset_card_of_nodup (hc_nodup c hc)
  exact ⟨hfc, hoL_c, hsc_in, hdisj⟩

/-- Tracked seed constellation with `n` pairwise-disjoint `y`-cycles touching `P` (and optionally `Q`)
    for uniform `lift_opWA` iteration across all 5 `s = 0` seed families. -/
private def HasR2Seed (n d p q : ℕ) (ws : Fin n → ℕ) (br c : Multiset ℕ)
    (hpp hqq hpq withQ : Bool) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g₁ g₂ : Fin d) (uP uQ : Fin n → Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate (d - p - q) 1 ∧
    fullCycleType y = (List.ofFn ws : Multiset ℕ) + br ∧
    fullCycleType z = c ∧
    oL x g₁ = p ∧ oL x g₂ = q ∧ ¬ x.SameCycle g₁ g₂ ∧
    (hpp = true → ∃ u : Fin d, y u ≠ u ∧ x.SameCycle g₁ u ∧ x.SameCycle g₁ (y u)) ∧
    (hqq = true → ∃ u : Fin d, y u ≠ u ∧ x.SameCycle g₂ u ∧ x.SameCycle g₂ (y u)) ∧
    (hpq = true → ∃ u : Fin d, y u ≠ u ∧ x.SameCycle g₁ u ∧ x.SameCycle g₂ (y u)) ∧
    (∀ i : Fin n, oL y (uP i) = ws i ∧ x.SameCycle g₁ (y (uP i))) ∧
    (∀ i j : Fin n, i ≠ j → ¬ y.SameCycle (uP i) (uP j)) ∧
    (withQ = true → ∀ i : Fin n, y.SameCycle (uP i) (uQ i) ∧ x.SameCycle g₂ (y (uQ i)))

private lemma r2_seed_to_corners {n d p q : ℕ} {ws : Fin n → ℕ} {br c : Multiset ℕ}
    {hpp hqq hpq withQ : Bool} (h : HasR2Seed n d p q ws br c hpp hqq hpq withQ) :
    HasR2Corners d p q ((List.ofFn ws : Multiset ℕ) + br) c hpp hqq hpq := by
  rcases h with ⟨x, y, z, g₁, g₂, _, _, hxyz, htr, hfx, hfy, hfz, hg₁, hg₂, hns, h1, h2, h3, _⟩
  exact ⟨x, y, z, g₁, g₂, hxyz, htr, hfx, hfy, hfz, hg₁, hg₂, hns, h1, h2, h3⟩

private lemma s0_family_3333 :
    HasR2Seed 4 12 10 2 ![3, 3, 3, 3] 0 (Multiset.replicate 6 2) true false true false ∧
    HasR2Seed 4 12 9 3 ![3, 3, 3, 3] 0 (Multiset.replicate 6 2) true false true false ∧
    HasR2Seed 4 12 8 4 ![3, 3, 3, 3] 0 (Multiset.replicate 6 2) true false true true ∧
    HasR2Seed 4 12 6 6 ![3, 3, 3, 3] 0 (Multiset.replicate 6 2) true true true true := by
  let y : Perm (Fin 12) := ⟨![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9], ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10], by decide, by decide⟩
  let yc : Fin 4 → List (Fin 12) := ![[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11]]
  have hcy := fullCycleType_of_cycles y ([[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11]] : List (List (Fin 12))) (by decide) (by decide) (by decide)
  have hfy : fullCycleType y = (List.ofFn ![3, 3, 3, 3] : Multiset ℕ) + 0 := by rw [hcy.1]; decide
  have hy3 : ∀ (i : Fin 4) (u : Fin 12), u ∈ yc i → oL y u = ![3, 3, 3, 3] i := fun i u hu => by
    have h := hcy.2.1 (yc i) (by fin_cases i <;> decide) u hu
    fin_cases i <;> exact h
  have hysc : ∀ (i : Fin 4) (u v : Fin 12), u ∈ yc i → v ∈ yc i → y.SameCycle u v := fun i u v hu hv =>
    hcy.2.2.1 (yc i) (by fin_cases i <;> decide) u v hu hv
  have hydisj : ∀ (i j : Fin 4), i ≠ j → ∀ (u v : Fin 12), u ∈ yc i → v ∈ yc j → ¬ y.SameCycle u v :=
    fun i j hij u v hu hv => hcy.2.2.2 (yc i) (yc j) (by fin_cases i <;> decide) (by fin_cases j <;> decide)
      (by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide) u v hu hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · let x : Perm (Fin 12) := ⟨![6, 3, 5, 1, 0, 9, 11, 2, 10, 8, 4, 7], ![4, 3, 7, 1, 10, 2, 0, 11, 9, 5, 8, 6], by decide, by decide⟩
    let z : Perm (Fin 12) := ⟨![3, 5, 6, 0, 9, 1, 2, 10, 11, 4, 7, 8], ![3, 5, 6, 0, 9, 1, 2, 10, 11, 4, 7, 8], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    let ps : Fin 12 → List Bool := ![[], [true], [true, true], [false, true], [true, false, true], [false, true, true],
      [false], [true, false], [true, true, false], [true, false, false], [true, true, false, false], [false, false]]
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => ⟨ps v, by fin_cases v <;> decide⟩)
    let cP : List (Fin 12) := [0, 6, 11, 7, 2, 5, 9, 8, 10, 4]; let cQ : List (Fin 12) := [1, 3]
    have hcx := fullCycleType_of_cycles x [cP, cQ] (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 3], [1, 5], [2, 6], [4, 9], [7, 10], [8, 11]] : List (List (Fin 12))) (by decide) (by decide) (by decide)
    have hP : ∀ u, u ∈ cP → x.SameCycle 0 u := fun u hu => hcx.2.2.1 cP (by decide) 0 u (by decide) hu
    have hQ : ∀ u, u ∈ cQ → x.SameCycle 1 u := fun u hu => hcx.2.2.1 cQ (by decide) 1 u (by decide) hu
    let uP : Fin 4 → Fin 12 := ![1, 3, 6, 9]
    refine ⟨x, y, z, 0, 1, uP, uP, hxyz, htr, by rw [hcx.1]; decide, hfy, by rw [hcz.1]; decide,
      hcx.2.1 cP (by decide) 0 (by decide), hcx.2.1 cQ (by decide) 1 (by decide),
      hcx.2.2.2 cP cQ (by decide) (by decide) (by decide) 0 1 (by decide) (by decide),
      fun _ => ⟨2, by decide, hP 2 (by decide), hP (y 2) (by decide)⟩, fun h => Bool.noConfusion h,
      fun _ => ⟨0, by decide, hP 0 (by decide), hQ (y 0) (by decide)⟩,
      fun i => ⟨hy3 i (uP i) (by fin_cases i <;> decide), hP (y (uP i)) (by fin_cases i <;> decide)⟩,
      fun i j hij => hydisj i j hij (uP i) (uP j) (by fin_cases i <;> decide) (by fin_cases j <;> decide),
      fun h => Bool.noConfusion h⟩
  · let x : Perm (Fin 12) := ⟨![9, 3, 6, 11, 0, 7, 10, 1, 4, 5, 2, 8], ![4, 7, 10, 1, 8, 9, 2, 5, 11, 0, 6, 3], by decide, by decide⟩
    let z : Perm (Fin 12) := ⟨![3, 6, 9, 0, 7, 11, 1, 4, 10, 2, 8, 5], ![3, 6, 9, 0, 7, 11, 1, 4, 10, 2, 8, 5], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    let ps : Fin 12 → List Bool := ![[], [true], [true, true], [false, true], [true, false, true], [false, false],
      [false, true, true], [false, false, false], [true, false, false, false], [false], [true, false], [true, true, false]]
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => ⟨ps v, by fin_cases v <;> decide⟩)
    let cP : List (Fin 12) := [0, 9, 5, 7, 1, 3, 11, 8, 4]; let cQ : List (Fin 12) := [2, 6, 10]
    have hcx := fullCycleType_of_cycles x [cP, cQ] (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 3], [1, 6], [2, 9], [4, 7], [5, 11], [8, 10]] : List (List (Fin 12))) (by decide) (by decide) (by decide)
    have hP : ∀ u, u ∈ cP → x.SameCycle 0 u := fun u hu => hcx.2.2.1 cP (by decide) 0 u (by decide) hu
    have hQ : ∀ u, u ∈ cQ → x.SameCycle 2 u := fun u hu => hcx.2.2.1 cQ (by decide) 2 u (by decide) hu
    let uP : Fin 4 → Fin 12 := ![0, 3, 6, 10]
    refine ⟨x, y, z, 0, 2, uP, uP, hxyz, htr, by rw [hcx.1]; decide, hfy, by rw [hcz.1]; decide,
      hcx.2.1 cP (by decide) 0 (by decide), hcx.2.1 cQ (by decide) 2 (by decide),
      hcx.2.2.2 cP cQ (by decide) (by decide) (by decide) 0 2 (by decide) (by decide),
      fun _ => ⟨0, by decide, hP 0 (by decide), hP (y 0) (by decide)⟩, fun h => Bool.noConfusion h,
      fun _ => ⟨1, by decide, hP 1 (by decide), hQ (y 1) (by decide)⟩,
      fun i => ⟨hy3 i (uP i) (by fin_cases i <;> decide), hP (y (uP i)) (by fin_cases i <;> decide)⟩,
      fun i j hij => hydisj i j hij (uP i) (uP j) (by fin_cases i <;> decide) (by fin_cases j <;> decide),
      fun h => Bool.noConfusion h⟩
  · let x : Perm (Fin 12) := ⟨![9, 3, 6, 10, 0, 7, 11, 1, 4, 8, 2, 5], ![4, 7, 10, 1, 8, 11, 2, 5, 9, 0, 3, 6], by decide, by decide⟩
    let z : Perm (Fin 12) := ⟨![3, 6, 9, 0, 7, 10, 1, 4, 11, 2, 5, 8], ![3, 6, 9, 0, 7, 10, 1, 4, 11, 2, 5, 8], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    let ps : Fin 12 → List Bool := ![[], [true], [true, true], [false, true], [false, false, false], [true, false, false, false],
      [true, false, false], [true, true, false, false], [false, false], [false], [true, false], [true, true, false]]
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => ⟨ps v, by fin_cases v <;> decide⟩)
    let cP : List (Fin 12) := [1, 3, 10, 2, 6, 11, 5, 7]; let cQ : List (Fin 12) := [0, 9, 8, 4]
    have hcx := fullCycleType_of_cycles x [cP, cQ] (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 3], [1, 6], [2, 9], [4, 7], [5, 10], [8, 11]] : List (List (Fin 12))) (by decide) (by decide) (by decide)
    have hP : ∀ u, u ∈ cP → x.SameCycle 1 u := fun u hu => hcx.2.2.1 cP (by decide) 1 u (by decide) hu
    have hQ : ∀ u, u ∈ cQ → x.SameCycle 0 u := fun u hu => hcx.2.2.1 cQ (by decide) 0 u (by decide) hu
    let uP : Fin 4 → Fin 12 := ![0, 4, 6, 9]; let uQ : Fin 4 → Fin 12 := ![2, 3, 7, 11]
    refine ⟨x, y, z, 1, 0, uP, uQ, hxyz, htr, by rw [hcx.1]; decide, hfy, by rw [hcz.1]; decide,
      hcx.2.1 cP (by decide) 1 (by decide), hcx.2.1 cQ (by decide) 0 (by decide),
      hcx.2.2.2 cP cQ (by decide) (by decide) (by decide) 1 0 (by decide) (by decide),
      fun _ => ⟨1, by decide, hP 1 (by decide), hP (y 1) (by decide)⟩, fun h => Bool.noConfusion h,
      fun _ => ⟨2, by decide, hP 2 (by decide), hQ (y 2) (by decide)⟩,
      fun i => ⟨hy3 i (uP i) (by fin_cases i <;> decide), hP (y (uP i)) (by fin_cases i <;> decide)⟩,
      fun i j hij => hydisj i j hij (uP i) (uP j) (by fin_cases i <;> decide) (by fin_cases j <;> decide),
      fun _ i => ⟨hysc i (uP i) (uQ i) (by fin_cases i <;> decide) (by fin_cases i <;> decide),
        hQ (y (uQ i)) (by fin_cases i <;> decide)⟩⟩
  · let x : Perm (Fin 12) := ⟨![6, 3, 4, 9, 0, 1, 11, 2, 10, 8, 5, 7], ![4, 5, 7, 1, 2, 10, 0, 11, 9, 3, 8, 6], by decide, by decide⟩
    let z : Perm (Fin 12) := ⟨![3, 4, 6, 0, 1, 9, 2, 10, 11, 5, 7, 8], ![3, 4, 6, 0, 1, 9, 2, 10, 11, 5, 7, 8], by decide, by decide⟩
    have hxyz : x * y * z = 1 := by decide
    let ps : Fin 12 → List Bool := ![[], [true], [true, true], [false, true], [true, false, true], [true, true, false, true],
      [false], [true, false], [true, true, false], [true, false, false], [true, true, false, false], [false, false]]
    have htr : Transitive x y z := transitive_of_reach0_xy hxyz (fun v => ⟨ps v, by fin_cases v <;> decide⟩)
    let cP : List (Fin 12) := [0, 6, 11, 7, 2, 4]; let cQ : List (Fin 12) := [1, 3, 9, 8, 10, 5]
    have hcx := fullCycleType_of_cycles x [cP, cQ] (by decide) (by decide) (by decide)
    have hcz := fullCycleType_of_cycles z ([[0, 3], [1, 4], [2, 6], [5, 9], [7, 10], [8, 11]] : List (List (Fin 12))) (by decide) (by decide) (by decide)
    have hP : ∀ u, u ∈ cP → x.SameCycle 0 u := fun u hu => hcx.2.2.1 cP (by decide) 0 u (by decide) hu
    have hQ : ∀ u, u ∈ cQ → x.SameCycle 1 u := fun u hu => hcx.2.2.1 cQ (by decide) 1 u (by decide) hu
    let uP : Fin 4 → Fin 12 := ![1, 3, 6, 10]; let uQ : Fin 4 → Fin 12 := ![0, 4, 7, 9]
    refine ⟨x, y, z, 0, 1, uP, uQ, hxyz, htr, by rw [hcx.1]; decide, hfy, by rw [hcz.1]; decide,
      hcx.2.1 cP (by decide) 0 (by decide), hcx.2.1 cQ (by decide) 1 (by decide),
      hcx.2.2.2 cP cQ (by decide) (by decide) (by decide) 0 1 (by decide) (by decide),
      fun _ => ⟨2, by decide, hP 2 (by decide), hP (y 2) (by decide)⟩,
      fun _ => ⟨5, by decide, hQ 5 (by decide), hQ (y 5) (by decide)⟩,
      fun _ => ⟨0, by decide, hP 0 (by decide), hQ (y 0) (by decide)⟩,
      fun i => ⟨hy3 i (uP i) (by fin_cases i <;> decide), hP (y (uP i)) (by fin_cases i <;> decide)⟩,
      fun i j hij => hydisj i j hij (uP i) (uP j) (by fin_cases i <;> decide) (by fin_cases j <;> decide),
      fun _ i => ⟨hysc i (uP i) (uQ i) (by fin_cases i <;> decide) (by fin_cases i <;> decide),
        hQ (y (uQ i)) (by fin_cases i <;> decide)⟩⟩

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

/-- Generalized `x^p`-split theorem (`split_r1_to_r2_const`): from `HasR1 d (p + q) (b1 ::ₘ replicate k m) c`
    at genus `h ≥ 1`, whenever `1 ≤ b1 < (p + q) / Nat.gcd p q`, there exists a dart `u` on both the
    `b1`-cycle of `y` and the `(p + q)`-cycle of `x` such that `(x ^ p) u` lies on an `m`-cycle of `y`,
    so `x * swap u v, swap u v * y, z` realizes `({p, q, 1^s}, (m + b1) ::ₘ replicate (k - 1) m, c)`. -/
private lemma split_r1_to_r2_const {d h p q s m k b1 : ℕ} {c : Multiset ℕ}
    (hh : 1 ≤ h) (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : 1 ≤ s) (hpqs : p + q + s = d)
    (hm2 : 2 ≤ m) (hk2 : 2 ≤ k) (hb1 : 1 ≤ b1) (hb1_lt : b1 < (p + q) / Nat.gcd p q)
    (hmk : m * k + b1 = d)
    (hc_ne : c ≠ 0) (hc_pos : ∀ y ∈ c, 1 ≤ y) (hcs : c.sum = d)
    (hrh : k + c.card + 2 * h = p + q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = (m + b1) ::ₘ Multiset.replicate (k - 1) m ∧
      fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_sum : (b1 ::ₘ Multiset.replicate k m).sum = d := by
    simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
    rw [Nat.mul_comm k m]; omega
  have hr1 : HasR1 d (p + q) (b1 ::ₘ Multiset.replicate k m) c := by
    apply hasR1_universal h hh (by omega) (by omega)
      Multiset.cons_ne_zero hc_ne
      (by intro a ha; simp only [Multiset.mem_cons, Multiset.mem_replicate] at ha
          rcases ha with rfl | ⟨_, rfl⟩ <;> omega)
      hc_pos hb_sum hcs
    simp only [Multiset.card_cons, Multiset.card_replicate]; omega
  rcases hr1 with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  have hb1_mem : b1 ∈ fullCycleType y := by rw [hfy]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hb1_mem with ⟨u0, hyu0⟩
  -- Every dart of orbSet y u0 cannot be fixed by x, else orbSet y u0 is ⟨x, y⟩-invariant.
  have hex_on_xpq : ∃ w ∈ orbSet y u0, oL x w = p + q := by
    by_contra hno; push Not at hno
    have hfix : ∀ w ∈ orbSet y u0, x w = w := fun w hw => by
      have hmem := oL_mem_fullCycleType x w
      rw [hfx, Multiset.mem_cons, Multiset.mem_replicate] at hmem
      rcases hmem with h1 | ⟨_, h1⟩
      · exact absurd h1 (hno w hw)
      · exact (oL_eq_one_iff x w).mp h1
    have hfix_inv : ∀ w ∈ orbSet y u0, x⁻¹ w = w := fun w hw =>
      x.injective (by rw [perm_apply_inv, hfix w hw])
    have hS_xy : ∀ g ∈ Subgroup.closure ({x, y} : Set (Perm (Fin d))),
        (∀ w ∈ orbSet y u0, g w ∈ orbSet y u0) ∧ (∀ w ∈ orbSet y u0, g⁻¹ w ∈ orbSet y u0) := by
      intro g hg
      refine Subgroup.closure_induction
        (p := fun g _ => (∀ w ∈ orbSet y u0, g w ∈ orbSet y u0) ∧
          (∀ w ∈ orbSet y u0, g⁻¹ w ∈ orbSet y u0)) ?_ ?_ ?_ ?_ hg
      · intro t ht; rcases ht with rfl | rfl
        · exact ⟨fun w hw => by rw [hfix w hw]; exact hw, fun w hw => by rw [hfix_inv w hw]; exact hw⟩
        · exact ⟨fun w hw => mem_orbSet.mpr ((mem_orbSet.mp hw).trans ⟨1, by simp⟩),
            fun w hw => mem_orbSet.mpr ((mem_orbSet.mp hw).trans ⟨-1, by simp⟩)⟩
      · exact ⟨fun _ hw => hw, fun _ hw => hw⟩
      · intro g1 g2 _ _ ih1 ih2
        exact ⟨fun w hw => ih1.1 _ (ih2.1 w hw),
          fun w hw => by simpa [mul_inv_rev, Perm.mul_apply] using ih2.2 _ (ih1.2 w hw)⟩
      · intro g1 _ ih; exact ⟨ih.2, by simpa using ih.1⟩
    rw [transitive_iff_xy hxyz] at htr
    have hall : ∀ e : Fin d, e ∈ orbSet y u0 := fun e => by
      rcases htr u0 e with ⟨g, hg, hgu⟩
      exact hgu ▸ (hS_xy g hg).1 u0 (mem_orbSet.mpr (Perm.SameCycle.refl y u0))
    have hcard : (orbSet y u0).card = d := by
      rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ, Fintype.card_fin]
    have : oL y u0 = d := hcard
    have hmk4 : 2 * 2 ≤ m * k := Nat.mul_le_mul hm2 hk2
    omega
  rcases hex_on_xpq with ⟨u1, hu1_orb, hxu1⟩
  have hyu1 : oL y u1 = b1 := (oL_of_sameCycle (mem_orbSet.mp hu1_orb)).symm.trans hyu0
  -- Find u in orbSet y u1 with oL x u = p + q and (x^p) u not in orbSet y u1.
  have hex_escape : ∃ u ∈ orbSet y u1, oL x u = p + q ∧ ¬ y.SameCycle u ((x ^ p) u) := by
    by_contra hno; push Not at hno
    -- Then every ((x^p)^j) u1 lies in orbSet y u1 for all j : ℕ!
    have hin : ∀ j : ℕ, ((x ^ p) ^ j) u1 ∈ orbSet y u1 := by
      intro j; induction j with
      | zero => exact mem_orbSet.mpr (Perm.SameCycle.refl y u1)
      | succ j ih =>
        have hsc : y.SameCycle u1 (((x ^ p) ^ j) u1) := mem_orbSet.mp ih
        have hox : oL x (((x ^ p) ^ j) u1) = p + q := by
          rw [← pow_mul]
          exact (oL_of_sameCycle ⟨((p * j : ℕ) : ℤ), by rw [zpow_natCast]⟩).symm.trans hxu1
        have hstay := hno _ ih hox
        rw [pow_succ', Perm.mul_apply]
        exact mem_orbSet.mpr (hsc.trans hstay)
    -- The first L = (p + q) / gcd(p, q) iterates ((x^p)^j) u1 are pairwise distinct!
    set L := (p + q) / Nat.gcd p q
    have hg_pos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q (by omega)
    have hL_inj : ∀ i j : ℕ, i < L → j < L → ((x ^ p) ^ i) u1 = ((x ^ p) ^ j) u1 → i = j := by
      intro i j hi hj heq
      wlog hij : i ≤ j generalizing i j
      · exact (this j i hj hi heq.symm (by omega)).symm
      have hdiff : (x ^ (p * (j - i))) u1 = u1 := by
        have h1 : (x ^ (p * j)) u1 = (x ^ (p * i)) u1 := by simpa [pow_mul] using heq.symm
        have h2 : p * j = p * (j - i) + p * i := by
          rw [← Nat.mul_add]; congr 1; omega
        rw [h2, pow_add, Perm.mul_apply] at h1
        have hcomm : (x ^ (p * (j - i))) * (x ^ (p * i)) = (x ^ (p * i)) * (x ^ (p * (j - i))) := by
          rw [← pow_add, ← pow_add, Nat.add_comm]
        have h4 : (x ^ (p * i)) ((x ^ (p * (j - i))) u1) = (x ^ (p * i)) u1 := by
          rw [← Perm.mul_apply, ← hcomm, Perm.mul_apply]; exact h1
        exact (x ^ (p * i)).injective h4
      have hdvd : p + q ∣ p * (j - i) := by
        rw [← hxu1]; exact (oL_pow_spec x u1).2.1 _ hdiff
      have hdvd2 : L ∣ (j - i) := by
        have hgcd_eq : Nat.gcd p (p + q) = Nat.gcd p q := by
          rw [Nat.add_comm p q, Nat.gcd_add_self_right]
        have hg_pos' : 0 < Nat.gcd p (p + q) := by rw [hgcd_eq]; exact hg_pos
        have hcop : Nat.Coprime (p / Nat.gcd p q) L := by
          have := Nat.coprime_div_gcd_div_gcd hg_pos' (m := p) (n := p + q)
          simpa [hgcd_eq, L] using this
        have hmul_eq : Nat.gcd p q * L = p + q :=
          Nat.mul_div_cancel' (Nat.dvd_add (Nat.gcd_dvd_left p q) (Nat.gcd_dvd_right p q))
        have hmul_p : Nat.gcd p q * (p / Nat.gcd p q) = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
        have hdvd3 : L ∣ (p / Nat.gcd p q) * (j - i) := by
          rcases hdvd with ⟨r, hr⟩
          refine ⟨r, ?_⟩
          have h5 : Nat.gcd p q * ((p / Nat.gcd p q) * (j - i)) = Nat.gcd p q * (L * r) := by
            calc Nat.gcd p q * ((p / Nat.gcd p q) * (j - i))
                = (Nat.gcd p q * (p / Nat.gcd p q)) * (j - i) := by ring
              _ = p * (j - i) := by rw [hmul_p]
              _ = (p + q) * r := hr
              _ = (Nat.gcd p q * L) * r := by rw [hmul_eq]
              _ = Nat.gcd p q * (L * r) := by ring
          exact Nat.eq_of_mul_eq_mul_left hg_pos h5
        exact hcop.symm.dvd_of_dvd_mul_left hdvd3
      have hji : j - i = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
      omega
    have hsub : (Finset.range L).image (fun j => ((x ^ p) ^ j) u1) ⊆ orbSet y u1 := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩; exact hin j
    have hcard_img : ((Finset.range L).image (fun j => ((x ^ p) ^ j) u1)).card = L := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range L
      · intro i hi j hj heq
        exact hL_inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq
    have hle := Finset.card_le_card hsub
    rw [hcard_img] at hle
    have : (orbSet y u1).card = b1 := hyu1
    omega
  rcases hex_escape with ⟨u, hu_orb, hxu_oL, hns_y⟩
  have hyu_oL : oL y u = b1 := (oL_of_sameCycle (mem_orbSet.mp hu_orb)).symm.trans hyu1
  rcases fullCycleType_mul_swap_split x u hp hq hxu_oL with ⟨huv, hfx_split⟩
  set v : Fin d := (x ^ p) u
  have hyv_oL : oL y v = m := by
    have hmem := oL_mem_fullCycleType y v
    rw [hfy, Multiset.mem_cons, Multiset.mem_replicate] at hmem
    rcases hmem with hvb1 | ⟨_, hvm⟩
    · by_cases hbm : b1 = m
      · omega
      · exfalso
        have hcnt := mul_count_fullCycleType y b1
        rw [hfy, Multiset.count_cons_self, Multiset.count_replicate, if_neg (Ne.symm hbm)] at hcnt
        simp only [zero_add, mul_one] at hcnt
        have hdisj : Disjoint (orbSet y u) (orbSet y v) := by
          rw [Finset.disjoint_left]
          intro w hwu hwv
          exact hns_y ((mem_orbSet.mp hwu).trans (mem_orbSet.mp hwv).symm)
        have hsub : orbSet y u ∪ orbSet y v ⊆ Finset.univ.filter (fun w : Fin d => oL y w = b1) := by
          intro w hw
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_union.mp hw with hwu | hwv
          · exact (oL_of_sameCycle (mem_orbSet.mp hwu)).symm.trans hyu_oL
          · exact (oL_of_sameCycle (mem_orbSet.mp hwv)).symm.trans hvb1
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, ← hcnt] at hle
        have hu_c : (orbSet y u).card = b1 := hyu_oL
        have hv_c : (orbSet y v).card = b1 := hvb1
        omega
    · exact hvm
  set x' := x * swap u v
  set y' := swap u v * y
  have hxyz' : x' * y' * z = 1 := by
    calc x' * y' * z = x * (swap u v * swap u v) * y * z := by dsimp only [x', y']; group
      _ = x * y * z := by simp
      _ = 1 := hxyz
  have hfy' : fullCycleType y' = (m + b1) ::ₘ Multiset.replicate (k - 1) m := by
    have hm := fullCycleType_swap_mul y hns_y
    rw [hyu_oL, hyv_oL, hfy] at hm
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq, Multiset.replicate_add, Multiset.replicate_one] at hm
    have hcomm : b1 + m = m + b1 := by omega
    rw [hcomm] at hm
    exact add_right_cancel (b := {b1, m}) (by
      dsimp only [y']
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add] at hm ⊢
      rw [hm]; ac_rfl)
  have hfx' : fullCycleType x' = p ::ₘ q ::ₘ Multiset.replicate s 1 := by
    rw [hfx, show d - (p + q) = s by omega] at hfx_split
    exact add_right_cancel (b := {p + q}) (by
      dsimp only [x']
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add] at hfx_split ⊢
      rw [hfx_split]; ac_rfl)
  -- Transitivity: y' = swap u v * y merges orb(u) and orb(v), so u and v are in the same y'-cycle!
  have hsc_y' : y'.SameCycle u v := by
    have horb := orbSet_mul_swap_left y⁻¹ (show ¬ y⁻¹.SameCycle u v from fun h =>
      hns_y (by rwa [Perm.sameCycle_inv] at h))
    -- Use sameCycle_mul_swap_imp or direct: y' = (y⁻¹ * swap u v)⁻¹!
    have hy'_eq : y' = (y⁻¹ * swap u v)⁻¹ := by
      simp [y', mul_inv_rev]
    rw [hy'_eq, Perm.sameCycle_inv]
    have hv_mem : v ∈ orbSet (y⁻¹ * swap u v) u := by
      rw [horb]; exact Finset.mem_union_right _ (mem_orbSet.mpr (Perm.SameCycle.refl _ v))
    exact mem_orbSet.mp hv_mem
  have htr' : Transitive x' y' z := by
    rw [transitive_iff_xy hxyz']
    rw [transitive_iff_xy hxyz] at htr
    set H := Subgroup.closure ({x', y'} : Set (Perm (Fin d)))
    have hx'H : x' ∈ H := Subgroup.subset_closure (by simp)
    have hy'H : y' ∈ H := Subgroup.subset_closure (by simp)
    set S : Set (Fin d) := {w | ∃ g ∈ H, g u = w}
    have huS : u ∈ S := ⟨1, H.one_mem, rfl⟩
    have hvS : v ∈ S := by
      rcases hsc_y' with ⟨n, hn⟩
      exact ⟨y' ^ n, H.zpow_mem hy'H n, hn⟩
    have hS_H : ∀ g ∈ H, ∀ w ∈ S, g w ∈ S := fun g hg w ⟨g0, hg0, h0⟩ =>
      ⟨g * g0, H.mul_mem hg hg0, by simp [Perm.mul_apply, h0]⟩
    have hS_sw : ∀ w ∈ S, swap u v w ∈ S := fun w hw => by
      by_cases hwu : w = u
      · subst hwu; simpa using hvS
      · by_cases hwv : w = v
        · subst hwv; simpa using huS
        · rw [swap_apply_of_ne_of_ne hwu hwv]; exact hw
    have hS_x : ∀ w ∈ S, x w ∈ S := fun w hw => by
      have : x w = x' (swap u v w) := by simp [x']
      rw [this]; exact hS_H x' hx'H _ (hS_sw w hw)
    have hS_xi : ∀ w ∈ S, x⁻¹ w ∈ S := fun w hw => by
      have : x⁻¹ w = swap u v (x'⁻¹ w) := by simp [x', mul_inv_rev]
      rw [this]; exact hS_sw _ (hS_H x'⁻¹ (H.inv_mem hx'H) w hw)
    have hS_y : ∀ w ∈ S, y w ∈ S := fun w hw => by
      have : y w = swap u v (y' w) := by simp [y']
      rw [this]; exact hS_sw _ (hS_H y' hy'H w hw)
    have hS_yi : ∀ w ∈ S, y⁻¹ w ∈ S := fun w hw => by
      have : y⁻¹ w = y'⁻¹ (swap u v w) := by simp [y', mul_inv_rev]
      rw [this]; exact hS_H y'⁻¹ (H.inv_mem hy'H) _ (hS_sw w hw)
    have hS_all : ∀ g ∈ Subgroup.closure ({x, y} : Set (Perm (Fin d))),
        (∀ w ∈ S, g w ∈ S) ∧ (∀ w ∈ S, g⁻¹ w ∈ S) := fun g hg =>
      Subgroup.closure_induction
        (p := fun g _ => (∀ w ∈ S, g w ∈ S) ∧ (∀ w ∈ S, g⁻¹ w ∈ S))
        (fun s hs => by rcases hs with rfl | rfl; exact ⟨hS_x, hS_xi⟩; exact ⟨hS_y, hS_yi⟩)
        ⟨fun _ hw => hw, fun _ hw => hw⟩
        (fun _ _ _ _ ih1 ih2 => ⟨fun w hw => ih1.1 _ (ih2.1 w hw),
          fun w hw => by simpa [mul_inv_rev, Perm.mul_apply] using ih2.2 _ (ih1.2 w hw)⟩)
        (fun _ _ ih => ⟨ih.2, by simpa using ih.1⟩) hg
    have hall : ∀ e : Fin d, e ∈ S := fun e => by
      rcases htr u e with ⟨g, hg, hgu⟩
      exact hgu ▸ (hS_all g hg).1 u huS
    intro a b
    rcases hall a with ⟨ga, hga, rfl⟩
    rcases hall b with ⟨gb, hgb, rfl⟩
    exact ⟨gb * ga⁻¹, H.mul_mem hgb (H.inv_mem hga), by simp [Perm.mul_apply]⟩
  exact ⟨x', y', z, hfx', hfy', hfz, hxyz', htr'⟩

private lemma h2_real_cast {d d' : ℕ} {a a' b b' c c' : Multiset ℕ}
    (hd : d = d') (ha : a = a') (hb : b = b') (hc : c = c')
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d'),
      fullCycleType x = a' ∧ fullCycleType y = b' ∧ fullCycleType z = c' ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst hd ha hb hc; exact h

private lemma h2_swap_bc {d : ℕ} {a b c : Multiset ℕ}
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

private lemma h2_decomp_a {d : ℕ} {a : Multiset ℕ}
    (ha : Branch d a) (ha3 : 3 ≤ a.card) (hra2 : (a.filter (2 ≤ ·)).card = 2)
    (h2a : 2 ∉ a) (h3a : 3 ∉ a) :
    ∃ p q s : ℕ, 4 ≤ q ∧ q ≤ p ∧ 1 ≤ s ∧ p + q + s = d ∧
      a = p ::ₘ q ::ₘ Multiset.replicate s 1 := by
  have hsplit : a = a.filter (2 ≤ ·) + a.filter (fun x => ¬ 2 ≤ x) :=
    (Multiset.filter_add_not (2 ≤ ·) a).symm
  rcases Multiset.card_eq_two.mp hra2 with ⟨u, v, huv⟩
  have hu_mem : u ∈ a.filter (2 ≤ ·) := by rw [huv]; simp
  have hv_mem : v ∈ a.filter (2 ≤ ·) := by rw [huv]; simp
  have hu4 : 4 ≤ u := by
    have hu_a := (Multiset.mem_filter.mp hu_mem).1
    have hu2 := (Multiset.mem_filter.mp hu_mem).2
    have hne2 : u ≠ 2 := fun h => h2a (h ▸ hu_a)
    have hne3 : u ≠ 3 := fun h => h3a (h ▸ hu_a)
    omega
  have hv4 : 4 ≤ v := by
    have hv_a := (Multiset.mem_filter.mp hv_mem).1
    have hv2 := (Multiset.mem_filter.mp hv_mem).2
    have hne2 : v ≠ 2 := fun h => h2a (h ▸ hv_a)
    have hne3 : v ≠ 3 := fun h => h3a (h ▸ hv_a)
    omega
  set s := (a.filter (fun x => ¬ 2 ≤ x)).card
  have hones : a.filter (fun x => ¬ 2 ≤ x) = Multiset.replicate s 1 := by
    rw [Multiset.eq_replicate]
    refine ⟨rfl, fun x hx => ?_⟩
    have hpos := ha.1 x (Multiset.mem_filter.mp hx).1
    have hlt := (Multiset.mem_filter.mp hx).2
    omega
  set p := max u v
  set q := min u v
  have huv_pq : ({u, v} : Multiset ℕ) = {p, q} := by
    by_cases hle : u ≤ v
    · simp only [p, q, max_eq_right hle, min_eq_left hle]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    · have hle' : v ≤ u := by omega
      simp only [p, q, max_eq_left hle', min_eq_right hle']
  have ha_eq : a = p ::ₘ q ::ₘ Multiset.replicate s 1 := by
    rw [hsplit, huv, huv_pq, hones]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
  have hs1 : 1 ≤ s := by have := congrArg Multiset.card ha_eq; simp at this; omega
  have hsum : p + q + s = d := by
    have := congrArg Multiset.sum ha_eq
    rw [ha.2.1, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at this
    omega
  exact ⟨p, q, s, by omega, by omega, hs1, hsum, ha_eq⟩

private lemma h2_ms_ge_sum {m : Multiset ℕ} {k : ℕ} (hk : ∀ x ∈ m, k ≤ x) :
    k * m.card ≤ m.sum := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha := hk a (Multiset.mem_cons_self a s)
    have hs := ih (fun x hx => hk x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons]
    have : k * (s.card + 1) = k * s.card + k := by ring
    omega

private lemma h2_hasR1Edge_h0_of_one {d w v : ℕ} {br cr : Multiset ℕ}
    (hf3 : 3 ≤ br.card + cr.card + 1) (hw1 : 1 ≤ w) (hv1 : 1 ≤ v) (hwv3 : 3 ≤ w + v)
    (hbrp : ∀ x ∈ br, 0 < x) (hcrp : ∀ y ∈ cr, 0 < y)
    (hbs : w + br.sum = d) (hcs : v + cr.sum = d)
    (hfd : br.card + cr.card + 1 ≤ d) (h1 : 1 ∈ br ∨ 1 ∈ cr) :
    HasR1Edge d (br.card + cr.card + 1) (w ::ₘ br) (v ::ₘ cr) w v := by
  have hmt := universal_multiTree_edgeAt d hf3 hw1 hv1 hwv3 hbrp hcrp hbs hcs hfd h1
  have hr := hasR1Edge_of_multiTreeEdgeAt hmt
  have hcard : (w ::ₘ br).card + (v ::ₘ cr).card - 1 = br.card + cr.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rwa [hcard] at hr

/-- Crossing-gap lower bound: for any sorted `Lc` with `1 ≤ kc ≤ Lc.length`,
    `minSum Lc kc + (v - Lc[0]) ≤ maxSum Lc (kc - 1) + v` (i.e., `minSum Lc kc ≤ maxSum Lc (kc - 1) + Lc[0]`). -/
private lemma h2_minSum_le_maxSum_pred_add_head {Lc : List ℕ} (hsc : Lc.Pairwise (· ≤ ·))
    {kc : ℕ} (hkc1 : 1 ≤ kc) (hkc_le : kc ≤ Lc.length) :
    minSum Lc kc ≤ maxSum Lc (kc - 1) + Lc[0]'(by omega) := by
  have h := head_golden_crossing hsc (k := kc - 1) (by omega)
  rwa [show kc - 1 + 1 = kc by omega] at h

-- =========================================================================
-- Section 0c: Universal +1 Coprimality Bridges & Const-Overlap Dispatcher
-- =========================================================================

/-- Decompose a `const+1` branch partition (`∀ x ∈ b, x = w ∨ x = 1`) into `w^k + 1^m`. -/
private lemma sh_decomp_const1 {d : ℕ} {b : Multiset ℕ}
    (hb : Branch d b) (_hb3 : 3 ≤ b.card) (hrb2 : 2 ≤ (b.filter (2 ≤ ·)).card)
    (hcb : ∃ w, 3 ≤ w ∧ ∀ x ∈ b, x = w ∨ x = 1) :
    ∃ w k m : ℕ, 3 ≤ w ∧ 2 ≤ k ∧ 1 ≤ m ∧ w * k + m = d ∧ k + m = b.card ∧
      b = Multiset.replicate k w + Multiset.replicate m 1 := by
  rcases hcb with ⟨w, hw3, hbw⟩
  have h1b : 1 ∈ b := by
    by_contra h1
    have hallw : ∀ x ∈ b, x = w := fun x hx => by
      rcases hbw x hx with rfl | rfl
      · rfl
      · exact False.elim (h1 hx)
    have hdvd : w ∣ b.gcd := Multiset.dvd_gcd.mpr (fun x hx => by rw [hallw x hx])
    rw [hb.2.2.2] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  set k := b.count w
  set m := b.count 1
  have hbm : b = Multiset.replicate k w + Multiset.replicate m 1 := by
    ext x
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases hxw : x = w
    · rw [hxw]
      have hne : (1 : ℕ) ≠ w := by omega
      simp [k, hne]
    · by_cases hx1 : x = 1
      · rw [hx1]
        have hne : w ≠ 1 := by omega
        simp [m, hne]
      · simp only [show w ≠ x from Ne.symm hxw, show (1 : ℕ) ≠ x from Ne.symm hx1, ↓reduceIte, add_zero]
        exact Multiset.count_eq_zero.mpr (fun hxm => by
          rcases hbw x hxm with h | h <;> contradiction)
  have hm1 : 1 ≤ m := Multiset.count_pos.mpr h1b
  have hcard : k + m = b.card := by
    have := congrArg Multiset.card hbm
    simp only [Multiset.card_add, Multiset.card_replicate] at this
    omega
  have hsum : w * k + m = d := by
    have := congrArg Multiset.sum hbm
    simp only [hb.2.1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
    rw [mul_comm w k]; omega
  have hk2 : 2 ≤ k := by
    have hfilt : b.filter (2 ≤ ·) = Multiset.replicate k w := by
      rw [hbm, Multiset.filter_add]
      have h1 : (Multiset.replicate k w).filter (2 ≤ ·) = Multiset.replicate k w :=
        Multiset.filter_eq_self.mpr (fun x hx => by
          rw [Multiset.mem_replicate.mp hx |>.2]; omega)
      have h2 : (Multiset.replicate m 1).filter (2 ≤ ·) = 0 :=
        Multiset.filter_eq_nil.mpr (fun x hx => by
          rw [Multiset.mem_replicate.mp hx |>.2]; omega)
      rw [h1, h2, add_zero]
    rw [hfilt, Multiset.card_replicate] at hrb2
    exact hrb2
  exact ⟨w, k, m, hw3, hk2, hm1, hsum, hcard, hbm⟩

/-- Extract max element `v ≥ 3` and sorted tail `Lc`; if `c` is not `const+1`, `Lc` has a
    strict interior element `2 ≤ y < v` and `maxGapOk (v - 2) Lc`. -/
private lemma sh_decomp_max {d : ℕ} {c : Multiset ℕ}
    (hc : Branch d c) (hc3 : 3 ≤ c.card) (hr3c : 1 ≤ (c.filter (3 ≤ ·)).card) :
    ∃ (Lc : List ℕ) (v : ℕ), Lc.Pairwise (· ≤ ·) ∧ 3 ≤ v ∧
      c = v ::ₘ (Lc : Multiset ℕ) ∧
      (∀ y ∈ Lc, 1 ≤ y) ∧ (∀ y ∈ Lc, y ≤ v) ∧
      (¬ (∃ v0, 3 ≤ v0 ∧ ∀ y ∈ c, y = v0 ∨ y = 1) →
        (∃ y ∈ Lc, 2 ≤ y ∧ y < v) ∧ maxGapOk (v - 2) Lc) := by
  have hc_ne : c ≠ 0 := by intro h; rw [h] at hc3; simp at hc3
  rcases multiset_max_exists hc_ne with ⟨v, hv_mem, hv_max⟩
  have hv3 : 3 ≤ v := by
    have hne : c.filter (3 ≤ ·) ≠ 0 := by intro h; rw [h] at hr3c; simp at hr3c
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨y, hy⟩
    have hy3 := (Multiset.mem_filter.mp hy).2
    have hyv := hv_max y (Multiset.mem_filter.mp hy).1
    omega
  set cr := c.erase v
  set Lc := cr.sort (· ≤ ·)
  have hsc : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort cr (· ≤ ·)
  have hLc_coe : (Lc : Multiset ℕ) = cr := Multiset.sort_eq cr (· ≤ ·)
  have hc_eq : c = v ::ₘ (Lc : Multiset ℕ) := by
    rw [hLc_coe]; exact (Multiset.cons_erase hv_mem).symm
  have hLc_pos : ∀ y ∈ Lc, 1 ≤ y := fun y hy =>
    hc.1 y (Multiset.mem_of_mem_erase (hLc_coe ▸ Multiset.mem_coe.mpr hy))
  have hLc_le : ∀ y ∈ Lc, y ≤ v := fun y hy =>
    hv_max y (Multiset.mem_of_mem_erase (hLc_coe ▸ Multiset.mem_coe.mpr hy))
  refine ⟨Lc, v, hsc, hv3, hc_eq, hLc_pos, hLc_le, ?_⟩
  intro hnc
  have hmid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v := by
    by_contra hno; push Not at hno
    apply hnc; refine ⟨v, hv3, fun y hy => ?_⟩
    rw [hc_eq] at hy
    rcases Multiset.mem_cons.mp hy with rfl | hyL
    · left; rfl
    · have hyL' : y ∈ Lc := Multiset.mem_coe.mp hyL
      have hp := hLc_pos y hyL'
      have hl := hLc_le y hyL'
      by_cases h2 : 2 ≤ y
      · left; have := hno y hyL' h2; omega
      · right; omega
  have hgc : maxGapOk (v - 2) Lc := by
    rcases maxGapOk_w_sub2_or_1w hsc hv3 hLc_pos hLc_le with h | h1v
    · exact h
    · exfalso; rcases hmid with ⟨y, hy, h2, hlt⟩
      rcases h1v y hy with h | h <;> omega
  exact ⟨hmid, hgc⟩

/-- Universal `maxGapOk (w - 1) L` for any list bounded in `[1, w]`. -/
private lemma sh_maxGapOk_full {L : List ℕ} {w : ℕ}
    (hw2 : 2 ≤ w) (hlo : ∀ x ∈ L, 1 ≤ x) (hhi : ∀ x ∈ L, x ≤ w) :
    maxGapOk (w - 1) L := by
  intro i hi
  have h1 := hlo L[i] (List.getElem_mem (by omega))
  have h2 := hhi L[i + 1] (List.getElem_mem hi)
  omega

/-- Every submultiset of `{1, w}` satisfies `s.sum ≡ s.card (mod w - 1)`. -/
private lemma sh_const1_sub_mod {s : Multiset ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hs : ∀ x ∈ s, x = 1 ∨ x = w) :
    s.sum % (w - 1) = s.card % (w - 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := hs a (Multiset.mem_cons_self a t)
    have ht := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.sum_cons, Multiset.card_cons]
    rcases ha with ha1 | haw
    · rw [ha1, Nat.add_mod, ht, ← Nat.add_mod, add_comm]
    · have hw_eq : a + t.sum = (w - 1) + (1 + t.sum) := by omega
      rw [hw_eq, Nat.add_mod_left, Nat.add_mod, ht, ← Nat.add_mod, add_comm]

private lemma sh_const1_list_pairwise (a b w : ℕ) (hw1 : 1 ≤ w) :
    (List.replicate a 1 ++ List.replicate b w).Pairwise (· ≤ ·) := by
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
    List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
  intro x hx y hy
  rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]
  exact hw1

private lemma sh_const1_list_mem {a b w x : ℕ}
    (hx : x ∈ List.replicate a 1 ++ List.replicate b w) : x = 1 ∨ x = w := by
  rcases List.mem_append.mp hx with h1 | h2
  · left; exact (List.mem_replicate.mp h1).2
  · right; exact (List.mem_replicate.mp h2).2

private lemma sh_const1_list_minSum (a b w k : ℕ) (hk : k ≤ a + b) :
    minSum (List.replicate a 1 ++ List.replicate b w) k =
      if k ≤ a then k else a + w * (k - a) := by
  unfold minSum
  rw [List.take_append, List.take_replicate, List.take_replicate,
    List.sum_append, List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul]
  simp only [List.length_replicate]
  split_ifs with hka
  · have h1 : min k a = k := Nat.min_eq_left hka
    have h2 : k - a = 0 := by omega
    rw [h1, h2]; simp
  · have h1 : min k a = a := Nat.min_eq_right (by omega)
    have h2 : min (k - a) b = k - a := Nat.min_eq_left (by omega)
    rw [h1, h2]; ring

private lemma sh_const1_list_maxSum (a b w k : ℕ) (hk : k ≤ a + b) :
    maxSum (List.replicate a 1 ++ List.replicate b w) k =
      if k ≤ b then w * k else w * b + (k - b) := by
  have hcomp := minSum_add_maxSum_compl (List.replicate a 1 ++ List.replicate b w)
    (k := a + b - k) (by simp)
  have hlen : (List.replicate a 1 ++ List.replicate b w).length = a + b := by simp
  have hsum : (List.replicate a 1 ++ List.replicate b w).sum = a + w * b := by
    simp [List.sum_replicate, smul_eq_mul]; ring
  rw [hlen, hsum, show a + b - (a + b - k) = k by omega] at hcomp
  have hm := sh_const1_list_minSum a b w (a + b - k) (by omega)
  rw [hm] at hcomp
  by_cases hkb : k ≤ b
  · rw [if_pos hkb]
    by_cases hka : a + b - k ≤ a
    · rw [if_pos hka] at hcomp
      have : k = b := by omega
      subst this; omega
    · rw [if_neg hka] at hcomp
      have hmul : w * (a + b - k - a) + w * k = w * b := by
        have : (a + b - k - a) + k = b := by omega
        nlinarith
      omega
  · rw [if_neg hkb]
    have hka : a + b - k ≤ a := by omega
    rw [if_pos hka] at hcomp
    omega

/-- Shift `(d1, w1, v1)` by `±1` when hitting `(1, 1)` or `(w - 1, v - 1)` so both glued
    sides satisfy `3 ≤ w_i + v_i` whenever `7 ≤ w + v`. -/
private lemma sh_shift_step {p s w v d1 b1s c1s w1 v1 : ℕ}
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hd1_lo : p ≤ d1) (hd1_hi : d1 ≤ p + s)
    (hw1_lo : 1 ≤ w1) (hw1_hi : w1 ≤ w - 1)
    (hv1_lo : 1 ≤ v1) (hv1_hi : v1 ≤ v - 1)
    (hb1s : w1 + b1s = d1) (hc1s : v1 + c1s = d1)
    (hup : w1 = 1 ∧ v1 = 1 → d1 < p + s)
    (hdn : w1 = w - 1 ∧ v1 = v - 1 → p < d1) :
    ∃ d1' w1' w2' v1' v2' : ℕ,
      p ≤ d1' ∧ d1' ≤ p + s ∧
      w1' + b1s = d1' ∧ v1' + c1s = d1' ∧
      w1' + w2' = w ∧ v1' + v2' = v ∧
      1 ≤ w1' ∧ 1 ≤ w2' ∧ 1 ≤ v1' ∧ 1 ≤ v2' ∧
      3 ≤ w1' + v1' ∧ 3 ≤ w2' + v2' := by
  by_cases h11 : w1 = 1 ∧ v1 = 1
  · have hlt := hup h11
    refine ⟨d1 + 1, 2, w - 2, 2, v - 2, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases hhi : w1 = w - 1 ∧ v1 = v - 1
    · have hgt := hdn hhi
      refine ⟨d1 - 1, w - 2, 2, v - 2, 2, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · refine ⟨d1, w1, w - w1, v1, v - v1, hd1_lo, hd1_hi, hb1s, hc1s,
        by omega, by omega, hw1_lo, by omega, hv1_lo, by omega, by omega, by omega⟩

/-- Arbitrary-genus (`1 ≤ h`) 2-edge gluing with a reserved leaf `1 ∈ b2 ∨ 1 ∈ c2` on side 2. -/
private lemma sh_glue_leaf2_h {d d1 f1 f2 s h w v w1 w2 v1 v2 : ℕ}
    {b1 b2 c1 c2 : Multiset ℕ}
    (hh1 : 1 ≤ h) (hf1 : 2 ≤ f1) (hf2 : 3 ≤ f2) (hf12s : f1 + f2 + s = d)
    (hd1_lo : f1 ≤ d1) (hd1_hi : d1 ≤ f1 + s)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2)
    (hwv1 : 3 ≤ w1 + v1) (hwv2 : 3 ≤ w2 + v2)
    (hb1p : ∀ x ∈ b1, 1 ≤ x) (hb2p : ∀ x ∈ b2, 1 ≤ x)
    (hc1p : ∀ y ∈ c1, 1 ≤ y) (hc2p : ∀ y ∈ c2, 1 ≤ y)
    (hb1s : w1 + b1.sum = d1) (hc1s : v1 + c1.sum = d1)
    (hb2s : w2 + b2.sum = d - d1) (hc2s : v2 + c2.sum = d - d1)
    (hww : w1 + w2 = w) (hvv : v1 + v2 = v)
    (hcard1 : b1.card + c1.card + 2 * h + 1 = f1)
    (hcard2 : b2.card + c2.card = f2 - 1)
    (h1_2 : 1 ∈ b2 ∨ 1 ∈ c2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = w ::ₘ (b1 + b2) ∧
      fullCycleType z = v ::ₘ (c1 + c2) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcr := gc_glue_leaf_side2 (d := d) (d₁ := d1) (p := f1) (q := f2) (h := h)
    (w := w) (v := v) (b₁ := b1) (b₂ := b2) (c₁ := c1) (c₂ := c2)
    (w₁ := w1) (w₂ := w2) (v₁ := v1) (v₂ := v2)
    hh1 hf1 hf2 hd1_lo (by omega) (by omega)
    hw1 hw2 hv1 hv2 hwv1 hwv2 hb1p hb2p hc1p hc2p
    hb1s hc1s hb2s hc2s hww hvv
    (by simp only [Multiset.card_cons]; omega)
    (by omega) h1_2
  rcases hasR2Cross_to_realizable hcr with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, hfy, hfz, hxyz, htr⟩
  rw [hfx, show d - f1 - f2 = s by omega]

-- =========================================================================
-- Section 0: Core Universal Bounds, Master Gluing Engines, & Base13+h66
-- =========================================================================

/-- Universal upper bound `gcMinK Lb w p + gcMinK Lc v p ≤ p - 3` for all `h ≥ 2`. -/
private lemma h3_lo_p_le_sub3 {Lb Lc : List ℕ} {d h p q s w v : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hble : ∀ x ∈ Lb, x ≤ w) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s)
    (hpqs : p + q + s = d) (hsb_sum : Lb.sum + w = d) (hsc_sum : Lc.sum + v = d)
    (hcard : Lb.length + Lc.length + 2 * h + 2 = p + q) :
    gcMinK Lb w p + gcMinK Lc v p ≤ p - 3 := by
  have h1 := gcMinK_mul_le hsb hble (by omega) (t := p) (by clear * - hsb_sum hpqs hq4 hs1; omega)
  have h2 := gcMinK_mul_le hsc hcle (by omega) (t := p) (by clear * - hsc_sum hpqs hq4 hs1; omega)
  rw [hsb_sum] at h1; rw [hsc_sum] at h2
  have hsum : (gcMinK Lb w p + gcMinK Lc v p) * d ≤ (p + q - 2 * h) * p := by
    have hadd := add_le_add h1 h2
    have hl : gcMinK Lb w p * d + gcMinK Lc v p * d = (gcMinK Lb w p + gcMinK Lc v p) * d := by ring
    have hr : (Lb.length + 1) * p + (Lc.length + 1) * p = (p + q - 2 * h) * p := by
      have : Lb.length + 1 + (Lc.length + 1) = p + q - 2 * h := by clear * - hcard; omega
      rw [← add_mul, this]
    omega
  have hlt : (p + q - 2 * h) * p < (p - 2) * d := by
    have h1' : (p + q - 2 * h) * p + 2 * h * p = (p + q) * p := by
      have : p + q - 2 * h + 2 * h = p + q := by clear * - hcard; omega
      rw [← add_mul, this]
    have h2' : (p - 2) * d + 2 * d = p * d := by
      have : p - 2 + 2 = p := by clear * - hq4 hqp; omega
      rw [← add_mul, this]
    nlinarith only [h1', h2', hpqs, hh2, hq4, hqp, hs1]
  have hd_pos : 0 < d := by clear * - hpqs hq4; omega
  have hlt2 : gcMinK Lb w p + gcMinK Lc v p < p - 2 := by
    by_contra hge; push Not at hge
    have := Nat.mul_le_mul_right d hge
    omega
  omega

/-- Complement identity `gcMaxK(p + s) + gcMinK(q) = Lb.length + Lc.length = p + q - 2 * h - 2`. -/
private lemma h3_hi_p_add_lo_q {Lb Lc : List ℕ} {d h p q s w v : ℕ}
    (hpqs : p + q + s = d) (hsb_sum : Lb.sum + w = d) (hsc_sum : Lc.sum + v = d)
    (hcard : Lb.length + Lc.length + 2 * h + 2 = p + q)
    (hq_b : q ≤ Lb.sum + (w - 1)) (hq_c : q ≤ Lc.sum + (v - 1)) :
    gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s) + (gcMinK Lb w q + gcMinK Lc v q) =
      p + q - 2 * h - 2 := by
  have hb_sp := (gcMinK_spec (L := Lb) (w := w) (t := q) hq_b).1
  have hc_sp := (gcMinK_spec (L := Lc) (w := v) (t := q) hq_c).1
  unfold gcMaxK
  rw [show Lb.sum + w - (p + s) = q by clear * - hsb_sum hpqs; omega,
      show Lc.sum + v - (p + s) = q by clear * - hsc_sum hpqs; omega]
  clear * - hb_sp hc_sp hcard; omega

/-- Helper: for any sorted `L` (`∀ x ∈ L, 1 ≤ x`, `x ≤ w`, `3 ≤ w`), if `k = gcMinK L w t ≥ 1`
    and `t ≤ L.sum + (w - 1)`, then either `2 * k + w ≤ t + 2` (or `2 * k + w ≤ t + 1` when
    `k ≥ 2` and `∃ x ∈ L, 3 ≤ x`), or `L.sum - L.length + (w - 1) + k ≤ t`. -/
private lemma h3_gcMinK_dichotomy {L : List ℕ} {w t : ℕ}
    (hs : L.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ L, 1 ≤ x) (hw3 : 3 ≤ w)
    (ht : t ≤ L.sum + (w - 1)) (hk1 : 1 ≤ gcMinK L w t) :
    (2 * gcMinK L w t + w ≤ t + 2 ∧
      ((2 ≤ gcMinK L w t ∧ ∃ x ∈ L, 3 ≤ x) → 2 * gcMinK L w t + w ≤ t + 1)) ∨
    (L.sum + (w - 1) + gcMinK L w t ≤ L.length + t) := by
  set k := gcMinK L w t
  have hsp := gcMinK_spec (L := L) (w := w) (t := t) ht
  have hlt : maxSum L (k - 1) + (w - 1) < t := hsp.2.2 (k - 1) (by omega)
  have hk_le : k - 1 ≤ L.length := by omega
  set R := L.drop (L.length - (k - 1))
  have hR_len : R.length = k - 1 := by simp [R]; omega
  have hR_sum : R.sum = maxSum L (k - 1) := rfl
  by_cases hall2 : ∀ x ∈ R, 2 ≤ x
  · left
    have hge2 : 2 * (k - 1) ≤ R.sum := by
      have h1 : ∀ M : List ℕ, (∀ x ∈ M, 2 ≤ x) → 2 * M.length ≤ M.sum := fun M => by
        induction M with
        | nil => intro _; simp
        | cons a tl ih =>
          intro hM; simp only [List.length_cons, List.sum_cons]
          have := hM a List.mem_cons_self
          have := ih (fun y hy => hM y (List.mem_cons_of_mem _ hy))
          omega
      simpa [hR_len] using h1 R hall2
    refine ⟨by rw [hR_sum] at hge2; clear * - hge2 hlt hw3 hk1; omega, ?_⟩
    rintro ⟨hk2, x0, hx0, hx03⟩
    have hlast_ge3 : 3 ≤ L[L.length - 1]'(by clear * - hsp hk1; omega) := by
      rcases List.getElem_of_mem hx0 with ⟨i, hi, rfl⟩
      by_cases heq : i = L.length - 1
      · subst heq; exact hx03
      · have := List.pairwise_iff_getElem.mp hs i (L.length - 1) hi (by omega) (by omega)
        omega
    have hR_ne : R ≠ [] := by intro h; rw [h] at hR_len; simp at hR_len; omega
    have hR_last : L[L.length - 1]'(by clear * - hsp hk1; omega) ∈ R := by
      have hidx : L.length - (k - 1) + (k - 2) = L.length - 1 := by clear * - hsp hk2; omega
      have : R[k - 2]'(by rw [hR_len]; omega) = L[L.length - 1]'(by clear * - hsp hk1; omega) := by
        simp [R, hidx]
      rw [← this]; exact List.getElem_mem _
    have hge2p1 : 2 * (k - 1) + 1 ≤ R.sum := by
      have h1 : ∀ M : List ℕ, (∀ x ∈ M, 2 ≤ x) → (∃ z ∈ M, 3 ≤ z) → 2 * M.length + 1 ≤ M.sum := fun M => by
        induction M with
        | nil => intro _ ⟨z, hz, _⟩; simp at hz
        | cons a tl ih =>
          intro hM ⟨z, hz, hz3⟩
          simp only [List.length_cons, List.sum_cons]
          rcases List.mem_cons.mp hz with rfl | hztl
          · have htl := List.sum_le_sum (l := tl) (f := fun _ => 2) (g := id) (fun y hy => hM y (List.mem_cons_of_mem _ hy))
            simp at htl; omega
          · have := hM a List.mem_cons_self
            have := ih (fun y hy => hM y (List.mem_cons_of_mem _ hy)) ⟨z, hztl, hz3⟩
            omega
      simpa [hR_len] using h1 R hall2 ⟨_, hR_last, hlast_ge3⟩
    rw [hR_sum] at hge2p1; clear * - hge2p1 hlt hw3 hk2; omega
  · right
    push Not at hall2
    rcases hall2 with ⟨y, hyR, hy_lt2⟩
    have hy_eq1 : y = 1 := by
      have := hpos y (List.mem_of_mem_drop hyR); omega
    -- Every element of L.take (L.length - (k - 1)) is <= y = 1, hence = 1!
    set P := L.take (L.length - (k - 1))
    have hP_le1 : ∀ x ∈ P, x ≤ 1 := by
      intro x hxP
      rcases List.getElem_of_mem hxP with ⟨i, hi, rfl⟩
      rcases List.getElem_of_mem hyR with ⟨j, hj, hy_get⟩
      have hi_lt : i < L.length - (k - 1) := by
        simp only [P, List.length_take] at hi; omega
      have hgetP : P[i]'hi = L[i]'(by omega) := List.getElem_take
      have hgetR : R[j]'hj = L[L.length - (k - 1) + j]'(by rw [hR_len] at hj; omega) := List.getElem_drop
      have hle := List.pairwise_iff_getElem.mp hs i (L.length - (k - 1) + j) (by omega)
        (by rw [hR_len] at hj; omega) (by omega)
      rw [hgetP]; rw [hgetR] at hy_get; omega
    have hP_sum : P.sum ≤ P.length := by
      have h1 : ∀ M : List ℕ, (∀ x ∈ M, x ≤ 1) → M.sum ≤ M.length := fun M => by
        induction M with
        | nil => intro _; simp
        | cons a tl ih =>
          intro hM; simp only [List.length_cons, List.sum_cons]
          have := hM a List.mem_cons_self
          have := ih (fun z hz => hM z (List.mem_cons_of_mem _ hz))
          omega
      exact h1 P hP_le1
    have hsplit_sum : P.sum + R.sum = L.sum := by
      rw [← List.sum_append, List.take_append_drop]
    have hP_len : P.length = L.length - (k - 1) := by simp [P]
    rw [hR_sum] at hsplit_sum
    clear * - hP_sum hsplit_sum hP_len hlt hk_le hk1 hw3; omega

/-- Universal upper bound `gcMinK Lb w q + gcMinK Lc v q ≤ q - 2` (and hence
    `p - 2 * h ≤ gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s)`) for ALL `H3` triples! -/
private lemma h3_lo_q_le_sub2 {Lb Lc : List ℕ} {d h p q s w v : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hbp : ∀ x ∈ Lb, 1 ≤ x) (hcp : ∀ y ∈ Lc, 1 ≤ y)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s)
    (hpqs : p + q + s = d) (hsb_sum : Lb.sum + w = d) (hsc_sum : Lc.sum + v = d)
    (hcard : Lb.length + Lc.length + 2 * h + 2 = p + q) :
    gcMinK Lb w q + gcMinK Lc v q ≤ q - 2 := by
  have hqb : q ≤ Lb.sum + (w - 1) := by clear * - hsb_sum hpqs hq4 hqp hs1; omega
  have hqc : q ≤ Lc.sum + (v - 1) := by clear * - hsc_sum hpqs hq4 hqp hs1; omega
  set kb := gcMinK Lb w q
  set kc := gcMinK Lc v q
  have hkb_sp := gcMinK_spec (L := Lb) (w := w) (t := q) hqb
  have hkc_sp := gcMinK_spec (L := Lc) (w := v) (t := q) hqc
  have hle_single : ∀ {L : List ℕ} {u : ℕ}, (∀ x ∈ L, 1 ≤ x) → 3 ≤ u → q ≤ L.sum + (u - 1) →
      gcMinK L u q ≤ q - 2 := fun {L} {u} hp hu3 hqu => by
    have hsp := gcMinK_spec (L := L) (w := u) (t := q) hqu
    by_contra hgt; push Not at hgt
    have hlt := hsp.2.2 (q - 2) (by clear * - hgt; omega)
    have hlen : q - 2 ≤ L.length := by clear * - hsp hgt; omega
    have hms : q - 2 ≤ maxSum L (q - 2) := by
      have h1 : ∀ M : List ℕ, (∀ x ∈ M, 1 ≤ x) → M.length ≤ M.sum := fun M => by
        induction M with
        | nil => intro _; simp
        | cons a tl ih =>
          intro hM; simp only [List.length_cons, List.sum_cons]
          have := hM a List.mem_cons_self
          have := ih (fun z hz => hM z (List.mem_cons_of_mem _ hz)); omega
      have h2 := h1 (L.drop (L.length - (q - 2))) (fun z hz => hp z (List.mem_of_mem_drop hz))
      simp only [List.length_drop] at h2
      have : L.length - (L.length - (q - 2)) = q - 2 := by clear * - hlen; omega
      rw [this] at h2; exact h2
    clear * - hlt hms hu3 hq4; omega
  by_cases hkb0 : kb = 0
  · rw [hkb0, zero_add]; exact hle_single hcp hv3 hqc
  · by_cases hkc0 : kc = 0
    · rw [hkc0, add_zero]; exact hle_single hbp hw3 hqb
    · rcases h3_gcMinK_dichotomy hsb hbp hw3 hqb (by omega) with ⟨hb1, hb3⟩ | hb2
      · rcases h3_gcMinK_dichotomy hsc hcp hv3 hqc (by omega) with ⟨hc1, hc3⟩ | hc2
        · -- Both Case 1: if w + v >= 7 or either side has >= 3 element, done!
          by_cases hwv7 : 7 ≤ w + v
          · clear * - hb1 hc1 hwv7 hq4; omega
          · have hwv33 : w = 3 ∧ v = 3 := by clear * - hw3 hv3 hwv7; omega
            have hex3 : (∃ x ∈ Lb, 3 ≤ x) ∨ (∃ y ∈ Lc, 3 ≤ y) := by
              by_contra hno; push Not at hno
              have hsum_le : ∀ M : List ℕ, (∀ x ∈ M, x ≤ 2) → M.sum ≤ 2 * M.length := fun M => by
                induction M with
                | nil => intro _; simp
                | cons a tl ih =>
                  intro hM; simp only [List.length_cons, List.sum_cons]
                  have := hM a List.mem_cons_self
                  have := ih (fun z hz => hM z (List.mem_cons_of_mem _ hz)); omega
              have h1 := hsum_le Lb (fun x hx => by have := hno.1 x hx; omega)
              have h2 := hsum_le Lc (fun y hy => by have := hno.2 y hy; omega)
              clear * - h1 h2 hsb_sum hsc_sum hwv33 hcard hpqs hs1 hh2; omega
            rcases hex3 with hb_ex3 | hc_ex3
            · by_cases hkb2 : 2 ≤ kb
              · have := hb3 ⟨hkb2, hb_ex3⟩; clear * - this hc1 hw3 hv3 hq4; omega
              · clear * - hkb2 hc1 hv3 hq4; omega
            · by_cases hkc2 : 2 ≤ kc
              · have := hc3 ⟨hkc2, hc_ex3⟩; clear * - this hb1 hw3 hv3 hq4; omega
              · clear * - hkc2 hb1 hw3 hq4; omega
        · -- c in Case 2: Lc.sum + (v - 1) + kc <= Lc.length + q => Lc.length >= p + s + kc - 1
          clear * - hc2 hsc_sum hkb_sp hcard hpqs hs1 hh2 hv3; omega
      · -- b in Case 2
        clear * - hb2 hsb_sum hkc_sp hcard hpqs hs1 hh2 hw3; omega

/-- Corollary: `p - 2 * h ≤ gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s)`. -/
private lemma h3_hi_p_ge_sub_2h {Lb Lc : List ℕ} {d h p q s w v : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hbp : ∀ x ∈ Lb, 1 ≤ x) (hcp : ∀ y ∈ Lc, 1 ≤ y)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s)
    (hpqs : p + q + s = d) (hsb_sum : Lb.sum + w = d) (hsc_sum : Lc.sum + v = d)
    (hcard : Lb.length + Lc.length + 2 * h + 2 = p + q) :
    p - 2 * h ≤ gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s) := by
  have h1 := h3_lo_q_le_sub2 hsb hsc hbp hcp hw3 hv3 hh2 hq4 hqp hs1 hpqs hsb_sum hsc_sum hcard
  have h2 := h3_hi_p_add_lo_q hpqs hsb_sum hsc_sum hcard
    (by clear * - hsb_sum hpqs hq4 hqp hs1; omega) (by clear * - hsc_sum hpqs hq4 hqp hs1; omega)
  clear * - h1 h2 hq4; omega

/-- Pointwise shifted Const+1 vs `maxGapOk (v - 2)` split helper (`w + v ≥ 7`). -/
private lemma h3_const1_point {Lb Lc : List ℕ} {w v sb d1 p_ s target : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hbp : ∀ x ∈ Lb, 1 ≤ x) (hcp : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ w) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hnot_all_b : Lb = [] ∨ ∃ x ∈ Lb, x < w) (hnot_all_c : Lc = [] ∨ ∃ y ∈ Lc, y < v)
    (hgc : maxGapOk (v - 2) Lc)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v) (hs1 : 1 ≤ s)
    (hd1_lo : p_ ≤ d1) (hd1_hi : d1 ≤ p_ + s) (hsb_lo : sb + 1 ≤ d1)
    (hb_hi : d1 ≤ Lb.sum + (w - 1) + sb) (hc_hi : d1 ≤ Lc.sum + (v - 1))
    (hfl : gcMinK Lb w (d1 - sb) + gcMinK Lc v d1 ≤ target)
    (hfu : target ≤ gcMaxK Lb w (d1 - sb) + gcMaxK Lc v d1)
    (hup_ok : d1 = p_ + s →
      minSum Lc (max (gcMinK Lc v d1) (target - gcMaxK Lb w (d1 - sb))) + 2 ≤ d1 ∨
      (maxGapOk (w - 2) Lb ∧
        minSum Lb (target - max (gcMinK Lc v d1) (target - gcMaxK Lb w (d1 - sb))) + 2 ≤ d1 - sb) ∨
      ((∀ x ∈ Lb, x = 1 ∨ x = w) ∧
        1 + (d1 - sb - 1 - (target - max (gcMinK Lc v d1) (target - gcMaxK Lb w (d1 - sb)))) % (w - 1) ≥ 2))
    (hdn_ok : d1 = p_ →
      d1 ≤ maxSum Lc (min (gcMaxK Lc v d1) (target - gcMinK Lb w (d1 - sb))) + (v - 2) ∨
      (maxGapOk (w - 2) Lb ∧
        d1 - sb ≤ maxSum Lb (target - min (gcMaxK Lc v d1) (target - gcMinK Lb w (d1 - sb))) + (w - 2)) ∨
      ((∀ x ∈ Lb, x = 1 ∨ x = w) ∧
        1 + (d1 - sb - 1 - (target - min (gcMaxK Lc v d1) (target - gcMinK Lb w (d1 - sb)))) % (w - 1) ≤ w - 2)) :
    ∃ (d1' : ℕ) (b₁ b₂ c₁ c₂ : Multiset ℕ) (w₁ w₂ v₁ v₂ : ℕ),
      p_ ≤ d1' ∧ d1' ≤ p_ + s ∧
      (Lb : Multiset ℕ) = b₁ + b₂ ∧ (Lc : Multiset ℕ) = c₁ + c₂ ∧
      b₁.card + c₁.card = target ∧
      w₁ + sb + b₁.sum = d1' ∧ v₁ + c₁.sum = d1' ∧
      w₁ + w₂ = w ∧ v₁ + v₂ = v ∧
      1 ≤ w₁ ∧ 1 ≤ w₂ ∧ 1 ≤ v₁ ∧ 1 ≤ v₂ ∧
      3 ≤ w₁ + v₁ ∧ 3 ≤ w₂ + v₂ := by
  set kbm := gcMinK Lb w (d1 - sb); set kbM := gcMaxK Lb w (d1 - sb)
  set kcm := gcMinK Lc v d1; set kcM := gcMaxK Lc v d1
  have hbm_le : kbm ≤ kbM := gcMinK_le_gcMaxK hsb hbp hble (by clear * - hw3; omega)
    (by clear * - hsb_lo; omega) (by clear * - hb_hi; omega) hnot_all_b
  have hcm_le : kcm ≤ kcM := gcMinK_le_gcMaxK hsc hcp hcle (by clear * - hv3; omega)
    (by clear * - hsb_lo; omega) hc_hi hnot_all_c
  have hbm_sp := gcMinK_spec (L := Lb) (w := w) (t := d1 - sb) (by clear * - hb_hi; omega)
  have hbM_sp := gcMaxK_spec (L := Lb) (w := w) (t := d1 - sb) (by clear * - hw3; omega)
    (by clear * - hsb_lo; omega) (by clear * - hb_hi hw3; omega)
  have hcm_sp := gcMinK_spec (L := Lc) (w := v) (t := d1) hc_hi
  have hcM_sp := gcMaxK_spec (L := Lc) (w := v) (t := d1) (by clear * - hv3; omega)
    (by clear * - hsb_lo; omega) (by clear * - hc_hi hv3; omega)
  have hgb_full : maxGapOk (w - 1) Lb := sh_maxGapOk_full (by clear * - hw3; omega) hbp hble
  -- Pick kc depending on whether d1 = p_ + s (minimize kc) or d1 = p_ (maximize kc)!
  set kc := if d1 = p_ + s then max kcm (target - kbM) else min kcM (target - kbm)
  set kb := target - kc
  have hkc_lo : kcm ≤ kc := by dsimp only [kc]; split_ifs <;> clear * - hfl hfu hbm_le hcm_le <;> omega
  have hkc_hi : kc ≤ kcM := by dsimp only [kc]; split_ifs <;> clear * - hfl hfu hbm_le hcm_le <;> omega
  have hkc_le_t : kc ≤ target := by dsimp only [kc]; split_ifs <;> clear * - hfl hfu hbm_le hcm_le <;> omega
  have hkb_add_kc : kb + kc = target := by dsimp only [kb]; clear * - hkc_le_t; omega
  have hkb_lo : kbm ≤ kb := by dsimp only [kb, kc]; split_ifs <;> clear * - hfl hfu hbm_le hcm_le <;> omega
  have hkb_hi : kb ≤ kbM := by dsimp only [kb, kc]; split_ifs <;> clear * - hfl hfu hbm_le hcm_le <;> omega
  have hkb_len : kb ≤ Lb.length := le_trans hkb_hi hbM_sp.1
  have hkc_len : kc ≤ Lc.length := le_trans hkc_hi hcM_sp.1
  have hmb_lo : minSum Lb kb + 1 ≤ d1 - sb :=
    le_trans (Nat.add_le_add_right (minSum_mono Lb hkb_hi) 1) hbM_sp.2.1
  have hmb_hi : d1 - sb ≤ maxSum Lb kb + (w - 1) :=
    le_trans hbm_sp.2.1 (Nat.add_le_add_right (maxSum_mono Lb hkb_lo) _)
  have hmc_lo : minSum Lc kc + 1 ≤ d1 :=
    le_trans (Nat.add_le_add_right (minSum_mono Lc hkc_hi) 1) hcM_sp.2.1
  have hmc_hi : d1 ≤ maxSum Lc kc + (v - 1) :=
    le_trans hcm_sp.2.1 (Nat.add_le_add_right (maxSum_mono Lc hkc_lo) _)
  have hit_c_range : ∀ (Ac Bc : ℕ), d1 - (v - 1) ≤ Ac → Bc ≤ d1 - 1 → Ac ≤ Bc →
      minSum Lc kc ≤ Bc → Ac ≤ maxSum Lc kc →
      (Ac ≤ minSum Lc kc ∨ maxSum Lc kc ≤ Bc ∨ v - 2 ≤ Bc - Ac + 1) →
      ∃ c₁ c₂ : Multiset ℕ, (Lc : Multiset ℕ) = c₁ + c₂ ∧ c₁.card = kc ∧ Ac ≤ c₁.sum ∧ c₁.sum ≤ Bc :=
    fun Ac Bc _ _ hAB h1 h2 h3 => discrete_ivt_sorted hsc hgc hkc_len hAB h1 h2 h3
  have hAc_full : d1 - (v - 1) ≤ minSum Lc kc ∨ maxSum Lc kc ≤ d1 - 1 ∨
      v - 2 ≤ (d1 - 1) - (d1 - (v - 1)) + 1 := by
    by_cases h1 : d1 < v
    · left; clear * - h1; omega
    · right; right; clear * - h1 hv3; omega
  by_cases hb_up : d1 = p_ + s ∧ maxGapOk (w - 2) Lb ∧ minSum Lb kb + 2 ≤ d1 - sb
  · rcases hb_up with ⟨hd1_eq, hgb2, hmn2⟩
    have hAb2 : d1 - sb - (w - 1) ≤ minSum Lb kb ∨ maxSum Lb kb ≤ d1 - sb - 2 ∨
        w - 2 ≤ (d1 - sb - 2) - (d1 - sb - (w - 1)) + 1 := by
      by_cases h1 : d1 - sb < w
      · left; clear * - h1; omega
      · right; right; clear * - h1 hw3; omega
    rcases discrete_ivt_sorted hsb hgb2 hkb_len (by clear * - hw3; omega : d1 - sb - (w - 1) ≤ d1 - sb - 2)
        (by clear * - hmn2; omega) (by clear * - hmb_hi; omega) hAb2 with ⟨b₁, b₂, hLb, hb1c, hb1_lo, hb1_hi⟩
    set w1 := d1 - sb - b₁.sum
    have hw1_b : 2 ≤ w1 ∧ w1 ≤ w - 1 ∧ w1 + b₁.sum = d1 - sb := by clear * - hb1_lo hb1_hi hw3 hmn2; omega
    rcases hit_c_range (d1 - (v - 1)) (d1 - 1) le_rfl le_rfl (by clear * - hv3; omega)
        (by clear * - hmc_lo; omega) (by clear * - hmc_hi; omega) hAc_full with
      ⟨c₁, c₂, hLc, hc1c, hc1_lo, hc1_hi⟩
    set v1 := d1 - c₁.sum
    have hv1_b : 1 ≤ v1 ∧ v1 ≤ v - 1 ∧ v1 + c₁.sum = d1 := by clear * - hc1_lo hc1_hi hv3 hsb_lo; omega
    rcases sh_shift_step (p := p_) (s := s) (w := w) (v := v) (d1 := d1)
      (b1s := sb + b₁.sum) (c1s := c₁.sum) (w1 := w1) (v1 := v1)
      hw3 hv3 hwv7 hd1_lo hd1_hi (by clear * - hw1_b; omega) hw1_b.2.1 hv1_b.1 hv1_b.2.1
      (by clear * - hw1_b hsb_lo; omega) hv1_b.2.2
      (by rintro ⟨hw11, _⟩; clear * - hw11 hw1_b; omega)
      (by intro _; clear * - hd1_eq hs1; omega) with
      ⟨d1', w1', w2', v1', v2', hd1'l, hd1'h, hsb1', hsc1', hww', hvv', hw1'1, hw2'1, hv1'1, hv2'1, hwv1', hwv2'⟩
    exact ⟨d1', b₁, b₂, c₁, c₂, w1', w2', v1', v2', hd1'l, hd1'h, hLb, hLc,
      by clear * - hb1c hc1c hkb_add_kc; omega, by clear * - hsb1'; omega, hsc1',
      hww', hvv', hw1'1, hw2'1, hv1'1, hv2'1, hwv1', hwv2'⟩
  · by_cases hb_dn : d1 = p_ ∧ maxGapOk (w - 2) Lb ∧ d1 - sb ≤ maxSum Lb kb + (w - 2)
    · rcases hb_dn with ⟨hd1_eq, hgb2, hmx2⟩
      have hAb2 : d1 - sb - (w - 2) ≤ minSum Lb kb ∨ maxSum Lb kb ≤ d1 - sb - 1 ∨
          w - 2 ≤ (d1 - sb - 1) - (d1 - sb - (w - 2)) + 1 := by
        by_cases h1 : d1 - sb < w - 1
        · left; clear * - h1; omega
        · right; right; clear * - h1 hw3; omega
      rcases discrete_ivt_sorted hsb hgb2 hkb_len (by clear * - hw3; omega : d1 - sb - (w - 2) ≤ d1 - sb - 1)
          (by clear * - hmb_lo; omega) (by clear * - hmx2; omega) hAb2 with ⟨b₁, b₂, hLb, hb1c, hb1_lo, hb1_hi⟩
      set w1 := d1 - sb - b₁.sum
      have hw1_b : 1 ≤ w1 ∧ w1 ≤ w - 2 ∧ w1 + b₁.sum = d1 - sb := by clear * - hb1_lo hb1_hi hw3 hsb_lo; omega
      rcases hit_c_range (d1 - (v - 1)) (d1 - 1) le_rfl le_rfl (by clear * - hv3; omega)
          (by clear * - hmc_lo; omega) (by clear * - hmc_hi; omega) hAc_full with
        ⟨c₁, c₂, hLc, hc1c, hc1_lo, hc1_hi⟩
      set v1 := d1 - c₁.sum
      have hv1_b : 1 ≤ v1 ∧ v1 ≤ v - 1 ∧ v1 + c₁.sum = d1 := by clear * - hc1_lo hc1_hi hv3 hsb_lo; omega
      rcases sh_shift_step (p := p_) (s := s) (w := w) (v := v) (d1 := d1)
        (b1s := sb + b₁.sum) (c1s := c₁.sum) (w1 := w1) (v1 := v1)
        hw3 hv3 hwv7 hd1_lo hd1_hi hw1_b.1 (by clear * - hw1_b hw3; omega) hv1_b.1 hv1_b.2.1
        (by clear * - hw1_b hsb_lo; omega) hv1_b.2.2
        (by intro _; clear * - hd1_eq hs1; omega)
        (by rintro ⟨hw1m, _⟩; clear * - hw1m hw1_b hw3; omega) with
        ⟨d1', w1', w2', v1', v2', hd1'l, hd1'h, hsb1', hsc1', hww', hvv', hw1'1, hw2'1, hv1'1, hv2'1, hwv1', hwv2'⟩
      exact ⟨d1', b₁, b₂, c₁, c₂, w1', w2', v1', v2', hd1'l, hd1'h, hLb, hLc,
        by clear * - hb1c hc1c hkb_add_kc; omega, by clear * - hsb1'; omega, hsc1',
        hww', hvv', hw1'1, hw2'1, hv1'1, hv2'1, hwv1', hwv2'⟩
    · -- Hit b1 in [d1 - sb - (w - 1), d1 - sb - 1] via discrete_ivt_sorted (G := w - 1)!
      have hAb_cond : d1 - sb - (w - 1) ≤ minSum Lb kb ∨ maxSum Lb kb ≤ d1 - sb - 1 ∨
          w - 1 ≤ (d1 - sb - 1) - (d1 - sb - (w - 1)) + 1 := by
        by_cases h1 : d1 - sb < w
        · left; clear * - h1; omega
        · right; right; clear * - h1 hw3; omega
      rcases discrete_ivt_sorted hsb hgb_full hkb_len (by clear * - hw3; omega : d1 - sb - (w - 1) ≤ d1 - sb - 1)
          (by clear * - hmb_lo; omega) (by clear * - hmb_hi; omega) hAb_cond with ⟨b₁, b₂, hLb, hb1c, hb1_lo, hb1_hi⟩
      set w1 := d1 - sb - b₁.sum
      have hw1_b : 1 ≤ w1 ∧ w1 ≤ w - 1 ∧ w1 + b₁.sum = d1 - sb := by clear * - hb1_lo hb1_hi hw3 hsb_lo; omega
      have hmod_w1 : (∀ x ∈ Lb, x = 1 ∨ x = w) → w1 = 1 + (d1 - sb - 1 - kb) % (w - 1) := by
        intro h1w
        have hb1_1w : ∀ x ∈ b₁, x = 1 ∨ x = w := fun x hx =>
          h1w x (Multiset.mem_coe.mp (hLb ▸ Multiset.mem_add.mpr (Or.inl hx)))
        have hmod := sh_const1_sub_mod (by clear * - hw3; omega : 2 ≤ w) hb1_1w
        rw [hb1c] at hmod
        have h1 : (w1 - 1) % (w - 1) = (d1 - sb - 1 - kb) % (w - 1) := by
          have hsum_eq : (w1 - 1) + b₁.sum = d1 - sb - 1 := by clear * - hw1_b; omega
          have hkb_le_sum : kb ≤ b₁.sum := by
            have := h2_ms_ge_sum (m := b₁) (k := 1) (fun x hx => hbp x (Multiset.mem_coe.mp (hLb ▸ Multiset.mem_add.mpr (Or.inl hx))))
            rw [one_mul, hb1c] at this; exact this
          have hdiff_eq : d1 - sb - 1 - kb = (w1 - 1) + (b₁.sum - kb) := by clear * - hsum_eq hkb_le_sum; omega
          have hdvd : (w - 1) ∣ (b₁.sum - kb) := dvd_sub_of_mod_eq hkb_le_sum hmod.symm
          rcases hdvd with ⟨q0, hq0⟩
          rw [hdiff_eq, hq0, Nat.add_mul_mod_self_left]
        rw [Nat.mod_eq_of_lt (by clear * - hw1_b hw3; omega : w1 - 1 < w - 1)] at h1
        clear * - h1 hw1_b; omega
      by_cases h1_case : w1 = 1 ∧ minSum Lc kc + 2 ≤ d1
      · have hAc_c : d1 - (v - 1) ≤ minSum Lc kc ∨ maxSum Lc kc ≤ d1 - 2 ∨
            v - 2 ≤ (d1 - 2) - (d1 - (v - 1)) + 1 := by
          by_cases h1 : d1 < v
          · left; clear * - h1; omega
          · right; right; clear * - h1 hv3; omega
        rcases hit_c_range (d1 - (v - 1)) (d1 - 2) le_rfl (by clear * - h1_case; omega)
            (by clear * - hv3; omega) (by clear * - h1_case; omega) (by clear * - hmc_hi; omega) hAc_c with
          ⟨c₁, c₂, hLc, hc1c, hc1_lo, hc1_hi⟩
        set v1 := d1 - c₁.sum
        have hv1_b : 2 ≤ v1 ∧ v1 ≤ v - 1 ∧ v1 + c₁.sum = d1 := by clear * - hc1_lo hc1_hi hv3 h1_case; omega
        exact ⟨d1, b₁, b₂, c₁, c₂, w1, w - w1, v1, v - v1, hd1_lo, hd1_hi, hLb, hLc,
          by clear * - hb1c hc1c hkb_add_kc; omega, by clear * - hw1_b hsb_lo; omega, hv1_b.2.2,
          by clear * - hw1_b hw3; omega, by clear * - hv1_b hv3; omega,
          hw1_b.1, by clear * - hw1_b hw3; omega, by clear * - hv1_b; omega, by clear * - hv1_b hv3; omega,
          by clear * - hw1_b hv1_b; omega, by clear * - hw1_b hv1_b hw3 hv3 h1_case; omega⟩
      · by_cases h2_case : w1 = w - 1 ∧ d1 ≤ maxSum Lc kc + (v - 2)
        · have hAc_c : d1 - (v - 2) ≤ minSum Lc kc ∨ maxSum Lc kc ≤ d1 - 1 ∨
              v - 2 ≤ (d1 - 1) - (d1 - (v - 2)) + 1 := by
            by_cases h1 : d1 < v - 1
            · left; clear * - h1; omega
            · right; right; clear * - h1 hv3; omega
          rcases hit_c_range (d1 - (v - 2)) (d1 - 1) (by clear * - hv3; omega) le_rfl
              (by clear * - hv3; omega) (by clear * - hmc_lo; omega) (by clear * - h2_case; omega) hAc_c with
            ⟨c₁, c₂, hLc, hc1c, hc1_lo, hc1_hi⟩
          set v1 := d1 - c₁.sum
          have hv1_b : 1 ≤ v1 ∧ v1 ≤ v - 2 ∧ v1 + c₁.sum = d1 := by clear * - hc1_lo hc1_hi hv3 hsb_lo; omega
          exact ⟨d1, b₁, b₂, c₁, c₂, w1, w - w1, v1, v - v1, hd1_lo, hd1_hi, hLb, hLc,
            by clear * - hb1c hc1c hkb_add_kc; omega, by clear * - hw1_b hsb_lo; omega, hv1_b.2.2,
            by clear * - hw1_b hw3; omega, by clear * - hv1_b hv3; omega,
            hw1_b.1, by clear * - hw1_b hw3; omega, hv1_b.1, by clear * - hv1_b hv3; omega,
            by clear * - hw1_b hv1_b hw3 h2_case; omega, by clear * - hw1_b hv1_b hw3 hv3; omega⟩
        · -- General hit in [d1 - (v - 1), d1 - 1] + sh_shift_step!
          rcases hit_c_range (d1 - (v - 1)) (d1 - 1) le_rfl le_rfl (by clear * - hv3; omega)
              (by clear * - hmc_lo; omega) (by clear * - hmc_hi; omega) hAc_full with
            ⟨c₁, c₂, hLc, hc1c, hc1_lo, hc1_hi⟩
          set v1 := d1 - c₁.sum
          have hv1_b : 1 ≤ v1 ∧ v1 ≤ v - 1 ∧ v1 + c₁.sum = d1 := by clear * - hc1_lo hc1_hi hv3 hsb_lo; omega
          rcases sh_shift_step (p := p_) (s := s) (w := w) (v := v) (d1 := d1)
            (b1s := sb + b₁.sum) (c1s := c₁.sum) (w1 := w1) (v1 := v1)
            hw3 hv3 hwv7 hd1_lo hd1_hi hw1_b.1 hw1_b.2.1 hv1_b.1 hv1_b.2.1
            (by clear * - hw1_b hsb_lo; omega) hv1_b.2.2
            (by
              rintro ⟨hw11, _⟩
              by_contra hge
              have heq : d1 = p_ + s := by clear * - hd1_hi hge; omega
              have hkc_e : kc = max kcm (target - kbM) := by dsimp only [kc]; rw [if_pos heq]
              rcases hup_ok heq with hm | ⟨hgb2, hmn2⟩ | ⟨h1w, hw1g⟩
              · rw [← hkc_e] at hm; exact h1_case ⟨hw11, hm⟩
              · rw [← hkc_e] at hmn2; exact hb_up ⟨heq, hgb2, hmn2⟩
              · have hwm := hmod_w1 h1w
                rw [← hkc_e] at hw1g; change 1 + (d1 - sb - 1 - kb) % (w - 1) ≥ 2 at hw1g
                clear * - hw11 hwm hw1g; omega)
            (by
              rintro ⟨hw1m, _⟩
              by_contra hle
              have heq : d1 = p_ := by clear * - hd1_lo hle; omega
              have hne_top : d1 ≠ p_ + s := by clear * - heq hs1; omega
              have hkc_e : kc = min kcM (target - kbm) := by dsimp only [kc]; rw [if_neg hne_top]
              rcases hdn_ok heq with hm | ⟨hgb2, hmx2⟩ | ⟨h1w, hw1l⟩
              · rw [← hkc_e] at hm; exact h2_case ⟨hw1m, hm⟩
              · rw [← hkc_e] at hmx2; exact hb_dn ⟨heq, hgb2, hmx2⟩
              · have hwm := hmod_w1 h1w
                rw [← hkc_e] at hw1l; change 1 + (d1 - sb - 1 - kb) % (w - 1) ≤ w - 2 at hw1l
                clear * - hw1m hwm hw1l hw3; omega) with
            ⟨d1', w1', w2', v1', v2', hd1'l, hd1'h, hsb1', hsc1', hww', hvv', hw1'1, hw2'1, hv1'1, hv2'1, hwv1', hwv2'⟩
          exact ⟨d1', b₁, b₂, c₁, c₂, w1', w2', v1', v2', hd1'l, hd1'h, hLb, hLc,
            by clear * - hb1c hc1c hkb_add_kc; omega, by clear * - hsb1'; omega, hsc1',
            hww', hvv', hw1'1, hw2'1, hv1'1, hv2'1, hwv1', hwv2'⟩

/-- Shifted Const+1 vs `maxGapOk (v - 2)` Master Theorem (`w + v ≥ 7`, `1 ≤ s`, `Lb[0] = 1`):
    In the strict interior (`lo < target < hi`), succeeds with ZERO boundary side conditions! -/
private lemma h3_gc_const1_shifted {Lb Lc : List ℕ} {w v p_ s sb target : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hbp : ∀ x ∈ Lb, 1 ≤ x) (hcp : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ w) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hLb_ne : Lb ≠ []) (hLb_head : Lb[0]'(List.length_pos_of_ne_nil hLb_ne) = 1)
    (hnot_all_c : Lc = [] ∨ ∃ y ∈ Lc, y < v)
    (hgc : maxGapOk (v - 2) Lc)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hs1 : 1 ≤ s) (hsb_lo : sb + 1 ≤ p_)
    (hhi_b : p_ + s ≤ Lb.sum + (w - 1) + sb) (hhi_c : p_ + s ≤ Lc.sum + (v - 1))
    (hlo : gcMinK Lb w (p_ - sb) + gcMinK Lc v p_ ≤ target)
    (hhi : target ≤ gcMaxK Lb w (p_ + s - sb) + gcMaxK Lc v (p_ + s))
    (hright_ok : gcMaxK Lb w (p_ + s - sb) + gcMaxK Lc v (p_ + s) = target →
      minSum Lc (gcMaxK Lc v (p_ + s)) + 2 ≤ p_ + s ∨
      ((∀ x ∈ Lb, x = 1 ∨ x = w) ∧
        1 + (p_ + s - sb - 1 - gcMaxK Lb w (p_ + s - sb)) % (w - 1) ≥ 2))
    (hleft_ok : gcMinK Lb w (p_ - sb) + gcMinK Lc v p_ = target →
      p_ ≤ maxSum Lc (gcMinK Lc v p_) + (v - 2) ∨
      ((∀ x ∈ Lb, x = 1 ∨ x = w) ∧
        1 + (p_ - sb - 1 - gcMinK Lb w (p_ - sb)) % (w - 1) ≤ w - 2) ∨
      gcMinK Lb w (p_ + 1 - sb) + gcMinK Lc v (p_ + 1) ≤ target) :
    ∃ (d1 : ℕ) (b₁ b₂ c₁ c₂ : Multiset ℕ) (w₁ w₂ v₁ v₂ : ℕ),
      p_ ≤ d1 ∧ d1 ≤ p_ + s ∧
      (Lb : Multiset ℕ) = b₁ + b₂ ∧ (Lc : Multiset ℕ) = c₁ + c₂ ∧
      b₁.card + c₁.card = target ∧
      w₁ + sb + b₁.sum = d1 ∧ v₁ + c₁.sum = d1 ∧
      w₁ + w₂ = w ∧ v₁ + v₂ = v ∧
      1 ≤ w₁ ∧ 1 ≤ w₂ ∧ 1 ≤ v₁ ∧ 1 ≤ v₂ ∧
      3 ≤ w₁ + v₁ ∧ 3 ≤ w₂ + v₂ := by
  classical
  have hnot_all_b : Lb = [] ∨ ∃ x ∈ Lb, x < w :=
    Or.inr ⟨Lb[0]'(List.length_pos_of_ne_nil hLb_ne), List.getElem_mem _, by clear * - hLb_head hw3; omega⟩
  have hstep : ∀ d1, p_ ≤ d1 → d1 < p_ + s →
      gcMinK Lb w (d1 + 1 - sb) + gcMinK Lc v (d1 + 1) ≤
      gcMaxK Lb w (d1 - sb) + gcMaxK Lc v d1 + 1 := fun d1 hd1l hd1h => by
    rw [show d1 + 1 - sb = d1 - sb + 1 by clear * - hd1l hsb_lo; omega]
    have h1 := head_super_crossing hsb hLb_ne (Δ := 1) (t := d1 - sb) (by clear * - hw3; omega) hble
      (by clear * - hLb_head hw3; omega) (by clear * - hd1l hsb_lo; omega) (by clear * - hd1h hhi_b hsb_lo hd1l; omega)
    have h2 := gcMinK_step_le hcp (w := v) (t := d1) (by clear * - hd1h hhi_c; omega)
    have h3 := gcMinK_le_gcMaxK hsc hcp hcle (by clear * - hv3; omega)
      (by clear * - hd1l hsb_lo; omega : 1 ≤ d1) (by clear * - hd1h hhi_c; omega) hnot_all_c
    clear * - h1 h2 h3; omega
  rcases exists_max_below (P := fun t => gcMinK Lb w (t - sb) + gcMinK Lc v t ≤ target)
    (by clear * - hs1; omega : p_ ≤ p_ + s) hlo with ⟨d1, hd1_lo, hd1_hi, hfl, hmax_d1⟩
  have hfu : target ≤ gcMaxK Lb w (d1 - sb) + gcMaxK Lc v d1 := by
    by_cases htop : d1 = p_ + s
    · rw [htop]; exact hhi
    · have hgt := lt_of_not_ge (hmax_d1 (by clear * - hd1_hi htop; omega))
      have hst := hstep d1 hd1_lo (by clear * - hd1_hi htop; omega); clear * - hgt hst; omega
  -- Special right-endpoint fallback: d1 = p_ + s, target < hi, kc = kcM >= 1 tight on Lc,
  -- Lb ⊆ {1, w}, and (p_ + s - sb - 1 - kb) % (w - 1) = 0 -> shift down to d1' = p_ + s - 1!
  by_cases hshift_dn : d1 = p_ + s ∧
      target < gcMaxK Lb w (p_ + s - sb) + gcMaxK Lc v (p_ + s) ∧
      max (gcMinK Lc v (p_ + s)) (target - gcMaxK Lb w (p_ + s - sb)) = gcMaxK Lc v (p_ + s) ∧
      1 ≤ gcMaxK Lc v (p_ + s) ∧
      minSum Lc (gcMaxK Lc v (p_ + s)) + 1 = p_ + s ∧
      (∀ x ∈ Lb, x = 1 ∨ x = w) ∧
      (p_ + s - sb - 1 - (target - gcMaxK Lc v (p_ + s))) % (w - 1) = 0
  · rcases hshift_dn with ⟨hd1_top, hlt_hi, hkc_eq_M, hkcM_pos, hrc_tight, h1w, hmod0⟩
    subst d1
    set kb := target - gcMaxK Lc v (p_ + s)
    set kbM := gcMaxK Lb w (p_ + s - sb)
    set kcM := gcMaxK Lc v (p_ + s)
    have hcm_eq_M : gcMinK Lc v (p_ + s) = kcM := by
      have hle := gcMinK_le_gcMaxK hsc hcp hcle (by clear * - hv3; omega)
        (by clear * - hsb_lo hs1; omega : 1 ≤ p_ + s) hhi_c hnot_all_c
      clear * - hkc_eq_M hlt_hi hkcM_pos hle; omega
    have hkb_add : kb + kcM = target := by clear * - hfl hcm_eq_M; omega
    have hkb_lt_M : kb < kbM := by clear * - hkb_add hlt_hi; omega
    have hbM_sp := gcMaxK_spec (L := Lb) (w := w) (t := p_ + s - sb) (by clear * - hw3; omega)
      (by clear * - hsb_lo hs1; omega) (by clear * - hhi_b hw3; omega)
    have hcM_sp := gcMaxK_spec (L := Lc) (w := v) (t := p_ + s) (by clear * - hv3; omega)
      (by clear * - hsb_lo hs1; omega) (by clear * - hhi_c hv3; omega)
    have hmin_kb1_le : minSum Lb (kb + 1) ≤ p_ + s - sb - 1 := by
      have h1 : minSum Lb (kb + 1) + 1 ≤ p_ + s - sb :=
        le_trans (Nat.add_le_add_right (minSum_mono Lb (show kb + 1 ≤ kbM by clear * - hkb_lt_M; omega)) 1) hbM_sp.2.1
      clear * - h1; omega
    have hmin_kb1_ne : minSum Lb (kb + 1) ≠ p_ + s - sb - 1 := by
      intro heq_m
      have hkb_le : kb ≤ p_ + s - sb - 1 := by
        have h1 := minSum_ge_k hbp (show kb + 1 ≤ Lb.length by have := hbM_sp.1; clear * - hkb_lt_M this; omega)
        clear * - h1 heq_m; omega
      have h1 := mod_eq_of_sub_mod_zero hkb_le hmod0
      have h2 := minSum_mod_of_1w hw3 h1w (show kb + 1 ≤ Lb.length by have := hbM_sp.1; clear * - hkb_lt_M this; omega)
      have h3 := add_mod_ne_self (a := kb) (d := 1) (m := w - 1) le_rfl (by clear * - hw3; omega)
      rw [heq_m] at h2; exact h3 (h2.symm.trans h1.symm)
    have hmin_kb1_le2 : minSum Lb (kb + 1) ≤ p_ + s - sb - 2 := by clear * - hmin_kb1_le hmin_kb1_ne; omega
    have hfl' : gcMinK Lb w (p_ + s - 1 - sb) + gcMinK Lc v (p_ + s - 1) ≤ target := by
      have h1 := gcMinK_mono (L := Lb) (w := w) (by clear * - hsb_lo hs1; omega : p_ + s - 1 - sb ≤ p_ + s - sb)
        (by clear * - hhi_b; omega)
      have h2 := gcMinK_mono (L := Lc) (w := v) (by clear * - hs1; omega : p_ + s - 1 ≤ p_ + s) hhi_c
      clear * - h1 h2 hfl; omega
    have hbM'_sp := gcMaxK_spec (L := Lb) (w := w) (t := p_ + s - 1 - sb) (by clear * - hw3; omega)
      (by clear * - hsb_lo hs1; omega) (by clear * - hhi_b hw3; omega)
    have hcM'_sp := gcMaxK_spec (L := Lc) (w := v) (t := p_ + s - 1) (by clear * - hv3; omega)
      (by clear * - hsb_lo hs1; omega) (by clear * - hhi_c hv3; omega)
    have hkb1_le_bM' : kb + 1 ≤ gcMaxK Lb w (p_ + s - 1 - sb) := by
      by_contra hlt; push Not at hlt
      have h1 := hbM'_sp.2.2 (kb + 1) (by have := hbM_sp.1; clear * - hkb_lt_M this; omega) hlt
      clear * - h1 hmin_kb1_le2 hsb_lo hs1; omega
    have hkcM'_eq : gcMaxK Lc v (p_ + s - 1) = kcM - 1 := by
      have hge : kcM - 1 ≤ gcMaxK Lc v (p_ + s - 1) := by
        by_contra hlt; push Not at hlt
        have h1 := hcM'_sp.2.2 (kcM - 1) (by have := hcM_sp.1; clear * - this; omega) hlt
        have h2 := minSum_succ_ge_add_one hcp (k := kcM - 1) (by have := hcM_sp.1; clear * - hkcM_pos this; omega)
        rw [show kcM - 1 + 1 = kcM by clear * - hkcM_pos; omega] at h2
        clear * - h1 h2 hrc_tight hs1; omega
      have hle : gcMaxK Lc v (p_ + s - 1) < kcM := by
        by_contra hge'; push Not at hge'
        have h1 := minSum_mono Lc hge'
        have h2 := hcM'_sp.2.1; clear * - h1 h2 hrc_tight hs1; omega
      clear * - hge hle; omega
    have hfu' : target ≤ gcMaxK Lb w (p_ + s - 1 - sb) + gcMaxK Lc v (p_ + s - 1) := by
      clear * - hkb1_le_bM' hkcM'_eq hkb_add hkcM_pos; omega
    refine h3_const1_point hsb hsc hbp hcp hble hcle hnot_all_b hnot_all_c hgc
      hw3 hv3 hwv7 hs1 (by clear * - hs1; omega : p_ ≤ p_ + s - 1) (by clear * - hs1; omega)
      (by clear * - hsb_lo hs1; omega) (by clear * - hhi_b; omega) (by clear * - hhi_c; omega) hfl' hfu'
      (by intro h; clear * - h hs1; omega) ?_
    intro hdn_eq
    right; right; refine ⟨h1w, ?_⟩
    have hs_eq1 : s = 1 := by clear * - hdn_eq hs1; omega
    have hbm_le_kb : gcMinK Lb w (p_ + s - 1 - sb) ≤ kb := by
      have h1 := gcMinK_mono (L := Lb) (w := w) (by clear * - hsb_lo hs1; omega : p_ + s - 1 - sb ≤ p_ + s - sb)
        (by clear * - hhi_b; omega)
      clear * - h1 hfl hcm_eq_M hkb_add; omega
    have hmin_eq : min (gcMaxK Lc v (p_ + s - 1)) (target - gcMinK Lb w (p_ + s - 1 - sb)) = kcM - 1 := by
      rw [hkcM'_eq]; clear * - hbm_le_kb hkb_add hkcM_pos; omega
    rw [hmin_eq, show target - (kcM - 1) = kb + 1 by clear * - hkb_add hkcM_pos; omega]
    have hN2 : 2 ≤ p_ + s - sb - 1 - kb := by
      have h1 := minSum_ge_k hbp (show kb + 1 ≤ Lb.length by have := hbM_sp.1; clear * - hkb_lt_M this; omega)
      clear * - h1 hmin_kb1_le2; omega
    rcases Nat.dvd_of_mod_eq_zero hmod0 with ⟨q0, hq0⟩
    rcases q0 with _ | q'
    · clear * - hq0 hN2; omega
    · have hsub_eq : p_ + s - 1 - sb - 1 - (kb + 1) = (w - 3) + (w - 1) * q' := by
        rw [Nat.mul_succ] at hq0; clear * - hq0 hw3 hsb_lo hs1; omega
      rw [hsub_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by clear * - hw3; omega : w - 3 < w - 1)]
      clear * - hw3; omega
  · refine h3_const1_point hsb hsc hbp hcp hble hcle hnot_all_b hnot_all_c hgc
      hw3 hv3 hwv7 hs1 hd1_lo hd1_hi (by clear * - hd1_lo hsb_lo; omega)
      (by clear * - hd1_hi hhi_b; omega) (by clear * - hd1_hi hhi_c; omega) hfl hfu ?_ ?_
    · intro heq; subst d1
      by_cases hteq : gcMaxK Lb w (p_ + s - sb) + gcMaxK Lc v (p_ + s) = target
      · have hkc_e : max (gcMinK Lc v (p_ + s)) (target - gcMaxK Lb w (p_ + s - sb)) = gcMaxK Lc v (p_ + s) := by
          have := gcMinK_le_gcMaxK hsc hcp hcle (by clear * - hv3; omega)
            (by clear * - hsb_lo hs1; omega : 1 ≤ p_ + s) hhi_c hnot_all_c
          clear * - this hteq; omega
        rw [hkc_e, show target - gcMaxK Lc v (p_ + s) = gcMaxK Lb w (p_ + s - sb) by clear * - hteq; omega]
        rcases hright_ok hteq with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
      · set kc := max (gcMinK Lc v (p_ + s)) (target - gcMaxK Lb w (p_ + s - sb))
        have hkc_le : kc ≤ gcMaxK Lc v (p_ + s) := by
          have := gcMinK_le_gcMaxK hsc hcp hcle (by clear * - hv3; omega)
            (by clear * - hsb_lo hs1; omega : 1 ≤ p_ + s) hhi_c hnot_all_c
          clear * - this hhi; omega
        by_cases hkc_lt : kc < gcMaxK Lc v (p_ + s)
        · left
          have hcM_sp := gcMaxK_spec (L := Lc) (w := v) (t := p_ + s) (by clear * - hv3; omega)
            (by clear * - hsb_lo hs1; omega) (by clear * - hhi_c hv3; omega)
          have h1 := minSum_succ_ge_add_one hcp (k := kc) (by have := hcM_sp.1; clear * - hkc_lt this; omega)
          have h2 := minSum_mono Lc (show kc + 1 ≤ gcMaxK Lc v (p_ + s) by clear * - hkc_lt; omega)
          have h3 := hcM_sp.2.1; clear * - h1 h2 h3; omega
        · have hkc_eq_M : kc = gcMaxK Lc v (p_ + s) := by clear * - hkc_le hkc_lt; omega
          by_cases hkcM0 : gcMaxK Lc v (p_ + s) = 0
          · left; rw [hkc_eq_M, hkcM0]; simp [minSum]; clear * - hsb_lo hs1; omega
          · by_cases hrc_ok : minSum Lc (gcMaxK Lc v (p_ + s)) + 2 ≤ p_ + s
            · left; rwa [hkc_eq_M]
            · have hcM_sp := gcMaxK_spec (L := Lc) (w := v) (t := p_ + s) (by clear * - hv3; omega)
                (by clear * - hsb_lo hs1; omega) (by clear * - hhi_c hv3; omega)
              have hrc_tight : minSum Lc (gcMaxK Lc v (p_ + s)) + 1 = p_ + s := by
                have := hcM_sp.2.1; clear * - this hrc_ok; omega
              rcases maxGapOk_w_sub2_or_1w hsb hw3 hbp hble with hgb2 | h1w
              · right; left; refine ⟨hgb2, ?_⟩
                have hcm_le := gcMinK_le_gcMaxK hsc hcp hcle (by clear * - hv3; omega)
                  (by clear * - hsb_lo hs1; omega : 1 ≤ p_ + s) hhi_c hnot_all_c
                have hkb_lt : target - kc < gcMaxK Lb w (p_ + s - sb) := by
                  clear * - hkc_eq_M hkcM0 hteq hhi hcm_le hfl; omega
                have hbM_sp := gcMaxK_spec (L := Lb) (w := w) (t := p_ + s - sb) (by clear * - hw3; omega)
                  (by clear * - hsb_lo hs1; omega) (by clear * - hhi_b hw3; omega)
                have h1 := minSum_succ_ge_add_one hbp (k := target - kc) (by have := hbM_sp.1; clear * - hkb_lt this; omega)
                have h2 := minSum_mono Lb (show target - kc + 1 ≤ gcMaxK Lb w (p_ + s - sb) by clear * - hkb_lt; omega)
                have h3 := hbM_sp.2.1; clear * - h1 h2 h3; omega
              · right; right; refine ⟨h1w, ?_⟩
                rw [hkc_eq_M]
                by_contra hle1
                exact hshift_dn ⟨rfl, by clear * - hhi hteq; omega, hkc_eq_M, by clear * - hkcM0; omega,
                  hrc_tight, h1w, by clear * - hle1; omega⟩
    · intro heq; subst d1
      by_cases hteq : gcMinK Lb w (p_ - sb) + gcMinK Lc v p_ = target
      · have hkc_e : min (gcMaxK Lc v p_) (target - gcMinK Lb w (p_ - sb)) = gcMinK Lc v p_ := by
          have := gcMinK_le_gcMaxK hsc hcp hcle (by clear * - hv3; omega)
            (by clear * - hsb_lo; omega : 1 ≤ p_) (by clear * - hhi_c; omega) hnot_all_c
          clear * - this hteq; omega
        rw [hkc_e, show target - gcMinK Lc v p_ = gcMinK Lb w (p_ - sb) by clear * - hteq; omega]
        rcases hleft_ok hteq with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
        · exact False.elim (hmax_d1 (by clear * - hs1; omega) h3)
      · set kc := min (gcMaxK Lc v p_) (target - gcMinK Lb w (p_ - sb))
        have hcm_le := gcMinK_le_gcMaxK hsc hcp hcle (by clear * - hv3; omega)
          (by clear * - hsb_lo; omega : 1 ≤ p_) (by clear * - hhi_c; omega) hnot_all_c
        have hbm_le := gcMinK_le_gcMaxK hsb hbp hble (by clear * - hw3; omega)
          (by clear * - hsb_lo; omega : 1 ≤ p_ - sb) (by clear * - hhi_b; omega) hnot_all_b
        by_cases hkc_gt : gcMinK Lc v p_ < kc
        · left
          have hcm_sp := gcMinK_spec (L := Lc) (w := v) (t := p_) (by clear * - hhi_c; omega)
          have hcM_sp := gcMaxK_spec (L := Lc) (w := v) (t := p_) (by clear * - hv3; omega)
            (by clear * - hsb_lo; omega) (by clear * - hhi_c hv3; omega)
          have hkc_le_M : kc ≤ gcMaxK Lc v p_ := min_le_left _ _
          have h1 := maxSum_succ_ge_add_one hcp (k := gcMinK Lc v p_) (by have := hcM_sp.1; clear * - hkc_gt hkc_le_M this; omega)
          have h2 := maxSum_mono Lc (show gcMinK Lc v p_ + 1 ≤ kc by clear * - hkc_gt; omega)
          have h3 := hcm_sp.2.1; clear * - h1 h2 h3 hv3; omega
        · have hkc_eq_m : kc = gcMinK Lc v p_ := by clear * - hcm_le hfl hteq hkc_gt; omega
          have hkb_gt : gcMinK Lb w (p_ - sb) < target - kc := by clear * - hfl hteq hkc_eq_m; omega
          have hkb_le_M : target - kc ≤ gcMaxK Lb w (p_ - sb) := by
            have hkcM_eq : gcMaxK Lc v p_ = gcMinK Lc v p_ := by clear * - hkc_eq_m hfl hteq hcm_le; omega
            clear * - hfu hkcM_eq hkc_eq_m; omega
          have hbM_sp := gcMaxK_spec (L := Lb) (w := w) (t := p_ - sb) (by clear * - hw3; omega)
            (by clear * - hsb_lo; omega) (by clear * - hhi_b hw3; omega)
          have hbm_sp := gcMinK_spec (L := Lb) (w := w) (t := p_ - sb) (by clear * - hhi_b; omega)
          rcases maxGapOk_w_sub2_or_1w hsb hw3 hbp hble with hgb2 | h1w
          · right; left; refine ⟨hgb2, ?_⟩
            have h1 := maxSum_succ_ge_add_one hbp (k := gcMinK Lb w (p_ - sb))
              (by have := hbM_sp.1; clear * - hkb_gt hkb_le_M this; omega)
            have h2 := maxSum_mono Lb (show gcMinK Lb w (p_ - sb) + 1 ≤ target - kc by clear * - hkb_gt; omega)
            have h3 := hbm_sp.2.1; clear * - h1 h2 h3 hw3; omega
          · right; right; refine ⟨h1w, ?_⟩
            set kb := target - kc
            have hnext_gt : target < gcMinK Lb w (p_ + 1 - sb) + gcMinK Lc v (p_ + 1) :=
              lt_of_not_ge (hmax_d1 (by clear * - hs1; omega))
            have hstep_c := gcMinK_step_le hcp (w := v) (t := p_) (by clear * - hhi_c hs1; omega)
            have hkb_le_next : kb ≤ gcMinK Lb w (p_ + 1 - sb) := by
              clear * - hnext_gt hstep_c hkc_eq_m hfl; omega
            have hbm_n_sp := gcMinK_spec (L := Lb) (w := w) (t := p_ + 1 - sb) (by clear * - hhi_b hs1 hsb_lo; omega)
            have hmax_le : maxSum Lb (kb - 1) + (w - 1) ≤ p_ - sb := by
              have h1 := hbm_n_sp.2.2 (kb - 1) (by clear * - hkb_le_next hkb_gt; omega)
              clear * - h1 hsb_lo; omega
            have hmax_ge : p_ - sb ≤ maxSum Lb (kb - 1) + (w - 1) := by
              have h1 := maxSum_mono Lb (show gcMinK Lb w (p_ - sb) ≤ kb - 1 by clear * - hkb_gt; omega)
              have h2 := hbm_sp.2.1; clear * - h1 h2; omega
            have hmax_eq : maxSum Lb (kb - 1) + (w - 1) = p_ - sb := by clear * - hmax_le hmax_ge; omega
            have hkb1_len : kb - 1 ≤ Lb.length := by have := hbM_sp.1; clear * - hkb_le_M this; omega
            have hmod_max := maxSum_mod_of_1w hw3 h1w hkb1_len
            have hle_max := maxSum_ge_k hbp hkb1_len
            rcases dvd_sub_of_mod_eq hle_max hmod_max.symm with ⟨q0, hq0⟩
            have hdiff : p_ - sb - 1 - kb = (w - 3) + (w - 1) * q0 := by
              clear * - hmax_eq hq0 hle_max hkb_gt hw3; omega
            rw [hdiff, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by clear * - hw3; omega : w - 3 < w - 1)]
            clear * - hw3; omega

/-- Concrete `Fin 13` base map (`x = {6, 6, 1}`, `y = {3^4, 1}`, `z = {5, 2^4}`, `hpq = true`). -/
private lemma h3_base13 :
    HasR2Corners 13 6 6 (Multiset.replicate 4 3 + {1}) (5 ::ₘ Multiset.replicate 4 2) false false true := by
  let x : Perm (Fin 13) :=
    ⟨![1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6, 12],
     ![5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 12], by decide, by decide⟩
  let y : Perm (Fin 13) :=
    ⟨![7, 11, 8, 4, 12, 2, 1, 10, 5, 9, 0, 6, 3],
     ![10, 6, 5, 12, 3, 8, 11, 0, 2, 9, 7, 1, 4], by decide, by decide⟩
  let z : Perm (Fin 13) :=
    ⟨![8, 10, 6, 5, 12, 3, 1, 11, 0, 2, 9, 7, 4],
     ![8, 6, 9, 5, 12, 3, 2, 11, 0, 10, 1, 7, 4], by decide, by decide⟩
  have hxyz : x * y * z = 1 := by decide
  have htr : Transitive x y z := by
    apply transitive_of_reach0_xy hxyz
    let ps : Fin 13 → List Bool :=
      ![[], [false], [false, false], [false, false, false], [false, false, false, false],
        [true, false, true], [false, true, false], [true], [false, true], [false, false, true],
        [true, true], [true, false], [true, false, false, false, false]]
    intro v; refine ⟨ps v, ?_⟩
    revert v; decide
  have hfx : fullCycleType x = {6, 6, 1} :=
    arc_fullCycleType_of_pow_one x (by decide : 0 < 6) (by decide) {6, 6, 1} (by decide)
  have hfy : fullCycleType y = {3, 3, 3, 3, 1} :=
    arc_fullCycleType_of_pow_one y (by decide : 0 < 3) (by decide) {3, 3, 3, 3, 1} (by decide)
  have hfz : fullCycleType z = {5, 2, 2, 2, 2} :=
    arc_fullCycleType_of_pow_one z (by decide : 0 < 10) (by decide) {5, 2, 2, 2, 2} (by decide)
  have hg1 : oL x 0 = 6 := arc_oL_of_pow_one x (by decide : 0 < 6) (by decide) 0 6 (by decide)
  have hg2 : oL x 6 = 6 := arc_oL_of_pow_one x (by decide : 0 < 6) (by decide) 6 6 (by decide)
  have hns : ¬ x.SameCycle 0 6 := by
    intro hsc
    have hmem : (6 : Fin 13) ∈ orbSet x 0 := mem_orbSet.mpr hsc
    rw [(oL_pow_spec x 0).2.2.2, hg1, Finset.mem_image] at hmem
    rcases hmem with ⟨j, hj, hjeq⟩
    have hjlt : j < 6 := Finset.mem_range.mp hj
    have hne : ∀ k : Fin 6, (x ^ (k : ℕ)) 0 ≠ 6 := by decide
    exact hne ⟨j, hjlt⟩ hjeq
  refine ⟨x, y, z, 0, 6, hxyz, htr, ?_, ?_, ?_, hg1, hg2, hns, by simp, by simp, ?_⟩
  · rw [hfx]; decide
  · rw [hfy]; decide
  · rw [hfz]; decide
  · intro _; refine ⟨0, by decide, Perm.SameCycle.refl _ 0, ⟨1, by decide⟩⟩

/-- Iterated `Base13 + t * h66` family: realizes `d = 12 * t + 13`, `p = q = 6 * t + 6`, `s = 1`,
    `b = {3^(4*t+4), 1}`, `c = {5, 2^(6*t+4)}` for all `t ≥ 0`! -/
private lemma h3_base13_h66_iter (t : ℕ) :
    HasR2Corners (12 * t + 13) (6 * t + 6) (6 * t + 6)
      (Multiset.replicate (4 * t + 4) 3 + {1}) (5 ::ₘ Multiset.replicate (6 * t + 4) 2)
      false false true := by
  have hblk : ∃ (x₀ y₀ z₀ : Perm (Fin 12)) (a₀ : Fin 12),
      x₀ * y₀ * z₀ = 1 ∧ Transitive x₀ y₀ z₀ ∧
      fullCycleType x₀ = 6 ::ₘ 6 ::ₘ Multiset.replicate (12 - 6 - 6) 1 ∧
      fullCycleType y₀ = Multiset.replicate 4 3 ∧ fullCycleType z₀ = Multiset.replicate 6 2 ∧
      y₀ a₀ ≠ a₀ ∧ oL x₀ a₀ = 6 ∧ oL x₀ (y₀ a₀) = 6 ∧ ¬ x₀.SameCycle a₀ (y₀ a₀) := by
    have h66 : HasR2Corners 12 6 6 (Multiset.replicate 4 3) (Multiset.replicate 6 2) true true true := by
      have h := r2_seed_to_corners s0_family_3333.2.2.2
      have hof : (List.ofFn (![3, 3, 3, 3] : Fin 4 → ℕ) : Multiset ℕ) + 0 = Multiset.replicate 4 3 := by
        simp [List.ofFn_succ]; decide
      rwa [hof] at h
    rcases h66 with ⟨x₀, y₀, z₀, g₁, g₂, hxyz, htr, hfx, hfy, hfz, hg₁, hg₂, hns, _, _, hpq⟩
    rcases hpq rfl with ⟨a₀, ha₀, ha1, ha2⟩
    exact ⟨x₀, y₀, z₀, a₀, hxyz, htr, hfx, hfy, hfz, ha₀,
      (oL_of_sameCycle ha1).symm.trans hg₁, (oL_of_sameCycle ha2).symm.trans hg₂,
      fun hsc => hns (ha1.trans (hsc.trans ha2.symm))⟩
  induction t with
  | zero => exact h3_base13
  | succ t ih =>
    have hstep := insert_block_yz_pq ih hblk
    refine hasR2Corners_cast (by omega) (by omega) (by omega) ?_ ?_ hstep
    · rw [show 4 * (t + 1) + 4 = (4 * t + 4) + 4 by omega]
      rw [add_right_comm, ← Multiset.replicate_add]
    · rw [show 6 * (t + 1) + 4 = (6 * t + 4) + 6 by omega]
      rw [Multiset.cons_add, ← Multiset.replicate_add]

/-- Pure-arithmetic interior choice vs small-gap dichotomy for Mode A target selection. -/
private lemma h3_interior_or_small_gap {p h lo hi : ℕ}
    (hh2 : 2 ≤ h) (hp4 : 4 ≤ p) (hlo_le : lo ≤ p - 4)
    (hhi_ge : p + 2 ≤ hi + 2 * h) (hlo_hi : lo ≤ hi) :
    (∃ h1, 1 ≤ h1 ∧ h1 ≤ h - 1 ∧ 2 * h1 + 1 ≤ p ∧
      lo + 1 ≤ p - 1 - 2 * h1 ∧ p - 1 - 2 * h1 ≤ hi - 1) ∨
    (hi = lo ∨ hi = lo + 1 ∨ (hi = lo + 2 ∧ (p - 1 - hi) % 2 = 0)) := by
  by_cases hgap1 : hi ≤ lo + 1
  · right; omega
  · by_cases hgap2 : hi = lo + 2
    · by_cases hpar : (p - 1 - hi) % 2 = 0
      · right; right; right; exact ⟨hgap2, hpar⟩
      · left; refine ⟨(p - 1 - (lo + 1)) / 2, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · by_cases hlo_hi_b : p - 3 ≤ hi - 1
      · left; refine ⟨1, le_rfl, by omega, by omega, by omega, by omega⟩
      · by_cases hpar : (p - 1 - (hi - 1)) % 2 = 0
        · left; refine ⟨(p - 1 - (hi - 1)) / 2, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
        · left; refine ⟨(p - 1 - (hi - 2)) / 2, ?_, ?_, ?_, ?_, ?_⟩ <;> omega


-- === SECTION 2: CASE I (CONST+1) ===

private lemma h3_pred_mul_add {a b : ℕ} (ha : 1 ≤ a) : (a - 1) * b + b = a * b := by
  cases a with
  | zero => omega
  | succ a' => simp [Nat.succ_mul]

private lemma h3_mul_pred_add {a b : ℕ} (hb : 1 ≤ b) : a * (b - 1) + a = a * b := by
  rw [mul_comm, h3_pred_mul_add hb, mul_comm]

private lemma h3_pred2_mul_add {a b : ℕ} (ha : 2 ≤ a) : (a - 2) * b + 2 * b = a * b := by
  have h1 : a - 2 + 2 = a := by omega
  calc (a - 2) * b + 2 * b = (a - 2 + 2) * b := (Nat.add_mul _ _ _).symm
    _ = a * b := by rw [h1]

private lemma h3_const1_sum_add_w {d w k m : ℕ} (hk1 : 1 ≤ k) (hsum : w * k + m = d) :
    (List.replicate m 1 ++ List.replicate (k - 1) w).sum + w = d := by
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
  have h1 := h3_pred_mul_add (a := k) (b := w) hk1
  have h2 : k * w = w * k := mul_comm k w
  omega

private lemma h3_const1_coe_cons_w {w k m : ℕ} (hk1 : 1 ≤ k) :
    w ::ₘ ((List.replicate m 1 ++ List.replicate (k - 1) w : List ℕ) : Multiset ℕ) =
      Multiset.replicate k w + Multiset.replicate m 1 := by
  simp only [← Multiset.coe_add, Multiset.coe_replicate]
  conv_rhs => rw [show k = 1 + (k - 1) by omega]
  rw [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]
  abel

private lemma h3_head_lt_rt_forces_gap {L : List ℕ} {w p s : ℕ}
    (hs : L.Pairwise (· ≤ ·)) (hne : L ≠ [])
    (hhead : L[0]'(List.length_pos_of_ne_nil hne) ≤ w - 1)
    (hw3 : 3 ≤ w) (hp2 : 2 ≤ p) (hs1 : 1 ≤ s) (hps_hi : p + s ≤ L.sum + (w - 1))
    (hright : minSum L (gcMaxK L w (p + s)) + 1 = p + s) :
    gcMinK L w p + 1 ≤ gcMaxK L w (p + s) := by
  set kcM := gcMaxK L w (p + s)
  have hmax_sp := gcMaxK_spec (L := L) (w := w) (t := p + s) (by omega) (by omega) (by omega)
  have hmin_sp := gcMinK_spec (L := L) (w := w) (t := p) (by omega)
  have hkc1 : 1 ≤ kcM := by
    by_contra h0; have hk0 : kcM = 0 := by omega
    rw [hk0] at hright; simp [minSum] at hright; omega
  have hml := h2_minSum_le_maxSum_pred_add_head hs hkc1 hmax_sp.1
  by_contra hlt; push Not at hlt
  have hprev := hmin_sp.2.2 (kcM - 1) (by omega)
  omega

/-- Exact closed form of `gcMinK` and `gcMaxK` on `List.replicate 1 1 ++ List.replicate (k - 1) w`. -/
private lemma h3_const1_m1_exact {w k t : ℕ}
    (hw3 : 3 ≤ w) (hk2 : 2 ≤ k) (ht2 : 2 ≤ t) (ht_hi : t ≤ w * k - 1) :
    let Lb := List.replicate 1 1 ++ List.replicate (k - 1) w
    gcMinK Lb w t = t / w ∧ gcMaxK Lb w t = (t - 2) / w + 1 := by
  set Lb := List.replicate 1 1 ++ List.replicate (k - 1) w
  have hlen : Lb.length = k := by simp [Lb]; omega
  have hLsum : Lb.sum = 1 + (k - 1) * w := by
    simp [Lb, List.sum_replicate, smul_eq_mul]
  have hsum_hi : t ≤ Lb.sum + (w - 1) := by
    have h1 := h3_pred_mul_add (a := k) (b := w) (by omega)
    have h2 : k * w = w * k := mul_comm k w
    omega
  have hdiv_le : t / w ≤ k - 1 := by
    by_contra hgt; push Not at hgt
    have : w * k ≤ w * (t / w) := Nat.mul_le_mul_left w (by omega)
    have := Nat.mul_div_le t w; omega
  have hdiv2_le : (t - 2) / w + 1 ≤ k := by
    have : (t - 2) / w ≤ k - 1 := by
      by_contra hgt; push Not at hgt
      have : w * k ≤ w * ((t - 2) / w) := Nat.mul_le_mul_left w (by omega)
      have := Nat.mul_div_le (t - 2) w; omega
    omega
  constructor
  · have hsp := gcMinK_spec (L := Lb) (w := w) (t := t) hsum_hi
    have hle : gcMinK Lb w t ≤ t / w := by
      by_contra hgt; push Not at hgt
      have hlt := hsp.2.2 (t / w) hgt
      have hmx := sh_const1_list_maxSum 1 (k - 1) w (t / w) (by omega)
      rw [hmx, if_pos hdiv_le] at hlt
      have := Nat.div_add_mod t w; have := Nat.mod_lt t (by omega : 0 < w); omega
    have hge : t / w ≤ gcMinK Lb w t := by
      by_contra hlt; push Not at hlt
      have hmx := sh_const1_list_maxSum 1 (k - 1) w (gcMinK Lb w t) (by omega)
      have hge_t := hsp.2.1; rw [hmx, if_pos (by omega)] at hge_t
      have h1 : w * (gcMinK Lb w t + 1) ≤ w * (t / w) := Nat.mul_le_mul_left w (by omega)
      rw [mul_add, mul_one] at h1
      have h2 := Nat.mul_div_le t w; omega
    omega
  · have hsp := gcMaxK_spec (L := Lb) (w := w) (t := t) (by omega) (by omega) (by omega)
    have hge : (t - 2) / w + 1 ≤ gcMaxK Lb w t := by
      by_contra hlt; push Not at hlt
      have hbig := hsp.2.2 ((t - 2) / w + 1) (by omega) (by omega)
      have hmn := sh_const1_list_minSum 1 (k - 1) w ((t - 2) / w + 1) (by omega)
      rw [hmn] at hbig; split_ifs at hbig with h1
      · omega
      · rw [Nat.add_sub_cancel] at hbig
        have := Nat.mul_div_le (t - 2) w; omega
    have hle : gcMaxK Lb w t ≤ (t - 2) / w + 1 := by
      by_contra hgt; push Not at hgt
      have hmn := sh_const1_list_minSum 1 (k - 1) w (gcMaxK Lb w t) (by omega)
      have hle_t := hsp.2.1; rw [hmn] at hle_t; split_ifs at hle_t with h1
      · exact absurd h1 (not_le.mpr (lt_of_le_of_lt (Nat.le_add_left 1 _) hgt))
      · have h1' : w * ((t - 2) / w + 1) ≤ w * (gcMaxK Lb w t - 1) := Nat.mul_le_mul_left w (by omega)
        rw [mul_add, mul_one] at h1'
        have hdiv := Nat.div_add_mod (t - 2) w
        have hmod := Nat.mod_lt (t - 2) (by omega : 0 < w)
        omega
    omega

/-- Extended `m = 1` exact `gcMinK`/`gcMaxK` formula valid all the way to `t ≤ w * k`. -/
private lemma h3_const1_m1_exact_le {w k t : ℕ}
    (hw3 : 3 ≤ w) (hk1 : 1 ≤ k) (ht2 : 2 ≤ t) (ht_hi : t ≤ w * k) :
    let Lb := List.replicate 1 1 ++ List.replicate (k - 1) w
    gcMinK Lb w t = t / w ∧ gcMaxK Lb w t = (t - 2) / w + 1 := by
  by_cases hk1e : k = 1
  · subst hk1e
    simp only [Nat.sub_self, List.replicate_zero, List.append_nil, List.replicate_one]
    have hL : ([1] : List ℕ).length = 1 := rfl
    have hlo : gcMinK [1] w t = t / w := by
      have hsp := gcMinK_spec (L := [1]) (w := w) (t := t) (by simp; omega)
      by_cases htw : t = w
      · subst htw; rw [Nat.div_self (by omega)]
        have h1 := hsp.1; have h2 := hsp.2.1; simp [maxSum] at h1 h2
        by_contra hne; have h0 : gcMinK [1] t t = 0 := by omega
        rw [h0] at h2; simp at h2; omega
      · have hdiv : t / w = 0 := Nat.div_eq_of_lt (by omega)
        rw [hdiv]; by_contra hne
        have hlt := hsp.2.2 0 (by omega); simp [maxSum] at hlt; omega
    have hhi : gcMaxK [1] w t = (t - 2) / w + 1 := by
      have hsp := gcMaxK_spec (L := [1]) (w := w) (t := t) (by omega) (by omega) (by simp; omega)
      have hdiv : (t - 2) / w = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv]
      have h1 := hsp.1; simp at h1
      by_contra hne; have h0 : gcMaxK [1] w t = 0 := by omega
      have hbig := hsp.2.2 1 (by simp) (by omega); simp [minSum] at hbig; omega
    exact ⟨hlo, hhi⟩
  · by_cases htop : t = w * k
    · subst htop
      set Lb := List.replicate 1 1 ++ List.replicate (k - 1) w
      have hLs : Lb.sum + w = w * k + 1 := by
        simp only [Lb, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
        have : w * k = (k - 1) * w + w := by
          rw [mul_comm, ← h3_pred_mul_add hk1]
        omega
      have hsp_lo := gcMinK_spec (L := Lb) (w := w) (t := w * k) (by omega)
      have hsp_hi := gcMaxK_spec (L := Lb) (w := w) (t := w * k) (by omega) (by omega) (by omega)
      have hlen : Lb.length = k := by simp [Lb]; omega
      have hlo : gcMinK Lb w (w * k) = k := by
        have h1 := hsp_lo.1; rw [hlen] at h1
        by_contra hne
        have hge := hsp_lo.2.1
        rw [sh_const1_list_maxSum 1 (k - 1) w (gcMinK Lb w (w * k)) (by omega), if_pos (by omega)] at hge
        have h1' : w * (gcMinK Lb w (w * k) + 1) ≤ w * k := Nat.mul_le_mul_left w (by omega)
        have h2' : w * (gcMinK Lb w (w * k) + 1) = w * gcMinK Lb w (w * k) + w := by ring
        omega
      have hhi : gcMaxK Lb w (w * k) = k := by
        have h1 := hsp_hi.1; rw [hlen] at h1
        by_contra hne
        have hbig := hsp_hi.2.2 k (by omega) (by omega)
        rw [sh_const1_list_minSum 1 (k - 1) w k (by omega), if_neg (by omega)] at hbig
        have : w * (k - 1) + w = w * k := by
          have : k = (k - 1) + 1 := by omega
          conv_rhs => rw [this, mul_add, mul_one]
        omega
      have hd1 : w * k / w = k := Nat.mul_div_right k (by omega)
      have hd2 : (w * k - 2) / w + 1 = k := by
        have hsub : w * k - 2 = w * (k - 1) + (w - 2) := by
          have : w * k = w * (k - 1) + w := by
            have : k = (k - 1) + 1 := by omega
            conv_lhs => rw [this, mul_add, mul_one]
          omega
        rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
      exact ⟨by rw [hlo, hd1], by rw [hhi, hd2]⟩
    · exact h3_const1_m1_exact hw3 (by omega) ht2 (by omega)

private lemma h3_maxSum_length (L : List ℕ) : maxSum L L.length = L.sum := by simp [maxSum]

private lemma list_sum_ge_length_mul {L : List ℕ} {m : ℕ} (h : ∀ x ∈ L, m ≤ x) :
    L.length * m ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.length_cons, List.sum_cons, Nat.add_mul, one_mul]
    have ha := h a List.mem_cons_self
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private lemma h3_maxSum_ge_last_add {L : List ℕ} {k m : ℕ}
    (hk1 : 1 ≤ k) (hkL : k ≤ L.length)
    (hge : ∀ x ∈ L.drop (L.length - k), m ≤ x) :
    L[L.length - 1]'(by omega) + (k - 1) * m ≤ maxSum L k := by
  have hsp := List.take_append_drop (k - 1) (L.drop (L.length - k))
  have hs := congrArg List.sum hsp; rw [List.sum_append] at hs
  have hl : (L.drop (L.length - k)).drop (k - 1) = [L[L.length - 1]'(by omega)] := by
    rw [List.drop_drop, show L.length - k + (k - 1) = L.length - 1 by omega,
      List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]
  have ht := list_sum_ge_length_mul (L := (L.drop (L.length - k)).take (k - 1)) (m := m)
    (fun x hx => hge x (List.mem_of_mem_take hx))
  simp only [List.length_take, List.length_drop, min_eq_left (by omega : k - 1 ≤ L.length - (L.length - k))] at ht
  unfold maxSum; rw [hl, List.sum_singleton] at hs; omega

-- =========================================================================
-- Part D: Subcase A1_m1 (m = 1, c not Const+1, 7 <= w + v)
-- =========================================================================

/-- Pre-filter: `c = {3, 2^{c2}}` (`v = 3, 1 ∉ Lc, 3 ∉ Lc`) closed unconditionally via
    `h2_swap_bc` + `split_r1_to_r2_const` with `m = 2, b1 = 1 < 2 ≤ (p + q) / gcd(p, q)`. -/
private lemma h3_A1_m1_c_3_2s {Lc : List ℕ} {d h p q s w k : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hk2 : 2 ≤ k) (hsumb : w * k + 1 = d)
    (hcp : ∀ y ∈ Lc, 1 ≤ y) (hcle : ∀ y ∈ Lc, y ≤ 3)
    (hcmid : ∃ y ∈ Lc, 2 ≤ y ∧ y < 3) (hsumc : 3 + Lc.sum = d)
    (hcard : (k + 1) + (Lc.length + 1) + 2 * h = p + q)
    (h1not : 1 ∉ Lc) (h3not : 3 ∉ Lc) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = 3 ::ₘ (Lc : Multiset ℕ) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hall2 : ∀ y ∈ Lc, y = 2 := fun y hy => by
    have h1 := hcp y hy; have h3 := hcle y hy
    have hn1 : y ≠ 1 := fun he => h1not (he ▸ hy)
    have hn3 : y ≠ 3 := fun he => h3not (he ▸ hy)
    omega
  have hLc_eq : Lc = List.replicate Lc.length 2 := List.eq_replicate_iff.mpr ⟨rfl, hall2⟩
  have hLc_len1 : 1 ≤ Lc.length := by rcases hcmid with ⟨y, hy, _⟩; exact List.length_pos_of_mem hy
  have hLc_sum : Lc.sum = 2 * Lc.length := by
    conv_lhs => rw [hLc_eq]
    simp [List.sum_replicate, smul_eq_mul]; ring
  have hc_eq : 3 ::ₘ (Lc : Multiset ℕ) = (2 + 1) ::ₘ Multiset.replicate ((Lc.length + 1) - 1) 2 := by
    rw [show (Lc.length + 1) - 1 = Lc.length by omega]
    conv_lhs => rw [hLc_eq]
    rw [Multiset.coe_replicate]
  apply h2_swap_bc
  refine h2_real_cast rfl rfl hc_eq.symm rfl ?_
  refine split_r1_to_r2_const (h := h) (m := 2) (k := Lc.length + 1) (b1 := 1)
    (by omega) (by omega) (by omega) hs1 hpqs le_rfl (by omega) le_rfl ?_ (by omega)
    (by intro h0; have := congrArg Multiset.card h0; simp at this)
    (fun x hx => by
      rcases Multiset.mem_add.mp hx with h1 | h2
      · rw [(Multiset.mem_replicate.mp h1).2]; omega
      · rw [(Multiset.mem_replicate.mp h2).2])
    (by simp [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; rw [mul_comm]; omega)
    (by simp [Multiset.card_add, Multiset.card_replicate]; omega)
  have hg_le : Nat.gcd p q ≤ q := Nat.gcd_le_right p (by omega)
  have hdiv_ge : 2 ≤ (p + q) / Nat.gcd p q := by
    have h1 : 2 * Nat.gcd p q ≤ p + q := by omega
    have h2 := Nat.div_le_div_right (c := Nat.gcd p q) h1
    rw [Nat.mul_div_left 2 (Nat.gcd_pos_of_pos_right p (by omega))] at h2; exact h2
  omega

/-- Shared `Mode A` runner (`1 ≤ h1 ≤ h - 1`) for `A1_m1` via `h3_gc_const1_shifted`. -/
private lemma h3_A1_m1_modeA {Lc Lb : List ℕ} {d h p q s w k v h1 : ℕ}
    (hLb : Lb = List.replicate 1 1 ++ List.replicate (k - 1) w)
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hk2 : 2 ≤ k) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hsumb : w * k + 1 = d)
    (hsc : Lc.Pairwise (· ≤ ·)) (hcp : ∀ y ∈ Lc, 1 ≤ y) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hcmid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v) (hgc : maxGapOk (v - 2) Lc)
    (hsumc : v + Lc.sum = d) (hcard : (k + 1) + (Lc.length + 1) + 2 * h = p + q)
    (hh1 : 1 ≤ h1) (hh1_hi : h1 ≤ h - 1) (h2h1 : 2 * h1 + 1 ≤ p)
    (hlo_T : gcMinK Lb w p + gcMinK Lc v p ≤ p - 1 - 2 * h1)
    (hhi_T : p - 1 - 2 * h1 ≤ gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s))
    (hrok : gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s) = p - 1 - 2 * h1 →
      minSum Lc (gcMaxK Lc v (p + s)) + 2 ≤ p + s ∨
      1 + (p + s - 1 - gcMaxK Lb w (p + s)) % (w - 1) ≥ 2)
    (hlok : gcMinK Lb w p + gcMinK Lc v p = p - 1 - 2 * h1 →
      p ≤ maxSum Lc (gcMinK Lc v p) + (v - 2) ∨
      1 + (p - 1 - gcMinK Lb w p) % (w - 1) ≤ w - 2 ∨
      gcMinK Lb w (p + 1) + gcMinK Lc v (p + 1) ≤ p - 1 - 2 * h1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = v ::ₘ (Lc : Multiset ℕ) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst hLb
  have hsb := sh_const1_list_pairwise 1 (k - 1) w (by omega)
  have hbp : ∀ x ∈ (List.replicate 1 1 ++ List.replicate (k - 1) w), 1 ≤ x := fun x hx => by
    rcases sh_const1_list_mem hx with rfl | rfl <;> omega
  have hble : ∀ x ∈ (List.replicate 1 1 ++ List.replicate (k - 1) w), x ≤ w := fun x hx => by
    rcases sh_const1_list_mem hx with rfl | rfl <;> omega
  have hLb_s := h3_const1_sum_add_w (by omega : 1 ≤ k) hsumb
  have hLb_ne : List.replicate 1 1 ++ List.replicate (k - 1) w ≠ [] := by simp
  have hnot_all_c : Lc = [] ∨ ∃ y ∈ Lc, y < v :=
    Or.inr (let ⟨y, hy, _, hlt⟩ := hcmid; ⟨y, hy, hlt⟩)
  rcases h3_gc_const1_shifted (p_ := p) (sb := 0) (target := p - 1 - 2 * h1)
      hsb hsc hbp hcp hble hcle hLb_ne rfl hnot_all_c hgc hw3 hv3 hwv7 hs1
      (by omega) (by omega) (by omega) (by simpa using hlo_T) (by simpa using hhi_T)
      (fun heq => by
        rcases hrok (by simpa using heq) with h1' | h2'
        · exact Or.inl h1'
        · exact Or.inr ⟨fun x hx => sh_const1_list_mem hx, by simpa using h2'⟩)
      (fun heq => by
        rcases hlok (by simpa using heq) with h1' | h2' | h3'
        · exact Or.inl h1'
        · exact Or.inr (Or.inl ⟨fun x hx => sh_const1_list_mem hx, by simpa using h2'⟩)
        · exact Or.inr (Or.inr (by simpa using h3'))) with
    ⟨d1, b₁, b₂, c₁, c₂, w₁, w₂, v₁, v₂, hd1l, hd1h, hb_eq, hc_eq, hbc_c, hbs1, hcs1, hww, hvv,
      hw1l, hw2l, hv1l, hv2l, h31, h32⟩
  have hb_sum : b₁.sum + b₂.sum = d - w := by
    have := congrArg Multiset.sum hb_eq; rw [Multiset.sum_coe, Multiset.sum_add] at this; omega
  have hc_sum : c₁.sum + c₂.sum = d - v := by
    have := congrArg Multiset.sum hc_eq; rw [Multiset.sum_coe, Multiset.sum_add] at this; omega
  have hbc_card : b₂.card + c₂.card + 2 * (h - h1) + 1 = q := by
    have h1' := congrArg Multiset.card hb_eq; have h2' := congrArg Multiset.card hc_eq
    rw [Multiset.coe_card, Multiset.card_add] at h1' h2'
    simp only [List.length_append, List.length_replicate] at h1'; omega
  have ht1 : HasR1Edge d1 p (w₁ ::ₘ b₁) (v₁ ::ₘ c₁) w₁ v₁ :=
    hasR1Edge_universal (h := h1) hh1 (by omega) hd1l hw1l hv1l h31
      (fun x hx => hbp x (Multiset.mem_coe.mp (by rw [hb_eq]; exact Multiset.mem_add.mpr (Or.inl hx))))
      (fun y hy => hcp y (Multiset.mem_coe.mp (by rw [hc_eq]; exact Multiset.mem_add.mpr (Or.inl hy))))
      (by omega) hcs1 (by simp only [Multiset.card_cons]; omega)
  have ht2 : HasR1Edge (d - d1) q (w₂ ::ₘ b₂) (v₂ ::ₘ c₂) w₂ v₂ :=
    hasR1Edge_universal (h := h - h1) (by omega) (by omega) (by omega) hw2l hv2l h32
      (fun x hx => hbp x (Multiset.mem_coe.mp (by rw [hb_eq]; exact Multiset.mem_add.mpr (Or.inr hx))))
      (fun y hy => hcp y (Multiset.mem_coe.mp (by rw [hc_eq]; exact Multiset.mem_add.mpr (Or.inr hy))))
      (by omega) (by omega) (by simp only [Multiset.card_cons]; omega)
  have hby : (w₁ + w₂) ::ₘ (b₁ + b₂) = Multiset.replicate k w + Multiset.replicate 1 1 := by
    rw [hww, ← hb_eq]; exact h3_const1_coe_cons_w (by omega)
  have hcz : (v₁ + v₂) ::ₘ (c₁ + c₂) = v ::ₘ (Lc : Multiset ℕ) := by rw [hvv, ← hc_eq]
  exact h2_real_cast (by omega) (by rw [show (d1 - p) + (d - d1 - q) = s by omega]) hby hcz
    (glue_2edge_r1 ht1 ht2)

/-- Shared `Mode B2_1inC` runner (`h1 = h`, reserving `1 ∈ Lc` on Side 2) for `A1_m1`. -/
private lemma h3_A1_m1_B2_1inC {Lc Lb : List ℕ} {d h p q s w k v : ℕ}
    (hLb : Lb = List.replicate 1 1 ++ List.replicate (k - 1) w)
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hs1 : 1 ≤ s) (hpqs : p + q + s = d)
    (hw3 : 3 ≤ w) (hk2 : 2 ≤ k) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hsumb : w * k + 1 = d)
    (hsc : Lc.Pairwise (· ≤ ·)) (hcp : ∀ y ∈ Lc, 1 ≤ y) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hcmid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v) (hgc : maxGapOk (v - 2) Lc)
    (hsumc : v + Lc.sum = d) (hcard : (k + 1) + (Lc.length + 1) + 2 * h = p + q)
    (h1c : 1 ∈ Lc) (h2h1 : 2 * h + 1 ≤ p)
    (hlo_T : gcMinK Lb w p + gcMinK Lc v p ≤ p - 1 - 2 * h)
    (hhi_T : p - 1 - 2 * h ≤ gcMaxK Lb w (p + s) + gcMaxK Lc v (p + s) - 1)
    (hlok : gcMinK Lb w p + gcMinK Lc v p = p - 1 - 2 * h →
      p ≤ maxSum Lc (gcMinK Lc v p) + (v - 2) ∨
      1 + (p - 1 - gcMinK Lb w p) % (w - 1) ≤ w - 2 ∨
      gcMinK Lb w (p + 1) + gcMinK Lc v (p + 1) ≤ p - 1 - 2 * h) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = v ::ₘ (Lc : Multiset ℕ) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst hLb
  cases hLc : Lc with
  | nil => simp [hLc] at h1c
  | cons a Lc' =>
    subst hLc
    have ha1 : a = 1 := by
      rcases List.mem_cons.mp h1c with rfl | hmem
      · rfl
      · have hle := (List.pairwise_cons.mp hsc).1 1 hmem
        have hge := hcp a (List.mem_cons_self)
        omega
    subst ha1
    have hsc' : Lc'.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsc).2
    have hcp' : ∀ y ∈ Lc', 1 ≤ y := fun y hy => hcp y (List.mem_cons_of_mem 1 hy)
    have hcle' : ∀ y ∈ Lc', y ≤ v := fun y hy => hcle y (List.mem_cons_of_mem 1 hy)
    have hgc' : maxGapOk (v - 2) Lc' := maxGapOk_tail hgc
    have hcmid' : ∃ y ∈ Lc', 2 ≤ y ∧ y < v := by
      rcases hcmid with ⟨y, hy, hy2, hyv⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · exact ⟨y, hy', hy2, hyv⟩
    have hnot_all_c' : Lc' = [] ∨ ∃ y ∈ Lc', y < v :=
      Or.inr (let ⟨y, hy, _, hlt⟩ := hcmid'; ⟨y, hy, hlt⟩)
    have hsumc' : v + 1 + Lc'.sum = d := by simp only [List.sum_cons] at hsumc; omega
    have hlen' : Lc'.length + 1 = (1 :: Lc').length := rfl
    have hmax_eq : ∀ t ≤ Lc'.length, maxSum (1 :: Lc') t = maxSum Lc' t := by
      intro t ht; unfold maxSum
      simp only [List.length_cons, show Lc'.length + 1 - t = (Lc'.length - t) + 1 by omega, List.drop_succ_cons]
    have hmin_eq : ∀ t ≤ Lc'.length, minSum (1 :: Lc') (t + 1) = 1 + minSum Lc' t := by
      intro t _; unfold minSum; rw [List.take_succ_cons, List.sum_cons]
    have hlo_c_eq : ∀ t, t ≤ Lc'.sum + (v - 1) → gcMinK Lc' v t = gcMinK (1 :: Lc') v t := by
      intro t ht
      have h1 := gcMinK_spec (L := Lc') (w := v) (t := t) ht
      have h2 := gcMinK_spec (L := 1 :: Lc') (w := v) (t := t) (by simp; omega)
      have hle1 : gcMinK (1 :: Lc') v t ≤ gcMinK Lc' v t := by
        by_contra hgt; push Not at hgt
        have := h2.2.2 (gcMinK Lc' v t) hgt; rw [hmax_eq _ h1.1] at this; omega
      have hle2 : gcMinK Lc' v t ≤ gcMinK (1 :: Lc') v t := by
        by_contra hgt; push Not at hgt
        have := h1.2.2 (gcMinK (1 :: Lc') v t) hgt; rw [← hmax_eq _ (by omega)] at this; omega
      omega
    have hlo_cp : gcMinK Lc' v p = gcMinK (1 :: Lc') v p := hlo_c_eq p (by omega)
    have hlo_cp1 : gcMinK Lc' v (p + 1) = gcMinK (1 :: Lc') v (p + 1) := hlo_c_eq (p + 1) (by omega)
    have hhi_c_pos : 1 ≤ gcMaxK (1 :: Lc') v (p + s) := by
      have hM := gcMaxK_spec (L := 1 :: Lc') (w := v) (t := p + s) (by omega) (by omega) (by simp; omega)
      by_contra h0; have hbig := hM.2.2 1 (by simp) (by omega)
      have : minSum (1 :: Lc') 1 = 1 := by unfold minSum; simp
      omega
    have hhi_c_ge : gcMaxK (1 :: Lc') v (p + s) - 1 ≤ gcMaxK Lc' v (p + s) := by
      have hM := gcMaxK_spec (L := 1 :: Lc') (w := v) (t := p + s) (by omega) (by omega) (by simp; omega)
      have hM' := gcMaxK_spec (L := Lc') (w := v) (t := p + s) (by omega) (by omega) (by omega)
      by_contra hlt; push Not at hlt
      have hbig := hM'.2.2 (gcMaxK (1 :: Lc') v (p + s) - 1) (by have := hM.1; simp at this; omega) hlt
      have hmn := hmin_eq (gcMaxK (1 :: Lc') v (p + s) - 1) (by have := hM.1; simp at this; omega)
      rw [show gcMaxK (1 :: Lc') v (p + s) - 1 + 1 = gcMaxK (1 :: Lc') v (p + s) by omega] at hmn
      have := hM.2.1; omega
    set Lb := List.replicate 1 1 ++ List.replicate (k - 1) w
    have hsb := sh_const1_list_pairwise 1 (k - 1) w (by omega)
    have hbp : ∀ x ∈ Lb, 1 ≤ x := fun x hx => by rcases sh_const1_list_mem hx with rfl | rfl <;> omega
    have hble : ∀ x ∈ Lb, x ≤ w := fun x hx => by rcases sh_const1_list_mem hx with rfl | rfl <;> omega
    have hLb_s : Lb.sum + w = d := h3_const1_sum_add_w (by omega) hsumb
    have hLb_ne : Lb ≠ [] := by simp [Lb]
    rcases h3_gc_const1_shifted (Lb := Lb) (Lc := Lc') (p_ := p) (sb := 0) (target := p - 1 - 2 * h)
        hsb hsc' hbp hcp' hble hcle' hLb_ne rfl hnot_all_c' hgc' hw3 hv3 hwv7 hs1
        (by omega) (by omega) (by omega) (by simpa [hlo_cp] using hlo_T) (by simpa using le_trans hhi_T (by omega))
        (fun heq => by
          left
          have heq_c : gcMaxK Lc' v (p + s) = gcMaxK (1 :: Lc') v (p + s) - 1 := by
            simp only [Nat.sub_zero] at heq; omega
          have hM := gcMaxK_spec (L := 1 :: Lc') (w := v) (t := p + s) (by omega) (by omega) (by simp; omega)
          have hmn := hmin_eq (gcMaxK (1 :: Lc') v (p + s) - 1) (by have := hM.1; simp at this; omega)
          rw [show gcMaxK (1 :: Lc') v (p + s) - 1 + 1 = gcMaxK (1 :: Lc') v (p + s) by omega] at hmn
          rw [heq_c]; have := hM.2.1; omega)
        (fun heq => by
          have hlo_e : gcMinK Lb w p + gcMinK (1 :: Lc') v p = p - 1 - 2 * h := by
            simp only [Nat.sub_zero, hlo_cp] at heq; exact heq
          rcases hlok hlo_e with h1' | h2' | h3'
          · left; rw [hlo_cp, ← hmax_eq _ (by rw [← hlo_cp]; exact (gcMinK_spec (L := Lc') (w := v) (t := p) (by omega)).1)]; exact h1'
          · exact Or.inr (Or.inl ⟨fun x hx => sh_const1_list_mem hx, by simpa using h2'⟩)
          · exact Or.inr (Or.inr (by simpa [hlo_cp1] using h3'))) with
      ⟨d1, b₁, b₂, c₁, c₂, w₁, w₂, v₁, v₂, hd1l, hd1h, hb_eq, hc_eq, hbc_c, hbs1, hcs1, hww, hvv,
        hw1l, hw2l, hv1l, hv2l, h31, h32⟩
    have hb_sum : b₁.sum + b₂.sum = d - w := by
      have := congrArg Multiset.sum hb_eq; rw [Multiset.sum_coe, Multiset.sum_add] at this; omega
    have hc_sum : c₁.sum + c₂.sum = d - v - 1 := by
      have := congrArg Multiset.sum hc_eq; rw [Multiset.sum_coe, Multiset.sum_add] at this; omega
    have hbc2_c : b₂.card + (1 ::ₘ c₂).card = q - 1 := by
      have h1' := congrArg Multiset.card hb_eq; have h2' := congrArg Multiset.card hc_eq
      rw [Multiset.coe_card, Multiset.card_add] at h1' h2'
      simp only [Lb, List.length_append, List.length_replicate] at h1'
      simp only [Multiset.card_cons]; omega
    have hby : w ::ₘ (b₁ + b₂) = Multiset.replicate k w + Multiset.replicate 1 1 := by
      rw [← hb_eq]; exact h3_const1_coe_cons_w (by omega)
    have hcz : v ::ₘ (c₁ + (1 ::ₘ c₂)) = v ::ₘ ((1 :: Lc' : List ℕ) : Multiset ℕ) := by
      rw [Multiset.add_cons, ← hc_eq]; rfl
    exact h2_real_cast rfl rfl hby hcz
      (sh_glue_leaf2_h (h := h) (by omega) (by omega) (by omega) hpqs hd1l hd1h hw1l hw2l hv1l hv2l h31 h32
        (fun x hx => hbp x (Multiset.mem_coe.mp (by rw [hb_eq]; exact Multiset.mem_add.mpr (Or.inl hx))))
        (fun x hx => hbp x (Multiset.mem_coe.mp (by rw [hb_eq]; exact Multiset.mem_add.mpr (Or.inr hx))))
        (fun y hy => hcp' y (Multiset.mem_coe.mp (by rw [hc_eq]; exact Multiset.mem_add.mpr (Or.inl hy))))
        (fun y hy => by
          rcases Multiset.mem_cons.mp hy with rfl | hy'
          · omega
          · exact hcp' y (Multiset.mem_coe.mp (by rw [hc_eq]; exact Multiset.mem_add.mpr (Or.inr hy'))))
        (by omega) hcs1 (by omega) (by simp only [Multiset.sum_cons]; omega) hww hvv (by omega) hbc2_c
        (Or.inr (Multiset.mem_cons_self 1 c₂)))

/-- Helper for `h3_A1_m1_opWB_b_run`: Option 1 (`d1 = p - 1, w1 = 1, w2 = w - 1, 1 ∈ b2`). -/
private lemma h3_A1_m1_opWB_b_opt1 {Lc2 : List ℕ} {d h p q w k v y0 r u kc1 : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpqs : p + q + 1 = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hy0_3 : 3 ≤ y0)
    (hpr : w * r = p) (hqu : w * u = q) (hr1 : 1 ≤ r) (hu1 : 1 ≤ u) (hru : r + u = k)
    (hsc2 : Lc2.Pairwise (· ≤ ·)) (hcp2 : ∀ y ∈ Lc2, 1 ≤ y) (hgc2 : maxGapOk (v - 2) Lc2)
    (hsumc2 : v + y0 + Lc2.sum = d) (hcard2 : (k + 1) + (Lc2.length + 2) + 2 * h = p + q)
    (hk_lo : p - r - 2 * h ≤ kc1) (hk_L : kc1 ≤ Lc2.length)
    (hk_par : (p - 2 - r - kc1) % 2 = 0) (hk_hi : if w = 3 then kc1 ≤ p - 2 - r else kc1 ≤ p - 4 - r)
    (hmn : minSum Lc2 kc1 ≤ p - 3) (hmx : p - v ≤ maxSum Lc2 kc1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = v ::ₘ y0 ::ₘ (Lc2 : Multiset ℕ) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hpr_ge : 3 * r ≤ p := by nlinarith only [hpr, hw3]
  have hqu_ge : 3 * u ≤ q := by nlinarith only [hqu, hw3]
  have hpr4 : 4 ≤ w → 4 * r ≤ p := fun hw4 => by nlinarith only [hpr, hw4]
  set h1 := (p - 2 - r - kc1) / 2
  rcases discrete_ivt_sorted hsc2 hgc2 hk_L (by omega : p - v ≤ p - 3) hmn hmx
      (if hv_p : v ≤ p then Or.inr (Or.inr (by omega)) else Or.inl (by omega)) with
    ⟨c₁, c₂, hc_eq, hc1_c, hc1_lo, hc1_hi⟩
  clear hsc2 hgc2 hmn hmx
  set v1 := p - 1 - c₁.sum; set v2 := v - v1
  set b₁ : Multiset ℕ := Multiset.replicate (r - 1) w
  set b₂ : Multiset ℕ := Multiset.replicate (u - 1) w + {1}
  have hb1p : ∀ x ∈ ((w - 2) ::ₘ b₁), 0 < x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · clear * - hw3; omega
    · rw [(Multiset.mem_replicate.mp hx').2]; clear * - hw3; omega
  have hb2p : ∀ x ∈ b₂, 0 < x := fun x hx => by
    rcases Multiset.mem_add.mp hx with h1' | h2'
    · rw [(Multiset.mem_replicate.mp h1').2]; clear * - hw3; omega
    · rw [Multiset.mem_singleton.mp h2']; omega
  have hc1p : ∀ y ∈ c₁, 0 < y := fun y hy => by
    have h1' := hcp2 y (Multiset.mem_coe.mp (by rw [hc_eq]; exact Multiset.mem_add.mpr (Or.inl hy)))
    clear * - h1'; omega
  have hc2p : ∀ y ∈ ((y0 - 2) ::ₘ c₂), 0 < y := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hy'
    · clear * - hy0_3; omega
    · have h1' := hcp2 y (Multiset.mem_coe.mp (by rw [hc_eq]; exact Multiset.mem_add.mpr (Or.inr hy')))
      clear * - h1'; omega
  have hb1s : 1 + ((w - 2) ::ₘ b₁).sum = p - 1 := by
    simp only [b₁, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
    have h1' := h3_pred_mul_add (a := r) (b := w) hr1; rw [mul_comm r w] at h1'; clear * - h1' hpr hw3 hq4 hqp; omega
  have hb2s : (w - 1) + b₂.sum = q := by
    simp only [b₂, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_singleton, smul_eq_mul]
    have h1' := h3_pred_mul_add (a := u) (b := w) hu1; rw [mul_comm u w] at h1'; clear * - h1' hqu hw3 hq4; omega
  have hc2s : v2 + ((y0 - 2) ::ₘ c₂).sum = q := by
    have h1' := congrArg Multiset.sum hc_eq; rw [Multiset.sum_coe, Multiset.sum_add] at h1'
    simp only [Multiset.sum_cons]; dsimp only [v2, v1]; clear * - h1' hsumc2 hpqs hc1_lo hc1_hi hv3 hy0_3 hq4 hqp; omega
  have hc2_c : c₂.card = Lc2.length - kc1 := by
    have h1' := congrArg Multiset.card hc_eq; rw [Multiset.coe_card, Multiset.card_add] at h1'
    clear * - h1' hc1_c hk_L; omega
  have hv1_1 : 1 ≤ v1 := by dsimp only [v1]; clear * - hc1_hi hq4 hqp; omega
  have hv1_2 : 2 ≤ v1 := by dsimp only [v1]; clear * - hc1_hi hq4 hqp; omega
  have hc1s : v1 + c₁.sum = p - 1 := by dsimp only [v1]; clear * - hc1_hi hq4 hqp; omega
  have ht1 : HasR1Edge (p - 1) (p - 1) (1 ::ₘ (w - 2) ::ₘ b₁) (v1 ::ₘ c₁) 1 v1 := by
    by_cases h10 : h1 = 0
    · have hw3e : w = 3 := by
        by_contra hne; have h4 := hpr4 (by clear * - hw3 hne; omega); rw [if_neg hne] at hk_hi
        dsimp only [h1] at h10; clear * - h10 hk_par hk_hi h4 hr1; omega
      rw [if_pos hw3e] at hk_hi
      have hce : ((w - 2) ::ₘ b₁).card + c₁.card + 1 = p - 1 := by
        simp only [b₁, Multiset.card_cons, Multiset.card_replicate, hc1_c]
        dsimp only [h1] at h10; clear * - h10 hk_par hk_hi hpr_ge hr1; omega
      exact hasR1Edge_cast rfl hce (h2_hasR1Edge_h0_of_one (by clear * - hce hq4 hqp; omega) le_rfl hv1_1 (by clear * - hv1_2; omega)
        hb1p hc1p hb1s hc1s (by clear * - hce hq4 hqp; omega) (Or.inl (by rw [hw3e]; exact Multiset.mem_cons_self 1 b₁)))
    · have hrh1 : (1 ::ₘ (w - 2) ::ₘ b₁).card + (v1 ::ₘ c₁).card + 2 * h1 = (p - 1) + 1 := by
        simp only [b₁, Multiset.card_cons, Multiset.card_replicate, hc1_c]
        clear * - hk_par hk_hi hpr_ge hr1; dsimp only [h1]; split_ifs at hk_hi <;> omega
      exact hasR1Edge_universal (h := h1) (by clear * - h10; omega) (by clear * - hq4 hqp; omega) le_rfl le_rfl
        hv1_1 (by clear * - hv1_2; omega) hb1p hc1p hb1s hc1s hrh1
  have ht2 : HasR1Edge q (q - 1) ((w - 1) ::ₘ b₂) (v2 ::ₘ (y0 - 2) ::ₘ c₂) (w - 1) v2 := by
    have hv2_1 : 1 ≤ v2 := by dsimp only [v2, v1]; clear * - hc1_lo hc1_hi hv3 hq4 hqp; omega
    have hwv2 : 3 ≤ (w - 1) + v2 := by clear * - hw3 hv2_1; omega
    by_cases h20 : h - 1 - h1 = 0
    · have hce : b₂.card + ((y0 - 2) ::ₘ c₂).card + 1 = q - 1 := by
        simp only [b₂, Multiset.card_add, Multiset.card_cons, Multiset.card_replicate, Multiset.card_singleton, hc2_c]
        clear * - h20 hcard2 hru hu1 hr1 hk_par hk_lo hk_hi hpr_ge hk_L hq4; dsimp only [h1] at h20; split_ifs at hk_hi <;> omega
      exact hasR1Edge_cast rfl hce (h2_hasR1Edge_h0_of_one (by clear * - hce hq4; omega) (by clear * - hw3; omega) hv2_1 hwv2
        hb2p hc2p hb2s hc2s (by clear * - hce hq4; omega) (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self 1)))))
    · have hrh2 : ((w - 1) ::ₘ b₂).card + (v2 ::ₘ (y0 - 2) ::ₘ c₂).card + 2 * (h - 1 - h1) = (q - 1) + 1 := by
        simp only [b₂, Multiset.card_add, Multiset.card_cons, Multiset.card_replicate, Multiset.card_singleton, hc2_c]
        clear * - h20 hcard2 hru hu1 hr1 hk_par hk_lo hk_hi hpr_ge hk_L hq4; dsimp only [h1] at h20 ⊢; split_ifs at hk_hi <;> omega
      exact hasR1Edge_universal (h := h - 1 - h1) (by clear * - h20; omega) (by clear * - hq4; omega) (by clear * - hq4; omega)
        (by clear * - hw3; omega) hv2_1 hwv2 hb2p hc2p hb2s hc2s hrh2
  clear hb1p hb2p hc1p hc2p hb1s hb2s hc1s hc2s hc2_c
  have hby : (1 + (w - 1)) ::ₘ ((w - 2) + 2) ::ₘ (b₁ + b₂) = Multiset.replicate k w + Multiset.replicate 1 1 := by
    dsimp only [b₁, b₂]
    rw [show 1 + (w - 1) = w by clear * - hw3; omega, show (w - 2) + 2 = w by clear * - hw3; omega]
    conv_rhs => rw [show k = 1 + 1 + ((r - 1) + (u - 1)) by clear * - hru hr1 hu1; omega]
    simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hcz : (v1 + v2) ::ₘ ((y0 - 2) + 2) ::ₘ (c₁ + c₂) = v ::ₘ y0 ::ₘ (Lc2 : Multiset ℕ) := by
    rw [show v1 + v2 = v by dsimp only [v2, v1]; clear * - hc1_lo hc1_hi hv3 hq4 hqp; omega,
      show (y0 - 2) + 2 = y0 by clear * - hy0_3; omega, ← hc_eq]
  exact h2_real_cast (by clear * - hpqs hq4 hqp; omega)
    (by rw [show p - 1 + 1 = p by clear * - hq4 hqp; omega, show q - 1 + 1 = q by clear * - hq4; omega,
      show (p - 1 - (p - 1)) + (q - (q - 1)) = 1 by clear * - hq4; omega]) hby hcz
    (r2_lift_opWB (by clear * - hq4 hqp; omega) le_rfl (by clear * - hq4; omega) (by clear * - hq4; omega) ht1 ht2)

/-- Helper for `h3_A1_m1_opWB_b_run`: Option 2 (`d1 = p, w1 = 2, w2 = w - 2, 1 ∈ b2`). -/
private lemma h3_A1_m1_opWB_b_opt2 {Lc2 : List ℕ} {d h p q w k v y0 r u kc1 : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpqs : p + q + 1 = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v) (hy0_3 : 3 ≤ y0)
    (hpr : w * r = p) (hqu : w * u = q) (hr1 : 1 ≤ r) (hu1 : 1 ≤ u) (hru : r + u = k)
    (hsc2 : Lc2.Pairwise (· ≤ ·)) (hcp2 : ∀ y ∈ Lc2, 1 ≤ y) (hgc2 : maxGapOk (v - 2) Lc2)
    (hsumc2 : v + y0 + Lc2.sum = d) (hcard2 : (k + 1) + (Lc2.length + 2) + 2 * h = p + q)
    (hk_lo : p - r - 2 * h ≤ kc1) (hk_L : kc1 ≤ Lc2.length)
    (hk_par : (p - 2 - r - kc1) % 2 = 0) (hk_hi : if w = 3 then kc1 ≤ p - 2 - r else kc1 ≤ p - 4 - r)
    (hmn : minSum Lc2 kc1 ≤ p - 1) (hmx : (if w = 3 then p + 2 - v else p + 1 - v) ≤ maxSum Lc2 kc1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = v ::ₘ y0 ::ₘ (Lc2 : Multiset ℕ) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hpr_ge : 3 * r ≤ p := by nlinarith only [hpr, hw3]
  have hqu_ge : 3 * u ≤ q := by nlinarith only [hqu, hw3]
  have hpr4 : 4 ≤ w → 4 * r ≤ p := fun hw4 => by nlinarith only [hpr, hw4]
  set h1 := (p - 2 - r - kc1) / 2
  set vmax := if w = 3 then v - 2 else v - 1
  have hA_le_B : p - vmax ≤ p - 1 := by dsimp only [vmax]; clear * - hv3 hwv7; split_ifs <;> omega
  have hmx' : p - vmax ≤ maxSum Lc2 kc1 := by dsimp only [vmax]; clear * - hmx hv3 hwv7; split_ifs at hmx ⊢ <;> omega
  have hstep_ivt : p - vmax ≤ minSum Lc2 kc1 ∨ maxSum Lc2 kc1 ≤ p - 1 ∨ v - 2 ≤ (p - 1) - (p - vmax) + 1 := by
    by_cases hw3e : w = 3
    · have hvmax : vmax = v - 2 := if_pos hw3e
      rw [hvmax]; by_cases hvp : v - 2 ≤ p
      · right; right; clear * - hvp hv3 hq4 hqp hw3e hwv7; omega
      · left; clear * - hvp; omega
    · have hvmax : vmax = v - 1 := if_neg hw3e
      rw [hvmax]; by_cases hvp : v - 1 ≤ p
      · right; right; clear * - hvp hv3 hq4 hqp; omega
      · left; clear * - hvp; omega
  rcases discrete_ivt_sorted hsc2 hgc2 hk_L hA_le_B hmn hmx' hstep_ivt with
    ⟨c₁, c₂, hc_eq, hc1_c, hc1_lo, hc1_hi⟩
  clear hsc2 hgc2 hmn hmx hmx' hstep_ivt hA_le_B
  set v1 := p - c₁.sum; set v2 := v - v1
  have hv1_ub : v1 ≤ v - 1 := by dsimp only [v1, vmax] at hc1_lo ⊢; clear * - hc1_lo hv3 hwv7; split_ifs at hc1_lo <;> omega
  have hv1_1 : 1 ≤ v1 := by dsimp only [v1]; clear * - hc1_hi hq4 hqp; omega
  have hc1s : v1 + c₁.sum = p := by dsimp only [v1]; clear * - hc1_hi hq4 hqp; omega
  set b₁ : Multiset ℕ := Multiset.replicate (r - 1) w
  set b₂ : Multiset ℕ := Multiset.replicate (u - 1) w + {1}
  have hb1p : ∀ x ∈ ((w - 2) ::ₘ b₁), 0 < x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · clear * - hw3; omega
    · rw [(Multiset.mem_replicate.mp hx').2]; clear * - hw3; omega
  have hb2p : ∀ x ∈ b₂, 0 < x := fun x hx => by
    rcases Multiset.mem_add.mp hx with h1' | h2'
    · rw [(Multiset.mem_replicate.mp h1').2]; clear * - hw3; omega
    · rw [Multiset.mem_singleton.mp h2']; omega
  have hc1p : ∀ y ∈ c₁, 0 < y := fun y hy => by
    have h1' := hcp2 y (Multiset.mem_coe.mp (by rw [hc_eq]; exact Multiset.mem_add.mpr (Or.inl hy)))
    clear * - h1'; omega
  have hc2p : ∀ y ∈ ((y0 - 2) ::ₘ c₂), 0 < y := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hy'
    · clear * - hy0_3; omega
    · have h1' := hcp2 y (Multiset.mem_coe.mp (by rw [hc_eq]; exact Multiset.mem_add.mpr (Or.inr hy')))
      clear * - h1'; omega
  have hb1s : 2 + ((w - 2) ::ₘ b₁).sum = p := by
    simp only [b₁, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
    have h1' := h3_pred_mul_add (a := r) (b := w) hr1; rw [mul_comm r w] at h1'; clear * - h1' hpr hw3 hq4 hqp; omega
  have hb2s : (w - 2) + b₂.sum = q - 1 := by
    simp only [b₂, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_singleton, smul_eq_mul]
    have h1' := h3_pred_mul_add (a := u) (b := w) hu1; rw [mul_comm u w] at h1'; clear * - h1' hqu hw3 hq4; omega
  have hc2s : v2 + ((y0 - 2) ::ₘ c₂).sum = q - 1 := by
    have h1' := congrArg Multiset.sum hc_eq; rw [Multiset.sum_coe, Multiset.sum_add] at h1'
    simp only [Multiset.sum_cons]; dsimp only [v2, v1]; clear * - h1' hsumc2 hpqs hv1_ub hc1_hi hv3 hy0_3 hq4 hqp; omega
  have hc2_c : c₂.card = Lc2.length - kc1 := by
    have h1' := congrArg Multiset.card hc_eq; rw [Multiset.coe_card, Multiset.card_add] at h1'
    clear * - h1' hc1_c hk_L; omega
  have hwv2 : 3 ≤ (w - 2) + v2 := by
    dsimp only [v2, v1, vmax] at hc1_lo ⊢; clear * - hc1_lo hw3 hv3 hwv7; split_ifs at hc1_lo <;> omega
  have ht1 : HasR1Edge p (p - 1) (2 ::ₘ (w - 2) ::ₘ b₁) (v1 ::ₘ c₁) 2 v1 := by
    by_cases h10 : h1 = 0
    · have hw3e : w = 3 := by
        by_contra hne; have h4 := hpr4 (by clear * - hw3 hne; omega); rw [if_neg hne] at hk_hi
        dsimp only [h1] at h10; clear * - h10 hk_par hk_hi h4 hr1; omega
      rw [if_pos hw3e] at hk_hi
      have hce : ((w - 2) ::ₘ b₁).card + c₁.card + 1 = p - 1 := by
        simp only [b₁, Multiset.card_cons, Multiset.card_replicate, hc1_c]
        dsimp only [h1] at h10; clear * - h10 hk_par hk_hi hpr_ge hr1; omega
      exact hasR1Edge_cast rfl hce (h2_hasR1Edge_h0_of_one (by clear * - hce hq4 hqp; omega) (by omega) hv1_1 (by clear * - hv1_1; omega)
        hb1p hc1p hb1s hc1s (by clear * - hce hq4 hqp; omega) (Or.inl (by rw [hw3e]; exact Multiset.mem_cons_self 1 b₁)))
    · have hrh1 : (2 ::ₘ (w - 2) ::ₘ b₁).card + (v1 ::ₘ c₁).card + 2 * h1 = (p - 1) + 1 := by
        simp only [b₁, Multiset.card_cons, Multiset.card_replicate, hc1_c]
        clear * - hk_par hk_hi hpr_ge hr1; dsimp only [h1]; split_ifs at hk_hi <;> omega
      exact hasR1Edge_universal (h := h1) (by clear * - h10; omega) (by clear * - hq4 hqp; omega) (by clear * - hq4 hqp; omega)
        (by omega) hv1_1 (by clear * - hv1_1; omega) hb1p hc1p hb1s hc1s hrh1
  have ht2 : HasR1Edge (q - 1) (q - 1) ((w - 2) ::ₘ b₂) (v2 ::ₘ (y0 - 2) ::ₘ c₂) (w - 2) v2 := by
    have hv2_1 : 1 ≤ v2 := by dsimp only [v2]; clear * - hv1_ub hv3; omega
    by_cases h20 : h - 1 - h1 = 0
    · have hce : b₂.card + ((y0 - 2) ::ₘ c₂).card + 1 = q - 1 := by
        simp only [b₂, Multiset.card_add, Multiset.card_cons, Multiset.card_replicate, Multiset.card_singleton, hc2_c]
        clear * - h20 hcard2 hru hu1 hr1 hk_par hk_lo hk_hi hpr_ge hk_L hq4; dsimp only [h1] at h20; split_ifs at hk_hi <;> omega
      exact hasR1Edge_cast rfl hce (h2_hasR1Edge_h0_of_one (by clear * - hce hq4; omega) (by clear * - hw3; omega) hv2_1 hwv2
        hb2p hc2p hb2s hc2s (by clear * - hce hq4; omega) (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self 1)))))
    · have hrh2 : ((w - 2) ::ₘ b₂).card + (v2 ::ₘ (y0 - 2) ::ₘ c₂).card + 2 * (h - 1 - h1) = (q - 1) + 1 := by
        simp only [b₂, Multiset.card_add, Multiset.card_cons, Multiset.card_replicate, Multiset.card_singleton, hc2_c]
        clear * - h20 hcard2 hru hu1 hr1 hk_par hk_lo hk_hi hpr_ge hk_L hq4; dsimp only [h1] at h20 ⊢; split_ifs at hk_hi <;> omega
      exact hasR1Edge_universal (h := h - 1 - h1) (by clear * - h20; omega) (by clear * - hq4; omega) le_rfl
        (by clear * - hw3; omega) hv2_1 hwv2 hb2p hc2p hb2s hc2s hrh2
  clear hb1p hb2p hc1p hc2p hb1s hb2s hc1s hc2s hc2_c
  have hby : (2 + (w - 2)) ::ₘ ((w - 2) + 2) ::ₘ (b₁ + b₂) = Multiset.replicate k w + Multiset.replicate 1 1 := by
    dsimp only [b₁, b₂]
    rw [show 2 + (w - 2) = w by clear * - hw3; omega, show (w - 2) + 2 = w by clear * - hw3; omega]
    conv_rhs => rw [show k = 1 + 1 + ((r - 1) + (u - 1)) by clear * - hru hr1 hu1; omega]
    simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hcz : (v1 + v2) ::ₘ ((y0 - 2) + 2) ::ₘ (c₁ + c₂) = v ::ₘ y0 ::ₘ (Lc2 : Multiset ℕ) := by
    rw [show v1 + v2 = v by dsimp only [v2]; clear * - hv1_ub hv3; omega,
      show (y0 - 2) + 2 = y0 by clear * - hy0_3; omega, ← hc_eq]
  exact h2_real_cast (by clear * - hpqs hq4 hqp; omega)
    (by rw [show p - 1 + 1 = p by clear * - hq4 hqp; omega, show q - 1 + 1 = q by clear * - hq4; omega,
      show (p - (p - 1)) + (q - 1 - (q - 1)) = 1 by clear * - hq4 hqp; omega]) hby hcz
    (r2_lift_opWB (by clear * - hq4 hqp; omega) (by clear * - hq4 hqp; omega) (by clear * - hq4; omega) le_rfl ht1 ht2)

/-- Helper for `h3_A1_m1_opWB_b_run`: Option 3 (`d1 = p, w1 = 1, w2 = w - 1, 1 ∈ b1, h1 ≤ h - 2`). -/
private lemma h3_A1_m1_opWB_b_opt3 {Lc2 : List ℕ} {d h p q w k v y0 r u kc1 : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpqs : p + q + 1 = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hy0_3 : 3 ≤ y0)
    (hpr : w * r = p) (hqu : w * u = q) (hr1 : 1 ≤ r) (hu1 : 1 ≤ u) (hru : r + u = k)
    (hsc2 : Lc2.Pairwise (· ≤ ·)) (hcp2 : ∀ y ∈ Lc2, 1 ≤ y) (hgc2 : maxGapOk (v - 2) Lc2)
    (hsumc2 : v + y0 + Lc2.sum = d) (hcard2 : (k + 1) + (Lc2.length + 2) + 2 * h = p + q)
    (hk_lo : p - r + 1 - 2 * h ≤ kc1) (hk_L : kc1 ≤ Lc2.length)
    (hk_par : (p - 3 - r - kc1) % 2 = 0) (hk_hi : kc1 ≤ p - 3 - r)
    (hmn : minSum Lc2 kc1 ≤ p - 2) (hmx : p + 1 - v ≤ maxSum Lc2 kc1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = v ::ₘ y0 ::ₘ (Lc2 : Multiset ℕ) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hpr_ge : 3 * r ≤ p := by nlinarith only [hpr, hw3]
  have hqu_ge : 3 * u ≤ q := by nlinarith only [hqu, hw3]
  set h1 := (p - 3 - r - kc1) / 2
  rcases discrete_ivt_sorted hsc2 hgc2 hk_L (by clear * - hv3 hq4 hqp; omega : p + 1 - v ≤ p - 2) hmn hmx
      (if hv_p : v ≤ p + 1 then Or.inr (Or.inr (by clear * - hv_p hv3 hq4 hqp; omega)) else Or.inl (by clear * - hv_p; omega)) with
    ⟨c₁, c₂, hc_eq, hc1_c, hc1_lo, hc1_hi⟩
  clear hsc2 hgc2 hmn hmx
  set v1 := p - c₁.sum; set v2 := v - v1
  set b₁ : Multiset ℕ := Multiset.replicate (r - 1) w + {1}
  set b₂ : Multiset ℕ := Multiset.replicate (u - 1) w
  have hb1p : ∀ x ∈ ((w - 2) ::ₘ b₁), 0 < x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · clear * - hw3; omega
    · rcases Multiset.mem_add.mp hx' with h1' | h2'
      · rw [(Multiset.mem_replicate.mp h1').2]; clear * - hw3; omega
      · rw [Multiset.mem_singleton.mp h2']; omega
  have hb2p : ∀ x ∈ b₂, 0 < x := fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; clear * - hw3; omega
  have hc1p : ∀ y ∈ c₁, 0 < y := fun y hy => by
    have h1' := hcp2 y (Multiset.mem_coe.mp (by rw [hc_eq]; exact Multiset.mem_add.mpr (Or.inl hy))); clear * - h1'; omega
  have hc2p : ∀ y ∈ ((y0 - 2) ::ₘ c₂), 0 < y := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hy'
    · clear * - hy0_3; omega
    · have h1' := hcp2 y (Multiset.mem_coe.mp (by rw [hc_eq]; exact Multiset.mem_add.mpr (Or.inr hy'))); clear * - h1'; omega
  have hb1s : 1 + ((w - 2) ::ₘ b₁).sum = p := by
    simp only [b₁, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_singleton, smul_eq_mul]
    have h1' := h3_pred_mul_add (a := r) (b := w) hr1; rw [mul_comm r w] at h1'; clear * - h1' hpr hw3 hq4 hqp; omega
  have hb2s : (w - 1) + b₂.sum = q - 1 := by
    simp only [b₂, Multiset.sum_replicate, smul_eq_mul]
    have h1' := h3_pred_mul_add (a := u) (b := w) hu1; rw [mul_comm u w] at h1'; clear * - h1' hqu hw3 hq4; omega
  have hc2s : v2 + ((y0 - 2) ::ₘ c₂).sum = q - 1 := by
    have h1' := congrArg Multiset.sum hc_eq; rw [Multiset.sum_coe, Multiset.sum_add] at h1'
    simp only [Multiset.sum_cons]; dsimp only [v2, v1]; clear * - h1' hsumc2 hpqs hc1_lo hc1_hi hv3 hy0_3 hq4 hqp; omega
  have hc2_c : c₂.card = Lc2.length - kc1 := by
    have h1' := congrArg Multiset.card hc_eq; rw [Multiset.coe_card, Multiset.card_add] at h1'
    clear * - h1' hc1_c hk_L; omega
  have hv1_2 : 2 ≤ v1 := by dsimp only [v1]; clear * - hc1_hi hq4 hqp; omega
  have hv2_1 : 1 ≤ v2 := by dsimp only [v2, v1]; clear * - hc1_lo hc1_hi hv3 hq4 hqp; omega
  have hc1s : v1 + c₁.sum = p := by dsimp only [v1]; clear * - hc1_hi hq4 hqp; omega
  have ht1 : HasR1Edge p (p - 1) (1 ::ₘ (w - 2) ::ₘ b₁) (v1 ::ₘ c₁) 1 v1 := by
    by_cases h10 : h1 = 0
    · have hce : ((w - 2) ::ₘ b₁).card + c₁.card + 1 = p - 1 := by
        simp only [b₁, Multiset.card_cons, Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton, hc1_c]
        dsimp only [h1] at h10; clear * - h10 hk_par hk_hi hpr_ge hr1 hq4 hqp; omega
      exact hasR1Edge_cast rfl hce (h2_hasR1Edge_h0_of_one (by clear * - hce hq4 hqp; omega) le_rfl (by clear * - hv1_2; omega)
        (by clear * - hv1_2; omega) hb1p hc1p hb1s hc1s (by clear * - hce hq4 hqp; omega)
        (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self 1))))))
    · exact hasR1Edge_universal (h := h1) (by clear * - h10; omega) (by clear * - hq4 hqp; omega) (by clear * - hq4 hqp; omega)
        le_rfl (by clear * - hv1_2; omega) (by clear * - hv1_2; omega) hb1p hc1p hb1s hc1s (by
          simp only [b₁, Multiset.card_cons, Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton, hc1_c]
          dsimp only [h1]; clear * - hk_par hk_hi hpr_ge hr1 hq4 hqp; omega)
  have ht2 : HasR1Edge (q - 1) (q - 1) ((w - 1) ::ₘ b₂) (v2 ::ₘ (y0 - 2) ::ₘ c₂) (w - 1) v2 :=
    hasR1Edge_universal (h := h - 1 - h1) (by dsimp only [h1]; clear * - hk_lo hk_hi hpr_ge hr1 hq4 hqp; omega)
      (by clear * - hq4; omega) le_rfl (by clear * - hw3; omega) hv2_1 (by clear * - hw3 hv2_1; omega)
      hb2p hc2p hb2s hc2s (by
        simp only [b₂, Multiset.card_cons, Multiset.card_replicate, hc2_c]
        dsimp only [h1]; clear * - hcard2 hru hr1 hu1 hk_par hk_lo hk_hi hpr_ge hk_L hq4 hqp; omega)
  clear hb1p hb2p hc1p hc2p hb1s hb2s hc1s hc2s hc2_c
  have hby : (1 + (w - 1)) ::ₘ ((w - 2) + 2) ::ₘ (b₁ + b₂) = Multiset.replicate k w + Multiset.replicate 1 1 := by
    dsimp only [b₁, b₂]
    rw [show 1 + (w - 1) = w by clear * - hw3; omega, show (w - 2) + 2 = w by clear * - hw3; omega]
    conv_rhs => rw [show k = 1 + 1 + ((r - 1) + (u - 1)) by clear * - hru hr1 hu1; omega]
    simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hcz : (v1 + v2) ::ₘ ((y0 - 2) + 2) ::ₘ (c₁ + c₂) = v ::ₘ y0 ::ₘ (Lc2 : Multiset ℕ) := by
    rw [show v1 + v2 = v by dsimp only [v2, v1]; clear * - hc1_lo hc1_hi hv3 hq4 hqp; omega,
      show (y0 - 2) + 2 = y0 by clear * - hy0_3; omega, ← hc_eq]
  exact h2_real_cast (by clear * - hpqs hq4 hqp; omega)
    (by rw [show p - 1 + 1 = p by clear * - hq4 hqp; omega, show q - 1 + 1 = q by clear * - hq4; omega,
      show (p - (p - 1)) + (q - 1 - (q - 1)) = 1 by clear * - hq4 hqp; omega]) hby hcz
    (r2_lift_opWB (by clear * - hq4 hqp; omega) (by clear * - hq4 hqp; omega) (by clear * - hq4; omega) le_rfl ht1 ht2)

/-- Shared `opWB_b` 3-option runner for `s = 1, w ∣ p, 3 ≤ y0 = Lc.getLast ≤ q`:
    handles BOTH `k = 2` and `k ≥ 3` cleanly once `gcMinK Lc2 v p ≤ p - p / w - 3` and
    `minSum Lc2 (p - p / w - 2 * h) ≤ p - 1` (with `p - 1` only when parity matches Option 2). -/
private lemma h3_A1_m1_opWB_b_run {Lc2 : List ℕ} {d h p q w k v y0 : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpqs : p + q + 1 = d)
    (hw3 : 3 ≤ w) (_hk2 : 2 ≤ k) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hsumb : w * k + 1 = d) (hpw : p % w = 0)
    (hy0_3 : 3 ≤ y0) (_hy0_le_v : y0 ≤ v) (hy0_le_q : y0 ≤ q)
    (hsc2 : Lc2.Pairwise (· ≤ ·)) (hcp2 : ∀ y ∈ Lc2, 1 ≤ y) (_hcle2 : ∀ y ∈ Lc2, y ≤ v)
    (hnot_all2 : Lc2 = [] ∨ ∃ y ∈ Lc2, y < v)
    (hgc2 : maxGapOk (v - 2) Lc2) (hsumc2 : v + y0 + Lc2.sum = d)
    (hcard2 : (k + 1) + (Lc2.length + 2) + 2 * h = p + q)
    (hlo_ub : gcMinK Lc2 v p ≤ min Lc2.length (p - p / w - 3))
    (hmin_low : minSum Lc2 (p - p / w - 2 * h) ≤ p - 2 ∨
      (p - p / w - 2 * h = Lc2.length ∧ minSum Lc2 (p - p / w - 2 * h) = p - 1 ∧ 4 ≤ w)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = v ::ₘ y0 ::ₘ (Lc2 : Multiset ℕ) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set r := p / w; set u := q / w
  have hdiv_p := Nat.div_add_mod p w; have hpr : w * r = p := by dsimp only [r]; omega
  have hqw : q % w = 0 := by
    have : q = w * (k - r) := by
      have : r ≤ k := by nlinarith only [hpr, hsumb, hpqs, hq4, hw3]
      have : w * k = w * r + w * (k - r) := by
        have hk_e : k = r + (k - r) := by omega
        conv_lhs => rw [hk_e, mul_add]
      omega
    rw [this, Nat.mul_mod_right]
  have hdiv_q := Nat.div_add_mod q w; have hqu : w * u = q := by dsimp only [u]; omega
  have hr1 : 1 ≤ r := by nlinarith only [hpr, hq4, hqp]
  have hu1 : 1 ≤ u := by nlinarith only [hqu, hq4]
  have hru : r + u = k := by nlinarith only [hpr, hqu, hsumb, hpqs, hw3]
  set k_low := p - r - 2 * h
  set kc := max k_low (gcMinK Lc2 v p)
  have hk_low_leL : k_low ≤ Lc2.length := by
    have hu_le_q : u ≤ q := by nlinarith only [hqu, hw3]
    have hqu_sub : q - u + u = q := by omega
    have h3_qu : 3 ≤ q - u := by
      by_cases hw4 : 4 ≤ w
      · nlinarith only [hqu, hw4, hu1, hqu_sub]
      · have : 2 ≤ u := by nlinarith only [hqu, hq4, hw3, hw4]
        nlinarith only [hqu, hw3, this, hqu_sub]
    omega
  have hkc_leL : kc ≤ Lc2.length := max_le hk_low_leL (le_trans hlo_ub (min_le_left _ _))
  have hkc_hi : kc ≤ p - r - 3 := max_le (by omega) (le_trans hlo_ub (min_le_right _ _))
  have hcm2 := gcMinK_spec (L := Lc2) (w := v) (t := p) (by omega)
  have hmx_kc : p + 1 - v ≤ maxSum Lc2 kc := by
    have hmono : maxSum Lc2 (gcMinK Lc2 v p) ≤ maxSum Lc2 kc := maxSum_mono Lc2 (le_max_right k_low (gcMinK Lc2 v p))
    have := hcm2.2.1; omega
  have hmn_kc : minSum Lc2 kc ≤ p - 1 := by
    by_cases hkc_e : kc = k_low
    · rw [hkc_e]; rcases hmin_low with h1 | ⟨_, h2, _⟩ <;> omega
    · have hkc_g : kc = gcMinK Lc2 v p := by dsimp only [kc] at hkc_e ⊢; omega
      have hprev := hcm2.2.2 (kc - 1) (by omega)
      have hstep := h2_minSum_le_maxSum_pred_add_head hsc2 (by omega) hkc_leL
      have hhd_le : Lc2[0]'(by omega) ≤ v - 1 := by
        rcases hnot_all2 with hnil | ⟨y, hy, hlt⟩
        · simp [hnil] at hkc_leL; omega
        · rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
          have := list_getElem_mono_of_pairwise hsc2 (Nat.zero_le i) hi; omega
      omega
  by_cases hpar2 : (p - 2 - r - kc) % 2 = 0
  · have hkc_hi2 : if w = 3 then kc ≤ p - 2 - r else kc ≤ p - 4 - r := by
      clear * - hkc_hi hpar2; split_ifs <;> omega
    by_cases hw3e : w = 3
    · by_cases hmx2 : p + 2 - v ≤ maxSum Lc2 kc
      · exact h3_A1_m1_opWB_b_opt2 hq4 hqp hpqs hw3 hv3 hwv7 hy0_3 hpr hqu hr1 hu1 hru hsc2 hcp2 hgc2
          hsumc2 hcard2 (le_max_left _ _) hkc_leL hpar2 hkc_hi2 hmn_kc (by rw [if_pos hw3e]; exact hmx2)
      · have hmn3 : minSum Lc2 kc ≤ p - 3 := by
          have h1' := minSum_le_maxSum hsc2 hkc_leL; clear * - h1' hmx2 hv3 hwv7 hw3e hq4 hqp; omega
        exact h3_A1_m1_opWB_b_opt1 hq4 hqp hpqs hw3 hv3 hy0_3 hpr hqu hr1 hu1 hru hsc2 hcp2 hgc2
          hsumc2 hcard2 (le_max_left k_low (gcMinK Lc2 v p)) hkc_leL hpar2 hkc_hi2 hmn3
          (le_trans (by clear * - hv3; omega : p - v ≤ p + 1 - v) hmx_kc)
    · exact h3_A1_m1_opWB_b_opt2 hq4 hqp hpqs hw3 hv3 hwv7 hy0_3 hpr hqu hr1 hu1 hru hsc2 hcp2 hgc2
        hsumc2 hcard2 (le_max_left _ _) hkc_leL hpar2 hkc_hi2 hmn_kc (by rw [if_neg hw3e]; exact hmx_kc)
  · have hpar3 : (p - 3 - r - kc) % 2 = 0 := by clear * - hpar2 hkc_hi; omega
    by_cases hmn2 : minSum Lc2 kc ≤ p - 2
    · exact h3_A1_m1_opWB_b_opt3 hq4 hqp hpqs hw3 hv3 hy0_3 hpr hqu hr1 hu1 hru hsc2 hcp2 hgc2
        hsumc2 hcard2 (by have h1' := le_max_left k_low (gcMinK Lc2 v p); dsimp only [k_low] at h1'; clear * - h1' hpar2; omega)
        hkc_leL hpar3 (by clear * - hkc_hi; omega) hmn2 hmx_kc
    · have hkc_pos : 1 ≤ kc := by
        by_contra h0; have h0e : kc = 0 := by clear * - h0; omega
        rw [h0e] at hmn2; simp only [minSum, List.take_zero, List.sum_nil] at hmn2; clear * - hmn2; omega
      have hkc_gt : k_low < kc := by
        by_contra hle
        have hke : kc = k_low := by have h1' := le_max_left k_low (gcMinK Lc2 v p); clear * - hle h1'; omega
        rw [hke] at hpar2 hkc_pos; dsimp only [k_low] at hpar2 hkc_pos; clear * - hpar2 hkc_pos hh2; omega
      have hkc_g : kc = gcMinK Lc2 v p := by
        dsimp only [kc] at hkc_gt ⊢; rcases max_cases k_low (gcMinK Lc2 v p) with ⟨h, _⟩ | ⟨h, _⟩
        · clear * - h hkc_gt; omega
        · exact h
      have hprev := hcm2.2.2 (kc - 1) (by clear * - hkc_g hkc_pos; omega)
      have hmn_p : minSum Lc2 (kc - 1) ≤ p - 3 := by
        have h1' := minSum_le_maxSum hsc2 (show kc - 1 ≤ Lc2.length by clear * - hkc_leL; omega)
        clear * - h1' hprev hv3 hq4 hqp; omega
      have hmx_lo : p - v ≤ maxSum Lc2 (kc - 1) := by
        have hstep := h2_minSum_le_maxSum_pred_add_head hsc2 hkc_pos hkc_leL
        have hhd_le : Lc2[0]'(by clear * - hkc_pos hkc_leL; omega) ≤ v - 1 := by
          rcases hnot_all2 with hnil | ⟨y, hy, hlt⟩
          · simp [hnil] at hkc_leL; clear * - hkc_pos hkc_leL; omega
          · rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
            have h1' := list_getElem_mono_of_pairwise hsc2 (Nat.zero_le i) hi; clear * - h1' hlt; omega
        clear * - hstep hhd_le hmn2 hv3 hq4 hqp; omega
      have hk_lo' : p - r - 2 * h ≤ kc - 1 := by clear * - hkc_gt; dsimp only [k_low] at hkc_gt; omega
      have hk_L' : kc - 1 ≤ Lc2.length := by clear * - hkc_leL; omega
      have hk_par' : (p - 2 - r - (kc - 1)) % 2 = 0 := by clear * - hpar3 hkc_hi hkc_pos; omega
      have hk_hi' : if w = 3 then kc - 1 ≤ p - 2 - r else kc - 1 ≤ p - 4 - r := by clear * - hkc_hi hkc_pos; split_ifs <;> omega
      exact h3_A1_m1_opWB_b_opt1 hq4 hqp hpqs hw3 hv3 hy0_3 hpr hqu hr1 hu1 hru hsc2 hcp2 hgc2
        hsumc2 hcard2 hk_lo' hk_L' hk_par' hk_hi' hmn_p hmx_lo

/-- Subcase `div_r3ge2` with `k = 2` (`p = q = w, s = 1, 3 ≤ y0`): closed directly by `h3_A1_m1_opWB_b_run`. -/
private lemma h3_A1_m1_div_r3ge2_k2 {Lc : List ℕ} {d h w v : ℕ}
    (hh2 : 2 ≤ h) (hw4 : 4 ≤ w) (hd_e : 2 * w + 1 = d)
    (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hsc : Lc.Pairwise (· ≤ ·)) (hcp : ∀ y ∈ Lc, 1 ≤ y) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hcmid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v) (hgc : maxGapOk (v - 2) Lc)
    (hsumc : v + Lc.sum = d) (hcard : 3 + (Lc.length + 1) + 2 * h = 2 * w)
    (hLc_ne : Lc ≠ []) (hy0_3 : 3 ≤ Lc[Lc.length - 1]'(by have := List.length_pos_of_ne_nil hLc_ne; omega)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = w ::ₘ w ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate 2 w + Multiset.replicate 1 1 ∧
      fullCycleType z = v ::ₘ (Lc : Multiset ℕ) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLc_pos : 0 < Lc.length := List.length_pos_of_ne_nil hLc_ne
  set y0 := Lc[Lc.length - 1]'(by omega)
  set Lc2 := Lc.dropLast
  have hLc_sp : Lc = Lc2 ++ [y0] := by
    dsimp only [Lc2, y0]; exact (List.dropLast_append_getLast hLc_ne).symm.trans (by simp [List.getLast_eq_getElem])
  have hLc2_len : Lc2.length + 1 = Lc.length := by have := congrArg List.length hLc_sp; simp at this; omega
  have hLc2_sum : Lc2.sum + y0 = Lc.sum := by have := congrArg List.sum hLc_sp; simp at this; omega
  have hsc2 : Lc2.Pairwise (· ≤ ·) := (List.pairwise_append.mp (hLc_sp ▸ hsc)).1
  have hcp2 : ∀ y ∈ Lc2, 1 ≤ y := fun y hy => hcp y (by rw [hLc_sp]; exact List.mem_append_left _ hy)
  have hcle2 : ∀ y ∈ Lc2, y ≤ v := fun y hy => hcle y (by rw [hLc_sp]; exact List.mem_append_left _ hy)
  have hgc2 : maxGapOk (v - 2) Lc2 := by
    intro i hi; have h1 := hgc i (by omega)
    have hget : ∀ j (hj : j < Lc2.length), Lc[j]'(by omega) = Lc2[j]'hj := fun j hj => by
      conv_lhs => simp only [hLc_sp]; rw [List.getElem_append_left hj]
    rwa [hget i (by omega), hget (i + 1) hi] at h1
  have hy0_le_v : y0 ≤ v := hcle y0 (List.getElem_mem _)
  have hy0_le_w : y0 ≤ w := by omega
  have hw5 : 5 ≤ w := by omega
  have hww : w / w = 1 := Nat.div_self (by omega)
  have hlo_ub : gcMinK Lc2 v w ≤ min Lc2.length (w - w / w - 3) := by
    rw [hww]
    have h1 := (gcMinK_spec (L := Lc2) (w := v) (t := w) (by omega)).1
    refine le_min h1 ?_
    by_contra hgt; push Not at hgt
    have hlt := (gcMinK_spec (L := Lc2) (w := v) (t := w) (by omega)).2.2 (w - 4) hgt
    have hge1 : w - 4 ≤ maxSum Lc2 (w - 4) := by
      have := list_sum_ge_length_mul (L := Lc2.drop (Lc2.length - (w - 4))) (m := 1)
        (fun x hx => hcp2 x (List.mem_of_mem_drop hx))
      unfold maxSum; simp only [List.length_drop, show Lc2.length - (Lc2.length - (w - 4)) = w - 4 by omega] at this
      omega
    have hv34 : v = 3 ∨ v = 4 := by omega
    rcases hv34 with rfl | rfl
    · have h2_in : ∃ y ∈ Lc2, 2 ≤ y := by
        rcases hcmid with ⟨y, hy, hy2, hyv⟩
        rw [hLc_sp] at hy; rcases List.mem_append.mp hy with h1' | h2'
        · exact ⟨y, h1', hy2⟩
        · simp at h2'; omega
      have hge_2 : w - 3 ≤ maxSum Lc2 (w - 4) := by
        rcases h2_in with ⟨y, hy, hy2⟩
        have hlast : 2 ≤ Lc2[Lc2.length - 1]'(by omega) := by
          rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
          exact le_trans hy2 (list_getElem_mono_of_pairwise hsc2 (by omega) (by omega))
        have hge := h3_maxSum_ge_last_add (L := Lc2) (k := w - 4) (m := 1) (by omega) (by omega)
          (fun x hx => hcp2 x (List.mem_of_mem_drop hx))
        omega
      have hmax_le : maxSum Lc2 (w - 4) = w - 3 := by omega
      -- With v = 3 and maxSum Lc2 (w - 4) = w - 3, Lc2 has at most one element >= 2, giving a genus contradiction.
      have h2_cnt : Lc2.sum ≤ Lc2.length + 1 := by
        have hcompl := minSum_add_maxSum_compl Lc2 (show Lc2.length - (w - 4) ≤ Lc2.length by omega)
        rw [show Lc2.length - (Lc2.length - (w - 4)) = w - 4 by omega] at hcompl
        have hall1 : ∀ x ∈ Lc2.take (Lc2.length - (w - 4)), x = 1 := fun x hx => by
          by_contra hne; have hx2 : 2 ≤ x := by have := hcp2 x (List.mem_of_mem_take hx); omega
          have hge2 : ∀ z ∈ Lc2.drop (Lc2.length - (w - 4)), 2 ≤ z := fun z hz => by
            rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
            rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
            rw [List.getElem_take] at hx2; rw [List.getElem_drop]
            exact le_trans hx2 (list_getElem_mono_of_pairwise hsc2 (by simp at hi; omega) (by simp at hj; omega))
          have := list_sum_ge_length_mul (L := Lc2.drop (Lc2.length - (w - 4))) (m := 2) hge2
          unfold maxSum at hmax_le; simp only [List.length_drop, show Lc2.length - (Lc2.length - (w - 4)) = w - 4 by omega] at this
          omega
        have hmn1 : minSum Lc2 (Lc2.length - (w - 4)) = Lc2.length - (w - 4) := by
          unfold minSum
          have h1' := list_sum_le_length_mul (L := Lc2.take (Lc2.length - (w - 4))) (a := 1) (fun x hx => by rw [hall1 x hx])
          have h2' := list_sum_ge_length_mul (L := Lc2.take (Lc2.length - (w - 4))) (m := 1) (fun x hx => by rw [hall1 x hx])
          simp only [List.length_take, min_eq_left (by omega : Lc2.length - (w - 4) ≤ Lc2.length)] at h1' h2'
          omega
        omega
      omega
    · -- v = 4: maxSum Lc2 (w - 4) = w - 4 => all of Lc2 is 1, so Lc2.sum = Lc2.length = 2*w - 5 - 2*h,
      -- while y0 <= 4 gives Lc2.sum >= 2*w - 7 => h = 2, y0 = 4 -> contradicts hcmid!
      have hmax_e : maxSum Lc2 (w - 4) = w - 4 := by omega
      have hall1 : ∀ y ∈ Lc2, y = 1 := fun y hy => by
        by_contra hne; have hy2 : 2 ≤ y := by have := hcp2 y hy; omega
        have hlast : 2 ≤ Lc2[Lc2.length - 1]'(by omega) := by
          rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
          exact le_trans hy2 (list_getElem_mono_of_pairwise hsc2 (by omega) (by omega))
        have hge := h3_maxSum_ge_last_add (L := Lc2) (k := w - 4) (m := 1) (by omega) (by omega)
          (fun x hx => hcp2 x (List.mem_of_mem_drop hx))
        omega
      have hsum1 : Lc2.sum = Lc2.length := by
        have h1' := list_sum_le_length_mul (L := Lc2) (a := 1) (fun x hx => by rw [hall1 x hx])
        have h2' := list_sum_ge_length_mul (L := Lc2) (m := 1) (fun x hx => by rw [hall1 x hx])
        omega
      rcases hcmid with ⟨y, hy, hy2, hyv⟩
      rw [hLc_sp] at hy; rcases List.mem_append.mp hy with h1' | h2'
      · have := hall1 y h1'; omega
      · simp at h2'; omega
  have hmin_low : minSum Lc2 (w - w / w - 2 * h) ≤ w - 2 := by
    rw [hww]
    by_cases h0 : w - 1 - 2 * h = 0
    · rw [h0]; simp [minSum]
    · have hcompl := minSum_add_maxSum_compl Lc2 (show w - 1 - 2 * h ≤ Lc2.length by omega)
      rw [show Lc2.length - (w - 1 - 2 * h) = w - 4 by omega] at hcompl
      by_cases hvy7 : 7 ≤ v + y0
      · have hge1 := list_sum_ge_length_mul (L := Lc2.drop (Lc2.length - (w - 4))) (m := 1)
          (fun x hx => hcp2 x (List.mem_of_mem_drop hx))
        unfold maxSum at hcompl; simp only [List.length_drop, show Lc2.length - (Lc2.length - (w - 4)) = w - 4 by omega] at hge1
        omega
      · have hv3y3 : v = 3 ∧ y0 = 3 := by omega
        rcases hv3y3 with ⟨rfl, hy3⟩
        rcases hcmid with ⟨y, hy, hy2, hyv⟩
        have hy_in : y ∈ Lc2 := by
          rw [hLc_sp] at hy; rcases List.mem_append.mp hy with h1' | h2'
          · exact h1'
          · simp at h2'; omega
        have hlast : 2 ≤ Lc2[Lc2.length - 1]'(by omega) := by
          rcases List.mem_iff_getElem.mp hy_in with ⟨i, hi, rfl⟩
          exact le_trans hy2 (list_getElem_mono_of_pairwise hsc2 (by omega) (by omega))
        have hge := h3_maxSum_ge_last_add (L := Lc2) (k := w - 4) (m := 1) (by omega) (by omega)
          (fun x hx => hcp2 x (List.mem_of_mem_drop hx))
        omega
  have hnot_all2 : Lc2 = [] ∨ ∃ y ∈ Lc2, y < v := by
    by_cases hy0_lt : y0 < v
    · cases h2 : Lc2 with
      | nil => exact Or.inl rfl
      | cons a tl =>
        right; refine ⟨a, List.mem_cons_self, ?_⟩
        have ha_le : a ≤ y0 :=
          (List.pairwise_append.mp (hLc_sp ▸ hsc)).2.2 a (by rw [h2]; exact List.mem_cons_self) y0 (by simp)
        omega
    · rcases hcmid with ⟨y, hy, _, hyv⟩
      rw [hLc_sp] at hy; rcases List.mem_append.mp hy with h1' | h2'
      · exact Or.inr ⟨y, h1', hyv⟩
      · simp at h2'; omega
  have hcz : v ::ₘ y0 ::ₘ (Lc2 : Multiset ℕ) = v ::ₘ (Lc : Multiset ℕ) := by
    rw [hLc_sp, ← Multiset.coe_add, add_comm]; change v ::ₘ y0 ::ₘ (Lc2 : Multiset ℕ) = v ::ₘ ((y0 ::ₘ (0 : Multiset ℕ)) + (Lc2 : Multiset ℕ)); rw [Multiset.cons_add, zero_add]
  exact h2_real_cast rfl rfl rfl hcz
    (h3_A1_m1_opWB_b_run hh2 hw4 le_rfl (by omega) (by omega) le_rfl hv3 hwv7 (by omega) (Nat.mod_self w)
      hy0_3 hy0_le_v hy0_le_w hsc2 hcp2 hcle2 hnot_all2 hgc2 (by omega) (by omega) hlo_ub (Or.inl hmin_low))

/-- Subcase `div_r3ge2` with `y0 > q` (`3 ≤ k`, after `Mode A` failed so `hi_c ≤ p - p / w - 3`):
    closed-form `opWB_c` (swapped `r2_lift_opWB`) at `kc = min Lc2.length (p - p / w - 3)`. -/
private lemma h3_A1_m1_div_r3ge2_opWB_c {Lc2 : List ℕ} {d h p q w k v y0 : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpqs : p + q + 1 = d)
    (hw3 : 3 ≤ w) (hk3 : 3 ≤ k) (hv3 : 3 ≤ v) (_hwv7 : 7 ≤ w + v)
    (hsumb : w * k + 1 = d) (hpw : p % w = 0)
    (hy0_gt_q : q < y0) (hy0_le_v : y0 ≤ v)
    (hsc2 : Lc2.Pairwise (· ≤ ·)) (hcp2 : ∀ y ∈ Lc2, 1 ≤ y) (_hcle2 : ∀ y ∈ Lc2, y ≤ v)
    (_hnot_all2 : Lc2 = [] ∨ ∃ y ∈ Lc2, y < v)
    (hgc2 : maxGapOk (v - 2) Lc2) (hsumc2 : v + y0 + Lc2.sum = d)
    (hcard2 : (k + 1) + (Lc2.length + 2) + 2 * h = p + q)
    (hmax_hi : p - p / w - 3 ≤ Lc2.length → p + 4 - y0 - v ≤ maxSum Lc2 (p - p / w - 3)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = v ::ₘ y0 ::ₘ (Lc2 : Multiset ℕ) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set r := p / w; set u := q / w
  have hdiv_p := Nat.div_add_mod p w; have hpr : w * r = p := by dsimp only [r]; omega
  have hqw : q % w = 0 := by
    have : q = w * (k - r) := by
      have : r ≤ k := by nlinarith only [hpr, hsumb, hpqs, hq4, hw3]
      have : w * k = w * r + w * (k - r) := by
        have hk_e : k = r + (k - r) := by omega
        conv_lhs => rw [hk_e, mul_add]
      omega
    rw [this, Nat.mul_mod_right]
  have hdiv_q := Nat.div_add_mod q w; have hqu : w * u = q := by dsimp only [u]; omega
  have hr2 : 2 ≤ r := by nlinarith only [hpr, hqu, hsumb, hpqs, hq4, hqp, hk3, hw3]
  have hu1 : 1 ≤ u := by nlinarith only [hqu, hq4]
  have hru : r + u = k := by nlinarith only [hpr, hqu, hsumb, hpqs, hw3]
  have hy0_lt_p : y0 ≤ p - 1 := by
    have h1 : 2 * y0 ≤ p + q + 1 := by omega
    have hq_le : q + w ≤ p := by
      by_contra hgt; have : u = r := by nlinarith only [hpr, hqu, hqp, hgt, hw3]
      have : q = p := by nlinarith only [hpr, hqu, this]
      omega
    omega
  have hLc2_sum_le : Lc2.sum ≤ p - y0 := by omega
  have hLc2_len : Lc2.length = p + q - k - 2 * h - 3 := by omega
  -- Helper: run Option 1 (d1 = p, b1' = w^(r-1) + {1}, b2' = w^(u-1), w1 = w - 1, w2 = 1, h1 in [0, h - 2])
  have run_c1 : ∀ kc1, p - r + 1 - 2 * h ≤ kc1 → kc1 ≤ Lc2.length →
      (p - 3 - r - kc1) % 2 = 0 → kc1 ≤ p - 3 - r →
      p + 4 - y0 - v ≤ maxSum Lc2 kc1 →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
        fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
        fullCycleType z = v ::ₘ y0 ::ₘ (Lc2 : Multiset ℕ) ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro kc1 hk_lo hk_L hk_par hk_hi hmx
    have hpr_ge : 3 * r ≤ p := by nlinarith only [hpr, hw3]
    have hqu_ge : 3 * u ≤ q := by nlinarith only [hqu, hw3]
    set h1 := (p - 3 - r - kc1) / 2
    have hmn : minSum Lc2 kc1 ≤ p + 1 - y0 := by have := minSum_add_maxSum_compl Lc2 hk_L; omega
    have hA_le_B : p + 4 - y0 - v ≤ p + 1 - y0 := by omega
    rcases discrete_ivt_sorted hsc2 hgc2 hk_L hA_le_B hmn hmx
        (if hv_p : y0 + v ≤ p + 4 then Or.inr (Or.inr (by omega)) else Or.inl (by omega)) with
      ⟨c₁, c₂, hc_eq, hc1_c, hc1_lo, hc1_hi⟩
    clear hsc2 hgc2 hmn hmx hA_le_B
    set v1 := p - (y0 - 2) - c₁.sum; set v2 := v - v1
    set b₁ : Multiset ℕ := Multiset.replicate (r - 1) w + {1}
    set b₂ : Multiset ℕ := Multiset.replicate (u - 1) w
    have hc1p : ∀ y ∈ ((y0 - 2) ::ₘ c₁), 0 < y := fun y hy => by
      rcases Multiset.mem_cons.mp hy with rfl | hy'
      · omega
      · have := hcp2 y (Multiset.mem_coe.mp (by rw [hc_eq]; exact Multiset.mem_add.mpr (Or.inl hy'))); omega
    have hc2p : ∀ y ∈ c₂, 0 < y := fun y hy => by have := hcp2 y (Multiset.mem_coe.mp (by rw [hc_eq]; exact Multiset.mem_add.mpr (Or.inr hy))); omega
    have hb1p : ∀ x ∈ b₁, 0 < x := fun x hx => by
      rcases Multiset.mem_add.mp hx with h1' | h2' <;> [rw [(Multiset.mem_replicate.mp h1').2]; rw [Multiset.mem_singleton.mp h2']] <;> omega
    have hb2p : ∀ x ∈ ((w - 2) ::ₘ b₂), 0 < x := fun x hx => by
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · omega
      · rw [(Multiset.mem_replicate.mp hx').2]; omega
    have hb1s : (w - 1) + b₁.sum = p := by
      simp only [b₁, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_singleton, smul_eq_mul]
      have := h3_pred_mul_add (a := r) (b := w) (by omega); rw [mul_comm r w] at this; omega
    have hb2s : 1 + ((w - 2) ::ₘ b₂).sum = q - 1 := by
      simp only [b₂, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
      have := h3_pred_mul_add (a := u) (b := w) hu1; rw [mul_comm u w] at this; omega
    have hc2s : v2 + c₂.sum = q - 1 := by
      have := congrArg Multiset.sum hc_eq; rw [Multiset.sum_coe, Multiset.sum_add] at this; omega
    have hc2_c : c₂.card = Lc2.length - kc1 := by
      have := congrArg Multiset.card hc_eq; rw [Multiset.coe_card, Multiset.card_add] at this; omega
    have hv1_1 : 1 ≤ v1 := by clear * - hc1_hi hy0_gt_q hy0_lt_p hq4 hqp; omega
    have hv2_1 : 1 ≤ v2 := by clear * - hc1_lo hc1_hi hy0_gt_q hy0_lt_p hv3 hq4 hqp; omega
    have hv2_2 : 2 ≤ v2 := by clear * - hc1_lo hc1_hi hy0_gt_q hy0_lt_p hv3 hq4 hqp; omega
    have hc1s : v1 + ((y0 - 2) ::ₘ c₁).sum = p := by
      simp only [Multiset.sum_cons]; clear * - hc1_hi hy0_gt_q hy0_lt_p hq4; omega
    have ht1 : HasR1Edge p (p - 1) (v1 ::ₘ (y0 - 2) ::ₘ c₁) ((w - 1) ::ₘ b₁) v1 (w - 1) := by
      by_cases h10 : h1 = 0
      · have hce : ((y0 - 2) ::ₘ c₁).card + b₁.card + 1 = p - 1 := by
          simp only [b₁, Multiset.card_add, Multiset.card_cons, Multiset.card_replicate, Multiset.card_singleton, hc1_c]
          clear * - h10 hk_par hk_hi hpr_ge hr2; dsimp only [h1] at h10; omega
        exact hasR1Edge_cast rfl hce (h2_hasR1Edge_h0_of_one (by clear * - hce hq4 hqp; omega) hv1_1
          (by clear * - hw3; omega) (by clear * - hw3 hv1_1; omega) hc1p hb1p hc1s hb1s (by clear * - hce hq4 hqp; omega)
          (Or.inr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self 1)))))
      · have hrh1 : (v1 ::ₘ (y0 - 2) ::ₘ c₁).card + ((w - 1) ::ₘ b₁).card + 2 * h1 = (p - 1) + 1 := by
          simp only [b₁, Multiset.card_add, Multiset.card_cons, Multiset.card_replicate, Multiset.card_singleton, hc1_c]
          clear * - hk_par hk_hi hpr_ge hr2; dsimp only [h1]; omega
        exact hasR1Edge_universal (h := h1) (by clear * - h10; omega) (by clear * - hq4 hqp; omega) (by clear * - hq4 hqp; omega)
          hv1_1 (by clear * - hw3; omega) (by clear * - hw3 hv1_1; omega) hc1p hb1p hc1s hb1s hrh1
    have ht2 : HasR1Edge (q - 1) (q - 1) (v2 ::ₘ c₂) (1 ::ₘ (w - 2) ::ₘ b₂) v2 1 := by
      have hrh2 : (v2 ::ₘ c₂).card + (1 ::ₘ (w - 2) ::ₘ b₂).card + 2 * (h - 1 - h1) = (q - 1) + 1 := by
        simp only [b₂, Multiset.card_cons, Multiset.card_replicate, hc2_c]
        clear * - hcard2 hru hu1 hr2 hk_par hk_lo hk_hi hpr_ge hk_L hq4; dsimp only [h1]; omega
      exact hasR1Edge_universal (h := h - 1 - h1) (by clear * - hk_par hk_lo hk_hi hpr_ge hr2 hh2; dsimp only [h1]; omega)
        (by clear * - hq4; omega) le_rfl hv2_1 le_rfl (by clear * - hv2_2; omega) hc2p hb2p hc2s hb2s hrh2
    clear hc1p hc2p hb1p hb2p hb1s hb2s hc1s hc2s hc2_c
    have hcz : (v1 + v2) ::ₘ ((y0 - 2) + 2) ::ₘ (c₁ + c₂) = v ::ₘ y0 ::ₘ (Lc2 : Multiset ℕ) := by
      rw [show v1 + v2 = v by dsimp only [v2]; clear * - hv2_1 hv3; omega,
        show (y0 - 2) + 2 = y0 by clear * - hy0_gt_q hq4; omega, ← hc_eq]
    have hby : ((w - 1) + 1) ::ₘ ((w - 2) + 2) ::ₘ (b₁ + b₂) = Multiset.replicate k w + Multiset.replicate 1 1 := by
      dsimp only [b₁, b₂]
      rw [show (w - 1) + 1 = w by clear * - hw3; omega, show (w - 2) + 2 = w by clear * - hw3; omega]
      conv_rhs => rw [show k = 1 + 1 + ((r - 1) + (u - 1)) by clear * - hru hr2 hu1; omega]
      simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; abel
    exact h2_swap_bc (h2_real_cast (by clear * - hpqs hq4 hqp; omega)
      (by rw [show p - 1 + 1 = p by clear * - hq4 hqp; omega, show q - 1 + 1 = q by clear * - hq4; omega,
        show (p - (p - 1)) + (q - 1 - (q - 1)) = 1 by clear * - hq4 hqp; omega]) hcz hby
      (r2_lift_opWB (by clear * - hq4 hqp; omega) (by clear * - hq4 hqp; omega) (by clear * - hq4; omega) le_rfl ht1 ht2))
  by_cases hL_ge : p - r - 3 ≤ Lc2.length
  · exact run_c1 (p - r - 3) (by clear * - hh2; omega) hL_ge (by clear * -; omega) (by clear * -; omega) (hmax_hi hL_ge)
  · -- Lc2.length < p - r - 3: take c1 = Lc2, c2 = 0!
    have hpr_ge : 3 * r ≤ p := by nlinarith only [hpr, hw3]
    have hqu_ge : 3 * u ≤ q := by nlinarith only [hqu, hw3]
    have hlow_le : p - r - 2 * h ≤ Lc2.length := by
      have hu_le_q : u ≤ q := by clear * - hqu_ge; omega
      have hqu_sub : q - u + u = q := by clear * - hu_le_q; omega
      have h3_qu : 3 ≤ q - u := by
        by_cases hw4 : 4 ≤ w
        · nlinarith only [hqu, hw4, hu1, hqu_sub]
        · have : 2 ≤ u := by nlinarith only [hqu, hq4, hw3, hw4]
          nlinarith only [hqu, hw3, this, hqu_sub]
      clear * - hLc2_len hru h3_qu hqu_sub hpr_ge hr2; omega
    by_cases hpar1 : (p - 3 - r - Lc2.length) % 2 = 0
    · exact run_c1 Lc2.length (by clear * - hlow_le hpar1 hL_ge hpr_ge hr2 hh2; omega) le_rfl hpar1
        (by clear * - hL_ge; omega) (by rw [h3_maxSum_length]; clear * - hsumc2 hpqs hy0_gt_q hq4 hqp; omega)
    · clear run_c1 hmax_hi hsc2 hgc2
      set h1 := (p - 2 - r - Lc2.length) / 2
      have hh1_1 : 1 ≤ h1 := by dsimp only [h1]; clear * - hL_ge hpar1 hpr_ge hr2; omega
      have hh1_le : h1 ≤ h - 1 := by dsimp only [h1]; clear * - hlow_le hL_ge hpar1 hpr_ge hr2 hh2; omega
      set v1 := p - 1 - (y0 - 2) - Lc2.sum; set v2 := v - v1
      have hv1_1 : 1 ≤ v1 := by dsimp only [v1]; clear * - hLc2_sum_le hy0_gt_q hy0_lt_p hq4; omega
      have hv2_2 : 2 ≤ v2 := by dsimp only [v2, v1]; clear * - hsumc2 hpqs hLc2_sum_le hy0_gt_q hy0_lt_p hq4; omega
      set b₁ : Multiset ℕ := Multiset.replicate (r - 1) w
      set b₂ : Multiset ℕ := Multiset.replicate (u - 1) w + {1}
      have hb1s : (w - 1) + b₁.sum = p - 1 := by
        simp only [b₁, Multiset.sum_replicate, smul_eq_mul]
        have h1' := h3_pred_mul_add (a := r) (b := w) (by clear * - hr2; omega)
        rw [mul_comm r w] at h1'; clear * - h1' hpr hw3 hq4 hqp; omega
      have hb2s : 1 + ((w - 2) ::ₘ b₂).sum = q := by
        simp only [b₂, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_singleton, smul_eq_mul]
        have h1' := h3_pred_mul_add (a := u) (b := w) hu1
        rw [mul_comm u w] at h1'; clear * - h1' hqu hw3 hq4; omega
      have hc1s : v1 + ((y0 - 2) ::ₘ (Lc2 : Multiset ℕ)).sum = p - 1 := by
        simp only [Multiset.sum_cons, Multiset.sum_coe]; dsimp only [v1]
        clear * - hLc2_sum_le hy0_gt_q hy0_lt_p hq4; omega
      have hc2s : v2 + (0 : Multiset ℕ).sum = q := by
        simp only [Multiset.sum_zero, add_zero]; dsimp only [v2, v1]
        clear * - hsumc2 hpqs hLc2_sum_le hy0_gt_q hy0_lt_p hq4; omega
      have ht1 : HasR1Edge (p - 1) (p - 1) (v1 ::ₘ (y0 - 2) ::ₘ (Lc2 : Multiset ℕ)) ((w - 1) ::ₘ b₁) v1 (w - 1) :=
        hasR1Edge_universal (h := h1) hh1_1 (by clear * - hq4 hqp; omega) le_rfl hv1_1
          (by clear * - hw3; omega) (by clear * - hw3 hv1_1; omega)
          (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h hy0_gt_q hq4; omega)
            (fun hy' => by have h1' := hcp2 y (Multiset.mem_coe.mp hy'); clear * - h1'; omega))
          (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; clear * - hw3; omega)
          hc1s hb1s (by
            simp only [b₁, Multiset.card_cons, Multiset.coe_card, Multiset.card_replicate]
            dsimp only [h1]; clear * - hL_ge hpar1 hpr_ge hr2; omega)
      have hb2p' : ∀ x ∈ ((w - 2) ::ₘ b₂), 0 < x := fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · clear * - hw3; omega
        · rcases Multiset.mem_add.mp hx' with h1' | h2'
          · rw [(Multiset.mem_replicate.mp h1').2]; clear * - hw3; omega
          · rw [Multiset.mem_singleton.mp h2']; omega
      have ht2 : HasR1Edge q (q - 1) (v2 ::ₘ (0 : Multiset ℕ)) (1 ::ₘ (w - 2) ::ₘ b₂) v2 1 := by
        by_cases h20 : h - 1 - h1 = 0
        · have hce : (0 : Multiset ℕ).card + ((w - 2) ::ₘ b₂).card + 1 = q - 1 := by
            simp only [b₂, Multiset.card_zero, Multiset.card_cons, Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton]
            dsimp only [h1] at h20; clear * - h20 hcard2 hru hr2 hu1 hL_ge hlow_le hpar1 hpr_ge hh2 hq4; omega
          exact hasR1Edge_cast rfl hce (h2_hasR1Edge_h0_of_one (by clear * - hce hq4; omega) (by clear * - hv2_2; omega) le_rfl
            (by clear * - hv2_2; omega) (fun y hy => by simp at hy) hb2p' hc2s hb2s (by clear * - hce hq4; omega)
            (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self 1))))))
        · exact hasR1Edge_universal (h := h - 1 - h1) (by clear * - h20; omega) (by clear * - hq4; omega)
            (by clear * - hq4; omega) (by clear * - hv2_2; omega) le_rfl (by clear * - hv2_2; omega)
            (fun y hy => by simp at hy) hb2p' hc2s hb2s (by
              simp only [b₂, Multiset.card_cons, Multiset.card_zero, Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton]
              dsimp only [h1] at h20 ⊢; clear * - h20 hcard2 hru hr2 hu1 hL_ge hpar1 hpr_ge hq4; omega)
      have hcz : (v1 + v2) ::ₘ ((y0 - 2) + 2) ::ₘ ((Lc2 : Multiset ℕ) + 0) = v ::ₘ y0 ::ₘ (Lc2 : Multiset ℕ) := by
        rw [show v1 + v2 = v by dsimp only [v2, v1]; clear * - hsumc2 hpqs hLc2_sum_le hy0_gt_q hy0_lt_p hq4; omega,
          show (y0 - 2) + 2 = y0 by clear * - hy0_gt_q hq4; omega, add_zero]
      have hby : ((w - 1) + 1) ::ₘ ((w - 2) + 2) ::ₘ (b₁ + b₂) = Multiset.replicate k w + Multiset.replicate 1 1 := by
        dsimp only [b₁, b₂]
        rw [show (w - 1) + 1 = w by clear * - hw3; omega, show (w - 2) + 2 = w by clear * - hw3; omega]
        conv_rhs => rw [show k = 1 + 1 + ((r - 1) + (u - 1)) by clear * - hru hr2 hu1; omega]
        simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; abel
      exact h2_swap_bc (h2_real_cast (by clear * - hpqs hq4 hqp; omega)
        (by rw [show p - 1 + 1 = p by clear * - hq4 hqp; omega, show q - 1 + 1 = q by clear * - hq4; omega,
          show (p - 1 - (p - 1)) + (q - (q - 1)) = 1 by clear * - hq4; omega]) hcz hby
        (r2_lift_opWB (by clear * - hq4 hqp; omega) le_rfl (by clear * - hq4; omega) (by clear * - hq4; omega) ht1 ht2))

/-- Helper for `h3_A1_m1_div_r3ge2`: Step 1 (`lo_c = p - p / w - 3`), closed by `Mode A` at `h1 = 1`. -/
private lemma h3_A1_m1_div_r3ge2_lo3 {Lc : List ℕ} {d h p q w k v : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpqs : p + q + 1 = d)
    (hw3 : 3 ≤ w) (hk3 : 3 ≤ k) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hsumb : w * k + 1 = d)
    (hsc : Lc.Pairwise (· ≤ ·)) (hcp : ∀ y ∈ Lc, 1 ≤ y) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hcmid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v) (hgc : maxGapOk (v - 2) Lc)
    (hsumc : v + Lc.sum = d) (hcard : (k + 1) + (Lc.length + 1) + 2 * h = p + q)
    (hpw : p % w = 0) (hLc_ne : Lc ≠ [])
    (hy0_3 : 3 ≤ Lc[Lc.length - 1]'(by have := List.length_pos_of_ne_nil hLc_ne; omega))
    (hlo3 : gcMinK Lc v p = p - p / w - 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = v ::ₘ (Lc : Multiset ℕ) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set r := p / w; set u := q / w
  have hdiv_p := Nat.div_add_mod p w; have hpr : w * r = p := by dsimp only [r]; omega
  have hqw : q % w = 0 := by
    have : q = w * (k - r) := by
      have : r ≤ k := by nlinarith only [hpr, hsumb, hpqs, hq4, hw3]
      have : w * k = w * r + w * (k - r) := by
        have hk_e : k = r + (k - r) := by omega
        conv_lhs => rw [hk_e, mul_add]
      omega
    rw [this, Nat.mul_mod_right]
  have hdiv_q := Nat.div_add_mod q w; have hqu : w * u = q := by dsimp only [u]; omega
  have hur : u ≤ r := by nlinarith only [hpr, hqu, hqp, hw3]
  have hr2 : 2 ≤ r := by nlinarith only [hpr, hqu, hsumb, hpqs, hq4, hqp, hk3, hw3]
  have hu1 : 1 ≤ u := by nlinarith only [hqu, hq4]
  have hru : r + u = k := by nlinarith only [hpr, hqu, hsumb, hpqs, hw3]
  have hpr_ge : 3 * r ≤ p := by nlinarith only [hpr, hw3]
  have hqu_ge : 3 * u ≤ q := by nlinarith only [hqu, hw3]
  set Lb := List.replicate 1 1 ++ List.replicate (k - 1) w
  have hex_p := h3_const1_m1_exact_le (w := w) (k := k) (t := p) hw3 (by omega) (by omega) (by omega)
  have hex_p1 := h3_const1_m1_exact_le (w := w) (k := k) (t := p + 1) hw3 (by omega) (by omega) (by omega)
  have hlo_b : gcMinK Lb w p = r := hex_p.1
  have hhi_b : gcMaxK Lb w (p + 1) = r := by
    change gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w (p + 1) = r
    rw [hex_p1.2]
    have : p + 1 - 2 = w * (r - 1) + (w - 1) := by
      have := h3_mul_pred_add (a := w) (b := r) (by omega); omega
    rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (show w - 1 < w by omega)]; omega
  set lo_c := gcMinK Lc v p; set hi_c := gcMaxK Lc v (p + 1)
  refine h3_A1_m1_modeA (rfl : Lb = _) hq4 hqp le_rfl hpqs hw3 (by omega) hv3 hwv7 hsumb hsc hcp hcle hcmid hgc hsumc hcard
    (h1 := 1) le_rfl (by omega) (by omega) (by omega)
    (by
      have hnot_all : Lc = [] ∨ ∃ y ∈ Lc, y < v := Or.inr (let ⟨y, hy, _, hlt⟩ := hcmid; ⟨y, hy, hlt⟩)
      have := le_trans (gcMinK_mono (by omega : p ≤ p + 1) (by omega))
        (gcMinK_le_gcMaxK hsc hcp hcle (by omega) (by omega) (by omega) hnot_all)
      omega)
    (by
      intro heq; left; by_contra hlt
      have hcM := (gcMaxK_spec (L := Lc) (w := v) (t := p + 1) (by omega) (by omega) (by omega)).2.1
      have hhd_le : Lc[0]'(List.length_pos_of_ne_nil hLc_ne) ≤ v - 1 := by
        rcases hcmid with ⟨y, hy, _, hlt'⟩
        rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
        have := list_getElem_mono_of_pairwise hsc (Nat.zero_le i) hi; omega
      have := h3_head_lt_rt_forces_gap (p := p) (s := 1) hsc hLc_ne hhd_le hv3 (by omega) le_rfl (by omega) (by omega)
      change lo_c + 1 ≤ hi_c at this
      change gcMaxK Lb w (p + 1) + hi_c = p - 1 - 2 * 1 at heq
      omega) ?_
  intro _; left; by_contra hlt
  change ¬ p ≤ maxSum Lc lo_c + (v - 2) at hlt
  have hcm := gcMinK_spec (L := Lc) (w := v) (t := p) (by omega)
  have hclt : maxSum Lc lo_c + (v - 1) = p := by have := hcm.2.1; change p ≤ maxSum Lc lo_c + (v - 1) at this; omega
  have hcompl := minSum_add_maxSum_compl Lc (show Lc.length - lo_c ≤ Lc.length by omega)
  rw [show Lc.length - (Lc.length - lo_c) = lo_c by omega] at hcompl
  have hmin_rem : minSum Lc (Lc.length - lo_c) = q := by omega
  have hlo_c_L : lo_c ≤ Lc.length := hcm.1
  have hlo3' : lo_c + r + 3 = p := by clear * - hlo3 hpr_ge hr2; omega
  have hrem_len : (Lc.length - lo_c) + u + 2 * h = q + 1 := by clear * - hcard hru hlo3' hlo_c_L hqu_ge hu1; omega
  have hlo_c_pos : 1 ≤ lo_c := by clear * - hlo3' hpr_ge hr2; omega
  have hgt : Lc.length - lo_c < minSum Lc (Lc.length - lo_c) := by clear * - hmin_rem hrem_len hh2 hu1 hq4; omega
  have hex2 : ∃ (i : ℕ) (hi : i < Lc.length - lo_c), 2 ≤ Lc[i]'(by clear * - hi; omega) := by
    by_contra hall1; push Not at hall1
    have hle1 := list_sum_le_length_mul (L := Lc.take (Lc.length - lo_c)) (a := 1) (fun x hx => by
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      rw [List.getElem_take]
      have hi' : i < Lc.length - lo_c := by simp only [List.length_take] at hi; clear * - hi; omega
      have := hall1 i hi'; clear * - this; omega)
    simp only [List.length_take, min_eq_left (Nat.sub_le Lc.length lo_c)] at hle1
    unfold minSum at hgt; clear * - hgt hle1; omega
  rcases hex2 with ⟨i0, hi0, h2i0⟩
  have hge2 : ∀ x ∈ Lc.drop (Lc.length - lo_c), 2 ≤ x := fun x hx => by
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    rw [List.getElem_drop]
    exact le_trans h2i0 (list_getElem_mono_of_pairwise hsc (by clear * - hi0; omega)
      (by simp only [List.length_drop] at hj; clear * - hj; omega))
  have hsp := List.take_append_drop (lo_c - 1) (Lc.drop (Lc.length - lo_c))
  have hs := congrArg List.sum hsp; rw [List.sum_append] at hs
  have hl : (Lc.drop (Lc.length - lo_c)).drop (lo_c - 1) = [Lc[Lc.length - 1]'(by clear * - hlo_c_pos hlo_c_L; omega)] := by
    rw [List.drop_drop, show Lc.length - lo_c + (lo_c - 1) = Lc.length - 1 by clear * - hlo_c_pos hlo_c_L; omega,
      List.drop_eq_getElem_cons (by clear * - hlo_c_pos hlo_c_L; omega),
      List.drop_of_length_le (by clear * - hlo_c_pos hlo_c_L; omega)]
  have ht2 := list_sum_ge_length_mul (L := (Lc.drop (Lc.length - lo_c)).take (lo_c - 1)) (m := 2)
    (fun x hx => hge2 x (List.mem_of_mem_take hx))
  simp only [List.length_take, List.length_drop,
    min_eq_left (by clear * - hlo_c_pos hlo_c_L; omega : lo_c - 1 ≤ Lc.length - (Lc.length - lo_c))] at ht2
  unfold maxSum at hclt; rw [hl, List.sum_singleton] at hs
  have hbound : (w - 2) * r + v ≤ 6 := by
    have hmul2 := h3_pred2_mul_add (a := w) (b := r) (by clear * - hw3; omega)
    have hclt' : (Lc.drop (Lc.length - lo_c)).sum + v = p + 1 := by clear * - hclt hv3; omega
    clear * - hmul2 hclt' hs ht2 hy0_3 hlo3' hpr hlo_c_pos; omega
  have hw3r2v4 : w = 3 ∧ r = 2 ∧ v = 4 := by
    have hw3e : w = 3 := by
      by_contra hne; have hw4 : 4 ≤ w := by clear * - hw3 hne; omega
      have h1' : 2 * 2 ≤ (w - 2) * r := Nat.mul_le_mul (by clear * - hw4; omega) hr2
      clear * - h1' hbound hv3; omega
    subst hw3e; clear * - hbound hr2 hv3 hwv7; omega
  rcases hw3r2v4 with ⟨rfl, hr2e, rfl⟩
  have hu2 : u = 2 := by nlinarith only [hqu, hq4, hqp, hpr, hr2e]
  have hlen_rem : Lc.length - lo_c = 1 := by clear * - hrem_len hu2 hqu hh2; omega
  have hmn1 : minSum Lc 1 ≤ 4 := by
    unfold minSum; cases hL : Lc with
    | nil => exact absurd hL hLc_ne
    | cons a tl => simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
                   exact hcle a (by rw [hL]; exact List.mem_cons_self)
  rw [hlen_rem] at hmin_rem; clear * - hmin_rem hmn1 hqu hu2; omega

/-- Helper for `h3_A1_m1_div_r3ge2`: lower-endpoint bound `hmin_low` for `opWB_b_run` when `y0 ≤ q`. -/
private lemma h3_A1_m1_div_r3ge2_min_low {Lc Lc2 : List ℕ} {d h p q w k v y0 : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpqs : p + q + 1 = d)
    (hw3 : 3 ≤ w) (hk3 : 3 ≤ k) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hsumb : w * k + 1 = d) (hpw : p % w = 0)
    (hsc : Lc.Pairwise (· ≤ ·)) (hcp : ∀ y ∈ Lc, 1 ≤ y) (hsumc : v + Lc.sum = d)
    (hcard : (k + 1) + (Lc.length + 1) + 2 * h = p + q)
    (hLc_sp : Lc = Lc2 ++ [y0]) (hy0_3 : 3 ≤ y0) :
    minSum Lc2 (p - p / w - 2 * h) ≤ p - 2 ∨
      (p - p / w - 2 * h = Lc2.length ∧ minSum Lc2 (p - p / w - 2 * h) = p - 1 ∧ 4 ≤ w) := by
  set r := p / w; set u := q / w
  have hdiv_p := Nat.div_add_mod p w; have hpr : w * r = p := by dsimp only [r]; omega
  have hqw : q % w = 0 := by
    have : q = w * (k - r) := by
      have : r ≤ k := by nlinarith only [hpr, hsumb, hpqs, hq4, hw3]
      have : w * k = w * r + w * (k - r) := by
        have hk_e : k = r + (k - r) := by omega
        conv_lhs => rw [hk_e, mul_add]
      omega
    rw [this, Nat.mul_mod_right]
  have hdiv_q := Nat.div_add_mod q w; have hqu : w * u = q := by dsimp only [u]; omega
  have hr2 : 2 ≤ r := by nlinarith only [hpr, hqu, hsumb, hpqs, hq4, hqp, hk3, hw3]
  have hu1 : 1 ≤ u := by nlinarith only [hqu, hq4]
  have hru : r + u = k := by nlinarith only [hpr, hqu, hsumb, hpqs, hw3]
  have hpr_ge : 3 * r ≤ p := by nlinarith only [hpr, hw3]
  have hqu_ge : 3 * u ≤ q := by nlinarith only [hqu, hw3]
  have hLc2_len : Lc2.length + 1 = Lc.length := by have := congrArg List.length hLc_sp; simp at this; omega
  set Lb := List.replicate 1 1 ++ List.replicate (k - 1) w
  have hsb := sh_const1_list_pairwise 1 (k - 1) w (by clear * - hw3; omega)
  have hLb_s : Lb.sum + w = d := h3_const1_sum_add_w (by clear * - hk3; omega) hsumb
  have hex_p1 := h3_const1_m1_exact_le (w := w) (k := k) (t := p + 1) hw3 (by clear * - hk3; omega)
    (by clear * - hq4 hqp; omega) (by clear * - hsumb hpqs hq4; omega)
  have hhi_b : gcMaxK Lb w (p + 1) = r := by
    change gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w (p + 1) = r
    rw [hex_p1.2]
    have h1' : p + 1 - 2 = w * (r - 1) + (w - 1) := by
      have := h3_mul_pred_add (a := w) (b := r) (by clear * - hr2; omega); clear * - this hpr hw3 hq4 hqp; omega
    rw [h1', Nat.mul_add_div (by clear * - hw3; omega), Nat.div_eq_of_lt (show w - 1 < w by clear * - hw3; omega)]
    clear * - hr2; omega
  set hi_c := gcMaxK Lc v (p + 1)
  set k_low := p - r - 2 * h
  have hkl_leL : k_low ≤ Lc2.length := by
    have hu_le_q : u ≤ q := by clear * - hqu_ge; omega
    have hqu_sub : q - u + u = q := by clear * - hu_le_q; omega
    have h3_qu : 3 ≤ q - u := by
      by_cases hw4 : 4 ≤ w
      · nlinarith only [hqu, hw4, hu1, hqu_sub]
      · have : 2 ≤ u := by nlinarith only [hqu, hq4, hw3, hw4]
        nlinarith only [hqu, hw3, this, hqu_sub]
    dsimp only [k_low]; clear * - hcard hLc2_len hru hqu_sub h3_qu hpr_ge hr2; omega
  by_cases hle2 : minSum Lc2 k_low ≤ p - 2
  · exact Or.inl hle2
  · right
    have hk_low_pos : 1 ≤ k_low := by
      by_contra h0; have h0e : k_low = 0 := by clear * - h0; omega
      rw [h0e] at hle2; simp only [minSum, List.take_zero, List.sum_nil] at hle2; clear * - hle2; omega
    have hmn_e : minSum Lc k_low = minSum Lc2 k_low := by
      unfold minSum; rw [hLc_sp, List.take_append_of_le_length hkl_leL]
    have hhi_ge := h3_hi_p_ge_sub_2h hsb hsc (fun x hx => by rcases sh_const1_list_mem hx with rfl | rfl <;> (clear * - hw3; omega))
      hcp hw3 hv3 hh2 hq4 hqp le_rfl hpqs hLb_s (by clear * - hsumc; omega)
      (by simp only [List.length_append, List.length_replicate]; clear * - hcard hk3; omega)
    change p - 2 * h ≤ gcMaxK Lb w (p + 1) + hi_c at hhi_ge
    have hkl_le_hi : k_low ≤ hi_c := by dsimp only [k_low]; clear * - hhi_ge hhi_b; omega
    have hmn_le_p : minSum Lc k_low ≤ p := by
      have hM := gcMaxK_spec (L := Lc) (w := v) (t := p + 1) (by clear * - hv3; omega) (by clear * - hq4 hqp; omega)
        (by clear * - hsumc hpqs hq4 hv3; omega)
      have h1' := minSum_mono Lc hkl_le_hi; have h2' : minSum Lc hi_c + 1 ≤ p + 1 := hM.2.1; clear * - h1' h2'; omega
    have hcompl := minSum_add_maxSum_compl Lc (show k_low ≤ Lc.length by clear * - hkl_leL hLc2_len; omega)
    have hrem_len : Lc.length - k_low = q - u - 2 := by
      dsimp only [k_low] at hk_low_pos ⊢; clear * - hk_low_pos hcard hru hkl_leL hLc2_len hqu_ge hu1; omega
    have hrem_pos : 1 ≤ Lc.length - k_low := by clear * - hkl_leL hLc2_len; omega
    have hkl_lt : k_low < p - 1 := by dsimp only [k_low]; clear * - hpr_ge hr2 hh2; omega
    have hgt : k_low < minSum Lc k_low := by clear * - hkl_lt hle2 hmn_e; omega
    have hex2 : ∃ (i : ℕ) (hi : i < k_low), 2 ≤ Lc[i]'(by clear * - hi hkl_leL hLc2_len; omega) := by
      by_contra hall1; push Not at hall1
      have hle1 := list_sum_le_length_mul (L := Lc.take k_low) (a := 1) (fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        rw [List.getElem_take]
        have hi' : i < k_low := by simp only [List.length_take] at hi; clear * - hi; omega
        have := hall1 i hi'; clear * - this; omega)
      simp only [List.length_take, min_eq_left (by clear * - hkl_leL hLc2_len; omega : k_low ≤ Lc.length)] at hle1
      unfold minSum at hgt; clear * - hgt hle1; omega
    rcases hex2 with ⟨i0, hi0, h2i0⟩
    have hge2 : ∀ x ∈ Lc.drop k_low, 2 ≤ x := fun x hx => by
      rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
      rw [List.getElem_drop]
      exact le_trans h2i0 (list_getElem_mono_of_pairwise hsc (by clear * - hi0; omega)
        (by simp only [List.length_drop] at hj; clear * - hj; omega))
    have hsp := List.take_append_drop (Lc.length - k_low - 1) (Lc.drop k_low)
    have hs := congrArg List.sum hsp; rw [List.sum_append] at hs
    have hl : (Lc.drop k_low).drop (Lc.length - k_low - 1) = [y0] := by
      rw [List.drop_drop, show k_low + (Lc.length - k_low - 1) = Lc2.length by clear * - hrem_pos hkl_leL hLc2_len; omega,
        hLc_sp, List.drop_append, List.drop_length, Nat.sub_self, List.drop_zero, List.nil_append]
    have ht2 := list_sum_ge_length_mul (L := (Lc.drop k_low).take (Lc.length - k_low - 1)) (m := 2)
      (fun x hx => hge2 x (List.mem_of_mem_take hx))
    simp only [List.length_take, List.length_drop,
      min_eq_left (by clear * - hrem_pos; omega : Lc.length - k_low - 1 ≤ Lc.length - k_low)] at ht2
    unfold maxSum at hcompl; rw [show Lc.length - (Lc.length - k_low) = k_low by clear * - hkl_leL hLc2_len; omega] at hcompl
    rw [hl, List.sum_singleton] at hs
    have hmul2 := h3_pred2_mul_add (a := w) (b := u) (by clear * - hw3; omega)
    have hrem_len' : (Lc.length - k_low) + u + 2 = q := by
      have h1' : u + 2 ≤ q := by nlinarith only [hqu, hw3, hu1]
      clear * - hrem_len h1'; omega
    have hmn_e1 : minSum Lc2 k_low = p - 1 := by
      by_contra hne; have hmn_p : minSum Lc k_low = p := by clear * - hle2 hmn_e hmn_le_p hne; omega
      have hbd7 : (w - 2) * u + v + y0 ≤ 7 := by
        clear * - hmul2 hcompl hs ht2 hrem_len' hqu hmn_p hy0_3 hw3 hsumc hpqs hrem_pos; omega
      have h1' : 1 * (w - 2) ≤ (w - 2) * u := by rw [one_mul]; exact Nat.le_mul_of_pos_right _ hu1
      clear * - h1' hbd7 hwv7 hy0_3; omega
    have hbound8 : (w - 2) * u + v + y0 ≤ 8 := by
      clear * - hmul2 hcompl hs ht2 hrem_len' hqu hmn_e hmn_e1 hy0_3 hw3 hsumc hpqs hrem_pos; omega
    have hw4u1 : w = 4 ∧ u = 1 := by
      by_cases hw3e : w = 3
      · have hu2 : 2 ≤ u := by nlinarith only [hqu, hq4, hw3e]
        subst hw3e; clear * - hbound8 hu2 hv3 hwv7 hy0_3; omega
      · have hw4 : 4 ≤ w := by clear * - hw3 hw3e; omega
        have hw4e : w = 4 := by
          by_contra hne4; have hw5 : 5 ≤ w := by clear * - hw4 hne4; omega
          have h1' : 3 * 1 ≤ (w - 2) * u := Nat.mul_le_mul (by clear * - hw5; omega) hu1
          clear * - h1' hbound8 hv3 hy0_3; omega
        subst hw4e; clear * - hbound8 hu1 hv3 hy0_3; omega
    exact ⟨by rw [hw4u1.1, hw4u1.2] at hqu; clear * - hrem_len hLc2_len hqu hw4u1 hkl_leL; omega, hmn_e1, by clear * - hw4u1; omega⟩

/-- Subcase `A1_m1` divisible with `r_3(c) ≥ 2` (`s = 1 ∧ p % w = 0 ∧ 3 ≤ Lc.getLast`):
    dispatches `k = 2`, `Mode A`, `opWB_b` (`y0 ≤ q`), and `opWB_c` (`q < y0`). -/
private lemma h3_A1_m1_div_r3ge2 {Lc : List ℕ} {d h p q w k v : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpqs : p + q + 1 = d)
    (hw3 : 3 ≤ w) (hk2 : 2 ≤ k) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hsumb : w * k + 1 = d)
    (hsc : Lc.Pairwise (· ≤ ·)) (hcp : ∀ y ∈ Lc, 1 ≤ y) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hcmid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v) (hgc : maxGapOk (v - 2) Lc)
    (hsumc : v + Lc.sum = d) (hcard : (k + 1) + (Lc.length + 1) + 2 * h = p + q)
    (hpw : p % w = 0) (hLc_ne : Lc ≠ [])
    (hy0_3 : 3 ≤ Lc[Lc.length - 1]'(by have := List.length_pos_of_ne_nil hLc_ne; omega)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = v ::ₘ (Lc : Multiset ℕ) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set r := p / w; set u := q / w
  have hdiv_p := Nat.div_add_mod p w; have hpr : w * r = p := by dsimp only [r]; omega
  have hqw : q % w = 0 := by
    have : q = w * (k - r) := by
      have : r ≤ k := by nlinarith only [hpr, hsumb, hpqs, hq4, hw3]
      have : w * k = w * r + w * (k - r) := by
        have hk_e : k = r + (k - r) := by omega
        conv_lhs => rw [hk_e, mul_add]
      omega
    rw [this, Nat.mul_mod_right]
  have hdiv_q := Nat.div_add_mod q w; have hqu : w * u = q := by dsimp only [u]; omega
  have hr1 : 1 ≤ r := by nlinarith only [hpr, hq4, hqp]
  have hu1 : 1 ≤ u := by nlinarith only [hqu, hq4]
  have hru : r + u = k := by nlinarith only [hpr, hqu, hsumb, hpqs, hw3]
  by_cases hk2e : k = 2
  · subst hk2e
    have hpqw : p = w ∧ q = w := by
      have hr1u1 : r = 1 ∧ u = 1 := by omega
      exact ⟨by nlinarith only [hpr, hr1u1.1], by nlinarith only [hqu, hr1u1.2]⟩
    rcases hpqw with ⟨rfl, rfl⟩
    exact h3_A1_m1_div_r3ge2_k2 hh2 hq4 (by omega) hv3 hwv7 hsc hcp hcle hcmid hgc hsumc (by omega) hLc_ne hy0_3
  · have hk3 : 3 ≤ k := by omega
    have hur : u ≤ r := by nlinarith only [hpr, hqu, hqp, hw3]
    have hr2 : 2 ≤ r := by omega
    have hpr_ge : 3 * r ≤ p := by nlinarith only [hpr, hw3]
    have hqu_ge : 3 * u ≤ q := by nlinarith only [hqu, hw3]
    set Lb := List.replicate 1 1 ++ List.replicate (k - 1) w
    have hsb := sh_const1_list_pairwise 1 (k - 1) w (by omega)
    have hble : ∀ x ∈ Lb, x ≤ w := fun x hx => by rcases sh_const1_list_mem hx with rfl | rfl <;> omega
    have hLb_s : Lb.sum + w = d := h3_const1_sum_add_w (by omega) hsumb
    have hex_p := h3_const1_m1_exact_le (w := w) (k := k) (t := p) hw3 (by omega) (by omega) (by omega)
    have hex_p1 := h3_const1_m1_exact_le (w := w) (k := k) (t := p + 1) hw3 (by omega) (by omega) (by omega)
    have hlo_b : gcMinK Lb w p = r := hex_p.1
    have hhi_b : gcMaxK Lb w (p + 1) = r := by
      change gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) w) w (p + 1) = r
      rw [hex_p1.2]
      have : p + 1 - 2 = w * (r - 1) + (w - 1) := by
        have := h3_mul_pred_add (a := w) (b := r) hr1; omega
      rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (show w - 1 < w by omega)]; omega
    have hlo_le : gcMinK Lb w p + gcMinK Lc v p ≤ p - 3 :=
      h3_lo_p_le_sub3 hsb hsc hble hcle hw3 hv3 hh2 hq4 hqp le_rfl hpqs hLb_s (by omega) (by simp [Lb]; omega)
    set lo_c := gcMinK Lc v p; set hi_c := gcMaxK Lc v (p + 1)
    -- Step 1: If lo_c = p - r - 3 (so lo_p = p - 3), Mode A at h1 = 1 closes unconditionally!
    by_cases hlo3 : lo_c = p - r - 3
    · exact h3_A1_m1_div_r3ge2_lo3 hh2 hq4 hqp hpqs hw3 hk3 hv3 hwv7 hsumb hsc hcp hcle hcmid hgc hsumc hcard hpw hLc_ne hy0_3 hlo3
    -- Step 2: If p - r - 2 <= hi_c, Mode A at h1 = 1 is STRICT INTERIOR!
    · by_cases hhi_gt : p - r - 2 ≤ hi_c
      · exact h3_A1_m1_modeA (rfl : Lb = _) hq4 hqp le_rfl hpqs hw3 hk2 hv3 hwv7 hsumb hsc hcp hcle hcmid hgc hsumc hcard
          (h1 := 1) le_rfl (by clear * - hh2; omega) (by clear * - hq4 hqp; omega)
          (by change gcMinK Lb w p + lo_c ≤ p - 1 - 2 * 1; clear * - hlo_le hlo_b; omega)
          (by change p - 1 - 2 * 1 ≤ gcMaxK Lb w (p + 1) + hi_c; clear * - hhi_gt hhi_b hpr_ge hr2; omega)
          (by change gcMaxK Lb w (p + 1) + hi_c = p - 1 - 2 * 1 → _; clear * - hhi_gt hhi_b hpr_ge hr2; omega)
          (by change gcMinK Lb w p + lo_c = p - 1 - 2 * 1 → _; clear * - hlo_le hlo3 hlo_b hpr_ge hr2; omega)
      -- Step 3: hi_c <= p - r - 3! Unpack Lc = Lc2 ++ [y0] and dispatch y0 <= q vs q < y0!
      · have hhi_le : hi_c ≤ p - r - 3 := by omega
        set y0 := Lc[Lc.length - 1]'(by have := List.length_pos_of_ne_nil hLc_ne; omega)
        set Lc2 := Lc.dropLast
        have hLc_sp : Lc = Lc2 ++ [y0] := by
          dsimp only [Lc2, y0]; exact (List.dropLast_append_getLast hLc_ne).symm.trans (by simp [List.getLast_eq_getElem])
        have hLc2_len : Lc2.length + 1 = Lc.length := by have := congrArg List.length hLc_sp; simp at this; omega
        have hLc2_sum : Lc2.sum + y0 = Lc.sum := by have := congrArg List.sum hLc_sp; simp at this; omega
        have hsc2 : Lc2.Pairwise (· ≤ ·) := (List.pairwise_append.mp (hLc_sp ▸ hsc)).1
        have hcp2 : ∀ y ∈ Lc2, 1 ≤ y := fun y hy => hcp y (by rw [hLc_sp]; exact List.mem_append_left _ hy)
        have hcle2 : ∀ y ∈ Lc2, y ≤ v := fun y hy => hcle y (by rw [hLc_sp]; exact List.mem_append_left _ hy)
        have hgc2 : maxGapOk (v - 2) Lc2 := by
          intro i hi; have h1 := hgc i (by omega)
          have hget : ∀ j (hj : j < Lc2.length), Lc[j]'(by omega) = Lc2[j]'hj := fun j hj => by
            conv_lhs => simp only [hLc_sp]; rw [List.getElem_append_left hj]
          rwa [hget i (by omega), hget (i + 1) hi] at h1
        have hnot_all2 : Lc2 = [] ∨ ∃ y ∈ Lc2, y < v := by
          by_cases hy0_lt : y0 < v
          · cases h2 : Lc2 with
            | nil => exact Or.inl rfl
            | cons a tl =>
              right; refine ⟨a, List.mem_cons_self, ?_⟩
              have ha_le : a ≤ y0 := by
                have := (List.pairwise_append.mp (hLc_sp ▸ hsc)).2.2 a (by rw [h2]; exact List.mem_cons_self) y0 (by simp)
                exact this
              omega
          · rcases hcmid with ⟨y, hy, _, hyv⟩
            rw [hLc_sp] at hy; rcases List.mem_append.mp hy with h1' | h2'
            · exact Or.inr ⟨y, h1', hyv⟩
            · simp at h2'; omega
        have hy0_le_v : y0 ≤ v := hcle y0 (List.getElem_mem _)
        have hcz : v ::ₘ y0 ::ₘ (Lc2 : Multiset ℕ) = v ::ₘ (Lc : Multiset ℕ) := by
          rw [hLc_sp, ← Multiset.coe_add, add_comm]; change v ::ₘ y0 ::ₘ (Lc2 : Multiset ℕ) = v ::ₘ ((y0 ::ₘ (0 : Multiset ℕ)) + (Lc2 : Multiset ℕ)); rw [Multiset.cons_add, zero_add]
        by_cases hy0_le_q : y0 ≤ q
        · have hhi_Lc2_le : gcMaxK Lc2 v p ≤ hi_c := by
            have hM2 := gcMaxK_spec (L := Lc2) (w := v) (t := p) (by clear * - hv3; omega)
              (by clear * - hq4 hqp; omega) (by clear * - hLc2_sum hsumc hpqs hy0_le_q; omega)
            have hM := gcMaxK_spec (L := Lc) (w := v) (t := p + 1) (by clear * - hv3; omega)
              (by clear * - hq4 hqp; omega) (by clear * - hsumc hpqs hq4 hv3; omega)
            by_contra hgt; push Not at hgt
            have hbig := hM.2.2 (gcMaxK Lc2 v p) (by have := hM2.1; clear * - this hLc2_len; omega) hgt
            have hmn_e : minSum Lc (gcMaxK Lc2 v p) = minSum Lc2 (gcMaxK Lc2 v p) := by
              unfold minSum; rw [hLc_sp, List.take_append_of_le_length hM2.1]
            have h2 := hM2.2.1; clear * - hbig hmn_e h2; omega
          have hlo2_ub : gcMinK Lc2 v p ≤ min Lc2.length (p - r - 3) := by
            have h1 := gcMinK_le_gcMaxK (t := p) hsc2 hcp2 hcle2 (by clear * - hv3; omega) (by clear * - hq4 hqp; omega)
              (by clear * - hLc2_sum hsumc hpqs hy0_le_q hv3; omega) hnot_all2
            exact le_min (gcMinK_spec (L := Lc2) (w := v) (t := p) (by clear * - hLc2_sum hsumc hpqs hy0_le_q hv3; omega)).1
              (le_trans h1 (le_trans hhi_Lc2_le hhi_le))
          have hmin_low := h3_A1_m1_div_r3ge2_min_low hh2 hq4 hqp hpqs hw3 hk3 hv3 hwv7 hsumb hpw
            hsc hcp hsumc hcard hLc_sp hy0_3
          exact h2_real_cast rfl rfl rfl hcz
            (h3_A1_m1_opWB_b_run hh2 hq4 hqp hpqs hw3 hk2 hv3 hwv7 hsumb hpw hy0_3 hy0_le_v hy0_le_q
              hsc2 hcp2 hcle2 hnot_all2 hgc2 (by clear * - hLc2_sum hsumc; omega) (by clear * - hLc2_len hcard; omega) hlo2_ub hmin_low)
        · -- y0 > q: opWB_c!
          have hmax_hi : p - r - 3 ≤ Lc2.length → p + 4 - y0 - v ≤ maxSum Lc2 (p - r - 3) := by
            intro hleL
            by_cases ht0 : p + 3 ≤ y0
            · omega
            · have ht_pos : 1 ≤ p + 3 - y0 := by omega
              have ht_hi : p + 3 - y0 ≤ Lc2.sum + (v - 1) := by omega
              have hM := gcMaxK_spec (L := Lc) (w := v) (t := p + 1) (by omega) (by omega) (by omega)
              have hM2 := gcMaxK_spec (L := Lc2) (w := v) (t := p + 3 - y0) (by omega) ht_pos (by omega)
              have hM2_le : gcMaxK Lc2 v (p + 3 - y0) ≤ hi_c := by
                by_contra hgt; push Not at hgt
                have hbig := hM.2.2 (gcMaxK Lc2 v (p + 3 - y0)) (by omega) hgt
                have hmn_e : minSum Lc (gcMaxK Lc2 v (p + 3 - y0)) = minSum Lc2 (gcMaxK Lc2 v (p + 3 - y0)) := by
                  unfold minSum; rw [hLc_sp, List.take_append_of_le_length hM2.1]
                have := hM2.2.1; omega
              have h1 := gcMinK_le_gcMaxK hsc2 hcp2 hcle2 (by omega) ht_pos ht_hi hnot_all2
              have hcm2 := gcMinK_spec (L := Lc2) (w := v) (t := p + 3 - y0) ht_hi
              have := maxSum_mono Lc2 (le_trans h1 (le_trans hM2_le hhi_le))
              have := hcm2.2.1; omega
          exact h2_real_cast rfl rfl rfl hcz
            (h3_A1_m1_div_r3ge2_opWB_c hh2 hq4 hqp hpqs hw3 hk3 hv3 hwv7 hsumb hpw (by omega) hy0_le_v
              hsc2 hcp2 hcle2 hnot_all2 hgc2 (by omega) (by omega) hmax_hi)

/-- Helper for `h3_A1_m1_div_r3_1_w4`: Option W1 (`d1 = p, 1 ∈ b1, wb = 1 ∈ b2, w1 = 2, w2 = w - 2`). -/
private lemma h3_A1_m1_div_r3_1_w4_W1 {d h p q w k v c1 c2 r u kc1 : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpqs : p + q + 1 = d)
    (hw4 : 4 ≤ w) (hv3 : 3 ≤ v) (hc2_1 : 1 ≤ c2)
    (hsumc : v + c1 + 2 * c2 = d) (hcard : (k + 1) + (c1 + c2 + 1) + 2 * h = p + q)
    (hpr : w * r = p) (hqu : w * u = q) (hr1 : 1 ≤ r) (hu1 : 1 ≤ u) (hru : r + u = k)
    (hsc2 : (List.replicate c1 1 ++ List.replicate (c2 - 1) 2).Pairwise (· ≤ ·))
    (hgc2 : maxGapOk 1 (List.replicate c1 1 ++ List.replicate (c2 - 1) 2))
    (hcp2 : ∀ y ∈ (List.replicate c1 1 ++ List.replicate (c2 - 1) 2), 1 ≤ y)
    (hk_lo : p - r - 1 - 2 * h ≤ kc1)
    (hk_L : kc1 ≤ (List.replicate c1 1 ++ List.replicate (c2 - 1) 2).length)
    (hk_par : (p - 3 - r - kc1) % 2 = 0) (hk_hi : kc1 ≤ p - 3 - r)
    (hmn : minSum (List.replicate c1 1 ++ List.replicate (c2 - 1) 2) kc1 ≤ p - 1)
    (hmx : p + 1 - v ≤ maxSum (List.replicate c1 1 ++ List.replicate (c2 - 1) 2) kc1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = v ::ₘ (Multiset.replicate c1 1 + Multiset.replicate c2 2) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Lc2 := List.replicate c1 1 ++ List.replicate (c2 - 1) 2
  have hLc2_len : Lc2.length = c1 + (c2 - 1) := by simp [Lc2]
  have hLc2_sum : Lc2.sum = c1 + 2 * (c2 - 1) := by
    simp only [Lc2, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]; ring
  have hpr_ge : 4 * r ≤ p := by nlinarith only [hpr, hw4]
  have hqu_ge : 4 * u ≤ q := by nlinarith only [hqu, hw4]
  set h1 := (p - 3 - r - kc1) / 2
  rcases discrete_ivt_sorted hsc2 hgc2 hk_L (by omega : p + 1 - v ≤ p - 1) hmn hmx
      (if hv_p : v ≤ p + 1 then Or.inr (Or.inr (by omega)) else Or.inl (by omega)) with
    ⟨c₁, c₂, hc_eq, hc1_c, hc1_lo, hc1_hi⟩
  clear hsc2 hgc2 hmn hmx
  set v1 := p - c₁.sum; set v2 := v - v1
  set b₁ : Multiset ℕ := Multiset.replicate (r - 1) w + {1}
  set b₂ : Multiset ℕ := Multiset.replicate (u - 1) w
  have hb1p : ∀ x ∈ ((w - 3) ::ₘ b₁), 0 < x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · omega
    · rcases Multiset.mem_add.mp hx' with h1' | h2'
      · have := (Multiset.mem_replicate.mp h1').2; omega
      · have := Multiset.mem_singleton.mp h2'; omega
  have hb2p : ∀ x ∈ (1 ::ₘ b₂), 0 < x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · omega
    · rw [(Multiset.mem_replicate.mp hx').2]; omega
  have hc1p : ∀ y ∈ c₁, 0 < y := fun y hy => by
    have := hcp2 y (Multiset.mem_coe.mp (by rw [hc_eq]; exact Multiset.mem_add.mpr (Or.inl hy))); omega
  have hc2p : ∀ y ∈ c₂, 0 < y := fun y hy => by
    have := hcp2 y (Multiset.mem_coe.mp (by rw [hc_eq]; exact Multiset.mem_add.mpr (Or.inr hy))); omega
  have hb1s : 2 + ((w - 3) ::ₘ b₁).sum = p := by
    simp only [b₁, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_singleton, smul_eq_mul]
    have := h3_pred_mul_add (a := r) (b := w) hr1; rw [mul_comm r w] at this; omega
  have hb2s : (w - 2) + (1 ::ₘ b₂).sum = q - 1 := by
    simp only [b₂, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
    have := h3_pred_mul_add (a := u) (b := w) hu1; rw [mul_comm u w] at this; omega
  have hc2s : v2 + c₂.sum = q - 1 := by
    have := congrArg Multiset.sum hc_eq; rw [Multiset.sum_coe, Multiset.sum_add] at this; omega
  have hc2_c : c₂.card = Lc2.length - kc1 := by
    have := congrArg Multiset.card hc_eq; rw [Multiset.coe_card, Multiset.card_add] at this; omega
  have hv1_1 : 1 ≤ v1 := by clear * - hc1_hi hq4 hqp; omega
  have hv2_1 : 1 ≤ v2 := by clear * - hc1_lo hc1_hi hv3 hq4 hqp; omega
  have hc1s : v1 + c₁.sum = p := by clear * - hc1_hi hq4 hqp; omega
  have ht1 : HasR1Edge p (p - 1) (2 ::ₘ (w - 3) ::ₘ b₁) (v1 ::ₘ c₁) 2 v1 := by
    by_cases h10 : h1 = 0
    · have hce : ((w - 3) ::ₘ b₁).card + c₁.card + 1 = p - 1 := by
        simp only [b₁, Multiset.card_add, Multiset.card_cons, Multiset.card_replicate, Multiset.card_singleton, hc1_c]
        clear * - h10 hk_par hk_hi hpr_ge hr1; dsimp only [h1] at h10; omega
      exact hasR1Edge_cast rfl hce (h2_hasR1Edge_h0_of_one (by clear * - hce hq4 hqp; omega) (by omega) hv1_1 (by clear * - hv1_1; omega)
        hb1p hc1p hb1s hc1s (by clear * - hce hq4 hqp; omega)
        (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self 1))))))
    · have hrh1 : (2 ::ₘ (w - 3) ::ₘ b₁).card + (v1 ::ₘ c₁).card + 2 * h1 = (p - 1) + 1 := by
        simp only [b₁, Multiset.card_add, Multiset.card_cons, Multiset.card_replicate, Multiset.card_singleton, hc1_c]
        clear * - hk_par hk_hi hpr_ge hr1; dsimp only [h1]; omega
      exact hasR1Edge_universal (h := h1) (by clear * - h10; omega) (by clear * - hq4 hqp; omega) (by clear * - hq4 hqp; omega)
        (by omega) hv1_1 (by clear * - hv1_1; omega) hb1p hc1p hb1s hc1s hrh1
  have ht2 : HasR1Edge (q - 1) (q - 1) ((w - 2) ::ₘ 1 ::ₘ b₂) (v2 ::ₘ c₂) (w - 2) v2 := by
    by_cases h20 : h - 1 - h1 = 0
    · have hce : (1 ::ₘ b₂).card + c₂.card + 1 = q - 1 := by
        simp only [b₂, Multiset.card_cons, Multiset.card_replicate, hc2_c]
        clear * - h20 hcard hru hu1 hr1 hk_par hk_lo hk_hi hpr_ge hk_L hLc2_len hc2_1 hq4; dsimp only [h1] at h20; omega
      exact hasR1Edge_cast rfl hce (h2_hasR1Edge_h0_of_one (by clear * - hce hq4; omega) (by clear * - hw4; omega) hv2_1 (by clear * - hw4 hv2_1; omega)
        hb2p hc2p hb2s hc2s (by clear * - hce hq4; omega) (Or.inl (Multiset.mem_cons_self 1 b₂)))
    · have hrh2 : ((w - 2) ::ₘ 1 ::ₘ b₂).card + (v2 ::ₘ c₂).card + 2 * (h - 1 - h1) = (q - 1) + 1 := by
        simp only [b₂, Multiset.card_cons, Multiset.card_replicate, hc2_c]
        clear * - h20 hcard hru hu1 hr1 hk_par hk_lo hk_hi hpr_ge hk_L hLc2_len hc2_1 hq4; dsimp only [h1] at h20 ⊢; omega
      exact hasR1Edge_universal (h := h - 1 - h1) (by clear * - h20; omega) (by clear * - hq4; omega) le_rfl
        (by clear * - hw4; omega) hv2_1 (by clear * - hw4 hv2_1; omega) hb2p hc2p hb2s hc2s hrh2
  have hby : (2 + (w - 2)) ::ₘ ((w - 3) + 1 + 2) ::ₘ (b₁ + b₂) = Multiset.replicate k w + Multiset.replicate 1 1 := by
    dsimp only [b₁, b₂]; rw [show 2 + (w - 2) = w by omega, show (w - 3) + 1 + 2 = w by omega]
    conv_rhs => rw [show k = 1 + 1 + ((r - 1) + (u - 1)) by omega]
    simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hcz : (v1 + v2) ::ₘ 2 ::ₘ (c₁ + c₂) = v ::ₘ (Multiset.replicate c1 1 + Multiset.replicate c2 2) := by
    rw [show v1 + v2 = v by omega, ← hc_eq]
    dsimp only [Lc2]; simp only [← Multiset.coe_add, Multiset.coe_replicate]
    conv_rhs => rw [show c2 = 1 + (c2 - 1) by omega]
    simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  exact h2_real_cast (by omega) (by rw [show p - 1 + 1 = p by omega, show q - 1 + 1 = q by omega,
    show (p - (p - 1)) + (q - 1 - (q - 1)) = 1 by omega]) hby hcz
    (r2_lift_opWW (by omega) (by omega) (by omega) le_rfl ht1 ht2)

/-- Helper for `h3_A1_m1_div_r3_1_w4`: Option W2 (`d1 = p - 1, 1 ∈ b2, wb = 1 ∈ b2, w1 = 2, w2 = w - 2`). -/
private lemma h3_A1_m1_div_r3_1_w4_W2 {d h p q w k v c1 c2 r u kc1 : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpqs : p + q + 1 = d)
    (hw4 : 4 ≤ w) (hv3 : 3 ≤ v) (hc2_1 : 1 ≤ c2)
    (hsumc : v + c1 + 2 * c2 = d) (hcard : (k + 1) + (c1 + c2 + 1) + 2 * h = p + q)
    (hpr : w * r = p) (hqu : w * u = q) (hr1 : 1 ≤ r) (hu1 : 1 ≤ u) (hru : r + u = k)
    (hsc2 : (List.replicate c1 1 ++ List.replicate (c2 - 1) 2).Pairwise (· ≤ ·))
    (hgc2 : maxGapOk 1 (List.replicate c1 1 ++ List.replicate (c2 - 1) 2))
    (hcp2 : ∀ y ∈ (List.replicate c1 1 ++ List.replicate (c2 - 1) 2), 1 ≤ y)
    (hk_lo : p - r - 2 * h ≤ kc1)
    (hk_L : kc1 ≤ (List.replicate c1 1 ++ List.replicate (c2 - 1) 2).length)
    (hk_par : (p - 2 - r - kc1) % 2 = 0) (hk_hi : kc1 ≤ p - 4 - r)
    (hmn : minSum (List.replicate c1 1 ++ List.replicate (c2 - 1) 2) kc1 ≤ p - 2)
    (hmx : p - v ≤ maxSum (List.replicate c1 1 ++ List.replicate (c2 - 1) 2) kc1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = v ::ₘ (Multiset.replicate c1 1 + Multiset.replicate c2 2) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Lc2 := List.replicate c1 1 ++ List.replicate (c2 - 1) 2
  have hLc2_len : Lc2.length = c1 + (c2 - 1) := by simp [Lc2]
  have hLc2_sum : Lc2.sum = c1 + 2 * (c2 - 1) := by
    simp only [Lc2, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]; ring
  have hpr_ge : 4 * r ≤ p := by nlinarith only [hpr, hw4]
  have hqu_ge : 4 * u ≤ q := by nlinarith only [hqu, hw4]
  set h1 := (p - 2 - r - kc1) / 2
  rcases discrete_ivt_sorted hsc2 hgc2 hk_L (by clear * - hv3 hq4 hqp; omega : p - v ≤ p - 2) hmn hmx
      (if hv_p : v ≤ p then Or.inr (Or.inr (by clear * - hv_p hv3 hq4 hqp; omega)) else Or.inl (by clear * - hv_p; omega)) with
    ⟨c₁, c₂, hc_eq, hc1_c, hc1_lo, hc1_hi⟩
  clear hsc2 hgc2 hmn hmx
  set v1 := p - 1 - c₁.sum; set v2 := v - v1
  set b₁ : Multiset ℕ := Multiset.replicate (r - 1) w
  set b₂ : Multiset ℕ := Multiset.replicate (u - 1) w + {1}
  have hb1p : ∀ x ∈ ((w - 3) ::ₘ b₁), 0 < x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · clear * - hw4; omega
    · rw [(Multiset.mem_replicate.mp hx').2]; clear * - hw4; omega
  have hb2p : ∀ x ∈ (1 ::ₘ b₂), 0 < x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · omega
    · rcases Multiset.mem_add.mp hx' with h1' | h2'
      · have h1'' := (Multiset.mem_replicate.mp h1').2; clear * - h1'' hw4; omega
      · have h2'' := Multiset.mem_singleton.mp h2'; clear * - h2''; omega
  have hc1p : ∀ y ∈ c₁, 0 < y := fun y hy => by
    have h1' := hcp2 y (Multiset.mem_coe.mp (by rw [hc_eq]; exact Multiset.mem_add.mpr (Or.inl hy))); clear * - h1'; omega
  have hc2p : ∀ y ∈ c₂, 0 < y := fun y hy => by
    have h1' := hcp2 y (Multiset.mem_coe.mp (by rw [hc_eq]; exact Multiset.mem_add.mpr (Or.inr hy))); clear * - h1'; omega
  have hb1s : 2 + ((w - 3) ::ₘ b₁).sum = p - 1 := by
    simp only [b₁, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
    have h1' := h3_pred_mul_add (a := r) (b := w) hr1; rw [mul_comm r w] at h1'; clear * - h1' hpr hw4 hq4 hqp; omega
  have hb2s : (w - 2) + (1 ::ₘ b₂).sum = q := by
    simp only [b₂, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_singleton, smul_eq_mul]
    have h1' := h3_pred_mul_add (a := u) (b := w) hu1; rw [mul_comm u w] at h1'; clear * - h1' hqu hw4 hq4; omega
  have hc2s : v2 + c₂.sum = q := by
    have h1' := congrArg Multiset.sum hc_eq; rw [Multiset.sum_coe, Multiset.sum_add] at h1'
    dsimp only [v2, v1]; clear * - h1' hLc2_sum hsumc hpqs hc2_1 hc1_lo hc1_hi hv3 hq4 hqp; omega
  have hc2_c : c₂.card = Lc2.length - kc1 := by
    have h1' := congrArg Multiset.card hc_eq; rw [Multiset.coe_card, Multiset.card_add] at h1'
    clear * - h1' hc1_c hk_L; omega
  have hv1_1 : 1 ≤ v1 := by dsimp only [v1]; clear * - hc1_hi hq4 hqp; omega
  have hv2_1 : 1 ≤ v2 := by dsimp only [v2, v1]; clear * - hc1_lo hc1_hi hv3 hq4 hqp; omega
  have hc1s : v1 + c₁.sum = p - 1 := by dsimp only [v1]; clear * - hc1_hi hq4 hqp; omega
  have ht1 : HasR1Edge (p - 1) (p - 1) (2 ::ₘ (w - 3) ::ₘ b₁) (v1 ::ₘ c₁) 2 v1 :=
    hasR1Edge_universal (h := h1) (by dsimp only [h1]; clear * - hk_par hk_hi hpr_ge hr1; omega)
      (by clear * - hq4 hqp; omega) le_rfl (by omega) hv1_1 (by clear * - hv1_1; omega)
      hb1p hc1p hb1s hc1s (by
        simp only [b₁, Multiset.card_cons, Multiset.card_replicate, hc1_c]
        dsimp only [h1]; clear * - hk_par hk_hi hpr_ge hr1; omega)
  have ht2 : HasR1Edge q (q - 1) ((w - 2) ::ₘ 1 ::ₘ b₂) (v2 ::ₘ c₂) (w - 2) v2 := by
    by_cases h20 : h - 1 - h1 = 0
    · have hce : (1 ::ₘ b₂).card + c₂.card + 1 = q - 1 := by
        simp only [b₂, Multiset.card_cons, Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton, hc2_c]
        clear * - h20 hcard hru hu1 hr1 hk_par hk_lo hk_hi hpr_ge hk_L hLc2_len hc2_1 hq4; dsimp only [h1] at h20; omega
      exact hasR1Edge_cast rfl hce (h2_hasR1Edge_h0_of_one (by clear * - hce hq4; omega) (by clear * - hw4; omega) hv2_1
        (by clear * - hw4 hv2_1; omega) hb2p hc2p hb2s hc2s (by clear * - hce hq4; omega) (Or.inl (Multiset.mem_cons_self 1 b₂)))
    · have hrh2 : ((w - 2) ::ₘ 1 ::ₘ b₂).card + (v2 ::ₘ c₂).card + 2 * (h - 1 - h1) = (q - 1) + 1 := by
        simp only [b₂, Multiset.card_cons, Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton, hc2_c]
        clear * - h20 hcard hru hu1 hr1 hk_par hk_lo hk_hi hpr_ge hk_L hLc2_len hc2_1 hq4; dsimp only [h1] at h20 ⊢; omega
      exact hasR1Edge_universal (h := h - 1 - h1) (by clear * - h20; omega) (by clear * - hq4; omega) (by clear * - hq4; omega)
        (by clear * - hw4; omega) hv2_1 (by clear * - hw4 hv2_1; omega) hb2p hc2p hb2s hc2s hrh2
  clear hb1p hb2p hc1p hc2p hb1s hb2s hc1s hc2s hc2_c
  have hby : (2 + (w - 2)) ::ₘ ((w - 3) + 1 + 2) ::ₘ (b₁ + b₂) = Multiset.replicate k w + Multiset.replicate 1 1 := by
    dsimp only [b₁, b₂]
    rw [show 2 + (w - 2) = w by clear * - hw4; omega, show (w - 3) + 1 + 2 = w by clear * - hw4; omega]
    conv_rhs => rw [show k = 1 + 1 + ((r - 1) + (u - 1)) by clear * - hru hr1 hu1; omega]
    simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  have hcz : (v1 + v2) ::ₘ 2 ::ₘ (c₁ + c₂) = v ::ₘ (Multiset.replicate c1 1 + Multiset.replicate c2 2) := by
    rw [show v1 + v2 = v by dsimp only [v2, v1]; clear * - hc1_lo hc1_hi hv3 hq4 hqp; omega, ← hc_eq]
    dsimp only [Lc2]; simp only [← Multiset.coe_add, Multiset.coe_replicate]
    conv_rhs => rw [show c2 = 1 + (c2 - 1) by clear * - hc2_1; omega]
    simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; abel
  exact h2_real_cast (by clear * - hpqs hq4 hqp; omega)
    (by rw [show p - 1 + 1 = p by clear * - hq4 hqp; omega, show q - 1 + 1 = q by clear * - hq4; omega,
      show (p - 1 - (p - 1)) + (q - (q - 1)) = 1 by clear * - hq4; omega]) hby hcz
    (r2_lift_opWW (by clear * - hq4 hqp; omega) le_rfl (by clear * - hq4; omega) (by clear * - hq4; omega) ht1 ht2)

/-- Subcase `A1_m1` divisible with `r_3(c) = 1` and `4 ≤ w` (`Lc = 1^{c1} ++ 2^{c2}`, `v = 3 → 1 ≤ c1`):
    pure closed-form `r2_lift_opWW` (`wa = w - 3, wb = 1`) at `kc = max lo_k (gcMinK Lc2 v p)`. -/
private lemma h3_A1_m1_div_r3_1_w4 {d h p q w k v c1 c2 : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpqs : p + q + 1 = d)
    (hw4 : 4 ≤ w) (_hk2 : 2 ≤ k) (hv3 : 3 ≤ v) (hsumb : w * k + 1 = d) (hpw : p % w = 0)
    (hc2_1 : 1 ≤ c2) (hv3_c1 : v = 3 → 1 ≤ c1)
    (hsumc : v + c1 + 2 * c2 = d) (hcard : (k + 1) + (c1 + c2 + 1) + 2 * h = p + q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate k w + Multiset.replicate 1 1 ∧
      fullCycleType z = v ::ₘ (Multiset.replicate c1 1 + Multiset.replicate c2 2) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set r := p / w; set u := q / w
  have hdiv_p := Nat.div_add_mod p w; have hpr : w * r = p := by dsimp only [r]; omega
  have hqw : q % w = 0 := by
    have : q = w * (k - r) := by
      have : r ≤ k := by nlinarith only [hpr, hsumb, hpqs, hq4, hw4]
      have : w * k = w * r + w * (k - r) := by
        have hk_e : k = r + (k - r) := by omega
        conv_lhs => rw [hk_e, mul_add]
      omega
    rw [this, Nat.mul_mod_right]
  have hdiv_q := Nat.div_add_mod q w; have hqu : w * u = q := by dsimp only [u]; omega
  have hr1 : 1 ≤ r := by nlinarith only [hpr, hq4, hqp]
  have hu1 : 1 ≤ u := by nlinarith only [hqu, hq4]
  have hru : r + u = k := by nlinarith only [hpr, hqu, hsumb, hpqs, hw4]
  have hpr_ge : 4 * r ≤ p := by nlinarith only [hpr, hw4]
  have hqu_ge : 4 * u ≤ q := by nlinarith only [hqu, hw4]
  set Lc2 := List.replicate c1 1 ++ List.replicate (c2 - 1) 2
  have hLc2_len : Lc2.length = c1 + (c2 - 1) := by simp [Lc2]
  have hLc2_sum : Lc2.sum = c1 + 2 * (c2 - 1) := by
    simp only [Lc2, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]; ring
  have hsc2 : Lc2.Pairwise (· ≤ ·) := List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
    List.pairwise_replicate.mpr (Or.inr le_rfl), fun a ha b hb => by rw [(List.mem_replicate.mp ha).2, (List.mem_replicate.mp hb).2]; omega⟩
  have hcp2 : ∀ y ∈ Lc2, 1 ≤ y := fun y hy =>
    (List.mem_append.mp hy).elim (fun h1 => by rw [(List.mem_replicate.mp h1).2]) (fun h2 => by rw [(List.mem_replicate.mp h2).2]; omega)
  have hgc2 : maxGapOk 1 Lc2 := by
    intro i hi
    have h1 : 1 ≤ Lc2[i]'(by omega) := hcp2 _ (List.getElem_mem _)
    have h2 : Lc2[i + 1]'hi ≤ 2 :=
      (List.mem_append.mp (List.getElem_mem hi)).elim
        (fun h => by rw [(List.mem_replicate.mp h).2]; omega)
        (fun h => by rw [(List.mem_replicate.mp h).2])
    omega
  have hmin_f : ∀ t ≤ Lc2.length, minSum Lc2 t = if t ≤ c1 then t else c1 + 2 * (t - c1) := by
    intro t ht; unfold minSum; rw [hLc2_len] at ht
    by_cases h1 : t ≤ c1
    · rw [if_pos h1, show Lc2 = List.replicate c1 1 ++ List.replicate (c2 - 1) 2 from rfl,
        List.take_append_of_le_length (by rw [List.length_replicate]; exact h1),
        List.take_replicate, min_eq_left h1, List.sum_replicate, smul_eq_mul, mul_one]
    · rw [if_neg h1, show Lc2 = List.replicate c1 1 ++ List.replicate (c2 - 1) 2 from rfl,
        List.take_append, List.length_replicate, List.take_replicate, List.take_replicate,
        min_eq_right (by clear * - h1; omega : c1 ≤ t), min_eq_left (by clear * - ht h1; omega),
        List.sum_append, List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul, mul_one]
      ring
  have hmax_f : ∀ t ≤ Lc2.length, maxSum Lc2 t = if t ≤ c2 - 1 then 2 * t else 2 * (c2 - 1) + (t - (c2 - 1)) := by
    intro t ht; unfold maxSum; rw [hLc2_len] at ht ⊢
    rw [show Lc2 = List.replicate c1 1 ++ List.replicate (c2 - 1) 2 from rfl,
      List.drop_append, List.length_replicate, List.drop_replicate, List.drop_replicate,
      List.sum_append, List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul, mul_one]
    split_ifs with h1 <;> (clear * - ht h1; omega)
  -- Closed-form choice: kc = max lo_k (gcMinK Lc2 v p) in [lo_k, hi_k]!
  set lo_k := p - r - 1 - 2 * h
  set hi_k := min Lc2.length (p - r - 3)
  have hpr3 : 3 ≤ p - r := by clear * - hpr_ge hr1; omega
  have hqu3 : 3 ≤ q - u := by clear * - hqu_ge hu1; omega
  have hlo_le_hi : lo_k ≤ hi_k := by
    dsimp only [lo_k, hi_k]; clear * - hLc2_len hcard hru hqu3 hc2_1 hh2 hpr3 hqu_ge; omega
  have hmin_lo : minSum Lc2 lo_k ≤ p - 2 := by
    rw [hmin_f lo_k (le_trans hlo_le_hi (min_le_left _ _))]
    split_ifs with h1
    · dsimp only [lo_k]; clear * - hpr3 hr1 hh2; omega
    · have hc1_add : c1 + 2 * r + 2 * u + 4 * h + 5 = p + q + v := by
        clear * - hsumc hcard hpqs hru; omega
      have hq_ge : 2 * u + 2 ≤ q := by rw [← hqu]; nlinarith only [hw4, hu1]
      have hlo_add : 2 * lo_k + 2 * r + 4 * h + 2 = 2 * p := by
        dsimp only [lo_k] at h1 ⊢; clear * - h1 hpr_ge hr1; omega
      clear * - h1 hlo_add hc1_add hq_ge hv3 hq4 hqp; omega
  have hmax_hi : p + 1 - v ≤ maxSum Lc2 hi_k := by
    by_cases hL : Lc2.length ≤ p - r - 3
    · have hhi_e : hi_k = Lc2.length := min_eq_left hL
      rw [hhi_e, h3_maxSum_length]; clear * - hLc2_sum hsumc hpqs hc2_1 hq4 hqp hv3; omega
    · have hhi_e : hi_k = p - r - 3 := min_eq_right (by clear * - hL; omega)
      rw [hhi_e, hmax_f (p - r - 3) (by clear * - hL; omega)]
      split_ifs with h1
      · by_cases hr2 : 2 ≤ r
        · clear * - hpr_ge hr2 hv3; omega
        · have hr1e : r = 1 := by clear * - hr1 hr2; omega
          have hu1e : u = 1 := by nlinarith only [hpr, hqu, hqp, hr1e, hu1, hw4]
          by_cases hw5 : 5 ≤ w
          · by_cases hv4 : 4 ≤ v
            · have hp5 : 5 ≤ p := by nlinarith only [hpr, hr1e, hw5]
              clear * - hp5 hr1e hv4; omega
            · have hv3e : v = 3 := by clear * - hv3 hv4; omega
              have hc1_1 := hv3_c1 hv3e
              have hw6 : 6 ≤ w := by
                by_contra hlt; have hw5e : w = 5 := by clear * - hw5 hlt; omega
                have hval : p = 5 ∧ q = 5 ∧ k = 2 ∧ d = 11 :=
                  ⟨by nlinarith only [hpr, hw5e, hr1e], by nlinarith only [hqu, hw5e, hu1e],
                   by clear * - hru hr1e hu1e; omega, by nlinarith only [hsumb, hw5e, hr1e, hu1e, hru]⟩
                clear * - hval hsumc hcard hh2 hv3e; omega
              have hp6 : 6 ≤ p := by nlinarith only [hpr, hr1e, hw6]
              clear * - hp6 hr1e hv3; omega
          · have hd9 : d = 9 := by nlinarith only [hsumb, hru, hr1e, hu1e, hw4, hw5]
            have hpq8 : p + q = 8 := by clear * - hpqs hd9; omega
            have hk2e : k = 2 := by clear * - hru hr1e hu1e; omega
            clear * - hsumc hcard hd9 hpq8 hk2e hh2 hv3 hc2_1; omega
      · have hc2_id : c2 + v = k + 2 * h + 3 := by clear * - hsumc hcard hpqs; omega
        clear * - h1 hc2_id hc2_1 hru hpr_ge hqu_ge hr1 hu1 hh2 hL hLc2_len hcard hq4 hqp hv3; omega
  have hgc_le : gcMinK Lc2 v p ≤ hi_k := by
    have hcm := gcMinK_spec (L := Lc2) (w := v) (t := p) (by clear * - hLc2_sum hsumc hpqs hc2_1 hq4 hqp hv3; omega)
    by_contra hgt; push Not at hgt
    have hlt := hcm.2.2 hi_k hgt; clear * - hlt hmax_hi hv3; omega
  set kc := max lo_k (gcMinK Lc2 v p)
  have hkc_le_hi : kc ≤ hi_k := max_le hlo_le_hi hgc_le
  have hkc_leL : kc ≤ Lc2.length := le_trans hkc_le_hi (min_le_left _ _)
  have hmx_kc : p + 1 - v ≤ maxSum Lc2 kc := by
    have hcm := gcMinK_spec (L := Lc2) (w := v) (t := p) (by clear * - hLc2_sum hsumc hpqs hc2_1 hq4 hqp hv3; omega)
    have hmono : maxSum Lc2 (gcMinK Lc2 v p) ≤ maxSum Lc2 kc := maxSum_mono Lc2 (le_max_right lo_k (gcMinK Lc2 v p))
    have h1 := hcm.2.1; clear * - hmono h1 hv3; omega
  have hmn_kc : minSum Lc2 kc ≤ p - 2 := by
    by_cases hke : kc = lo_k
    · rw [hke]; exact hmin_lo
    · have hkg : kc = gcMinK Lc2 v p := by
        dsimp only [kc] at hke ⊢
        rcases max_cases lo_k (gcMinK Lc2 v p) with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hke
        · exact h
      have hkc1 : 1 ≤ kc := by
        by_contra h0; have h0e : kc = 0 := by clear * - h0; omega
        have hlo0 : lo_k ≤ 0 := by rw [← h0e]; exact le_max_left _ _
        exact hke (by clear * - h0e hlo0; omega)
      have hcm := gcMinK_spec (L := Lc2) (w := v) (t := p) (by clear * - hLc2_sum hsumc hpqs hc2_1 hq4 hqp hv3; omega)
      have hprev := hcm.2.2 (kc - 1) (by clear * - hkg hkc1; omega)
      have hstep := h2_minSum_le_maxSum_pred_add_head hsc2 hkc1 hkc_leL
      by_cases hv4 : 4 ≤ v
      · have h0_le : Lc2[0]'(by clear * - hkc1 hkc_leL; omega) ≤ 2 := by
          have hmem := List.getElem_mem (l := Lc2) (n := 0) (by clear * - hkc1 hkc_leL; omega)
          exact (List.mem_append.mp hmem).elim (fun h1 => by rw [(List.mem_replicate.mp h1).2]; omega)
            (fun h2 => by rw [(List.mem_replicate.mp h2).2])
        clear * - hstep hprev h0_le hv4 hq4 hqp; omega
      · have hv3e : v = 3 := by clear * - hv3 hv4; omega
        have hc1_pos := hv3_c1 hv3e
        have h0_1 : Lc2[0]'(by clear * - hkc1 hkc_leL; omega) = 1 := by
          dsimp only [Lc2]; rw [List.getElem_append_left (by rw [List.length_replicate]; exact hc1_pos), List.getElem_replicate]
        clear * - hstep hprev h0_1 hv3e hq4 hqp; omega
  have hkc_hi : kc ≤ p - r - 3 := le_trans hkc_le_hi (min_le_right _ _)
  dsimp only [Lc2] at hmn_kc hmx_kc
  by_cases hpar1 : (p - 3 - r - kc) % 2 = 0
  · exact h3_A1_m1_div_r3_1_w4_W1 (kc1 := kc) hq4 hqp hpqs hw4 hv3 hc2_1 hsumc hcard hpr hqu hr1 hu1 hru hsc2 hgc2 hcp2
      (le_max_left _ _) hkc_leL hpar1 (by clear * - hkc_hi; omega) (by clear * - hmn_kc hq4 hqp; omega) hmx_kc
  · have hlo_le_kc : lo_k ≤ kc := le_max_left _ _
    exact h3_A1_m1_div_r3_1_w4_W2 (kc1 := kc) hq4 hqp hpqs hw4 hv3 hc2_1 hsumc hcard hpr hqu hr1 hu1 hru hsc2 hgc2 hcp2
      (by dsimp only [lo_k] at hlo_le_kc; clear * - hpar1 hkc_hi hpr3 hr1 hh2 hlo_le_kc; omega) hkc_leL
      (by clear * - hpar1 hkc_hi; omega) (by clear * - hpar1 hkc_hi; omega) hmn_kc
      (by clear * - hmx_kc hv3; omega)

/-- Helper for `h3_A1_m1_div_r3_1_w3`: branch `c1 = 0` (`Lc = 2^{c2}`). -/
private lemma h3_A1_m1_div_r3_1_w3_c0 {d h p q k v c2 : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpqs : p + q + 1 = d)
    (hk2 : 2 ≤ k) (hv4 : 4 ≤ v) (hsumb : 3 * k + 1 = d) (hp3 : p % 3 = 0)
    (hc2_1 : 1 ≤ c2)
    (hsumc : v + 2 * c2 = d) (hcard : (k + 1) + (c2 + 1) + 2 * h = p + q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate k 3 + Multiset.replicate 1 1 ∧
      fullCycleType z = v ::ₘ (Multiset.replicate 0 1 + Multiset.replicate c2 2) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set r := p / 3; set u := q / 3
  have hpr : 3 * r = p := by clear * - hp3; omega
  have hqu : 3 * u = q := by clear * - hpr hsumb hpqs; omega
  have hr2 : 2 ≤ r := by clear * - hpr hq4 hqp; omega
  have hu2 : 2 ≤ u := by clear * - hqu hq4; omega
  have hru : r + u = k := by clear * - hpr hqu hsumb hpqs; omega
  by_cases hdiv_lt : v - 2 < (p + q) / Nat.gcd p q
  · have hc_eq : v ::ₘ (Multiset.replicate 0 1 + Multiset.replicate c2 2) =
        (2 + (v - 2)) ::ₘ Multiset.replicate ((c2 + 1) - 1) 2 := by
      rw [Multiset.replicate_zero, zero_add, show 2 + (v - 2) = v by clear * - hv4; omega, show (c2 + 1) - 1 = c2 by omega]
    apply h2_swap_bc
    refine h2_real_cast rfl rfl hc_eq.symm rfl ?_
    exact split_r1_to_r2_const (h := h) (m := 2) (k := c2 + 1) (b1 := v - 2)
      (by clear * - hh2; omega) (by clear * - hq4 hqp; omega) (by clear * - hq4; omega) le_rfl hpqs le_rfl
      (by clear * - hc2_1; omega) (by clear * - hv4; omega) hdiv_lt (by clear * - hsumc hv4; omega)
      (by intro h0; have := congrArg Multiset.card h0; simp at this)
      (fun x hx => by
        rcases Multiset.mem_add.mp hx with h1 | h2
        · rw [(Multiset.mem_replicate.mp h1).2]; omega
        · rw [(Multiset.mem_replicate.mp h2).2])
      (by simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - hsumb; omega)
      (by simp only [Multiset.card_add, Multiset.card_replicate]; clear * - hcard; omega)
  · have hkv : r + u + v = 4 * h + 5 := by clear * - hsumc hcard hsumb hpqs hpr hqu hru; omega
    by_cases hbase : r = u ∧ v = 5
    · rcases hbase with ⟨hru_e, rfl⟩
      have hr_2h : r = 2 * h := by clear * - hkv hru_e; omega
      have hres := hasR2Corners_to_realizable (h3_base13_h66_iter (h - 1))
      refine h2_real_cast (by clear * - hpr hqu hru_e hr_2h hpqs hh2; omega) (by
        rw [show 6 * (h - 1) + 6 = p by clear * - hpr hr_2h hh2; omega,
          show 12 * (h - 1) + 13 - p - p = 1 by clear * - hpr hr_2h hh2; omega,
          show p = q by clear * - hpr hqu hru_e; omega])
        (by rw [show 4 * (h - 1) + 4 = k by clear * - hru hru_e hr_2h hh2; omega, Multiset.replicate_one])
        (by rw [Multiset.replicate_zero, zero_add, show 6 * (h - 1) + 4 = c2 by clear * - hsumc hpqs hpr hqu hru_e hr_2h hh2; omega]) hres
    · set Lc := List.replicate c2 2
      set Lb := List.replicate 1 1 ++ List.replicate (k - 1) 3
      have hLc_coe : (Lc : Multiset ℕ) = Multiset.replicate 0 1 + Multiset.replicate c2 2 := by
        simp [Lc, Multiset.coe_replicate]
      have hsc : Lc.Pairwise (· ≤ ·) := List.pairwise_replicate.mpr (Or.inr le_rfl)
      have hcp : ∀ y ∈ Lc, 1 ≤ y := fun y hy => by rw [(List.mem_replicate.mp hy).2]; omega
      have hcle : ∀ y ∈ Lc, y ≤ v := fun y hy => by rw [(List.mem_replicate.mp hy).2]; clear * - hv4; omega
      have hcmid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v := ⟨2, List.mem_replicate.mpr ⟨by clear * - hc2_1; omega, rfl⟩, le_rfl, by clear * - hv4; omega⟩
      have hgc : maxGapOk (v - 2) Lc := by
        intro i hi
        have h1 : Lc[i]'(by omega) = 2 := by simp only [Lc, List.getElem_replicate]
        have h2 : Lc[i + 1]'hi = 2 := by simp only [Lc, List.getElem_replicate]
        clear * - h1 h2; omega
      have hLc_len : Lc.length = c2 := List.length_replicate
      have hLc_sum : Lc.sum = 2 * c2 := by simp only [Lc, List.sum_replicate, smul_eq_mul]; ring
      have hmin_f : ∀ t ≤ c2, minSum Lc t = 2 * t := fun t ht => by
        unfold minSum; dsimp only [Lc]; rw [List.take_replicate, min_eq_left ht, List.sum_replicate, smul_eq_mul]; ring
      have hmax_f : ∀ t ≤ c2, maxSum Lc t = 2 * t := fun t ht => by
        unfold maxSum; dsimp only [Lc]; rw [List.length_replicate, List.drop_replicate, List.sum_replicate, smul_eq_mul]
        clear * - ht; omega
      have hex_p := h3_const1_m1_exact_le (w := 3) (k := k) (t := p) le_rfl (by clear * - hk2; omega)
        (by clear * - hq4 hqp; omega) (by clear * - hsumb hpqs hq4; omega)
      have hex_p1 := h3_const1_m1_exact_le (w := 3) (k := k) (t := p + 1) le_rfl (by clear * - hk2; omega)
        (by clear * - hq4 hqp; omega) (by clear * - hsumb hpqs hq4; omega)
      have hlo_b : gcMinK Lb 3 p = r := hex_p.1
      have hhi_b : gcMaxK Lb 3 (p + 1) = r := by
        change gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) 3) 3 (p + 1) = r
        rw [hex_p1.2]; clear * - hpr hr2; omega
      set lo_c := gcMinK Lc v p; set hi_c := gcMaxK Lc v (p + 1)
      have hcm := gcMinK_spec (L := Lc) (w := v) (t := p) (by clear * - hLc_sum hsumc hpqs hq4 hv4; omega)
      have hcM := gcMaxK_spec (L := Lc) (w := v) (t := p + 1) (by clear * - hv4; omega)
        (by clear * - hq4 hqp; omega) (by clear * - hLc_sum hsumc hpqs hq4 hv4; omega)
      have hlo_c_f : lo_c = (p + 2 - v) / 2 := by
        have h1 : (p + 2 - v) / 2 ≤ c2 := by clear * - hsumc hpqs hq4; omega
        have hmx1 : p ≤ maxSum Lc ((p + 2 - v) / 2) + (v - 1) := by rw [hmax_f _ h1]; clear * - hv4; omega
        have hle1 : lo_c ≤ (p + 2 - v) / 2 := by
          by_contra hgt; have h2 := hcm.2.2 ((p + 2 - v) / 2) (by clear * - hgt; omega); clear * - h2 hmx1; omega
        have hge1 : (p + 2 - v) / 2 ≤ lo_c := by
          have h2 := hcm.2.1; rw [hmax_f lo_c (by rw [← hLc_len]; exact hcm.1)] at h2; clear * - h2 hv4; omega
        clear * - hle1 hge1; omega
      have hhi_c_f : hi_c = min c2 (p / 2) := by
        have hmn1 : minSum Lc (min c2 (p / 2)) + 1 ≤ p + 1 := by
          rw [hmin_f _ (min_le_left _ _)]; clear * -; omega
        have hge1 : min c2 (p / 2) ≤ hi_c := by
          by_contra hlt; have h2 := hcM.2.2 (min c2 (p / 2)) (by rw [hLc_len]; exact min_le_left _ _) (by clear * - hlt; omega)
          clear * - h2 hmn1; omega
        have hle1 : hi_c ≤ min c2 (p / 2) := by
          have h1 : hi_c ≤ c2 := by rw [← hLc_len]; exact hcM.1
          have h2 := hcM.2.1; rw [hmin_f hi_c h1] at h2; clear * - h1 h2; omega
        clear * - hle1 hge1; omega
      have hrunA : ∀ h1, 1 ≤ h1 → h1 ≤ h - 1 → 2 * h1 + 1 ≤ p →
          r + lo_c ≤ p - 1 - 2 * h1 → p - 1 - 2 * h1 ≤ r + hi_c →
          (r + hi_c = p - 1 - 2 * h1 → minSum Lc hi_c + 2 ≤ p + 1) →
          (r + lo_c = p - 1 - 2 * h1 → p ≤ maxSum Lc lo_c + (v - 2)) →
          ∃ x y z : Perm (Fin d),
            fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
            fullCycleType y = Multiset.replicate k 3 + Multiset.replicate 1 1 ∧
            fullCycleType z = v ::ₘ (Multiset.replicate 0 1 + Multiset.replicate c2 2) ∧
            x * y * z = 1 ∧ Transitive x y z := by
        intro h1 hh1 hh1_hi h2h1 hloT hhiT hrT hlT
        rw [← hLc_coe]
        exact h3_A1_m1_modeA (rfl : Lb = _) hq4 hqp le_rfl hpqs le_rfl hk2 (by clear * - hv4; omega) (by clear * - hv4; omega) hsumb
          hsc hcp hcle hcmid hgc (by clear * - hLc_sum hsumc; omega) (by clear * - hLc_len hcard; omega)
          hh1 hh1_hi h2h1 (by rw [hlo_b]; exact hloT) (by rw [hhi_b]; exact hhiT)
          (fun heq => Or.inl (hrT (by rw [hhi_b] at heq; exact heq)))
          (fun heq => Or.inl (hlT (by rw [hlo_b] at heq; exact heq)))
      have hv5 : 5 ≤ v := by
        by_contra hlt; have hv4e : v = 4 := by clear * - hv4 hlt; omega
        subst hv4e
        by_cases hpe : p = q
        · clear * - hkv hpr hqu hpe; omega
        · have hlt_qp : q < p := by clear * - hqp hpe; omega
          have hgd : Nat.gcd p q ∣ (p + q) := Nat.dvd_add (Nat.gcd_dvd_left p q) (Nat.gcd_dvd_right p q)
          rcases hgd with ⟨t, ht⟩
          rcases Nat.gcd_dvd_left p q with ⟨a, ha⟩; rcases Nat.gcd_dvd_right p q with ⟨b, hb⟩
          have hg_pos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_right p (by clear * - hq4; omega)
          have hba : b < a := by nlinarith only [ha, hb, hlt_qp, hg_pos]
          have hb1 : 1 ≤ b := by nlinarith only [hb, hq4]
          have hab : a + b = t := by nlinarith only [ht, ha, hb, hg_pos]
          have h3 : 3 * Nat.gcd p q ≤ p + q := by nlinarith only [ht, hba, hb1, hab]
          have h4 := Nat.div_le_div_right (c := Nat.gcd p q) h3
          rw [Nat.mul_div_left 3 hg_pos] at h4; clear * - h4 hdiv_lt; omega
      have hhi_p_ge2 : p + 2 ≤ r + hi_c + 2 * h := by
        by_cases hc2_lt : c2 ≤ p / 2
        · have hhi_e : hi_c = c2 := by rw [hhi_c_f]; exact min_eq_left hc2_lt
          clear * - hhi_e hcard hru hqu hu2; omega
        · have hhi_e : hi_c = p / 2 := by rw [hhi_c_f]; exact min_eq_right (by clear * - hc2_lt; omega)
          by_contra hlt
          have hr_big : 4 * h - 3 ≤ r := by clear * - hlt hhi_e hpr; omega
          have huv_small : u + v ≤ 8 := by clear * - hkv hr_big; omega
          have hcases : (r = 4 * h - 2 ∧ u = 2 ∧ v = 5) ∨ (r = 4 * h - 3 ∧ u = 2 ∧ v = 6) ∨ (r = 4 * h - 3 ∧ u = 3 ∧ v = 5) := by
            clear * - hkv hr_big huv_small hu2 hv5; omega
          have hdiv_ge : v - 1 ≤ (p + q) / Nat.gcd p q := by
            rcases hcases with ⟨hr_e, hu_e, hv_e⟩ | ⟨hr_e, hu_e, hv_e⟩ | ⟨hr_e, hu_e, hv_e⟩
            · have hg_le : Nat.gcd p q ≤ 6 := by have := Nat.gcd_le_right p (by clear * - hq4; omega : 0 < q); clear * - this hqu hu_e; omega
              have h1 : 4 * Nat.gcd p q ≤ p + q := by clear * - hg_le hpr hqu hr_e hu_e hh2; omega
              have h2 := Nat.div_le_div_right (c := Nat.gcd p q) h1
              rw [Nat.mul_div_left 4 (Nat.gcd_pos_of_pos_right p (by clear * - hq4; omega))] at h2; clear * - h2 hv_e; omega
            · have hg_le : Nat.gcd p q ≤ 3 := by
                have h2not : ¬ (2 ∣ Nat.gcd p q) := by
                  intro h2d; rcases dvd_trans h2d (Nat.gcd_dvd_left p q) with ⟨m, hm⟩; clear * - hm hpr hr_e hh2; omega
                have hdiv6 : Nat.gcd p q ∣ 6 := by rw [show 6 = q by clear * - hqu hu_e; omega]; exact Nat.gcd_dvd_right p q
                have hle6 : Nat.gcd p q ≤ 6 := Nat.le_of_dvd (by omega) hdiv6
                have hne6 : Nat.gcd p q ≠ 6 := fun he => h2not (he ▸ ⟨3, rfl⟩)
                have hne4 : Nat.gcd p q ≠ 4 := fun he => h2not (he ▸ ⟨2, rfl⟩)
                have hne2 : Nat.gcd p q ≠ 2 := fun he => h2not (by rw [he])
                have hne5 : Nat.gcd p q ≠ 5 := fun he => by rw [he] at hdiv6; omega
                clear * - hle6 hne6 hne4 hne2 hne5; omega
              have h1 : 5 * Nat.gcd p q ≤ p + q := by clear * - hg_le hpr hqu hr_e hu_e hh2; omega
              have h2 := Nat.div_le_div_right (c := Nat.gcd p q) h1
              rw [Nat.mul_div_left 5 (Nat.gcd_pos_of_pos_right p (by clear * - hq4; omega))] at h2; clear * - h2 hv_e; omega
            · by_cases hh2e : h = 2
              · have hp15 : p = 15 ∧ q = 9 := by clear * - hpr hqu hr_e hu_e hh2e; omega
                have hg3 : Nat.gcd p q = 3 := by rw [hp15.1, hp15.2]; decide
                rw [hg3, hp15.1, hp15.2]; clear * - hv_e; omega
              · have hg_le : Nat.gcd p q ≤ 9 := by have := Nat.gcd_le_right p (by clear * - hq4; omega : 0 < q); clear * - this hqu hu_e; omega
                have h1 : 4 * Nat.gcd p q ≤ p + q := by clear * - hg_le hpr hqu hr_e hu_e hh2 hh2e; omega
                have h2 := Nat.div_le_div_right (c := Nat.gcd p q) h1
                rw [Nat.mul_div_left 4 (Nat.gcd_pos_of_pos_right p (by clear * - hq4; omega))] at h2; clear * - h2 hv_e; omega
          clear * - hdiv_ge hdiv_lt hv5; omega
      have hlo_le4 : r + lo_c ≤ p - 4 := by
        clear * - hlo_c_f hkv hv5 hbase hpr hqu hqp hr2 hu2 hh2; omega
      have hlo_le_hi : r + lo_c ≤ r + hi_c := by
        have h1 : lo_c ≤ hi_c := by clear * - hlo_c_f hhi_c_f hsumc hpqs hq4 hv5; omega
        clear * - h1; omega
      rcases h3_interior_or_small_gap (p := p) (lo := r + lo_c) (hi := r + hi_c) hh2 (by clear * - hq4 hqp; omega) hlo_le4 hhi_p_ge2 hlo_le_hi with
        ⟨h1, hh1, hh1_hi, h2h1, hlo_lt, hhi_gt⟩ | hgap
      · exact hrunA h1 hh1 hh1_hi h2h1 (by clear * - hlo_lt; omega) (by clear * - hhi_gt; omega)
          (by clear * - hhi_gt hlo_le_hi hr2; omega) (by clear * - hlo_lt; omega)
      · have hhi_gt_lo : lo_c < hi_c := by clear * - hlo_c_f hhi_c_f hsumc hpqs hpr hr2 hqu hu2 hv5 hc2_1; omega
        have hgap12 : hi_c = lo_c + 1 ∨ (hi_c = lo_c + 2 ∧ (p - 1 - (r + hi_c)) % 2 = 0) := by
          rcases hgap with h | h1 | h2
          · clear * - h hhi_gt_lo; omega
          · left; clear * - h1; omega
          · right; clear * - h2; omega
        have hhi_le2 : hi_c ≤ lo_c + 2 := hgap12.elim (fun h => by clear * - h; omega) (fun h => by clear * - h; omega)
        by_cases hc2_lt : c2 < p / 2
        · have hhi_e : hi_c = c2 := by rw [hhi_c_f]; exact min_eq_left (by clear * - hc2_lt; omega)
          have hmn_ok : minSum Lc hi_c + 2 ≤ p + 1 := by
            rw [hmin_f hi_c (by rw [← hLc_len]; exact hcM.1)]; clear * - hhi_e hc2_lt; omega
          by_cases hpar_hi : (p - 1 - (r + hi_c)) % 2 = 0
          · exact hrunA ((p - 1 - (r + hi_c)) / 2)
              (by clear * - hlo_le4 hpar_hi hhi_le2 hq4 hqp; omega)
              (by clear * - hhi_p_ge2 hpar_hi hh2; omega)
              (by clear * - hlo_le4 hpar_hi hhi_le2 hq4 hqp; omega)
              (by clear * - hlo_le4 hpar_hi hhi_gt_lo hhi_le2 hq4 hqp; omega)
              (by clear * - hlo_le4 hpar_hi hhi_le2 hq4 hqp; omega)
              (fun _ => hmn_ok)
              (by clear * - hlo_le4 hpar_hi hhi_gt_lo hhi_le2 hq4 hqp; omega)
          · have hgap1 : hi_c = lo_c + 1 := by rcases hgap12 with h1 | ⟨_, h2⟩; exact h1; exact absurd h2 hpar_hi
            have hv_big : p + 2 ≤ v := by clear * - hgap1 hhi_e hlo_c_f hsumc hpqs hq4; omega
            have hmx_ok : p ≤ maxSum Lc lo_c + (v - 2) := by
              rw [hmax_f lo_c (by rw [← hLc_len]; exact hcm.1)]; clear * - hv_big; omega
            exact hrunA ((p - 1 - (r + lo_c)) / 2)
              (by clear * - hlo_le4 hgap1 hpar_hi hq4 hqp; omega)
              (by clear * - hhi_p_ge2 hgap1 hpar_hi hh2; omega)
              (by clear * - hlo_le4 hgap1 hpar_hi hq4 hqp; omega)
              (by clear * - hlo_le4 hgap1 hpar_hi hq4 hqp; omega)
              (by clear * - hlo_le4 hgap1 hpar_hi hq4 hqp; omega)
              (by clear * - hlo_le4 hgap1 hpar_hi hq4 hqp; omega) (fun _ => hmx_ok)
        · have hhi_e : hi_c = p / 2 := by rw [hhi_c_f]; exact min_eq_right (by clear * - hc2_lt; omega)
          have hmn_hi : minSum Lc hi_c = 2 * (p / 2) := by
            rw [hmin_f hi_c (by rw [← hLc_len]; exact hcM.1), hhi_e]
          by_cases htry_hi : (p - 1 - (r + hi_c)) % 2 = 0 ∧ minSum Lc hi_c + 2 ≤ p + 1
          · exact hrunA ((p - 1 - (r + hi_c)) / 2)
              (by clear * - hlo_le4 htry_hi hhi_le2 hq4 hqp; omega)
              (by clear * - hhi_p_ge2 htry_hi hh2; omega)
              (by clear * - hlo_le4 htry_hi hhi_le2 hq4 hqp; omega)
              (by clear * - hlo_le4 htry_hi hhi_gt_lo hhi_le2 hq4 hqp; omega)
              (by clear * - hlo_le4 htry_hi hhi_le2 hq4 hqp; omega)
              (fun _ => htry_hi.2)
              (by clear * - hlo_le4 htry_hi hhi_gt_lo hhi_le2 hq4 hqp; omega)
          · have hr_mod4 : v = 5 → r % 4 = 0 := by
              intro hv5e; subst hv5e
              have hlt_qp : q < p := by
                by_contra hge; have hpe : p = q := by clear * - hqp hge; omega
                exact hbase ⟨by clear * - hpr hqu hpe; omega, rfl⟩
              have hgd : Nat.gcd p q ∣ (p + q) := Nat.dvd_add (Nat.gcd_dvd_left p q) (Nat.gcd_dvd_right p q)
              rcases hgd with ⟨t, ht⟩
              rcases Nat.gcd_dvd_left p q with ⟨a, ha⟩; rcases Nat.gcd_dvd_right p q with ⟨b, hb⟩
              have hg_pos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_right p (by clear * - hq4; omega)
              have hba : b < a := by nlinarith only [ha, hb, hlt_qp, hg_pos]
              have hb1 : 1 ≤ b := by nlinarith only [hb, hq4]
              have hab : a + b = t := by nlinarith only [ht, ha, hb, hg_pos]
              have ht_e : (p + q) / Nat.gcd p q = t := by rw [ht, Nat.mul_div_right _ hg_pos]
              have ht3 : t = 3 := by clear * - hdiv_lt ht_e hba hb1 hab; omega
              have ha2b1 : a = 2 ∧ b = 1 := by clear * - hba hb1 hab ht3; omega
              have hr2u : r = 2 * u := by nlinarith only [ha, hb, ha2b1, hpr, hqu]
              clear * - hr2u hkv; omega
            have hmx_ok : p ≤ maxSum Lc lo_c + (v - 2) := by
              rw [hmax_f lo_c (by rw [← hLc_len]; exact hcm.1)]
              by_cases hv5e : v = 5
              · have h4 := hr_mod4 hv5e
                rcases hgap12 with h1 | ⟨h2, hpar2⟩
                · clear * - h1 hhi_e hlo_c_f hv5e h4 hpr; omega
                · clear * - h2 hpar2 hhi_e hlo_c_f hv5e h4 hpr; omega
              · rcases hgap12 with h1 | ⟨h2, hpar2⟩
                · clear * - h1 hhi_e hlo_c_f hv5 hv5e htry_hi hmn_hi hpr; omega
                · clear * - h2 hpar2 hhi_e hlo_c_f hv5 hv5e htry_hi hmn_hi hpr; omega
            have hpar_lo : (p - 1 - (r + lo_c)) % 2 = 0 := by
              rcases hgap12 with h1 | ⟨h2, hpar2⟩
              · by_contra hodd; apply htry_hi
                refine ⟨by clear * - h1 hodd hlo_le4 hq4 hqp; omega, ?_⟩
                clear * - h1 hhi_e hlo_c_f hmn_hi hv5 hpr hr2; omega
              · clear * - h2 hpar2 hlo_le4 hq4 hqp; omega
            exact hrunA ((p - 1 - (r + lo_c)) / 2)
              (by clear * - hlo_le4 hpar_lo hq4 hqp; omega)
              (by clear * - hhi_p_ge2 hpar_lo hhi_le2 hh2; omega)
              (by clear * - hlo_le4 hpar_lo hq4 hqp; omega)
              (by clear * - hlo_le4 hpar_lo hq4 hqp; omega)
              (by clear * - hlo_le4 hpar_lo hhi_gt_lo hq4 hqp; omega)
              (by clear * - hlo_le4 hpar_lo hhi_gt_lo hq4 hqp; omega)
              (fun _ => hmx_ok)

/-- Helper for `h3_A1_m1_div_r3_1_w3`: branch `1 ≤ c1` (`Lc = 1^{c1} ++ 2^{c2}`). -/
private lemma h3_A1_m1_div_r3_1_w3_cpos {d h p q k v c1 c2 : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpqs : p + q + 1 = d)
    (hk2 : 2 ≤ k) (hv4 : 4 ≤ v) (hsumb : 3 * k + 1 = d) (hp3 : p % 3 = 0)
    (hc1_1 : 1 ≤ c1) (hc2_1 : 1 ≤ c2)
    (hsumc : v + c1 + 2 * c2 = d) (hcard : (k + 1) + (c1 + c2 + 1) + 2 * h = p + q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate k 3 + Multiset.replicate 1 1 ∧
      fullCycleType z = v ::ₘ (Multiset.replicate c1 1 + Multiset.replicate c2 2) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set r := p / 3; set u := q / 3
  have hpr : 3 * r = p := by clear * - hp3; omega
  have hqu : 3 * u = q := by clear * - hpr hsumb hpqs; omega
  have hr2 : 2 ≤ r := by clear * - hpr hq4 hqp; omega
  have hu2 : 2 ≤ u := by clear * - hqu hq4; omega
  have hru : r + u = k := by clear * - hpr hqu hsumb hpqs; omega
  by_cases hspecial : v = 4 ∧ c1 = 1 ∧ r % 4 = 3
  · rcases hspecial with ⟨rfl, rfl, hr3⟩
    have hu3 : u % 4 = 3 := by clear * - hsumc hcard hsumb hpqs hpr hqu hru hr3; omega
    have h2h_e : 4 * h + 2 = r + u := by clear * - hsumc hcard hsumb hpqs hpr hqu hru; omega
    have hc2_e : c2 = 2 * k - 2 * h - 3 := by clear * - hsumc hcard hsumb hpqs hpr hqu hru; omega
    set h1 := (r + 1) / 4; set h2 := (u - 3) / 4
    have hh1_1 : 1 ≤ h1 := by dsimp only [h1]; clear * - hr2 hr3; omega
    have hh12 : h1 + h2 = h := by dsimp only [h1, h2]; clear * - h2h_e hr3 hu3; omega
    set b1' : Multiset ℕ := Multiset.replicate (r - 1) 3
    set b2' : Multiset ℕ := Multiset.replicate (u - 1) 3 + {1}
    set c1' : Multiset ℕ := {1} + Multiset.replicate ((3 * r - 5) / 2) 2
    set c2' : Multiset ℕ := Multiset.replicate ((3 * u - 1) / 2) 2
    have hb2p : ∀ x ∈ b2', 0 < x := fun x hx =>
      (Multiset.mem_add.mp hx).elim (fun h1' => by have := (Multiset.mem_replicate.mp h1').2; omega)
        (fun h2' => by have := Multiset.mem_singleton.mp h2'; omega)
    have hc2p : ∀ y ∈ c2', 0 < y := fun y hy => by rw [(Multiset.mem_replicate.mp hy).2]; omega
    have hb2s : 2 + b2'.sum = q := by
      simp only [b2', Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_singleton, smul_eq_mul]
      clear * - hqu hu2; omega
    have hc2s : 1 + c2'.sum = q := by
      simp only [c2', Multiset.sum_replicate, smul_eq_mul]; clear * - hqu hu2 hu3; omega
    have ht1 : HasR1Edge (p - 1) (p - 1) (2 ::ₘ b1') (3 ::ₘ c1') 2 3 :=
      hasR1Edge_universal (h := h1) hh1_1 (by clear * - hq4 hqp; omega) le_rfl (by omega) (by omega) (by omega)
        (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; omega)
        (fun y hy => (Multiset.mem_add.mp hy).elim (fun h1' => by rw [Multiset.mem_singleton.mp h1'])
          (fun h2' => by rw [(Multiset.mem_replicate.mp h2').2]; omega))
        (by simp only [b1', Multiset.sum_replicate, smul_eq_mul]; clear * - hpr hr2; omega)
        (by simp only [c1', Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_replicate, smul_eq_mul]; clear * - hpr hr2 hr3; omega)
        (by simp only [b1', c1', Multiset.card_cons, Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate]
            dsimp only [h1]; clear * - hpr hr2 hr3; omega)
    have ht2 : HasR1Edge q (q - 1) (2 ::ₘ b2') (1 ::ₘ c2') 2 1 := by
      by_cases h20 : h2 = 0
      · have hce : b2'.card + c2'.card + 1 = q - 1 := by
          simp only [b2', c2', Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton]
          dsimp only [h2] at h20; clear * - h20 hqu hu2 hu3; omega
        exact hasR1Edge_cast rfl hce (h2_hasR1Edge_h0_of_one (by clear * - hce hq4; omega) (by omega) le_rfl (by omega)
          hb2p hc2p hb2s hc2s (by clear * - hce hq4; omega)
          (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self 1)))))
      · exact hasR1Edge_universal (h := h2) (by clear * - h20; omega) (by clear * - hq4; omega)
          (by clear * - hq4; omega) (by omega) le_rfl (by omega) hb2p hc2p hb2s hc2s
          (by simp only [b2', c2', Multiset.card_cons, Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton]
              dsimp only [h2]; clear * - hqu hu2 hu3; omega)
    have hby : 3 ::ₘ 3 ::ₘ (b1' + b2') = Multiset.replicate k 3 + Multiset.replicate 1 1 := by
      dsimp only [b1', b2']
      conv_rhs => rw [show k = 1 + 1 + ((r - 1) + (u - 1)) by clear * - hru hr2 hu2; omega]
      simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; abel
    have hcz : 4 ::ₘ 2 ::ₘ (c1' + c2') = 4 ::ₘ (Multiset.replicate 1 1 + Multiset.replicate c2 2) := by
      dsimp only [c1', c2']
      conv_rhs => rw [show c2 = 1 + ((3 * r - 5) / 2 + (3 * u - 1) / 2) by clear * - hc2_e hru h2h_e hr2 hu2 hr3 hu3; omega]
      simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]; abel
    exact h2_real_cast (by clear * - hpqs; omega) (by rw [show (p - p) + (q + 1 - q) = 1 by clear * - hq4; omega]) hby hcz
      (glue_2y_opB (d₁ := p) (d₂ := q + 1) (w := 3) (w' := 3) (v₁ := 4) (v₂ := 2)
        (by clear * - hq4 hqp; omega) (by clear * - hq4; omega) (by clear * - hq4; omega) (by omega) (by omega) (by omega) le_rfl (by omega)
        ht1 (by simpa using ht2))
  · set Lc := List.replicate c1 1 ++ List.replicate c2 2
    set Lb := List.replicate 1 1 ++ List.replicate (k - 1) 3
    have hLc_coe : (Lc : Multiset ℕ) = Multiset.replicate c1 1 + Multiset.replicate c2 2 := by
      simp [Lc, ← Multiset.coe_add, Multiset.coe_replicate]
    have hsc : Lc.Pairwise (· ≤ ·) := List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
      List.pairwise_replicate.mpr (Or.inr le_rfl), fun a ha b hb => by rw [(List.mem_replicate.mp ha).2, (List.mem_replicate.mp hb).2]; omega⟩
    have hcp : ∀ y ∈ Lc, 1 ≤ y := fun y hy =>
      (List.mem_append.mp hy).elim (fun h1 => by rw [(List.mem_replicate.mp h1).2]) (fun h2 => by rw [(List.mem_replicate.mp h2).2]; omega)
    have hcle : ∀ y ∈ Lc, y ≤ v := fun y hy => by
      rcases List.mem_append.mp hy with h1 | h2 <;> [rw [(List.mem_replicate.mp h1).2]; rw [(List.mem_replicate.mp h2).2]] <;> (clear * - hv4; omega)
    have hcmid : ∃ y ∈ Lc, 2 ≤ y ∧ y < v :=
      ⟨2, List.mem_append_right _ (List.mem_replicate.mpr ⟨by clear * - hc2_1; omega, rfl⟩), le_rfl, by clear * - hv4; omega⟩
    have hgc : maxGapOk (v - 2) Lc := by
      intro i hi
      have h1 : 1 ≤ Lc[i]'(by omega) := hcp _ (List.getElem_mem _)
      have h2 : Lc[i + 1]'hi ≤ 2 :=
        (List.mem_append.mp (List.getElem_mem hi)).elim
          (fun h => by rw [(List.mem_replicate.mp h).2]; omega) (fun h => by rw [(List.mem_replicate.mp h).2])
      clear * - h1 h2 hv4; omega
    have hLc_len : Lc.length = c1 + c2 := by simp only [Lc, List.length_append, List.length_replicate]
    have hLc_sum : Lc.sum = c1 + 2 * c2 := by simp only [Lc, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]; ring
    have hex_p := h3_const1_m1_exact_le (w := 3) (k := k) (t := p) le_rfl (by clear * - hk2; omega)
      (by clear * - hq4 hqp; omega) (by clear * - hsumb hpqs hq4; omega)
    have hex_p1 := h3_const1_m1_exact_le (w := 3) (k := k) (t := p + 1) le_rfl (by clear * - hk2; omega)
      (by clear * - hq4 hqp; omega) (by clear * - hsumb hpqs hq4; omega)
    have hlo_b : gcMinK Lb 3 p = r := hex_p.1
    have hhi_b : gcMaxK Lb 3 (p + 1) = r := by
      change gcMaxK (List.replicate 1 1 ++ List.replicate (k - 1) 3) 3 (p + 1) = r
      rw [hex_p1.2]; clear * - hpr hr2; omega
    have hmin_f : ∀ t ≤ c1 + c2, minSum Lc t = if t ≤ c1 then t else c1 + 2 * (t - c1) := by
      intro t ht; unfold minSum
      by_cases h1 : t ≤ c1
      · rw [if_pos h1, show Lc = List.replicate c1 1 ++ List.replicate c2 2 from rfl,
          List.take_append_of_le_length (by rw [List.length_replicate]; exact h1),
          List.take_replicate, min_eq_left h1, List.sum_replicate, smul_eq_mul, mul_one]
      · rw [if_neg h1, show Lc = List.replicate c1 1 ++ List.replicate c2 2 from rfl,
          List.take_append, List.length_replicate, List.take_replicate, List.take_replicate,
          min_eq_right (by clear * - h1; omega : c1 ≤ t), min_eq_left (by clear * - ht h1; omega),
          List.sum_append, List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul, mul_one]
        ring
    have hmax_f : ∀ t ≤ c1 + c2, maxSum Lc t = if t ≤ c2 then 2 * t else 2 * c2 + (t - c2) := by
      intro t ht; unfold maxSum; rw [hLc_len]
      rw [show Lc = List.replicate c1 1 ++ List.replicate c2 2 from rfl,
        List.drop_append, List.length_replicate, List.drop_replicate, List.drop_replicate,
        List.sum_append, List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul, mul_one]
      split_ifs with h1 <;> (clear * - ht h1; omega)
    have hsb := sh_const1_list_pairwise 1 (k - 1) 3 (by omega)
    have hLb_s : Lb.sum + 3 = d := h3_const1_sum_add_w (by clear * - hk2; omega) hsumb
    have hlo_le : r + gcMinK Lc v p ≤ p - 3 := by
      have h1 := h3_lo_p_le_sub3 (w := 3) (v := v) hsb hsc
        (fun x hx => by rcases sh_const1_list_mem hx with rfl | rfl <;> omega)
        hcle le_rfl (by clear * - hv4; omega) hh2 hq4 hqp le_rfl hpqs hLb_s
        (by clear * - hLc_sum hsumc; omega) (by simp only [List.length_append, List.length_replicate, hLc_len]; clear * - hcard hk2; omega)
      rw [← hlo_b]; exact h1
    have hhi_ge : p ≤ r + gcMaxK Lc v (p + 1) + 2 * h := by
      have h1 := h3_hi_p_ge_sub_2h (w := 3) (v := v) hsb hsc
        (fun x hx => by rcases sh_const1_list_mem hx with rfl | rfl <;> omega)
        hcp le_rfl (by clear * - hv4; omega) hh2 hq4 hqp le_rfl hpqs hLb_s
        (by clear * - hLc_sum hsumc; omega) (by simp only [List.length_append, List.length_replicate, hLc_len]; clear * - hcard hk2; omega)
      change p - 2 * h ≤ gcMaxK Lb 3 (p + 1) + gcMaxK Lc v (p + 1) at h1
      rw [hhi_b] at h1; clear * - h1; omega
    set lo_c := gcMinK Lc v p; set hi_c := gcMaxK Lc v (p + 1)
    have hcm := gcMinK_spec (L := Lc) (w := v) (t := p) (by clear * - hLc_sum hsumc hpqs hq4 hv4; omega)
    have hcM := gcMaxK_spec (L := Lc) (w := v) (t := p + 1) (by clear * - hv4; omega)
      (by clear * - hq4 hqp; omega) (by clear * - hLc_sum hsumc hpqs hq4 hv4; omega)
    have h1_in : 1 ∈ Lc := List.mem_append_left _ (List.mem_replicate.mpr ⟨by clear * - hc1_1; omega, rfl⟩)
    have hrunA : ∀ h1, 1 ≤ h1 → h1 ≤ h - 1 → 2 * h1 + 1 ≤ p →
        r + lo_c ≤ p - 1 - 2 * h1 → p - 1 - 2 * h1 ≤ r + hi_c →
        (r + hi_c = p - 1 - 2 * h1 → minSum Lc hi_c + 2 ≤ p + 1) →
        (r + lo_c = p - 1 - 2 * h1 → p ≤ maxSum Lc lo_c + (v - 2)) →
        ∃ x y z : Perm (Fin d),
          fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
          fullCycleType y = Multiset.replicate k 3 + Multiset.replicate 1 1 ∧
          fullCycleType z = v ::ₘ (Multiset.replicate c1 1 + Multiset.replicate c2 2) ∧
          x * y * z = 1 ∧ Transitive x y z := by
      intro h1 hh1 hh1_hi h2h1 hloT hhiT hrT hlT
      rw [← hLc_coe]
      exact h3_A1_m1_modeA (rfl : Lb = _) hq4 hqp le_rfl hpqs le_rfl hk2 (by clear * - hv4; omega) (by clear * - hv4; omega) hsumb
        hsc hcp hcle hcmid hgc (by clear * - hLc_sum hsumc; omega) (by clear * - hLc_len hcard; omega)
        hh1 hh1_hi h2h1 (by rw [hlo_b]; exact hloT) (by rw [hhi_b]; exact hhiT)
        (fun heq => Or.inl (hrT (by rw [hhi_b] at heq; exact heq)))
        (fun heq => Or.inl (hlT (by rw [hlo_b] at heq; exact heq)))
    have hrunB2 : 2 * h + 1 ≤ p → r + lo_c ≤ p - 1 - 2 * h → p - 1 - 2 * h ≤ r + hi_c - 1 →
        (r + lo_c = p - 1 - 2 * h → p ≤ maxSum Lc lo_c + (v - 2)) →
        ∃ x y z : Perm (Fin d),
          fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
          fullCycleType y = Multiset.replicate k 3 + Multiset.replicate 1 1 ∧
          fullCycleType z = v ::ₘ (Multiset.replicate c1 1 + Multiset.replicate c2 2) ∧
          x * y * z = 1 ∧ Transitive x y z := by
      intro h2h1 hloT hhiT hlT
      rw [← hLc_coe]
      exact h3_A1_m1_B2_1inC (rfl : Lb = _) hh2 hq4 hqp le_rfl hpqs le_rfl hk2 (by clear * - hv4; omega) (by clear * - hv4; omega) hsumb
        hsc hcp hcle hcmid hgc (by clear * - hLc_sum hsumc; omega) (by clear * - hLc_len hcard; omega) h1_in h2h1
        (by rw [hlo_b]; exact hloT) (by rw [hhi_b]; exact hhiT)
        (fun heq => Or.inl (hlT (by rw [hlo_b] at heq; exact heq)))
    have hlo_c_L : lo_c ≤ c1 + c2 := by rw [← hLc_len]; exact hcm.1
    have hhi_c_L : hi_c ≤ c1 + c2 := by rw [← hLc_len]; exact hcM.1
    have hlo_c_ub : lo_c ≤ (p + 2 - v) / 2 ∨ (2 * c2 < p + 2 - v ∧ lo_c = c2 + (p + 1 - v - 2 * c2)) := by
      by_cases h1 : (p + 2 - v) / 2 ≤ c2
      · left; by_contra hgt
        have h2 := hcm.2.2 ((p + 2 - v) / 2) (by clear * - hgt; omega)
        rw [hmax_f _ (by clear * - h1; omega), if_pos h1] at h2; clear * - h2 hv4; omega
      · right; refine ⟨by clear * - h1; omega, ?_⟩
        have hle1 : lo_c ≤ c2 + (p + 1 - v - 2 * c2) := by
          by_contra hgt
          have h2 := hcm.2.2 (c2 + (p + 1 - v - 2 * c2)) (by clear * - hgt; omega)
          rw [hmax_f _ (by clear * - hsumc hpqs hq4; omega)] at h2
          split_ifs at h2 with hc <;> (clear * - h2 hc hv4 h1; omega)
        have hge1 : c2 + (p + 1 - v - 2 * c2) ≤ lo_c := by
          have h2 : p ≤ maxSum Lc lo_c + (v - 1) := hcm.2.1
          rw [hmax_f lo_c hlo_c_L] at h2
          split_ifs at h2 with hc <;> (clear * - h2 hc hv4 h1; omega)
        clear * - hle1 hge1; omega
    have hhi_c_lb : min (c1 + c2) (if p ≤ c1 then p else (p + c1) / 2) ≤ hi_c := by
      set t := min (c1 + c2) (if p ≤ c1 then p else (p + c1) / 2)
      by_contra hlt
      have hbig := hcM.2.2 t (by rw [hLc_len]; exact min_le_left _ _) (by clear * - hlt; omega)
      rw [hmin_f t (min_le_left _ _)] at hbig
      by_cases hp_c1 : p ≤ c1
      · have ht_e : t = min (c1 + c2) p := by dsimp only [t]; rw [if_pos hp_c1]
        rw [ht_e] at hbig
        by_cases htc : min (c1 + c2) p ≤ c1
        · rw [if_pos htc] at hbig; clear * - hbig hp_c1 htc; omega
        · rw [if_neg htc] at hbig; clear * - hbig hp_c1 htc; omega
      · have ht_e : t = min (c1 + c2) ((p + c1) / 2) := by dsimp only [t]; rw [if_neg hp_c1]
        rw [ht_e] at hbig
        by_cases htc : min (c1 + c2) ((p + c1) / 2) ≤ c1
        · rw [if_pos htc] at hbig; clear * - hbig hp_c1 htc; omega
        · rw [if_neg htc] at hbig; clear * - hbig hp_c1 htc; omega
    by_cases hint : ∃ h1, 1 ≤ h1 ∧ h1 ≤ h - 1 ∧ 2 * h1 + 1 ≤ p ∧ r + lo_c + 1 ≤ p - 1 - 2 * h1 ∧ p - 1 - 2 * h1 ≤ r + hi_c - 1
    · rcases hint with ⟨h1, hh1, hh1_hi, h2h1, hlo_lt, hhi_gt⟩
      exact hrunA h1 hh1 hh1_hi h2h1 (by clear * - hlo_lt; omega) (by clear * - hhi_gt; omega)
        (by clear * - hhi_gt hlo_lt; omega) (by clear * - hlo_lt; omega)
    · by_cases htry_A_hi : ∃ h1, 1 ≤ h1 ∧ h1 ≤ h - 1 ∧ 2 * h1 + 1 ≤ p ∧ p - 1 - 2 * h1 = r + hi_c ∧
          r + lo_c ≤ r + hi_c ∧ minSum Lc hi_c + 2 ≤ p + 1 ∧ (lo_c = hi_c → p ≤ maxSum Lc lo_c + (v - 2))
      · rcases htry_A_hi with ⟨h1, hh1, hh1_hi, h2h1, heq, hle, hrt, hlt⟩
        exact hrunA h1 hh1 hh1_hi h2h1 (by clear * - heq hle; omega) (by clear * - heq; omega)
          (fun _ => hrt) (fun h => hlt (by clear * - heq h; omega))
      · by_cases htry_A_lo : ∃ h1, 1 ≤ h1 ∧ h1 ≤ h - 1 ∧ 2 * h1 + 1 ≤ p ∧ p - 1 - 2 * h1 = r + lo_c ∧
            lo_c < hi_c ∧ p ≤ maxSum Lc lo_c + (v - 2)
        · rcases htry_A_lo with ⟨h1, hh1, hh1_hi, h2h1, heq, hlt, hlok⟩
          exact hrunA h1 hh1 hh1_hi h2h1 (by clear * - heq; omega) (by clear * - heq hlt; omega)
            (by clear * - heq hlt; omega) (fun _ => hlok)
        · by_cases htry_B2 : 2 * h + 1 ≤ p ∧ r + lo_c ≤ p - 1 - 2 * h ∧ p - 1 - 2 * h ≤ r + hi_c - 1 ∧
              (r + lo_c = p - 1 - 2 * h → p ≤ maxSum Lc lo_c + (v - 2))
          · exact hrunB2 htry_B2.1 htry_B2.2.1 htry_B2.2.2.1 htry_B2.2.2.2
          · exfalso
            have hnot_all : Lc = [] ∨ ∃ y ∈ Lc, y < v := Or.inr ⟨1, h1_in, by clear * - hv4; omega⟩
            have hlo_le_hi : lo_c ≤ hi_c :=
              le_trans (gcMinK_mono (by omega : p ≤ p + 1) (by clear * - hLc_sum hsumc hpqs hq4 hv4; omega))
                (gcMinK_le_gcMaxK hsc hcp hcle (by clear * - hv4; omega) (by clear * - hq4 hqp; omega)
                  (by clear * - hLc_sum hsumc hpqs hq4 hv4; omega) hnot_all)
            have hhi_gap2 : lo_c + 2 ≤ hi_c ∨ (v = 4 ∧ c1 = 1 ∧ r % 2 = 0 ∧ p ≤ maxSum Lc lo_c + (v - 2)) := by
              have hmx_lo := hmax_f lo_c hlo_c_L
              rcases hlo_c_ub with hlo1 | ⟨h2c2, hlo2⟩
              · by_cases hp_le_c1 : p ≤ c1
                · rw [if_pos hp_le_c1] at hhi_c_lb
                  left; clear * - hhi_c_lb hp_le_c1 hlo1 hv4 hq4 hqp hc2_1; omega
                · rw [if_neg hp_le_c1] at hhi_c_lb
                  by_cases hsum_sm : c1 + c2 < (p + c1) / 2
                  · left; clear * - hlo1 hhi_c_lb hsum_sm hsumc hpqs hqu hu2 hc1_1 hc2_1 hv4; omega
                  · have hhi_e : (p + c1) / 2 ≤ hi_c := by clear * - hhi_c_lb hsum_sm; omega
                    by_cases hv4c1 : v = 4 ∧ c1 = 1 ∧ r % 2 = 0
                    · right; refine ⟨hv4c1.1, hv4c1.2.1, hv4c1.2.2, ?_⟩
                      have hcm21 : p ≤ maxSum Lc lo_c + (v - 1) := hcm.2.1
                      rw [hmx_lo] at hcm21 ⊢
                      split_ifs at hcm21 ⊢ with hc <;> (clear * - hcm21 hc hv4c1 hpr hsumc hpqs hq4; omega)
                    · left; clear * - hhi_e hlo1 hv4 hc1_1 hv4c1 hpr hr2; omega
              · left
                by_cases hp_le_c1 : p ≤ c1
                · rw [if_pos hp_le_c1] at hhi_c_lb
                  clear * - hhi_c_lb hp_le_c1 h2c2 hlo2 hsumc hpqs hqu hu2 hv4 hc2_1; omega
                · rw [if_neg hp_le_c1] at hhi_c_lb
                  clear * - hhi_c_lb hp_le_c1 h2c2 hlo2 hsumc hpqs hqu hu2 hv4 hc2_1; omega
            rcases hhi_gap2 with hgap2 | ⟨hv4e, hc1e, hrev, hlt_ok⟩
            · by_cases hlo3 : r + lo_c = p - 3
              · apply htry_A_lo; refine ⟨1, le_rfl, by clear * - hh2; omega, by clear * - hq4 hqp; omega,
                  by clear * - hlo3; omega, by clear * - hgap2; omega, ?_⟩
                have hmx_lo := hmax_f lo_c hlo_c_L; have hcm21 : p ≤ maxSum Lc lo_c + (v - 1) := hcm.2.1
                rw [hmx_lo] at hcm21 ⊢; split_ifs at hcm21 ⊢ with hc
                · clear * - hcm21 hc hlo3 hpr hr2 hv4 hsumc hcard hpqs hru hqu hu2 hh2 hc1_1 hqp; omega
                · clear * - hcm21 hc hlo3 hpr hr2 hv4 hsumc hcard hpqs hru hqu hu2 hh2 hc1_1 hqp; omega
              · by_cases hhi_sm : r + hi_c + 2 * h ≤ p + 1
                · by_cases hhi0 : r + hi_c + 2 * h = p
                  · apply htry_B2; refine ⟨by clear * - hhi0 hgap2; omega, by clear * - hhi0 hgap2; omega,
                      by clear * - hhi0 hgap2; omega, fun heq => by clear * - heq hhi0 hgap2; omega⟩
                  · have hhi1 : r + hi_c + 2 * h = p + 1 := by clear * - hhi_sm hhi0 hhi_ge; omega
                    by_cases hlt_s : r + lo_c < p - 1 - 2 * h
                    · apply htry_B2; refine ⟨by clear * - hhi1 hgap2; omega, by clear * - hlt_s; omega,
                        by clear * - hhi1 hgap2; omega, fun heq => by clear * - heq hlt_s; omega⟩
                    · have hgap_e : hi_c = lo_c + 2 := by clear * - hhi1 hlt_s hgap2; omega
                      by_cases hrt_ok : minSum Lc hi_c + 2 ≤ p + 1
                      · apply htry_A_hi; refine ⟨h - 1, by clear * - hh2; omega, le_rfl, by clear * - hhi1 hh2; omega,
                          by clear * - hhi1 hh2; omega, by clear * - hgap_e; omega, hrt_ok, by clear * - hgap_e; omega⟩
                      · by_cases hlt_ok' : p ≤ maxSum Lc lo_c + (v - 2)
                        · apply htry_B2; refine ⟨by clear * - hhi1 hgap2; omega, by clear * - hhi1 hgap_e; omega,
                            by clear * - hhi1 hgap_e; omega, fun _ => hlt_ok'⟩
                        · have hmn_e : minSum Lc hi_c = p := by have h1 : minSum Lc hi_c + 1 ≤ p + 1 := hcM.2.1; clear * - h1 hrt_ok; omega
                          have hmx_e : maxSum Lc lo_c + (v - 1) = p := by have h1 : p ≤ maxSum Lc lo_c + (v - 1) := hcm.2.1; clear * - h1 hlt_ok' hv4; omega
                          rw [hmin_f hi_c hhi_c_L] at hmn_e; rw [hmax_f lo_c hlo_c_L] at hmx_e
                          have hv4c1r3 : v = 4 ∧ c1 = 1 ∧ r % 4 = 3 := by
                            by_cases hm1 : hi_c ≤ c1 <;> by_cases hm2 : lo_c ≤ c2 <;>
                              (simp only [hm1, hm2, ↓reduceIte] at hmn_e hmx_e;
                               clear * - hmn_e hmx_e hm1 hm2 hgap_e hhi_c_L hv4 hc1_1 hpr hr2 hhi1 hh2; omega)
                          exact hspecial hv4c1r3
                · rcases h3_interior_or_small_gap (p := p) (lo := r + lo_c) (hi := r + hi_c) hh2
                    (by clear * - hq4 hqp; omega) (by clear * - hlo_le hlo3; omega) (by clear * - hhi_sm; omega)
                    (by clear * - hgap2; omega) with
                    ⟨h1, hh1, hh1_hi, h2h1, hlo_lt, hhi_gt⟩ | hgap
                  · exact hint ⟨h1, hh1, hh1_hi, h2h1, hlo_lt, hhi_gt⟩
                  · have hgap_e : hi_c = lo_c + 2 ∧ (p - 1 - (r + hi_c)) % 2 = 0 := by
                      rcases hgap with h | h1 | h2
                      · clear * - h hgap2; omega
                      · clear * - h1 hgap2; omega
                      · clear * - h2; omega
                    by_cases hrt_ok : minSum Lc hi_c + 2 ≤ p + 1
                    · apply htry_A_hi; refine ⟨(p - 1 - (r + hi_c)) / 2,
                        by clear * - hlo_le hlo3 hgap_e hq4 hqp; omega,
                        by clear * - hhi_sm hgap_e hh2; omega,
                        by clear * - hlo_le hlo3 hgap_e hq4 hqp; omega,
                        by clear * - hlo_le hlo3 hgap_e hq4 hqp; omega,
                        by clear * - hgap_e; omega, hrt_ok, by clear * - hgap_e; omega⟩
                    · by_cases hlt_ok' : p ≤ maxSum Lc lo_c + (v - 2)
                      · apply htry_A_lo; refine ⟨(p - 1 - (r + lo_c)) / 2,
                          by clear * - hlo_le hlo3 hgap_e hq4 hqp; omega,
                          by clear * - hhi_sm hgap_e hh2; omega,
                          by clear * - hlo_le hlo3 hgap_e hq4 hqp; omega,
                          by clear * - hlo_le hlo3 hgap_e hq4 hqp; omega,
                          by clear * - hgap_e; omega, hlt_ok'⟩
                      · have hmn_e : minSum Lc hi_c = p := by have h1 : minSum Lc hi_c + 1 ≤ p + 1 := hcM.2.1; clear * - h1 hrt_ok; omega
                        have hmx_e : maxSum Lc lo_c + (v - 1) = p := by have h1 : p ≤ maxSum Lc lo_c + (v - 1) := hcm.2.1; clear * - h1 hlt_ok' hv4; omega
                        rw [hmin_f hi_c hhi_c_L] at hmn_e; rw [hmax_f lo_c hlo_c_L] at hmx_e
                        have hv4c1r3 : v = 4 ∧ c1 = 1 ∧ r % 4 = 3 := by
                          by_cases hm1 : hi_c ≤ c1 <;> by_cases hm2 : lo_c ≤ c2 <;>
                            (simp only [hm1, hm2, ↓reduceIte] at hmn_e hmx_e;
                             clear * - hmn_e hmx_e hm1 hm2 hgap_e hhi_c_L hlo_le hlo3 hv4 hc1_1 hpr hr2; omega)
                        exact hspecial hv4c1r3
            · -- v = 4, c1 = 1, r even, p <= maxSum Lc lo_c + 2!
              have hr6 : 6 ≤ r := by clear * - hv4e hc1e hrev hsumc hcard hsumb hpqs hpr hqu hru hqp hh2; omega
              have hlo_e : lo_c = p / 2 - 1 := by
                have h1 : p / 2 - 1 ≤ c2 := by clear * - hsumc hpqs hq4 hv4e hc1e; omega
                have hle : lo_c ≤ p / 2 - 1 := by
                  by_contra hgt; have h2 := hcm.2.2 (p / 2 - 1) (by clear * - hgt; omega)
                  rw [hmax_f _ (by clear * - h1; omega), if_pos h1] at h2; clear * - h2 hv4e hpr hrev; omega
                have hge : p / 2 - 1 ≤ lo_c := by
                  have h2 : p ≤ maxSum Lc lo_c + (v - 1) := hcm.2.1; rw [hmax_f lo_c hlo_c_L] at h2
                  split_ifs at h2 with hc <;> (clear * - h2 hc hv4e hpr hrev h1; omega)
                clear * - hle hge; omega
              have hhi_e : hi_c = p / 2 := by
                have h1 : p / 2 ≤ 1 + c2 := by clear * - hsumc hpqs hq4 hv4e hc1e; omega
                have hge : p / 2 ≤ hi_c := by
                  by_contra hlt; have h2 := hcM.2.2 (p / 2) (by rw [hLc_len]; clear * - h1 hc1e; omega) (by clear * - hlt; omega)
                  rw [hmin_f _ (by clear * - h1 hc1e; omega)] at h2
                  split_ifs at h2 with hc <;> (clear * - h2 hc hc1e hpr hrev; omega)
                have hle : hi_c ≤ p / 2 := by
                  have h2 : minSum Lc hi_c + 1 ≤ p + 1 := hcM.2.1; rw [hmin_f hi_c hhi_c_L] at h2
                  split_ifs at h2 with hc <;> (clear * - h2 hc hc1e hpr hrev; omega)
                clear * - hle hge; omega
              have hmn_hi_ok : minSum Lc hi_c + 2 ≤ p + 1 := by
                rw [hmin_f hi_c hhi_c_L, if_neg (by clear * - hhi_e hc1e hpr hr6; omega), hhi_e, hc1e]
                clear * - hpr hr6 hrev; omega
              by_cases hhi0 : r + hi_c + 2 * h = p
              · exact htry_B2 ⟨by clear * - hhi0 hlo_e hhi_e hpr hr6; omega,
                  by clear * - hhi0 hlo_e hhi_e; omega, by clear * - hhi0; omega, fun _ => hlt_ok⟩
              · by_cases hpar_hi : (p - 1 - (r + hi_c)) % 2 = 0
                · exact htry_A_hi ⟨(p - 1 - (r + hi_c)) / 2,
                    by clear * - hhi_e hpr hr6 hrev hpar_hi; omega,
                    by clear * - hhi_ge hhi0 hpar_hi hh2; omega,
                    by clear * - hhi_e hpr hr6 hrev hpar_hi; omega,
                    by clear * - hhi_e hpr hr6 hrev hpar_hi; omega,
                    by clear * - hlo_e hhi_e; omega, hmn_hi_ok, by clear * - hlo_e hhi_e hpr hr6; omega⟩
                · exact htry_A_lo ⟨(p - 1 - (r + lo_c)) / 2,
                    by clear * - hlo_e hhi_e hpr hr6 hrev hpar_hi; omega,
                    by clear * - hhi_ge hhi0 hlo_e hhi_e hpar_hi hh2; omega,
                    by clear * - hlo_e hhi_e hpr hr6 hrev hpar_hi; omega,
                    by clear * - hlo_e hhi_e hpr hr6 hrev hpar_hi; omega,
                    by clear * - hlo_e hhi_e hpr hr6; omega, hlt_ok⟩

/-- Subcase `A1_m1` divisible with `r_3(c) = 1` and `w = 3` (`v ≥ 4`, `Lc = 1^{c1} ++ 2^{c2}`):
    `c1 = 0` via `split_r1_to_r2_const` + `Mode A` + `h3_base13_h66_iter`;
    `1 ≤ c1` via `Mode A` + `B2_1inC` + `glue_2y_opB` (`v = 4, c1 = 1, r ≡ 3 (mod 4)`). -/
private lemma h3_A1_m1_div_r3_1_w3 {d h p q k v c1 c2 : ℕ}
    (hh2 : 2 ≤ h) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hpqs : p + q + 1 = d)
    (hk2 : 2 ≤ k) (hv4 : 4 ≤ v) (hsumb : 3 * k + 1 = d) (hp3 : p % 3 = 0)
    (hc2_1 : 1 ≤ c2)
    (hsumc : v + c1 + 2 * c2 = d) (hcard : (k + 1) + (c1 + c2 + 1) + 2 * h = p + q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate k 3 + Multiset.replicate 1 1 ∧
      fullCycleType z = v ::ₘ (Multiset.replicate c1 1 + Multiset.replicate c2 2) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hc1_0 : c1 = 0
  · subst hc1_0
    exact h3_A1_m1_div_r3_1_w3_c0 hh2 hq4 hqp hpqs hk2 hv4 hsumb hp3 hc2_1 (by omega) (by omega)
  · exact h3_A1_m1_div_r3_1_w3_cpos hh2 hq4 hqp hpqs hk2 hv4 hsumb hp3 (by omega) hc2_1 hsumc hcard

private lemma h3_solve_leaf : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro d h hh2 _hd11 _h72h a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h3a hrb2 _hrc2 _hr3b hr3c hcb hnot_cc
  rcases h2_decomp_a ha ha3 hra2 h2a h3a with ⟨p, q, s, hq4, hqp, hs1, hpqs, ha_eq⟩
  have ha_card : a.card = s + 2 := by rw [ha_eq, Multiset.card_cons, Multiset.card_cons, Multiset.card_replicate]
  rcases hcb with ⟨w0, hw0, hbw0, hw4_or, hbc1_e, hac1_e, hdvd_a⟩
  rcases sh_decomp_const1 hb hb3 hrb2 ⟨w0, hw0, hbw0⟩ with ⟨w, k, m, hw3, hk2, hm1, hsumb, hcardb, hb_eq⟩
  have hw_eq : w = w0 := by
    have hmem : w ∈ b := by rw [hb_eq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    rcases hbw0 w hmem with h1 | h1
    · exact h1
    · omega
  rcases sh_decomp_max hc hc3 hr3c with ⟨Lc, v, hsc, hv3, hc_eq, hcp, hcle, hnot_c⟩
  have hwv7 : 7 ≤ w + v := by
    rcases hw4_or with hw4 | ⟨y, hyc, hy4⟩
    · omega
    · rw [hc_eq] at hyc
      rcases Multiset.mem_cons.mp hyc with rfl | hym
      · omega
      · have := hcle y (Multiset.mem_coe.mp hym); omega
  have hsumc : v + Lc.sum = d := by
    have := hc.2.1; rw [hc_eq, Multiset.sum_cons, Multiset.sum_coe] at this; exact this
  have hcardc : c.card = Lc.length + 1 := by rw [hc_eq, Multiset.card_cons, Multiset.coe_card]
  rcases hnot_c hnot_cc with ⟨hcmid, hgc⟩
  have hbc1 : b.count 1 = m := by
    rw [hb_eq, Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    simp [show w ≠ 1 by omega]
  have hac1 : a.count 1 = s := by
    rw [ha_eq, Multiset.count_cons_of_ne (by omega : (1 : ℕ) ≠ p),
      Multiset.count_cons_of_ne (by omega : (1 : ℕ) ≠ q), Multiset.count_replicate_self]
  have hm1e : m = 1 := by omega
  have hs1e : s = 1 := by omega
  subst hm1e; subst hs1e
  have hpw : p % w = 0 := by
    have hp_in : p ∈ a := by rw [ha_eq]; exact Multiset.mem_cons_self _ _
    have hd : w ∣ p := by rw [hw_eq]; exact hdvd_a p hp_in (by omega)
    exact Nat.mod_eq_zero_of_dvd hd
  rw [ha_eq, hb_eq, hc_eq]
  by_cases h32 : v = 3 ∧ 1 ∉ Lc ∧ 3 ∉ Lc
  · rcases h32 with ⟨rfl, h1n, h3n⟩
    exact h3_A1_m1_c_3_2s hh2 hq4 hqp le_rfl hpqs hw3 hk2 hsumb hcp hcle hcmid hsumc (by omega) h1n h3n
  · have hLc_ne : Lc ≠ [] := by rcases hcmid with ⟨y, hy, _⟩; exact List.ne_nil_of_mem hy
    by_cases hy3 : 3 ≤ Lc[Lc.length - 1]'(by have := List.length_pos_of_ne_nil hLc_ne; omega)
    · exact h3_A1_m1_div_r3ge2 hh2 hq4 hqp hpqs hw3 hk2 hv3 hwv7 hsumb hsc hcp hcle hcmid hgc hsumc (by omega) hpw hLc_ne hy3
    · have hle2 : ∀ y ∈ Lc, y ≤ 2 := fun y hy => by
        rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
        have := list_getElem_mono_of_pairwise hsc (by omega : i ≤ Lc.length - 1) (by omega); omega
      set c1 := Lc.count 1; set c2 := Lc.count 2
      have hLc_eq : Lc = List.replicate c1 1 ++ List.replicate c2 2 := by
        have hperm : Lc.Perm (List.replicate c1 1 ++ List.replicate c2 2) := by
          rw [List.perm_iff_count]; intro x
          simp only [List.count_append, List.count_replicate]
          by_cases hx1 : x = 1
          · subst hx1; simp [c1]
          · by_cases hx2 : x = 2
            · subst hx2; simp [c2]
            · have h0 : Lc.count x = 0 := List.count_eq_zero.mpr (fun hx => by have := hcp x hx; have := hle2 x hx; omega)
              simp [h0, Ne.symm hx1, Ne.symm hx2]
        have hpw2 : (List.replicate c1 1 ++ List.replicate c2 2).Pairwise (· ≤ ·) :=
          List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
            List.pairwise_replicate.mpr (Or.inr le_rfl),
            fun a ha b hb => by rw [(List.mem_replicate.mp ha).2, (List.mem_replicate.mp hb).2]; omega⟩
        exact hperm.eq_of_pairwise' hsc hpw2
      have hLc_coe : (Lc : Multiset ℕ) = Multiset.replicate c1 1 + Multiset.replicate c2 2 := by
        rw [hLc_eq]; simp [← Multiset.coe_add, Multiset.coe_replicate]
      have hLc_len : Lc.length = c1 + c2 := by rw [hLc_eq]; simp
      have hLc_sum : Lc.sum = c1 + 2 * c2 := by rw [hLc_eq]; simp [List.sum_append, List.sum_replicate, smul_eq_mul]; ring
      have hc2_1 : 1 ≤ c2 := by
        rcases hcmid with ⟨y, hy, hy2, _⟩
        have hy_e : y = 2 := by have := hle2 y hy; omega
        subst hy_e; exact List.count_pos_iff.mpr hy
      rw [hLc_coe]
      by_cases hw4 : 4 ≤ w
      · have hv3_c1 : v = 3 → 1 ≤ c1 := by
          intro hv3e; by_contra h0; apply h32
          refine ⟨hv3e, ?_, ?_⟩
          · intro h1m; have := List.count_pos_iff.mpr h1m; omega
          · intro h3m; have := hle2 3 h3m; omega
        exact h3_A1_m1_div_r3_1_w4 hh2 hq4 hqp hpqs hw4 hk2 hv3 hsumb hpw hc2_1 hv3_c1 (by omega) (by omega)
      · have hw3e : w = 3 := by omega
        subst hw3e
        exact h3_A1_m1_div_r3_1_w3 hh2 hq4 hqp hpqs hk2 (by omega) hsumb hpw hc2_1 (by omega) (by omega)

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H4_R1.H2 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H4_R1_H2.h3_solve_leaf
