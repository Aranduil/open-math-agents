import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1

-- Higher-Genus h = 1 Zieve Conjecture (r2(a) = 3, 2 notin a, a.count 3 = 1, p >= 7, Generic, One Side No-1 and Other >= 2 Ones)
-- Credit: @pokemonlover1234
--
-- Proves H2 of the 3-way unit-count reduction H4.R1: a = {p, q, 3, 1^sA} with 4 <= q <= p, 7 <= p,
-- W1 + V1 >= 7, neither b nor c const+1, not both spread-1, 1 in a, and (sB = 0, sC >= 2) up to b/c swap (Sub 3).
-- Dispatches via W2 = 3 (Lb1, has2, no2) and W2 >= 4 (4444_q4, star3B, sC = 2 Lb1/Lc1/Vge4/Wge6/W5) engines.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1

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

private lemma multiset_coe_cons_eq {α : Type*} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = a ::ₘ (l : Multiset α) := rfl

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

/-- Decompose a multiset supported on `{2, 3}` into replicates. -/
private lemma multiset_eq_23 {m : Multiset ℕ}
    (hge2 : ∀ x ∈ m, 2 ≤ x) (hle3 : ∀ x ∈ m, x ≤ 3) :
    m = Multiset.replicate (m.count 2) 2 + Multiset.replicate (m.count 3) 3 := by
  ext x
  simp only [Multiset.count_add, Multiset.count_replicate]
  by_cases h2 : x = 2
  · subst h2; simp
  · by_cases h3 : x = 3
    · subst h3; simp
    · simp only [Ne.symm h2, Ne.symm h3, ↓reduceIte, add_zero]
      rw [Multiset.count_eq_zero]
      intro hmem
      have := hge2 x hmem; have := hle3 x hmem; omega

/-- First index in `[lo, hi]` satisfying a decidable predicate `P` that holds at `hi`. -/
private lemma exists_first_in_range (P : ℕ → Prop) [DecidablePred P] {lo hi : ℕ}
    (hlo : lo ≤ hi) (hhi : P hi) :
    ∃ k, lo ≤ k ∧ k ≤ hi ∧ P k ∧ (lo < k → ¬ P (k - 1)) := by
  induction hi with
  | zero => exact ⟨0, by omega, le_rfl, hhi, by omega⟩
  | succ m ih =>
    by_cases hlt : lo ≤ m
    · by_cases hm : P m
      · rcases ih hlt hm with ⟨k, h1, h2, h3, h4⟩
        exact ⟨k, h1, by omega, h3, h4⟩
      · exact ⟨m + 1, by omega, le_rfl, hhi, fun _ => by simpa using hm⟩
    · exact ⟨m + 1, by omega, le_rfl, hhi, by omega⟩

private def minSum123 (n1 n2 _n3 k : ℕ) : ℕ :=
  3 * k - min k n1 - min k (n1 + n2)

private def maxSum123 (_n1 n2 n3 k : ℕ) : ℕ :=
  k + min k n3 + min k (n2 + n3)

private lemma exists_split_123 {n1 n2 n3 k s : ℕ}
    (hk : k ≤ n1 + n2 + n3)
    (hlo : minSum123 n1 n2 n3 k ≤ s) (hhi : s ≤ maxSum123 n1 n2 n3 k)
    (hpar : 1 ≤ n2 ∨ (s - k) % 2 = 0) :
    ∃ a1 a2 a3, a1 ≤ n1 ∧ a2 ≤ n2 ∧ a3 ≤ n3 ∧
      a1 + a2 + a3 = k ∧ a1 + 2 * a2 + 3 * a3 = s := by
  unfold minSum123 at hlo; unfold maxSum123 at hhi
  rcases hpar with hn2 | hmod
  · set Δ := s - k
    set a3 := max ((Δ - n2 + 1) / 2) (Δ - k)
    set a2 := Δ - 2 * a3
    set a1 := k - a2 - a3
    exact ⟨a1, a2, a3, by omega, by omega, by omega, by omega, by omega⟩
  · set Δ := s - k
    by_cases hn2 : n2 = 0
    · exact ⟨k - Δ / 2, 0, Δ / 2, by omega, by omega, by omega, by omega, by omega⟩
    · set a3 := max ((Δ - n2 + 1) / 2) (Δ - k)
      set a2 := Δ - 2 * a3
      set a1 := k - a2 - a3
      exact ⟨a1, a2, a3, by omega, by omega, by omega, by omega, by omega⟩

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

private lemma maxSum_ge_k {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) {k : ℕ} (hk : k ≤ L.length) :
    k ≤ maxSum L k := by
  have h := list_sum_ge_len_of_pos (L := L.drop (L.length - k))
    (fun x hx => hpos x (List.mem_of_mem_drop hx))
  rw [List.length_drop] at h; rw [maxSum]; omega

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

/-- Upper step bound: `maxSum L (k + 1) ≤ maxSum L k + w` when `∀ x ∈ L, x ≤ w`. -/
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

/-- Bound `2 * gcMinK L w t ≤ t + 2 - w` when all elements of `L` are `≥ 2`. -/
private lemma gcMinK_ge2_bound {L : List ℕ} {w t : ℕ}
    (h2 : ∀ x ∈ L, 2 ≤ x) (hw1 : 1 ≤ w) (ht : t ≤ L.sum + (w - 1))
    (hk1 : 1 ≤ gcMinK L w t) :
    2 * gcMinK L w t + w ≤ t + 2 := by
  rcases gcMinK_spec (L := L) (w := w) ht with ⟨hk_le, _, hmin⟩
  have hlt := hmin (gcMinK L w t - 1) (by omega)
  have h2m := maxSum_ge_two_mul h2 (k := gcMinK L w t - 1) (by omega)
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

/-- Excess above 2: `e2 m = ∑ (x - 2)` over `x ∈ m`. -/
private def e2 (m : Multiset ℕ) : ℕ := (m.map (fun x => x - 2)).sum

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

private lemma hasEdgeAt_of_hasR1Edge {d f : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (hr : HasR1Edge d f b c w v) :
    HasEdgeAt d (f ::ₘ Multiset.replicate (d - f) 1) b c w v := by
  rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩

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

/-- Glue two `HasTwoEdges` maps by merging the SECOND marked edge `(w₁', v₁')` of `M₁`
    with the FIRST marked edge `(w₂, v₂)` of `M₂`, preserving `M₁`'s first edge `(w₁, v₁)`
    and `M₂`'s second edge `(w₂', v₂')` as disjoint marked edges. -/
private lemma glue_twoEdges_twoEdges_at {d₁ d₂ w₁ v₁ w₁' v₁' w₂ v₂ w₂' v₂' : ℕ}
    {a₁ a₂ b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasTwoEdges d₁ a₁ (w₁ ::ₘ w₁' ::ₘ b₁') (v₁ ::ₘ v₁' ::ₘ c₁') w₁ v₁ w₁' v₁')
    (ht₂ : HasTwoEdges d₂ a₂ (w₂ ::ₘ w₂' ::ₘ b₂') (v₂ ::ₘ v₂' ::ₘ c₂') w₂ v₂ w₂' v₂') :
    HasTwoEdges (d₁ + d₂) (a₁ + a₂)
      (w₁ ::ₘ w₂' ::ₘ (w₁' + w₂) ::ₘ (b₁' + b₂'))
      (v₁ ::ₘ v₂' ::ₘ (v₁' + v₂) ::ₘ (c₁' + c₂'))
      w₁ v₁ w₂' v₂' := by
  rcases ht₁ with
    ⟨x₁, y₁, z₁, u₁, u₁', hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁, hyu₁', hzu₁', hny₁, hnz₁⟩
  rcases ht₂ with
    ⟨x₂, y₂, z₂, u₂, u₂', hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂, hyu₂', hzu₂', hny₂, hnz₂⟩
  let e₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂)
  let e₁' : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁' : Fin d₁ ⊕ Fin d₂)
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂)
  let e₂' : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂' : Fin d₁ ⊕ Fin d₂)
  let τ := swap e₁' e₂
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
    glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁' u₂
  have hfx' : fullCycleType x' = a₁ + a₂ := by
    rw [show x' = permSum x₁ x₂ from rfl, permSum_fullCycleType, hfx₁, hfx₂]
  have hny : ¬ (permSum y₁ y₂).SameCycle e₁' e₂ := permSum_not_sameCycle_lr y₁ y₂ u₁' u₂
  have hnz : ¬ (permSum z₁ z₂).SameCycle e₁' e₂ := permSum_not_sameCycle_lr z₁ z₂ u₁' u₂
  have hfy' : fullCycleType y' = w₁ ::ₘ w₂' ::ₘ (w₁' + w₂) ::ₘ (b₁' + b₂') := by
    have hmerge := fullCycleType_mul_swap (permSum y₁ y₂) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁', hyu₂] at hmerge
    have hcancel : fullCycleType y' + {w₁', w₂} =
        (w₁ ::ₘ w₂' ::ₘ (w₁' + w₂) ::ₘ (b₁' + b₂')) + {w₁', w₂} := by
      rw [hmerge, multiset_pair_eq_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = v₁ ::ₘ v₂' ::ₘ (v₁' + v₂) ::ₘ (c₁' + c₂') := by
    have hmerge := fullCycleType_swap_mul (permSum z₁ z₂) hnz
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfz₁, hfz₂, hzu₁', hzu₂] at hmerge
    have hcancel : fullCycleType z' + {v₁', v₂} =
        (v₁ ::ₘ v₂' ::ₘ (v₁' + v₂) ::ₘ (c₁' + c₂')) + {v₁', v₂} := by
      rw [hmerge, multiset_pair_eq_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hye1'1 : ¬ (permSum y₁ y₂).SameCycle e₁' e₁ :=
    fun h => hny₁ ((permSum_sameCycle_inl y₁ y₂ u₁' u₁).mp h).symm
  have hye21 : ¬ (permSum y₁ y₂).SameCycle e₂ e₁ :=
    fun h => permSum_not_sameCycle_lr y₁ y₂ u₁ u₂ h.symm
  have hye1'2' : ¬ (permSum y₁ y₂).SameCycle e₁' e₂' := permSum_not_sameCycle_lr y₁ y₂ u₁' u₂'
  have hye22' : ¬ (permSum y₁ y₂).SameCycle e₂ e₂' :=
    fun h => hny₂ ((permSum_sameCycle_inr y₁ y₂ u₂ u₂').mp h)
  have hze1'1 : ¬ (permSum z₁ z₂).SameCycle e₁' e₁ :=
    fun h => hnz₁ ((permSum_sameCycle_inl z₁ z₂ u₁' u₁).mp h).symm
  have hze21 : ¬ (permSum z₁ z₂).SameCycle e₂ e₁ :=
    fun h => permSum_not_sameCycle_lr z₁ z₂ u₁ u₂ h.symm
  have hze1'2' : ¬ (permSum z₁ z₂).SameCycle e₁' e₂' := permSum_not_sameCycle_lr z₁ z₂ u₁' u₂'
  have hze22' : ¬ (permSum z₁ z₂).SameCycle e₂ e₂' :=
    fun h => hnz₂ ((permSum_sameCycle_inr z₁ z₂ u₂ u₂').mp h)
  refine ⟨x', y', z', e₁, e₂', hxyz', htr', hfx', hfy', hfz', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show y' = permSum y₁ y₂ * swap e₁' e₂ from rfl,
      oL_mul_swap_other (permSum y₁ y₂) hye1'1 hye21, permSum_oL_inl, hyu₁]
  · rw [show z' = swap e₁' e₂ * permSum z₁ z₂ from rfl,
      oL_swap_mul_other (permSum z₁ z₂) hze1'1 hze21, permSum_oL_inl, hzu₁]
  · rw [show y' = permSum y₁ y₂ * swap e₁' e₂ from rfl,
      oL_mul_swap_other (permSum y₁ y₂) hye1'2' hye22', permSum_oL_inr, hyu₂']
  · rw [show z' = swap e₁' e₂ * permSum z₁ z₂ from rfl,
      oL_swap_mul_other (permSum z₁ z₂) hze1'2' hze22', permSum_oL_inr, hzu₂']
  · intro hsc
    have := (sameCycle_mul_swap_other (permSum y₁ y₂) hye1'1 hye21).mp hsc
    exact permSum_not_sameCycle_lr y₁ y₂ u₁ u₂' this
  · intro hsc
    have := (sameCycle_swap_mul_other (permSum z₁ z₂) hze1'1 hze21).mp hsc
    exact permSum_not_sameCycle_lr z₁ z₂ u₁ u₂' this

/-- Close a `HasTwoEdges` map into a genus-(h+1) realizable triple by merging its TWO
    disjoint marked edges `(w₁, v₁)` and `(w₂, v₂)` with a single swap via `raise_genus_merge_yz`. -/
private lemma close_twoEdges_self_loop {d w₁ v₁ w₂ v₂ : ℕ} {a b' c' : Multiset ℕ}
    (ht : HasTwoEdges d a (w₁ ::ₘ w₂ ::ₘ b') (v₁ ::ₘ v₂ ::ₘ c') w₁ v₁ w₂ v₂) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧
      fullCycleType y = (w₁ + w₂) ::ₘ b' ∧
      fullCycleType z = (v₁ + v₂) ::ₘ c' ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht with ⟨x, y, z, u₁, u₂, hxyz, htr, hfx, hfy, hfz, hy1, hz1, hy2, hz2, hny, hnz⟩
  obtain ⟨hxyz', htr', hfy', hfz'⟩ := raise_genus_merge_yz hxyz htr hny hnz
  rw [hfy, hy1, hy2] at hfy'
  rw [hfz, hz1, hz2] at hfz'
  have hfy'' : fullCycleType (y * swap u₁ u₂) = (w₁ + w₂) ::ₘ b' := by
    have hc : fullCycleType (y * swap u₁ u₂) + {w₁, w₂} = ((w₁ + w₂) ::ₘ b') + {w₁, w₂} := by
      rw [hfy', multiset_pair_eq_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfz'' : fullCycleType (swap u₁ u₂ * z) = (v₁ + v₂) ::ₘ c' := by
    have hc : fullCycleType (swap u₁ u₂ * z) + {v₁, v₂} = ((v₁ + v₂) ::ₘ c') + {v₁, v₂} := by
      rw [hfz', multiset_pair_eq_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  exact ⟨x, y * swap u₁ u₂, swap u₁ u₂ * z, hfx, hfy'', hfz'', hxyz', htr'⟩

-- ============================================================================
-- HasYEqZ Direct-Sum Monoid (Pure Multiset Addition of Genus-1 Maps!)
-- ============================================================================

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

/-- `Triangle3Tree` gluing: glues THREE `HasMultiTreeTwoEdges` trees in a 3-cycle of hubs
    into a genus-1 realizable triple on `Fin (d₁ + d₂ + d₃)`. -/
private lemma triangle3tree_glue
    {d₁ d₂ d₃ f₁ f₂ f₃ s w₁₂ v₁₂ w₁₃ v₁₃ w₂₁ v₂₁ w₂₃ v₂₃ w₃₂ v₃₂ w₃₁ v₃₁ : ℕ}
    {B₁' B₂' B₃' C₁' C₂' C₃' : Multiset ℕ}
    (hf₁ : B₁'.card + C₁'.card + 3 = f₁)
    (hf₂ : B₂'.card + C₂'.card + 3 = f₂)
    (hf₃ : B₃'.card + C₃'.card + 3 = f₃)
    (hs : (d₁ - f₁) + (d₂ - f₂) + (d₃ - f₃) = s)
    (ht₁ : HasMultiTreeTwoEdges d₁ (w₁₂ ::ₘ w₁₃ ::ₘ B₁') (v₁₂ ::ₘ v₁₃ ::ₘ C₁') w₁₂ v₁₂ w₁₃ v₁₃)
    (ht₂ : HasMultiTreeTwoEdges d₂ (w₂₁ ::ₘ w₂₃ ::ₘ B₂') (v₂₁ ::ₘ v₂₃ ::ₘ C₂') w₂₁ v₂₁ w₂₃ v₂₃)
    (ht₃ : HasMultiTreeTwoEdges d₃ (w₃₂ ::ₘ w₃₁ ::ₘ B₃') (v₃₂ ::ₘ v₃₁ ::ₘ C₃') w₃₂ v₃₂ w₃₁ v₃₁) :
    ∃ x y z : Perm (Fin (d₁ + d₂ + d₃)),
      fullCycleType x = f₁ ::ₘ f₂ ::ₘ f₃ ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y =
        (w₁₂ + w₂₁) ::ₘ (w₂₃ + w₃₂) ::ₘ (w₃₁ + w₁₃) ::ₘ (B₁' + B₂' + B₃') ∧
      fullCycleType z =
        (v₁₂ + v₂₁) ::ₘ (v₂₃ + v₃₂) ::ₘ (v₃₁ + v₁₃) ::ₘ (C₁' + C₂' + C₃') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h1 := hasTwoEdges_of_multiTreeTwoEdges (hasMultiTreeTwoEdges_swap_edges ht₁)
  rw [show (w₁₂ ::ₘ w₁₃ ::ₘ B₁').card + (v₁₂ ::ₘ v₁₃ ::ₘ C₁').card - 1 = f₁ by
    simp only [Multiset.card_cons]; omega,
    Multiset.cons_swap w₁₂ w₁₃, Multiset.cons_swap v₁₂ v₁₃] at h1
  have h2 := hasTwoEdges_of_multiTreeTwoEdges ht₂
  rw [show (w₂₁ ::ₘ w₂₃ ::ₘ B₂').card + (v₂₁ ::ₘ v₂₃ ::ₘ C₂').card - 1 = f₂ by
    simp only [Multiset.card_cons]; omega] at h2
  have h3 := hasTwoEdges_of_multiTreeTwoEdges ht₃
  rw [show (w₃₂ ::ₘ w₃₁ ::ₘ B₃').card + (v₃₂ ::ₘ v₃₁ ::ₘ C₃').card - 1 = f₃ by
    simp only [Multiset.card_cons]; omega] at h3
  have h12 := glue_twoEdges_twoEdges_at h1 h2
  have h123 := glue_twoEdges_twoEdges_at h12 h3
  rcases close_twoEdges_self_loop h123 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    calc (f₁ ::ₘ Multiset.replicate (d₁ - f₁) 1) + (f₂ ::ₘ Multiset.replicate (d₂ - f₂) 1) +
          (f₃ ::ₘ Multiset.replicate (d₃ - f₃) 1)
        = f₁ ::ₘ f₂ ::ₘ f₃ ::ₘ (Multiset.replicate (d₁ - f₁) 1 +
            Multiset.replicate (d₂ - f₂) 1 + Multiset.replicate (d₃ - f₃) 1) := by
          simp only [← Multiset.singleton_add]; abel
      _ = f₁ ::ₘ f₂ ::ₘ f₃ ::ₘ Multiset.replicate s 1 := by
          rw [← Multiset.replicate_add, ← Multiset.replicate_add, hs]
  · rw [hfy, add_comm w₁₃ w₃₁]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, add_comm v₁₃ v₃₁]; simp only [← Multiset.singleton_add]; abel

-- Write your proof section here (keep 'end <namespace>' at the bottom).

-- ============================================================================
-- Section 1: Decomposition, List/GC Utilities, M2 Star/EdgeAt Builders, and h4_gc_master_f3
-- ============================================================================

private lemma h4_filter_ge2_replicate_one (n : ℕ) :
    (Multiset.replicate n 1).filter (2 ≤ ·) = 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.filter_cons_of_neg _ (by decide), ih]

private lemma h4_exists_sorted_list (M : Multiset ℕ) :
    ∃ L : List ℕ, (L : Multiset ℕ) = M ∧ L.Pairwise (· ≤ ·) :=
  ⟨M.sort (· ≤ ·), Multiset.sort_eq M (· ≤ ·), Multiset.pairwise_sort M (· ≤ ·)⟩

private lemma h4_extract_top2_ge3 {d : ℕ} {B : Multiset ℕ}
    (hB : Branch d B) (hBr3 : 2 ≤ (B.filter (3 ≤ ·)).card) :
    ∃ (W₁ W₂ sB : ℕ) (Lb2 : List ℕ),
      3 ≤ W₂ ∧ W₂ ≤ W₁ ∧
      B = W₁ ::ₘ W₂ ::ₘ ((Lb2 : Multiset ℕ) + Multiset.replicate sB 1) ∧
      Lb2.Pairwise (· ≤ ·) ∧
      (∀ x ∈ Lb2, 2 ≤ x ∧ x ≤ W₂) ∧
      B.count 1 = sB := by
  set B2 := B.filter (2 ≤ ·)
  set sB := B.count 1
  have hB_sp : B = B2 + Multiset.replicate sB 1 := by
    rw [Multiset.ext]; intro k
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : 0 ∉ B := fun h => by have := hB.1 0 h; omega
      simp [Multiset.count_eq_zero.mpr h0]
    · by_cases hk1 : k = 1
      · subst hk1; simp [sB]
      · have hk2 : 2 ≤ k := by omega
        simp [hk2, Ne.symm hk1]
  rcases h4_exists_sorted_list B2 with ⟨L, hL_coe, hL_sort⟩
  have hL_ge2 : ∀ x ∈ L, 2 ≤ x := fun x hx =>
    (Multiset.mem_filter.mp (hL_coe ▸ Multiset.mem_coe.mpr hx)).2
  have hL_len2 : 2 ≤ L.length := by
    have hle : (B.filter (3 ≤ ·)).card ≤ B2.card :=
      Multiset.card_le_card (Multiset.le_iff_count.mpr fun k => by
        simp only [B2, Multiset.count_filter]; split_ifs <;> omega)
    have hcl : L.length = B2.card := by rw [← hL_coe]; simp
    omega
  have hL_ne : L ≠ [] := by intro h; simp [h] at hL_len2
  set W₁ := L.getLast hL_ne
  set L' := L.dropLast
  have hL_eq1 : L = L' ++ [W₁] := (List.dropLast_append_getLast hL_ne).symm
  have hL'_ne : L' ≠ [] := by
    intro h; rw [h] at hL_eq1; have := congrArg List.length hL_eq1; simp at this; omega
  set W₂ := L'.getLast hL'_ne
  set Lb2 := L'.dropLast
  have hL'_eq : L' = Lb2 ++ [W₂] := (List.dropLast_append_getLast hL'_ne).symm
  have hL_eq : L = Lb2 ++ [W₂, W₁] := by rw [hL_eq1, hL'_eq]; simp
  have hpw := hL_sort
  rw [hL_eq, List.pairwise_append] at hpw
  have hW21 : W₂ ≤ W₁ := by
    have := hpw.2.1; simp at this; exact this
  have hLb2_sort : Lb2.Pairwise (· ≤ ·) := hpw.1
  have hLb2_p : ∀ x ∈ Lb2, 2 ≤ x ∧ x ≤ W₂ := fun x hx =>
    ⟨hL_ge2 x (by rw [hL_eq]; exact List.mem_append_left _ hx),
     hpw.2.2 x hx W₂ (by simp)⟩
  have hB_eq : B = W₁ ::ₘ W₂ ::ₘ ((Lb2 : Multiset ℕ) + Multiset.replicate sB 1) := by
    rw [hB_sp, ← hL_coe, hL_eq, ← Multiset.coe_add]
    change ((Lb2 : Multiset ℕ) + (W₂ ::ₘ W₁ ::ₘ 0)) + Multiset.replicate sB 1 = _
    simp only [← Multiset.singleton_add]; abel
  have hW2_ge3 : 3 ≤ W₂ := by
    by_contra hlt
    have hW2_le2 : W₂ ≤ 2 := by omega
    have hLb2_le2 : ∀ x ∈ Lb2, x ≤ 2 := fun x hx => le_trans (hLb2_p x hx).2 hW2_le2
    have hfilt : (B.filter (3 ≤ ·)).card ≤ 1 := by
      rw [hB_eq]
      have h1 : (((Lb2 : Multiset ℕ) + Multiset.replicate sB 1).filter (3 ≤ ·)) = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro x hx
        rcases Multiset.mem_filter.mp hx with ⟨hx', h3x⟩
        rcases Multiset.mem_add.mp hx' with h | h
        · have := hLb2_le2 x (Multiset.mem_coe.mp h); omega
        · rw [Multiset.eq_of_mem_replicate h] at h3x; omega
      rw [Multiset.filter_cons, Multiset.filter_cons_of_neg _ (by omega), h1]
      split_ifs <;> simp
    omega
  exact ⟨W₁, W₂, sB, Lb2, hW2_ge3, hW21, hB_eq, hLb2_sort, hLb2_p, rfl⟩

private lemma h4_decomp_a {d : ℕ} {a : Multiset ℕ}
    (ha : Branch d a) (hr2 : (a.filter (2 ≤ ·)).card = 3)
    (h2not : 2 ∉ a) (h3in : 3 ∈ a) (hc3 : a.count 3 = 1) (hnot6 : ¬ (∀ x ∈ a, x ≤ 6)) :
    ∃ p q sA : ℕ, 4 ≤ q ∧ q ≤ p ∧ 7 ≤ p ∧
      a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      p + q + 3 + sA = d ∧ a.count 1 = sA := by
  set sA := a.count 1
  set A2 := a.filter (2 ≤ ·)
  have ha_sp : a = A2 + Multiset.replicate sA 1 := by
    rw [Multiset.ext]; intro k
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : 0 ∉ a := fun h => by have := ha.1 0 h; omega
      simp [Multiset.count_eq_zero.mpr h0]
    · by_cases hk1 : k = 1
      · subst hk1; simp [sA]
      · simp [show 2 ≤ k by omega, Ne.symm hk1]
  have h3_A2 : 3 ∈ A2 := Multiset.mem_filter.mpr ⟨h3in, by decide⟩
  set R := A2.erase 3
  have hA2_eq : A2 = 3 ::ₘ R := (Multiset.cons_erase h3_A2).symm
  have hR_card : R.card = 2 := by
    have := congrArg Multiset.card hA2_eq; simp at this; omega
  rcases Multiset.card_eq_two.mp hR_card with ⟨u, v, hR_uv⟩
  have hR_ge4 : ∀ x ∈ R, 4 ≤ x := fun x hx => by
    have hxA2 : x ∈ A2 := by rw [hA2_eq]; exact Multiset.mem_cons_of_mem hx
    have hxa : x ∈ a := (Multiset.mem_filter.mp hxA2).1
    have hx2 : 2 ≤ x := (Multiset.mem_filter.mp hxA2).2
    have hxne2 : x ≠ 2 := fun h => h2not (h ▸ hxa)
    have hxne3 : x ≠ 3 := by
      intro h3; subst h3
      have hcnt : 2 ≤ A2.count 3 := by
        rw [hA2_eq, Multiset.count_cons_self]
        have := Multiset.count_pos.mpr hx; omega
      have hle : A2.count 3 ≤ a.count 3 := by rw [Multiset.count_filter, if_pos (by decide)]
      omega
    omega
  have hu4 : 4 ≤ u := hR_ge4 u (by rw [hR_uv]; simp)
  have hv4 : 4 ≤ v := hR_ge4 v (by rw [hR_uv]; simp)
  set p := max u v
  set q := min u v
  have hR_pq : R = p ::ₘ q ::ₘ 0 := by
    rw [hR_uv]; dsimp only [p, q]
    rcases le_total u v with h | h
    · rw [max_eq_right h, min_eq_left h, Multiset.pair_comm]; simp
    · rw [max_eq_left h, min_eq_right h]; simp
  have ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 := by
    rw [ha_sp, hA2_eq, hR_pq]
    simp only [← Multiset.singleton_add]; abel
  have hqp : q ≤ p := min_le_max
  have hq4 : 4 ≤ q := le_min hu4 hv4
  have hp7 : 7 ≤ p := by
    push Not at hnot6
    rcases hnot6 with ⟨x, hxa, hx6⟩
    rw [ha_eq] at hxa
    rcases Multiset.mem_cons.mp hxa with rfl | h1
    · omega
    · rcases Multiset.mem_cons.mp h1 with rfl | h2
      · omega
      · rcases Multiset.mem_cons.mp h2 with rfl | h3
        · omega
        · rw [Multiset.eq_of_mem_replicate h3] at hx6; omega
  have hsum : p + q + 3 + sA = d := by
    have := ha.2.1; rw [ha_eq] at this; simp at this; omega
  exact ⟨p, q, sA, hq4, hqp, hp7, ha_eq, hsum, rfl⟩

private lemma maxSum_ge_two_mul_add_one {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (h2 : ∀ x ∈ L, 2 ≤ x) (h3 : ∃ x ∈ L, 3 ≤ x) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ L.length) :
    2 * k + 1 ≤ maxSum L k := by
  have hne : L ≠ [] := by rcases h3 with ⟨x, hx, _⟩; exact List.ne_nil_of_mem hx
  have hlast_ge3 : 3 ≤ L.getLast hne := by
    rcases h3 with ⟨x, hx, hx3⟩
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    have hlast_eq : L.getLast hne = L[L.length - 1]'(by omega) := List.getLast_eq_getElem hne
    rw [hlast_eq]
    by_cases heq : i = L.length - 1
    · subst heq; exact hx3
    · exact le_trans hx3 (List.pairwise_iff_getElem.mp hsort i (L.length - 1) hi (by omega) (by omega))
  have hdrop : L.drop (L.length - k) = (L.drop (L.length - k)).dropLast ++ [L.getLast hne] := by
    have hdne : L.drop (L.length - k) ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hgl : (L.drop (L.length - k)).getLast hdne = L.getLast hne := by
      rw [List.getLast_drop]
    rw [← hgl]; exact (List.dropLast_append_getLast hdne).symm
  have hdl_len : (L.drop (L.length - k)).dropLast.length = k - 1 := by simp; omega
  have hdl_ge2 : ∀ x ∈ (L.drop (L.length - k)).dropLast, 2 ≤ x := fun x hx =>
    h2 x (List.mem_of_mem_drop (List.dropLast_subset _ hx))
  have hdl_sum : 2 * (k - 1) ≤ (L.drop (L.length - k)).dropLast.sum := by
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

private lemma h4_gc_step_of_sp2 {Lb Lc : List ℕ} {w v sb sc d_lo d_hi d2 : ℕ}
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

private lemma h4_gcMinK_ge2_bound {L : List ℕ} {w t : ℕ}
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

private lemma edgeAt_star3_B {v₂ y₁ y₂ : ℕ} (hv₂ : 1 ≤ v₂) (hy₁ : 1 ≤ y₁) (hy₂ : 1 ≤ y₂) :
    HasMultiTreeEdgeAt (v₂ + y₁ + y₂) {v₂ + y₁ + y₂} (v₂ ::ₘ ({y₁, y₂} : Multiset ℕ)) (v₂ + y₁ + y₂) v₂ := by
  have hbase : HasMultiTreeEdgeAt (1 + y₁ + y₂) {1 + y₁ + y₂} (1 ::ₘ ({y₁, y₂} : Multiset ℕ)) (1 + y₁ + y₂) 1 := by
    have hsym : HasMultiTreeEdgeAt (1 + y₁ + y₂) (1 ::ₘ ({y₁, y₂} : Multiset ℕ)) ((1 + y₁ + y₂) ::ₘ 0) 1 (1 + y₁ + y₂) := by
      apply edgeAt_of_w_eq_one_no1 (d := 1 + y₁ + y₂) (v := 1 + y₁ + y₂) (b_rem := {y₁, y₂}) (c_rem := 0)
      · omega
      · simp
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> omega
      · intro y hy; exact absurd hy (Multiset.notMem_zero y)
      · simp; omega
      · simp
      · have hd1 : ({y₁, y₂} + ((1 + y₁ + y₂ - 1) ::ₘ (0 : Multiset ℕ))).gcd ∣ y₁ :=
          Multiset.gcd_dvd (by simp)
        have hd2 : ({y₁, y₂} + ((1 + y₁ + y₂ - 1) ::ₘ (0 : Multiset ℕ))).gcd ∣ y₂ :=
          Multiset.gcd_dvd (by simp)
        have hle1 : ({y₁, y₂} + ((1 + y₁ + y₂ - 1) ::ₘ (0 : Multiset ℕ))).gcd ≤ y₁ :=
          Nat.le_of_dvd (by omega) hd1
        have hle2 : ({y₁, y₂} + ((1 + y₁ + y₂ - 1) ::ₘ (0 : Multiset ℕ))).gcd ≤ y₂ :=
          Nat.le_of_dvd (by omega) hd2
        simp only [Multiset.card_pair, Multiset.card_zero]; omega
    have hres := edgeAt_symm hsym
    simpa [Multiset.cons_zero] using hres
  have hit := hasMultiTreeEdgeAt_iter_opA (v₂ - 1) (d₀ := 1 + y₁ + y₂) (w₀ := 1 + y₁ + y₂) (v₀ := 1)
    (B' := 0) (C' := {y₁, y₂}) (by omega) le_rfl (by simp; omega) (by simpa [Multiset.cons_zero] using hbase)
  have hd_eq : 1 + y₁ + y₂ + (v₂ - 1) = v₂ + y₁ + y₂ := by omega
  have hv_eq : 1 + (v₂ - 1) = v₂ := by omega
  rw [hd_eq, hv_eq] at hit
  simpa [Multiset.cons_zero] using hit

private lemma h4_build_M1_twoEdges {d₁ w₁ v₁ w₁' v₁' : ℕ} {B₁' C₁' : Multiset ℕ}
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

/-- Universal `f₂ = 3` Golden Crossing + `Chain2Hub` Master (`h4_gc_master_f3`):
    accepts ANY 2-leaf genus-0 `M₂` tree `ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂`. -/
private lemma h4_gc_master_f3
    {d f₀ f₁ sA d₂ W₁ W₂ V₁ V₂ w₂ v₂ rB rC d_hi : ℕ}
    {B₂' C₂' : Multiset ℕ} {Lb Lc : List ℕ}
    (hf₀4 : 4 ≤ f₀) (hf₁3 : 3 ≤ f₁)
    (hd₂_lo : 3 ≤ d₂) (hd₂_hi : d₂ ≤ 3 + sA)
    (hd_eq : f₀ + f₁ + 3 + sA = d)
    (hB₂_s : w₂ + B₂'.sum = d₂) (hC₂_s : v₂ + C₂'.sum = d₂)
    (hcard₂ : B₂'.card + C₂'.card = 2)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂)
    (hw₂_lt : w₂ < W₂) (hv₂_lt : v₂ < V₂)
    (hwv₁' : 3 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hgb : maxGapOk (W₁ - 2) Lb) (hgc : maxGapOk (V₁ - 2) Lc)
    (hnot_all_b : ∃ x ∈ Lb, x < W₁) (hnot_all_c : ∃ y ∈ Lc, y < V₁)
    (hsp2 : (∃ x ∈ Lb, x + 2 ≤ W₁) ∨ (∃ y ∈ Lc, y + 2 ≤ V₁))
    (hcard : Lb.length + Lc.length + rB + rC = f₀ + f₁ - 6)
    (hbsum : Lb.sum + W₁ + W₂ + B₂'.sum + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + C₂'.sum + rC = d)
    (hm1_ok : 1 ≤ rB + rC ∨ (W₂ - w₂ = 1 ∧ V₂ - v₂ = 2) ∨ (V₂ - v₂ = 1 ∧ W₂ - w₂ = 2))
    (hd_hi_lo : f₀ ≤ d_hi) (hd_hi_sA : d_hi ≤ f₀ + (sA - (d₂ - 3)))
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
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + B₂' + Multiset.replicate rB 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ ((Lc : Multiset ℕ) + C₂' + Multiset.replicate rC 1) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hstep : ∀ d0, f₀ ≤ d0 → d0 < d_hi →
      gcMinK Lb W₁ (d0 + 1 - 0) + gcMinK Lc V₁ (d0 + 1 - 0) ≤
      gcMaxK Lb W₁ (d0 - 0) + gcMaxK Lc V₁ (d0 - 0) + 1 := fun d0 hlo hlt =>
    h4_gc_step_of_sp2 hsb hsc hb1 hc1 hble hcle hnot_all_b hnot_all_c hsp2 hW3 hV3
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
  set d₁ := d - d₀ - d₂
  have hd_sum : d₀ + d₁ + d₂ = d := by clear * - hd_eq hd₂_lo hd₂_hi hd₀_hi hd_hi_sA hf₁3; omega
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
    clear * - hBs hLb_sum hbsum hwb0 hww hB₂_s hw₂_lt hd_sum; omega
  have hcsum₁ : v₁ + (V₂ - v₂) + C₁'.sum = d₁ := by
    have hCs : C₁'.sum = c1.sum + rC := by simp [C₁']
    clear * - hCs hLc_sum hcsum hvc0 hvv hC₂_s hv₂_lt hd_sum; omega
  have hd₁_ge : f₁ ≤ d₁ := by clear * - hd_eq hd₂_lo hd₂_hi hd₀_hi hd_hi_sA hd_sum; omega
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
    h4_build_M1_twoEdges hw₁1 hv₁1 (by clear * - hw₂_lt; omega) (by clear * - hv₂_lt; omega)
      hwv₁ hwv₁' hB₁'_pos hC₁'_pos hbsum₁ hcsum₁ (by clear * - hcard₁ hd₁_ge; omega) hok₁
  have hgl := chain2hub_glue (f₀ := f₀) (f₁ := f₁) (f₂ := 3) (s := sA)
    hcard₁ (by clear * - hcard₂; omega) (by clear * - hd_eq hd_sum hd₀_lo hd₁_ge hd₂_lo; omega) ht₀ ht₁ ht₂
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, show w₀ + w₁ = W₁ by clear * - hww; omega, show W₂ - w₂ + w₂ = W₂ by clear * - hw₂_lt; omega]
    have hB_eq : b0 + B₁' + B₂' = (Lb : Multiset ℕ) + B₂' + Multiset.replicate rB 1 := by
      rw [hLb_sp]; simp only [B₁']; abel
    rw [hB_eq]
  · rw [hfz, show v₀ + v₁ = V₁ by clear * - hvv; omega, show V₂ - v₂ + v₂ = V₂ by clear * - hv₂_lt; omega]
    have hC_eq : c0 + C₁' + C₂' = (Lc : Multiset ℕ) + C₂' + Multiset.replicate rC 1 := by
      rw [hLc_sp]; simp only [C₁']; abel
    rw [hC_eq]

-- ============================================================================
-- Section 2: Sorted-List GC / Averaging Helpers (from verified H1.R1.H2 engine)
-- ============================================================================

private lemma maxSum_zero (L : List ℕ) : maxSum L 0 = 0 := by unfold maxSum; simp

private lemma gcMinK_eq_zero_of_le {L : List ℕ} {W t : ℕ} (ht : t ≤ W - 1) :
    gcMinK L W t = 0 := by
  have hsp := gcMinK_spec (L := L) (w := W) (t := t) (le_trans ht (Nat.le_add_left _ _))
  by_contra hne
  have := hsp.2.2 0 (by omega)
  rw [maxSum_zero] at this; omega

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

private lemma gcMaxK_of_many_ones {L : List ℕ} {w t : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (h1 : ∀ x ∈ L, 1 ≤ x) (ht1 : 1 ≤ t) (hw1 : 1 ≤ w)
    (ht_le : t ≤ L.sum + (w - 1))
    (hmany : (L.filter (fun x => decide (2 ≤ x))).sum + (w - 1) < L.sum + w - t) :
    t - 1 ≤ gcMaxK L w t := by
  rcases sorted_eq_replicate_one_append_ge2 hsort h1 with ⟨o, hL⟩
  set L2 := L.filter (fun x => decide (2 ≤ x))
  have hsum : L.sum = o + L2.sum := by rw [hL, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
  have ho_ge : t ≤ o := by omega
  have hlen : L.length = o + L2.length := by rw [hL, List.length_append, List.length_replicate]
  have hms : minSum L (t - 1) = t - 1 := by
    unfold minSum
    rw [hL, List.take_append_of_le_length (by rw [List.length_replicate]; omega),
      List.take_replicate, Nat.min_eq_left (by omega), List.sum_replicate, smul_eq_mul, mul_one]
  have htb : L.sum + w - t ≤ L.sum + (w - 1) := by omega
  have hsp := gcMinK_spec (L := L) (w := w) (t := L.sum + w - t) htb
  have hcb := minSum_add_maxSum_compl L (k := t - 1) (by omega)
  have hmax_ge : L.sum + w - t ≤ maxSum L (L.length - (t - 1)) + (w - 1) := by omega
  have hkb_le : gcMinK L w (L.sum + w - t) ≤ L.length - (t - 1) := by
    by_contra hlt
    have := hsp.2.2 (L.length - (t - 1)) (by omega)
    omega
  change t - 1 ≤ L.length - gcMinK L w (L.sum + w - t)
  omega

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

private lemma gcMinK_strict_of_avg {L : List ℕ} {W t k : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ L, 1 ≤ x)
    (ht : t ≤ (L.filter (2 ≤ ·)).sum + (W - 1))
    (hk_le : k ≤ (L.filter (2 ≤ ·)).length)
    (hk_lt : (L.filter (2 ≤ ·)).length * (t - (W - 1)) < k * (L.filter (2 ≤ ·)).sum) :
    gcMinK L W t < k ∨ (gcMinK L W t = k ∧ t < maxSum L k + (W - 1)) := by
  have hle := gcMinK_le_of_avg hsort hpos ht hk_le (le_of_lt hk_lt)
  by_cases heq : gcMinK L W t = k
  · right; refine ⟨heq, ?_⟩
    set L2 := L.filter (fun x => decide (2 ≤ x))
    have havg : k * L2.sum ≤ L2.length * maxSum L2 k := sorted_maxSum_avg (hsort.filter _) hk_le
    have hm_eq : maxSum L k = maxSum L2 k := by
      have hge := gcMinK_eq_filter_ge2 hsort hpos ht
      rw [← heq, hge.2, ← hge.1, heq]
    have hlt_mul : L2.length * (t - (W - 1)) < L2.length * maxSum L2 k := lt_of_lt_of_le hk_lt havg
    have hlt_ms : t - (W - 1) < maxSum L2 k := Nat.lt_of_mul_lt_mul_left hlt_mul
    rw [hm_eq]; clear * - hlt_ms; omega
  · exact Or.inl (by omega)

private lemma gcMinK_strict_of_le_M {L : List ℕ} {W t M : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ L, 1 ≤ x) (hW3 : 3 ≤ W) (hM1 : 1 ≤ M)
    (ht : t ≤ (L.filter (2 ≤ ·)).sum + (W - 1))
    (hX : t - (W - 1) ≤ M) :
    gcMinK L W t < M ∨ (gcMinK L W t = M ∧ t < maxSum L M + (W - 1)) := by
  set L2 := L.filter (fun x => decide (2 ≤ x))
  have hge := gcMinK_eq_filter_ge2 hsort hpos ht
  have hb2 : ∀ x ∈ L2, 2 ≤ x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hbd := h4_gcMinK_ge2_bound (hsort.filter _) hb2 hW3 ht
  by_cases hleW : t ≤ W - 1
  · left; rw [gcMinK_eq_zero_of_le hleW]; omega
  · have hposk : 0 < gcMinK L2 W t := by
      have hsp := gcMinK_spec ht
      by_contra h0; push Not at h0
      have h0' : gcMinK L2 W t = 0 := by omega
      rw [h0', maxSum_zero] at hsp; omega
    have h2 := hbd.2.1 hposk
    by_cases hM_eq : gcMinK L W t = M
    · right; refine ⟨hM_eq, ?_⟩
      have hsp := gcMinK_spec ht
      have hM_le : M ≤ L2.length := by rw [← hM_eq, hge.1]; exact hsp.1
      have hms := maxSum_ge_two_mul hb2 hM_le
      have hm_eq : maxSum L M = maxSum L2 M := by
        rw [← hM_eq, hge.2, ← hge.1, hM_eq]
      rw [hm_eq]; clear * - hms hX hM1 hleW hW3; omega
    · left; rw [hge.1] at hM_eq ⊢; clear * - h2 hX hM1 hleW hM_eq; omega

private lemma gcMinK_le_of_gt_ge2 {L : List ℕ} {W t : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ L, 1 ≤ x)
    (ht_lo : (L.filter (2 ≤ ·)).sum + (W - 1) ≤ t)
    (ht_hi : t ≤ L.sum + (W - 1)) :
    gcMinK L W t ≤ (L.filter (2 ≤ ·)).length + (t - ((L.filter (2 ≤ ·)).sum + (W - 1))) := by
  rcases sorted_eq_replicate_one_append_ge2 hsort hpos with ⟨o, hL⟩
  set L2 := L.filter (2 ≤ ·)
  set r := t - (L2.sum + (W - 1))
  have hL_len : L.length = o + L2.length := by rw [hL, List.length_append, List.length_replicate]
  have hL_sum : L.sum = o + L2.sum := by
    rw [hL, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
  have hr_le_o : r ≤ o := by omega
  set k := L2.length + r
  have hsub : L.length - k = o - r := by omega
  have hdrop : L.drop (L.length - k) = List.replicate r 1 ++ L2 := by
    rw [hsub, hL, List.drop_append, List.drop_replicate, List.length_replicate,
      show o - r - o = 0 by omega, List.drop_zero, show o - (o - r) = r by omega]
  have hms : maxSum L k = r + L2.sum := by
    unfold maxSum; rw [hdrop, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
  by_contra hlt
  have hsp := (gcMinK_spec (L := L) (w := W) (t := t) ht_hi).2.2 k (by omega)
  omega

private lemma gcMinK_le_of_c3_ge2 {L : List ℕ} {W t k : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (h2 : ∀ x ∈ L, 2 ≤ x)
    (ht : t ≤ L.sum + (W - 1)) (hk_le : k ≤ L.length)
    (hk_c3 : t ≤ 2 * k + min k (L.filter (3 ≤ ·)).length + (W - 1)) :
    gcMinK L W t ≤ k := by
  have hms := maxSum_ge_2k_add_min_c3 hsort h2 hk_le
  by_contra hlt
  have hsp := (gcMinK_spec (L := L) (w := W) (t := t) ht).2.2 k (by omega)
  omega

private lemma maxSum_one_ge_of_mem {M : List ℕ} (hsort : M.Pairwise (· ≤ ·)) {x : ℕ} (hx : x ∈ M) :
    x ≤ maxSum M 1 := by
  rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
  have hlast : M.length - 1 < M.length := by omega
  have hle : M[i] ≤ M[M.length - 1] := by
    rcases eq_or_lt_of_le (show i ≤ M.length - 1 by omega) with heq | hlt
    · simp [heq]
    · exact List.pairwise_iff_getElem.mp hsort i (M.length - 1) hi hlast hlt
  have hm1 : maxSum M 1 = M[M.length - 1] := by
    unfold maxSum
    have hlen : (M.drop (M.length - 1)).length = 1 := by simp; omega
    rcases List.length_eq_one_iff.mp hlen with ⟨a, ha⟩
    have h0 : (M.drop (M.length - 1))[0]'(by rw [ha]; simp) = a := by simp [ha]
    rw [List.getElem_drop] at h0
    simp only [add_zero] at h0
    rw [ha, ← h0]; simp
  rw [hm1]; exact hle

private lemma maxGapOk_of_not_const1 {L : List ℕ} {W : ℕ} (hW3 : 3 ≤ W)
    (hsort : L.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ L, 1 ≤ x) (hle : ∀ x ∈ L, x ≤ W)
    (hnot : ¬ (∀ x ∈ L, x = 1 ∨ x = W)) :
    maxGapOk (W - 2) L := by
  push Not at hnot
  rcases hnot with ⟨m, hm, hm1, hmW⟩
  have hm_lo : 2 ≤ m := by have := hpos m hm; omega
  have hm_hi : m ≤ W - 1 := by have := hle m hm; omega
  intro i hi
  have ha := hpos L[i] (List.getElem_mem (by omega))
  have hb := hle L[i + 1] (List.getElem_mem hi)
  have hnot1W : ¬ (L[i] = 1 ∧ L[i + 1] = W) := by
    intro ⟨h1, hW⟩
    rcases List.getElem_of_mem hm with ⟨j, hj, hmj⟩
    by_cases hji : j ≤ i
    · have hle_ij : L[j] ≤ L[i] := by
        rcases eq_or_lt_of_le hji with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hsort j i hj (by omega) hlt
      omega
    · have hle_ij : L[i + 1] ≤ L[j] := by
        rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with heq | hlt
        · subst heq; exact le_rfl
        · exact List.pairwise_iff_getElem.mp hsort (i + 1) j hi hj hlt
      omega
  omega

private lemma list_sum_ge_two_len {M : List ℕ} (h2 : ∀ x ∈ M, 2 ≤ x) : 2 * M.length ≤ M.sum := by
  induction M with
  | nil => simp
  | cons a tl ih =>
    have ha := h2 a List.mem_cons_self
    have htl := ih (fun y hy => h2 y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons, List.sum_cons]; omega

private lemma list_sum_le_two_add_c3 {M : List ℕ} {U : ℕ} (hM : ∀ x ∈ M, 2 ≤ x ∧ x ≤ U) :
    M.sum ≤ 2 * M.length + (U - 2) * (M.filter (3 ≤ ·)).length := by
  induction M with
  | nil => simp
  | cons a tl ih =>
    have ha := hM a List.mem_cons_self
    have htl := ih (fun y hy => hM y (List.mem_cons_of_mem _ hy))
    simp only [List.sum_cons, List.length_cons, List.filter_cons, decide_eq_true_eq]
    by_cases h3a : 3 ≤ a
    · simp only [h3a, ↓reduceIte, List.length_cons, mul_add, mul_one]; clear * - ha htl h3a; omega
    · simp only [h3a, ↓reduceIte]; clear * - ha htl h3a; omega

private lemma list_sum_sub_len_filter_ge2 {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ L, 1 ≤ x) :
    ∃ o : ℕ, L.length = o + (L.filter (2 ≤ ·)).length ∧
      L.sum = o + (L.filter (2 ≤ ·)).sum ∧
      2 * (L.filter (2 ≤ ·)).length ≤ (L.filter (2 ≤ ·)).sum := by
  rcases sorted_eq_replicate_one_append_ge2 hsort hpos with ⟨o, hsp⟩
  set L2 := L.filter (fun x => decide (2 ≤ x))
  have h2 : ∀ x ∈ L2, 2 ≤ x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  exact ⟨o, by rw [hsp, List.length_append, List.length_replicate],
    by rw [hsp, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one],
    list_sum_ge_two_len h2⟩

private lemma mul_le_mul_of_avg_gap {M n o X S : ℕ}
    (hX : M + 1 ≤ X) (hn : n + o ≤ 2 * M) (hS : 2 * X ≤ S + o) :
    n * X ≤ M * S := by
  have : 2 * (n * X) ≤ 2 * (M * S) := by nlinarith
  omega

private lemma mul_lt_mul_of_avg_gap {M n o X S : ℕ}
    (_hM : 1 ≤ M) (hX : M + 1 ≤ X) (hn : n + o + 1 ≤ 2 * M) (hS : 2 * X ≤ S + o + 1) :
    n * X < M * S := by
  have : 2 * (n * X) < 2 * (M * S) := by nlinarith
  omega

private lemma h4_hi_of_dual {Lb Lc : List ℕ} {W₁ V₁ d_hi target : ℕ}
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hd1 : 1 ≤ d_hi)
    (_hdb : d_hi ≤ Lb.sum + (W₁ - 1)) (_hdc : d_hi ≤ Lc.sum + (V₁ - 1))
    (htgt : target ≤ Lb.length + Lc.length)
    (hsum : gcMinK Lb W₁ (Lb.sum + W₁ - d_hi) + gcMinK Lc V₁ (Lc.sum + V₁ - d_hi) ≤
      Lb.length + Lc.length - target)
    (hstrict : gcMinK Lb W₁ (Lb.sum + W₁ - d_hi) + gcMinK Lc V₁ (Lc.sum + V₁ - d_hi) =
      Lb.length + Lc.length - target →
      Lb.sum + W₁ - d_hi < maxSum Lb (gcMinK Lb W₁ (Lb.sum + W₁ - d_hi)) + (W₁ - 1) ∨
      Lc.sum + V₁ - d_hi < maxSum Lc (gcMinK Lc V₁ (Lc.sum + V₁ - d_hi)) + (V₁ - 1)) :
    target ≤ gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi ∧
    (gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi = target →
      minSum Lb (gcMaxK Lb W₁ d_hi) + 1 < d_hi ∨
      minSum Lc (gcMaxK Lc V₁ d_hi) + 1 < d_hi) := by
  set kb' := gcMinK Lb W₁ (Lb.sum + W₁ - d_hi)
  set kc' := gcMinK Lc V₁ (Lc.sum + V₁ - d_hi)
  have hkb_le : kb' ≤ Lb.length := (gcMinK_spec (by clear * - hd1 hW3; omega)).1
  have hkc_le : kc' ≤ Lc.length := (gcMinK_spec (by clear * - hd1 hV3; omega)).1
  have hmb : gcMaxK Lb W₁ d_hi = Lb.length - kb' := rfl
  have hmc : gcMaxK Lc V₁ d_hi = Lc.length - kc' := rfl
  refine ⟨by rw [hmb, hmc]; clear * - hsum hkb_le hkc_le htgt; omega, fun heq => ?_⟩
  rw [hmb, hmc] at heq ⊢
  have hkeq : kb' + kc' = Lb.length + Lc.length - target := by clear * - heq hkb_le hkc_le htgt; omega
  have hcb := minSum_add_maxSum_compl Lb (k := Lb.length - kb') (Nat.sub_le _ _)
  have hcc := minSum_add_maxSum_compl Lc (k := Lc.length - kc') (Nat.sub_le _ _)
  rw [show Lb.length - (Lb.length - kb') = kb' by clear * - hkb_le; omega] at hcb
  rw [show Lc.length - (Lc.length - kc') = kc' by clear * - hkc_le; omega] at hcc
  rcases hstrict hkeq with h | h
  · left; clear * - h hcb hW3; omega
  · right; clear * - h hcc hV3; omega

-- ============================================================================
-- Section 3: Universal Analytic GC_SUPER Theorems for H4 (W1 + V1 >= 9 and {7, 8})
-- ============================================================================

private lemma h4_gc_hi_q_ge9_core
    {d p q sA d₂ W₁ W₂ V₁ V₂ w₂ v₂ rB rC d_hi : ℕ}
    {B₂' C₂' : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p)
    (hd₂_lo : 3 ≤ d₂) (hd₂_hi : d₂ ≤ 3 + sA) (hd_eq : q + p + 3 + sA = d)
    (hB₂_s : w₂ + B₂'.sum = d₂) (hC₂_s : v₂ + C₂'.sum = d₂)
    (hw₂1 : 1 ≤ w₂) (hw₂_lt : w₂ < W₂) (hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < V₂)
    (hwv₁' : 3 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV9 : 9 ≤ W₁ + V₁)
    (hW21 : W₂ ≤ W₁) (hV21 : V₂ ≤ V₁) (hr_le1 : rB + rC ≤ 1)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hLb_s1 : Lb.length ≤ Lb.sum) (hLc_s1 : Lc.length ≤ Lc.sum)
    (hb_ne : 1 ≤ Lb.length) (hc_ne : 1 ≤ Lc.length)
    (hcard : Lb.length + Lc.length + rB + rC = q + p - 6)
    (hbsum : Lb.sum + W₁ + W₂ + B₂'.sum + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + C₂'.sum + rC = d)
    (hd_lo : q ≤ d_hi) (hdb : d_hi ≤ Lb.sum + (W₁ - 1)) (hdc : d_hi ≤ Lc.sum + (V₁ - 1))
    (hcases : d_hi = q + (sA - (d₂ - 3)) ∨ d_hi = Lb.sum + (W₁ - 1) ∨ d_hi = Lc.sum + (V₁ - 1)) :
    q - 3 ≤ gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi ∧
    (gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi = q - 3 →
      minSum Lb (gcMaxK Lb W₁ d_hi) + 1 < d_hi ∨
      minSum Lc (gcMaxK Lc V₁ d_hi) + 1 < d_hi) := by
  set Lb2 := Lb.filter (fun x => decide (2 ≤ x))
  set Lc2 := Lc.filter (fun y => decide (2 ≤ y))
  rcases list_sum_sub_len_filter_ge2 hsb hb1 with ⟨oB, hLb_len, hLb_sum, _⟩
  rcases list_sum_sub_len_filter_ge2 hsc hc1 with ⟨oC, hLc_len, hLc_sum, _⟩
  change Lb.length = oB + Lb2.length at hLb_len
  change Lb.sum = oB + Lb2.sum at hLb_sum
  change Lc.length = oC + Lc2.length at hLc_len
  change Lc.sum = oC + Lc2.sum at hLc_sum
  have hb2 : ∀ x ∈ Lb2, 2 ≤ x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hc2 : ∀ y ∈ Lc2, 2 ≤ y := fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2
  have hsb2 : Lb2.Pairwise (· ≤ ·) := hsb.filter _
  have hsc2 : Lc2.Pairwise (· ≤ ·) := hsc.filter _
  set tb := Lb.sum + W₁ - d_hi with htb_def
  set tc := Lc.sum + V₁ - d_hi with htc_def
  by_cases hmanyB : Lb2.sum + (W₁ - 1) < tb
  · have h1 := gcMaxK_of_many_ones hsb hb1 (by clear * - hd_lo hq4; omega) (by clear * - hW3; omega) hdb hmanyB
    exact ⟨by clear * - h1 hd_lo hq4; omega, fun heq => by exfalso; clear * - h1 heq hd_lo hq4; omega⟩
  · by_cases hmanyC : Lc2.sum + (V₁ - 1) < tc
    · have h1 := gcMaxK_of_many_ones hsc hc1 (by clear * - hd_lo hq4; omega) (by clear * - hV3; omega) hdc hmanyC
      exact ⟨by clear * - h1 hd_lo hq4; omega, fun heq => by exfalso; clear * - h1 heq hd_lo hq4; omega⟩
    · have htbp2 : tb ≤ Lb2.sum + (W₁ - 1) := by clear * - hmanyB; omega
      have htcp2 : tc ≤ Lc2.sum + (V₁ - 1) := by clear * - hmanyC; omega
      have heqB : gcMinK Lb W₁ tb = gcMinK Lb2 W₁ tb ∧
          maxSum Lb (gcMinK Lb W₁ tb) = maxSum Lb2 (gcMinK Lb2 W₁ tb) :=
        gcMinK_eq_filter_ge2 hsb hb1 htbp2
      have heqC : gcMinK Lc V₁ tc = gcMinK Lc2 V₁ tc ∧
          maxSum Lc (gcMinK Lc V₁ tc) = maxSum Lc2 (gcMinK Lc2 V₁ tc) :=
        gcMinK_eq_filter_ge2 hsc hc1 htcp2
      set M := p - 3 - (rB + rC) with hM_def
      have hM_eq : Lb.length + Lc.length - (q - 3) = M := by clear * - hcard hq4 hp7 hr_le1 hM_def; omega
      have hM3 : 3 ≤ M := by clear * - hp7 hr_le1 hM_def; omega
      have hlt_unclamped : d_hi = q + (sA - (d₂ - 3)) →
          gcMinK Lb2 W₁ tb + gcMinK Lc2 V₁ tc < M := fun h1 => by
        have htb_eq : tb = p - (W₂ - w₂) - rB := by
          clear * - h1 htb_def hd_eq hd₂_lo hd₂_hi hB₂_s hw₂_lt hbsum hdb hW3; omega
        have htc_eq : tc = p - (V₂ - v₂) - rC := by
          clear * - h1 htc_def hd_eq hd₂_lo hd₂_hi hC₂_s hv₂_lt hcsum hdc hV3; omega
        have hbd_b := h4_gcMinK_ge2_bound hsb2 hb2 hW3 htbp2
        have hbd_c := h4_gcMinK_ge2_bound hsc2 hc2 hV3 htcp2
        by_cases hb0 : gcMinK Lb2 W₁ tb = 0 <;> by_cases hc0 : gcMinK Lc2 V₁ tc = 0
        · clear * - hb0 hc0 hM3; omega
        · have h2 := hbd_c.2.1 (Nat.pos_of_ne_zero hc0)
          clear * - hb0 h2 htc_eq hV3 hv₂_lt hr_le1 hp7 hM_def; omega
        · have h1' := hbd_b.2.1 (Nat.pos_of_ne_zero hb0)
          clear * - hc0 h1' htb_eq hW3 hw₂_lt hr_le1 hp7 hM_def; omega
        · have h1' := hbd_b.2.1 (Nat.pos_of_ne_zero hb0)
          have h2 := hbd_c.2.1 (Nat.pos_of_ne_zero hc0)
          clear * - h1' h2 htb_eq htc_eq hW3 hV3 hWV9 hwv₁' hr_le1 hp7 hM_def; omega
      apply h4_hi_of_dual hW3 hV3 (by clear * - hd_lo hq4; omega) hdb hdc
        (by clear * - hcard hq4 hp7 hr_le1; omega)
      · change gcMinK Lb W₁ tb + gcMinK Lc V₁ tc ≤ Lb.length + Lc.length - (q - 3)
        rw [hM_eq, heqB.1, heqC.1]
        rcases hcases with h1 | h2 | h3
        · exact le_of_lt (hlt_unclamped h1)
        · have htb1 : tb = 1 := by clear * - h2 htb_def hW3; omega
          have hrb0 : gcMinK Lb2 W₁ tb = 0 := gcMinK_eq_zero_of_le (by clear * - htb1 hW3; omega)
          rw [hrb0, zero_add]
          by_cases hlen : M ≤ Lc2.length
          · by_cases hX : tc - (V₁ - 1) ≤ M
            · have hbd_c := h4_gcMinK_ge2_bound hsc2 hc2 hV3 htcp2
              by_cases hc0 : gcMinK Lc2 V₁ tc = 0
              · rw [hc0]; exact Nat.zero_le _
              · have h2' := hbd_c.2.1 (Nat.pos_of_ne_zero hc0); clear * - h2' hX hM3 hV3; omega
            · rw [← heqC.1]
              apply gcMinK_le_of_avg hsc hc1 htcp2 hlen
              change Lc2.length * (tc - (V₁ - 1)) ≤ M * Lc2.sum
              apply mul_le_mul_of_avg_gap (o := oC) (by clear * - hX; omega)
                (by clear * - hLc_len hcard hb_ne hqp hq4 hp7 hr_le1 hM_def; omega)
              have h2d : Lc.sum + 2 ≤ 2 * d_hi := by
                clear * - h2 hbsum hcsum hB₂_s hC₂_s hW21 hV3 hv₂_lt hw₂1 hLb_s1 hb_ne hr_le1; omega
              clear * - h2d hLc_sum hdc hV3 htc_def hX hM3; omega
          · exact le_trans (gcMinK_spec htcp2).1 (by clear * - hlen; omega)
        · have htc1 : tc = 1 := by clear * - h3 htc_def hV3; omega
          have hrc0 : gcMinK Lc2 V₁ tc = 0 := gcMinK_eq_zero_of_le (by clear * - htc1 hV3; omega)
          rw [hrc0, add_zero]
          by_cases hlen : M ≤ Lb2.length
          · by_cases hX : tb - (W₁ - 1) ≤ M
            · have hbd_b := h4_gcMinK_ge2_bound hsb2 hb2 hW3 htbp2
              by_cases hb0 : gcMinK Lb2 W₁ tb = 0
              · rw [hb0]; exact Nat.zero_le _
              · have h1' := hbd_b.2.1 (Nat.pos_of_ne_zero hb0); clear * - h1' hX hM3 hW3; omega
            · rw [← heqB.1]
              apply gcMinK_le_of_avg hsb hb1 htbp2 hlen
              change Lb2.length * (tb - (W₁ - 1)) ≤ M * Lb2.sum
              apply mul_le_mul_of_avg_gap (o := oB) (by clear * - hX; omega)
                (by clear * - hLb_len hcard hc_ne hqp hq4 hp7 hr_le1 hM_def; omega)
              have h2d : Lb.sum + 2 ≤ 2 * d_hi := by
                clear * - h3 hbsum hcsum hB₂_s hC₂_s hV21 hW3 hw₂_lt hv₂1 hLc_s1 hc_ne hr_le1; omega
              clear * - h2d hLb_sum hdb hW3 htb_def hX hM3; omega
          · exact le_trans (gcMinK_spec htbp2).1 (by clear * - hlen; omega)
      · intro heq
        change gcMinK Lb W₁ tb + gcMinK Lc V₁ tc = Lb.length + Lc.length - (q - 3) at heq
        rw [hM_eq, heqB.1, heqC.1] at heq
        change tb < maxSum Lb (gcMinK Lb W₁ tb) + (W₁ - 1) ∨
          tc < maxSum Lc (gcMinK Lc V₁ tc) + (V₁ - 1)
        rw [heqB.2, heqC.2]
        rcases hcases with h1 | h2 | h3
        · exact False.elim (ne_of_lt (hlt_unclamped h1) heq)
        · left
          have htb1 : tb = 1 := by clear * - h2 htb_def hW3; omega
          rw [gcMinK_eq_zero_of_le (by clear * - htb1 hW3; omega), maxSum_zero]
          clear * - htb1 hW3; omega
        · right
          have htc1 : tc = 1 := by clear * - h3 htc_def hV3; omega
          rw [gcMinK_eq_zero_of_le (by clear * - htc1 hV3; omega), maxSum_zero]
          clear * - htc1 hV3; omega

/-- Universal right-endpoint `hi(q)` theorem for `W₁ + V₁ ≥ 9`, `7 ≤ p`, `rB + rC ≤ 1`:
    works for ANY 2-leaf `M₂` tree with ZERO extra hypotheses on `B₂', C₂'`! -/
private lemma h4_gc_hi_q_ge9
    {d p q sA d₂ W₁ W₂ V₁ V₂ w₂ v₂ rB rC : ℕ}
    {B₂' C₂' : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p)
    (hd₂_lo : 3 ≤ d₂) (hd₂_hi : d₂ ≤ 3 + sA) (hd_eq : q + p + 3 + sA = d)
    (hB₂_s : w₂ + B₂'.sum = d₂) (hC₂_s : v₂ + C₂'.sum = d₂)
    (hw₂1 : 1 ≤ w₂) (hw₂_lt : w₂ < W₂) (hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < V₂)
    (hwv₁' : 3 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV9 : 9 ≤ W₁ + V₁)
    (hW21 : W₂ ≤ W₁) (hV21 : V₂ ≤ V₁) (hr_le1 : rB + rC ≤ 1)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hb_ne : 1 ≤ Lb.length) (hc_ne : 1 ≤ Lc.length)
    (hcard : Lb.length + Lc.length + rB + rC = q + p - 6)
    (hbsum : Lb.sum + W₁ + W₂ + B₂'.sum + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + C₂'.sum + rC = d) :
    let d_hi := min (q + (sA - (d₂ - 3))) (min (Lb.sum + (W₁ - 1)) (Lc.sum + (V₁ - 1)))
    q ≤ d_hi ∧
    q - 3 ≤ gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi ∧
    (gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi = q - 3 →
      minSum Lb (gcMaxK Lb W₁ d_hi) + 1 < d_hi ∨
      minSum Lc (gcMaxK Lc V₁ d_hi) + 1 < d_hi) := by
  intro d_hi
  have hLb_s1 : Lb.length ≤ Lb.sum := by
    have : ∀ M : List ℕ, (∀ x ∈ M, 1 ≤ x) → M.length ≤ M.sum := fun M => by
      induction M with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hM; simp only [List.length_cons, List.sum_cons]
        have := hM a List.mem_cons_self; have := ih (fun y hy => hM y (List.mem_cons_of_mem _ hy)); omega
    exact this Lb hb1
  have hLc_s1 : Lc.length ≤ Lc.sum := by
    have : ∀ M : List ℕ, (∀ y ∈ M, 1 ≤ y) → M.length ≤ M.sum := fun M => by
      induction M with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hM; simp only [List.length_cons, List.sum_cons]
        have := hM a List.mem_cons_self; have := ih (fun y hy => hM y (List.mem_cons_of_mem _ hy)); omega
    exact this Lc hc1
  have hqb : q ≤ Lb.sum + (W₁ - 1) := by
    clear * - hd_eq hqp hbsum hB₂_s hd₂_hi hW3 hW21 hw₂1 hLb_s1 hb_ne hr_le1; omega
  have hqc : q ≤ Lc.sum + (V₁ - 1) := by
    clear * - hd_eq hqp hcsum hC₂_s hd₂_hi hV3 hV21 hv₂1 hLc_s1 hc_ne hr_le1; omega
  have hd_lo : q ≤ d_hi := le_min (Nat.le_add_right _ _) (le_min hqb hqc)
  have hdb : d_hi ≤ Lb.sum + (W₁ - 1) := le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have hdc : d_hi ≤ Lc.sum + (V₁ - 1) := le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  have hcases : d_hi = q + (sA - (d₂ - 3)) ∨ d_hi = Lb.sum + (W₁ - 1) ∨ d_hi = Lc.sum + (V₁ - 1) := by
    rcases min_cases (q + (sA - (d₂ - 3))) (min (Lb.sum + (W₁ - 1)) (Lc.sum + (V₁ - 1))) with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · rcases min_cases (Lb.sum + (W₁ - 1)) (Lc.sum + (V₁ - 1)) with ⟨h', _⟩ | ⟨h', _⟩
      · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr (h.trans h'))
  exact ⟨hd_lo, h4_gc_hi_q_ge9_core hq4 hqp hp7 hd₂_lo hd₂_hi hd_eq hB₂_s hC₂_s
    hw₂1 hw₂_lt hv₂1 hv₂_lt hwv₁' hW3 hV3 hWV9 hW21 hV21 hr_le1 hsb hsc hb1 hc1
    hLb_s1 hLc_s1 hb_ne hc_ne hcard hbsum hcsum hd_lo hdb hdc hcases⟩

/-- Universal left-endpoint `lo(q)` theorem for `W₁ + V₁ ≥ 9`, `q ≤ p`, `rB + rC ≤ 1`
    and `B₂'.sum ≤ 1, C₂'.sum ≤ 1` (or more generally `2 ≤ w₂ + rC + (sA - (d₂ - 3))` etc.). -/
private lemma h4_gc_lo_q_ge9
    {d p q sA d₂ W₁ W₂ V₁ V₂ w₂ v₂ rB rC : ℕ}
    {B₂' C₂' : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p)
    (hd₂_lo : 3 ≤ d₂) (hd₂_hi : d₂ ≤ 3 + sA) (hd_eq : q + p + 3 + sA = d)
    (hB₂_s : w₂ + B₂'.sum = d₂) (hC₂_s : v₂ + C₂'.sum = d₂)
    (hw₂1 : 1 ≤ w₂) (_hw₂_lt : w₂ < W₂) (hv₂1 : 1 ≤ v₂) (_hv₂_lt : v₂ < V₂)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV9 : 9 ≤ W₁ + V₁)
    (hW21 : W₂ ≤ W₁) (hV21 : V₂ ≤ V₁) (hr_le1 : rB + rC ≤ 1)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hb_ne : 1 ≤ Lb.length) (hc_ne : 1 ≤ Lc.length)
    (hcard : Lb.length + Lc.length + rB + rC = q + p - 6)
    (hbsum : Lb.sum + W₁ + W₂ + B₂'.sum + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + C₂'.sum + rC = d)
    (hB2_ok : (Lb.filter (fun x => decide (2 ≤ x))).sum + (W₁ - 1) < q →
      3 ≤ w₂ + (W₁ - W₂) + ((Lb.filter (fun x => decide (2 ≤ x))).sum - (Lb.filter (fun x => decide (2 ≤ x))).length) + rC + (sA - (d₂ - 3)))
    (hC2_ok : (Lc.filter (fun y => decide (2 ≤ y))).sum + (V₁ - 1) < q →
      3 ≤ v₂ + (V₁ - V₂) + ((Lc.filter (fun y => decide (2 ≤ y))).sum - (Lc.filter (fun y => decide (2 ≤ y))).length) + rB + (sA - (d₂ - 3)))
    (hB_gap : (Lb.filter (fun x => decide (2 ≤ x))).sum + (W₁ - 1) < q →
      1 ≤ (p - q) + (V₁ - V₂) + (sA - (d₂ - 3)) + v₂ - rC)
    (hC_gap : (Lc.filter (fun y => decide (2 ≤ y))).sum + (V₁ - 1) < q →
      1 ≤ (p - q) + (W₁ - W₂) + (sA - (d₂ - 3)) + w₂ - rB) :
    gcMinK Lb W₁ q + gcMinK Lc V₁ q ≤ q - 3 ∧
    (gcMinK Lb W₁ q + gcMinK Lc V₁ q = q - 3 →
      q < maxSum Lb (gcMinK Lb W₁ q) + (W₁ - 1) ∨
      q < maxSum Lc (gcMinK Lc V₁ q) + (V₁ - 1)) := by
  set Lb2 := Lb.filter (fun x => decide (2 ≤ x))
  set Lc2 := Lc.filter (fun y => decide (2 ≤ y))
  rcases list_sum_sub_len_filter_ge2 hsb hb1 with ⟨oB, hLb_len, hLb_sum, hLb2_2⟩
  rcases list_sum_sub_len_filter_ge2 hsc hc1 with ⟨oC, hLc_len, hLc_sum, hLc2_2⟩
  change Lb.length = oB + Lb2.length at hLb_len
  change Lb.sum = oB + Lb2.sum at hLb_sum
  change 2 * Lb2.length ≤ Lb2.sum at hLb2_2
  change Lc.length = oC + Lc2.length at hLc_len
  change Lc.sum = oC + Lc2.sum at hLc_sum
  change 2 * Lc2.length ≤ Lc2.sum at hLc2_2
  have hb2 : ∀ x ∈ Lb2, 2 ≤ x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hc2 : ∀ y ∈ Lc2, 2 ≤ y := fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2
  have hqb : q ≤ Lb.sum + (W₁ - 1) := by
    clear * - hd_eq hqp hbsum hB₂_s hd₂_hi hW3 hW21 hw₂1 hLb_len hLb_sum hLb2_2 hb_ne hr_le1; omega
  have hqc : q ≤ Lc.sum + (V₁ - 1) := by
    clear * - hd_eq hqp hcsum hC₂_s hd₂_hi hV3 hV21 hv₂1 hLc_len hLc_sum hLc2_2 hc_ne hr_le1; omega
  by_cases hB2 : q ≤ Lb2.sum + (W₁ - 1)
  · by_cases hC2 : q ≤ Lc2.sum + (V₁ - 1)
    · have heqB : gcMinK Lb W₁ q = gcMinK Lb2 W₁ q ∧
          maxSum Lb (gcMinK Lb W₁ q) = maxSum Lb2 (gcMinK Lb2 W₁ q) :=
        gcMinK_eq_filter_ge2 hsb hb1 hB2
      have heqC : gcMinK Lc V₁ q = gcMinK Lc2 V₁ q ∧
          maxSum Lc (gcMinK Lc V₁ q) = maxSum Lc2 (gcMinK Lc2 V₁ q) :=
        gcMinK_eq_filter_ge2 hsc hc1 hC2
      rw [heqB.2, heqC.2, heqB.1, heqC.1]
      have hbd_b := h4_gcMinK_ge2_bound (hsb.filter _) hb2 hW3 hB2
      have hbd_c := h4_gcMinK_ge2_bound (hsc.filter _) hc2 hV3 hC2
      have hsp_b := gcMinK_spec hB2
      have hsp_c := gcMinK_spec hC2
      set kb := gcMinK Lb2 W₁ q
      set kc := gcMinK Lc2 V₁ q
      have hle : kb + kc ≤ q - 3 := by
        by_cases hb0 : kb = 0 <;> by_cases hc0 : kc = 0
        · clear * - hb0 hc0 hq4; omega
        · have h2 := hbd_c.2.1 (Nat.pos_of_ne_zero hc0); clear * - hb0 h2 hV3 hq4; omega
        · have h1 := hbd_b.2.1 (Nat.pos_of_ne_zero hb0); clear * - hc0 h1 hW3 hq4; omega
        · have h1 := hbd_b.2.1 (Nat.pos_of_ne_zero hb0); have h2 := hbd_c.2.1 (Nat.pos_of_ne_zero hc0)
          clear * - h1 h2 hWV9 hq4; omega
      refine ⟨hle, fun heq => ?_⟩
      by_cases hb0 : kb = 0
      · by_cases hltW : q < W₁ - 1
        · left; rw [hb0, maxSum_zero]; clear * - hltW; omega
        · right
          have hms := maxSum_ge_two_mul hc2 hsp_c.1
          clear * - hb0 heq hltW hms hWV9 hW3 hV3 hq4; omega
      · by_cases hc0 : kc = 0
        · by_cases hltV : q < V₁ - 1
          · right; rw [hc0, maxSum_zero]; clear * - hltV; omega
          · left
            have hms := maxSum_ge_two_mul hb2 hsp_b.1
            clear * - hc0 heq hltV hms hWV9 hW3 hV3 hq4; omega
        · have hmsb := maxSum_ge_two_mul hb2 hsp_b.1
          have hmsc := maxSum_ge_two_mul hc2 hsp_c.1
          by_contra hno
          have h1 : maxSum Lb2 kb + (W₁ - 1) = q := by
            have := hsp_b.2.1; by_contra hne; exact hno (Or.inl (by clear * - this hne; omega))
          have h2 : maxSum Lc2 kc + (V₁ - 1) = q := by
            have := hsp_c.2.1; by_contra hne; exact hno (Or.inr (by clear * - this hne; omega))
          clear * - hmsb hmsc h1 h2 heq hWV9 hW3 hV3 hq4; omega
    · have hC2_lt : Lc2.sum + (V₁ - 1) < q := by clear * - hC2; omega
      have hC2_ok' := hC2_ok hC2_lt
      have hC_gap' := hC_gap hC2_lt
      have hkc_gt : gcMinK Lc V₁ q ≤ Lc2.length + (q - (Lc2.sum + (V₁ - 1))) :=
        gcMinK_le_of_gt_ge2 hsc hc1 (le_of_lt hC2_lt) hqc
      set M := (Lc2.sum - Lc2.length) + V₁ - 4 with hM_def
      have hLb_card_eq : Lb2.length + oB + rB + 9 + sA = V₁ + V₂ + C₂'.sum + (Lc2.sum - Lc2.length) := by
        clear * - hq4 hqp hLb_len hLc_len hLc_sum hcard hcsum hd_eq hLc2_2; omega
      have hM1 : 1 ≤ M := by
        by_contra h0
        clear * - h0 hLb_card_eq hLb_len hb_ne hV3 hV21 hC₂_s hd₂_lo hd₂_hi hC2_ok' hLc2_2 hM_def; omega
      have hsum_step : gcMinK Lb W₁ q < M ∨ (gcMinK Lb W₁ q = M ∧ q < maxSum Lb M + (W₁ - 1)) := by
        by_cases hX : q - (W₁ - 1) ≤ M
        · exact gcMinK_strict_of_le_M hsb hb1 hW3 hM1 hB2 hX
        · by_cases hlen : M ≤ Lb2.length
          · apply gcMinK_strict_of_avg hsb hb1 hB2 hlen
            change Lb2.length * (q - (W₁ - 1)) < M * Lb2.sum
            apply mul_lt_mul_of_avg_gap (o := oB) hM1 (by clear * - hX; omega)
              (by clear * - hLb_card_eq hC₂_s hd₂_lo hd₂_hi hC2_ok' hV21 hV3 hLc2_2 hM_def; omega)
              (by clear * - hbsum hLb_sum hd_eq hB₂_s hd₂_lo hd₂_hi hqp hW21 hC_gap' hW3; omega)
          · left
            have heqB : gcMinK Lb W₁ q = gcMinK Lb2 W₁ q ∧
                maxSum Lb (gcMinK Lb W₁ q) = maxSum Lb2 (gcMinK Lb2 W₁ q) :=
              gcMinK_eq_filter_ge2 hsb hb1 hB2
            rw [heqB.1]; exact lt_of_le_of_lt (gcMinK_spec hB2).1 (by clear * - hlen; omega)
      rcases hsum_step with hlt | ⟨heqM, hstr⟩
      · exact ⟨by clear * - hlt hkc_gt hC2 hLc2_2 hM1 hV3 hq4 hM_def; omega,
          fun heq => by exfalso; clear * - hlt hkc_gt hC2 heq hLc2_2 hM1 hV3 hq4 hM_def; omega⟩
      · exact ⟨by clear * - heqM hkc_gt hC2 hLc2_2 hM1 hV3 hq4 hM_def; omega,
          fun _ => Or.inl (by rw [heqM]; exact hstr)⟩
  · by_cases hC2 : q ≤ Lc2.sum + (V₁ - 1)
    · have hB2_lt : Lb2.sum + (W₁ - 1) < q := by clear * - hB2; omega
      have hB2_ok' := hB2_ok hB2_lt
      have hB_gap' := hB_gap hB2_lt
      have hkb_gt : gcMinK Lb W₁ q ≤ Lb2.length + (q - (Lb2.sum + (W₁ - 1))) :=
        gcMinK_le_of_gt_ge2 hsb hb1 (le_of_lt hB2_lt) hqb
      set M := (Lb2.sum - Lb2.length) + W₁ - 4 with hM_def
      have hLc_card_eq : Lc2.length + oC + rC + 9 + sA = W₁ + W₂ + B₂'.sum + (Lb2.sum - Lb2.length) := by
        clear * - hq4 hqp hLb_len hLc_len hLb_sum hcard hbsum hd_eq hLb2_2; omega
      have hM1 : 1 ≤ M := by
        by_contra h0
        clear * - h0 hLc_card_eq hLc_len hc_ne hW3 hW21 hB₂_s hd₂_lo hd₂_hi hB2_ok' hLb2_2 hM_def; omega
      have hsum_step : gcMinK Lc V₁ q < M ∨ (gcMinK Lc V₁ q = M ∧ q < maxSum Lc M + (V₁ - 1)) := by
        by_cases hX : q - (V₁ - 1) ≤ M
        · exact gcMinK_strict_of_le_M hsc hc1 hV3 hM1 hC2 hX
        · by_cases hlen : M ≤ Lc2.length
          · apply gcMinK_strict_of_avg hsc hc1 hC2 hlen
            change Lc2.length * (q - (V₁ - 1)) < M * Lc2.sum
            apply mul_lt_mul_of_avg_gap (o := oC) hM1 (by clear * - hX; omega)
              (by clear * - hLc_card_eq hB₂_s hd₂_lo hd₂_hi hB2_ok' hW21 hW3 hLb2_2 hM_def; omega)
              (by clear * - hcsum hLc_sum hd_eq hC₂_s hd₂_lo hd₂_hi hqp hV21 hB_gap' hV3; omega)
          · left
            have heqC : gcMinK Lc V₁ q = gcMinK Lc2 V₁ q ∧
                maxSum Lc (gcMinK Lc V₁ q) = maxSum Lc2 (gcMinK Lc2 V₁ q) :=
              gcMinK_eq_filter_ge2 hsc hc1 hC2
            rw [heqC.1]; exact lt_of_le_of_lt (gcMinK_spec hC2).1 (by clear * - hlen; omega)
      rcases hsum_step with hlt | ⟨heqM, hstr⟩
      · exact ⟨by clear * - hlt hkb_gt hB2 hLb2_2 hM1 hW3 hq4 hM_def; omega,
          fun heq => by exfalso; clear * - hlt hkb_gt hB2 heq hLb2_2 hM1 hW3 hq4 hM_def; omega⟩
      · exact ⟨by clear * - heqM hkb_gt hB2 hLb2_2 hM1 hW3 hq4 hM_def; omega,
          fun _ => Or.inr (by rw [heqM]; exact hstr)⟩
    · have hB2_lt : Lb2.sum + (W₁ - 1) < q := by clear * - hB2; omega
      have hC2_lt : Lc2.sum + (V₁ - 1) < q := by clear * - hC2; omega
      have hkb_gt : gcMinK Lb W₁ q ≤ Lb2.length + (q - (Lb2.sum + (W₁ - 1))) :=
        gcMinK_le_of_gt_ge2 hsb hb1 (le_of_lt hB2_lt) hqb
      have hkc_gt : gcMinK Lc V₁ q ≤ Lc2.length + (q - (Lc2.sum + (V₁ - 1))) :=
        gcMinK_le_of_gt_ge2 hsc hc1 (le_of_lt hC2_lt) hqc
      have hbal : W₁ + W₂ + V₁ + V₂ + (Lb2.sum - Lb2.length) + (Lc2.sum - Lc2.length) +
          B₂'.sum + C₂'.sum = q + p + 12 + 2 * sA := by
        clear * - hq4 hqp hd_eq hcard hbsum hcsum hLb_len hLc_len hLb_sum hLc_sum hLb2_2 hLc2_2; omega
      have hB2_ok' := hB2_ok hB2_lt
      have hC2_ok' := hC2_ok hC2_lt
      have hstrict_lt : gcMinK Lb W₁ q + gcMinK Lc V₁ q < q - 3 := by
        clear * - hkb_gt hkc_gt hB2 hC2 hbal hB₂_s hC₂_s hd₂_lo hd₂_hi hr_le1
          hW21 hV21 hqp hLb2_2 hLc2_2 hW3 hV3 hWV9 hq4 hw₂1 hv₂1 hB2_ok' hC2_ok'
        omega
      exact ⟨le_of_lt hstrict_lt, fun heq => by exfalso; clear * - hstrict_lt heq; omega⟩

/-- Complete single-call `W₁ + V₁ ≥ 9` GC_SUPER theorem (`h4_gc_super_f3_ge9`). -/
private lemma h4_gc_super_f3_ge9
    {d p q sA d₂ W₁ W₂ V₁ V₂ w₂ v₂ rB rC : ℕ}
    {B₂' C₂' : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p)
    (hd₂_lo : 3 ≤ d₂) (hd₂_hi : d₂ ≤ 3 + sA) (hd_eq : p + q + 3 + sA = d)
    (hB₂_s : w₂ + B₂'.sum = d₂) (hC₂_s : v₂ + C₂'.sum = d₂) (hcard₂ : B₂'.card + C₂'.card = 2)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂)
    (hw₂1 : 1 ≤ w₂) (hw₂_lt : w₂ < W₂) (hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < V₂)
    (hwv₁' : 3 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV9 : 9 ≤ W₁ + V₁)
    (hW21 : W₂ ≤ W₁) (hV21 : V₂ ≤ V₁) (hr_le1 : rB + rC ≤ 1)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hgb : maxGapOk (W₁ - 2) Lb) (hgc : maxGapOk (V₁ - 2) Lc)
    (hnot_all_b : ∃ x ∈ Lb, x < W₁) (hnot_all_c : ∃ y ∈ Lc, y < V₁)
    (hsp2 : (∃ x ∈ Lb, x + 2 ≤ W₁) ∨ (∃ y ∈ Lc, y + 2 ≤ V₁))
    (hb_ne : 1 ≤ Lb.length) (hc_ne : 1 ≤ Lc.length)
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (hbsum : Lb.sum + W₁ + W₂ + B₂'.sum + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + C₂'.sum + rC = d)
    (hm1_ok : 1 ≤ rB + rC ∨ (W₂ - w₂ = 1 ∧ V₂ - v₂ = 2) ∨ (V₂ - v₂ = 1 ∧ W₂ - w₂ = 2))
    (hB2_ok : (Lb.filter (fun x => decide (2 ≤ x))).sum + (W₁ - 1) < q →
      3 ≤ w₂ + (W₁ - W₂) + ((Lb.filter (fun x => decide (2 ≤ x))).sum - (Lb.filter (fun x => decide (2 ≤ x))).length) + rC + (sA - (d₂ - 3)))
    (hC2_ok : (Lc.filter (fun y => decide (2 ≤ y))).sum + (V₁ - 1) < q →
      3 ≤ v₂ + (V₁ - V₂) + ((Lc.filter (fun y => decide (2 ≤ y))).sum - (Lc.filter (fun y => decide (2 ≤ y))).length) + rB + (sA - (d₂ - 3)))
    (hB_gap : (Lb.filter (fun x => decide (2 ≤ x))).sum + (W₁ - 1) < q →
      1 ≤ (p - q) + (V₁ - V₂) + (sA - (d₂ - 3)) + v₂ - rC)
    (hC_gap : (Lc.filter (fun y => decide (2 ≤ y))).sum + (V₁ - 1) < q →
      1 ≤ (p - q) + (W₁ - W₂) + (sA - (d₂ - 3)) + w₂ - rB) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + B₂' + Multiset.replicate rB 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ ((Lc : Multiset ℕ) + C₂' + Multiset.replicate rC 1) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hd_eq' : q + p + 3 + sA = d := by rw [add_comm q p]; exact hd_eq
  have hcard' : Lb.length + Lc.length + rB + rC = q + p - 6 := by rw [add_comm q p]; exact hcard
  have hp3 : 3 ≤ p := le_trans (by decide) hp7
  have hWV7 : 7 ≤ W₁ + V₁ := le_trans (by decide) hWV9
  set d_hi := min (q + (sA - (d₂ - 3))) (min (Lb.sum + (W₁ - 1)) (Lc.sum + (V₁ - 1)))
  have hhi : q ≤ d_hi ∧ q - 3 ≤ gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi ∧
      (gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi = q - 3 →
        minSum Lb (gcMaxK Lb W₁ d_hi) + 1 < d_hi ∨
        minSum Lc (gcMaxK Lc V₁ d_hi) + 1 < d_hi) :=
    h4_gc_hi_q_ge9 hq4 hqp hp7 hd₂_lo hd₂_hi hd_eq' hB₂_s hC₂_s hw₂1 hw₂_lt hv₂1 hv₂_lt
      hwv₁' hW3 hV3 hWV9 hW21 hV21 hr_le1 hsb hsc hb1 hc1 hb_ne hc_ne hcard' hbsum hcsum
  have hlo := h4_gc_lo_q_ge9 hq4 hqp hd₂_lo hd₂_hi hd_eq' hB₂_s hC₂_s hw₂1 hw₂_lt hv₂1 hv₂_lt
    hW3 hV3 hWV9 hW21 hV21 hr_le1 hsb hsc hb1 hc1 hb_ne hc_ne hcard' hbsum hcsum
    hB2_ok hC2_ok hB_gap hC_gap
  rcases h4_gc_master_f3 (f₀ := q) (f₁ := p) (d_hi := d_hi) hq4 hp3 hd₂_lo hd₂_hi hd_eq'
    hB₂_s hC₂_s hcard₂ ht₂ hw₂_lt hv₂_lt hwv₁' hW3 hV3 hWV7 hsb hsc hb1 hc1 hble hcle hgb hgc
    hnot_all_b hnot_all_c hsp2 hcard' hbsum hcsum hm1_ok hhi.1 (Nat.min_le_left _ _)
    (le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))
    (le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _))
    hlo.1 hhi.2.1
    (fun heq => (hlo.2 heq).elim Or.inl (fun h => Or.inr (Or.inl h)))
    (fun heq => (hhi.2.2 heq).elim Or.inl (fun h => Or.inr (Or.inl h))) with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap q p], hfy, hfz, hxyz, htr⟩

-- ============================================================================
-- Section 4: Universal Analytic GC_SUPER for W₁ + V₁ ∈ {7, 8} at f₀ = p ≥ 7
-- ============================================================================

private lemma h4_lo_p_ge2_wv8 {p W₁ V₁ : ℕ} {Lb2 Lc2 : List ℕ}
    (hp7 : 7 ≤ p) (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (h8 : W₁ + V₁ = 8)
    (hsb : Lb2.Pairwise (· ≤ ·)) (hsc : Lc2.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb2, 2 ≤ x) (hc2 : ∀ y ∈ Lc2, 2 ≤ y)
    (hble : ∀ x ∈ Lb2, x ≤ W₁) (hcle : ∀ y ∈ Lc2, y ≤ V₁)
    (hb_hi : p ≤ Lb2.sum + (W₁ - 1)) (hc_hi : p ≤ Lc2.sum + (V₁ - 1))
    (hE1 : 1 ≤ (Lb2.sum - 2 * Lb2.length) + (Lc2.sum - 2 * Lc2.length)) :
    gcMinK Lb2 W₁ p + gcMinK Lc2 V₁ p ≤ p - 3 ∧
    (gcMinK Lb2 W₁ p + gcMinK Lc2 V₁ p = p - 3 →
      p < maxSum Lb2 (gcMinK Lb2 W₁ p) + (W₁ - 1) ∨
      p < maxSum Lc2 (gcMinK Lc2 V₁ p) + (V₁ - 1)) := by
  have hsb_u := list_sum_le_two_add_c3 (U := W₁) (fun x hx => ⟨hb2 x hx, hble x hx⟩)
  have hsc_u := list_sum_le_two_add_c3 (U := V₁) (fun y hy => ⟨hc2 y hy, hcle y hy⟩)
  have hspb := gcMinK_spec hb_hi
  have hspc := gcMinK_spec hc_hi
  have hbd_b := h4_gcMinK_ge2_bound hsb hb2 hW3 hb_hi
  have hbd_c := h4_gcMinK_ge2_bound hsc hc2 hV3 hc_hi
  have hkb_pos : 1 ≤ gcMinK Lb2 W₁ p := by
    by_contra h0; have := hbd_b.1 (by omega); clear * - this hp7 h8 hV3; omega
  have hkc_pos : 1 ≤ gcMinK Lc2 V₁ p := by
    by_contra h0; have := hbd_c.1 (by omega); clear * - this hp7 h8 hW3; omega
  have hkb_le : gcMinK Lb2 W₁ p ≤ (p - (W₁ - 1) + 1) / 2 := by
    have := hbd_b.2.1 hkb_pos; clear * - this hW3 hp7 h8 hV3; omega
  have hkc_le : gcMinK Lc2 V₁ p ≤ (p - (V₁ - 1) + 1) / 2 := by
    have := hbd_c.2.1 hkc_pos; clear * - this hV3 hp7 h8 hW3; omega
  have h1_c3 : (∃ x ∈ Lb2, 3 ≤ x) ∨ (∃ y ∈ Lc2, 3 ≤ y) := by
    by_contra h0; push Not at h0
    have hc3b : (Lb2.filter (3 ≤ ·)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx; simp only [decide_eq_true_eq]; have := h0.1 x hx; omega
    have hc3c : (Lc2.filter (3 ≤ ·)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro y hy; simp only [decide_eq_true_eq]; have := h0.2 y hy; omega
    rw [hc3b] at hsb_u; rw [hc3c] at hsc_u
    clear * - hE1 hsb_u hsc_u; omega
  by_cases hpar : (p - (W₁ - 1)) % 2 = 0 ∨ (p - (V₁ - 1)) % 2 = 0
  · refine ⟨by clear * - hkb_le hkc_le hpar h8 hW3 hV3 hp7; omega, fun heq => ?_⟩
    rcases h1_c3 with hb3 | hc3
    · left; have hms := maxSum_ge_two_mul_add_one hsb hb2 hb3 hkb_pos hspb.1
      clear * - hms heq hkb_le hkc_le hpar h8 hW3 hV3 hp7; omega
    · right; have hms := maxSum_ge_two_mul_add_one hsc hc2 hc3 hkc_pos hspc.1
      clear * - hms heq hkb_le hkc_le hpar h8 hW3 hV3 hp7; omega
  · have hbo : (p - (W₁ - 1)) % 2 = 1 := by omega
    have hco : (p - (V₁ - 1)) % 2 = 1 := by omega
    rcases h1_c3 with hb3 | hc3
    · have hc3b : 1 ≤ (Lb2.filter (3 ≤ ·)).length := by
        rcases hb3 with ⟨x, hx, hx3⟩
        have hmem : x ∈ Lb2.filter (3 ≤ ·) := List.mem_filter.mpr ⟨hx, decide_eq_true hx3⟩
        exact List.length_pos_of_mem hmem
      have hkb_s : gcMinK Lb2 W₁ p ≤ (p - (W₁ - 1)) / 2 := by
        by_cases hlen : (p - (W₁ - 1)) / 2 ≤ Lb2.length
        · apply gcMinK_le_of_c3_ge2 hsb hb2 hb_hi hlen; clear * - hc3b hbo hW3 hV3 h8 hp7; omega
        · exact le_trans hspb.1 (by omega)
      refine ⟨by clear * - hkb_s hkc_le hbo hco h8 hW3 hV3 hp7; omega, fun heq => ?_⟩
      right
      have hms := maxSum_ge_two_mul hc2 hspc.1
      clear * - hms heq hkb_s hkc_le hbo hco h8 hW3 hV3 hp7; omega
    · have hc3c : 1 ≤ (Lc2.filter (3 ≤ ·)).length := by
        rcases hc3 with ⟨y, hy, hy3⟩
        have hmem : y ∈ Lc2.filter (3 ≤ ·) := List.mem_filter.mpr ⟨hy, decide_eq_true hy3⟩
        exact List.length_pos_of_mem hmem
      have hkc_s : gcMinK Lc2 V₁ p ≤ (p - (V₁ - 1)) / 2 := by
        by_cases hlen : (p - (V₁ - 1)) / 2 ≤ Lc2.length
        · apply gcMinK_le_of_c3_ge2 hsc hc2 hc_hi hlen; clear * - hc3c hco hW3 hV3 h8 hp7; omega
        · exact le_trans hspc.1 (by omega)
      refine ⟨by clear * - hkb_le hkc_s hbo hco h8 hW3 hV3 hp7; omega, fun heq => ?_⟩
      left
      have hms := maxSum_ge_two_mul hb2 hspb.1
      clear * - hms heq hkb_le hkc_s hbo hco h8 hW3 hV3 hp7; omega

private lemma h4_lo_p_ge2_wv7 {p W₁ V₁ : ℕ} {Lb2 Lc2 : List ℕ}
    (hp7 : 7 ≤ p) (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (h7 : W₁ + V₁ = 7)
    (hsb : Lb2.Pairwise (· ≤ ·)) (hsc : Lc2.Pairwise (· ≤ ·))
    (hb2 : ∀ x ∈ Lb2, 2 ≤ x) (hc2 : ∀ y ∈ Lc2, 2 ≤ y)
    (hble : ∀ x ∈ Lb2, x ≤ W₁) (hcle : ∀ y ∈ Lc2, y ≤ V₁)
    (hb_hi : p ≤ Lb2.sum + (W₁ - 1)) (hc_hi : p ≤ Lc2.sum + (V₁ - 1))
    (hE3 : 3 ≤ (Lb2.sum - 2 * Lb2.length) + (Lc2.sum - 2 * Lc2.length))
    (hnot_f7_b : p = 7 → W₁ = 4 → V₁ = 3 → (∃ x ∈ Lb2, 4 ≤ x) ∨ (∃ y ∈ Lc2, 3 ≤ y))
    (hnot_f7_c : p = 7 → W₁ = 3 → V₁ = 4 → (∃ y ∈ Lc2, 4 ≤ y) ∨ (∃ x ∈ Lb2, 3 ≤ x)) :
    gcMinK Lb2 W₁ p + gcMinK Lc2 V₁ p ≤ p - 3 ∧
    (gcMinK Lb2 W₁ p + gcMinK Lc2 V₁ p = p - 3 →
      p < maxSum Lb2 (gcMinK Lb2 W₁ p) + (W₁ - 1) ∨
      p < maxSum Lc2 (gcMinK Lc2 V₁ p) + (V₁ - 1)) := by
  have hsb_u := list_sum_le_two_add_c3 (U := W₁) (fun x hx => ⟨hb2 x hx, hble x hx⟩)
  have hsc_u := list_sum_le_two_add_c3 (U := V₁) (fun y hy => ⟨hc2 y hy, hcle y hy⟩)
  have hspb := gcMinK_spec hb_hi
  have hspc := gcMinK_spec hc_hi
  have hbd_b := h4_gcMinK_ge2_bound hsb hb2 hW3 hb_hi
  have hbd_c := h4_gcMinK_ge2_bound hsc hc2 hV3 hc_hi
  have hkb_pos : 1 ≤ gcMinK Lb2 W₁ p := by
    by_contra h0; have := hbd_b.1 (by omega); clear * - this hp7 h7 hV3; omega
  have hkc_pos : 1 ≤ gcMinK Lc2 V₁ p := by
    by_contra h0; have := hbd_c.1 (by omega); clear * - this hp7 h7 hW3; omega
  have hkb_le : gcMinK Lb2 W₁ p ≤ (p - (W₁ - 1) + 1) / 2 := by
    have := hbd_b.2.1 hkb_pos; clear * - this hW3 hp7 h7 hV3; omega
  have hkc_le : gcMinK Lc2 V₁ p ≤ (p - (V₁ - 1) + 1) / 2 := by
    have := hbd_c.2.1 hkc_pos; clear * - this hV3 hp7 h7 hW3; omega
  have hc3_cases : 2 ≤ (Lb2.filter (3 ≤ ·)).length ∨ 2 ≤ (Lc2.filter (3 ≤ ·)).length ∨
      (1 ≤ (Lb2.filter (3 ≤ ·)).length ∧ 1 ≤ (Lc2.filter (3 ≤ ·)).length) := by
    rcases (by clear * - h7 hW3 hV3; omega : (W₁ = 4 ∧ V₁ = 3) ∨ (W₁ = 3 ∧ V₁ = 4)) with ⟨hW4, hV3'⟩ | ⟨hW3', hV4⟩
    · rw [hW4] at hsb_u; rw [hV3'] at hsc_u; clear * - hE3 hsb_u hsc_u; omega
    · rw [hW3'] at hsb_u; rw [hV4] at hsc_u; clear * - hE3 hsb_u hsc_u; omega
  by_cases hb_odd : (p - (W₁ - 1)) % 2 = 1
  · have hc_even : (p - (V₁ - 1)) % 2 = 0 := by clear * - hb_odd h7 hW3 hV3 hp7; omega
    rcases hc3_cases with hb2' | hc2' | ⟨hb1', hc1'⟩
    · have hkb_s : gcMinK Lb2 W₁ p ≤ (p - (W₁ - 1) - 1) / 2 := by
        by_cases hlen : (p - (W₁ - 1) - 1) / 2 ≤ Lb2.length
        · apply gcMinK_le_of_c3_ge2 hsb hb2 hb_hi hlen; clear * - hb2' hb_odd hW3 hV3 h7 hp7; omega
        · exact le_trans hspb.1 (by omega)
      refine ⟨by clear * - hkb_s hkc_le hb_odd hc_even h7 hW3 hV3 hp7; omega, fun heq => ?_⟩
      left; have hms := maxSum_ge_2k_add_min_c3 hsb hb2 hspb.1
      clear * - hms hb2' heq hkb_s hkc_le hb_odd hc_even hW3 hV3 h7 hp7; omega
    · by_cases hge6 : 6 ≤ p - (V₁ - 1)
      · have hkc_s : gcMinK Lc2 V₁ p ≤ (p - (V₁ - 1) - 1) / 2 := by
          by_cases hlen : (p - (V₁ - 1) - 1) / 2 ≤ Lc2.length
          · apply gcMinK_le_of_c3_ge2 hsc hc2 hc_hi hlen; clear * - hc2' hc_even hW3 hV3 h7 hge6; omega
          · exact le_trans hspc.1 (by omega)
        refine ⟨by clear * - hkb_le hkc_s hb_odd hc_even h7 hW3 hV3 hp7; omega, fun heq => ?_⟩
        left; have hms := maxSum_ge_two_mul hb2 hspb.1
        clear * - hms heq hkb_le hkc_s hb_odd hc_even h7 hW3 hV3 hp7; omega
      · have hp7_eq : p = 7 := by clear * - hp7 hge6 hc_even h7 hW3 hV3; omega
        have hW3' : W₁ = 3 := by clear * - hp7_eq hb_odd hW3 hV3 h7; omega
        have hV4 : V₁ = 4 := by clear * - hW3' h7; omega
        rcases hnot_f7_c hp7_eq hW3' hV4 with ⟨y, hy, hy4⟩ | ⟨x, hx, hx3⟩
        · have hkc1 : gcMinK Lc2 V₁ p ≤ 1 := by
            have hms := maxSum_one_ge_of_mem hsc hy
            by_contra hgt; have := hspc.2.2 1 (by omega); clear * - this hms hy4 hp7_eq hV4; omega
          refine ⟨by clear * - hkb_le hkc1 hp7_eq hW3'; omega, fun heq => ?_⟩
          left; have hms := maxSum_ge_two_mul hb2 hspb.1
          clear * - hms heq hkb_le hkc1 hp7_eq hW3'; omega
        · have hkb2 : gcMinK Lb2 W₁ p ≤ 2 := by
            by_cases hlen : 2 ≤ Lb2.length
            · have hms := maxSum_ge_two_mul_add_one hsb hb2 ⟨x, hx, hx3⟩ (by decide) hlen
              by_contra hgt; have := hspb.2.2 2 (by omega); clear * - this hms hp7_eq hW3'; omega
            · exact le_trans hspb.1 (by omega)
          refine ⟨by clear * - hkb2 hkc_le hp7_eq hV4; omega, fun heq => ?_⟩
          right; have hms := maxSum_ge_2k_add_min_c3 hsc hc2 hspc.1
          clear * - hms hc2' heq hkb2 hkc_le hp7_eq hV4; omega
    · have hkb_s : gcMinK Lb2 W₁ p ≤ (p - (W₁ - 1) - 1) / 2 := by
        by_cases hlen : (p - (W₁ - 1) - 1) / 2 ≤ Lb2.length
        · apply gcMinK_le_of_c3_ge2 hsb hb2 hb_hi hlen; clear * - hb1' hb_odd hW3 hV3 h7 hp7; omega
        · exact le_trans hspb.1 (by omega)
      refine ⟨by clear * - hkb_s hkc_le hb_odd hc_even h7 hW3 hV3 hp7; omega, fun heq => ?_⟩
      have hex : ∃ y ∈ Lc2, 3 ≤ y := by
        have hne : Lc2.filter (3 ≤ ·) ≠ [] := by intro h; simp [h] at hc1'
        rcases List.exists_mem_of_ne_nil _ hne with ⟨y, hy⟩
        exact ⟨y, (List.mem_filter.mp hy).1, of_decide_eq_true (List.mem_filter.mp hy).2⟩
      right; have hms := maxSum_ge_two_mul_add_one hsc hc2 hex hkc_pos hspc.1
      clear * - hms heq hkb_s hkc_le hb_odd hc_even h7 hW3 hV3 hp7; omega
  · have hb_even : (p - (W₁ - 1)) % 2 = 0 := by omega
    have hc_odd : (p - (V₁ - 1)) % 2 = 1 := by clear * - hb_even h7 hW3 hV3 hp7; omega
    rcases hc3_cases with hb2' | hc2' | ⟨hb1', hc1'⟩
    · by_cases hge6 : 6 ≤ p - (W₁ - 1)
      · have hkb_s : gcMinK Lb2 W₁ p ≤ (p - (W₁ - 1) - 1) / 2 := by
          by_cases hlen : (p - (W₁ - 1) - 1) / 2 ≤ Lb2.length
          · apply gcMinK_le_of_c3_ge2 hsb hb2 hb_hi hlen; clear * - hb2' hb_even hW3 hV3 h7 hge6; omega
          · exact le_trans hspb.1 (by omega)
        refine ⟨by clear * - hkb_s hkc_le hb_even hc_odd h7 hW3 hV3 hp7; omega, fun heq => ?_⟩
        right; have hms := maxSum_ge_two_mul hc2 hspc.1
        clear * - hms heq hkb_s hkc_le hb_even hc_odd h7 hW3 hV3 hp7; omega
      · have hp7_eq : p = 7 := by clear * - hp7 hge6 hb_even h7 hW3 hV3; omega
        have hW4 : W₁ = 4 := by clear * - hp7_eq hb_even hW3 hV3 h7; omega
        have hV3' : V₁ = 3 := by clear * - hW4 h7; omega
        rcases hnot_f7_b hp7_eq hW4 hV3' with ⟨x, hx, hx4⟩ | ⟨y, hy, hy3⟩
        · have hkb1 : gcMinK Lb2 W₁ p ≤ 1 := by
            have hms := maxSum_one_ge_of_mem hsb hx
            by_contra hgt; have := hspb.2.2 1 (by omega); clear * - this hms hx4 hp7_eq hW4; omega
          refine ⟨by clear * - hkb1 hkc_le hp7_eq hV3'; omega, fun heq => ?_⟩
          right; have hms := maxSum_ge_two_mul hc2 hspc.1
          clear * - hms heq hkb1 hkc_le hp7_eq hV3'; omega
        · have hkc2 : gcMinK Lc2 V₁ p ≤ 2 := by
            by_cases hlen : 2 ≤ Lc2.length
            · have hms := maxSum_ge_two_mul_add_one hsc hc2 ⟨y, hy, hy3⟩ (by decide) hlen
              by_contra hgt; have := hspc.2.2 2 (by omega); clear * - this hms hp7_eq hV3'; omega
            · exact le_trans hspc.1 (by omega)
          refine ⟨by clear * - hkb_le hkc2 hp7_eq hW4; omega, fun heq => ?_⟩
          left; have hms := maxSum_ge_2k_add_min_c3 hsb hb2 hspb.1
          clear * - hms hb2' heq hkc2 hkb_le hp7_eq hW4; omega
    · have hkc_s : gcMinK Lc2 V₁ p ≤ (p - (V₁ - 1) - 1) / 2 := by
        by_cases hlen : (p - (V₁ - 1) - 1) / 2 ≤ Lc2.length
        · apply gcMinK_le_of_c3_ge2 hsc hc2 hc_hi hlen; clear * - hc2' hc_odd hW3 hV3 h7 hp7; omega
        · exact le_trans hspc.1 (by omega)
      refine ⟨by clear * - hkb_le hkc_s hb_even hc_odd h7 hW3 hV3 hp7; omega, fun heq => ?_⟩
      right; have hms := maxSum_ge_2k_add_min_c3 hsc hc2 hspc.1
      clear * - hms hc2' heq hkc_s hkb_le hb_even hc_odd hW3 hV3 h7 hp7; omega
    · have hkc_s : gcMinK Lc2 V₁ p ≤ (p - (V₁ - 1) - 1) / 2 := by
        by_cases hlen : (p - (V₁ - 1) - 1) / 2 ≤ Lc2.length
        · apply gcMinK_le_of_c3_ge2 hsc hc2 hc_hi hlen; clear * - hc1' hc_odd hW3 hV3 h7 hp7; omega
        · exact le_trans hspc.1 (by omega)
      refine ⟨by clear * - hkb_le hkc_s hb_even hc_odd h7 hW3 hV3 hp7; omega, fun heq => ?_⟩
      have hex : ∃ x ∈ Lb2, 3 ≤ x := by
        have hne : Lb2.filter (3 ≤ ·) ≠ [] := by intro h; simp [h] at hb1'
        rcases List.exists_mem_of_ne_nil _ hne with ⟨x, hx⟩
        exact ⟨x, (List.mem_filter.mp hx).1, of_decide_eq_true (List.mem_filter.mp hx).2⟩
      left; have hms := maxSum_ge_two_mul_add_one hsb hb2 hex hkb_pos hspb.1
      clear * - hms heq hkc_s hkb_le hb_even hc_odd h7 hW3 hV3 hp7; omega

private def Ortho2Pred (d : ℕ) (a b c : Multiset ℕ) : Prop :=
  let T : Multiset _ := {a, b, c}
  ∃ X Y Z : Multiset ℕ, {X, Y, Z} = T ∧ ∃ p ∈ X, 2 ≤ p ∧ ∃ W ∈ Y, 2 ≤ W ∧ ∃ s ≤ Y.count 1, ∃ h1 ≤ 1, ∃ c2 ≤ Z, 1 ≤ c2.card ∧ c2.card < Z.card ∧
   let f2 := Y.card - 1 - s + c2.card + 2 * (1 - h1); let sb := d - W - s;
   f2 < p ∧ sb + 1 ≤ c2.sum ∧ c2.sum + 1 ≤ sb + W ∧ f2 ≤ c2.sum ∧ c2.sum ≤ f2 + X.count 1 ∧
   (h1 = 0 ∨ s < Y.count 1 ∨ c2.sum = sb + 1 ∨ 1 ∈ c2) ∧ (h1 = 1 ∨ p = f2 + 1 ∨ c2.sum < f2 + X.count 1 ∨ 1 ∈ Z - c2)

private lemma triple_eq_acb {α : Type*} (a b c : α) : ({a, c, b} : Multiset α) = {a, b, c} := by
  simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]
  rw [Multiset.cons_swap c b]

/-- Helper: build `M₂ = ({1, 2}, {2, 1})` (`d₂ = 3, w₂ = 1, v₂ = 2`). -/
private lemma h4_gc_lo_p_78_gen
    {d p q sA d₂ W₁ W₂ V₁ V₂ w₂ v₂ rB rC : ℕ}
    {B₂' C₂' : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp7 : 7 ≤ p)
    (hd₂_lo : 3 ≤ d₂) (hd₂_hi : d₂ ≤ 3 + sA) (hd_eq : p + q + 3 + sA = d)
    (hB₂_s : w₂ + B₂'.sum = d₂) (hC₂_s : v₂ + C₂'.sum = d₂)
    (_hw₂1 : 1 ≤ w₂) (hw₂_lt : w₂ < W₂) (_hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < V₂)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁) (hWV8 : W₁ + V₁ ≤ 8)
    (_hW21 : W₂ ≤ W₁) (_hV21 : V₂ ≤ V₁) (_hr_le1 : rB + rC ≤ 1)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hb_ne : 1 ≤ Lb.length) (hc_ne : 1 ≤ Lc.length)
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (hbsum : Lb.sum + W₁ + W₂ + B₂'.sum + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + C₂'.sum + rC = d)
    (hE8 : W₁ + V₁ = 8 →
      (W₂ - w₂) + (V₂ - v₂) + 1 ≤
      2 * (sA - (d₂ - 3)) + 4 + (Lb.length - (Lb.filter (fun x => decide (2 ≤ x))).length) +
      (Lc.length - (Lc.filter (fun y => decide (2 ≤ y))).length) + (rB + rC))
    (hE7 : W₁ + V₁ = 7 →
      (W₂ - w₂) + (V₂ - v₂) + 3 ≤
      2 * (sA - (d₂ - 3)) + 5 + (Lb.length - (Lb.filter (fun x => decide (2 ≤ x))).length) +
      (Lc.length - (Lc.filter (fun y => decide (2 ≤ y))).length) + (rB + rC))
    (hnot_f7_b : p = 7 → W₁ = 4 → V₁ = 3 →
      (∃ x ∈ Lb.filter (fun x => decide (2 ≤ x)), 4 ≤ x) ∨
      (∃ y ∈ Lc.filter (fun y => decide (2 ≤ y)), 3 ≤ y))
    (hnot_f7_c : p = 7 → W₁ = 3 → V₁ = 4 →
      (∃ y ∈ Lc.filter (fun y => decide (2 ≤ y)), 4 ≤ y) ∨
      (∃ x ∈ Lb.filter (fun x => decide (2 ≤ x)), 3 ≤ x))
    (hV2_d2 : (Lc.filter (fun y => decide (2 ≤ y))).sum + (V₁ - 1) < p → V₂ - v₂ ≤ 2 ∧ W₂ - w₂ + 2 ≤ q)
    (hW2_d2 : (Lb.filter (fun x => decide (2 ≤ x))).sum + (W₁ - 1) < p → W₂ - w₂ ≤ 2 ∧ V₂ - v₂ + 2 ≤ q)
    (hpb_ok : p ≤ Lb.sum + (W₁ - 1)) (hpc_ok : p ≤ Lc.sum + (V₁ - 1)) :
    gcMinK Lb W₁ p + gcMinK Lc V₁ p ≤ p - 3 ∧
    (gcMinK Lb W₁ p + gcMinK Lc V₁ p = p - 3 →
      p < maxSum Lb (gcMinK Lb W₁ p) + (W₁ - 1) ∨
      p < maxSum Lc (gcMinK Lc V₁ p) + (V₁ - 1)) := by
  set Lb2 := Lb.filter (fun x => decide (2 ≤ x))
  set Lc2 := Lc.filter (fun y => decide (2 ≤ y))
  rcases list_sum_sub_len_filter_ge2 hsb hb1 with ⟨oB, hLb_len, hLb_sum, hLb2_2⟩
  rcases list_sum_sub_len_filter_ge2 hsc hc1 with ⟨oC, hLc_len, hLc_sum, hLc2_2⟩
  change Lb.length = oB + Lb2.length at hLb_len
  change Lb.sum = oB + Lb2.sum at hLb_sum
  change 2 * Lb2.length ≤ Lb2.sum at hLb2_2
  change Lc.length = oC + Lc2.length at hLc_len
  change Lc.sum = oC + Lc2.sum at hLc_sum
  change 2 * Lc2.length ≤ Lc2.sum at hLc2_2
  have hb2 : ∀ x ∈ Lb2, 2 ≤ x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hc2 : ∀ y ∈ Lc2, 2 ≤ y := fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2
  have hsb2 : Lb2.Pairwise (· ≤ ·) := hsb.filter _
  have hsc2 : Lc2.Pairwise (· ≤ ·) := hsc.filter _
  have hble2 : ∀ x ∈ Lb2, x ≤ W₁ := fun x hx => hble x (List.mem_filter.mp hx).1
  have hcle2 : ∀ y ∈ Lc2, y ≤ V₁ := fun y hy => hcle y (List.mem_filter.mp hy).1
  have hE2 : (Lb2.sum - 2 * Lb2.length) + (Lc2.sum - 2 * Lc2.length) +
      (W₁ + V₁) + ((W₂ - w₂) + (V₂ - v₂)) =
      2 * (sA - (d₂ - 3)) + 12 + oB + oC + (rB + rC) := by
    clear * - hq4 hp7 hd_eq hd₂_lo hd₂_hi hB₂_s hC₂_s hw₂_lt hv₂_lt hcard hbsum hcsum
      hLb_len hLc_len hLb_sum hLc_sum hLb2_2 hLc2_2; omega
  by_cases hB2 : p ≤ Lb2.sum + (W₁ - 1)
  · by_cases hC2 : p ≤ Lc2.sum + (V₁ - 1)
    · have heqB := gcMinK_eq_filter_ge2 hsb hb1 hB2
      have heqC := gcMinK_eq_filter_ge2 hsc hc1 hC2
      rw [heqB.2, heqC.2, heqB.1, heqC.1]
      by_cases h8 : W₁ + V₁ = 8
      · have hE1 : 1 ≤ (Lb2.sum - 2 * Lb2.length) + (Lc2.sum - 2 * Lc2.length) := by
          have h := hE8 h8
          change (W₂ - w₂) + (V₂ - v₂) + 1 ≤
            2 * (sA - (d₂ - 3)) + 4 + (Lb.length - Lb2.length) + (Lc.length - Lc2.length) + (rB + rC) at h
          clear * - h hE2 h8 hLb_len hLc_len; omega
        exact h4_lo_p_ge2_wv8 hp7 hW3 hV3 h8 hsb2 hsc2 hb2 hc2 hble2 hcle2 hB2 hC2 hE1
      · have h7 : W₁ + V₁ = 7 := by clear * - hWV7 hWV8 h8; omega
        have hE3 : 3 ≤ (Lb2.sum - 2 * Lb2.length) + (Lc2.sum - 2 * Lc2.length) := by
          have h := hE7 h7
          change (W₂ - w₂) + (V₂ - v₂) + 3 ≤
            2 * (sA - (d₂ - 3)) + 5 + (Lb.length - Lb2.length) + (Lc.length - Lc2.length) + (rB + rC) at h
          clear * - h hE2 h7 hLb_len hLc_len; omega
        exact h4_lo_p_ge2_wv7 hp7 hW3 hV3 h7 hsb2 hsc2 hb2 hc2 hble2 hcle2 hB2 hC2 hE3 hnot_f7_b hnot_f7_c
    · have hC2_lt : Lc2.sum + (V₁ - 1) < p := by clear * - hC2; omega
      have hV2_le : V₂ - v₂ ≤ 2 := (hV2_d2 hC2_lt).1
      have hW2_q : W₂ - w₂ + 2 ≤ q := (hV2_d2 hC2_lt).2
      have hkc_gt : gcMinK Lc V₁ p ≤ Lc2.length + (p - (Lc2.sum + (V₁ - 1))) :=
        gcMinK_le_of_gt_ge2 hsc hc1 (le_of_lt hC2_lt) hpc_ok
      have heqB := gcMinK_eq_filter_ge2 hsb hb1 hB2
      have hkb_le_len : gcMinK Lb W₁ p ≤ Lb2.length := by rw [heqB.1]; exact (gcMinK_spec hB2).1
      have hLb_eq : Lb2.length + oB + rB + 6 + (sA - (d₂ - 3)) = V₁ + (V₂ - v₂) + (Lc2.sum - Lc2.length) := by
        clear * - hq4 hp7 hLb_len hLc_len hLc_sum hcard hcsum hd_eq hd₂_lo hd₂_hi hC₂_s hv₂_lt hLc2_2; omega
      set M := (Lc2.sum - Lc2.length) + V₁ - 4 with hM_def
      have hle_M : Lb2.length ≤ M := by clear * - hLb_eq hV2_le hV3 hLc2_2 hM_def; omega
      have hM_ge : 4 ≤ (Lc2.sum - Lc2.length) + V₁ := by clear * - hLb_eq hLb_len hb_ne hV2_le hLc2_2; omega
      by_cases hlt_M : Lb2.length < M
      · exact ⟨by clear * - hkb_le_len hlt_M hkc_gt hC2 hLc2_2 hM_ge hV3 hp7 hM_def; omega,
          fun heq => by exfalso; clear * - hkb_le_len hlt_M hkc_gt hC2 heq hLc2_2 hM_ge hV3 hp7 hM_def; omega⟩
      · have hlen_eq : Lb2.length = M := by clear * - hle_M hlt_M; omega
        refine ⟨by clear * - hkb_le_len hlen_eq hkc_gt hC2 hLc2_2 hM_ge hV3 hp7 hM_def; omega, fun heq => ?_⟩
        left
        have hkb_eq : gcMinK Lb W₁ p = Lb2.length := by
          clear * - hkb_le_len hlen_eq hkc_gt hC2 heq hLc2_2 hM_ge hV3 hp7 hM_def; omega
        rw [heqB.2, ← heqB.1, hkb_eq]
        have hms : maxSum Lb2 Lb2.length = Lb2.sum := by unfold maxSum; simp
        rw [hms]
        have hoB0 : oB = 0 := by clear * - hLb_eq hlen_eq hV2_le hM_ge hM_def; omega
        have hrB0 : rB = 0 := by clear * - hLb_eq hlen_eq hV2_le hM_ge hM_def; omega
        have hrem0 : sA - (d₂ - 3) = 0 := by clear * - hLb_eq hlen_eq hV2_le hM_ge hM_def; omega
        clear * - hbsum hLb_sum hoB0 hrB0 hrem0 hd_eq hd₂_lo hd₂_hi hB₂_s hw₂_lt hW2_q hW3; omega
  · by_cases hC2 : p ≤ Lc2.sum + (V₁ - 1)
    · have hB2_lt : Lb2.sum + (W₁ - 1) < p := by clear * - hB2; omega
      have hW2_le : W₂ - w₂ ≤ 2 := (hW2_d2 hB2_lt).1
      have hV2_q : V₂ - v₂ + 2 ≤ q := (hW2_d2 hB2_lt).2
      have hkb_gt : gcMinK Lb W₁ p ≤ Lb2.length + (p - (Lb2.sum + (W₁ - 1))) :=
        gcMinK_le_of_gt_ge2 hsb hb1 (le_of_lt hB2_lt) hpb_ok
      have heqC := gcMinK_eq_filter_ge2 hsc hc1 hC2
      have hkc_le_len : gcMinK Lc V₁ p ≤ Lc2.length := by rw [heqC.1]; exact (gcMinK_spec hC2).1
      have hLc_eq : Lc2.length + oC + rC + 6 + (sA - (d₂ - 3)) = W₁ + (W₂ - w₂) + (Lb2.sum - Lb2.length) := by
        clear * - hq4 hp7 hLb_len hLc_len hLb_sum hcard hbsum hd_eq hd₂_lo hd₂_hi hB₂_s hw₂_lt hLb2_2; omega
      set M := (Lb2.sum - Lb2.length) + W₁ - 4 with hM_def
      have hle_M : Lc2.length ≤ M := by clear * - hLc_eq hW2_le hW3 hLb2_2 hM_def; omega
      have hM_ge : 4 ≤ (Lb2.sum - Lb2.length) + W₁ := by clear * - hLc_eq hLc_len hc_ne hW2_le hLb2_2; omega
      by_cases hlt_M : Lc2.length < M
      · exact ⟨by clear * - hkc_le_len hlt_M hkb_gt hB2 hLb2_2 hM_ge hW3 hp7 hM_def; omega,
          fun heq => by exfalso; clear * - hkc_le_len hlt_M hkb_gt hB2 heq hLb2_2 hM_ge hW3 hp7 hM_def; omega⟩
      · have hlen_eq : Lc2.length = M := by clear * - hle_M hlt_M; omega
        refine ⟨by clear * - hkc_le_len hlen_eq hkb_gt hB2 hLb2_2 hM_ge hW3 hp7 hM_def; omega, fun heq => ?_⟩
        right
        have hkc_eq : gcMinK Lc V₁ p = Lc2.length := by
          clear * - hkc_le_len hlen_eq hkb_gt hB2 heq hLb2_2 hM_ge hW3 hp7 hM_def; omega
        rw [heqC.2, ← heqC.1, hkc_eq]
        have hms : maxSum Lc2 Lc2.length = Lc2.sum := by unfold maxSum; simp
        rw [hms]
        have hoC0 : oC = 0 := by clear * - hLc_eq hlen_eq hW2_le hM_ge hM_def; omega
        have hrC0 : rC = 0 := by clear * - hLc_eq hlen_eq hW2_le hM_ge hM_def; omega
        have hrem0 : sA - (d₂ - 3) = 0 := by clear * - hLc_eq hlen_eq hW2_le hM_ge hM_def; omega
        clear * - hcsum hLc_sum hoC0 hrC0 hrem0 hd_eq hd₂_lo hd₂_hi hC₂_s hv₂_lt hV2_q hV3; omega
    · have hB2_lt : Lb2.sum + (W₁ - 1) < p := by clear * - hB2; omega
      have hC2_lt : Lc2.sum + (V₁ - 1) < p := by clear * - hC2; omega
      have hW2_le : W₂ - w₂ ≤ 2 := (hW2_d2 hB2_lt).1
      have hV2_le : V₂ - v₂ ≤ 2 := (hV2_d2 hC2_lt).1
      have hkb_gt : gcMinK Lb W₁ p ≤ Lb2.length + (p - (Lb2.sum + (W₁ - 1))) :=
        gcMinK_le_of_gt_ge2 hsb hb1 (le_of_lt hB2_lt) hpb_ok
      have hkc_gt : gcMinK Lc V₁ p ≤ Lc2.length + (p - (Lc2.sum + (V₁ - 1))) :=
        gcMinK_le_of_gt_ge2 hsc hc1 (le_of_lt hC2_lt) hpc_ok
      have hbal : W₁ + (W₂ - w₂) + V₁ + (V₂ - v₂) + (Lb2.sum - Lb2.length) + (Lc2.sum - Lc2.length) =
          p + q + 6 + 2 * (sA - (d₂ - 3)) := by
        clear * - hq4 hp7 hd_eq hd₂_lo hd₂_hi hB₂_s hC₂_s hw₂_lt hv₂_lt hcard hbsum hcsum hLb_len hLc_len hLb_sum hLc_sum hLb2_2 hLc2_2; omega
      have hlt : gcMinK Lb W₁ p + gcMinK Lc V₁ p < p - 3 := by
        clear * - hkb_gt hkc_gt hB2 hC2 hbal hW2_le hV2_le hWV8 hq4 hW3 hV3; omega
      exact ⟨le_of_lt hlt, fun heq => by exfalso; clear * - hlt heq; omega⟩

private lemma h4_gc_hi_p_78_gen
    {d p q sA d₂ W₁ W₂ V₁ V₂ w₂ v₂ rB rC : ℕ}
    {B₂' C₂' : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hp7 : 7 ≤ p)
    (hd₂_lo : 3 ≤ d₂) (hd₂_hi : d₂ ≤ 3 + sA) (hd_eq : p + q + 3 + sA = d)
    (hB₂_s : w₂ + B₂'.sum = d₂) (hC₂_s : v₂ + C₂'.sum = d₂)
    (_hw₂1 : 1 ≤ w₂) (hw₂_lt : w₂ < W₂) (_hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < V₂)
    (hwv₁' : 3 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hr_le1 : rB + rC ≤ 1)
    (hr_sl : rB + rC = 1 → 4 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hno_q4_bad : q = 4 → rB + rC = 1 →
      (W₂ - w₂ + rB ≤ 1 → 4 ≤ W₁) ∧ (V₂ - v₂ + rC ≤ 1 → 4 ≤ V₁))
    (hdhi_b : W₂ - w₂ + rB + 1 ≤ q) (hdhi_c : V₂ - v₂ + rC + 1 ≤ q)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (hbsum : Lb.sum + W₁ + W₂ + B₂'.sum + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + C₂'.sum + rC = d) :
    let d_hi := p + (sA - (d₂ - 3))
    d_hi ≤ Lb.sum + (W₁ - 1) ∧
    d_hi ≤ Lc.sum + (V₁ - 1) ∧
    p - 3 ≤ gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi ∧
    (gcMaxK Lb W₁ d_hi + gcMaxK Lc V₁ d_hi = p - 3 →
      minSum Lb (gcMaxK Lb W₁ d_hi) + 1 < d_hi ∨
      minSum Lc (gcMaxK Lc V₁ d_hi) + 1 < d_hi) := by
  intro d_hi
  have hdb : d_hi ≤ Lb.sum + (W₁ - 1) := by
    clear * - hd_eq hd₂_lo hd₂_hi hbsum hB₂_s hw₂_lt hdhi_b hW3; omega
  have hdc : d_hi ≤ Lc.sum + (V₁ - 1) := by
    clear * - hd_eq hd₂_lo hd₂_hi hcsum hC₂_s hv₂_lt hdhi_c hV3; omega
  refine ⟨hdb, hdc, ?_⟩
  set Lb2 := Lb.filter (fun x => decide (2 ≤ x))
  set Lc2 := Lc.filter (fun y => decide (2 ≤ y))
  have hb2 : ∀ x ∈ Lb2, 2 ≤ x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hc2 : ∀ y ∈ Lc2, 2 ≤ y := fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2
  have hsb2 : Lb2.Pairwise (· ≤ ·) := hsb.filter _
  have hsc2 : Lc2.Pairwise (· ≤ ·) := hsc.filter _
  have hd_lo : p ≤ d_hi := Nat.le_add_right _ _
  set tb := Lb.sum + W₁ - d_hi with htb_def
  set tc := Lc.sum + V₁ - d_hi with htc_def
  by_cases hmanyB : Lb2.sum + (W₁ - 1) < tb
  · have h1 := gcMaxK_of_many_ones hsb hb1 (by clear * - hd_lo hp7; omega) (by clear * - hW3; omega) hdb hmanyB
    exact ⟨by clear * - h1 hd_lo hp7; omega, fun heq => by exfalso; clear * - h1 heq hd_lo hp7; omega⟩
  · by_cases hmanyC : Lc2.sum + (V₁ - 1) < tc
    · have h1 := gcMaxK_of_many_ones hsc hc1 (by clear * - hd_lo hp7; omega) (by clear * - hV3; omega) hdc hmanyC
      exact ⟨by clear * - h1 hd_lo hp7; omega, fun heq => by exfalso; clear * - h1 heq hd_lo hp7; omega⟩
    · have htbp2 : tb ≤ Lb2.sum + (W₁ - 1) := by clear * - hmanyB; omega
      have htcp2 : tc ≤ Lc2.sum + (V₁ - 1) := by clear * - hmanyC; omega
      have heqB : gcMinK Lb W₁ tb = gcMinK Lb2 W₁ tb ∧
          maxSum Lb (gcMinK Lb W₁ tb) = maxSum Lb2 (gcMinK Lb2 W₁ tb) :=
        gcMinK_eq_filter_ge2 hsb hb1 htbp2
      have heqC : gcMinK Lc V₁ tc = gcMinK Lc2 V₁ tc ∧
          maxSum Lc (gcMinK Lc V₁ tc) = maxSum Lc2 (gcMinK Lc2 V₁ tc) :=
        gcMinK_eq_filter_ge2 hsc hc1 htcp2
      set M := q - 3 - (rB + rC) with hM_def
      have hM_eq : Lb.length + Lc.length - (p - 3) = M := by clear * - hcard hq4 hp7 hr_le1 hM_def; omega
      have htb_eq : tb = q - (W₂ - w₂) - rB := by
        clear * - htb_def hd_eq hd₂_lo hd₂_hi hB₂_s hw₂_lt hbsum hdb hW3; omega
      have htc_eq : tc = q - (V₂ - v₂) - rC := by
        clear * - htc_def hd_eq hd₂_lo hd₂_hi hC₂_s hv₂_lt hcsum hdc hV3; omega
      have hbd_b := h4_gcMinK_ge2_bound hsb2 hb2 hW3 htbp2
      have hbd_c := h4_gcMinK_ge2_bound hsc2 hc2 hV3 htcp2
      have hsp_b := gcMinK_spec htbp2
      have hsp_c := gcMinK_spec htcp2
      apply h4_hi_of_dual hW3 hV3 (by clear * - hd_lo hp7; omega) hdb hdc
        (by clear * - hcard hq4 hp7 hr_le1; omega)
      · change gcMinK Lb W₁ tb + gcMinK Lc V₁ tc ≤ Lb.length + Lc.length - (p - 3)
        rw [hM_eq, heqB.1, heqC.1]
        by_cases hb0 : gcMinK Lb2 W₁ tb = 0 <;> by_cases hc0 : gcMinK Lc2 V₁ tc = 0
        · clear * - hb0 hc0 hq4 hr_le1 hM_def; omega
        · have h2 := hbd_c.2.1 (Nat.pos_of_ne_zero hc0)
          by_cases hq4e : q = 4
          · by_cases hr1 : rB + rC = 1
            · exfalso
              have htc_ge : V₁ ≤ tc := by
                by_contra hlt; exact hc0 (gcMinK_eq_zero_of_le (by clear * - hlt hV3; omega))
              have hbad := (hno_q4_bad hq4e hr1).2
              clear * - htc_ge htc_eq hq4e hV3 hv₂_lt hbad; omega
            · clear * - hb0 h2 htc_eq hq4e hr1 hr_le1 hV3 hv₂_lt hM_def; omega
          · clear * - hb0 h2 htc_eq hq4 hq4e hr_le1 hV3 hv₂_lt hM_def; omega
        · have h1 := hbd_b.2.1 (Nat.pos_of_ne_zero hb0)
          by_cases hq4e : q = 4
          · by_cases hr1 : rB + rC = 1
            · exfalso
              have htb_ge : W₁ ≤ tb := by
                by_contra hlt; exact hb0 (gcMinK_eq_zero_of_le (by clear * - hlt hW3; omega))
              have hbad := (hno_q4_bad hq4e hr1).1
              clear * - htb_ge htb_eq hq4e hW3 hw₂_lt hbad; omega
            · clear * - hc0 h1 htb_eq hq4e hr1 hr_le1 hW3 hw₂_lt hM_def; omega
          · clear * - hc0 h1 htb_eq hq4 hq4e hr_le1 hW3 hw₂_lt hM_def; omega
        · have h1 := hbd_b.2.1 (Nat.pos_of_ne_zero hb0)
          have h2 := hbd_c.2.1 (Nat.pos_of_ne_zero hc0)
          by_cases hr1 : rB + rC = 1
          · have hsl := hr_sl hr1; clear * - h1 h2 htb_eq htc_eq hW3 hV3 hWV7 hsl hr1 hq4 hM_def; omega
          · clear * - h1 h2 htb_eq htc_eq hW3 hV3 hWV7 hwv₁' hr1 hr_le1 hq4 hM_def; omega
      · intro heq
        change gcMinK Lb W₁ tb + gcMinK Lc V₁ tc = Lb.length + Lc.length - (p - 3) at heq
        rw [hM_eq, heqB.1, heqC.1] at heq
        change tb < maxSum Lb (gcMinK Lb W₁ tb) + (W₁ - 1) ∨
          tc < maxSum Lc (gcMinK Lc V₁ tc) + (V₁ - 1)
        rw [heqB.2, heqC.2]
        by_cases hb0 : gcMinK Lb2 W₁ tb = 0
        · by_cases hc0 : gcMinK Lc2 V₁ tc = 0
          · have hq4e : q = 4 := by clear * - hb0 hc0 heq hq4 hr_le1 hM_def; omega
            have hr1 : rB + rC = 1 := by clear * - hb0 hc0 heq hq4 hr_le1 hM_def; omega
            have hsl := hr_sl hr1
            by_cases hlt : tb < W₁ - 1
            · left; rw [hb0, maxSum_zero, zero_add]; exact hlt
            · right; rw [hc0, maxSum_zero, zero_add]
              clear * - hlt htb_eq htc_eq hq4e hr1 hsl hW3 hV3 hWV7; omega
          · by_cases hlt : tb < W₁ - 1
            · left; rw [hb0, maxSum_zero, zero_add]; exact hlt
            · right
              have hms := maxSum_ge_two_mul hc2 hsp_c.1
              by_cases hr1 : rB + rC = 1
              · have hsl := hr_sl hr1
                clear * - hb0 heq hlt hms htb_eq htc_eq hW3 hV3 hWV7 hsl hr1 hq4 hM_def; omega
              · clear * - hb0 heq hlt hms htb_eq htc_eq hW3 hV3 hWV7 hwv₁' hr1 hr_le1 hq4 hM_def; omega
        · by_cases hc0 : gcMinK Lc2 V₁ tc = 0
          · by_cases hlt : tc < V₁ - 1
            · right; rw [hc0, maxSum_zero, zero_add]; exact hlt
            · left
              have hms := maxSum_ge_two_mul hb2 hsp_b.1
              by_cases hr1 : rB + rC = 1
              · have hsl := hr_sl hr1
                clear * - hc0 heq hlt hms htb_eq htc_eq hW3 hV3 hWV7 hsl hr1 hq4 hM_def; omega
              · clear * - hc0 heq hlt hms htb_eq htc_eq hW3 hV3 hWV7 hwv₁' hr1 hr_le1 hq4 hM_def; omega
          · have hmsb := maxSum_ge_two_mul hb2 hsp_b.1
            have hmsc := maxSum_ge_two_mul hc2 hsp_c.1
            by_contra hno
            have h1 : maxSum Lb2 (gcMinK Lb2 W₁ tb) + (W₁ - 1) = tb := by
              have := hsp_b.2.1; by_contra hne; exact hno (Or.inl (by clear * - this hne; omega))
            have h2 : maxSum Lc2 (gcMinK Lc2 V₁ tc) + (V₁ - 1) = tc := by
              have := hsp_c.2.1; by_contra hne; exact hno (Or.inr (by clear * - this hne; omega))
            by_cases hr1 : rB + rC = 1
            · have hsl := hr_sl hr1
              clear * - hmsb hmsc h1 h2 heq htb_eq htc_eq hWV7 hsl hr1 hW3 hV3 hq4 hM_def; omega
            · clear * - hmsb hmsc h1 h2 heq htb_eq htc_eq hWV7 hwv₁' hr1 hr_le1 hW3 hV3 hq4 hM_def; omega

private lemma h4_gc_super_f3_78_gen
    {d p q sA d₂ W₁ W₂ V₁ V₂ w₂ v₂ rB rC : ℕ}
    {B₂' C₂' : Multiset ℕ} {Lb Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p)
    (hd₂_lo : 3 ≤ d₂) (hd₂_hi : d₂ ≤ 3 + sA) (hd_eq : p + q + 3 + sA = d)
    (hB₂_s : w₂ + B₂'.sum = d₂) (hC₂_s : v₂ + C₂'.sum = d₂) (hcard₂ : B₂'.card + C₂'.card = 2)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂)
    (hw₂1 : 1 ≤ w₂) (hw₂_lt : w₂ < W₂) (hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < V₂)
    (hwv₁' : 3 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁) (hWV8 : W₁ + V₁ ≤ 8)
    (hW21 : W₂ ≤ W₁) (hV21 : V₂ ≤ V₁) (hr_le1 : rB + rC ≤ 1)
    (hr_sl : rB + rC = 1 → 4 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hno_q4_bad : q = 4 → rB + rC = 1 →
      (W₂ - w₂ + rB ≤ 1 → 4 ≤ W₁) ∧ (V₂ - v₂ + rC ≤ 1 → 4 ≤ V₁))
    (hdhi_b : W₂ - w₂ + rB + 1 ≤ q) (hdhi_c : V₂ - v₂ + rC + 1 ≤ q)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hgb : maxGapOk (W₁ - 2) Lb) (hgc : maxGapOk (V₁ - 2) Lc)
    (hnot_all_b : ∃ x ∈ Lb, x < W₁) (hnot_all_c : ∃ y ∈ Lc, y < V₁)
    (hsp2 : (∃ x ∈ Lb, x + 2 ≤ W₁) ∨ (∃ y ∈ Lc, y + 2 ≤ V₁))
    (hb_ne : 1 ≤ Lb.length) (hc_ne : 1 ≤ Lc.length)
    (hcard : Lb.length + Lc.length + rB + rC = p + q - 6)
    (hbsum : Lb.sum + W₁ + W₂ + B₂'.sum + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + C₂'.sum + rC = d)
    (hm1_ok : 1 ≤ rB + rC ∨ (W₂ - w₂ = 1 ∧ V₂ - v₂ = 2) ∨ (V₂ - v₂ = 1 ∧ W₂ - w₂ = 2))
    (hE8 : W₁ + V₁ = 8 →
      (W₂ - w₂) + (V₂ - v₂) + 1 ≤
      2 * (sA - (d₂ - 3)) + 4 + (Lb.length - (Lb.filter (fun x => decide (2 ≤ x))).length) +
      (Lc.length - (Lc.filter (fun y => decide (2 ≤ y))).length) + (rB + rC))
    (hE7 : W₁ + V₁ = 7 →
      (W₂ - w₂) + (V₂ - v₂) + 3 ≤
      2 * (sA - (d₂ - 3)) + 5 + (Lb.length - (Lb.filter (fun x => decide (2 ≤ x))).length) +
      (Lc.length - (Lc.filter (fun y => decide (2 ≤ y))).length) + (rB + rC))
    (hnot_f7_b : p = 7 → W₁ = 4 → V₁ = 3 →
      (∃ x ∈ Lb.filter (fun x => decide (2 ≤ x)), 4 ≤ x) ∨
      (∃ y ∈ Lc.filter (fun y => decide (2 ≤ y)), 3 ≤ y))
    (hnot_f7_c : p = 7 → W₁ = 3 → V₁ = 4 →
      (∃ y ∈ Lc.filter (fun y => decide (2 ≤ y)), 4 ≤ y) ∨
      (∃ x ∈ Lb.filter (fun x => decide (2 ≤ x)), 3 ≤ x))
    (hV2_d2 : (Lc.filter (fun y => decide (2 ≤ y))).sum + (V₁ - 1) < p → V₂ - v₂ ≤ 2 ∧ W₂ - w₂ + 2 ≤ q)
    (hW2_d2 : (Lb.filter (fun x => decide (2 ≤ x))).sum + (W₁ - 1) < p → W₂ - w₂ ≤ 2 ∧ V₂ - v₂ + 2 ≤ q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + B₂' + Multiset.replicate rB 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ ((Lc : Multiset ℕ) + C₂' + Multiset.replicate rC 1) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hhi := h4_gc_hi_p_78_gen hq4 hp7 hd₂_lo hd₂_hi hd_eq hB₂_s hC₂_s hw₂1 hw₂_lt hv₂1 hv₂_lt hwv₁'
    hW3 hV3 hWV7 hr_le1 hr_sl hno_q4_bad hdhi_b hdhi_c hsb hsc hb1 hc1 hcard hbsum hcsum
  have hpb_ok : p ≤ Lb.sum + (W₁ - 1) := le_trans (Nat.le_add_right _ _) hhi.1
  have hpc_ok : p ≤ Lc.sum + (V₁ - 1) := le_trans (Nat.le_add_right _ _) hhi.2.1
  have hlo := h4_gc_lo_p_78_gen hq4 hqp hp7 hd₂_lo hd₂_hi hd_eq hB₂_s hC₂_s hw₂1 hw₂_lt hv₂1 hv₂_lt
    hW3 hV3 hWV7 hWV8 hW21 hV21 hr_le1 hsb hsc hb1 hc1 hble hcle
    hb_ne hc_ne hcard hbsum hcsum hE8 hE7 hnot_f7_b hnot_f7_c hV2_d2 hW2_d2 hpb_ok hpc_ok
  exact h4_gc_master_f3 (f₀ := p) (f₁ := q) (d_hi := p + (sA - (d₂ - 3)))
    (by omega) (by omega) hd₂_lo hd₂_hi hd_eq hB₂_s hC₂_s hcard₂ ht₂
    hw₂_lt hv₂_lt hwv₁' hW3 hV3 hWV7 hsb hsc hb1 hc1 hble hcle hgb hgc hnot_all_b hnot_all_c hsp2
    hcard hbsum hcsum hm1_ok (Nat.le_add_right _ _) le_rfl hhi.1 hhi.2.1 hlo.1 hhi.2.2.1
    (fun heq => (hlo.2 heq).elim Or.inl (fun h => Or.inr (Or.inl h)))
    (fun heq => (hhi.2.2.2 heq).elim Or.inl (fun h => Or.inr (Or.inl h)))

private lemma maxGapOk_of_le {G : ℕ} {L : List ℕ} (_hG : 1 ≤ G)
    (_hsort : L.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ L, 1 ≤ x) (hle : ∀ x ∈ L, x ≤ G + 1) :
    maxGapOk G L := by
  have h := maxGapOk_of_pos_le hpos (M := G + 1) hle
  simpa using h

private lemma ortho2_swap_bc {d : ℕ} {a b c : Multiset ℕ} (h : Ortho2Pred d a c b) : Ortho2Pred d a b c := by
  rcases h with ⟨X, Y, Z, heq, rest⟩
  exact ⟨X, Y, Z, heq.trans (triple_eq_acb a b c), rest⟩

private lemma h4_edgeAt_x1 {w₂ x : ℕ} (hw₂ : 1 ≤ w₂) (hx : 2 ≤ x) :
    HasMultiTreeEdgeAt (w₂ + x) (w₂ ::ₘ ({x} : Multiset ℕ)) ((w₂ + x - 1) ::ₘ ({1} : Multiset ℕ)) w₂ (w₂ + x - 1) :=
  universal_multiTree_edgeAt (w₂ + x) (by simp) hw₂ (by omega) (by omega)
    (fun t ht => by simp at ht; omega) (fun t ht => by simp at ht; omega)
    (by simp) (by simp; omega) (by simp; omega) (Or.inr (by simp))

private lemma sorted_erase_props {L : List ℕ} {x : ℕ} (hsort : L.Pairwise (· ≤ ·)) (hx : x ∈ L) :
    let L' := L.erase x
    L'.Pairwise (· ≤ ·) ∧
    (L : Multiset ℕ) = x ::ₘ (L' : Multiset ℕ) ∧
    L'.length + 1 = L.length ∧
    L'.sum + x = L.sum ∧
    (∀ z ∈ L', z ∈ L) := by
  intro L'
  have hsub : L'.Sublist L := List.erase_sublist
  have hpw : L'.Pairwise (· ≤ ·) := hsort.sublist hsub
  have hperm : L.Perm (x :: L') := List.perm_cons_erase hx
  have hcoe : (L : Multiset ℕ) = x ::ₘ (L' : Multiset ℕ) := Multiset.coe_eq_coe.mpr hperm
  have hlen : L'.length + 1 = L.length := by have := hperm.length_eq; simp at this; omega
  have hsum : L'.sum + x = L.sum := by have := hperm.sum_eq; simp at this; omega
  exact ⟨hpw, hcoe, hlen, hsum, fun z hz => hsub.subset hz⟩

private lemma h4_list_eq_replicate_of_all_eq {L : List ℕ} {v : ℕ} (h : ∀ x ∈ L, x = v) :
    L = List.replicate L.length v := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha := h a List.mem_cons_self
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [ha, List.length_cons, List.replicate_succ, ← htl]

/-- Post-`M₂` `const+1` glue (`h4_chain2hub_post_const1_f3`) for ANY 2-leaf `ht₂` with `B_rem = (W₁^{mB}, 1^{oB})`. -/
private lemma h4_chain2hub_post_const1_f3
    {d f₀ f₁ sA d₂ W₁ W₂ V₁ V₂ w₂ v₂ rB rC mB oB d₀ kb a₀ b₀ w₀ v_lo v_hi : ℕ}
    {B₂' C₂' : Multiset ℕ} {Lc : List ℕ}
    (hf₀4 : 4 ≤ f₀) (hf₁3 : 3 ≤ f₁)
    (hd₂_lo : 3 ≤ d₂) (hd₂_hi : d₂ ≤ 3 + sA) (hd_eq : f₀ + f₁ + 3 + sA = d)
    (hB₂_s : w₂ + B₂'.sum = d₂) (hC₂_s : v₂ + C₂'.sum = d₂) (hcard₂ : B₂'.card + C₂'.card = 2)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂)
    (hw₂_lt : w₂ < W₂) (hv₂_lt : v₂ < V₂) (hwv₁' : 3 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁)
    (hsc : Lc.Pairwise (· ≤ ·)) (hc1 : ∀ y ∈ Lc, 1 ≤ y) (hgc : maxGapOk (V₁ - 2) Lc)
    (hcard : mB + oB + Lc.length + rB + rC = f₀ + f₁ - 6)
    (hbsum : mB * W₁ + oB + W₁ + W₂ + B₂'.sum + rB = d)
    (hcsum : Lc.sum + V₁ + V₂ + C₂'.sum + rC = d)
    (hm1_ok : 1 ≤ rB + rC ∨ (W₂ - w₂ = 1 ∧ V₂ - v₂ = 2) ∨ (V₂ - v₂ = 1 ∧ W₂ - w₂ = 2))
    (hd₀_lo : f₀ ≤ d₀) (hd₀_hi : d₀ ≤ f₀ + (sA - (d₂ - 3)))
    (hkb_le : kb ≤ f₀ - 3) (hkc_le : f₀ - 3 - kb ≤ Lc.length)
    (ha₀_le : a₀ ≤ mB) (hb₀_le : b₀ ≤ oB) (hab : a₀ + b₀ = kb)
    (hw₀1 : 1 ≤ w₀) (hw₀_lt : w₀ < W₁) (hd₀_B : a₀ * W₁ + b₀ + w₀ = d₀)
    (hv_lo_ge : max 1 (3 - w₀) ≤ v_lo) (hv_le : v_lo ≤ v_hi)
    (hv_hi_le : v_hi ≤ min (V₁ - 1) (V₁ + (W₁ - w₀) - 3))
    (hgap_c : V₁ - 2 ≤ v_hi - v_lo + 1)
    (hmin_le : minSum Lc (f₀ - 3 - kb) + v_lo ≤ d₀)
    (hmax_ge : d₀ ≤ maxSum Lc (f₀ - 3 - kb) + v_hi) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ (Multiset.replicate mB W₁ + Multiset.replicate oB 1 + B₂' + Multiset.replicate rB 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ ((Lc : Multiset ℕ) + C₂' + Multiset.replicate rC 1) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set kc := f₀ - 3 - kb
  have hAB : d₀ - v_hi ≤ d₀ - v_lo := Nat.sub_le_sub_left hv_le d₀
  have hmin_ivt : minSum Lc kc ≤ d₀ - v_lo := by clear * - hmin_le; omega
  have hmax_ivt : d₀ - v_hi ≤ maxSum Lc kc := by clear * - hmax_ge; omega
  have hstep_c : d₀ - v_hi ≤ minSum Lc kc ∨ maxSum Lc kc ≤ d₀ - v_lo ∨
      V₁ - 2 ≤ (d₀ - v_lo) - (d₀ - v_hi) + 1 := by
    by_cases hsm : d₀ ≤ v_hi
    · left; rw [show d₀ - v_hi = 0 by clear * - hsm; omega]; exact Nat.zero_le _
    · right; right; clear * - hsm hv_le hgap_c; omega
  rcases discrete_ivt_sorted hsc hgc hkc_le hAB hmin_ivt hmax_ivt hstep_c with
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
  set d₁ := d - d₀ - d₂
  have hd_sum : d₀ + d₁ + d₂ = d := by clear * - hd_eq hd₂_lo hd₂_hi hd₀_hi; omega
  set B₀' := Multiset.replicate a₀ W₁ + Multiset.replicate b₀ 1
  set B₁' := Multiset.replicate (mB - a₀) W₁ + Multiset.replicate (oB - b₀ + rB) 1
  set C₁' := c1 + Multiset.replicate rC 1
  have hB₀'_pos : ∀ x ∈ B₀', 1 ≤ x := fun x hx => by
    rcases Multiset.mem_add.mp hx with h | h
    · rw [Multiset.eq_of_mem_replicate h]; clear * - hW3; omega
    · rw [Multiset.eq_of_mem_replicate h]
  have hB₁'_pos : ∀ x ∈ B₁', 0 < x := fun x hx => by
    rcases Multiset.mem_add.mp hx with h | h
    · rw [Multiset.eq_of_mem_replicate h]; clear * - hW3; omega
    · rw [Multiset.eq_of_mem_replicate h]; decide
  have hc0_pos : ∀ y ∈ c0, 1 ≤ y := fun y hy =>
    hc1 y (Multiset.mem_coe.mp (by rw [hLc_sp]; exact Multiset.mem_add.mpr (Or.inl hy)))
  have hc1_pos : ∀ y ∈ c1, 0 < y := fun y hy =>
    hc1 y (Multiset.mem_coe.mp (by rw [hLc_sp]; exact Multiset.mem_add.mpr (Or.inr hy)))
  have hC₁'_pos : ∀ y ∈ C₁', 0 < y := fun y hy => by
    rcases Multiset.mem_add.mp hy with h | h
    · exact hc1_pos y h
    · rw [Multiset.eq_of_mem_replicate h]; exact Nat.one_pos
  have hLc_sum : c0.sum + c1.sum = Lc.sum := by
    have := congrArg Multiset.sum hLc_sp; simpa [Multiset.sum_add] using this.symm
  have hLc_card : c0.card + c1.card = Lc.length := by
    have := congrArg Multiset.card hLc_sp; simpa [Multiset.card_add] using this.symm
  have ht₀ : HasR1Edge d₀ f₀ (w₀ ::ₘ B₀') (v₀ ::ₘ c0) w₀ v₀ :=
    hasR1Edge_universal (h := 1) le_rfl (by clear * - hf₀4; omega) hd₀_lo hw₀1 hv₀1 hwv₀
      hB₀'_pos hc0_pos
      (by simp only [B₀', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - hd₀_B; omega)
      hc0_sum
      (by simp only [B₀', Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]
          clear * - hab hc0_card hkb_le hf₀4; omega)
  have hcard₁ : B₁'.card + C₁'.card + 3 = f₁ := by
    simp only [B₁', C₁', Multiset.card_add, Multiset.card_replicate]
    clear * - hcard ha₀_le hb₀_le hab hLc_card hc0_card hkb_le hf₀4 hf₁3; omega
  have hm1_ok' : (1 ∈ B₁' ∨ 1 ∈ C₁') ∨ (W₂ - w₂ = 1 ∧ V₂ - v₂ = 2) ∨ (V₂ - v₂ = 1 ∧ W₂ - w₂ = 2) := by
    rcases hm1_ok with hr | h | h
    · left
      by_cases hrB : 1 ≤ rB
      · left; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hrB; omega, rfl⟩))
      · right; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hr hrB; omega, rfl⟩))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have ht₁ : HasMultiTreeTwoEdges d₁ ((W₁ - w₀) ::ₘ (W₂ - w₂) ::ₘ B₁')
      ((V₁ - v₀) ::ₘ (V₂ - v₂) ::ₘ C₁') (W₁ - w₀) (V₁ - v₀) (W₂ - w₂) (V₂ - v₂) :=
    h4_build_M1_twoEdges (by clear * - hw₀_lt; omega) (by clear * - hv₀_lt; omega)
      (by clear * - hw₂_lt; omega) (by clear * - hv₂_lt; omega) hwv₁ hwv₁'
      hB₁'_pos hC₁'_pos
      (by simp only [B₁', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          have hmul : a₀ * W₁ + (mB - a₀) * W₁ = mB * W₁ := by
            rw [← add_mul, show a₀ + (mB - a₀) = mB by clear * - ha₀_le; omega]
          clear * - hmul hbsum hd_sum hd₀_B hb₀_le hw₀_lt hw₂_lt hB₂_s; omega)
      (by simp only [C₁', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          clear * - hLc_sum hcsum hd_sum hc0_sum hC₂_s hv₀_lt hv₂_lt; omega)
      (by clear * - hcard₁ hd_eq hd₂_lo hd₂_hi hd₀_hi hd_sum; omega) hm1_ok'
  have hgl := chain2hub_glue (f₀ := f₀) (f₁ := f₁) (f₂ := 3) (s := sA)
      hcard₁ (by clear * - hcard₂; omega)
      (by clear * - hd_eq hd_sum hd₀_lo hd₂_lo hd₀_hi hd₂_hi; omega) ht₀ ht₁ ht₂
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, show w₀ + (W₁ - w₀) = W₁ by clear * - hw₀_lt; omega,
      show (W₂ - w₂) + w₂ = W₂ by clear * - hw₂_lt; omega]
    congr 1; congr 1
    simp only [B₀', B₁']
    have h1 : Multiset.replicate a₀ W₁ + Multiset.replicate (mB - a₀) W₁ = Multiset.replicate mB W₁ := by
      rw [← Multiset.replicate_add, show a₀ + (mB - a₀) = mB by clear * - ha₀_le; omega]
    have h2 : Multiset.replicate b₀ 1 + Multiset.replicate (oB - b₀ + rB) 1 =
        Multiset.replicate oB 1 + Multiset.replicate rB 1 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add, show b₀ + (oB - b₀ + rB) = oB + rB by clear * - hb₀_le; omega]
    calc (Multiset.replicate a₀ W₁ + Multiset.replicate b₀ 1) +
            (Multiset.replicate (mB - a₀) W₁ + Multiset.replicate (oB - b₀ + rB) 1) + B₂'
        = (Multiset.replicate a₀ W₁ + Multiset.replicate (mB - a₀) W₁) +
            (Multiset.replicate b₀ 1 + Multiset.replicate (oB - b₀ + rB) 1) + B₂' := by abel
      _ = Multiset.replicate mB W₁ + Multiset.replicate oB 1 + B₂' + Multiset.replicate rB 1 := by
            rw [h1, h2]; abel
  · rw [hfz, show v₀ + (V₁ - v₀) = V₁ by clear * - hv₀_lt; omega,
      show (V₂ - v₂) + v₂ = V₂ by clear * - hv₂_lt; omega]
    congr 1; congr 1
    simp only [C₁']
    calc c0 + (c1 + Multiset.replicate rC 1) + C₂'
        = (c0 + c1) + C₂' + Multiset.replicate rC 1 := by abel
      _ = (Lc : Multiset ℕ) + C₂' + Multiset.replicate rC 1 := by rw [← hLc_sp]

private lemma h4_list_sum_le_mul (L : List ℕ) {U : ℕ} (hU : ∀ x ∈ L, x ≤ U) :
    L.sum ≤ U * L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons]
    have ha := hU a (List.mem_cons_self ..)
    have ht := ih (fun x hx => hU x (List.mem_cons_of_mem _ hx))
    have : U * (t.length + 1) = U * t.length + U := by ring
    omega

private lemma h4_list_sum_ge_mul (L : List ℕ) {M : ℕ} (hM : ∀ x ∈ L, M ≤ x) :
    M * L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons]
    have ha := hM a (List.mem_cons_self ..)
    have ht := ih (fun x hx => hM x (List.mem_cons_of_mem _ hx))
    have : M * (t.length + 1) = M * t.length + M := by ring
    omega

private lemma h4_M1_f3 {d f₀ f₂ sA W₁ W₂ V₁ V₂ lo₀ hi₀ lo₂ hi₂ : ℕ} {B₀ B₂ C₀ C₂ : Multiset ℕ}
    (hf₀ : 4 ≤ f₀) (hf₂ : 4 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hB₀p : ∀ x ∈ B₀, 1 ≤ x) (hB₂p : ∀ x ∈ B₂, 1 ≤ x)
    (hC₀p : ∀ y ∈ C₀, 1 ≤ y) (hC₂p : ∀ y ∈ C₂, 1 ≤ y)
    (h1BC : 1 ∈ B₂ ∨ 1 ∈ C₂)
    (hc0 : B₀.card + C₀.card + 3 = f₀) (hc2 : B₂.card + C₂.card + 1 = f₂)
    (hB_sum : W₁ + W₂ + B₀.sum + B₂.sum = d) (hC_sum : V₁ + V₂ + C₀.sum + C₂.sum = d)
    (hne : W₁ + B₀.sum ≠ V₁ + C₀.sum)
    (hlo0 : lo₀ = max (max f₀ (max (B₀.sum + 1) (C₀.sum + 1))) ((B₀.sum + C₀.sum + 4) / 2))
    (hhi0 : hi₀ = min (min (B₀.sum + W₁ - 1) (C₀.sum + V₁ - 1)) ((B₀.sum + C₀.sum + W₁ + V₁ - 3) / 2))
    (hlo2 : lo₂ = max (max f₂ (max (B₂.sum + 1) (C₂.sum + 1))) ((B₂.sum + C₂.sum + 4) / 2))
    (hhi2 : hi₂ = min (min (B₂.sum + W₂ - 1) (C₂.sum + V₂ - 1)) ((B₂.sum + C₂.sum + W₂ + V₂ - 3) / 2))
    (h0_ok : lo₀ ≤ hi₀) (h2_ok : lo₂ ≤ hi₂) (hsum_ok : lo₀ + lo₂ + 3 ≤ d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ 3 ::ₘ f₂ ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ (B₀ + B₂) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (C₀ + C₂) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set d₀ := lo₀
  set d₂ := lo₂
  set d₁ := d - d₀ - d₂
  have h0_f : f₀ ≤ d₀ := hlo0 ▸ le_trans (le_max_left _ _) (le_max_left _ _)
  have h0_b : B₀.sum + 1 ≤ d₀ := hlo0 ▸ le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have h0_c : C₀.sum + 1 ≤ d₀ := hlo0 ▸ le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have h0_s : (B₀.sum + C₀.sum + 4) / 2 ≤ d₀ := hlo0 ▸ le_max_right _ _
  have h0_wb : d₀ ≤ B₀.sum + W₁ - 1 := le_trans h0_ok (hhi0 ▸ le_trans (min_le_left _ _) (min_le_left _ _))
  have h0_vc : d₀ ≤ C₀.sum + V₁ - 1 := le_trans h0_ok (hhi0 ▸ le_trans (min_le_left _ _) (min_le_right _ _))
  have h0_wv : d₀ ≤ (B₀.sum + C₀.sum + W₁ + V₁ - 3) / 2 := le_trans h0_ok (hhi0 ▸ min_le_right _ _)
  have h2_f : f₂ ≤ d₂ := hlo2 ▸ le_trans (le_max_left _ _) (le_max_left _ _)
  have h2_b : B₂.sum + 1 ≤ d₂ := hlo2 ▸ le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have h2_c : C₂.sum + 1 ≤ d₂ := hlo2 ▸ le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have h2_s : (B₂.sum + C₂.sum + 4) / 2 ≤ d₂ := hlo2 ▸ le_max_right _ _
  have h2_wb : d₂ ≤ B₂.sum + W₂ - 1 := le_trans h2_ok (hhi2 ▸ le_trans (min_le_left _ _) (min_le_left _ _))
  have h2_vc : d₂ ≤ C₂.sum + V₂ - 1 := le_trans h2_ok (hhi2 ▸ le_trans (min_le_left _ _) (min_le_right _ _))
  have h2_wv : d₂ ≤ (B₂.sum + C₂.sum + W₂ + V₂ - 3) / 2 := le_trans h2_ok (hhi2 ▸ min_le_right _ _)
  clear hlo0 hhi0 hlo2 hhi2 h0_ok h2_ok
  have hd_sum : d₀ + d₁ + d₂ = d := by omega
  have ht₀ : HasR1Edge d₀ f₀ ((d₀ - B₀.sum) ::ₘ B₀) ((d₀ - C₀.sum) ::ₘ C₀) (d₀ - B₀.sum) (d₀ - C₀.sum) :=
    hasR1Edge_universal (h := 1) le_rfl (by omega) h0_f (by omega) (by omega) (by omega) hB₀p hC₀p
      (by omega) (by omega) (by simp only [Multiset.card_cons]; omega)
  have ht₁ : HasMultiTreeTwoEdges d₁ ((W₁ - (d₀ - B₀.sum)) ::ₘ (W₂ - (d₂ - B₂.sum)) ::ₘ 0)
      ((V₁ - (d₀ - C₀.sum)) ::ₘ (V₂ - (d₂ - C₂.sum)) ::ₘ 0)
      (W₁ - (d₀ - B₀.sum)) (V₁ - (d₀ - C₀.sum)) (W₂ - (d₂ - B₂.sum)) (V₂ - (d₂ - C₂.sum)) :=
    twoEdges_f3 d₁ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have ht₂ : HasMultiTreeEdgeAt d₂ ((d₂ - B₂.sum) ::ₘ B₂) ((d₂ - C₂.sum) ::ₘ C₂) (d₂ - B₂.sum) (d₂ - C₂.sum) :=
    universal_multiTree_edgeAt d₂ (by omega) (by omega) (by omega) (by omega) hB₂p hC₂p (by omega)
      (by omega) (by omega) h1BC
  have hgl := chain2hub_glue (f₀ := f₀) (f₁ := 3) (f₂ := f₂) (s := sA)
    (by simp) hc2 (by omega) ht₀ ht₁ ht₂
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, add_zero, show d₀ - B₀.sum + (W₁ - (d₀ - B₀.sum)) = W₁ by omega,
      show W₂ - (d₂ - B₂.sum) + (d₂ - B₂.sum) = W₂ by omega]
  · rw [hfz, add_zero, show d₀ - C₀.sum + (V₁ - (d₀ - C₀.sum)) = V₁ by omega,
      show V₂ - (d₂ - C₂.sum) + (d₂ - C₂.sum) = V₂ by omega]

private lemma h4_o2_abc_s0_h1 {d p W : ℕ} {a b c c2 : Multiset ℕ}
    (hp_mem : p ∈ a) (hp2 : 2 ≤ p) (hW_mem : W ∈ b) (hW2 : 2 ≤ W)
    (hc2_le : c2 ≤ c) (hc2_pos : 1 ≤ c2.card) (hc2_lt : c2.card < c.card)
    (hf2_lt : b.card - 1 + c2.card < p)
    (hsum_eq : c2.sum = d - W + 1)
    (hW_le : W ≤ d)
    (hf2_le : b.card - 1 + c2.card ≤ c2.sum)
    (hsum_hi : c2.sum ≤ b.card - 1 + c2.card + a.count 1) :
    Ortho2Pred d a b c :=
  ⟨a, b, c, rfl, p, hp_mem, hp2, W, hW_mem, hW2, 0, Nat.zero_le _, 1, le_rfl,
   c2, hc2_le, hc2_pos, hc2_lt,
   by simpa using hf2_lt, by omega, by omega, by simpa using hf2_le, by simpa using hsum_hi,
   Or.inr (Or.inr (Or.inl (by omega))), Or.inl rfl⟩

private lemma h4_S1 {d f₁ f₂ sA W₁ V₁ d₁ d₂ d₃ : ℕ} {B₁ B₂ B₃ C₁ C₂ C₃ : Multiset ℕ}
    (hf₁ : 4 ≤ f₁) (hf₂ : 4 ≤ f₂) (hd_eq : f₁ + f₂ + 3 + sA = d)
    (hB₁p : ∀ x ∈ B₁, 1 ≤ x) (hB₂p : ∀ x ∈ B₂, 1 ≤ x)
    (hC₁p : ∀ y ∈ C₁, 1 ≤ y) (hC₂p : ∀ y ∈ C₂, 1 ≤ y) (h1C : 1 ∈ C₂)
    (hc1 : B₁.card + C₁.card + 3 = f₁) (hc2 : B₂.card + C₂.card + 1 = f₂) (hc3 : B₃.card + C₃.card = 2)
    (hB_sum : W₁ + B₁.sum + B₂.sum + B₃.sum = d) (hC_sum : V₁ + C₁.sum + C₂.sum + C₃.sum = d)
    (hd₁_lo : f₁ ≤ d₁) (hd₁_b : B₁.sum + 1 ≤ d₁) (hd₁_c : C₁.sum + 1 ≤ d₁) (hd₁_wv : B₁.sum + C₁.sum + 3 ≤ 2 * d₁)
    (hd₂_lo : f₂ ≤ d₂) (hd₂_b : B₂.sum + 1 ≤ d₂) (hd₂_c : C₂.sum + 1 ≤ d₂) (hd₂_wv : B₂.sum + C₂.sum + 3 ≤ 2 * d₂)
    (hd₃_3 : 3 ≤ d₃) (hd₃_b : B₃.sum + 1 ≤ d₃) (hd₃_c : C₃.sum + 1 ≤ d₃)
    (ht₃ : HasMultiTreeEdgeAt d₃ ((d₃ - B₃.sum) ::ₘ B₃) ((d₃ - C₃.sum) ::ₘ C₃) (d₃ - B₃.sum) (d₃ - C₃.sum))
    (hd_le : d₁ + d₂ + d₃ ≤ d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₁ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ (B₁ + B₂ + B₃) ∧
      fullCycleType z = V₁ ::ₘ (C₁ + C₂ + C₃) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set d₁' := d - d₂ - d₃
  have hd_sum : d₁' + d₂ + d₃ = d := by omega
  have ht₁ : HasEdgeAt d₁' (f₁ ::ₘ Multiset.replicate (d₁' - f₁) 1)
      ((d₁' - B₁.sum) ::ₘ B₁) ((d₁' - C₁.sum) ::ₘ C₁) (d₁' - B₁.sum) (d₁' - C₁.sum) :=
    hasEdgeAt_of_hasR1Edge (hasR1Edge_universal (h := 1) le_rfl (by omega) (by omega)
      (by omega) (by omega) (by omega) hB₁p hC₁p (by omega) (by omega) (by simp only [Multiset.card_cons]; omega))
  have ht₂ : HasMultiTreeEdgeAt d₂ ((d₂ - B₂.sum) ::ₘ B₂) ((d₂ - C₂.sum) ::ₘ C₂) (d₂ - B₂.sum) (d₂ - C₂.sum) :=
    universal_multiTree_edgeAt d₂ (by omega) (by omega) (by omega) (by omega) hB₂p hC₂p
      (by omega) (by omega) (by omega) (Or.inr h1C)
  have h12 := glue_2edge_gen_at ht₁ ht₂
  have h123 := glue_2edge_gen h12 ht₃
  rcases realizable_cast hd_sum h123 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hc2, show B₃.card + C₃.card + 1 = 3 by omega]
    have hs_eq : (d₁' - f₁) + (d₂ - f₂) + (d₃ - 3) = sA := by omega
    rw [← hs_eq, Multiset.replicate_add, Multiset.replicate_add]
    exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons, Multiset.count_add]; ac_rfl
  · rw [hfy, show (d₁' - B₁.sum) + (d₂ - B₂.sum) + (d₃ - B₃.sum) = W₁ by omega]
  · rw [hfz, show (d₁' - C₁.sum) + (d₂ - C₂.sum) + (d₃ - C₃.sum) = V₁ by omega]

private lemma h4_multiset_le_of_mems {M : Multiset ℕ} {x y : ℕ} (hx : x ∈ M) (hy : y ∈ M) (hne : x ≠ y) :
    ({x, y} : Multiset ℕ) ≤ M := by
  rw [Multiset.le_iff_count]; intro t
  change Multiset.count t (x ::ₘ y ::ₘ 0) ≤ Multiset.count t M
  simp only [Multiset.count_cons, Multiset.count_zero]
  have hx' : 1 ≤ M.count x := Multiset.count_pos.mpr hx
  have hy' : 1 ≤ M.count y := Multiset.count_pos.mpr hy
  by_cases h1 : t = x
  · subst h1; split_ifs <;> omega
  · by_cases h2 : t = y
    · subst h2; split_ifs <;> omega
    · split_ifs; omega

private lemma h4_multiset_le_3 {M : Multiset ℕ} {x y z : ℕ}
    (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Multiset ℕ) ≤ M := by
  rw [Multiset.le_iff_count]; intro t
  change Multiset.count t (x ::ₘ y ::ₘ z ::ₘ 0) ≤ Multiset.count t M
  simp only [Multiset.count_cons, Multiset.count_zero]
  have hx' : 1 ≤ M.count x := Multiset.count_pos.mpr hx
  have hy' : 1 ≤ M.count y := Multiset.count_pos.mpr hy
  have hz' : 1 ≤ M.count z := Multiset.count_pos.mpr hz
  by_cases h1 : t = x
  · subst h1; split_ifs <;> omega
  · by_cases h2 : t = y
    · subst h2; split_ifs <;> omega
    · by_cases h3 : t = z
      · subst h3; split_ifs <;> omega
      · split_ifs; omega

private lemma h4_multiset_le_3211 {M : Multiset ℕ} (h3 : 3 ∈ M) (h2 : 2 ∈ M) (h1 : 2 ≤ M.count 1) :
    ({3, 2, 1, 1} : Multiset ℕ) ≤ M := by
  rw [Multiset.le_iff_count]; intro t
  change Multiset.count t (3 ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0) ≤ Multiset.count t M
  simp only [Multiset.count_cons, Multiset.count_zero]
  have h3' : 1 ≤ M.count 3 := Multiset.count_pos.mpr h3
  have h2' : 1 ≤ M.count 2 := Multiset.count_pos.mpr h2
  by_cases h3e : t = 3
  · subst h3e; split_ifs <;> omega
  · by_cases h2e : t = 2
    · subst h2e; split_ifs <;> omega
    · by_cases h1e : t = 1
      · subst h1e; split_ifs <;> omega
      · split_ifs; omega

/-- `Sub 3`, Case 3.0a: `W₂ = 3`, `Lb2 = [x0]`, `3 ≤ sC`, `4 ≤ V₁`, `6 ≤ V₂ + Lc2.last` (Formula A1). -/
private lemma h4_sub3_W3_Lb1_A1
    {d p q sA W₁ V₁ V₂ sC x0 : ℕ} {a b c : Multiset ℕ} {Lc2 : List ℕ}
    (hq4 : 4 ≤ q) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ ([x0] : Multiset ℕ))
    (hc_eq : c = V₁ ::ₘ V₂ ::ₘ ((Lc2 : Multiset ℕ) + Multiset.replicate sC 1))
    (hB_card : b.card = 3) (hC_card : c.card = 2 + Lc2.length + sC) (hbc_card : b.card + c.card = p + q)
    (hW1_eq : W₁ + 3 + x0 = d) (hC_sum : V₁ + V₂ + Lc2.sum + sC = d)
    (hx0_p : 2 ≤ x0 ∧ x0 ≤ 3) (hLc2_p : ∀ y ∈ Lc2, 2 ≤ y ∧ y ≤ V₂)
    (hV14 : 4 ≤ V₁) (hV23 : 3 ≤ V₂) (hsC3 : 3 ≤ sC) (hLc2_ne : 1 ≤ Lc2.length)
    (htop2_ge6 : 6 ≤ V₂ + Lc2[Lc2.length - 1]'(by omega)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Lcr : List ℕ := List.replicate (sC - 3) 1 ++ Lc2 ++ [V₂]
  have hLcr_len : Lcr.length = p + q - 7 := by
    simp only [Lcr, List.length_append, List.length_replicate, List.length_singleton]
    clear * - hB_card hC_card hbc_card hsC3 hq4 hp7; omega
  have hLcr_sum : Lcr.sum = d - V₁ - 3 := by
    simp only [Lcr, List.sum_append, List.sum_replicate, smul_eq_mul, List.sum_singleton]
    clear * - hC_sum hsC3; omega
  set C2r := Lcr.take (q - 2)
  set C1l := Lcr.drop (q - 2)
  have htd : C2r ++ C1l = Lcr := List.take_append_drop (q - 2) Lcr
  have hC2r_len : C2r.length = q - 2 := by simp only [C2r, List.length_take]; clear * - hLcr_len hq4 hp7; omega
  have hC1l_len : C1l.length = p - 5 := by simp only [C1l, List.length_drop]; clear * - hLcr_len hq4 hp7; omega
  have hsum_td : C2r.sum + C1l.sum = Lcr.sum := by rw [← List.sum_append, htd]
  have hLcr_pos : ∀ y ∈ Lcr, 1 ≤ y := fun y hy => by
    simp only [Lcr, List.mem_append, List.mem_replicate, List.mem_singleton] at hy
    rcases hy with (⟨_, rfl⟩ | h) | rfl
    · exact le_rfl
    · have := (hLc2_p y h).1; omega
    · omega
  have hC2r_ge : q - 2 ≤ C2r.sum := by
    have := h4_list_sum_ge_mul C2r (M := 1) (fun y hy => hLcr_pos y (List.mem_of_mem_take hy))
    rw [one_mul, hC2r_len] at this; exact this
  have hC1l_ge : p - 1 ≤ C1l.sum ∧ 6 ≤ C1l.sum := by
    have hlen2 : 2 ≤ C1l.length := by clear * - hC1l_len hp7; omega
    have h1 : C1l = C1l.take (C1l.length - 2) ++ C1l.drop (C1l.length - 2) := (List.take_append_drop _ _).symm
    have hhead_ge : C1l.length - 2 ≤ (C1l.take (C1l.length - 2)).sum := by
      have := h4_list_sum_ge_mul (C1l.take (C1l.length - 2)) (M := 1)
        (fun y hy => hLcr_pos y (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
      rw [one_mul, List.length_take] at this; clear * - this hlen2; omega
    have htail_ge : 6 ≤ (C1l.drop (C1l.length - 2)).sum := by
      have hlast1 : C1l[C1l.length - 1]'(by clear * - hlen2; omega) = V₂ := by
        have hi : (q - 2) + (C1l.length - 1) = (List.replicate (sC - 3) 1 ++ Lc2).length := by
          simp only [List.length_append, List.length_replicate, hC1l_len]
          clear * - hB_card hC_card hbc_card hsC3 hq4 hp7; omega
        show (Lcr.drop (q - 2))[C1l.length - 1]'(show C1l.length - 1 < C1l.length by clear * - hlen2; omega) = V₂
        rw [List.getElem_drop]
        change ((List.replicate (sC - 3) 1 ++ Lc2) ++ [V₂])[(q - 2) + (C1l.length - 1)]'_ = V₂
        rw [List.getElem_append_right (by clear * - hi; omega)]
        simp only [show (q - 2) + (C1l.length - 1) - (List.replicate (sC - 3) 1 ++ Lc2).length = 0 by clear * - hi; omega,
          List.getElem_singleton]
      have hlast2 : C1l[C1l.length - 2]'(by clear * - hlen2; omega) = Lc2[Lc2.length - 1]'(by clear * - hLc2_ne; omega) := by
        have hlt_a : (q - 2) + (C1l.length - 2) < (List.replicate (sC - 3) 1 ++ Lc2).length := by
          simp only [List.length_append, List.length_replicate, hC1l_len]
          clear * - hB_card hC_card hbc_card hsC3 hq4 hp7; omega
        have hge_r : (List.replicate (sC - 3) 1).length ≤ (q - 2) + (C1l.length - 2) := by
          simp only [List.length_replicate, hC1l_len]
          clear * - hB_card hC_card hbc_card hsC3 hq4 hp7 hLc2_ne; omega
        have hidx : (q - 2) + (C1l.length - 2) - (List.replicate (sC - 3) 1).length = Lc2.length - 1 := by
          simp only [List.length_replicate, hC1l_len]
          clear * - hB_card hC_card hbc_card hsC3 hq4 hp7 hLc2_ne; omega
        show (Lcr.drop (q - 2))[C1l.length - 2]'(show C1l.length - 2 < C1l.length by clear * - hlen2; omega) = Lc2[Lc2.length - 1]'(by clear * - hLc2_ne; omega)
        rw [List.getElem_drop]
        change ((List.replicate (sC - 3) 1 ++ Lc2) ++ [V₂])[(q - 2) + (C1l.length - 2)]'_ = Lc2[Lc2.length - 1]'(by clear * - hLc2_ne; omega)
        rw [List.getElem_append_left hlt_a, List.getElem_append_right hge_r]
        simp only [hidx]
      have hdrop_len : (C1l.drop (C1l.length - 2)).length = 2 := by rw [List.length_drop]; clear * - hlen2; omega
      rcases List.exists_cons_of_ne_nil (l := C1l.drop (C1l.length - 2)) (by intro h; simp [h] at hdrop_len) with ⟨u, r, hEq⟩
      rcases List.exists_cons_of_ne_nil (l := r) (by intro h; rw [hEq, h] at hdrop_len; simp at hdrop_len) with ⟨v, t, hEq2⟩
      have ht : t = [] := by rw [hEq, hEq2] at hdrop_len; simpa using hdrop_len
      have hu : u = C1l[C1l.length - 2]'(by clear * - hlen2; omega) := by
        have := congrArg (fun l => l[0]?) hEq
        simp only [List.getElem?_cons_zero, List.getElem?_drop, add_zero,
          List.getElem?_eq_getElem (show C1l.length - 2 < C1l.length by clear * - hlen2; omega),
          Option.some.injEq] at this
        exact this.symm
      have hv : v = C1l[C1l.length - 1]'(by clear * - hlen2; omega) := by
        have := congrArg (fun l => l[1]?) (hEq.trans (congrArg (u :: ·) hEq2))
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_drop,
          show C1l.length - 2 + 1 = C1l.length - 1 by clear * - hlen2; omega,
          List.getElem?_eq_getElem (show C1l.length - 1 < C1l.length by clear * - hlen2; omega),
          Option.some.injEq] at this
        exact this.symm
      rw [hEq, hEq2, ht, hu, hv, hlast1, hlast2]; simp; clear * - htop2_ge6; omega
    have hsum_sp : C1l.sum = (C1l.take (C1l.length - 2)).sum + (C1l.drop (C1l.length - 2)).sum := by
      conv_lhs => rw [h1]; rw [List.sum_append]
    clear * - hsum_sp hhead_ge htail_ge hC1l_len hp7; omega
  have ht₃ : HasMultiTreeEdgeAt 3 ((3 - (0 : Multiset ℕ).sum) ::ₘ 0)
      ((3 - (1 ::ₘ ({1} : Multiset ℕ)).sum) ::ₘ (1 ::ₘ {1}))
      (3 - (0 : Multiset ℕ).sum) (3 - (1 ::ₘ ({1} : Multiset ℕ)).sum) := by
    simpa using edgeAt_star3_B (v₂ := 1) (y₁ := 1) (y₂ := 1) le_rfl le_rfl le_rfl
  set B₁ : Multiset ℕ := 3 ::ₘ {x0}
  set C₁ : Multiset ℕ := (C1l : Multiset ℕ)
  set C₂ : Multiset ℕ := 1 ::ₘ (C2r : Multiset ℕ)
  set C₃ : Multiset ℕ := 1 ::ₘ {1}
  have hB₁_s : B₁.sum = 3 + x0 := by simp [B₁]
  have hC₁_s : C₁.sum = C1l.sum := by simp [C₁]
  have hC₂_s : C₂.sum = 1 + C2r.sum := by simp [C₂]
  have hC₃_s : C₃.sum = 2 := by simp [C₃]
  set d₁ := max (C₁.sum + 1) ((B₁.sum + C₁.sum + 4) / 2)
  have hres := h4_S1 (d := d) (f₁ := p) (f₂ := q) (sA := sA) (W₁ := W₁) (V₁ := V₁)
    (d₁ := d₁) (d₂ := C₂.sum + 1) (d₃ := 3)
    (B₁ := B₁) (B₂ := 0) (B₃ := 0) (C₁ := C₁) (C₂ := C₂) (C₃ := C₃)
    (by clear * - hp7; omega) hq4 hd_eq
    (fun x hx => by simp only [B₁, Multiset.mem_cons, Multiset.mem_singleton] at hx; rcases hx with rfl | rfl <;> omega)
    (fun _ h => absurd h (Multiset.notMem_zero _))
    (fun y hy => hLcr_pos y (List.mem_of_mem_drop (Multiset.mem_coe.mp hy)))
    (fun y hy => by
      rcases Multiset.mem_cons.mp hy with rfl | h
      · exact le_rfl
      · exact hLcr_pos y (List.mem_of_mem_take (Multiset.mem_coe.mp h)))
    (Multiset.mem_cons_self ..)
    (by simp [B₁, C₁, hC1l_len]; clear * - hp7; omega)
    (by simp [C₂, hC2r_len]; clear * - hq4; omega)
    (by simp [C₃])
    (by simp [B₁]; clear * - hW1_eq; omega)
    (by rw [hC₁_s, hC₂_s, hC₃_s]; clear * - hsum_td hLcr_sum hC_sum hsC3; omega)
    (by dsimp only [d₁]; rw [hC₁_s]; clear * - hC1l_ge; omega)
    (by dsimp only [d₁]; rw [hB₁_s, hC₁_s]; clear * - hC1l_ge hx0_p; omega)
    (le_max_left _ _) (by dsimp only [d₁]; have := le_max_right (C₁.sum + 1) ((B₁.sum + C₁.sum + 4) / 2); omega)
    (by rw [hC₂_s]; clear * - hC2r_ge hq4; omega) (by simp) le_rfl (by simp only [Multiset.sum_zero, zero_add]; omega)
    le_rfl (by simp) (by simp [C₃]) ht₃
    (by dsimp only [d₁]; rw [hB₁_s, hC₁_s, hC₂_s]; clear * - hsum_td hLcr_sum hC1l_ge hV14 hx0_p hC_sum; omega)
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, by rw [hfx, ha_eq], ?_, ?_, hxyz, htr⟩
  · rw [hfy, add_zero, add_zero, hb_eq]; simp only [B₁, multiset_coe_cons_eq, Multiset.coe_nil]; rfl
  · rw [hfz, hc_eq]; simp only [C₁, C₂, C₃]
    have hcoe_td : (C2r : Multiset ℕ) + (C1l : Multiset ℕ) = (Lcr : Multiset ℕ) := by
      rw [Multiset.coe_add, htd]
    have hLcr_coe : (Lcr : Multiset ℕ) = Multiset.replicate (sC - 3) 1 + (Lc2 : Multiset ℕ) + {V₂} := rfl
    have hrep : (1 ::ₘ 1 ::ₘ 1 ::ₘ Multiset.replicate (sC - 3) 1) = Multiset.replicate sC 1 := by
      rw [← Multiset.replicate_succ, ← Multiset.replicate_succ, ← Multiset.replicate_succ]; congr 1; clear * - hsC3; omega
    rw [← hrep]
    have hstep : (C1l : Multiset ℕ) + (1 ::ₘ (C2r : Multiset ℕ)) + (1 ::ₘ ({1} : Multiset ℕ)) =
        1 ::ₘ 1 ::ₘ 1 ::ₘ ((C2r : Multiset ℕ) + (C1l : Multiset ℕ)) :=
      Multiset.ext.mpr fun t => by simp only [Multiset.count_cons, Multiset.count_add, Multiset.count_singleton]; ac_rfl
    rw [hstep, hcoe_td, hLcr_coe]
    exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons, Multiset.count_add, Multiset.count_singleton]; ac_rfl

/-- `Sub 3`, Case 3.0b: `W₂ = 3`, `Lb2 = [x0]`, `sC = 2`, `x0 + 2 ≤ V₁` (Formula B1). -/
private lemma h4_sub3_W3_Lb1_B1
    {d p q sA W₁ V₁ V₂ x0 : ℕ} {a b c : Multiset ℕ} {Lc2 : List ℕ}
    (hq4 : 4 ≤ q) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ ([x0] : Multiset ℕ))
    (hc_eq : c = V₁ ::ₘ V₂ ::ₘ ((Lc2 : Multiset ℕ) + Multiset.replicate 2 1))
    (hB_card : b.card = 3) (hC_card : c.card = 2 + Lc2.length + 2) (hbc_card : b.card + c.card = p + q)
    (hW1_eq : W₁ + 3 + x0 = d) (hC_sum : V₁ + V₂ + Lc2.sum + 2 = d)
    (hx0_p : 2 ≤ x0 ∧ x0 ≤ 3) (hLc2_p : ∀ y ∈ Lc2, 2 ≤ y ∧ y ≤ V₂)
    (hV23 : 3 ≤ V₂) (hV_ok : x0 + 2 ≤ V₁) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Lcr : List ℕ := Lc2 ++ [V₂]
  have hLcr_len : Lcr.length = p + q - 6 := by
    simp only [Lcr, List.length_append, List.length_singleton]
    clear * - hB_card hC_card hbc_card hq4 hp7; omega
  have hLcr_sum : Lcr.sum = d - V₁ - 2 := by
    simp only [Lcr, List.sum_append, List.sum_singleton]; clear * - hC_sum; omega
  set C2r := Lcr.take (q - 2)
  set C1l := Lcr.drop (q - 2)
  have htd : C2r ++ C1l = Lcr := List.take_append_drop (q - 2) Lcr
  have hC2r_len : C2r.length = q - 2 := by simp only [C2r, List.length_take]; clear * - hLcr_len hq4 hp7; omega
  have hC1l_len : C1l.length = p - 4 := by simp only [C1l, List.length_drop]; clear * - hLcr_len hq4 hp7; omega
  have hsum_td : C2r.sum + C1l.sum = Lcr.sum := by rw [← List.sum_append, htd]
  have hLcr_ge2 : ∀ y ∈ Lcr, 2 ≤ y := fun y hy => by
    simp only [Lcr, List.mem_append, List.mem_singleton] at hy
    rcases hy with h | rfl
    · exact (hLc2_p y h).1
    · clear * - hV23; omega
  have hC2r_ge : 2 * (q - 2) ≤ C2r.sum := by
    have := h4_list_sum_ge_mul C2r (M := 2) (fun y hy => hLcr_ge2 y (List.mem_of_mem_take hy))
    rw [hC2r_len] at this; exact this
  have hC1l_ge : 2 * (p - 4) ≤ C1l.sum := by
    have := h4_list_sum_ge_mul C1l (M := 2) (fun y hy => hLcr_ge2 y (List.mem_of_mem_drop hy))
    rw [hC1l_len] at this; exact this
  have ht₃ : HasMultiTreeEdgeAt (x0 + 1) ((x0 + 1 - ({x0} : Multiset ℕ).sum) ::ₘ {x0})
      ((x0 + 1 - ({1} : Multiset ℕ).sum) ::ₘ {1})
      (x0 + 1 - ({x0} : Multiset ℕ).sum) (x0 + 1 - ({1} : Multiset ℕ).sum) := by
    simp only [Multiset.sum_singleton, show x0 + 1 - x0 = 1 by omega, show x0 + 1 - 1 = x0 by omega]
    simpa [add_comm 1 x0] using h4_edgeAt_x1 (w₂ := 1) (x := x0) le_rfl hx0_p.1
  set B₁ : Multiset ℕ := {3}
  set C₁ : Multiset ℕ := (C1l : Multiset ℕ)
  set C₂ : Multiset ℕ := 1 ::ₘ (C2r : Multiset ℕ)
  have hC₁_s : C₁.sum = C1l.sum := by simp [C₁]
  have hC₂_s : C₂.sum = 1 + C2r.sum := by simp [C₂]
  have hres := h4_S1 (d := d) (f₁ := p) (f₂ := q) (sA := sA) (W₁ := W₁) (V₁ := V₁)
    (d₁ := C₁.sum + 1) (d₂ := C₂.sum + 1) (d₃ := x0 + 1)
    (B₁ := B₁) (B₂ := 0) (B₃ := {x0}) (C₁ := C₁) (C₂ := C₂) (C₃ := {1})
    (by clear * - hp7; omega) hq4 hd_eq
    (fun x hx => by rw [Multiset.mem_singleton.mp hx]; decide)
    (fun _ h => absurd h (Multiset.notMem_zero _))
    (fun y hy => le_trans (by decide) (hLcr_ge2 y (List.mem_of_mem_drop (Multiset.mem_coe.mp hy))))
    (fun y hy => by
      rcases Multiset.mem_cons.mp hy with rfl | h
      · exact le_rfl
      · exact le_trans (by decide) (hLcr_ge2 y (List.mem_of_mem_take (Multiset.mem_coe.mp h))))
    (Multiset.mem_cons_self ..)
    (by simp [B₁, C₁, hC1l_len]; clear * - hp7; omega)
    (by simp [C₂, hC2r_len]; clear * - hq4; omega)
    (by simp)
    (by simp [B₁]; clear * - hW1_eq; omega)
    (by rw [hC₁_s, hC₂_s]; simp only [Multiset.sum_singleton]; clear * - hsum_td hLcr_sum hC_sum; omega)
    (by rw [hC₁_s]; clear * - hC1l_ge hp7; omega)
    (by simp only [B₁, Multiset.sum_singleton]; rw [hC₁_s]; clear * - hC1l_ge hp7; omega)
    le_rfl (by simp only [B₁, Multiset.sum_singleton]; rw [hC₁_s]; clear * - hC1l_ge hp7; omega)
    (by rw [hC₂_s]; clear * - hC2r_ge hq4; omega) (by simp) le_rfl (by simp only [Multiset.sum_zero, zero_add]; omega)
    (by clear * - hx0_p; omega) (by simp) (by simp; clear * - hx0_p; omega) ht₃
    (by rw [hC₁_s, hC₂_s]; clear * - hsum_td hLcr_sum hV_ok hC_sum; omega)
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, by rw [hfx, ha_eq], ?_, ?_, hxyz, htr⟩
  · rw [hfy, add_zero, hb_eq]; simp only [B₁, multiset_coe_cons_eq, Multiset.coe_nil]
    exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons, Multiset.count_add, Multiset.count_singleton]; ac_rfl
  · rw [hfz, hc_eq]; simp only [C₁, C₂]
    have hcoe_td : (C2r : Multiset ℕ) + (C1l : Multiset ℕ) = (Lcr : Multiset ℕ) := by
      rw [Multiset.coe_add, htd]
    have hLcr_coe : (Lcr : Multiset ℕ) = (Lc2 : Multiset ℕ) + {V₂} := rfl
    have hrep : (1 ::ₘ ({1} : Multiset ℕ)) = Multiset.replicate 2 1 := by decide
    rw [← hrep]
    have hstep : (C1l : Multiset ℕ) + (1 ::ₘ (C2r : Multiset ℕ)) + {1} =
        ((C2r : Multiset ℕ) + (C1l : Multiset ℕ)) + (1 ::ₘ {1}) :=
      Multiset.ext.mpr fun t => by simp only [Multiset.count_cons, Multiset.count_add, Multiset.count_singleton]; ac_rfl
    rw [hstep, hcoe_td, hLcr_coe]
    exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons, Multiset.count_add, Multiset.count_singleton]; ac_rfl

/-- `Sub 3`, Case 3.0: `W₂ = 3` and `Lb2.length = 1` (`b = W₁ ::ₘ 3 ::ₘ {x₀}`, `x₀ ∈ {2, 3}`).
    100% algebraic proof via `O2` (`{3,2,1}`, `{3,2,1,1}`, `{4,2,1}`, `{4,3}`) and `h4_S1` (`A1`, `B1`). -/
private lemma h4_sub3_W3_Lb1
    {d p q sA W₁ V₁ V₂ sC : ℕ} {a b c : Multiset ℕ} {Lb2 Lc2 : List ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (hq4 : 4 ≤ q) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hbc_card : b.card + c.card = p + q)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ (Lb2 : Multiset ℕ))
    (hc_eq : c = V₁ ::ₘ V₂ ::ₘ ((Lc2 : Multiset ℕ) + Multiset.replicate sC 1))
    (_hsc2 : Lc2.Pairwise (· ≤ ·))
    (hLb2_p : ∀ x ∈ Lb2, 2 ≤ x ∧ x ≤ 3) (hLc2_p : ∀ y ∈ Lc2, 2 ≤ y ∧ y ≤ V₂)
    (_hW1 : 3 ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁) (_hWV7 : 7 ≤ W₁ + V₁)
    (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA) (hLb1 : Lb2.length = 1) (hLc2_ne : 1 ≤ Lc2.length)
    (hnot_c1_c : ¬ ∀ y ∈ c, y = 1 ∨ y = V₁)
    (hno_o2 : ¬ Ortho2Pred d a b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB_card : b.card = 3 := by rw [hb_eq]; simp [hLb1]
  have hC_card : c.card = 2 + Lc2.length + sC := by rw [hc_eq]; simp; omega
  have hB_sum : W₁ + 3 + Lb2.sum = d := by have := hb.2.1; rw [hb_eq] at this; simp at this; omega
  have hC_sum : V₁ + V₂ + Lc2.sum + sC = d := by have := hc.2.1; rw [hc_eq] at this; simp at this; omega
  have ha_c1 : a.count 1 = sA := by
    rw [ha_eq]; simp only [Multiset.count_cons, Multiset.count_replicate, ite_true]; split_ifs <;> omega
  have hp_mem : p ∈ a := by rw [ha_eq]; exact Multiset.mem_cons_self ..
  have hW_mem : W₁ ∈ b := by rw [hb_eq]; exact Multiset.mem_cons_self ..
  have h1_c : 1 ∈ c := by
    rw [hc_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
  have hc_c1 : 2 ≤ c.count 1 := by
    rw [hc_eq]; simp only [Multiset.count_cons, Multiset.count_add, Multiset.count_replicate, ite_true]; omega
  obtain ⟨x0, rfl⟩ : ∃ x0, Lb2 = [x0] := by
    rcases List.exists_cons_of_ne_nil (l := Lb2) (by intro h; simp [h] at hLb1) with ⟨x0, t, hEq⟩
    have ht : t = [] := by rw [hEq] at hLb1; simpa using hLb1
    exact ⟨x0, by rw [hEq, ht]⟩
  have hx0_p : 2 ≤ x0 ∧ x0 ≤ 3 := hLb2_p x0 (List.mem_cons_self ..)
  have hW1_eq : W₁ + 3 + x0 = d := by simpa using hB_sum
  have hW1_ge4 : 4 ≤ W₁ := by clear * - hW1_eq hd_eq hq4 hp7 hsA1 hx0_p; omega
  by_cases h32 : 3 ∈ c ∧ 2 ∈ c
  · exfalso; apply hno_o2
    by_cases hx2 : x0 = 2
    · exact h4_o2_abc_s0_h1 hp_mem (by omega) hW_mem (by omega)
        (h4_multiset_le_3 h32.1 h32.2 h1_c (by decide) (by decide) (by decide))
        (by decide) (by clear * - hB_card hbc_card hq4 hp7; simp; omega)
        (by simp [hB_card]; omega) (by simp; clear * - hW1_eq hx2; omega) (by omega)
        (by simp [hB_card]) (by simp [hB_card, ha_c1]; omega)
    · have hx3 : x0 = 3 := by omega
      exact h4_o2_abc_s0_h1 hp_mem (by omega) hW_mem (by omega)
        (h4_multiset_le_3211 h32.1 h32.2 hc_c1)
        (by decide) (by clear * - hB_card hbc_card hq4 hp7; simp; omega)
        (by simp [hB_card]; omega) (by simp; clear * - hW1_eq hx3; omega) (by omega)
        (by simp [hB_card]) (by simp [hB_card, ha_c1]; omega)
  · have hV14 : 4 ≤ V₁ := by
      by_contra hlt; have hV3 : V₁ = 3 := by omega
      have hV23' : V₂ = 3 := by omega
      have h3c : 3 ∈ c := by rw [hc_eq, hV3]; exact Multiset.mem_cons_self ..
      have h2c : 2 ∈ c := by
        push Not at hnot_c1_c; rcases hnot_c1_c with ⟨y, hyc, hy1, hy3⟩
        rw [hc_eq, hV3, hV23'] at hyc
        rcases Multiset.mem_cons.mp hyc with rfl | h1
        · omega
        · rcases Multiset.mem_cons.mp h1 with rfl | h2
          · omega
          · rcases Multiset.mem_add.mp h2 with h3 | h3
            · have hm := Multiset.mem_coe.mp h3; have hyp := hLc2_p y hm
              have : y = 2 := by omega
              rw [← this]; rw [hc_eq, hV3, hV23']
              exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h3)))
            · exact absurd (Multiset.eq_of_mem_replicate h3) hy1
      exact h32 ⟨h3c, h2c⟩
    have htop2_ge6 : 6 ≤ V₂ + Lc2[Lc2.length - 1]'(by omega) := by
      have hlast_m : Lc2[Lc2.length - 1]'(by omega) ∈ Lc2 := List.getElem_mem _
      have hlast_p := hLc2_p _ hlast_m
      by_cases hV24 : 4 ≤ V₂
      · omega
      · have hV2e : V₂ = 3 := by omega
        have h3c : 3 ∈ c := by rw [hc_eq, hV2e]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self ..)
        have h2not : 2 ∉ c := fun h2 => h32 ⟨h3c, h2⟩
        have hne2 : Lc2[Lc2.length - 1]'(by omega) ≠ 2 := fun he => by
          apply h2not; rw [hc_eq, ← he]
          exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hlast_m))))
        omega
    by_cases hsC3 : 3 ≤ sC
    · exact h4_sub3_W3_Lb1_A1 hq4 hp7 hd_eq ha_eq hb_eq hc_eq hB_card hC_card hbc_card
        hW1_eq hC_sum hx0_p hLc2_p hV14 hV23 hsC3 hLc2_ne htop2_ge6
    · have hsC2e : sC = 2 := by omega
      subst hsC2e
      by_cases hV_ok : x0 + 2 ≤ V₁
      · exact h4_sub3_W3_Lb1_B1 hq4 hp7 hd_eq ha_eq hb_eq hc_eq hB_card hC_card hbc_card
          hW1_eq hC_sum hx0_p hLc2_p hV23 hV_ok
      · exfalso; apply hno_o2
        have hx3 : x0 = 3 := by clear * - hx0_p hV14 hV_ok; omega
        have hV4 : V₁ = 4 := by clear * - hx0_p hV14 hV_ok; omega
        have h4c : 4 ∈ c := by rw [hc_eq, hV4]; exact Multiset.mem_cons_self ..
        have hLc_sum_ge : 2 * Lc2.length ≤ Lc2.sum := h4_list_sum_ge_mul Lc2 (fun y hy => (hLc2_p y hy).1)
        have hsA2 : 2 ≤ sA := by
          clear * - hB_card hC_card hbc_card hC_sum hLc_sum_ge hd_eq hV4 hV23 hq4 hp7; omega
        have h2or3 : 2 ∈ c ∨ 3 ∈ c := by
          push Not at hnot_c1_c; rcases hnot_c1_c with ⟨y, hyc, hy1, hy4⟩
          rw [hc_eq, hV4] at hyc
          rcases Multiset.mem_cons.mp hyc with rfl | h1
          · omega
          · rcases Multiset.mem_cons.mp h1 with hyV2 | h2
            · have : V₂ = 3 := by omega
              rw [← this]; exact Or.inr (by rw [hc_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self ..))
            · rcases Multiset.mem_add.mp h2 with h3 | h3
              · have hm := Multiset.mem_coe.mp h3; have hyp := hLc2_p y hm
                have hy23 : y = 2 ∨ y = 3 := by omega
                rcases hy23 with rfl | rfl
                · exact Or.inl (by rw [hc_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h3))))
                · exact Or.inr (by rw [hc_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl h3))))
              · exact absurd (Multiset.eq_of_mem_replicate h3) hy1
        rcases h2or3 with h2c | h3c
        · exact h4_o2_abc_s0_h1 hp_mem (by omega) hW_mem (by omega)
            (h4_multiset_le_3 h4c h2c h1_c (by decide) (by decide) (by decide))
            (by decide) (by clear * - hB_card hbc_card hq4 hp7; simp; omega)
            (by simp [hB_card]; omega) (by simp; clear * - hW1_eq hx3; omega) (by omega)
            (by simp [hB_card]) (by simp [hB_card, ha_c1]; omega)
        · have h2not : 2 ∉ c := fun h2 => h32 ⟨h3c, h2⟩
          have hLc_ge3 : 3 * Lc2.length ≤ Lc2.sum := h4_list_sum_ge_mul Lc2 (M := 3) (fun y hy => by
            have := (hLc2_p y hy).1
            have hne2 : y ≠ 2 := fun h => h2not (by rw [hc_eq, ← h]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hy)))))
            omega)
          have hsA3 : 3 ≤ sA := by
            clear * - hB_card hC_card hbc_card hC_sum hLc_ge3 hd_eq hV4 hV23 hq4 hp7; omega
          exact h4_o2_abc_s0_h1 hp_mem (by omega) hW_mem (by omega)
            (h4_multiset_le_of_mems h4c h3c (by decide))
            (by decide) (by clear * - hB_card hbc_card hq4 hp7; simp; omega)
            (by simp [hB_card]; omega) (by simp; clear * - hW1_eq hx3; omega) (by omega)
            (by simp [hB_card]) (by simp [hB_card, ha_c1]; omega)

private lemma h4_minSum_succ_le_head_add_maxSum (a : ℕ) (t : List ℕ) {k : ℕ}
    (hs : (a :: t).Pairwise (· ≤ ·)) (hk : k ≤ t.length) :
    minSum (a :: t) (k + 1) ≤ a + maxSum (a :: t) k := by
  have hmin : minSum (a :: t) (k + 1) = a + minSum t k := by
    simp [minSum, List.take_succ_cons, List.sum_cons]
  have hle : minSum t k ≤ maxSum t k := minSum_le_maxSum (List.pairwise_cons.mp hs).2 hk
  have hmax : maxSum t k = maxSum (a :: t) k := by
    simp only [maxSum, List.length_cons]
    have heq : t.length + 1 - k = (t.length - k) + 1 := by omega
    rw [heq, List.drop_succ_cons]
  omega

/-- Universal `Triangle3Tree` wrapper at 3 hubs `(W₁, V₁), (W₂, V₂), (W₃, V₃)` with
    `T₃ = twoEdges_f3(3)` between Hub 1 (`(2, 1)`) and Hub 2 (`(1, 2)`). -/
private lemma h4_tri3_f3 {d f₁ f₂ sA W₁ V₁ W₂ V₂ W₃ V₃ w₁₂ v₁₂ : ℕ}
    {B₁' B₂' C₁' C₂' : Multiset ℕ}
    (hf₁ : 4 ≤ f₁) (hf₂ : 4 ≤ f₂) (hd_eq : f₁ + f₂ + 3 + sA = d)
    (hW₁ : 3 ≤ W₁) (hV₁ : 2 ≤ V₁) (hW₂ : 2 ≤ W₂) (hV₂ : 3 ≤ V₂)
    (hWV₁ : 6 ≤ W₁ + V₁) (hWV₂ : 6 ≤ W₂ + V₂)
    (hw₁₂_lo : 1 ≤ w₁₂) (hw₁₂_hi : w₁₂ < W₃) (hv₁₂_lo : 1 ≤ v₁₂) (hv₁₂_hi : v₁₂ < V₃)
    (hwv₁ : 3 ≤ w₁₂ + v₁₂) (hwv₂ : 3 ≤ (W₃ - w₁₂) + (V₃ - v₁₂))
    (hB₁p : ∀ x ∈ B₁', 0 < x) (hB₂p : ∀ x ∈ B₂', 0 < x)
    (hC₁p : ∀ y ∈ C₁', 0 < y) (hC₂p : ∀ y ∈ C₂', 0 < y)
    (hc₁ : B₁'.card + C₁'.card + 3 = f₁) (hc₂ : B₂'.card + C₂'.card + 3 = f₂)
    (hB_sum : W₁ + W₂ + W₃ + B₁'.sum + B₂'.sum = d)
    (hC_sum : V₁ + V₂ + V₃ + C₁'.sum + C₂'.sum = d)
    (hd₁_eq : (W₁ - 2) + w₁₂ + B₁'.sum = (V₁ - 1) + v₁₂ + C₁'.sum)
    (hd₁_lo : f₁ ≤ (W₁ - 2) + w₁₂ + B₁'.sum)
    (hd₂_lo : f₂ ≤ d - 3 - ((W₁ - 2) + w₁₂ + B₁'.sum))
    (hm1_ok : (1 ∈ B₁' ∨ 1 ∈ C₁') ∨ (W₁ - 2 = 1 ∧ V₁ - 1 = 2) ∨ (V₁ - 1 = 1 ∧ W₁ - 2 = 2) ∨
      (w₁₂ = 1 ∧ v₁₂ = 2) ∨ (v₁₂ = 1 ∧ w₁₂ = 2))
    (hm2_ok : (1 ∈ B₂' ∨ 1 ∈ C₂') ∨ (W₂ - 1 = 1 ∧ V₂ - 2 = 2) ∨ (V₂ - 2 = 1 ∧ W₂ - 1 = 2) ∨
      (W₃ - w₁₂ = 1 ∧ V₃ - v₁₂ = 2) ∨ (V₃ - v₁₂ = 1 ∧ W₃ - w₁₂ = 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₁ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₃ ::ₘ W₂ ::ₘ W₁ ::ₘ (B₁' + B₂') ∧
      fullCycleType z = V₃ ::ₘ V₂ ::ₘ V₁ ::ₘ (C₁' + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hf₁
  set d₁ := (W₁ - 2) + w₁₂ + B₁'.sum
  set d₂ := d - 3 - d₁
  have hd_sum : d₁ + d₂ + 3 = d := by clear * - hd₁_lo hd₂_lo hf₁ hf₂ hd_eq; omega
  have hbuild_either : ∀ {dd a1 b1 a2 b2 : ℕ} {Bb Cc : Multiset ℕ},
      1 ≤ a1 → 1 ≤ b1 → 1 ≤ a2 → 1 ≤ b2 → 3 ≤ a1 + b1 → 3 ≤ a2 + b2 →
      (∀ x ∈ Bb, 0 < x) → (∀ y ∈ Cc, 0 < y) →
      a1 + a2 + Bb.sum = dd → b1 + b2 + Cc.sum = dd → Bb.card + Cc.card + 3 ≤ dd →
      ((1 ∈ Bb ∨ 1 ∈ Cc) ∨ (a2 = 1 ∧ b2 = 2) ∨ (b2 = 1 ∧ a2 = 2) ∨
        (a1 = 1 ∧ b1 = 2) ∨ (b1 = 1 ∧ a1 = 2)) →
      HasMultiTreeTwoEdges dd (a1 ::ₘ a2 ::ₘ Bb) (b1 ::ₘ b2 ::ₘ Cc) a1 b1 a2 b2 := by
    intro dd a1 b1 a2 b2 Bb Cc ha1 hb1 ha2 hb2 hab1 hab2 hbp hcp hbs hcs hfd hok
    rcases hok with h1 | h2 | h3 | h4 | h5
    · exact h4_build_M1_twoEdges ha1 hb1 ha2 hb2 hab1 hab2 hbp hcp hbs hcs hfd (Or.inl h1)
    · exact h4_build_M1_twoEdges ha1 hb1 ha2 hb2 hab1 hab2 hbp hcp hbs hcs hfd (Or.inr (Or.inl h2))
    · exact h4_build_M1_twoEdges ha1 hb1 ha2 hb2 hab1 hab2 hbp hcp hbs hcs hfd (Or.inr (Or.inr h3))
    · have hsw := h4_build_M1_twoEdges ha2 hb2 ha1 hb1 hab2 hab1 hbp hcp
        (by clear * - hbs; omega) (by clear * - hcs; omega) hfd (Or.inr (Or.inl h4))
      have hr := hasMultiTreeTwoEdges_swap_edges hsw
      rwa [Multiset.cons_swap a2 a1, Multiset.cons_swap b2 b1] at hr
    · have hsw := h4_build_M1_twoEdges ha2 hb2 ha1 hb1 hab2 hab1 hbp hcp
        (by clear * - hbs; omega) (by clear * - hcs; omega) hfd (Or.inr (Or.inr h5))
      have hr := hasMultiTreeTwoEdges_swap_edges hsw
      rwa [Multiset.cons_swap a2 a1, Multiset.cons_swap b2 b1] at hr
  have ht₁ : HasMultiTreeTwoEdges d₁ (w₁₂ ::ₘ (W₁ - 2) ::ₘ B₁') (v₁₂ ::ₘ (V₁ - 1) ::ₘ C₁')
      w₁₂ v₁₂ (W₁ - 2) (V₁ - 1) :=
    hbuild_either hw₁₂_lo hv₁₂_lo (by omega) (by omega) hwv₁ (by clear * - hW₁ hV₁ hWV₁; omega) hB₁p hC₁p
      (by dsimp only [d₁]; omega) (by dsimp only [d₁]; omega) (by omega)
      (by rcases hm1_ok with h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
  have ht₂ : HasMultiTreeTwoEdges d₂ ((W₃ - w₁₂) ::ₘ (W₂ - 1) ::ₘ B₂') ((V₃ - v₁₂) ::ₘ (V₂ - 2) ::ₘ C₂')
      (W₃ - w₁₂) (V₃ - v₁₂) (W₂ - 1) (V₂ - 2) :=
    hbuild_either (by omega) (by omega) (by omega) (by omega) hwv₂ (by clear * - hW₂ hV₂ hWV₂; omega) hB₂p hC₂p
      (by dsimp only [d₂, d₁]; clear * - hB_sum hd₁_lo hd₂_lo hw₁₂_hi hW₁ hW₂; omega)
      (by dsimp only [d₂, d₁]; clear * - hC_sum hd₁_eq hd₁_lo hd₂_lo hv₁₂_hi hV₁ hV₂; omega)
      (by omega)
      (by rcases hm2_ok with h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
  have ht₃ : HasMultiTreeTwoEdges 3 (1 ::ₘ 2 ::ₘ (0 : Multiset ℕ)) (2 ::ₘ 1 ::ₘ (0 : Multiset ℕ)) 1 2 2 1 := by
    simpa [Multiset.insert_eq_cons] using twoEdges_f3 3 le_rfl (by decide) (by decide) le_rfl (by decide) (by decide) rfl rfl (by decide)
  have hgl := triangle3tree_glue (d₁ := d₁) (d₂ := d₂) (d₃ := 3) (f₁ := f₁) (f₂ := f₂) (f₃ := 3) (s := sA)
    hc₁ hc₂ (by simp) (by clear * - hd_sum hd_eq hd₁_lo hd₂_lo; omega) ht₁ ht₂ ht₃
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, add_zero, show w₁₂ + (W₃ - w₁₂) = W₃ by omega,
      show (W₂ - 1) + 1 = W₂ by omega, show 2 + (W₁ - 2) = W₁ by omega]
  · rw [hfz, add_zero, show v₁₂ + (V₃ - v₁₂) = V₃ by omega,
      show (V₂ - 2) + 2 = V₂ by omega, show 1 + (V₁ - 1) = V₁ by omega]

/-- Helper: given `f₀, remS, mB, V₁, Lc` (`oB = 0`, `W₁ = 3`), finds `d₀ ∈ [t_lo, t_hi]` with
    `d₀ % 3 ≠ 0` satisfying `h4_chain2hub_post_const1_f3`, or exhibits a jump at `t* = 3*k + 1`
    when `Lc[0] = V₁ - 2`. -/
private lemma h4_const3_oB0_find {f₀ remS mB V₁ t_lo t_hi : ℕ} {Lc : List ℕ}
    (hf₀4 : 4 ≤ f₀) (hV4 : 4 ≤ V₁) (hsc : Lc.Pairwise (· ≤ ·))
    (hlo_f : f₀ ≤ t_lo) (hhi_sA : t_hi ≤ f₀ + remS) (ht_le : t_lo ≤ t_hi)
    (hlo_m : t_lo % 3 ≠ 0) (hhi_m : t_hi % 3 ≠ 0)
    (hkb_lo : f₀ - 3 ≤ t_lo / 3 + Lc.length)
    (hkb_hi : t_hi / 3 ≤ min mB (f₀ - 3))
    (hstart : t_lo ≤ maxSum Lc (f₀ - 3 - t_lo / 3) + (V₁ - t_lo % 3))
    (hend : minSum Lc (f₀ - 3 - t_hi / 3) + (3 - t_hi % 3) ≤ t_hi) :
    (∃ d₀, f₀ ≤ d₀ ∧ d₀ ≤ f₀ + remS ∧ d₀ % 3 ≠ 0 ∧ d₀ / 3 ≤ mB ∧ d₀ / 3 ≤ f₀ - 3 ∧
      f₀ - 3 - d₀ / 3 ≤ Lc.length ∧
      minSum Lc (f₀ - 3 - d₀ / 3) + (3 - d₀ % 3) ≤ d₀ ∧
      d₀ ≤ maxSum Lc (f₀ - 3 - d₀ / 3) + (V₁ - d₀ % 3)) ∨
    (∃ k, f₀ ≤ 3 * k - 1 ∧ 3 * k + 1 ≤ f₀ + remS ∧ k ≤ mB ∧ k ≤ f₀ - 3 ∧
      f₀ - 3 - k + 1 ≤ Lc.length ∧
      3 * k - 1 ≤ minSum Lc (f₀ - 3 - k + 1) ∧
      maxSum Lc (f₀ - 3 - k) + (V₁ - 1) < 3 * k + 1) := by
  classical
  let P : ℕ → Prop := fun t =>
    t_lo ≤ t ∧ t % 3 ≠ 0 ∧ t / 3 ≤ min mB (f₀ - 3) ∧
    minSum Lc (f₀ - 3 - t / 3) + (3 - t % 3) ≤ t
  have hex : ∃ t, P t := ⟨t_hi, ht_le, hhi_m, hkb_hi, hend⟩
  set t := Nat.find hex
  have htP : P t := Nat.find_spec hex
  have ht_le_hi : t ≤ t_hi := Nat.find_min' hex ⟨ht_le, hhi_m, hkb_hi, hend⟩
  have ht_kb_lo : f₀ - 3 - t / 3 ≤ Lc.length := by clear * - hkb_lo htP; omega
  have ht_kb_mB : t / 3 ≤ mB := le_trans htP.2.2.1 (min_le_left _ _)
  have ht_kb_K : t / 3 ≤ f₀ - 3 := le_trans htP.2.2.1 (min_le_right _ _)
  by_cases hwin : t ≤ maxSum Lc (f₀ - 3 - t / 3) + (V₁ - t % 3)
  · exact Or.inl ⟨t, le_trans hlo_f htP.1, le_trans ht_le_hi hhi_sA, htP.2.1,
      ht_kb_mB, ht_kb_K, ht_kb_lo, htP.2.2.2, hwin⟩
  · have ht_gt : t_lo < t := lt_of_le_of_ne htP.1 (fun he => hwin (he ▸ hstart))
    have hmod : t % 3 = 1 ∨ t % 3 = 2 := by have := htP.2.1; omega
    rcases hmod with hm1 | hm2
    · -- t = 3*k + 1: look at t' = t - 2 = 3*k - 1!
      set k := t / 3
      have ht_eq : t = 3 * k + 1 := by omega
      have ht'_ge : t_lo ≤ t - 2 := by clear * - ht_gt hm1 hlo_m; omega
      have hnotP : ¬ P (t - 2) := Nat.find_min hex (by clear * - ht_gt hlo_f hf₀4; omega)
      have ht'_mod : (t - 2) % 3 = 2 := by clear * - ht_eq ht_gt hlo_f hf₀4; omega
      have ht'_div : (t - 2) / 3 = k - 1 := by clear * - ht_eq ht_gt hlo_f hf₀4; omega
      have hk1 : 1 ≤ k := by clear * - ht_eq ht_gt hlo_f hf₀4; omega
      have hfail : t - 2 < minSum Lc (f₀ - 3 - (k - 1)) + 1 := by
        by_contra hle; apply hnotP
        refine ⟨ht'_ge, by omega, by clear * - ht'_div htP hk1; omega, ?_⟩
        rw [ht'_div, ht'_mod]; omega
      have hkc_eq : f₀ - 3 - (k - 1) = f₀ - 3 - k + 1 := by clear * - ht_kb_K hk1; omega
      have hkc_le : f₀ - 3 - k + 1 ≤ Lc.length := by clear * - hkb_lo ht'_ge ht'_div hkc_eq; omega
      exact Or.inr ⟨k, by clear * - hlo_f ht'_ge ht_eq; omega, by clear * - ht_le_hi hhi_sA ht_eq; omega,
        ht_kb_mB, ht_kb_K, hkc_le, by rw [← hkc_eq]; clear * - hfail ht_eq; omega,
        by rw [hm1] at hwin; clear * - hwin ht_eq; omega⟩
    · -- t = 3*k + 2: t' = t - 1 = 3*k + 1 gives immediate contradiction!
      exfalso
      have ht'_ge : t_lo ≤ t - 1 := by clear * - ht_gt; omega
      have hnotP : ¬ P (t - 1) := Nat.find_min hex (by clear * - ht_gt hlo_f hf₀4; omega)
      have ht'_mod : (t - 1) % 3 = 1 := by clear * - hm2 ht_gt hlo_f hf₀4; omega
      have ht'_div : (t - 1) / 3 = t / 3 := by clear * - hm2 ht_gt hlo_f hf₀4; omega
      have hfail : t - 1 < minSum Lc (f₀ - 3 - t / 3) + 2 := by
        by_contra hle; apply hnotP
        refine ⟨ht'_ge, by omega, by rw [ht'_div]; exact htP.2.2.1, ?_⟩
        rw [ht'_div, ht'_mod]; omega
      have hmm := minSum_le_maxSum hsc ht_kb_lo
      rw [hm2] at hwin; clear * - hfail hmm hwin hV4; omega

/-- Corollary: if `Lc = []` or `Lc[0] ≤ V₁ - 3`, `h4_const3_oB0_find` NEVER jumps! -/
private lemma h4_const3_oB0_nojump {f₀ remS mB V₁ t_lo t_hi : ℕ} {Lc : List ℕ}
    (hf₀4 : 4 ≤ f₀) (hV4 : 4 ≤ V₁) (hsc : Lc.Pairwise (· ≤ ·))
    (hhead : ∀ h : 0 < Lc.length, Lc[0]'h ≤ V₁ - 3)
    (hlo_f : f₀ ≤ t_lo) (hhi_sA : t_hi ≤ f₀ + remS) (ht_le : t_lo ≤ t_hi)
    (hlo_m : t_lo % 3 ≠ 0) (hhi_m : t_hi % 3 ≠ 0)
    (hkb_lo : f₀ - 3 ≤ t_lo / 3 + Lc.length)
    (hkb_hi : t_hi / 3 ≤ min mB (f₀ - 3))
    (hstart : t_lo ≤ maxSum Lc (f₀ - 3 - t_lo / 3) + (V₁ - t_lo % 3))
    (hend : minSum Lc (f₀ - 3 - t_hi / 3) + (3 - t_hi % 3) ≤ t_hi) :
    ∃ d₀, f₀ ≤ d₀ ∧ d₀ ≤ f₀ + remS ∧ d₀ % 3 ≠ 0 ∧ d₀ / 3 ≤ mB ∧ d₀ / 3 ≤ f₀ - 3 ∧
      f₀ - 3 - d₀ / 3 ≤ Lc.length ∧
      minSum Lc (f₀ - 3 - d₀ / 3) + (3 - d₀ % 3) ≤ d₀ ∧
      d₀ ≤ maxSum Lc (f₀ - 3 - d₀ / 3) + (V₁ - d₀ % 3) := by
  rcases h4_const3_oB0_find hf₀4 hV4 hsc hlo_f hhi_sA ht_le hlo_m hhi_m hkb_lo hkb_hi hstart hend with
    h | ⟨k, _, _, _, _, hkc_le, hms_ge, hMs_lt⟩
  · exact h
  · exfalso
    rcases List.exists_cons_of_ne_nil (l := Lc) (by intro h; simp [h] at hkc_le) with ⟨a, rest, hLc⟩
    have ha_le : a ≤ V₁ - 3 := by
      have := hhead (by rw [hLc]; simp)
      simpa [hLc] using this
    have hstep := h4_minSum_succ_le_head_add_maxSum a rest (k := f₀ - 3 - k) (hLc ▸ hsc) (by rw [hLc] at hkc_le; simp at hkc_le; omega)
    rw [← hLc] at hstep; clear * - hstep ha_le hms_ge hMs_lt hV4; omega

/-- Helper: exact `h4_gc_master_f3` for `Sub 3.2` when `W₁ = W₂ = 3, V₁ = V₂ = 5, 5 ≤ q, Lc2.sum + 4 < p`
    using the exact algebraic identity `Lc2.sum - Lc2.length = Lb.length + sA - 2`. -/
private lemma h4_sub3_35_peel2_lowLc
    {d p q sA oC : ℕ} {Lb Lc2 Lc : List ℕ}
    (hq5 : 5 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hsA1 : 1 ≤ sA) (hd_eq : p + q + 3 + sA = d)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_p : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ 3) (hLc2_p : ∀ y ∈ Lc2, 2 ≤ y ∧ y ≤ 5)
    (hLc_def : Lc = List.replicate oC 1 ++ Lc2)
    (h2_Lb : 2 ∈ Lb) (hLb_ne : 1 ≤ Lb.length) (hLc2_ne : 1 ≤ Lc2.length)
    (hgb : maxGapOk (3 - 2) Lb) (hgc : maxGapOk (5 - 2) Lc)
    (hcard : Lb.length + Lc.length + 1 = p + q - 6)
    (hbsum : Lb.sum + 8 = d) (hcsum : Lc.sum + 12 = d)
    (hlow : Lc2.sum + 4 < p) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = 3 ::ₘ 3 ::ₘ ((Lb : Multiset ℕ) + {2} + Multiset.replicate 0 1) ∧
      fullCycleType z = 5 ::ₘ 5 ::ₘ ((Lc : Multiset ℕ) + {1} + Multiset.replicate 1 1) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLc_len : Lc.length = oC + Lc2.length := by rw [hLc_def]; simp
  have hLc_sum : Lc.sum = oC + Lc2.sum := by rw [hLc_def]; simp
  have hb1 : ∀ x ∈ Lb, 1 ≤ x := fun x hx => le_trans (by decide) (hLb_p x hx).1
  have hble : ∀ x ∈ Lb, x ≤ 3 := fun x hx => (hLb_p x hx).2
  have hc1 : ∀ y ∈ Lc, 1 ≤ y := fun y hy => by
    rw [hLc_def] at hy; rcases List.mem_append.mp hy with h | h
    · rw [List.eq_of_mem_replicate h]
    · exact le_trans (by decide) (hLc2_p y h).1
  have hcle : ∀ y ∈ Lc, y ≤ 5 := fun y hy => by
    rw [hLc_def] at hy; rcases List.mem_append.mp hy with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · exact (hLc2_p y h).2
  have hdiff_id : Lc2.sum - Lc2.length = Lb.length + sA - 2 := by
    have hge : 2 * Lc2.length ≤ Lc2.sum := list_sum_ge_two_len (fun y hy => (hLc2_p y hy).1)
    clear * - hcard hbsum hcsum hLc_len hLc_sum hd_eq hge; omega
  have hoC_ge : p - 4 - Lc2.sum ≤ oC := by
    clear * - hcsum hLc_sum hd_eq hq5 hsA1 hlow; omega
  -- Exact bound on gcMinK Lc 5 p: taking Lc2 + (p - 4 - Lc2.sum) ones has sum p - 4!
  have hkC_le : gcMinK Lc 5 p ≤ p - 2 - Lb.length - sA := by
    set k := Lc2.length + (p - 4 - Lc2.sum)
    have hk_le : k ≤ Lc.length := by clear * - hLc_len hoC_ge; omega
    have hdrop : Lc.drop (Lc.length - k) = List.replicate (p - 4 - Lc2.sum) 1 ++ Lc2 := by
      have h1 : Lc.length - k = oC - (p - 4 - Lc2.sum) := by clear * - hLc_len hoC_ge; omega
      rw [h1, hLc_def, List.drop_append, List.drop_replicate,
        show oC - (oC - (p - 4 - Lc2.sum)) = p - 4 - Lc2.sum by clear * - hoC_ge; omega,
        show oC - (p - 4 - Lc2.sum) - (List.replicate oC 1).length = 0 by simp, List.drop_zero]
    have hmax_k : maxSum Lc k = p - 4 := by
      unfold maxSum; rw [hdrop]; simp; clear * - hlow; omega
    have hspec := gcMinK_spec (L := Lc) (w := 5) (t := p) (by clear * - hcsum hd_eq hq5 hsA1; omega)
    have hle_k : gcMinK Lc 5 p ≤ k := by
      by_contra hlt; have := hspec.2.2 k (by omega); rw [hmax_k] at this; omega
    have hk_eq : k = p - 2 - Lb.length - sA := by
      have hge : 2 * Lc2.length ≤ Lc2.sum := list_sum_ge_two_len (fun y hy => (hLc2_p y hy).1)
      clear * - hdiff_id hlow hge hLb_ne hsA1; omega
    omega
  -- Exact bound on gcMinK Lb 3 p <= Lb.length - 1 (since Lb[0] = 2 and Lb.sum = d - 8 >= p)!
  have hkB_le : gcMinK Lb 3 p ≤ Lb.length - 1 := by
    rcases List.exists_cons_of_ne_nil (l := Lb) (by intro h; simp [h] at hLb_ne) with ⟨a, rest, hLb⟩
    have ha2 : a = 2 := by
      have hge := (hLb_p a (by rw [hLb]; exact List.mem_cons_self ..)).1
      rcases List.mem_cons.mp (hLb ▸ h2_Lb) with rfl | hm
      · rfl
      · have := (List.pairwise_cons.mp (hLb ▸ hsb)).1 2 hm; omega
    have hmax_m1 : maxSum Lb (Lb.length - 1) = Lb.sum - 2 := by
      unfold maxSum; rw [hLb, ha2]; simp
    have hspec := gcMinK_spec (L := Lb) (w := 3) (t := p) (by clear * - hbsum hd_eq hq5 hsA1; omega)
    by_contra hlt; have := hspec.2.2 (Lb.length - 1) (by omega)
    rw [hmax_m1] at this; clear * - this hbsum hd_eq hq5 hsA1; omega
  have hlo_str : gcMinK Lb 3 p + gcMinK Lc 5 p < p - 3 := by
    have hge : 2 * Lc2.length ≤ Lc2.sum := list_sum_ge_two_len (fun y hy => (hLc2_p y hy).1)
    clear * - hkB_le hkC_le hLb_ne hsA1 hdiff_id hlow hLc2_ne hge; omega
  -- Upper bound at d_hi = p + sA via h4_hi_of_dual!
  set d_hi := p + sA
  have hdhi_b : d_hi ≤ Lb.sum + 2 := by clear * - hbsum hd_eq hq5; omega
  have hdhi_c : d_hi ≤ Lc.sum + 4 := by clear * - hcsum hd_eq hq5; omega
  have htb_eq : Lb.sum + 3 - d_hi = q - 2 := by clear * - hbsum hd_eq hq5; omega
  have htc_eq : Lc.sum + 5 - d_hi = q - 4 := by clear * - hcsum hd_eq hq5; omega
  have hdual_b : gcMinK Lb 3 (q - 2) ≤ (q - 3) / 2 := by
    by_cases hk0 : gcMinK Lb 3 (q - 2) = 0
    · omega
    · have h2b := gcMinK_ge2_bound (L := Lb) (w := 3) (t := q - 2) (fun x hx => (hLb_p x hx).1)
        (by decide) (by clear * - hbsum hd_eq hqp hp7 hsA1; omega) (by omega)
      clear * - h2b hq5; omega
  have hdual_ok :
      gcMinK Lb 3 (Lb.sum + 3 - d_hi) + gcMinK Lc 5 (Lc.sum + 5 - d_hi) ≤ Lb.length + Lc.length - (p - 3) ∧
      (gcMinK Lb 3 (Lb.sum + 3 - d_hi) + gcMinK Lc 5 (Lc.sum + 5 - d_hi) = Lb.length + Lc.length - (p - 3) →
        Lb.sum + 3 - d_hi < maxSum Lb (gcMinK Lb 3 (Lb.sum + 3 - d_hi)) + 2 ∨
        Lc.sum + 5 - d_hi < maxSum Lc (gcMinK Lc 5 (Lc.sum + 5 - d_hi)) + 4) := by
    rw [htb_eq, htc_eq]
    by_cases hq8 : q ≤ 8
    · have h0c : gcMinK Lc 5 (q - 4) = 0 := by
        have hspec := gcMinK_spec (L := Lc) (w := 5) (t := q - 4) (by clear * - hcsum hd_eq hqp hp7 hq5; omega)
        by_contra hne; have := hspec.2.2 0 (by omega); simp [maxSum] at this; omega
      refine ⟨by clear * - hdual_b h0c hcard hq5 hq8 hp7; omega, fun he => Or.inr ?_⟩
      rw [h0c]; simp only [maxSum, Nat.sub_zero, List.drop_length, List.sum_nil]
      clear * - hdual_b h0c hcard hq5 hq8 hp7 he; omega
    · have hlt : gcMinK Lb 3 (q - 2) + gcMinK Lc 5 (q - 4) < Lb.length + Lc.length - (p - 3) := by
        have hspecC := gcMinK_spec (L := Lc) (w := 5) (t := q - 4) (by clear * - hcsum hd_eq hqp hp7 hq5; omega)
        by_cases hle8 : Lc2.sum ≤ q - 8
        · set k := Lc2.length + (q - 8 - Lc2.sum)
          have hoC_q : q - 8 - Lc2.sum ≤ oC := by clear * - hcsum hLc_sum hd_eq hp7 hsA1 hq8 hle8; omega
          have hdrop : Lc.drop (Lc.length - k) = List.replicate (q - 8 - Lc2.sum) 1 ++ Lc2 := by
            have h1 : Lc.length - k = oC - (q - 8 - Lc2.sum) := by clear * - hLc_len hoC_q; omega
            rw [h1, hLc_def, List.drop_append, List.drop_replicate,
              show oC - (oC - (q - 8 - Lc2.sum)) = q - 8 - Lc2.sum by clear * - hoC_q; omega,
              show oC - (q - 8 - Lc2.sum) - (List.replicate oC 1).length = 0 by simp, List.drop_zero]
          have hmax_k : maxSum Lc k = q - 8 := by unfold maxSum; rw [hdrop]; simp; clear * - hle8; omega
          have hkC_le' : gcMinK Lc 5 (q - 4) ≤ k := by
            by_contra hgt; have := hspecC.2.2 k (by omega); rw [hmax_k] at this; omega
          have hspecB := gcMinK_spec (L := Lb) (w := 3) (t := q - 2) (by clear * - hbsum hd_eq hqp hp7 hsA1; omega)
          have hge2 : 2 * Lc2.length ≤ Lc2.sum := list_sum_ge_two_len (fun y hy => (hLc2_p y hy).1)
          have hkB_len : gcMinK Lb 3 (q - 2) ≤ Lb.length := hspecB.1
          clear * - hkB_len hkC_le' hdiff_id hge2 hle8 hLc2_ne hsA1 hcard hp7 hq8; omega
        · set k := min Lc2.length ((q - 7) / 2)
          have hk_L2 : k ≤ Lc2.length := min_le_left _ _
          have hdrop : Lc.drop (Lc.length - k) = Lc2.drop (Lc2.length - k) := by
            have h1 : Lc.length - k = oC + (Lc2.length - k) := by clear * - hLc_len hk_L2; omega
            rw [h1, hLc_def, List.drop_append, List.length_replicate,
              List.drop_eq_nil_of_le (by simp), List.nil_append]
            congr 1; omega
          have hmax_ge : q - 8 ≤ maxSum Lc k := by
            unfold maxSum; rw [hdrop]
            by_cases hL2 : Lc2.length ≤ (q - 7) / 2
            · have hk_eq : k = Lc2.length := Nat.min_eq_left hL2
              rw [hk_eq, Nat.sub_self, List.drop_zero]; clear * - hle8; omega
            · have hk_eq : k = (q - 7) / 2 := Nat.min_eq_right (by omega)
              have hge := h4_list_sum_ge_mul (Lc2.drop (Lc2.length - k)) (M := 2)
                (fun y hy => (hLc2_p y (List.mem_of_mem_drop hy)).1)
              rw [List.length_drop, Nat.sub_sub_self hk_L2, hk_eq] at hge
              rw [hk_eq]; clear * - hge hq8; omega
          have hkC_le' : gcMinK Lc 5 (q - 4) ≤ (q - 7) / 2 := by
            have hk_le' : gcMinK Lc 5 (q - 4) ≤ k := by
              by_contra hgt; have := hspecC.2.2 k (by omega); omega
            exact le_trans hk_le' (min_le_right _ _)
          clear * - hdual_b hkC_le' hcard hq8 hp7; omega
      exact ⟨le_of_lt hlt, fun he => absurd he (ne_of_lt hlt)⟩
  have hhi := h4_hi_of_dual (Lb := Lb) (Lc := Lc) (W₁ := 3) (V₁ := 5) (d_hi := d_hi) (target := p - 3)
    le_rfl (by decide) (by omega) hdhi_b hdhi_c (by clear * - hcard hq5; omega)
    hdual_ok.1 hdual_ok.2
  have ht2 : HasMultiTreeEdgeAt 3 (1 ::ₘ ({2} : Multiset ℕ)) (2 ::ₘ ({1} : Multiset ℕ)) 1 2 :=
    by simpa using h4_edgeAt_x1 (w₂ := 1) (x := 2) le_rfl le_rfl
  exact h4_gc_master_f3 (d := d) (f₀ := p) (f₁ := q) (sA := sA) (d₂ := 3)
    (W₁ := 3) (W₂ := 3) (V₁ := 5) (V₂ := 5) (w₂ := 1) (v₂ := 2) (rB := 0) (rC := 1) (d_hi := d_hi)
    (B₂' := {2}) (C₂' := {1}) (Lb := Lb) (Lc := Lc)
    (by omega) (by omega) le_rfl (by omega) hd_eq (by simp) (by simp) (by simp) ht2
    (by decide) (by decide) (by decide) le_rfl (by decide) (by decide)
    hsb hsc hb1 hc1 hble hcle hgb hgc ⟨2, h2_Lb, by decide⟩
    ⟨1, by rw [hLc_def]; exact List.mem_append.mpr (Or.inl (List.mem_replicate.mpr ⟨by clear * - hoC_ge hlow; omega, rfl⟩)), by decide⟩
    (Or.inr ⟨1, by rw [hLc_def]; exact List.mem_append.mpr (Or.inl (List.mem_replicate.mpr ⟨by clear * - hoC_ge hlow; omega, rfl⟩)), by decide⟩)
    (by clear * - hcard; omega) (by simp; omega) (by simp; omega) (Or.inl le_rfl)
    (by dsimp only [d_hi]; omega) (by dsimp only [d_hi]; omega) hdhi_b hdhi_c
    (le_of_lt hlo_str) hhi.1 (fun he => absurd he (ne_of_lt hlo_str))
    (fun he => (hhi.2 he).elim Or.inl (fun h => Or.inr (Or.inl h)))

/-- `Sub 3`, Case 3.2-corner: `W₁ = W₂ = 3, V₁ = V₂ = 5, q = 4, 2 ∈ Lb2`.
    If `2 ≤ Lb2.count 2`: 15-line `h4_M1_f3` (`B₂ = {2, 2}, C₂ = {1}`);
    else `Lb2 = 2 :: [3^m]` (`m ≥ 2`): peel `3` (`w₂ = 1, v₂ = 3, d₂ = 4, rC = 1`). -/
private lemma h4_sub3_W3_has2_35q4
    {d p sA sC : ℕ} {a b c : Multiset ℕ} {Lb2 Lc2 : List ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (hp7 : 7 ≤ p) (hd_eq : p + 4 + 3 + sA = d)
    (ha_eq : a = p ::ₘ 4 ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hbc_card : b.card + c.card = p + 4)
    (hb_eq : b = 3 ::ₘ 3 ::ₘ (Lb2 : Multiset ℕ))
    (hc_eq : c = 5 ::ₘ 5 ::ₘ ((Lc2 : Multiset ℕ) + Multiset.replicate sC 1))
    (hsb2 : Lb2.Pairwise (· ≤ ·)) (hsc2 : Lc2.Pairwise (· ≤ ·))
    (hLb2_p : ∀ x ∈ Lb2, 2 ≤ x ∧ x ≤ 3) (hLc2_p : ∀ y ∈ Lc2, 2 ≤ y ∧ y ≤ 5)
    (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA) (h2b : 2 ∈ Lb2) (_hLb2_ge2 : 2 ≤ Lb2.length) (hLc2_ne : 1 ≤ Lc2.length)
    (_hnot_c1_c : ¬ ∀ y ∈ c, y = 1 ∨ y = 5)
    (hnot_sp1 : ¬ ((∀ x ∈ b, x = 1 ∨ x = 3 ∨ x = 2) ∧ (∀ y ∈ c, y = 1 ∨ y = 5 ∨ y = 4))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB_card : b.card = 2 + Lb2.length := by rw [hb_eq]; simp; omega
  have hC_card : c.card = 2 + Lc2.length + sC := by rw [hc_eq]; simp; omega
  have hB_sum : 6 + Lb2.sum = d := by have := hb.2.1; rw [hb_eq] at this; simp at this; omega
  have hC_sum : 10 + Lc2.sum + sC = d := by have := hc.2.1; rw [hc_eq] at this; simp at this; omega
  rcases List.exists_cons_of_ne_nil (l := Lb2) (by intro h; simp [h] at h2b) with ⟨x0, rest, hLb⟩
  have hx0 : x0 = 2 := by
    have hge := (hLb2_p x0 (by rw [hLb]; exact List.mem_cons_self ..)).1
    rcases List.mem_cons.mp (hLb ▸ h2b) with rfl | hm
    · rfl
    · have := (List.pairwise_cons.mp (hLb ▸ hsb2)).1 2 hm; omega
  subst hx0
  by_cases h2r : 2 ∈ rest
  · -- Closed-form `h4_M1_f3` with `B₂ = {2, 2}, C₂ = {1}`!
    have hrest_s : rest.Pairwise (· ≤ ·) := (List.pairwise_cons.mp (hLb ▸ hsb2)).2
    rcases sorted_erase_props hrest_s h2r with ⟨_, hcoe', hlen', hsum', hmem'⟩
    set B₀ : Multiset ℕ := (rest.erase 2 : Multiset ℕ)
    set C₀ : Multiset ℕ := (Lc2 : Multiset ℕ) + Multiset.replicate (sC - 1) 1
    set B₂ : Multiset ℕ := 2 ::ₘ {2}
    set C₂ : Multiset ℕ := {1}
    have hsB₀ : B₀.sum = d - 10 := by
      rw [hLb] at hB_sum; simp at hB_sum; simp only [B₀, Multiset.sum_coe]; clear * - hB_sum hsum'; omega
    have hsC₀ : C₀.sum = d - 11 := by
      simp only [C₀, Multiset.sum_add, Multiset.sum_coe, Multiset.sum_replicate, smul_eq_mul]; clear * - hC_sum hsC2; omega
    have hax_eq : p ::ₘ 3 ::ₘ 4 ::ₘ Multiset.replicate sA 1 = a := by
      rw [ha_eq]; exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons]; ac_rfl
    have hres := h4_M1_f3 (d := d) (f₀ := p) (f₂ := 4) (sA := sA)
      (W₁ := 3) (W₂ := 3) (V₁ := 5) (V₂ := 5)
      (lo₀ := max (max p (max (B₀.sum + 1) (C₀.sum + 1))) ((B₀.sum + C₀.sum + 4) / 2))
      (hi₀ := min (min (B₀.sum + 3 - 1) (C₀.sum + 5 - 1)) ((B₀.sum + C₀.sum + 3 + 5 - 3) / 2))
      (lo₂ := max (max 4 (max (B₂.sum + 1) (C₂.sum + 1))) ((B₂.sum + C₂.sum + 4) / 2))
      (hi₂ := min (min (B₂.sum + 3 - 1) (C₂.sum + 5 - 1)) ((B₂.sum + C₂.sum + 3 + 5 - 3) / 2))
      (B₀ := B₀) (B₂ := B₂) (C₀ := C₀) (C₂ := C₂)
      (by omega) le_rfl hd_eq
      (fun x hx => le_trans (by decide) (hLb2_p x (by rw [hLb]; exact List.mem_cons_of_mem _ (hmem' x (Multiset.mem_coe.mp hx)))).1)
      (fun x hx => by simp only [B₂, Multiset.mem_cons, Multiset.mem_singleton] at hx; rcases hx with rfl | rfl <;> decide)
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h
        · exact le_trans (by decide) (hLc2_p y (Multiset.mem_coe.mp h)).1
        · rw [Multiset.eq_of_mem_replicate h])
      (fun y hy => by rw [Multiset.mem_singleton.mp hy])
      (Or.inr (Multiset.mem_singleton_self 1))
      (by simp only [B₀, C₀, Multiset.card_add, Multiset.coe_card, Multiset.card_replicate]
          rw [hLb] at hB_card; simp at hB_card; clear * - hB_card hC_card hbc_card hlen' hsC2 hp7; omega)
      (by simp [B₂, C₂])
      (by rw [hsB₀]; simp [B₂]; clear * - hd_eq hp7 hsA1; omega)
      (by rw [hsC₀]; simp [C₂]; clear * - hd_eq hp7 hsA1; omega)
      (by rw [hsB₀, hsC₀]; clear * - hd_eq hp7 hsA1; omega)
      rfl rfl rfl rfl
      (by rw [hsB₀, hsC₀]; clear * - hd_eq hp7 hsA1; omega)
      (by simp [B₂, C₂])
      (by rw [hsB₀, hsC₀]; simp [B₂, C₂]; clear * - hd_eq hp7 hsA1; omega)
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, hfx.trans hax_eq, ?_, ?_, hxyz, htr⟩
    · rw [hfy, hb_eq, hLb, multiset_coe_cons_eq, hcoe']; simp only [B₀, B₂]
      exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons, Multiset.count_add, Multiset.count_singleton]; ac_rfl
    · rw [hfz, hc_eq]; simp only [C₀, C₂]; congr 1; congr 1
      have hrep : Multiset.replicate (sC - 1) 1 + {1} = Multiset.replicate sC 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [← hrep]; exact Multiset.ext.mpr fun t => by simp only [Multiset.count_add]; ac_rfl
  · -- `2 ∉ rest`, so `rest = [3^m]` (`m ≥ 2` since `d ≥ 15`)! Peel one `3` (`w₂ = 1, v₂ = 3, d₂ = 4, rC = 1`)!
    have hall3 : ∀ x ∈ rest, x = 3 := fun x hx => by
      have hp := hLb2_p x (by rw [hLb]; exact List.mem_cons_of_mem _ hx)
      have hne2 : x ≠ 2 := fun h => h2r (h ▸ hx)
      omega
    have hrest_ge2 : 2 ≤ rest.length := by
      have hrest_eq := h4_list_eq_replicate_of_all_eq hall3
      rw [hLb, hrest_eq] at hB_sum; simp at hB_sum; clear * - hB_sum hd_eq hp7 hsA1; omega
    rcases List.exists_cons_of_ne_nil (l := rest) (by intro h; simp [h] at hrest_ge2) with ⟨y0, rest', hR⟩
    have hy0 : y0 = 3 := hall3 y0 (by rw [hR]; exact List.mem_cons_self ..)
    subst hy0
    set Lb' : List ℕ := 2 :: rest'
    set Lc : List ℕ := List.replicate (sC - 2) 1 ++ Lc2
    have hLb'_s : Lb'.Pairwise (· ≤ ·) := List.pairwise_cons.mpr
      ⟨fun x hx => by have := hall3 x (by rw [hR]; exact List.mem_cons_of_mem _ hx); omega,
       (List.pairwise_cons.mp (hR ▸ (List.pairwise_cons.mp (hLb ▸ hsb2)).2)).2⟩
    have hLb'_p : ∀ x ∈ Lb', 2 ≤ x ∧ x ≤ 3 := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | h
      · decide
      · have := hall3 x (by rw [hR]; exact List.mem_cons_of_mem _ h); omega
    have hsc : Lc.Pairwise (· ≤ ·) := List.pairwise_append.mpr
      ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), hsc2, fun x hx y hy => by
        rw [List.eq_of_mem_replicate hx]; have := (hLc2_p y hy).1; omega⟩
    have hc1 : ∀ y ∈ Lc, 1 ≤ y := fun y hy => by
      rcases List.mem_append.mp hy with h | h
      · rw [List.eq_of_mem_replicate h]
      · exact le_trans (by decide) (hLc2_p y h).1
    have hcle : ∀ y ∈ Lc, y ≤ 5 := fun y hy => by
      rcases List.mem_append.mp hy with h | h
      · rw [List.eq_of_mem_replicate h]; decide
      · exact (hLc2_p y h).2
    have hsp2_c : ∃ y ∈ Lc2, y + 2 ≤ 5 := by
      by_contra hno; push Not at hno; apply hnot_sp1
      refine ⟨fun x hxb => ?_, fun y hyc => ?_⟩
      · rw [hb_eq] at hxb
        rcases Multiset.mem_cons.mp hxb with rfl | h1
        · exact Or.inr (Or.inl rfl)
        · rcases Multiset.mem_cons.mp h1 with rfl | h2
          · exact Or.inr (Or.inl rfl)
          · have := hLb2_p x (Multiset.mem_coe.mp h2); omega
      · rw [hc_eq] at hyc
        rcases Multiset.mem_cons.mp hyc with rfl | h1
        · exact Or.inr (Or.inl rfl)
        · rcases Multiset.mem_cons.mp h1 with rfl | h2
          · exact Or.inr (Or.inl rfl)
          · rcases Multiset.mem_add.mp h2 with h3 | h3
            · have hm := Multiset.mem_coe.mp h3; have := hno y hm; have := (hLc2_p y hm).2; omega
            · exact Or.inl (Multiset.eq_of_mem_replicate h3)
    have hgb : maxGapOk (3 - 2) Lb' := maxGapOk_of_not_const1 (by decide) hLb'_s
      (fun x hx => le_trans (by decide) (hLb'_p x hx).1) (fun x hx => (hLb'_p x hx).2)
      (fun hall => by rcases hall 2 (List.mem_cons_self ..) with h | h <;> omega)
    have hgc : maxGapOk (5 - 2) Lc :=
      maxGapOk_of_not_const1 (by decide) hsc hc1 hcle (fun hall => by
        rcases hsp2_c with ⟨y, hy, hle⟩
        rcases hall y (List.mem_append.mpr (Or.inr hy)) with h1 | h5
        · have := (hLc2_p y hy).1; omega
        · omega)
    have hLb'_sum : Lb'.sum + 3 = Lb2.sum := by simp [Lb', hLb, hR]; omega
    have hLb'_len : Lb'.length + 1 = Lb2.length := by simp [Lb', hLb, hR]
    have hLc_sum : Lc.sum = (sC - 2) + Lc2.sum := by simp [Lc]
    have hLc_len : Lc.length = (sC - 2) + Lc2.length := by simp [Lc]
    have hLb'_filt : Lb'.filter (fun x => decide (2 ≤ x)) = Lb' :=
      List.filter_eq_self.mpr (fun x hx => decide_eq_true (hLb'_p x hx).1)
    have hLc_filt : Lc.filter (fun y => decide (2 ≤ y)) = Lc2 := by
      simp only [Lc, List.filter_append]
      rw [List.filter_eq_nil_iff.mpr (fun y hy => by rw [List.eq_of_mem_replicate hy]; decide), List.nil_append]
      exact List.filter_eq_self.mpr (fun y hy => decide_eq_true (hLc2_p y hy).1)
    have hB_out : 3 ::ₘ 3 ::ₘ ((Lb' : Multiset ℕ) + {3} + Multiset.replicate 0 1) = b := by
      rw [hb_eq, hLb, hR, Multiset.replicate_zero, add_zero]; simp only [Lb', multiset_coe_cons_eq]
      exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons, Multiset.count_add, Multiset.count_singleton]; ac_rfl
    have hC_out : 5 ::ₘ 5 ::ₘ ((Lc : Multiset ℕ) + {1} + Multiset.replicate 1 1) = c := by
      rw [hc_eq]; congr 1; congr 1
      simp only [Lc, ← Multiset.coe_add, Multiset.coe_replicate]
      have hrep : Multiset.replicate (sC - 2) 1 + {1} + Multiset.replicate 1 1 = Multiset.replicate sC 1 := by
        rw [← Multiset.replicate_one 1, ← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1; omega
      rw [← hrep]; exact Multiset.ext.mpr fun t => by simp only [Multiset.count_add]; ac_rfl
    have ht2 : HasMultiTreeEdgeAt 4 (1 ::ₘ ({3} : Multiset ℕ)) (3 ::ₘ ({1} : Multiset ℕ)) 1 3 :=
      by simpa using h4_edgeAt_x1 (w₂ := 1) (x := 3) le_rfl (by decide)
    have hres := h4_gc_super_f3_78_gen (d := d) (p := p) (q := 4) (sA := sA) (d₂ := 4)
      (W₁ := 3) (W₂ := 3) (V₁ := 5) (V₂ := 5) (w₂ := 1) (v₂ := 3) (rB := 0) (rC := 1)
      (B₂' := {3}) (C₂' := {1}) (Lb := Lb') (Lc := Lc)
      le_rfl (by omega) hp7 (by decide) (by omega) hd_eq (by simp) (by simp) (by simp) ht2
      le_rfl (by decide) (by decide) (by decide) (by decide)
      le_rfl (by decide) (by decide) (by decide) le_rfl le_rfl le_rfl
      (fun _ => by decide) (fun _ _ => ⟨fun h => by omega, fun h => by decide⟩)
      (by decide) (by decide)
      hLb'_s hsc (fun x hx => le_trans (by decide) (hLb'_p x hx).1) hc1
      (fun x hx => (hLb'_p x hx).2) hcle hgb hgc
      ⟨2, List.mem_cons_self .., by decide⟩
      (by rcases hsp2_c with ⟨y, hy, hle⟩; exact ⟨y, List.mem_append.mpr (Or.inr hy), by omega⟩)
      (Or.inr (by rcases hsp2_c with ⟨y, hy, hle⟩; exact ⟨y, List.mem_append.mpr (Or.inr hy), hle⟩))
      (by simp [Lb']) (by omega)
      (by clear * - hB_card hC_card hbc_card hLb'_len hLc_len hsC2 hp7; omega)
      (by simp; clear * - hB_sum hLb'_sum; omega)
      (by simp; clear * - hC_sum hLc_sum hsC2; omega)
      (Or.inl le_rfl)
      (fun _ => by rw [hLb'_filt, hLc_filt]; omega)
      (fun h => by omega) (fun _ h => by omega) (fun _ _ h => by omega)
      (fun _ => ⟨by decide, by decide⟩)
      (fun hlt => by rw [hLb'_filt] at hlt; exfalso; clear * - hlt hB_sum hLb'_sum hd_eq hsA1; omega)
    rw [← ha_eq, hB_out, hC_out] at hres; exact hres

/-- Helper: apply `h4_chain2hub_post_const1_f3` for `W₁ = 3, oB = 0` from a valid `d₀` witness. -/
private lemma h4_const3_oB0_apply
    {d f₀ f₁ sA d₂ W₂ V₁ V₂ w₂ v₂ rC mB d₀ : ℕ} {B₂' C₂' : Multiset ℕ} {Lc : List ℕ}
    (hf₀4 : 4 ≤ f₀) (hf₁3 : 3 ≤ f₁)
    (hd₂_lo : 3 ≤ d₂) (hd₂_hi : d₂ ≤ 3 + sA) (hd_eq : f₀ + f₁ + 3 + sA = d)
    (hB₂_s : w₂ + B₂'.sum = d₂) (hC₂_s : v₂ + C₂'.sum = d₂) (hcard₂ : B₂'.card + C₂'.card = 2)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂)
    (hw₂_lt : w₂ < W₂) (hv₂_lt : v₂ < V₂) (hwv₁' : 3 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hV4 : 4 ≤ V₁)
    (hsc : Lc.Pairwise (· ≤ ·)) (hc1 : ∀ y ∈ Lc, 1 ≤ y) (hgc : maxGapOk (V₁ - 2) Lc)
    (hcard : mB + Lc.length + rC = f₀ + f₁ - 6)
    (hbsum : mB * 3 + 3 + W₂ + B₂'.sum = d)
    (hcsum : Lc.sum + V₁ + V₂ + C₂'.sum + rC = d)
    (hm1_ok : 1 ≤ rC ∨ (W₂ - w₂ = 1 ∧ V₂ - v₂ = 2) ∨ (V₂ - v₂ = 1 ∧ W₂ - w₂ = 2))
    (hd₀_lo : f₀ ≤ d₀) (hd₀_hi : d₀ ≤ f₀ + (sA - (d₂ - 3))) (hd₀_mod : d₀ % 3 ≠ 0)
    (hkb_mB : d₀ / 3 ≤ mB) (hkb_K : d₀ / 3 ≤ f₀ - 3) (hkc_le : f₀ - 3 - d₀ / 3 ≤ Lc.length)
    (hmin_le : minSum Lc (f₀ - 3 - d₀ / 3) + (3 - d₀ % 3) ≤ d₀)
    (hmax_ge : d₀ ≤ maxSum Lc (f₀ - 3 - d₀ / 3) + (V₁ - d₀ % 3)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = 3 ::ₘ W₂ ::ₘ (Multiset.replicate mB 3 + Multiset.replicate 0 1 + B₂' + Multiset.replicate 0 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ ((Lc : Multiset ℕ) + C₂' + Multiset.replicate rC 1) ∧
      x * y * z = 1 ∧ Transitive x y z :=
  h4_chain2hub_post_const1_f3 (d := d) (f₀ := f₀) (f₁ := f₁) (sA := sA) (d₂ := d₂)
    (W₁ := 3) (W₂ := W₂) (V₁ := V₁) (V₂ := V₂) (w₂ := w₂) (v₂ := v₂) (rB := 0) (rC := rC)
    (mB := mB) (oB := 0) (d₀ := d₀) (kb := d₀ / 3) (a₀ := d₀ / 3) (b₀ := 0)
    (w₀ := d₀ % 3) (v_lo := 3 - d₀ % 3) (v_hi := V₁ - d₀ % 3)
    (B₂' := B₂') (C₂' := C₂') (Lc := Lc)
    hf₀4 hf₁3 hd₂_lo hd₂_hi hd_eq hB₂_s hC₂_s hcard₂ ht₂ hw₂_lt hv₂_lt hwv₁' le_rfl (by omega)
    hsc hc1 hgc (by omega) (by omega) hcsum (by simpa using hm1_ok)
    hd₀_lo hd₀_hi hkb_K hkc_le hkb_mB le_rfl (add_zero _) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hmin_le hmax_ge

/-- Helper: `const3_oB0` upper-endpoint proof for peel-2 (`d = 3*m + 8`, `f₀ + f₁ + 3 + sA = d`). -/
private lemma h4_const3_oB0_hend
    {d f₀ f₁ sA V₁ V₂ oC rC m t_lo t_hi0 t_hi : ℕ} {Lc2 Lc : List ℕ}
    (hf₀4 : 4 ≤ f₀) (hf₁4 : 4 ≤ f₁) (hd_eq : f₀ + f₁ + 3 + sA = d)
    (hB_sum : 3 * m + 8 = d) (hcsum : Lc.sum + V₁ + V₂ + 1 + rC = d)
    (hcard : m + Lc.length + rC = f₀ + f₁ - 6)
    (hLc_def : Lc = List.replicate oC 1 ++ Lc2)
    (hLc2_p : ∀ y ∈ Lc2, 2 ≤ y ∧ y ≤ V₂)
    (hV14 : 4 ≤ V₁) (hV23 : 3 ≤ V₂)
    (hrC_def : rC = if V₂ = 3 then 0 else 1)
    (ht_lo_f : f₀ ≤ t_lo) (ht_lo_kb : f₀ - 3 ≤ t_lo / 3 + Lc.length)
    (ht_hi0_eq : t_hi0 = min (f₀ + sA) (min (3 * min m (f₀ - 3) + 2) (Lc.sum + V₁ - 1)))
    (ht_hi_eq : t_hi = if t_hi0 % 3 = 0 then t_hi0 - 1 else t_hi0)
    (hle : t_lo ≤ t_hi) :
    minSum Lc (f₀ - 3 - t_hi / 3) + (3 - t_hi % 3) ≤ t_hi := by
  have hth_mod : t_hi % 3 = 1 ∨ t_hi % 3 = 2 := by
    have h4 : 4 ≤ t_hi0 := by
      have : f₀ ≤ t_hi := le_trans ht_lo_f hle
      rw [ht_hi_eq] at this; split_ifs at this <;> clear * - this hf₀4 <;> omega
    rw [ht_hi_eq]; split_ifs with h <;> clear * - h h4 <;> omega
  have hkb_le : t_hi / 3 ≤ min m (f₀ - 3) := by
    have hle1 : t_hi ≤ t_hi0 := by rw [ht_hi_eq]; split_ifs <;> omega
    have hle2 : t_hi0 ≤ 3 * min m (f₀ - 3) + 2 := ht_hi0_eq ▸ le_trans (min_le_right _ _) (min_le_left _ _)
    clear * - hle1 hle2; omega
  have hkc_le : f₀ - 3 - t_hi / 3 ≤ Lc.length := by
    have := Nat.div_le_div_right (c := 3) hle; clear * - this ht_lo_kb; omega
  by_cases hkc0 : f₀ - 3 - t_hi / 3 = 0
  · rw [hkc0]; simp only [minSum, List.take_zero, List.sum_nil, zero_add]
    have : 4 ≤ t_hi := le_trans hf₀4 (le_trans ht_lo_f hle); clear * - this hth_mod; omega
  · by_cases h_cl_Lc : t_hi0 = Lc.sum + V₁ - 1
    · have hmin_le : minSum Lc (f₀ - 3 - t_hi / 3) ≤ Lc.sum := by
        unfold minSum
        have hsp := List.take_append_drop (f₀ - 3 - t_hi / 3) Lc
        have := congrArg List.sum hsp; rw [List.sum_append] at this; omega
      have : Lc.sum + V₁ - 2 ≤ t_hi := by rw [ht_hi_eq, h_cl_Lc]; split_ifs <;> omega
      clear * - hmin_le this hV14 hth_mod; omega
    · by_cases h_cl_3m : t_hi0 = 3 * min m (f₀ - 3) + 2
      · have hth_e : t_hi = 3 * min m (f₀ - 3) + 2 := by rw [ht_hi_eq, h_cl_3m, if_neg (by omega)]
        have hkb_m : t_hi / 3 = m := by
          have : t_hi / 3 = min m (f₀ - 3) := by rw [hth_e]; omega
          clear * - this hkc0; omega
        have hcompl := minSum_add_maxSum_compl Lc hkc_le
        clear * - hcompl hcsum hB_sum hkb_m hth_e hV14 hV23 hth_mod; omega
      · have h_cl_sA : t_hi0 = f₀ + sA := by
          have h1 : t_hi0 = f₀ + sA ∨ t_hi0 = 3 * min m (f₀ - 3) + 2 ∨ t_hi0 = Lc.sum + V₁ - 1 := by
            rw [ht_hi0_eq]; omega
          rcases h1 with h | h | h
          · exact h
          · exact absurd h h_cl_3m
          · exact absurd h h_cl_Lc
        have hth_case : t_hi = f₀ + sA ∨ (t_hi = f₀ + sA - 1 ∧ t_hi % 3 = 2) := by
          rw [ht_hi_eq, h_cl_sA]; split_ifs with h
          · right; exact ⟨rfl, by clear * - h hf₀4; omega⟩
          · left; rfl
        by_cases hkc_oC : f₀ - 3 - t_hi / 3 ≤ oC
        · have htake : Lc.take (f₀ - 3 - t_hi / 3) = List.replicate (f₀ - 3 - t_hi / 3) 1 := by
            rw [hLc_def, List.take_append_of_le_length (by simp; omega), List.take_replicate, Nat.min_eq_left hkc_oC]
          have hms_eq : minSum Lc (f₀ - 3 - t_hi / 3) = f₀ - 3 - t_hi / 3 := by unfold minSum; rw [htake]; simp
          have hth_4 : f₀ ≤ t_hi := le_trans ht_lo_f hle
          rw [hms_eq]; clear * - hth_4 hth_mod hf₀4; omega
        · set k' := Lc.length - (f₀ - 3 - t_hi / 3)
          have hdrop_sub : ∀ y ∈ Lc.drop (Lc.length - k'), 2 ≤ y := fun y hy => by
            have hidx : Lc.length - k' = f₀ - 3 - t_hi / 3 := Nat.sub_sub_self hkc_le
            rw [hidx] at hy
            have hsub : Lc.drop (f₀ - 3 - t_hi / 3) = Lc2.drop (f₀ - 3 - t_hi / 3 - oC) := by
              rw [hLc_def, List.drop_append, List.length_replicate,
                List.drop_eq_nil_of_le (by simp; clear * - hkc_oC; omega), List.nil_append]
            rw [hsub] at hy; exact (hLc2_p y (List.mem_of_mem_drop hy)).1
          have hmax_2k : 2 * (Lc.length - (f₀ - 3 - t_hi / 3)) ≤ maxSum Lc (Lc.length - (f₀ - 3 - t_hi / 3)) := by
            have := h4_list_sum_ge_mul (Lc.drop (Lc.length - k')) (M := 2) hdrop_sub
            rw [List.length_drop, Nat.sub_sub_self (Nat.sub_le _ _)] at this; exact this
          have hcompl := minSum_add_maxSum_compl Lc hkc_le
          have h3kb : 3 * (t_hi / 3) + t_hi % 3 = t_hi := by omega
          rw [hrC_def] at hcsum hcard
          split_ifs at hcsum hcard with hV23e
          · rcases hth_case with h | ⟨h, hm2⟩
            · clear * - hcompl hmax_2k h3kb h hcsum hB_sum hcard hd_eq hf₀4 hf₁4 hV14 hV23 hV23e hth_mod hkb_le hkc_le; omega
            · clear * - hcompl hmax_2k h3kb h hm2 hcsum hB_sum hcard hd_eq hf₀4 hf₁4 hV14 hV23 hV23e hth_mod hkb_le hkc_le; omega
          · rcases hth_case with h | ⟨h, hm2⟩
            · clear * - hcompl hmax_2k h3kb h hcsum hB_sum hcard hd_eq hf₀4 hf₁4 hV14 hV23 hV23e hth_mod hkb_le hkc_le; omega
            · clear * - hcompl hmax_2k h3kb h hm2 hcsum hB_sum hcard hd_eq hf₀4 hf₁4 hV14 hV23 hV23e hth_mod hkb_le hkc_le; omega

/-- Helper: runs `h4_const3_oB0_find` for `(f₀, f₁)` on peel-2 `W₁ = W₂ = 3, Lb2 = 2 :: [3^m]`,
    closing any jump via dual `t_d = d - 3 - (3 * k + 1)` on `(f₁, f₀)`. -/
private lemma h4_const3_oB0_try_peel2
    {d p q f₀ f₁ sA V₁ V₂ sC oC rC m t_lo0 t_lo t_hi0 t_hi : ℕ} {a b c : Multiset ℕ} {Lc2 Lc : List ℕ}
    (hfp : f₀ = q ∧ f₁ = p ∨ f₀ = p ∧ f₁ = q)
    (hq4 : 4 ≤ q) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hB_sum : 3 * m + 8 = d) (hcsum : Lc.sum + V₁ + V₂ + 1 + rC = d)
    (hcard : m + Lc.length + rC = p + q - 6)
    (hV14 : 4 ≤ V₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA)
    (hrC_def : rC = if V₂ = 3 then 0 else 1) (hrC_sum : rC + oC + 1 = sC)
    (hLc_def : Lc = List.replicate oC 1 ++ Lc2)
    (hsc : Lc.Pairwise (· ≤ ·)) (hc1 : ∀ y ∈ Lc, 1 ≤ y) (hgc : maxGapOk (V₁ - 2) Lc)
    (hsp2_c : ∃ y ∈ Lc2, y + 2 ≤ V₁)
    (hB_out : 3 ::ₘ 3 ::ₘ (Multiset.replicate m 3 + Multiset.replicate 0 1 + {2} + Multiset.replicate 0 1) = b)
    (hC_out : V₁ ::ₘ V₂ ::ₘ ((Lc : Multiset ℕ) + {1} + Multiset.replicate rC 1) = c)
    (ht_lo0_eq : t_lo0 = max f₀ (3 * (f₀ - 3 - Lc.length) + 1))
    (ht_lo_eq : t_lo = if t_lo0 % 3 = 0 then t_lo0 + 1 else t_lo0)
    (ht_hi0_eq : t_hi0 = min (f₀ + sA) (min (3 * min m (f₀ - 3) + 2) (Lc.sum + V₁ - 1)))
    (ht_hi_eq : t_hi = if t_hi0 % 3 = 0 then t_hi0 - 1 else t_hi0)
    (hle : t_lo ≤ t_hi)
    (hstart : t_lo ≤ maxSum Lc (f₀ - 3 - t_lo / 3) + (V₁ - t_lo % 3))
    (hend : minSum Lc (f₀ - 3 - t_hi / 3) + (3 - t_hi % 3) ≤ t_hi) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ht2 : HasMultiTreeEdgeAt 3 (1 ::ₘ ({2} : Multiset ℕ)) (2 ::ₘ ({1} : Multiset ℕ)) 1 2 :=
    by simpa using h4_edgeAt_x1 (w₂ := 1) (x := 2) le_rfl le_rfl
  have hm1_ok : 1 ≤ rC ∨ (3 - 1 = 1 ∧ V₂ - 2 = 2) ∨ (V₂ - 2 = 1 ∧ 3 - 1 = 2) := by
    rw [hrC_def]; split_ifs with h
    · exact Or.inr (Or.inr ⟨by omega, rfl⟩)
    · exact Or.inl le_rfl
  have hrun : ∀ (g₀ g₁ : ℕ), (g₀ = q ∧ g₁ = p ∨ g₀ = p ∧ g₁ = q) →
      (∃ d₀, g₀ ≤ d₀ ∧ d₀ ≤ g₀ + sA ∧ d₀ % 3 ≠ 0 ∧ d₀ / 3 ≤ m ∧ d₀ / 3 ≤ g₀ - 3 ∧
        g₀ - 3 - d₀ / 3 ≤ Lc.length ∧
        minSum Lc (g₀ - 3 - d₀ / 3) + (3 - d₀ % 3) ≤ d₀ ∧
        d₀ ≤ maxSum Lc (g₀ - 3 - d₀ / 3) + (V₁ - d₀ % 3)) →
      ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro g₀ g₁ hgp ⟨d₀, h1, h2, h3, h4, h5, h6, h7, h8⟩
    have hg₀4 : 4 ≤ g₀ := by rcases hgp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq4 hp7 <;> omega
    have hg₁3 : 3 ≤ g₁ := by rcases hgp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq4 hp7 <;> omega
    have hres := h4_const3_oB0_apply (d := d) (f₀ := g₀) (f₁ := g₁) (sA := sA) (d₂ := 3)
      (W₂ := 3) (V₁ := V₁) (V₂ := V₂) (w₂ := 1) (v₂ := 2) (rC := rC) (mB := m) (d₀ := d₀)
      (B₂' := {2}) (C₂' := {1}) (Lc := Lc)
      hg₀4 hg₁3 le_rfl (by clear * - hsA1; omega) (by rcases hgp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hd_eq <;> omega)
      (by simp) (by simp) (by simp) ht2 (by decide) (by clear * - hV23; omega) (by clear * - hV23; omega)
      hV14 hsc hc1 hgc (by rcases hgp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hcard <;> omega)
      (by simp; clear * - hB_sum; omega) (by simp; clear * - hcsum; omega) hm1_ok
      h1 (by simpa using h2) h3 h4 h5 h6 h7 h8
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, hfy.trans hB_out, hfz.trans hC_out, hxyz, htr⟩
    rw [hfx, ha_eq]
    rcases hgp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons]; ac_rfl
    · rfl
  have hf₀4 : 4 ≤ f₀ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq4 hp7 <;> omega
  have hlo_f : f₀ ≤ t_lo := by
    have h1 : f₀ ≤ t_lo0 := ht_lo0_eq ▸ le_max_left _ _
    rw [ht_lo_eq]; split_ifs <;> clear * - h1 <;> omega
  have hhi_sA : t_hi ≤ f₀ + sA := by
    have h1 : t_hi ≤ t_hi0 := by rw [ht_hi_eq]; split_ifs <;> omega
    have h2 : t_hi0 ≤ f₀ + sA := ht_hi0_eq ▸ min_le_left _ _
    exact le_trans h1 h2
  have hlo_m : t_lo % 3 ≠ 0 := by rw [ht_lo_eq]; split_ifs with h <;> clear * - h <;> omega
  have hhi_m : t_hi % 3 ≠ 0 := by
    have h4 : 4 ≤ t_hi0 := by
      have : f₀ ≤ t_hi := le_trans hlo_f hle
      rw [ht_hi_eq] at this; split_ifs at this <;> clear * - this hf₀4 <;> omega
    rw [ht_hi_eq]; split_ifs with h <;> clear * - h h4 <;> omega
  have hkb_lo : f₀ - 3 ≤ t_lo / 3 + Lc.length := by
    have h1 : 3 * (f₀ - 3 - Lc.length) + 1 ≤ t_lo0 := ht_lo0_eq ▸ le_max_right _ _
    have h2 : t_lo0 ≤ t_lo := by rw [ht_lo_eq]; split_ifs <;> omega
    clear * - h1 h2; omega
  have hkb_hi : t_hi / 3 ≤ min m (f₀ - 3) := by
    have h1 : t_hi ≤ t_hi0 := by rw [ht_hi_eq]; split_ifs <;> omega
    have h2 : t_hi0 ≤ 3 * min m (f₀ - 3) + 2 := ht_hi0_eq ▸ le_trans (min_le_right _ _) (min_le_left _ _)
    clear * - h1 h2; omega
  rcases h4_const3_oB0_find hf₀4 hV14 hsc hlo_f hhi_sA hle hlo_m hhi_m hkb_lo hkb_hi hstart hend with
    hwin | ⟨k, hk_lo, hk_hi, hk_m, hk_K, hkc_le, hms_ge, hMs_lt⟩
  · exact hrun f₀ f₁ hfp hwin
  · rcases List.exists_cons_of_ne_nil (l := Lc) (by intro h; simp [h] at hkc_le) with ⟨a0, Lcr, hLc⟩
    have ha0_le : a0 ≤ V₁ - 2 := by
      rcases hsp2_c with ⟨y, hy, hle_y⟩
      have hy_Lc : y ∈ a0 :: Lcr := hLc ▸ (hLc_def ▸ List.mem_append.mpr (Or.inr hy))
      rcases List.mem_cons.mp hy_Lc with rfl | hm; · clear * - hle_y; omega
      · have := (List.pairwise_cons.mp (hLc ▸ hsc)).1 y hm; clear * - this hle_y; omega
    have hstep := h4_minSum_succ_le_head_add_maxSum a0 Lcr (k := f₀ - 3 - k) (hLc ▸ hsc) (by rw [hLc] at hkc_le; simp at hkc_le; omega)
    rw [← hLc] at hstep
    have hms_eq : minSum Lc (f₀ - 3 - k + 1) = 3 * k - 1 := by clear * - hstep ha0_le hms_ge hMs_lt hV14; omega
    have hMs_eq : maxSum Lc (f₀ - 3 - k) = 3 * k + 1 - V₁ := by clear * - hstep ha0_le hms_ge hMs_lt hV14; omega
    have hoC0 : oC = 0 := by
      by_contra hne
      have ha0_1 : a0 = 1 := by
        have hget : (List.replicate oC 1 ++ Lc2)[0]'(by simp; omega) = 1 := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        have heq : List.replicate oC 1 ++ Lc2 = a0 :: Lcr := hLc_def.symm.trans hLc
        simpa [heq] using hget
      clear * - hstep ha0_1 hms_ge hMs_lt hV14; omega
    have hrC1 : rC = 1 := by
      rw [hrC_def] at hrC_sum ⊢; split_ifs at hrC_sum ⊢ with h
      · clear * - hoC0 hrC_sum hsC2; omega
      · rfl
    have hV24 : 4 ≤ V₂ := by
      rw [hrC_def] at hrC1; split_ifs at hrC1 with h; clear * - hrC1 h hV23; omega
    set t_d := d - 3 - (3 * k + 1)
    have hk1 : 1 ≤ k := by clear * - hk_lo hf₀4; omega
    have htd_eq : t_d = 3 * (m - k + 1) + 1 := by clear * - hB_sum hk_m hk1; omega
    have htd_div : t_d / 3 = m - k + 1 := by clear * - htd_eq; omega
    have htd_mod : t_d % 3 = 1 := by clear * - htd_eq; omega
    have hkc_d : f₁ - 3 - t_d / 3 = Lc.length - (f₀ - 3 - k) := by
      rw [htd_div]; rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hcard hrC1 hk_m hk_K hk1 hkc_le <;> omega
    have hcompl1 := minSum_add_maxSum_compl Lc (k := f₀ - 3 - k) (by clear * - hkc_le; omega)
    have hcompl2 := minSum_add_maxSum_compl Lc (k := Lc.length - (f₀ - 3 - k)) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self (by clear * - hkc_le; omega)] at hcompl2
    have hmin_step : minSum Lc (f₀ - 3 - k) + a0 ≤ minSum Lc (f₀ - 3 - k + 1) := by
      have h1 : minSum (a0 :: Lcr) (f₀ - 3 - k + 1) = a0 + minSum Lcr (f₀ - 3 - k) := by
        simp [minSum, List.take_succ_cons, List.sum_cons]
      have hmin_cons : ∀ (x : ℕ) (L : List ℕ) (n : ℕ), (x :: L).Pairwise (· ≤ ·) → n ≤ L.length →
          minSum (x :: L) n ≤ minSum L n := by
        intro x L; induction L generalizing x with
        | nil => intro n _ hn; simp [minSum, Nat.eq_zero_of_le_zero hn]
        | cons y ys ih =>
          intro n hs hn
          cases n with
          | zero => simp [minSum]
          | succ j =>
            simp only [minSum, List.take_succ_cons, List.sum_cons]
            have hxy : x ≤ y := (List.pairwise_cons.mp hs).1 y (List.mem_cons_self ..)
            have hle' := ih y j (List.pairwise_cons.mp hs).2 (by simp at hn; omega)
            simp only [minSum] at hle'; omega
      have h2 : minSum (a0 :: Lcr) (f₀ - 3 - k) ≤ minSum Lcr (f₀ - 3 - k) :=
        hmin_cons a0 Lcr (f₀ - 3 - k) (hLc ▸ hsc) (by rw [hLc] at hkc_le; simp at hkc_le; omega)
      rw [hLc, h1]; omega
    apply hrun f₁ f₀ (by rcases hfp with h | h; exact Or.inr ⟨h.2, h.1⟩; exact Or.inl ⟨h.2, h.1⟩)
    refine ⟨t_d, ?_, ?_, by rw [htd_mod]; decide, by rw [htd_div]; clear * - hk1 hk_m; omega,
      ?_, by rw [hkc_d]; exact Nat.sub_le _ _, ?_, ?_⟩
    · rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hd_eq hk_hi <;> omega
    · rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hd_eq hk_lo hf₀4 <;> omega
    · rw [htd_div]; rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hcard hrC1 hk_m hk_K hkc_le hk1 <;> omega
    · rw [hkc_d, htd_mod]; clear * - hcompl2 hMs_eq hcsum hrC1 hV24 htd_eq hB_sum hk_m hk1 hV14; omega
    · rw [hkc_d, htd_mod]; clear * - hcompl1 hmin_step hstep hms_eq hMs_eq hMs_lt ha0_le hcsum hrC1 hV21 htd_eq hB_sum hk_m hk1 hV14; omega

/-- Helper: `const3_oB0` `(p, q)` branch when `V₁ ∈ {4, 5}` and `¬ hstart_q`. -/
private lemma h4_sub3_W3_has2_const3_p
    {d p q sA V₁ V₂ sC oC rC m : ℕ} {a b c : Multiset ℕ} {Lc2 Lc : List ℕ}
    (hq4 : 4 ≤ q) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hB_sum : 3 * m + 8 = d) (hcsum : Lc.sum + V₁ + V₂ + 1 + rC = d)
    (hcard : m + Lc.length + rC = p + q - 6)
    (hV14 : 4 ≤ V₁) (hV1_le5 : V₁ ≤ 5) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA) (hLc2_ne : 1 ≤ Lc2.length)
    (hrC_def : rC = if V₂ = 3 then 0 else 1) (hrC_sum : rC + oC + 1 = sC)
    (hLc_def : Lc = List.replicate oC 1 ++ Lc2)
    (hsc2 : Lc2.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLc2_p : ∀ y ∈ Lc2, 2 ≤ y ∧ y ≤ V₂) (hc1 : ∀ y ∈ Lc, 1 ≤ y) (_hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hgc : maxGapOk (V₁ - 2) Lc) (hsp2_c : ∃ y ∈ Lc2, y + 2 ≤ V₁)
    (hB_out : 3 ::ₘ 3 ::ₘ (Multiset.replicate m 3 + Multiset.replicate 0 1 + {2} + Multiset.replicate 0 1) = b)
    (hC_out : V₁ ::ₘ V₂ ::ₘ ((Lc : Multiset ℕ) + {1} + Multiset.replicate rC 1) = c)
    (hnot_35q4 : ¬ (V₁ = 5 ∧ V₂ = 5 ∧ q = 4))
    (hnot_p9_all2 : p = 9 → V₁ = 4 → ∃ y ∈ Lc2, 3 ≤ y) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLc_len : Lc.length = oC + Lc2.length := by rw [hLc_def]; simp
  have hLc_sum : Lc.sum = oC + Lc2.sum := by rw [hLc_def]; simp
  have hV2_le5 : V₂ ≤ 5 := le_trans hV21 hV1_le5
  obtain ⟨t_lo0_p, ht_lo0_p⟩ : ∃ x, x = max p (3 * (p - 3 - Lc.length) + 1) := ⟨_, rfl⟩
  obtain ⟨t_lo_p, ht_lo_p⟩ : ∃ x, x = if t_lo0_p % 3 = 0 then t_lo0_p + 1 else t_lo0_p := ⟨_, rfl⟩
  obtain ⟨t_hi0_p, ht_hi0_p⟩ : ∃ x, x = min (p + sA) (min (3 * min m (p - 3) + 2) (Lc.sum + V₁ - 1)) := ⟨_, rfl⟩
  obtain ⟨t_hi_p, ht_hi_p⟩ : ∃ x, x = if t_hi0_p % 3 = 0 then t_hi0_p - 1 else t_hi0_p := ⟨_, rfl⟩
  have h3m_ge : p + 1 ≤ 3 * m + 2 := by clear * - hB_sum hd_eq hq4 hsA1; omega
  have hLc_ge : p + 1 ≤ Lc.sum + V₁ - 1 := by
    by_cases hV25 : V₂ = 5
    · have hV15 : V₁ = 5 := by clear * - hV25 hV21 hV1_le5; omega
      have hq5 : 5 ≤ q := by by_contra h; apply hnot_35q4; exact ⟨hV15, hV25, by clear * - h hq4; omega⟩
      clear * - hcsum hd_eq hq5 hsA1 hV25 hrC_def; rw [hrC_def, if_neg (by omega)] at hcsum; omega
    · have hr1 : rC ≤ 1 := by rw [hrC_def]; split_ifs <;> omega
      clear * - hcsum hd_eq hq4 hsA1 hV25 hV2_le5 hr1; omega
  have hle_p : t_lo_p ≤ t_hi_p := by
    by_cases hkl : 3 * (p - 3 - Lc.length) + 1 ≤ p
    · have h1 : t_lo0_p = p := by clear * - ht_lo0_p hkl; rw [ht_lo0_p]; omega
      have h2 : p + 1 ≤ t_hi0_p := by
        have hm1 : p + 1 ≤ 3 * min m (p - 3) + 2 := by clear * - h3m_ge hp7; omega
        rw [ht_hi0_p]; clear * - hp7 hsA1 hm1 hLc_ge; omega
      by_cases h1m : p % 3 = 0 <;> by_cases h2m : t_hi0_p % 3 = 0 <;>
        simp only [ht_lo_p, ht_hi_p, h1, h1m, h2m, ↓reduceIte] <;>
        clear * - h2 hp7 h1m h2m <;> omega
    · have h1 : t_lo0_p = 3 * (p - 3 - Lc.length) + 1 := by clear * - ht_lo0_p hkl; rw [ht_lo0_p]; omega
      have h1m : t_lo0_p % 3 ≠ 0 := by rw [h1]; omega
      have hr1 : rC ≤ 1 := by rw [hrC_def]; split_ifs <;> omega
      have h_sA : 3 * (p - 3 - Lc.length) + 1 ≤ p + sA := by
        clear * - hB_sum hcard hd_eq hq4 hp7 hsA1 hkl hr1; omega
      have h_3m : 3 * (p - 3 - Lc.length) + 1 ≤ 3 * min m (p - 3) + 2 := by clear * - hcard hq4 hp7 hr1; omega
      have h_Lc : 3 * (p - 3 - Lc.length) + 1 ≤ Lc.sum + V₁ - 1 := by
        by_cases hV25 : V₂ = 5
        · have hV15 : V₁ = 5 := by clear * - hV25 hV21 hV1_le5; omega
          have hq5 : 5 ≤ q := by by_contra h; apply hnot_35q4; exact ⟨hV15, hV25, by clear * - h hq4; omega⟩
          clear * - hcsum hB_sum hcard hd_eq hq5 hp7 hV25 hr1; omega
        · rw [hrC_def] at hcsum hcard
          split_ifs at hcsum hcard with hV23e <;>
            clear * - hcsum hB_sum hcard hd_eq hq4 hp7 hV25 hV2_le5 hV23 hV23e hkl <;> omega
      have h2 : t_lo0_p ≤ t_hi0_p := by rw [ht_hi0_p, h1]; clear * - h_sA h_3m h_Lc; omega
      rw [ht_lo_p, ht_hi_p, if_neg h1m]; split_ifs with h2m <;> clear * - h2 h1 h2m <;> omega
  have hstart_p : t_lo_p ≤ maxSum Lc (p - 3 - t_lo_p / 3) + (V₁ - t_lo_p % 3) := by
    have hkb_lo : p - 3 - t_lo_p / 3 ≤ Lc.length := by
      have h1 : 3 * (p - 3 - Lc.length) + 1 ≤ t_lo0_p := ht_lo0_p ▸ le_max_right _ _
      have h2 : t_lo0_p ≤ t_lo_p := by rw [ht_lo_p]; split_ifs <;> omega
      clear * - h1 h2; omega
    by_cases h_cl : t_lo0_p = p
    · have htl_eq : t_lo_p = if p % 3 = 0 then p + 1 else p := by rw [ht_lo_p, h_cl]
      have hmod_p : t_lo_p % 3 = 1 ∨ t_lo_p % 3 = 2 := by rw [ht_lo_p]; split_ifs with h <;> clear * - h <;> omega
      by_cases hkc_L2 : p - 3 - t_lo_p / 3 ≤ Lc2.length
      · have h2k : 2 * (p - 3 - t_lo_p / 3) ≤ maxSum Lc (p - 3 - t_lo_p / 3) := by
          have hdrop : Lc.drop (Lc.length - (p - 3 - t_lo_p / 3)) = Lc2.drop (Lc2.length - (p - 3 - t_lo_p / 3)) := by
            rw [hLc_len, hLc_def, List.drop_append, List.length_replicate,
              List.drop_eq_nil_of_le (by simp; clear * - hkc_L2; omega), List.nil_append]
            congr 1; clear * - hkc_L2; omega
          unfold maxSum; rw [hdrop]
          have := h4_list_sum_ge_mul (Lc2.drop (Lc2.length - (p - 3 - t_lo_p / 3))) (M := 2)
            (fun y hy => (hLc2_p y (List.mem_of_mem_drop hy)).1)
          rw [List.length_drop, Nat.sub_sub_self hkc_L2] at this; exact this
        by_cases h_tight : t_lo_p ≤ 2 * (p - 3 - t_lo_p / 3) + (V₁ - t_lo_p % 3)
        · clear * - h2k h_tight; omega
        · have hp9_V4 : p = 9 ∧ V₁ = 4 := by
            rw [htl_eq] at h_tight; split_ifs at h_tight with h3 <;> clear * - h_tight h3 hp7 hV14 <;> omega
          rcases hnot_p9_all2 hp9_V4.1 hp9_V4.2 with ⟨y3, hy3, h3y⟩
          have hlast_3 : 3 ≤ Lc2[Lc2.length - 1]'(by clear * - hLc2_ne; omega) := by
            rcases List.getElem_of_mem hy3 with ⟨i, hi, rfl⟩
            by_cases he : i = Lc2.length - 1
            · subst he; exact h3y
            · exact le_trans h3y (List.pairwise_iff_getElem.mp hsc2 i (Lc2.length - 1) hi (by omega) (by omega))
          have hkc1 : 1 ≤ p - 3 - t_lo_p / 3 := by rw [htl_eq]; split_ifs <;> clear * - hp7 <;> omega
          have hdrop : Lc.drop (Lc.length - (p - 3 - t_lo_p / 3)) = Lc2.drop (Lc2.length - (p - 3 - t_lo_p / 3)) := by
            rw [hLc_len, hLc_def, List.drop_append, List.length_replicate,
              List.drop_eq_nil_of_le (by simp; clear * - hkc_L2; omega), List.nil_append]
            congr 1; clear * - hkc_L2; omega
          have hne : Lc2.drop (Lc2.length - (p - 3 - t_lo_p / 3)) ≠ [] := by simp; clear * - hkc1 hkc_L2; omega
          have hdl := (List.dropLast_append_getLast hne).symm
          have hgl : (Lc2.drop (Lc2.length - (p - 3 - t_lo_p / 3))).getLast hne = Lc2[Lc2.length - 1]'(by clear * - hLc2_ne; omega) := by
            rw [List.getLast_eq_getElem, List.getElem_drop]; congr 1; rw [List.length_drop]; clear * - hkc1 hkc_L2; omega
          rw [hgl] at hdl
          have hmax_p1 : 2 * (p - 3 - t_lo_p / 3) + 1 ≤ maxSum Lc (p - 3 - t_lo_p / 3) := by
            unfold maxSum; rw [hdrop, hdl, List.sum_append, List.sum_singleton]
            have hdl_ge := h4_list_sum_ge_mul ((Lc2.drop (Lc2.length - (p - 3 - t_lo_p / 3))).dropLast) (M := 2)
              (fun y hy => (hLc2_p y (List.mem_of_mem_drop (List.mem_of_mem_dropLast hy))).1)
            rw [List.length_dropLast, List.length_drop, Nat.sub_sub_self hkc_L2] at hdl_ge
            clear * - hdl_ge hlast_3 hkc1; omega
          rw [htl_eq] at hmax_p1 ⊢; split_ifs at hmax_p1 ⊢ with h3 <;> clear * - hmax_p1 h3 hV14 hp7 <;> omega
      · have hcompl := minSum_add_maxSum_compl Lc (k := Lc.length - (p - 3 - t_lo_p / 3)) (Nat.sub_le _ _)
        rw [Nat.sub_sub_self hkb_lo] at hcompl
        have hms : minSum Lc (Lc.length - (p - 3 - t_lo_p / 3)) = Lc.length - (p - 3 - t_lo_p / 3) := by
          set r := Lc.length - (p - 3 - t_lo_p / 3)
          have htake_le : r ≤ oC := by clear * - hLc_len hkc_L2; omega
          have htake : Lc.take r = List.replicate r 1 := by
            rw [hLc_def, List.take_append_of_le_length (by simp; exact htake_le),
              List.take_replicate, Nat.min_eq_left htake_le]
          unfold minSum; rw [htake]; simp
        have hV2_ok : V₂ ≤ 4 ∨ 5 ≤ q := by
          by_cases hV25 : V₂ = 5
          · right; have hV15 : V₁ = 5 := by clear * - hV25 hV21 hV1_le5; omega
            by_contra h; apply hnot_35q4; exact ⟨hV15, hV25, by clear * - h hq4; omega⟩
          · left; clear * - hV25 hV2_le5; omega
        rw [htl_eq] at hcompl hms hkb_lo ⊢
        split_ifs at hcompl hms hkb_lo ⊢ with h3 <;>
          clear * - hcompl hms hcsum hB_sum hcard hd_eq h3 hq4 hp7 hsA1 hV14 hV21 hV1_le5 hV2_ok hkb_lo <;> omega
    · have htl_eq : t_lo_p = 3 * (p - 3 - Lc.length) + 1 := by
        have : t_lo0_p = 3 * (p - 3 - Lc.length) + 1 := by clear * - ht_lo0_p h_cl; rw [ht_lo0_p] at h_cl ⊢; omega
        rw [ht_lo_p, this, if_neg (by omega)]
      have hkc_all : p - 3 - t_lo_p / 3 = Lc.length := by
        have : p < 3 * (p - 3 - Lc.length) + 1 := by clear * - ht_lo0_p h_cl; rw [ht_lo0_p] at h_cl; omega
        clear * - htl_eq this hp7; omega
      have hmax_all : maxSum Lc Lc.length = Lc.sum := by unfold maxSum; rw [Nat.sub_self, List.drop_zero]
      rw [hkc_all, hmax_all, show t_lo_p % 3 = 1 by rw [htl_eq]; omega]
      have h1 : t_lo_p ≤ t_hi0_p := le_trans hle_p (by rw [ht_hi_p]; split_ifs <;> omega)
      have h2 : t_hi0_p ≤ Lc.sum + V₁ - 1 := ht_hi0_p ▸ le_trans (min_le_right _ _) (min_le_right _ _)
      clear * - h1 h2; omega
  have hend_p := h4_const3_oB0_hend (d := d) (f₀ := p) (f₁ := q) (sA := sA) (V₁ := V₁) (V₂ := V₂)
    (oC := oC) (rC := rC) (m := m) (t_lo := t_lo_p) (t_hi0 := t_hi0_p) (t_hi := t_hi_p) (Lc2 := Lc2) (Lc := Lc)
    (by clear * - hp7; omega) hq4 hd_eq hB_sum hcsum hcard hLc_def hLc2_p hV14 hV23 hrC_def
    (by have := ht_lo0_p ▸ le_max_left p (3 * (p - 3 - Lc.length) + 1); rw [ht_lo_p]; split_ifs <;> clear * - this <;> omega)
    (by have := ht_lo0_p ▸ le_max_right p (3 * (p - 3 - Lc.length) + 1); rw [ht_lo_p]; split_ifs <;> clear * - this <;> omega)
    ht_hi0_p ht_hi_p hle_p
  exact h4_const3_oB0_try_peel2 (Or.inr ⟨rfl, rfl⟩) hq4 hp7 hd_eq ha_eq hB_sum hcsum hcard hV14 hV23 hV21
    hsC2 hsA1 hrC_def hrC_sum hLc_def hsc hc1 hgc hsp2_c hB_out hC_out ht_lo0_p ht_lo_p ht_hi0_p ht_hi_p
    hle_p hstart_p hend_p

/-- `Sub 3`, Case 3.2-const3: `W₁ = W₂ = 3, Lb2 = 2 :: [3^m]` (`m ≥ 1`), `4 ≤ V₁`, `¬ (V₁ = 5 ∧ V₂ = 5 ∧ q = 4)`.
    Peels `2` (`d₂ = 3, w₂ = 1, v₂ = 2`) and solves via `h4_const3_oB0_try_peel2`. -/
private lemma h4_sub3_W3_has2_const3
    {d p q sA V₁ V₂ sC m : ℕ} {a b c : Multiset ℕ} {Lc2 : List ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hbc_card : b.card + c.card = p + q)
    (hb_eq : b = 3 ::ₘ 3 ::ₘ (2 :: List.replicate m 3 : Multiset ℕ))
    (hc_eq : c = V₁ ::ₘ V₂ ::ₘ ((Lc2 : Multiset ℕ) + Multiset.replicate sC 1))
    (hsc2 : Lc2.Pairwise (· ≤ ·)) (hLc2_p : ∀ y ∈ Lc2, 2 ≤ y ∧ y ≤ V₂)
    (hV14 : 4 ≤ V₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA)
    (_hm1 : 1 ≤ m) (hLc2_ne : 1 ≤ Lc2.length)
    (_hnot_c1_c : ¬ ∀ y ∈ c, y = 1 ∨ y = V₁)
    (hnot_sp1 : ¬ ((∀ x ∈ b, x = 1 ∨ x = 3 ∨ x = 2) ∧ (∀ y ∈ c, y = 1 ∨ y = V₁ ∨ y = V₁ - 1)))
    (hnot_35q4 : ¬ (V₁ = 5 ∧ V₂ = 5 ∧ q = 4)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB_card : b.card = 3 + m := by rw [hb_eq]; simp; omega
  have hC_card : c.card = 2 + Lc2.length + sC := by rw [hc_eq]; simp; omega
  have hB_sum : 3 * m + 8 = d := by have := hb.2.1; rw [hb_eq] at this; simp at this; omega
  have hC_sum : V₁ + V₂ + Lc2.sum + sC = d := by have := hc.2.1; rw [hc_eq] at this; simp at this; omega
  have hsp2_c : ∃ y ∈ Lc2, y + 2 ≤ V₁ := by
    by_cases hV2_gap : V₂ + 2 ≤ V₁
    · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil Lc2 (by intro h; simp [h] at hLc2_ne)
      exact ⟨y, hy, by have := (hLc2_p y hy).2; omega⟩
    · by_contra hno; push Not at hno; apply hnot_sp1
      refine ⟨fun x hxb => ?_, fun y hyc => ?_⟩
      · rw [hb_eq] at hxb
        rcases Multiset.mem_cons.mp hxb with rfl | h1
        · exact Or.inr (Or.inl rfl)
        · rcases Multiset.mem_cons.mp h1 with rfl | h2
          · exact Or.inr (Or.inl rfl)
          · rcases List.mem_cons.mp (Multiset.mem_coe.mp h2) with rfl | h3
            · exact Or.inr (Or.inr rfl)
            · rw [List.eq_of_mem_replicate h3]; exact Or.inr (Or.inl rfl)
      · rw [hc_eq] at hyc
        rcases Multiset.mem_cons.mp hyc with rfl | h1
        · exact Or.inr (Or.inl rfl)
        · rcases Multiset.mem_cons.mp h1 with rfl | h2
          · clear * - hV2_gap hV21; omega
          · rcases Multiset.mem_add.mp h2 with h3 | h3
            · have hm := Multiset.mem_coe.mp h3; have := hno y hm; have := le_trans (hLc2_p y hm).2 hV21; omega
            · exact Or.inl (Multiset.eq_of_mem_replicate h3)
  obtain ⟨rC, hrC_def⟩ : ∃ x, x = if V₂ = 3 then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨oC, hoC_def⟩ : ∃ x, x = sC - 1 - rC := ⟨_, rfl⟩
  have hrC_sum : rC + oC + 1 = sC := by rw [hoC_def, hrC_def]; split_ifs <;> clear * - hsC2 <;> omega
  set Lc : List ℕ := List.replicate oC 1 ++ Lc2
  have hsc : Lc.Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), hsc2, fun x hx y hy => by
      rw [List.eq_of_mem_replicate hx]; have := (hLc2_p y hy).1; omega⟩
  have hc1 : ∀ y ∈ Lc, 1 ≤ y := fun y hy => by
    rcases List.mem_append.mp hy with h | h
    · rw [List.eq_of_mem_replicate h]
    · exact le_trans (by decide) (hLc2_p y h).1
  have hcle : ∀ y ∈ Lc, y ≤ V₁ := fun y hy => by
    rcases List.mem_append.mp hy with h | h
    · rw [List.eq_of_mem_replicate h]; omega
    · exact le_trans (hLc2_p y h).2 hV21
  have hgc : maxGapOk (V₁ - 2) Lc :=
    maxGapOk_of_not_const1 (by omega) hsc hc1 hcle (fun hall => by
      rcases hsp2_c with ⟨y, hy, hle⟩
      rcases hall y (List.mem_append.mpr (Or.inr hy)) with h1 | hV
      · have := (hLc2_p y hy).1; omega
      · omega)
  have hLc_len : Lc.length = oC + Lc2.length := by simp [Lc]
  have hLc_sum : Lc.sum = oC + Lc2.sum := by simp [Lc]
  have hLc2_ge2 : 2 * Lc2.length ≤ Lc2.sum := list_sum_ge_two_len (fun y hy => (hLc2_p y hy).1)
  have hLc_sum_ge2 : 2 ≤ Lc.sum := by clear * - hLc_sum hLc2_ge2 hLc2_ne; omega
  have hLc_gt : Lc.length + 1 ≤ Lc.sum := by clear * - hLc_len hLc_sum hLc2_ge2 hLc2_ne; omega
  have hcard : m + Lc.length + rC = p + q - 6 := by
    clear * - hB_card hC_card hbc_card hLc_len hrC_sum hq4 hp7; omega
  have hcsum : Lc.sum + V₁ + V₂ + 1 + rC = d := by clear * - hC_sum hLc_sum hrC_sum; omega
  have hB_out : 3 ::ₘ 3 ::ₘ (Multiset.replicate m 3 + Multiset.replicate 0 1 + {2} + Multiset.replicate 0 1) = b := by
    rw [hb_eq, Multiset.replicate_zero, add_zero, add_zero, multiset_coe_cons_eq, Multiset.coe_replicate]
    exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons, Multiset.count_add, Multiset.count_singleton]
  have hC_out : V₁ ::ₘ V₂ ::ₘ ((Lc : Multiset ℕ) + {1} + Multiset.replicate rC 1) = c := by
    rw [hc_eq]; congr 1; congr 1; simp only [Lc, ← Multiset.coe_add, Multiset.coe_replicate]
    have hrep : Multiset.replicate oC 1 + {1} + Multiset.replicate rC 1 = Multiset.replicate sC 1 := by
      rw [← Multiset.replicate_one, ← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1; clear * - hrC_sum; omega
    rw [← hrep]; exact Multiset.ext.mpr fun t => by simp only [Multiset.count_add]; ac_rfl
  obtain ⟨t_lo0_q, ht_lo0_q⟩ : ∃ x, x = max q (3 * (q - 3 - Lc.length) + 1) := ⟨_, rfl⟩
  obtain ⟨t_lo_q, ht_lo_q⟩ : ∃ x, x = if t_lo0_q % 3 = 0 then t_lo0_q + 1 else t_lo0_q := ⟨_, rfl⟩
  obtain ⟨t_hi0_q, ht_hi0_q⟩ : ∃ x, x = min (q + sA) (min (3 * min m (q - 3) + 2) (Lc.sum + V₁ - 1)) := ⟨_, rfl⟩
  obtain ⟨t_hi_q, ht_hi_q⟩ : ∃ x, x = if t_hi0_q % 3 = 0 then t_hi0_q - 1 else t_hi0_q := ⟨_, rfl⟩
  have hle_q : t_lo_q ≤ t_hi_q := by
    have hr1 : rC ≤ 1 := by rw [hrC_def]; split_ifs <;> omega
    have hLc_lb : q + 1 ≤ Lc.sum + V₁ - 1 := by clear * - hcsum hd_eq hqp hV21 hq4 hsA1 hLc_sum_ge2 hr1; omega
    have h3m_ge : q + 1 ≤ 3 * m + 2 := by clear * - hB_sum hd_eq hqp hp7 hsA1 hq4; omega
    by_cases hkl : 3 * (q - 3 - Lc.length) + 1 ≤ q
    · have h1 : t_lo0_q = q := by clear * - ht_lo0_q hkl; rw [ht_lo0_q]; omega
      have h2 : q + 1 ≤ t_hi0_q := by
        have hm1 : q + 1 ≤ 3 * min m (q - 3) + 2 := by clear * - h3m_ge hq4; omega
        rw [ht_hi0_q]; clear * - hq4 hsA1 hm1 hLc_lb; omega
      by_cases h1m : q % 3 = 0 <;> by_cases h2m : t_hi0_q % 3 = 0 <;>
        simp only [ht_lo_q, ht_hi_q, h1, h1m, h2m, ↓reduceIte] <;>
        clear * - h2 hq4 h1m h2m <;> omega
    · have h1 : t_lo0_q = 3 * (q - 3 - Lc.length) + 1 := by clear * - ht_lo0_q hkl; rw [ht_lo0_q]; omega
      have h1m : t_lo0_q % 3 ≠ 0 := by rw [h1]; omega
      have h_sA : 3 * (q - 3 - Lc.length) + 1 ≤ q + sA := by
        clear * - hcard hB_sum hd_eq hqp hp7 hq4 hsA1 hkl hr1; omega
      have h_3m : 3 * (q - 3 - Lc.length) + 1 ≤ 3 * min m (q - 3) + 2 := by clear * - hcard hqp hq4 hp7 hr1; omega
      have h_Lc : 3 * (q - 3 - Lc.length) + 1 ≤ Lc.sum + V₁ - 1 := by
        clear * - hcsum hB_sum hcard hV21 hqp hq4 hLc_sum_ge2 hLc_len hLc2_ne hr1; omega
      have h2 : t_lo0_q ≤ t_hi0_q := by rw [ht_hi0_q, h1]; clear * - h_sA h_3m h_Lc; omega
      rw [ht_lo_q, ht_hi_q, if_neg h1m]; split_ifs with h2m <;> clear * - h2 h1 h2m <;> omega
  have hend_q := h4_const3_oB0_hend (d := d) (f₀ := q) (f₁ := p) (sA := sA) (V₁ := V₁) (V₂ := V₂)
    (oC := oC) (rC := rC) (m := m) (t_lo := t_lo_q) (t_hi0 := t_hi0_q) (t_hi := t_hi_q) (Lc2 := Lc2) (Lc := Lc)
    hq4 (by clear * - hp7; omega) (by clear * - hd_eq; omega) hB_sum hcsum (by clear * - hcard; omega)
    rfl hLc2_p hV14 hV23 hrC_def
    (by have := ht_lo0_q ▸ le_max_left q (3 * (q - 3 - Lc.length) + 1); rw [ht_lo_q]; split_ifs <;> clear * - this <;> omega)
    (by have := ht_lo0_q ▸ le_max_right q (3 * (q - 3 - Lc.length) + 1); rw [ht_lo_q]; split_ifs <;> clear * - this <;> omega)
    ht_hi0_q ht_hi_q hle_q
  by_cases hstart_q : t_lo_q ≤ maxSum Lc (q - 3 - t_lo_q / 3) + (V₁ - t_lo_q % 3)
  · exact h4_const3_oB0_try_peel2 (Or.inl ⟨rfl, rfl⟩) hq4 hp7 hd_eq ha_eq hB_sum hcsum hcard hV14 hV23 hV21
      hsC2 hsA1 hrC_def hrC_sum rfl hsc hc1 hgc hsp2_c hB_out hC_out ht_lo0_q ht_lo_q ht_hi0_q ht_hi_q
      hle_q hstart_q hend_q
  · have hV1_le5 : V₁ ≤ 5 := by
      by_contra h6; push Not at h6; apply hstart_q
      have hkb_lo : q - 3 - t_lo_q / 3 ≤ Lc.length := by
        have h1 := ht_lo0_q ▸ le_max_right q (3 * (q - 3 - Lc.length) + 1)
        have h2 : t_lo0_q ≤ t_lo_q := by rw [ht_lo_q]; split_ifs <;> omega
        clear * - h1 h2; omega
      by_cases h_cl : t_lo0_q = q
      · have htl_eq : t_lo_q = if q % 3 = 0 then q + 1 else q := by rw [ht_lo_q, h_cl]
        by_cases hq5 : q ≤ 5
        · have hmax_ge := maxSum_ge_k hc1 hkb_lo
          rw [htl_eq] at hmax_ge ⊢; split_ifs at hmax_ge ⊢ with h3 <;> clear * - hmax_ge h3 hq4 hq5 h6 <;> omega
        · by_cases hkc_L2 : q - 3 - t_lo_q / 3 ≤ Lc2.length
          · have h2k : 2 * (q - 3 - t_lo_q / 3) ≤ maxSum Lc (q - 3 - t_lo_q / 3) := by
              have hdrop : Lc.drop (Lc.length - (q - 3 - t_lo_q / 3)) = Lc2.drop (Lc2.length - (q - 3 - t_lo_q / 3)) := by
                rw [hLc_len]
                simp only [Lc, List.drop_append, List.length_replicate]
                rw [List.drop_eq_nil_of_le (by simp; clear * - hkc_L2; omega), List.nil_append]
                congr 1; clear * - hkc_L2; omega
              unfold maxSum; rw [hdrop]
              have := h4_list_sum_ge_mul (Lc2.drop (Lc2.length - (q - 3 - t_lo_q / 3))) (M := 2)
                (fun y hy => (hLc2_p y (List.mem_of_mem_drop hy)).1)
              rw [List.length_drop, Nat.sub_sub_self hkc_L2] at this; exact this
            rw [htl_eq] at h2k ⊢; split_ifs at h2k ⊢ with h3 <;> clear * - h2k h3 hq5 h6 <;> omega
          · have hcompl := minSum_add_maxSum_compl Lc (k := Lc.length - (q - 3 - t_lo_q / 3)) (Nat.sub_le _ _)
            rw [Nat.sub_sub_self hkb_lo] at hcompl
            have hms : minSum Lc (Lc.length - (q - 3 - t_lo_q / 3)) = Lc.length - (q - 3 - t_lo_q / 3) := by
              set r := Lc.length - (q - 3 - t_lo_q / 3)
              have htake_le : r ≤ oC := by clear * - hLc_len hkc_L2; omega
              have htake : Lc.take r = List.replicate r 1 := by
                rw [show Lc = List.replicate oC 1 ++ Lc2 from rfl,
                  List.take_append_of_le_length (by simp; exact htake_le),
                  List.take_replicate, Nat.min_eq_left htake_le]
              unfold minSum; rw [htake]; simp
            rw [htl_eq] at hcompl hms hkb_lo ⊢
            split_ifs at hcompl hms hkb_lo ⊢ with h3 <;>
              clear * - hcompl hms hcsum hB_sum hcard hd_eq hLc_gt h3 hqp hp7 hq5 hsA1 h6 hV21 hkb_lo <;> omega
      · have htl_eq : t_lo_q = 3 * (q - 3 - Lc.length) + 1 := by
          have : t_lo0_q = 3 * (q - 3 - Lc.length) + 1 := by clear * - ht_lo0_q h_cl; rw [ht_lo0_q] at h_cl ⊢; omega
          rw [ht_lo_q, this, if_neg (by omega)]
        have hkc_all : q - 3 - t_lo_q / 3 = Lc.length := by
          have : q < 3 * (q - 3 - Lc.length) + 1 := by clear * - ht_lo0_q h_cl; rw [ht_lo0_q] at h_cl; omega
          clear * - htl_eq this hq4; omega
        have hmax_all : maxSum Lc Lc.length = Lc.sum := by unfold maxSum; rw [Nat.sub_self, List.drop_zero]
        rw [hkc_all, hmax_all, show t_lo_q % 3 = 1 by rw [htl_eq]; omega]
        have h1 : t_lo_q ≤ t_hi0_q := le_trans hle_q (by rw [ht_hi_q]; split_ifs <;> omega)
        have h2 : t_hi0_q ≤ Lc.sum + V₁ - 1 := ht_hi0_q ▸ le_trans (min_le_right _ _) (min_le_right _ _)
        clear * - h1 h2; omega
    have hnot_p9_all2 : p = 9 → V₁ = 4 → ∃ y ∈ Lc2, 3 ≤ y := by
      intro hp9 hV14e; by_contra hall2; push Not at hall2
      have hLc2_ub := h4_list_sum_le_mul Lc2 (U := 2) (fun y hy => by have := hall2 y hy; omega)
      have hq7 : q = 7 ∧ oC = 0 ∧ 5 ≤ Lc2.length := by
        rw [hrC_def] at hcsum hcard
        split_ifs at hcsum hcard with hV23e <;>
          clear * - hLc2_ub hLc2_ge2 hLc_len hLc_sum hcsum hB_sum hcard hd_eq hp9 hV14e hV23 hV21 hV23e hq4 hqp hsA1 <;> omega
      rcases hq7 with ⟨hq7e, hoC0, hL2_5⟩
      apply hstart_q
      have htlo0_7 : t_lo0_q = 7 := by clear * - ht_lo0_q hq7e hLc_len hoC0 hL2_5; rw [ht_lo0_q]; omega
      have htlo_7 : t_lo_q = 7 := by rw [ht_lo_q, htlo0_7]; decide
      have hLc_eq2 : Lc = Lc2 := by simp [Lc, hoC0]
      have h2k : 4 ≤ maxSum Lc 2 := by
        unfold maxSum; rw [hLc_eq2]
        have := h4_list_sum_ge_mul (Lc2.drop (Lc2.length - 2)) (M := 2)
          (fun y hy => (hLc2_p y (List.mem_of_mem_drop hy)).1)
        rw [List.length_drop, Nat.sub_sub_self (by clear * - hL2_5; omega)] at this
        clear * - this; omega
      rw [htlo_7, hq7e, hV14e, show 7 - 3 - 7 / 3 = 2 by decide]; clear * - h2k; omega
    exact h4_sub3_W3_has2_const3_p hq4 hp7 hd_eq ha_eq hB_sum hcsum hcard hV14 hV1_le5 hV23 hV21
      hsC2 hsA1 hLc2_ne hrC_def hrC_sum rfl hsc2 hsc hLc2_p hc1 hcle hgc hsp2_c hB_out hC_out hnot_35q4 hnot_p9_all2

/-- Helper: `W₁ + V₁ ≤ 8` branch of `h4_sub3_W3_has2` (peel `2`, `d₂ = 3, w₂ = 1, v₂ = 2`). -/
private lemma h4_sub3_W3_has2_peel2_78
    {d p q sA W₁ V₁ V₂ sC rC oC : ℕ} {a b c : Multiset ℕ} {Lb2 rest Lc2 Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hB_card : b.card = 2 + Lb2.length) (hC_card : c.card = 2 + Lc2.length + sC) (hbc_card : b.card + c.card = p + q)
    (hB_sum : W₁ + 3 + Lb2.sum = d) (hC_sum : V₁ + V₂ + Lc2.sum + sC = d)
    (hrest_s : rest.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hrest_p : ∀ x ∈ rest, 2 ≤ x ∧ x ≤ 3) (hLc2_p : ∀ y ∈ Lc2, 2 ≤ y ∧ y ≤ V₂)
    (hb1 : ∀ x ∈ rest, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y) (hble : ∀ x ∈ rest, x ≤ W₁) (hcle : ∀ y ∈ Lc, y ≤ V₁)
    (hgb : maxGapOk (W₁ - 2) rest) (hgc : maxGapOk (V₁ - 2) Lc)
    (hnot_all_b : ∃ x ∈ rest, x < W₁) (hnot_all_c : ∃ y ∈ Lc, y < V₁)
    (hsp2 : (∃ x ∈ rest, x + 2 ≤ W₁) ∨ (∃ y ∈ Lc, y + 2 ≤ V₁))
    (hW13 : 3 ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁) (hWV8 : W₁ + V₁ ≤ 8)
    (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA) (hrest_ne : 1 ≤ rest.length) (hLc2_ne : 1 ≤ Lc2.length)
    (hrC_def : rC = if V₂ = 3 then 0 else 1) (hrC_sum : rC + oC + 1 = sC) (hLc_def : Lc = List.replicate oC 1 ++ Lc2)
    (hrest_sum : rest.sum + 2 = Lb2.sum) (hrest_len : rest.length + 1 = Lb2.length)
    (hLc_sum : Lc.sum = oC + Lc2.sum) (hLc_len : Lc.length = oC + Lc2.length)
    (hrest_filt : rest.filter (fun x => decide (2 ≤ x)) = rest) (hLc_filt : Lc.filter (fun y => decide (2 ≤ y)) = Lc2)
    (hB_out : W₁ ::ₘ 3 ::ₘ ((rest : Multiset ℕ) + {2} + Multiset.replicate 0 1) = b)
    (hC_out : V₁ ::ₘ V₂ ::ₘ ((Lc : Multiset ℕ) + {1} + Multiset.replicate rC 1) = c)
    (ht2 : HasMultiTreeEdgeAt 3 (1 ::ₘ ({2} : Multiset ℕ)) (2 ::ₘ ({1} : Multiset ℕ)) 1 2)
    (hm1_ok : 1 ≤ 0 + rC ∨ (3 - 1 = 1 ∧ V₂ - 2 = 2) ∨ (V₂ - 2 = 1 ∧ 3 - 1 = 2))
    (h35q4 : ¬ (W₁ = 3 ∧ V₁ = 5 ∧ V₂ = 5 ∧ q = 4)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hlow35 : W₁ = 3 ∧ V₁ = 5 ∧ V₂ = 5 ∧ Lc2.sum + 4 < p
  · rcases hlow35 with ⟨rfl, rfl, rfl, hlow⟩
    have hq5 : 5 ≤ q := by by_contra h; apply h35q4; exact ⟨rfl, rfl, rfl, by clear * - h hq4; omega⟩
    have h2r : 2 ∈ rest := by
      rcases hnot_all_b with ⟨x, hx, hlt⟩
      have := (hrest_p x hx).1; have : x = 2 := by clear * - this hlt; omega
      exact this ▸ hx
    have hrC1 : rC = 1 := by rw [hrC_def]; decide
    have hres := h4_sub3_35_peel2_lowLc (d := d) (p := p) (q := q) (sA := sA) (oC := oC)
      (Lb := rest) (Lc2 := Lc2) (Lc := Lc) hq5 hqp hp7 hsA1 hd_eq hrest_s hsc hrest_p hLc2_p
      hLc_def h2r hrest_ne hLc2_ne hgb hgc
      (by clear * - hB_card hC_card hbc_card hrest_len hLc_len hrC_sum hrC1 hq5 hp7; omega)
      (by clear * - hB_sum hrest_sum; omega) (by clear * - hC_sum hLc_sum hrC_sum hrC1; omega) hlow
    have hC_out1 : 5 ::ₘ 5 ::ₘ ((Lc : Multiset ℕ) + {1} + Multiset.replicate 1 1) = c := hrC1 ▸ hC_out
    rw [← ha_eq, hB_out, hC_out1] at hres; exact hres
  · have hV2_le5 : V₂ ≤ 5 := by clear * - hW13 hV21 hWV8; omega
    have hres := h4_gc_super_f3_78_gen (d := d) (p := p) (q := q) (sA := sA) (d₂ := 3)
      (W₁ := W₁) (W₂ := 3) (V₁ := V₁) (V₂ := V₂) (w₂ := 1) (v₂ := 2) (rB := 0) (rC := rC)
      (B₂' := {2}) (C₂' := {1}) (Lb := rest) (Lc := Lc)
      hq4 hqp hp7 le_rfl (by clear * - hsA1; omega) hd_eq (by simp) (by simp) (by simp) ht2
      le_rfl (by decide) (by decide) (by clear * - hV23; omega) (by clear * - hV23; omega)
      hW13 (by clear * - hV23 hV21; omega) hWV7 hWV8 hW13 hV21
      (by rw [hrC_def]; split_ifs <;> omega)
      (fun hr1 => by
        rw [hrC_def] at hr1; split_ifs at hr1 with h
        · omega
        · clear * - h hV23; omega)
      (fun _ hr1 => ⟨fun h => by omega, fun _ => by
        rw [hrC_def] at hr1; split_ifs at hr1 with h
        · omega
        · clear * - h hV23 hV21; omega⟩)
      (by clear * - hq4; omega)
      (by
        rw [hrC_def]; split_ifs with h
        · clear * - h hq4; omega
        · by_contra hlt; apply h35q4; clear * - hlt hV2_le5 hV21 hW13 hWV8 hq4; omega)
      hrest_s hsc hb1 hc1 hble hcle hgb hgc hnot_all_b hnot_all_c hsp2 hrest_ne (by clear * - hLc_len hLc2_ne; omega)
      (by clear * - hB_card hC_card hbc_card hrest_len hLc_len hrC_sum hq4 hp7; omega)
      (by simp; clear * - hB_sum hrest_sum; omega)
      (by simp; clear * - hC_sum hLc_sum hrC_sum; omega)
      hm1_ok
      (fun _ => by rw [hrest_filt, hLc_filt]; rw [hrC_def]; split_ifs with h <;> clear * - h hV2_le5 hsA1 hLc_len hrC_sum hWV8 <;> omega)
      (fun h7 => by
        rw [hrest_filt, hLc_filt]
        clear * - h7 hW13 hV21 hsA1 hsC2 hLc_len hrC_sum; omega)
      (fun hp7e hW4e hV3e => by
        by_contra hno; push Not at hno
        have hB_ub := h4_list_sum_le_mul rest (U := 3) (fun x hx => (hrest_p x hx).2)
        have hC_ub := h4_list_sum_le_mul Lc2 (U := 2) (fun y hy => by have := hno.2 y (by rw [hLc_filt]; exact hy); omega)
        have hV23' : V₂ = 3 := by clear * - hV3e hV21 hV23; omega
        clear * - hB_ub hC_ub hB_sum hrest_sum hC_sum hB_card hC_card hbc_card hrest_len hd_eq hp7e hW4e hV3e hV23' hsA1 hsC2 hqp; omega)
      (fun hp7e hW3e hV4e => by
        by_contra hno; push Not at hno
        have hB_ub := h4_list_sum_le_mul rest (U := 2) (fun x hx => by have := hno.2 x (by rw [hrest_filt]; exact hx); omega)
        have hC_ub := h4_list_sum_le_mul Lc2 (U := 3) (fun y hy => by have := hno.1 y (by rw [hLc_filt]; exact hy); omega)
        clear * - hB_ub hC_ub hB_sum hrest_sum hC_sum hB_card hC_card hbc_card hrest_len hd_eq hp7e hW3e hV4e hV21 hsA1 hsC2 hqp; omega)
      (fun hlt => by
        rw [hLc_filt] at hlt
        by_cases hV25 : V₂ = 5
        · exfalso; apply hlow35; exact ⟨by clear * - hV25 hV21 hW13 hWV8; omega, by clear * - hV25 hV21 hW13 hWV8; omega, hV25, by clear * - hlt hV25 hV21 hW13 hWV8; omega⟩
        · exact ⟨by clear * - hV25 hV2_le5; omega, by clear * - hq4; omega⟩)
      (fun hlt => by
        rw [hrest_filt] at hlt; exfalso; clear * - hlt hB_sum hrest_sum hd_eq hq4 hsA1 hW13; omega)
    rw [← ha_eq, hB_out, hC_out] at hres; exact hres

/-- Helper: edge branch of `h4_sub3_W3_has2` when `W₁ = 4, rest = [3^m] (m ≥ 2), 4 ≤ V₂, sC = 2`:
    peels one `3` (`d₂ = 4, w₂ = 1, v₂ = 3`) so `2` remains in `Lb'` (`2 + 2 = 4 ≤ W₁`). -/
private lemma h4_sub3_W3_has2_peel3
    {d p q sA V₁ V₂ sC : ℕ} {a b c : Multiset ℕ} {Lb2 rest Lc2 : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = 4 ::ₘ 3 ::ₘ (Lb2 : Multiset ℕ))
    (hc_eq : c = V₁ ::ₘ V₂ ::ₘ ((Lc2 : Multiset ℕ) + Multiset.replicate sC 1))
    (hB_card : b.card = 2 + Lb2.length) (hC_card : c.card = 2 + Lc2.length + sC) (hbc_card : b.card + c.card = p + q)
    (hB_sum : 4 + 3 + Lb2.sum = d) (hC_sum : V₁ + V₂ + Lc2.sum + sC = d)
    (hLb : Lb2 = 2 :: rest) (hrest_s : rest.Pairwise (· ≤ ·)) (hsc2 : Lc2.Pairwise (· ≤ ·))
    (hall3r : ∀ x ∈ rest, x = 3) (hLc2_p : ∀ y ∈ Lc2, 2 ≤ y ∧ y ≤ V₂)
    (hV24 : 4 ≤ V₂) (hV21 : V₂ ≤ V₁) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA) (hLc2_ne : 1 ≤ Lc2.length)
    (hnot_all_c2 : ∃ y ∈ Lc2, y < V₁) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hrest_ge2 : 2 ≤ rest.length := by
    have hreq := h4_list_eq_replicate_of_all_eq hall3r
    rw [hLb, hreq] at hB_sum; simp at hB_sum; clear * - hB_sum hd_eq hq4 hp7 hsA1; omega
  rcases List.exists_cons_of_ne_nil (l := rest) (by intro h; simp [h] at hrest_ge2) with ⟨y0, rest', hR⟩
  have hy0 : y0 = 3 := hall3r y0 (by rw [hR]; exact List.mem_cons_self ..)
  subst hy0
  set Lb' : List ℕ := 2 :: rest'
  obtain ⟨rC', hrC'_def⟩ : ∃ x, x = if V₂ = 4 then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨oC', hoC'_def⟩ : ∃ x, x = sC - 1 - rC' := ⟨_, rfl⟩
  have hrC'_sum : rC' + oC' + 1 = sC := by rw [hoC'_def, hrC'_def]; split_ifs <;> clear * - hsC2 <;> omega
  set Lc' : List ℕ := List.replicate oC' 1 ++ Lc2
  have hLb'_s : Lb'.Pairwise (· ≤ ·) := List.pairwise_cons.mpr
    ⟨fun x hx => by have := hall3r x (by rw [hR]; exact List.mem_cons_of_mem _ hx); omega,
     (List.pairwise_cons.mp (hR ▸ hrest_s)).2⟩
  have hLb'_p : ∀ x ∈ Lb', 2 ≤ x ∧ x ≤ 3 := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | h; · decide
    · have := hall3r x (by rw [hR]; exact List.mem_cons_of_mem _ h); omega
  have hsc' : Lc'.Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), hsc2, fun x hx y hy => by
      rw [List.eq_of_mem_replicate hx]; have := (hLc2_p y hy).1; omega⟩
  have hc1' : ∀ y ∈ Lc', 1 ≤ y := fun y hy => by
    rcases List.mem_append.mp hy with h | h
    · rw [List.eq_of_mem_replicate h]
    · exact le_trans (by decide) (hLc2_p y h).1
  have hcle' : ∀ y ∈ Lc', y ≤ V₁ := fun y hy => by
    rcases List.mem_append.mp hy with h | h
    · rw [List.eq_of_mem_replicate h]; clear * - hV24 hV21; omega
    · exact le_trans (hLc2_p y h).2 hV21
  have hgb' : maxGapOk (4 - 2) Lb' := maxGapOk_of_le (by decide) hLb'_s (fun x hx => le_trans (by decide) (hLb'_p x hx).1)
    (fun x hx => by have := (hLb'_p x hx).2; omega)
  have hgc' : maxGapOk (V₁ - 2) Lc' :=
    maxGapOk_of_not_const1 (by clear * - hV24 hV21; omega) hsc' hc1' hcle' (fun hall => by
      rcases hnot_all_c2 with ⟨y, hy, hlt⟩
      rcases hall y (List.mem_append.mpr (Or.inr hy)) with h1 | hV
      · have := (hLc2_p y hy).1; omega
      · omega)
  have hLb'_sum : Lb'.sum + 3 = Lb2.sum := by simp [Lb', hLb, hR]; omega
  have hLb'_len : Lb'.length + 1 = Lb2.length := by simp [Lb', hLb, hR]
  have hLc'_sum : Lc'.sum = oC' + Lc2.sum := by simp [Lc']
  have hLc'_len : Lc'.length = oC' + Lc2.length := by simp [Lc']
  have hB_out' : 4 ::ₘ 3 ::ₘ ((Lb' : Multiset ℕ) + {3} + Multiset.replicate 0 1) = b := by
    rw [hb_eq, hLb, hR, Multiset.replicate_zero, add_zero]; simp only [Lb', multiset_coe_cons_eq]
    exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons, Multiset.count_add, Multiset.count_singleton]; ac_rfl
  have hC_out' : V₁ ::ₘ V₂ ::ₘ ((Lc' : Multiset ℕ) + {1} + Multiset.replicate rC' 1) = c := by
    rw [hc_eq]; congr 1; congr 1; simp only [Lc', ← Multiset.coe_add, Multiset.coe_replicate]
    have hrep : Multiset.replicate oC' 1 + {1} + Multiset.replicate rC' 1 = Multiset.replicate sC 1 := by
      rw [← Multiset.replicate_one, ← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1; clear * - hrC'_sum; omega
    rw [← hrep]; exact Multiset.ext.mpr fun t => by simp only [Multiset.count_add]; ac_rfl
  have ht2' : HasMultiTreeEdgeAt 4 (1 ::ₘ ({3} : Multiset ℕ)) (3 ::ₘ ({1} : Multiset ℕ)) 1 3 :=
    by simpa using h4_edgeAt_x1 (w₂ := 1) (x := 3) le_rfl (by decide)
  have hm1_ok' : 1 ≤ 0 + rC' ∨ (3 - 1 = 1 ∧ V₂ - 3 = 2) ∨ (V₂ - 3 = 1 ∧ 3 - 1 = 2) := by
    rw [hrC'_def]; split_ifs with h
    · exact Or.inr (Or.inr ⟨by omega, rfl⟩)
    · exact Or.inl le_rfl
  have hnot_all_c' : ∃ y ∈ Lc', y < V₁ := by
    rcases hnot_all_c2 with ⟨y, hy, hlt⟩; exact ⟨y, List.mem_append.mpr (Or.inr hy), hlt⟩
  have hLb'_filt : Lb'.filter (fun x => decide (2 ≤ x)) = Lb' :=
    List.filter_eq_self.mpr (fun x hx => decide_eq_true (hLb'_p x hx).1)
  by_cases hV15 : 5 ≤ V₁
  · have hres := h4_gc_super_f3_ge9 (d := d) (p := p) (q := q) (sA := sA) (d₂ := 4)
      (W₁ := 4) (W₂ := 3) (V₁ := V₁) (V₂ := V₂) (w₂ := 1) (v₂ := 3) (rB := 0) (rC := rC')
      (B₂' := {3}) (C₂' := {1}) (Lb := Lb') (Lc := Lc')
      hq4 hqp hp7 (by decide) (by clear * - hsA1; omega) hd_eq (by simp) (by simp) (by simp) ht2'
      le_rfl (by decide) (by decide) (by clear * - hV24; omega) (by clear * - hV24; omega)
      (by decide) (by clear * - hV15; omega) (by clear * - hV15; omega) (by decide) hV21
      (by rw [hrC'_def]; split_ifs <;> omega)
      hLb'_s hsc' (fun x hx => le_trans (by decide) (hLb'_p x hx).1) hc1'
      (fun x hx => by have := (hLb'_p x hx).2; omega) hcle' hgb' hgc'
      ⟨2, List.mem_cons_self .., by decide⟩ hnot_all_c' (Or.inl ⟨2, List.mem_cons_self .., by decide⟩)
      (by simp [Lb']) (by clear * - hLc'_len hLc2_ne; omega)
      (by clear * - hB_card hC_card hbc_card hLb'_len hLc'_len hrC'_sum hq4 hp7; omega)
      (by simp; clear * - hB_sum hLb'_sum; omega) (by simp; clear * - hC_sum hLc'_sum hrC'_sum; omega)
      hm1_ok'
      (fun _ => by
        rw [hLb'_filt]
        have hge := list_sum_ge_two_len (fun x hx => (hLb'_p x hx).1)
        have hne : 1 ≤ Lb'.length := by simp [Lb']
        clear * - hge hne; omega)
      (fun _ => by omega)
      (fun _ => by rw [hrC'_def]; split_ifs <;> omega)
      (fun _ => by omega)
    rw [← ha_eq, hB_out', hC_out'] at hres; exact hres
  · have hV14 : V₁ = 4 := by clear * - hV15 hV24 hV21; omega
    have hV24e : V₂ = 4 := by clear * - hV14 hV24 hV21; omega
    have hr0 : rC' = 0 := by rw [hrC'_def, if_pos hV24e]
    have ho1 : 1 ≤ oC' := by clear * - hr0 hrC'_sum hsC2; omega
    have hLc'_filt : Lc'.filter (fun y => decide (2 ≤ y)) = Lc2 := by
      simp only [Lc', List.filter_append]
      rw [List.filter_eq_nil_iff.mpr (fun y hy => by rw [List.eq_of_mem_replicate hy]; decide), List.nil_append]
      exact List.filter_eq_self.mpr (fun y hy => decide_eq_true (hLc2_p y hy).1)
    have hres := h4_gc_super_f3_78_gen (d := d) (p := p) (q := q) (sA := sA) (d₂ := 4)
      (W₁ := 4) (W₂ := 3) (V₁ := 4) (V₂ := 4) (w₂ := 1) (v₂ := 3) (rB := 0) (rC := 0)
      (B₂' := {3}) (C₂' := {1}) (Lb := Lb') (Lc := Lc')
      hq4 hqp hp7 (by decide) (by clear * - hsA1; omega) hd_eq (by simp) (by simp) (by simp) ht2'
      le_rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) le_rfl (by decide) (fun h => by omega) (fun _ h => by omega)
      (by clear * - hq4; omega) (by clear * - hq4; omega)
      hLb'_s hsc' (fun x hx => le_trans (by decide) (hLb'_p x hx).1) hc1'
      (fun x hx => by have := (hLb'_p x hx).2; omega) (hV14 ▸ hcle') hgb' (hV14 ▸ hgc')
      ⟨2, List.mem_cons_self .., by decide⟩ (hV14 ▸ hnot_all_c') (Or.inl ⟨2, List.mem_cons_self .., by decide⟩)
      (by simp [Lb']) (by clear * - hLc'_len hLc2_ne; omega)
      (by clear * - hB_card hC_card hbc_card hLb'_len hLc'_len hrC'_sum hr0 hq4 hp7; omega)
      (by simp; clear * - hB_sum hLb'_sum; omega) (by simp; clear * - hC_sum hLc'_sum hrC'_sum hr0 hV14 hV24e; omega)
      (Or.inr (Or.inr ⟨rfl, rfl⟩))
      (fun _ => by rw [hLb'_filt, hLc'_filt]; clear * - hLc'_len ho1 hsA1; omega)
      (fun h => by omega) (fun _ _ h => by omega) (fun _ h => by omega)
      (fun _ => ⟨by decide, by clear * - hq4; omega⟩)
      (fun _ => ⟨by decide, by clear * - hq4; omega⟩)
    have hC_out4 : 4 ::ₘ 4 ::ₘ ((Lc' : Multiset ℕ) + {1} + Multiset.replicate 0 1) = c := by
      simpa only [hV14, hV24e, hr0] using hC_out'
    rw [← ha_eq, hB_out', hC_out4] at hres; exact hres

/-- `Sub 3`, Case 3.2: `W₂ = 3, 2 ≤ Lb2.length, 2 ∈ Lb2`.
    Peels `2` (`d₂ = 3, w₂ = 1, v₂ = 2`) with zero `O2/BT` exceptions! -/
private lemma h4_sub3_W3_has2
    {d p q sA W₁ V₁ V₂ sC : ℕ} {a b c : Multiset ℕ} {Lb2 Lc2 : List ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hbc_card : b.card + c.card = p + q)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ (Lb2 : Multiset ℕ))
    (hc_eq : c = V₁ ::ₘ V₂ ::ₘ ((Lc2 : Multiset ℕ) + Multiset.replicate sC 1))
    (hsb2 : Lb2.Pairwise (· ≤ ·)) (hsc2 : Lc2.Pairwise (· ≤ ·))
    (hLb2_p : ∀ x ∈ Lb2, 2 ≤ x ∧ x ≤ 3) (hLc2_p : ∀ y ∈ Lc2, 2 ≤ y ∧ y ≤ V₂)
    (hW13 : 3 ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA) (h2b : 2 ∈ Lb2) (hLb2_ge2 : 2 ≤ Lb2.length) (hLc2_ne : 1 ≤ Lc2.length)
    (hnot_c1_c : ¬ ∀ y ∈ c, y = 1 ∨ y = V₁)
    (hnot_sp1 : ¬ ((∀ x ∈ b, x = 1 ∨ x = W₁ ∨ x = W₁ - 1) ∧ (∀ y ∈ c, y = 1 ∨ y = V₁ ∨ y = V₁ - 1))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases h35q4 : W₁ = 3 ∧ V₁ = 5 ∧ V₂ = 5 ∧ q = 4
  · rcases h35q4 with ⟨rfl, rfl, rfl, rfl⟩
    exact h4_sub3_W3_has2_35q4 hb hc hp7 hd_eq ha_eq hbc_card hb_eq hc_eq hsb2 hsc2 hLb2_p hLc2_p
      hsC2 hsA1 h2b hLb2_ge2 hLc2_ne hnot_c1_c hnot_sp1
  · have hB_card : b.card = 2 + Lb2.length := by rw [hb_eq]; simp; omega
    have hC_card : c.card = 2 + Lc2.length + sC := by rw [hc_eq]; simp; omega
    have hB_sum : W₁ + 3 + Lb2.sum = d := by have := hb.2.1; rw [hb_eq] at this; simp at this; omega
    have hC_sum : V₁ + V₂ + Lc2.sum + sC = d := by have := hc.2.1; rw [hc_eq] at this; simp at this; omega
    rcases List.exists_cons_of_ne_nil (l := Lb2) (by intro h; simp [h] at h2b) with ⟨x0, rest, hLb⟩
    have hx0 : x0 = 2 := by
      have hge := (hLb2_p x0 (by rw [hLb]; exact List.mem_cons_self ..)).1
      rcases List.mem_cons.mp (hLb ▸ h2b) with rfl | hm; · rfl
      · have := (List.pairwise_cons.mp (hLb ▸ hsb2)).1 2 hm; omega
    subst hx0
    have hrest_ne : 1 ≤ rest.length := by rw [hLb] at hLb2_ge2; simp at hLb2_ge2; omega
    have hrest_s : rest.Pairwise (· ≤ ·) := (List.pairwise_cons.mp (hLb ▸ hsb2)).2
    have hrest_p : ∀ x ∈ rest, 2 ≤ x ∧ x ≤ 3 := fun x hx => hLb2_p x (by rw [hLb]; exact List.mem_cons_of_mem _ hx)
    by_cases hconst3 : W₁ = 3 ∧ ∀ x ∈ rest, x = 3
    · rcases hconst3 with ⟨rfl, hall3⟩
      have hrest_eq : rest = List.replicate rest.length 3 := h4_list_eq_replicate_of_all_eq hall3
      rw [hLb, hrest_eq] at hb_eq
      exact h4_sub3_W3_has2_const3 hb hc hq4 hqp hp7 hd_eq ha_eq hbc_card hb_eq hc_eq hsc2 hLc2_p
        (by clear * - hWV7; omega) hV23 hV21 hsC2 hsA1 hrest_ne hLc2_ne hnot_c1_c hnot_sp1
        (fun h => h35q4 ⟨rfl, h.1, h.2.1, h.2.2⟩)
    · have hnot_all_b : ∃ x ∈ rest, x < W₁ := by
        by_cases hW4 : 4 ≤ W₁
        · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil rest (by intro h; simp [h] at hrest_ne)
          exact ⟨x, hx, by have := (hrest_p x hx).2; omega⟩
        · have hW3 : W₁ = 3 := by clear * - hW4 hW13; omega
          have hne3 : ¬ ∀ x ∈ rest, x = 3 := fun hall => hconst3 ⟨hW3, hall⟩
          push Not at hne3; rcases hne3 with ⟨x, hx, hxne⟩
          exact ⟨x, hx, by have := (hrest_p x hx).2; omega⟩
      have hnot_all_c2 : ∃ y ∈ Lc2, y < V₁ := by
        by_cases hlt : V₂ < V₁
        · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil Lc2 (by intro h; simp [h] at hLc2_ne)
          exact ⟨y, hy, lt_of_le_of_lt (hLc2_p y hy).2 hlt⟩
        · have hVeq : V₂ = V₁ := by clear * - hlt hV21; omega
          push Not at hnot_c1_c; rcases hnot_c1_c with ⟨y, hyc, hy1, hyV⟩
          rw [hc_eq, hVeq] at hyc
          rcases Multiset.mem_cons.mp hyc with rfl | h1; · exact absurd rfl hyV
          · rcases Multiset.mem_cons.mp h1 with rfl | h2; · exact absurd rfl hyV
            · rcases Multiset.mem_add.mp h2 with h3 | h3
              · have hm := Multiset.mem_coe.mp h3; exact ⟨y, hm, lt_of_le_of_ne (le_trans (hLc2_p y hm).2 hV21) hyV⟩
              · exact absurd (Multiset.eq_of_mem_replicate h3) hy1
      obtain ⟨rC, hrC_def⟩ : ∃ x, x = if V₂ = 3 then 0 else 1 := ⟨_, rfl⟩
      obtain ⟨oC, hoC_def⟩ : ∃ x, x = sC - 1 - rC := ⟨_, rfl⟩
      have hrC_sum : rC + oC + 1 = sC := by rw [hoC_def, hrC_def]; split_ifs <;> clear * - hsC2 <;> omega
      set Lc : List ℕ := List.replicate oC 1 ++ Lc2
      have hsc : Lc.Pairwise (· ≤ ·) := List.pairwise_append.mpr
        ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), hsc2, fun x hx y hy => by
          rw [List.eq_of_mem_replicate hx]; have := (hLc2_p y hy).1; omega⟩
      have hb1 : ∀ x ∈ rest, 1 ≤ x := fun x hx => le_trans (by decide) (hrest_p x hx).1
      have hble : ∀ x ∈ rest, x ≤ W₁ := fun x hx => le_trans (hrest_p x hx).2 hW13
      have hc1 : ∀ y ∈ Lc, 1 ≤ y := fun y hy => by
        rcases List.mem_append.mp hy with h | h
        · rw [List.eq_of_mem_replicate h]
        · exact le_trans (by decide) (hLc2_p y h).1
      have hcle : ∀ y ∈ Lc, y ≤ V₁ := fun y hy => by
        rcases List.mem_append.mp hy with h | h
        · rw [List.eq_of_mem_replicate h]; clear * - hV23 hV21; omega
        · exact le_trans (hLc2_p y h).2 hV21
      have hgb : maxGapOk (W₁ - 2) rest := maxGapOk_of_not_const1 hW13 hrest_s hb1 hble (fun hall => by
        rcases hnot_all_b with ⟨x, hx, hlt⟩
        rcases hall x hx with h1 | hW
        · have := (hrest_p x hx).1; omega
        · omega)
      have hgc : maxGapOk (V₁ - 2) Lc :=
        maxGapOk_of_not_const1 (by clear * - hV23 hV21; omega) hsc hc1 hcle (fun hall => by
          rcases hnot_all_c2 with ⟨y, hy, hlt⟩
          rcases hall y (List.mem_append.mpr (Or.inr hy)) with h1 | hV
          · have := (hLc2_p y hy).1; omega
          · omega)
      have hsp2_or_peel3 : ((∃ x ∈ rest, x + 2 ≤ W₁) ∨ (∃ y ∈ Lc, y + 2 ≤ V₁)) ∨
          (W₁ = 4 ∧ (∀ x ∈ rest, x = 3) ∧ 4 ≤ V₂) := by
        by_cases hW5 : 5 ≤ W₁
        · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil rest (by intro h; simp [h] at hrest_ne)
          exact Or.inl (Or.inl ⟨x, hx, by have := (hrest_p x hx).2; clear * - this hW5; omega⟩)
        · by_cases hW4 : W₁ = 4
          · by_cases h2r : 2 ∈ rest
            · exact Or.inl (Or.inl ⟨2, h2r, by clear * - hW4; omega⟩)
            · have hall3r : ∀ x ∈ rest, x = 3 := fun x hx => by
                have := hrest_p x hx; have hne : x ≠ 2 := fun h => h2r (h ▸ hx); omega
              by_cases ho1 : 1 ≤ oC
              · exact Or.inl (Or.inr ⟨1, List.mem_append.mpr (Or.inl (List.mem_replicate.mpr ⟨by clear * - ho1; omega, rfl⟩)), by clear * - hV23 hV21; omega⟩)
              · have hV24 : 4 ≤ V₂ := by rw [hrC_def] at hrC_sum; split_ifs at hrC_sum with h <;> clear * - h ho1 hrC_sum hsC2 hV23 <;> omega
                exact Or.inr ⟨hW4, hall3r, hV24⟩
          · have hW3 : W₁ = 3 := by clear * - hW5 hW4 hW13; omega
            left
            by_cases hV2_gap : V₂ + 2 ≤ V₁
            · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil Lc2 (by intro h; simp [h] at hLc2_ne)
              exact Or.inr ⟨y, List.mem_append.mpr (Or.inr hy), by have := (hLc2_p y hy).2; omega⟩
            · by_contra hno; push Not at hno; apply hnot_sp1
              refine ⟨fun x hxb => ?_, fun y hyc => ?_⟩
              · rw [hb_eq, hW3] at hxb; rw [hW3]
                rcases Multiset.mem_cons.mp hxb with rfl | h1
                · exact Or.inr (Or.inl rfl)
                · rcases Multiset.mem_cons.mp h1 with rfl | h2
                  · exact Or.inr (Or.inl rfl)
                  · have := hLb2_p x (Multiset.mem_coe.mp h2); omega
              · rw [hc_eq] at hyc
                rcases Multiset.mem_cons.mp hyc with rfl | h1
                · exact Or.inr (Or.inl rfl)
                · rcases Multiset.mem_cons.mp h1 with rfl | h2
                  · clear * - hV2_gap hV21; omega
                  · rcases Multiset.mem_add.mp h2 with h3 | h3
                    · have hm := Multiset.mem_coe.mp h3
                      have := hno.2 y (List.mem_append.mpr (Or.inr hm)); have := le_trans (hLc2_p y hm).2 hV21; omega
                    · exact Or.inl (Multiset.eq_of_mem_replicate h3)
      rcases hsp2_or_peel3 with hsp2 | ⟨rfl, hall3r, hV24⟩
      · have hrest_sum : rest.sum + 2 = Lb2.sum := by rw [hLb]; simp; omega
        have hrest_len : rest.length + 1 = Lb2.length := by rw [hLb]; simp
        have hLc_sum : Lc.sum = oC + Lc2.sum := by simp [Lc]
        have hLc_len : Lc.length = oC + Lc2.length := by simp [Lc]
        have hrest_filt : rest.filter (fun x => decide (2 ≤ x)) = rest :=
          List.filter_eq_self.mpr (fun x hx => decide_eq_true (hrest_p x hx).1)
        have hLc_filt : Lc.filter (fun y => decide (2 ≤ y)) = Lc2 := by
          simp only [Lc, List.filter_append]
          rw [List.filter_eq_nil_iff.mpr (fun y hy => by rw [List.eq_of_mem_replicate hy]; decide), List.nil_append]
          exact List.filter_eq_self.mpr (fun y hy => decide_eq_true (hLc2_p y hy).1)
        have hB_out : W₁ ::ₘ 3 ::ₘ ((rest : Multiset ℕ) + {2} + Multiset.replicate 0 1) = b := by
          rw [hb_eq, hLb, Multiset.replicate_zero, add_zero, multiset_coe_cons_eq]
          exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons, Multiset.count_add, Multiset.count_singleton]
        have hC_out : V₁ ::ₘ V₂ ::ₘ ((Lc : Multiset ℕ) + {1} + Multiset.replicate rC 1) = c := by
          rw [hc_eq]; congr 1; congr 1; simp only [Lc, ← Multiset.coe_add, Multiset.coe_replicate]
          have hrep : Multiset.replicate oC 1 + {1} + Multiset.replicate rC 1 = Multiset.replicate sC 1 := by
            rw [← Multiset.replicate_one, ← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1; clear * - hrC_sum; omega
          rw [← hrep]; exact Multiset.ext.mpr fun t => by simp only [Multiset.count_add]; ac_rfl
        have ht2 : HasMultiTreeEdgeAt 3 (1 ::ₘ ({2} : Multiset ℕ)) (2 ::ₘ ({1} : Multiset ℕ)) 1 2 :=
          by simpa using h4_edgeAt_x1 (w₂ := 1) (x := 2) le_rfl le_rfl
        have hm1_ok : 1 ≤ 0 + rC ∨ (3 - 1 = 1 ∧ V₂ - 2 = 2) ∨ (V₂ - 2 = 1 ∧ 3 - 1 = 2) := by
          rw [hrC_def]; split_ifs with h
          · exact Or.inr (Or.inr ⟨by omega, rfl⟩)
          · exact Or.inl le_rfl
        have hnot_all_c : ∃ y ∈ Lc, y < V₁ := by
          rcases hnot_all_c2 with ⟨y, hy, hlt⟩; exact ⟨y, List.mem_append.mpr (Or.inr hy), hlt⟩
        by_cases hWV9 : 9 ≤ W₁ + V₁
        · have hres := h4_gc_super_f3_ge9 (d := d) (p := p) (q := q) (sA := sA) (d₂ := 3)
            (W₁ := W₁) (W₂ := 3) (V₁ := V₁) (V₂ := V₂) (w₂ := 1) (v₂ := 2) (rB := 0) (rC := rC)
            (B₂' := {2}) (C₂' := {1}) (Lb := rest) (Lc := Lc)
            hq4 hqp hp7 le_rfl (by clear * - hsA1; omega) hd_eq (by simp) (by simp) (by simp) ht2
            le_rfl (by decide) (by decide) (by clear * - hV23; omega) (by clear * - hV23; omega)
            hW13 (by clear * - hV23 hV21; omega) hWV9 hW13 hV21
            (by rw [hrC_def]; split_ifs <;> omega)
            hrest_s hsc hb1 hc1 hble hcle hgb hgc hnot_all_b hnot_all_c hsp2 hrest_ne (by clear * - hLc_len hLc2_ne; omega)
            (by clear * - hB_card hC_card hbc_card hrest_len hLc_len hrC_sum hq4 hp7; omega)
            (by simp; clear * - hB_sum hrest_sum; omega) (by simp; clear * - hC_sum hLc_sum hrC_sum; omega)
            hm1_ok
            (fun _ => by
              rw [hrest_filt]
              have hge := list_sum_ge_two_len (fun x hx => (hrest_p x hx).1)
              clear * - hge hrest_ne hsA1; omega)
            (fun _ => by clear * - hsA1; omega)
            (fun _ => by rw [hrC_def]; split_ifs <;> clear * - hsA1 <;> omega)
            (fun _ => by clear * - hsA1; omega)
          rw [← ha_eq, hB_out, hC_out] at hres; exact hres
        · exact h4_sub3_W3_has2_peel2_78 hq4 hqp hp7 hd_eq ha_eq hB_card hC_card hbc_card hB_sum hC_sum
            hrest_s hsc hrest_p hLc2_p hb1 hc1 hble hcle hgb hgc hnot_all_b hnot_all_c hsp2
            hW13 hV23 hV21 hWV7 (by clear * - hWV9; omega) hsC2 hsA1 hrest_ne hLc2_ne hrC_def hrC_sum rfl
            hrest_sum hrest_len hLc_sum hLc_len hrest_filt hLc_filt hB_out hC_out ht2 hm1_ok h35q4
      · exact h4_sub3_W3_has2_peel3 hq4 hqp hp7 hd_eq ha_eq hb_eq hc_eq hB_card hC_card hbc_card hB_sum hC_sum
          hLb hrest_s hsc2 hall3r hLc2_p hV24 hV21 hsC2 hsA1 hLc2_ne hnot_all_c2



-- ============================================================================
-- H4 Part B2 Sub 3c1: `h4_sub3_W3_no2` (`W₂ = 3, 2 ∉ Lb2, 2 ≤ Lb2.length`)
-- ============================================================================

/-- Helper: `W₁ = 4, V₁ = 4, V₂ = 4, W₂ = 3, Lb2 = [3^m] (m ≥ 2), 2 ∈ Lc2`.
    Peels one `3` (`d₂ = 4, w₂ = 1, v₂ = 3, rC = 0` `m1_free`) and applies `h4_gc_super_f3_78_gen`. -/
private lemma h4_sub3_W3_no2_444
    {d p q sA sC m : ℕ} {a b c : Multiset ℕ} {Lc2 : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = 4 ::ₘ 3 ::ₘ Multiset.replicate m 3)
    (hc_eq : c = 4 ::ₘ 4 ::ₘ ((Lc2 : Multiset ℕ) + Multiset.replicate sC 1))
    (hB_card : b.card = 2 + m) (hC_card : c.card = 2 + Lc2.length + sC) (hbc_card : b.card + c.card = p + q)
    (hB_sum : 3 * m + 7 = d) (hC_sum : 8 + Lc2.sum + sC = d)
    (hsc2 : Lc2.Pairwise (· ≤ ·)) (hLc2_p : ∀ y ∈ Lc2, 2 ≤ y ∧ y ≤ 4)
    (h2c : 2 ∈ Lc2) (hm2 : 2 ≤ m) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Lb : List ℕ := List.replicate (m - 1) 3
  set Lc : List ℕ := List.replicate (sC - 1) 1 ++ Lc2
  have hLb_s : Lb.Pairwise (· ≤ ·) := List.pairwise_replicate.mpr (Or.inr le_rfl)
  have hLc_s : Lc.Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), hsc2, fun x hx y hy => by
      rw [List.eq_of_mem_replicate hx]; have := (hLc2_p y hy).1; omega⟩
  have hb1 : ∀ x ∈ Lb, 1 ≤ x := fun x hx => by rw [List.eq_of_mem_replicate hx]; decide
  have hc1 : ∀ y ∈ Lc, 1 ≤ y := fun y hy => by
    rcases List.mem_append.mp hy with h | h
    · rw [List.eq_of_mem_replicate h]
    · exact le_trans (by decide) (hLc2_p y h).1
  have hble : ∀ x ∈ Lb, x ≤ 4 := fun x hx => by rw [List.eq_of_mem_replicate hx]; decide
  have hcle : ∀ y ∈ Lc, y ≤ 4 := fun y hy => by
    rcases List.mem_append.mp hy with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · exact (hLc2_p y h).2
  have hgb : maxGapOk (4 - 2) Lb :=
    maxGapOk_of_le (by decide) hLb_s hb1 (fun x hx => by rw [List.eq_of_mem_replicate hx])
  have hgc : maxGapOk (4 - 2) Lc :=
    maxGapOk_of_not_const1 (by decide) hLc_s hc1 hcle (fun hall => by
      rcases hall 2 (List.mem_append.mpr (Or.inr h2c)) with h1 | h4 <;> omega)
  have ht2 : HasMultiTreeEdgeAt 4 (1 ::ₘ ({3} : Multiset ℕ)) (3 ::ₘ ({1} : Multiset ℕ)) 1 3 := by
    simpa using h4_edgeAt_x1 (w₂ := 1) (x := 3) le_rfl (by decide)
  have hB_out : 4 ::ₘ 3 ::ₘ ((Lb : Multiset ℕ) + {3} + Multiset.replicate 0 1) = b := by
    rw [hb_eq, Multiset.replicate_zero, add_zero]; simp only [Lb, Multiset.coe_replicate]
    rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ, Nat.sub_add_cancel (by omega)]
  have hC_out : 4 ::ₘ 4 ::ₘ ((Lc : Multiset ℕ) + {1} + Multiset.replicate 0 1) = c := by
    rw [hc_eq, Multiset.replicate_zero, add_zero]; congr 1; congr 1
    simp only [Lc, ← Multiset.coe_add, Multiset.coe_replicate]
    have hrep : Multiset.replicate (sC - 1) 1 + {1} = Multiset.replicate sC 1 := by
      rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ, Nat.sub_add_cancel (by omega)]
    rw [← hrep]; exact Multiset.ext.mpr fun t => by simp only [Multiset.count_add]; ac_rfl
  have hres := h4_gc_super_f3_78_gen (d := d) (p := p) (q := q) (sA := sA) (d₂ := 4)
    (W₁ := 4) (W₂ := 3) (V₁ := 4) (V₂ := 4) (w₂ := 1) (v₂ := 3) (rB := 0) (rC := 0)
    (B₂' := {3}) (C₂' := {1}) (Lb := Lb) (Lc := Lc)
    hq4 hqp hp7 (by decide) (by omega) hd_eq (by simp) (by simp) (by simp) ht2
    le_rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) le_rfl (by decide) (fun h => by omega) (fun _ h => by omega)
    (by omega) (by omega)
    hLb_s hLc_s hb1 hc1 hble hcle hgb hgc
    ⟨3, List.mem_replicate.mpr ⟨by omega, rfl⟩, by decide⟩
    ⟨2, List.mem_append.mpr (Or.inr h2c), by decide⟩
    (Or.inr ⟨2, List.mem_append.mpr (Or.inr h2c), by decide⟩)
    (by simp [Lb]; omega) (by simp [Lc]; omega)
    (by simp [Lb, Lc]; clear * - hB_card hC_card hbc_card hm2 hsC2 hq4 hp7; omega)
    (by simp [Lb]; clear * - hB_sum hm2; omega)
    (by simp [Lc]; clear * - hC_sum hsC2; omega)
    (Or.inr (Or.inr ⟨rfl, rfl⟩))
    (fun _ => by omega) (fun h => by omega)
    (fun _ _ h => by omega) (fun _ h _ => by omega)
    (fun _ => by omega) (fun _ => by omega)
  rw [← ha_eq, hB_out, hC_out] at hres; exact hres

/-- `Sub 3.3`, Branch 1: `W₂ = 3, 2 ∉ Lb2, 2 ≤ Lb2.length, 4 ≤ V₂`. -/
private lemma h4_sub3_W3_no2_Vge4
    {d p q sA W₁ V₁ V₂ sC m : ℕ} {a b c : Multiset ℕ} {Lc2 : List ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hbc_card : b.card + c.card = p + q)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ Multiset.replicate m 3)
    (hc_eq : c = V₁ ::ₘ V₂ ::ₘ ((Lc2 : Multiset ℕ) + Multiset.replicate sC 1))
    (hsc2 : Lc2.Pairwise (· ≤ ·)) (hLc2_p : ∀ y ∈ Lc2, 2 ≤ y ∧ y ≤ V₂)
    (hW14 : 4 ≤ W₁) (hV24 : 4 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hm2 : 2 ≤ m) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA) (hLc2_ne : 1 ≤ Lc2.length)
    (hnot_c1_c : ¬ ∀ y ∈ c, y = 1 ∨ y = V₁)
    (hnot_sp1 : ¬ ((∀ x ∈ b, x = 1 ∨ x = W₁ ∨ x = W₁ - 1) ∧ (∀ y ∈ c, y = 1 ∨ y = V₁ ∨ y = V₁ - 1))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB_card : b.card = 2 + m := by rw [hb_eq]; simp; omega
  have hC_card : c.card = 2 + Lc2.length + sC := by rw [hc_eq]; simp; omega
  have hB_sum : W₁ + 3 * m + 3 = d := by have := hb.2.1; rw [hb_eq] at this; simp at this; omega
  have hC_sum : V₁ + V₂ + Lc2.sum + sC = d := by have := hc.2.1; rw [hc_eq] at this; simp at this; omega
  have hnot_all_c2 : ∃ y ∈ Lc2, y < V₁ := by
    by_cases hlt : V₂ < V₁
    · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil Lc2 (by intro h; simp [h] at hLc2_ne)
      exact ⟨y, hy, lt_of_le_of_lt (hLc2_p y hy).2 hlt⟩
    · have hVeq : V₂ = V₁ := by omega
      push Not at hnot_c1_c; rcases hnot_c1_c with ⟨y, hyc, hy1, hyV⟩
      rw [hc_eq, hVeq] at hyc
      rcases Multiset.mem_cons.mp hyc with rfl | h1; · exact absurd rfl hyV
      · rcases Multiset.mem_cons.mp h1 with rfl | h2; · exact absurd rfl hyV
        · rcases Multiset.mem_add.mp h2 with h3 | h3
          · have hm := Multiset.mem_coe.mp h3; exact ⟨y, hm, lt_of_le_of_ne (le_trans (hLc2_p y hm).2 hV21) hyV⟩
          · exact absurd (Multiset.eq_of_mem_replicate h3) hy1
  have hsp2_if4 : W₁ = 4 → ∃ y ∈ Lc2, y + 2 ≤ V₁ := fun hW4 => by
    by_cases hV2g : V₂ + 2 ≤ V₁
    · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil Lc2 (by intro h; simp [h] at hLc2_ne)
      exact ⟨y, hy, by have := (hLc2_p y hy).2; omega⟩
    · by_contra hno; push Not at hno; apply hnot_sp1
      refine ⟨fun x hxb => ?_, fun y hyc => ?_⟩
      · rw [hb_eq, hW4] at hxb; rw [hW4]
        rcases Multiset.mem_cons.mp hxb with rfl | h1; · exact Or.inr (Or.inl rfl)
        · rcases Multiset.mem_cons.mp h1 with rfl | h2; · exact Or.inr (Or.inr rfl)
          · rw [Multiset.eq_of_mem_replicate h2]; exact Or.inr (Or.inr rfl)
      · rw [hc_eq] at hyc
        rcases Multiset.mem_cons.mp hyc with rfl | h1; · exact Or.inr (Or.inl rfl)
        · rcases Multiset.mem_cons.mp h1 with rfl | h2; · omega
          · rcases Multiset.mem_add.mp h2 with h3 | h3
            · have hm := Multiset.mem_coe.mp h3; have := hno y hm; have := le_trans (hLc2_p y hm).2 hV21; omega
            · exact Or.inl (Multiset.eq_of_mem_replicate h3)
  by_cases hWV9 : 9 ≤ W₁ + V₁
  · set rC := if V₂ = 4 then 0 else 1
    set oC := sC - 1 - rC
    have hrC_sum : rC + oC + 1 = sC := by dsimp only [rC, oC]; split_ifs <;> omega
    set Lb : List ℕ := List.replicate (m - 1) 3
    set Lc : List ℕ := List.replicate oC 1 ++ Lc2
    have hLb_s : Lb.Pairwise (· ≤ ·) := List.pairwise_replicate.mpr (Or.inr le_rfl)
    have hLc_s : Lc.Pairwise (· ≤ ·) := List.pairwise_append.mpr
      ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), hsc2, fun x hx y hy => by
        rw [List.eq_of_mem_replicate hx]; have := (hLc2_p y hy).1; omega⟩
    have hb1 : ∀ x ∈ Lb, 1 ≤ x := fun x hx => by rw [List.eq_of_mem_replicate hx]; decide
    have hc1 : ∀ y ∈ Lc, 1 ≤ y := fun y hy => by
      rcases List.mem_append.mp hy with h | h
      · rw [List.eq_of_mem_replicate h]
      · exact le_trans (by decide) (hLc2_p y h).1
    have hble : ∀ x ∈ Lb, x ≤ W₁ := fun x hx => by rw [List.eq_of_mem_replicate hx]; omega
    have hcle : ∀ y ∈ Lc, y ≤ V₁ := fun y hy => by
      rcases List.mem_append.mp hy with h | h
      · rw [List.eq_of_mem_replicate h]; omega
      · exact le_trans (hLc2_p y h).2 hV21
    have hgb : maxGapOk (W₁ - 2) Lb :=
      maxGapOk_of_le (by omega) hLb_s hb1 (fun x hx => by rw [List.eq_of_mem_replicate hx]; omega)
    have hgc : maxGapOk (V₁ - 2) Lc :=
      maxGapOk_of_not_const1 (by omega) hLc_s hc1 hcle (fun hall => by
        rcases hnot_all_c2 with ⟨y, hy, hlt⟩
        rcases hall y (List.mem_append.mpr (Or.inr hy)) with h1 | hV
        · have := (hLc2_p y hy).1; omega
        · omega)
    have hsp2 : (∃ x ∈ Lb, x + 2 ≤ W₁) ∨ (∃ y ∈ Lc, y + 2 ≤ V₁) := by
      by_cases hW5 : 5 ≤ W₁
      · exact Or.inl ⟨3, List.mem_replicate.mpr ⟨by omega, rfl⟩, by omega⟩
      · rcases hsp2_if4 (by omega) with ⟨y, hy, hle⟩
        exact Or.inr ⟨y, List.mem_append.mpr (Or.inr hy), hle⟩
    have hB_out : W₁ ::ₘ 3 ::ₘ ((Lb : Multiset ℕ) + {3} + Multiset.replicate 0 1) = b := by
      rw [hb_eq, Multiset.replicate_zero, add_zero]; simp only [Lb, Multiset.coe_replicate]
      rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ, Nat.sub_add_cancel (by omega)]
    have hC_out : V₁ ::ₘ V₂ ::ₘ ((Lc : Multiset ℕ) + {1} + Multiset.replicate rC 1) = c := by
      rw [hc_eq]; congr 1; congr 1; simp only [Lc, ← Multiset.coe_add, Multiset.coe_replicate]
      have hrep : Multiset.replicate oC 1 + {1} + Multiset.replicate rC 1 = Multiset.replicate sC 1 := by
        rw [← Multiset.replicate_one, ← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1; omega
      rw [← hrep]; exact Multiset.ext.mpr fun t => by simp only [Multiset.count_add]; ac_rfl
    have ht2 : HasMultiTreeEdgeAt 4 (1 ::ₘ ({3} : Multiset ℕ)) (3 ::ₘ ({1} : Multiset ℕ)) 1 3 := by
      simpa using h4_edgeAt_x1 (w₂ := 1) (x := 3) le_rfl (by decide)
    have hm1_ok : 1 ≤ 0 + rC ∨ (3 - 1 = 1 ∧ V₂ - 3 = 2) ∨ (V₂ - 3 = 1 ∧ 3 - 1 = 2) := by
      dsimp only [rC]; split_ifs with h
      · exact Or.inr (Or.inr ⟨by omega, rfl⟩)
      · exact Or.inl le_rfl
    have hLb_f : Lb.filter (fun x => decide (2 ≤ x)) = Lb :=
      List.filter_eq_self.mpr fun x hx => by rw [List.eq_of_mem_replicate hx]; decide
    have hres := h4_gc_super_f3_ge9 (d := d) (p := p) (q := q) (sA := sA) (d₂ := 4)
      (W₁ := W₁) (W₂ := 3) (V₁ := V₁) (V₂ := V₂) (w₂ := 1) (v₂ := 3) (rB := 0) (rC := rC)
      (B₂' := {3}) (C₂' := {1}) (Lb := Lb) (Lc := Lc)
      hq4 hqp hp7 (by decide) (by omega) hd_eq (by simp) (by simp) (by simp) ht2
      le_rfl (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) hWV9 (by omega) hV21
      (by dsimp only [rC]; split_ifs <;> omega)
      hLb_s hLc_s hb1 hc1 hble hcle hgb hgc
      ⟨3, List.mem_replicate.mpr ⟨by omega, rfl⟩, by omega⟩
      (by rcases hnot_all_c2 with ⟨y, hy, hlt⟩; exact ⟨y, List.mem_append.mpr (Or.inr hy), hlt⟩)
      hsp2 (by simp [Lb]; omega) (by simp [Lc]; omega)
      (by simp [Lb, Lc]; clear * - hB_card hC_card hbc_card hrC_sum hm2 hq4 hp7; omega)
      (by simp [Lb]; clear * - hB_sum hm2; omega)
      (by simp [Lc]; clear * - hC_sum hrC_sum; omega) hm1_ok
      (fun _ => by rw [hLb_f]; simp [Lb]; clear * - hW14 hm2; omega)
      (fun _ => by omega)
      (fun _ => by dsimp only [rC]; split_ifs <;> omega)
      (fun _ => by omega)
    rw [← ha_eq, hB_out, hC_out] at hres; exact hres
  · have hW4 : W₁ = 4 := by omega
    have hV14 : V₁ = 4 := by omega
    have hV24e : V₂ = 4 := by omega
    subst hW4; subst hV14; subst hV24e
    rcases hsp2_if4 rfl with ⟨y, hy, hle⟩
    have hy2 : y = 2 := by have := (hLc2_p y hy).1; omega
    exact h4_sub3_W3_no2_444 hq4 hqp hp7 hd_eq ha_eq hb_eq hc_eq hB_card hC_card hbc_card
      (by omega) (by omega) hsc2 hLc2_p (hy2 ▸ hy) hm2 hsC2 hsA1

/-- `Sub 3.3`, Branch 2: `W₂ = 3, V₂ = 3, q = 4, Lb2 = [3^m] (m ≥ 2)`.
    Unconditional `h4_M1_f3` with `B₂ = {3}, C₂ = {1, 1}` (`lo₂ = hi₂ = 4`). -/
private lemma h4_sub3_W3_no2_q4
    {d p sA W₁ V₁ sC m : ℕ} {a b c : Multiset ℕ} {Lc2 : List ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (hp7 : 7 ≤ p) (hd_eq : p + 4 + 3 + sA = d)
    (ha_eq : a = p ::ₘ 4 ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hbc_card : b.card + c.card = p + 4)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ Multiset.replicate m 3)
    (hc_eq : c = V₁ ::ₘ 3 ::ₘ ((Lc2 : Multiset ℕ) + Multiset.replicate sC 1))
    (hLc2_p : ∀ y ∈ Lc2, 2 ≤ y ∧ y ≤ 3)
    (hW14 : 4 ≤ W₁) (hV13 : 3 ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hm2 : 2 ≤ m) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB_card : b.card = 2 + m := by rw [hb_eq]; simp; omega
  have hC_card : c.card = 2 + Lc2.length + sC := by rw [hc_eq]; simp; omega
  have hB_sum : W₁ + 3 * m + 3 = d := by have := hb.2.1; rw [hb_eq] at this; simp at this; omega
  have hC_sum : V₁ + 3 + Lc2.sum + sC = d := by have := hc.2.1; rw [hc_eq] at this; simp at this; omega
  set B₀ : Multiset ℕ := Multiset.replicate (m - 1) 3
  set C₀ : Multiset ℕ := (Lc2 : Multiset ℕ) + Multiset.replicate (sC - 2) 1
  set B₂ : Multiset ℕ := {3}
  set C₂ : Multiset ℕ := 1 ::ₘ {1}
  have hsB₀ : B₀.sum = d - W₁ - 6 := by simp [B₀]; clear * - hB_sum hm2; omega
  have hsC₀ : C₀.sum = d - V₁ - 5 := by simp [C₀]; clear * - hC_sum hsC2; omega
  have hsB₂ : B₂.sum = 3 := by simp [B₂]
  have hsC₂ : C₂.sum = 2 := by simp [C₂]
  have hres := h4_M1_f3 (d := d) (f₀ := p) (f₂ := 4) (sA := sA)
    (W₁ := W₁) (W₂ := 3) (V₁ := V₁) (V₂ := 3)
    (lo₀ := max (max p (max (B₀.sum + 1) (C₀.sum + 1))) ((B₀.sum + C₀.sum + 4) / 2))
    (hi₀ := min (min (B₀.sum + W₁ - 1) (C₀.sum + V₁ - 1)) ((B₀.sum + C₀.sum + W₁ + V₁ - 3) / 2))
    (lo₂ := max (max 4 (max (B₂.sum + 1) (C₂.sum + 1))) ((B₂.sum + C₂.sum + 4) / 2))
    (hi₂ := min (min (B₂.sum + 3 - 1) (C₂.sum + 3 - 1)) ((B₂.sum + C₂.sum + 3 + 3 - 3) / 2))
    (B₀ := B₀) (B₂ := B₂) (C₀ := C₀) (C₂ := C₂)
    (by omega) le_rfl hd_eq
    (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; decide)
    (fun x hx => by rw [Multiset.mem_singleton.mp hx]; decide)
    (fun y hy => by
      rcases Multiset.mem_add.mp hy with h | h
      · exact le_trans (by decide) (hLc2_p y (Multiset.mem_coe.mp h)).1
      · rw [Multiset.eq_of_mem_replicate h])
    (fun y hy => by simp only [C₂, Multiset.mem_cons, Multiset.mem_singleton] at hy; rcases hy with rfl | rfl <;> exact le_rfl)
    (Or.inr (Multiset.mem_cons_self ..))
    (by simp [B₀, C₀]; clear * - hB_card hC_card hbc_card hm2 hsC2 hp7; omega)
    (by simp [B₂, C₂])
    (by rw [hsB₀, hsB₂]; clear * - hB_sum hm2; omega)
    (by rw [hsC₀, hsC₂]; clear * - hC_sum hsC2; omega)
    (by rw [hsB₀, hsC₀]; clear * - hB_sum hC_sum hm2 hsC2; omega)
    rfl rfl rfl rfl
    (by rw [hsB₀, hsC₀]; clear * - hd_eq hp7 hsA1 hW14 hV13 hWV7 hB_sum hC_sum hm2 hsC2; omega)
    (by rw [hsB₂, hsC₂]; decide)
    (by rw [hsB₀, hsC₀, hsB₂, hsC₂]; clear * - hd_eq hp7 hsA1 hW14 hV13 hWV7 hB_sum hC_sum hm2 hsC2; omega)
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, ha_eq]; exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons]; ac_rfl
  · rw [hfy, hb_eq]; simp only [B₀, B₂]; congr 1; congr 1
    rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ, Nat.sub_add_cancel (by omega)]
  · rw [hfz, hc_eq]; simp only [C₀, C₂]; congr 1; congr 1
    have hrep : Multiset.replicate (sC - 2) 1 + (1 ::ₘ {1}) = Multiset.replicate sC 1 := by
      have h11 : (1 ::ₘ ({1} : Multiset ℕ)) = Multiset.replicate 2 1 := by decide
      rw [h11, ← Multiset.replicate_add]; congr 1; omega
    rw [← hrep]; exact Multiset.ext.mpr fun t => by simp only [Multiset.count_add]; ac_rfl

/-- Scan helper for `h4_sub3_W3_no2_ge9_a3pos`: finds `(kb, w₁₂, v₁₂, sC1)` via zero-jump `d₁`-scan. -/
private lemma h4_sub3_W3_no2_ge9_a3pos_scan
    {d p q sA W₁ V₁ sC b2 remB remA : ℕ}
    (hq5 : 5 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (htot : remB + (sC + b2 + remA) = p + q - 6)
    (hB_r : W₁ + 3 * remB + 6 = d) (hC_r : V₁ + 3 * remA + 2 * b2 + sC + 6 = d)
    (hW14 : 4 ≤ W₁) (hV14 : 4 ≤ V₁) (hWV9 : 9 ≤ W₁ + V₁)
    (hremB1 : 1 ≤ remB) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA) :
    ∃ kb w₁₂ v₁₂ sC1,
      kb ≤ remB ∧ kb ≤ q - 3 ∧ q - 3 - kb ≤ sC + b2 + remA ∧
      1 ≤ w₁₂ ∧ w₁₂ < W₁ ∧ 1 ≤ v₁₂ ∧ v₁₂ < V₁ ∧
      3 ≤ w₁₂ + v₁₂ ∧ 3 ≤ (W₁ - w₁₂) + (V₁ - v₁₂) ∧
      minSum123 sC b2 remA (q - 3 - kb) ≤ sC1 ∧ sC1 ≤ maxSum123 sC b2 remA (q - 3 - kb) ∧
      (1 ≤ b2 ∨ (sC1 - (q - 3 - kb)) % 2 = 0) ∧
      1 + w₁₂ + 3 * kb = 2 + v₁₂ + sC1 ∧
      q ≤ 1 + w₁₂ + 3 * kb ∧ 1 + w₁₂ + 3 * kb ≤ q + sA := by
  have hkey_id : p + q + W₁ + V₁ = 2 * sA + 2 * sC + b2 + 12 := by
    clear * - htot hB_r hC_r hd_eq hp7; omega
  have hq_b : 2 * q + 1 ≤ 5 * sA + 3 * sC := by
    clear * - hkey_id hC_r hd_eq hqp hWV9 hV14; omega
  set K := q - 3
  set nC := sC + b2 + remA
  set kb_min := K - nC
  set kb_max := min remB K
  set d_lo := max q (3 * kb_min + 2)
  set d_hi := min (q + sA) (3 * kb_max + W₁)
  have hkb_mm : kb_min ≤ kb_max := by dsimp only [kb_min, kb_max, K, nC]; clear * - htot hp7 hq5; omega
  have hle : d_lo ≤ d_hi := by
    dsimp only [d_lo, d_hi, kb_min, kb_max, K, nC]
    clear * - htot hB_r hd_eq hW14 hq5 hp7 hsA1 hremB1; omega
  let kbF : ℕ → ℕ := fun t => min kb_max ((t - 2) / 3)
  let wF : ℕ → ℕ := fun t => t - 1 - 3 * kbF t
  let kcF : ℕ → ℕ := fun t => K - kbF t
  let vloF : ℕ → ℕ := fun t => max 1 (3 - wF t)
  let vhiF : ℕ → ℕ := fun t => min (V₁ - 1) (W₁ + V₁ - 3 - wF t)
  let LF : ℕ → ℕ := fun t => minSum123 sC b2 remA (kcF t) + 2 + vloF t
  let UF : ℕ → ℕ := fun t => maxSum123 sC b2 remA (kcF t) + 2 + vhiF t
  have hdom : ∀ t, d_lo ≤ t → t ≤ d_hi →
      kb_min ≤ kbF t ∧ kbF t ≤ kb_max ∧ kcF t ≤ nC ∧ 1 ≤ wF t ∧ wF t < W₁ ∧
      vloF t + 1 ≤ vhiF t := fun t h1 h2 => by
    dsimp only [d_lo, d_hi] at h1 h2
    dsimp only [kbF, wF, kcF, vloF, vhiF, kb_min, kb_max, K, nC]
    have hq_t : q ≤ t := le_trans (le_max_left _ _) h1
    have hkb_lo' : q - 3 - (sC + b2 + remA) ≤ (t - 2) / 3 := by
      have := le_trans (le_max_right _ _) h1; clear * - this; omega
    have hkb_hi' : t ≤ 3 * min remB (q - 3) + W₁ := le_trans h2 (min_le_right _ _)
    have hw_lo : 1 ≤ t - 1 - 3 * min (min remB (q - 3)) ((t - 2) / 3) := by
      clear * - hq_t hq5; omega
    have hw_hi : t - 1 - 3 * min (min remB (q - 3)) ((t - 2) / 3) < W₁ := by
      clear * - hkb_hi' hW14 hq_t hq5; omega
    refine ⟨by clear * - hkb_lo' hkb_mm; dsimp only [kb_min, kb_max, K, nC] at hkb_mm; omega,
      min_le_left _ _,
      by clear * - hkb_lo' hkb_mm; dsimp only [kb_min, kb_max, K, nC] at hkb_mm; omega,
      hw_lo, hw_hi, by clear * - hw_lo hw_hi hW14 hV14 hWV9; omega⟩
  have hstart : d_lo ≤ UF d_lo := by
    have hd0 := hdom d_lo le_rfl hle
    dsimp only [UF, maxSum123, vhiF, kcF, wF, kbF] at hd0 ⊢
    by_cases hcl : 3 * kb_min + 2 ≤ q
    · have hdl : d_lo = q := by dsimp only [d_lo]; clear * - hcl; omega
      rw [hdl] at hd0 ⊢
      have h1 : (q - 2) / 3 ≤ K := by dsimp only [K]; clear * - hq5; omega
      by_cases hrm : remB ≤ (q - 2) / 3
      · have hkb_e : min kb_max ((q - 2) / 3) = remB := by dsimp only [kb_max]; clear * - hrm h1; omega
        rw [hkb_e]; dsimp only [K]
        clear * - htot hB_r hC_r hd_eq hrm hW14 hV14 hWV9 hq5 hp7 hsA1 hremB1; omega
      · have hkb_e : min kb_max ((q - 2) / 3) = (q - 2) / 3 := by dsimp only [kb_max]; clear * - hrm h1; omega
        rw [hkb_e]; dsimp only [K]
        clear * - htot hB_r hC_r hd_eq hrm hW14 hV14 hWV9 hq5 hp7 hsA1 hremB1; omega
    · have hdl : d_lo = 3 * kb_min + 2 := by dsimp only [d_lo]; clear * - hcl; omega
      have hkb_e : min kb_max ((d_lo - 2) / 3) = kb_min := by rw [hdl]; clear * - hkb_mm; omega
      have hkc_e : K - kb_min = nC := by dsimp only [kb_min]; clear * - hcl hq5; omega
      have hw_e : d_lo - 1 - 3 * kb_min = 1 := by rw [hdl]; omega
      rw [hkb_e, hkc_e, hw_e]
      have h1 : d_lo ≤ q + sA := le_trans hle (min_le_left _ _)
      dsimp only [nC]; clear * - h1 hC_r hd_eq hp7 hW14 hV14 hWV9; omega
  have hend : LF d_hi ≤ d_hi := by
    have hd1 := hdom d_hi hle le_rfl
    dsimp only [LF, vloF, kcF, wF, kbF] at hd1 ⊢
    by_cases h1 : q + sA ≤ 3 * kb_max + W₁
    · have hdh : d_hi = q + sA := by dsimp only [d_hi]; clear * - h1; omega
      rw [hdh] at hd1 ⊢
      have hvlo_le : max 1 (3 - (q + sA - 1 - 3 * min kb_max ((q + sA - 2) / 3))) ≤ 2 := by
        have := hd1.2.2.2.1; clear * - this; omega
      by_cases hrm : kb_max ≤ (q + sA - 2) / 3
      · have hkb_e : min kb_max ((q + sA - 2) / 3) = kb_max := min_eq_left hrm
        rw [hkb_e] at hvlo_le ⊢
        by_cases hKr : K ≤ remB
        · have hkm : kb_max = K := by dsimp only [kb_max]; clear * - hKr; omega
          rw [hkm, Nat.sub_self]; unfold minSum123; clear * - hvlo_le hq5; omega
        · have hkm : kb_max = remB := by dsimp only [kb_max]; clear * - hKr; omega
          rw [hkm]; unfold minSum123; dsimp only [K]
          clear * - htot hC_r hd_eq hp7 hq5 hV14 hsA1 hvlo_le; omega
      · obtain ⟨kb', hkb'⟩ : ∃ x, x = (q + sA - 2) / 3 := ⟨_, rfl⟩
        have hkb_e : min kb_max ((q + sA - 2) / 3) = kb' := by rw [← hkb']; clear * - hrm hkb'; omega
        have h3kb : q + sA - 4 ≤ 3 * kb' ∧ 3 * kb' ≤ q + sA - 2 := by rw [hkb']; clear * - hq5; omega
        rw [hkb_e] at hvlo_le ⊢
        unfold minSum123; dsimp only [K]
        by_cases h1s : q - 3 - kb' ≤ sC
        · rw [Nat.min_eq_left h1s, Nat.min_eq_left (le_trans h1s (Nat.le_add_right _ _))]
          clear * - h3kb hq5 hsA1 hvlo_le; omega
        · rw [Nat.min_eq_right (Nat.le_of_not_le h1s)]
          by_cases h2s : q - 3 - kb' ≤ sC + b2
          · rw [Nat.min_eq_left h2s]; clear * - h3kb hq_b hq5 hsA1 hvlo_le; omega
          · rw [Nat.min_eq_right (Nat.le_of_not_le h2s)]
            clear * - h3kb hq_b hkey_id hq5 hqp hWV9 hsA1 hvlo_le; omega
    · have hdh : d_hi = 3 * kb_max + W₁ := by dsimp only [d_hi]; clear * - h1; omega
      have hkb_e : min kb_max ((d_hi - 2) / 3) = kb_max := by rw [hdh]; clear * - hW14; omega
      have hKr : K ≤ remB := by
        by_contra hlt; have hkm : kb_max = remB := by dsimp only [kb_max]; clear * - hlt; omega
        clear * - h1 hkm hB_r hd_eq hp7; omega
      have hkm : kb_max = K := by dsimp only [kb_max]; clear * - hKr; omega
      rw [hkb_e, hdh, hkm, Nat.sub_self]; unfold minSum123; clear * - hW14; omega
  obtain ⟨d₁, hd_lo', hd_hi', hL_ok, hfirst⟩ := exists_first_in_range (fun t => LF t ≤ t) hle hend
  have hd_ok := hdom d₁ hd_lo' hd_hi'
  have hU_ok : d₁ ≤ UF d₁ := by
    by_cases heq : d₁ = d_lo
    · rwa [heq]
    · have hlt : d_lo < d₁ := lt_of_le_of_ne hd_lo' (Ne.symm heq)
      have hprev := hfirst hlt; push Not at hprev
      have hdp := hdom (d₁ - 1) (by clear * - hlt; omega) (by clear * - hd_hi' hlt; omega)
      have hd1_ge5 : 5 ≤ d₁ := le_trans hq5 (le_trans (le_max_left _ _) hd_lo')
      by_cases hsame : kbF (d₁ - 1) = kbF d₁
      · have hkc_eq : kcF (d₁ - 1) = kcF d₁ := by dsimp only [kcF]; rw [hsame]
        have hmm : minSum123 sC b2 remA (kcF d₁) ≤ maxSum123 sC b2 remA (kcF d₁) := by
          unfold minSum123 maxSum123; have := hd_ok.2.2.1; dsimp only [nC] at this; clear * - this; omega
        have hw_step : wF (d₁ - 1) + 1 = wF d₁ := by
          have := hdp.2.2.2.1; dsimp only [wF] at this ⊢; rw [hsame] at this ⊢; clear * - this hd1_ge5; omega
        have hv_le : vloF (d₁ - 1) ≤ vhiF d₁ := by
          have h1 := hd_ok.2.2.2.2.2; dsimp only [vloF, vhiF] at h1 ⊢; clear * - h1 hw_step; omega
        dsimp only [LF, UF] at hprev ⊢; rw [hkc_eq] at hprev; clear * - hprev hmm hv_le; omega
      · have hstep_kb : kbF d₁ = kbF (d₁ - 1) + 1 := by
          dsimp only [kbF] at hsame ⊢; clear * - hsame hd1_ge5; omega
        have hkc_step : kcF (d₁ - 1) = kcF d₁ + 1 := by
          have h1 := hd_ok.2.1; dsimp only [kb_max] at h1
          dsimp only [kcF]; rw [hstep_kb] at h1 ⊢; clear * - h1; omega
        have hw1 : wF d₁ = 1 := by
          dsimp only [wF, kbF] at hstep_kb ⊢; clear * - hstep_kb hd1_ge5; omega
        have hw_prev : wF (d₁ - 1) = 3 := by
          dsimp only [wF, kbF] at hstep_kb hw1 ⊢; clear * - hstep_kb hw1 hd1_ge5; omega
        have hvlo_p : vloF (d₁ - 1) = 1 := by dsimp only [vloF]; rw [hw_prev]; decide
        have hvhi_3 : 3 ≤ vhiF d₁ := by dsimp only [vhiF]; rw [hw1]; clear * - hV14 hWV9; omega
        have hkc_p : kcF d₁ + 1 ≤ sC + b2 + remA := by
          have := hdp.2.2.1; rw [hkc_step] at this; exact this
        have hms_le : minSum123 sC b2 remA (kcF d₁ + 1) ≤ 1 + maxSum123 sC b2 remA (kcF d₁) := by
          unfold minSum123 maxSum123; clear * - hsC2 hkc_p; omega
        dsimp only [LF, UF] at hprev ⊢; rw [hkc_step, hvlo_p] at hprev; clear * - hprev hms_le hvhi_3; omega
  set kb := kbF d₁
  set w₁₂ := wF d₁
  set kc := kcF d₁
  set v_lo := vloF d₁
  set v_hi := vhiF d₁
  have hd1_ge5 : 5 ≤ d₁ := le_trans hq5 (le_trans (le_max_left _ _) hd_lo')
  have hvlo_le2 : v_lo ≤ 2 := by dsimp only [v_lo, vloF]; have := hd_ok.2.2.2.1; clear * - this; omega
  have hv_le_hi : v_lo + 1 ≤ v_hi := hd_ok.2.2.2.2.2
  have hsC_rng : minSum123 sC b2 remA kc ≤ d₁ - 2 - v_lo ∧ d₁ - 2 - v_hi ≤ maxSum123 sC b2 remA kc := by
    dsimp only [LF, UF] at hL_ok hU_ok
    dsimp only [kc, v_lo, v_hi] at hvlo_le2 ⊢
    clear * - hL_ok hU_ok hd1_ge5 hvlo_le2; omega
  have hex_vs : ∃ v₁₂ sC1, v_lo ≤ v₁₂ ∧ v₁₂ ≤ v_hi ∧
      minSum123 sC b2 remA kc ≤ sC1 ∧ sC1 ≤ maxSum123 sC b2 remA kc ∧
      sC1 + 2 + v₁₂ = d₁ ∧ (1 ≤ b2 ∨ (sC1 - kc) % 2 = 0) := by
    set s0 := max (minSum123 sC b2 remA kc) (d₁ - 2 - v_hi)
    have hs0_min : minSum123 sC b2 remA kc ≤ s0 := le_max_left _ _
    have hs0_dhi : d₁ - 2 - v_hi ≤ s0 := le_max_right _ _
    have hs0_max : s0 ≤ maxSum123 sC b2 remA kc := by
      have hmm : minSum123 sC b2 remA kc ≤ maxSum123 sC b2 remA kc := by
        unfold minSum123 maxSum123; have := hd_ok.2.2.1; dsimp only [kc, nC] at this ⊢; clear * - this; omega
      dsimp only [s0]; clear * - hmm hsC_rng; omega
    have hs0_dlo : s0 ≤ d₁ - 2 - v_lo := by
      dsimp only [s0]; clear * - hsC_rng hv_le_hi; omega
    by_cases hb2_p : 1 ≤ b2
    · exact ⟨d₁ - 2 - s0, s0, by clear * - hs0_dlo hvlo_le2 hd1_ge5; omega,
        by clear * - hs0_dhi hs0_dlo hvlo_le2 hd1_ge5; omega,
        hs0_min, hs0_max, by clear * - hs0_dlo hvlo_le2 hd1_ge5; omega, Or.inl hb2_p⟩
    · have hb2_0 : b2 = 0 := by clear * - hb2_p; omega
      have hpar_min : (minSum123 sC 0 remA kc - kc) % 2 = 0 := by unfold minSum123; omega
      have hpar_max : (maxSum123 sC 0 remA kc - kc) % 2 = 0 := by unfold maxSum123; omega
      have hmin_ge : kc ≤ minSum123 sC 0 remA kc := by unfold minSum123; omega
      by_cases hp0 : (s0 - kc) % 2 = 0
      · exact ⟨d₁ - 2 - s0, s0, by clear * - hs0_dlo hvlo_le2 hd1_ge5; omega,
          by clear * - hs0_dhi hs0_dlo hvlo_le2 hd1_ge5; omega,
          hs0_min, hs0_max, by clear * - hs0_dlo hvlo_le2 hd1_ge5; omega, Or.inr hp0⟩
      · have hs0_lt_max : s0 + 1 ≤ maxSum123 sC b2 remA kc := by
          rw [hb2_0]
          have hle1 : s0 ≤ maxSum123 sC 0 remA kc := hb2_0 ▸ hs0_max
          have hge1 : kc ≤ s0 := le_trans hmin_ge (hb2_0 ▸ hs0_min)
          clear * - hle1 hge1 hp0 hpar_max; omega
        have hs0_lt_hi : s0 + 1 ≤ d₁ - 2 - v_lo := by
          have hne_min : s0 ≠ minSum123 sC b2 remA kc := by
            intro h; apply hp0; rw [h, hb2_0]; exact hpar_min
          have hs0_eq : s0 = d₁ - 2 - v_hi := by dsimp only [s0] at hne_min ⊢; clear * - hne_min; omega
          have hs0_pos : 1 ≤ s0 := by by_contra h0; apply hne_min; clear * - hs0_min h0; omega
          have hhi_lt : v_hi < d₁ - 2 := by clear * - hs0_pos hs0_eq; omega
          clear * - hs0_eq hv_le_hi hhi_lt hvlo_le2 hd1_ge5; omega
        exact ⟨d₁ - 2 - (s0 + 1), s0 + 1, by clear * - hs0_lt_hi hvlo_le2 hd1_ge5; omega,
          by clear * - hs0_dhi hs0_lt_hi hvlo_le2 hd1_ge5; omega,
          le_trans hs0_min (Nat.le_succ _), hs0_lt_max,
          by clear * - hs0_lt_hi hvlo_le2 hd1_ge5; omega,
          Or.inr (by have hge1 : kc ≤ s0 := le_trans hmin_ge (hb2_0 ▸ hs0_min); clear * - hge1 hp0; omega)⟩
  rcases hex_vs with ⟨v₁₂, sC1, hv_lo, hv_hi, hsc_lo, hsc_hi, hsc_eq, hpar⟩
  have hd1_eqB : 1 + w₁₂ + 3 * kb = d₁ := by
    have := hd_ok.2.2.2.1; dsimp only [kb, w₁₂, wF] at this ⊢; clear * - this hd1_ge5; omega
  refine ⟨kb, w₁₂, v₁₂, sC1, le_trans hd_ok.2.1 (min_le_left _ _), le_trans hd_ok.2.1 (min_le_right _ _),
    hd_ok.2.2.1, hd_ok.2.2.2.1, hd_ok.2.2.2.2.1,
    le_trans (le_max_left _ _) hv_lo,
    by have := le_trans hv_hi (min_le_left _ _); clear * - this hV14; omega,
    by have := le_trans (le_max_right _ _) hv_lo; clear * - this; omega,
    by have := le_trans hv_hi (min_le_right _ _); clear * - this hd_ok hW14 hV14; omega,
    hsc_lo, hsc_hi, hpar, by clear * - hd1_eqB hsc_eq; omega,
    by rw [hd1_eqB]; exact le_trans (le_max_left _ _) hd_lo',
    by rw [hd1_eqB]; exact le_trans hd_hi' (min_le_left _ _)⟩

/-- `Sub 3.3`, Branch 3: `W₂ = 3, V₂ = 3, 5 ≤ q, 4 ≤ V₁, 9 ≤ W₁ + V₁, 1 ≤ a3` (ANY `0 ≤ b2`!).
    Unified zero-jump `d₁`-scan `h4_tri3_f3` at `f₁ = q`, hubs `(3, 3), (3, 3), (W₁, V₁)`. -/
private lemma h4_sub3_W3_no2_ge9_a3pos
    {d p q sA W₁ V₁ sC m a3 b2 : ℕ} {a b c : Multiset ℕ}
    (hq5 : 5 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ Multiset.replicate m 3)
    (hc_eq : c = V₁ ::ₘ 3 ::ₘ (Multiset.replicate b2 2 + Multiset.replicate a3 3 + Multiset.replicate sC 1))
    (hcard : m + a3 + b2 + sC + 4 = p + q)
    (hB_sum : W₁ + 3 * m + 3 = d) (hC_sum : V₁ + 3 + 2 * b2 + 3 * a3 + sC = d)
    (hW14 : 4 ≤ W₁) (hV14 : 4 ≤ V₁) (hWV9 : 9 ≤ W₁ + V₁)
    (hm2 : 2 ≤ m) (ha3_1 : 1 ≤ a3) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set remB := m - 1
  set remA := a3 - 1
  have htot : remB + (sC + b2 + remA) = p + q - 6 := by dsimp only [remB, remA]; clear * - hcard hm2 ha3_1 hq5 hp7; omega
  have hB_r : W₁ + 3 * remB + 6 = d := by dsimp only [remB]; clear * - hB_sum hm2; omega
  have hC_r : V₁ + 3 * remA + 2 * b2 + sC + 6 = d := by dsimp only [remA]; clear * - hC_sum ha3_1; omega
  obtain ⟨kb, w₁₂, v₁₂, sC1, hkb_B, hkb_K, hkc_le, hw1, hw_lt, hv1, hv_lt, hwv1, hwv2,
    hsc_lo, hsc_hi, hpar, hd1_eq, hd1_lo, hd1_hi⟩ :=
    h4_sub3_W3_no2_ge9_a3pos_scan hq5 hqp hp7 hd_eq htot hB_r hC_r hW14 hV14 hWV9
      (by dsimp only [remB]; clear * - hm2; omega) hsC2 hsA1
  obtain ⟨c1, c2, c3, hc1, hc2, hc3, hcsum_k, hcsum_s⟩ := exists_split_123 hkc_le hsc_lo hsc_hi hpar
  set B₁' : Multiset ℕ := Multiset.replicate kb 3
  set B₂' : Multiset ℕ := Multiset.replicate (remB - kb) 3
  set C₁' : Multiset ℕ := Multiset.replicate c1 1 + Multiset.replicate c2 2 + Multiset.replicate c3 3
  set C₂' : Multiset ℕ := Multiset.replicate (sC - c1) 1 + Multiset.replicate (b2 - c2) 2 + Multiset.replicate (remA - c3) 3
  have hres := h4_tri3_f3 (d := d) (f₁ := q) (f₂ := p) (sA := sA)
    (W₁ := 3) (V₁ := 3) (W₂ := 3) (V₂ := 3) (W₃ := W₁) (V₃ := V₁) (w₁₂ := w₁₂) (v₁₂ := v₁₂)
    (B₁' := B₁') (B₂' := B₂') (C₁' := C₁') (C₂' := C₂')
    (by clear * - hq5; omega) (by clear * - hp7; omega) (by clear * - hd_eq; omega)
    le_rfl (by decide) (by decide) le_rfl (by decide) (by decide)
    hw1 hw_lt hv1 hv_lt hwv1 hwv2
    (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; decide)
    (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; decide)
    (fun y hy => by
      simp only [C₁', Multiset.mem_add] at hy
      rcases hy with (h | h) | h <;> (rw [Multiset.eq_of_mem_replicate h]; decide))
    (fun y hy => by
      simp only [C₂', Multiset.mem_add] at hy
      rcases hy with (h | h) | h <;> (rw [Multiset.eq_of_mem_replicate h]; decide))
    (by simp [B₁', C₁']; clear * - hcsum_k hkb_K hq5; omega)
    (by simp [B₂', C₂']; clear * - hcsum_k htot hc1 hc2 hc3 hkb_B hkb_K hq5 hp7; omega)
    (by simp [B₁', B₂']; clear * - hB_r hkb_B; omega)
    (by simp [C₁', C₂']; clear * - hC_r hc1 hc2 hc3; omega)
    (by simp [B₁', C₁']; clear * - hcsum_s hd1_eq; omega)
    (by simp [B₁']; clear * - hd1_lo; omega)
    (by simp [B₁']; clear * - hd1_hi hd_eq; omega)
    (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, ha_eq]; exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons]; ac_rfl
  · rw [hfy, hb_eq]; congr 1; congr 1
    simp only [B₁', B₂', ← Multiset.replicate_add]
    have h1 : kb + (remB - kb) = m - 1 := by clear * - hkb_B; dsimp only [remB] at *; omega
    rw [h1, ← Multiset.replicate_succ, Nat.sub_add_cancel (by clear * - hm2; omega)]
  · rw [hfz, hc_eq]; congr 1; congr 1
    have hr1 : Multiset.replicate c1 1 + Multiset.replicate (sC - c1) 1 = Multiset.replicate sC 1 := by
      rw [← Multiset.replicate_add, Nat.add_sub_cancel' hc1]
    have hr2 : Multiset.replicate c2 2 + Multiset.replicate (b2 - c2) 2 = Multiset.replicate b2 2 := by
      rw [← Multiset.replicate_add, Nat.add_sub_cancel' hc2]
    have hr3 : 3 ::ₘ (Multiset.replicate c3 3 + Multiset.replicate (remA - c3) 3) = Multiset.replicate a3 3 := by
      rw [← Multiset.replicate_add, Nat.add_sub_cancel' hc3, ← Multiset.replicate_succ, Nat.sub_add_cancel ha3_1]
    rw [← hr1, ← hr2, ← hr3]; simp only [C₁', C₂']
    exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons, Multiset.count_add]; ac_rfl

/-- Shared helper for `kb`-scan `Tri3` at hubs `(3, 3), (3, V₁), (W₁, V₃)` (`V₁ ∈ {3, 4}`, `V₃ ∈ {2, 3}`,
    reserving `r2 = V₁ - 3` copy of `1` in `T₂`). -/
private lemma h4_sub3_tri3_kb_apply
    {d f₁ f₂ sA W₁ V₁ V₃ v₁₂ sC m a3 b2 kb : ℕ} {a b c : Multiset ℕ}
    (hf₁ : 4 ≤ f₁) (hf₂ : 4 ≤ f₂) (hd_eq : f₁ + f₂ + 3 + sA = d)
    (ha_eq : a = f₁ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ Multiset.replicate m 3)
    (hc_eq : c = V₁ ::ₘ 3 ::ₘ (Multiset.replicate b2 2 + Multiset.replicate a3 3 + Multiset.replicate sC 1))
    (hcard : m + a3 + b2 + sC + 4 = f₁ + f₂)
    (hB_sum : W₁ + 3 * m + 3 = d) (hC_sum : V₁ + 3 + 2 * b2 + 3 * a3 + sC = d)
    (hW14 : 4 ≤ W₁) (hV1_34 : V₁ = 3 ∨ V₁ = 4) (hV3_23 : (V₃ = 2 ∧ 1 ≤ b2) ∨ (V₃ = 3 ∧ 1 ≤ a3))
    (hv12_lo : 1 ≤ v₁₂) (hv12_hi : v₁₂ < V₃)
    (hm2 : 2 ≤ m) (hsC2 : 2 ≤ sC)
    (hkb_rem : kb ≤ m - 1) (hkb_K : kb ≤ f₁ - 3)
    (hkc_le : f₁ - 3 - kb ≤ (sC - (V₁ - 3)) + (b2 - if V₃ = 2 then 1 else 0) + (a3 - if V₃ = 3 then 1 else 0))
    (hpar_ok : 1 ≤ (b2 - if V₃ = 2 then 1 else 0) ∨ (a3 - if V₃ = 3 then 1 else 0) = 0)
    (hwin : max (max f₁ (1 + 3 * kb + max 1 (3 - v₁₂)))
              (2 + v₁₂ + minSum123 (sC - (V₁ - 3)) (b2 - if V₃ = 2 then 1 else 0) (a3 - if V₃ = 3 then 1 else 0) (f₁ - 3 - kb)) ≤
            min (min (f₁ + sA) (1 + 3 * kb + min (W₁ - 1) (W₁ + (V₃ - v₁₂) - 3)))
              (2 + v₁₂ + maxSum123 (sC - (V₁ - 3)) (b2 - if V₃ = 2 then 1 else 0) (a3 - if V₃ = 3 then 1 else 0) (f₁ - 3 - kb))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set r2 := V₁ - 3
  set n1 := sC - r2
  set n2 := b2 - if V₃ = 2 then 1 else 0
  set n3 := a3 - if V₃ = 3 then 1 else 0
  set kc := f₁ - 3 - kb
  set d₁ := max (max f₁ (1 + 3 * kb + max 1 (3 - v₁₂))) (2 + v₁₂ + minSum123 n1 n2 n3 kc)
  have hd₁_le : d₁ ≤ min (min (f₁ + sA) (1 + 3 * kb + min (W₁ - 1) (W₁ + (V₃ - v₁₂) - 3)))
      (2 + v₁₂ + maxSum123 n1 n2 n3 kc) := hwin
  have hd₁_f : f₁ ≤ d₁ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hd₁_sA : d₁ ≤ f₁ + sA := le_trans hd₁_le (le_trans (min_le_left _ _) (min_le_left _ _))
  have hd₁_wl : 1 + 3 * kb + max 1 (3 - v₁₂) ≤ d₁ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hd₁_wh : d₁ ≤ 1 + 3 * kb + min (W₁ - 1) (W₁ + (V₃ - v₁₂) - 3) :=
    le_trans hd₁_le (le_trans (min_le_left _ _) (min_le_right _ _))
  have hd₁_min : 2 + v₁₂ + minSum123 n1 n2 n3 kc ≤ d₁ := le_max_right _ _
  have hd₁_max : d₁ ≤ 2 + v₁₂ + maxSum123 n1 n2 n3 kc := le_trans hd₁_le (min_le_right _ _)
  set w₁₂ := d₁ - 1 - 3 * kb
  set sC1 := d₁ - 2 - v₁₂
  have hpar : 1 ≤ n2 ∨ (sC1 - kc) % 2 = 0 := by
    by_cases hn2 : 1 ≤ n2
    · exact Or.inl hn2
    · right
      have hn20 : n2 = 0 := by clear * - hn2; omega
      have hn30 : n3 = 0 := by rcases hpar_ok with h | h; exact absurd h hn2; exact h
      have hmin_eq : minSum123 n1 n2 n3 kc = kc := by
        unfold minSum123; rw [hn20] at hkc_le ⊢; rw [hn30] at hkc_le; clear * - hkc_le; omega
      have hmax_eq : maxSum123 n1 n2 n3 kc = kc := by
        unfold maxSum123; rw [hn20, hn30]; omega
      have : sC1 = kc := by dsimp only [sC1]; clear * - hd₁_min hd₁_max hmin_eq hmax_eq; omega
      rw [this, Nat.sub_self]
  obtain ⟨c1, c2, c3, hc1, hc2, hc3, hcsum_k, hcsum_s⟩ :=
    exists_split_123 hkc_le (by dsimp only [sC1]; clear * - hd₁_min; omega) (by dsimp only [sC1]; clear * - hd₁_max; omega) hpar
  set B₁' : Multiset ℕ := Multiset.replicate kb 3
  set B₂' : Multiset ℕ := Multiset.replicate (m - 1 - kb) 3
  set C₁' : Multiset ℕ := Multiset.replicate c1 1 + Multiset.replicate c2 2 + Multiset.replicate c3 3
  set C₂' : Multiset ℕ := Multiset.replicate (sC - c1) 1 + Multiset.replicate (n2 - c2) 2 + Multiset.replicate (n3 - c3) 3
  have hc1_le_sC : c1 ≤ sC := le_trans hc1 (Nat.sub_le _ _)
  have hres := h4_tri3_f3 (d := d) (f₁ := f₁) (f₂ := f₂) (sA := sA)
    (W₁ := 3) (V₁ := 3) (W₂ := 3) (V₂ := V₁) (W₃ := W₁) (V₃ := V₃) (w₁₂ := w₁₂) (v₁₂ := v₁₂)
    (B₁' := B₁') (B₂' := B₂') (C₁' := C₁') (C₂' := C₂')
    hf₁ hf₂ hd_eq le_rfl (by decide) (by decide) (by rcases hV1_34 with rfl | rfl <;> decide)
    (by decide) (by rcases hV1_34 with rfl | rfl <;> decide)
    (by clear * - hd₁_wl; dsimp only [w₁₂]; omega)
    (by clear * - hd₁_wh hW14; dsimp only [w₁₂]; omega)
    hv12_lo hv12_hi
    (by clear * - hd₁_wl; dsimp only [w₁₂]; omega)
    (by clear * - hd₁_wh hW14 hv12_hi; dsimp only [w₁₂]; omega)
    (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; decide)
    (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; decide)
    (fun y hy => by
      simp only [C₁', Multiset.mem_add] at hy
      rcases hy with (h | h) | h <;> (rw [Multiset.eq_of_mem_replicate h]; decide))
    (fun y hy => by
      simp only [C₂', Multiset.mem_add] at hy
      rcases hy with (h | h) | h <;> (rw [Multiset.eq_of_mem_replicate h]; decide))
    (by simp [B₁', C₁']; clear * - hcsum_k hkb_K hf₁; dsimp only [kc] at hcsum_k; omega)
    (by simp [B₂', C₂']
        rcases hV3_23 with ⟨rfl, hV3p⟩ | ⟨rfl, hV3p⟩
        · rcases hV1_34 with rfl | rfl <;>
            (clear * - hcard hcsum_k hc1 hc2 hc3 hkb_rem hkb_K hm2 hsC2 hV3p hf₁ hf₂ n1 n2 n3 r2 kc;
             dsimp only [n1, n2, n3, r2, kc] at *; simp only [ite_true, if_neg (by decide : 2 ≠ 3)] at *; omega)
        · rcases hV1_34 with rfl | rfl <;>
            (clear * - hcard hcsum_k hc1 hc2 hc3 hkb_rem hkb_K hm2 hsC2 hV3p hf₁ hf₂ n1 n2 n3 r2 kc;
             dsimp only [n1, n2, n3, r2, kc] at *; simp only [if_neg (by decide : 3 ≠ 2), ite_true] at *; omega))
    (by simp [B₁', B₂']; clear * - hB_sum hkb_rem hm2; omega)
    (by simp [C₁', C₂']
        rcases hV3_23 with ⟨rfl, hV3p⟩ | ⟨rfl, hV3p⟩
        · clear * - hC_sum hc1_le_sC hc2 hc3 hV3p n1 n2 n3 r2
          dsimp only [n1, n2, n3, r2] at *; simp only [ite_true, if_neg (by decide : 2 ≠ 3)] at *; omega
        · clear * - hC_sum hc1_le_sC hc2 hc3 hV3p n1 n2 n3 r2
          dsimp only [n1, n2, n3, r2] at *; simp only [if_neg (by decide : 3 ≠ 2), ite_true] at *; omega)
    (by simp [B₁', C₁']; clear * - hcsum_s hd₁_wl hd₁_min; dsimp only [w₁₂, sC1] at *; omega)
    (by simp [B₁']; clear * - hd₁_f hd₁_wl; dsimp only [w₁₂]; omega)
    (by simp [B₁']; clear * - hd₁_sA hd_eq hd₁_wl; dsimp only [w₁₂]; omega)
    (Or.inr (Or.inl ⟨rfl, rfl⟩))
    (by rcases hV1_34 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inl (Or.inr (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - hc1 hsC2; dsimp only [n1, r2] at hc1; omega, rfl⟩)))))))
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, by rw [hfx, ha_eq], ?_, ?_, hxyz, htr⟩
  · rw [hfy, hb_eq]; congr 1; congr 1
    simp only [B₁', B₂', ← Multiset.replicate_add]
    rw [Nat.add_sub_cancel' hkb_rem, ← Multiset.replicate_succ, Nat.sub_add_cancel (by clear * - hm2; omega)]
  · rw [hfz, hc_eq]
    have hr1 : Multiset.replicate c1 1 + Multiset.replicate (sC - c1) 1 = Multiset.replicate sC 1 := by
      rw [← Multiset.replicate_add, Nat.add_sub_cancel' hc1_le_sC]
    rcases hV3_23 with ⟨rfl, hb2_1⟩ | ⟨rfl, ha3_1⟩
    · have hr2 : 2 ::ₘ (Multiset.replicate c2 2 + Multiset.replicate (n2 - c2) 2) = Multiset.replicate b2 2 := by
        rw [← Multiset.replicate_add, Nat.add_sub_cancel' hc2, ← Multiset.replicate_succ]
        dsimp only [n2]; simp [Nat.sub_add_cancel hb2_1]
      have hr3 : Multiset.replicate c3 3 + Multiset.replicate (n3 - c3) 3 = Multiset.replicate a3 3 := by
        rw [← Multiset.replicate_add, Nat.add_sub_cancel' hc3]; dsimp only [n3]; simp
      rw [← hr1, ← hr2, ← hr3]; simp only [C₁', C₂']
      exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons, Multiset.count_add]; ac_rfl
    · have hr2 : Multiset.replicate c2 2 + Multiset.replicate (n2 - c2) 2 = Multiset.replicate b2 2 := by
        rw [← Multiset.replicate_add, Nat.add_sub_cancel' hc2]; dsimp only [n2]; simp
      have hr3 : 3 ::ₘ (Multiset.replicate c3 3 + Multiset.replicate (n3 - c3) 3) = Multiset.replicate a3 3 := by
        rw [← Multiset.replicate_add, Nat.add_sub_cancel' hc3, ← Multiset.replicate_succ]
        dsimp only [n3]; simp [Nat.sub_add_cancel ha3_1]
      rw [← hr1, ← hr2, ← hr3]; simp only [C₁', C₂']
      exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons, Multiset.count_add]; ac_rfl

/-- Helper: `kb`-scan `exists_first_in_range` for `h4_sub3_tri3_kb_apply`: either finds a valid `kb`
    or produces an explicit jump witness `k` (or endpoint failure). -/
private lemma h4_sub3_tri3_kb_find {f₁ sA W₁ V₃ v₁₂ remB n1 n2 n3 kb_lo kb_hi : ℕ}
    (hle : kb_lo ≤ kb_hi)
    (_hhi_B : kb_hi ≤ remB) (hhi_K : kb_hi ≤ f₁ - 3)
    (hlo_C : f₁ - 3 - kb_lo ≤ n1 + n2 + n3)
    (hstart : max f₁ (1 + 3 * kb_lo + max 1 (3 - v₁₂)) ≤
      2 + v₁₂ + maxSum123 n1 n2 n3 (f₁ - 3 - kb_lo))
    (hend : 2 + v₁₂ + minSum123 n1 n2 n3 (f₁ - 3 - kb_hi) ≤
      min (f₁ + sA) (1 + 3 * kb_hi + min (W₁ - 1) (W₁ + (V₃ - v₁₂) - 3)))
    (hLU : ∀ k, kb_lo ≤ k → k ≤ kb_hi →
      max f₁ (1 + 3 * k + max 1 (3 - v₁₂)) ≤ min (f₁ + sA) (1 + 3 * k + min (W₁ - 1) (W₁ + (V₃ - v₁₂) - 3))) :
    (∃ kb, kb_lo ≤ kb ∧ kb ≤ kb_hi ∧
      max (max f₁ (1 + 3 * kb + max 1 (3 - v₁₂))) (2 + v₁₂ + minSum123 n1 n2 n3 (f₁ - 3 - kb)) ≤
      min (min (f₁ + sA) (1 + 3 * kb + min (W₁ - 1) (W₁ + (V₃ - v₁₂) - 3)))
        (2 + v₁₂ + maxSum123 n1 n2 n3 (f₁ - 3 - kb))) ∨
    (∃ k, kb_lo < k ∧ k ≤ kb_hi ∧
      min (f₁ + sA) (1 + 3 * (k - 1) + min (W₁ - 1) (W₁ + (V₃ - v₁₂) - 3)) <
        2 + v₁₂ + minSum123 n1 n2 n3 (f₁ - 3 - k + 1) ∧
      2 + v₁₂ + maxSum123 n1 n2 n3 (f₁ - 3 - k) < max f₁ (1 + 3 * k + max 1 (3 - v₁₂))) := by
  set wl := max 1 (3 - v₁₂)
  set wh := min (W₁ - 1) (W₁ + (V₃ - v₁₂) - 3)
  obtain ⟨k, hk_lo, hk_hi, hk_end, hk_first⟩ := exists_first_in_range
    (fun j => 2 + v₁₂ + minSum123 n1 n2 n3 (f₁ - 3 - j) ≤ min (f₁ + sA) (1 + 3 * j + wh)) hle hend
  by_cases hwin : max f₁ (1 + 3 * k + wl) ≤ 2 + v₁₂ + maxSum123 n1 n2 n3 (f₁ - 3 - k)
  · left
    have h1 := hLU k hk_lo hk_hi
    have h2 : minSum123 n1 n2 n3 (f₁ - 3 - k) ≤ maxSum123 n1 n2 n3 (f₁ - 3 - k) := by
      unfold minSum123 maxSum123; clear * - hlo_C hk_lo hhi_K hk_hi; omega
    exact ⟨k, hk_lo, hk_hi, by clear * - h1 h2 hk_end hwin; omega⟩
  · right
    have hlt : kb_lo < k := by
      by_contra hle0; have heq : k = kb_lo := by omega
      exact hwin (heq ▸ hstart)
    have hprev := hk_first hlt; push Not at hprev
    have hkc : f₁ - 3 - (k - 1) = f₁ - 3 - k + 1 := by clear * - hlt hk_hi hhi_K; omega
    rw [hkc] at hprev
    exact ⟨k, hlt, hk_hi, hprev, by clear * - hwin; omega⟩

/-- Helper: `const3_oB0` runner for `Lc = [1^oC, 2^b2']` (`V₁ ≥ 5`). -/
private lemma h4_sub3_Vge5_c3_run
    {d p q sA W₁ V₁ sC m b2 f₀ f₁ d₂ w₂ rC oC b2' : ℕ} {a b c C₂' : Multiset ℕ}
    (hq5 : 5 ≤ q) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ Multiset.replicate m 3)
    (hc_eq : c = V₁ ::ₘ 3 ::ₘ (Multiset.replicate b2 2 + Multiset.replicate sC 1))
    (hB_sum : W₁ + 3 * m + 3 = d) (hV15 : 5 ≤ V₁)
    (hfp : (f₀ = q ∧ f₁ = p) ∨ (f₀ = p ∧ f₁ = q))
    (hd₂3 : 3 ≤ d₂) (hd₂h : d₂ ≤ 3 + sA) (hw_lt : w₂ < W₁) (_hw1 : 1 ≤ w₂) (hwv : 3 ≤ (W₁ - w₂) + 2)
    (hC2c : C₂'.card = 2) (hwd : w₂ = d₂) (hC2s : 1 + C₂'.sum = d₂)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ (0 : Multiset ℕ)) (1 ::ₘ C₂') w₂ 1)
    (hm1 : 1 ≤ rC ∨ (W₁ - w₂ = 1 ∧ 3 - 1 = 2))
    (hc_eq' : m + (oC + b2') + rC = f₀ + f₁ - 6)
    (hcs_eq : (oC + 2 * b2') + V₁ + 3 + C₂'.sum + rC = d)
    (hC_rep : Multiset.replicate oC 1 + Multiset.replicate b2' 2 + C₂' + Multiset.replicate rC 1 =
      Multiset.replicate b2 2 + Multiset.replicate sC 1)
    (ht_ok :
      let remS := sA - (d₂ - 3)
      let t_lo0 := max f₀ (3 * (f₀ - 3 - (oC + b2')) + 1)
      let t_lo := if t_lo0 % 3 = 0 then t_lo0 + 1 else t_lo0
      let t_hi0 := min (f₀ + remS) (min (3 * min m (f₀ - 3) + 2) (oC + 2 * b2' + V₁ - 1))
      let t_hi := if t_hi0 % 3 = 0 then t_hi0 - 1 else t_hi0
      t_lo ≤ t_hi ∧
      t_lo ≤ (f₀ - 3 - t_lo / 3) + min (f₀ - 3 - t_lo / 3) b2' + (V₁ - t_lo % 3) ∧
      (f₀ - 3 - t_hi / 3) + ((f₀ - 3 - t_hi / 3) - oC) + (3 - t_hi % 3) ≤ t_hi) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  dsimp only at ht_ok
  rcases ht_ok with ⟨hle, hst, hen⟩
  obtain ⟨t_lo0, ht_lo0⟩ : ∃ x, x = max f₀ (3 * (f₀ - 3 - (oC + b2')) + 1) := ⟨_, rfl⟩
  obtain ⟨t_lo, ht_lo⟩ : ∃ x, x = if t_lo0 % 3 = 0 then t_lo0 + 1 else t_lo0 := ⟨_, rfl⟩
  obtain ⟨t_hi0, ht_hi0⟩ : ∃ x, x = min (f₀ + (sA - (d₂ - 3))) (min (3 * min m (f₀ - 3) + 2) (oC + 2 * b2' + V₁ - 1)) := ⟨_, rfl⟩
  obtain ⟨t_hi, ht_hi⟩ : ∃ x, x = if t_hi0 % 3 = 0 then t_hi0 - 1 else t_hi0 := ⟨_, rfl⟩
  rw [← ht_lo0, ← ht_lo] at hle hst
  rw [← ht_hi0, ← ht_hi] at hle hen
  set Lc : List ℕ := List.replicate oC 1 ++ List.replicate b2' 2
  have hsc : Lc.Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), List.pairwise_replicate.mpr (Or.inr le_rfl),
     fun x hx y hy => by rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]; decide⟩
  have hc1 : ∀ y ∈ Lc, 1 ≤ y := fun y hy => by
    rcases List.mem_append.mp hy with h | h
    · rw [List.eq_of_mem_replicate h]
    · rw [List.eq_of_mem_replicate h]; decide
  have hcle : ∀ y ∈ Lc, y ≤ 2 := fun y hy => by
    rcases List.mem_append.mp hy with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rw [List.eq_of_mem_replicate h]
  have hgc : maxGapOk (V₁ - 2) Lc :=
    maxGapOk_of_le (by clear * - hV15; omega) hsc hc1 (fun y hy => by have := hcle y hy; clear * - this hV15; omega)
  have hLc_len : Lc.length = oC + b2' := by simp [Lc]
  have hLc_sum : Lc.sum = oC + 2 * b2' := by simp [Lc]; omega
  have hmin_eq : ∀ k, k ≤ Lc.length → minSum Lc k = k + (k - oC) := fun k hk => by
    unfold minSum; simp only [Lc, List.take_append, List.take_replicate, List.length_replicate,
      List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]; rw [hLc_len] at hk; clear * - hk; omega
  have hmax_eq : ∀ k, k ≤ Lc.length → maxSum Lc k = k + min k b2' := fun k hk => by
    have hcomp := minSum_add_maxSum_compl Lc (k := Lc.length - k) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hk, hmin_eq (Lc.length - k) (Nat.sub_le _ _), hLc_len, hLc_sum] at hcomp
    rw [hLc_len] at hk; clear * - hcomp hk; omega
  have hhead : ∀ h : 0 < Lc.length, Lc[0]'h ≤ V₁ - 3 := fun h => by
    have := hcle (Lc[0]'h) (List.getElem_mem h); clear * - this hV15; omega
  have hf5 : 5 ≤ f₀ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq5 hp7 <;> omega
  have hlo_ge0 : t_lo0 ≤ t_lo := by rw [ht_lo]; clear * -; split_ifs <;> omega
  have hhi_le0 : t_hi ≤ t_hi0 := by rw [ht_hi]; clear * -; split_ifs <;> omega
  have hhi0_pos : 1 ≤ t_hi0 := by rw [ht_hi0]; clear * - hf5 hV15; omega
  have hlo_f : f₀ ≤ t_lo := by
    have h0 : f₀ ≤ t_lo0 := by rw [ht_lo0]; exact le_max_left _ _
    clear * - h0 hlo_ge0; omega
  have hhi_sA : t_hi ≤ f₀ + (sA - (d₂ - 3)) := by
    have h0 : t_hi0 ≤ f₀ + (sA - (d₂ - 3)) := by rw [ht_hi0]; exact min_le_left _ _
    clear * - h0 hhi_le0; omega
  have hlo_m : t_lo % 3 ≠ 0 := by rw [ht_lo]; clear * -; split_ifs with h <;> omega
  have hhi_m : t_hi % 3 ≠ 0 := by rw [ht_hi]; clear * - hhi0_pos; split_ifs with h <;> omega
  have hkb_lo : f₀ - 3 ≤ t_lo / 3 + (oC + b2') := by
    have h0 : 3 * (f₀ - 3 - (oC + b2')) + 1 ≤ t_lo0 := by rw [ht_lo0]; exact le_max_right _ _
    clear * - h0 hlo_ge0; omega
  have hkb_hi : t_hi / 3 ≤ min m (f₀ - 3) := by
    have h0 : t_hi0 ≤ 3 * min m (f₀ - 3) + 2 := by rw [ht_hi0]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    clear * - h0 hhi_le0; omega
  obtain ⟨d₀, hd0_f, hd0_sA, hd0_m, hd0_mB, hd0_K, hd0_kc, hd0_min, hd0_max⟩ :=
    h4_const3_oB0_nojump (by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq5 hp7 <;> omega)
      (by clear * - hV15; omega) hsc hhead
      hlo_f hhi_sA hle hlo_m hhi_m (by rwa [hLc_len]) hkb_hi
      (by rw [hmax_eq _ (by rw [hLc_len]; clear * - hkb_lo; omega)]; exact hst)
      (by rw [hmin_eq _ (by rw [hLc_len]; clear * - hkb_lo hle; omega)]; exact hen)
  have hres := h4_const3_oB0_apply (d := d) (f₀ := f₀) (f₁ := f₁) (sA := sA) (d₂ := d₂)
    (W₂ := W₁) (V₁ := V₁) (V₂ := 3) (w₂ := w₂) (v₂ := 1) (rC := rC) (mB := m) (d₀ := d₀)
    (B₂' := 0) (C₂' := C₂') (Lc := Lc)
    (by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq5 hp7 <;> omega)
    (by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq5 hp7 <;> omega)
    hd₂3 hd₂h (by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hd_eq <;> omega)
    (by simp [hwd]) hC2s (by simp [hC2c]) ht₂ hw_lt (by decide) hwv (by clear * - hV15; omega)
    hsc hc1 hgc (by rw [hLc_len]; exact hc_eq') (by simp; clear * - hB_sum; omega)
    (by rw [hLc_sum]; exact hcs_eq)
    (by rcases hm1 with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
    hd0_f hd0_sA hd0_m hd0_mB hd0_K hd0_kc hd0_min hd0_max
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, ha_eq]; rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons]; ac_rfl
    · rfl
  · rw [hfy, hb_eq, Multiset.replicate_zero, add_zero, add_zero, add_zero]
    exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons]; ac_rfl
  · rw [hfz, hc_eq]; congr 1; congr 1

/-- Helper: single explicit `h4_S1` runner for `V₁ ≥ 5, a3 = 0`. -/
private lemma h4_sub3_Vge5_s1_run
    {d p q sA W₁ V₁ sC m b2 d3 remB n1 : ℕ} {a b c B3 C3 : Multiset ℕ}
    (hq5 : 5 ≤ q) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ Multiset.replicate m 3)
    (hc_eq : c = V₁ ::ₘ 3 ::ₘ (Multiset.replicate b2 2 + Multiset.replicate sC 1))
    (hcard : m + b2 + sC + 4 = p + q)
    (hB_sum : W₁ + 3 * m + 3 = d) (hC_sum : V₁ + 3 + 2 * b2 + sC = d) (hsC2 : 2 ≤ sC)
    (hcase : (d3 = 3 ∧ remB = m + 1 ∧ n1 = sC - 3 ∧ 3 ≤ sC ∧ B3 = 0 ∧ C3 = 1 ::ₘ {1}) ∨
      (d3 = 4 ∧ remB = m ∧ n1 = sC - 2 ∧ B3 = {3} ∧ C3 = {1}))
    (hsum_ok :
      let kb1 := min remB (p - 3)
      let kc1 := p - 3 - kb1
      let sB1 := 3 * kb1
      let sB2 := 3 * (remB - kb1)
      let sC1 := kc1 + min kc1 (b2 + 1) + min kc1 1
      let sC2 := 1 + (n1 + 2 * b2 + 3) - sC1
      kc1 ≤ n1 + b2 + 1 ∧
      max (max p (max (sB1 + 1) (sC1 + 1))) ((sB1 + sC1 + 4) / 2) +
        max (max q (max (sB2 + 1) (sC2 + 1))) ((sB2 + sC2 + 4) / 2) + d3 ≤ d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  dsimp only at hsum_ok
  rcases hsum_ok with ⟨hkc1, hsum_le⟩
  obtain ⟨kb1, hkb1⟩ : ∃ x, x = min remB (p - 3) := ⟨_, rfl⟩
  obtain ⟨kc1, hkc1_def⟩ : ∃ x, x = p - 3 - kb1 := ⟨_, rfl⟩
  obtain ⟨sB1, hsB1⟩ : ∃ x, x = 3 * kb1 := ⟨_, rfl⟩
  obtain ⟨sB2, hsB2⟩ : ∃ x, x = 3 * (remB - kb1) := ⟨_, rfl⟩
  obtain ⟨sC1, hsC1⟩ : ∃ x, x = kc1 + min kc1 (b2 + 1) + min kc1 1 := ⟨_, rfl⟩
  obtain ⟨sC2, hsC2_def⟩ : ∃ x, x = 1 + (n1 + 2 * b2 + 3) - sC1 := ⟨_, rfl⟩
  rw [← hkb1, ← hkc1_def] at hkc1
  rw [← hkb1, ← hkc1_def, ← hsB1, ← hsB2, ← hsC1, ← hsC2_def] at hsum_le
  set c3 := min kc1 1
  set c2 := min (kc1 - c3) b2
  set c1 := kc1 - c3 - c2
  have ha3_le : c3 ≤ 1 := min_le_right _ _
  have ha2_le : c2 ≤ b2 := min_le_right _ _
  have hc1_le : c1 ≤ n1 := by dsimp only [c1, c2, c3]; clear * - hkc1; omega
  have hkc_sum : c1 + c2 + c3 = kc1 := by dsimp only [c1, c2, c3]; clear * - hkc1; omega
  have hsC1_eq : c1 + 2 * c2 + 3 * c3 = sC1 := by rw [hsC1]; dsimp only [c1, c2, c3]; clear * - hkc1; omega
  set B₁ : Multiset ℕ := Multiset.replicate kb1 3
  set B₂ : Multiset ℕ := Multiset.replicate (remB - kb1) 3
  set C₁ : Multiset ℕ := Multiset.replicate c1 1 + Multiset.replicate c2 2 + Multiset.replicate c3 3
  set C₂ : Multiset ℕ := 1 ::ₘ (Multiset.replicate (n1 - c1) 1 + Multiset.replicate (b2 - c2) 2 + Multiset.replicate (1 - c3) 3)
  have hB1s : B₁.sum = sB1 := by simp [B₁, hsB1]; omega
  have hB2s : B₂.sum = sB2 := by simp [B₂, hsB2]; omega
  have hC1s : C₁.sum = sC1 := by simp [C₁]; clear * - hsC1_eq; omega
  have hC2s : C₂.sum = sC2 := by
    simp [C₂]; rw [hsC2_def]; clear * - hkc_sum hsC1_eq hc1_le ha2_le ha3_le hkc1; omega
  have hB_s_tot : W₁ + B₁.sum + B₂.sum + B3.sum = d := by
    rw [hB1s, hB2s, hsB1, hsB2, hkb1]
    rcases hcase with ⟨rfl, rfl, rfl, _, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> (simp; clear * - hB_sum; omega)
  have hC_s_tot : V₁ + C₁.sum + C₂.sum + C3.sum = d := by
    rw [hC1s, hC2s, hsC2_def, hsC1]
    rcases hcase with ⟨rfl, rfl, rfl, hs3, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp; clear * - hC_sum hs3 hkc1; omega
    · simp; clear * - hC_sum hsC2 hkc1; omega
  have ht3 : HasMultiTreeEdgeAt d3 ((d3 - B3.sum) ::ₘ B3) ((d3 - C3.sum) ::ₘ C3) (d3 - B3.sum) (d3 - C3.sum) := by
    rcases hcase with ⟨rfl, _, _, _, rfl, rfl⟩ | ⟨rfl, _, _, rfl, rfl⟩
    · simpa using edgeAt_star3_B (v₂ := 1) (y₁ := 1) (y₂ := 1) le_rfl le_rfl le_rfl
    · simpa using h4_edgeAt_x1 (w₂ := 1) (x := 3) le_rfl (by decide)
  have hres := h4_S1 (d := d) (f₁ := p) (f₂ := q) (sA := sA) (W₁ := W₁) (V₁ := V₁)
    (d₁ := max (max p (max (sB1 + 1) (sC1 + 1))) ((sB1 + sC1 + 4) / 2))
    (d₂ := max (max q (max (sB2 + 1) (sC2 + 1))) ((sB2 + sC2 + 4) / 2)) (d₃ := d3)
    (B₁ := B₁) (B₂ := B₂) (B₃ := B3) (C₁ := C₁) (C₂ := C₂) (C₃ := C3)
    (by clear * - hp7; omega) (by clear * - hq5; omega) hd_eq
    (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; decide)
    (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; decide)
    (fun y hy => by
      simp only [C₁, Multiset.mem_add] at hy
      rcases hy with (h | h) | h
      · rw [Multiset.eq_of_mem_replicate h]
      · rw [Multiset.eq_of_mem_replicate h]; decide
      · rw [Multiset.eq_of_mem_replicate h]; decide)
    (fun y hy => by
      rcases Multiset.mem_cons.mp hy with rfl | h0; · exact le_rfl
      · simp only [Multiset.mem_add] at h0
        rcases h0 with (h | h) | h
        · rw [Multiset.eq_of_mem_replicate h]
        · rw [Multiset.eq_of_mem_replicate h]; decide
        · rw [Multiset.eq_of_mem_replicate h]; decide)
    (Multiset.mem_cons_self ..)
    (by simp [B₁, C₁]; rw [hkc_sum, hkc1_def, hkb1]; clear * - hp7; omega)
    (by simp [B₂, C₂]
        rcases hcase with ⟨rfl, rfl, rfl, hs3, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
        · clear * - hcard hkc_sum hkc1_def hkb1 hc1_le ha2_le ha3_le hs3 hq5 hp7; omega
        · clear * - hcard hkc_sum hkc1_def hkb1 hc1_le ha2_le ha3_le hsC2 hq5 hp7; omega)
    (by rcases hcase with ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ <;> simp)
    hB_s_tot hC_s_tot
    (le_trans (le_max_left _ _) (le_max_left _ _))
    (by rw [hB1s]; exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
    (by rw [hC1s]; exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
    (by rw [hB1s, hC1s]; have := le_max_right (max p (max (sB1 + 1) (sC1 + 1))) ((sB1 + sC1 + 4) / 2); clear * - this; omega)
    (le_trans (le_max_left _ _) (le_max_left _ _))
    (by rw [hB2s]; exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
    (by rw [hC2s]; exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
    (by rw [hB2s, hC2s]; have := le_max_right (max q (max (sB2 + 1) (sC2 + 1))) ((sB2 + sC2 + 4) / 2); clear * - this; omega)
    (by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide)
    (by rcases hcase with ⟨rfl, _, _, _, rfl, rfl⟩ | ⟨rfl, _, _, rfl, rfl⟩ <;> simp)
    (by rcases hcase with ⟨rfl, _, _, _, rfl, rfl⟩ | ⟨rfl, _, _, rfl, rfl⟩ <;> simp)
    ht3 hsum_le
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, by rw [hfx, ha_eq], ?_, ?_, hxyz, htr⟩
  · rw [hfy, hb_eq]; congr 1
    rcases hcase with ⟨_, rfl, _, _, rfl, _⟩ | ⟨_, rfl, _, rfl, _⟩
    · simp only [B₁, B₂, add_zero, ← Multiset.replicate_add]
      rw [Nat.add_sub_cancel' (hkb1 ▸ min_le_left _ _), Multiset.replicate_succ]
    · simp only [B₁, B₂, ← Multiset.replicate_add]
      rw [Nat.add_sub_cancel' (hkb1 ▸ min_le_left _ _), add_comm, Multiset.singleton_add]
  · rw [hfz, hc_eq]; congr 1
    have hr2 : Multiset.replicate c2 2 + Multiset.replicate (b2 - c2) 2 = Multiset.replicate b2 2 := by
      rw [← Multiset.replicate_add, Nat.add_sub_cancel' ha2_le]
    have hr3 : Multiset.replicate c3 3 + Multiset.replicate (1 - c3) 3 = {3} := by
      rw [← Multiset.replicate_add, Nat.add_sub_cancel' ha3_le, Multiset.replicate_one]
    rcases hcase with ⟨_, _, rfl, hs3, _, rfl⟩ | ⟨_, _, rfl, _, rfl⟩
    · have hr1 : 1 ::ₘ (Multiset.replicate c1 1 + Multiset.replicate (sC - 3 - c1) 1 + (1 ::ₘ {1})) = Multiset.replicate sC 1 := by
        have h11 : (1 ::ₘ ({1} : Multiset ℕ)) = Multiset.replicate 2 1 := by decide
        rw [h11, ← Multiset.replicate_add, Nat.add_sub_cancel' hc1_le, ← Multiset.replicate_add, ← Multiset.replicate_succ]
        exact congrArg (fun n => Multiset.replicate n 1) (by clear * - hs3; omega)
      rw [← hr1, ← hr2]; simp only [C₁, C₂]
      have h3' : ({3} : Multiset ℕ) = Multiset.replicate c3 3 + Multiset.replicate (1 - c3) 3 := hr3.symm
      rw [← Multiset.singleton_add 3, h3']
      exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons, Multiset.count_add]; ac_rfl
    · have hr1 : 1 ::ₘ (Multiset.replicate c1 1 + Multiset.replicate (sC - 2 - c1) 1 + {1}) = Multiset.replicate sC 1 := by
        rw [← Multiset.replicate_add, Nat.add_sub_cancel' hc1_le, ← Multiset.replicate_one,
          ← Multiset.replicate_add, ← Multiset.replicate_succ]
        exact congrArg (fun n => Multiset.replicate n 1) (by clear * - hsC2; omega)
      rw [← hr1, ← hr2]; simp only [C₁, C₂]
      have h3' : ({3} : Multiset ℕ) = Multiset.replicate c3 3 + Multiset.replicate (1 - c3) 3 := hr3.symm
      rw [← Multiset.singleton_add 3, h3']
      exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons, Multiset.count_add]; ac_rfl

/-- Helper: shifting endpoints off multiples of 3 preserves `≤` unless `a = b ∧ 3 ∣ a`. -/
private lemma h4_mod3_adj_le {a b : ℕ} (hle : a ≤ b) (hneq : ¬ (a = b ∧ a % 3 = 0)) :
    (if a % 3 = 0 then a + 1 else a) ≤ (if b % 3 = 0 then b - 1 else b) := by
  by_cases ha : a % 3 = 0 <;> by_cases hb : b % 3 = 0
  · rw [if_pos ha, if_pos hb]; omega
  · rw [if_pos ha, if_neg hb]; omega
  · rw [if_neg ha, if_pos hb]; omega
  · rw [if_neg ha, if_neg hb]; exact hle

/-- Helper: proves the `c3_run` arithmetic condition at `f₀ = p` cleanly (splitting `t_lo0`/`t_hi0` mod 3). -/
private lemma h4_sub3_Vge5_c3_p_ok
    {d p q sA W₁ V₁ sC m b2 d₂ oC b2' : ℕ}
    (hq5 : 5 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (hcard : m + b2 + sC + 4 = p + q)
    (hB_sum : W₁ + 3 * m + 3 = d) (hC_sum : V₁ + 3 + 2 * b2 + sC = d)
    (hW14 : 4 ≤ W₁) (hV15 : 5 ≤ V₁) (_hm2 : 2 ≤ m) (hb2_1 : 1 ≤ b2) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA)
    (h3m2 : p ≤ 3 * m + 2)
    (hcase : (W₁ = 4 ∧ d₂ = 3 ∧ oC = sC - 2 ∧ b2' = b2) ∨
      (5 ≤ W₁ ∧ 3 ≤ sC ∧ d₂ = 3 ∧ oC = sC - 3 ∧ b2' = b2) ∨
      (5 ≤ W₁ ∧ sC = 2 ∧ d₂ = 4 ∧ oC = (if W₁ = 5 then 1 else 0) ∧ b2' = b2 - 1))
    (h3m_hen : 3 * m + 2 ≤ p + (sA - (d₂ - 3)) → m ≤ p - 3 →
      (p - 3 - m) + ((p - 3 - m) - oC) + 1 ≤ 3 * m + 2) :
    let remS := sA - (d₂ - 3)
    let t_lo0 := max p (3 * (p - 3 - (oC + b2')) + 1)
    let t_lo := if t_lo0 % 3 = 0 then t_lo0 + 1 else t_lo0
    let t_hi0 := min (p + remS) (min (3 * min m (p - 3) + 2) (oC + 2 * b2' + V₁ - 1))
    let t_hi := if t_hi0 % 3 = 0 then t_hi0 - 1 else t_hi0
    t_lo ≤ t_hi ∧
    t_lo ≤ (p - 3 - t_lo / 3) + min (p - 3 - t_lo / 3) b2' + (V₁ - t_lo % 3) ∧
    (p - 3 - t_hi / 3) + ((p - 3 - t_hi / 3) - oC) + (3 - t_hi % 3) ≤ t_hi := by
  dsimp only
  obtain ⟨remS, hremS⟩ : ∃ x, x = sA - (d₂ - 3) := ⟨_, rfl⟩
  obtain ⟨t_lo0, ht_lo0⟩ : ∃ x, x = max p (3 * (p - 3 - (oC + b2')) + 1) := ⟨_, rfl⟩
  obtain ⟨t_lo, ht_lo⟩ : ∃ x, x = if t_lo0 % 3 = 0 then t_lo0 + 1 else t_lo0 := ⟨_, rfl⟩
  obtain ⟨t_hi0, ht_hi0⟩ : ∃ x, x = min (p + remS) (min (3 * min m (p - 3) + 2) (oC + 2 * b2' + V₁ - 1)) := ⟨_, rfl⟩
  obtain ⟨t_hi, ht_hi⟩ : ∃ x, x = if t_hi0 % 3 = 0 then t_hi0 - 1 else t_hi0 := ⟨_, rfl⟩
  rw [← hremS] at h3m_hen ⊢
  rw [← ht_lo0, ← ht_lo, ← ht_hi0, ← ht_hi]
  have hrem1 : 1 ≤ remS := by
    rw [hremS]; rcases hcase with ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨hW5, rfl, rfl, _⟩
    · clear * - hsA1; omega
    · clear * - hsA1; omega
    · clear * - hcard hB_sum hC_sum hd_eq hq5 hp7 hW5 hV15; omega
  have hsum_ge : p + remS ≤ oC + 2 * b2' + V₁ - 1 := by
    rw [hremS]; rcases hcase with ⟨_, rfl, rfl, rfl⟩ | ⟨_, hs3, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl, rfl⟩
    · clear * - hC_sum hd_eq hq5 hsC2; omega
    · clear * - hC_sum hd_eq hq5 hs3; omega
    · split_ifs <;> clear * - hC_sum hd_eq hq5 hb2_1 hsA1 <;> omega
  have hlo0_lt : 3 * (p - 3 - (oC + b2')) + 1 + 1 ≤ p + remS := by
    rw [hremS]; rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨hW5, hs3, rfl, rfl, rfl⟩ | ⟨hW5, rfl, rfl, rfl, rfl⟩
    · clear * - hcard hB_sum hd_eq hq5 hp7 hsC2 hsA1; omega
    · clear * - hcard hB_sum hd_eq hq5 hp7 hW5 hs3 hsA1; omega
    · split_ifs <;> clear * - hcard hB_sum hd_eq hq5 hp7 hW5 hb2_1 hsA1 <;> omega
  have hlo0_3m : 3 * (p - 3 - (oC + b2')) + 1 ≤ 3 * min m (p - 3) + 2 := by
    rcases hcase with ⟨_, _, rfl, rfl⟩ | ⟨_, hs3, _, rfl, rfl⟩ | ⟨_, rfl, _, rfl, rfl⟩
    · clear * - hcard hq5 hsC2 hp7; omega
    · clear * - hcard hq5 hs3 hp7; omega
    · split_ifs <;> clear * - hcard hq5 hb2_1 hp7 <;> omega
  have hthi0_eq : t_hi0 = min (p + remS) (3 * min m (p - 3) + 2) := by
    rw [ht_hi0]; clear * - hsum_ge; omega
  refine ⟨?_, ?_, ?_⟩
  · have hlo_le : t_lo0 ≤ t_hi0 := by rw [ht_lo0, hthi0_eq]; clear * - h3m2 hrem1 hlo0_lt hlo0_3m hp7; omega
    have hnot_eq0 : ¬ (t_lo0 = t_hi0 ∧ t_lo0 % 3 = 0) := by
      rintro ⟨heq, hm0⟩
      rw [ht_lo0] at heq hm0; rw [hthi0_eq] at heq
      by_cases htl : 3 * (p - 3 - (oC + b2')) + 1 ≤ p
      · have hmax : max p (3 * (p - 3 - (oC + b2')) + 1) = p := max_eq_left htl
        rw [hmax] at heq hm0; clear * - heq hm0 hrem1 hp7; omega
      · have hmax : max p (3 * (p - 3 - (oC + b2')) + 1) = 3 * (p - 3 - (oC + b2')) + 1 := max_eq_right (by clear * - htl; omega)
        rw [hmax] at hm0; clear * - hm0; omega
    rw [ht_lo, ht_hi]; exact h4_mod3_adj_le hlo_le hnot_eq0
  · by_cases htl : 3 * (p - 3 - (oC + b2')) + 1 ≤ p
    · have hlo0 : t_lo0 = p := by rw [ht_lo0]; clear * - htl; omega
      have hVb2 : m + sA + 3 ≤ V₁ + b2' := by
        rcases hcase with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, rfl, _, _, rfl⟩
        · clear * - hcard hC_sum hd_eq; omega
        · clear * - hcard hC_sum hd_eq; omega
        · clear * - hcard hC_sum hd_eq hb2_1; omega
      have hVb2_str : m + sA + 4 ≤ V₁ + b2' ∨ 2 ≤ sA := by
        rcases hcase with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨hW5, rfl, _, _, rfl⟩
        · left; clear * - hcard hC_sum hd_eq; omega
        · left; clear * - hcard hC_sum hd_eq; omega
        · right; clear * - hcard hB_sum hC_sum hd_eq hq5 hp7 hW5 hV15; omega
      rw [ht_lo, hlo0]
      by_cases hm0 : p % 3 = 0
      · rw [if_pos hm0]; rcases hVb2_str with h | h <;> clear * - hm0 hp7 hV15 h3m2 hVb2 h hsA1 <;> omega
      · rw [if_neg hm0]; rcases hVb2_str with h | h <;> clear * - hm0 hp7 hV15 h3m2 hVb2 h hsA1 <;> omega
    · have hlo0 : t_lo0 = 3 * (p - 3 - (oC + b2')) + 1 := by rw [ht_lo0]; clear * - htl; omega
      have hlo : t_lo = t_lo0 := by rw [ht_lo, hlo0]; rw [if_neg (by omega)]
      rw [hlo, hlo0]
      have hk : p - 3 - (3 * (p - 3 - (oC + b2')) + 1) / 3 = oC + b2' := by clear * - htl hp7; omega
      have hmod : (3 * (p - 3 - (oC + b2')) + 1) % 3 = 1 := by omega
      rw [hk, hmod]; clear * - hsum_ge hlo0_lt hV15; omega
  · by_cases h1 : p + remS ≤ 3 * min m (p - 3) + 2
    · have hhi0 : t_hi0 = p + remS := by rw [hthi0_eq]; clear * - h1; omega
      rw [ht_hi, hhi0]
      by_cases hm0 : (p + remS) % 3 = 0
      · rw [if_pos hm0]
        rcases hcase with ⟨rfl, rfl, rfl, _⟩ | ⟨hW5, hs3, rfl, rfl, _⟩ | ⟨hW5, rfl, rfl, rfl, _⟩
        · rw [hremS] at hm0 ⊢; clear * - hm0 hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hV15 hsC2 hsA1; omega
        · rw [hremS] at hm0 ⊢; clear * - hm0 hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW5 hV15 hs3 hsA1; omega
        · rw [hremS] at hm0 ⊢; split_ifs <;>
            clear * - hm0 hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW5 hV15 hsA1 <;> omega
      · rw [if_neg hm0]
        rcases hcase with ⟨rfl, rfl, rfl, _⟩ | ⟨hW5, hs3, rfl, rfl, _⟩ | ⟨hW5, rfl, rfl, rfl, _⟩
        · rw [hremS] at hm0 ⊢; clear * - hm0 hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hV15 hsC2 hsA1; omega
        · rw [hremS] at hm0 ⊢; clear * - hm0 hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW5 hV15 hs3 hsA1; omega
        · rw [hremS] at hm0 ⊢; split_ifs <;>
            clear * - hm0 hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW5 hV15 hsA1 <;> omega
    · have hhi0 : t_hi0 = 3 * min m (p - 3) + 2 := by rw [hthi0_eq]; clear * - h1; omega
      have hhi : t_hi = t_hi0 := by rw [ht_hi, hhi0]; rw [if_neg (by omega)]
      rw [hhi, hhi0]
      by_cases hmp : m ≤ p - 3
      · rw [min_eq_left hmp]
        have hdiv : (3 * m + 2) / 3 = m := by omega
        have hmod : (3 * m + 2) % 3 = 2 := by omega
        rw [hdiv, hmod]
        exact h3m_hen (by rw [min_eq_left hmp] at h1; clear * - h1; omega) hmp
      · rw [min_eq_right (by clear * - hmp; omega)]
        have hdiv : (3 * (p - 3) + 2) / 3 = p - 3 := by omega
        have hmod : (3 * (p - 3) + 2) % 3 = 2 := by omega
        rw [hdiv, hmod]; clear * - hp7; omega

private lemma h4_max4_add_le {a b c e r k d : ℕ}
    (ha : a + r + k ≤ d) (hb : b + r + k ≤ d) (hc : c + r + k ≤ d) (he : e + r + k ≤ d) :
    max (max a (max b c)) e + r + k ≤ d := by
  have h1 : max a (max b c) ≤ d - k - r := max_le (by clear * - ha; omega) (max_le (by clear * - hb; omega) (by clear * - hc; omega))
  have h2 : max (max a (max b c)) e ≤ d - k - r := max_le h1 (by clear * - he; omega)
  clear * - ha h2; omega

/-- Helper: `h4_sub3_W3_no2_Vge5_a3eq0` when `5 ≤ W₁ ∧ sC = 2`. -/
private lemma h4_sub3_W3_no2_Vge5_a3eq0_sC2
    {d p q sA W₁ V₁ m b2 : ℕ} {a b c : Multiset ℕ}
    (hq5 : 5 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ Multiset.replicate m 3)
    (hc_eq : c = V₁ ::ₘ 3 ::ₘ (Multiset.replicate b2 2 + Multiset.replicate 2 1))
    (hcard : m + b2 + 2 + 4 = p + q)
    (hB_sum : W₁ + 3 * m + 3 = d) (hC_sum : V₁ + 3 + 2 * b2 + 2 = d)
    (hW15 : 5 ≤ W₁) (hV15 : 5 ≤ V₁) (hm2 : 2 ≤ m) (hb2_1 : 1 ≤ b2) (hsA1 : 1 ≤ sA) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hs1 :
      (let kb1 := min m (p - 3)
       let kc1 := p - 3 - kb1
       let sB1 := 3 * kb1
       let sB2 := 3 * (m - kb1)
       let sC1 := kc1 + min kc1 (b2 + 1) + min kc1 1
       let sC2 := 1 + (0 + 2 * b2 + 3) - sC1
       kc1 ≤ 0 + b2 + 1 ∧
       max (max p (max (sB1 + 1) (sC1 + 1))) ((sB1 + sC1 + 4) / 2) +
         max (max q (max (sB2 + 1) (sC2 + 1))) ((sB2 + sC2 + 4) / 2) + 4 ≤ d)
  · exact h4_sub3_Vge5_s1_run hq5 hp7 hd_eq ha_eq hb_eq hc_eq hcard hB_sum hC_sum le_rfl
      (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) hs1
  · have h3m2 : p ≤ 3 * m + 2 := by
      by_contra hlt; apply hs1; dsimp only
      have hm_p : m ≤ p - 3 := by clear * - hlt hm2; omega
      have hkc1_pos : 1 ≤ p - 3 - m := by clear * - hlt hm2; omega
      rw [min_eq_left hm_p, min_eq_right hkc1_pos]
      refine ⟨by clear * - hcard hq5 hp7; omega, ?_⟩
      have hr_eq : max (max q (max (3 * (m - m) + 1) (1 + (0 + 2 * b2 + 3) - (p - 3 - m + min (p - 3 - m) (b2 + 1) + 1) + 1)))
          ((3 * (m - m) + (1 + (0 + 2 * b2 + 3) - (p - 3 - m + min (p - 3 - m) (b2 + 1) + 1)) + 4) / 2) =
          max q (1 + (0 + 2 * b2 + 3) - (p - 3 - m + min (p - 3 - m) (b2 + 1) + 1) + 1) := by
        rw [Nat.sub_self]; clear * - hq5; omega
      rw [hr_eq]
      by_cases hkb : p - 3 - m ≤ b2 + 1
      · rw [min_eq_left hkb]
        rcases max_choice q (1 + (0 + 2 * b2 + 3) - (p - 3 - m + (p - 3 - m) + 1) + 1) with hr | hr <;> rw [hr] <;>
          exact h4_max4_add_le
            (by clear * - hlt hm_p hkb hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsA1; omega)
            (by clear * - hlt hm_p hkb hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsA1; omega)
            (by clear * - hlt hm_p hkb hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsA1; omega)
            (by clear * - hlt hm_p hkb hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsA1; omega)
      · rw [min_eq_right (by clear * - hkb; omega)]
        rcases max_choice q (1 + (0 + 2 * b2 + 3) - (p - 3 - m + (b2 + 1) + 1) + 1) with hr | hr <;> rw [hr] <;>
          exact h4_max4_add_le
            (by clear * - hlt hm_p hkb hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsA1; omega)
            (by clear * - hlt hm_p hkb hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsA1; omega)
            (by clear * - hlt hm_p hkb hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsA1; omega)
            (by clear * - hlt hm_p hkb hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsA1; omega)
    have ht2 : HasMultiTreeEdgeAt 4 (4 ::ₘ (0 : Multiset ℕ)) (1 ::ₘ (1 ::ₘ {2})) 4 1 :=
      edgeAt_star3_B (v₂ := 1) (y₁ := 1) (y₂ := 2) le_rfl le_rfl (by decide)
    obtain ⟨rC, hrC_def⟩ : ∃ x, x = if W₁ = 5 then 0 else 1 := ⟨_, rfl⟩
    obtain ⟨oC, hoC_def⟩ : ∃ x, x = 1 - rC := ⟨_, rfl⟩
    have hoC_if : oC = if W₁ = 5 then 1 else 0 := by rw [hoC_def, hrC_def]; split_ifs <;> rfl
    have hrep : Multiset.replicate oC 1 + Multiset.replicate (b2 - 1) 2 + (1 ::ₘ {2}) + Multiset.replicate rC 1 =
        Multiset.replicate b2 2 + Multiset.replicate 2 1 := by
      have hr1 : Multiset.replicate oC 1 + {1} + Multiset.replicate rC 1 = Multiset.replicate 2 1 := by
        rw [← Multiset.replicate_one, ← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1
        rw [hoC_def, hrC_def]; split_ifs <;> omega
      have hr2 : Multiset.replicate (b2 - 1) 2 + {2} = Multiset.replicate b2 2 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ, Nat.sub_add_cancel hb2_1]
      rw [← hr1, ← hr2]
      exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons, Multiset.count_add, Multiset.count_singleton]; ac_rfl
    exact h4_sub3_Vge5_c3_run hq5 hp7 hd_eq ha_eq hb_eq hc_eq hB_sum hV15 (Or.inr ⟨rfl, rfl⟩)
      (by decide) (by clear * - hsA1; omega) (by clear * - hW15; omega) (by decide) (by clear * - hW15; omega)
      (by simp) rfl (by simp) ht2
      (by rw [hrC_def]; split_ifs with h; exact Or.inr ⟨by omega, rfl⟩; exact Or.inl le_rfl)
      (by rw [hoC_def, hrC_def]; split_ifs <;> clear * - hcard hb2_1 hq5 hp7 <;> omega)
      (by simp; rw [hoC_def, hrC_def]; split_ifs <;> clear * - hC_sum hb2_1 <;> omega) hrep
      (h4_sub3_Vge5_c3_p_ok hq5 hqp hp7 hd_eq hcard hB_sum hC_sum (by clear * - hW15; omega) hV15 hm2 hb2_1 le_rfl hsA1 h3m2
        (Or.inr (Or.inr ⟨hW15, rfl, rfl, hoC_if, rfl⟩))
        (fun hle hmp => by
          by_contra hgt; apply hs1; dsimp only
          have hkc1_pos : 1 ≤ p - 3 - m := by clear * - hgt hm2; omega
          rw [min_eq_left hmp, min_eq_right hkc1_pos]
          refine ⟨by clear * - hcard hq5 hp7; omega, ?_⟩
          rw [hoC_if] at hgt
          have hr_eq : max (max q (max (3 * (m - m) + 1) (1 + (0 + 2 * b2 + 3) - (p - 3 - m + min (p - 3 - m) (b2 + 1) + 1) + 1)))
              ((3 * (m - m) + (1 + (0 + 2 * b2 + 3) - (p - 3 - m + min (p - 3 - m) (b2 + 1) + 1)) + 4) / 2) =
              max q (1 + (0 + 2 * b2 + 3) - (p - 3 - m + min (p - 3 - m) (b2 + 1) + 1) + 1) := by
            rw [Nat.sub_self]; clear * - hq5; omega
          rw [hr_eq]
          by_cases hkb : p - 3 - m ≤ b2 + 1
          · rw [min_eq_left hkb]
            have hgt' : 2 * (p - 3 - m) + 1 > 3 * m + 2 + (if W₁ = 5 then 1 else 0) := by
              clear * - hgt; split_ifs at hgt ⊢ <;> omega
            split_ifs at hgt' with hW5 <;>
              (rcases max_choice q (1 + (0 + 2 * b2 + 3) - (p - 3 - m + (p - 3 - m) + 1) + 1) with hr | hr <;> rw [hr] <;>
               exact h4_max4_add_le
                 (by clear * - hle hgt' hmp hkb h3m2 hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hW5 hV15 hm2 hb2_1 hsA1; omega)
                 (by clear * - hle hgt' hmp hkb h3m2 hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hW5 hV15 hm2 hb2_1 hsA1; omega)
                 (by clear * - hle hgt' hmp hkb h3m2 hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hW5 hV15 hm2 hb2_1 hsA1; omega)
                 (by clear * - hle hgt' hmp hkb h3m2 hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hW5 hV15 hm2 hb2_1 hsA1; omega))
          · rw [min_eq_right (by clear * - hkb; omega)]
            split_ifs at hgt with hW5 <;>
              (rcases max_choice q (1 + (0 + 2 * b2 + 3) - (p - 3 - m + (b2 + 1) + 1) + 1) with hr | hr <;> rw [hr] <;>
               exact h4_max4_add_le
                 (by clear * - hle hgt hmp hkb h3m2 hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hW5 hV15 hm2 hb2_1 hsA1; omega)
                 (by clear * - hle hgt hmp hkb h3m2 hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hW5 hV15 hm2 hb2_1 hsA1; omega)
                 (by clear * - hle hgt hmp hkb h3m2 hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hW5 hV15 hm2 hb2_1 hsA1; omega)
                 (by clear * - hle hgt hmp hkb h3m2 hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hW5 hV15 hm2 hb2_1 hsA1; omega))))

/-- Helper: `h4_sub3_W3_no2` for `V₂ = 3, 5 ≤ q, 5 ≤ V₁, a3 = 0` (`Lc2 = [2^b2]`, `1 ≤ b2`).
    Uses `h4_sub3_Vge5_c3_run` at `p` (unconditional for `W₁ = 4`) or `h4_sub3_Vge5_s1_run` (for `5 ≤ W₁`). -/
private lemma h4_sub3_W3_no2_Vge5_a3eq0
    {d p q sA W₁ V₁ sC m b2 : ℕ} {a b c : Multiset ℕ}
    (hq5 : 5 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ Multiset.replicate m 3)
    (hc_eq : c = V₁ ::ₘ 3 ::ₘ (Multiset.replicate b2 2 + Multiset.replicate sC 1))
    (hcard : m + b2 + sC + 4 = p + q)
    (hB_sum : W₁ + 3 * m + 3 = d) (hC_sum : V₁ + 3 + 2 * b2 + sC = d)
    (hW14 : 4 ≤ W₁) (hV15 : 5 ≤ V₁) (hm2 : 2 ≤ m) (hb2_1 : 1 ≤ b2) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hW4 : W₁ = 4
  · subst hW4
    have ht2 : HasMultiTreeEdgeAt 3 (3 ::ₘ (0 : Multiset ℕ)) (1 ::ₘ (1 ::ₘ {1})) 3 1 :=
      edgeAt_star3_B (v₂ := 1) (y₁ := 1) (y₂ := 1) le_rfl le_rfl le_rfl
    have hrep : Multiset.replicate (sC - 2) 1 + Multiset.replicate b2 2 + (1 ::ₘ {1}) + Multiset.replicate 0 1 =
        Multiset.replicate b2 2 + Multiset.replicate sC 1 := by
      have h11 : (1 ::ₘ ({1} : Multiset ℕ)) = Multiset.replicate 2 1 := by decide
      rw [Multiset.replicate_zero, add_zero, h11]
      have h1s : Multiset.replicate (sC - 2) 1 + Multiset.replicate 2 1 = Multiset.replicate sC 1 := by
        rw [← Multiset.replicate_add]; congr 1; clear * - hsC2; omega
      rw [← h1s]; exact Multiset.ext.mpr fun t => by simp only [Multiset.count_add]; ac_rfl
    exact h4_sub3_Vge5_c3_run hq5 hp7 hd_eq ha_eq hb_eq hc_eq hB_sum hV15 (Or.inr ⟨rfl, rfl⟩)
      le_rfl (by clear * - hsA1; omega) (by decide) (by decide) (by decide) (by simp) rfl (by simp) ht2
      (Or.inr ⟨rfl, rfl⟩) (by clear * - hcard hsC2 hq5 hp7; omega) (by simp; clear * - hC_sum hsC2; omega) hrep
      (h4_sub3_Vge5_c3_p_ok hq5 hqp hp7 hd_eq hcard hB_sum hC_sum le_rfl hV15 hm2 hb2_1 hsC2 hsA1
        (by clear * - hB_sum hd_eq hq5 hsA1; omega)
        (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
        (fun h _ => by clear * - h hB_sum hd_eq hq5; omega))
  · have hW15 : 5 ≤ W₁ := by clear * - hW14 hW4; omega
    by_cases hsC3 : 3 ≤ sC
    · by_cases hs1 :
          (let kb1 := min (m + 1) (p - 3)
           let kc1 := p - 3 - kb1
           let sB1 := 3 * kb1
           let sB2 := 3 * (m + 1 - kb1)
           let sC1 := kc1 + min kc1 (b2 + 1) + min kc1 1
           let sC2 := 1 + ((sC - 3) + 2 * b2 + 3) - sC1
           kc1 ≤ (sC - 3) + b2 + 1 ∧
           max (max p (max (sB1 + 1) (sC1 + 1))) ((sB1 + sC1 + 4) / 2) +
             max (max q (max (sB2 + 1) (sC2 + 1))) ((sB2 + sC2 + 4) / 2) + 3 ≤ d)
      · exact h4_sub3_Vge5_s1_run hq5 hp7 hd_eq ha_eq hb_eq hc_eq hcard hB_sum hC_sum hsC2
          (Or.inl ⟨rfl, rfl, rfl, hsC3, rfl, rfl⟩) hs1
      · have h3m2 : p ≤ 3 * m + 2 := by
          by_contra hlt; apply hs1; dsimp only
          have hm1_p : m + 1 ≤ p - 3 := by clear * - hlt hm2; omega
          have hkc1_pos : 1 ≤ p - 3 - (m + 1) := by clear * - hlt hm2; omega
          rw [min_eq_left hm1_p, min_eq_right hkc1_pos]
          refine ⟨by clear * - hcard hsC3 hq5 hp7; omega, ?_⟩
          have hr_eq : max (max q (max (3 * (m + 1 - (m + 1)) + 1) (1 + (sC - 3 + 2 * b2 + 3) - (p - 3 - (m + 1) + min (p - 3 - (m + 1)) (b2 + 1) + 1) + 1)))
              ((3 * (m + 1 - (m + 1)) + (1 + (sC - 3 + 2 * b2 + 3) - (p - 3 - (m + 1) + min (p - 3 - (m + 1)) (b2 + 1) + 1)) + 4) / 2) =
              max q (1 + (sC - 3 + 2 * b2 + 3) - (p - 3 - (m + 1) + min (p - 3 - (m + 1)) (b2 + 1) + 1) + 1) := by
            rw [Nat.sub_self]; clear * - hq5; omega
          rw [hr_eq]
          by_cases hkb : p - 3 - (m + 1) ≤ b2 + 1
          · rw [min_eq_left hkb]
            rcases max_choice q (1 + (sC - 3 + 2 * b2 + 3) - (p - 3 - (m + 1) + (p - 3 - (m + 1)) + 1) + 1) with hr | hr <;> rw [hr] <;>
              exact h4_max4_add_le
                (by clear * - hlt hm1_p hkb hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsC3 hsA1; omega)
                (by clear * - hlt hm1_p hkb hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsC3 hsA1; omega)
                (by clear * - hlt hm1_p hkb hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsC3 hsA1; omega)
                (by clear * - hlt hm1_p hkb hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsC3 hsA1; omega)
          · rw [min_eq_right (by clear * - hkb; omega)]
            rcases max_choice q (1 + (sC - 3 + 2 * b2 + 3) - (p - 3 - (m + 1) + (b2 + 1) + 1) + 1) with hr | hr <;> rw [hr] <;>
              exact h4_max4_add_le
                (by clear * - hlt hm1_p hkb hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsC3 hsA1; omega)
                (by clear * - hlt hm1_p hkb hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsC3 hsA1; omega)
                (by clear * - hlt hm1_p hkb hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsC3 hsA1; omega)
                (by clear * - hlt hm1_p hkb hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsC3 hsA1; omega)
        have ht2 : HasMultiTreeEdgeAt 3 (3 ::ₘ (0 : Multiset ℕ)) (1 ::ₘ (1 ::ₘ {1})) 3 1 :=
          edgeAt_star3_B (v₂ := 1) (y₁ := 1) (y₂ := 1) le_rfl le_rfl le_rfl
        have hrep : Multiset.replicate (sC - 3) 1 + Multiset.replicate b2 2 + (1 ::ₘ {1}) + Multiset.replicate 1 1 =
            Multiset.replicate b2 2 + Multiset.replicate sC 1 := by
          have h11 : (1 ::ₘ ({1} : Multiset ℕ)) = Multiset.replicate 2 1 := by decide
          rw [h11]
          have h1s : Multiset.replicate (sC - 3) 1 + Multiset.replicate 2 1 + Multiset.replicate 1 1 = Multiset.replicate sC 1 := by
            rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1; clear * - hsC3; omega
          rw [← h1s]; exact Multiset.ext.mpr fun t => by simp only [Multiset.count_add]; ac_rfl
        exact h4_sub3_Vge5_c3_run hq5 hp7 hd_eq ha_eq hb_eq hc_eq hB_sum hV15 (Or.inr ⟨rfl, rfl⟩)
          le_rfl (by clear * - hsA1; omega) (by clear * - hW15; omega) (by decide) (by clear * - hW15; omega)
          (by simp) rfl (by simp) ht2 (Or.inl le_rfl)
          (by clear * - hcard hsC3 hq5 hp7; omega) (by simp; clear * - hC_sum hsC3; omega) hrep
          (h4_sub3_Vge5_c3_p_ok hq5 hqp hp7 hd_eq hcard hB_sum hC_sum hW14 hV15 hm2 hb2_1 hsC2 hsA1 h3m2
            (Or.inr (Or.inl ⟨hW15, hsC3, rfl, rfl, rfl⟩))
            (fun hle hmp => by
              by_cases hm_eq : m = p - 3
              · rw [hm_eq]; clear * - hp7; omega
              · have hm1_p : m + 1 ≤ p - 3 := by clear * - hmp hm_eq; omega
                by_contra hgt; apply hs1; dsimp only; rw [min_eq_left hm1_p]
                have hkc1_pos : 1 ≤ p - 3 - (m + 1) := by clear * - hm1_p hgt hm2; omega
                rw [min_eq_right hkc1_pos]
                refine ⟨by clear * - hcard hsC3 hq5 hp7; omega, ?_⟩
                have hr_eq : max (max q (max (3 * (m + 1 - (m + 1)) + 1) (1 + (sC - 3 + 2 * b2 + 3) - (p - 3 - (m + 1) + min (p - 3 - (m + 1)) (b2 + 1) + 1) + 1)))
                    ((3 * (m + 1 - (m + 1)) + (1 + (sC - 3 + 2 * b2 + 3) - (p - 3 - (m + 1) + min (p - 3 - (m + 1)) (b2 + 1) + 1)) + 4) / 2) =
                    max q (1 + (sC - 3 + 2 * b2 + 3) - (p - 3 - (m + 1) + min (p - 3 - (m + 1)) (b2 + 1) + 1) + 1) := by
                  rw [Nat.sub_self]; clear * - hq5; omega
                rw [hr_eq]
                by_cases hkb : p - 3 - (m + 1) ≤ b2 + 1
                · rw [min_eq_left hkb]
                  rcases max_choice q (1 + (sC - 3 + 2 * b2 + 3) - (p - 3 - (m + 1) + (p - 3 - (m + 1)) + 1) + 1) with hr | hr <;> rw [hr] <;>
                    exact h4_max4_add_le
                      (by clear * - hle hgt hm1_p hkb h3m2 hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsC3 hsA1; omega)
                      (by clear * - hle hgt hm1_p hkb h3m2 hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsC3 hsA1; omega)
                      (by clear * - hle hgt hm1_p hkb h3m2 hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsC3 hsA1; omega)
                      (by clear * - hle hgt hm1_p hkb h3m2 hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsC3 hsA1; omega)
                · rw [min_eq_right (by clear * - hkb; omega)]
                  rcases max_choice q (1 + (sC - 3 + 2 * b2 + 3) - (p - 3 - (m + 1) + (b2 + 1) + 1) + 1) with hr | hr <;> rw [hr] <;>
                    exact h4_max4_add_le
                      (by clear * - hle hgt hm1_p hkb h3m2 hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsC3 hsA1; omega)
                      (by clear * - hle hgt hm1_p hkb h3m2 hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsC3 hsA1; omega)
                      (by clear * - hle hgt hm1_p hkb h3m2 hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsC3 hsA1; omega)
                      (by clear * - hle hgt hm1_p hkb h3m2 hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hV15 hm2 hb2_1 hsC3 hsA1; omega)))
    · have hsC2e : sC = 2 := by clear * - hsC2 hsC3; omega
      subst hsC2e
      exact h4_sub3_W3_no2_Vge5_a3eq0_sC2 hq5 hqp hp7 hd_eq ha_eq hb_eq hc_eq hcard hB_sum hC_sum
        hW15 hV15 hm2 hb2_1 hsA1

/-- Runner helper for `h4_sub3_W3_no2_V1eq4_W4`: applies `h4_const3_oB0_find`/`apply` with `oC = sC - 2`. -/
private lemma h4_sub3_W3_no2_V1eq4_W4_sw
    {d p q sA sC m a3 b2 f₀ f₁ : ℕ} {a b c : Multiset ℕ}
    (hq5 : 5 ≤ q) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = 4 ::ₘ 3 ::ₘ Multiset.replicate m 3)
    (hc_eq : c = 4 ::ₘ 3 ::ₘ (Multiset.replicate b2 2 + Multiset.replicate a3 3 + Multiset.replicate sC 1))
    (hcard : m + a3 + b2 + sC + 4 = p + q)
    (hB_sum : 4 + 3 * m + 3 = d) (hC_sum : 7 + 2 * b2 + 3 * a3 + sC = d)
    (_hm2 : 2 ≤ m) (hb2_1 : 1 ≤ b2) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA)
    (hfp : (f₀ = q ∧ f₁ = p) ∨ (f₀ = p ∧ f₁ = q))
    (hno_j : ¬ (sC = 2 ∧ a3 = 0 ∧ f₀ % 5 = 4))
    (hok : ∀ t_lo0 t_lo t_hi0 t_hi,
      t_lo0 = max f₀ (3 * (f₀ - 3 - ((sC - 2) + b2 + a3)) + 1) →
      t_lo = (if t_lo0 % 3 = 0 then t_lo0 + 1 else t_lo0) →
      t_hi0 = min (f₀ + sA) (min (3 * min m (f₀ - 3) + 2) ((sC - 2) + 2 * b2 + 3 * a3 + 3)) →
      t_hi = (if t_hi0 % 3 = 0 then t_hi0 - 1 else t_hi0) →
      t_lo ≤ t_hi ∧
      t_lo ≤ maxSum123 (sC - 2) b2 a3 (f₀ - 3 - t_lo / 3) + (4 - t_lo % 3) ∧
      minSum123 (sC - 2) b2 a3 (f₀ - 3 - t_hi / 3) + (3 - t_hi % 3) ≤ t_hi) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set oC := sC - 2
  set Lc : List ℕ := List.replicate oC 1 ++ List.replicate b2 2 ++ List.replicate a3 3
  have hsc : Lc.Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
      List.pairwise_replicate.mpr (Or.inr le_rfl),
      fun x hx y hy => by rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]; decide⟩,
     List.pairwise_replicate.mpr (Or.inr le_rfl),
     fun x hx y hy => by
       rw [List.eq_of_mem_replicate hy]
       rcases List.mem_append.mp hx with h | h <;> (rw [List.eq_of_mem_replicate h]; decide)⟩
  have hc1 : ∀ y ∈ Lc, 1 ≤ y := fun y hy => by
    rcases List.mem_append.mp hy with h | h
    · rcases List.mem_append.mp h with h1 | h1
      · rw [List.eq_of_mem_replicate h1]
      · rw [List.eq_of_mem_replicate h1]; decide
    · rw [List.eq_of_mem_replicate h]; decide
  have hcle : ∀ y ∈ Lc, y ≤ 3 := fun y hy => by
    rcases List.mem_append.mp hy with h | h
    · rcases List.mem_append.mp h with h1 | h1 <;> (rw [List.eq_of_mem_replicate h1]; decide)
    · rw [List.eq_of_mem_replicate h]
  have hgc : maxGapOk (4 - 2) Lc :=
    maxGapOk_of_le (by decide) hsc hc1 (fun y hy => by have := hcle y hy; omega)
  have hLc_len : Lc.length = oC + b2 + a3 := by simp [Lc, Nat.add_assoc]
  have hLc_sum : Lc.sum = oC + 2 * b2 + 3 * a3 := by simp [Lc]; omega
  have hmin_eq : ∀ k, k ≤ Lc.length → minSum Lc k = minSum123 oC b2 a3 k := fun k hk => by
    unfold minSum minSum123; simp only [Lc, List.take_append, List.take_replicate, List.length_append,
      List.length_replicate, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
    rw [hLc_len] at hk; clear * - hk; omega
  have hmax_eq : ∀ k, k ≤ Lc.length → maxSum Lc k = maxSum123 oC b2 a3 k := fun k hk => by
    have hcomp := minSum_add_maxSum_compl Lc (k := Lc.length - k) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hk, hmin_eq (Lc.length - k) (Nat.sub_le _ _), hLc_len, hLc_sum] at hcomp
    rw [hLc_len] at hk
    unfold minSum123 at hcomp; unfold maxSum123; clear * - hcomp hk; omega
  have ht2 : HasMultiTreeEdgeAt 3 (3 ::ₘ (0 : Multiset ℕ)) (1 ::ₘ (1 ::ₘ {1})) 3 1 :=
    edgeAt_star3_B (v₂ := 1) (y₁ := 1) (y₂ := 1) le_rfl le_rfl le_rfl
  have hC_out : 4 ::ₘ 3 ::ₘ ((Lc : Multiset ℕ) + (1 ::ₘ {1}) + Multiset.replicate 0 1) = c := by
    rw [hc_eq, Multiset.replicate_zero, add_zero]; congr 1; congr 1
    simp only [Lc, ← Multiset.coe_add, Multiset.coe_replicate]
    have h11 : (1 ::ₘ ({1} : Multiset ℕ)) = Multiset.replicate 2 1 := by decide
    rw [h11]
    have h1s : Multiset.replicate oC 1 + Multiset.replicate 2 1 = Multiset.replicate sC 1 := by
      rw [← Multiset.replicate_add]; congr 1; dsimp only [oC]; omega
    rw [← h1s]; exact Multiset.ext.mpr fun t => by simp only [Multiset.count_add]; ac_rfl
  obtain ⟨t_lo0, ht_lo0⟩ : ∃ x, x = max f₀ (3 * (f₀ - 3 - (oC + b2 + a3)) + 1) := ⟨_, rfl⟩
  obtain ⟨t_lo, ht_lo⟩ : ∃ x, x = if t_lo0 % 3 = 0 then t_lo0 + 1 else t_lo0 := ⟨_, rfl⟩
  obtain ⟨t_hi0, ht_hi0⟩ : ∃ x, x = min (f₀ + sA) (min (3 * min m (f₀ - 3) + 2) (oC + 2 * b2 + 3 * a3 + 3)) := ⟨_, rfl⟩
  obtain ⟨t_hi, ht_hi⟩ : ∃ x, x = if t_hi0 % 3 = 0 then t_hi0 - 1 else t_hi0 := ⟨_, rfl⟩
  obtain ⟨hle, hst, hen⟩ := hok t_lo0 t_lo t_hi0 t_hi ht_lo0 ht_lo ht_hi0 ht_hi
  have hf5 : 5 ≤ f₀ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq5 hp7 <;> omega
  have hlo_ge0 : t_lo0 ≤ t_lo := by rw [ht_lo]; clear * -; split_ifs <;> omega
  have hhi_le0 : t_hi ≤ t_hi0 := by rw [ht_hi]; clear * -; split_ifs <;> omega
  have hhi0_pos : 1 ≤ t_hi0 := by rw [ht_hi0]; clear * - hf5 hb2_1; omega
  have hlo_f : f₀ ≤ t_lo := by
    have h0 : f₀ ≤ t_lo0 := by rw [ht_lo0]; exact le_max_left _ _
    clear * - h0 hlo_ge0; omega
  have hhi_sA : t_hi ≤ f₀ + sA := by
    have h0 : t_hi0 ≤ f₀ + sA := by rw [ht_hi0]; exact min_le_left _ _
    clear * - hhi_le0 h0; omega
  have hlo_m : t_lo % 3 ≠ 0 := by rw [ht_lo]; clear * -; split_ifs with h <;> omega
  have hhi_m : t_hi % 3 ≠ 0 := by rw [ht_hi]; clear * - hhi0_pos; split_ifs with h <;> omega
  have hkb_lo : f₀ - 3 ≤ t_lo / 3 + Lc.length := by
    rw [hLc_len]; have h0 : 3 * (f₀ - 3 - (oC + b2 + a3)) + 1 ≤ t_lo0 := by rw [ht_lo0]; exact le_max_right _ _
    clear * - h0 hlo_ge0; omega
  have hkb_hi : t_hi / 3 ≤ min m (f₀ - 3) := by
    have h0 : t_hi0 ≤ 3 * min m (f₀ - 3) + 2 := by rw [ht_hi0]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    clear * - hhi_le0 h0; omega
  rcases h4_const3_oB0_find (by clear * - hf5; omega) le_rfl hsc hlo_f hhi_sA hle hlo_m hhi_m hkb_lo hkb_hi
    (by rw [hmax_eq _ (by clear * - hkb_lo; omega)]; exact hst) (by rw [hmin_eq _ (by clear * - hkb_lo hle; omega)]; exact hen) with
    ⟨d₀, h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨k, hk1, hk2, hk3, hk4, hk5, hk6, hk7⟩
  · have hres := h4_const3_oB0_apply (d := d) (f₀ := f₀) (f₁ := f₁) (sA := sA) (d₂ := 3)
      (W₂ := 4) (V₁ := 4) (V₂ := 3) (w₂ := 3) (v₂ := 1) (rC := 0) (mB := m) (d₀ := d₀)
      (B₂' := 0) (C₂' := 1 ::ₘ {1}) (Lc := Lc)
      (by clear * - hf5; omega) (by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq5 hp7 <;> omega)
      le_rfl (by clear * - hsA1; omega) (by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hd_eq <;> omega)
      (by simp) (by simp) (by simp) ht2 (by decide) (by decide) (by decide) le_rfl
      hsc hc1 hgc (by rw [hLc_len]; dsimp only [oC]; clear * - hcard hsC2 hq5 hp7 hfp; rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      (by simp; clear * - hB_sum; omega) (by simp [hLc_sum]; dsimp only [oC]; clear * - hC_sum hsC2; omega)
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) h1 (by clear * - h2; omega) h3 h4 h5 h6 h7 h8
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, by rw [hfz, hC_out], hxyz, htr⟩
    · rw [hfx, ha_eq]; rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons]; ac_rfl
      · rfl
    · rw [hfy, hb_eq, Multiset.replicate_zero, add_zero, add_zero, add_zero]
      exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons]; ac_rfl
  · exfalso
    rw [hmin_eq _ hk5] at hk6
    rw [hmax_eq _ (by clear * - hk5; omega)] at hk7
    by_cases ho1 : 1 ≤ oC
    · have hstep : minSum123 oC b2 a3 (f₀ - 3 - k + 1) ≤ 1 + maxSum123 oC b2 a3 (f₀ - 3 - k) := by
        unfold minSum123 maxSum123; clear * - ho1 hk5 hLc_len; omega
      clear * - hstep hk6 hk7; omega
    · have hsC2e : sC = 2 := by dsimp only [oC] at ho1; clear * - ho1 hsC2; omega
      have ho0 : oC = 0 := by dsimp only [oC]; clear * - hsC2e; omega
      have hb2_2 : 2 ≤ b2 := by clear * - hsC2e hB_sum hC_sum hb2_1; omega
      rw [ho0] at hk6 hk7
      unfold minSum123 at hk6; unfold maxSum123 at hk7
      rw [hLc_len, ho0] at hk5
      by_cases ha0 : a3 = 0
      · rw [ha0] at hk5 hk7
        have hf4m : f₀ % 5 = 4 := by clear * - hk1 hk4 hk5 hk6 hk7 hf5; omega
        exact hno_j ⟨hsC2e, ha0, hf4m⟩
      · by_cases hkb : f₀ - 3 - k + 1 ≤ b2
        · clear * - ha0 hkb hk4 hk5 hk6 hk7 hf5; omega
        · clear * - ha0 hkb hb2_2 hk3 hk4 hk5 hk6 hk7 hcard hB_sum hC_sum hd_eq hsC2e hfp hq5 hp7
          rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- Helper: `h4_sub3_W3_no2_V1eq4` when `W₁ = 4`. -/
private lemma h4_sub3_W3_no2_V1eq4_W4
    {d p q sA sC m a3 b2 : ℕ} {a b c : Multiset ℕ}
    (hq5 : 5 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = 4 ::ₘ 3 ::ₘ Multiset.replicate m 3)
    (hc_eq : c = 4 ::ₘ 3 ::ₘ (Multiset.replicate b2 2 + Multiset.replicate a3 3 + Multiset.replicate sC 1))
    (hcard : m + a3 + b2 + sC + 4 = p + q)
    (hB_sum : 4 + 3 * m + 3 = d) (hC_sum : 7 + 2 * b2 + 3 * a3 + sC = d)
    (hm2 : 2 ≤ m) (hb2_1 : 1 ≤ b2) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hq6 : sC = 2 ∧ a3 = 0 ∧ q = 6
  · rcases hq6 with ⟨rfl, rfl, rfl⟩
    have hb2_2 : 2 ≤ b2 := by clear * - hB_sum hC_sum hm2; omega
    exact h4_sub3_tri3_kb_apply (d := d) (f₁ := 6) (f₂ := p) (sA := sA) (V₁ := 4) (V₃ := 2) (v₁₂ := 1) (kb := 1)
      (by decide) (by clear * - hp7; omega) (by clear * - hd_eq; omega)
      (by rw [ha_eq]; exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons]; ac_rfl)
      hb_eq hc_eq (by clear * - hcard; omega) hB_sum hC_sum
      le_rfl (Or.inr rfl) (Or.inl ⟨rfl, hb2_1⟩) le_rfl (by decide) hm2 le_rfl
      (by clear * - hm2; omega) (by decide) (by simp; clear * - hb2_2; omega) (Or.inr (by simp))
      (by simp [minSum123, maxSum123]; clear * - hb2_2 hsA1; omega)
  · by_cases h99 : p = 9 ∧ q = 9 ∧ sA = 1 ∧ a3 = 0
    · rcases h99 with ⟨rfl, rfl, rfl, rfl⟩
      have hm3 : 3 ≤ m ∧ 3 ≤ sC ∧ 3 ≤ b2 := by clear * - hcard hB_sum hC_sum hd_eq; omega
      exact h4_sub3_tri3_kb_apply (d := d) (f₁ := 9) (f₂ := 9) (sA := 1) (V₁ := 4) (V₃ := 2) (v₁₂ := 1) (kb := 2)
        (by decide) (by decide) hd_eq ha_eq hb_eq hc_eq hcard hB_sum hC_sum
        le_rfl (Or.inr rfl) (Or.inl ⟨rfl, hb2_1⟩) le_rfl (by decide) hm2 hsC2
        (by clear * - hm3; omega) (by decide) (by simp; clear * - hm3; omega) (Or.inr (by simp))
        (by simp [minSum123, maxSum123]; clear * - hm3; omega)
    · by_cases hpj : sC = 2 ∧ a3 = 0 ∧ p % 5 = 4
      · rcases hpj with ⟨hs2, ha0, hpm4⟩
        have hqm1 : q % 5 = 1 := by clear * - hs2 ha0 hpm4 hB_sum hC_sum hcard hd_eq; omega
        have hq11 : 11 ≤ q := by clear * - hq5 hqm1 hq6 hs2 ha0; omega
        apply h4_sub3_W3_no2_V1eq4_W4_sw hq5 hp7 hd_eq ha_eq hb_eq hc_eq hcard hB_sum hC_sum hm2 hb2_1 hsC2 hsA1
          (Or.inl ⟨rfl, rfl⟩) (by clear * - hqm1; omega)
        intro t_lo0 t_lo t_hi0 t_hi ht_lo0 ht_lo ht_hi0 ht_hi
        have hhi0 : t_hi0 = min (q + sA) (3 * (q - 3) + 2) := by
          rw [ht_hi0]; clear * - hB_sum hC_sum hd_eq hp7 hq11 hs2 ha0; omega
        have hlo0_lt : 3 * (q - 3 - ((sC - 2) + b2 + a3)) + 1 + 1 ≤ q + sA := by
          clear * - hcard hB_sum hd_eq hp7 hq11 hs2 hsA1; omega
        refine ⟨?_, ?_, ?_⟩
        · have h1 : t_lo0 ≤ t_hi0 := by rw [ht_lo0, hhi0]; clear * - hlo0_lt hsA1 hq11; omega
          have h2 : ¬ (t_lo0 = t_hi0 ∧ t_lo0 % 3 = 0) := by
            rintro ⟨he, hm0⟩; rw [ht_lo0] at he hm0; rw [hhi0] at he
            by_cases htl : 3 * (q - 3 - ((sC - 2) + b2 + a3)) + 1 ≤ q
            · rw [max_eq_left htl] at he hm0; clear * - he hm0 hsA1 hq11; omega
            · rw [max_eq_right (by clear * - htl; omega)] at hm0; clear * - hm0; omega
          rw [ht_lo, ht_hi]; exact h4_mod3_adj_le h1 h2
        · by_cases htl : 3 * (q - 3 - ((sC - 2) + b2 + a3)) + 1 ≤ q
          · have hlo0 : t_lo0 = q := by rw [ht_lo0]; clear * - htl; omega
            rw [ht_lo, hlo0, hs2, ha0]; unfold maxSum123
            simp only [Nat.add_zero, Nat.min_zero]
            split_ifs with h_m <;> clear * - hq11 hqp hcard hB_sum hC_sum hd_eq hs2 ha0 hsA1 h_m <;> omega
          · have hlo0 : t_lo0 = 3 * (q - 3 - ((sC - 2) + b2 + a3)) + 1 := by rw [ht_lo0]; clear * - htl; omega
            rw [ht_lo, hlo0, if_neg (by omega)]; unfold maxSum123
            clear * - htl hlo0_lt hcard hB_sum hC_sum hd_eq hp7 hs2 ha0; omega
        · by_cases h1 : q + sA ≤ 3 * (q - 3) + 2
          · have hhi : t_hi0 = q + sA := by rw [hhi0]; clear * - h1; omega
            rw [ht_hi, hhi, hs2, ha0]; unfold minSum123
            simp only [Nat.sub_self, Nat.zero_add, Nat.min_zero, Nat.sub_zero]
            split_ifs with h_m <;> clear * - h1 hq11 hqp hcard hB_sum hC_sum hd_eq hs2 ha0 hsA1 h_m <;> omega
          · have hhi : t_hi0 = 3 * (q - 3) + 2 := by rw [hhi0]; clear * - h1; omega
            rw [ht_hi, hhi, if_neg (by omega)]; unfold minSum123; clear * - hq11; omega
      · apply h4_sub3_W3_no2_V1eq4_W4_sw hq5 hp7 hd_eq ha_eq hb_eq hc_eq hcard hB_sum hC_sum hm2 hb2_1 hsC2 hsA1
          (Or.inr ⟨rfl, rfl⟩) hpj
        intro t_lo0 t_lo t_hi0 t_hi ht_lo0 ht_lo ht_hi0 ht_hi
        have hhi0 : t_hi0 = min (p + sA) (3 * (p - 3) + 2) := by
          rw [ht_hi0]; clear * - hB_sum hC_sum hd_eq hq5 hp7 hsC2; omega
        have hlo0_lt : 3 * (p - 3 - ((sC - 2) + b2 + a3)) + 1 + 1 ≤ p + sA := by
          clear * - hcard hB_sum hd_eq hq5 hp7 hsC2 hsA1; omega
        refine ⟨?_, ?_, ?_⟩
        · have h1 : t_lo0 ≤ t_hi0 := by rw [ht_lo0, hhi0]; clear * - hlo0_lt hsA1 hp7; omega
          have h2 : ¬ (t_lo0 = t_hi0 ∧ t_lo0 % 3 = 0) := by
            rintro ⟨he, hm0⟩; rw [ht_lo0] at he hm0; rw [hhi0] at he
            by_cases htl : 3 * (p - 3 - ((sC - 2) + b2 + a3)) + 1 ≤ p
            · rw [max_eq_left htl] at he hm0; clear * - he hm0 hsA1 hp7; omega
            · rw [max_eq_right (by clear * - htl; omega)] at hm0; clear * - hm0; omega
          rw [ht_lo, ht_hi]; exact h4_mod3_adj_le h1 h2
        · by_cases htl : 3 * (p - 3 - ((sC - 2) + b2 + a3)) + 1 ≤ p
          · have hlo0 : t_lo0 = p := by rw [ht_lo0]; clear * - htl; omega
            have hnot_9a0 : ¬ (p = 9 ∧ a3 = 0) := by
              rintro ⟨hp9, ha0⟩
              have hcases : (sC = 2 ∧ q = 6) ∨ (q = 9 ∧ sA = 1) := by
                clear * - hp9 ha0 hq5 hqp hcard hB_sum hC_sum hd_eq hsC2 hsA1; omega
              rcases hcases with ⟨hs2, hq6e⟩ | ⟨hq9, hs1⟩
              · exact hq6 ⟨hs2, ha0, hq6e⟩
              · exact h99 ⟨hp9, hq9, hs1, ha0⟩
            rw [ht_lo, hlo0]; unfold maxSum123
            by_cases hm0 : p % 3 = 0
            · rw [if_pos hm0]
              by_cases hp9 : p = 9
              · have ha1 : 1 ≤ a3 := by by_contra h0; exact hnot_9a0 ⟨hp9, by clear * - h0; omega⟩
                clear * - hp9 ha1 hq5 hqp hcard hB_sum hC_sum hd_eq hm2 hb2_1 hsC2 hsA1; omega
              · clear * - hm0 hp9 hp7 hq5 hqp hcard hB_sum hC_sum hd_eq hm2 hb2_1 hsC2 hsA1; omega
            · rw [if_neg hm0]; clear * - hm0 hp7 hq5 hqp hcard hB_sum hC_sum hd_eq hm2 hb2_1 hsC2 hsA1; omega
          · have hlo0 : t_lo0 = 3 * (p - 3 - ((sC - 2) + b2 + a3)) + 1 := by rw [ht_lo0]; clear * - htl; omega
            rw [ht_lo, hlo0, if_neg (by omega)]; unfold maxSum123
            clear * - htl hlo0_lt hcard hB_sum hC_sum hd_eq hq5 hsC2; omega
        · by_cases h1 : p + sA ≤ 3 * (p - 3) + 2
          · have hhi : t_hi0 = p + sA := by rw [hhi0]; clear * - h1; omega
            rw [ht_hi, hhi]; unfold minSum123
            split_ifs with h_m
            · obtain ⟨k, hk⟩ : ∃ k, k = (p + sA - 1) / 3 := ⟨_, rfl⟩
              have h3k : 3 * k + (p + sA - 1) % 3 = p + sA - 1 := by rw [hk]; exact Nat.div_add_mod _ 3
              have hmod : (p + sA - 1) % 3 = 2 := by clear * - h_m hp7; omega
              rw [← hk, hmod]; rw [hmod] at h3k
              clear * - h1 h3k hq5 hqp hp7 hcard hB_sum hC_sum hd_eq hm2 hb2_1 hsC2 hsA1; omega
            · obtain ⟨k, hk⟩ : ∃ k, k = (p + sA) / 3 := ⟨_, rfl⟩
              have h3k : 3 * k + (p + sA) % 3 = p + sA := by rw [hk]; exact Nat.div_add_mod _ 3
              have hmod : (p + sA) % 3 = 1 ∨ (p + sA) % 3 = 2 := by clear * - h_m; omega
              rw [← hk]
              rcases hmod with hm | hm <;> (rw [hm] at h3k ⊢; clear * - h1 h3k hq5 hqp hp7 hcard hB_sum hC_sum hd_eq hm2 hb2_1 hsC2 hsA1; omega)
          · have hhi : t_hi0 = 3 * (p - 3) + 2 := by rw [hhi0]; clear * - h1; omega
            rw [ht_hi, hhi, if_neg (by omega)]; unfold minSum123; clear * - hp7; omega

/-- Helper: jump contradiction/characterization for `h4_sub3_W3_no2_V1eq4_Wge5_run`. -/
private lemma h4_sub3_W3_no2_V1eq4_Wge5_jump
    {d p q sA W₁ sC m b2 f₁ k : ℕ}
    (hd_eq : p + q + 3 + sA = d)
    (hcard : m + 0 + b2 + sC + 4 = p + q) (hC_sum : 7 + 2 * b2 + 3 * 0 + sC = d)
    (hW15 : 5 ≤ W₁) (hm2 : 2 ≤ m) (hb2_1 : 1 ≤ b2) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA)
    (hf5 : 5 ≤ f₁) (hk_pos : 1 ≤ k)
    (hkc_p : f₁ - 3 - k + 1 ≤ (sC - 1) + (b2 - 1))
    (hf_le : f₁ ≤ 3 * (k - 1) + W₁ - 1)
    (h3k_le : 3 * k + 3 ≤ f₁ + sA) (hk_B : k ≤ m - 1 ∧ k ≤ f₁ - 3)
    (hk3 : min (f₁ + sA) (3 * (k - 1) + W₁ - 1) < 2 + 1 + minSum123 (sC - 1) (b2 - 1) 0 (f₁ - 3 - k + 1))
    (hk4 : 2 + 1 + maxSum123 (sC - 1) (b2 - 1) 0 (f₁ - 3 - k) < max f₁ (3 * k + 3)) :
    (W₁ = 6 ∧ sC = 2 ∧ f₁ % 5 = 0) ∨
    (W₁ = 5 ∧ sC = 2 ∧ (f₁ % 5 = 0 ∨ f₁ % 5 = 2)) ∨
    (W₁ = 5 ∧ sC = 3 ∧ f₁ % 5 = 0) := by
  have hmin_eq : minSum123 (sC - 1) (b2 - 1) 0 (f₁ - 3 - k + 1) =
      2 * (f₁ - 3 - k + 1) - min (f₁ - 3 - k + 1) (sC - 1) := by
    unfold minSum123; clear * - hkc_p; omega
  have hmax_eq : maxSum123 (sC - 1) (b2 - 1) 0 (f₁ - 3 - k) =
      (f₁ - 3 - k) + min (f₁ - 3 - k) (b2 - 1) := by
    unfold maxSum123; omega
  rw [hmin_eq] at hk3; rw [hmax_eq] at hk4
  have hr_gt_n1 : sC - 1 < f₁ - 3 - k + 1 := by clear * - hk3 hk_pos hf_le hf5 hsA1; omega
  have hsA_eq : sA = b2 - m := by clear * - hcard hC_sum hd_eq; omega
  have hr_le_n2 : f₁ - 3 - k ≤ b2 - 1 := by
    clear * - hk4 hk_pos h3k_le hk_B hsA_eq hsA1 hb2_1 hm2; omega
  rw [Nat.min_eq_right (Nat.le_of_lt hr_gt_n1)] at hk3
  rw [Nat.min_eq_left hr_le_n2] at hk4
  have h2f_hi : 2 * f₁ ≤ 5 * k + 5 := by clear * - hk4 hk_pos hk_B hf5; omega
  have h2f_lo : 5 * k + W₁ + sC ≤ 2 * f₁ + 3 := by clear * - hk3 h2f_hi hk_pos hk_B hr_gt_n1 h3k_le hW15 hsC2; omega
  have hWs : (W₁ = 6 ∧ sC = 2) ∨ (W₁ = 5 ∧ sC = 2) ∨ (W₁ = 5 ∧ sC = 3) := by
    clear * - h2f_hi h2f_lo hW15 hsC2; omega
  rcases hWs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; exact ⟨rfl, rfl, by clear * - h2f_hi h2f_lo; omega⟩
  · right; left; exact ⟨rfl, rfl, by
      have h2e : 2 * f₁ = 5 * k + 4 ∨ 2 * f₁ = 5 * k + 5 := by clear * - h2f_hi h2f_lo; omega
      rcases h2e with h | h
      · exact Or.inr (by clear * - h; omega)
      · exact Or.inl (by clear * - h; omega)⟩
  · right; right; exact ⟨rfl, rfl, by clear * - h2f_hi h2f_lo; omega⟩

/-- Helper: start-endpoint failure for `h4_sub3_W3_no2_V1eq4_Wge5_run`. -/
private lemma h4_sub3_W3_no2_V1eq4_Wge5_hst
    {d p q sA W₁ sC m b2 f₁ f₂ kb_lo : ℕ}
    (hq5 : 5 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (hcard : m + 0 + b2 + sC + 4 = p + q)
    (hB_sum : W₁ + 3 * m + 3 = d) (hC_sum : 7 + 2 * b2 + 3 * 0 + sC = d)
    (hW15 : 5 ≤ W₁) (hm2 : 2 ≤ m) (hb2_1 : 1 ≤ b2) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA)
    (hfp : (f₁ = q ∧ f₂ = p) ∨ (f₁ = p ∧ f₂ = q))
    (hlo_def : kb_lo = max (f₁ - 3 - ((sC - 1) + (b2 - 1))) ((f₁ + 3 - W₁) / 3))
    (hst : ¬ (max f₁ (3 * kb_lo + 3) ≤ 3 + maxSum123 (sC - 1) (b2 - 1) 0 (f₁ - 3 - kb_lo))) :
    f₁ = 5 ∧ W₁ = 5 := by
  unfold maxSum123 at hst; simp only [Nat.min_zero, add_zero] at hst
  obtain ⟨kl', hkl'⟩ : ∃ x, x = (f₁ + 3 - W₁) / 3 := ⟨_, rfl⟩
  have h3kl : f₁ + 1 - W₁ ≤ 3 * kl' ∧ 3 * kl' ≤ f₁ + 3 - W₁ := by rw [hkl']; omega
  by_cases hlo_c : kb_lo = kl'
  · rw [hlo_c] at hst
    rcases min_choice (f₁ - 3 - kl') (b2 - 1) with hm | hm <;> rw [hm] at hst <;>
      (rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        clear * - hst h3kl hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hm2 hb2_1 hsC2 hsA1 <;> omega)
  · have hlo_k : kb_lo = f₁ - 3 - ((sC - 1) + (b2 - 1)) ∧ kl' ≤ f₁ - 3 - ((sC - 1) + (b2 - 1)) := by
      rw [← hkl'] at hlo_def; clear * - hlo_def hlo_c; omega
    rw [hlo_k.1] at hst
    rcases min_choice (f₁ - 3 - (f₁ - 3 - (sC - 1 + (b2 - 1)))) (b2 - 1) with hm | hm <;> rw [hm] at hst <;>
      (rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        clear * - hst hlo_k h3kl hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hm2 hb2_1 hsC2 hsA1 <;> omega)

/-- Helper: end-endpoint failure for `h4_sub3_W3_no2_V1eq4_Wge5_run`. -/
private lemma h4_sub3_W3_no2_V1eq4_Wge5_hend
    {d p q sA W₁ sC m b2 f₁ f₂ kb_hi : ℕ}
    (hq5 : 5 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (hcard : m + 0 + b2 + sC + 4 = p + q)
    (hB_sum : W₁ + 3 * m + 3 = d) (hC_sum : 7 + 2 * b2 + 3 * 0 + sC = d)
    (hW15 : 5 ≤ W₁) (hm2 : 2 ≤ m) (hb2_1 : 1 ≤ b2) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA)
    (hfp : (f₁ = q ∧ f₂ = p) ∨ (f₁ = p ∧ f₂ = q))
    (hhi_def : kb_hi = min (min (m - 1) (f₁ - 3)) ((f₁ + sA - 3) / 3))
    (hend : ¬ (3 + minSum123 (sC - 1) (b2 - 1) 0 (f₁ - 3 - kb_hi) ≤ min (f₁ + sA) (3 * kb_hi + W₁ - 1))) :
    W₁ = 5 ∧ f₂ = 6 := by
  have hf5 : 5 ≤ f₁ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq5 hp7 <;> omega
  unfold minSum123 at hend
  by_cases hK : kb_hi = f₁ - 3
  · rw [hK, Nat.sub_self] at hend; clear * - hend hf5 hW15; omega
  · by_cases hm1 : kb_hi = m - 1
    · rw [hm1] at hend
      by_cases h1 : f₁ - 3 - (m - 1) ≤ sC - 1
      · rw [Nat.min_eq_left (le_trans h1 (Nat.le_add_right _ _)), Nat.min_eq_left h1] at hend
        rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          clear * - hend hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hm2 hb2_1 hsC2 hsA1 <;> omega
      · rw [Nat.min_eq_right (Nat.le_of_not_le h1)] at hend
        by_cases h2 : f₁ - 3 - (m - 1) ≤ sC - 1 + (b2 - 1)
        · rw [Nat.min_eq_left h2] at hend
          rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            clear * - hend hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hm2 hb2_1 hsC2 hsA1 <;> omega
        · rw [Nat.min_eq_right (Nat.le_of_not_le h2)] at hend
          rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            clear * - hend hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hm2 hb2_1 hsC2 hsA1 <;> omega
    · obtain ⟨kb', hkb'⟩ : ∃ x, x = (f₁ + sA - 3) / 3 := ⟨_, rfl⟩
      have h3kb : f₁ + sA - 5 ≤ 3 * kb' ∧ 3 * kb' ≤ f₁ + sA - 3 := by rw [hkb']; clear * - hf5; omega
      have hdiv : kb_hi = kb' := by rw [← hkb'] at hhi_def; clear * - hhi_def hK hm1; omega
      rw [hdiv] at hend
      by_cases h1 : f₁ - 3 - kb' ≤ sC - 1
      · rw [Nat.min_eq_left (le_trans h1 (Nat.le_add_right _ _)), Nat.min_eq_left h1] at hend
        clear * - hend h3kb hf5 hW15 hsA1; omega
      · rw [Nat.min_eq_right (Nat.le_of_not_le h1)] at hend
        by_cases h2 : f₁ - 3 - kb' ≤ sC - 1 + (b2 - 1)
        · rw [Nat.min_eq_left h2] at hend
          rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            clear * - hend h3kb hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hm2 hb2_1 hsC2 hsA1 <;> omega
        · rw [Nat.min_eq_right (Nat.le_of_not_le h2)] at hend
          rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            clear * - hend h3kb hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hm2 hb2_1 hsC2 hsA1 <;> omega

/-- Helper: single-face `kb`-scan for `h4_sub3_W3_no2_V1eq4_Wge5`. -/
private lemma h4_sub3_W3_no2_V1eq4_Wge5_run
    {d p q sA W₁ sC m b2 f₁ f₂ : ℕ}
    (hq5 : 5 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (hcard : m + 0 + b2 + sC + 4 = p + q)
    (hB_sum : W₁ + 3 * m + 3 = d) (hC_sum : 7 + 2 * b2 + 3 * 0 + sC = d)
    (hW15 : 5 ≤ W₁) (hm2 : 2 ≤ m) (hb2_1 : 1 ≤ b2) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA)
    (hfp : (f₁ = q ∧ f₂ = p) ∨ (f₁ = p ∧ f₂ = q)) :
    (∃ kb, kb ≤ m - 1 ∧ kb ≤ f₁ - 3 ∧ f₁ - 3 - kb ≤ (sC - 1) + (b2 - 1) ∧
      max (max f₁ (3 * kb + 3)) (3 + minSum123 (sC - 1) (b2 - 1) 0 (f₁ - 3 - kb)) ≤
      min (min (f₁ + sA) (3 * kb + W₁ - 1)) (3 + maxSum123 (sC - 1) (b2 - 1) 0 (f₁ - 3 - kb))) ∨
    (W₁ = 5 ∧ f₂ = 6) ∨
    (f₁ = 5 ∧ W₁ = 5) ∨
    (W₁ = 6 ∧ sC = 2 ∧ f₁ % 5 = 0) ∨
    (W₁ = 5 ∧ sC = 2 ∧ (f₁ % 5 = 0 ∨ f₁ % 5 = 2)) ∨
    (W₁ = 5 ∧ sC = 3 ∧ f₁ % 5 = 0) := by
  have hf5 : 5 ≤ f₁ ∧ 5 ≤ f₂ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq5 hp7 <;> omega
  set K := f₁ - 3
  set n1 := sC - 1
  set n2 := b2 - 1
  set kb_lo := max (K - (n1 + n2)) ((f₁ + 3 - W₁) / 3)
  set kb_hi := min (min (m - 1) K) ((f₁ + sA - 3) / 3)
  have hle : kb_lo ≤ kb_hi := by
    dsimp only [kb_lo, kb_hi, K, n1, n2]
    refine le_min (le_min ?_ ?_) ?_
    · rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hm2 hb2_1 hsC2 hsA1 <;> omega
    · clear * - hf5 hW15; omega
    · rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW15 hm2 hb2_1 hsC2 hsA1 <;> omega
  have hLU : ∀ k, kb_lo ≤ k → k ≤ kb_hi → max f₁ (3 * k + 3) ≤ min (f₁ + sA) (3 * k + W₁ - 1) := fun k h1 h2 => by
    dsimp only [kb_lo, kb_hi] at h1 h2; clear * - h1 h2 hW15 hf5 hsA1; omega
  by_cases hend : 3 + minSum123 n1 n2 0 (K - kb_hi) ≤ min (f₁ + sA) (3 * kb_hi + W₁ - 1)
  · by_cases hst : max f₁ (3 * kb_lo + 3) ≤ 3 + maxSum123 n1 n2 0 (K - kb_lo)
    · rcases h4_sub3_tri3_kb_find (f₁ := f₁) (sA := sA) (W₁ := W₁) (V₃ := 2) (v₁₂ := 1)
        (remB := m - 1) (n1 := n1) (n2 := n2) (n3 := 0) (kb_lo := kb_lo) (kb_hi := kb_hi)
        hle (le_trans (min_le_left _ _) (min_le_left _ _)) (le_trans (min_le_left _ _) (min_le_right _ _))
        (by clear * -; dsimp only [kb_lo, K]; omega)
        (by have hw1 : 1 + 3 * kb_lo + max 1 (3 - 1) = 3 * kb_lo + 3 := by clear * -; omega
            simpa only [hw1, show 2 + 1 = 3 by decide] using hst)
        (by have hw2 : 1 + 3 * kb_hi + min (W₁ - 1) (W₁ + (2 - 1) - 3) = 3 * kb_hi + W₁ - 1 := by clear * - hW15; omega
            simpa only [hw2, show 2 + 1 = 3 by decide] using hend)
        (fun k h1 h2 => by
          have hw1 : 1 + 3 * k + max 1 (3 - 1) = 3 * k + 3 := by clear * -; omega
          have hw2 : 1 + 3 * k + min (W₁ - 1) (W₁ + (2 - 1) - 3) = 3 * k + W₁ - 1 := by clear * - hW15; omega
          simpa only [hw1, hw2] using hLU k h1 h2) with
        ⟨kb, h1, h2, h3⟩ | ⟨k, hk1, hk2, hk3, hk4⟩
      · left; refine ⟨kb, le_trans h2 (le_trans (min_le_left _ _) (min_le_left _ _)),
          le_trans h2 (le_trans (min_le_left _ _) (min_le_right _ _)),
          by clear * - h1; dsimp only [kb_lo, K] at h1; omega, ?_⟩
        have hw1 : 1 + 3 * kb + max 1 (3 - 1) = 3 * kb + 3 := by clear * -; omega
        have hw2 : 1 + 3 * kb + min (W₁ - 1) (W₁ + (2 - 1) - 3) = 3 * kb + W₁ - 1 := by clear * - hW15; omega
        simpa only [hw1, hw2, show 2 + 1 = 3 by decide] using h3
      · right; right; right
        have hw1 : 1 + 3 * k + max 1 (3 - 1) = 3 * k + 3 := by clear * -; omega
        have hw2 : 1 + 3 * (k - 1) + min (W₁ - 1) (W₁ + (2 - 1) - 3) = 3 * (k - 1) + W₁ - 1 := by clear * - hW15; omega
        rw [hw1] at hk4; rw [hw2] at hk3
        exact h4_sub3_W3_no2_V1eq4_Wge5_jump hd_eq hcard hC_sum hW15 hm2 hb2_1 hsC2 hsA1 hf5.1
          (by clear * - hk1; omega)
          (by dsimp only [kb_lo, K, n1, n2] at hk1; clear * - hk1 hsC2; omega)
          (by dsimp only [kb_lo] at hk1; clear * - hk1 hW15; omega)
          (by dsimp only [kb_hi] at hk2; clear * - hk2 hf5; omega)
          (by dsimp only [kb_hi, K] at hk2; clear * - hk2; omega) hk3 hk4
    · right; right; left
      exact h4_sub3_W3_no2_V1eq4_Wge5_hst hq5 hqp hp7 hd_eq hcard hB_sum hC_sum hW15 hm2 hb2_1 hsC2 hsA1 hfp rfl hst
  · right; left
    exact h4_sub3_W3_no2_V1eq4_Wge5_hend hq5 hqp hp7 hd_eq hcard hB_sum hC_sum hW15 hm2 hb2_1 hsC2 hsA1 hfp rfl hend

/-- Helper: `h4_sub3_W3_no2_V1eq4` when `5 ≤ W₁ ∧ a3 = 0`. -/
private lemma h4_sub3_W3_no2_V1eq4_Wge5
    {d p q sA W₁ sC m b2 : ℕ} {a b c : Multiset ℕ}
    (hq5 : 5 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ Multiset.replicate m 3)
    (hc_eq : c = 4 ::ₘ 3 ::ₘ (Multiset.replicate b2 2 + Multiset.replicate 0 3 + Multiset.replicate sC 1))
    (hcard : m + 0 + b2 + sC + 4 = p + q)
    (hB_sum : W₁ + 3 * m + 3 = d) (hC_sum : 7 + 2 * b2 + 3 * 0 + sC = d)
    (hW15 : 5 ≤ W₁) (hm2 : 2 ≤ m) (hb2_1 : 1 ≤ b2) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have htry_kb : ∀ (f₁ f₂ : ℕ), ((f₁ = q ∧ f₂ = p) ∨ (f₁ = p ∧ f₂ = q)) →
      (∃ kb, kb ≤ m - 1 ∧ kb ≤ f₁ - 3 ∧ f₁ - 3 - kb ≤ (sC - 1) + (b2 - 1) ∧
        max (max f₁ (3 * kb + 3)) (3 + minSum123 (sC - 1) (b2 - 1) 0 (f₁ - 3 - kb)) ≤
        min (min (f₁ + sA) (3 * kb + W₁ - 1)) (3 + maxSum123 (sC - 1) (b2 - 1) 0 (f₁ - 3 - kb))) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    rintro f₁ f₂ hfp ⟨kb, h1, h2, h3, h4⟩
    exact h4_sub3_tri3_kb_apply (d := d) (f₁ := f₁) (f₂ := f₂) (sA := sA) (V₁ := 4) (V₃ := 2) (v₁₂ := 1) (kb := kb)
      (by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq5 hp7 <;> omega)
      (by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq5 hp7 <;> omega)
      (by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hd_eq <;> omega)
      (by rw [ha_eq]; rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons]; ac_rfl
          · rfl)
      hb_eq hc_eq (by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hcard <;> omega) hB_sum hC_sum
      (by clear * - hW15; omega) (Or.inr rfl) (Or.inl ⟨rfl, hb2_1⟩) le_rfl (by decide) hm2 hsC2
      h1 h2 (by simpa using h3) (Or.inr (by simp))
      (by have hw1 : 1 + 3 * kb + max 1 (3 - 1) = 3 * kb + 3 := by clear * -; omega
          have hw2 : 1 + 3 * kb + min (W₁ - 1) (W₁ + (2 - 1) - 3) = 3 * kb + W₁ - 1 := by clear * - hW15; omega
          simpa only [hw1, hw2, show 4 - 3 = 1 by decide, ite_true, if_neg (by decide : 2 ≠ 3), Nat.sub_zero,
            show 2 + 1 = 3 by decide] using h4)
  rcases h4_sub3_W3_no2_V1eq4_Wge5_run hq5 hqp hp7 hd_eq hcard hB_sum hC_sum hW15 hm2 hb2_1 hsC2 hsA1
      (Or.inl ⟨rfl, rfl⟩) with h | hq_bad
  · exact htry_kb q p (Or.inl ⟨rfl, rfl⟩) h
  · rcases h4_sub3_W3_no2_V1eq4_Wge5_run hq5 hqp hp7 hd_eq hcard hB_sum hC_sum hW15 hm2 hb2_1 hsC2 hsA1
        (Or.inr ⟨rfl, rfl⟩) with h | hp_bad
    · exact htry_kb p q (Or.inr ⟨rfl, rfl⟩) h
    · exfalso
      have hW56 : W₁ = 5 ∨ W₁ = 6 := by
        rcases hp_bad with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
          [exact Or.inl h; exact Or.inl h; exact Or.inr h; exact Or.inl h; exact Or.inl h]
      rcases hW56 with rfl | rfl
      · have hqm : q % 5 = 0 ∨ (sC = 2 ∧ q % 5 = 2) := by
          rcases hq_bad with ⟨_, hp6⟩ | ⟨rfl, _⟩ | ⟨h, _⟩ | ⟨_, hs, hm⟩ | ⟨_, _, hm⟩
          · clear * - hp6 hp7; omega
          · exact Or.inl rfl
          · omega
          · rcases hm with h | h; exact Or.inl h; exact Or.inr ⟨hs, h⟩
          · exact Or.inl hm
        have hpm : (sC = 2 ∧ (p % 5 = 0 ∨ p % 5 = 2)) ∨ (sC = 3 ∧ p % 5 = 0) := by
          rcases hp_bad with ⟨_, hq6⟩ | ⟨hp5, _⟩ | ⟨h, _⟩ | ⟨_, hs, hm⟩ | ⟨_, hs, hm⟩
          · clear * - hqm hq6; omega
          · clear * - hp5 hp7; omega
          · omega
          · exact Or.inl ⟨hs, hm⟩
          · exact Or.inr ⟨hs, hm⟩
        clear * - hqm hpm hcard hB_sum hC_sum hd_eq; omega
      · have hqm : sC = 2 ∧ q % 5 = 0 := by
          rcases hq_bad with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, hs, hm⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · omega
          · omega
          · exact ⟨hs, hm⟩
          · omega
          · omega
        have hpm : p % 5 = 0 := by
          rcases hp_bad with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, hm⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · omega
          · omega
          · exact hm
          · omega
          · omega
        clear * - hqm hpm hcard hB_sum hC_sum hd_eq; omega

/-- `Sub 3.3`, Branch 4: `W₂ = 3, V₂ = 3, 5 ≤ q, V₁ = 4, (W₁ = 4 ∨ a3 = 0), 1 ≤ b2`. -/
private lemma h4_sub3_W3_no2_V1eq4
    {d p q sA W₁ sC m a3 b2 : ℕ} {a b c : Multiset ℕ}
    (hq5 : 5 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ Multiset.replicate m 3)
    (hc_eq : c = 4 ::ₘ 3 ::ₘ (Multiset.replicate b2 2 + Multiset.replicate a3 3 + Multiset.replicate sC 1))
    (hcard : m + a3 + b2 + sC + 4 = p + q)
    (hB_sum : W₁ + 3 * m + 3 = d) (hC_sum : 7 + 2 * b2 + 3 * a3 + sC = d)
    (hW14 : 4 ≤ W₁) (hW4_or_a0 : W₁ = 4 ∨ a3 = 0)
    (hm2 : 2 ≤ m) (hb2_1 : 1 ≤ b2) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hW4 : W₁ = 4
  · subst hW4
    exact h4_sub3_W3_no2_V1eq4_W4 hq5 hqp hp7 hd_eq ha_eq hb_eq hc_eq hcard hB_sum hC_sum hm2 hb2_1 hsC2 hsA1
  · have hW15 : 5 ≤ W₁ := by clear * - hW14 hW4; omega
    have ha3_0 : a3 = 0 := by rcases hW4_or_a0 with h | h; exact absurd h hW4; exact h
    subst ha3_0
    exact h4_sub3_W3_no2_V1eq4_Wge5 hq5 hqp hp7 hd_eq ha_eq hb_eq hc_eq hcard hB_sum hC_sum hW15 hm2 hb2_1 hsC2 hsA1

/-- Helper: `h4_sub3_W3_no2_V1eq3` when `1 ≤ a3 ∧ (b2 = 1 ∨ W₁ = 4)` (hub `V₃ = 3`). -/
private lemma h4_sub3_W3_no2_V1eq3_V3eq3
    {d p q sA W₁ sC m a3 b2 : ℕ} {a b c : Multiset ℕ}
    (hq5 : 5 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ Multiset.replicate m 3)
    (hc_eq : c = 3 ::ₘ 3 ::ₘ (Multiset.replicate b2 2 + Multiset.replicate a3 3 + Multiset.replicate sC 1))
    (hcard : m + a3 + b2 + sC + 4 = p + q)
    (hB_sum : W₁ + 3 * m + 3 = d) (hC_sum : 6 + 2 * b2 + 3 * a3 + sC = d)
    (hW14 : 4 ≤ W₁) (hm2 : 2 ≤ m) (ha3_1 : 1 ≤ a3) (hb2_1 : 1 ≤ b2) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set K := q - 3
  set n3 := a3 - 1
  set kb_lo := max (K - (sC + b2 + n3)) ((q + 2 - W₁) / 3)
  set kb_hi := min (min (m - 1) K) ((q + sA - 3) / 3)
  have hle : kb_lo ≤ kb_hi := by
    dsimp only [kb_lo, kb_hi, K, n3]
    refine max_le (le_min (le_min ?_ ?_) ?_) (le_min (le_min ?_ ?_) ?_)
    · clear * - hcard hq5 hp7 hm2 ha3_1; omega
    · exact Nat.sub_le _ _
    · clear * - hcard hB_sum hd_eq hq5 hp7 hW14 hm2 ha3_1 hsA1; omega
    · clear * - hB_sum hd_eq hq5 hp7 hW14 hm2 hsA1; omega
    · clear * - hq5 hW14; omega
    · clear * - hq5 hW14 hsA1; omega
  have hLU : ∀ k, kb_lo ≤ k → k ≤ kb_hi →
      max q (1 + 3 * k + max 1 (3 - 1)) ≤ min (q + sA) (1 + 3 * k + min (W₁ - 1) (W₁ + (3 - 1) - 3)) := fun k h1 h2 => by
    dsimp only [kb_lo, kb_hi] at h1 h2; clear * - h1 h2 hW14 hq5 hsA1; omega
  have hend : 2 + 1 + minSum123 sC b2 n3 (K - kb_hi) ≤
      min (q + sA) (1 + 3 * kb_hi + min (W₁ - 1) (W₁ + (3 - 1) - 3)) := by
    unfold minSum123
    by_cases hK : kb_hi = K
    · rw [hK, Nat.sub_self]; clear * - hq5 hW14; omega
    · by_cases hm1 : kb_hi = m - 1
      · rw [hm1]; dsimp only [K, n3]
        clear * - hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW14 hm2 ha3_1 hb2_1 hsC2 hsA1; omega
      · have hdiv : kb_hi = (q + sA - 3) / 3 := by dsimp only [kb_hi] at hK hm1 ⊢; clear * - hK hm1; omega
        rw [hdiv]; dsimp only [K, n3]
        clear * - hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW14 hm2 ha3_1 hb2_1 hsC2 hsA1; omega
  have hhex : ∃ v₁₂, (v₁₂ = 1 ∨ v₁₂ = 2) ∧ ∃ kb, kb ≤ m - 1 ∧ kb ≤ K ∧ K - kb ≤ sC + b2 + n3 ∧
      max (max q (1 + 3 * kb + max 1 (3 - v₁₂))) (2 + v₁₂ + minSum123 sC b2 n3 (K - kb)) ≤
      min (min (q + sA) (1 + 3 * kb + min (W₁ - 1) (W₁ + (3 - v₁₂) - 3)))
        (2 + v₁₂ + maxSum123 sC b2 n3 (K - kb)) := by
    by_cases hst : max q (1 + 3 * kb_lo + max 1 (3 - 1)) ≤ 2 + 1 + maxSum123 sC b2 n3 (K - kb_lo)
    · rcases h4_sub3_tri3_kb_find (f₁ := q) (sA := sA) (W₁ := W₁) (V₃ := 3) (v₁₂ := 1)
        (remB := m - 1) (n1 := sC) (n2 := b2) (n3 := n3) (kb_lo := kb_lo) (kb_hi := kb_hi)
        hle (le_trans (min_le_left _ _) (min_le_left _ _)) (le_trans (min_le_left _ _) (min_le_right _ _))
        (by clear * -; dsimp only [kb_lo]; omega) hst hend hLU with
        ⟨kb, h1, h2, h3⟩ | ⟨k, hk1, hk2, hk3, hk4⟩
      · exact ⟨1, Or.inl rfl, kb, le_trans h2 (le_trans (min_le_left _ _) (min_le_left _ _)),
          le_trans h2 (le_trans (min_le_left _ _) (min_le_right _ _)),
          by clear * - h1; dsimp only [kb_lo] at h1; omega, h3⟩
      · refine ⟨2, Or.inr rfl, k, le_trans hk2 (le_trans (min_le_left _ _) (min_le_left _ _)),
          le_trans hk2 (le_trans (min_le_left _ _) (min_le_right _ _)),
          by clear * - hk1; dsimp only [kb_lo] at hk1; omega, ?_⟩
        have hk_pos : 1 ≤ k := by clear * - hk1; omega
        have hkc_p : K - k + 1 ≤ sC + b2 + n3 := by dsimp only [kb_lo] at hk1; clear * - hk1 hsC2; omega
        have hf_le : q ≤ 1 + 3 * (k - 1) + min (W₁ - 1) (W₁ + (3 - 1) - 3) := by
          dsimp only [kb_lo] at hk1; clear * - hk1 hW14; omega
        have h3k_le : 1 + 3 * k + 2 ≤ q + sA := by dsimp only [kb_hi] at hk2; clear * - hk2 hq5; omega
        have hstep_m : minSum123 sC b2 n3 (K - k + 1) ≤ 1 + maxSum123 sC b2 n3 (K - k) := by
          unfold minSum123 maxSum123; clear * - hsC2 hkc_p; omega
        have hmm : minSum123 sC b2 n3 (K - k) ≤ maxSum123 sC b2 n3 (K - k) := by
          unfold minSum123 maxSum123; clear * - hkc_p; omega
        have hw1_1 : 1 + 3 * k + max 1 (3 - 1) = 3 * k + 3 := by clear * -; omega
        have hw1_2 : 1 + 3 * k + max 1 (3 - 2) = 3 * k + 2 := by clear * -; omega
        have hw2_1 : 1 + 3 * (k - 1) + min (W₁ - 1) (W₁ + (3 - 1) - 3) = 3 * (k - 1) + W₁ := by clear * - hW14; omega
        have hw2_2 : 1 + 3 * k + min (W₁ - 1) (W₁ + (3 - 2) - 3) = 3 * k + W₁ - 1 := by clear * - hW14; omega
        dsimp only [K] at hstep_m hmm ⊢
        rw [hw1_1] at hk4; rw [hw2_1] at hk3 hf_le; rw [hw1_2, hw2_2]
        have hmid_lt : min (q + sA) (3 * (k - 1) + W₁) < 4 + maxSum123 sC b2 n3 (q - 3 - k) := by
          clear * - hk3 hstep_m; omega
        have hmax_lt : 4 + minSum123 sC b2 n3 (q - 3 - k) ≤ max q (3 * k + 3) := by
          clear * - hk4 hmm; omega
        refine max_le (max_le ?_ ?_) ?_
        · refine le_min (le_min (Nat.le_add_right _ _) (by clear * - hk_pos hf_le; omega)) ?_
          have hq_m : q ≤ min (q + sA) (3 * (k - 1) + W₁) := le_min (Nat.le_add_right _ _) hf_le
          clear * - hq_m hmid_lt; omega
        · refine le_min (le_min (by clear * - h3k_le; omega) (by clear * - hW14; omega)) ?_
          have hk_m : 3 * k + 1 ≤ min (q + sA) (3 * (k - 1) + W₁) :=
            le_min (by clear * - h3k_le; omega) (by clear * - hk_pos hW14; omega)
          clear * - hk_m hmid_lt; omega
        · refine le_min (le_min ?_ ?_) (by clear * - hmm; omega)
          · exact le_trans hmax_lt (max_le (Nat.le_add_right _ _) (by clear * - h3k_le; omega))
          · exact le_trans hmax_lt (max_le (by clear * - hk_pos hf_le; omega) (by clear * - hW14; omega))
    · have hf5e : q = 5 ∧ W₁ = 4 := by
        unfold maxSum123 at hst
        obtain ⟨kl', hkl'⟩ : ∃ x, x = (q + 2 - W₁) / 3 := ⟨_, rfl⟩
        have h3kl : q - W₁ ≤ 3 * kl' ∧ 3 * kl' ≤ q + 2 - W₁ := by rw [hkl']; clear * -; omega
        by_cases hlo_c : kb_lo = kl'
        · rw [hlo_c] at hst; dsimp only [K, n3] at hst
          have hle_m : kl' ≤ m - 1 := by rw [hlo_c] at hle; exact le_trans hle (le_trans (min_le_left _ _) (min_le_left _ _))
          clear * - hst h3kl hle_m hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW14 hm2 ha3_1 hb2_1 hsC2 hsA1; omega
        · have hlo_k : kb_lo = K - (sC + b2 + n3) ∧ kl' ≤ K - (sC + b2 + n3) := by
            dsimp only [kb_lo] at hlo_c ⊢; rw [← hkl'] at hlo_c ⊢; clear * - hlo_c; omega
          rw [hlo_k.1] at hst; dsimp only [K, n3] at hst hlo_k
          clear * - hst hlo_k h3kl hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW14 hm2 ha3_1 hb2_1 hsC2 hsA1; omega
      refine ⟨2, Or.inr rfl, 1, by clear * - hm2; omega, by clear * - hf5e; dsimp only [K]; omega,
        by clear * - hf5e hsC2 hb2_1; dsimp only [K]; omega, ?_⟩
      unfold minSum123 maxSum123; dsimp only [K]; clear * - hf5e hsC2 hb2_1 hsA1; omega
  rcases hhex with ⟨v₁₂, hv, kb, h1, h2, h3, h4⟩
  exact h4_sub3_tri3_kb_apply (d := d) (f₁ := q) (f₂ := p) (sA := sA) (V₁ := 3) (V₃ := 3) (v₁₂ := v₁₂) (kb := kb)
    (by clear * - hq5; omega) (by clear * - hp7; omega) (by clear * - hd_eq; omega)
    (by rw [ha_eq]; exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons]; ac_rfl)
    hb_eq hc_eq (by clear * - hcard; omega) hB_sum hC_sum
    hW14 (Or.inl rfl) (Or.inr ⟨rfl, ha3_1⟩) (by clear * - hv; omega) (by clear * - hv; omega) hm2 hsC2
    h1 h2 h3 (Or.inl (by simpa using hb2_1)) h4

/-- Helper: jump contradiction/characterization for `h4_sub3_W3_no2_V1eq3_V3eq2_run`. -/
private lemma h4_sub3_W3_no2_V1eq3_V3eq2_jump
    {d p q sA W₁ sC m a3 b2 f₁ f₂ k : ℕ}
    (hd_eq : p + q + 3 + sA = d)
    (hcard : m + a3 + b2 + sC + 4 = p + q)
    (hB_sum : W₁ + 3 * m + 3 = d) (hC_sum : 6 + 2 * b2 + 3 * a3 + sC = d)
    (hW14 : 4 ≤ W₁) (hm2 : 2 ≤ m) (hb2_1 : 1 ≤ b2) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA)
    (ha0_or : a3 = 0 ∨ (1 ≤ a3 ∧ 2 ≤ b2 ∧ 5 ≤ W₁))
    (hf5 : 5 ≤ f₁ ∧ 5 ≤ f₂) (hfd : f₁ + f₂ + 3 + sA = d)
    (hk_pos : 1 ≤ k) (hkc_p : f₁ - 3 - k + 1 ≤ sC + (b2 - 1) + a3)
    (hf_le : f₁ ≤ 3 * (k - 1) + W₁ - 1) (h3k_le : 3 * k + 3 ≤ f₁ + sA) (hk_B : k ≤ m - 1 ∧ k ≤ f₁ - 3)
    (hk3 : min (f₁ + sA) (3 * (k - 1) + W₁ - 1) < 2 + 1 + minSum123 sC (b2 - 1) a3 (f₁ - 3 - k + 1))
    (hk4 : 2 + 1 + maxSum123 sC (b2 - 1) a3 (f₁ - 3 - k) < max f₁ (3 * k + 3)) :
    (W₁ = 5 ∧ a3 = 0 ∧ sC = 2 ∧ f₁ % 5 = 0) ∨
    (W₁ = 4 ∧ a3 = 0 ∧ sC = 2 ∧ (f₁ % 5 = 0 ∨ f₁ % 5 = 2)) ∨
    (W₁ = 4 ∧ a3 = 0 ∧ sC = 3 ∧ f₁ % 5 = 0) := by
  rcases ha0_or with rfl | ⟨ha1, hb22, hW5⟩
  · have hmin_eq : minSum123 sC (b2 - 1) 0 (f₁ - 3 - k + 1) =
        2 * (f₁ - 3 - k + 1) - min (f₁ - 3 - k + 1) sC := by
      unfold minSum123; clear * - hkc_p; omega
    have hmax_eq : maxSum123 sC (b2 - 1) 0 (f₁ - 3 - k) =
        (f₁ - 3 - k) + min (f₁ - 3 - k) (b2 - 1) := by
      unfold maxSum123; omega
    rw [hmin_eq] at hk3; rw [hmax_eq] at hk4
    have hr_gt_n1 : sC < f₁ - 3 - k + 1 := by clear * - hk3 hk_pos hf_le hf5 hsA1; omega
    have hsA_eq : sA = b2 - m - 1 := by clear * - hcard hC_sum hd_eq; omega
    have hr_le_n2 : f₁ - 3 - k ≤ b2 - 1 := by
      clear * - hk4 hk_pos h3k_le hk_B hsA_eq hsA1 hb2_1 hm2; omega
    rw [Nat.min_eq_right (Nat.le_of_lt hr_gt_n1)] at hk3
    rw [Nat.min_eq_left hr_le_n2] at hk4
    have h2f_hi : 2 * f₁ ≤ 5 * k + 5 := by clear * - hk4 hk_pos hk_B hf5; omega
    have h2f_lo : 5 * k + W₁ + sC ≤ 2 * f₁ + 2 := by clear * - hk3 h2f_hi hk_pos hk_B hr_gt_n1 h3k_le hW14 hsC2; omega
    have hWs : (W₁ = 5 ∧ sC = 2) ∨ (W₁ = 4 ∧ sC = 2) ∨ (W₁ = 4 ∧ sC = 3) := by
      clear * - h2f_hi h2f_lo hW14 hsC2; omega
    rcases hWs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; exact ⟨rfl, rfl, rfl, by clear * - h2f_hi h2f_lo; omega⟩
    · right; left; exact ⟨rfl, rfl, rfl, by
        have h2e : 2 * f₁ = 5 * k + 4 ∨ 2 * f₁ = 5 * k + 5 := by clear * - h2f_hi h2f_lo; omega
        rcases h2e with h | h
        · exact Or.inr (by clear * - h; omega)
        · exact Or.inl (by clear * - h; omega)⟩
    · right; right; exact ⟨rfl, rfl, rfl, by clear * - h2f_hi h2f_lo; omega⟩
  · exfalso
    by_cases hr1 : f₁ - 3 - k + 1 = 1
    · rw [hr1] at hk3; unfold minSum123 at hk3
      clear * - hk3 hf_le hf5 hsC2 hsA1; omega
    · by_cases hr_top : f₁ - 3 - k + 1 = sC + (b2 - 1) + a3
      · have hmax_top : maxSum123 sC (b2 - 1) a3 (f₁ - 3 - k) = sC + 2 * (b2 - 1) + 3 * a3 - 1 := by
          unfold maxSum123; clear * - hr_top hsC2; omega
        rw [hmax_top] at hk4
        have hsum_top : 2 + 1 + (sC + 2 * (b2 - 1) + 3 * a3 - 1) = d - 6 := by
          clear * - hC_sum hb22 hsC2 ha1; omega
        rw [hsum_top] at hk4
        clear * - hk4 hk_pos hk_B hB_sum hfd hW5 hf5 hm2 hsA1; omega
      · obtain ⟨t, ht⟩ : ∃ t, t = f₁ - 3 - k := ⟨_, rfl⟩
        have hstep : minSum123 sC (b2 - 1) a3 (t + 1) + 1 ≤ maxSum123 sC (b2 - 1) a3 t := by
          unfold minSum123 maxSum123
          rw [← ht] at hkc_p hr1 hr_top
          clear * - hkc_p hr1 hr_top hsC2 hb22 ha1; omega
        rw [ht] at hstep
        clear * - hk3 hk4 hstep hk_pos hf_le h3k_le hW5 hf5 hsA1; omega

/-- Helper: start-endpoint failure for `h4_sub3_W3_no2_V1eq3_V3eq2_run`. -/
private lemma h4_sub3_W3_no2_V1eq3_V3eq2_hst
    {d p q sA W₁ sC m a3 b2 f₁ f₂ kb_lo : ℕ}
    (hq5 : 5 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (hcard : m + a3 + b2 + sC + 4 = p + q)
    (hB_sum : W₁ + 3 * m + 3 = d) (hC_sum : 6 + 2 * b2 + 3 * a3 + sC = d)
    (hW14 : 4 ≤ W₁) (hm2 : 2 ≤ m) (hb2_1 : 1 ≤ b2) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA)
    (ha0_or : a3 = 0 ∨ (1 ≤ a3 ∧ 2 ≤ b2 ∧ 5 ≤ W₁))
    (hfp : (f₁ = q ∧ f₂ = p) ∨ (f₁ = p ∧ f₂ = q))
    (hlo_def : kb_lo = max (f₁ - 3 - (sC + (b2 - 1) + a3)) ((f₁ + 3 - W₁) / 3))
    (hle : kb_lo ≤ min (min (m - 1) (f₁ - 3)) ((f₁ + sA - 3) / 3))
    (hst : ¬ (max f₁ (3 * kb_lo + 3) ≤ 3 + maxSum123 sC (b2 - 1) a3 (f₁ - 3 - kb_lo))) :
    (W₁ = 4 ∧ a3 = 0 ∧ (f₁ = 5 ∨ f₁ = 7 ∨ f₁ = 10)) ∨ (W₁ = 5 ∧ a3 = 0 ∧ f₁ = 5) := by
  have hf5 : 5 ≤ f₁ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq5 hp7 <;> omega
  unfold maxSum123 at hst
  obtain ⟨kl', hkl'⟩ : ∃ x, x = (f₁ + 3 - W₁) / 3 := ⟨_, rfl⟩
  have h3kl : f₁ + 1 - W₁ ≤ 3 * kl' ∧ 3 * kl' ≤ f₁ + 3 - W₁ := by rw [hkl']; omega
  by_cases hlo_c : kb_lo = kl'
  · have hle_m : kl' ≤ m - 1 := by
      rw [hlo_c] at hle; exact le_trans hle (le_trans (min_le_left _ _) (min_le_left _ _))
    rw [hlo_c] at hst
    rcases ha0_or with rfl | ⟨ha1, hb22, hW5⟩
    · simp only [Nat.min_zero, add_zero] at hst
      have hle_b : f₁ - 3 - kl' ≤ b2 - 1 := by
        by_contra hgt
        rw [Nat.min_eq_right (Nat.le_of_not_le hgt)] at hst
        clear * - hst hgt h3kl hle_m hcard hC_sum hd_eq hW14 hm2 hb2_1 hsA1 hf5; omega
      rw [Nat.min_eq_left hle_b] at hst
      have hW45 : (W₁ = 4 ∧ f₁ ≤ 10) ∨ (W₁ = 5 ∧ f₁ = 5) := by clear * - hst h3kl hf5 hW14; omega
      rcases hW45 with ⟨rfl, hf10⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨rfl, rfl, by clear * - hst h3kl hf5 hf10; omega⟩
      · right; exact ⟨rfl, rfl, rfl⟩
    · exfalso
      by_cases h1 : f₁ - 3 - kl' ≤ b2 - 1 + a3
      · rw [Nat.min_eq_left h1] at hst
        have ha_m : 1 ≤ min (f₁ - 3 - kl') a3 := le_min (by clear * - h3kl hf5 hW5; omega) ha1
        clear * - hst ha_m h3kl hf5 hW5; omega
      · rw [Nat.min_eq_right (Nat.le_of_not_le h1), Nat.min_eq_right (by clear * - h1; omega)] at hst
        rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          clear * - hst h3kl hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW5 hm2 ha1 hb22 hsC2 hsA1 <;> omega
  · have hlo_k : kb_lo = f₁ - 3 - (sC + (b2 - 1) + a3) ∧ kl' ≤ f₁ - 3 - (sC + (b2 - 1) + a3) := by
      rw [← hkl'] at hlo_def; clear * - hlo_def hlo_c; omega
    rw [hlo_k.1] at hst
    by_cases hle_r : f₁ - 3 ≤ sC + (b2 - 1) + a3
    · have h0 : f₁ - 3 - (sC + (b2 - 1) + a3) = 0 := Nat.sub_eq_zero_of_le hle_r
      rw [h0, Nat.sub_zero] at hst
      rcases ha0_or with rfl | ⟨ha1, hb22, hW5⟩
      · simp only [Nat.min_zero, add_zero] at hst
        rcases min_choice (f₁ - 3) (b2 - 1) with hm | hm <;> rw [hm] at hst <;>
          (rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            clear * - hst hlo_k h0 h3kl hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW14 hm2 hb2_1 hsC2 hsA1 <;> omega)
      · exfalso
        by_cases h1 : f₁ - 3 ≤ b2 - 1 + a3
        · rw [Nat.min_eq_left h1] at hst
          have ha_m : 1 ≤ min (f₁ - 3) a3 := le_min (by clear * - hf5; omega) ha1
          clear * - hst ha_m hf5; omega
        · rw [Nat.min_eq_right (Nat.le_of_not_le h1), Nat.min_eq_right (by clear * - h1; omega)] at hst
          rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            clear * - hst hlo_k h0 h3kl hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW5 hm2 ha1 hb22 hsC2 hsA1 <;> omega
    · have hr_eq : f₁ - 3 - (f₁ - 3 - (sC + (b2 - 1) + a3)) = sC + (b2 - 1) + a3 := by clear * - hle_r; omega
      rw [hr_eq] at hst
      rw [Nat.min_eq_right (by clear * -; omega), Nat.min_eq_right (by clear * -; omega)] at hst
      rcases ha0_or with rfl | ⟨ha1, hb22, hW5⟩
      · rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          clear * - hst hlo_k hle_r h3kl hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW14 hm2 hb2_1 hsC2 hsA1 <;> omega
      · exfalso; rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          clear * - hst hlo_k hle_r h3kl hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW5 hm2 ha1 hb22 hsC2 hsA1 <;> omega

/-- Helper: end-endpoint failure for `h4_sub3_W3_no2_V1eq3_V3eq2_run`. -/
private lemma h4_sub3_W3_no2_V1eq3_V3eq2_hend
    {d p q sA W₁ sC m a3 b2 f₁ f₂ kb_hi : ℕ}
    (hq5 : 5 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (hcard : m + a3 + b2 + sC + 4 = p + q)
    (hB_sum : W₁ + 3 * m + 3 = d) (hC_sum : 6 + 2 * b2 + 3 * a3 + sC = d)
    (hW14 : 4 ≤ W₁) (hm2 : 2 ≤ m) (hb2_1 : 1 ≤ b2) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA)
    (h40q5 : ¬ (W₁ = 4 ∧ a3 = 0 ∧ q = 5))
    (ha0_or : a3 = 0 ∨ (1 ≤ a3 ∧ 2 ≤ b2 ∧ 5 ≤ W₁))
    (hfp : (f₁ = q ∧ f₂ = p) ∨ (f₁ = p ∧ f₂ = q))
    (hhi_def : kb_hi = min (min (m - 1) (f₁ - 3)) ((f₁ + sA - 3) / 3))
    (hle : max (f₁ - 3 - (sC + (b2 - 1) + a3)) ((f₁ + 3 - W₁) / 3) ≤ kb_hi)
    (hend : ¬ (3 + minSum123 sC (b2 - 1) a3 (f₁ - 3 - kb_hi) ≤ min (f₁ + sA) (3 * kb_hi + W₁ - 1))) :
    (W₁ = 4 ∧ a3 = 0 ∧ (f₂ = 6 ∨ f₂ = 8 ∨ f₂ = 11)) ∨ (W₁ = 5 ∧ a3 = 0 ∧ f₂ = 6) := by
  have hf5 : 5 ≤ f₁ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq5 hp7 <;> omega
  unfold minSum123 at hend
  by_cases hK : kb_hi = f₁ - 3
  · exfalso; rw [hK, Nat.sub_self] at hend; clear * - hend hf5 hW14; omega
  · by_cases hm1 : kb_hi = m - 1
    · exfalso; rw [hm1] at hend
      rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        clear * - hend hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW14 hm2 hb2_1 hsC2 hsA1 <;> omega
    · obtain ⟨kb', hkb'⟩ : ∃ x, x = (f₁ + sA - 3) / 3 := ⟨_, rfl⟩
      have h3kb : f₁ + sA - 5 ≤ 3 * kb' ∧ 3 * kb' ≤ f₁ + sA - 3 := by rw [hkb']; clear * - hf5; omega
      have hdiv : kb_hi = kb' := by rw [← hkb'] at hhi_def; clear * - hhi_def hK hm1; omega
      have hhi_ge_C : f₁ - 3 - kb' ≤ sC + (b2 - 1) + a3 := by
        rw [hdiv] at hle; have h1 : f₁ - 3 - (sC + (b2 - 1) + a3) ≤ kb' := le_trans (le_max_left _ _) hle
        clear * - h1 hsC2; omega
      have hhi_ge_kl : f₁ ≤ 3 * kb' + W₁ - 1 := by
        rw [hdiv] at hle; have h1 : (f₁ + 3 - W₁) / 3 ≤ kb' := le_trans (le_max_right _ _) hle
        clear * - h1 hW14; omega
      rw [hdiv] at hend
      rcases ha0_or with rfl | ⟨ha1, hb22, hW5⟩
      · have hmin_r : min (f₁ - 3 - kb') (sC + (b2 - 1)) = f₁ - 3 - kb' :=
          Nat.min_eq_left (by clear * - hhi_ge_C; omega)
        rw [hmin_r] at hend
        have hgt_sC : sC < f₁ - 3 - kb' := by clear * - hend hhi_ge_kl hf5; omega
        rw [Nat.min_eq_right (Nat.le_of_lt hgt_sC)] at hend
        have hfp_id : f₁ + f₂ + 2 * W₁ = 15 + 5 * sA + 3 * sC := by
          rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hcard hB_sum hC_sum hd_eq <;> omega
        have hf2_5 : 5 ≤ f₂ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq5 hp7 <;> omega
        have hW45 : W₁ = 4 ∨ W₁ = 5 := by
          clear * - hend h3kb hfp_id hgt_sC hW14 hsC2 hsA1 hf5 hf2_5; omega
        rcases hW45 with rfl | rfl
        · have hf2_le : f₂ ≤ 11 := by
            clear * - hend h3kb hfp_id hgt_sC hsC2 hsA1 hf5 hf2_5; omega
          have h7 : f₂ ≠ 7 := by clear * - hend h3kb hfp_id hgt_sC hsC2 hsA1 hf5; omega
          have h9 : f₂ ≠ 9 := by clear * - hend h3kb hfp_id hgt_sC hsC2 hsA1 hf5; omega
          have h10 : f₂ ≠ 10 := by clear * - hend h3kb hfp_id hgt_sC hsC2 hsA1 hf5; omega
          have hf2_ne5 : f₂ ≠ 5 := by
            rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · clear * - hp7; omega
            · intro h5; exact h40q5 ⟨rfl, rfl, h5⟩
          left; exact ⟨rfl, rfl, by clear * - hf2_5 hf2_le h7 h9 h10 hf2_ne5; omega⟩
        · right; exact ⟨rfl, rfl, by clear * - hend h3kb hfp_id hgt_sC hsC2 hsA1 hf5 hf2_5; omega⟩
      · exfalso
        by_cases h1 : f₁ - 3 - kb' ≤ sC
        · rw [Nat.min_eq_left (le_trans h1 (Nat.le_add_right _ _)), Nat.min_eq_left h1] at hend
          clear * - hend h3kb hf5 hW5 hsA1; omega
        · rw [Nat.min_eq_right (Nat.le_of_not_le h1)] at hend
          by_cases h2 : f₁ - 3 - kb' ≤ sC + (b2 - 1)
          · rw [Nat.min_eq_left h2] at hend
            rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              clear * - hend h3kb hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW5 hm2 ha1 hb22 hsC2 hsA1 <;> omega
          · rw [Nat.min_eq_right (Nat.le_of_not_le h2)] at hend
            rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              clear * - hend h3kb hcard hB_sum hC_sum hd_eq hq5 hqp hp7 hW5 hm2 ha1 hb22 hsC2 hsA1 <;> omega

/-- Helper: empty-range (`¬ (kb_lo ≤ kb_hi)`) failure for `h4_sub3_W3_no2_V1eq3_V3eq2_run`. -/
private lemma h4_sub3_W3_no2_V1eq3_V3eq2_nle
    {d p q sA W₁ sC m a3 b2 f₁ f₂ : ℕ}
    (hq5 : 5 ≤ q) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (hcard : m + a3 + b2 + sC + 4 = p + q) (hB_sum : W₁ + 3 * m + 3 = d)
    (hW14 : 4 ≤ W₁) (hm2 : 2 ≤ m) (hb2_1 : 1 ≤ b2) (_hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA)
    (ha0_or : a3 = 0 ∨ (1 ≤ a3 ∧ 2 ≤ b2 ∧ 5 ≤ W₁))
    (hfp : (f₁ = q ∧ f₂ = p) ∨ (f₁ = p ∧ f₂ = q))
    (hle : ¬ (max (f₁ - 3 - (sC + (b2 - 1) + a3)) ((f₁ + 3 - W₁) / 3) ≤
      min (min (m - 1) (f₁ - 3)) ((f₁ + sA - 3) / 3))) :
    W₁ = 4 ∧ a3 = 0 ∧ sA = 1 ∧ f₁ % 3 = 1 := by
  have hf5 : 5 ≤ f₁ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq5 hp7 <;> omega
  obtain ⟨kl', hkl'⟩ : ∃ x, x = (f₁ + 3 - W₁) / 3 := ⟨_, rfl⟩
  have h3kl : f₁ + 1 - W₁ ≤ 3 * kl' ∧ 3 * kl' ≤ f₁ + 3 - W₁ := by rw [hkl']; omega
  obtain ⟨kb', hkb'⟩ : ∃ x, x = (f₁ + sA - 3) / 3 := ⟨_, rfl⟩
  have h3kb : f₁ + sA - 5 ≤ 3 * kb' ∧ 3 * kb' ≤ f₁ + sA - 3 := by rw [hkb']; clear * - hf5; omega
  rw [← hkl', ← hkb'] at hle
  have h1 : f₁ - 3 - (sC + (b2 - 1) + a3) ≤ m - 1 := by
    rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hcard hq5 hp7 hm2 hb2_1 <;> omega
  have h2 : f₁ - 3 - (sC + (b2 - 1) + a3) ≤ f₁ - 3 := Nat.sub_le _ _
  have h3 : f₁ - 3 - (sC + (b2 - 1) + a3) ≤ kb' := by
    rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      clear * - h3kb hcard hB_sum hd_eq hq5 hp7 hW14 hm2 hb2_1 hsA1 <;> omega
  have h4 : kl' ≤ m - 1 := by
    rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      clear * - h3kl hB_sum hd_eq hq5 hp7 hW14 hm2 hsA1 <;> omega
  have h5 : kl' ≤ f₁ - 3 := by clear * - h3kl hf5 hW14; omega
  have hkb_lt_kl : kb' < kl' := by
    by_contra hge
    exact hle (max_le (le_min (le_min h1 h2) h3) (le_min (le_min h4 h5) (Nat.le_of_not_lt hge)))
  have hW4_sA1 : W₁ = 4 ∧ sA = 1 := by clear * - hkb_lt_kl h3kl h3kb hW14 hsA1 hf5; omega
  rcases hW4_sA1 with ⟨rfl, rfl⟩
  have ha0 : a3 = 0 := by rcases ha0_or with h | ⟨_, _, hW5⟩; exact h; omega
  exact ⟨rfl, ha0, rfl, by clear * - hkb_lt_kl h3kl h3kb hf5; omega⟩

/-- Helper: single-face `kb`-scan for `h4_sub3_W3_no2_V1eq3_V3eq2`. -/
private lemma h4_sub3_W3_no2_V1eq3_V3eq2_run
    {d p q sA W₁ sC m a3 b2 f₁ f₂ : ℕ}
    (hq5 : 5 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (hcard : m + a3 + b2 + sC + 4 = p + q)
    (hB_sum : W₁ + 3 * m + 3 = d) (hC_sum : 6 + 2 * b2 + 3 * a3 + sC = d)
    (hW14 : 4 ≤ W₁) (hm2 : 2 ≤ m) (hb2_1 : 1 ≤ b2) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA)
    (h40q5 : ¬ (W₁ = 4 ∧ a3 = 0 ∧ q = 5))
    (ha0_or : a3 = 0 ∨ (1 ≤ a3 ∧ 2 ≤ b2 ∧ 5 ≤ W₁))
    (hfp : (f₁ = q ∧ f₂ = p) ∨ (f₁ = p ∧ f₂ = q)) :
    (∃ kb, kb ≤ m - 1 ∧ kb ≤ f₁ - 3 ∧ f₁ - 3 - kb ≤ sC + (b2 - 1) + a3 ∧
      max (max f₁ (3 * kb + 3)) (3 + minSum123 sC (b2 - 1) a3 (f₁ - 3 - kb)) ≤
      min (min (f₁ + sA) (3 * kb + W₁ - 1)) (3 + maxSum123 sC (b2 - 1) a3 (f₁ - 3 - kb))) ∨
    (W₁ = 4 ∧ a3 = 0 ∧ sA = 1 ∧ f₁ % 3 = 1) ∨
    (W₁ = 4 ∧ a3 = 0 ∧ (f₂ = 6 ∨ f₂ = 8 ∨ f₂ = 11)) ∨
    (W₁ = 5 ∧ a3 = 0 ∧ f₂ = 6) ∨
    (W₁ = 4 ∧ a3 = 0 ∧ (f₁ = 5 ∨ f₁ = 7 ∨ f₁ = 10)) ∨
    (W₁ = 5 ∧ a3 = 0 ∧ f₁ = 5) ∨
    (W₁ = 5 ∧ a3 = 0 ∧ sC = 2 ∧ f₁ % 5 = 0) ∨
    (W₁ = 4 ∧ a3 = 0 ∧ sC = 2 ∧ (f₁ % 5 = 0 ∨ f₁ % 5 = 2)) ∨
    (W₁ = 4 ∧ a3 = 0 ∧ sC = 3 ∧ f₁ % 5 = 0) := by
  have hf5 : 5 ≤ f₁ ∧ 5 ≤ f₂ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq5 hp7 <;> omega
  have hfd : f₁ + f₂ + 3 + sA = d := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hd_eq <;> omega
  set K := f₁ - 3
  set n2 := b2 - 1
  set kb_lo := max (K - (sC + n2 + a3)) ((f₁ + 3 - W₁) / 3)
  set kb_hi := min (min (m - 1) K) ((f₁ + sA - 3) / 3)
  by_cases hle : kb_lo ≤ kb_hi
  · have hLU : ∀ k, kb_lo ≤ k → k ≤ kb_hi → max f₁ (3 * k + 3) ≤ min (f₁ + sA) (3 * k + W₁ - 1) := fun k h1 h2 => by
      dsimp only [kb_lo, kb_hi] at h1 h2; clear * - h1 h2 hW14 hf5 hsA1; omega
    by_cases hend : 3 + minSum123 sC n2 a3 (K - kb_hi) ≤ min (f₁ + sA) (3 * kb_hi + W₁ - 1)
    · by_cases hst : max f₁ (3 * kb_lo + 3) ≤ 3 + maxSum123 sC n2 a3 (K - kb_lo)
      · rcases h4_sub3_tri3_kb_find (f₁ := f₁) (sA := sA) (W₁ := W₁) (V₃ := 2) (v₁₂ := 1)
          (remB := m - 1) (n1 := sC) (n2 := n2) (n3 := a3) (kb_lo := kb_lo) (kb_hi := kb_hi)
          hle (le_trans (min_le_left _ _) (min_le_left _ _)) (le_trans (min_le_left _ _) (min_le_right _ _))
          (by clear * -; dsimp only [kb_lo, K]; omega)
          (by have hw1 : 1 + 3 * kb_lo + max 1 (3 - 1) = 3 * kb_lo + 3 := by clear * -; omega
              simpa only [hw1, show 2 + 1 = 3 by decide] using hst)
          (by have hw2 : 1 + 3 * kb_hi + min (W₁ - 1) (W₁ + (2 - 1) - 3) = 3 * kb_hi + W₁ - 1 := by clear * - hW14; omega
              simpa only [hw2, show 2 + 1 = 3 by decide] using hend)
          (fun k h1 h2 => by
            have hw1 : 1 + 3 * k + max 1 (3 - 1) = 3 * k + 3 := by clear * -; omega
            have hw2 : 1 + 3 * k + min (W₁ - 1) (W₁ + (2 - 1) - 3) = 3 * k + W₁ - 1 := by clear * - hW14; omega
            simpa only [hw1, hw2] using hLU k h1 h2) with
          ⟨kb, h1, h2, h3⟩ | ⟨k, hk1, hk2, hk3, hk4⟩
        · left; refine ⟨kb, le_trans h2 (le_trans (min_le_left _ _) (min_le_left _ _)),
            le_trans h2 (le_trans (min_le_left _ _) (min_le_right _ _)),
            by clear * - h1; dsimp only [kb_lo, K] at h1; omega, ?_⟩
          have hw1 : 1 + 3 * kb + max 1 (3 - 1) = 3 * kb + 3 := by clear * -; omega
          have hw2 : 1 + 3 * kb + min (W₁ - 1) (W₁ + (2 - 1) - 3) = 3 * kb + W₁ - 1 := by clear * - hW14; omega
          simpa only [hw1, hw2, show 2 + 1 = 3 by decide] using h3
        · right; right; right; right; right; right
          have hw1 : 1 + 3 * k + max 1 (3 - 1) = 3 * k + 3 := by clear * -; omega
          have hw2 : 1 + 3 * (k - 1) + min (W₁ - 1) (W₁ + (2 - 1) - 3) = 3 * (k - 1) + W₁ - 1 := by clear * - hW14; omega
          rw [hw1] at hk4; rw [hw2] at hk3
          exact h4_sub3_W3_no2_V1eq3_V3eq2_jump hd_eq hcard hB_sum hC_sum hW14 hm2 hb2_1 hsC2 hsA1 ha0_or hf5 hfd
            (by clear * - hk1; omega)
            (by dsimp only [kb_lo, K, n2] at hk1; clear * - hk1 hsC2; omega)
            (by dsimp only [kb_lo] at hk1; clear * - hk1 hW14; omega)
            (by dsimp only [kb_hi] at hk2; clear * - hk2 hf5; omega)
            (by dsimp only [kb_hi, K] at hk2; clear * - hk2; omega) hk3 hk4
      · rcases h4_sub3_W3_no2_V1eq3_V3eq2_hst hq5 hqp hp7 hd_eq hcard hB_sum hC_sum hW14 hm2 hb2_1 hsC2 hsA1 ha0_or hfp rfl hle hst with h | h
        · right; right; right; right; left; exact h
        · right; right; right; right; right; left; exact h
    · rcases h4_sub3_W3_no2_V1eq3_V3eq2_hend hq5 hqp hp7 hd_eq hcard hB_sum hC_sum hW14 hm2 hb2_1 hsC2 hsA1 h40q5 ha0_or hfp rfl hle hend with h | h
      · right; right; left; exact h
      · right; right; right; left; exact h
  · right; left
    exact h4_sub3_W3_no2_V1eq3_V3eq2_nle hq5 hp7 hd_eq hcard hB_sum hW14 hm2 hb2_1 hsC2 hsA1 ha0_or hfp hle

/-- Helper: arithmetic contradiction for joint bad cases when `V₁ = 3, W₁ = 4, a3 = 0, q ≥ 6`. -/
private lemma h4_sub3_W3_no2_V1eq3_W4_contra {p q sA sC : ℕ}
    (hq6 : 6 ≤ q) (hqp : q ≤ p) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA)
    (hpq_id : p + q = 7 + 5 * sA + 3 * sC)
    (hp_c : (sA = 1 ∧ p % 3 = 1) ∨ (q = 6 ∨ q = 8 ∨ q = 11) ∨ (p = 7 ∨ p = 10) ∨
      (sC = 2 ∧ (p % 5 = 0 ∨ p % 5 = 2)) ∨ (sC = 3 ∧ p % 5 = 0))
    (hq_c : (sA = 1 ∧ q % 3 = 1) ∨ (p = 8 ∨ p = 11) ∨ (q = 7 ∨ q = 10) ∨
      (sC = 2 ∧ (q % 5 = 0 ∨ q % 5 = 2)) ∨ (sC = 3 ∧ q % 5 = 0)) : False := by
  have hq_out : (q % 3 = 2 ∧ p % 3 = 1 ∧ (sC = 2 → q = 8) ∧ (sC = 3 → q = 8)) ∨
      (q = 6 ∨ q = 8 ∨ q = 11) ∨
      (sC = 2 ∧ (q % 5 = 1 ∨ q % 5 = 3) ∧ (p % 5 = 0 ∨ p % 5 = 2) ∧ (sA = 1 → q % 3 ≠ 1)) ∨
      (sC = 3 ∧ q % 5 = 1 ∧ p % 5 = 0 ∧ (sA = 1 → q % 3 ≠ 1)) := by
    rcases hp_c with ⟨rfl, h2⟩ | h | (rfl | rfl) | ⟨rfl, h2 | h2⟩ | ⟨rfl, h2⟩
    · exact Or.inl ⟨by omega, h2, by intro h; omega, by intro h; omega⟩
    · exact Or.inr (Or.inl h)
    · omega
    · exact Or.inr (Or.inl (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (by omega), Or.inl h2, by intro h; omega⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by omega), Or.inr h2, by intro h; omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega, h2, by intro h; omega⟩))
  rcases hq_c with ⟨rfl, k2⟩ | (rfl | rfl) | (rfl | rfl) | ⟨rfl, k2 | k2⟩ | ⟨rfl, k2⟩
  · rcases hq_out with ⟨h1, _, _, _⟩ | (rfl | rfl | rfl) | ⟨_, _, _, h4⟩ | ⟨_, _, _, h4⟩
    · omega
    · omega
    · omega
    · omega
    · exact h4 rfl k2
    · exact h4 rfl k2
  · omega
  · rcases hq_out with ⟨_, h2, _, _⟩ | (rfl | rfl | rfl) | ⟨_, _, h3 | h3, _⟩ | ⟨_, _, h3, _⟩ <;> omega
  · rcases hq_out with ⟨h1, _, _, _⟩ | (h | h | h) | ⟨_, h2 | h2, _, _⟩ | ⟨_, h2, _, _⟩ <;> omega
  · rcases hq_out with ⟨h1, _, _, _⟩ | (h | h | h) | ⟨_, h2 | h2, _, _⟩ | ⟨_, h2, _, _⟩ <;> omega
  · rcases hq_out with ⟨_, _, h3, _⟩ | (rfl | rfl | rfl) | ⟨_, h2 | h2, _, _⟩ | ⟨h1, _, _, _⟩
    · have := h3 rfl; omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rcases hq_out with ⟨_, _, h3, _⟩ | (rfl | rfl | rfl) | ⟨_, h2 | h2, _, _⟩ | ⟨h1, _, _, _⟩
    · have := h3 rfl; omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rcases hq_out with ⟨_, _, _, h4⟩ | (rfl | rfl | rfl) | ⟨h1, _, _, _⟩ | ⟨_, h2, _, _⟩
    · have := h4 rfl; omega
    · omega
    · omega
    · omega
    · omega
    · omega

/-- Helper: `h4_sub3_W3_no2_V1eq3` when `a3 = 0 ∨ (2 ≤ b2 ∧ 5 ≤ W₁)` (hub `V₃ = 2`). -/
private lemma h4_sub3_W3_no2_V1eq3_V3eq2
    {d p q sA W₁ sC m a3 b2 : ℕ} {a b c : Multiset ℕ}
    (hq5 : 5 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ Multiset.replicate m 3)
    (hc_eq : c = 3 ::ₘ 3 ::ₘ (Multiset.replicate b2 2 + Multiset.replicate a3 3 + Multiset.replicate sC 1))
    (hcard : m + a3 + b2 + sC + 4 = p + q)
    (hB_sum : W₁ + 3 * m + 3 = d) (hC_sum : 6 + 2 * b2 + 3 * a3 + sC = d)
    (hW14 : 4 ≤ W₁) (hm2 : 2 ≤ m) (hb2_1 : 1 ≤ b2) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA)
    (h40q5 : ¬ (W₁ = 4 ∧ a3 = 0 ∧ q = 5))
    (ha0_or : a3 = 0 ∨ (1 ≤ a3 ∧ 2 ≤ b2 ∧ 5 ≤ W₁)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hpar_ok : 1 ≤ b2 - 1 ∨ a3 = 0 := by
    rcases ha0_or with h | ⟨_, hb2, _⟩; exact Or.inr h; exact Or.inl (by clear * - hb2; omega)
  have htry2 : ∀ (f₁ f₂ : ℕ), ((f₁ = q ∧ f₂ = p) ∨ (f₁ = p ∧ f₂ = q)) →
      (∃ kb, kb ≤ m - 1 ∧ kb ≤ f₁ - 3 ∧ f₁ - 3 - kb ≤ sC + (b2 - 1) + a3 ∧
        max (max f₁ (3 * kb + 3)) (3 + minSum123 sC (b2 - 1) a3 (f₁ - 3 - kb)) ≤
        min (min (f₁ + sA) (3 * kb + W₁ - 1)) (3 + maxSum123 sC (b2 - 1) a3 (f₁ - 3 - kb))) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    rintro f₁ f₂ hfp ⟨kb, h1, h2, h3, h4⟩
    exact h4_sub3_tri3_kb_apply (d := d) (f₁ := f₁) (f₂ := f₂) (sA := sA) (V₁ := 3) (V₃ := 2) (v₁₂ := 1) (kb := kb)
      (by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq5 hp7 <;> omega)
      (by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq5 hp7 <;> omega)
      (by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hd_eq <;> omega)
      (by rw [ha_eq]; rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons]; ac_rfl
          · rfl)
      hb_eq hc_eq (by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hcard <;> omega) hB_sum hC_sum
      hW14 (Or.inl rfl) (Or.inl ⟨rfl, hb2_1⟩) le_rfl (by decide) hm2 hsC2
      h1 h2 (by simpa using h3) (by simpa using hpar_ok)
      (by have hw1 : 1 + 3 * kb + max 1 (3 - 1) = 3 * kb + 3 := by clear * -; omega
          have hw2 : 1 + 3 * kb + min (W₁ - 1) (W₁ + (2 - 1) - 3) = 3 * kb + W₁ - 1 := by clear * - hW14; omega
          simpa only [hw1, hw2, show 3 - 3 = 0 by decide, Nat.sub_zero,
            ite_true, if_neg (by decide : 2 ≠ 3), show 2 + 1 = 3 by decide] using h4)
  rcases h4_sub3_W3_no2_V1eq3_V3eq2_run hq5 hqp hp7 hd_eq hcard hB_sum hC_sum hW14 hm2 hb2_1 hsC2 hsA1 h40q5 ha0_or
      (Or.inl ⟨rfl, rfl⟩) with h | hq_bad
  · exact htry2 q p (Or.inl ⟨rfl, rfl⟩) h
  · rcases h4_sub3_W3_no2_V1eq3_V3eq2_run hq5 hqp hp7 hd_eq hcard hB_sum hC_sum hW14 hm2 hb2_1 hsC2 hsA1 h40q5 ha0_or
        (Or.inr ⟨rfl, rfl⟩) with h | hp_bad
    · exact htry2 p q (Or.inr ⟨rfl, rfl⟩) h
    · exfalso
      have ha0 : a3 = 0 := by
        rcases hp_bad with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h
      subst ha0
      have hW45 : W₁ = 4 ∨ W₁ = 5 := by
        rcases hp_bad with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
          [exact Or.inl h; exact Or.inl h; exact Or.inr h; exact Or.inl h; exact Or.inr h; exact Or.inr h; exact Or.inl h; exact Or.inl h]
      rcases hW45 with rfl | rfl
      · have hp_c : (sA = 1 ∧ p % 3 = 1) ∨ (q = 6 ∨ q = 8 ∨ q = 11) ∨ (p = 7 ∨ p = 10) ∨
            (sC = 2 ∧ (p % 5 = 0 ∨ p % 5 = 2)) ∨ (sC = 3 ∧ p % 5 = 0) := by
          rcases hp_bad with ⟨_, _, h1, h2⟩ | ⟨_, _, h1⟩ | ⟨h, _⟩ | ⟨_, _, h1⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr (Or.inl h1)
          · omega
          · rcases h1 with h5 | h7 | h10
            · clear * - h5 hp7; omega
            · exact Or.inr (Or.inr (Or.inl (Or.inl h7)))
            · exact Or.inr (Or.inr (Or.inl (Or.inr h10)))
          · omega
          · omega
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
        have hq_c : (sA = 1 ∧ q % 3 = 1) ∨ (p = 8 ∨ p = 11) ∨ (q = 7 ∨ q = 10) ∨
            (sC = 2 ∧ (q % 5 = 0 ∨ q % 5 = 2)) ∨ (sC = 3 ∧ q % 5 = 0) := by
          rcases hq_bad with ⟨_, _, h1, h2⟩ | ⟨_, _, h1⟩ | ⟨h, _⟩ | ⟨_, _, h1⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · rcases h1 with h6 | h8 | h11
            · clear * - h6 hp7; omega
            · exact Or.inr (Or.inl (Or.inl h8))
            · exact Or.inr (Or.inl (Or.inr h11))
          · omega
          · rcases h1 with h5 | h7 | h10
            · exact absurd ⟨rfl, rfl, h5⟩ h40q5
            · exact Or.inr (Or.inr (Or.inl (Or.inl h7)))
            · exact Or.inr (Or.inr (Or.inl (Or.inr h10)))
          · omega
          · omega
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
        have hpq_id : p + q = 7 + 5 * sA + 3 * sC := by clear * - hcard hB_sum hC_sum hd_eq; omega
        exact h4_sub3_W3_no2_V1eq3_W4_contra (by clear * - hq5 h40q5; omega) hqp hsC2 hsA1 hpq_id hp_c hq_c
      · have hqm : q % 5 = 0 := by
          rcases hq_bad with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hp6⟩ | ⟨h, _⟩ | ⟨_, _, h5⟩ | ⟨_, _, _, h0⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · omega
          · omega
          · clear * - hp6 hp7; omega
          · omega
          · clear * - h5; omega
          · exact h0
          · omega
          · omega
        have hpm : sC = 2 ∧ p % 5 = 0 := by
          rcases hp_bad with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hq6⟩ | ⟨h, _⟩ | ⟨_, _, hp5⟩ | ⟨_, _, h1, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · omega
          · omega
          · clear * - hqm hq6; omega
          · omega
          · clear * - hp5 hp7; omega
          · exact ⟨h1, h2⟩
          · omega
          · omega
        clear * - hpm hqm hcard hB_sum hC_sum hd_eq; omega

/-- `Sub 3.3`, Branch 5: `W₂ = 3, V₂ = 3, V₁ = 3, 5 ≤ q, 1 ≤ b2`. -/
private lemma h4_sub3_W3_no2_V1eq3
    {d p q sA W₁ sC m a3 b2 : ℕ} {a b c : Multiset ℕ}
    (hq5 : 5 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ Multiset.replicate m 3)
    (hc_eq : c = 3 ::ₘ 3 ::ₘ (Multiset.replicate b2 2 + Multiset.replicate a3 3 + Multiset.replicate sC 1))
    (hcard : m + a3 + b2 + sC + 4 = p + q)
    (hB_sum : W₁ + 3 * m + 3 = d) (hC_sum : 6 + 2 * b2 + 3 * a3 + sC = d)
    (hW14 : 4 ≤ W₁) (hm2 : 2 ≤ m) (hb2_1 : 1 ≤ b2) (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases h40q5 : W₁ = 4 ∧ a3 = 0 ∧ q = 5
  · rcases h40q5 with ⟨rfl, rfl, rfl⟩
    have hb2_2 : 2 ≤ b2 := by clear * - hB_sum hC_sum hcard hd_eq hm2 hsC2 hsA1 hp7; omega
    set B₀ : Multiset ℕ := Multiset.replicate (m - 1) 3
    set B₂ : Multiset ℕ := {3}
    set C₀ : Multiset ℕ := Multiset.replicate (b2 - 2) 2 + Multiset.replicate (sC - 1) 1
    set C₂ : Multiset ℕ := 2 ::ₘ 2 ::ₘ {1}
    have hsB₀ : B₀.sum = d - 10 := by simp [B₀]; clear * - hB_sum hm2; omega
    have hsC₀ : C₀.sum = d - 11 := by simp [C₀]; clear * - hC_sum hb2_2 hsC2; omega
    have hsB₂ : B₂.sum = 3 := by simp [B₂]
    have hsC₂ : C₂.sum = 5 := by simp [C₂]
    have hres := h4_M1_f3 (d := d) (f₀ := p) (f₂ := 5) (sA := sA)
      (W₁ := 3) (W₂ := 4) (V₁ := 3) (V₂ := 3)
      (lo₀ := max (max p (max (B₀.sum + 1) (C₀.sum + 1))) ((B₀.sum + C₀.sum + 4) / 2))
      (hi₀ := min (min (B₀.sum + 3 - 1) (C₀.sum + 3 - 1)) ((B₀.sum + C₀.sum + 3 + 3 - 3) / 2))
      (lo₂ := max (max 5 (max (B₂.sum + 1) (C₂.sum + 1))) ((B₂.sum + C₂.sum + 4) / 2))
      (hi₂ := min (min (B₂.sum + 4 - 1) (C₂.sum + 3 - 1)) ((B₂.sum + C₂.sum + 4 + 3 - 3) / 2))
      (B₀ := B₀) (B₂ := B₂) (C₀ := C₀) (C₂ := C₂)
      (by omega) (by decide) hd_eq
      (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; decide)
      (fun x hx => by rw [Multiset.mem_singleton.mp hx]; decide)
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h
        · rw [Multiset.eq_of_mem_replicate h]; decide
        · rw [Multiset.eq_of_mem_replicate h])
      (fun y hy => by simp only [C₂, Multiset.mem_cons, Multiset.mem_singleton] at hy; rcases hy with rfl | rfl | rfl <;> decide)
      (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self 1))))
      (by simp [B₀, C₀]; clear * - hcard hm2 hb2_2 hsC2 hp7; omega)
      (by simp [B₂, C₂])
      (by rw [hsB₀, hsB₂]; clear * - hB_sum hm2; omega)
      (by rw [hsC₀, hsC₂]; clear * - hC_sum hb2_2 hsC2; omega)
      (by rw [hsB₀, hsC₀]; clear * - hB_sum hC_sum hm2 hb2_2 hsC2; omega)
      rfl rfl rfl rfl
      (by rw [hsB₀, hsC₀]; clear * - hd_eq hp7 hsA1 hB_sum hC_sum hm2 hb2_2 hsC2; omega)
      (by rw [hsB₂, hsC₂]; decide)
      (by rw [hsB₀, hsC₀, hsB₂, hsC₂]; clear * - hd_eq hp7 hsA1 hB_sum hC_sum hm2 hb2_2 hsC2; omega)
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx, ha_eq]; exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons]; ac_rfl
    · rw [hfy, hb_eq]; simp only [B₀, B₂]
      have h1 : Multiset.replicate (m - 1) 3 + {3} = Multiset.replicate m 3 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ, Nat.sub_add_cancel (by omega)]
      rw [h1]; exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons]; ac_rfl
    · rw [hfz, hc_eq]; simp only [C₀, C₂, Multiset.replicate_zero, add_zero]; congr 1; congr 1
      have hr2 : Multiset.replicate (b2 - 2) 2 + (2 ::ₘ {2}) = Multiset.replicate b2 2 := by
        have h22 : (2 ::ₘ ({2} : Multiset ℕ)) = Multiset.replicate 2 2 := by decide
        rw [h22, ← Multiset.replicate_add]; congr 1; omega
      have hr1 : Multiset.replicate (sC - 1) 1 + {1} = Multiset.replicate sC 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ, Nat.sub_add_cancel (by omega)]
      rw [← hr2, ← hr1]
      exact Multiset.ext.mpr fun t => by simp only [Multiset.count_cons, Multiset.count_add, Multiset.count_singleton]; ac_rfl
  · by_cases hV3_3 : 1 ≤ a3 ∧ (b2 = 1 ∨ W₁ = 4)
    · exact h4_sub3_W3_no2_V1eq3_V3eq3 hq5 hqp hp7 hd_eq ha_eq hb_eq hc_eq
        hcard hB_sum hC_sum hW14 hm2 hV3_3.1 hb2_1 hsC2 hsA1
    · have ha0_or : a3 = 0 ∨ (1 ≤ a3 ∧ 2 ≤ b2 ∧ 5 ≤ W₁) := by
        by_cases ha0 : a3 = 0
        · exact Or.inl ha0
        · right; push Not at hV3_3; have := hV3_3 (by clear * - ha0; omega); clear * - ha0 hb2_1 hW14 this; omega
      exact h4_sub3_W3_no2_V1eq3_V3eq2 hq5 hqp hp7 hd_eq ha_eq hb_eq hc_eq
        hcard hB_sum hC_sum hW14 hm2 hb2_1 hsC2 hsA1 h40q5 ha0_or

/-- `Sub 3`, Case 3.3: `W₂ = 3, 2 ∉ Lb2, 2 ≤ Lb2.length`. -/
private lemma h4_sub3_W3_no2
    {d p q sA W₁ V₁ V₂ sC : ℕ} {a b c : Multiset ℕ} {Lb2 Lc2 : List ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hbc_card : b.card + c.card = p + q)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ (Lb2 : Multiset ℕ))
    (hc_eq : c = V₁ ::ₘ V₂ ::ₘ ((Lc2 : Multiset ℕ) + Multiset.replicate sC 1))
    (_hsb2 : Lb2.Pairwise (· ≤ ·)) (hsc2 : Lc2.Pairwise (· ≤ ·))
    (hLb2_p : ∀ x ∈ Lb2, 2 ≤ x ∧ x ≤ 3) (hLc2_p : ∀ y ∈ Lc2, 2 ≤ y ∧ y ≤ V₂)
    (hW13 : 3 ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA) (h2nb : 2 ∉ Lb2) (hLb2_ge2 : 2 ≤ Lb2.length) (hLc2_ne : 1 ≤ Lc2.length)
    (hnot_c1_b : ¬ ∀ x ∈ b, x = 1 ∨ x = W₁) (hnot_c1_c : ¬ ∀ y ∈ c, y = 1 ∨ y = V₁)
    (hnot_sp1 : ¬ ((∀ x ∈ b, x = 1 ∨ x = W₁ ∨ x = W₁ - 1) ∧ (∀ y ∈ c, y = 1 ∨ y = V₁ ∨ y = V₁ - 1))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hall3 : ∀ x ∈ Lb2, x = 3 := fun x hx => by
    have := hLb2_p x hx; have hne : x ≠ 2 := fun h => h2nb (h ▸ hx); omega
  set m := Lb2.length
  have hLb_eq : (Lb2 : Multiset ℕ) = Multiset.replicate m 3 := by
    rw [h4_list_eq_replicate_of_all_eq hall3, Multiset.coe_replicate]
  rw [hLb_eq] at hb_eq
  have hW14 : 4 ≤ W₁ := by
    by_contra hlt; have hW3 : W₁ = 3 := by omega
    apply hnot_c1_b; intro x hxb; rw [hb_eq, hW3] at hxb; rw [hW3]
    rcases Multiset.mem_cons.mp hxb with rfl | h1; · exact Or.inr rfl
    · rcases Multiset.mem_cons.mp h1 with rfl | h2; · exact Or.inr rfl
      · exact Or.inr (Multiset.eq_of_mem_replicate h2)
  by_cases hV24 : 4 ≤ V₂
  · exact h4_sub3_W3_no2_Vge4 hb hc hq4 hqp hp7 hd_eq ha_eq hbc_card hb_eq hc_eq
      hsc2 hLc2_p hW14 hV24 hV21 hLb2_ge2 hsC2 hsA1 hLc2_ne hnot_c1_c hnot_sp1
  · have hV23e : V₂ = 3 := by omega
    subst hV23e
    by_cases hq4e : q = 4
    · subst hq4e
      exact h4_sub3_W3_no2_q4 hb hc hp7 hd_eq ha_eq hbc_card hb_eq hc_eq
        hLc2_p hW14 hV21 hWV7 hLb2_ge2 hsC2 hsA1
    · have hq5 : 5 ≤ q := by omega
      have hLc2_23 : (Lc2 : Multiset ℕ) = Multiset.replicate ((Lc2 : Multiset ℕ).count 2) 2 +
          Multiset.replicate ((Lc2 : Multiset ℕ).count 3) 3 :=
        multiset_eq_23 (fun y hy => (hLc2_p y (Multiset.mem_coe.mp hy)).1)
          (fun y hy => (hLc2_p y (Multiset.mem_coe.mp hy)).2)
      set b2 := (Lc2 : Multiset ℕ).count 2
      set a3 := (Lc2 : Multiset ℕ).count 3
      rw [hLc2_23] at hc_eq
      have hcard : m + a3 + b2 + sC + 4 = p + q := by
        have h1 : b.card = 2 + m := by rw [hb_eq]; simp; omega
        have h2 : c.card = 2 + b2 + a3 + sC := by rw [hc_eq]; simp; omega
        omega
      have hB_sum : W₁ + 3 * m + 3 = d := by have := hb.2.1; rw [hb_eq] at this; simp at this; omega
      have hC_sum : V₁ + 3 + 2 * b2 + 3 * a3 + sC = d := by have := hc.2.1; rw [hc_eq] at this; simp at this; omega
      have hba_pos : 1 ≤ b2 + a3 := by
        have : (Lc2 : Multiset ℕ).card = b2 + a3 := by rw [hLc2_23]; simp
        simp at this; omega
      by_cases hV13e : V₁ = 3
      · subst hV13e
        have hb2_1 : 1 ≤ b2 := by
          by_contra h0; have hb0 : b2 = 0 := by omega
          apply hnot_c1_c; intro y hyc; rw [hc_eq, hb0, Multiset.replicate_zero, zero_add] at hyc
          rcases Multiset.mem_cons.mp hyc with rfl | h1; · exact Or.inr rfl
          · rcases Multiset.mem_cons.mp h1 with rfl | h2; · exact Or.inr rfl
            · rcases Multiset.mem_add.mp h2 with h3 | h3
              · exact Or.inr (Multiset.eq_of_mem_replicate h3)
              · exact Or.inl (Multiset.eq_of_mem_replicate h3)
        exact h4_sub3_W3_no2_V1eq3 hq5 hqp hp7 hd_eq ha_eq hb_eq hc_eq
          hcard hB_sum (by omega) hW14 hLb2_ge2 hb2_1 hsC2 hsA1
      · have hV14 : 4 ≤ V₁ := by omega
        by_cases hge9_a3 : 9 ≤ W₁ + V₁ ∧ 1 ≤ a3
        · exact h4_sub3_W3_no2_ge9_a3pos hq5 hqp hp7 hd_eq ha_eq hb_eq hc_eq
            hcard hB_sum hC_sum hW14 hV14 hge9_a3.1 hLb2_ge2 hge9_a3.2 hsC2 hsA1
        · have hb2_1 : 1 ≤ b2 := by
            by_contra h0; have hb0 : b2 = 0 := by omega
            have ha1 : 1 ≤ a3 := by omega
            have hWV8 : W₁ + V₁ ≤ 8 := by omega
            have hW4 : W₁ = 4 := by omega
            have hV4 : V₁ = 4 := by omega
            apply hnot_sp1
            refine ⟨fun x hxb => ?_, fun y hyc => ?_⟩
            · rw [hb_eq, hW4] at hxb; rw [hW4]
              rcases Multiset.mem_cons.mp hxb with rfl | h1; · exact Or.inr (Or.inl rfl)
              · rcases Multiset.mem_cons.mp h1 with rfl | h2; · exact Or.inr (Or.inr rfl)
                · rw [Multiset.eq_of_mem_replicate h2]; exact Or.inr (Or.inr rfl)
            · rw [hc_eq, hV4, hb0, Multiset.replicate_zero, zero_add] at hyc; rw [hV4]
              rcases Multiset.mem_cons.mp hyc with rfl | h1; · exact Or.inr (Or.inl rfl)
              · rcases Multiset.mem_cons.mp h1 with rfl | h2; · exact Or.inr (Or.inr rfl)
                · rcases Multiset.mem_add.mp h2 with h3 | h3
                  · rw [Multiset.eq_of_mem_replicate h3]; exact Or.inr (Or.inr rfl)
                  · exact Or.inl (Multiset.eq_of_mem_replicate h3)
          by_cases hV14e : V₁ = 4
          · subst hV14e
            have hW4_or_a0 : W₁ = 4 ∨ a3 = 0 := by omega
            exact h4_sub3_W3_no2_V1eq4 hq5 hqp hp7 hd_eq ha_eq hb_eq hc_eq
              hcard hB_sum (by omega) hW14 hW4_or_a0 hLb2_ge2 hb2_1 hsC2 hsA1
          · have hV15 : 5 ≤ V₁ := by omega
            have ha3_0 : a3 = 0 := by omega
            rw [ha3_0, Multiset.replicate_zero, add_zero] at hc_eq
            exact h4_sub3_W3_no2_Vge5_a3eq0 hq5 hqp hp7 hd_eq ha_eq hb_eq hc_eq
              (by rw [ha3_0] at hcard; omega) hB_sum (by rw [ha3_0] at hC_sum; omega) hW14 hV15 hLb2_ge2 hb2_1 hsC2 hsA1




-- ============================================================================
-- H4 Part B2 Sub 3c2: `W₂ ≥ 4, sC = 2` (`Wge6`, `W5`, `Vge4`, `Lc1`, `Lb1`) + `h4_sub3`
-- ============================================================================


private lemma h4_sub3_W3_top
    {d p q sA W₁ V₁ V₂ sC : ℕ} {a b c : Multiset ℕ} {Lb2 Lc2 : List ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hd_eq : p + q + 3 + sA = d)
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hbc_card : b.card + c.card = p + q)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ (Lb2 : Multiset ℕ))
    (hc_eq : c = V₁ ::ₘ V₂ ::ₘ ((Lc2 : Multiset ℕ) + Multiset.replicate sC 1))
    (hsb2 : Lb2.Pairwise (· ≤ ·)) (hsc2 : Lc2.Pairwise (· ≤ ·))
    (hLb2_p : ∀ x ∈ Lb2, 2 ≤ x ∧ x ≤ 3) (hLc2_p : ∀ y ∈ Lc2, 2 ≤ y ∧ y ≤ V₂)
    (hW21 : 3 ≤ W₁) (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁) (hWV7 : 7 ≤ W₁ + V₁)
    (hsC2 : 2 ≤ sC) (hsA1 : 1 ≤ sA)
    (hLb2_ne : 1 ≤ Lb2.length) (hLc2_ne : 1 ≤ Lc2.length)
    (hnot_c1_b : ¬ ∀ x ∈ b, x = 1 ∨ x = W₁) (hnot_c1_c : ¬ ∀ y ∈ c, y = 1 ∨ y = V₁)
    (hnot_sp1 : ¬ ((∀ x ∈ b, x = 1 ∨ x = W₁ ∨ x = W₁ - 1) ∧ (∀ y ∈ c, y = 1 ∨ y = V₁ ∨ y = V₁ - 1)))
    (hno_o2 : ¬ Ortho2Pred d a b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hLb1 : Lb2.length = 1
  · exact h4_sub3_W3_Lb1 hb hc hq4 hp7 hd_eq ha_eq hbc_card hb_eq hc_eq hsc2
      hLb2_p hLc2_p hW21 hV23 hV21 hWV7 hsC2 hsA1 hLb1 hLc2_ne hnot_c1_c hno_o2
  · have hLb2_ge2 : 2 ≤ Lb2.length := by omega
    by_cases h2b : 2 ∈ Lb2
    · exact h4_sub3_W3_has2 hb hc hq4 hqp hp7 hd_eq ha_eq hbc_card hb_eq hc_eq
        hsb2 hsc2 hLb2_p hLc2_p hW21 hV23 hV21 hWV7 hsC2 hsA1 h2b hLb2_ge2 hLc2_ne hnot_c1_c hnot_sp1
    · exact h4_sub3_W3_no2 hb hc hq4 hqp hp7 hd_eq ha_eq hbc_card hb_eq hc_eq
        hsb2 hsc2 hLb2_p hLc2_p hW21 hV23 hV21 hWV7 hsC2 hsA1 h2b hLb2_ge2 hLc2_ne hnot_c1_b hnot_c1_c hnot_sp1

private lemma h4_r1_h2_mem_le_top {W₁ W₂ sB : ℕ} {b : Multiset ℕ} {Lb2 : List ℕ}
    (hb_eq : b = W₁ ::ₘ W₂ ::ₘ ((Lb2 : Multiset ℕ) + Multiset.replicate sB 1))
    (hLb2_p : ∀ x ∈ Lb2, 2 ≤ x ∧ x ≤ W₂) (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) :
    ∀ x ∈ b, x ≤ W₁ := by
  intro x hx
  rw [hb_eq] at hx
  rcases Multiset.mem_cons.mp hx with rfl | h1
  · exact le_rfl
  · rcases Multiset.mem_cons.mp h1 with rfl | h2
    · exact hW21
    · rcases Multiset.mem_add.mp h2 with h3 | h3
      · have := hLb2_p x (Multiset.mem_coe.mp h3); omega
      · have := Multiset.eq_of_mem_replicate h3; omega

private lemma h4_r1_h2_len_ge1 {W₁ W₂ sB : ℕ} {b : Multiset ℕ} {Lb2 : List ℕ}
    (hb_r2 : 3 ≤ (b.filter (2 ≤ ·)).card)
    (hb_eq : b = W₁ ::ₘ W₂ ::ₘ ((Lb2 : Multiset ℕ) + Multiset.replicate sB 1))
    (hLb2_p : ∀ x ∈ Lb2, 2 ≤ x ∧ x ≤ W₂) (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) :
    1 ≤ Lb2.length := by
  have hf : (b.filter (2 ≤ ·)).card = 2 + Lb2.length := by
    rw [hb_eq, Multiset.filter_cons_of_pos _ (by omega), Multiset.filter_cons_of_pos _ (by omega),
        Multiset.filter_add, h4_filter_ge2_replicate_one, add_zero,
        Multiset.filter_eq_self.mpr (fun x hx => (hLb2_p x (Multiset.mem_coe.mp hx)).1)]
    simp only [Multiset.card_cons, Multiset.coe_card]; omega
  omega


private lemma h4_r1_h2_W2_eq3 {W₁ W₂ : ℕ} {b : Multiset ℕ} {Lb2 : List ℕ}
    (hb_eq : b = W₁ ::ₘ W₂ ::ₘ (Lb2 : Multiset ℕ))
    (hW23 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁) (hW : ∃ W ∈ b, ∀ x ∈ b.erase W, x ≤ 3) :
    W₂ = 3 := by
  rcases hW with ⟨W, _, hle⟩
  by_cases hWW : W = W₁
  · have hmem : W₂ ∈ b.erase W := by
      rw [hWW, hb_eq, Multiset.erase_cons_head]; exact Multiset.mem_cons_self _ _
    have := hle W₂ hmem; omega
  · have hmem : W₁ ∈ b.erase W := by
      rw [hb_eq, Multiset.erase_cons_tail _ (Ne.symm hWW)]; exact Multiset.mem_cons_self _ _
    have := hle W₁ hmem; omega

private theorem solution_impl : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro d _hd12 a b c
  dsimp only
  intro hT ha_r2 hcards ho2 _hbt h2not h3in hc3 hnot3 hnot6 hnotsp ha1 hside
  have ha_all := hT a (by simp)
  have hb_all := hT b (by simp)
  have hc_all := hT c (by simp)
  rcases h4_decomp_a ha_all.1 ha_r2 h2not h3in hc3 hnot6 with
    ⟨p, q, sA, hq4, hqp, hp7, ha_eq, hd_eq, ha_cnt1⟩
  rcases h4_extract_top2_ge3 hb_all.1 hb_all.2.2 with
    ⟨W₁, W₂, sB, Lb2, hW23, hW21, hb_eq, hsb2, hLb2_p, hb_cnt1⟩
  rcases h4_extract_top2_ge3 hc_all.1 hc_all.2.2 with
    ⟨V₁, V₂, sC, Lc2, hV23, hV21, hc_eq, hsc2, hLc2_p, hc_cnt1⟩
  have hbc_card : b.card + c.card = p + q := by
    have hac : a.card = 3 + sA := by rw [ha_eq]; simp; omega
    omega
  have hLb2_ne : 1 ≤ Lb2.length := h4_r1_h2_len_ge1 hb_all.2.1 hb_eq hLb2_p hW23 hW21
  have hLc2_ne : 1 ≤ Lc2.length := h4_r1_h2_len_ge1 hc_all.2.1 hc_eq hLc2_p hV23 hV21
  have hWV7 : 7 ≤ W₁ + V₁ := by
    by_contra hlt
    have hW3 : W₁ ≤ 3 := by omega
    have hV3 : V₁ ≤ 3 := by omega
    exact hnot3 ⟨fun x hx => le_trans (h4_r1_h2_mem_le_top hb_eq hLb2_p hW23 hW21 x hx) hW3,
      fun y hy => le_trans (h4_r1_h2_mem_le_top hc_eq hLc2_p hV23 hV21 y hy) hV3⟩
  have hnot_c1_b : ¬ ∀ x ∈ b, x = 1 ∨ x = W₁ := fun h => hnotsp (Or.inl ⟨W₁, h⟩)
  have hnot_c1_c : ¬ ∀ y ∈ c, y = 1 ∨ y = V₁ := fun h => hnotsp (Or.inr (Or.inl ⟨V₁, h⟩))
  have hnot_sp1 : ¬ ((∀ x ∈ b, x = 1 ∨ x = W₁ ∨ x = W₁ - 1) ∧
      (∀ y ∈ c, y = 1 ∨ y = V₁ ∨ y = V₁ - 1)) := fun h => hnotsp (Or.inr (Or.inr ⟨W₁, V₁, h⟩))
  have hsA1 : 1 ≤ sA := by rw [← ha_cnt1]; exact Multiset.count_pos.mpr ha1
  rcases hside with ⟨hb0, hc2, hWle3⟩ | ⟨hc0, hb2, hVle3⟩
  · have hsB0 : sB = 0 := by rw [← hb_cnt1]; exact Multiset.count_eq_zero.mpr hb0
    have hsC2 : 2 ≤ sC := by rw [← hc_cnt1]; exact hc2
    have hb_eq0 : b = W₁ ::ₘ W₂ ::ₘ (Lb2 : Multiset ℕ) := by
      rw [hb_eq, hsB0, Multiset.replicate_zero, add_zero]
    have hW2e : W₂ = 3 := h4_r1_h2_W2_eq3 hb_eq0 hW23 hW21 hWle3
    subst hW2e
    exact h4_sub3_W3_top hb_all.1 hc_all.1 hq4 hqp hp7 hd_eq ha_eq hbc_card hb_eq0 hc_eq
      hsb2 hsc2 hLb2_p hLc2_p hW21 hV23 hV21 hWV7 hsC2 hsA1 hLb2_ne hLc2_ne
      hnot_c1_b hnot_c1_c hnot_sp1 ho2
  · have hsC0 : sC = 0 := by rw [← hc_cnt1]; exact Multiset.count_eq_zero.mpr hc0
    have hsB2 : 2 ≤ sB := by rw [← hb_cnt1]; exact hb2
    have hc_eq0 : c = V₁ ::ₘ V₂ ::ₘ (Lc2 : Multiset ℕ) := by
      rw [hc_eq, hsC0, Multiset.replicate_zero, add_zero]
    have hV2e : V₂ = 3 := h4_r1_h2_W2_eq3 hc_eq0 hV23 hV21 hVle3
    subst hV2e
    exact realizable_swap_bc (h4_sub3_W3_top hc_all.1 hb_all.1 hq4 hqp hp7 hd_eq ha_eq (by omega)
      hc_eq0 hb_eq hsc2 hsb2 hLc2_p hLb2_p hV21 hW23 hW21 (by omega) hsB2 hsA1
      hLc2_ne hLb2_ne hnot_c1_c hnot_c1_b (fun h => hnot_sp1 ⟨h.2, h.1⟩)
      (fun h => ho2 (ortho2_swap_bc h)))

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1.solution_impl
