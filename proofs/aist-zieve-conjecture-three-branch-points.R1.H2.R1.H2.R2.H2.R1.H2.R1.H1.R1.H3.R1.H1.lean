import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1

-- Higher-genus h = 1 Zieve conjecture (r2(a) = 3, 2 notin a, 2 <= a.count 3)
-- Credit: @pokemonlover1234
--
-- Complete zero-IVT, zero-base-map proof of H1.R1.H3.R1.H1 (a = {p, 3, 3, 1^sA}, p >= 4).
-- Uses Triangle3Tree (T2, T3 of face degree 3), Chain2Hub (M0 = HasR1Edge(p) or ({3},{3},{3}),
-- M1 = TwoEdges, M2 = EdgeAt of face degree 3), the top-4 sum inequality for sB + sC <= 2,
-- and explicit singleton/3-element OrthoBowTie and Ortho2 contradictions.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1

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

private lemma exists_sorted_list (M : Multiset ℕ) :
    ∃ L : List ℕ, (L : Multiset ℕ) = M ∧ L.Pairwise (· ≤ ·) := by
  refine ⟨M.sort (· ≤ ·), Multiset.sort_eq M (· ≤ ·), Multiset.pairwise_sort M (· ≤ ·)⟩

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

-- ============================================================================
-- Section 1: Structural Decompositions and Universal Constructive Primitives
-- ============================================================================

private lemma filter_ge2_replicate_one (s : ℕ) :
    (Multiset.replicate s 1).filter (2 ≤ ·) = 0 := by
  ext x
  simp only [Multiset.count_filter, Multiset.count_replicate, Multiset.count_zero]
  split_ifs <;> omega

private lemma h1_decomp_a {d : ℕ} {a b c : Multiset ℕ}
    (ha : Branch d a) (_hb : Branch d b) (_hc : Branch d c)
    (hr2a : (a.filter (2 ≤ ·)).card = 3)
    (hr2b : 3 ≤ (b.filter (2 ≤ ·)).card) (hr2c : 3 ≤ (c.filter (2 ≤ ·)).card)
    (hcards : a.card + b.card + c.card = d)
    (hboth1 : (1 ∈ a ∧ 1 ∈ b) ∨ (1 ∈ a ∧ 1 ∈ c) ∨ (1 ∈ b ∧ 1 ∈ c))
    (h2not : 2 ∉ a) (hc3 : 2 ≤ a.count 3) :
    ∃ (p sA : ℕ), 4 ≤ p ∧
      a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      p + 6 + sA = d ∧ a.count 1 = sA ∧ b.card + c.card = p + 3 := by
  have ha_pos : ∀ x ∈ a, 1 ≤ x := fun x hx => ha.1 x hx
  have h1a : a = a.filter (2 ≤ ·) + Multiset.replicate (a.count 1) 1 := by
    ext x
    simp only [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : a.count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by have := ha_pos 0 h; omega)
      simp [h0]
    · by_cases hx1 : x = 1
      · subst hx1; simp
      · have hx2 : 2 ≤ x := by omega
        simp [hx2, show (1 : ℕ) ≠ x by omega]
  set F := a.filter (2 ≤ ·)
  have hF3 : 2 ≤ F.count 3 := by
    rw [Multiset.count_filter]; simp [hc3]
  have h3_in_F : 3 ∈ F := Multiset.count_pos.mp (by omega)
  set F1 := F.erase 3
  have hF_eq1 : F = 3 ::ₘ F1 := (Multiset.cons_erase h3_in_F).symm
  have h3_in_F1 : 3 ∈ F1 := by
    have hcnt : F1.count 3 = F.count 3 - 1 := Multiset.count_erase_self 3 F
    exact Multiset.count_pos.mp (by omega)
  set F2 := F1.erase 3
  have hF1_eq : F1 = 3 ::ₘ F2 := (Multiset.cons_erase h3_in_F1).symm
  have hF2_card : F2.card = 1 := by
    have h1 : F.card = 3 := hr2a
    rw [hF_eq1, hF1_eq, Multiset.card_cons, Multiset.card_cons] at h1; omega
  rcases Multiset.card_eq_one.mp hF2_card with ⟨p, hp_eq⟩
  have hF_eq : F = p ::ₘ 3 ::ₘ 3 ::ₘ 0 := by
    rw [hF_eq1, hF1_eq, hp_eq]
    ext x
    simp only [Multiset.count_cons, Multiset.count_singleton, Multiset.count_zero]
    split_ifs <;> omega
  have hp_in_F : p ∈ F := by rw [hF_eq]; exact Multiset.mem_cons_self _ _
  have hp_ge2 : 2 ≤ p := (Multiset.mem_filter.mp hp_in_F).2
  have hp_in_a : p ∈ a := (Multiset.mem_filter.mp hp_in_F).1
  have hp_ge3 : 3 ≤ p := by
    by_contra hlt; have : p = 2 := by omega
    subst this; exact h2not hp_in_a
  set sA := a.count 1
  have ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1 := by
    rw [h1a, hF_eq]; simp
  have ha_sum : p + 6 + sA = d := by
    have hs := ha.2.1; rw [ha_eq] at hs; simp at hs; omega
  have ha_card : a.card = 3 + sA := by rw [ha_eq]; simp; omega
  have hbc_card : b.card + c.card = p + 3 := by omega
  have hb_card3 : 3 ≤ b.card := le_trans hr2b (Multiset.card_le_card (Multiset.filter_le _ b))
  have hc_card3 : 3 ≤ c.card := le_trans hr2c (Multiset.card_le_card (Multiset.filter_le _ c))
  have hbc_ge7 : 7 ≤ b.card + c.card := by
    have h1b_or_1c : 1 ∈ b ∨ 1 ∈ c := by rcases hboth1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> tauto
    rcases h1b_or_1c with h1b | h1c
    · have hle : 1 ::ₘ b.filter (2 ≤ ·) ≤ b := by
        rw [Multiset.le_iff_count]; intro x
        by_cases hx1 : x = 1
        · subst hx1; rw [Multiset.count_cons_self, Multiset.count_filter]
          have := Multiset.count_pos.mpr h1b; simp; omega
        · rw [Multiset.count_cons_of_ne hx1, Multiset.count_filter]
          split_ifs <;> omega
      have := Multiset.card_le_card hle; simp at this; omega
    · have hle : 1 ::ₘ c.filter (2 ≤ ·) ≤ c := by
        rw [Multiset.le_iff_count]; intro x
        by_cases hx1 : x = 1
        · subst hx1; rw [Multiset.count_cons_self, Multiset.count_filter]
          have := Multiset.count_pos.mpr h1c; simp; omega
        · rw [Multiset.count_cons_of_ne hx1, Multiset.count_filter]
          split_ifs <;> omega
      have := Multiset.card_le_card hle; simp at this; omega
  exact ⟨p, sA, by omega, ha_eq, ha_sum, rfl, hbc_card⟩

private lemma list_sum_ge_two_mul {L : List ℕ} (h2 : ∀ x ∈ L, 2 ≤ x) : 2 * L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha := h2 a List.mem_cons_self
    have htl := ih (fun x hx => h2 x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.sum_cons]; omega

private lemma h1_top4_sum_bound {d p sA W₁ W₂ sB V₁ V₂ sC : ℕ} {Lb Lc : List ℕ}
    (hd_eq : p + 6 + sA = d)
    (hLb2 : ∀ x ∈ Lb, 2 ≤ x) (hLc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hbc_card : Lb.length + sB + Lc.length + sC + 4 = p + 3)
    (hbsum : W₁ + W₂ + Lb.sum + sB = d)
    (hcsum : V₁ + V₂ + Lc.sum + sC = d) :
    W₁ + W₂ + V₁ + V₂ ≤ 14 + 2 * sA + sB + sC := by
  have h1 := list_sum_ge_two_mul hLb2
  have h2 := list_sum_ge_two_mul hLc2
  clear * - h1 h2 hd_eq hbc_card hbsum hcsum; omega

/-- Unconditional 3-branch star `HasMultiTreeEdgeAt d {d} {v₂, y₁, y₂} d v₂` (zero `1`s needed!). -/
private lemma edgeAt_star3_B {v₂ y₁ y₂ : ℕ} (hv₂ : 1 ≤ v₂) (hy₁ : 1 ≤ y₁) (hy₂ : 1 ≤ y₂) :
    HasMultiTreeEdgeAt (v₂ + y₁ + y₂) {v₂ + y₁ + y₂} (v₂ ::ₘ ({y₁, y₂} : Multiset ℕ)) (v₂ + y₁ + y₂) v₂ := by
  have hbase : HasMultiTreeEdgeAt (1 + y₁ + y₂) {1 + y₁ + y₂} (1 ::ₘ ({y₁, y₂} : Multiset ℕ)) (1 + y₁ + y₂) 1 := by
    have hsym : HasMultiTreeEdgeAt (1 + y₁ + y₂) (1 ::ₘ ({y₁, y₂} : Multiset ℕ)) ((1 + y₁ + y₂) ::ₘ 0) 1 (1 + y₁ + y₂) := by
      apply edgeAt_of_w_eq_one_no1 (d := 1 + y₁ + y₂) (v := 1 + y₁ + y₂) (b_rem := {y₁, y₂}) (c_rem := 0)
      · omega
      · simp
      · intro x hx; simp at hx
        rcases hx with rfl | rfl <;> omega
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

private lemma edgeAt_star3_C {w₂ x₁ x₂ : ℕ} (hw₂ : 1 ≤ w₂) (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂) :
    HasMultiTreeEdgeAt (w₂ + x₁ + x₂) (w₂ ::ₘ ({x₁, x₂} : Multiset ℕ)) {w₂ + x₁ + x₂} w₂ (w₂ + x₁ + x₂) :=
  edgeAt_symm (edgeAt_star3_B hw₂ hx₁ hx₂)

/-- Constructive Primitive 1: `Triangle3Tree` with `T2, T3` of face degree `3` (`W₃ ≥ 3, V₃ ≥ 3`)
    and `1 ∈ Lb₃ ∨ 1 ∈ Lc₃` (arbitrary pairing of hubs `(hW₁, hV₁), (hW₂, hV₂)`). -/
private lemma h1_tri_f3 {d p sA hW₁ hW₂ W₃ hV₁ hV₂ V₃ w₂₁ v₂₁ w₂₃ v₂₃ w₃₁ v₃₁ w₃₂ v₃₂ d₃ : ℕ}
    {Lb₃ Lc₃ : Multiset ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 6 + sA = d)
    (hLb_pos : ∀ x ∈ Lb₃, 0 < x) (hLc_pos : ∀ y ∈ Lc₃, 0 < y)
    (hbc_card : Lb₃.card + Lc₃.card + 3 = p)
    (hbsum : hW₁ + hW₂ + W₃ + Lb₃.sum = d) (hcsum : hV₁ + hV₂ + V₃ + Lc₃.sum = d)
    (h1in : 1 ∈ Lb₃ ∨ 1 ∈ Lc₃)
    (hw21 : 1 ≤ w₂₁) (hv21 : 1 ≤ v₂₁) (hw23 : 1 ≤ w₂₃) (hv23 : 1 ≤ v₂₃)
    (hwv21 : 3 ≤ w₂₁ + v₂₁) (hwv23 : 3 ≤ w₂₃ + v₂₃)
    (h2w : w₂₁ + w₂₃ = 3) (h2v : v₂₁ + v₂₃ = 3) (h2ne : w₂₁ ≠ v₂₁)
    (hw31 : 1 ≤ w₃₁) (hv31 : 1 ≤ v₃₁) (hw32 : 1 ≤ w₃₂) (hv32 : 1 ≤ v₃₂)
    (hwv31 : 3 ≤ w₃₁ + v₃₁) (hwv32 : 3 ≤ w₃₂ + v₃₂)
    (h3w : w₃₂ + w₃₁ = d₃) (h3v : v₃₂ + v₃₁ = d₃) (h3ne : w₃₂ ≠ v₃₂)
    (hd3_le : d₃ ≤ 3 + sA)
    (hW3_eq : w₂₃ + w₃₂ = W₃) (hV3_eq : v₂₃ + v₃₂ = V₃)
    (hw21_lt : w₂₁ < hW₁) (hv21_lt : v₂₁ < hV₁) (hw31_lt : w₃₁ < hW₂) (hv31_lt : v₃₁ < hV₂)
    (hwv12 : 3 ≤ (hW₁ - w₂₁) + (hV₁ - v₂₁)) (hwv13 : 3 ≤ (hW₂ - w₃₁) + (hV₂ - v₃₁)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = hW₁ ::ₘ W₃ ::ₘ hW₂ ::ₘ Lb₃ ∧
      fullCycleType z = hV₁ ::ₘ V₃ ::ₘ hV₂ ::ₘ Lc₃ ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set d₁ := d - 3 - d₃
  have hd_sum : d₁ + 3 + d₃ = d := by clear * - hd_eq hd3_le hp4; omega
  have ht₁ : HasMultiTreeTwoEdges d₁ ((hW₁ - w₂₁) ::ₘ (hW₂ - w₃₁) ::ₘ Lb₃)
      ((hV₁ - v₂₁) ::ₘ (hV₂ - v₃₁) ::ₘ Lc₃) (hW₁ - w₂₁) (hV₁ - v₂₁) (hW₂ - w₃₁) (hV₂ - v₃₁) :=
    universal_multiTree_twoEdges d₁ (by omega) (by omega) (by omega) (by omega) hwv12 hwv13
      hLb_pos hLc_pos
      (by clear * - hbsum hd_sum h2w h3w hW3_eq hw21_lt hw31_lt; omega)
      (by clear * - hcsum hd_sum h2v h3v hV3_eq hv21_lt hv31_lt; omega)
      (by clear * - hbc_card hd_eq hd3_le hd_sum hp4; omega) h1in
  have ht₂ : HasMultiTreeTwoEdges 3 (w₂₁ ::ₘ w₂₃ ::ₘ 0) (v₂₁ ::ₘ v₂₃ ::ₘ 0) w₂₁ v₂₁ w₂₃ v₂₃ := by
    simpa [Multiset.insert_eq_cons] using twoEdges_f3 3 hw21 hv21 hw23 hv23 hwv21 hwv23 h2w h2v h2ne
  have ht₃ : HasMultiTreeTwoEdges d₃ (w₃₂ ::ₘ w₃₁ ::ₘ 0) (v₃₂ ::ₘ v₃₁ ::ₘ 0) w₃₂ v₃₂ w₃₁ v₃₁ := by
    simpa [Multiset.insert_eq_cons] using twoEdges_f3 d₃ hw32 hv32 hw31 hv31 hwv32 hwv31 h3w h3v h3ne
  have hgl := triangle3tree_glue (f₁ := p) (f₂ := 3) (f₃ := 3) (s := sA)
    hbc_card (by simp) (by simp)
    (by clear * - hd_eq hd_sum hd3_le h3w h3v hwv31 hwv32; omega) ht₁ ht₂ ht₃
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, show hW₁ - w₂₁ + w₂₁ = hW₁ by omega, hW3_eq, show w₃₁ + (hW₂ - w₃₁) = hW₂ by omega]; simp
  · rw [hfz, show hV₁ - v₂₁ + v₂₁ = hV₁ by omega, hV3_eq, show v₃₁ + (hV₂ - v₃₁) = hV₂ by omega]; simp

/-- Constructive Primitive 2: `M₀ = ({3}, {3}, {3})` at `(hW, hV)` + `M₂` (face degree `3`) at `(pW, pV)`
    + `M₁ = TwoEdges(p + sA - s₂)` swallowing ALL remaining cycles. -/
private lemma h1_m0_333_core {d p sA hW hV pW pV w₂ v₂ d₂ : ℕ}
    {B₁' B₂' C₁' C₂' : Multiset ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 6 + sA = d)
    (hhW4 : 4 ≤ hW) (hhV4 : 4 ≤ hV) (hhWV9 : 9 ≤ hW + hV)
    (_hw₂1 : 1 ≤ w₂) (hw₂_lt : w₂ < pW) (_hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < pV)
    (hwv₁' : 3 ≤ (pW - w₂) + (pV - v₂))
    (hd₂_lo : 3 ≤ d₂) (hd₂_hi : d₂ ≤ 3 + sA)
    (hB₁p : ∀ x ∈ B₁', 0 < x) (hC₁p : ∀ y ∈ C₁', 0 < y)
    (hcard₁ : B₁'.card + C₁'.card + 3 = p) (hcard₂ : B₂'.card + C₂'.card = 2)
    (hBs : hW + pW + B₁'.sum + B₂'.sum = d) (hCs : hV + pV + C₁'.sum + C₂'.sum = d)
    (hB₂s : w₂ + B₂'.sum = d₂) (hC₂s : v₂ + C₂'.sum = d₂)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂)
    (h1in : 1 ∈ B₁' ∨ 1 ∈ C₁') :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = hW ::ₘ pW ::ₘ (B₁' + B₂') ∧
      fullCycleType z = hV ::ₘ pV ::ₘ (C₁' + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set d₁ := d - 3 - d₂
  have hd_sum : 3 + d₁ + d₂ = d := by clear * - hd_eq hd₂_hi hp4; omega
  have ht₀ : HasR1Edge 3 3 (3 ::ₘ 0) (3 ::ₘ 0) 3 3 :=
    hasR1Edge_universal (h := 1) le_rfl (by omega) le_rfl (by omega) (by omega) (by omega)
      (fun _ h => absurd h (Multiset.notMem_zero _))
      (fun _ h => absurd h (Multiset.notMem_zero _))
      (by simp) (by simp) (by simp)
  have ht₁ : HasMultiTreeTwoEdges d₁ ((hW - 3) ::ₘ (pW - w₂) ::ₘ B₁') ((hV - 3) ::ₘ (pV - v₂) ::ₘ C₁')
      (hW - 3) (hV - 3) (pW - w₂) (pV - v₂) :=
    universal_multiTree_twoEdges d₁ (by omega) (by omega) (by omega) (by omega) (by omega) hwv₁'
      hB₁p hC₁p
      (by clear * - hBs hB₂s hd_sum hhW4 hw₂_lt; omega)
      (by clear * - hCs hC₂s hd_sum hhV4 hv₂_lt; omega)
      (by clear * - hcard₁ hd_eq hd₂_hi hd_sum hp4; omega) h1in
  have hgl := chain2hub_glue (f₀ := 3) (f₁ := p) (f₂ := 3) (s := sA)
    hcard₁ (by omega) (by clear * - hd_eq hd_sum hd₂_lo hd₂_hi hp4; omega) ht₀ ht₁ ht₂
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, Multiset.cons_swap 3 p]
  · rw [hfy, show 3 + (hW - 3) = hW by omega, show pW - w₂ + w₂ = pW by omega]; simp
  · rw [hfz, show 3 + (hV - 3) = hV by omega, show pV - v₂ + v₂ = pV by omega]; simp

/-- Constructive Primitive 3 (THE WORKHORSE OF H1):
    `Chain2Hub(M₀ = HasR1Edge(p), M₁ = twoEdges_f3(d₁), M₂ = EdgeAt(d₂))`!
    Notice `HasR1Edge(p)` is 100% UNCONDITIONAL for ALL `d₀ ≥ p` (ZERO `1`s needed, ZERO gcd needed!). -/
private lemma h1_ch_m0p_core {d p sA hW hV pW pV w₁ v₁ w₁' v₁' w₂ v₂ d₁ d₂ : ℕ}
    {B₀' B₂' C₀' C₂' : Multiset ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 6 + sA = d)
    (hB₀p : ∀ x ∈ B₀', 1 ≤ x) (hC₀p : ∀ y ∈ C₀', 1 ≤ y)
    (hcard₀ : B₀'.card + C₀'.card + 3 = p) (hcard₂ : B₂'.card + C₂'.card = 2)
    (hBs : hW + pW + B₀'.sum + B₂'.sum = d) (hCs : hV + pV + C₀'.sum + C₂'.sum = d)
    (hw₁ : 1 ≤ w₁) (hv₁ : 1 ≤ v₁) (hw₁' : 1 ≤ w₁') (hv₁' : 1 ≤ v₁')
    (hwv₁ : 3 ≤ w₁ + v₁) (hwv₁' : 3 ≤ w₁' + v₁')
    (hd₁w : w₁ + w₁' = d₁) (hd₁v : v₁ + v₁' = d₁) (h1ne : w₁ ≠ v₁)
    (_hw₂ : 1 ≤ w₂) (_hv₂ : 1 ≤ v₂) (hpW_eq : w₁' + w₂ = pW) (hpV_eq : v₁' + v₂ = pV)
    (hB₂s : w₂ + B₂'.sum = d₂) (hC₂s : v₂ + C₂'.sum = d₂)
    (hd₂_lo : 3 ≤ d₂) (hd12_le : d₁ + d₂ ≤ 6 + sA)
    (hw₁_lt : w₁ < hW) (hv₁_lt : v₁ < hV) (hwv₀ : 3 ≤ (hW - w₁) + (hV - v₁))
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = hW ::ₘ pW ::ₘ (B₀' + B₂') ∧
      fullCycleType z = hV ::ₘ pV ::ₘ (C₀' + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set d₀ := d - d₁ - d₂
  have hd₁_lo : 3 ≤ d₁ := by omega
  have hd_sum : d₀ + d₁ + d₂ = d := by clear * - hd_eq hd12_le hp4; omega
  have hd₀_ge : p ≤ d₀ := by clear * - hd_eq hd12_le hd_sum; omega
  have ht₀ : HasR1Edge d₀ p ((hW - w₁) ::ₘ B₀') ((hV - v₁) ::ₘ C₀') (hW - w₁) (hV - v₁) :=
    hasR1Edge_universal (h := 1) le_rfl (by omega) hd₀_ge (by omega) (by omega) hwv₀ hB₀p hC₀p
      (by clear * - hBs hB₂s hd_sum hd₁w hpW_eq hw₁_lt; omega)
      (by clear * - hCs hC₂s hd_sum hd₁v hpV_eq hv₁_lt; omega)
      (by simp only [Multiset.card_cons]; clear * - hcard₀; omega)
  have ht₁ : HasMultiTreeTwoEdges d₁ (w₁ ::ₘ w₁' ::ₘ 0) (v₁ ::ₘ v₁' ::ₘ 0) w₁ v₁ w₁' v₁' := by
    simpa [Multiset.insert_eq_cons] using twoEdges_f3 d₁ hw₁ hv₁ hw₁' hv₁' hwv₁ hwv₁' hd₁w hd₁v h1ne
  have hgl := chain2hub_glue (f₀ := p) (f₁ := 3) (f₂ := 3) (s := sA)
    (by simp) (by omega) (by clear * - hd_eq hd_sum hd₀_ge hd₁_lo hd₂_lo; omega) ht₀ ht₁ ht₂
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, show hW - w₁ + w₁ = hW by omega, hpW_eq]; simp
  · rw [hfz, show hV - v₁ + v₁ = hV by omega, hpV_eq]; simp

-- ============================================================================
-- Section 2: Explicit OrthoBowTie and Ortho2 Contradiction Lemmas
-- ============================================================================

private def Ortho2Pred (d : ℕ) (a b c : Multiset ℕ) : Prop :=
  let T : Multiset _ := {a, b, c}
  ∃ X Y Z : Multiset ℕ, {X, Y, Z} = T ∧ ∃ p ∈ X, 2 ≤ p ∧ ∃ W ∈ Y, 2 ≤ W ∧ ∃ s ≤ Y.count 1, ∃ h1 ≤ 1, ∃ c2 ≤ Z, 1 ≤ c2.card ∧ c2.card < Z.card ∧
   let f2 := Y.card - 1 - s + c2.card + 2 * (1 - h1); let sb := d - W - s;
   f2 < p ∧ sb + 1 ≤ c2.sum ∧ c2.sum + 1 ≤ sb + W ∧ f2 ≤ c2.sum ∧ c2.sum ≤ f2 + X.count 1 ∧
   (h1 = 0 ∨ s < Y.count 1 ∨ c2.sum = sb + 1 ∨ 1 ∈ c2) ∧ (h1 = 1 ∨ p = f2 + 1 ∨ c2.sum < f2 + X.count 1 ∨ 1 ∈ Z - c2)

private def OrthoBTPred (d : ℕ) (a b c : Multiset ℕ) : Prop :=
  let T : Multiset _ := {a, b, c}
  ∃ A B C B1 : Multiset ℕ, {A, B, C} = T ∧ B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
   ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
   f1 + 1 + e1 + s = B1.sum ∧ g2 + 1 + e2 + t = d - B1.sum ∧ B1.card + C.card = f1 + 1 + e2 + t ∧
   ∃ b1 b2 k1 k2, 1 + e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1 + e1 ≤ k1 ∧ 2 ≤ k2 ∧
   let sub (X : Multiset ℕ) f x y e r := (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X;
   let ok (M : Multiset ℕ) f x y e r := M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
    if e = 0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w + y
    else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
   sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1 - t) ∧ ok (B - B1) g2 b1 b2 e2 (A.count 1 - s)

private lemma triple_eq_bca {α : Type*} (a b c : α) : ({b, c, a} : Multiset α) = {a, b, c} := by
  simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]
  rw [Multiset.cons_swap c a, Multiset.cons_swap b a]

private lemma triple_eq_acb {α : Type*} (a b c : α) : ({a, c, b} : Multiset α) = {a, b, c} := by
  simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]
  rw [Multiset.cons_swap c b]

private lemma ortho2_swap_bc {d : ℕ} {a b c : Multiset ℕ} (h : Ortho2Pred d a c b) : Ortho2Pred d a b c := by
  rcases h with ⟨X, Y, Z, heq, rest⟩
  exact ⟨X, Y, Z, heq.trans (triple_eq_acb a b c), rest⟩

private lemma orthoBT_swap_bc {d : ℕ} {a b c : Multiset ℕ} (h : OrthoBTPred d a c b) : OrthoBTPred d a b c := by
  rcases h with ⟨A, B, C, B1, heq, rest⟩
  exact ⟨A, B, C, B1, heq.trans (triple_eq_acb a b c), rest⟩

/-- Helper: `{x, y} + replicate r 1 ≤ M` when `M = x ::ₘ y ::ₘ (R + replicate s 1)` and `r ≤ s`. -/
private lemma pair_add_rep_le {x y r s : ℕ} {R : Multiset ℕ} (hrs : r ≤ s) :
    ({x, y} : Multiset ℕ) + Multiset.replicate r 1 ≤ x ::ₘ y ::ₘ (R + Multiset.replicate s 1) := by
  rw [Multiset.le_iff_count]; intro k
  simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons, Multiset.count_singleton,
    Multiset.count_replicate]
  split_ifs <;> omega

/-- Helper: `{x, y, z} + replicate r 1 ≤ M` when `M = x ::ₘ y ::ₘ z ::ₘ (R + replicate s 1)` and `r ≤ s`. -/
private lemma triple_add_rep_le {x y z r s : ℕ} {R : Multiset ℕ} (hrs : r ≤ s) :
    ({x, y, z} : Multiset ℕ) + Multiset.replicate r 1 ≤ x ::ₘ y ::ₘ z ::ₘ (R + Multiset.replicate s 1) := by
  rw [Multiset.le_iff_count]; intro k
  simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons, Multiset.count_singleton,
    Multiset.count_replicate]
  split_ifs <;> omega

/-- Contradiction 1 (`h1_bt_sing0`): Singleton `B1 = {V}` with `A = b, B = c, C = a, e1 = 0, e2 = 1, s = 1, t = 4 + sA - V`. -/
private lemma h1_bt_sing0 {d p sA W₁ W₂ sB V : ℕ} {a b c B_rem C_rem : Multiset ℕ}
    (hbt : ¬ OrthoBTPred d a b c)
    (hp4 : 4 ≤ p) (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1) (ha_cnt1 : a.count 1 = sA)
    (hd_eq : p + 6 + sA = d)
    (hb_eq : b = W₁ ::ₘ W₂ ::ₘ (B_rem + Multiset.replicate sB 1)) (hb_cnt1 : b.count 1 = sB)
    (hc_eq : c = V ::ₘ C_rem) (hC_ne : 1 ≤ C_rem.card)
    (hW2 : 3 ≤ W₂) (hsB1 : 1 ≤ sB)
    (hV4 : 4 ≤ V) (hV_hi : V ≤ 4 + sA) (hVW1 : V ≤ W₁)
    (h1_ok : 1 ∈ C_rem ∨ 2 ≤ sB)
    (h3_ok : (∃ w ∈ C_rem, 3 ≤ w) ∨ (V + 1 ≤ W₁ ∧ 4 ≤ W₂))
    (h22_ok : W₁ = V ∧ W₂ = 3 → 2 ≤ (C_rem.filter (3 ≤ ·)).card ∨ ∃ w ∈ C_rem, 5 ≤ w) :
    False := by
  apply hbt
  refine ⟨b, c, a, {V}, triple_eq_bca a b c, ?_, by simp, ?_,
    0, Nat.zero_le _, 1, le_rfl, 1, by omega, 4 + sA - V, by omega,
    V - 2, by omega, p, by omega, ?_, ?_, ?_,
    W₁ - (V - 2), W₂ - 1, 2, 2, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rw [hc_eq]; exact Multiset.singleton_le.mpr (Multiset.mem_cons_self V C_rem)
  · rw [hc_eq]; simp; omega
  · simp; omega
  · simp; omega
  · rw [ha_eq]; simp; omega
  · dsimp only; simp only [↓reduceIte]
    rw [show V - 2 + (W₁ - (V - 2)) = W₁ by omega, show W₂ - 1 + 1 = W₂ by omega, hb_eq]
    exact pair_add_rep_le hsB1
  · dsimp only; simp only [one_ne_zero, ↓reduceIte]
    rw [ha_eq]
    have h1 := triple_add_rep_le (x := p) (y := 3) (z := 3) (r := 4 + sA - V) (s := sA) (R := 0) (by omega)
    simpa using h1
  · left; simp
  · right
    have hc_sub : c - {V} = C_rem := by rw [hc_eq, ← Multiset.singleton_add, add_tsub_cancel_left]
    rw [hc_sub]
    refine ⟨?_, ?_⟩
    · rcases h1_ok with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by omega))
    · simp only [one_ne_zero, ↓reduceIte]
      refine ⟨?_, fun ⟨h1, h2⟩ => h22_ok ⟨by omega, by omega⟩⟩
      rcases h3_ok with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by omega⟩

/-- Contradiction 2 (`h1_bt_sing1`): Singleton `B1 = {V}` with `A = b, B = c, C = a, e1 = 1, e2 = 1, s = 0, t = 4 + sA - V` (ZERO `1`s needed in `b`!). -/
private lemma h1_bt_sing1 {d p sA X₁ X₂ V : ℕ} {a b c B_rem C_rem : Multiset ℕ}
    (hbt : ¬ OrthoBTPred d a b c)
    (hp4 : 4 ≤ p) (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1) (ha_cnt1 : a.count 1 = sA)
    (hd_eq : p + 6 + sA = d)
    (hb_eq : b = (V - 2) ::ₘ X₁ ::ₘ X₂ ::ₘ B_rem)
    (hc_eq : c = V ::ₘ C_rem) (hC_ne : 1 ≤ C_rem.card)
    (hX1 : 3 ≤ X₁) (hX2 : 3 ≤ X₂)
    (hV4 : 4 ≤ V) (hV_hi : V ≤ 4 + sA) (h1C : 1 ∈ C_rem)
    (h3_ok : (∃ w ∈ C_rem, 3 ≤ w) ∨ (4 ≤ X₁ ∧ 4 ≤ X₂))
    (h22_ok : X₁ = 3 ∧ X₂ = 3 → 2 ≤ (C_rem.filter (3 ≤ ·)).card ∨ ∃ w ∈ C_rem, 5 ≤ w) :
    False := by
  apply hbt
  refine ⟨b, c, a, {V}, triple_eq_bca a b c, ?_, by simp, ?_,
    1, le_rfl, 1, le_rfl, 0, Nat.zero_le _, 4 + sA - V, by omega,
    V - 2, by omega, p, by omega, ?_, ?_, ?_,
    X₁ - 1, X₂ - 1, 2, 2, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rw [hc_eq]; exact Multiset.singleton_le.mpr (Multiset.mem_cons_self V C_rem)
  · rw [hc_eq]; simp; omega
  · simp; omega
  · simp; omega
  · rw [ha_eq]; simp; omega
  · dsimp only; simp only [one_ne_zero, ↓reduceIte, Multiset.replicate_zero, add_zero]
    rw [show X₁ - 1 + 1 = X₁ by omega, show X₂ - 1 + 1 = X₂ by omega, hb_eq]
    simp
  · dsimp only; simp only [one_ne_zero, ↓reduceIte]
    rw [ha_eq]
    have h1 := triple_add_rep_le (x := p) (y := 3) (z := 3) (r := 4 + sA - V) (s := sA) (R := 0) (by omega)
    simpa using h1
  · left; simp
  · right
    have hc_sub : c - {V} = C_rem := by rw [hc_eq, ← Multiset.singleton_add, add_tsub_cancel_left]
    rw [hc_sub]
    refine ⟨Or.inl h1C, ?_⟩
    simp only [one_ne_zero, ↓reduceIte]
    refine ⟨?_, fun ⟨h1, h2⟩ => h22_ok ⟨by omega, by omega⟩⟩
    rcases h3_ok with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega⟩

/-- Contradiction 3 (`h1_bt_csing11`): Complement singleton `B1 = b - {W}` with `A = a, B = b, C = c, e1 = 1, e2 = 1, s = 4 + sA - W, t = 0` (ZERO `1`s needed in `b`!). -/
private lemma h1_bt_csing11 {d p sA W Y₁ Y₂ : ℕ} {a b c B_rem C_rem : Multiset ℕ}
    (hbt : ¬ OrthoBTPred d a b c)
    (hp4 : 4 ≤ p) (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1) (ha_cnt1 : a.count 1 = sA)
    (hd_eq : p + 6 + sA = d) (hbc_card : b.card + c.card = p + 3)
    (hb_eq : b = W ::ₘ B_rem) (hB_ne : 1 ≤ B_rem.card) (hB_sum : b.sum = d)
    (hc_eq : c = (W - 2) ::ₘ Y₁ ::ₘ Y₂ ::ₘ C_rem) (hsC1 : 1 ≤ c.count 1)
    (hY1 : 3 ≤ Y₁) (hY2 : 3 ≤ Y₂) (hW4 : 4 ≤ W) (hW_hi : W ≤ 4 + sA)
    (h3_ok : (∃ w ∈ B_rem, 3 ≤ w) ∨ (4 ≤ Y₁ ∧ 4 ≤ Y₂))
    (h22_ok : Y₁ = 3 ∧ Y₂ = 3 → 2 ≤ (B_rem.filter (3 ≤ ·)).card ∨ ∃ w ∈ B_rem, 5 ≤ w) :
    False := by
  apply hbt
  have hB_rem_sum : B_rem.sum = d - W := by
    have := hB_sum; rw [hb_eq, Multiset.sum_cons] at this; omega
  have hB_rem_le : B_rem ≤ b := by rw [hb_eq]; exact Multiset.le_cons_self B_rem W
  have hB_sub : b - B_rem = {W} := by rw [hb_eq, ← Multiset.singleton_add, add_tsub_cancel_right]
  refine ⟨a, b, c, B_rem, rfl, hB_rem_le, hB_ne, by rw [hb_eq]; simp,
    1, le_rfl, 1, le_rfl, 4 + sA - W, by omega, 0, Nat.zero_le _,
    p, by omega, W - 2, by omega, ?_, ?_, ?_,
    2, 2, Y₁ - 1, Y₂ - 1, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · have : B_rem.card + 1 = b.card := by rw [hb_eq]; simp
    omega
  · dsimp only; simp only [one_ne_zero, ↓reduceIte]
    rw [ha_eq]
    have h1 := triple_add_rep_le (x := p) (y := 3) (z := 3) (r := 4 + sA - W) (s := sA) (R := 0) (by omega)
    simpa using h1
  · dsimp only; simp only [one_ne_zero, ↓reduceIte, Multiset.replicate_zero, add_zero]
    rw [show Y₁ - 1 + 1 = Y₁ by omega, show Y₂ - 1 + 1 = Y₂ by omega, hc_eq]
    simp
  · right
    refine ⟨Or.inr (Or.inl (by omega)), ?_⟩
    simp only [one_ne_zero, ↓reduceIte]
    refine ⟨?_, fun ⟨h1, h2⟩ => h22_ok ⟨by omega, by omega⟩⟩
    rcases h3_ok with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega⟩
  · left; rw [hB_sub]; simp

/-- Contradiction 4 (`h1_bt_33_gen`): `A = a, B = b, C = c, B1 = b - {3, 3}, e1 = 0, e2 = 0, s = sA, t = 1`.
    Kills EVERY triple with `{3, 3} ≤ b, V₁ ≥ 5, V₂ ≥ 3, sC ≥ 1, (sB ≥ 1 ∨ sC ≥ 2 ∨ V₁ = 5)`,
    and `∃ w ∈ b - {3, 3}, 2 ≤ w ∧ 5 ≤ w + (V₂ - 1)`! -/
private lemma h1_bt_33_gen {d p sA V₁ V₂ sC : ℕ} {a b c B_rem C_rem : Multiset ℕ}
    (hbt : ¬ OrthoBTPred d a b c)
    (hp4 : 4 ≤ p) (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1) (ha_cnt1 : a.count 1 = sA)
    (hd_eq : p + 6 + sA = d) (hbc_card : b.card + c.card = p + 3)
    (hb_eq : b = 3 ::ₘ 3 ::ₘ B_rem) (hB_ne : 1 ≤ B_rem.card) (hB_sum : b.sum = d)
    (hc_eq : c = V₁ ::ₘ V₂ ::ₘ (C_rem + Multiset.replicate sC 1)) (hc_cnt1 : c.count 1 = sC)
    (hV1 : 5 ≤ V₁) (hV2 : 3 ≤ V₂) (hsC1 : 1 ≤ sC)
    (h1_ok : 1 ∈ B_rem ∨ 2 ≤ sC ∨ V₁ = 5)
    (hw_ok : ∃ w ∈ B_rem, 2 ≤ w ∧ 5 ≤ w + (V₂ - 1)) :
    False := by
  apply hbt
  have hB_rem_sum : B_rem.sum = d - 6 := by
    have := hB_sum; rw [hb_eq, Multiset.sum_cons, Multiset.sum_cons] at this; omega
  have hB_rem_le : B_rem ≤ b := by
    rw [hb_eq]; exact le_trans (Multiset.le_cons_self B_rem 3) (Multiset.le_cons_self _ 3)
  have hB_sub : b - B_rem = {3, 3} := by
    rw [hb_eq, show (3 ::ₘ 3 ::ₘ B_rem) = ({3, 3} : Multiset ℕ) + B_rem by
      ext x; simp [Multiset.count_cons]]
    exact add_tsub_cancel_right _ _
  refine ⟨a, b, c, B_rem, rfl, hB_rem_le, hB_ne, by rw [hb_eq]; simp,
    0, Nat.zero_le _, 0, Nat.zero_le _, sA, by omega, 1, by omega,
    p - 1, by omega, 4, by omega, ?_, ?_, ?_,
    1, 2, V₁ - 4, V₂ - 1, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · have : B_rem.card + 2 = b.card := by rw [hb_eq]; simp
    omega
  · dsimp only; simp only [↓reduceIte]
    rw [show p - 1 + 1 = p by omega, ha_eq]
    have h1 := pair_add_rep_le (x := p) (y := 3) (r := sA) (s := sA) (R := {3}) le_rfl
    have h2 : p ::ₘ 3 ::ₘ ({3} + Multiset.replicate sA 1) = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1 := by
      rw [Multiset.singleton_add]
    rwa [h2] at h1
  · dsimp only; simp only [↓reduceIte]
    rw [show 4 + (V₁ - 4) = V₁ by omega, show V₂ - 1 + 1 = V₂ by omega, hc_eq]
    exact pair_add_rep_le hsC1
  · right
    refine ⟨?_, ?_⟩
    · rcases h1_ok with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr ⟨rfl, by omega⟩)
    · simp only [↓reduceIte]; exact ⟨by omega, hw_ok⟩
  · right
    rw [hB_sub]
    refine ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
    simp only [↓reduceIte]
    exact ⟨by omega, ⟨3, by simp, by omega, by omega⟩⟩

/-- Contradiction 7 (`h1_bt_322_gen`): `A = a, B = b, C = c, B1 = b - {3, 2, 2}, e1 = 0, e2 = 0, s = sA - 1, t = 0`. -/
private lemma h1_bt_322_gen {d p sA V₁ V₂ : ℕ} {a b c B_rem C_rem : Multiset ℕ}
    (hbt : ¬ OrthoBTPred d a b c)
    (hp4 : 4 ≤ p) (hsA1 : 1 ≤ sA)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1) (ha_cnt1 : a.count 1 = sA)
    (hd_eq : p + 6 + sA = d) (hbc_card : b.card + c.card = p + 3)
    (hb_eq : b = 3 ::ₘ 2 ::ₘ 2 ::ₘ B_rem) (hB_ne : 1 ≤ B_rem.card) (hB_sum : b.sum = d)
    (hc_eq : c = V₁ ::ₘ V₂ ::ₘ C_rem) (hsC1 : 1 ≤ c.count 1)
    (hV1 : 7 ≤ V₁) (hV2 : 4 ≤ V₂) (hw_ok : ∃ w ∈ B_rem, 2 ≤ w) :
    False := by
  apply hbt
  have hB_rem_sum : B_rem.sum = d - 7 := by
    have := hB_sum; rw [hb_eq, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons] at this; omega
  have hB_rem_le : B_rem ≤ b := by
    rw [hb_eq]; exact le_trans (Multiset.le_cons_self _ 2) (le_trans (Multiset.le_cons_self _ 2) (Multiset.le_cons_self _ 3))
  have hB_sub : b - B_rem = {3, 2, 2} := by
    rw [hb_eq, show (3 ::ₘ 2 ::ₘ 2 ::ₘ B_rem) = ({3, 2, 2} : Multiset ℕ) + B_rem by
      ext x; simp [Multiset.count_cons]]
    exact add_tsub_cancel_right _ _
  refine ⟨a, b, c, B_rem, rfl, hB_rem_le, hB_ne, by rw [hb_eq]; simp; omega,
    0, Nat.zero_le _, 0, Nat.zero_le _, sA - 1, by omega, 0, Nat.zero_le _,
    p - 1, by omega, 6, by omega, ?_, ?_, ?_,
    1, 2, V₁ - 6, V₂ - 1, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · have : B_rem.card + 3 = b.card := by rw [hb_eq]; simp
    omega
  · dsimp only; simp only [↓reduceIte]
    rw [show p - 1 + 1 = p by omega, ha_eq]
    have h1 := pair_add_rep_le (x := p) (y := 3) (r := sA - 1) (s := sA) (R := {3}) (by omega)
    have h2 : p ::ₘ 3 ::ₘ ({3} + Multiset.replicate sA 1) = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1 := by
      rw [Multiset.singleton_add]
    rwa [h2] at h1
  · dsimp only; simp only [↓reduceIte, Multiset.replicate_zero, add_zero]
    rw [show 6 + (V₁ - 6) = V₁ by omega, show V₂ - 1 + 1 = V₂ by omega, hc_eq]
    simp
  · right
    refine ⟨Or.inr (Or.inl (by omega)), ?_⟩
    simp only [↓reduceIte]
    rcases hw_ok with ⟨w, hw, hw2⟩
    exact ⟨by omega, ⟨w, hw, hw2, by omega⟩⟩
  · right
    rw [hB_sub]
    refine ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
    simp only [↓reduceIte]
    exact ⟨by omega, ⟨3, by simp, by omega, by omega⟩⟩

/-- Contradiction 8 (`h1_o2_sub`): `Ortho2(X = a, Y = b, Z = c, W = W₁, s = 0, h1 = 1, c2 = c - S)`
    for any submultiset `S ≤ c` with `3 ≤ S.card < c.card`, `4 ≤ S.sum - S.card ≤ 4 + sA`,
    `S.sum ≤ W₁ - 1`, and `(1 ≤ b.count 1 ∨ 1 ∈ c - S)`. -/
private lemma h1_o2_sub {d p sA W₁ : ℕ} {a b c S : Multiset ℕ}
    (ho2 : ¬ Ortho2Pred d a b c)
    (hp4 : 4 ≤ p) (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1) (ha_cnt1 : a.count 1 = sA)
    (hd_eq : p + 6 + sA = d) (hbc_card : b.card + c.card = p + 3)
    (hW1_mem : W₁ ∈ b) (hW1_ge2 : 2 ≤ W₁) (hc_sum : c.sum = d)
    (hS_le : S ≤ c) (hS_lo : 3 ≤ S.card) (hS_lt : S.card < c.card)
    (hS_exc_lo : 4 + S.card ≤ S.sum) (hS_exc_hi : S.sum ≤ 4 + sA + S.card)
    (hS_sum_lt : S.sum + 1 ≤ W₁)
    (h1_ok : 1 ≤ b.count 1 ∨ 1 ∈ c - S) :
    False := by
  apply ho2
  set c2 := c - S
  have hc2_add : c2 + S = c := tsub_add_cancel_of_le hS_le
  have hc2_card : c2.card + S.card = c.card := by
    have := congrArg Multiset.card hc2_add; simpa using this
  have hc2_sum : c2.sum + S.sum = d := by
    have := congrArg Multiset.sum hc2_add; simpa [hc_sum] using this
  have hb_pos : 0 < b.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hW1_mem)
  refine ⟨a, b, c, rfl, p, by rw [ha_eq]; exact Multiset.mem_cons_self _ _, by omega,
    W₁, hW1_mem, hW1_ge2, 0, Nat.zero_le _, 1, le_rfl, c2, tsub_le_self, by omega, by omega,
    ?_, ?_, ?_, ?_, ?_, ?_, Or.inl rfl⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · rcases h1_ok with h | h
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inr h))

-- ============================================================================
-- Section 3: Complete Proofs of Case I (sB >= 1, sC >= 2) and Case II (sB = sC = 1)
-- ============================================================================

/-- Universal `(W₂ = 3 ∧ V₂ = 3)` closure when `sB ≥ 1 ∧ sC ≥ 1` (works for ALL `sA ≥ 0`!). -/
private lemma h1_w23_v23_both1 {d p sA W₁ V₁ sB sC : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate sB 1))
    (hc_eq : c = V₁ ::ₘ 3 ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate sC 1))
    (hW1 : 3 ≤ W₁) (hV1 : 3 ≤ V₁) (hsB1 : 1 ≤ sB) (hsC1 : 1 ≤ sC)
    (hLb_ne : Lb ≠ []) (hLc_ne : Lc ≠ [])
    (hLb_p : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ 3) (hLc_p : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ 3)
    (hbc_card : b.card + c.card = p + 3) (hbsum : b.sum = d) (hcsum : c.sum = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcard_L : Lb.length + sB + Lc.length + sC + 4 = p + 3 := by
    rw [hb_eq, hc_eq] at hbc_card; simp at hbc_card; omega
  have hbs : W₁ + 3 + Lb.sum + sB = d := by rw [hb_eq] at hbsum; simp at hbsum; omega
  have hcs : V₁ + 3 + Lc.sum + sC = d := by rw [hc_eq] at hcsum; simp at hcsum; omega
  by_cases h2b : 2 ∈ Lb
  · -- M₂ = ({3}, {1, 2}, {2, 1}) at (3, 3), M₁ = twoEdges_f3((1,2)+(2,1)), M₀ = HasR1Edge(p) at (W₁, V₁)!
    set Lb' := (Lb : Multiset ℕ).erase 2
    have hLb_sp : (Lb : Multiset ℕ) = 2 ::ₘ Lb' := (Multiset.cons_erase (Multiset.mem_coe.mpr h2b)).symm
    have hB_eq' : b = W₁ ::ₘ 3 ::ₘ ((Lb' + Multiset.replicate sB 1) + {2}) := by
      rw [hb_eq, hLb_sp, multiset_add_singleton, Multiset.cons_add]
    have hC_eq' : c = V₁ ::ₘ 3 ::ₘ (((Lc : Multiset ℕ) + Multiset.replicate (sC - 1) 1) + {1}) := by
      rw [hc_eq, show Multiset.replicate sC 1 = Multiset.replicate (sC - 1) 1 + {1} by
        rw [← Multiset.replicate_one, ← Multiset.replicate_add, show sC - 1 + 1 = sC by omega]]
      ext x; simp [Multiset.count_cons, Multiset.count_add]; omega
    have ht₂ : HasMultiTreeEdgeAt 3 (1 ::ₘ ({2} : Multiset ℕ)) (2 ::ₘ ({1} : Multiset ℕ)) 1 2 :=
      universal_multiTree_edgeAt 3 (by simp) le_rfl (by omega) (by omega)
        (fun x hx => by simp at hx; omega) (fun y hy => by simp at hy; omega)
        (by simp) (by simp) (by simp) (Or.inr (by simp))
    have hres := h1_ch_m0p_core (d := d) (p := p) (sA := sA) (hW := W₁) (hV := V₁) (pW := 3) (pV := 3)
      (w₁ := 1) (v₁ := 2) (w₁' := 2) (v₁' := 1) (w₂ := 1) (v₂ := 2) (d₁ := 3) (d₂ := 3)
      (B₀' := Lb' + Multiset.replicate sB 1) (B₂' := {2})
      (C₀' := (Lc : Multiset ℕ) + Multiset.replicate (sC - 1) 1) (C₂' := {1})
      hp4 hd_eq
      (fun x hx => by
        rcases Multiset.mem_add.mp hx with h | h
        · have := (hLb_p x (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase h))).1; omega
        · rw [Multiset.eq_of_mem_replicate h])
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h
        · have := (hLc_p y (Multiset.mem_coe.mp h)).1; omega
        · rw [Multiset.eq_of_mem_replicate h])
      (by have : Lb'.card + 1 = Lb.length := by have := congrArg Multiset.card hLb_sp; simp at this; omega
          simp; omega)
      (by simp)
      (by have : Lb'.sum + 2 = Lb.sum := by have := congrArg Multiset.sum hLb_sp; simp at this; omega
          simp; omega)
      (by simp; omega)
      le_rfl (by omega) (by omega) le_rfl (by omega) (by omega) rfl rfl (by omega)
      le_rfl (by omega) rfl rfl (by simp) (by simp) le_rfl (by omega) (by omega) (by omega) (by omega) ht₂
    rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres
  · by_cases h2c : 2 ∈ Lc
    · -- Symmetric: M₂ = ({3}, {2, 1}, {1, 2}) at (3, 3) taking 1 ∈ b, 2 ∈ c!
      set Lc' := (Lc : Multiset ℕ).erase 2
      have hLc_sp : (Lc : Multiset ℕ) = 2 ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr h2c)).symm
      have hB_eq' : b = W₁ ::ₘ 3 ::ₘ (((Lb : Multiset ℕ) + Multiset.replicate (sB - 1) 1) + {1}) := by
        rw [hb_eq, show Multiset.replicate sB 1 = Multiset.replicate (sB - 1) 1 + {1} by
          rw [← Multiset.replicate_one, ← Multiset.replicate_add, show sB - 1 + 1 = sB by omega]]
        ext x; simp [Multiset.count_cons, Multiset.count_add]; omega
      have hC_eq' : c = V₁ ::ₘ 3 ::ₘ ((Lc' + Multiset.replicate sC 1) + {2}) := by
        rw [hc_eq, hLc_sp, multiset_add_singleton, Multiset.cons_add]
      have ht₂ : HasMultiTreeEdgeAt 3 (2 ::ₘ ({1} : Multiset ℕ)) (1 ::ₘ ({2} : Multiset ℕ)) 2 1 :=
        universal_multiTree_edgeAt 3 (by simp) (by omega) le_rfl (by omega)
          (fun x hx => by simp at hx; omega) (fun y hy => by simp at hy; omega)
          (by simp) (by simp) (by simp) (Or.inl (by simp))
      have hres := h1_ch_m0p_core (d := d) (p := p) (sA := sA) (hW := W₁) (hV := V₁) (pW := 3) (pV := 3)
        (w₁ := 2) (v₁ := 1) (w₁' := 1) (v₁' := 2) (w₂ := 2) (v₂ := 1) (d₁ := 3) (d₂ := 3)
        (B₀' := (Lb : Multiset ℕ) + Multiset.replicate (sB - 1) 1) (B₂' := {1})
        (C₀' := Lc' + Multiset.replicate sC 1) (C₂' := {2})
        hp4 hd_eq
        (fun x hx => by
          rcases Multiset.mem_add.mp hx with h | h
          · have := (hLb_p x (Multiset.mem_coe.mp h)).1; omega
          · rw [Multiset.eq_of_mem_replicate h])
        (fun y hy => by
          rcases Multiset.mem_add.mp hy with h | h
          · have := (hLc_p y (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase h))).1; omega
          · rw [Multiset.eq_of_mem_replicate h])
        (by have : Lc'.card + 1 = Lc.length := by have := congrArg Multiset.card hLc_sp; simp at this; omega
            simp; omega)
        (by simp)
        (by simp; omega)
        (by have : Lc'.sum + 2 = Lc.sum := by have := congrArg Multiset.sum hLc_sp; simp at this; omega
            simp; omega)
        (by omega) le_rfl le_rfl (by omega) (by omega) (by omega) rfl rfl (by omega)
        (by omega) le_rfl rfl rfl (by simp) (by simp) le_rfl (by omega) (by omega) (by omega) (by omega) ht₂
      rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres
    · -- Neither 2 ∈ Lb nor 2 ∈ Lc ⇒ 3 ∈ Lb and 3 ∈ Lc ⇒ Triangle3Tree(3, 3)!
      have h3b : 3 ∈ Lb := by
        cases hL : Lb with
        | nil => exact absurd hL hLb_ne
        | cons x tl =>
          have hx := hLb_p x (by rw [hL]; exact List.mem_cons_self)
          have hne2 : x ≠ 2 := fun h => h2b (by rw [hL, h]; exact List.mem_cons_self)
          rw [show x = 3 by omega]; exact List.mem_cons_self
      have h3c : 3 ∈ Lc := by
        cases hL : Lc with
        | nil => exact absurd hL hLc_ne
        | cons y tl =>
          have hy := hLc_p y (by rw [hL]; exact List.mem_cons_self)
          have hne2 : y ≠ 2 := fun h => h2c (by rw [hL, h]; exact List.mem_cons_self)
          rw [show y = 3 by omega]; exact List.mem_cons_self
      set Lb' := (Lb : Multiset ℕ).erase 3
      set Lc' := (Lc : Multiset ℕ).erase 3
      have hLb_sp : (Lb : Multiset ℕ) = 3 ::ₘ Lb' := (Multiset.cons_erase (Multiset.mem_coe.mpr h3b)).symm
      have hLc_sp : (Lc : Multiset ℕ) = 3 ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr h3c)).symm
      have hB_eq' : b = W₁ ::ₘ 3 ::ₘ 3 ::ₘ (Lb' + Multiset.replicate sB 1) := by
        rw [hb_eq, hLb_sp, Multiset.cons_add]
      have hC_eq' : c = V₁ ::ₘ 3 ::ₘ 3 ::ₘ (Lc' + Multiset.replicate sC 1) := by
        rw [hc_eq, hLc_sp, Multiset.cons_add]
      have hres := h1_tri_f3 (d := d) (p := p) (sA := sA)
        (hW₁ := W₁) (hW₂ := 3) (W₃ := 3) (hV₁ := V₁) (hV₂ := 3) (V₃ := 3)
        (w₂₁ := 2) (v₂₁ := 1) (w₂₃ := 1) (v₂₃ := 2) (w₃₁ := 1) (v₃₁ := 2) (w₃₂ := 2) (v₃₂ := 1) (d₃ := 3)
        (Lb₃ := Lb' + Multiset.replicate sB 1) (Lc₃ := Lc' + Multiset.replicate sC 1)
        hp4 hd_eq
        (fun x hx => by
          rcases Multiset.mem_add.mp hx with h | h
          · have := (hLb_p x (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase h))).1; omega
          · rw [Multiset.eq_of_mem_replicate h]; omega)
        (fun y hy => by
          rcases Multiset.mem_add.mp hy with h | h
          · have := (hLc_p y (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase h))).1; omega
          · rw [Multiset.eq_of_mem_replicate h]; omega)
        (by have h1 : Lb'.card + 1 = Lb.length := by have := congrArg Multiset.card hLb_sp; simp at this; omega
            have h2 : Lc'.card + 1 = Lc.length := by have := congrArg Multiset.card hLc_sp; simp at this; omega
            simp; omega)
        (by have h1 : Lb'.sum + 3 = Lb.sum := by have := congrArg Multiset.sum hLb_sp; simp at this; omega
            simp; omega)
        (by have h2 : Lc'.sum + 3 = Lc.sum := by have := congrArg Multiset.sum hLc_sp; simp at this; omega
            simp; omega)
        (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
        (by omega) le_rfl le_rfl (by omega) (by omega) (by omega) rfl rfl (by omega)
        le_rfl (by omega) (by omega) le_rfl (by omega) (by omega) rfl rfl (by omega)
        (by omega) rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres

/-- Universal `(W₂ = 4 ∧ V₂ = 3)` closure when `sB ≥ 1 ∧ sC ≥ 1` (`M₂ = ({3}, {2,1}, {2,1})`, `M₁ = twoEdges_f3`, `M₀ = HasR1Edge(p)`). -/
private lemma h1_w24_v23_both1 {d p sA W₁ V₁ sB sC : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = W₁ ::ₘ 4 ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate sB 1))
    (hc_eq : c = V₁ ::ₘ 3 ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate sC 1))
    (hW1 : 4 ≤ W₁) (hV1 : 3 ≤ V₁) (hsB1 : 1 ≤ sB) (hsC1 : 1 ≤ sC)
    (hLb_p : ∀ x ∈ Lb, 2 ≤ x) (hLc_p : ∀ y ∈ Lc, 2 ≤ y)
    (hbc_card : b.card + c.card = p + 3) (hbsum : b.sum = d) (hcsum : c.sum = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcard_L : Lb.length + sB + Lc.length + sC + 4 = p + 3 := by
    rw [hb_eq, hc_eq] at hbc_card; simp at hbc_card; omega
  have hbs : W₁ + 4 + Lb.sum + sB = d := by rw [hb_eq] at hbsum; simp at hbsum; omega
  have hcs : V₁ + 3 + Lc.sum + sC = d := by rw [hc_eq] at hcsum; simp at hcsum; omega
  have hB_eq' : b = W₁ ::ₘ 4 ::ₘ (((Lb : Multiset ℕ) + Multiset.replicate (sB - 1) 1) + {1}) := by
    rw [hb_eq, show Multiset.replicate sB 1 = Multiset.replicate (sB - 1) 1 + {1} by
      rw [← Multiset.replicate_one, ← Multiset.replicate_add, show sB - 1 + 1 = sB by omega]]
    ext x; simp [Multiset.count_cons, Multiset.count_add]; omega
  have hC_eq' : c = V₁ ::ₘ 3 ::ₘ (((Lc : Multiset ℕ) + Multiset.replicate (sC - 1) 1) + {1}) := by
    rw [hc_eq, show Multiset.replicate sC 1 = Multiset.replicate (sC - 1) 1 + {1} by
      rw [← Multiset.replicate_one, ← Multiset.replicate_add, show sC - 1 + 1 = sC by omega]]
    ext x; simp [Multiset.count_cons, Multiset.count_add]; omega
  have ht₂ : HasMultiTreeEdgeAt 3 (2 ::ₘ ({1} : Multiset ℕ)) (2 ::ₘ ({1} : Multiset ℕ)) 2 2 :=
    universal_multiTree_edgeAt 3 (by simp) (by omega) (by omega) (by omega)
      (fun x hx => by simp at hx; omega) (fun y hy => by simp at hy; omega)
      (by simp) (by simp) (by simp) (Or.inl (by simp))
  have hres := h1_ch_m0p_core (d := d) (p := p) (sA := sA) (hW := W₁) (hV := V₁) (pW := 4) (pV := 3)
    (w₁ := 1) (v₁ := 2) (w₁' := 2) (v₁' := 1) (w₂ := 2) (v₂ := 2) (d₁ := 3) (d₂ := 3)
    (B₀' := (Lb : Multiset ℕ) + Multiset.replicate (sB - 1) 1) (B₂' := {1})
    (C₀' := (Lc : Multiset ℕ) + Multiset.replicate (sC - 1) 1) (C₂' := {1})
    hp4 hd_eq
    (fun x hx => by
      rcases Multiset.mem_add.mp hx with h | h
      · have := hLb_p x (Multiset.mem_coe.mp h); omega
      · rw [Multiset.eq_of_mem_replicate h])
    (fun y hy => by
      rcases Multiset.mem_add.mp hy with h | h
      · have := hLc_p y (Multiset.mem_coe.mp h); omega
      · rw [Multiset.eq_of_mem_replicate h])
    (by simp; omega) (by simp) (by simp; omega) (by simp; omega)
    le_rfl (by omega) (by omega) le_rfl (by omega) (by omega) rfl rfl (by omega)
    (by omega) (by omega) rfl rfl (by simp) (by simp) le_rfl (by omega) (by omega) (by omega) (by omega) ht₂
  rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres

/-- Complete proof of **Case I (`sB ≥ 1, sC ≥ 2`)** for ALL `sA ≥ 0` and ALL `d ≥ 12`! -/
private lemma h1_caseI_oriented {d p sA : ℕ} {a b c : Multiset ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1) (ha_cnt1 : a.count 1 = sA)
    (hb : Branch d b) (hc : Branch d c)
    (hr2b : 3 ≤ (b.filter (2 ≤ ·)).card) (hr3b : 2 ≤ (b.filter (3 ≤ ·)).card)
    (hr2c : 3 ≤ (c.filter (2 ≤ ·)).card) (hr3c : 2 ≤ (c.filter (3 ≤ ·)).card)
    (hbc_card : b.card + c.card = p + 3)
    (hsB1 : 1 ≤ b.count 1) (hsC2 : 2 ≤ c.count 1)
    (hbt : ¬ OrthoBTPred d a b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases extract_top2_ge3 hb hr3b with ⟨W₁, W₂, sB, Lb, hW2, hW21, hb_eq, hsb, hLb_p, hb_cnt1⟩
  rcases extract_top2_ge3 hc hr3c with ⟨V₁, V₂, sC, Lc, hV2, hV21, hc_eq, hsc, hLc_p, hc_cnt1⟩
  have hLb_ne : Lb ≠ [] := by
    intro hnil; subst hnil
    have : (b.filter (2 ≤ ·)).card = 2 := by
      rw [hb_eq]; simp [show 2 ≤ W₁ by omega, show 2 ≤ W₂ by omega, filter_ge2_replicate_one]
    omega
  have hLc_ne : Lc ≠ [] := by
    intro hnil; subst hnil
    have : (c.filter (2 ≤ ·)).card = 2 := by
      rw [hc_eq]; simp [show 2 ≤ V₁ by omega, show 2 ≤ V₂ by omega, filter_ge2_replicate_one]
    omega
  have hcard_L : Lb.length + sB + Lc.length + sC + 4 = p + 3 := by
    rw [hb_eq, hc_eq] at hbc_card; simp at hbc_card; omega
  have hbs : W₁ + W₂ + Lb.sum + sB = d := by have := hb.2.1; rw [hb_eq] at this; simp at this; omega
  have hcs : V₁ + V₂ + Lc.sum + sC = d := by have := hc.2.1; rw [hc_eq] at this; simp at this; omega
  -- 1) W₂ = 3 and V₂ = 3 -> h1_w23_v23_both1
  by_cases h23 : W₂ = 3 ∧ V₂ = 3
  · rcases h23 with ⟨rfl, rfl⟩
    exact h1_w23_v23_both1 hp4 hd_eq ha_eq hb_eq hc_eq hW21 hV21 (by omega) (by omega)
      hLb_ne hLc_ne hLb_p hLc_p hbc_card hb.2.1 hc.2.1
  -- 2) (W₂ = 4 ∧ V₂ = 3) or (W₂ = 3 ∧ V₂ = 4) -> h1_w24_v23_both1
  by_cases h43 : W₂ = 4 ∧ V₂ = 3
  · rcases h43 with ⟨rfl, rfl⟩
    exact h1_w24_v23_both1 hp4 hd_eq ha_eq hb_eq hc_eq hW21 hV21 (by omega) (by omega)
      (fun x hx => (hLb_p x hx).1) (fun y hy => (hLc_p y hy).1) hbc_card hb.2.1 hc.2.1
  by_cases h34 : W₂ = 3 ∧ V₂ = 4
  · rcases h34 with ⟨rfl, rfl⟩
    exact realizable_swap_bc (h1_w24_v23_both1 hp4 hd_eq ha_eq hc_eq hb_eq hV21 hW21 (by omega) (by omega)
      (fun y hy => (hLc_p y hy).1) (fun x hx => (hLb_p x hx).1) (by omega) hc.2.1 hb.2.1)
  -- 3) V₁ = 3 ⇒ V₂ = 3 ⇒ W₂ ≥ 5 ⇒ h1_bt_33_gen on (a, c, b)!
  by_cases hV13 : V₁ = 3
  · exfalso
    have hV23 : V₂ = 3 := by omega
    have hW25 : 5 ≤ W₂ := by omega
    have hc_eq' : c = 3 ::ₘ 3 ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate sC 1) := by rw [hc_eq, hV13, hV23]
    have hLc_head : ∃ y, y ∈ Lc := List.exists_mem_of_ne_nil Lc hLc_ne
    rcases hLc_head with ⟨y0, hy0⟩
    have hy0_ge2 : 2 ≤ y0 := (hLc_p y0 hy0).1
    exact h1_bt_33_gen (fun h => hbt (orthoBT_swap_bc h)) hp4 ha_eq ha_cnt1 hd_eq (by omega)
      hc_eq' (by simp; omega) hc.2.1 hb_eq hb_cnt1 (by omega) (by omega) (by omega)
      (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
      ⟨y0, Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hy0)), hy0_ge2, by omega⟩
  -- 4) W₁ = 3 ⇒ W₂ = 3 ⇒ V₂ ≥ 5 ⇒ h1_bt_33_gen on (a, b, c)!
  by_cases hW13 : W₁ = 3
  · exfalso
    have hW23 : W₂ = 3 := by omega
    have hV25 : 5 ≤ V₂ := by omega
    have hb_eq' : b = 3 ::ₘ 3 ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate sB 1) := by rw [hb_eq, hW13, hW23]
    rcases List.exists_mem_of_ne_nil Lb hLb_ne with ⟨x0, hx0⟩
    have hx0_ge2 : 2 ≤ x0 := (hLb_p x0 hx0).1
    exact h1_bt_33_gen hbt hp4 ha_eq ha_cnt1 hd_eq hbc_card
      hb_eq' (by simp; omega) hb.2.1 hc_eq hc_cnt1 (by omega) (by omega) (by omega)
      (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
      ⟨x0, Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx0)), hx0_ge2, by omega⟩
  -- 5) Now W₁ ≥ 4 ∧ V₁ ≥ 4! If W₁ = 4 ∧ V₁ = 4 ⇒ W₂ = 4 ∧ V₂ = 4 ⇒ h1_bt_sing0(V = 4)!
  by_cases h44 : W₁ = 4 ∧ V₁ = 4
  · exfalso
    have hW24 : W₂ = 4 := by omega
    have hV24 : V₂ = 4 := by omega
    set Cr := 4 ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate sC 1)
    have hc_eq' : c = 4 ::ₘ Cr := by rw [hc_eq, h44.2, hV24]
    exact h1_bt_sing0 hbt hp4 ha_eq ha_cnt1 hd_eq hb_eq hb_cnt1 hc_eq' (by simp [Cr])
      (by omega) (by omega) le_rfl (by omega) (by omega)
      (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))))
      (Or.inl ⟨4, Multiset.mem_cons_self _ _, by omega⟩)
      (fun ⟨_, h⟩ => by omega)
  -- 6) Now W₁ ≥ 4, V₁ ≥ 4, W₁ + V₁ ≥ 9, W₂ + V₂ ≥ 7 ⇒ M₀ = ({3},{3},{3}) + M₂ = ({3},{2,1},{2,1})!
  have hB_eq' : b = W₁ ::ₘ W₂ ::ₘ (((Lb : Multiset ℕ) + Multiset.replicate (sB - 1) 1) + {1}) := by
    rw [hb_eq, show Multiset.replicate sB 1 = Multiset.replicate (sB - 1) 1 + {1} by
      rw [← Multiset.replicate_one, ← Multiset.replicate_add, show sB - 1 + 1 = sB by omega]]
    ext x; simp [Multiset.count_cons, Multiset.count_add]; omega
  have hC_eq' : c = V₁ ::ₘ V₂ ::ₘ (((Lc : Multiset ℕ) + Multiset.replicate (sC - 1) 1) + {1}) := by
    rw [hc_eq, show Multiset.replicate sC 1 = Multiset.replicate (sC - 1) 1 + {1} by
      rw [← Multiset.replicate_one, ← Multiset.replicate_add, show sC - 1 + 1 = sC by omega]]
    ext x; simp [Multiset.count_cons, Multiset.count_add]; omega
  have ht₂ : HasMultiTreeEdgeAt 3 (2 ::ₘ ({1} : Multiset ℕ)) (2 ::ₘ ({1} : Multiset ℕ)) 2 2 :=
    universal_multiTree_edgeAt 3 (by simp) (by omega) (by omega) (by omega)
      (fun x hx => by simp at hx; omega) (fun y hy => by simp at hy; omega)
      (by simp) (by simp) (by simp) (Or.inl (by simp))
  have hres := h1_m0_333_core (d := d) (p := p) (sA := sA) (hW := W₁) (hV := V₁) (pW := W₂) (pV := V₂)
    (w₂ := 2) (v₂ := 2) (d₂ := 3)
    (B₁' := (Lb : Multiset ℕ) + Multiset.replicate (sB - 1) 1) (B₂' := {1})
    (C₁' := (Lc : Multiset ℕ) + Multiset.replicate (sC - 1) 1) (C₂' := {1})
    hp4 hd_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    le_rfl (by omega)
    (fun x hx => by
      rcases Multiset.mem_add.mp hx with h | h
      · have := (hLb_p x (Multiset.mem_coe.mp h)).1; omega
      · rw [Multiset.eq_of_mem_replicate h]; omega)
    (fun y hy => by
      rcases Multiset.mem_add.mp hy with h | h
      · have := (hLc_p y (Multiset.mem_coe.mp h)).1; omega
      · rw [Multiset.eq_of_mem_replicate h]; omega)
    (by simp; omega) (by simp) (by simp; omega) (by simp; omega) (by simp) (by simp) ht₂
    (Or.inr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
  rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres

/-- Complete proof of **Case II (`sB = 1, sC = 1, sA ≥ 2`)** for ALL `d ≥ 12`! -/
private lemma h1_caseII {d p sA : ℕ} {a b c : Multiset ℕ}
    (hp4 : 4 ≤ p) (hsA2 : 2 ≤ sA) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1) (ha_cnt1 : a.count 1 = sA)
    (hb : Branch d b) (hc : Branch d c)
    (hr2b : 3 ≤ (b.filter (2 ≤ ·)).card) (hr3b : 2 ≤ (b.filter (3 ≤ ·)).card)
    (hr2c : 3 ≤ (c.filter (2 ≤ ·)).card) (hr3c : 2 ≤ (c.filter (3 ≤ ·)).card)
    (hbc_card : b.card + c.card = p + 3)
    (hsB1 : b.count 1 = 1) (hsC1 : c.count 1 = 1)
    (hbt : ¬ OrthoBTPred d a b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases extract_top2_ge3 hb hr3b with ⟨W₁, W₂, sB, Lb, hW2, hW21, hb_eq, hsb, hLb_p, hb_cnt1⟩
  rcases extract_top2_ge3 hc hr3c with ⟨V₁, V₂, sC, Lc, hV2, hV21, hc_eq, hsc, hLc_p, hc_cnt1⟩
  have hsBeq : sB = 1 := by omega
  have hsCeq : sC = 1 := by omega
  subst hsBeq; subst hsCeq
  have hLb_ne : Lb ≠ [] := by
    intro hnil; subst hnil
    have : (b.filter (2 ≤ ·)).card = 2 := by
      rw [hb_eq, Multiset.coe_nil, Multiset.filter_cons_of_pos _ (by omega),
        Multiset.filter_cons_of_pos _ (by omega)]
      simp
    omega
  have hLc_ne : Lc ≠ [] := by
    intro hnil; subst hnil
    have : (c.filter (2 ≤ ·)).card = 2 := by
      rw [hc_eq]; simp [show 2 ≤ V₁ by omega, show 2 ≤ V₂ by omega]
    omega
  have hcard_L : Lb.length + 1 + Lc.length + 1 + 4 = p + 3 := by
    rw [hb_eq, hc_eq] at hbc_card; simp at hbc_card; omega
  have hbs : W₁ + W₂ + Lb.sum + 1 = d := by have := hb.2.1; rw [hb_eq] at this; simp at this; omega
  have hcs : V₁ + V₂ + Lc.sum + 1 = d := by have := hc.2.1; rw [hc_eq] at this; simp at this; omega
  have htop4 : W₁ + W₂ + V₁ + V₂ ≤ 16 + 2 * sA := by
    have := h1_top4_sum_bound hd_eq (fun x hx => (hLb_p x hx).1) (fun y hy => (hLc_p y hy).1) hcard_L hbs hcs
    omega
  -- 1) W₂ = 3 and V₂ = 3
  by_cases h23 : W₂ = 3 ∧ V₂ = 3
  · rcases h23 with ⟨rfl, rfl⟩
    exact h1_w23_v23_both1 hp4 hd_eq ha_eq hb_eq hc_eq hW21 hV21 le_rfl le_rfl
      hLb_ne hLc_ne hLb_p hLc_p hbc_card hb.2.1 hc.2.1
  -- 2) (W₂ = 4 ∧ V₂ = 3) or (W₂ = 3 ∧ V₂ = 4)
  by_cases h43 : W₂ = 4 ∧ V₂ = 3
  · rcases h43 with ⟨rfl, rfl⟩
    exact h1_w24_v23_both1 hp4 hd_eq ha_eq hb_eq hc_eq hW21 hV21 le_rfl le_rfl
      (fun x hx => (hLb_p x hx).1) (fun y hy => (hLc_p y hy).1) hbc_card hb.2.1 hc.2.1
  by_cases h34 : W₂ = 3 ∧ V₂ = 4
  · rcases h34 with ⟨rfl, rfl⟩
    exact realizable_swap_bc (h1_w24_v23_both1 hp4 hd_eq ha_eq hc_eq hb_eq hV21 hW21 le_rfl le_rfl
      (fun y hy => (hLc_p y hy).1) (fun x hx => (hLb_p x hx).1) (by omega) hc.2.1 hb.2.1)
  -- 3) If 4 ≤ W₂ ∧ 4 ≤ V₂: WLOG W₂ ≤ V₂ ⇒ W₂ ≤ 4 + sA, V₂ ≥ 4 ⇒ h1_bt_sing0(B1 = {W₂})!
  by_cases h44 : 4 ≤ W₂ ∧ 4 ≤ V₂
  · exfalso
    by_cases hle : W₂ ≤ V₂
    · set Br := W₁ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate 1 1)
      have hb_eq' : b = W₂ ::ₘ Br := by rw [hb_eq, Multiset.cons_swap]
      exact h1_bt_sing0 (fun h => hbt (orthoBT_swap_bc h)) hp4 ha_eq ha_cnt1 hd_eq hc_eq hc_cnt1 hb_eq' (by simp [Br])
        hV2 le_rfl h44.1 (by omega) (by omega)
        (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))))
        (Or.inl ⟨W₁, Multiset.mem_cons_self _ _, by omega⟩)
        (fun ⟨_, h⟩ => by omega)
    · set Cr := V₁ ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate 1 1)
      have hc_eq' : c = V₂ ::ₘ Cr := by rw [hc_eq, Multiset.cons_swap]
      exact h1_bt_sing0 hbt hp4 ha_eq ha_cnt1 hd_eq hb_eq hb_cnt1 hc_eq' (by simp [Cr])
        hW2 le_rfl h44.2 (by omega) (by omega)
        (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))))
        (Or.inl ⟨V₁, Multiset.mem_cons_self _ _, by omega⟩)
        (fun ⟨_, h⟩ => by omega)
  -- 4) Otherwise (V₂ = 3 ∧ 5 ≤ W₂) or (W₂ = 3 ∧ 5 ≤ V₂) — ALL killed by h1_bt_33_gen or h1_bt_sing0!
  exfalso
  by_cases hV23 : V₂ = 3
  · have hW25 : 5 ≤ W₂ := by omega
    by_cases hV13 : V₁ = 3
    · have hc_eq' : c = 3 ::ₘ 3 ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate 1 1) := by rw [hc_eq, hV13, hV23]
      rcases List.exists_mem_of_ne_nil Lc hLc_ne with ⟨y0, hy0⟩
      have hy0_ge2 : 2 ≤ y0 := (hLc_p y0 hy0).1
      exact h1_bt_33_gen (fun h => hbt (orthoBT_swap_bc h)) hp4 ha_eq ha_cnt1 hd_eq (by omega)
        hc_eq' (by simp) hc.2.1 hb_eq hb_cnt1 (by omega) (by omega) le_rfl
        (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
        ⟨y0, Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hy0)), hy0_ge2, by omega⟩
    · -- V₁ ≥ 4, V₂ = 3, W₁ ≥ W₂ ≥ 5, W₁ + W₂ + V₁ ≤ 13 + 2 * sA
      by_cases hVW : V₁ ≤ W₁
      · -- Since V₁ ≤ W₁ and W₂ ≥ 5: if V₁ ≤ 4 + sA, h1_bt_sing0(B1 = {V₁})! Else W₁ ≥ V₁ ≥ 5 + sA ⇒ W₂ ≤ 3, impossible!
        have hV1_le : V₁ ≤ 4 + sA := by omega
        set Cr := 3 ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate 1 1)
        have hc_eq' : c = V₁ ::ₘ Cr := by rw [hc_eq, hV23]
        exact h1_bt_sing0 hbt hp4 ha_eq ha_cnt1 hd_eq hb_eq hb_cnt1 hc_eq' (by simp [Cr])
          hW2 le_rfl (by omega) hV1_le hVW
          (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))))
          (Or.inl ⟨3, Multiset.mem_cons_self _ _, le_rfl⟩)
          (fun ⟨_, h⟩ => by omega)
      · -- W₂ ≤ W₁ < V₁ ⇒ 3 * W₂ + 1 ≤ W₁ + W₂ + V₁ ≤ 13 + 2 * sA ⇒ W₂ ≤ 4 + sA AND W₂ < V₁ ⇒ h1_bt_sing0(B1 = {W₂})!
        have hW2_le : W₂ ≤ 4 + sA := by omega
        set Br := W₁ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate 1 1)
        have hb_eq' : b = W₂ ::ₘ Br := by rw [hb_eq, Multiset.cons_swap]
        exact h1_bt_sing0 (fun h => hbt (orthoBT_swap_bc h)) hp4 ha_eq ha_cnt1 hd_eq hc_eq hc_cnt1 hb_eq' (by simp [Br])
          hV2 le_rfl (by omega) hW2_le (by omega)
          (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))))
          (Or.inl ⟨W₁, Multiset.mem_cons_self _ _, by omega⟩)
          (fun ⟨h1, _⟩ => by omega)
  · have hW23 : W₂ = 3 := by omega
    have hV25 : 5 ≤ V₂ := by omega
    by_cases hW13 : W₁ = 3
    · have hb_eq' : b = 3 ::ₘ 3 ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate 1 1) := by rw [hb_eq, hW13, hW23]
      rcases List.exists_mem_of_ne_nil Lb hLb_ne with ⟨x0, hx0⟩
      have hx0_ge2 : 2 ≤ x0 := (hLb_p x0 hx0).1
      exact h1_bt_33_gen hbt hp4 ha_eq ha_cnt1 hd_eq hbc_card
        hb_eq' (by simp) hb.2.1 hc_eq hc_cnt1 (by omega) (by omega) le_rfl
        (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
        ⟨x0, Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx0)), hx0_ge2, by omega⟩
    · by_cases hWV : W₁ ≤ V₁
      · have hW1_le : W₁ ≤ 4 + sA := by omega
        set Br := 3 ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate 1 1)
        have hb_eq' : b = W₁ ::ₘ Br := by rw [hb_eq, hW23]
        exact h1_bt_sing0 (fun h => hbt (orthoBT_swap_bc h)) hp4 ha_eq ha_cnt1 hd_eq hc_eq hc_cnt1 hb_eq' (by simp [Br])
          hV2 le_rfl (by omega) hW1_le hWV
          (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))))
          (Or.inl ⟨3, Multiset.mem_cons_self _ _, le_rfl⟩)
          (fun ⟨_, h⟩ => by omega)
      · have hV2_le : V₂ ≤ 4 + sA := by omega
        set Cr := V₁ ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate 1 1)
        have hc_eq' : c = V₂ ::ₘ Cr := by rw [hc_eq, Multiset.cons_swap]
        exact h1_bt_sing0 hbt hp4 ha_eq ha_cnt1 hd_eq hb_eq hb_cnt1 hc_eq' (by simp [Cr])
          hW2 le_rfl (by omega) hV2_le (by omega)
          (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))))
          (Or.inl ⟨V₁, Multiset.mem_cons_self _ _, by omega⟩)
          (fun ⟨h1, _⟩ => by omega)

-- ============================================================================
-- Section 4A: Case III Helpers and Subcases III.0, III.1, III.2, III.3, III.4
-- ============================================================================

private lemma h1_not_all_dvd {d k : ℕ} {m : Multiset ℕ} (hm : Branch d m) (hk : 2 ≤ k)
    (hdvd : ∀ x ∈ m, k ∣ x) : False := by
  have h1 : k ∣ m.gcd := Multiset.dvd_gcd.mpr hdvd
  rw [hm.2.2.2] at h1
  have hle := Nat.le_of_dvd Nat.one_pos h1
  omega

private lemma h1_add_rep1 (s : Multiset ℕ) : s + Multiset.replicate 1 1 = 1 ::ₘ s := by
  rw [Multiset.replicate_one, add_comm, Multiset.singleton_add]

private lemma h1_add_rep2 (s : Multiset ℕ) :
    s + Multiset.replicate 2 1 = 1 ::ₘ (s + Multiset.replicate 1 1) := by
  rw [show Multiset.replicate 2 1 = 1 ::ₘ Multiset.replicate 1 1 by decide, Multiset.add_cons]

private lemma h1_add_pair (s : Multiset ℕ) (x y : ℕ) :
    s + ({x, y} : Multiset ℕ) = x ::ₘ y ::ₘ s := by
  rw [add_comm, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]

private lemma h1_triple_add (x y z : ℕ) (s : Multiset ℕ) :
    ({x, y, z} : Multiset ℕ) + s = x ::ₘ y ::ₘ z ::ₘ s := by
  simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]

private lemma h1_list_sum_ge_head {L : List ℕ} (hne : L ≠ []) (hsort : L.Pairwise (· ≤ ·))
    (h2 : ∀ x ∈ L, 2 ≤ x) : 2 * L.length + (L.head hne - 2) ≤ L.sum := by
  cases L with
  | nil => exact absurd rfl hne
  | cons a tl =>
    have htl := list_sum_ge_two_mul (fun x hx => h2 x (List.mem_cons_of_mem a hx))
    have ha := h2 a List.mem_cons_self
    simp only [List.head_cons, List.length_cons, List.sum_cons]
    omega

private lemma h1_top4_xy_bound {d p sA W₁ W₂ sB V₁ V₂ sC : ℕ} {Lb Lc : List ℕ}
    (hd_eq : p + 6 + sA = d)
    (hLb_ne : Lb ≠ []) (hLc_ne : Lc ≠ [])
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb2 : ∀ x ∈ Lb, 2 ≤ x) (hLc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hbc_card : Lb.length + sB + Lc.length + sC + 4 = p + 3)
    (hbsum : W₁ + W₂ + Lb.sum + sB = d)
    (hcsum : V₁ + V₂ + Lc.sum + sC = d) :
    W₁ + W₂ + V₁ + V₂ + (Lb.head hLb_ne - 2) + (Lc.head hLc_ne - 2) ≤ 14 + 2 * sA + sB + sC := by
  have h1 := h1_list_sum_ge_head hLb_ne hsb hLb2
  have h2 := h1_list_sum_ge_head hLc_ne hsc hLc2
  clear * - h1 h2 hd_eq hbc_card hbsum hcsum; omega

/-- General `h1_bt_321_gen`: works for ALL `3 ≤ W₂` (requiring `∃ w ∈ C_rem, 2 ≤ w ∧ 5 ≤ w + (W₂ - 1)`). -/
private lemma h1_bt_321_gen {d p sA W₁ W₂ : ℕ} {a b c B_rem C_rem : Multiset ℕ}
    (hbt : ¬ OrthoBTPred d a b c)
    (hp4 : 4 ≤ p) (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1) (ha_cnt1 : a.count 1 = sA)
    (hd_eq : p + 6 + sA = d) (hbc_card : b.card + c.card = p + 3)
    (hb_eq : b = W₁ ::ₘ W₂ ::ₘ B_rem)
    (hc_eq : c = 3 ::ₘ 2 ::ₘ 1 ::ₘ C_rem) (hC_ne : 1 ≤ C_rem.card) (hC_sum : c.sum = d)
    (hW1 : 6 ≤ W₁) (hW2 : 3 ≤ W₂) (h1_ok : 1 ∈ C_rem ∨ W₁ = 6)
    (hw_ok : ∃ w ∈ C_rem, 2 ≤ w ∧ 5 ≤ w + (W₂ - 1)) :
    False := by
  apply hbt
  have hC_rem_sum : C_rem.sum = d - 6 := by
    have := hC_sum; rw [hc_eq, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons] at this; omega
  have hC_rem_le : C_rem ≤ c := by
    rw [hc_eq]; exact le_trans (Multiset.le_cons_self _ 1) (le_trans (Multiset.le_cons_self _ 2) (Multiset.le_cons_self _ 3))
  have hC_sub : c - C_rem = {3, 2, 1} := by
    rw [hc_eq, show (3 ::ₘ 2 ::ₘ 1 ::ₘ C_rem) = ({3, 2, 1} : Multiset ℕ) + C_rem by
      ext x; simp [Multiset.count_cons]]
    exact add_tsub_cancel_right _ _
  refine ⟨a, c, b, C_rem, triple_eq_acb a b c, hC_rem_le, hC_ne, by rw [hc_eq]; simp; omega,
    0, Nat.zero_le _, 0, Nat.zero_le _, sA, by omega, 0, Nat.zero_le _,
    p - 1, by omega, 5, by omega, ?_, ?_, ?_,
    1, 2, W₁ - 5, W₂ - 1, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · have : C_rem.card + 3 = c.card := by rw [hc_eq]; simp
    omega
  · dsimp only; simp only [↓reduceIte]
    rw [show p - 1 + 1 = p by omega, ha_eq]
    have h1 := pair_add_rep_le (x := p) (y := 3) (r := sA) (s := sA) (R := {3}) le_rfl
    have h2 : p ::ₘ 3 ::ₘ ({3} + Multiset.replicate sA 1) = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1 := by
      rw [Multiset.singleton_add]
    rwa [h2] at h1
  · dsimp only; simp only [↓reduceIte, Multiset.replicate_zero, add_zero]
    rw [show 5 + (W₁ - 5) = W₁ by omega, show W₂ - 1 + 1 = W₂ by omega, hb_eq]
    simp
  · right
    refine ⟨?_, ?_⟩
    · rcases h1_ok with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨rfl, by omega⟩)
    · simp only [↓reduceIte]; exact ⟨by omega, hw_ok⟩
  · right
    rw [hC_sub]
    refine ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
    simp only [↓reduceIte]
    exact ⟨by omega, ⟨3, by simp, by omega, by omega⟩⟩

/-- General `h1_bt_331_gen`: works for ALL `3 ≤ W₂` and `(1 ∈ C_rem ∨ W₁ = 7)`. -/
private lemma h1_bt_331_gen {d p sA W₁ W₂ : ℕ} {a b c B_rem C_rem : Multiset ℕ}
    (hbt : ¬ OrthoBTPred d a b c)
    (hp4 : 4 ≤ p) (hsA1 : 1 ≤ sA)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1) (ha_cnt1 : a.count 1 = sA)
    (hd_eq : p + 6 + sA = d) (hbc_card : b.card + c.card = p + 3)
    (hb_eq : b = W₁ ::ₘ W₂ ::ₘ B_rem)
    (hc_eq : c = 3 ::ₘ 3 ::ₘ 1 ::ₘ C_rem) (hC_ne : 1 ≤ C_rem.card) (hC_sum : c.sum = d)
    (hW1 : 7 ≤ W₁) (hW2 : 3 ≤ W₂) (h1_ok : 1 ∈ C_rem ∨ W₁ = 7)
    (hw_ok : ∃ w ∈ C_rem, 2 ≤ w ∧ 5 ≤ w + (W₂ - 1)) :
    False := by
  apply hbt
  have hC_rem_sum : C_rem.sum = d - 7 := by
    have := hC_sum; rw [hc_eq, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons] at this; omega
  have hC_rem_le : C_rem ≤ c := by
    rw [hc_eq]; exact le_trans (Multiset.le_cons_self _ 1) (le_trans (Multiset.le_cons_self _ 3) (Multiset.le_cons_self _ 3))
  have hC_sub : c - C_rem = {3, 3, 1} := by
    rw [hc_eq, show (3 ::ₘ 3 ::ₘ 1 ::ₘ C_rem) = ({3, 3, 1} : Multiset ℕ) + C_rem by
      ext x; simp [Multiset.count_cons]]
    exact add_tsub_cancel_right _ _
  refine ⟨a, c, b, C_rem, triple_eq_acb a b c, hC_rem_le, hC_ne, by rw [hc_eq]; simp; omega,
    0, Nat.zero_le _, 0, Nat.zero_le _, sA - 1, by omega, 0, Nat.zero_le _,
    p - 1, by omega, 6, by omega, ?_, ?_, ?_,
    1, 2, W₁ - 6, W₂ - 1, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · have : C_rem.card + 3 = c.card := by rw [hc_eq]; simp
    omega
  · dsimp only; simp only [↓reduceIte]
    rw [show p - 1 + 1 = p by omega, ha_eq]
    have h1 := pair_add_rep_le (x := p) (y := 3) (r := sA - 1) (s := sA) (R := {3}) (by omega)
    have h2 : p ::ₘ 3 ::ₘ ({3} + Multiset.replicate sA 1) = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1 := by
      rw [Multiset.singleton_add]
    rwa [h2] at h1
  · dsimp only; simp only [↓reduceIte, Multiset.replicate_zero, add_zero]
    rw [show 6 + (W₁ - 6) = W₁ by omega, show W₂ - 1 + 1 = W₂ by omega, hb_eq]
    simp
  · right
    refine ⟨?_, ?_⟩
    · rcases h1_ok with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨rfl, by omega⟩)
    · simp only [↓reduceIte]; exact ⟨by omega, hw_ok⟩
  · right
    rw [hC_sub]
    refine ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
    simp only [↓reduceIte]
    exact ⟨by omega, ⟨3, by simp, by omega, by omega⟩⟩

/-- Contradiction `h1_bt_331_e2`: `A = a, B = c, C = b, B1 = c - {3, 3, 1}, e1 = 0, e2 = 1, s = sA, t = 0, g2 = 5`.
    Kills `W₁ = 5, W₂ ≥ 3, 2 ∈ b, {3, 3, 3, 1} ≤ c, p ≥ 5`! -/
private lemma h1_bt_331_e2 {d p sA W₂ : ℕ} {a b c B_rem C_rem : Multiset ℕ}
    (hbt : ¬ OrthoBTPred d a b c)
    (hp5 : 5 ≤ p) (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1) (ha_cnt1 : a.count 1 = sA)
    (hd_eq : p + 6 + sA = d) (hbc_card : b.card + c.card = p + 3)
    (hb_eq : b = 5 ::ₘ W₂ ::ₘ 2 ::ₘ B_rem) (hW2 : 3 ≤ W₂)
    (hc_eq : c = 3 ::ₘ 3 ::ₘ 1 ::ₘ C_rem) (hC_ne : 1 ≤ C_rem.card) (hC_sum : c.sum = d)
    (h3C : 3 ∈ C_rem) :
    False := by
  apply hbt
  have hC_rem_sum : C_rem.sum = d - 7 := by
    have := hC_sum; rw [hc_eq, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons] at this; omega
  have hC_rem_le : C_rem ≤ c := by
    rw [hc_eq]; exact le_trans (Multiset.le_cons_self _ 1) (le_trans (Multiset.le_cons_self _ 3) (Multiset.le_cons_self _ 3))
  have hC_sub : c - C_rem = {3, 3, 1} := by
    rw [hc_eq, show (3 ::ₘ 3 ::ₘ 1 ::ₘ C_rem) = ({3, 3, 1} : Multiset ℕ) + C_rem by
      ext x; simp [Multiset.count_cons]]
    exact add_tsub_cancel_right _ _
  refine ⟨a, c, b, C_rem, triple_eq_acb a b c, hC_rem_le, hC_ne, by rw [hc_eq]; simp; omega,
    0, Nat.zero_le _, 1, le_rfl, sA, by omega, 0, Nat.zero_le _,
    p - 2, by omega, 5, by omega, ?_, ?_, ?_,
    2, 2, 1, W₂ - 1, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · have : C_rem.card + 3 = c.card := by rw [hc_eq]; simp
    omega
  · dsimp only; simp only [↓reduceIte]
    rw [show p - 2 + 2 = p by omega, ha_eq]
    have h1 := pair_add_rep_le (x := p) (y := 3) (r := sA) (s := sA) (R := {3}) le_rfl
    have h2 : p ::ₘ 3 ::ₘ ({3} + Multiset.replicate sA 1) = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1 := by
      rw [Multiset.singleton_add]
    rwa [h2] at h1
  · dsimp only; simp only [one_ne_zero, ↓reduceIte, Multiset.replicate_zero, add_zero]
    rw [show W₂ - 1 + 1 = W₂ by omega, hb_eq]
    have hsw : (5 ::ₘ W₂ ::ₘ 2 ::ₘ B_rem) = 5 ::ₘ 2 ::ₘ W₂ ::ₘ B_rem := by
      rw [Multiset.cons_swap 2 W₂]
    rw [hsw]; simp
  · right
    refine ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
    simp only [↓reduceIte]
    exact ⟨by omega, ⟨3, h3C, by omega, by omega⟩⟩
  · right
    rw [hC_sub]
    refine ⟨Or.inl (by simp), ?_⟩
    simp only [one_ne_zero, ↓reduceIte]
    refine ⟨Or.inl ⟨3, by simp, le_rfl⟩, fun _ => Or.inl ?_⟩
    have hfilt : (({3, 3, 1} : Multiset ℕ).filter (3 ≤ ·)).card = 2 := by decide
    omega

/-- Contradiction `h1_bt_333`: `A = a, B = c, C = b, B1 = c - {3, 3, 3}, e1 = 0, e2 = 0, s = sA - 3, t = 0, g2 = 8`.
    Kills `W₁ = 9, W₂ ≥ 4, sA ≥ 3, {3, 3, 3, 3} ≤ c, p ≥ 4`! -/
private lemma h1_bt_333 {d p sA W₂ : ℕ} {a b c B_rem C_rem : Multiset ℕ}
    (hbt : ¬ OrthoBTPred d a b c)
    (hp4 : 4 ≤ p) (hsA3 : 3 ≤ sA)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1) (ha_cnt1 : a.count 1 = sA)
    (hd_eq : p + 6 + sA = d) (hbc_card : b.card + c.card = p + 3)
    (hb_eq : b = 9 ::ₘ W₂ ::ₘ B_rem) (hW2 : 4 ≤ W₂)
    (hc_eq : c = 3 ::ₘ 3 ::ₘ 3 ::ₘ C_rem) (hC_ne : 1 ≤ C_rem.card) (hC_sum : c.sum = d)
    (h3C : 3 ∈ C_rem) :
    False := by
  apply hbt
  have hC_rem_sum : C_rem.sum = d - 9 := by
    have := hC_sum; rw [hc_eq, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons] at this; omega
  have hC_rem_le : C_rem ≤ c := by
    rw [hc_eq]; exact le_trans (Multiset.le_cons_self _ 3) (le_trans (Multiset.le_cons_self _ 3) (Multiset.le_cons_self _ 3))
  have hC_sub : c - C_rem = {3, 3, 3} := by
    rw [hc_eq, show (3 ::ₘ 3 ::ₘ 3 ::ₘ C_rem) = ({3, 3, 3} : Multiset ℕ) + C_rem by
      ext x; simp [Multiset.count_cons]]
    exact add_tsub_cancel_right _ _
  refine ⟨a, c, b, C_rem, triple_eq_acb a b c, hC_rem_le, hC_ne, by rw [hc_eq]; simp; omega,
    0, Nat.zero_le _, 0, Nat.zero_le _, sA - 3, by omega, 0, Nat.zero_le _,
    p - 1, by omega, 8, by omega, ?_, ?_, ?_,
    1, 2, 1, W₂ - 1, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · have : C_rem.card + 3 = c.card := by rw [hc_eq]; simp
    omega
  · dsimp only; simp only [↓reduceIte]
    rw [show p - 1 + 1 = p by omega, ha_eq]
    have h1 := pair_add_rep_le (x := p) (y := 3) (r := sA - 3) (s := sA) (R := {3}) (by omega)
    have h2 : p ::ₘ 3 ::ₘ ({3} + Multiset.replicate sA 1) = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1 := by
      rw [Multiset.singleton_add]
    rwa [h2] at h1
  · dsimp only; simp only [↓reduceIte, Multiset.replicate_zero, add_zero]
    rw [show W₂ - 1 + 1 = W₂ by omega, hb_eq]
    simp
  · right
    refine ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
    simp only [↓reduceIte]
    exact ⟨by omega, ⟨3, h3C, by omega, by omega⟩⟩
  · right
    rw [hC_sub]
    refine ⟨Or.inr (Or.inl (by omega)), ?_⟩
    simp only [↓reduceIte]
    exact ⟨by omega, ⟨3, by simp, by omega, by omega⟩⟩

/-- Subcase III.0: `sB = 0, sC ≥ 1, sA ≥ 1, (sA ≥ 2 ∨ sC ≥ 2), W₂ = 3 ∧ V₂ = 3`. -/
private lemma h1_caseIII_0 {d p sA W₁ V₁ sC : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hsA1 : 1 ≤ sA) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1) (ha_cnt1 : a.count 1 = sA)
    (hb : Branch d b) (hc : Branch d c)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = V₁ ::ₘ 3 ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate sC 1))
    (hW1 : 3 ≤ W₁) (hV1 : 3 ≤ V₁) (hsC1 : 1 ≤ sC) (hmulti : 2 ≤ sA ∨ 2 ≤ sC)
    (hLb_ne : Lb ≠ []) (hLc_ne : Lc ≠ [])
    (hLb_p : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ 3) (hLc_p : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ 3)
    (hbc_card : b.card + c.card = p + 3)
    (ho2 : ¬ Ortho2Pred d a b c) (hbt : ¬ OrthoBTPred d a b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcard_L : Lb.length + Lc.length + sC + 4 = p + 3 := by
    rw [hb_eq, hc_eq] at hbc_card; simp at hbc_card; omega
  have hbs : W₁ + 3 + Lb.sum = d := by have := hb.2.1; rw [hb_eq] at this; simp at this; omega
  have hcs : V₁ + 3 + Lc.sum + sC = d := by have := hc.2.1; rw [hc_eq] at this; simp at this; omega
  -- 1) 2 ∈ Lb ⇒ Ch_m0p(M₂ = ({1, 2}, {2, 1}))
  by_cases h2b : 2 ∈ Lb
  · set Lb' := (Lb : Multiset ℕ).erase 2
    have hLb_sp : (Lb : Multiset ℕ) = 2 ::ₘ Lb' := (Multiset.cons_erase (Multiset.mem_coe.mpr h2b)).symm
    have hB_eq' : b = W₁ ::ₘ 3 ::ₘ (Lb' + {2}) := by
      rw [hb_eq, hLb_sp, multiset_add_singleton]
    have hC_eq' : c = V₁ ::ₘ 3 ::ₘ (((Lc : Multiset ℕ) + Multiset.replicate (sC - 1) 1) + {1}) := by
      rw [hc_eq, show Multiset.replicate sC 1 = Multiset.replicate (sC - 1) 1 + {1} by
        rw [← Multiset.replicate_one, ← Multiset.replicate_add, show sC - 1 + 1 = sC by omega]]
      ext x; simp [Multiset.count_cons, Multiset.count_add]; omega
    have ht₂ : HasMultiTreeEdgeAt 3 (1 ::ₘ ({2} : Multiset ℕ)) (2 ::ₘ ({1} : Multiset ℕ)) 1 2 :=
      universal_multiTree_edgeAt 3 (by simp) le_rfl (by omega) (by omega)
        (fun x hx => by simp at hx; omega) (fun y hy => by simp at hy; omega)
        (by simp) (by simp) (by simp) (Or.inr (by simp))
    have hres := h1_ch_m0p_core (d := d) (p := p) (sA := sA) (hW := W₁) (hV := V₁) (pW := 3) (pV := 3)
      (w₁ := 1) (v₁ := 2) (w₁' := 2) (v₁' := 1) (w₂ := 1) (v₂ := 2) (d₁ := 3) (d₂ := 3)
      (B₀' := Lb') (B₂' := {2})
      (C₀' := (Lc : Multiset ℕ) + Multiset.replicate (sC - 1) 1) (C₂' := {1})
      hp4 hd_eq
      (fun x hx => by have := (hLb_p x (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hx))).1; omega)
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h
        · have := (hLc_p y (Multiset.mem_coe.mp h)).1; omega
        · rw [Multiset.eq_of_mem_replicate h])
      (by have : Lb'.card + 1 = Lb.length := by have := congrArg Multiset.card hLb_sp; simp at this; omega
          simp; omega)
      (by simp)
      (by have : Lb'.sum + 2 = Lb.sum := by have := congrArg Multiset.sum hLb_sp; simp at this; omega
          simp; omega)
      (by simp; omega)
      le_rfl (by omega) (by omega) le_rfl (by omega) (by omega) rfl rfl (by omega)
      le_rfl (by omega) rfl rfl (by simp) (by simp) le_rfl (by omega) (by omega) (by omega) (by omega) ht₂
    rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres
  -- 2) 2 ∉ Lb ⇒ every element of Lb is 3 (so 3 ∈ Lb)!
  have hLb_all3 : ∀ x ∈ Lb, x = 3 := fun x hx => by
    have := hLb_p x hx; have hne : x ≠ 2 := fun h => h2b (h ▸ hx); omega
  have h3b : 3 ∈ Lb := by
    rcases List.exists_mem_of_ne_nil Lb hLb_ne with ⟨x, hx⟩; rwa [hLb_all3 x hx] at hx
  -- If 3 ∈ Lc ⇒ Triangle3Tree(3, 3)!
  by_cases h3c : 3 ∈ Lc
  · set Lb' := (Lb : Multiset ℕ).erase 3
    set Lc' := (Lc : Multiset ℕ).erase 3
    have hLb_sp : (Lb : Multiset ℕ) = 3 ::ₘ Lb' := (Multiset.cons_erase (Multiset.mem_coe.mpr h3b)).symm
    have hLc_sp : (Lc : Multiset ℕ) = 3 ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr h3c)).symm
    have hB_eq' : b = W₁ ::ₘ 3 ::ₘ 3 ::ₘ Lb' := by rw [hb_eq, hLb_sp]
    have hC_eq' : c = V₁ ::ₘ 3 ::ₘ 3 ::ₘ (Lc' + Multiset.replicate sC 1) := by
      rw [hc_eq, hLc_sp, Multiset.cons_add]
    have hres := h1_tri_f3 (d := d) (p := p) (sA := sA)
      (hW₁ := W₁) (hW₂ := 3) (W₃ := 3) (hV₁ := V₁) (hV₂ := 3) (V₃ := 3)
      (w₂₁ := 2) (v₂₁ := 1) (w₂₃ := 1) (v₂₃ := 2) (w₃₁ := 1) (v₃₁ := 2) (w₃₂ := 2) (v₃₂ := 1) (d₃ := 3)
      (Lb₃ := Lb') (Lc₃ := Lc' + Multiset.replicate sC 1)
      hp4 hd_eq
      (fun x hx => by have := (hLb_p x (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hx))).1; omega)
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h
        · have := (hLc_p y (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase h))).1; omega
        · rw [Multiset.eq_of_mem_replicate h]; omega)
      (by have h1 : Lb'.card + 1 = Lb.length := by have := congrArg Multiset.card hLb_sp; simp at this; omega
          have h2 : Lc'.card + 1 = Lc.length := by have := congrArg Multiset.card hLc_sp; simp at this; omega
          simp; omega)
      (by have h1 : Lb'.sum + 3 = Lb.sum := by have := congrArg Multiset.sum hLb_sp; simp at this; omega
          omega)
      (by have h2 : Lc'.sum + 3 = Lc.sum := by have := congrArg Multiset.sum hLc_sp; simp at this; omega
          simp; omega)
      (Or.inr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
      (by omega) le_rfl le_rfl (by omega) (by omega) (by omega) rfl rfl (by omega)
      le_rfl (by omega) (by omega) le_rfl (by omega) (by omega) rfl rfl (by omega)
      (by omega) rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres
  -- 3) Now Lb is all 3s and Lc is all 2s (so 2 ∈ Lc), and W₁ ≥ 4 (else 3 ∣ b.gcd)!
  have hLc_all2 : ∀ y ∈ Lc, y = 2 := fun y hy => by
    have := hLc_p y hy; have hne : y ≠ 3 := fun h => h3c (h ▸ hy); omega
  have h2c : 2 ∈ Lc := by
    rcases List.exists_mem_of_ne_nil Lc hLc_ne with ⟨y, hy⟩; rwa [hLc_all2 y hy] at hy
  have hW14 : 4 ≤ W₁ := by
    by_contra hlt
    have hW13 : W₁ = 3 := by omega
    exact h1_not_all_dvd hb (k := 3) (by omega) (fun x hx => by
      rw [hb_eq, hW13] at hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact dvd_refl 3
      · rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact dvd_refl 3
        · rw [hLb_all3 x (Multiset.mem_coe.mp hx)])
  set Lc' := (Lc : Multiset ℕ).erase 2
  have hLc_sp : (Lc : Multiset ℕ) = 2 ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr h2c)).symm
  -- 4) W₁ = 4 ⇒ h1_bt_csing11(W = 4)!
  by_cases hW1_eq4 : W₁ = 4
  · exfalso
    set Br := 3 ::ₘ (Lb : Multiset ℕ)
    have hb_eq' : b = 4 ::ₘ Br := by rw [hb_eq, hW1_eq4]
    have hc_eq' : c = 2 ::ₘ V₁ ::ₘ 3 ::ₘ (Lc' + Multiset.replicate sC 1) := by
      rw [hc_eq, hLc_sp, Multiset.cons_add]
      ext x; simp [Multiset.count_cons]; omega
    have hBr_f3 : 2 ≤ (Br.filter (3 ≤ ·)).card := by
      set Lb' := (Lb : Multiset ℕ).erase 3
      have hsp : (Lb : Multiset ℕ) = 3 ::ₘ Lb' := (Multiset.cons_erase (Multiset.mem_coe.mpr h3b)).symm
      rw [show Br = 3 ::ₘ 3 ::ₘ Lb' by dsimp only [Br]; rw [hsp]]
      simp
    exact h1_bt_csing11 hbt hp4 ha_eq ha_cnt1 hd_eq hbc_card hb_eq' (by simp [Br]) hb.2.1
      hc_eq' (by rw [hc_eq]; simp [Multiset.count_cons]; omega) hV1 le_rfl le_rfl (by omega)
      (Or.inl ⟨3, Multiset.mem_cons_self _ _, le_rfl⟩) (fun _ => Or.inl hBr_f3)
  -- 5) W₁ = 5 ⇒ Ch_m0p with star3_B(1, 2, 1) at (pW = 5, pV = 3)!
  by_cases hW1_eq5 : W₁ = 5
  · have hB_eq' : b = 3 ::ₘ 5 ::ₘ ((Lb : Multiset ℕ) + 0) := by
      rw [hb_eq, hW1_eq5, add_zero, Multiset.cons_swap]
    have hC_eq' : c = V₁ ::ₘ 3 ::ₘ ((Lc' + Multiset.replicate (sC - 1) 1) + ({2, 1} : Multiset ℕ)) := by
      rw [hc_eq, hLc_sp, show Multiset.replicate sC 1 = Multiset.replicate (sC - 1) 1 + {1} by
        rw [← Multiset.replicate_one, ← Multiset.replicate_add, show sC - 1 + 1 = sC by omega]]
      ext x; simp [Multiset.count_cons, Multiset.count_add]; omega
    have ht₂ : HasMultiTreeEdgeAt 4 (4 ::ₘ (0 : Multiset ℕ)) (1 ::ₘ ({2, 1} : Multiset ℕ)) 4 1 := by
      simpa [Multiset.cons_zero] using edgeAt_star3_B (v₂ := 1) (y₁ := 2) (y₂ := 1) le_rfl (by omega) le_rfl
    have hres := h1_ch_m0p_core (d := d) (p := p) (sA := sA) (hW := 3) (hV := V₁) (pW := 5) (pV := 3)
      (w₁ := 2) (v₁ := 1) (w₁' := 1) (v₁' := 2) (w₂ := 4) (v₂ := 1) (d₁ := 3) (d₂ := 4)
      (B₀' := (Lb : Multiset ℕ)) (B₂' := 0)
      (C₀' := Lc' + Multiset.replicate (sC - 1) 1) (C₂' := {2, 1})
      hp4 hd_eq
      (fun x hx => by have := (hLb_p x (Multiset.mem_coe.mp hx)).1; omega)
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h
        · have := (hLc_p y (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase h))).1; omega
        · rw [Multiset.eq_of_mem_replicate h])
      (by have : Lc'.card + 1 = Lc.length := by have := congrArg Multiset.card hLc_sp; simp at this; omega
          simp; omega)
      (by simp)
      (by simp; omega)
      (by have : Lc'.sum + 2 = Lc.sum := by have := congrArg Multiset.sum hLc_sp; simp at this; omega
          simp; omega)
      (by omega) le_rfl le_rfl (by omega) (by omega) (by omega) rfl rfl (by omega)
      (by omega) le_rfl rfl rfl (by simp) (by simp) (by omega) (by omega) (by omega) (by omega) (by omega) ht₂
    rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres
  -- 6) W₁ ≥ 6: if sC ≥ 2 ∨ W₁ = 6 ⇒ h1_bt_321_gen!
  by_cases h6 : 2 ≤ sC ∨ W₁ = 6
  · exfalso
    set Cr := V₁ ::ₘ (Lc' + Multiset.replicate (sC - 1) 1)
    have hc_eq' : c = 3 ::ₘ 2 ::ₘ 1 ::ₘ Cr := by
      rw [hc_eq, hLc_sp, show Multiset.replicate sC 1 = 1 ::ₘ Multiset.replicate (sC - 1) 1 by
        rw [← Multiset.replicate_succ, show sC - 1 + 1 = sC by omega]]
      ext x; simp [Cr, Multiset.count_cons, Multiset.count_add]; omega
    exact h1_bt_321_gen hbt hp4 ha_eq ha_cnt1 hd_eq hbc_card hb_eq hc_eq' (by simp [Cr]) hc.2.1
      (by omega) le_rfl
      (by rcases h6 with hs2 | h6e
          · left; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))
          · exact Or.inr h6e)
      ⟨V₁, Multiset.mem_cons_self _ _, by omega, by omega⟩
  -- 7) Now sC = 1, W₁ ≥ 7, so sA ≥ 2!
  have hsC_eq1 : sC = 1 := by omega
  have hsA2 : 2 ≤ sA := by omega
  -- W₁ = 7 ⇒ Ch_m0p with star3_B(2, 2, 1) at (pW = 7, pV = 3)!
  by_cases hW1_eq7 : W₁ = 7
  · have hB_eq' : b = 3 ::ₘ 7 ::ₘ ((Lb : Multiset ℕ) + 0) := by
      rw [hb_eq, hW1_eq7, add_zero, Multiset.cons_swap]
    have hC_eq' : c = V₁ ::ₘ 3 ::ₘ (Lc' + ({2, 1} : Multiset ℕ)) := by
      rw [hc_eq, hLc_sp, hsC_eq1, Multiset.replicate_one]
      ext x; simp [Multiset.count_cons, Multiset.count_add]
    have ht₂ : HasMultiTreeEdgeAt 5 (5 ::ₘ (0 : Multiset ℕ)) (2 ::ₘ ({2, 1} : Multiset ℕ)) 5 2 := by
      simpa [Multiset.cons_zero] using edgeAt_star3_B (v₂ := 2) (y₁ := 2) (y₂ := 1) (by omega) (by omega) le_rfl
    have hres := h1_ch_m0p_core (d := d) (p := p) (sA := sA) (hW := 3) (hV := V₁) (pW := 7) (pV := 3)
      (w₁ := 1) (v₁ := 2) (w₁' := 2) (v₁' := 1) (w₂ := 5) (v₂ := 2) (d₁ := 3) (d₂ := 5)
      (B₀' := (Lb : Multiset ℕ)) (B₂' := 0) (C₀' := Lc') (C₂' := {2, 1})
      hp4 hd_eq
      (fun x hx => by have := (hLb_p x (Multiset.mem_coe.mp hx)).1; omega)
      (fun y hy => by have := (hLc_p y (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hy))).1; omega)
      (by have : Lc'.card + 1 = Lc.length := by have := congrArg Multiset.card hLc_sp; simp at this; omega
          simp; omega)
      (by simp) (by simp; omega)
      (by have : Lc'.sum + 2 = Lc.sum := by have := congrArg Multiset.sum hLc_sp; simp at this; omega
          simp; omega)
      le_rfl (by omega) (by omega) le_rfl (by omega) (by omega) rfl rfl (by omega)
      (by omega) (by omega) rfl rfl (by simp) (by simp) (by omega) (by omega) (by omega) (by omega) (by omega) ht₂
    rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres
  -- 8) W₁ ≥ 8: if 2 ≤ Lc.length ⇒ h1_o2_sub(S = {3, 2, 2})!
  by_cases hLc2 : 2 ≤ Lc.length
  · exfalso
    have hLc'_ne : Lc' ≠ 0 := by
      intro h0; have : Lc'.card + 1 = Lc.length := by have := congrArg Multiset.card hLc_sp; simp at this; omega
      rw [h0] at this; simp at this; omega
    rcases Multiset.exists_mem_of_ne_zero hLc'_ne with ⟨y2, hy2⟩
    have hy2_eq : y2 = 2 := hLc_all2 y2 (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hy2))
    subst hy2_eq
    set Lc'' := Lc'.erase 2
    have hLc'_sp : Lc' = 2 ::ₘ Lc'' := (Multiset.cons_erase hy2).symm
    have hc_S : c = ({3, 2, 2} : Multiset ℕ) + (V₁ ::ₘ 1 ::ₘ Lc'') := by
      rw [hc_eq, hLc_sp, hLc'_sp, hsC_eq1, h1_add_rep1, h1_triple_add]
      exact Multiset.ext.mpr fun x => by simp only [Multiset.count_cons]; ac_rfl
    exact h1_o2_sub (S := {3, 2, 2}) ho2 hp4 ha_eq ha_cnt1 hd_eq hbc_card
      (by rw [hb_eq]; exact Multiset.mem_cons_self _ _) (by omega) hc.2.1
      (by rw [hc_S]; exact Multiset.le_add_right _ _) (by decide)
      (by rw [hc_S, Multiset.card_add]; exact Nat.lt_add_of_pos_right (by simp))
      (by decide) (by simp) (by simp; omega)
      (Or.inr (by rw [hc_S, add_tsub_cancel_left]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  -- 9) Lc.length = 1, sC = 1, W₁ ≥ 8 ⇒ c = {V₁, 3, 2, 1}, Lb all 3s ⇒ star3_B(1, 2, 1) at (pW = W₁, pV = 3)!
  have hLc_len1 : Lc.length = 1 := by have := List.length_pos_of_ne_nil hLc_ne; omega
  have hLc_sum : Lc.sum = 2 := by
    cases hL : Lc with
    | nil => exact absurd hL hLc_ne
    | cons y tl =>
      rw [hL] at hLc_len1; simp at hLc_len1; subst hLc_len1
      have := hLc_all2 y (by rw [hL]; exact List.mem_cons_self); simp [this]
  have hLb_sum : Lb.sum = 3 * Lb.length := by
    have haux : ∀ L : List ℕ, (∀ x ∈ L, x = 3) → L.sum = 3 * L.length := fun L => by
      induction L with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hL; have ha := hL a List.mem_cons_self
        have ht := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
        simp [ha, ht]; omega
    exact haux Lb hLb_all3
  have hB_eq' : b = 3 ::ₘ W₁ ::ₘ ((Lb : Multiset ℕ) + 0) := by
    rw [hb_eq, add_zero, Multiset.cons_swap]
  have hC_eq' : c = V₁ ::ₘ 3 ::ₘ (Lc' + ({2, 1} : Multiset ℕ)) := by
    rw [hc_eq, hLc_sp, hsC_eq1, Multiset.replicate_one]
    ext x; simp [Multiset.count_cons, Multiset.count_add]
  have ht₂ : HasMultiTreeEdgeAt 4 (4 ::ₘ (0 : Multiset ℕ)) (1 ::ₘ ({2, 1} : Multiset ℕ)) 4 1 := by
    simpa [Multiset.cons_zero] using edgeAt_star3_B (v₂ := 1) (y₁ := 2) (y₂ := 1) le_rfl (by omega) le_rfl
  have hres := h1_ch_m0p_core (d := d) (p := p) (sA := sA) (hW := 3) (hV := V₁) (pW := W₁) (pV := 3)
    (w₁ := 1) (v₁ := W₁ - 5) (w₁' := W₁ - 4) (v₁' := 2) (w₂ := 4) (v₂ := 1) (d₁ := W₁ - 3) (d₂ := 4)
    (B₀' := (Lb : Multiset ℕ)) (B₂' := 0) (C₀' := Lc') (C₂' := {2, 1})
    hp4 hd_eq
    (fun x hx => by have := (hLb_p x (Multiset.mem_coe.mp hx)).1; omega)
    (fun y hy => by have := (hLc_p y (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hy))).1; omega)
    (by have : Lc'.card + 1 = Lc.length := by have := congrArg Multiset.card hLc_sp; simp at this; omega
        simp; omega)
    (by simp) (by simp; omega)
    (by have : Lc'.sum + 2 = Lc.sum := by have := congrArg Multiset.sum hLc_sp; simp at this; omega
        simp; omega)
    le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) le_rfl (by omega) rfl (by simp) (by simp) (by omega) (by omega) (by omega) (by omega) (by omega) ht₂
  rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres

/-- Reusable `Ch_m0p` wrapper for `star3_B(1, 1, 1)` at `(pW, pV) = (W₂, 3)` when `W₂ ∈ {4, 6}` and `2 ≤ sC`. -/
private lemma h1_star3_111_w46 {d p sA W₁ W₂ V₁ sC : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hsA1 : 1 ≤ sA) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = W₁ ::ₘ W₂ ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = V₁ ::ₘ 3 ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate sC 1))
    (hW1 : W₂ ≤ W₁) (hV1 : 3 ≤ V₁) (hsC2 : 2 ≤ sC) (hW2_46 : W₂ = 4 ∨ W₂ = 6)
    (hLb_p : ∀ x ∈ Lb, 2 ≤ x) (hLc_p : ∀ y ∈ Lc, 2 ≤ y)
    (hbc_card : b.card + c.card = p + 3) (hbsum : b.sum = d) (hcsum : c.sum = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcard_L : Lb.length + Lc.length + sC + 4 = p + 3 := by
    rw [hb_eq, hc_eq] at hbc_card; simp at hbc_card; omega
  have hbs : W₁ + W₂ + Lb.sum = d := by rw [hb_eq] at hbsum; simp at hbsum; omega
  have hcs : V₁ + 3 + Lc.sum + sC = d := by rw [hc_eq] at hcsum; simp at hcsum; omega
  have hB_eq' : b = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + 0) := by rw [hb_eq, add_zero]
  have hC_eq' : c = V₁ ::ₘ 3 ::ₘ (((Lc : Multiset ℕ) + Multiset.replicate (sC - 2) 1) + ({1, 1} : Multiset ℕ)) := by
    rw [hc_eq, show Multiset.replicate sC 1 = Multiset.replicate (sC - 2) 1 + ({1, 1} : Multiset ℕ) by
      rw [show ({1, 1} : Multiset ℕ) = Multiset.replicate 2 1 by decide, ← Multiset.replicate_add,
        show sC - 2 + 2 = sC by omega]]
    ext x; simp [Multiset.count_cons, Multiset.count_add]; omega
  have ht₂ : HasMultiTreeEdgeAt 3 (3 ::ₘ (0 : Multiset ℕ)) (1 ::ₘ ({1, 1} : Multiset ℕ)) 3 1 := by
    simpa [Multiset.cons_zero] using edgeAt_star3_B (v₂ := 1) (y₁ := 1) (y₂ := 1) le_rfl le_rfl le_rfl
  rcases hW2_46 with rfl | rfl
  · have hres := h1_ch_m0p_core (d := d) (p := p) (sA := sA) (hW := W₁) (hV := V₁) (pW := 4) (pV := 3)
      (w₁ := 2) (v₁ := 1) (w₁' := 1) (v₁' := 2) (w₂ := 3) (v₂ := 1) (d₁ := 3) (d₂ := 3)
      (B₀' := (Lb : Multiset ℕ)) (B₂' := 0)
      (C₀' := (Lc : Multiset ℕ) + Multiset.replicate (sC - 2) 1) (C₂' := {1, 1})
      hp4 hd_eq (fun x hx => by have := hLb_p x (Multiset.mem_coe.mp hx); omega)
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h
        · have := hLc_p y (Multiset.mem_coe.mp h); omega
        · rw [Multiset.eq_of_mem_replicate h])
      (by simp; omega) (by simp) (by simp; omega) (by simp; omega)
      (by omega) le_rfl le_rfl (by omega) (by omega) (by omega) rfl rfl (by omega)
      (by omega) le_rfl rfl rfl (by simp) (by simp) le_rfl (by omega) (by omega) (by omega) (by omega) ht₂
    rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres
  · have hres := h1_ch_m0p_core (d := d) (p := p) (sA := sA) (hW := W₁) (hV := V₁) (pW := 6) (pV := 3)
      (w₁ := 1) (v₁ := 2) (w₁' := 3) (v₁' := 2) (w₂ := 3) (v₂ := 1) (d₁ := 4) (d₂ := 3)
      (B₀' := (Lb : Multiset ℕ)) (B₂' := 0)
      (C₀' := (Lc : Multiset ℕ) + Multiset.replicate (sC - 2) 1) (C₂' := {1, 1})
      hp4 hd_eq (fun x hx => by have := hLb_p x (Multiset.mem_coe.mp hx); omega)
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h
        · have := hLc_p y (Multiset.mem_coe.mp h); omega
        · rw [Multiset.eq_of_mem_replicate h])
      (by simp; omega) (by simp) (by simp; omega) (by simp; omega)
      le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl (by omega)
      (by omega) le_rfl rfl rfl (by simp) (by simp) le_rfl (by omega) (by omega) (by omega) (by omega) ht₂
    rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres

/-- Reusable `Ch_m0p` wrapper for `star3_B(1, y, 1)` at `(pW, 3)` when `pW ∈ {y + 3, y + 5}` (`y ∈ Lc`). -/
private lemma h1_star3_y1_v3 {d p sA hW pW V₁ sC y : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = hW ::ₘ pW ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = V₁ ::ₘ 3 ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate sC 1))
    (hhW : 3 ≤ hW) (hV1 : 3 ≤ V₁) (hsC1 : 1 ≤ sC) (hy_mem : y ∈ Lc) (hy2 : 2 ≤ y)
    (hpW_ok : (pW = y + 3 ∧ y + 5 ≤ 6 + sA) ∨ (pW = y + 5 ∧ y + 6 ≤ 6 + sA))
    (hLb_p : ∀ x ∈ Lb, 2 ≤ x) (hLc_p : ∀ z ∈ Lc, 2 ≤ z)
    (hbc_card : b.card + c.card = p + 3) (hbsum : b.sum = d) (hcsum : c.sum = d) :
    ∃ x y' z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y' = b ∧ fullCycleType z = c ∧
      x * y' * z = 1 ∧ Transitive x y' z := by
  have hcard_L : Lb.length + Lc.length + sC + 4 = p + 3 := by
    rw [hb_eq, hc_eq] at hbc_card; simp at hbc_card; omega
  have hbs : hW + pW + Lb.sum = d := by rw [hb_eq] at hbsum; simp at hbsum; omega
  have hcs : V₁ + 3 + Lc.sum + sC = d := by rw [hc_eq] at hcsum; simp at hcsum; omega
  set Lc' := (Lc : Multiset ℕ).erase y
  have hLc_sp : (Lc : Multiset ℕ) = y ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr hy_mem)).symm
  have hB_eq' : b = hW ::ₘ pW ::ₘ ((Lb : Multiset ℕ) + 0) := by rw [hb_eq, add_zero]
  have hC_eq' : c = V₁ ::ₘ 3 ::ₘ ((Lc' + Multiset.replicate (sC - 1) 1) + ({y, 1} : Multiset ℕ)) := by
    rw [hc_eq, hLc_sp, show Multiset.replicate sC 1 = Multiset.replicate (sC - 1) 1 + {1} by
      rw [← Multiset.replicate_one, ← Multiset.replicate_add, show sC - 1 + 1 = sC by omega]]
    ext x; simp [Multiset.count_cons, Multiset.count_add]; omega
  have ht₂ : HasMultiTreeEdgeAt (2 + y) ((2 + y) ::ₘ (0 : Multiset ℕ)) (1 ::ₘ ({y, 1} : Multiset ℕ)) (2 + y) 1 := by
    have h0 := edgeAt_star3_B (v₂ := 1) (y₁ := y) (y₂ := 1) le_rfl (by omega) le_rfl
    have heq : 1 + y + 1 = 2 + y := by omega
    rw [heq] at h0; simpa [Multiset.cons_zero] using h0
  rcases hpW_ok with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
  · have hres := h1_ch_m0p_core (d := d) (p := p) (sA := sA) (hW := hW) (hV := V₁) (pW := y + 3) (pV := 3)
      (w₁ := 2) (v₁ := 1) (w₁' := 1) (v₁' := 2) (w₂ := 2 + y) (v₂ := 1) (d₁ := 3) (d₂ := 2 + y)
      (B₀' := (Lb : Multiset ℕ)) (B₂' := 0)
      (C₀' := Lc' + Multiset.replicate (sC - 1) 1) (C₂' := {y, 1})
      hp4 hd_eq (fun x hx => by have := hLb_p x (Multiset.mem_coe.mp hx); omega)
      (fun z hz => by
        rcases Multiset.mem_add.mp hz with h | h
        · have := hLc_p z (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase h)); omega
        · rw [Multiset.eq_of_mem_replicate h])
      (by have : Lc'.card + 1 = Lc.length := by have := congrArg Multiset.card hLc_sp; simp at this; omega
          simp; omega)
      (by simp) (by simp; omega)
      (by have : Lc'.sum + y = Lc.sum := by have := congrArg Multiset.sum hLc_sp; simp at this; omega
          simp; omega)
      (by omega) le_rfl le_rfl (by omega) (by omega) (by omega) rfl rfl (by omega)
      (by omega) le_rfl (by omega) rfl (by simp) (by simp; omega) (by omega) (by omega) (by omega) (by omega) (by omega) ht₂
    rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres
  · have hres := h1_ch_m0p_core (d := d) (p := p) (sA := sA) (hW := hW) (hV := V₁) (pW := y + 5) (pV := 3)
      (w₁ := 1) (v₁ := 2) (w₁' := 3) (v₁' := 2) (w₂ := 2 + y) (v₂ := 1) (d₁ := 4) (d₂ := 2 + y)
      (B₀' := (Lb : Multiset ℕ)) (B₂' := 0)
      (C₀' := Lc' + Multiset.replicate (sC - 1) 1) (C₂' := {y, 1})
      hp4 hd_eq (fun x hx => by have := hLb_p x (Multiset.mem_coe.mp hx); omega)
      (fun z hz => by
        rcases Multiset.mem_add.mp hz with h | h
        · have := hLc_p z (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase h)); omega
        · rw [Multiset.eq_of_mem_replicate h])
      (by have : Lc'.card + 1 = Lc.length := by have := congrArg Multiset.card hLc_sp; simp at this; omega
          simp; omega)
      (by simp) (by simp; omega)
      (by have : Lc'.sum + y = Lc.sum := by have := congrArg Multiset.sum hLc_sp; simp at this; omega
          simp; omega)
      le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl (by omega)
      (by omega) le_rfl (by omega) rfl (by simp) (by simp; omega) (by omega) (by omega) (by omega) (by omega) (by omega) ht₂
    rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres

/-- Subcase III.1: `sB = 0, sC ≥ 1, sA ≥ 1, (sA ≥ 2 ∨ sC ≥ 2), V₁ = 3, W₂ ≥ 4`. -/
private lemma h1_caseIII_V1_3 {d p sA W₁ W₂ sC : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hd12 : 12 ≤ d) (hp4 : 4 ≤ p) (hsA1 : 1 ≤ sA) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1) (ha_cnt1 : a.count 1 = sA)
    (hb : Branch d b) (hc : Branch d c)
    (hb_eq : b = W₁ ::ₘ W₂ ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = 3 ::ₘ 3 ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate sC 1))
    (hW2 : 4 ≤ W₂) (hW21 : W₂ ≤ W₁) (hsC1 : 1 ≤ sC) (hmulti : 2 ≤ sA ∨ 2 ≤ sC)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_ne : Lb ≠ []) (hLc_ne : Lc ≠ [])
    (hLb_p : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ W₂) (hLc_p : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ 3)
    (hbc_card : b.card + c.card = p + 3)
    (ho2 : ¬ Ortho2Pred d a b c) (hbt : ¬ OrthoBTPred d a b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcard_L : Lb.length + Lc.length + sC + 4 = p + 3 := by
    rw [hb_eq, hc_eq] at hbc_card; simp at hbc_card; omega
  have hbs : W₁ + W₂ + Lb.sum = d := by have := hb.2.1; rw [hb_eq] at this; simp at this; omega
  have hcs : 3 + 3 + Lc.sum + sC = d := by have := hc.2.1; rw [hc_eq] at this; simp at this; omega
  have hLc_sum_ub : Lc.sum ≤ 3 * Lc.length := by
    have haux : ∀ L : List ℕ, (∀ y ∈ L, y ≤ 3) → L.sum ≤ 3 * L.length := fun L => by
      induction L with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hL; have ha := hL a List.mem_cons_self
        have ht := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))
        simp only [List.length_cons, List.sum_cons]; omega
    exact haux Lc (fun y hy => (hLc_p y hy).2)
  have hLc_len2 : 2 ≤ Lc.length := by
    by_cases hs2 : 2 ≤ sC
    · by_cases h1 : Lc.length = 1
      · have h5 : 1 ≤ Lb.length := List.length_pos_of_ne_nil hLb_ne
        omega
      · have := List.length_pos_of_ne_nil hLc_ne; omega
    · omega
  have hp5 : 5 ≤ p := by
    have := List.length_pos_of_ne_nil hLb_ne; omega
  -- 1) W₂ = 5 and 2 ∈ Lc ⇒ star3_B(1, 2, 1) at (5, 3)!
  by_cases h52 : W₂ = 5 ∧ 2 ∈ Lc
  · rcases h52 with ⟨rfl, h2c⟩
    exact h1_star3_y1_v3 hp4 hd_eq ha_eq hb_eq hc_eq (by omega) le_rfl hsC1 h2c le_rfl
      (Or.inl ⟨rfl, by omega⟩) (fun x hx => (hLb_p x hx).1) (fun z hz => (hLc_p z hz).1)
      hbc_card hb.2.1 hc.2.1
  -- 2) W₂ = 5 and 3 ∈ Lc ⇒ h1_bt_csing11(W = 5)!
  by_cases h53 : W₂ = 5 ∧ 3 ∈ Lc
  · exfalso
    rcases h53 with ⟨rfl, h3c⟩
    set Lc' := (Lc : Multiset ℕ).erase 3
    have hLc_sp : (Lc : Multiset ℕ) = 3 ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr h3c)).symm
    have hb_eq' : b = 5 ::ₘ (W₁ ::ₘ (Lb : Multiset ℕ)) := by rw [hb_eq, Multiset.cons_swap]
    have hc_eq' : c = 3 ::ₘ 3 ::ₘ 3 ::ₘ (Lc' + Multiset.replicate sC 1) := by
      rw [hc_eq, hLc_sp, Multiset.cons_add]
    exact h1_bt_csing11 hbt hp4 ha_eq ha_cnt1 hd_eq hbc_card hb_eq' (by simp) hb.2.1
      hc_eq' (by rw [hc_eq]; simp; omega) le_rfl le_rfl (by omega) (by omega)
      (Or.inl ⟨W₁, Multiset.mem_cons_self _ _, by omega⟩)
      (fun _ => Or.inr ⟨W₁, Multiset.mem_cons_self _ _, by omega⟩)
  -- Note: W₂ = 5 is completely finished since Lc ≠ [] and ∀ y ∈ Lc, y ∈ {2, 3}!
  have hW2_ne5 : W₂ ≠ 5 := by
    intro h5; rcases List.exists_mem_of_ne_nil Lc hLc_ne with ⟨y, hy⟩
    have := hLc_p y hy
    by_cases hy2 : y = 2
    · exact h52 ⟨h5, hy2 ▸ hy⟩
    · exact h53 ⟨h5, (show y = 3 by omega) ▸ hy⟩
  -- 3) sC ≥ 2:
  by_cases hsC2 : 2 ≤ sC
  · by_cases h46 : W₂ = 4 ∨ W₂ = 6
    · exact h1_star3_111_w46 hp4 hsA1 hd_eq ha_eq hb_eq hc_eq hW21 le_rfl hsC2 h46
        (fun x hx => (hLb_p x hx).1) (fun y hy => (hLc_p y hy).1) hbc_card hb.2.1 hc.2.1
    · exfalso
      have hW27 : 7 ≤ W₂ := by omega
      by_cases h3c : 3 ∈ Lc
      · set Lc' := (Lc : Multiset ℕ).erase 3
        have hLc_sp : (Lc : Multiset ℕ) = 3 ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr h3c)).symm
        set Cr := 3 ::ₘ (Lc' + Multiset.replicate (sC - 1) 1)
        have hc_eq' : c = 3 ::ₘ 3 ::ₘ 1 ::ₘ Cr := by
          rw [hc_eq, hLc_sp, show Multiset.replicate sC 1 = 1 ::ₘ Multiset.replicate (sC - 1) 1 by
            rw [← Multiset.replicate_succ, show sC - 1 + 1 = sC by omega]]
          ext x; simp [Cr, Multiset.count_cons, Multiset.count_add]
        exact h1_bt_331_gen hbt hp4 hsA1 ha_eq ha_cnt1 hd_eq hbc_card hb_eq hc_eq' (by simp [Cr]) hc.2.1
          (by omega) (by omega)
          (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))))
          ⟨3, Multiset.mem_cons_self _ _, by omega, by omega⟩
      · rcases List.exists_mem_of_ne_nil Lc hLc_ne with ⟨y, hy⟩
        have hy2 : y = 2 := by have := hLc_p y hy; have : y ≠ 3 := fun h => h3c (h ▸ hy); omega
        have h2c : 2 ∈ Lc := hy2 ▸ hy
        set Lc' := (Lc : Multiset ℕ).erase 2
        have hLc_sp : (Lc : Multiset ℕ) = 2 ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr h2c)).symm
        set Cr := 3 ::ₘ (Lc' + Multiset.replicate (sC - 1) 1)
        have hc_eq' : c = 3 ::ₘ 2 ::ₘ 1 ::ₘ Cr := by
          rw [hc_eq, hLc_sp, show Multiset.replicate sC 1 = 1 ::ₘ Multiset.replicate (sC - 1) 1 by
            rw [← Multiset.replicate_succ, show sC - 1 + 1 = sC by omega]]
          ext x; simp [Cr, Multiset.count_cons, Multiset.count_add]; omega
        exact h1_bt_321_gen hbt hp4 ha_eq ha_cnt1 hd_eq hbc_card hb_eq hc_eq' (by simp [Cr]) hc.2.1
          (by omega) (by omega)
          (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))))
          ⟨3, Multiset.mem_cons_self _ _, by omega, by omega⟩
  -- 4) sC = 1 (so sA ≥ 2)!
  have hsC1_eq : sC = 1 := by omega
  have hsA2 : 2 ≤ sA := by omega
  have htop := h1_top4_xy_bound (sB := 0) hd_eq hLb_ne hLc_ne hsb hsc
    (fun x hx => (hLb_p x hx).1) (fun y hy => (hLc_p y hy).1) (by omega) (by omega) (by omega)
  -- 4a) 3 ∈ Lb and 3 ∈ Lc ⇒ Triangle3Tree(3, 3)!
  by_cases h33 : 3 ∈ Lb ∧ 3 ∈ Lc
  · rcases h33 with ⟨h3b, h3c⟩
    set Lb' := (Lb : Multiset ℕ).erase 3
    set Lc' := (Lc : Multiset ℕ).erase 3
    have hLb_sp : (Lb : Multiset ℕ) = 3 ::ₘ Lb' := (Multiset.cons_erase (Multiset.mem_coe.mpr h3b)).symm
    have hLc_sp : (Lc : Multiset ℕ) = 3 ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr h3c)).symm
    have hB_eq' : b = W₁ ::ₘ 3 ::ₘ W₂ ::ₘ Lb' := by rw [hb_eq, hLb_sp, Multiset.cons_swap W₂ 3]
    have hC_eq' : c = 3 ::ₘ 3 ::ₘ 3 ::ₘ (Lc' + Multiset.replicate sC 1) := by
      rw [hc_eq, hLc_sp, Multiset.cons_add]
    have hres := h1_tri_f3 (d := d) (p := p) (sA := sA)
      (hW₁ := W₁) (hW₂ := W₂) (W₃ := 3) (hV₁ := 3) (hV₂ := 3) (V₃ := 3)
      (w₂₁ := 2) (v₂₁ := 1) (w₂₃ := 1) (v₂₃ := 2) (w₃₁ := 1) (v₃₁ := 2) (w₃₂ := 2) (v₃₂ := 1) (d₃ := 3)
      (Lb₃ := Lb') (Lc₃ := Lc' + Multiset.replicate sC 1)
      hp4 hd_eq
      (fun x hx => by have := (hLb_p x (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hx))).1; omega)
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h
        · have := (hLc_p y (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase h))).1; omega
        · rw [Multiset.eq_of_mem_replicate h]; omega)
      (by have h1 : Lb'.card + 1 = Lb.length := by have := congrArg Multiset.card hLb_sp; simp at this; omega
          have h2 : Lc'.card + 1 = Lc.length := by have := congrArg Multiset.card hLc_sp; simp at this; omega
          simp; omega)
      (by have h1 : Lb'.sum + 3 = Lb.sum := by have := congrArg Multiset.sum hLb_sp; simp at this; omega
          omega)
      (by have h2 : Lc'.sum + 3 = Lc.sum := by have := congrArg Multiset.sum hLc_sp; simp at this; omega
          simp; omega)
      (Or.inr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
      (by omega) le_rfl le_rfl (by omega) (by omega) (by omega) rfl rfl (by omega)
      le_rfl (by omega) (by omega) le_rfl (by omega) (by omega) rfl rfl (by omega)
      (by omega) rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres
  -- 4b) W₂ = 4:
  by_cases hW2_eq4 : W₂ = 4
  · subst hW2_eq4
    by_cases h2c : 2 ∈ Lc
    · exfalso
      set Lc' := (Lc : Multiset ℕ).erase 2
      have hLc_sp : (Lc : Multiset ℕ) = 2 ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr h2c)).symm
      set Br := W₁ ::ₘ (Lb : Multiset ℕ)
      have hb_eq' : b = 4 ::ₘ Br := by rw [hb_eq, Multiset.cons_swap]
      have hc_eq' : c = 2 ::ₘ 3 ::ₘ 3 ::ₘ (Lc' + Multiset.replicate sC 1) := by
        rw [hc_eq, hLc_sp, Multiset.cons_add]
        ext x; simp [Multiset.count_cons]; omega
      by_cases hok : 5 ≤ W₁ ∨ ∃ x ∈ Lb, 3 ≤ x
      · exact h1_bt_csing11 hbt hp4 ha_eq ha_cnt1 hd_eq hbc_card hb_eq' (by simp [Br]) hb.2.1
          hc_eq' (by rw [hc_eq]; simp; omega) le_rfl le_rfl le_rfl (by omega)
          (Or.inl ⟨W₁, Multiset.mem_cons_self _ _, by omega⟩)
          (fun _ => by
            rcases hok with h5 | ⟨x, hx, hx3⟩
            · exact Or.inr ⟨W₁, Multiset.mem_cons_self _ _, h5⟩
            · left
              set Lb' := (Lb : Multiset ℕ).erase x
              have hsp : (Lb : Multiset ℕ) = x ::ₘ Lb' := (Multiset.cons_erase (Multiset.mem_coe.mpr hx)).symm
              rw [show Br = W₁ ::ₘ x ::ₘ Lb' by dsimp only [Br]; rw [hsp]]
              simp [show 3 ≤ W₁ by omega, hx3])
      · -- W₁ = 4 and Lb all 2s ⇒ b all even ⇒ 2 ∣ b.gcd!
        push Not at hok
        exact h1_not_all_dvd hb (k := 2) le_rfl (fun x hx => by
          rw [hb_eq] at hx
          rcases Multiset.mem_cons.mp hx with rfl | hx
          · exact ⟨2, by omega⟩
          · rcases Multiset.mem_cons.mp hx with rfl | hx
            · exact ⟨2, rfl⟩
            · have h1 := (hLb_p x (Multiset.mem_coe.mp hx)).1
              have h2 := hok.2 x (Multiset.mem_coe.mp hx)
              exact ⟨1, by omega⟩)
    · -- 2 ∉ Lc ⇒ Lc all 3s (so 3 ∈ Lc, Lc.length ≥ 2, and 3 ∉ Lb)!
      have hLc_all3 : ∀ y ∈ Lc, y = 3 := fun y hy => by
        have := hLc_p y hy; have hne : y ≠ 2 := fun h => h2c (h ▸ hy); omega
      have h3c : 3 ∈ Lc := by
        rcases List.exists_mem_of_ne_nil Lc hLc_ne with ⟨y, hy⟩; rwa [hLc_all3 y hy] at hy
      have h3b_not : 3 ∉ Lb := fun h => h33 ⟨h, h3c⟩
      have hLb_24 : ∀ x ∈ Lb, x = 2 ∨ x = 4 := fun x hx => by
        have := hLb_p x hx; have : x ≠ 3 := fun h => h3b_not (h ▸ hx); omega
      have hLc_head3 : Lc.head hLc_ne = 3 := hLc_all3 _ (List.head_mem hLc_ne)
      -- Split on W₁: 4, 5, 6, 7, 8, 9, ≥ 10!
      by_cases hW1_4 : W₁ = 4
      · exfalso
        exact h1_not_all_dvd hb (k := 2) le_rfl (fun x hx => by
          rw [hb_eq, hW1_4] at hx
          rcases Multiset.mem_cons.mp hx with rfl | hx
          · exact ⟨2, rfl⟩
          · rcases Multiset.mem_cons.mp hx with rfl | hx
            · exact ⟨2, rfl⟩
            · rcases hLb_24 x (Multiset.mem_coe.mp hx) with rfl | rfl
              · exact ⟨1, rfl⟩
              · exact ⟨2, rfl⟩)
      by_cases hW1_5 : W₁ = 5
      · exfalso
        by_cases h2b : 2 ∈ Lb
        · set Lb' := (Lb : Multiset ℕ).erase 2
          have hLb_sp : (Lb : Multiset ℕ) = 2 ::ₘ Lb' := (Multiset.cons_erase (Multiset.mem_coe.mpr h2b)).symm
          set Lc' := (Lc : Multiset ℕ).erase 3
          have hLc_sp : (Lc : Multiset ℕ) = 3 ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr h3c)).symm
          have hLc'_ne : Lc' ≠ 0 := by
            intro h0; have : Lc'.card + 1 = Lc.length := by have := congrArg Multiset.card hLc_sp; simp at this; omega
            rw [h0] at this; simp at this; omega
          rcases Multiset.exists_mem_of_ne_zero hLc'_ne with ⟨y2, hy2⟩
          have hy2_eq : y2 = 3 := hLc_all3 y2 (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hy2))
          have hb_eq' : b = 5 ::ₘ 4 ::ₘ 2 ::ₘ Lb' := by rw [hb_eq, hW1_5, hLb_sp]
          have hc_eq' : c = 3 ::ₘ 3 ::ₘ 1 ::ₘ (Lc : Multiset ℕ) := by
            rw [hc_eq, hsC1_eq, h1_add_rep1]
          exact h1_bt_331_e2 hbt hp5 ha_eq ha_cnt1 hd_eq hbc_card hb_eq' (by omega) hc_eq'
            (by simp; omega) hc.2.1 (Multiset.mem_coe.mpr h3c)
        · -- 2 ∉ Lb ⇒ Lb all 4s ⇒ 4 ∈ Lb ⇒ h1_bt_csing11(W = 5) has B_rem = 4 :: 4 :: ... (≥ 2 parts ≥ 3)!
          rcases List.exists_mem_of_ne_nil Lb hLb_ne with ⟨x, hx⟩
          have hx4 : x = 4 := (hLb_24 x hx).resolve_left (fun h => h2b (h ▸ hx))
          set Lb' := (Lb : Multiset ℕ).erase 4
          have hLb_sp : (Lb : Multiset ℕ) = 4 ::ₘ Lb' := (Multiset.cons_erase (Multiset.mem_coe.mpr (hx4 ▸ hx))).symm
          set Lc' := (Lc : Multiset ℕ).erase 3
          have hLc_sp : (Lc : Multiset ℕ) = 3 ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr h3c)).symm
          set Br := 4 ::ₘ 4 ::ₘ Lb'
          have hb_eq' : b = 5 ::ₘ Br := by rw [hb_eq, hW1_5, hLb_sp]
          have hc_eq' : c = 3 ::ₘ 3 ::ₘ 3 ::ₘ (Lc' + Multiset.replicate sC 1) := by
            rw [hc_eq, hLc_sp, Multiset.cons_add]
          exact h1_bt_csing11 hbt hp4 ha_eq ha_cnt1 hd_eq hbc_card hb_eq' (by simp [Br]) hb.2.1
            hc_eq' (by rw [hc_eq]; simp; omega) le_rfl le_rfl (by omega) (by omega)
            (Or.inl ⟨4, Multiset.mem_cons_self _ _, by omega⟩) (fun _ => Or.inl (by simp [Br]))
      by_cases hW1_6 : W₁ = 6
      · have hb_sw : b = 4 ::ₘ 6 ::ₘ (Lb : Multiset ℕ) := by rw [hb_eq, hW1_6, Multiset.cons_swap]
        exact h1_star3_y1_v3 hp4 hd_eq ha_eq hb_sw hc_eq (by omega) le_rfl hsC1 h3c (by omega)
          (Or.inl ⟨rfl, by omega⟩) (fun x hx => (hLb_p x hx).1) (fun z hz => (hLc_p z hz).1)
          hbc_card hb.2.1 hc.2.1
      by_cases hW1_7 : W₁ = 7
      · exfalso
        have hc_eq' : c = 3 ::ₘ 3 ::ₘ 1 ::ₘ (Lc : Multiset ℕ) := by
          rw [hc_eq, hsC1_eq, h1_add_rep1]
        exact h1_bt_331_gen hbt hp4 hsA1 ha_eq ha_cnt1 hd_eq hbc_card hb_eq hc_eq'
          (by simp; omega) hc.2.1 (by omega) (by omega) (Or.inr hW1_7)
          ⟨3, Multiset.mem_coe.mpr h3c, by omega, by omega⟩
      by_cases hW1_8 : W₁ = 8
      · by_cases hsA3 : 3 ≤ sA
        · have hb_sw : b = 4 ::ₘ 8 ::ₘ (Lb : Multiset ℕ) := by rw [hb_eq, hW1_8, Multiset.cons_swap]
          exact h1_star3_y1_v3 hp4 hd_eq ha_eq hb_sw hc_eq (by omega) le_rfl hsC1 h3c (by omega)
            (Or.inr ⟨rfl, by omega⟩) (fun x hx => (hLb_p x hx).1) (fun z hz => (hLc_p z hz).1)
            hbc_card hb.2.1 hc.2.1
        · -- sA = 2, W₁ = 8, W₂ = 4, Lb ⊆ {2, 4} ⇒ b all even ⇒ 2 ∣ b.gcd!
          exfalso
          exact h1_not_all_dvd hb (k := 2) le_rfl (fun x hx => by
            rw [hb_eq, hW1_8] at hx
            rcases Multiset.mem_cons.mp hx with rfl | hx
            · exact ⟨4, rfl⟩
            · rcases Multiset.mem_cons.mp hx with rfl | hx
              · exact ⟨2, rfl⟩
              · rcases hLb_24 x (Multiset.mem_coe.mp hx) with rfl | rfl
                · exact ⟨1, rfl⟩
                · exact ⟨2, rfl⟩)
      by_cases hW1_9 : W₁ = 9
      · exfalso
        have hsA3 : 3 ≤ sA := by omega
        set Lc' := (Lc : Multiset ℕ).erase 3
        have hLc_sp : (Lc : Multiset ℕ) = 3 ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr h3c)).symm
        have hLc'_ne : Lc' ≠ 0 := by
          intro h0; have : Lc'.card + 1 = Lc.length := by have := congrArg Multiset.card hLc_sp; simp at this; omega
          rw [h0] at this; simp at this; omega
        rcases Multiset.exists_mem_of_ne_zero hLc'_ne with ⟨y2, hy2⟩
        have hy2_eq : y2 = 3 := hLc_all3 y2 (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hy2))
        have hb_eq' : b = 9 ::ₘ 4 ::ₘ (Lb : Multiset ℕ) := by rw [hb_eq, hW1_9]
        have hc_eq' : c = 3 ::ₘ 3 ::ₘ 3 ::ₘ (Lc' + Multiset.replicate sC 1) := by
          rw [hc_eq, hLc_sp, Multiset.cons_add]
        exact h1_bt_333 hbt hp4 hsA3 ha_eq ha_cnt1 hd_eq hbc_card hb_eq' le_rfl hc_eq'
          (by simp; omega) hc.2.1 (Multiset.mem_add.mpr (Or.inl (hy2_eq ▸ hy2)))
      · -- W₁ ≥ 10 ⇒ h1_o2_sub(S = {3, 3, 3})!
        exfalso
        set Lc' := (Lc : Multiset ℕ).erase 3
        have hLc_sp : (Lc : Multiset ℕ) = 3 ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr h3c)).symm
        have hc_S : c = ({3, 3, 3} : Multiset ℕ) + (1 ::ₘ Lc') := by
          rw [hc_eq, hLc_sp, hsC1_eq, h1_add_rep1, h1_triple_add]
          exact Multiset.ext.mpr fun x => by simp only [Multiset.count_cons]; ac_rfl
        exact h1_o2_sub (S := {3, 3, 3}) ho2 hp4 ha_eq ha_cnt1 hd_eq hbc_card
          (by rw [hb_eq]; exact Multiset.mem_cons_self _ _) (by omega) hc.2.1
          (by rw [hc_S]; exact Multiset.le_add_right _ _) (by decide)
          (by rw [hc_S, Multiset.card_add]; exact Nat.lt_add_of_pos_right (by simp))
          (by decide) (by simp; omega) (by simp; omega)
          (Or.inr (by rw [hc_S, add_tsub_cancel_left]; exact Multiset.mem_cons_self _ _))
  -- 4c) W₂ ≥ 6, sC = 1, sA ≥ 2:
  have hW2_6 : 6 ≤ W₂ := by omega
  by_cases hW2_eq6 : W₂ = 6
  · subst hW2_eq6
    by_cases h3c : 3 ∈ Lc
    · exact h1_star3_y1_v3 hp4 hd_eq ha_eq hb_eq hc_eq (by omega) le_rfl hsC1 h3c (by omega)
        (Or.inl ⟨rfl, by omega⟩) (fun x hx => (hLb_p x hx).1) (fun z hz => (hLc_p z hz).1)
        hbc_card hb.2.1 hc.2.1
    · -- Lc all 2s (length ≥ 2)!
      have hLc_all2 : ∀ y ∈ Lc, y = 2 := fun y hy => by
        have := hLc_p y hy; have hne : y ≠ 3 := fun h => h3c (h ▸ hy); omega
      have h2c : 2 ∈ Lc := by
        rcases List.exists_mem_of_ne_nil Lc hLc_ne with ⟨y, hy⟩; rwa [hLc_all2 y hy] at hy
      by_cases hW1_6 : W₁ = 6
      · exfalso
        set Lc' := (Lc : Multiset ℕ).erase 2
        have hLc_sp : (Lc : Multiset ℕ) = 2 ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr h2c)).symm
        set Cr := 3 ::ₘ Lc'
        have hc_eq' : c = 3 ::ₘ 2 ::ₘ 1 ::ₘ Cr := by
          rw [hc_eq, hLc_sp, hsC1_eq, h1_add_rep1]
          exact Multiset.ext.mpr fun x => by simp only [Cr, Multiset.count_cons]; ac_rfl
        exact h1_bt_321_gen hbt hp4 ha_eq ha_cnt1 hd_eq hbc_card hb_eq hc_eq' (by simp [Cr]) hc.2.1
          (by omega) (by omega) (Or.inr hW1_6) ⟨3, Multiset.mem_cons_self _ _, by omega, by omega⟩
      by_cases hW1_7 : W₁ = 7
      · have hb_sw : b = 6 ::ₘ 7 ::ₘ (Lb : Multiset ℕ) := by rw [hb_eq, hW1_7, Multiset.cons_swap]
        exact h1_star3_y1_v3 hp4 hd_eq ha_eq hb_sw hc_eq (by omega) le_rfl hsC1 h2c le_rfl
          (Or.inr ⟨rfl, by omega⟩) (fun x hx => (hLb_p x hx).1) (fun z hz => (hLc_p z hz).1)
          hbc_card hb.2.1 hc.2.1
      · -- W₁ ≥ 8 ⇒ h1_o2_sub(S = {3, 2, 2})!
        exfalso
        set Lc' := (Lc : Multiset ℕ).erase 2
        have hLc_sp : (Lc : Multiset ℕ) = 2 ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr h2c)).symm
        have hLc'_ne : Lc' ≠ 0 := by
          intro h0; have : Lc'.card + 1 = Lc.length := by have := congrArg Multiset.card hLc_sp; simp at this; omega
          rw [h0] at this; simp at this; omega
        rcases Multiset.exists_mem_of_ne_zero hLc'_ne with ⟨y2, hy2⟩
        have hy2_eq : y2 = 2 := hLc_all2 y2 (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hy2))
        subst hy2_eq
        set Lc'' := Lc'.erase 2
        have hLc'_sp : Lc' = 2 ::ₘ Lc'' := (Multiset.cons_erase hy2).symm
        have hc_S : c = ({3, 2, 2} : Multiset ℕ) + (3 ::ₘ 1 ::ₘ Lc'') := by
          rw [hc_eq, hLc_sp, hLc'_sp, hsC1_eq, h1_add_rep1, h1_triple_add]
          exact Multiset.ext.mpr fun x => by simp only [Multiset.count_cons]; ac_rfl
        exact h1_o2_sub (S := {3, 2, 2}) ho2 hp4 ha_eq ha_cnt1 hd_eq hbc_card
          (by rw [hb_eq]; exact Multiset.mem_cons_self _ _) (by omega) hc.2.1
          (by rw [hc_S]; exact Multiset.le_add_right _ _) (by decide)
          (by rw [hc_S, Multiset.card_add]; exact Nat.lt_add_of_pos_right (by simp))
          (by decide) (by simp) (by simp; omega)
          (Or.inr (by rw [hc_S, add_tsub_cancel_left]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  -- W₂ = 7:
  by_cases hW2_eq7 : W₂ = 7
  · subst hW2_eq7
    by_cases h2c : 2 ∈ Lc
    · exact h1_star3_y1_v3 hp4 hd_eq ha_eq hb_eq hc_eq (by omega) le_rfl hsC1 h2c le_rfl
        (Or.inr ⟨rfl, by omega⟩) (fun x hx => (hLb_p x hx).1) (fun z hz => (hLc_p z hz).1)
        hbc_card hb.2.1 hc.2.1
    · -- Lc all 3s (length ≥ 2)!
      have hLc_all3 : ∀ y ∈ Lc, y = 3 := fun y hy => by
        have := hLc_p y hy; have hne : y ≠ 2 := fun h => h2c (h ▸ hy); omega
      have h3c : 3 ∈ Lc := by
        rcases List.exists_mem_of_ne_nil Lc hLc_ne with ⟨y, hy⟩; rwa [hLc_all3 y hy] at hy
      have hLc_head3 : Lc.head hLc_ne = 3 := hLc_all3 _ (List.head_mem hLc_ne)
      by_cases hW1_7 : W₁ = 7
      · exfalso
        have hc_eq' : c = 3 ::ₘ 3 ::ₘ 1 ::ₘ (Lc : Multiset ℕ) := by
          rw [hc_eq, hsC1_eq, h1_add_rep1]
        exact h1_bt_331_gen hbt hp4 hsA1 ha_eq ha_cnt1 hd_eq hbc_card hb_eq hc_eq'
          (by simp; omega) hc.2.1 (by omega) (by omega) (Or.inr hW1_7)
          ⟨3, Multiset.mem_coe.mpr h3c, by omega, by omega⟩
      by_cases hW1_8 : W₁ = 8
      · have hsA3 : 3 ≤ sA := by omega
        have hb_sw : b = 7 ::ₘ 8 ::ₘ (Lb : Multiset ℕ) := by rw [hb_eq, hW1_8, Multiset.cons_swap]
        exact h1_star3_y1_v3 hp4 hd_eq ha_eq hb_sw hc_eq (by omega) le_rfl hsC1 h3c (by omega)
          (Or.inr ⟨rfl, by omega⟩) (fun x hx => (hLb_p x hx).1) (fun z hz => (hLc_p z hz).1)
          hbc_card hb.2.1 hc.2.1
      by_cases hW1_9 : W₁ = 9
      · exfalso
        have hsA3 : 3 ≤ sA := by omega
        set Lc' := (Lc : Multiset ℕ).erase 3
        have hLc_sp : (Lc : Multiset ℕ) = 3 ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr h3c)).symm
        have hLc'_ne : Lc' ≠ 0 := by
          intro h0; have : Lc'.card + 1 = Lc.length := by have := congrArg Multiset.card hLc_sp; simp at this; omega
          rw [h0] at this; simp at this; omega
        rcases Multiset.exists_mem_of_ne_zero hLc'_ne with ⟨y2, hy2⟩
        have hy2_eq : y2 = 3 := hLc_all3 y2 (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hy2))
        have hb_eq' : b = 9 ::ₘ 7 ::ₘ (Lb : Multiset ℕ) := by rw [hb_eq, hW1_9]
        have hc_eq' : c = 3 ::ₘ 3 ::ₘ 3 ::ₘ (Lc' + Multiset.replicate sC 1) := by
          rw [hc_eq, hLc_sp, Multiset.cons_add]
        exact h1_bt_333 hbt hp4 hsA3 ha_eq ha_cnt1 hd_eq hbc_card hb_eq' (by omega) hc_eq'
          (by simp; omega) hc.2.1 (Multiset.mem_add.mpr (Or.inl (hy2_eq ▸ hy2)))
      · exfalso
        set Lc' := (Lc : Multiset ℕ).erase 3
        have hLc_sp : (Lc : Multiset ℕ) = 3 ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr h3c)).symm
        have hc_S : c = ({3, 3, 3} : Multiset ℕ) + (1 ::ₘ Lc') := by
          rw [hc_eq, hLc_sp, hsC1_eq, h1_add_rep1, h1_triple_add]
          exact Multiset.ext.mpr fun x => by simp only [Multiset.count_cons]; ac_rfl
        exact h1_o2_sub (S := {3, 3, 3}) ho2 hp4 ha_eq ha_cnt1 hd_eq hbc_card
          (by rw [hb_eq]; exact Multiset.mem_cons_self _ _) (by omega) hc.2.1
          (by rw [hc_S]; exact Multiset.le_add_right _ _) (by decide)
          (by rw [hc_S, Multiset.card_add]; exact Nat.lt_add_of_pos_right (by simp))
          (by decide) (by simp; omega) (by simp; omega)
          (Or.inr (by rw [hc_S, add_tsub_cancel_left]; exact Multiset.mem_cons_self _ _))
  -- W₂ ≥ 8 (so W₁ ≥ 8 and sA ≥ 4 from htop!):
  have hW2_8 : 8 ≤ W₂ := by omega
  have hsA4 : 4 ≤ sA := by omega
  by_cases h2c : 2 ∈ Lc
  · set Lc' := (Lc : Multiset ℕ).erase 2
    have hLc_sp : (Lc : Multiset ℕ) = 2 ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr h2c)).symm
    have hLc'_ne : Lc' ≠ 0 := by
      intro h0; have : Lc'.card + 1 = Lc.length := by have := congrArg Multiset.card hLc_sp; simp at this; omega
      rw [h0] at this; simp at this; omega
    rcases Multiset.exists_mem_of_ne_zero hLc'_ne with ⟨y2, hy2⟩
    have hy2_p := hLc_p y2 (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hy2))
    by_cases hy2_eq2 : y2 = 2
    · exfalso
      subst hy2_eq2
      set Lc'' := Lc'.erase 2
      have hLc'_sp : Lc' = 2 ::ₘ Lc'' := (Multiset.cons_erase hy2).symm
      have hc_S : c = ({3, 2, 2} : Multiset ℕ) + (3 ::ₘ 1 ::ₘ Lc'') := by
        rw [hc_eq, hLc_sp, hLc'_sp, hsC1_eq, h1_add_rep1, h1_triple_add]
        exact Multiset.ext.mpr fun x => by simp only [Multiset.count_cons]; ac_rfl
      exact h1_o2_sub (S := {3, 2, 2}) ho2 hp4 ha_eq ha_cnt1 hd_eq hbc_card
        (by rw [hb_eq]; exact Multiset.mem_cons_self _ _) (by omega) hc.2.1
        (by rw [hc_S]; exact Multiset.le_add_right _ _) (by decide)
        (by rw [hc_S, Multiset.card_add]; exact Nat.lt_add_of_pos_right (by simp))
        (by decide) (by simp) (by simp; omega)
        (Or.inr (by rw [hc_S, add_tsub_cancel_left]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
    · have hy2_eq3 : y2 = 3 := by omega
      have h3c : 3 ∈ Lc := Multiset.mem_coe.mp (Multiset.mem_of_mem_erase (hy2_eq3 ▸ hy2))
      by_cases hW1_8 : W₁ = 8
      · have hW2_eq8 : W₂ = 8 := by omega
        subst hW2_eq8
        exact h1_star3_y1_v3 hp4 hd_eq ha_eq hb_eq hc_eq (by omega) le_rfl hsC1 h3c (by omega)
          (Or.inr ⟨rfl, by omega⟩) (fun x hx => (hLb_p x hx).1) (fun z hz => (hLc_p z hz).1)
          hbc_card hb.2.1 hc.2.1
      · exfalso
        have hc_S : c = ({3, 3, 2} : Multiset ℕ) + (1 ::ₘ Lc') := by
          rw [hc_eq, hLc_sp, hsC1_eq, h1_add_rep1, h1_triple_add]
          exact Multiset.ext.mpr fun x => by simp only [Multiset.count_cons]; ac_rfl
        exact h1_o2_sub (S := {3, 3, 2}) ho2 hp4 ha_eq ha_cnt1 hd_eq hbc_card
          (by rw [hb_eq]; exact Multiset.mem_cons_self _ _) (by omega) hc.2.1
          (by rw [hc_S]; exact Multiset.le_add_right _ _) (by decide)
          (by rw [hc_S, Multiset.card_add]; exact Nat.lt_add_of_pos_right (by simp))
          (by decide) (by simp; omega) (by simp; omega)
          (Or.inr (by rw [hc_S, add_tsub_cancel_left]; exact Multiset.mem_cons_self _ _))
  · -- 2 ∉ Lc ⇒ Lc all 3s!
    have hLc_all3 : ∀ y ∈ Lc, y = 3 := fun y hy => by
      have := hLc_p y hy; have hne : y ≠ 2 := fun h => h2c (h ▸ hy); omega
    have h3c : 3 ∈ Lc := by
      rcases List.exists_mem_of_ne_nil Lc hLc_ne with ⟨y, hy⟩; rwa [hLc_all3 y hy] at hy
    by_cases hW1_8 : W₁ = 8
    · have hW2_eq8 : W₂ = 8 := by omega
      subst hW2_eq8
      exact h1_star3_y1_v3 hp4 hd_eq ha_eq hb_eq hc_eq (by omega) le_rfl hsC1 h3c (by omega)
        (Or.inr ⟨rfl, by omega⟩) (fun x hx => (hLb_p x hx).1) (fun z hz => (hLc_p z hz).1)
        hbc_card hb.2.1 hc.2.1
    by_cases hW1_9 : W₁ = 9
    · exfalso
      set Lc' := (Lc : Multiset ℕ).erase 3
      have hLc_sp : (Lc : Multiset ℕ) = 3 ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr h3c)).symm
      have hLc'_ne : Lc' ≠ 0 := by
        intro h0; have : Lc'.card + 1 = Lc.length := by have := congrArg Multiset.card hLc_sp; simp at this; omega
        rw [h0] at this; simp at this; omega
      rcases Multiset.exists_mem_of_ne_zero hLc'_ne with ⟨y2, hy2⟩
      have hy2_eq : y2 = 3 := hLc_all3 y2 (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hy2))
      have hb_eq' : b = 9 ::ₘ W₂ ::ₘ (Lb : Multiset ℕ) := by rw [hb_eq, hW1_9]
      have hc_eq' : c = 3 ::ₘ 3 ::ₘ 3 ::ₘ (Lc' + Multiset.replicate sC 1) := by
        rw [hc_eq, hLc_sp, Multiset.cons_add]
      exact h1_bt_333 hbt hp4 (by omega) ha_eq ha_cnt1 hd_eq hbc_card hb_eq' (by omega) hc_eq'
        (by simp; omega) hc.2.1 (Multiset.mem_add.mpr (Or.inl (hy2_eq ▸ hy2)))
    · exfalso
      set Lc' := (Lc : Multiset ℕ).erase 3
      have hLc_sp : (Lc : Multiset ℕ) = 3 ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr h3c)).symm
      have hc_S : c = ({3, 3, 3} : Multiset ℕ) + (1 ::ₘ Lc') := by
        rw [hc_eq, hLc_sp, hsC1_eq, h1_add_rep1, h1_triple_add]
        exact Multiset.ext.mpr fun x => by simp only [Multiset.count_cons]; ac_rfl
      exact h1_o2_sub (S := {3, 3, 3}) ho2 hp4 ha_eq ha_cnt1 hd_eq hbc_card
        (by rw [hb_eq]; exact Multiset.mem_cons_self _ _) (by omega) hc.2.1
        (by rw [hc_S]; exact Multiset.le_add_right _ _) (by decide)
        (by rw [hc_S, Multiset.card_add]; exact Nat.lt_add_of_pos_right (by simp))
        (by decide) (by simp; omega) (by simp; omega)
        (Or.inr (by rw [hc_S, add_tsub_cancel_left]; exact Multiset.mem_cons_self _ _))

/-- Reusable `Ch_m0p` wrapper for `M₂ = ({w₂, x}, {v₂, 1})` at `(W₂ = 3, V₂)` when `x ∈ Lb` and `V₂ ∈ {4, 5, 6}`! -/
private lemma h1_w3_ch_x1 {d p sA W₁ V₁ V₂ sC x w₁ v₁ w₁' v₁' w₂ v₂ d₁ d₂ : ℕ}
    {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = V₁ ::ₘ V₂ ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate sC 1))
    (hsC1 : 1 ≤ sC) (hx_mem : x ∈ Lb)
    (hLb_p : ∀ u ∈ Lb, 2 ≤ u) (hLc_p : ∀ y ∈ Lc, 2 ≤ y)
    (hbc_card : b.card + c.card = p + 3) (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hw₁ : 1 ≤ w₁) (hv₁ : 1 ≤ v₁) (hw₁' : 1 ≤ w₁') (hv₁' : 1 ≤ v₁')
    (hwv₁ : 3 ≤ w₁ + v₁) (hwv₁' : 3 ≤ w₁' + v₁')
    (hd₁w : w₁ + w₁' = d₁) (hd₁v : v₁ + v₁' = d₁) (h1ne : w₁ ≠ v₁)
    (hw₂ : 1 ≤ w₂) (hv₂ : 1 ≤ v₂) (hwv₂ : 3 ≤ w₂ + v₂)
    (hpW_eq : w₁' + w₂ = 3) (hpV_eq : v₁' + v₂ = V₂)
    (hB₂s : w₂ + x = d₂) (hC₂s : v₂ + 1 = d₂)
    (hd₂_lo : 3 ≤ d₂) (hd12_le : d₁ + d₂ ≤ 6 + sA)
    (hw₁_lt : w₁ < W₁) (hv₁_lt : v₁ < V₁) (hwv₀ : 3 ≤ (W₁ - w₁) + (V₁ - v₁)) :
    ∃ x' y z : Perm (Fin d),
      fullCycleType x' = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x' * y * z = 1 ∧ Transitive x' y z := by
  have hcard_L : Lb.length + Lc.length + sC + 4 = p + 3 := by
    rw [hb_eq, hc_eq] at hbc_card; simp at hbc_card; omega
  have hbs : W₁ + 3 + Lb.sum = d := by rw [hb_eq] at hbsum; simp at hbsum; omega
  have hcs : V₁ + V₂ + Lc.sum + sC = d := by rw [hc_eq] at hcsum; simp at hcsum; omega
  set Lb' := (Lb : Multiset ℕ).erase x
  have hLb_sp : (Lb : Multiset ℕ) = x ::ₘ Lb' := (Multiset.cons_erase (Multiset.mem_coe.mpr hx_mem)).symm
  have hB_eq' : b = W₁ ::ₘ 3 ::ₘ (Lb' + {x}) := by rw [hb_eq, hLb_sp, multiset_add_singleton]
  have hC_eq' : c = V₁ ::ₘ V₂ ::ₘ (((Lc : Multiset ℕ) + Multiset.replicate (sC - 1) 1) + {1}) := by
    rw [hc_eq, show Multiset.replicate sC 1 = Multiset.replicate (sC - 1) 1 + {1} by
      rw [← Multiset.replicate_one, ← Multiset.replicate_add, show sC - 1 + 1 = sC by omega]]
    ext u; simp [Multiset.count_cons, Multiset.count_add]; omega
  have ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ ({x} : Multiset ℕ)) (v₂ ::ₘ ({1} : Multiset ℕ)) w₂ v₂ :=
    universal_multiTree_edgeAt d₂ (by simp) hw₂ hv₂ hwv₂
      (fun u hu => by simp at hu; have := hLb_p x hx_mem; omega)
      (fun u hu => by simp at hu; omega)
      (by simp; omega) (by simp; omega) (by simp; omega) (Or.inr (by simp))
  have hres := h1_ch_m0p_core (d := d) (p := p) (sA := sA) (hW := W₁) (hV := V₁) (pW := 3) (pV := V₂)
    (w₁ := w₁) (v₁ := v₁) (w₁' := w₁') (v₁' := v₁') (w₂ := w₂) (v₂ := v₂) (d₁ := d₁) (d₂ := d₂)
    (B₀' := Lb') (B₂' := {x})
    (C₀' := (Lc : Multiset ℕ) + Multiset.replicate (sC - 1) 1) (C₂' := {1})
    hp4 hd_eq
    (fun u hu => by have := hLb_p u (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hu)); omega)
    (fun y hy => by
      rcases Multiset.mem_add.mp hy with h | h
      · have := hLc_p y (Multiset.mem_coe.mp h); omega
      · rw [Multiset.eq_of_mem_replicate h])
    (by have : Lb'.card + 1 = Lb.length := by have := congrArg Multiset.card hLb_sp; simp at this; omega
        simp; omega)
    (by simp)
    (by have : Lb'.sum + x = Lb.sum := by have := congrArg Multiset.sum hLb_sp; simp at this; omega
        simp; omega)
    (by simp; omega)
    hw₁ hv₁ hw₁' hv₁' hwv₁ hwv₁' hd₁w hd₁v h1ne hw₂ hv₂ hpW_eq hpV_eq
    (by simp; omega) (by simp; omega) hd₂_lo hd12_le hw₁_lt hv₁_lt hwv₀ ht₂
  rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres

/-- Reusable `Ch_m0p` wrapper for `star3_C(1, x₁, x₂)` at `(3, V₂)` when `V₂ = 2 + x₁ + x₂`! -/
private lemma h1_w3_starC {d p sA W₁ V₁ sC x₁ x₂ : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = V₁ ::ₘ (2 + x₁ + x₂) ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate sC 1))
    (hW1 : 3 ≤ W₁) (hV1 : 3 ≤ V₁) (hx1 : 2 ≤ x₁) (hx2 : 2 ≤ x₂)
    (hsub : ({x₁, x₂} : Multiset ℕ) ≤ (Lb : Multiset ℕ))
    (hsA_ok : 4 + x₁ + x₂ ≤ 6 + sA)
    (hLb_p : ∀ u ∈ Lb, 2 ≤ u) (hLc_p : ∀ y ∈ Lc, 2 ≤ y)
    (hbc_card : b.card + c.card = p + 3) (hbsum : b.sum = d) (hcsum : c.sum = d) :
    ∃ x' y z : Perm (Fin d),
      fullCycleType x' = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x' * y * z = 1 ∧ Transitive x' y z := by
  have hcard_L : Lb.length + Lc.length + sC + 4 = p + 3 := by
    rw [hb_eq, hc_eq] at hbc_card; simp at hbc_card; omega
  have hbs : W₁ + 3 + Lb.sum = d := by rw [hb_eq] at hbsum; simp at hbsum; omega
  have hcs : V₁ + (2 + x₁ + x₂) + Lc.sum + sC = d := by rw [hc_eq] at hcsum; simp at hcsum; omega
  set Lb' := (Lb : Multiset ℕ) - ({x₁, x₂} : Multiset ℕ)
  have hLb_sp : Lb' + ({x₁, x₂} : Multiset ℕ) = (Lb : Multiset ℕ) := tsub_add_cancel_of_le hsub
  have hB_eq' : b = W₁ ::ₘ 3 ::ₘ (Lb' + ({x₁, x₂} : Multiset ℕ)) := by rw [hb_eq, hLb_sp]
  have hC_eq' : c = V₁ ::ₘ (2 + x₁ + x₂) ::ₘ (((Lc : Multiset ℕ) + Multiset.replicate sC 1) + 0) := by
    rw [hc_eq, add_zero]
  have ht₂ : HasMultiTreeEdgeAt (1 + x₁ + x₂) (1 ::ₘ ({x₁, x₂} : Multiset ℕ)) ((1 + x₁ + x₂) ::ₘ (0 : Multiset ℕ))
      1 (1 + x₁ + x₂) := by
    simpa [Multiset.cons_zero] using edgeAt_star3_C (w₂ := 1) (x₁ := x₁) (x₂ := x₂) le_rfl (by omega) (by omega)
  have hres := h1_ch_m0p_core (d := d) (p := p) (sA := sA) (hW := W₁) (hV := V₁) (pW := 3) (pV := 2 + x₁ + x₂)
    (w₁ := 1) (v₁ := 2) (w₁' := 2) (v₁' := 1) (w₂ := 1) (v₂ := 1 + x₁ + x₂) (d₁ := 3) (d₂ := 1 + x₁ + x₂)
    (B₀' := Lb') (B₂' := {x₁, x₂})
    (C₀' := (Lc : Multiset ℕ) + Multiset.replicate sC 1) (C₂' := 0)
    hp4 hd_eq
    (fun u hu => by
      have hu' : u ∈ (Lb : Multiset ℕ) := by rw [← hLb_sp]; exact Multiset.mem_add.mpr (Or.inl hu)
      have := hLb_p u (Multiset.mem_coe.mp hu'); omega)
    (fun y hy => by
      rcases Multiset.mem_add.mp hy with h | h
      · have := hLc_p y (Multiset.mem_coe.mp h); omega
      · rw [Multiset.eq_of_mem_replicate h])
    (by have : Lb'.card + 2 = Lb.length := by have := congrArg Multiset.card hLb_sp; simp at this; omega
        simp; omega)
    (by simp)
    (by have : Lb'.sum + x₁ + x₂ = Lb.sum := by have := congrArg Multiset.sum hLb_sp; simp at this; omega
        simp; omega)
    (by simp; omega)
    le_rfl (by omega) (by omega) le_rfl (by omega) (by omega) rfl rfl (by omega)
    le_rfl (by omega) rfl (by omega) (by simp; omega) (by simp) (by omega) (by omega) (by omega) (by omega) (by omega) ht₂
  rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres

/-- Subcase III.2: `sB = 0, sC ≥ 1, sA ≥ 1, (sA ≥ 2 ∨ sC ≥ 2), W₁ = 3, V₂ ≥ 4`. -/
private lemma h1_caseIII_W1_3 {d p sA V₁ V₂ sC : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hd12 : 12 ≤ d) (hp4 : 4 ≤ p) (hsA1 : 1 ≤ sA) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1) (ha_cnt1 : a.count 1 = sA)
    (hb : Branch d b) (hc : Branch d c)
    (hb_eq : b = 3 ::ₘ 3 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = V₁ ::ₘ V₂ ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate sC 1)) (hc_cnt1 : c.count 1 = sC)
    (hV2 : 4 ≤ V₂) (hV21 : V₂ ≤ V₁) (hsC1 : 1 ≤ sC) (hmulti : 2 ≤ sA ∨ 2 ≤ sC)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_ne : Lb ≠ []) (hLc_ne : Lc ≠ [])
    (hLb_p : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ 3) (hLc_p : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ V₂)
    (hbc_card : b.card + c.card = p + 3)
    (ho2 : ¬ Ortho2Pred d a b c) (hbt : ¬ OrthoBTPred d a b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcard_L : Lb.length + Lc.length + sC + 4 = p + 3 := by
    rw [hb_eq, hc_eq] at hbc_card; simp at hbc_card; omega
  have hbs : 3 + 3 + Lb.sum = d := by have := hb.2.1; rw [hb_eq] at this; simp at this; omega
  have hcs : V₁ + V₂ + Lc.sum + sC = d := by have := hc.2.1; rw [hc_eq] at this; simp at this; omega
  -- Since b = 3 :: 3 :: Lb and Lb ⊆ {2, 3}, 2 ∈ Lb (else 3 ∣ b.gcd)!
  have h2b : 2 ∈ Lb := by
    by_contra hno
    exact h1_not_all_dvd hb (k := 3) (by omega) (fun x hx => by
      rw [hb_eq] at hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact dvd_refl 3
      · rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact dvd_refl 3
        · have := hLb_p x (Multiset.mem_coe.mp hx)
          have hne : x ≠ 2 := fun h => hno (h ▸ Multiset.mem_coe.mp hx)
          rw [show x = 3 by omega])
  -- 1) V₁ ≥ 5 and (2 ≤ sC ∨ V₁ = 5) ⇒ h1_bt_33_gen!
  by_cases hbt33 : 5 ≤ V₁ ∧ (2 ≤ sC ∨ V₁ = 5)
  · exfalso
    exact h1_bt_33_gen hbt hp4 ha_eq ha_cnt1 hd_eq hbc_card hb_eq
      (by simp; exact List.length_pos_of_ne_nil hLb_ne) hb.2.1 hc_eq hc_cnt1
      hbt33.1 (by omega) hsC1 (by rcases hbt33.2 with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
      ⟨2, Multiset.mem_coe.mpr h2b, le_rfl, by omega⟩
  -- 2) V₁ = 4 (so V₂ = 4):
  by_cases hV1_4 : V₁ = 4
  · have hV2_4 : V₂ = 4 := by omega
    subst hV1_4; subst hV2_4
    by_cases h3b : 3 ∈ Lb
    · exact h1_w3_ch_x1 (w₁ := 1) (v₁ := 2) (w₁' := 2) (v₁' := 1) (w₂ := 1) (v₂ := 3) (d₁ := 3) (d₂ := 4)
        hp4 hd_eq ha_eq hb_eq hc_eq hsC1 h3b
        (fun u hu => (hLb_p u hu).1) (fun y hy => (hLc_p y hy).1) hbc_card hb.2.1 hc.2.1
        le_rfl (by omega) (by omega) le_rfl (by omega) (by omega) rfl rfl (by omega)
        le_rfl (by omega) (by omega) rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega)
    · exfalso
      -- Lb all 2s! If ∃ y ∈ Lc, 3 ≤ y ⇒ h1_bt_sing1(V = 4)! Else Lc all 2s ⇒ b.sum = 6 + 2k even!
      have hLb_all2 : ∀ x ∈ Lb, x = 2 := fun x hx => by
        have := hLb_p x hx; have : x ≠ 3 := fun h => h3b (h ▸ hx); omega
      by_cases h3c : ∃ y ∈ Lc, 3 ≤ y
      · rcases h3c with ⟨y3, hy3, hy3_ge3⟩
        set Lb' := (Lb : Multiset ℕ).erase 2
        have hLb_sp : (Lb : Multiset ℕ) = 2 ::ₘ Lb' := (Multiset.cons_erase (Multiset.mem_coe.mpr h2b)).symm
        have hb_eq' : b = 2 ::ₘ 3 ::ₘ 3 ::ₘ Lb' := by
          rw [hb_eq, hLb_sp]
          exact Multiset.ext.mpr fun x => by simp only [Multiset.count_cons]; ac_rfl
        set Cr := 4 ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate sC 1)
        have hc_eq' : c = 4 ::ₘ Cr := hc_eq
        exact h1_bt_sing1 hbt hp4 ha_eq ha_cnt1 hd_eq hb_eq' hc_eq' (by simp [Cr])
          le_rfl le_rfl le_rfl (by omega)
          (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
          (Or.inl ⟨4, Multiset.mem_cons_self _ _, by omega⟩)
          (fun _ => Or.inl (by
            set Lc' := (Lc : Multiset ℕ).erase y3
            have hsp : (Lc : Multiset ℕ) = y3 ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr hy3)).symm
            rw [show Cr = 4 ::ₘ y3 ::ₘ (Lc' + Multiset.replicate sC 1) by simp [Cr, hsp, Multiset.cons_add]]
            simp [hy3_ge3]))
      · -- Lc all 2s! Note b = 3 :: 3 :: 2^k, c = 4 :: 4 :: 2^m :: 1^sC
        push Not at h3c
        have hLb_sum : Lb.sum = 2 * Lb.length := by
          have haux : ∀ L : List ℕ, (∀ x ∈ L, x = 2) → L.sum = 2 * L.length := fun L => by
            induction L with
            | nil => intro _; simp
            | cons a tl ih =>
              intro hL; have ha := hL a List.mem_cons_self
              have ht := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
              simp [ha, ht]; omega
          exact haux Lb hLb_all2
        have hLc_sum : Lc.sum = 2 * Lc.length := by
          have haux : ∀ L : List ℕ, (∀ y ∈ L, y = 2) → L.sum = 2 * L.length := fun L => by
            induction L with
            | nil => intro _; simp
            | cons a tl ih =>
              intro hL; have ha := hL a List.mem_cons_self
              have ht := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))
              simp [ha, ht]; omega
          exact haux Lc (fun y hy => by have := (hLc_p y hy).1; have := h3c y hy; omega)
        -- 6 + 2*Lb.length = 8 + 2*Lc.length + sC ⇒ sC even!
        -- Also d = 6 + 2*Lb.length = p + 6 + sA, and Lb.length + Lc.length + sC + 1 = p!
        -- Combine: 2*Lb.length = Lb.length + Lc.length + sC + 1 + sA ⇒ Lb.length = Lc.length + sC + 1 + sA!
        -- Plug into 2*Lb.length = 2 + 2*Lc.length + sC ⇒ 2*sC + 2 + 2*sA = 2 + sC ⇒ sC + 2*sA = 0, IMPOSSIBLE!
        omega
  -- 3) Remaining: sC = 1, sA ≥ 2, V₁ ≥ 6, V₂ ≥ 4!
  have hsC1_eq : sC = 1 := by omega
  have hsA2 : 2 ≤ sA := by omega
  have hV1_6 : 6 ≤ V₁ := by omega
  have htop := h1_top4_xy_bound (sB := 0) hd_eq hLb_ne hLc_ne hsb hsc
    (fun x hx => (hLb_p x hx).1) (fun y hy => (hLc_p y hy).1) (by omega) (by omega) (by omega)
  -- 3a) V₂ = 5 ⇒ Ch_x1(x = 2) at (3, 5)! (w2=2, v2=3, d2=4, w1'=1, v1'=2, d1=3, w1=2<3, v1=1<V1, d1+d2=7≤8)
  by_cases hV2_5 : V₂ = 5
  · subst hV2_5
    exact h1_w3_ch_x1 (w₁ := 2) (v₁ := 1) (w₁' := 1) (v₁' := 2) (w₂ := 2) (v₂ := 3) (d₁ := 3) (d₂ := 4)
      hp4 hd_eq ha_eq hb_eq hc_eq hsC1 h2b
      (fun u hu => (hLb_p u hu).1) (fun y hy => (hLc_p y hy).1) hbc_card hb.2.1 hc.2.1
      (by omega) le_rfl le_rfl (by omega) (by omega) (by omega) rfl rfl (by omega)
      (by omega) (by omega) (by omega) rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  -- 3b) V₂ = 4 and 3 ∈ Lb ⇒ Ch_x1(x = 3) at (3, 4)!
  by_cases hV2_4 : V₂ = 4
  · subst hV2_4
    by_cases h3b : 3 ∈ Lb
    · exact h1_w3_ch_x1 (w₁ := 1) (v₁ := 2) (w₁' := 2) (v₁' := 1) (w₂ := 1) (v₂ := 3) (d₁ := 3) (d₂ := 4)
        hp4 hd_eq ha_eq hb_eq hc_eq hsC1 h3b
        (fun u hu => (hLb_p u hu).1) (fun y hy => (hLc_p y hy).1) hbc_card hb.2.1 hc.2.1
        le_rfl (by omega) (by omega) le_rfl (by omega) (by omega) rfl rfl (by omega)
        le_rfl (by omega) (by omega) rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega)
    · -- Lb all 2s ⇒ h1_bt_sing1(V = 4) since V₁ ≥ 6 ≥ 5!
      exfalso
      set Lb' := (Lb : Multiset ℕ).erase 2
      have hLb_sp : (Lb : Multiset ℕ) = 2 ::ₘ Lb' := (Multiset.cons_erase (Multiset.mem_coe.mpr h2b)).symm
      have hb_eq' : b = 2 ::ₘ 3 ::ₘ 3 ::ₘ Lb' := by
        rw [hb_eq, hLb_sp]
        exact Multiset.ext.mpr fun x => by simp only [Multiset.count_cons]; ac_rfl
      set Cr := V₁ ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate sC 1)
      have hc_eq' : c = 4 ::ₘ Cr := by rw [hc_eq, Multiset.cons_swap]
      exact h1_bt_sing1 hbt hp4 ha_eq ha_cnt1 hd_eq hb_eq' hc_eq' (by simp [Cr])
        le_rfl le_rfl le_rfl (by omega)
        (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
        (Or.inl ⟨V₁, Multiset.mem_cons_self _ _, by omega⟩)
        (fun _ => Or.inr ⟨V₁, Multiset.mem_cons_self _ _, by omega⟩)
  -- 3c) Now V₁ ≥ V₂ ≥ 6, sC = 1, sA ≥ 2!
  have hV2_6 : 6 ≤ V₂ := by omega
  -- If 2 ≤ b.count 2 (i.e. {2, 2} ≤ Lb):
  set Lb' := (Lb : Multiset ℕ).erase 2
  have hLb_sp : (Lb : Multiset ℕ) = 2 ::ₘ Lb' := (Multiset.cons_erase (Multiset.mem_coe.mpr h2b)).symm
  by_cases h22b : 2 ∈ Lb'
  · by_cases hV2_eq6 : V₂ = 6
    · subst hV2_eq6
      exact h1_w3_starC (x₁ := 2) (x₂ := 2) hp4 hd_eq ha_eq hb_eq hc_eq le_rfl (by omega) le_rfl le_rfl
        (by rw [hLb_sp, ← Multiset.cons_erase h22b]; simp [Multiset.insert_eq_cons])
        (by omega) (fun u hu => (hLb_p u hu).1) (fun y hy => (hLc_p y hy).1) hbc_card hb.2.1 hc.2.1
    · -- V₁ ≥ V₂ ≥ 7 and {2, 2} ≤ Lb ⇒ h1_bt_322_gen!
      exfalso
      set Lb'' := Lb'.erase 2
      have hLb'_sp : Lb' = 2 ::ₘ Lb'' := (Multiset.cons_erase h22b).symm
      have hb_eq' : b = 3 ::ₘ 2 ::ₘ 2 ::ₘ (3 ::ₘ Lb'') := by
        rw [hb_eq, hLb_sp, hLb'_sp]
        exact Multiset.ext.mpr fun x => by simp only [Multiset.count_cons]; ac_rfl
      exact h1_bt_322_gen hbt hp4 hsA1 ha_eq ha_cnt1 hd_eq hbc_card hb_eq' (by simp) hb.2.1
        hc_eq (by omega) (by omega) (by omega) ⟨3, Multiset.mem_cons_self _ _, by omega⟩
  · -- 2 ∉ Lb' ⇒ Lb' is all 3s! Since d ≥ 12 and b = 3 :: 3 :: 2 :: Lb', Lb'.card ≥ 2 (so {3, 3} ≤ Lb')!
    have hLb'_all3 : ∀ x ∈ Lb', x = 3 := fun x hx => by
      have := hLb_p x (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hx))
      have hne : x ≠ 2 := fun h => h22b (h ▸ hx); omega
    have hLb'_sum : Lb'.sum = 3 * Lb'.card := by
      have haux : ∀ M : Multiset ℕ, (∀ x ∈ M, x = 3) → M.sum = 3 * M.card := fun M => by
        induction M using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro hM; have ha := hM a (Multiset.mem_cons_self _ _)
          have hs := ih (fun x hx => hM x (Multiset.mem_cons_of_mem hx))
          simp [ha, hs]; omega
      exact haux Lb' hLb'_all3
    have hLb_sum' : Lb.sum = 2 + Lb'.sum := by have := congrArg Multiset.sum hLb_sp; simp at this; omega
    have hLb'_card2 : 2 ≤ Lb'.card := by omega
    have hLb'_ne : Lb' ≠ 0 := fun h => by rw [h] at hLb'_card2; simp at hLb'_card2
    rcases Multiset.exists_mem_of_ne_zero hLb'_ne with ⟨x1, hx1⟩
    have hx1_eq : x1 = 3 := hLb'_all3 x1 hx1; subst hx1_eq
    set Lb'' := Lb'.erase 3
    have hLb'_sp : Lb' = 3 ::ₘ Lb'' := (Multiset.cons_erase hx1).symm
    have hLb''_ne : Lb'' ≠ 0 := fun h => by
      have : Lb''.card + 1 = Lb'.card := by have := congrArg Multiset.card hLb'_sp; simp at this; omega
      rw [h] at this; simp at this; omega
    rcases Multiset.exists_mem_of_ne_zero hLb''_ne with ⟨x2, hx2⟩
    have hx2_eq : x2 = 3 := hLb'_all3 x2 (Multiset.mem_of_mem_erase hx2); subst hx2_eq
    set Lb3 := Lb''.erase 3
    have hLb2_sp : Lb'' = 3 ::ₘ Lb3 := (Multiset.cons_erase hx2).symm
    have h3b : 3 ∈ Lb := Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hx1)
    by_cases hV2_eq6 : V₂ = 6
    · subst hV2_eq6
      exact h1_w3_ch_x1 (w₁ := 2) (v₁ := 1) (w₁' := 1) (v₁' := 2) (w₂ := 2) (v₂ := 4) (d₁ := 3) (d₂ := 5)
        hp4 hd_eq ha_eq hb_eq hc_eq hsC1 h3b
        (fun u hu => (hLb_p u hu).1) (fun y hy => (hLc_p y hy).1) hbc_card hb.2.1 hc.2.1
        (by omega) le_rfl le_rfl (by omega) (by omega) (by omega) rfl rfl (by omega)
        (by omega) (by omega) (by omega) rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases hV2_eq7 : V₂ = 7
    · subst hV2_eq7
      have hsA3 : 3 ≤ sA := by omega
      exact h1_w3_starC (x₁ := 2) (x₂ := 3) hp4 hd_eq ha_eq hb_eq hc_eq le_rfl (by omega) le_rfl (by omega)
        (by rw [hLb_sp, hLb'_sp]; simp [Multiset.insert_eq_cons])
        (by omega) (fun u hu => (hLb_p u hu).1) (fun y hy => (hLc_p y hy).1) hbc_card hb.2.1 hc.2.1
    by_cases hV2_eq8 : V₂ = 8
    · subst hV2_eq8
      have hsA4 : 4 ≤ sA := by omega
      exact h1_w3_starC (x₁ := 3) (x₂ := 3) hp4 hd_eq ha_eq hb_eq hc_eq le_rfl (by omega) (by omega) (by omega)
        (by rw [hLb_sp, hLb'_sp, hLb2_sp]
            exact le_trans (by simp [Multiset.insert_eq_cons]) (Multiset.le_cons_self _ 2))
        (by omega) (fun u hu => (hLb_p u hu).1) (fun y hy => (hLc_p y hy).1) hbc_card hb.2.1 hc.2.1
    · -- V₁ ≥ V₂ ≥ 9 ⇒ h1_o2_sub on (a, c, b) with S = {3, 3, 2} (S.sum = 8 ≤ V₁ - 1)!
      exfalso
      have hb_S : b = ({3, 3, 2} : Multiset ℕ) + (3 ::ₘ 3 ::ₘ Lb3) := by
        rw [hb_eq, hLb_sp, hLb'_sp, hLb2_sp, h1_triple_add]
      exact h1_o2_sub (S := {3, 3, 2}) (fun h => ho2 (ortho2_swap_bc h)) hp4 ha_eq ha_cnt1 hd_eq (by omega)
        (by rw [hc_eq]; exact Multiset.mem_cons_self _ _) (by omega) hb.2.1
        (by rw [hb_S]; exact Multiset.le_add_right _ _) (by decide)
        (by rw [hb_S, Multiset.card_add]; exact Nat.lt_add_of_pos_right (by simp))
        (by decide) (by simp; omega) (by simp; omega) (Or.inl (by omega))

/-- Reusable helper for `W₂ = 3, V₂ ≥ 4, W₁ ≥ 4, sB = 0, sC ≥ 2, sA ≥ 1` (shared by III.3 and III.4!). -/
private lemma h1_caseIII_w23_sC2 {d p sA W₁ V₁ V₂ sC : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hsA1 : 1 ≤ sA) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1) (ha_cnt1 : a.count 1 = sA)
    (hb : Branch d b) (hc : Branch d c)
    (hb_eq : b = W₁ ::ₘ 3 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = V₁ ::ₘ V₂ ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate sC 1)) (hc_cnt1 : c.count 1 = sC)
    (hW1 : 4 ≤ W₁) (hV2 : 4 ≤ V₂) (hV21 : V₂ ≤ V₁) (hsC2 : 2 ≤ sC)
    (hLb_ne : Lb ≠ []) (hLb_p : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ 3) (hLc_p : ∀ y ∈ Lc, 2 ≤ y)
    (hbc_card : b.card + c.card = p + 3)
    (hbt : ¬ OrthoBTPred d a b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcard_L : Lb.length + Lc.length + sC + 4 = p + 3 := by
    rw [hb_eq, hc_eq] at hbc_card; simp at hbc_card; omega
  have hbs : W₁ + 3 + Lb.sum = d := by have := hb.2.1; rw [hb_eq] at this; simp at this; omega
  have hcs : V₁ + V₂ + Lc.sum + sC = d := by have := hc.2.1; rw [hc_eq] at this; simp at this; omega
  -- 1) W₁ = 4 ⇒ h1_bt_sing0 on (a, c, b) with B1 = {4}!
  by_cases hW1_4 : W₁ = 4
  · exfalso
    set Br := 3 ::ₘ (Lb : Multiset ℕ)
    have hb_eq' : b = 4 ::ₘ Br := by rw [hb_eq, hW1_4]
    exact h1_bt_sing0 (fun h => hbt (orthoBT_swap_bc h)) hp4 ha_eq ha_cnt1 hd_eq hc_eq hc_cnt1 hb_eq'
      (by simp [Br]) (by omega) (by omega) le_rfl (by omega) (by omega)
      (Or.inr hsC2) (Or.inl ⟨3, Multiset.mem_cons_self _ _, le_rfl⟩) (fun ⟨_, h⟩ => by omega)
  -- 2) W₁ ≥ 5: if 2 ∈ Lb ⇒ h1_m0_333_core with M₂ = ({1, 2}, {2, 1})!
  by_cases h2b : 2 ∈ Lb
  · set Lb' := (Lb : Multiset ℕ).erase 2
    have hLb_sp : (Lb : Multiset ℕ) = 2 ::ₘ Lb' := (Multiset.cons_erase (Multiset.mem_coe.mpr h2b)).symm
    have hB_eq' : b = W₁ ::ₘ 3 ::ₘ (Lb' + {2}) := by rw [hb_eq, hLb_sp, multiset_add_singleton]
    have hC_eq' : c = V₁ ::ₘ V₂ ::ₘ (((Lc : Multiset ℕ) + Multiset.replicate (sC - 1) 1) + {1}) := by
      rw [hc_eq, show Multiset.replicate sC 1 = Multiset.replicate (sC - 1) 1 + {1} by
        rw [← Multiset.replicate_one, ← Multiset.replicate_add, show sC - 1 + 1 = sC by omega]]
      ext x; simp [Multiset.count_cons, Multiset.count_add]; omega
    have ht₂ : HasMultiTreeEdgeAt 3 (1 ::ₘ ({2} : Multiset ℕ)) (2 ::ₘ ({1} : Multiset ℕ)) 1 2 :=
      universal_multiTree_edgeAt 3 (by simp) le_rfl (by omega) (by omega)
        (fun x hx => by simp at hx; omega) (fun y hy => by simp at hy; omega)
        (by simp) (by simp) (by simp) (Or.inr (by simp))
    have hres := h1_m0_333_core (d := d) (p := p) (sA := sA) (hW := W₁) (hV := V₁) (pW := 3) (pV := V₂)
      (w₂ := 1) (v₂ := 2) (d₂ := 3) (B₁' := Lb') (B₂' := {2})
      (C₁' := (Lc : Multiset ℕ) + Multiset.replicate (sC - 1) 1) (C₂' := {1})
      hp4 hd_eq (by omega) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
      le_rfl (by omega)
      (fun x hx => by have := (hLb_p x (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hx))).1; omega)
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h
        · have := hLc_p y (Multiset.mem_coe.mp h); omega
        · rw [Multiset.eq_of_mem_replicate h]; omega)
      (by have : Lb'.card + 1 = Lb.length := by have := congrArg Multiset.card hLb_sp; simp at this; omega
          simp; omega)
      (by simp)
      (by have : Lb'.sum + 2 = Lb.sum := by have := congrArg Multiset.sum hLb_sp; simp at this; omega
          simp; omega)
      (by simp; omega) (by simp) (by simp) ht₂
      (Or.inr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
    rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres
  -- 3) 2 ∉ Lb ⇒ 3 ∈ Lb!
  have h3b : 3 ∈ Lb := by
    rcases List.exists_mem_of_ne_nil Lb hLb_ne with ⟨x, hx⟩
    have := hLb_p x hx; have : x ≠ 2 := fun h => h2b (h ▸ hx); rwa [show x = 3 by omega] at hx
  by_cases hV2_4 : V₂ = 4
  · subst hV2_4
    exact h1_w3_ch_x1 (w₁ := 1) (v₁ := 2) (w₁' := 2) (v₁' := 1) (w₂ := 1) (v₂ := 3) (d₁ := 3) (d₂ := 4)
      hp4 hd_eq ha_eq hb_eq hc_eq (by omega) h3b
      (fun u hu => (hLb_p u hu).1) hLc_p hbc_card hb.2.1 hc.2.1
      le_rfl (by omega) (by omega) le_rfl (by omega) (by omega) rfl rfl (by omega)
      le_rfl (by omega) (by omega) rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  · -- V₂ ≥ 5 ⇒ h1_m0_333_core with M₂ = ({1, 3}, {3, 1})!
    set Lb' := (Lb : Multiset ℕ).erase 3
    have hLb_sp : (Lb : Multiset ℕ) = 3 ::ₘ Lb' := (Multiset.cons_erase (Multiset.mem_coe.mpr h3b)).symm
    have hB_eq' : b = W₁ ::ₘ 3 ::ₘ (Lb' + {3}) := by rw [hb_eq, hLb_sp, multiset_add_singleton]
    have hC_eq' : c = V₁ ::ₘ V₂ ::ₘ (((Lc : Multiset ℕ) + Multiset.replicate (sC - 1) 1) + {1}) := by
      rw [hc_eq, show Multiset.replicate sC 1 = Multiset.replicate (sC - 1) 1 + {1} by
        rw [← Multiset.replicate_one, ← Multiset.replicate_add, show sC - 1 + 1 = sC by omega]]
      ext x; simp [Multiset.count_cons, Multiset.count_add]; omega
    have ht₂ : HasMultiTreeEdgeAt 4 (1 ::ₘ ({3} : Multiset ℕ)) (3 ::ₘ ({1} : Multiset ℕ)) 1 3 :=
      universal_multiTree_edgeAt 4 (by simp) le_rfl (by omega) (by omega)
        (fun x hx => by simp at hx; omega) (fun y hy => by simp at hy; omega)
        (by simp) (by simp) (by simp) (Or.inr (by simp))
    have hres := h1_m0_333_core (d := d) (p := p) (sA := sA) (hW := W₁) (hV := V₁) (pW := 3) (pV := V₂)
      (w₂ := 1) (v₂ := 3) (d₂ := 4) (B₁' := Lb') (B₂' := {3})
      (C₁' := (Lc : Multiset ℕ) + Multiset.replicate (sC - 1) 1) (C₂' := {1})
      hp4 hd_eq (by omega) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
      (fun x hx => by have := (hLb_p x (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hx))).1; omega)
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h
        · have := hLc_p y (Multiset.mem_coe.mp h); omega
        · rw [Multiset.eq_of_mem_replicate h]; omega)
      (by have : Lb'.card + 1 = Lb.length := by have := congrArg Multiset.card hLb_sp; simp at this; omega
          simp; omega)
      (by simp)
      (by have : Lb'.sum + 3 = Lb.sum := by have := congrArg Multiset.sum hLb_sp; simp at this; omega
          simp; omega)
      (by simp; omega) (by simp) (by simp) ht₂
      (Or.inr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
    rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres

/-- Subcase III.3: `sB = 0, sC ≥ 3, sA ≥ 1, W₁ ≥ 4, V₁ ≥ 4, ¬(W₂ = 3 ∧ V₂ = 3)`. -/
private lemma h1_caseIII_sC3 {d p sA W₁ W₂ V₁ V₂ sC : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hsA1 : 1 ≤ sA) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1) (ha_cnt1 : a.count 1 = sA)
    (hb : Branch d b) (hc : Branch d c)
    (hb_eq : b = W₁ ::ₘ W₂ ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = V₁ ::ₘ V₂ ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate sC 1)) (hc_cnt1 : c.count 1 = sC)
    (hW1 : 4 ≤ W₁) (hV1 : 4 ≤ V₁) (hW2 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁)
    (hV2 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁) (hWV2 : 7 ≤ W₂ + V₂) (hsC3 : 3 ≤ sC)
    (hLb_ne : Lb ≠ []) (hLb_p : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ W₂) (hLc_p : ∀ y ∈ Lc, 2 ≤ y)
    (hbc_card : b.card + c.card = p + 3)
    (hbt : ¬ OrthoBTPred d a b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcard_L : Lb.length + Lc.length + sC + 4 = p + 3 := by
    rw [hb_eq, hc_eq] at hbc_card; simp at hbc_card; omega
  have hbs : W₁ + W₂ + Lb.sum = d := by have := hb.2.1; rw [hb_eq] at this; simp at this; omega
  have hcs : V₁ + V₂ + Lc.sum + sC = d := by have := hc.2.1; rw [hc_eq] at this; simp at this; omega
  by_cases hW2_3 : W₂ = 3
  · subst hW2_3
    exact h1_caseIII_w23_sC2 hp4 hsA1 hd_eq ha_eq ha_cnt1 hb hc hb_eq hc_eq hc_cnt1
      hW1 (by omega) hV21 (by omega) hLb_ne hLb_p hLc_p hbc_card hbt
  by_cases h44 : W₁ = 4 ∧ V₁ = 4
  · rcases h44 with ⟨rfl, rfl⟩
    have hW2_4 : W₂ = 4 := by omega
    subst hW2_4
    by_cases hV2_3 : V₂ = 3
    · subst hV2_3
      exact h1_star3_111_w46 hp4 hsA1 hd_eq ha_eq hb_eq hc_eq le_rfl (by omega) (by omega)
        (Or.inl rfl) (fun x hx => (hLb_p x hx).1) hLc_p hbc_card hb.2.1 hc.2.1
    · exfalso
      set Br := 4 ::ₘ (Lb : Multiset ℕ)
      have hb_eq' : b = 4 ::ₘ Br := hb_eq
      exact h1_bt_sing0 (fun h => hbt (orthoBT_swap_bc h)) hp4 ha_eq ha_cnt1 hd_eq hc_eq hc_cnt1 hb_eq'
        (by simp [Br]) (by omega) (by omega) le_rfl (by omega) le_rfl
        (Or.inr (by omega)) (Or.inl ⟨4, Multiset.mem_cons_self _ _, by omega⟩) (fun ⟨_, h⟩ => by omega)
  · -- W₂ ≥ 4 and W₁ + V₁ ≥ 9 and sC ≥ 3 ⇒ M₀ = ({3},{3},{3}) + M₂ = star3_B(1, 1, 1)!
    have hB_eq' : b = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + 0) := by rw [hb_eq, add_zero]
    have hC_eq' : c = V₁ ::ₘ V₂ ::ₘ (((Lc : Multiset ℕ) + Multiset.replicate (sC - 2) 1) + ({1, 1} : Multiset ℕ)) := by
      rw [hc_eq, show Multiset.replicate sC 1 = Multiset.replicate (sC - 2) 1 + ({1, 1} : Multiset ℕ) by
        rw [show ({1, 1} : Multiset ℕ) = Multiset.replicate 2 1 by decide, ← Multiset.replicate_add,
          show sC - 2 + 2 = sC by omega]]
      ext x; simp [Multiset.count_cons, Multiset.count_add]; omega
    have ht₂ : HasMultiTreeEdgeAt 3 (3 ::ₘ (0 : Multiset ℕ)) (1 ::ₘ ({1, 1} : Multiset ℕ)) 3 1 := by
      simpa [Multiset.cons_zero] using edgeAt_star3_B (v₂ := 1) (y₁ := 1) (y₂ := 1) le_rfl le_rfl le_rfl
    have hres := h1_m0_333_core (d := d) (p := p) (sA := sA) (hW := W₁) (hV := V₁) (pW := W₂) (pV := V₂)
      (w₂ := 3) (v₂ := 1) (d₂ := 3) (B₁' := (Lb : Multiset ℕ)) (B₂' := 0)
      (C₁' := (Lc : Multiset ℕ) + Multiset.replicate (sC - 2) 1) (C₂' := {1, 1})
      hp4 hd_eq hW1 hV1 (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
      le_rfl (by omega)
      (fun x hx => by have := (hLb_p x (Multiset.mem_coe.mp hx)).1; omega)
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h
        · have := hLc_p y (Multiset.mem_coe.mp h); omega
        · rw [Multiset.eq_of_mem_replicate h]; omega)
      (by simp; omega) (by simp) (by simp; omega) (by simp; omega) (by simp) (by simp) ht₂
      (Or.inr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
    rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres

/-- Subcase III.4: `sB = 0, sC = 2, sA ≥ 1, W₁ ≥ 4, V₁ ≥ 4, ¬(W₂ = 3 ∧ V₂ = 3)`. -/
private lemma h1_caseIII_sC2 {d p sA W₁ W₂ V₁ V₂ : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hsA1 : 1 ≤ sA) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1) (ha_cnt1 : a.count 1 = sA)
    (hb : Branch d b) (hc : Branch d c)
    (hb_eq : b = W₁ ::ₘ W₂ ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = V₁ ::ₘ V₂ ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate 2 1)) (hc_cnt1 : c.count 1 = 2)
    (hW1 : 4 ≤ W₁) (hV1 : 4 ≤ V₁) (hW2 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁)
    (hV2 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁) (hWV2 : 7 ≤ W₂ + V₂)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_ne : Lb ≠ []) (hLc_ne : Lc ≠ [])
    (hLb_p : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ W₂) (hLc_p : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ V₂)
    (hbc_card : b.card + c.card = p + 3)
    (hbt : ¬ OrthoBTPred d a b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcard_L : Lb.length + Lc.length + 2 + 4 = p + 3 := by
    rw [hb_eq, hc_eq] at hbc_card; simp at hbc_card; omega
  have hbs : W₁ + W₂ + Lb.sum = d := by have := hb.2.1; rw [hb_eq] at this; simp at this; omega
  have hcs : V₁ + V₂ + Lc.sum + 2 = d := by have := hc.2.1; rw [hc_eq] at this; simp at this; omega
  set x₀ := Lb.head hLb_ne
  set y₀ := Lc.head hLc_ne
  have hx₀_mem : x₀ ∈ Lb := List.head_mem hLb_ne
  have hy₀_mem : y₀ ∈ Lc := List.head_mem hLc_ne
  have hx₀_p : 2 ≤ x₀ ∧ x₀ ≤ W₂ := hLb_p x₀ hx₀_mem
  have hy₀_p : 2 ≤ y₀ ∧ y₀ ≤ V₂ := hLc_p y₀ hy₀_mem
  have htop := h1_top4_xy_bound (sB := 0) (sC := 2) hd_eq hLb_ne hLc_ne hsb hsc
    (fun x hx => (hLb_p x hx).1) (fun y hy => (hLc_p y hy).1) (by omega) (by omega) (by omega)
  -- 1) W₂ = 3 ⇒ shared helper h1_caseIII_w23_sC2!
  by_cases hW2_3 : W₂ = 3
  · subst hW2_3
    exact h1_caseIII_w23_sC2 hp4 hsA1 hd_eq ha_eq ha_cnt1 hb hc hb_eq hc_eq hc_cnt1
      hW1 (by omega) hV21 le_rfl hLb_ne hLb_p (fun y hy => (hLc_p y hy).1) hbc_card hbt
  -- 2) V₂ = 3:
  by_cases hV2_3 : V₂ = 3
  · subst hV2_3
    by_cases h46 : W₂ = 4 ∨ W₂ = 6
    · exact h1_star3_111_w46 hp4 hsA1 hd_eq ha_eq hb_eq hc_eq hW21 (by omega) le_rfl h46
        (fun x hx => (hLb_p x hx).1) (fun y hy => (hLc_p y hy).1) hbc_card hb.2.1 hc.2.1
    by_cases hW2_5 : W₂ = 5
    · subst hW2_5
      by_cases h2c : 2 ∈ Lc
      · exact h1_star3_y1_v3 hp4 hd_eq ha_eq hb_eq hc_eq (by omega) (by omega) (by omega) h2c le_rfl
          (Or.inl ⟨rfl, by omega⟩) (fun x hx => (hLb_p x hx).1) (fun z hz => (hLc_p z hz).1)
          hbc_card hb.2.1 hc.2.1
      · exfalso
        have h3c : 3 ∈ Lc := by
          rcases List.exists_mem_of_ne_nil Lc hLc_ne with ⟨y, hy⟩
          have := hLc_p y hy; have : y ≠ 2 := fun h => h2c (h ▸ hy); rwa [show y = 3 by omega] at hy
        set Lc' := (Lc : Multiset ℕ).erase 3
        have hLc_sp : (Lc : Multiset ℕ) = 3 ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr h3c)).symm
        have hb_eq' : b = 5 ::ₘ (W₁ ::ₘ (Lb : Multiset ℕ)) := by rw [hb_eq, Multiset.cons_swap]
        have hc_eq' : c = 3 ::ₘ V₁ ::ₘ 3 ::ₘ (Lc' + Multiset.replicate 2 1) := by
          rw [hc_eq, hLc_sp, Multiset.cons_add]
          exact Multiset.ext.mpr fun x => by simp only [Multiset.count_cons]; ac_rfl
        exact h1_bt_csing11 hbt hp4 ha_eq ha_cnt1 hd_eq hbc_card hb_eq' (by simp) hb.2.1
          hc_eq' (by omega) (by omega) le_rfl (by omega) (by omega)
          (Or.inl ⟨W₁, Multiset.mem_cons_self _ _, by omega⟩) (fun ⟨h, _⟩ => by omega)
    · -- W₂ ≥ 7, V₂ = 3 ⇒ 2 + y₀ ≤ 5 < W₂ and 2 + y₀ ≤ 3 + sA (by htop!) ⇒ M₀ = ({3},{3},{3}) + star3_B(1, y₀, 1)!
      set Lc' := (Lc : Multiset ℕ).erase y₀
      have hLc_sp : (Lc : Multiset ℕ) = y₀ ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr hy₀_mem)).symm
      have hB_eq' : b = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + 0) := by rw [hb_eq, add_zero]
      have hC_eq' : c = V₁ ::ₘ 3 ::ₘ ((Lc' + Multiset.replicate 1 1) + ({y₀, 1} : Multiset ℕ)) := by
        rw [hc_eq, hLc_sp, h1_add_rep2, h1_add_rep1, h1_add_pair, h1_add_rep1]
        exact Multiset.ext.mpr fun x => by simp only [Multiset.count_cons]; ac_rfl
      have ht₂ : HasMultiTreeEdgeAt (2 + y₀) ((2 + y₀) ::ₘ (0 : Multiset ℕ)) (1 ::ₘ ({y₀, 1} : Multiset ℕ)) (2 + y₀) 1 := by
        have h0 := edgeAt_star3_B (v₂ := 1) (y₁ := y₀) (y₂ := 1) le_rfl (by omega) le_rfl
        have heq : 1 + y₀ + 1 = 2 + y₀ := by omega
        rw [heq] at h0; simpa [Multiset.cons_zero] using h0
      have hres := h1_m0_333_core (d := d) (p := p) (sA := sA) (hW := W₁) (hV := V₁) (pW := W₂) (pV := 3)
        (w₂ := 2 + y₀) (v₂ := 1) (d₂ := 2 + y₀) (B₁' := (Lb : Multiset ℕ)) (B₂' := 0)
        (C₁' := Lc' + Multiset.replicate 1 1) (C₂' := {y₀, 1})
        hp4 hd_eq (by omega) hV1 (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
        (by omega) (by omega)
        (fun x hx => by have := (hLb_p x (Multiset.mem_coe.mp hx)).1; omega)
        (fun y hy => by
          rcases Multiset.mem_add.mp hy with h | h
          · have := (hLc_p y (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase h))).1; omega
          · rw [Multiset.eq_of_mem_replicate h]; omega)
        (by have : Lc'.card + 1 = Lc.length := by have := congrArg Multiset.card hLc_sp; simp at this; omega
            simp; omega)
        (by simp) (by simp; omega)
        (by have : Lc'.sum + y₀ = Lc.sum := by have := congrArg Multiset.sum hLc_sp; simp at this; omega
            simp; omega)
        (by simp) (by simp; omega) ht₂
        (Or.inr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
      rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres
  -- 3) Now W₂ ≥ 4 and V₂ ≥ 4!
  -- 3a) W₂ ≤ V₁ ⇒ W₂ ≤ 4 + sA (by htop!) ⇒ h1_bt_sing0(B1 = {W₂})!
  by_cases hW2_le : W₂ ≤ V₁
  · exfalso
    set Br := W₁ ::ₘ (Lb : Multiset ℕ)
    have hb_eq' : b = W₂ ::ₘ Br := by rw [hb_eq, Multiset.cons_swap]
    exact h1_bt_sing0 (fun h => hbt (orthoBT_swap_bc h)) hp4 ha_eq ha_cnt1 hd_eq hc_eq hc_cnt1 hb_eq'
      (by simp [Br]) (by omega) (by omega) (by omega) (by omega) hW2_le
      (Or.inr le_rfl) (Or.inl ⟨W₁, Multiset.mem_cons_self _ _, by omega⟩) (fun ⟨_, h⟩ => by omega)
  -- 3b) V₁ < W₂ (so W₁ ≥ W₂ ≥ 5, W₁ + V₁ ≥ 9)!
  -- Try M₀ = ({3},{3},{3}) + M₂ = ({1, x₀}, {x₀, 1})!
  by_cases hm0_x : x₀ < V₂ ∧ x₀ + 1 ≤ 3 + sA
  · set Lb' := (Lb : Multiset ℕ).erase x₀
    have hLb_sp : (Lb : Multiset ℕ) = x₀ ::ₘ Lb' := (Multiset.cons_erase (Multiset.mem_coe.mpr hx₀_mem)).symm
    have hB_eq' : b = W₁ ::ₘ W₂ ::ₘ (Lb' + {x₀}) := by rw [hb_eq, hLb_sp, multiset_add_singleton]
    have hC_eq' : c = V₁ ::ₘ V₂ ::ₘ (((Lc : Multiset ℕ) + Multiset.replicate 1 1) + {1}) := by
      rw [hc_eq, h1_add_rep2, h1_add_rep1, add_comm _ ({1} : Multiset ℕ), Multiset.singleton_add]
    have ht₂ : HasMultiTreeEdgeAt (x₀ + 1) (1 ::ₘ ({x₀} : Multiset ℕ)) (x₀ ::ₘ ({1} : Multiset ℕ)) 1 x₀ :=
      universal_multiTree_edgeAt (x₀ + 1) (by simp) le_rfl (by omega) (by omega)
        (fun x hx => by simp at hx; omega) (fun y hy => by simp at hy; omega)
        (by simp; omega) (by simp) (by simp; omega) (Or.inr (by simp))
    have hres := h1_m0_333_core (d := d) (p := p) (sA := sA) (hW := W₁) (hV := V₁) (pW := W₂) (pV := V₂)
      (w₂ := 1) (v₂ := x₀) (d₂ := x₀ + 1) (B₁' := Lb') (B₂' := {x₀})
      (C₁' := (Lc : Multiset ℕ) + Multiset.replicate 1 1) (C₂' := {1})
      hp4 hd_eq (by omega) hV1 (by omega) le_rfl (by omega) (by omega) hm0_x.1 (by omega)
      (by omega) hm0_x.2
      (fun x hx => by have := (hLb_p x (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hx))).1; omega)
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h
        · have := (hLc_p y (Multiset.mem_coe.mp h)).1; omega
        · rw [Multiset.eq_of_mem_replicate h]; omega)
      (by have : Lb'.card + 1 = Lb.length := by have := congrArg Multiset.card hLb_sp; simp at this; omega
          simp; omega)
      (by simp)
      (by have : Lb'.sum + x₀ = Lb.sum := by have := congrArg Multiset.sum hLb_sp; simp at this; omega
          simp; omega)
      (by simp; omega) (by simp; omega) (by simp) ht₂
      (Or.inr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
    rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres
  -- Try M₀ = ({3},{3},{3}) + M₂ = star3_B(1, y₀, 1)!
  by_cases hm0_y : 2 + y₀ < W₂ ∧ 2 + y₀ ≤ 3 + sA
  · set Lc' := (Lc : Multiset ℕ).erase y₀
    have hLc_sp : (Lc : Multiset ℕ) = y₀ ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr hy₀_mem)).symm
    have hB_eq' : b = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + 0) := by rw [hb_eq, add_zero]
    have hC_eq' : c = V₁ ::ₘ V₂ ::ₘ ((Lc' + Multiset.replicate 1 1) + ({y₀, 1} : Multiset ℕ)) := by
      rw [hc_eq, hLc_sp, h1_add_rep2, h1_add_rep1, h1_add_pair, h1_add_rep1]
      exact Multiset.ext.mpr fun x => by simp only [Multiset.count_cons]; ac_rfl
    have ht₂ : HasMultiTreeEdgeAt (2 + y₀) ((2 + y₀) ::ₘ (0 : Multiset ℕ)) (1 ::ₘ ({y₀, 1} : Multiset ℕ)) (2 + y₀) 1 := by
      have h0 := edgeAt_star3_B (v₂ := 1) (y₁ := y₀) (y₂ := 1) le_rfl (by omega) le_rfl
      have heq : 1 + y₀ + 1 = 2 + y₀ := by omega
      rw [heq] at h0; simpa [Multiset.cons_zero] using h0
    have hres := h1_m0_333_core (d := d) (p := p) (sA := sA) (hW := W₁) (hV := V₁) (pW := W₂) (pV := V₂)
      (w₂ := 2 + y₀) (v₂ := 1) (d₂ := 2 + y₀) (B₁' := (Lb : Multiset ℕ)) (B₂' := 0)
      (C₁' := Lc' + Multiset.replicate 1 1) (C₂' := {y₀, 1})
      hp4 hd_eq (by omega) hV1 (by omega) (by omega) hm0_y.1 le_rfl (by omega) (by omega)
      (by omega) hm0_y.2
      (fun x hx => by have := (hLb_p x (Multiset.mem_coe.mp hx)).1; omega)
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h
        · have := (hLc_p y (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase h))).1; omega
        · rw [Multiset.eq_of_mem_replicate h]; omega)
      (by have : Lc'.card + 1 = Lc.length := by have := congrArg Multiset.card hLc_sp; simp at this; omega
          simp; omega)
      (by simp) (by simp; omega)
      (by have : Lc'.sum + y₀ = Lc.sum := by have := congrArg Multiset.sum hLc_sp; simp at this; omega
          simp; omega)
      (by simp) (by simp; omega) ht₂
      (Or.inr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
    rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres
  -- Remaining: V₂ ≤ x₀ and W₂ ≤ y₀ + 2!
  -- If W₂ - 2 = y₀ and W₂ ≤ 4 + sA ⇒ h1_bt_csing11(W = W₂)!
  by_cases hcs : W₂ - 2 = y₀
  · exfalso
    set Lc' := (Lc : Multiset ℕ).erase y₀
    have hLc_sp : (Lc : Multiset ℕ) = y₀ ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr hy₀_mem)).symm
    have hb_eq' : b = W₂ ::ₘ (W₁ ::ₘ (Lb : Multiset ℕ)) := by rw [hb_eq, Multiset.cons_swap]
    have hc_eq' : c = (W₂ - 2) ::ₘ V₁ ::ₘ V₂ ::ₘ (Lc' + Multiset.replicate 2 1) := by
      rw [hc_eq, hLc_sp, hcs, Multiset.cons_add]
      exact Multiset.ext.mpr fun x => by simp only [Multiset.count_cons]; ac_rfl
    exact h1_bt_csing11 hbt hp4 ha_eq ha_cnt1 hd_eq hbc_card hb_eq' (by simp) hb.2.1
      hc_eq' (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl ⟨W₁, Multiset.mem_cons_self _ _, by omega⟩) (fun ⟨h, _⟩ => by omega)
  · -- Now W₂ = V₂ + 1, V₁ = V₂, x₀ ∈ {V₂, V₂ + 1}, y₀ ∈ {V₂ - 1, V₂} ⇒ Triangle3Tree(x₀, y₀)!
    set Lb' := (Lb : Multiset ℕ).erase x₀
    set Lc' := (Lc : Multiset ℕ).erase y₀
    have hLb_sp : (Lb : Multiset ℕ) = x₀ ::ₘ Lb' := (Multiset.cons_erase (Multiset.mem_coe.mpr hx₀_mem)).symm
    have hLc_sp : (Lc : Multiset ℕ) = y₀ ::ₘ Lc' := (Multiset.cons_erase (Multiset.mem_coe.mpr hy₀_mem)).symm
    have hB_eq' : b = W₁ ::ₘ x₀ ::ₘ W₂ ::ₘ Lb' := by rw [hb_eq, hLb_sp, Multiset.cons_swap W₂ x₀]
    have hC_eq' : c = V₁ ::ₘ y₀ ::ₘ V₂ ::ₘ (Lc' + Multiset.replicate 2 1) := by
      rw [hc_eq, hLc_sp, Multiset.cons_add, Multiset.cons_swap V₂ y₀]
    have hres := h1_tri_f3 (d := d) (p := p) (sA := sA)
      (hW₁ := W₁) (hW₂ := W₂) (W₃ := x₀) (hV₁ := V₁) (hV₂ := V₂) (V₃ := y₀)
      (w₂₁ := 2) (v₂₁ := 1) (w₂₃ := 1) (v₂₃ := 2)
      (w₃₁ := 1) (v₃₁ := x₀ - y₀ + 2) (w₃₂ := x₀ - 1) (v₃₂ := y₀ - 2) (d₃ := x₀)
      (Lb₃ := Lb') (Lc₃ := Lc' + Multiset.replicate 2 1)
      hp4 hd_eq
      (fun x hx => by have := (hLb_p x (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hx))).1; omega)
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h
        · have := (hLc_p y (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase h))).1; omega
        · rw [Multiset.eq_of_mem_replicate h]; omega)
      (by have h1 : Lb'.card + 1 = Lb.length := by have := congrArg Multiset.card hLb_sp; simp at this; omega
          have h2 : Lc'.card + 1 = Lc.length := by have := congrArg Multiset.card hLc_sp; simp at this; omega
          simp; omega)
      (by have h1 : Lb'.sum + x₀ = Lb.sum := by have := congrArg Multiset.sum hLb_sp; simp at this; omega
          omega)
      (by have h2 : Lc'.sum + y₀ = Lc.sum := by have := congrArg Multiset.sum hLc_sp; simp at this; omega
          simp; omega)
      (Or.inr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
      (by omega) le_rfl le_rfl (by omega) (by omega) (by omega) rfl rfl (by omega)
      le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [← ha_eq, ← hB_eq', ← hC_eq'] at hres; exact hres

private def x1Ok (sA hW hV pW pV x : Nat) : Prop :=
  (pV + 2 ≤ pW + x ∧ x < pV ∧ 1 ≤ pV - x ∧ pV - x < pW ∧ 3 ≤ (pV - x) + (pV - 1) ∧
    pW + x + 1 ≤ 6 + sA ∧ pW + x < pV + hV ∧ 3 ≤ (hW - 1) + (hV - (pW + x - pV))) ∨
  (pW + x ≤ pV ∧ 2 ≤ pW ∧ 3 ≤ pW + x - 1 ∧ pW + x - 1 ≤ pV ∧ 3 ≤ (pW - 1) + (pW + x - 2) ∧
    pV + 2 ≤ 6 + sA ∧ pV + 2 < hW + pW + x ∧ 3 ≤ (hW - (pV + 2 - pW - x)) + (hV - 1))

private def autoOk (sA hW hV pW pV w2 v2 d2 : Nat) : Prop :=
  1 ≤ w2 ∧ w2 < pW ∧ 1 ≤ v2 ∧ v2 < pV ∧ 3 ≤ w2 + v2 ∧ 3 ≤ (pW - w2) + (pV - v2) ∧
  pW - w2 ≠ pV - v2 ∧ 3 ≤ d2 ∧
  let w1p := pW - w2
  let v1p := pV - v2
  let d1 := max 3 (max (w1p + 1) (v1p + 1))
  let w1 := d1 - w1p
  let v1 := d1 - v1p
  d1 + d2 ≤ 6 + sA ∧ 1 ≤ w1 ∧ w1 < hW ∧ 1 ≤ v1 ∧ v1 < hV ∧
  3 ≤ w1 + v1 ∧ 3 ≤ (hW - w1) + (hV - v1)

private def m0StarOk (sA hW hV pW pV w2 v2 d2 : Nat) : Prop :=
  4 ≤ hW ∧ 4 ≤ hV ∧ 9 ≤ hW + hV ∧
  1 ≤ w2 ∧ w2 < pW ∧ 1 ≤ v2 ∧ v2 < pV ∧ 3 ≤ (pW - w2) + (pV - v2) ∧ 3 ≤ d2 ∧ d2 ≤ 3 + sA

private def triPairOk (sA hW1 hV1 hW2 hV2 W3 V3 : Nat) : Prop :=
  (W3 = 3 ∧ V3 = 3) ∨
  (2 ≤ W3 ∧ 3 ≤ V3 ∧ 3 ≤ (W3 - 1) + (V3 - 2) ∧ W3 - 1 ≠ V3 - 2 ∧
    let d3 := max 3 (max W3 (V3 - 1))
    d3 ≤ 3 + sA ∧ 2 < hW1 ∧ 1 < hV1 ∧ 3 ≤ (hW1 - 2) + (hV1 - 1) ∧
    d3 - (W3 - 1) < hW2 ∧ d3 - (V3 - 2) < hV2 ∧
    3 ≤ (d3 - (W3 - 1)) + (d3 - (V3 - 2)) ∧
    3 ≤ (hW2 - (d3 - (W3 - 1))) + (hV2 - (d3 - (V3 - 2)))) ∨
  (3 ≤ W3 ∧ 2 ≤ V3 ∧ 3 ≤ (W3 - 2) + (V3 - 1) ∧ W3 - 2 ≠ V3 - 1 ∧
    let d3 := max 3 (max (W3 - 1) V3)
    d3 ≤ 3 + sA ∧ 1 < hW1 ∧ 2 < hV1 ∧ 3 ≤ (hW1 - 1) + (hV1 - 2) ∧
    d3 - (W3 - 2) < hW2 ∧ d3 - (V3 - 1) < hV2 ∧
    3 ≤ (d3 - (W3 - 2)) + (d3 - (V3 - 1)) ∧
    3 ≤ (hW2 - (d3 - (W3 - 2))) + (hV2 - (d3 - (V3 - 1))))

private def o2TriOk (sA W s1 s2 s3 : Nat) : Prop :=
  7 ≤ s1 + s2 + s3 ∧ s1 + s2 + s3 ≤ 7 + sA ∧ s1 + s2 + s3 + 1 ≤ W

private def o2TriEqOk (sA W s1 s2 s3 : Nat) : Prop :=
  8 ≤ s1 + s2 + s3 ∧ s1 + s2 + s3 ≤ 8 + sA ∧ s1 + s2 + s3 = W

private lemma autoOk_lt {sA hW hV pW pV w2 v2 d2 : Nat}
    (h : 1 ≤ w2 ∧ w2 < pW ∧ 1 ≤ v2 ∧ v2 < pV ∧ 3 ≤ w2 + v2 ∧
      pW - w2 < pV - v2 ∧ 3 ≤ d2 ∧ (pV - v2) + 1 + d2 ≤ 6 + sA ∧
      (pV - v2) + 1 - (pW - w2) < hW ∧ 1 < hV ∧
      3 ≤ (hW - ((pV - v2) + 1 - (pW - w2))) + (hV - 1)) :
    autoOk sA hW hV pW pV w2 v2 d2 := by
  unfold autoOk; dsimp only
  have hmax : max 3 (max (pW - w2 + 1) (pV - v2 + 1)) = pV - v2 + 1 := by omega
  rw [hmax]; omega

private lemma autoOk_gt {sA hW hV pW pV w2 v2 d2 : Nat}
    (h : 1 ≤ w2 ∧ w2 < pW ∧ 1 ≤ v2 ∧ v2 < pV ∧ 3 ≤ w2 + v2 ∧
      pV - v2 < pW - w2 ∧ 3 ≤ d2 ∧ (pW - w2) + 1 + d2 ≤ 6 + sA ∧
      1 < hW ∧ (pW - w2) + 1 - (pV - v2) < hV ∧
      3 ≤ (hW - 1) + (hV - ((pW - w2) + 1 - (pV - v2)))) :
    autoOk sA hW hV pW pV w2 v2 d2 := by
  unfold autoOk; dsimp only
  have hmax : max 3 (max (pW - w2 + 1) (pV - v2 + 1)) = pW - w2 + 1 := by omega
  rw [hmax]; omega

private lemma triPairOk_b1_w {sA hW1 hV1 hW2 hV2 W3 V3 : Nat}
    (h : 3 ≤ W3 ∧ 3 ≤ V3 ∧ V3 ≤ W3 ∧ W3 ≤ 3 + sA ∧ 2 < hW1 ∧ 1 < hV1 ∧
      3 ≤ (hW1 - 2) + (hV1 - 1) ∧ 1 < hW2 ∧ W3 - (V3 - 2) < hV2 ∧
      3 ≤ 1 + (W3 - (V3 - 2)) ∧ 3 ≤ (hW2 - 1) + (hV2 - (W3 - (V3 - 2)))) :
    triPairOk sA hW1 hV1 hW2 hV2 W3 V3 := by
  right; left; dsimp only
  have hmax : max 3 (max W3 (V3 - 1)) = W3 := by omega
  rw [hmax]; omega

private lemma triPairOk_b1_v {sA hW1 hV1 hW2 hV2 W3 V3 : Nat}
    (h : 2 ≤ W3 ∧ W3 + 2 ≤ V3 ∧ V3 - 1 ≤ 3 + sA ∧ 2 < hW1 ∧ 1 < hV1 ∧
      3 ≤ (hW1 - 2) + (hV1 - 1) ∧ V3 - W3 < hW2 ∧ 1 < hV2 ∧
      3 ≤ (hW2 - (V3 - W3)) + (hV2 - 1)) :
    triPairOk sA hW1 hV1 hW2 hV2 W3 V3 := by
  right; left; dsimp only
  have hmax : max 3 (max W3 (V3 - 1)) = V3 - 1 := by omega
  rw [hmax]; omega

private lemma triPairOk_b2_w {sA hW1 hV1 hW2 hV2 W3 V3 : Nat}
    (h : 3 ≤ V3 ∧ V3 + 2 ≤ W3 ∧ W3 - 1 ≤ 3 + sA ∧ 1 < hW1 ∧ 2 < hV1 ∧
      3 ≤ (hW1 - 1) + (hV1 - 2) ∧ 1 < hW2 ∧ W3 - V3 < hV2 ∧
      3 ≤ (hW2 - 1) + (hV2 - (W3 - V3))) :
    triPairOk sA hW1 hV1 hW2 hV2 W3 V3 := by
  right; right; dsimp only
  have hmax : max 3 (max (W3 - 1) V3) = W3 - 1 := by omega
  rw [hmax]; omega

private lemma triPairOk_b2_v {sA hW1 hV1 hW2 hV2 W3 V3 : Nat}
    (h : 3 ≤ W3 ∧ V3 = W3 + 1 ∧ V3 ≤ 3 + sA ∧ 1 < hW1 ∧ 2 < hV1 ∧
      3 ≤ (hW1 - 1) + (hV1 - 2) ∧ 3 < hW2 ∧ 1 < hV2 ∧
      3 ≤ (hW2 - 3) + (hV2 - 1)) :
    triPairOk sA hW1 hV1 hW2 hV2 W3 V3 := by
  right; right; dsimp only
  have hmax : max 3 (max (W3 - 1) V3) = V3 := by omega
  rw [hmax]; omega

-- Branch 1: W2 + x0 <= V2

private theorem iii5_arith_branch1
    {sA W1 W2 W3 x0 x1 nB V1 V2 V3 y0 y1 : Nat}
    (hsA : 2 ≤ sA) (hW1 : 4 ≤ W1) (hV1 : 4 ≤ V1) (hW2 : 3 ≤ W2) (hV2 : 3 ≤ V2)
    (hW_ord : 2 ≤ x0 ∧ x0 ≤ x1 ∧ x1 ≤ W3 ∧ W3 ≤ W2 ∧ W2 ≤ W1)
    (hV_ord : 2 ≤ y0 ∧ y0 ≤ y1 ∧ y1 ≤ V3 ∧ V3 ≤ V2 ∧ V2 ≤ V1)
    (hnB : 1 ≤ nB)
    (htop1 : W1 + W2 + V1 + V2 + (x0 - 2) + (y0 - 2) ≤ 15 + 2 * sA)
    (htop2b : 2 ≤ nB → W1 + W2 + V1 + V2 + (x0 - 2) + (W3 - 2) + (y0 - 2) ≤ 15 + 2 * sA)
    (hsumB1 : nB = 1 → V1 + V2 + 1 + y0 ≤ W1 + W2 + x0)
    (hno_x1_22 : ¬ x1Ok sA W1 V1 W2 V2 x0)
    (hno_o2_W120 : 2 ≤ nB → ¬ o2TriOk sA V1 W1 W2 x0)
    (hno_o2_W201 : 2 ≤ nB → ¬ o2TriOk sA V1 W2 x0 x1)
    (hno_m0_sC_22 : 2 ≤ nB → ¬ m0StarOk sA W1 V1 W2 V2 1 (1 + x0 + x1) (1 + x0 + x1))
    (hno_auto_sC_12 : 2 ≤ nB → ¬ autoOk sA W2 V1 W1 V2 1 (1 + x0 + x1) (1 + x0 + x1))
    (hcase : W2 + x0 ≤ V2) : False := by
  have hW_small : W1 + W2 + x0 ≤ V2 + 2 := by
    by_contra hlt; apply hno_x1_22; right
    clear * - hsA hW1 hV1 hW2 hV2 hW_ord hV_ord htop1 hcase hlt; omega
  have hnB2_ge : 2 ≤ nB := by
    by_contra h1
    have hsb := hsumB1 (by clear * - hnB h1; omega)
    clear * - hW1 hV1 hW2 hV2 hW_ord hV_ord hW_small hcase hsb; omega
  have hV1_le1 : V1 ≤ W1 + W2 + x0 := by
    by_contra hlt; apply hno_o2_W120 hnB2_ge; unfold o2TriOk
    clear * - hsA hW1 hV1 hW2 hV2 hW_ord hV_ord htop1 hW_small hcase hlt; omega
  have hV1_le2 : V1 ≤ W2 + x0 + x1 := by
    by_contra hlt; apply hno_o2_W201 hnB2_ge; unfold o2TriOk
    clear * - hsA hW1 hV1 hW2 hV2 hW_ord hV_ord htop1 hW_small hcase hlt; omega
  by_cases hW24 : 4 ≤ W2
  · apply hno_m0_sC_22 hnB2_ge; unfold m0StarOk
    clear * - hsA hW1 hV1 hW2 hV2 hW_ord hV_ord htop1 hW_small hV1_le1 hV1_le2 hcase hW24; omega
  · have htop2' := htop2b hnB2_ge
    apply hno_auto_sC_12 hnB2_ge; apply autoOk_gt
    clear * - hsA hW1 hV1 hW2 hV2 hW_ord hV_ord htop2' hW_small hV1_le1 hV1_le2 hcase hW24; omega

-- Branch 2a: V2 + 1 = W2 + x0 and x0 < W3

private theorem iii5_arith_branch2a
    {sA W1 W2 W3 x0 x1 nB V1 V2 V3 y0 y1 : Nat}
    (hW1 : 4 ≤ W1) (hW2 : 3 ≤ W2) (hV2 : 3 ≤ V2)
    (hW_ord : 2 ≤ x0 ∧ x0 ≤ x1 ∧ x1 ≤ W3 ∧ W3 ≤ W2 ∧ W2 ≤ W1)
    (hV_ord : 2 ≤ y0 ∧ y0 ≤ y1 ∧ y1 ≤ V3 ∧ V3 ≤ V2 ∧ V2 ≤ V1)
    (hnB : 1 ≤ nB) (hnB1 : nB = 1 → x0 = x1 ∧ x1 = W3)
    (htop2b : 2 ≤ nB → W1 + W2 + V1 + V2 + (x0 - 2) + (W3 - 2) + (y0 - 2) ≤ 15 + 2 * sA)
    (hno_x1_W3 : ¬ x1Ok sA W1 V1 W2 V2 W3)
    (hcase : V2 + 1 = W2 + x0) (hlt : x0 < W3) : False := by
  have hnB2 : 2 ≤ nB := by
    by_contra h1
    have := hnB1 (by clear * - hnB h1; omega)
    clear * - this hlt; omega
  have htop2' := htop2b hnB2
  apply hno_x1_W3; left
  clear * - hW1 hW2 hV2 hW_ord hV_ord htop2' hcase hlt; omega

-- Branch 2b subcase 1: V2 + 1 = W2 + x0, W3 = x0, W1 + x0 <= V1

private theorem iii5_arith_branch2b_ge
    {sA W1 W2 x0 nB V1 V2 V3 y0 y1 : Nat}
    (hsA : 2 ≤ sA) (hW1 : 4 ≤ W1) (hW24 : 4 ≤ W2) (hV2 : 3 ≤ V2)
    (hW_ord : 2 ≤ x0 ∧ x0 ≤ W2 ∧ W2 ≤ W1)
    (hV_ord : 2 ≤ y0 ∧ y0 ≤ y1 ∧ y1 ≤ V3 ∧ V3 ≤ V2 ∧ V2 ≤ V1)
    (hnB : 1 ≤ nB)
    (htop2b : 2 ≤ nB → W1 + W2 + V1 + V2 + 2 * (x0 - 2) + (y0 - 2) ≤ 15 + 2 * sA)
    (hsumB1 : nB = 1 → V1 + V2 + 1 + y0 ≤ W1 + W2 + x0)
    (hno_x1_11 : ¬ x1Ok sA W2 V2 W1 V1 x0)
    (hno_m0_sC_21 : 2 ≤ nB → ¬ m0StarOk sA W1 V2 W2 V1 1 (1 + x0 + x0) (1 + x0 + x0))
    (hno_o2_W120 : 2 ≤ nB → ¬ o2TriOk sA V1 W1 W2 x0)
    (hno_o2_W200 : 2 ≤ nB → ¬ o2TriOk sA V1 W2 x0 x0)
    (hcase : V2 + 1 = W2 + x0) (hV1_ge : W1 + x0 ≤ V1) : False := by
  have hnB2 : 2 ≤ nB := by
    by_contra h1
    have hsb := hsumB1 (by clear * - hnB h1; omega)
    clear * - hW_ord hV_ord hcase hV1_ge hsb; omega
  have htop2' := htop2b hnB2
  have hfail : 5 + sA ≤ V1 ∨ W1 + W2 + x0 ≤ V1 + 2 := by
    by_contra hnot; apply hno_x1_11; right
    clear * - hsA hW1 hW24 hV2 hW_ord hV_ord htop2' hcase hV1_ge hnot; omega
  by_cases hV1_big : 5 + sA ≤ V1
  · by_cases h1 : W1 + W2 + x0 + 1 ≤ V1 ∧ W1 + W2 + x0 ≤ 7 + sA
    · apply hno_o2_W120 hnB2; unfold o2TriOk; clear * - hsA hW1 hW24 hW_ord h1; omega
    · by_cases h2 : W2 + x0 + x0 + 1 ≤ V1 ∧ W2 + x0 + x0 ≤ 7 + sA
      · apply hno_o2_W200 hnB2; unfold o2TriOk; clear * - hsA hW24 hW_ord h2; omega
      · apply hno_m0_sC_21 hnB2; unfold m0StarOk
        clear * - hsA hW1 hW24 hV2 hW_ord hV_ord htop2' hcase hV1_ge hV1_big h1 h2; omega
  · have hW_sm : W1 + W2 + x0 ≤ V1 + 2 := by clear * - hfail hV1_big; omega
    by_cases h1 : W1 + W2 + x0 + 1 ≤ V1
    · apply hno_o2_W120 hnB2; unfold o2TriOk; clear * - hsA hW1 hW24 hW_ord hV1_big h1; omega
    · by_cases h2 : W2 + x0 + x0 + 1 ≤ V1
      · apply hno_o2_W200 hnB2; unfold o2TriOk; clear * - hsA hW24 hW_ord hV1_big h2; omega
      · apply hno_m0_sC_21 hnB2; unfold m0StarOk
        clear * - hsA hW1 hW24 hV2 hW_ord hV_ord htop2' hcase hV1_ge hW_sm hV1_big h1 h2; omega

-- Branch 2b subcase 2: V2 + 1 = W2 + x0, W3 = x0, V1 + 1 = W1 + x0

private theorem iii5_arith_branch2b_eq
    {sA W1 W2 x0 nB V1 V2 V3 y0 y1 : Nat}
    (hW1 : 4 ≤ W1) (hV1 : 4 ≤ V1) (hW24 : 4 ≤ W2) (hV2 : 3 ≤ V2)
    (hW_ord : 2 ≤ x0 ∧ x0 ≤ W2 ∧ W2 ≤ W1)
    (hV_ord : 2 ≤ y0 ∧ y0 ≤ y1 ∧ y1 ≤ V3 ∧ V3 ≤ V2 ∧ V2 ≤ V1)
    (hnB : 1 ≤ nB) (hV2_le : V2 ≤ 4 + sA)
    (htop2b : 2 ≤ nB → W1 + W2 + V1 + V2 + 2 * (x0 - 2) + (y0 - 2) ≤ 15 + 2 * sA)
    (hsumB1 : nB = 1 → V1 + V2 + 1 + y0 ≤ W1 + W2 + x0)
    (hgcd_ev : ¬ (W1 % 2 = 0 ∧ W2 % 2 = 0 ∧ x0 % 2 = 0))
    (hno_m0_sC_22 : 2 ≤ nB → ¬ m0StarOk sA W1 V1 W2 V2 1 (1 + x0 + x0) (1 + x0 + x0))
    (hno_m0_sC_11 : 2 ≤ nB → ¬ m0StarOk sA W2 V2 W1 V1 1 (1 + x0 + x0) (1 + x0 + x0))
    (hno_tri_1221_x0_V3 : 3 ≤ x0 → 3 ≤ V3 → ¬ triPairOk sA W1 V2 W2 V1 x0 V3)
    (hno_bt_sing_V2_W2 : 4 ≤ V2 → V2 ≤ 4 + sA → V2 - 2 = W2 → 3 ≤ x0 → False)
    (hno_m0_xy_22 : y0 + 1 < x0 → x0 + 1 - y0 ≠ y0 → ¬ m0StarOk sA W1 V1 W2 V2 1 (x0 + 1 - y0) (x0 + 1))
    (hcase : V2 + 1 = W2 + x0) (hV1_eq : V1 + 1 = W1 + x0) : False := by
  have hnB2 : 2 ≤ nB := by
    by_contra h1
    have hsb := hsumB1 (by clear * - hnB h1; omega)
    clear * - hW_ord hV_ord hcase hV1_eq hsb; omega
  have htop2' := htop2b hnB2
  have hW2_le : W2 ≤ x0 + 2 := by
    by_contra hgt
    apply hno_m0_sC_22 hnB2; unfold m0StarOk
    clear * - hW1 hV1 hW24 hV2 hW_ord hV_ord htop2' hcase hV1_eq hgt; omega
  have hW1_le : W1 ≤ x0 + 2 := by
    by_contra hgt
    apply hno_m0_sC_11 hnB2; unfold m0StarOk
    clear * - hW1 hV1 hW24 hV2 hW_ord hV_ord htop2' hcase hV1_eq hgt; omega
  have hx03 : 3 ≤ x0 := by
    by_contra hlt
    exact hgcd_ev ⟨by clear * - hW24 hW_ord hW1_le hlt; omega,
      by clear * - hW24 hW_ord hW2_le hlt; omega,
      by clear * - hW_ord hlt; omega⟩
  have hx04 : 4 ≤ x0 := by
    by_contra hlt
    exact hno_bt_sing_V2_W2 (by clear * - hW24 hW_ord hcase; omega) hV2_le
      (by clear * - hcase hx03 hlt; omega) hx03
  have hy03 : 3 ≤ y0 := by
    by_contra hlt
    apply hno_m0_xy_22 (by clear * - hV_ord hx04 hlt; omega) (by clear * - hV_ord hx04 hlt; omega)
    unfold m0StarOk
    clear * - hW1 hV1 hW24 hV2 hW_ord hV_ord htop2' hcase hV1_eq hx04 hlt; omega
  have hV3_3 : 3 ≤ V3 := by clear * - hV_ord hy03; omega
  by_cases hV3_eq : V3 = x0 + 1
  · apply hno_tri_1221_x0_V3 hx03 hV3_3; apply triPairOk_b2_v
    clear * - hW1 hV1 hW24 hV2 hW_ord hV_ord hV2_le hcase hV1_eq hx03 hV3_eq; omega
  · by_cases hle : V3 ≤ x0
    · apply hno_tri_1221_x0_V3 hx03 hV3_3; apply triPairOk_b1_w
      clear * - hW1 hV1 hW24 hV2 hW_ord hV_ord hV2_le hcase hV1_eq hx04 hV3_3 hle; omega
    · apply hno_tri_1221_x0_V3 hx03 hV3_3; apply triPairOk_b1_v
      clear * - hW1 hV1 hW24 hV2 hW_ord hV_ord hV2_le hcase hV1_eq hx03 hV3_eq hle; omega

-- Branch 2b subcase 3: V2 + 1 = W2 + x0, W3 = x0, V1 + 2 <= W1 + x0

private theorem iii5_arith_branch2b_lt
    {sA W1 W2 x0 V1 V2 V3 y0 y1 nC : Nat}
    (hsA : 2 ≤ sA) (hW1 : 4 ≤ W1) (hV1 : 4 ≤ V1) (hW24 : 4 ≤ W2) (hV2 : 3 ≤ V2)
    (hW_ord : 2 ≤ x0 ∧ x0 ≤ W2 ∧ W2 ≤ W1)
    (hV_ord : 2 ≤ y0 ∧ y0 ≤ y1 ∧ y1 ≤ V3 ∧ V3 ≤ V2 ∧ V2 ≤ V1)
    (hnC : 1 ≤ nC) (hV2_le : V2 ≤ 4 + sA)
    (htop1 : W1 + W2 + V1 + V2 + (x0 - 2) + (y0 - 2) ≤ 15 + 2 * sA)
    (htop2c : 2 ≤ nC → W1 + W2 + V1 + V2 + (x0 - 2) + (y0 - 2) + (V3 - 2) ≤ 15 + 2 * sA)
    (hsumC1 : nC = 1 → W1 + W2 + x0 ≤ V1 + V2 + 1 + y0)
    (hno_x1_11 : ¬ x1Ok sA W2 V2 W1 V1 x0)
    (hno_auto_sB_11 : ¬ autoOk sA W2 V2 W1 V1 (2 + y0) 1 (2 + y0))
    (hno_auto_sB_11_V3 : ¬ autoOk sA W2 V2 W1 V1 (2 + V3) 1 (2 + V3))
    (hno_m0_sB_yy_12 : 2 ≤ nC → ¬ m0StarOk sA W2 V1 W1 V2 (1 + y0 + y1) 1 (1 + y0 + y1))
    (hno_tri_1221_x0_V3 : 3 ≤ x0 → 3 ≤ V3 → ¬ triPairOk sA W1 V2 W2 V1 x0 V3)
    (hno_bt_csing_W2_y0 : 4 ≤ W2 → W2 ≤ 4 + sA → W2 - 2 = y0 → False)
    (hno_m0_yx_12 : x0 + 1 < y0 → y0 + 1 - x0 ≠ x0 → ¬ m0StarOk sA W2 V1 W1 V2 (y0 + 1 - x0) 1 (y0 + 1))
    (hcase : V2 + 1 = W2 + x0) (hV1_lt : V1 + 2 ≤ W1 + x0) : False := by
  have hfail : 6 + sA ≤ W1 + x0 ∨ V1 + V2 ≤ W1 + x0 := by
    by_contra hnot; apply hno_x1_11; left
    clear * - hsA hW1 hV1 hW24 hV2 hW_ord hV_ord hcase hV1_lt hnot; omega
  have hy0_le : y0 ≤ x0 + 1 := by
    by_contra hgt
    by_cases hne : y0 + 1 - x0 ≠ x0
    · apply hno_m0_yx_12 (by clear * - hgt; omega) hne; unfold m0StarOk
      clear * - hsA hW1 hV1 hW24 hV2 hW_ord hV_ord htop1 hcase hV1_lt hgt; omega
    · apply hno_tri_1221_x0_V3 (by clear * - hW_ord hgt hne; omega) (by clear * - hV_ord hW_ord hgt; omega)
      apply triPairOk_b1_v
      clear * - hW1 hV1 hW24 hV2 hW_ord hV_ord hV2_le hcase hgt hne; omega
  have hW1_le : W1 ≤ 5 + sA := by
    by_contra hgt
    by_cases hnC2 : 2 ≤ nC
    · have htop2c' := htop2c hnC2
      apply hno_m0_sB_yy_12 hnC2; unfold m0StarOk
      clear * - hsA hW1 hV1 hW24 hV2 hW_ord hV_ord htop2c' hcase hgt; omega
    · have hC1 := hsumC1 (by clear * - hnC hnC2; omega)
      clear * - hsA hW24 hW_ord hV_ord htop1 hC1 hgt; omega
  have hW1_le2 : W1 ≤ V1 + y0 + 1 := by
    by_contra hgt
    have hW1_big : V1 + V2 + y0 ≤ W1 := by
      by_contra hlt
      apply hno_auto_sB_11; apply autoOk_gt
      clear * - hsA hW1 hV1 hW24 hV2 hW_ord hV_ord hcase hW1_le hgt hlt; omega
    by_cases hnC2 : 2 ≤ nC
    · have htop2c' := htop2c hnC2
      apply hno_m0_sB_yy_12 hnC2; unfold m0StarOk
      clear * - hsA hW1 hV1 hW24 hV2 hW_ord hV_ord htop2c' hcase hW1_big; omega
    · have hC1 := hsumC1 (by clear * - hnC hnC2; omega)
      clear * - hW24 hW_ord hC1 hW1_big; omega
  by_cases hW1_eq : W1 = V1 + y0 + 1
  · have hnC2 : 2 ≤ nC := by
      by_contra h1
      have hC1 := hsumC1 (by clear * - hnC h1; omega)
      clear * - hcase hW1_eq hC1; omega
    have htop2c' := htop2c hnC2
    have hy1_eq : y1 = V1 := by
      by_contra hne
      apply hno_m0_sB_yy_12 hnC2; unfold m0StarOk
      clear * - hsA hW1 hV1 hW24 hV2 hW_ord hV_ord htop2c' hcase hW1_eq hne; omega
    have hx0_2 : x0 = 2 := by
      by_contra hne
      apply hno_tri_1221_x0_V3 (by clear * - hW_ord hne; omega)
        (by clear * - hV_ord hW24 hW_ord hcase hy1_eq; omega)
      apply triPairOk_b1_v
      clear * - hW1 hV1 hW24 hV2 hW_ord hV_ord hV2_le hcase hy1_eq; omega
    by_cases hy0_2 : y0 = 2
    · exact hno_bt_csing_W2_y0 hW24 (by clear * - hsA hW24 hW_ord hV2_le hcase; omega)
        (by clear * - hsA hW24 hW_ord hV_ord htop2c' hcase hfail hW1_eq hy1_eq hx0_2 hy0_2; omega)
    · apply hno_auto_sB_11_V3; apply autoOk_lt
      clear * - hsA hW1 hV1 hW24 hV2 hW_ord hV_ord htop2c' hcase hy0_le hW1_eq hy1_eq hx0_2 hy0_2; omega
  · have hW1_lt : W1 ≤ V1 + y0 := by clear * - hW1_le2 hW1_eq; omega
    have h2y_lt : 2 + y0 < W1 := by
      rcases hfail with hfa | hfb
      · clear * - hsA hW1 hV1 hW24 hW_ord hV_ord htop1 hcase hV1_lt hfa hy0_le; omega
      · clear * - hW24 hW_ord hV_ord hcase hfb; omega
    have hV1y_le : V1 + 2 + y0 ≤ 6 + sA := by
      rcases hfail with hfa | hfb
      · clear * - hsA hW24 hW_ord hV_ord htop1 hcase hfa; omega
      · clear * - hsA hW24 hW_ord hV_ord htop1 hcase hfb hy0_le; omega
    have hW1_small : W1 + W2 ≤ V1 + 2 + y0 := by
      by_contra hgt
      apply hno_auto_sB_11; apply autoOk_lt
      clear * - hsA hW1 hV1 hW24 hV2 hW_ord hV_ord hcase hW1_lt h2y_lt hV1y_le hgt; omega
    have hexact : W2 = 4 ∧ x0 = 4 ∧ y0 = 5 ∧ V2 = 7 := by
      rcases hfail with hfa | hfb
      · clear * - hsA hW24 hW_ord hV_ord htop1 hcase hfa hW1_small; omega
      · clear * - hW24 hW_ord hV_ord hcase hfb hy0_le hW1_small; omega
    by_cases hV3_5 : V3 = 5
    · apply hno_tri_1221_x0_V3 (by clear * - hexact; omega) (by clear * - hV3_5; omega)
      apply triPairOk_b2_v
      clear * - hW1 hV1 hV_ord hV2_le hexact hV3_5; omega
    · apply hno_tri_1221_x0_V3 (by clear * - hexact; omega) (by clear * - hV_ord hexact; omega)
      apply triPairOk_b1_v
      clear * - hW1 hV1 hV_ord hV2_le hexact hV3_5; omega

-- Branch 2b: V2 + 1 = W2 + x0 and W3 = x0

private theorem iii5_arith_branch2b
    {sA W1 W2 x0 nB V1 V2 V3 y0 y1 nC : Nat}
    (hsA : 2 ≤ sA) (hW1 : 4 ≤ W1) (hV1 : 4 ≤ V1) (hW2 : 3 ≤ W2) (hV2 : 3 ≤ V2)
    (hW_ord : 2 ≤ x0 ∧ x0 ≤ W2 ∧ W2 ≤ W1)
    (hV_ord : 2 ≤ y0 ∧ y0 ≤ y1 ∧ y1 ≤ V3 ∧ V3 ≤ V2 ∧ V2 ≤ V1)
    (hnB : 1 ≤ nB) (hnC : 1 ≤ nC)
    (htop1 : W1 + W2 + V1 + V2 + (x0 - 2) + (y0 - 2) ≤ 15 + 2 * sA)
    (htop2b : 2 ≤ nB → W1 + W2 + V1 + V2 + 2 * (x0 - 2) + (y0 - 2) ≤ 15 + 2 * sA)
    (htop2c : 2 ≤ nC → W1 + W2 + V1 + V2 + (x0 - 2) + (y0 - 2) + (V3 - 2) ≤ 15 + 2 * sA)
    (hsumB1 : nB = 1 → V1 + V2 + 1 + y0 ≤ W1 + W2 + x0)
    (hsumC1 : nC = 1 → W1 + W2 + x0 ≤ V1 + V2 + 1 + y0)
    (hgcd_ev : ¬ (W1 % 2 = 0 ∧ W2 % 2 = 0 ∧ x0 % 2 = 0))
    (hno_x1_11 : ¬ x1Ok sA W2 V2 W1 V1 x0)
    (hno_m0_sC_22 : 2 ≤ nB → ¬ m0StarOk sA W1 V1 W2 V2 1 (1 + x0 + x0) (1 + x0 + x0))
    (hno_m0_sC_11 : 2 ≤ nB → ¬ m0StarOk sA W2 V2 W1 V1 1 (1 + x0 + x0) (1 + x0 + x0))
    (hno_m0_sC_21 : 2 ≤ nB → ¬ m0StarOk sA W1 V2 W2 V1 1 (1 + x0 + x0) (1 + x0 + x0))
    (hno_auto_sB_11 : ¬ autoOk sA W2 V2 W1 V1 (2 + y0) 1 (2 + y0))
    (hno_auto_sB_11_V3 : ¬ autoOk sA W2 V2 W1 V1 (2 + V3) 1 (2 + V3))
    (hno_m0_sB_yy_12 : 2 ≤ nC → ¬ m0StarOk sA W2 V1 W1 V2 (1 + y0 + y1) 1 (1 + y0 + y1))
    (hno_o2_W120 : 2 ≤ nB → ¬ o2TriOk sA V1 W1 W2 x0)
    (hno_o2_W200 : 2 ≤ nB → ¬ o2TriOk sA V1 W2 x0 x0)
    (hno_tri_1221_x0_V3 : 3 ≤ x0 → 3 ≤ V3 → ¬ triPairOk sA W1 V2 W2 V1 x0 V3)
    (hno_bt_sing_V2_x0 : 4 ≤ V2 → V2 ≤ 4 + sA → V2 - 2 = x0 → False)
    (hno_bt_sing_V2_W2 : 4 ≤ V2 → V2 ≤ 4 + sA → V2 - 2 = W2 → 3 ≤ x0 → False)
    (hno_bt_csing_W2_y0 : 4 ≤ W2 → W2 ≤ 4 + sA → W2 - 2 = y0 → False)
    (hno_m0_xy_22 : y0 + 1 < x0 → x0 + 1 - y0 ≠ y0 → ¬ m0StarOk sA W1 V1 W2 V2 1 (x0 + 1 - y0) (x0 + 1))
    (hno_m0_yx_12 : x0 + 1 < y0 → y0 + 1 - x0 ≠ x0 → ¬ m0StarOk sA W2 V1 W1 V2 (y0 + 1 - x0) 1 (y0 + 1))
    (hcase : V2 + 1 = W2 + x0) : False := by
  have hV2_le : V2 ≤ 4 + sA := by
    clear * - hsA hW1 hV1 hW2 hV2 hW_ord hV_ord htop1 hcase; omega
  have hW24 : 4 ≤ W2 := by
    by_contra hlt
    exact hno_bt_sing_V2_x0 (by clear * - hW2 hW_ord hcase; omega) hV2_le
      (by clear * - hW2 hcase hlt; omega)
  by_cases hV1_ge : W1 + x0 ≤ V1
  · exact iii5_arith_branch2b_ge hsA hW1 hW24 hV2 hW_ord hV_ord hnB htop2b hsumB1
      hno_x1_11 hno_m0_sC_21 hno_o2_W120 hno_o2_W200 hcase hV1_ge
  · by_cases hV1_eq : V1 + 1 = W1 + x0
    · exact iii5_arith_branch2b_eq hW1 hV1 hW24 hV2 hW_ord hV_ord hnB hV2_le htop2b hsumB1
        hgcd_ev hno_m0_sC_22 hno_m0_sC_11 hno_tri_1221_x0_V3 hno_bt_sing_V2_W2
        hno_m0_xy_22 hcase hV1_eq
    · exact iii5_arith_branch2b_lt hsA hW1 hV1 hW24 hV2 hW_ord hV_ord hnC hV2_le htop1 htop2c
        hsumC1 hno_x1_11 hno_auto_sB_11 hno_auto_sB_11_V3 hno_m0_sB_yy_12 hno_tri_1221_x0_V3
        hno_bt_csing_W2_y0 hno_m0_yx_12 hcase (by clear * - hV1_ge hV1_eq; omega)

-- Branch 3A: V2 + 2 <= W2 + x0 and V2 <= x0

private theorem iii5_arith_branch3A
    {sA W1 W2 W3 x0 x1 nB V1 V2 V3 y0 y1 nC : Nat}
    (hsA : 2 ≤ sA) (hW1 : 4 ≤ W1) (hV1 : 4 ≤ V1) (hV2 : 3 ≤ V2) (hWV2 : 7 ≤ W2 + V2)
    (hW_ord : 2 ≤ x0 ∧ x0 ≤ x1 ∧ x1 ≤ W3 ∧ W3 ≤ W2 ∧ W2 ≤ W1)
    (hV_ord : 2 ≤ y0 ∧ y0 ≤ y1 ∧ y1 ≤ V3 ∧ V3 ≤ V2 ∧ V2 ≤ V1)
    (hnB : 1 ≤ nB) (hnC : 1 ≤ nC)
    (htop1 : W1 + W2 + V1 + V2 + (x0 - 2) + (y0 - 2) ≤ 15 + 2 * sA)
    (htop2b : 2 ≤ nB → W1 + W2 + V1 + V2 + (x0 - 2) + (W3 - 2) + (y0 - 2) ≤ 15 + 2 * sA)
    (htop2c : 2 ≤ nC → W1 + W2 + V1 + V2 + (x0 - 2) + (y0 - 2) + (V3 - 2) ≤ 15 + 2 * sA)
    (hsumB1 : nB = 1 → V1 + V2 + 1 + y0 ≤ W1 + W2 + x0)
    (hsumC1 : nC = 1 → W1 + W2 + x0 ≤ V1 + V2 + 1 + y0)
    (hsumC1_2b : 2 ≤ nB → nC = 1 → W1 + W2 + x0 + W3 ≤ V1 + V2 + 1 + y0)
    (hgcd_ne : W3 = x0 → ¬ (W1 = W2 ∧ W2 = x0))
    (hno_x1_11 : ¬ x1Ok sA W2 V2 W1 V1 x0)
    (hno_auto_sB_22_y0 : ¬ autoOk sA W1 V1 W2 V2 (2 + y0) 1 (2 + y0))
    (hno_auto_sB_x0 : ¬ autoOk sA W1 V1 x0 V2 (2 + y0) 1 (2 + y0))
    (hno_m0_sB_yy_12 : 2 ≤ nC → ¬ m0StarOk sA W2 V1 W1 V2 (1 + y0 + y1) 1 (1 + y0 + y1))
    (hno_tri_1221_x0_V3 : 3 ≤ x0 → 3 ≤ V3 → ¬ triPairOk sA W1 V2 W2 V1 x0 V3)
    (hno_o2_W201 : 2 ≤ nB → ¬ o2TriOk sA V1 W2 x0 x1)
    (hno_o2_W201_eq : 2 ≤ nB → ¬ o2TriEqOk sA V1 W2 x0 x1)
    (hno_bt_csing_W2_y0 : 4 ≤ W2 → W2 ≤ 4 + sA → W2 - 2 = y0 → False)
    (h3A : V2 ≤ x0) : False := by
  have hW24 : 4 ≤ W2 := by clear * - hWV2 hW_ord h3A; omega
  by_cases hV3_ge3 : 3 ≤ V3
  · have hx0_ge : V1 + V3 ≤ x0 := by
      by_contra hlt
      by_cases hx3 : x0 = 3
      · apply hno_tri_1221_x0_V3 (by clear * - hx3; omega) hV3_ge3
        left; clear * - hV_ord h3A hV3_ge3 hx3; omega
      · by_cases hle : x0 ≤ V3 + 1
        · apply hno_tri_1221_x0_V3 (by clear * - hV2 h3A; omega) hV3_ge3
          apply triPairOk_b1_w
          clear * - hsA hW1 hV1 hW24 hV2 hW_ord hV_ord htop1 h3A hV3_ge3 hx3 hle; omega
        · apply hno_tri_1221_x0_V3 (by clear * - hV2 h3A; omega) hV3_ge3
          apply triPairOk_b2_w
          clear * - hsA hW1 hV1 hW24 hV2 hW_ord hV_ord htop1 h3A hV3_ge3 hle hlt; omega
    have hnC2 : 2 ≤ nC := by
      by_contra h1
      have hC1 := hsumC1 (by clear * - hnC h1; omega)
      clear * - hW_ord hV_ord hV3_ge3 hx0_ge hC1; omega
    have htop2c' := htop2c hnC2
    have hW1_le : W1 ≤ 1 + y0 + y1 := by
      by_contra hgt
      apply hno_m0_sB_yy_12 hnC2; unfold m0StarOk
      clear * - hsA hW1 hV1 hW24 hV2 hW_ord hV_ord htop2c' h3A hV3_ge3 hx0_ge hgt; omega
    have hx0_lt : x0 < W1 := by
      by_contra hle
      exact hgcd_ne (by clear * - hW_ord hle; omega)
        ⟨by clear * - hW_ord hle; omega, by clear * - hW_ord hle; omega⟩
    apply hno_auto_sB_x0; apply autoOk_lt
    clear * - hsA hW1 hV1 hW24 hV2 hW_ord hV_ord htop2c' h3A hV3_ge3 hx0_ge hW1_le hx0_lt; omega
  · have hW25 : 5 ≤ W2 := by
      by_contra hlt
      exact hno_bt_csing_W2_y0 hW24
        (by clear * - hsA hW1 hV1 hW24 hV2 hW_ord hV_ord htop1 h3A; omega)
        (by clear * - hW24 hV_ord hV3_ge3 hlt; omega)
    by_cases hnC2 : 2 ≤ nC
    · have htop2c' := htop2c hnC2
      have hW1_5 : W1 = 5 := by
        by_contra hne
        apply hno_m0_sB_yy_12 hnC2; unfold m0StarOk
        clear * - hsA hW1 hV1 hW25 hV2 hW_ord hV_ord hV3_ge3 hne; omega
      apply hno_auto_sB_22_y0; apply autoOk_lt
      clear * - hsA hW1 hV1 hW25 hV2 hW_ord hV_ord htop2c' h3A hV3_ge3 hW1_5; omega
    · have hC1 := hsumC1 (by clear * - hnC hnC2; omega)
      have hW2_eq : W2 = V2 + 3 := by
        by_contra hne
        by_cases hlt : W2 < V2 + 3
        · apply hno_auto_sB_22_y0; apply autoOk_lt
          clear * - hsA hW1 hV1 hW25 hV2 hW_ord hV_ord htop1 h3A hV3_ge3 hC1 hlt; omega
        · apply hno_auto_sB_22_y0; apply autoOk_gt
          clear * - hsA hW1 hV1 hW25 hV2 hW_ord hV_ord htop1 h3A hV3_ge3 hC1 hne hlt; omega
      have hnB2 : 2 ≤ nB := by
        by_contra h1
        have hsb := hsumB1 (by clear * - hnB h1; omega)
        apply hno_x1_11; right
        clear * - hsA hW1 hV1 hW25 hV2 hW_ord hV_ord htop1 h3A hV3_ge3 hC1 hW2_eq hsb; omega
      have htop2b' := htop2b hnB2
      have hC1_2b := hsumC1_2b hnB2 (by clear * - hnC hnC2; omega)
      by_cases hlt : W2 + x0 + x1 < V1
      · apply hno_o2_W201 hnB2; unfold o2TriOk
        clear * - hsA hW1 hV1 hW25 hV2 hW_ord hV_ord htop2b' h3A hV3_ge3 hW2_eq hC1_2b hlt; omega
      · apply hno_o2_W201_eq hnB2; unfold o2TriEqOk
        clear * - hsA hW1 hV1 hW25 hV2 hW_ord hV_ord htop2b' h3A hV3_ge3 hW2_eq hC1_2b hlt; omega

-- Branch 3B: x0 < V2 and 6 + sA <= W2 + x0

private theorem iii5_arith_branch3B
    {sA W1 W2 W3 x0 x1 V1 V2 V3 y0 y1 nC : Nat}
    (hsA : 2 ≤ sA) (hW1 : 4 ≤ W1) (hV1 : 4 ≤ V1) (hW2 : 3 ≤ W2) (hV2 : 3 ≤ V2)
    (hWV2 : 7 ≤ W2 + V2)
    (hW_ord : 2 ≤ x0 ∧ x0 ≤ x1 ∧ x1 ≤ W3 ∧ W3 ≤ W2 ∧ W2 ≤ W1)
    (hV_ord : 2 ≤ y0 ∧ y0 ≤ y1 ∧ y1 ≤ V3 ∧ V3 ≤ V2 ∧ V2 ≤ V1)
    (hnC : 1 ≤ nC)
    (htop1 : W1 + W2 + V1 + V2 + (x0 - 2) + (y0 - 2) ≤ 15 + 2 * sA)
    (htop2c : 2 ≤ nC → W1 + W2 + V1 + V2 + (x0 - 2) + (y0 - 2) + (V3 - 2) ≤ 15 + 2 * sA)
    (hsumC1 : nC = 1 → W1 + W2 + x0 ≤ V1 + V2 + 1 + y0)
    (hno_auto_sB_22_y0 : ¬ autoOk sA W1 V1 W2 V2 (2 + y0) 1 (2 + y0))
    (hno_m0_sB_yy_22 : 2 ≤ nC → ¬ m0StarOk sA W1 V1 W2 V2 (1 + y0 + y1) 1 (1 + y0 + y1))
    (h3A : ¬ V2 ≤ x0) (h3B : 6 + sA ≤ W2 + x0) : False := by
  have hnC2 : 2 ≤ nC := by
    by_contra h1
    have hC1 := hsumC1 (by clear * - hnC h1; omega)
    clear * - hsA hW1 hV1 hW2 hV2 hW_ord hV_ord htop1 h3A h3B hC1; omega
  have htop2c' := htop2c hnC2
  have hW2_le : W2 ≤ 1 + y0 + y1 := by
    by_contra hgt
    apply hno_m0_sB_yy_22 hnC2; unfold m0StarOk
    clear * - hsA hW1 hV1 hW2 hV2 hWV2 hW_ord hV_ord htop2c' h3A h3B hgt; omega
  have hexact : sA = 2 ∧ W1 = 5 ∧ W2 = 5 ∧ V1 = 4 ∧ V2 = 4 ∧ y0 = 2 := by
    clear * - hsA hW1 hV1 hW2 hV2 hWV2 hW_ord hV_ord htop2c' h3A h3B hW2_le; omega
  apply hno_auto_sB_22_y0; apply autoOk_lt
  clear * - hexact; omega

-- Branch 3C: x0 < V2, W2 + x0 <= 5 + sA, and V1 + V2 <= W2 + x0

private theorem iii5_arith_branch3C
    {sA W1 W2 W3 x0 x1 V1 V2 V3 y0 y1 nC : Nat}
    (hsA : 2 ≤ sA) (hW1 : 4 ≤ W1) (hV1 : 4 ≤ V1) (hW2 : 3 ≤ W2) (hV2 : 3 ≤ V2)
    (hW_ord : 2 ≤ x0 ∧ x0 ≤ x1 ∧ x1 ≤ W3 ∧ W3 ≤ W2 ∧ W2 ≤ W1)
    (hV_ord : 2 ≤ y0 ∧ y0 ≤ y1 ∧ y1 ≤ V3 ∧ V3 ≤ V2 ∧ V2 ≤ V1)
    (hnC : 1 ≤ nC)
    (htop2c : 2 ≤ nC → W1 + W2 + V1 + V2 + (x0 - 2) + (y0 - 2) + (V3 - 2) ≤ 15 + 2 * sA)
    (hsumC1 : nC = 1 → W1 + W2 + x0 ≤ V1 + V2 + 1 + y0)
    (hno_auto_sB_11_y0 : ¬ autoOk sA W2 V2 W1 V1 (2 + y0) 1 (2 + y0))
    (hno_auto_sB_11_V3 : ¬ autoOk sA W2 V2 W1 V1 (2 + V3) 1 (2 + V3))
    (hno_m0_sB_yy_12 : 2 ≤ nC → ¬ m0StarOk sA W2 V1 W1 V2 (1 + y0 + y1) 1 (1 + y0 + y1))
    (hno_m0_yx_12 : x0 + 1 < y0 → y0 + 1 - x0 ≠ x0 → ¬ m0StarOk sA W2 V1 W1 V2 (y0 + 1 - x0) 1 (y0 + 1))
    (hno_tri_1221_x0_V3 : 3 ≤ x0 → 3 ≤ V3 → ¬ triPairOk sA W1 V2 W2 V1 x0 V3)
    (hno_bt_sing_V1_x0 : 4 ≤ V1 → V1 ≤ 4 + sA → V1 - 2 = x0 → False)
    (h3A : ¬ V2 ≤ x0) (h3B : ¬ 6 + sA ≤ W2 + x0) (h3C : V1 + V2 ≤ W2 + x0) : False := by
  by_cases hnC2 : 2 ≤ nC
  · have htop2c' := htop2c hnC2
    have hW1_le : W1 ≤ 1 + y0 + y1 := by
      by_contra hgt
      apply hno_m0_sB_yy_12 hnC2; unfold m0StarOk
      clear * - hsA hW1 hV1 hW2 hV2 hW_ord hV_ord htop2c' h3A h3B h3C hgt; omega
    have hcases : W1 ≤ 2 + y0 ∨ (W1 = 1 + y0 + V1 ∧ y1 = V1) := by
      by_contra hnot
      have h1 : 2 + y0 < W1 := by clear * - hnot; omega
      have h2 : W1 ≤ y0 + V1 := by clear * - hV_ord hW1_le hnot; omega
      have h3 : V1 + 2 + y0 ≤ 6 + sA := by
        clear * - hsA hW1 hV1 hW2 hV2 hW_ord hV_ord htop2c' h3A h3B h3C h1; omega
      apply hno_auto_sB_11_y0; apply autoOk_lt
      clear * - hsA hW1 hV1 hW2 hV2 hW_ord hV_ord h3A h3C h1 h2 h3; omega
    rcases hcases with hW1_sm | ⟨hW1_eq, hy1_eq⟩
    · by_cases hx2 : x0 = 2
      · exact hno_bt_sing_V1_x0 hV1
          (by clear * - hsA hV2 h3B h3C; omega)
          (by clear * - hV1 hW_ord hV_ord h3A h3C hW1_sm hx2; omega)
      · have hx3 : 3 ≤ x0 := by clear * - hW_ord hx2; omega
        have hV3_3 : 3 ≤ V3 := by clear * - hV1 hW_ord hV_ord h3A h3C hW1_sm; omega
        by_cases hV3_eq : V3 = x0 + 1
        · apply hno_tri_1221_x0_V3 hx3 hV3_3; apply triPairOk_b2_v
          clear * - hsA hW1 hV1 hW2 hV2 hW_ord hV_ord h3A h3B h3C hW1_sm hx3 hV3_eq; omega
        · by_cases h33 : x0 = 3 ∧ V3 = 3
          · apply hno_tri_1221_x0_V3 hx3 hV3_3; left; exact h33
          · by_cases heq : x0 = V3
            · apply hno_tri_1221_x0_V3 hx3 hV3_3; apply triPairOk_b1_w
              clear * - hsA hW1 hV1 hW2 hV2 hW_ord hV_ord h3A h3B h3C hW1_sm hx3 hV3_3 h33 heq; omega
            · apply hno_tri_1221_x0_V3 hx3 hV3_3; apply triPairOk_b1_v
              clear * - hsA hW1 hV1 hW2 hV2 hW_ord hV_ord h3A h3B h3C hW1_sm hx3 hV3_eq heq; omega
    · by_cases hy0_lt : y0 < V1
      · apply hno_auto_sB_11_V3; apply autoOk_lt
        clear * - hsA hW1 hV1 hW2 hV2 hW_ord hV_ord htop2c' h3A h3B h3C hW1_eq hy1_eq hy0_lt; omega
      · by_cases hx2 : x0 = 2
        · by_cases hV1_4 : V1 = 4
          · exact hno_bt_sing_V1_x0 hV1
              (by clear * - hsA hV2 h3B h3C; omega)
              (by clear * - hV1_4 hx2; omega)
          · apply hno_m0_yx_12 (by clear * - hV1 hV_ord hy0_lt hx2 hV1_4; omega)
              (by clear * - hV1 hV_ord hy0_lt hx2 hV1_4; omega)
            unfold m0StarOk
            clear * - hsA hW1 hV1 hW2 hV2 hW_ord hV_ord h3A h3B h3C hW1_eq hy1_eq hy0_lt hx2 hV1_4; omega
        · have hx3 : 3 ≤ x0 := by clear * - hW_ord hx2; omega
          have hV3_3 : 3 ≤ V3 := by clear * - hV1 hV_ord hy1_eq; omega
          by_cases hV3_eq : V3 = x0 + 1
          · apply hno_tri_1221_x0_V3 hx3 hV3_3; apply triPairOk_b2_v
            clear * - hsA hW1 hV1 hW2 hV2 hW_ord hV_ord h3A h3B h3C hW1_eq hy1_eq hx3 hV3_eq; omega
          · apply hno_tri_1221_x0_V3 hx3 hV3_3; apply triPairOk_b1_v
            clear * - hsA hW1 hV1 hW2 hV2 hW_ord hV_ord h3A h3B h3C hW1_eq hy1_eq hx3 hV3_eq; omega
  · have hC1 := hsumC1 (by clear * - hnC hnC2; omega)
    apply hno_tri_1221_x0_V3 (by clear * - hV1 hW_ord hV_ord h3A h3C hC1; omega)
      (by clear * - hV1 hW_ord hV_ord h3A h3C hC1; omega)
    apply triPairOk_b2_v
    clear * - hsA hW1 hV1 hW2 hV2 hW_ord hV_ord h3A h3B h3C hC1; omega

-- Branch 3: V2 + 2 <= W2 + x0

private theorem iii5_arith_branch3
    {sA W1 W2 W3 x0 x1 nB V1 V2 V3 y0 y1 nC : Nat}
    (hsA : 2 ≤ sA) (hW1 : 4 ≤ W1) (hV1 : 4 ≤ V1) (hW2 : 3 ≤ W2) (hV2 : 3 ≤ V2)
    (hWV2 : 7 ≤ W2 + V2)
    (hW_ord : 2 ≤ x0 ∧ x0 ≤ x1 ∧ x1 ≤ W3 ∧ W3 ≤ W2 ∧ W2 ≤ W1)
    (hV_ord : 2 ≤ y0 ∧ y0 ≤ y1 ∧ y1 ≤ V3 ∧ V3 ≤ V2 ∧ V2 ≤ V1)
    (hnB : 1 ≤ nB) (hnC : 1 ≤ nC)
    (htop1 : W1 + W2 + V1 + V2 + (x0 - 2) + (y0 - 2) ≤ 15 + 2 * sA)
    (htop2b : 2 ≤ nB → W1 + W2 + V1 + V2 + (x0 - 2) + (W3 - 2) + (y0 - 2) ≤ 15 + 2 * sA)
    (htop2c : 2 ≤ nC → W1 + W2 + V1 + V2 + (x0 - 2) + (y0 - 2) + (V3 - 2) ≤ 15 + 2 * sA)
    (hsumB1 : nB = 1 → V1 + V2 + 1 + y0 ≤ W1 + W2 + x0)
    (hsumC1 : nC = 1 → W1 + W2 + x0 ≤ V1 + V2 + 1 + y0)
    (hsumC1_2b : 2 ≤ nB → nC = 1 → W1 + W2 + x0 + W3 ≤ V1 + V2 + 1 + y0)
    (hgcd_ne : W3 = x0 → ¬ (W1 = W2 ∧ W2 = x0))
    (hno_x1_22 : ¬ x1Ok sA W1 V1 W2 V2 x0)
    (hno_x1_11 : ¬ x1Ok sA W2 V2 W1 V1 x0)
    (hno_auto_sB_22_y0 : ¬ autoOk sA W1 V1 W2 V2 (2 + y0) 1 (2 + y0))
    (hno_auto_sB_11_y0 : ¬ autoOk sA W2 V2 W1 V1 (2 + y0) 1 (2 + y0))
    (hno_auto_sB_11_V3 : ¬ autoOk sA W2 V2 W1 V1 (2 + V3) 1 (2 + V3))
    (hno_auto_sB_x0 : ¬ autoOk sA W1 V1 x0 V2 (2 + y0) 1 (2 + y0))
    (hno_m0_sB_yy_22 : 2 ≤ nC → ¬ m0StarOk sA W1 V1 W2 V2 (1 + y0 + y1) 1 (1 + y0 + y1))
    (hno_m0_sB_yy_12 : 2 ≤ nC → ¬ m0StarOk sA W2 V1 W1 V2 (1 + y0 + y1) 1 (1 + y0 + y1))
    (hno_m0_yx_12 : x0 + 1 < y0 → y0 + 1 - x0 ≠ x0 → ¬ m0StarOk sA W2 V1 W1 V2 (y0 + 1 - x0) 1 (y0 + 1))
    (hno_tri_1221_x0_V3 : 3 ≤ x0 → 3 ≤ V3 → ¬ triPairOk sA W1 V2 W2 V1 x0 V3)
    (hno_o2_W201 : 2 ≤ nB → ¬ o2TriOk sA V1 W2 x0 x1)
    (hno_o2_W201_eq : 2 ≤ nB → ¬ o2TriEqOk sA V1 W2 x0 x1)
    (hno_bt_sing_V1_x0 : 4 ≤ V1 → V1 ≤ 4 + sA → V1 - 2 = x0 → False)
    (hno_bt_csing_W2_y0 : 4 ≤ W2 → W2 ≤ 4 + sA → W2 - 2 = y0 → False)
    (hcase : V2 + 2 ≤ W2 + x0) : False := by
  by_cases h3A : V2 ≤ x0
  · exact iii5_arith_branch3A hsA hW1 hV1 hV2 hWV2 hW_ord hV_ord hnB hnC htop1 htop2b htop2c
      hsumB1 hsumC1 hsumC1_2b hgcd_ne hno_x1_11 hno_auto_sB_22_y0 hno_auto_sB_x0
      hno_m0_sB_yy_12 hno_tri_1221_x0_V3 hno_o2_W201 hno_o2_W201_eq hno_bt_csing_W2_y0 h3A
  · by_cases h3B : 6 + sA ≤ W2 + x0
    · exact iii5_arith_branch3B hsA hW1 hV1 hW2 hV2 hWV2 hW_ord hV_ord hnC htop1 htop2c hsumC1
        hno_auto_sB_22_y0 hno_m0_sB_yy_22 h3A h3B
    · have h3C : V1 + V2 ≤ W2 + x0 := by
        by_contra hlt; apply hno_x1_22; left
        clear * - hsA hW1 hV1 hW2 hV2 hW_ord hV_ord hcase h3A h3B hlt; omega
      exact iii5_arith_branch3C hsA hW1 hV1 hW2 hV2 hW_ord hV_ord hnC htop2c hsumC1
        hno_auto_sB_11_y0 hno_auto_sB_11_V3 hno_m0_sB_yy_12 hno_m0_yx_12
        hno_tri_1221_x0_V3 hno_bt_sing_V1_x0 h3A h3B h3C

-- Complete pure-Nat arithmetic contradiction for H1 Subcase III.5

private theorem h1_iii5_arith_contra
    {sA W1 W2 W3 x0 x1 nB V1 V2 V3 y0 y1 nC : Nat}
    (hsA : 2 ≤ sA) (hW1 : 4 ≤ W1) (hV1 : 4 ≤ V1) (hW2 : 3 ≤ W2) (hV2 : 3 ≤ V2)
    (hWV2 : 7 ≤ W2 + V2)
    (hW_ord : 2 ≤ x0 ∧ x0 ≤ x1 ∧ x1 ≤ W3 ∧ W3 ≤ W2 ∧ W2 ≤ W1)
    (hV_ord : 2 ≤ y0 ∧ y0 ≤ y1 ∧ y1 ≤ V3 ∧ V3 ≤ V2 ∧ V2 ≤ V1)
    (hnB : 1 ≤ nB) (hnC : 1 ≤ nC)
    (hnB1 : nB = 1 → x0 = x1 ∧ x1 = W3)
    (htop1 : W1 + W2 + V1 + V2 + (x0 - 2) + (y0 - 2) ≤ 15 + 2 * sA)
    (htop2b : 2 ≤ nB → W1 + W2 + V1 + V2 + (x0 - 2) + (W3 - 2) + (y0 - 2) ≤ 15 + 2 * sA)
    (htop2c : 2 ≤ nC → W1 + W2 + V1 + V2 + (x0 - 2) + (y0 - 2) + (V3 - 2) ≤ 15 + 2 * sA)
    (hsumB1 : nB = 1 → V1 + V2 + 1 + y0 ≤ W1 + W2 + x0)
    (hsumC1 : nC = 1 → W1 + W2 + x0 ≤ V1 + V2 + 1 + y0)
    (hsumC1_2b : 2 ≤ nB → nC = 1 → W1 + W2 + x0 + W3 ≤ V1 + V2 + 1 + y0)
    (hgcd_ne : W3 = x0 → ¬ (W1 = W2 ∧ W2 = x0))
    (hgcd_ev : W3 = x0 → ¬ (W1 % 2 = 0 ∧ W2 % 2 = 0 ∧ x0 % 2 = 0))
    (hno_x1_22_x0 : ¬ x1Ok sA W1 V1 W2 V2 x0)
    (hno_x1_22_W3 : ¬ x1Ok sA W1 V1 W2 V2 W3)
    (hno_x1_11_x0 : ¬ x1Ok sA W2 V2 W1 V1 x0)
    (hno_auto_sC_12 : 2 ≤ nB → ¬ autoOk sA W2 V1 W1 V2 1 (1 + x0 + x1) (1 + x0 + x1))
    (hno_auto_sB_22_y0 : ¬ autoOk sA W1 V1 W2 V2 (2 + y0) 1 (2 + y0))
    (hno_auto_sB_11_y0 : ¬ autoOk sA W2 V2 W1 V1 (2 + y0) 1 (2 + y0))
    (hno_auto_sB_11_V3 : ¬ autoOk sA W2 V2 W1 V1 (2 + V3) 1 (2 + V3))
    (hno_auto_sB_x0 : ¬ autoOk sA W1 V1 x0 V2 (2 + y0) 1 (2 + y0))
    (hno_m0_sC_22 : 2 ≤ nB → ¬ m0StarOk sA W1 V1 W2 V2 1 (1 + x0 + x1) (1 + x0 + x1))
    (hno_m0_sC_11 : 2 ≤ nB → ¬ m0StarOk sA W2 V2 W1 V1 1 (1 + x0 + x1) (1 + x0 + x1))
    (hno_m0_sC_21 : 2 ≤ nB → ¬ m0StarOk sA W1 V2 W2 V1 1 (1 + x0 + x1) (1 + x0 + x1))
    (hno_m0_sB_yy_22 : 2 ≤ nC → ¬ m0StarOk sA W1 V1 W2 V2 (1 + y0 + y1) 1 (1 + y0 + y1))
    (hno_m0_sB_yy_12 : 2 ≤ nC → ¬ m0StarOk sA W2 V1 W1 V2 (1 + y0 + y1) 1 (1 + y0 + y1))
    (hno_m0_xy_22 : y0 + 1 < x0 → x0 + 1 - y0 ≠ y0 → ¬ m0StarOk sA W1 V1 W2 V2 1 (x0 + 1 - y0) (x0 + 1))
    (hno_m0_yx_12 : x0 + 1 < y0 → y0 + 1 - x0 ≠ x0 → ¬ m0StarOk sA W2 V1 W1 V2 (y0 + 1 - x0) 1 (y0 + 1))
    (hno_tri_1221_x0_V3 : 3 ≤ x0 → 3 ≤ V3 → ¬ triPairOk sA W1 V2 W2 V1 x0 V3)
    (hno_o2_W120 : 2 ≤ nB → ¬ o2TriOk sA V1 W1 W2 x0)
    (hno_o2_W201 : 2 ≤ nB → ¬ o2TriOk sA V1 W2 x0 x1)
    (hno_o2_W201_eq : 2 ≤ nB → ¬ o2TriEqOk sA V1 W2 x0 x1)
    (hno_bt_sing_V2_x0 : 4 ≤ V2 → V2 ≤ 4 + sA → V2 - 2 = x0 → False)
    (hno_bt_sing_V2_W2 : 4 ≤ V2 → V2 ≤ 4 + sA → V2 - 2 = W2 → 3 ≤ W3 → False)
    (hno_bt_sing_V1_x0 : 4 ≤ V1 → V1 ≤ 4 + sA → V1 - 2 = x0 → False)
    (hno_bt_csing_W2_y0 : 4 ≤ W2 → W2 ≤ 4 + sA → W2 - 2 = y0 → False) : False := by
  by_cases h1 : W2 + x0 ≤ V2
  · exact iii5_arith_branch1 hsA hW1 hV1 hW2 hV2 hW_ord hV_ord hnB htop1 htop2b hsumB1
      hno_x1_22_x0 hno_o2_W120 hno_o2_W201 hno_m0_sC_22 hno_auto_sC_12 h1
  · by_cases h2 : V2 + 1 = W2 + x0
    · by_cases hlt : x0 < W3
      · exact iii5_arith_branch2a hW1 hW2 hV2 hW_ord hV_ord hnB hnB1 htop2b hno_x1_22_W3 h2 hlt
      · have hW3_eq : W3 = x0 := by clear * - hW_ord hlt; omega
        have hx1_eq : x1 = x0 := by clear * - hW_ord hW3_eq; omega
        subst hW3_eq; subst hx1_eq
        exact iii5_arith_branch2b hsA hW1 hV1 hW2 hV2 ⟨hW_ord.1, hW_ord.2.2.2.1, hW_ord.2.2.2.2⟩
          hV_ord hnB hnC htop1
          (fun hn => by have := htop2b hn; clear * - this; omega)
          htop2c hsumB1 hsumC1 (hgcd_ev rfl)
          hno_x1_11_x0 hno_m0_sC_22 hno_m0_sC_11 hno_m0_sC_21
          hno_auto_sB_11_y0 hno_auto_sB_11_V3 hno_m0_sB_yy_12
          hno_o2_W120 hno_o2_W201 hno_tri_1221_x0_V3
          hno_bt_sing_V2_x0 hno_bt_sing_V2_W2 hno_bt_csing_W2_y0
          hno_m0_xy_22 hno_m0_yx_12 h2
    · exact iii5_arith_branch3 hsA hW1 hV1 hW2 hV2 hWV2 hW_ord hV_ord hnB hnC
        htop1 htop2b htop2c hsumB1 hsumC1 hsumC1_2b hgcd_ne
        hno_x1_22_x0 hno_x1_11_x0
        hno_auto_sB_22_y0 hno_auto_sB_11_y0 hno_auto_sB_11_V3 hno_auto_sB_x0
        hno_m0_sB_yy_22 hno_m0_sB_yy_12 hno_m0_yx_12
        hno_tri_1221_x0_V3 hno_o2_W201 hno_o2_W201_eq
        hno_bt_sing_V1_x0 hno_bt_csing_W2_y0
        (by clear * - h1 h2; omega)
-- ============================================================================
-- Section 4B: Subcase III.5 (sB = 0, sC = 1, sA >= 2, W1 >= 4, V1 >= 4, W2 + V2 >= 7)
-- ============================================================================

private lemma h1_iii5_list_split2 {L : List ℕ} (h2 : 2 ≤ L.length) :
    ∃ R : Multiset ℕ, (L : Multiset ℕ) = L[0] ::ₘ L[1] ::ₘ R := by
  cases L with
  | nil => simp at h2
  | cons a tl =>
    cases tl with
    | nil => simp at h2
    | cons b tl2 => exact ⟨(tl2 : Multiset ℕ), rfl⟩

private lemma h1_iii5_list_split_first_last {L : List ℕ} (h2 : 2 ≤ L.length) :
    ∃ R : Multiset ℕ, (L : Multiset ℕ) = L[0] ::ₘ L[L.length - 1] ::ₘ R := by
  cases L with
  | nil => simp at h2
  | cons a tl =>
    have htl_ne : tl ≠ [] := by intro h; subst h; simp at h2
    set u := tl.getLast htl_ne
    have htl_eq : tl = tl.dropLast ++ [u] := (List.dropLast_append_getLast htl_ne).symm
    have hlast : (a :: tl)[(a :: tl).length - 1]'(by simp) = u := by
      have := List.getLast_eq_getElem (List.cons_ne_nil a tl)
      rw [← this, List.getLast_cons htl_ne]
    rw [hlast]
    refine ⟨(tl.dropLast : Multiset ℕ), ?_⟩
    conv_lhs => rw [htl_eq]
    change a ::ₘ ((tl.dropLast : Multiset ℕ) + (u ::ₘ 0)) = a ::ₘ u ::ₘ (tl.dropLast : Multiset ℕ)
    simp only [← Multiset.singleton_add]; abel

private lemma h1_iii5_list_sum_ge_first_last {L : List ℕ} (h2 : 2 ≤ L.length)
    (hge2 : ∀ x ∈ L, 2 ≤ x) :
    L[0] + L[L.length - 1] + 2 * (L.length - 2) ≤ L.sum := by
  rcases h1_iii5_list_split_first_last h2 with ⟨R, hR⟩
  have hR_card : R.card = L.length - 2 := by
    have := congrArg Multiset.card hR; simp at this; omega
  have hR_sum : L[0] + L[L.length - 1] + R.sum = L.sum := by
    have := congrArg Multiset.sum hR; simp at this; omega
  have hR_ge2 : 2 * R.card ≤ R.sum := by
    have hR_mem : ∀ x ∈ R, 2 ≤ x := fun x hx =>
      hge2 x (Multiset.mem_coe.mp (by rw [hR]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)))
    have haux : ∀ M : Multiset ℕ, (∀ x ∈ M, 2 ≤ x) → 2 * M.card ≤ M.sum := fun M => by
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hM; simp only [Multiset.card_cons, Multiset.sum_cons]
        have := hM a (Multiset.mem_cons_self _ _)
        have := ih (fun y hy => hM y (Multiset.mem_cons_of_mem hy)); omega
    exact haux R hR_mem
  omega

private lemma h1_iii5_x1 {d p sA hW hV pW pV x : ℕ} {a b c B_rem C_rem : Multiset ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = hW ::ₘ pW ::ₘ (x ::ₘ B_rem))
    (hc_eq : c = hV ::ₘ pV ::ₘ (1 ::ₘ C_rem))
    (hhW : 2 ≤ hW) (hhV : 2 ≤ hV)
    (hB_pos : ∀ z ∈ B_rem, 1 ≤ z) (hC_pos : ∀ z ∈ C_rem, 1 ≤ z)
    (hx2 : 2 ≤ x) (hbc_card : b.card + c.card = p + 3)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hok : x1Ok sA hW hV pW pV x) :
    ∃ x' y' z' : Perm (Fin d),
      fullCycleType x' = a ∧ fullCycleType y' = b ∧ fullCycleType z' = c ∧
      x' * y' * z' = 1 ∧ Transitive x' y' z' := by
  have ht₂ : HasMultiTreeEdgeAt (x + 1) (1 ::ₘ ({x} : Multiset ℕ)) (x ::ₘ ({1} : Multiset ℕ)) 1 x :=
    universal_multiTree_edgeAt (x + 1) (by simp) le_rfl (by omega) (by omega)
      (fun u hu => by simp at hu; omega) (fun u hu => by simp at hu; omega)
      (by simp; omega) (by simp) (by simp; omega) (Or.inr (by simp))
  have hB_card : B_rem.card + C_rem.card + 3 = p := by
    rw [hb_eq, hc_eq] at hbc_card; simp at hbc_card; omega
  have hB_s : hW + pW + B_rem.sum + ({x} : Multiset ℕ).sum = d := by
    rw [hb_eq] at hbsum; simp at hbsum ⊢; omega
  have hC_s : hV + pV + C_rem.sum + ({1} : Multiset ℕ).sum = d := by
    rw [hc_eq] at hcsum; simp at hcsum ⊢; omega
  have hB_out : hW ::ₘ pW ::ₘ (B_rem + {x}) = b := by
    rw [hb_eq, add_comm B_rem {x}, Multiset.singleton_add]
  have hC_out : hV ::ₘ pV ::ₘ (C_rem + {1}) = c := by
    rw [hc_eq, add_comm C_rem {1}, Multiset.singleton_add]
  rcases hok with hL | hR
  · have hres := h1_ch_m0p_core (d := d) (p := p) (sA := sA)
      (hW := hW) (hV := hV) (pW := pW) (pV := pV)
      (w₁ := 1) (v₁ := pW + x - pV) (w₁' := pW - 1) (v₁' := pV - x)
      (w₂ := 1) (v₂ := x) (d₁ := pW) (d₂ := x + 1)
      (B₀' := B_rem) (B₂' := {x}) (C₀' := C_rem) (C₂' := {1})
      hp4 hd_eq hB_pos hC_pos hB_card (by simp) hB_s hC_s
      le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
      (by simp; omega) (by simp) (by omega) (by omega)
      (by omega) (by omega) (by omega) ht₂
    rw [← ha_eq, hB_out, hC_out] at hres; exact hres
  · have hres := h1_ch_m0p_core (d := d) (p := p) (sA := sA)
      (hW := hW) (hV := hV) (pW := pW) (pV := pV)
      (w₁ := pV + 2 - pW - x) (v₁ := 1) (w₁' := pW - 1) (v₁' := pV - x)
      (w₂ := 1) (v₂ := x) (d₁ := pV - x + 1) (d₂ := x + 1)
      (B₀' := B_rem) (B₂' := {x}) (C₀' := C_rem) (C₂' := {1})
      hp4 hd_eq hB_pos hC_pos hB_card (by simp) hB_s hC_s
      (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
      (by simp; omega) (by simp) (by omega) (by omega)
      (by omega) (by omega) (by omega) ht₂
    rw [← ha_eq, hB_out, hC_out] at hres; exact hres

private lemma h1_iii5_auto {d p sA hW hV pW pV w₂ v₂ d₂ : ℕ}
    {a b c B₀' B₂' C₀' C₂' : Multiset ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = hW ::ₘ pW ::ₘ (B₀' + B₂'))
    (hc_eq : c = hV ::ₘ pV ::ₘ (C₀' + C₂'))
    (hB₀p : ∀ z ∈ B₀', 1 ≤ z) (hC₀p : ∀ z ∈ C₀', 1 ≤ z)
    (hcard₂ : B₂'.card + C₂'.card = 2)
    (hbc_card : b.card + c.card = p + 3) (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hB₂s : w₂ + B₂'.sum = d₂) (hC₂s : v₂ + C₂'.sum = d₂)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂)
    (hok : autoOk sA hW hV pW pV w₂ v₂ d₂) :
    ∃ x' y' z' : Perm (Fin d),
      fullCycleType x' = a ∧ fullCycleType y' = b ∧ fullCycleType z' = c ∧
      x' * y' * z' = 1 ∧ Transitive x' y' z' := by
  unfold autoOk at hok
  dsimp only at hok
  set w₁' := pW - w₂
  set v₁' := pV - v₂
  set d₁ := max 3 (max (w₁' + 1) (v₁' + 1))
  set w₁ := d₁ - w₁'
  set v₁ := d₁ - v₁'
  have hd₁_ge1 : w₁' + 1 ≤ d₁ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hd₁_ge2 : v₁' + 1 ≤ d₁ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hB_card : B₀'.card + C₀'.card + 3 = p := by
    rw [hb_eq, hc_eq] at hbc_card; simp at hbc_card; omega
  have hB_s : hW + pW + B₀'.sum + B₂'.sum = d := by
    rw [hb_eq] at hbsum; simp at hbsum; omega
  have hC_s : hV + pV + C₀'.sum + C₂'.sum = d := by
    rw [hc_eq] at hcsum; simp at hcsum; omega
  have hres := h1_ch_m0p_core (d := d) (p := p) (sA := sA)
    (hW := hW) (hV := hV) (pW := pW) (pV := pV)
    (w₁ := w₁) (v₁ := v₁) (w₁' := w₁') (v₁' := v₁')
    (w₂ := w₂) (v₂ := v₂) (d₁ := d₁) (d₂ := d₂)
    (B₀' := B₀') (B₂' := B₂') (C₀' := C₀') (C₂' := C₂')
    hp4 hd_eq hB₀p hC₀p hB_card hcard₂ hB_s hC_s
    (by omega) (by omega) (by omega) (by omega) hok.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.1
    (by omega) (by omega) (by omega) hok.1 hok.2.2.1 (by omega) (by omega)
    hB₂s hC₂s hok.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.1
    hok.2.2.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2.2.2.1
    hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ht₂
  rw [← ha_eq, ← hb_eq, ← hc_eq] at hres; exact hres

private lemma h1_iii5_m0Star {d p sA hW hV pW pV w₂ v₂ d₂ : ℕ}
    {a b c B₁' B₂' C₁' C₂' : Multiset ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = hW ::ₘ pW ::ₘ (B₁' + B₂'))
    (hc_eq : c = hV ::ₘ pV ::ₘ (C₁' + C₂'))
    (hB₁p : ∀ z ∈ B₁', 0 < z) (hC₁p : ∀ z ∈ C₁', 0 < z)
    (hcard₂ : B₂'.card + C₂'.card = 2)
    (hbc_card : b.card + c.card = p + 3) (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hB₂s : w₂ + B₂'.sum = d₂) (hC₂s : v₂ + C₂'.sum = d₂)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂)
    (h1in : 1 ∈ B₁' ∨ 1 ∈ C₁')
    (hok : m0StarOk sA hW hV pW pV w₂ v₂ d₂) :
    ∃ x' y' z' : Perm (Fin d),
      fullCycleType x' = a ∧ fullCycleType y' = b ∧ fullCycleType z' = c ∧
      x' * y' * z' = 1 ∧ Transitive x' y' z' := by
  unfold m0StarOk at hok
  have hB_card : B₁'.card + C₁'.card + 3 = p := by
    rw [hb_eq, hc_eq] at hbc_card; simp at hbc_card; omega
  have hB_s : hW + pW + B₁'.sum + B₂'.sum = d := by
    rw [hb_eq] at hbsum; simp at hbsum; omega
  have hC_s : hV + pV + C₁'.sum + C₂'.sum = d := by
    rw [hc_eq] at hcsum; simp at hcsum; omega
  have hres := h1_m0_333_core (d := d) (p := p) (sA := sA)
    (hW := hW) (hV := hV) (pW := pW) (pV := pV) (w₂ := w₂) (v₂ := v₂) (d₂ := d₂)
    (B₁' := B₁') (B₂' := B₂') (C₁' := C₁') (C₂' := C₂')
    hp4 hd_eq hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2.1 hok.2.2.2.2.2.1 hok.2.2.2.2.2.2.1
    hok.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2
    hB₁p hC₁p hB_card hcard₂ hB_s hC_s hB₂s hC₂s ht₂ h1in
  rw [← ha_eq, ← hb_eq, ← hc_eq] at hres; exact hres

private lemma h1_iii5_edgeAt_xy {x y : ℕ} (_hx2 : 2 ≤ x) (hy2 : 2 ≤ y) (hlt : y + 1 < x) (_hne : x + 1 - y ≠ y) :
    HasMultiTreeEdgeAt (x + 1) (1 ::ₘ ({x} : Multiset ℕ)) ((x + 1 - y) ::ₘ ({y} : Multiset ℕ)) 1 (x + 1 - y) := by
  apply edgeAt_of_w_eq_one_no1 (d := x + 1) (v := x + 1 - y) (b_rem := {x}) (c_rem := {y})
  · omega
  · simp
  · intro u hu; simp at hu; omega
  · intro u hu; simp at hu; omega
  · simp; omega
  · simp; omega
  · set g := ({x} + ((x + 1 - y - 1) ::ₘ ({y} : Multiset ℕ))).gcd
    have hd1 : g ∣ (x - y) := Multiset.gcd_dvd (by simp [show x + 1 - y - 1 = x - y by omega])
    have hd2 : g ∣ y := Multiset.gcd_dvd (by simp)
    have hle1 : g ≤ x - y := Nat.le_of_dvd (by omega) hd1
    have hle2 : g ≤ y := Nat.le_of_dvd (by omega) hd2
    change g * (({x} : Multiset ℕ).card + ({y} : Multiset ℕ).card) ≤ x + 1 - 1
    simp only [Multiset.card_singleton]; omega

private lemma h1_iii5_tri {d p sA hW₁ hV₁ hW₂ hV₂ W₃ V₃ : ℕ} {a b c Lb₃ Lc₃ : Multiset ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = hW₁ ::ₘ W₃ ::ₘ hW₂ ::ₘ Lb₃)
    (hc_eq : c = hV₁ ::ₘ V₃ ::ₘ hV₂ ::ₘ Lc₃)
    (hhW1 : 4 ≤ hW₁) (hhV1 : 3 ≤ hV₁) (hhW2 : 3 ≤ hW₂) (hhV2 : 4 ≤ hV₂)
    (hLb_pos : ∀ z ∈ Lb₃, 0 < z) (hLc_pos : ∀ z ∈ Lc₃, 0 < z)
    (hbc_card : b.card + c.card = p + 3) (hbsum : b.sum = d) (hcsum : c.sum = d)
    (h1in : 1 ∈ Lb₃ ∨ 1 ∈ Lc₃)
    (hok : triPairOk sA hW₁ hV₁ hW₂ hV₂ W₃ V₃) :
    ∃ x' y' z' : Perm (Fin d),
      fullCycleType x' = a ∧ fullCycleType y' = b ∧ fullCycleType z' = c ∧
      x' * y' * z' = 1 ∧ Transitive x' y' z' := by
  have hcard : Lb₃.card + Lc₃.card + 3 = p := by rw [hb_eq, hc_eq] at hbc_card; simp at hbc_card; omega
  have hBs : hW₁ + hW₂ + W₃ + Lb₃.sum = d := by rw [hb_eq] at hbsum; simp at hbsum; omega
  have hCs : hV₁ + hV₂ + V₃ + Lc₃.sum = d := by rw [hc_eq] at hcsum; simp at hcsum; omega
  rcases hok with ⟨hW33, hV33⟩ | h2 | h3
  · have hres := h1_tri_f3 (d := d) (p := p) (sA := sA)
      (hW₁ := hW₁) (hW₂ := hW₂) (W₃ := W₃) (hV₁ := hV₁) (hV₂ := hV₂) (V₃ := V₃)
      (w₂₁ := 2) (v₂₁ := 1) (w₂₃ := 1) (v₂₃ := 2)
      (w₃₁ := 1) (v₃₁ := 2) (w₃₂ := 2) (v₃₂ := 1) (d₃ := 3)
      (Lb₃ := Lb₃) (Lc₃ := Lc₃)
      hp4 hd_eq hLb_pos hLc_pos hcard hBs hCs h1in
      (by omega) le_rfl le_rfl (by omega) (by omega) (by omega) rfl rfl (by omega)
      le_rfl (by omega) (by omega) le_rfl (by omega) (by omega) rfl rfl (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [← ha_eq, ← hb_eq, ← hc_eq] at hres; exact hres
  · dsimp only at h2
    rcases h2 with ⟨hW3_2, hV3_3, hwv32, h3ne, hd3_le, hw21_lt, hv21_lt, hwv12, hw31_lt, hv31_lt, hwv31, hwv13⟩
    set d₃ := max 3 (max W₃ (V₃ - 1))
    have hd3_1 : W₃ ≤ d₃ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hd3_2 : V₃ - 1 ≤ d₃ := le_trans (le_max_right _ _) (le_max_right _ _)
    have hres := h1_tri_f3 (d := d) (p := p) (sA := sA)
      (hW₁ := hW₁) (hW₂ := hW₂) (W₃ := W₃) (hV₁ := hV₁) (hV₂ := hV₂) (V₃ := V₃)
      (w₂₁ := 2) (v₂₁ := 1) (w₂₃ := 1) (v₂₃ := 2)
      (w₃₁ := d₃ - (W₃ - 1)) (v₃₁ := d₃ - (V₃ - 2)) (w₃₂ := W₃ - 1) (v₃₂ := V₃ - 2) (d₃ := d₃)
      (Lb₃ := Lb₃) (Lc₃ := Lc₃)
      hp4 hd_eq hLb_pos hLc_pos hcard hBs hCs h1in
      (by omega) le_rfl le_rfl (by omega) (by omega) (by omega) rfl rfl (by omega)
      (by omega) (by omega) (by omega) (by omega) hwv31 hwv32
      (by omega) (by omega) h3ne hd3_le (by omega) (by omega)
      hw21_lt hv21_lt hw31_lt hv31_lt hwv12 hwv13
    rw [← ha_eq, ← hb_eq, ← hc_eq] at hres; exact hres
  · dsimp only at h3
    rcases h3 with ⟨hW3_3, hV3_2, hwv32, h3ne, hd3_le, hw21_lt, hv21_lt, hwv12, hw31_lt, hv31_lt, hwv31, hwv13⟩
    set d₃ := max 3 (max (W₃ - 1) V₃)
    have hd3_1 : W₃ - 1 ≤ d₃ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hd3_2 : V₃ ≤ d₃ := le_trans (le_max_right _ _) (le_max_right _ _)
    have hres := h1_tri_f3 (d := d) (p := p) (sA := sA)
      (hW₁ := hW₁) (hW₂ := hW₂) (W₃ := W₃) (hV₁ := hV₁) (hV₂ := hV₂) (V₃ := V₃)
      (w₂₁ := 1) (v₂₁ := 2) (w₂₃ := 2) (v₂₃ := 1)
      (w₃₁ := d₃ - (W₃ - 2)) (v₃₁ := d₃ - (V₃ - 1)) (w₃₂ := W₃ - 2) (v₃₂ := V₃ - 1) (d₃ := d₃)
      (Lb₃ := Lb₃) (Lc₃ := Lc₃)
      hp4 hd_eq hLb_pos hLc_pos hcard hBs hCs h1in
      le_rfl (by omega) (by omega) le_rfl (by omega) (by omega) rfl rfl (by omega)
      (by omega) (by omega) (by omega) (by omega) hwv31 hwv32
      (by omega) (by omega) h3ne hd3_le (by omega) (by omega)
      hw21_lt hv21_lt hw31_lt hv31_lt hwv12 hwv13
    rw [← ha_eq, ← hb_eq, ← hc_eq] at hres; exact hres

/-- Exact `s = 1, h1 = 1` Ortho2 contradiction for `o2TriEqOk` (`s1 + s2 + s3 = V1`, `8 ≤ V1 ≤ 8 + sA`). -/
private lemma h1_iii5_o2_3_eq {d p sA V₁ s₁ s₂ s₃ : ℕ} {a b c : Multiset ℕ}
    (ho2 : ¬ Ortho2Pred d a b c)
    (hp4 : 4 ≤ p) (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1) (ha_cnt1 : a.count 1 = sA)
    (hd_eq : p + 6 + sA = d) (hbc_card : b.card + c.card = p + 3)
    (hV1_mem : V₁ ∈ c) (_hV1_ge4 : 4 ≤ V₁) (hsC1 : 1 ≤ c.count 1)
    (hb_sum : b.sum = d) (hS_le : ({s₁, s₂, s₃} : Multiset ℕ) ≤ b) (hb_card4 : 4 ≤ b.card)
    (hok : o2TriEqOk sA V₁ s₁ s₂ s₃) : False := by
  unfold o2TriEqOk at hok
  apply ho2
  have hc_card2 : 2 ≤ c.card := by
    have h1_mem : (1 : ℕ) ∈ c := Multiset.count_pos.mp (by omega)
    have hV1_er : V₁ ∈ c.erase 1 := (Multiset.mem_erase_of_ne (by omega)).mpr hV1_mem
    have h1 := congrArg Multiset.card (Multiset.cons_erase h1_mem)
    have h2 := congrArg Multiset.card (Multiset.cons_erase hV1_er)
    simp only [Multiset.card_cons] at h1 h2; omega
  set S : Multiset ℕ := {s₁, s₂, s₃}
  have hS_card : S.card = 3 := by simp [S]
  have hS_sum : S.sum = s₁ + s₂ + s₃ := by simp [S]; omega
  set c2 := b - S
  have hc2_le : c2 ≤ b := Multiset.sub_le_self b S
  have hc2_card : c2.card = b.card - 3 := by rw [Multiset.card_sub hS_le, hS_card]
  have hc2_sum : c2.sum = d - (s₁ + s₂ + s₃) := by
    have h1 : c2.sum + S.sum = b.sum := by
      rw [← Multiset.sum_add, Multiset.sub_add_cancel hS_le]
    omega
  refine ⟨a, c, b, triple_eq_acb a b c, p, by rw [ha_eq]; exact Multiset.mem_cons_self _ _, by omega,
    V₁, hV1_mem, by omega, 1, hsC1, 1, le_rfl, c2, hc2_le, by omega, by omega, ?_⟩
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega,
    Or.inr (Or.inr (Or.inl (by omega))), Or.inl rfl⟩

private lemma h1_iii5_starC_auto {d p sA hW hV pW pV x₀ x₁ : ℕ} {a b c Lb2 Lc : Multiset ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = hW ::ₘ pW ::ₘ (x₀ ::ₘ x₁ ::ₘ Lb2))
    (hc_eq : c = hV ::ₘ pV ::ₘ (Lc + Multiset.replicate 1 1))
    (hB_p : ∀ z ∈ Lb2, 1 ≤ z) (hC_p : ∀ z ∈ Lc, 1 ≤ z) (hx0 : 2 ≤ x₀) (hx1 : 2 ≤ x₁)
    (hbc_card : b.card + c.card = p + 3) (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hok : autoOk sA hW hV pW pV 1 (1 + x₀ + x₁) (1 + x₀ + x₁)) :
    ∃ x' y' z' : Perm (Fin d),
      fullCycleType x' = a ∧ fullCycleType y' = b ∧ fullCycleType z' = c ∧
      x' * y' * z' = 1 ∧ Transitive x' y' z' := by
  have hb_eq' : b = hW ::ₘ pW ::ₘ (Lb2 + ({x₀, x₁} : Multiset ℕ)) := by rw [hb_eq, h1_add_pair]
  have hc_eq' : c = hV ::ₘ pV ::ₘ ((Lc + Multiset.replicate 1 1) + 0) := by rw [hc_eq, add_zero]
  have ht₂ : HasMultiTreeEdgeAt (1 + x₀ + x₁) (1 ::ₘ ({x₀, x₁} : Multiset ℕ)) ((1 + x₀ + x₁) ::ₘ 0) 1 (1 + x₀ + x₁) := by
    simpa [Multiset.cons_zero] using edgeAt_star3_C (w₂ := 1) (x₁ := x₀) (x₂ := x₁) le_rfl (by omega) (by omega)
  exact h1_iii5_auto hp4 hd_eq ha_eq hb_eq' hc_eq' hB_p
    (fun z hz => by
      rcases Multiset.mem_add.mp hz with h | h
      · exact hC_p z h
      · rw [Multiset.eq_of_mem_replicate h])
    (by simp) hbc_card hbsum hcsum (by simp; omega) (by simp) ht₂ hok

private lemma h1_iii5_starB_auto {d p sA hW hV pW pV y : ℕ} {a b c B₀' C₀' : Multiset ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = hW ::ₘ pW ::ₘ B₀')
    (hc_eq : c = hV ::ₘ pV ::ₘ ((y ::ₘ C₀') + Multiset.replicate 1 1))
    (hB₀p : ∀ z ∈ B₀', 1 ≤ z) (hC₀p : ∀ z ∈ C₀', 1 ≤ z) (hy2 : 2 ≤ y)
    (hbc_card : b.card + c.card = p + 3) (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hok : autoOk sA hW hV pW pV (2 + y) 1 (2 + y)) :
    ∃ x' y' z' : Perm (Fin d),
      fullCycleType x' = a ∧ fullCycleType y' = b ∧ fullCycleType z' = c ∧
      x' * y' * z' = 1 ∧ Transitive x' y' z' := by
  have hb_eq' : b = hW ::ₘ pW ::ₘ (B₀' + 0) := by rw [hb_eq, add_zero]
  have hc_eq' : c = hV ::ₘ pV ::ₘ (C₀' + ({1, y} : Multiset ℕ)) := by rw [hc_eq, h1_add_rep1, h1_add_pair]
  have ht₂ : HasMultiTreeEdgeAt (2 + y) ((2 + y) ::ₘ 0) (1 ::ₘ ({1, y} : Multiset ℕ)) (2 + y) 1 := by
    have h0 := edgeAt_star3_B (v₂ := 1) (y₁ := 1) (y₂ := y) le_rfl le_rfl (by omega)
    have heq : 1 + 1 + y = 2 + y := by omega
    rw [heq] at h0; simpa [Multiset.cons_zero] using h0
  exact h1_iii5_auto hp4 hd_eq ha_eq hb_eq' hc_eq' hB₀p hC₀p
    (by simp) hbc_card hbsum hcsum (by simp) (by simp; omega) ht₂ hok

private lemma h1_iii5_starC_m0 {d p sA hW hV pW pV x₀ x₁ : ℕ} {a b c Lb2 Lc : Multiset ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = hW ::ₘ pW ::ₘ (x₀ ::ₘ x₁ ::ₘ Lb2))
    (hc_eq : c = hV ::ₘ pV ::ₘ (Lc + Multiset.replicate 1 1))
    (hB_p : ∀ z ∈ Lb2, 0 < z) (hC_p : ∀ z ∈ Lc, 0 < z) (hx0 : 2 ≤ x₀) (hx1 : 2 ≤ x₁)
    (hbc_card : b.card + c.card = p + 3) (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hok : m0StarOk sA hW hV pW pV 1 (1 + x₀ + x₁) (1 + x₀ + x₁)) :
    ∃ x' y' z' : Perm (Fin d),
      fullCycleType x' = a ∧ fullCycleType y' = b ∧ fullCycleType z' = c ∧
      x' * y' * z' = 1 ∧ Transitive x' y' z' := by
  have hb_eq' : b = hW ::ₘ pW ::ₘ (Lb2 + ({x₀, x₁} : Multiset ℕ)) := by rw [hb_eq, h1_add_pair]
  have hc_eq' : c = hV ::ₘ pV ::ₘ ((Lc + Multiset.replicate 1 1) + 0) := by rw [hc_eq, add_zero]
  have ht₂ : HasMultiTreeEdgeAt (1 + x₀ + x₁) (1 ::ₘ ({x₀, x₁} : Multiset ℕ)) ((1 + x₀ + x₁) ::ₘ 0) 1 (1 + x₀ + x₁) := by
    simpa [Multiset.cons_zero] using edgeAt_star3_C (w₂ := 1) (x₁ := x₀) (x₂ := x₁) le_rfl (by omega) (by omega)
  have h1in : 1 ∈ Lc + Multiset.replicate 1 1 :=
    Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
  exact h1_iii5_m0Star hp4 hd_eq ha_eq hb_eq' hc_eq' hB_p
    (fun z hz => by
      rcases Multiset.mem_add.mp hz with h | h
      · exact hC_p z h
      · rw [Multiset.eq_of_mem_replicate h]; omega)
    (by simp) hbc_card hbsum hcsum (by simp; omega) (by simp) ht₂ (Or.inr h1in) hok

private lemma h1_iii5_starB_m0 {d p sA hW hV pW pV y₀ y₁ : ℕ} {a b c Lb Lc2 : Multiset ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = hW ::ₘ pW ::ₘ Lb)
    (hc_eq : c = hV ::ₘ pV ::ₘ ((y₀ ::ₘ y₁ ::ₘ Lc2) + Multiset.replicate 1 1))
    (hB_p : ∀ z ∈ Lb, 0 < z) (hC_p : ∀ z ∈ Lc2, 0 < z) (hy0 : 2 ≤ y₀) (hy1 : 2 ≤ y₁)
    (hbc_card : b.card + c.card = p + 3) (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hok : m0StarOk sA hW hV pW pV (1 + y₀ + y₁) 1 (1 + y₀ + y₁)) :
    ∃ x' y' z' : Perm (Fin d),
      fullCycleType x' = a ∧ fullCycleType y' = b ∧ fullCycleType z' = c ∧
      x' * y' * z' = 1 ∧ Transitive x' y' z' := by
  have hb_eq' : b = hW ::ₘ pW ::ₘ (Lb + 0) := by rw [hb_eq, add_zero]
  have hc_eq' : c = hV ::ₘ pV ::ₘ ((Lc2 + Multiset.replicate 1 1) + ({y₀, y₁} : Multiset ℕ)) := by
    rw [hc_eq, h1_add_rep1, h1_add_pair, h1_add_rep1, Multiset.cons_swap 1 y₀, Multiset.cons_swap 1 y₁]
  have ht₂ : HasMultiTreeEdgeAt (1 + y₀ + y₁) ((1 + y₀ + y₁) ::ₘ 0) (1 ::ₘ ({y₀, y₁} : Multiset ℕ)) (1 + y₀ + y₁) 1 := by
    simpa [Multiset.cons_zero] using edgeAt_star3_B (v₂ := 1) (y₁ := y₀) (y₂ := y₁) le_rfl (by omega) (by omega)
  have h1in : 1 ∈ Lc2 + Multiset.replicate 1 1 :=
    Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
  exact h1_iii5_m0Star hp4 hd_eq ha_eq hb_eq' hc_eq' hB_p
    (fun z hz => by
      rcases Multiset.mem_add.mp hz with h | h
      · exact hC_p z h
      · rw [Multiset.eq_of_mem_replicate h]; omega)
    (by simp) hbc_card hbsum hcsum (by simp) (by simp; omega) ht₂ (Or.inr h1in) hok

private lemma h1_iii5_xy_m0 {d p sA hW hV pW pV x₀ y₀ : ℕ} {a b c Lb' Lc' : Multiset ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = hW ::ₘ pW ::ₘ (x₀ ::ₘ Lb'))
    (hc_eq : c = hV ::ₘ pV ::ₘ ((y₀ ::ₘ Lc') + Multiset.replicate 1 1))
    (hB_p : ∀ z ∈ Lb', 0 < z) (hC_p : ∀ z ∈ Lc', 0 < z)
    (hx0 : 2 ≤ x₀) (hy0 : 2 ≤ y₀) (hlt : y₀ + 1 < x₀) (hne : x₀ + 1 - y₀ ≠ y₀)
    (hbc_card : b.card + c.card = p + 3) (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hok : m0StarOk sA hW hV pW pV 1 (x₀ + 1 - y₀) (x₀ + 1)) :
    ∃ x' y' z' : Perm (Fin d),
      fullCycleType x' = a ∧ fullCycleType y' = b ∧ fullCycleType z' = c ∧
      x' * y' * z' = 1 ∧ Transitive x' y' z' := by
  have hb_eq' : b = hW ::ₘ pW ::ₘ (Lb' + {x₀}) := by
    rw [hb_eq, add_comm Lb' {x₀}, Multiset.singleton_add]
  have hc_eq' : c = hV ::ₘ pV ::ₘ ((Lc' + Multiset.replicate 1 1) + {y₀}) := by
    rw [hc_eq, h1_add_rep1, h1_add_rep1, add_comm (1 ::ₘ Lc') ({y₀} : Multiset ℕ),
      Multiset.singleton_add, Multiset.cons_swap 1 y₀]
  have ht₂ := h1_iii5_edgeAt_xy hx0 hy0 hlt hne
  have h1in : 1 ∈ Lc' + Multiset.replicate 1 1 :=
    Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
  exact h1_iii5_m0Star hp4 hd_eq ha_eq hb_eq' hc_eq' hB_p
    (fun z hz => by
      rcases Multiset.mem_add.mp hz with h | h
      · exact hC_p z h
      · rw [Multiset.eq_of_mem_replicate h]; omega)
    (by simp) hbc_card hbsum hcsum (by simp; omega) (by simp; omega) ht₂ (Or.inr h1in) hok

private lemma h1_iii5_yx_m0 {d p sA hW hV pW pV x₀ y₀ : ℕ} {a b c Lb' Lc' : Multiset ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = hW ::ₘ pW ::ₘ (x₀ ::ₘ Lb'))
    (hc_eq : c = hV ::ₘ pV ::ₘ ((y₀ ::ₘ Lc') + Multiset.replicate 1 1))
    (hB_p : ∀ z ∈ Lb', 0 < z) (hC_p : ∀ z ∈ Lc', 0 < z)
    (hx0 : 2 ≤ x₀) (hy0 : 2 ≤ y₀) (hlt : x₀ + 1 < y₀) (hne : y₀ + 1 - x₀ ≠ x₀)
    (hbc_card : b.card + c.card = p + 3) (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hok : m0StarOk sA hW hV pW pV (y₀ + 1 - x₀) 1 (y₀ + 1)) :
    ∃ x' y' z' : Perm (Fin d),
      fullCycleType x' = a ∧ fullCycleType y' = b ∧ fullCycleType z' = c ∧
      x' * y' * z' = 1 ∧ Transitive x' y' z' := by
  have hb_eq' : b = hW ::ₘ pW ::ₘ (Lb' + {x₀}) := by
    rw [hb_eq, add_comm Lb' {x₀}, Multiset.singleton_add]
  have hc_eq' : c = hV ::ₘ pV ::ₘ ((Lc' + Multiset.replicate 1 1) + {y₀}) := by
    rw [hc_eq, h1_add_rep1, h1_add_rep1, add_comm (1 ::ₘ Lc') ({y₀} : Multiset ℕ),
      Multiset.singleton_add, Multiset.cons_swap 1 y₀]
  have ht₂ := edgeAt_symm (h1_iii5_edgeAt_xy hy0 hx0 hlt hne)
  have h1in : 1 ∈ Lc' + Multiset.replicate 1 1 :=
    Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
  exact h1_iii5_m0Star hp4 hd_eq ha_eq hb_eq' hc_eq' hB_p
    (fun z hz => by
      rcases Multiset.mem_add.mp hz with h | h
      · exact hC_p z h
      · rw [Multiset.eq_of_mem_replicate h]; omega)
    (by simp) hbc_card hbsum hcsum (by simp; omega) (by simp; omega) ht₂ (Or.inr h1in) hok

private lemma h1_iii5_o2_bt_contra
    {d p sA W₁ W₂ W₃ x₀ x₁ V₁ V₂ V₃ y₀ y₁ : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hsA2 : 2 ≤ sA) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1) (ha_cnt1 : a.count 1 = sA)
    (hb_sum : b.sum = d) (hb_eq : b = W₁ ::ₘ W₂ ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = V₁ ::ₘ V₂ ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate 1 1)) (hc_cnt1 : c.count 1 = 1)
    (hW1 : 4 ≤ W₁) (hV1 : 4 ≤ V₁) (hW2 : 3 ≤ W₂) (hV2 : 3 ≤ V₂) (hWV2 : 7 ≤ W₂ + V₂)
    (hW_ord : 2 ≤ x₀ ∧ x₀ ≤ x₁ ∧ x₁ ≤ W₃ ∧ W₃ ≤ W₂ ∧ W₂ ≤ W₁)
    (hV_ord : 2 ≤ y₀ ∧ y₀ ≤ y₁ ∧ y₁ ≤ V₃ ∧ V₃ ≤ V₂ ∧ V₂ ≤ V₁)
    (hnB : 1 ≤ Lb.length) (hnC : 1 ≤ Lc.length)
    (hnB1 : Lb.length = 1 → x₀ = x₁ ∧ x₁ = W₃)
    (htop1 : W₁ + W₂ + V₁ + V₂ + (x₀ - 2) + (y₀ - 2) ≤ 15 + 2 * sA)
    (htop2b : 2 ≤ Lb.length → W₁ + W₂ + V₁ + V₂ + (x₀ - 2) + (W₃ - 2) + (y₀ - 2) ≤ 15 + 2 * sA)
    (htop2c : 2 ≤ Lc.length → W₁ + W₂ + V₁ + V₂ + (x₀ - 2) + (y₀ - 2) + (V₃ - 2) ≤ 15 + 2 * sA)
    (hsumB1 : Lb.length = 1 → V₁ + V₂ + 1 + y₀ ≤ W₁ + W₂ + x₀)
    (hsumC1 : Lc.length = 1 → W₁ + W₂ + x₀ ≤ V₁ + V₂ + 1 + y₀)
    (hsumC1_2b : 2 ≤ Lb.length → Lc.length = 1 → W₁ + W₂ + x₀ + W₃ ≤ V₁ + V₂ + 1 + y₀)
    (hgcd_ne : W₃ = x₀ → ¬ (W₁ = W₂ ∧ W₂ = x₀))
    (hgcd_ev : W₃ = x₀ → ¬ (W₁ % 2 = 0 ∧ W₂ % 2 = 0 ∧ x₀ % 2 = 0))
    (hLb_x0 : ∃ Lb', (Lb : Multiset ℕ) = x₀ ::ₘ Lb')
    (hLb_W3 : ∃ Lb', (Lb : Multiset ℕ) = W₃ ::ₘ Lb')
    (hLb_x01 : 2 ≤ Lb.length → ∃ Lb2, (Lb : Multiset ℕ) = x₀ ::ₘ x₁ ::ₘ Lb2)
    (hLc_y0 : ∃ Lc', (Lc : Multiset ℕ) = y₀ ::ₘ Lc')
    (hbc_card : b.card + c.card = p + 3)
    (ho2 : ¬ Ortho2Pred d a b c) (hbt : ¬ OrthoBTPred d a b c)
    (hx1_a : ¬ x1Ok sA W₁ V₁ W₂ V₂ x₀)
    (hx1_b : ¬ x1Ok sA W₁ V₁ W₂ V₂ W₃)
    (hx1_c : ¬ x1Ok sA W₂ V₂ W₁ V₁ x₀)
    (ha_sC12 : 2 ≤ Lb.length → ¬ autoOk sA W₂ V₁ W₁ V₂ 1 (1 + x₀ + x₁) (1 + x₀ + x₁))
    (ha_sB22 : ¬ autoOk sA W₁ V₁ W₂ V₂ (2 + y₀) 1 (2 + y₀))
    (ha_sB11 : ¬ autoOk sA W₂ V₂ W₁ V₁ (2 + y₀) 1 (2 + y₀))
    (ha_sB11V : ¬ autoOk sA W₂ V₂ W₁ V₁ (2 + V₃) 1 (2 + V₃))
    (ha_sBx0 : ¬ autoOk sA W₁ V₁ x₀ V₂ (2 + y₀) 1 (2 + y₀))
    (hm_sC22 : 2 ≤ Lb.length → ¬ m0StarOk sA W₁ V₁ W₂ V₂ 1 (1 + x₀ + x₁) (1 + x₀ + x₁))
    (hm_sC11 : 2 ≤ Lb.length → ¬ m0StarOk sA W₂ V₂ W₁ V₁ 1 (1 + x₀ + x₁) (1 + x₀ + x₁))
    (hm_sC21 : 2 ≤ Lb.length → ¬ m0StarOk sA W₁ V₂ W₂ V₁ 1 (1 + x₀ + x₁) (1 + x₀ + x₁))
    (hm_sB22 : 2 ≤ Lc.length → ¬ m0StarOk sA W₁ V₁ W₂ V₂ (1 + y₀ + y₁) 1 (1 + y₀ + y₁))
    (hm_sB12 : 2 ≤ Lc.length → ¬ m0StarOk sA W₂ V₁ W₁ V₂ (1 + y₀ + y₁) 1 (1 + y₀ + y₁))
    (hm_xy : y₀ + 1 < x₀ → x₀ + 1 - y₀ ≠ y₀ → ¬ m0StarOk sA W₁ V₁ W₂ V₂ 1 (x₀ + 1 - y₀) (x₀ + 1))
    (hm_yx : x₀ + 1 < y₀ → y₀ + 1 - x₀ ≠ x₀ → ¬ m0StarOk sA W₂ V₁ W₁ V₂ (y₀ + 1 - x₀) 1 (y₀ + 1))
    (htri : 3 ≤ x₀ → 3 ≤ V₃ → ¬ triPairOk sA W₁ V₂ W₂ V₁ x₀ V₃) : False := by
  have h1_in_C1 : 1 ∈ (Lc : Multiset ℕ) + Multiset.replicate 1 1 :=
    Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
  apply h1_iii5_arith_contra (sA := sA) (W1 := W₁) (W2 := W₂) (W3 := W₃) (x0 := x₀) (x1 := x₁) (nB := Lb.length)
    (V1 := V₁) (V2 := V₂) (V3 := V₃) (y0 := y₀) (y1 := y₁) (nC := Lc.length)
    hsA2 hW1 hV1 hW2 hV2 hWV2 hW_ord hV_ord hnB hnC hnB1
    htop1 htop2b htop2c hsumB1 hsumC1 hsumC1_2b hgcd_ne hgcd_ev
    hx1_a hx1_b hx1_c
    ha_sC12 ha_sB22 ha_sB11 ha_sB11V ha_sBx0
    hm_sC22 hm_sC11 hm_sC21 hm_sB22 hm_sB12 hm_xy hm_yx htri
  · intro h2 ho2_ok
    unfold o2TriOk at ho2_ok
    rcases hLb_x0 with ⟨Lb', hsp⟩
    have hS_le : ({W₁, W₂, x₀} : Multiset ℕ) ≤ b := by
      rw [hb_eq, hsp, ← h1_triple_add]; exact Multiset.le_add_right _ _
    exact h1_o2_sub (fun h => ho2 (ortho2_swap_bc h)) hp4 ha_eq ha_cnt1 hd_eq
      (by clear * - hbc_card; omega)
      (by rw [hc_eq]; exact Multiset.mem_cons_self _ _) (by clear * - hV1; omega) hb_sum
      hS_le (by simp) (by rw [hb_eq]; simp; clear * - h2; omega)
      (by simp; clear * - ho2_ok; omega) (by simp; clear * - ho2_ok; omega)
      (by simp; clear * - ho2_ok; omega) (Or.inl (by clear * - hc_cnt1; omega))
  · intro h2 ho2_ok
    unfold o2TriOk at ho2_ok
    rcases hLb_x01 h2 with ⟨Lb2, hsp⟩
    have hS_le : ({W₂, x₀, x₁} : Multiset ℕ) ≤ b := by
      have hb_eq' : b = W₂ ::ₘ x₀ ::ₘ x₁ ::ₘ (W₁ ::ₘ Lb2) := by
        rw [hb_eq, hsp, Multiset.cons_swap W₁ W₂, Multiset.cons_swap W₁ x₀, Multiset.cons_swap W₁ x₁]
      rw [hb_eq', ← h1_triple_add]; exact Multiset.le_add_right _ _
    exact h1_o2_sub (fun h => ho2 (ortho2_swap_bc h)) hp4 ha_eq ha_cnt1 hd_eq
      (by clear * - hbc_card; omega)
      (by rw [hc_eq]; exact Multiset.mem_cons_self _ _) (by clear * - hV1; omega) hb_sum
      hS_le (by simp) (by rw [hb_eq]; simp; clear * - h2; omega)
      (by simp; clear * - ho2_ok; omega) (by simp; clear * - ho2_ok; omega)
      (by simp; clear * - ho2_ok; omega) (Or.inl (by clear * - hc_cnt1; omega))
  · intro h2 ho2_eq
    rcases hLb_x01 h2 with ⟨Lb2, hsp⟩
    have hS_le : ({W₂, x₀, x₁} : Multiset ℕ) ≤ b := by
      have hb_eq' : b = W₂ ::ₘ x₀ ::ₘ x₁ ::ₘ (W₁ ::ₘ Lb2) := by
        rw [hb_eq, hsp, Multiset.cons_swap W₁ W₂, Multiset.cons_swap W₁ x₀, Multiset.cons_swap W₁ x₁]
      rw [hb_eq', ← h1_triple_add]; exact Multiset.le_add_right _ _
    exact h1_iii5_o2_3_eq ho2 hp4 ha_eq ha_cnt1 hd_eq hbc_card
      (by rw [hc_eq]; exact Multiset.mem_cons_self _ _) hV1 (by clear * - hc_cnt1; omega) hb_sum
      hS_le (by rw [hb_eq]; simp; clear * - h2; omega) ho2_eq
  · intro hV24 hV2_hi hV2_eq
    rcases hLb_x0 with ⟨Lb', hsp⟩
    have hb_eq' : b = (V₂ - 2) ::ₘ W₁ ::ₘ W₂ ::ₘ Lb' := by
      rw [hb_eq, hsp, hV2_eq, Multiset.cons_swap W₂ x₀, Multiset.cons_swap W₁ x₀]
    set Cr := V₁ ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate 1 1)
    have hc_eq' : c = V₂ ::ₘ Cr := by rw [hc_eq, Multiset.cons_swap]
    exact h1_bt_sing1 hbt hp4 ha_eq ha_cnt1 hd_eq hb_eq' hc_eq'
      (by simp only [Cr, Multiset.card_cons]; omega)
      (by clear * - hW1; omega) hW2 hV24 hV2_hi
      (Multiset.mem_cons_of_mem h1_in_C1)
      (Or.inl ⟨V₁, Multiset.mem_cons_self _ _, by clear * - hV1; omega⟩)
      (fun ⟨h, _⟩ => by clear * - hW1 h; omega)
  · intro hV24 hV2_hi hV2_eq hW33
    rcases hLb_W3 with ⟨Lb', hsp⟩
    have hb_eq' : b = (V₂ - 2) ::ₘ W₁ ::ₘ W₃ ::ₘ Lb' := by
      rw [hb_eq, hsp, hV2_eq, Multiset.cons_swap W₁ W₂]
    set Cr := V₁ ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate 1 1)
    have hc_eq' : c = V₂ ::ₘ Cr := by rw [hc_eq, Multiset.cons_swap]
    exact h1_bt_sing1 hbt hp4 ha_eq ha_cnt1 hd_eq hb_eq' hc_eq'
      (by simp only [Cr, Multiset.card_cons]; omega)
      (by clear * - hW1; omega) hW33 hV24 hV2_hi
      (Multiset.mem_cons_of_mem h1_in_C1)
      (Or.inl ⟨V₁, Multiset.mem_cons_self _ _, by clear * - hV1; omega⟩)
      (fun ⟨h, _⟩ => by clear * - hW1 h; omega)
  · intro hV14 hV1_hi hV1_eq
    rcases hLb_x0 with ⟨Lb', hsp⟩
    have hb_eq' : b = (V₁ - 2) ::ₘ W₁ ::ₘ W₂ ::ₘ Lb' := by
      rw [hb_eq, hsp, hV1_eq, Multiset.cons_swap W₂ x₀, Multiset.cons_swap W₁ x₀]
    set Cr := V₂ ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate 1 1)
    have hc_eq' : c = V₁ ::ₘ Cr := hc_eq
    exact h1_bt_sing1 hbt hp4 ha_eq ha_cnt1 hd_eq hb_eq' hc_eq'
      (by simp only [Cr, Multiset.card_cons]; omega)
      (by clear * - hW1; omega) hW2 hV14 hV1_hi
      (Multiset.mem_cons_of_mem h1_in_C1)
      (Or.inl ⟨V₂, Multiset.mem_cons_self _ _, hV2⟩)
      (fun ⟨h, _⟩ => by clear * - hW1 h; omega)
  · intro hW24 hW2_hi hW2_eq
    rcases hLc_y0 with ⟨Lc', hsp⟩
    have hb_eq' : b = W₂ ::ₘ (W₁ ::ₘ (Lb : Multiset ℕ)) := by rw [hb_eq, Multiset.cons_swap]
    have hc_eq' : c = (W₂ - 2) ::ₘ V₁ ::ₘ V₂ ::ₘ (Lc' + Multiset.replicate 1 1) := by
      rw [hc_eq, hsp, hW2_eq, Multiset.cons_add, Multiset.cons_swap V₂ y₀, Multiset.cons_swap V₁ y₀]
    exact h1_bt_csing11 hbt hp4 ha_eq ha_cnt1 hd_eq hbc_card hb_eq'
      (by simp only [Multiset.card_cons]; omega) hb_sum
      hc_eq' (by clear * - hc_cnt1; omega) (by clear * - hV1; omega) hV2 hW24 hW2_hi
      (Or.inl ⟨W₁, Multiset.mem_cons_self _ _, by clear * - hW1; omega⟩)
      (fun ⟨h, _⟩ => by clear * - hV1 h; omega)

/-- Subcase III.5 (`sB = 0, sC = 1, sA ≥ 2, W₁ ≥ 4, V₁ ≥ 4, W₂ + V₂ ≥ 7`). -/
private lemma h1_caseIII_5 {d p sA W₁ W₂ V₁ V₂ : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hsA2 : 2 ≤ sA) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1) (ha_cnt1 : a.count 1 = sA)
    (hb : Branch d b) (hc : Branch d c)
    (hb_eq : b = W₁ ::ₘ W₂ ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = V₁ ::ₘ V₂ ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate 1 1)) (hc_cnt1 : c.count 1 = 1)
    (hW1 : 4 ≤ W₁) (hV1 : 4 ≤ V₁) (hW2 : 3 ≤ W₂) (hW21 : W₂ ≤ W₁)
    (hV2 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁) (hWV2 : 7 ≤ W₂ + V₂)
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hLb_ne : Lb ≠ []) (hLc_ne : Lc ≠ [])
    (hLb_p : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ W₂) (hLc_p : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ V₂)
    (hbc_card : b.card + c.card = p + 3)
    (ho2 : ¬ Ortho2Pred d a b c) (hbt : ¬ OrthoBTPred d a b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hnB : 1 ≤ Lb.length := List.length_pos_of_ne_nil hLb_ne
  have hnC : 1 ≤ Lc.length := List.length_pos_of_ne_nil hLc_ne
  set x₀ := Lb[0]'(by omega)
  set W₃ := Lb[Lb.length - 1]'(by omega)
  set x₁ := if h : 2 ≤ Lb.length then Lb[1]'(by omega) else x₀
  set y₀ := Lc[0]'(by omega)
  set V₃ := Lc[Lc.length - 1]'(by omega)
  set y₁ := if h : 2 ≤ Lc.length then Lc[1]'(by omega) else y₀
  have hx₀_mem : x₀ ∈ Lb := List.getElem_mem (by omega)
  have hW₃_mem : W₃ ∈ Lb := List.getElem_mem (by omega)
  have hy₀_mem : y₀ ∈ Lc := List.getElem_mem (by omega)
  have hV₃_mem : V₃ ∈ Lc := List.getElem_mem (by omega)
  have hW_ord : 2 ≤ x₀ ∧ x₀ ≤ x₁ ∧ x₁ ≤ W₃ ∧ W₃ ≤ W₂ ∧ W₂ ≤ W₁ := by
    refine ⟨(hLb_p x₀ hx₀_mem).1, ?_, ?_, (hLb_p W₃ hW₃_mem).2, hW21⟩
    · dsimp only [x₁]; split_ifs with h2
      · exact List.pairwise_iff_getElem.mp hsb 0 1 (by omega) (by omega) (by omega)
      · exact le_rfl
    · dsimp only [x₁]; split_ifs with h2
      · by_cases h1last : Lb.length - 1 = 1
        · simp only [W₃, h1last]; exact le_rfl
        · exact List.pairwise_iff_getElem.mp hsb 1 (Lb.length - 1) (by omega) (by omega) (by omega)
      · have h0last : Lb.length - 1 = 0 := by omega
        simp only [x₀, W₃, h0last]; exact le_rfl
  have hV_ord : 2 ≤ y₀ ∧ y₀ ≤ y₁ ∧ y₁ ≤ V₃ ∧ V₃ ≤ V₂ ∧ V₂ ≤ V₁ := by
    refine ⟨(hLc_p y₀ hy₀_mem).1, ?_, ?_, (hLc_p V₃ hV₃_mem).2, hV21⟩
    · dsimp only [y₁]; split_ifs with h2
      · exact List.pairwise_iff_getElem.mp hsc 0 1 (by omega) (by omega) (by omega)
      · exact le_rfl
    · dsimp only [y₁]; split_ifs with h2
      · by_cases h1last : Lc.length - 1 = 1
        · simp only [V₃, h1last]; exact le_rfl
        · exact List.pairwise_iff_getElem.mp hsc 1 (Lc.length - 1) (by omega) (by omega) (by omega)
      · have h0last : Lc.length - 1 = 0 := by omega
        simp only [y₀, V₃, h0last]; exact le_rfl
  have hcard_L : Lb.length + Lc.length + 5 = p + 3 := by
    rw [hb_eq, hc_eq] at hbc_card; simp at hbc_card; omega
  have hbs : W₁ + W₂ + Lb.sum = d := by have := hb.2.1; rw [hb_eq] at this; simp at this; omega
  have hcs : V₁ + V₂ + Lc.sum + 1 = d := by have := hc.2.1; rw [hc_eq] at this; simp at this; omega
  have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx => (hLb_p x hx).1
  have hLc_ge2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy => (hLc_p y hy).1
  have hLb_sum_lo : x₀ + 2 * (Lb.length - 1) ≤ Lb.sum := by
    have h := h1_list_sum_ge_head hLb_ne hsb hLb_ge2
    rw [List.head_eq_getElem_zero] at h
    change 2 * Lb.length + (x₀ - 2) ≤ Lb.sum at h
    clear * - h hnB hW_ord; omega
  have hLc_sum_lo : y₀ + 2 * (Lc.length - 1) ≤ Lc.sum := by
    have h := h1_list_sum_ge_head hLc_ne hsc hLc_ge2
    rw [List.head_eq_getElem_zero] at h
    change 2 * Lc.length + (y₀ - 2) ≤ Lc.sum at h
    clear * - h hnC hV_ord; omega
  have htop1 : W₁ + W₂ + V₁ + V₂ + (x₀ - 2) + (y₀ - 2) ≤ 15 + 2 * sA := by
    clear * - hLb_sum_lo hLc_sum_lo hbs hcs hcard_L hd_eq hnB hnC hW_ord hV_ord; omega
  have htop2b : 2 ≤ Lb.length → W₁ + W₂ + V₁ + V₂ + (x₀ - 2) + (W₃ - 2) + (y₀ - 2) ≤ 15 + 2 * sA := fun h2 => by
    have hfl := h1_iii5_list_sum_ge_first_last h2 hLb_ge2
    clear * - hfl hLc_sum_lo hbs hcs hcard_L hd_eq h2 hnC hW_ord hV_ord; omega
  have htop2c : 2 ≤ Lc.length → W₁ + W₂ + V₁ + V₂ + (x₀ - 2) + (y₀ - 2) + (V₃ - 2) ≤ 15 + 2 * sA := fun h2 => by
    have hfl := h1_iii5_list_sum_ge_first_last h2 hLc_ge2
    clear * - hfl hLb_sum_lo hbs hcs hcard_L hd_eq hnB h2 hW_ord hV_ord; omega
  have hsumB1 : Lb.length = 1 → V₁ + V₂ + 1 + y₀ ≤ W₁ + W₂ + x₀ := fun h1 => by
    have hLb_eq1 : Lb.sum = x₀ := by
      rcases List.length_eq_one_iff.mp h1 with ⟨a, ha⟩; simp [x₀, ha]
    clear * - hLb_eq1 hLc_sum_lo hbs hcs hnC; omega
  have hsumC1 : Lc.length = 1 → W₁ + W₂ + x₀ ≤ V₁ + V₂ + 1 + y₀ := fun h1 => by
    have hLc_eq1 : Lc.sum = y₀ := by
      rcases List.length_eq_one_iff.mp h1 with ⟨a, ha⟩; simp [y₀, ha]
    clear * - hLc_eq1 hLb_sum_lo hbs hcs hnB; omega
  have hsumC1_2b : 2 ≤ Lb.length → Lc.length = 1 → W₁ + W₂ + x₀ + W₃ ≤ V₁ + V₂ + 1 + y₀ := fun h2 h1 => by
    have hLc_eq1 : Lc.sum = y₀ := by
      rcases List.length_eq_one_iff.mp h1 with ⟨a, ha⟩; simp [y₀, ha]
    have hfl := h1_iii5_list_sum_ge_first_last h2 hLb_ge2
    clear * - hLc_eq1 hfl hbs hcs h2; omega
  have hall_eq_x0 : W₃ = x₀ → ∀ x ∈ Lb, x = x₀ := fun heq x hx => by
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    have hlo : x₀ ≤ Lb[i] := by
      by_cases hi0 : i = 0
      · subst hi0; exact le_rfl
      · exact List.pairwise_iff_getElem.mp hsb 0 i (by omega) hi (by omega)
    have hhi : Lb[i] ≤ W₃ := by
      by_cases hil : i = Lb.length - 1
      · simp only [W₃, hil]; exact le_rfl
      · exact List.pairwise_iff_getElem.mp hsb i (Lb.length - 1) hi (by omega) (by omega)
    clear * - hlo hhi heq; omega
  have hgcd_ne : W₃ = x₀ → ¬ (W₁ = W₂ ∧ W₂ = x₀) := fun heq ⟨h12, h2x⟩ => by
    apply h1_not_all_dvd hb (k := W₁) (by clear * - hW1; omega)
    intro z hz; rw [hb_eq] at hz
    rcases Multiset.mem_cons.mp hz with rfl | h1
    · exact dvd_refl _
    · rcases Multiset.mem_cons.mp h1 with rfl | h2
      · rw [h12]
      · rw [hall_eq_x0 heq z (Multiset.mem_coe.mp h2), ← h2x, ← h12]
  have hgcd_ev : W₃ = x₀ → ¬ (W₁ % 2 = 0 ∧ W₂ % 2 = 0 ∧ x₀ % 2 = 0) := fun heq ⟨h1e, h2e, hxe⟩ => by
    apply h1_not_all_dvd hb (k := 2) le_rfl
    intro z hz; rw [hb_eq] at hz
    rcases Multiset.mem_cons.mp hz with rfl | h1
    · clear * - h1e; omega
    · rcases Multiset.mem_cons.mp h1 with rfl | h2
      · clear * - h2e; omega
      · rw [hall_eq_x0 heq z (Multiset.mem_coe.mp h2)]; clear * - hxe; omega
  have hnB1 : Lb.length = 1 → x₀ = x₁ ∧ x₁ = W₃ := fun h1 => by
    have hnot2 : ¬ 2 ≤ Lb.length := by clear * - h1; omega
    have hx1 : x₁ = x₀ := dif_neg hnot2
    have hW3 : W₃ = x₀ := by simp only [W₃, x₀, show Lb.length - 1 = 0 by clear * - h1; omega]
    exact ⟨hx1.symm, hx1.trans hW3.symm⟩
  have hLb_x0 : ∃ Lb', (Lb : Multiset ℕ) = x₀ ::ₘ Lb' :=
    ⟨(Lb : Multiset ℕ).erase x₀, (Multiset.cons_erase (Multiset.mem_coe.mpr hx₀_mem)).symm⟩
  have hLb_W3 : ∃ Lb', (Lb : Multiset ℕ) = W₃ ::ₘ Lb' :=
    ⟨(Lb : Multiset ℕ).erase W₃, (Multiset.cons_erase (Multiset.mem_coe.mpr hW₃_mem)).symm⟩
  have hLc_y0 : ∃ Lc', (Lc : Multiset ℕ) = y₀ ::ₘ Lc' :=
    ⟨(Lc : Multiset ℕ).erase y₀, (Multiset.cons_erase (Multiset.mem_coe.mpr hy₀_mem)).symm⟩
  have hLc_V3 : ∃ Lc', (Lc : Multiset ℕ) = V₃ ::ₘ Lc' :=
    ⟨(Lc : Multiset ℕ).erase V₃, (Multiset.cons_erase (Multiset.mem_coe.mpr hV₃_mem)).symm⟩
  have hLb_x01 : 2 ≤ Lb.length → ∃ Lb2, (Lb : Multiset ℕ) = x₀ ::ₘ x₁ ::ₘ Lb2 := fun h2 => by
    rcases h1_iii5_list_split2 h2 with ⟨Lb2, hsp⟩
    have hx0_e : Lb[0]'(by clear * - h2; omega) = x₀ := rfl
    have hx1_e : Lb[1]'(by clear * - h2; omega) = x₁ := by simp only [x₁, dif_pos h2]
    rw [hx0_e, hx1_e] at hsp; exact ⟨Lb2, hsp⟩
  have hLc_y01 : 2 ≤ Lc.length → ∃ Lc2, (Lc : Multiset ℕ) = y₀ ::ₘ y₁ ::ₘ Lc2 := fun h2 => by
    rcases h1_iii5_list_split2 h2 with ⟨Lc2, hsp⟩
    have hy0_e : Lc[0]'(by clear * - h2; omega) = y₀ := rfl
    have hy1_e : Lc[1]'(by clear * - h2; omega) = y₁ := by simp only [y₁, dif_pos h2]
    rw [hy0_e, hy1_e] at hsp; exact ⟨Lc2, hsp⟩
  have hLb_pos : ∀ z ∈ (Lb : Multiset ℕ), 1 ≤ z := fun z hz => by
    have := hLb_ge2 z (Multiset.mem_coe.mp hz); omega
  have hLc_pos : ∀ z ∈ (Lc : Multiset ℕ), 1 ≤ z := fun z hz => by
    have := hLc_ge2 z (Multiset.mem_coe.mp hz); omega
  have hW1_2 : 2 ≤ W₁ := by clear * - hW1; omega
  have hV1_2 : 2 ≤ V₁ := by clear * - hV1; omega
  have hW2_2 : 2 ≤ W₂ := by clear * - hW2; omega
  have hV2_2 : 2 ≤ V₂ := by clear * - hV2; omega
  have hx1_2 : 2 ≤ x₁ := le_trans hW_ord.1 hW_ord.2.1
  have hW3_2 : 2 ≤ W₃ := le_trans hx1_2 hW_ord.2.2.1
  have hy1_2 : 2 ≤ y₁ := le_trans hV_ord.1 hV_ord.2.1
  have hV3_2 : 2 ≤ V₃ := le_trans hy1_2 hV_ord.2.2.1
  by_cases hx1_a : x1Ok sA W₁ V₁ W₂ V₂ x₀
  · rcases hLb_x0 with ⟨Lb', hsp⟩
    exact h1_iii5_x1 hp4 hd_eq ha_eq (by rw [hb_eq, hsp]) (by rw [hc_eq, h1_add_rep1]) hW1_2 hV1_2
      (fun z hz => hLb_pos z (by rw [hsp]; exact Multiset.mem_cons_of_mem hz)) hLc_pos
      hW_ord.1 hbc_card hb.2.1 hc.2.1 hx1_a
  by_cases hx1_b : x1Ok sA W₁ V₁ W₂ V₂ W₃
  · rcases hLb_W3 with ⟨Lb', hsp⟩
    exact h1_iii5_x1 hp4 hd_eq ha_eq (by rw [hb_eq, hsp]) (by rw [hc_eq, h1_add_rep1]) hW1_2 hV1_2
      (fun z hz => hLb_pos z (by rw [hsp]; exact Multiset.mem_cons_of_mem hz)) hLc_pos
      hW3_2 hbc_card hb.2.1 hc.2.1 hx1_b
  by_cases hx1_c : x1Ok sA W₂ V₂ W₁ V₁ x₀
  · rcases hLb_x0 with ⟨Lb', hsp⟩
    exact h1_iii5_x1 hp4 hd_eq ha_eq
      (by rw [hb_eq, hsp, Multiset.cons_swap W₁ W₂]) (by rw [hc_eq, h1_add_rep1, Multiset.cons_swap V₁ V₂])
      hW2_2 hV2_2 (fun z hz => hLb_pos z (by rw [hsp]; exact Multiset.mem_cons_of_mem hz)) hLc_pos
      hW_ord.1 hbc_card hb.2.1 hc.2.1 hx1_c
  by_cases ha_sC12 : 2 ≤ Lb.length ∧ autoOk sA W₂ V₁ W₁ V₂ 1 (1 + x₀ + x₁) (1 + x₀ + x₁)
  · rcases hLb_x01 ha_sC12.1 with ⟨Lb2, hsp⟩
    exact h1_iii5_starC_auto hp4 hd_eq ha_eq (by rw [hb_eq, hsp, Multiset.cons_swap W₁ W₂]) hc_eq
      (fun z hz => hLb_pos z (by rw [hsp]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hz)))
      hLc_pos hW_ord.1 hx1_2 hbc_card hb.2.1 hc.2.1 ha_sC12.2
  by_cases ha_sB22 : autoOk sA W₁ V₁ W₂ V₂ (2 + y₀) 1 (2 + y₀)
  · rcases hLc_y0 with ⟨Lc', hsp⟩
    exact h1_iii5_starB_auto hp4 hd_eq ha_eq hb_eq (by rw [hc_eq, hsp]) hLb_pos
      (fun z hz => hLc_pos z (by rw [hsp]; exact Multiset.mem_cons_of_mem hz))
      hV_ord.1 hbc_card hb.2.1 hc.2.1 ha_sB22
  by_cases ha_sB11 : autoOk sA W₂ V₂ W₁ V₁ (2 + y₀) 1 (2 + y₀)
  · rcases hLc_y0 with ⟨Lc', hsp⟩
    exact h1_iii5_starB_auto hp4 hd_eq ha_eq (by rw [hb_eq, Multiset.cons_swap W₁ W₂])
      (by rw [hc_eq, hsp, Multiset.cons_swap V₁ V₂]) hLb_pos
      (fun z hz => hLc_pos z (by rw [hsp]; exact Multiset.mem_cons_of_mem hz))
      hV_ord.1 hbc_card hb.2.1 hc.2.1 ha_sB11
  by_cases ha_sB11V : autoOk sA W₂ V₂ W₁ V₁ (2 + V₃) 1 (2 + V₃)
  · rcases hLc_V3 with ⟨Lc', hsp⟩
    exact h1_iii5_starB_auto hp4 hd_eq ha_eq (by rw [hb_eq, Multiset.cons_swap W₁ W₂])
      (by rw [hc_eq, hsp, Multiset.cons_swap V₁ V₂]) hLb_pos
      (fun z hz => hLc_pos z (by rw [hsp]; exact Multiset.mem_cons_of_mem hz))
      hV3_2 hbc_card hb.2.1 hc.2.1 ha_sB11V
  by_cases ha_sBx0 : autoOk sA W₁ V₁ x₀ V₂ (2 + y₀) 1 (2 + y₀)
  · rcases hLb_x0 with ⟨Lb', hspB⟩
    rcases hLc_y0 with ⟨Lc', hspC⟩
    have hb_eq' : b = W₁ ::ₘ x₀ ::ₘ (W₂ ::ₘ Lb') := by rw [hb_eq, hspB, Multiset.cons_swap W₂ x₀]
    have hc_eq' : c = V₁ ::ₘ V₂ ::ₘ ((y₀ ::ₘ Lc') + Multiset.replicate 1 1) := by rw [hc_eq, hspC]
    exact h1_iii5_starB_auto hp4 hd_eq ha_eq hb_eq' hc_eq'
      (fun z hz => (Multiset.mem_cons.mp hz).elim (fun h => h ▸ le_trans (by decide : 1 ≤ 2) hW2_2)
        (fun h => hLb_pos z (by rw [hspB]; exact Multiset.mem_cons_of_mem h)))
      (fun z hz => hLc_pos z (by rw [hspC]; exact Multiset.mem_cons_of_mem hz))
      hV_ord.1 hbc_card hb.2.1 hc.2.1 ha_sBx0
  by_cases hm_sC22 : 2 ≤ Lb.length ∧ m0StarOk sA W₁ V₁ W₂ V₂ 1 (1 + x₀ + x₁) (1 + x₀ + x₁)
  · rcases hLb_x01 hm_sC22.1 with ⟨Lb2, hsp⟩
    exact h1_iii5_starC_m0 hp4 hd_eq ha_eq (by rw [hb_eq, hsp]) hc_eq
      (fun z hz => hLb_pos z (by rw [hsp]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hz)))
      hLc_pos hW_ord.1 hx1_2 hbc_card hb.2.1 hc.2.1 hm_sC22.2
  by_cases hm_sC11 : 2 ≤ Lb.length ∧ m0StarOk sA W₂ V₂ W₁ V₁ 1 (1 + x₀ + x₁) (1 + x₀ + x₁)
  · rcases hLb_x01 hm_sC11.1 with ⟨Lb2, hsp⟩
    exact h1_iii5_starC_m0 hp4 hd_eq ha_eq (by rw [hb_eq, hsp, Multiset.cons_swap W₁ W₂])
      (by rw [hc_eq, Multiset.cons_swap V₁ V₂])
      (fun z hz => hLb_pos z (by rw [hsp]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hz)))
      hLc_pos hW_ord.1 hx1_2 hbc_card hb.2.1 hc.2.1 hm_sC11.2
  by_cases hm_sC21 : 2 ≤ Lb.length ∧ m0StarOk sA W₁ V₂ W₂ V₁ 1 (1 + x₀ + x₁) (1 + x₀ + x₁)
  · rcases hLb_x01 hm_sC21.1 with ⟨Lb2, hsp⟩
    exact h1_iii5_starC_m0 hp4 hd_eq ha_eq (by rw [hb_eq, hsp])
      (by rw [hc_eq, Multiset.cons_swap V₁ V₂])
      (fun z hz => hLb_pos z (by rw [hsp]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hz)))
      hLc_pos hW_ord.1 hx1_2 hbc_card hb.2.1 hc.2.1 hm_sC21.2
  by_cases hm_sB22 : 2 ≤ Lc.length ∧ m0StarOk sA W₁ V₁ W₂ V₂ (1 + y₀ + y₁) 1 (1 + y₀ + y₁)
  · rcases hLc_y01 hm_sB22.1 with ⟨Lc2, hsp⟩
    exact h1_iii5_starB_m0 hp4 hd_eq ha_eq hb_eq (by rw [hc_eq, hsp]) hLb_pos
      (fun z hz => hLc_pos z (by rw [hsp]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hz)))
      hV_ord.1 hy1_2 hbc_card hb.2.1 hc.2.1 hm_sB22.2
  by_cases hm_sB12 : 2 ≤ Lc.length ∧ m0StarOk sA W₂ V₁ W₁ V₂ (1 + y₀ + y₁) 1 (1 + y₀ + y₁)
  · rcases hLc_y01 hm_sB12.1 with ⟨Lc2, hsp⟩
    exact h1_iii5_starB_m0 hp4 hd_eq ha_eq (by rw [hb_eq, Multiset.cons_swap W₁ W₂]) (by rw [hc_eq, hsp])
      hLb_pos (fun z hz => hLc_pos z (by rw [hsp]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hz)))
      hV_ord.1 hy1_2 hbc_card hb.2.1 hc.2.1 hm_sB12.2
  by_cases hm_xy : y₀ + 1 < x₀ ∧ x₀ + 1 - y₀ ≠ y₀ ∧ m0StarOk sA W₁ V₁ W₂ V₂ 1 (x₀ + 1 - y₀) (x₀ + 1)
  · rcases hLb_x0 with ⟨Lb', hspB⟩
    rcases hLc_y0 with ⟨Lc', hspC⟩
    exact h1_iii5_xy_m0 hp4 hd_eq ha_eq (by rw [hb_eq, hspB]) (by rw [hc_eq, hspC])
      (fun z hz => hLb_pos z (by rw [hspB]; exact Multiset.mem_cons_of_mem hz))
      (fun z hz => hLc_pos z (by rw [hspC]; exact Multiset.mem_cons_of_mem hz))
      hW_ord.1 hV_ord.1 hm_xy.1 hm_xy.2.1 hbc_card hb.2.1 hc.2.1 hm_xy.2.2
  by_cases hm_yx : x₀ + 1 < y₀ ∧ y₀ + 1 - x₀ ≠ x₀ ∧ m0StarOk sA W₂ V₁ W₁ V₂ (y₀ + 1 - x₀) 1 (y₀ + 1)
  · rcases hLb_x0 with ⟨Lb', hspB⟩
    rcases hLc_y0 with ⟨Lc', hspC⟩
    exact h1_iii5_yx_m0 hp4 hd_eq ha_eq (by rw [hb_eq, hspB, Multiset.cons_swap W₁ W₂]) (by rw [hc_eq, hspC])
      (fun z hz => hLb_pos z (by rw [hspB]; exact Multiset.mem_cons_of_mem hz))
      (fun z hz => hLc_pos z (by rw [hspC]; exact Multiset.mem_cons_of_mem hz))
      hW_ord.1 hV_ord.1 hm_yx.1 hm_yx.2.1 hbc_card hb.2.1 hc.2.1 hm_yx.2.2
  by_cases htri : 3 ≤ x₀ ∧ 3 ≤ V₃ ∧ triPairOk sA W₁ V₂ W₂ V₁ x₀ V₃
  · rcases hLb_x0 with ⟨Lb', hspB⟩
    rcases hLc_V3 with ⟨Lc', hspC⟩
    have h1in : 1 ∈ Lc' + Multiset.replicate 1 1 :=
      Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨Nat.one_ne_zero, rfl⟩))
    have hb_eq' : b = W₁ ::ₘ x₀ ::ₘ W₂ ::ₘ Lb' := by rw [hb_eq, hspB, Multiset.cons_swap W₂ x₀]
    have hc_eq' : c = V₂ ::ₘ V₃ ::ₘ V₁ ::ₘ (Lc' + Multiset.replicate 1 1) := by
      rw [hc_eq, hspC, Multiset.cons_add, Multiset.cons_swap V₁ V₂, Multiset.cons_swap V₁ V₃]
    exact h1_iii5_tri hp4 hd_eq ha_eq hb_eq' hc_eq' hW1 hV2 hW2 hV1
      (fun z hz => hLb_pos z (by rw [hspB]; exact Multiset.mem_cons_of_mem hz))
      (fun z hz => (Multiset.mem_add.mp hz).elim
        (fun h => hLc_pos z (by rw [hspC]; exact Multiset.mem_cons_of_mem h))
        (fun h => (Multiset.eq_of_mem_replicate h).symm ▸ Nat.zero_lt_one))
      hbc_card hb.2.1 hc.2.1 (Or.inr h1in) htri.2.2
  exact False.elim (h1_iii5_o2_bt_contra hp4 hsA2 hd_eq ha_eq ha_cnt1 hb.2.1 hb_eq hc_eq hc_cnt1
    hW1 hV1 hW2 hV2 hWV2 hW_ord hV_ord hnB hnC hnB1
    htop1 htop2b htop2c hsumB1 hsumC1 hsumC1_2b hgcd_ne hgcd_ev
    hLb_x0 hLb_W3 hLb_x01 hLc_y0 hbc_card ho2 hbt
    hx1_a hx1_b hx1_c
    (fun h2 h => ha_sC12 ⟨h2, h⟩) ha_sB22 ha_sB11 ha_sB11V ha_sBx0
    (fun h2 h => hm_sC22 ⟨h2, h⟩) (fun h2 h => hm_sC11 ⟨h2, h⟩) (fun h2 h => hm_sC21 ⟨h2, h⟩)
    (fun h2 h => hm_sB22 ⟨h2, h⟩) (fun h2 h => hm_sB12 ⟨h2, h⟩)
    (fun h1 h2 h3 => hm_xy ⟨h1, h2, h3⟩) (fun h1 h2 h3 => hm_yx ⟨h1, h2, h3⟩)
    (fun h1 h2 h3 => htri ⟨h1, h2, h3⟩))

-- ============================================================================
-- Section 5: Complete Case III Dispatcher and Main Theorem (H1.R1.H3.R1.H1)
-- ============================================================================

private lemma h1_caseIII_oriented {d p sA : ℕ} {a b c : Multiset ℕ}
    (hd12 : 12 ≤ d) (hp4 : 4 ≤ p) (hsA1 : 1 ≤ sA) (hd_eq : p + 6 + sA = d)
    (ha_eq : a = p ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate sA 1) (ha_cnt1 : a.count 1 = sA)
    (hb : Branch d b) (hc : Branch d c)
    (hr2b : 3 ≤ (b.filter (2 ≤ ·)).card) (hr3b : 2 ≤ (b.filter (3 ≤ ·)).card)
    (hr2c : 3 ≤ (c.filter (2 ≤ ·)).card) (hr3c : 2 ≤ (c.filter (3 ≤ ·)).card)
    (hbc_card : b.card + c.card = p + 3)
    (hsB0 : b.count 1 = 0) (hsC1 : 1 ≤ c.count 1) (hmulti : 2 ≤ sA ∨ 2 ≤ c.count 1)
    (ho2 : ¬ Ortho2Pred d a b c) (hbt : ¬ OrthoBTPred d a b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases extract_top2_ge3 hb hr3b with ⟨W₁, W₂, sB, Lb, hW2, hW21, hb_eq, hsb, hLb_p, hb_cnt1⟩
  rcases extract_top2_ge3 hc hr3c with ⟨V₁, V₂, sC, Lc, hV2, hV21, hc_eq, hsc, hLc_p, hc_cnt1⟩
  have hsB_zero : sB = 0 := by omega
  subst hsB_zero
  rw [Multiset.replicate_zero, add_zero] at hb_eq
  have hLb_ne : Lb ≠ [] := by
    intro hnil; subst hnil
    have : (b.filter (2 ≤ ·)).card = 2 := by
      rw [hb_eq, Multiset.coe_nil, Multiset.filter_cons_of_pos _ (by omega),
        Multiset.filter_cons_of_pos _ (by omega)]
      simp
    omega
  have hLc_ne : Lc ≠ [] := by
    intro hnil; subst hnil
    have : (c.filter (2 ≤ ·)).card = 2 := by
      rw [hc_eq]; simp [show 2 ≤ V₁ by omega, show 2 ≤ V₂ by omega, filter_ge2_replicate_one]
    omega
  by_cases h23 : W₂ = 3 ∧ V₂ = 3
  · rcases h23 with ⟨rfl, rfl⟩
    exact h1_caseIII_0 hp4 hsA1 hd_eq ha_eq ha_cnt1 hb hc hb_eq hc_eq hW21 hV21 (by omega)
      (by omega) hLb_ne hLc_ne hLb_p hLc_p hbc_card ho2 hbt
  have hWV2 : 7 ≤ W₂ + V₂ := by omega
  by_cases hV13 : V₁ = 3
  · have hV23 : V₂ = 3 := by omega
    subst hV13; subst hV23
    exact h1_caseIII_V1_3 hd12 hp4 hsA1 hd_eq ha_eq ha_cnt1 hb hc hb_eq hc_eq
      (by omega) hW21 (by omega) (by omega) hsb hsc hLb_ne hLc_ne hLb_p hLc_p hbc_card ho2 hbt
  by_cases hW13 : W₁ = 3
  · have hW23 : W₂ = 3 := by omega
    subst hW13; subst hW23
    exact h1_caseIII_W1_3 hd12 hp4 hsA1 hd_eq ha_eq ha_cnt1 hb hc hb_eq hc_eq hc_cnt1
      (by omega) hV21 (by omega) (by omega) hsb hsc hLb_ne hLc_ne hLb_p hLc_p hbc_card ho2 hbt
  have hW14 : 4 ≤ W₁ := by omega
  have hV14 : 4 ≤ V₁ := by omega
  by_cases hsC3 : 3 ≤ sC
  · exact h1_caseIII_sC3 hp4 hsA1 hd_eq ha_eq ha_cnt1 hb hc hb_eq hc_eq hc_cnt1
      hW14 hV14 hW2 hW21 hV2 hV21 hWV2 hsC3 hLb_ne hLb_p (fun y hy => (hLc_p y hy).1) hbc_card hbt
  by_cases hsC2 : sC = 2
  · subst hsC2
    exact h1_caseIII_sC2 hp4 hsA1 hd_eq ha_eq ha_cnt1 hb hc hb_eq hc_eq hc_cnt1
      hW14 hV14 hW2 hW21 hV2 hV21 hWV2 hsb hsc hLb_ne hLc_ne hLb_p hLc_p hbc_card hbt
  · have hsC_eq1 : sC = 1 := by omega
    subst hsC_eq1
    exact h1_caseIII_5 hp4 (by omega) hd_eq ha_eq ha_cnt1 hb hc hb_eq hc_eq hc_cnt1
      hW14 hV14 hW2 hW21 hV2 hV21 hWV2 hsb hsc hLb_ne hLc_ne hLb_p hLc_p hbc_card ho2 hbt

private theorem solution_impl :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro d hd12 a b c
  dsimp only
  intro hall hr2a hcards hboth1 hmulti1 ho2 hbt h2not _h3in hc3
  have ha_all := hall a (by simp)
  have hb_all := hall b (by simp)
  have hc_all := hall c (by simp)
  rcases h1_decomp_a ha_all.1 hb_all.1 hc_all.1 hr2a hb_all.2.1 hc_all.2.1 hcards hboth1 h2not hc3
    with ⟨p, sA, hp4, ha_eq, hd_eq, ha_cnt1, hbc_card⟩
  have ho2' : ¬ Ortho2Pred d a b c := ho2
  have hbt' : ¬ OrthoBTPred d a b c := hbt
  by_cases hB1 : 1 ≤ b.count 1
  · by_cases hC1 : 1 ≤ c.count 1
    · by_cases hC2 : 2 ≤ c.count 1
      · exact h1_caseI_oriented hp4 hd_eq ha_eq ha_cnt1 hb_all.1 hc_all.1
          hb_all.2.1 hb_all.2.2 hc_all.2.1 hc_all.2.2 hbc_card hB1 hC2 hbt'
      · by_cases hB2 : 2 ≤ b.count 1
        · exact realizable_swap_bc (h1_caseI_oriented hp4 hd_eq ha_eq ha_cnt1 hc_all.1 hb_all.1
            hc_all.2.1 hc_all.2.2 hb_all.2.1 hb_all.2.2 (by omega) hC1 hB2 (fun h => hbt' (orthoBT_swap_bc h)))
        · have hsA2 : 2 ≤ sA := by
            rcases hmulti1 with h | h | h <;> omega
          exact h1_caseII hp4 hsA2 hd_eq ha_eq ha_cnt1 hb_all.1 hc_all.1
            hb_all.2.1 hb_all.2.2 hc_all.2.1 hc_all.2.2 hbc_card (by omega) (by omega) hbt'
    · have hsC0 : c.count 1 = 0 := by omega
      have hsA1 : 1 ≤ sA := by
        rcases hboth1 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ha_cnt1 ▸ Multiset.count_pos.mpr h1
        · exact ha_cnt1 ▸ Multiset.count_pos.mpr h1
        · have := Multiset.count_pos.mpr h2; omega
      have hmulti : 2 ≤ sA ∨ 2 ≤ b.count 1 := by
        rcases hmulti1 with h | h | h
        · exact Or.inl (by omega)
        · exact Or.inr h
        · omega
      exact realizable_swap_bc (h1_caseIII_oriented hd12 hp4 hsA1 hd_eq ha_eq ha_cnt1
        hc_all.1 hb_all.1 hc_all.2.1 hc_all.2.2 hb_all.2.1 hb_all.2.2 (by omega)
        hsC0 hB1 hmulti (fun h => ho2' (ortho2_swap_bc h)) (fun h => hbt' (orthoBT_swap_bc h)))
  · have hsB0 : b.count 1 = 0 := by omega
    have hsC1 : 1 ≤ c.count 1 := by
      rcases hboth1 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · have := Multiset.count_pos.mpr h2; omega
      · exact Multiset.count_pos.mpr h2
      · exact Multiset.count_pos.mpr h2
    have hsA1 : 1 ≤ sA := by
      rcases hboth1 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ha_cnt1 ▸ Multiset.count_pos.mpr h1
      · exact ha_cnt1 ▸ Multiset.count_pos.mpr h1
      · have := Multiset.count_pos.mpr h1; omega
    have hmulti : 2 ≤ sA ∨ 2 ≤ c.count 1 := by
      rcases hmulti1 with h | h | h
      · exact Or.inl (by omega)
      · omega
      · exact Or.inr h
    exact h1_caseIII_oriented hd12 hp4 hsA1 hd_eq ha_eq ha_cnt1
      hb_all.1 hc_all.1 hb_all.2.1 hb_all.2.2 hc_all.2.1 hc_all.2.2 hbc_card
      hsB0 hsC1 hmulti ho2' hbt'

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1.H1 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1.solution_impl
